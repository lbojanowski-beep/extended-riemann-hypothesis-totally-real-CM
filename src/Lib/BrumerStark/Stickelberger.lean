module

public import Lib.LFunctions.Hecke
public import Lib.BrumerStark.IwasawaStickelberger
public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Shared Definitions for the Brumer–Stark Axioms

Pure, axiom-free, `sorry`-free definitions supporting the two literature axioms in
`Lib.Unformalized`:

* `Lib.BrumerStark.galCharToHecke`: canonical finite-order Hecke character of `F` attached to a Galois
  character `χ : Gal(H/F) →* ℂˣ` via TauCeti's global Artin map `ideleClassArtinMap F H`
  (arithmetic Frobenius normalization).
* `Lib.BrumerStark.smoothedHeckeLZero`: the `(S, {q})`-smoothed Hecke `L`-value `L_{S,{q}}(χ, 0)` built
  from `New.Tower.heckeLContinued`.
* `Lib.BrumerStark.IsSmoothPrime`: the torsion-freeness condition `(𝓞 H)ˣ_tors ∩ U_q = {1}`.
* `Lib.BrumerStark.actPlace` and `Lib.BrumerStark.placeOrd`: covariant Galois action on `HeightOneSpectrum (𝓞 H)`
  and integer valuation order (`ord_w(π) = +1`).
* `Lib.BrumerStark.cmConjAut`: canonical complex conjugation in `H ≃ₐ[F] H` for totally real `F` and CM `H`.
* `Lib.BrumerStark.minusGroupRing` and `Lib.BrumerStark.minusGroupRingMap`: the minus group ring
  `K[G] / (1 + c)` and canonical algebra map `ℤ[G] →+* K[G] / (1 + c)`.
* `Lib.BrumerStark.smoothingModulus`, `Lib.BrumerStark.rayClassAut`, and `Lib.BrumerStark.rayDualModule`: the ray class group
  `Cl^{q}(H)` (`TauCeti.GlobalNumberFields.RayClassGroup`), its covariant `Gal(H/F)`-action, and
  its contragredient Pontryagin dual `Cl^{q}(H)^∨` as a finite `ℤ[Gal(H/F)]`-module.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra TensorProduct nonZeroDivisors

namespace Lib.BrumerStark

/-! ### Canonical Galois-to-Hecke character and `(S, {q})`-smoothed `L`-value at `0` -/

/-- Canonical finite-order Hecke character of `F` associated to `χ : Gal(H/F) →* ℂˣ` via global
Artin reciprocity `ideleClassArtinMap F H` (arithmetic Frobenius convention). -/
def galCharToHecke (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H] (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    NumberField.HeckeCharacter (𝓞 F) F where
  toFun c := (χ (ideleClassArtinMap F H c) : ℂ)
  map_one' := by simp
  map_mul' x y := by simp
  continuous_toFun :=
    (Units.continuous_val.comp continuous_of_discreteTopology).comp
      (Lib.Iwasawa.continuous_ideleClassArtinMap F H)

/-- `galCharToHecke F H χ` has finite order dividing `|Gal(H/F)|`. -/
theorem galCharToHecke_isFiniteOrder (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsAbelianGalois F H] (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    HeckeCharacterIsFiniteOrder (galCharToHecke F H χ) := by
  classical
  refine ⟨Fintype.card (H ≃ₐ[F] H), Fintype.card_pos, fun c ↦ ?_⟩
  change ((χ (ideleClassArtinMap F H c) : ℂˣ) : ℂ) ^ Fintype.card (H ≃ₐ[F] H) = 1
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]

/-- The `(S, {q})`-smoothed Hecke `L`-value `L_{S,{q}}(χ, 0)` for a character `χ : Gal(H/F) →* ℂˣ`.
When `S` is nonempty, the `S`-depletion factor vanishes at `χ = 1`, killing `L(1, 0)`. -/
def smoothedHeckeLZero (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (q : HeightOneSpectrum (𝓞 F))
    (χ : (H ≃ₐ[F] H) →* ℂˣ) : ℂ :=
  open Classical in
  let hχ := galCharToHecke F H χ
  let hfin := galCharToHecke_isFiniteOrder F H χ
  New.Tower.heckeLContinued hχ hfin 0 *
    (∏ v ∈ S, ((1 : ℂ) - if hχ.IsUnramifiedAt v then hχ.localValue v else 0)) *
    ((1 : ℂ) - (Ideal.absNorm q.asIdeal : ℂ) *
      if hχ.IsUnramifiedAt q then hχ.localValue q else 0)

/-! ### Smoothing prime condition, place action, and valuation order -/

/-- The Tate / Deligne–Ribet / DKSW / Dasgupta–Kakde torsion-freeness condition on a singleton
smoothing prime `q` of `F` for `H / F`: no nontrivial root of unity of `H` is congruent to `1`
modulo every prime of `H` lying above `q`. -/
def IsSmoothPrime (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ ζ : (𝓞 H)ˣ, IsOfFinOrder ζ →
    (∀ Q : HeightOneSpectrum (𝓞 H), Q.under (𝓞 F) = q → (ζ : 𝓞 H) - 1 ∈ Q.asIdeal) →
    ζ = 1

/-- Covariant Galois action of `σ : H ≃ₐ[F] H` on finite places `HeightOneSpectrum (𝓞 H)`:
`(actPlace σ P).asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) P.asIdeal`. -/
def actPlace {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (σ : H ≃ₐ[F] H) (P : HeightOneSpectrum (𝓞 H)) : HeightOneSpectrum (𝓞 H) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) P

@[simp]
theorem asIdeal_actPlace {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (σ : H ≃ₐ[F] H) (P : HeightOneSpectrum (𝓞 H)) :
    (actPlace σ P).asIdeal =
      Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom P.asIdeal :=
  HeightOneSpectrum.asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) P

/-- Additive integer valuation order `ord_w(u)` of a unit `u ∈ Hˣ` at a finite place `w` of `H`,
normalized so `ord_w(π) = +1` for a uniformizer `π` of `w`. -/
def placeOrd {H : Type} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) (u : Hˣ) : ℤ :=
  -(WithZero.log (w.valuation H (u : H)))

/-! ### Canonical complex conjugation and minus group ring -/

/-- For a totally real field `F` and a CM extension `H / F`, the unique complex conjugation of `H`
viewed as an `F`-algebra automorphism `H ≃ₐ[F] H`. -/
def cmConjAut (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] : H ≃ₐ[F] H where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' x y := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' x := by
    refine NumberField.canonicalEmbedding_injective H (funext fun φ ↦ ?_)
    change φ (star (algebraMap F H x)) = φ (algebraMap F H x)
    rw [New.map_star_complex]
    have hreal : NumberField.ComplexEmbedding.IsReal (φ.comp (algebraMap F H)) :=
      NumberField.IsTotallyReal.complexEmbedding_isReal _
    exact RingHom.congr_fun hreal x

@[simp]
theorem cmConjAut_apply (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] (x : H) :
    cmConjAut F H x = star x := rfl

@[simp]
theorem cmConjAut_mul_self (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] :
    cmConjAut F H * cmConjAut F H = 1 := by
  ext x
  exact star_star x

/-- The minus group ring `K[G] / (1 + c)` for a commutative ring `K`, finite abelian group `G`,
and element `c ∈ G`. -/
abbrev minusGroupRing (K G : Type*) [CommRing K] [CommGroup G] (c : G) : Type _ :=
  MonoidAlgebra K G ⧸
    Ideal.span {MonoidAlgebra.single (1 : G) (1 : K) + MonoidAlgebra.single c (1 : K)}

/-- The canonical ring homomorphism `ℤ[G] →+* K[G] / (1 + c)`. -/
def minusGroupRingMap (K G : Type*) [CommRing K] [CommGroup G] (c : G) :
    MonoidAlgebra ℤ G →+* minusGroupRing K G c :=
  (Ideal.Quotient.mk _).comp
    ((MonoidAlgebra.lift ℤ (MonoidAlgebra K G) G (MonoidAlgebra.of K G)).toRingHom)

/-- The canonical `ℤ[G]`-algebra structure on `K[G] / (1 + c)`. -/
@[instance_reducible]
def minusGroupRingAlgebra (K G : Type*) [CommRing K] [CommGroup G] (c : G) :
    Algebra (MonoidAlgebra ℤ G) (minusGroupRing K G c) :=
  (minusGroupRingMap K G c).toAlgebra

/-! ### Smoothing modulus `𝔪_q`, covariant `Gal(H/F)`-action on `Cl^{q}(H)`, and contragredient dual -/

/-- The finite ideal `q 𝓞_H` in `𝓞 H` is nonzero. -/
theorem map_prime_ne_bot {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    Ideal.map (algebraMap (𝓞 F) (𝓞 H)) q.asIdeal ≠ ⊥ := by
  intro hbot
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot q.ne_bot
  have hmem : algebraMap (𝓞 F) (𝓞 H) x ∈ (⊥ : Ideal (𝓞 H)) :=
    hbot ▸ Ideal.mem_map_of_mem _ hx
  rw [Ideal.mem_bot] at hmem
  exact hx0 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (by simpa using hmem))

/-- The smoothing modulus `𝔪_q = (q 𝓞_H, ∅)` of `H`. When `q` is unramified in `H / F` and `H`
is CM (totally complex), `q 𝓞_H = ∏_{Q ∣ q} Q` is squarefree and `H` has no real places, so
`RayClassGroup (smoothingModulus F H q)` is canonically Dasgupta–Kakde's `Cl^{q}(H)`. -/
def smoothingModulus (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Modulus H where
  finitePart := Ideal.map (algebraMap (𝓞 F) (𝓞 H)) q.asIdeal
  finitePart_ne_bot := map_prime_ne_bot q
  infinitePart := ∅

private theorem map_ringOfIntegers_smoothingModulus {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
      (smoothingModulus F H q).finitePart = (smoothingModulus F H q).finitePart := by
  rw [smoothingModulus, Ideal.map_map]
  congr 1
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  change σ (algebraMap F H (x : F)) = algebraMap F H (x : F)
  exact σ.commutes (x : F)

private theorem valuation_ringEquiv_comap {H : Type} [Field H] [NumberField H]
    (e : H ≃+* H) (v : HeightOneSpectrum (𝓞 H)) (x : H) :
    (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).valuation H (e x) =
      v.valuation H x := by
  let eO := RingOfIntegers.mapRingEquiv e
  let w := HeightOneSpectrum.equivOfRingEquiv eO v
  have hw_asIdeal : w.asIdeal = Ideal.map eO v.asIdeal :=
    HeightOneSpectrum.asIdeal_equivOfRingEquiv eO v
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) x
  have he_div : e (algebraMap (𝓞 H) H a / algebraMap (𝓞 H) H b) =
      algebraMap (𝓞 H) H (eO a) / algebraMap (𝓞 H) H (eO b) := by
    rw [map_div₀]
    rfl
  rw [he_div, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_ringEquiv eO hw_asIdeal a,
      HeightOneSpectrum.intValuation_ringEquiv eO hw_asIdeal b]

/-- Covariant action of `σ : H ≃ₐ[F] H` on integral ideals of `H` prime to `q 𝓞_H`. -/
def mapIntegralIdealsPrimeTo {F H : Type} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    integralIdealsPrimeTo (smoothingModulus F H q) →*
      integralIdealsPrimeTo (smoothingModulus F H q) where
  toFun I :=
    let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    ⟨Ideal.map eO.toRingHom I.1, by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
      have hI := Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
      refine ⟨?_, fun v hv hdvd ↦ ?_⟩
      · intro hbot
        apply hI.1
        have hc := Ideal.comap_map_of_bijective eO.toRingHom eO.bijective (I := I.1)
        rw [← hc, hbot]
        exact Ideal.comap_bot_of_injective eO.toRingHom eO.injective
      · let v' := HeightOneSpectrum.equivOfRingEquiv eO.symm v
        have hv'_asIdeal : v'.asIdeal = Ideal.map eO.symm.toRingHom v.asIdeal :=
          HeightOneSpectrum.asIdeal_equivOfRingEquiv eO.symm v
        have hsymm : eO.symm = RingOfIntegers.mapRingEquiv σ⁻¹.toRingEquiv := by
          refine RingEquiv.ext fun x ↦ Subtype.ext ?_
          change σ.symm (x : H) = σ⁻¹ (x : H)
          rfl
        have hv'_dvd : v'.asIdeal ∣ (smoothingModulus F H q).finitePart := by
          obtain ⟨J, hJ⟩ := (Modulus.mem_support_iff _ v).mp hv
          rw [← map_ringOfIntegers_smoothingModulus q σ⁻¹, ← hsymm, hJ, Ideal.map_mul,
              ← hv'_asIdeal]
          exact dvd_mul_right _ _
        have hv'_mem : v' ∈ (smoothingModulus F H q).support :=
          (Modulus.mem_support_iff _ v').mpr hv'_dvd
        apply hI.2 v' hv'_mem
        obtain ⟨J, hJ⟩ := hdvd
        have hcomp : Ideal.map eO.symm.toRingHom (Ideal.map eO.toRingHom I.1) = I.1 := by
          rw [Ideal.map_map]
          have h1 : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id _ :=
            RingHom.ext fun x ↦ eO.symm_apply_apply x
          rw [h1, Ideal.map_id]
        rw [← hcomp, hJ, Ideal.map_mul, ← hv'_asIdeal]
        exact dvd_mul_right _ _⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top])
  map_mul' I J := Subtype.ext (Ideal.map_mul _ _ _)

private theorem isCongrOne_map_smoothingModulus {F H : Type} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H)
    {x : Hˣ} (hx : IsCongrOne (smoothingModulus F H q) x) :
    IsCongrOne (smoothingModulus F H q) (Units.map σ.toRingEquiv.toMonoidHom x) := by
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  rw [isCongrOne_iff]
  refine ⟨fun v hv ↦ ?_, fun w hw ↦ by simp [smoothingModulus] at hw⟩
  let v' := HeightOneSpectrum.equivOfRingEquiv eO.symm v
  have hv'_asIdeal : v'.asIdeal = Ideal.map eO.symm.toRingHom v.asIdeal :=
    HeightOneSpectrum.asIdeal_equivOfRingEquiv eO.symm v
  have hv'_eq : HeightOneSpectrum.equivOfRingEquiv eO v' = v := by
    apply HeightOneSpectrum.ext
    rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, hv'_asIdeal]
    change Ideal.map eO.toRingHom (Ideal.map eO.symm.toRingHom v.asIdeal) = v.asIdeal
    rw [Ideal.map_map]
    have h1 : eO.toRingHom.comp eO.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ eO.apply_symm_apply z
    rw [h1, Ideal.map_id]
  have hsymm : eO.symm = RingOfIntegers.mapRingEquiv σ⁻¹.toRingEquiv := by
    refine RingEquiv.ext fun y ↦ Subtype.ext ?_
    change σ.symm (y : H) = σ⁻¹ (y : H)
    rfl
  have hv'_dvd : v'.asIdeal ∣ (smoothingModulus F H q).finitePart := by
    obtain ⟨J, hJ⟩ := hv
    rw [← map_ringOfIntegers_smoothingModulus q σ⁻¹, ← hsymm, hJ, Ideal.map_mul, ← hv'_asIdeal]
    exact dvd_mul_right _ _
  have hexp_eq : (smoothingModulus F H q).exponent v = (smoothingModulus F H q).exponent v' := by
    apply le_antisymm
    · rw [← Modulus.pow_dvd_finitePart_iff_le_exponent]
      obtain ⟨J, hJ⟩ := (smoothingModulus F H q).pow_exponent_dvd_finitePart v
      rw [← map_ringOfIntegers_smoothingModulus q σ⁻¹, ← hsymm, hJ, Ideal.map_mul, Ideal.map_pow,
          ← hv'_asIdeal]
      exact dvd_mul_right _ _
    · rw [← Modulus.pow_dvd_finitePart_iff_le_exponent]
      obtain ⟨J, hJ⟩ := (smoothingModulus F H q).pow_exponent_dvd_finitePart v'
      have hvv' : Ideal.map eO.toRingHom v'.asIdeal = v.asIdeal := by
        change Ideal.map eO v'.asIdeal = v.asIdeal
        rw [← HeightOneSpectrum.asIdeal_equivOfRingEquiv eO v', hv'_eq]
      rw [← map_ringOfIntegers_smoothingModulus q σ, hJ, Ideal.map_mul, Ideal.map_pow, hvv']
      exact dvd_mul_right _ _
  have hval : v.valuation H ((Units.map σ.toRingEquiv.toMonoidHom x : H) - 1) =
      v'.valuation H ((x : H) - 1) := by
    have hsub : ((Units.map σ.toRingEquiv.toMonoidHom x : H) - 1) = σ.toRingEquiv ((x : H) - 1) := by
      simp
    rw [hsub, ← hv'_eq]
    exact valuation_ringEquiv_comap σ.toRingEquiv v' ((x : H) - 1)
  rw [hval, hexp_eq]
  exact hx.valuation_sub_one_le hv'_dvd

/-- Covariant action of `σ : H ≃ₐ[F] H` on `RayClassGroup (smoothingModulus F H q)`, sending
the class of an integral ideal `I` prime to `q 𝓞_H` to the class of `σ(I)`. -/
def rayClassAut {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    RayClassGroup (smoothingModulus F H q) →* RayClassGroup (smoothingModulus F H q) :=
  let 𝔪 := smoothingModulus F H q
  let locMap := integralIdealsAwayLocalizationMap H 𝔪.support
  let f : idealsPrimeTo 𝔪 →* RayClassGroup 𝔪 :=
    locMap.lift (g := (idealClass 𝔪).comp (mapIntegralIdealsPrimeTo q σ))
      (fun _ ↦ Group.isUnit _)
  rayClassLift f <| by
    intro I hI
    rw [MonoidHom.mem_ker]
    obtain ⟨x, hx, hxI⟩ := mem_ray_iff.mp hI
    obtain ⟨A, B, hAB⟩ := exists_integralIdealsAway_div 𝔪.support I
    have hfI : f I = idealClass 𝔪 (mapIntegralIdealsPrimeTo q σ A) /
        idealClass 𝔪 (mapIntegralIdealsPrimeTo q σ B) := by
      rw [hAB, map_div]
      have hA : f (integralIdealsAwayHom H 𝔪.support A) =
          idealClass 𝔪 (mapIntegralIdealsPrimeTo q σ A) := by
        rw [← integralIdealsAwayLocalizationMap_apply (K := H) 𝔪.support A]
        exact locMap.lift_eq (g := (idealClass 𝔪).comp (mapIntegralIdealsPrimeTo q σ))
          (fun _ ↦ Group.isUnit _) A
      have hB : f (integralIdealsAwayHom H 𝔪.support B) =
          idealClass 𝔪 (mapIntegralIdealsPrimeTo q σ B) := by
        rw [← integralIdealsAwayLocalizationMap_apply (K := H) 𝔪.support B]
        exact locMap.lift_eq (g := (idealClass 𝔪).comp (mapIntegralIdealsPrimeTo q σ))
          (fun _ ↦ Group.isUnit _) B
      rw [hA, hB]
    rw [hfI, idealClass_apply, idealClass_apply, ← map_div (rayClassMk 𝔪),
        rayClassMk_eq_one_iff, mem_ray_iff]
    refine ⟨Units.map σ.toRingEquiv.toMonoidHom x, isCongrOne_map_smoothingModulus q σ hx, ?_⟩
    have hAB_frac : ((A : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) =
        FractionalIdeal.spanSingleton (𝓞 H)⁰ (x : H) *
          ((B : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) := by
      have h1 := congrArg (fun u : (FractionalIdeal (𝓞 H)⁰ H)ˣ ↦ (u : FractionalIdeal (𝓞 H)⁰ H))
        (hxI.trans (congrArg Subtype.val hAB))
      simp only [coe_toPrincipalIdeal, Subgroup.coe_div, Units.val_div_eq_div_val,
        coe_integralIdealsAwayHom] at h1
      have hB0 : ((B : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) ≠ 0 := by
        simpa [FractionalIdeal.coeIdeal_eq_zero] using
          (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp B.2)).1
      rw [eq_div_iff hB0] at h1
      exact h1.symm
    apply Units.ext
    rw [Subgroup.coe_div, Units.val_div_eq_div_val, coe_toPrincipalIdeal,
        coe_integralIdealsAwayHom, coe_integralIdealsAwayHom]
    have hσB0 : (((mapIntegralIdealsPrimeTo q σ B : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 H)) :
        FractionalIdeal (𝓞 H)⁰ H) ≠ 0 := by
      simpa [FractionalIdeal.coeIdeal_eq_zero] using
        (Modulus.isCoprimeTo_iff.mp
          (Modulus.mem_integralIdealsPrimeTo.mp (mapIntegralIdealsPrimeTo q σ B).2)).1
    rw [eq_div_iff hσB0]
    let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    have hmem_map : ∀ (J : Ideal (𝓞 H)) (y : H),
        y ∈ ((Ideal.map eO.toRingHom J : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) ↔
          σ.symm y ∈ ((J : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) := by
      intro J y
      simp only [FractionalIdeal.mem_coeIdeal]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        refine ⟨b, hb, ?_⟩
        change algebraMap (𝓞 H) H b = σ.symm (σ (algebraMap (𝓞 H) H b))
        simp
      · rintro ⟨b, hb, hby⟩
        refine ⟨eO b, Ideal.mem_map_of_mem _ hb, ?_⟩
        change σ (algebraMap (𝓞 H) H b) = y
        exact (congrArg σ hby).trans (σ.apply_symm_apply y)
    have hsmul_iff : ∀ (u : Hˣ) (J : FractionalIdeal (𝓞 H)⁰ H) (y : H),
        y ∈ FractionalIdeal.spanSingleton (𝓞 H)⁰ (u : H) * J ↔ (u : H)⁻¹ * y ∈ J := by
      intro u J y
      constructor
      · intro hy
        have h1 : (u : H)⁻¹ * y ∈ FractionalIdeal.spanSingleton (𝓞 H)⁰ (u : H)⁻¹ *
            (FractionalIdeal.spanSingleton (𝓞 H)⁰ (u : H) * J) :=
          FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 H)⁰ _) hy
        rwa [← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (𝓞 H)⁰), inv_mul_cancel₀ u.ne_zero,
            map_one, one_mul] at h1
      · intro hy
        have h1 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 H)⁰ (u : H)) hy
        rwa [mul_inv_cancel_left₀ u.ne_zero] at h1
    ext y
    change y ∈ FractionalIdeal.spanSingleton (𝓞 H)⁰ (Units.map σ.toRingEquiv.toMonoidHom x : H) *
        ((Ideal.map eO.toRingHom B.1 : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H) ↔
      y ∈ ((Ideal.map eO.toRingHom A.1 : Ideal (𝓞 H)) : FractionalIdeal (𝓞 H)⁰ H)
    rw [hsmul_iff, hmem_map A.1 y, hmem_map B.1, hAB_frac, hsmul_iff]
    have hinv_eq : σ.symm ((Units.map σ.toRingEquiv.toMonoidHom x : H)⁻¹ * y) =
        (x : H)⁻¹ * σ.symm y := by
      rw [map_mul, map_inv₀]
      congr 2
      change σ.symm (σ (x : H)) = (x : H)
      exact σ.symm_apply_apply (x : H)
    rw [hinv_eq]

@[simp]
theorem rayClassAut_idealClass {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H)
    (I : integralIdealsPrimeTo (smoothingModulus F H q)) :
    rayClassAut q σ (idealClass (smoothingModulus F H q) I) =
      idealClass (smoothingModulus F H q) (mapIntegralIdealsPrimeTo q σ I) := by
  let 𝔪 := smoothingModulus F H q
  let locMap := integralIdealsAwayLocalizationMap H 𝔪.support
  rw [idealClass_apply, rayClassAut, rayClassLift_rayClassMk,
      ← integralIdealsAwayLocalizationMap_apply (K := H) 𝔪.support I]
  exact locMap.lift_eq (g := (idealClass 𝔪).comp (mapIntegralIdealsPrimeTo q σ))
    (fun _ ↦ Group.isUnit _) I

theorem rayClassAut_one {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    rayClassAut q (1 : H ≃ₐ[F] H) = MonoidHom.id _ := by
  let 𝔪 := smoothingModulus F H q
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔪 c
  obtain ⟨A, B, rfl⟩ := exists_integralIdealsAway_div 𝔪.support I
  simp only [map_div, ← idealClass_apply, MonoidHom.id_apply]
  rw [rayClassAut_idealClass, rayClassAut_idealClass]
  have h1 : ∀ J : integralIdealsPrimeTo 𝔪, mapIntegralIdealsPrimeTo q 1 J = J := fun J ↦ by
    apply Subtype.ext
    have he : (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom =
        RingHom.id (𝓞 H) := RingHom.ext fun x ↦ Subtype.ext rfl
    change Ideal.map _ J.1 = J.1
    rw [he, Ideal.map_id]
  rw [h1 A, h1 B]

theorem rayClassAut_mul {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ τ : H ≃ₐ[F] H) :
    rayClassAut q (σ * τ) = (rayClassAut q σ).comp (rayClassAut q τ) := by
  let 𝔪 := smoothingModulus F H q
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔪 c
  obtain ⟨A, B, rfl⟩ := exists_integralIdealsAway_div 𝔪.support I
  simp only [map_div, ← idealClass_apply, MonoidHom.comp_apply]
  rw [rayClassAut_idealClass, rayClassAut_idealClass, rayClassAut_idealClass,
      rayClassAut_idealClass, rayClassAut_idealClass, rayClassAut_idealClass]
  have hm : ∀ J : integralIdealsPrimeTo 𝔪,
      mapIntegralIdealsPrimeTo q (σ * τ) J =
        mapIntegralIdealsPrimeTo q σ (mapIntegralIdealsPrimeTo q τ J) := fun J ↦ by
    apply Subtype.ext
    change Ideal.map _ J.1 = Ideal.map _ (Ideal.map _ J.1)
    rw [Ideal.map_map]
    congr 1
  rw [hm A, hm B]

/-- Contragredient `Gal(H/F)`-representation on the Pontryagin dual
`Additive (RayClassGroup (smoothingModulus F H q)) →+ New.QZ`: `(σ • f)(x) = f(σ⁻¹ • x)`. -/
def rayDualRep (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) :
    Representation ℤ (H ≃ₐ[F] H)
      (Additive (RayClassGroup (smoothingModulus F H q)) →+ New.QZ) where
  toFun σ :=
    (AddMonoidHom.mk'
      (fun f : Additive (RayClassGroup (smoothingModulus F H q)) →+ New.QZ ↦
        f.comp (rayClassAut q σ⁻¹).toAdditive)
      (fun _ _ ↦ rfl)).toIntLinearMap
  map_one' := by
    apply LinearMap.ext; intro f; apply AddMonoidHom.ext; intro x
    show f (Additive.ofMul (rayClassAut q (1 : H ≃ₐ[F] H)⁻¹ (Additive.toMul x))) = f x
    rw [inv_one, rayClassAut_one, MonoidHom.id_apply]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext; intro f; apply AddMonoidHom.ext; intro x
    show f (Additive.ofMul (rayClassAut q (σ * τ)⁻¹ (Additive.toMul x))) =
      f (Additive.ofMul (rayClassAut q τ⁻¹ (rayClassAut q σ⁻¹ (Additive.toMul x))))
    rw [mul_inv_rev, rayClassAut_mul, MonoidHom.comp_apply]

/-- The contragredient Pontryagin dual `Cl^{q}(H)^∨` as a `ℤ[Gal(H/F)]`-module. -/
abbrev rayDualModule (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Type _ :=
  (rayDualRep F H q).asModule

/-- For any finite additive group `A`, `A →+ New.QZ` is finite. -/
private theorem finite_addMonoidHom_QZ {A : Type*} [AddCommGroup A] [Finite A] :
    Finite (A →+ New.QZ) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let n : ℕ := Fintype.card A
  have hn : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨hn.ne'⟩
  have hfin_tor : Finite {y : New.QZ // n • y = 0} := by
    refine Finite.of_injective (f := fun y : {y : New.QZ // n • y = 0} ↦
        (Int.toNat (⌊(n : ℚ) * New.QZ.fracRep y.1⌋) : ZMod n)) ?_
    intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    apply Subtype.ext
    change y₁ = y₂
    have hmul_int : ∀ y : New.QZ, n • y = 0 →
        ∃ k : ℕ, k < n ∧ New.QZ.fracRep y = (k : ℚ) / (n : ℚ) := by
      intro y hy
      have hny : New.QZ.mk ((n : ℚ) * New.QZ.fracRep y) = 0 := by
        rw [← nsmul_eq_mul, map_nsmul, New.QZ.mk_fracRep, hy]
      have hmem : (n : ℚ) * New.QZ.fracRep y ∈ AddSubgroup.zmultiples (1 : ℚ) :=
        (QuotientAddGroup.eq_zero_iff _).mp hny
      rw [AddSubgroup.mem_zmultiples_iff] at hmem
      obtain ⟨m, hm⟩ := hmem
      have h0 : (0 : ℚ) ≤ New.QZ.fracRep y := (y.equivIco 1 0).2.1
      have h1 : New.QZ.fracRep y < 1 := by
        change ((y.equivIco 1 0 : Set.Ico (0 : ℚ) (0 + 1)) : ℚ) < 1
        have hlt := (y.equivIco 1 0).2.2
        linarith
      have hmn : (m : ℚ) = (n : ℚ) * New.QZ.fracRep y := by simpa [zsmul_eq_mul] using hm
      have hm0 : 0 ≤ m := by
        have : (0 : ℚ) ≤ m := by rw [hmn]; positivity
        exact_mod_cast this
      have hmlt : m < n := by
        have : (m : ℚ) < (n : ℚ) := by
          rw [hmn]
          nlinarith [show (0 : ℚ) < n by exact_mod_cast hn]
        exact_mod_cast this
      refine ⟨m.toNat, by omega, ?_⟩
      have hm_nat : (m.toNat : ℚ) = (m : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hm0
      rw [hm_nat, hmn, mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne')]
    obtain ⟨k₁, hk₁, hf₁⟩ := hmul_int y₁ hy₁
    obtain ⟨k₂, hk₂, hf₂⟩ := hmul_int y₂ hy₂
    have hfloor : ∀ (y : New.QZ) (k : ℕ), New.QZ.fracRep y = (k : ℚ) / (n : ℚ) →
        Int.toNat (⌊(n : ℚ) * New.QZ.fracRep y⌋) = k := by
      intro y k hfk
      rw [hfk, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
      simp [Int.floor_natCast]
    dsimp only at heq
    rw [hfloor y₁ k₁ hf₁, hfloor y₂ k₂ hf₂] at heq
    have hk_eq : k₁ = k₂ := by
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at this
    have hfrac_eq : New.QZ.fracRep y₁ = New.QZ.fracRep y₂ := by rw [hf₁, hf₂, hk_eq]
    rw [← New.QZ.mk_fracRep y₁, ← New.QZ.mk_fracRep y₂, hfrac_eq]
  refine Finite.of_injective (f := fun f : A →+ New.QZ ↦
      fun a : A ↦ (⟨f a, by rw [← map_nsmul, card_nsmul_eq_zero, map_zero]⟩ :
        {y : New.QZ // n • y = 0})) ?_
  intro f₁ f₂ h
  ext a
  exact congrArg Subtype.val (congrFun h a)

instance instFiniteRayDualModule (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    Finite (rayDualModule F H q) := by
  change Finite (Additive (RayClassGroup (smoothingModulus F H q)) →+ New.QZ)
  exact finite_addMonoidHom_QZ

instance instModuleFiniteRayDualModule (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    Module.Finite (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (rayDualModule F H q) :=
  Module.Finite.of_finite

end Lib.BrumerStark
