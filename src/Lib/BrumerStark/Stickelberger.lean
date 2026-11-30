module

public import Lib.BrumerStark.AxiomDefs
public import Lib.LFunctions.Factorization
public import Lib.LFunctions.Hecke
public import Lib.BrumerStark.IwasawaStickelberger
public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.Algebra.Module.CharacterModule
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# The smoothed `L`-value `smoothedHeckeLZero` and Galois action on places

* `Lib.BrumerStark.galCharToHecke`: canonical finite-order Hecke character of `F` attached to a
  Galois character `χ : Gal(H/F) →* ℂˣ` via TauCeti's global Artin map `ideleClassArtinMap F H`
  (arithmetic Frobenius normalization).
* `Lib.BrumerStark.smoothedHeckeLZero`: the `(S, {q})`-smoothed Hecke `L`-value `L_{S,{q}}(χ, 0)`
  built from `New.Tower.heckeLContinued`.
* `Lib.BrumerStark.isSmoothedLValueAtZero_smoothedHeckeLZero`: `smoothedHeckeLZero F H S q χ`
  satisfies the Mathlib-only characterization `IsSmoothedLValueAtZero` of `L_{S,{q}}(χ, 0)` used in
  the axioms of `Lib.Unformalized`, when `S` contains the primes ramified in `H / F` and `q ∉ S`.
* `Lib.BrumerStark.actPlace` and `Lib.BrumerStark.placeOrd`: covariant Galois action on
  `HeightOneSpectrum (𝓞 H)` and integer valuation order (`ord_w(π) = +1`).

The definitions in the statements of the axioms are in `Lib.BrumerStark.AxiomDefs`.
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

/-! ### Place action and valuation order -/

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

/-! ### `smoothedHeckeLZero` is the smoothed `L`-value of `IsSmoothedLValueAtZero` -/

/-- At a prime `v` of `F` unramified in `H`, the Euler coefficient of `galCharToHecke F H χ` is
`χ` of the Artin symbol of the prime idele class at `v`. -/
theorem coeff_galCharToHecke_of_isUnramifiedIn {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H] (χ : (H ≃ₐ[F] H) →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 F)) (hv : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    (New.Tower.toAlpogeHecke (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ)).coeff
        v.asIdeal = (χ (ideleClassArtinMap F H (primeIdeleClass F v)) : ℂ) := by
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQlo
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := hv w.asIdeal hQp hQlo
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hσ : IsArithFrobAt (𝓞 F) (ideleClassArtinMap F H (primeIdeleClass F v)) w.asIdeal :=
    ideleClassArtinMap_isArithFrobAt H v w.asIdeal
  have hI : w.asIdeal.inertia (H ≃ₐ[F] H) ≤ χ.ker := by
    have hcard : Nat.card (w.asIdeal.inertia (H ≃ₐ[F] H)) = 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal,
        Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (H ≃ₐ[F] H),
        Ideal.ramificationIdx_eq_one_iff.mpr ‹_›]
    rw [Subgroup.card_eq_one.mp hcard]
    exact bot_le
  have h := New.Tower.galCharToHecke_coeff_eq χ v w hσ
  simp only [hI, ↓reduceIte] at h
  have heq : galCharToHecke F H χ = New.Tower.galCharToHecke F H χ := by
    ext c
    rw [New.Tower.galCharToHecke_apply]
    rfl
  have key : ∀ (ψ : NumberField.HeckeCharacter (𝓞 F) F) (hψ : HeckeCharacterIsFiniteOrder ψ),
      ψ = New.Tower.galCharToHecke F H χ →
        (New.Tower.toAlpogeHecke ψ hψ).coeff v.asIdeal =
          (χ (ideleClassArtinMap F H (primeIdeleClass F v)) : ℂ) := by
    rintro ψ hψ rfl
    exact h
  exact key _ _ heq

/-- **`smoothedHeckeLZero` is `L_{S,{q}}(χ, 0)`.** If `S` contains the primes of `F` ramified in
`H` and `q ∉ S`, then `smoothedHeckeLZero F H S q χ` satisfies `IsSmoothedLValueAtZero`, with
`frob v` the Artin symbol of the prime idele class at `v` and
`L s = heckeLContinued s · ∏_{v ∈ S} (1 - χ(v) Nv^{-s})`. -/
theorem isSmoothedLValueAtZero_smoothedHeckeLZero (F H : Type) [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (q : HeightOneSpectrum (𝓞 F))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hqS : q ∉ S) (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    IsSmoothedLValueAtZero F H S q χ (smoothedHeckeLZero F H S q χ) := by
  classical
  let hχ := galCharToHecke F H χ
  let hfin := galCharToHecke_isFiniteOrder F H χ
  let χH := New.Tower.toAlpogeHecke hχ hfin
  let a : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦ χH.coeff v.asIdeal
  let frob : HeightOneSpectrum (𝓞 F) → (H ≃ₐ[F] H) := fun v ↦
    ideleClassArtinMap F H (primeIdeleClass F v)
  have ha : ∀ v ∉ S, a v = (χ (frob v) : ℂ) := fun v hv ↦
    coeff_galCharToHecke_of_isUnramifiedIn χ v (hS_ram v hv)
  have hN1 : ∀ v : HeightOneSpectrum (𝓞 F), 1 < Ideal.absNorm v.asIdeal := fun v ↦ by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  let E : HeightOneSpectrum (𝓞 F) → ℂ → ℂ := fun v s ↦
    1 - a v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  let L : ℂ → ℂ := fun s ↦ New.Tower.heckeLContinued hχ hfin s * ∏ v ∈ S, E v s
  refine ⟨frob, L, fun v hv Q _ _ x ↦ ?_, fun s hs ↦ ?_, ?_, ?_⟩
  · have : Algebra.IsUnramifiedAt (𝓞 F) Q := hS_ram v hv Q ‹_› ‹_›
    have hFrob : IsArithFrobAt (𝓞 F) (frob v) Q := ideleClassArtinMap_isArithFrobAt H v Q
    have hx : (frob v) • x - x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ∈ Q := hFrob x
    have hsmul : (frob v) • x = RingOfIntegers.mapRingEquiv (frob v).toRingEquiv x :=
      RingOfIntegers.coe_injective (NumberField.algebraMap_smul_eq_apply (frob v) x)
    have hcard : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm v.asIdeal := by
      rw [← ‹Q.LiesOver v.asIdeal›.over, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rwa [hsmul, hcard] at hx
  · have hP : HasProd (fun v ↦ (E v s)⁻¹) (New.Tower.heckeLContinued hχ hfin s) := by
      have h := χH.LFunction_hasProd_all hs
      rwa [← χH.continuedLFunction_eq hs] at h
    have hE : ∀ v, E v s ≠ 0 := fun v h0 ↦ by
      have hx : a v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 := by
        linear_combination -h0
      have hNs : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
        have hpos : 0 < Ideal.absNorm v.asIdeal := by have := hN1 v; omega
        rw [Complex.norm_natCast_cpow_of_pos hpos]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hN1 v)
          (by rw [Complex.neg_re]; linarith)
      have hlt : ‖a v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul]
        calc ‖a v‖ * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖
            ≤ 1 * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ :=
              mul_le_mul_of_nonneg_right (χH.norm_coeff_le _) (norm_nonneg _)
          _ < 1 := by rwa [one_mul]
      rw [hx, norm_one] at hlt
      exact lt_irrefl _ hlt
    have hF : HasProd (fun v ↦ if v ∈ S then E v s else 1) (∏ v ∈ S, E v s) := by
      have h : HasProd (fun v ↦ if v ∈ S then E v s else 1)
          (∏ v ∈ S, if v ∈ S then E v s else 1) :=
        hasProd_prod_of_ne_finset_one fun v hv ↦ by simp [hv]
      rwa [Finset.prod_congr rfl (g := fun v ↦ E v s) fun v hv ↦ by simp [hv]] at h
    refine (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S})
      (f := fun v ↦ (1 - (χ (frob v) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)).mpr ?_
    convert hP.mul hF using 1
    funext v
    by_cases hv : v ∈ S
    · simp [Set.mulIndicator, hv, inv_mul_cancel₀ (hE v)]
    · simp [Set.mulIndicator, hv, E, ha v hv]
  · refine (New.Tower.heckeLContinued_differentiableOn hχ hfin).mul
      (DifferentiableOn.fun_finsetProd fun v _ ↦ Differentiable.differentiableOn ?_)
    have hN0 : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
      have := hN1 v
      exact_mod_cast (show Ideal.absNorm v.asIdeal ≠ 0 by omega)
    exact (differentiable_const _).sub
      ((differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl hN0)))
  · have hq : a q = (χ (frob q) : ℂ) := ha q hqS
    simp only [a, χH, New.Tower.alpogeCoeff_asIdeal_eq] at hq
    simp only [L, E, a, χH, New.Tower.alpogeCoeff_asIdeal_eq, neg_zero, Complex.cpow_zero,
      mul_one, smoothedHeckeLZero, hχ]
    rw [← hq]
    ring

/-! ### Tau Ceti smoothing modulus `𝔪_q`, ray class group action, and bridge to `RayClassMonoid` -/

/-- The smoothing modulus `𝔪_q = (q 𝓞_H, ∅)` of `H`. When `q` is unramified in `H / F` and `H`
is CM (totally complex), `q 𝓞_H = ∏_{Q ∣ q} Q` is squarefree and `H` has no real places, so
`RayClassGroup (smoothingModulus F H q)` is canonically Dasgupta–Kakde's `Cl^{q}(H)`. -/
def smoothingModulus (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Modulus H where
  finitePart := rayIdeal F H q
  finitePart_ne_bot := Ideal.map_ne_bot_of_ne_bot q.ne_bot
  infinitePart := ∅

private theorem map_ringOfIntegers_smoothingModulus {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
      (smoothingModulus F H q).finitePart = (smoothingModulus F H q).finitePart := by
  dsimp only [smoothingModulus, rayIdeal]
  rw [Ideal.map_map]
  congr 1
  exact RingHom.ext fun x ↦ Subtype.ext (σ.commutes (x : F))

/-- Covariant action of `σ : H ≃ₐ[F] H` on integral ideals of `H` prime to `q 𝓞_H`. -/
def mapIntegralIdealsPrimeTo {F H : Type} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    integralIdealsPrimeTo (smoothingModulus F H q) →*
      integralIdealsPrimeTo (smoothingModulus F H q) where
  toFun I :=
    let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    ⟨Ideal.map eO.toRingHom I.1, by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      obtain ⟨hI_ne, hI_sup⟩ :=
        Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
      refine ⟨mt (Ideal.map_eq_bot_iff_of_injective eO.injective).mp hI_ne, ?_⟩
      rw [← map_ringOfIntegers_smoothingModulus q σ, ← Ideal.map_sup, hI_sup, Ideal.map_top]⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top])
  map_mul' I J := Subtype.ext (Ideal.map_mul _ _ _)

/-- Covariant action of `σ : H ≃ₐ[F] H` on `RayClassGroup (smoothingModulus F H q)`, sending
the class of an integral ideal `I` prime to `q 𝓞_H` to the class of `σ(I)`. -/
def rayClassAut {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    RayClassGroup (smoothingModulus F H q) →* RayClassGroup (smoothingModulus F H q) :=
  let 𝔪 := smoothingModulus F H q
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  idealClassLift ((idealClass 𝔪).comp (mapIntegralIdealsPrimeTo q σ)) fun J hJ ↦ by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
    rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    refine ⟨eO α, ?_, fun w hw ↦ by simp [𝔪, smoothingModulus] at hw, ?_⟩
    · rw [← map_one eO, ← map_sub, ← map_ringOfIntegers_smoothingModulus q σ]
      exact Ideal.mem_map_of_mem eO.toRingHom hα1
    · change Ideal.map eO.toRingHom (J : Ideal (𝓞 H)) = Ideal.span {eO α}
      rw [hspan, Ideal.map_span, Set.image_singleton]
      rfl

@[simp]
theorem rayClassAut_idealClass {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H)
    (I : integralIdealsPrimeTo (smoothingModulus F H q)) :
    rayClassAut q σ (idealClass (smoothingModulus F H q) I) =
      idealClass (smoothingModulus F H q) (mapIntegralIdealsPrimeTo q σ I) :=
  idealClassLift_idealClass _ _ I

theorem rayClassAut_one {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    rayClassAut q (1 : H ≃ₐ[F] H) = MonoidHom.id _ :=
  RayClassGroup.hom_ext <| MonoidHom.ext fun J ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, rayClassAut_idealClass]
    congr 1
    apply Subtype.ext
    change Ideal.map (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom J.1 = J.1
    rw [show (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom =
        RingHom.id (𝓞 H) from RingHom.ext fun _ ↦ Subtype.ext rfl, Ideal.map_id]

theorem rayClassAut_mul {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ τ : H ≃ₐ[F] H) :
    rayClassAut q (σ * τ) = (rayClassAut q σ).comp (rayClassAut q τ) :=
  RayClassGroup.hom_ext <| MonoidHom.ext fun J ↦ by
    simp only [MonoidHom.comp_apply, rayClassAut_idealClass]
    congr 1
    apply Subtype.ext
    change Ideal.map _ J.1 = Ideal.map _ (Ideal.map _ J.1)
    rw [Ideal.map_map]
    congr 1

/-- Contragredient `Gal(H/F)`-representation on the Pontryagin dual of Tau Ceti's
`RayClassGroup (smoothingModulus F H q)`: `(σ • f)(x) = f(σ⁻¹ • x)`. -/
def tauCetiRayDualRep (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) :
    Representation ℤ (H ≃ₐ[F] H)
      (Additive (RayClassGroup (smoothingModulus F H q)) →+ AddCircle (1 : ℚ)) where
  toFun σ :=
    (AddMonoidHom.mk'
      (fun f : Additive (RayClassGroup (smoothingModulus F H q)) →+ AddCircle (1 : ℚ) ↦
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

/-- The contragredient Pontryagin dual of Tau Ceti's `RayClassGroup (smoothingModulus F H q)`
as a `ℤ[Gal(H/F)]`-module. -/
abbrev tauCetiRayDualModule (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Type _ :=
  (tauCetiRayDualRep F H q).asModule

instance instFiniteTauCetiRayDualModule (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    Finite (tauCetiRayDualModule F H q) :=
  inferInstanceAs
    (Finite (Additive (RayClassGroup (smoothingModulus F H q)) →+ AddCircle (1 : ℚ)))

instance instModuleFiniteTauCetiRayDualModule (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    Module.Finite (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (tauCetiRayDualModule F H q) :=
  Module.Finite.of_finite

theorem rayIdeal_ne_top (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : rayIdeal F H q ≠ ⊤ := by
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 H)))
  intro htop
  have hle : rayIdeal F H q ≤ Q := Ideal.map_le_iff_le_comap.mpr hQlo.over.le
  exact hQp.ne_top (top_le_iff.mp (htop ▸ hle))

theorem span_mem_integralIdealsPrimeTo_of_sub_one_mem {F H : Type} [Field F]
    [NumberField F] [Field H] [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F))
    {a : 𝓞 H} (ha : a - 1 ∈ rayIdeal F H q) :
    Ideal.span {a} ∈ integralIdealsPrimeTo (smoothingModulus F H q) := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  refine ⟨?_, ?_⟩
  · intro hbot
    have ha0 : a = 0 := by simpa using hbot
    rw [ha0, zero_sub] at ha
    have h1 : (1 : 𝓞 H) ∈ rayIdeal F H q := by simpa using (rayIdeal F H q).neg_mem ha
    exact rayIdeal_ne_top F H q ((Ideal.eq_top_iff_one _).mpr h1)
  · rw [Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 H) = a + -(a - 1) := by ring
    rw [h1]
    exact Submodule.add_mem_sup (Ideal.subset_span rfl) ((rayIdeal F H q).neg_mem ha)

/-- Canonical `MulEquiv` between the pure-Mathlib `integralIdealsPrimeToRay F H q` and Tau Ceti's
`integralIdealsPrimeTo (smoothingModulus F H q)`. -/
def integralIdealsPrimeToRayEquiv (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    integralIdealsPrimeToRay F H q ≃* integralIdealsPrimeTo (smoothingModulus F H q) where
  toFun J := ⟨J.1, by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    have hsup : J.1 ⊔ rayIdeal F H q = ⊤ := J.2
    refine ⟨fun hbot ↦ rayIdeal_ne_top F H q ?_, hsup⟩
    simpa [hbot] using hsup⟩
  invFun J := ⟨J.1, (Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp J.2)).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- Canonical `MulEquiv` identifying the pure-Mathlib `RayClassMonoid F H q` with Tau Ceti's
`RayClassGroup (smoothingModulus F H q)`. -/
def rayClassMonoidEquivRayClassGroup (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    RayClassMonoid F H q ≃* RayClassGroup (smoothingModulus F H q) := by
  let 𝔪 := smoothingModulus F H q
  let eSub := integralIdealsPrimeToRayEquiv F H q
  let φ : RayClassMonoid F H q →* RayClassGroup 𝔪 :=
    (rayClassCon F H q).lift ((idealClass 𝔪).comp eSub.toMonoidHom) fun {J₁ J₂} ⟨a, b, ha, hb, h⟩ ↦ by
      change idealClass 𝔪 (eSub J₁) = idealClass 𝔪 (eSub J₂)
      let Ia : integralIdealsPrimeTo 𝔪 :=
        ⟨Ideal.span {a}, span_mem_integralIdealsPrimeTo_of_sub_one_mem q ha⟩
      let Ib : integralIdealsPrimeTo 𝔪 :=
        ⟨Ideal.span {b}, span_mem_integralIdealsPrimeTo_of_sub_one_mem q hb⟩
      have hIa : idealClass 𝔪 Ia = 1 :=
        (idealClass_eq_one_iff_exists_generator Ia).mpr
          ⟨a, ha, fun _ hw ↦ by simp [𝔪, smoothingModulus] at hw, rfl⟩
      have hIb : idealClass 𝔪 Ib = 1 :=
        (idealClass_eq_one_iff_exists_generator Ib).mpr
          ⟨b, hb, fun _ hw ↦ by simp [𝔪, smoothingModulus] at hw, rfl⟩
      have hmul : Ia * eSub J₁ = Ib * eSub J₂ := Subtype.ext h
      have hcl := congrArg (idealClass 𝔪) hmul
      simpa only [map_mul, hIa, hIb, one_mul] using hcl
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    obtain ⟨J₁, rfl⟩ := Con.mk'_surjective x₁
    obtain ⟨J₂, rfl⟩ := Con.mk'_surjective x₂
    have hcl : idealClass 𝔪 (eSub J₁) = idealClass 𝔪 (eSub J₂) := hx
    obtain ⟨K, b, u, hub, hu, hJ₁K⟩ := exists_isCongrOne_span_eq_mul (eSub J₁)
    have hb : b - 1 ∈ rayIdeal F H q := sub_one_mem_of_isCongrOne hub hu
    have hinv₁ : idealClass 𝔪 (eSub J₁) * idealClass 𝔪 K = 1 :=
      idealClass_mul_eq_one_of_span_eq_mul hub hu hJ₁K
    have hJ₂K1 : idealClass 𝔪 (eSub J₂ * K) = 1 := by
      rw [map_mul, ← hcl, hinv₁]
    obtain ⟨a, ha, -, hJ₂K⟩ := (idealClass_eq_one_iff_exists_generator (eSub J₂ * K)).mp hJ₂K1
    refine (rayClassCon F H q).eq.mpr ⟨a, b, ha, hb, ?_⟩
    have h1 : Ideal.span {b} = J₁.1 * K.1 := hJ₁K
    have h2 : J₂.1 * K.1 = Ideal.span {a} := hJ₂K
    rw [← h2, h1]
    ac_rfl
  · intro c
    obtain ⟨I, rfl⟩ := idealClass_surjective 𝔪 c
    exact ⟨(rayClassCon F H q).mk' (eSub.symm I), by
      change idealClass 𝔪 (eSub (eSub.symm I)) = idealClass 𝔪 I
      rw [eSub.apply_symm_apply]⟩

@[simp]
theorem rayClassMonoidEquivRayClassGroup_mk (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F))
    (J : integralIdealsPrimeToRay F H q) :
    rayClassMonoidEquivRayClassGroup F H q ((rayClassCon F H q).mk' J) =
      idealClass (smoothingModulus F H q) (integralIdealsPrimeToRayEquiv F H q J) :=
  rfl

/-- `rayClassMonoidEquivRayClassGroup` is `Gal(H/F)`-equivariant. -/
theorem rayClassMonoidEquivRayClassGroup_aut (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H)
    (x : RayClassMonoid F H q) :
    rayClassMonoidEquivRayClassGroup F H q (rayClassMonoidAut q σ x) =
      rayClassAut q σ (rayClassMonoidEquivRayClassGroup F H q x) := by
  obtain ⟨J, rfl⟩ := Con.mk'_surjective x
  rw [rayClassMonoidAut_mk, rayClassMonoidEquivRayClassGroup_mk,
    rayClassMonoidEquivRayClassGroup_mk, rayClassAut_idealClass]
  rfl

/-- Canonical `ℤ[Gal(H/F)]`-linear equivalence identifying the pure-Mathlib `rayDualModule F H q`
with Tau Ceti's `tauCetiRayDualModule F H q`. -/
def rayDualModuleEquivTauCeti (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    rayDualModule F H q ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModule F H q := by
  let e : RayClassMonoid F H q ≃* RayClassGroup (smoothingModulus F H q) :=
    rayClassMonoidEquivRayClassGroup F H q
  let e₁ := (rayDualRep F H q).asModuleEquiv
  let e₂ := (tauCetiRayDualRep F H q).asModuleEquiv
  have he_symm_aut : ∀ (σ : H ≃ₐ[F] H) (y : RayClassGroup (smoothingModulus F H q)),
      e.symm (rayClassAut q σ y) = rayClassMonoidAut q σ (e.symm y) := fun σ y ↦ by
    apply e.injective
    rw [e.apply_symm_apply, rayClassMonoidEquivRayClassGroup_aut, e.apply_symm_apply]
  refine
    { toFun := fun v ↦ e₂.symm ((e₁ v).comp e.symm.toAdditive.toAddMonoidHom)
      invFun := fun w ↦ e₁.symm ((e₂ w).comp e.toAdditive.toAddMonoidHom)
      left_inv := fun v ↦ e₁.injective <| by
        rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
        apply AddMonoidHom.ext; intro x
        exact congrArg (e₁ v) (e.symm_apply_apply (Additive.toMul x))
      right_inv := fun w ↦ e₂.injective <| by
        rw [e₂.apply_symm_apply, e₁.apply_symm_apply]
        apply AddMonoidHom.ext; intro y
        exact congrArg (e₂ w) (e.apply_symm_apply (Additive.toMul y))
      map_add' := fun v₁ v₂ ↦ e₂.injective <| by
        simp only [map_add, e₂.apply_symm_apply]
        rfl
      map_smul' := fun z v ↦ by
        simp only [RingHom.id_apply]
        induction z using MonoidAlgebra.induction_on with
        | of σ =>
          rw [MonoidAlgebra.of_apply]
          apply e₂.injective
          rw [e₂.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            Representation.asModuleEquiv_map_smul, e₂.apply_symm_apply]
          apply AddMonoidHom.ext; intro y
          change ((rayDualRep F H q).asAlgebraHom (MonoidAlgebra.single σ 1) (e₁ v))
              (Additive.ofMul (e.symm (Additive.toMul y))) =
            ((tauCetiRayDualRep F H q).asAlgebraHom (MonoidAlgebra.single σ 1)
              ((e₁ v).comp e.symm.toAdditive.toAddMonoidHom)) y
          simp only [Representation.asAlgebraHom_single, one_smul, rayDualRep, tauCetiRayDualRep]
          exact congrArg (fun u ↦ e₁ v (Additive.ofMul u)) (he_symm_aut σ⁻¹ (Additive.toMul y)).symm
        | add z₁ z₂ h₁ h₂ =>
          rw [add_smul, add_smul]
          apply e₂.injective
          rw [e₂.apply_symm_apply, map_add, map_add, ← h₁, ← h₂, e₂.apply_symm_apply,
            e₂.apply_symm_apply]
          rfl
        | smul n z hz =>
          rw [smul_assoc, smul_assoc]
          apply e₂.injective
          rw [e₂.apply_symm_apply, map_zsmul, map_zsmul, ← hz, e₂.apply_symm_apply]
          rfl }

end Lib.BrumerStark
