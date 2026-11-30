module

public import Lib.DeligneRibet.Bridge
public import Lib.DeligneRibet.PadicLFunction.ShintaniCongruence
public import Lib.BrumerStark.IwasawaStickelberger
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Roots
import TauCeti.RingTheory.DedekindDomain.Ideal.Congruence
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates

/-!
# Galois, Ray-Class, and `S`-Depleted Hecke `L`-Function Bridge

Connects the abelian restricted-ramification Galois group `abGaloisGroupS K S` and its cyclotomic
character `abGalS_cycCharacter K S 2` to full-real ray class groups `RayClassGroup 𝔪`, canonical
ray-class partial-zeta values `rayZetaValMod`, and `sDepletedHeckeL` for arbitrary finite-order
abelian Hecke characters `galHeckeCharOfAbSub K L ψ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain
open Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
  TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.RestrictedRamification
open Lib.Iwasawa (abGaloisGroupS)
open scoped nonZeroDivisors NumberField BigOperators AdicCompletionExtension commutatorElement

namespace Lib.DeligneRibet.PadicLFunction

/-! ### Section 1: Full-real moduli and `idealClass ↔ RayRel` -/

/-- A modulus `𝔪` is full-real when its infinite part contains every real place of `K`. -/
def IsFullRealModulus {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) : Prop :=
  ∀ (w : InfinitePlace K) (hw : w.IsReal), (⟨w, hw⟩ : {w : InfinitePlace K // w.IsReal}) ∈ 𝔪.infinitePart

/-- Canonical full-real modulus with finite part `𝔣`. -/
def fullRealModulus {K : Type} [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) : Modulus K :=
  ⟨𝔣, h𝔣, (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset⟩

theorem isFullRealModulus_fullRealModulus {K : Type} [Field K] [NumberField K]
    (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) :
    IsFullRealModulus (fullRealModulus 𝔣 h𝔣) :=
  fun w hw ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ (⟨w, hw⟩ : {w : InfinitePlace K // w.IsReal}))

theorem coprimeTo_iff_mem_integralIdealsPrimeTo {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) {I : Ideal (𝓞 K)} :
    CoprimeTo K 𝔪.finitePart I ↔ I ∈ integralIdealsPrimeTo 𝔪 := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  rfl

/-- For a full-real modulus `𝔪`, two integral ideals prime to `𝔪` have the same ray class iff
they are related by `RayRel K 𝔪.finitePart`. -/
theorem idealClass_eq_iff_rayRel {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) (hreal : IsFullRealModulus 𝔪)
    {I J : integralIdealsPrimeTo 𝔪} :
    idealClass 𝔪 I = idealClass 𝔪 J ↔ RayRel K 𝔪.finitePart I.1 J.1 := by
  constructor
  · intro heq
    have hmem : NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support I *
        (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support J)⁻¹ ∈ ray 𝔪 := by
      rw [← rayClassMk_eq_one_iff, map_mul, map_inv, ← idealClass_apply, ← idealClass_apply]
      exact mul_inv_eq_one.mpr heq
    obtain ⟨x, hx_congr, hx_eq⟩ := mem_ray_iff.mp hmem
    have hJcop : CoprimeTo K 𝔪.finitePart J.1 :=
      (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr J.2
    have hfrac : (I.1 : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * (J.1 : FractionalIdeal (𝓞 K)⁰ K) := by
      have h1 := congrArg Units.val hx_eq
      rw [coe_toPrincipalIdeal, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
        Units.val_inv_eq_inv_val,
        TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
        TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom] at h1
      have hJ_ne : (J.1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
        rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
        exact hJcop.1
      calc (I.1 : FractionalIdeal (𝓞 K)⁰ K)
          = ((I.1 : FractionalIdeal (𝓞 K)⁰ K) * (J.1 : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
              (J.1 : FractionalIdeal (𝓞 K)⁰ K) := (inv_mul_cancel_right₀ hJ_ne _).symm
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * (J.1 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [h1]
    obtain ⟨𝔟, x₀, _h𝔟, hx₀0, hx₀1, hx₀pos, hJ𝔟⟩ := exists_complement 𝔪.finitePart_ne_bot hJcop
    have hI𝔟 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x : K) * (x₀ : K)) =
        ((I.1 * 𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x : K) * (x₀ : K))
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (x₀ : K) := by rw [map_mul]
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) *
            ((Ideal.span {x₀} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [FractionalIdeal.coeIdeal_span_singleton]
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) *
            ((J.1 : FractionalIdeal (𝓞 K)⁰ K) * (𝔟 : FractionalIdeal (𝓞 K)⁰ K)) := by
            rw [← hJ𝔟, FractionalIdeal.coeIdeal_mul]
        _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) * (J.1 : FractionalIdeal (𝓞 K)⁰ K)) *
            (𝔟 : FractionalIdeal (𝓞 K)⁰ K) := by ring
        _ = (I.1 : FractionalIdeal (𝓞 K)⁰ K) * (𝔟 : FractionalIdeal (𝓞 K)⁰ K) := by rw [← hfrac]
        _ = ((I.1 * 𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [← FractionalIdeal.coeIdeal_mul]
    have hmem_sp : (x : K) * (x₀ : K) ∈ ((I.1 * 𝔟 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← hI𝔟]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨ξ, -, hξ_eq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hmem_sp
    have hx₀K : (x₀ : K) ≠ 0 := by exact_mod_cast hx₀0
    let ux₀ : Kˣ := Units.mk0 (x₀ : K) hx₀K
    have hux₀_mem : ux₀ ∈ Ideal.congruenceSubgroup 𝔪.finitePart K 𝔪.finitePart_ne_bot :=
      (Ideal.mem_congruenceSubgroup_iff_sub_one_mem (m := 𝔪.finitePart)
        (hm := 𝔪.finitePart_ne_bot) (a := x₀) rfl).mpr hx₀1
    have hx_mem : x ∈ Ideal.congruenceSubgroup 𝔪.finitePart K 𝔪.finitePart_ne_bot :=
      (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp hx_congr).1
    have hξ0 : ξ ≠ 0 := by
      intro h0
      have := mul_ne_zero x.ne_zero hx₀K
      rw [← hξ_eq, h0, map_zero] at this
      exact this rfl
    let uξ : Kˣ := Units.mk0 (algebraMap (𝓞 K) K ξ)
      (mt (fun h ↦ RingOfIntegers.coe_injective (h.trans (map_zero _).symm)) hξ0)
    have huξ_eq : uξ = x * ux₀ := Units.ext (by simp [uξ, ux₀, hξ_eq])
    have huξ_mem : uξ ∈ Ideal.congruenceSubgroup 𝔪.finitePart K 𝔪.finitePart_ne_bot := by
      rw [huξ_eq]
      exact mul_mem hx_mem hux₀_mem
    have hξ1 : ξ - 1 ∈ 𝔪.finitePart :=
      (Ideal.mem_congruenceSubgroup_iff_sub_one_mem (m := 𝔪.finitePart)
        (hm := 𝔪.finitePart_ne_bot) (x := uξ) (a := ξ) rfl).mp huξ_mem
    have hxpos : ∀ σ : K →+* ℝ, 0 < σ (x : K) := by
      intro σ
      let φ : K →+* ℂ := Complex.ofRealHom.comp σ
      have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.mpr (by ext a; simp [φ])
      let w : InfinitePlace K := InfinitePlace.mk φ
      have hwR : w.IsReal := InfinitePlace.isReal_mk_iff.mpr hφ
      have hpos_w := hx_congr.pos (w := ⟨w, hwR⟩) (hreal w hwR)
      have hemb : InfinitePlace.embedding_of_isReal hwR (x : K) = σ (x : K) := by
        apply Complex.ofReal_injective
        rw [InfinitePlace.embedding_of_isReal_apply hwR (x : K),
          InfinitePlace.embedding_mk_eq_of_isReal hφ]
        rfl
      rwa [hemb] at hpos_w
    exact ⟨x₀, ξ, hx₀0, hξ0, hx₀1, hξ1, fun σ ↦ ⟨hx₀pos σ, by
      have hξK : (ξ : K) = (x : K) * (x₀ : K) := hξ_eq
      rw [hξK, map_mul]
      exact mul_pos (hxpos σ) (hx₀pos σ)⟩, by
        refine FractionalIdeal.coeIdeal_injective (K := K) ?_
        dsimp only
        rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
          FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton]
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x₀) *
                (I.1 : FractionalIdeal (𝓞 K)⁰ K)
            = (I.1 : FractionalIdeal (𝓞 K)⁰ K) *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ (x₀ : K) := mul_comm _ _
          _ = (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) *
                (J.1 : FractionalIdeal (𝓞 K)⁰ K)) *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ (x₀ : K) := by rw [← hfrac]
          _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ ((x : K) * (x₀ : K)) *
                (J.1 : FractionalIdeal (𝓞 K)⁰ K) := by rw [mul_right_comm, ← map_mul]
          _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K ξ) *
                (J.1 : FractionalIdeal (𝓞 K)⁰ K) := by rw [hξ_eq]⟩
  · exact Lib.DeligneRibet.rayRel_idealClass_eq 𝔪

/-! ### Section 2: `rayZetaValMod` on `RayClassGroup 𝔪` and fiber compatibility -/

/-- Canonical rational ray-class partial-zeta value `ζ_𝔪(c, 1 - k)` for a full-real modulus `𝔪`,
ray class `c : RayClassGroup 𝔪`, and `k ≥ 1`. -/
def rayZetaValMod {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    (𝔪 : Modulus K) (c : RayClassGroup 𝔪) (k : ℕ) (hk : 1 ≤ k) : ℚ :=
  let I := (idealClass_surjective 𝔪 c).choose
  rayZetaVal K 𝔪.finitePart I.1 𝔪.finitePart_ne_bot
    ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr I.2) k hk

theorem rayZetaValMod_idealClass {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    (𝔪 : Modulus K) (hreal : IsFullRealModulus 𝔪)
    (I : integralIdealsPrimeTo 𝔪) (k : ℕ) (hk : 1 ≤ k) :
    rayZetaValMod 𝔪 (idealClass 𝔪 I) k hk =
      rayZetaVal K 𝔪.finitePart I.1 𝔪.finitePart_ne_bot
        ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr I.2) k hk := by
  unfold rayZetaValMod
  set J := (idealClass_surjective 𝔪 (idealClass 𝔪 I)).choose
  have hJ : idealClass 𝔪 J = idealClass 𝔪 I :=
    (idealClass_surjective 𝔪 (idealClass 𝔪 I)).choose_spec
  exact rayZetaVal_eq_of_rayRel 𝔪.finitePart_ne_bot _ _
    ((idealClass_eq_iff_rayRel 𝔪 hreal).mp hJ) hk

/-- Fiber-summation compatibility of `rayZetaValMod` along `classMap h : RayClassGroup 𝔫 →*
RayClassGroup 𝔪` when `𝔪 ∣ 𝔫`, `𝔪.support = 𝔫.support`, and both are full-real. -/
theorem rayZetaValMod_sum_fiber {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (hsupp : 𝔪.support = 𝔫.support)
    (hreal_𝔪 : IsFullRealModulus 𝔪) (hreal_𝔫 : IsFullRealModulus 𝔫)
    (a : RayClassGroup 𝔪) (k : ℕ) (hk : 1 ≤ k) :
    letI := Fintype.ofFinite (RayClassGroup 𝔫)
    letI := Classical.decEq (RayClassGroup 𝔪)
    rayZetaValMod 𝔪 a k hk =
      ∑ b : RayClassGroup 𝔫, if classMap h b = a then rayZetaValMod 𝔫 b k hk else 0 := by
  classical
  let : Fintype (RayClassGroup 𝔫) := Fintype.ofFinite (RayClassGroup 𝔫)
  obtain ⟨Iₐ, rfl⟩ := idealClass_surjective 𝔪 a
  rw [rayZetaValMod_idealClass 𝔪 hreal_𝔪 Iₐ k hk]
  -- Pick one integral ideal representative per ray class of `𝔫`
  let rep : RayClassGroup 𝔫 → integralIdealsPrimeTo 𝔫 := fun b ↦ (idealClass_surjective 𝔫 b).choose
  have hrep : ∀ b : RayClassGroup 𝔫, idealClass 𝔫 (rep b) = b :=
    fun b ↦ (idealClass_surjective 𝔫 b).choose_spec
  let S_rep : Finset (Ideal (𝓞 K)) := Finset.univ.image (fun b : RayClassGroup 𝔫 ↦ (rep b).1)
  have hrep_inj : Function.Injective (fun b : RayClassGroup 𝔫 ↦ (rep b).1) := fun b₁ b₂ h12 ↦ by
    have hs : rep b₁ = rep b₂ := Subtype.ext h12
    rw [← hrep b₁, ← hrep b₂, hs]
  have hSc : ∀ x ∈ S_rep, CoprimeTo K 𝔫.finitePart x := by
    intro x hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
    exact (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔫).mpr (rep b).2
  have hSinj : ∀ x ∈ S_rep, ∀ y ∈ S_rep, RayRel K 𝔫.finitePart x y → x = y := by
    intro x hx y hy hrel
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp hy
    have heq : idealClass 𝔫 (rep b₁) = idealClass 𝔫 (rep b₂) :=
      (idealClass_eq_iff_rayRel 𝔫 hreal_𝔫).mpr hrel
    rw [hrep b₁, hrep b₂] at heq
    rw [heq]
  have hScov : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔫.finitePart I →
      ∃ x ∈ S_rep, RayRel K 𝔫.finitePart I x := by
    intro I hI
    let I' : integralIdealsPrimeTo 𝔫 := ⟨I, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔫).mp hI⟩
    let b := idealClass 𝔫 I'
    refine ⟨(rep b).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (idealClass_eq_iff_rayRel 𝔫 hreal_𝔫).mp (hrep b).symm
  have hle : 𝔫.finitePart ≤ 𝔪.finitePart := Ideal.le_of_dvd (Modulus.dvd_iff.mp h).1
  have hcop : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔫.finitePart I ↔ CoprimeTo K 𝔪.finitePart I := by
    intro I
    rw [coprimeTo_iff_mem_integralIdealsPrimeTo, coprimeTo_iff_mem_integralIdealsPrimeTo,
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo,
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo, hsupp]
  have hsum := rayZetaVal_sum_fiber 𝔫.finitePart_ne_bot 𝔪.finitePart_ne_bot hle hcop
    ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr Iₐ.2) S_rep hSc hSinj hScov hk
  rw [hsum]
  let e_rep : RayClassGroup 𝔫 ≃ S_rep :=
    Equiv.ofBijective (fun b ↦ ⟨(rep b).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun b₁ b₂ h12 ↦ hrep_inj (congrArg (fun x : S_rep ↦ x.1) h12), fun ⟨x, hx⟩ ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨b, rfl⟩⟩
  rw [← Fintype.sum_equiv e_rep _ _ (fun b ↦ ?_)]
  have hrel_iff : RayRel K 𝔪.finitePart (rep b).1 Iₐ.1 ↔ classMap h b = idealClass 𝔪 Iₐ := by
    have hcm : classMap h b = idealClass 𝔪 (integralIdealsPrimeToInclusion h (rep b)) := by
      conv_lhs => rw [← hrep b]
      exact classMap_idealClass h (rep b)
    rw [hcm, idealClass_eq_iff_rayRel 𝔪 hreal_𝔪, coe_integralIdealsPrimeToInclusion]
  have he_val : (e_rep b).1 = (rep b).1 := rfl
  have hcond_iff : (classMap h b = idealClass 𝔪 Iₐ) ↔ RayRel K 𝔪.finitePart (e_rep b).1 Iₐ.1 := by
    rw [he_val]
    exact hrel_iff.symm
  by_cases hcond : classMap h b = idealClass 𝔪 Iₐ
  · rw [ite_eq_left hcond, ite_eq_left (hcond_iff.mp hcond)]
    conv_lhs => rw [← hrep b]
    rw [rayZetaValMod_idealClass 𝔫 hreal_𝔫 (rep b) k hk]
    exact rayZetaVal_eq_of_rayRel 𝔫.finitePart_ne_bot _ _
      (he_val.symm ▸ rayRel_refl (rep b).1) hk
  · rw [ite_eq_right hcond, ite_eq_right (mt hcond_iff.mpr hcond)]

/-! ### Section 3: Restriction `abGaloisGroupS K S →ₜ* RayClassGroup 𝔪` and open normal subgroups -/

/-- Realization of `rayClassField 𝔪` inside `AlgebraicClosure K` via `IsAlgClosed.lift`. -/
def rayClassFieldInAlgCl {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) :
    IntermediateField K (AlgebraicClosure K) :=
  (rayClassField 𝔪).map (IsAlgClosed.lift : SeparableClosure K →ₐ[K] AlgebraicClosure K)

/-- Canonical `K`-algebra isomorphism `rayClassField 𝔪 ≃ₐ[K] rayClassFieldInAlgCl 𝔪`. -/
def rayClassFieldInAlgClEquiv {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) :
    rayClassField 𝔪 ≃ₐ[K] rayClassFieldInAlgCl 𝔪 :=
  (rayClassField 𝔪).equivMap (IsAlgClosed.lift : SeparableClosure K →ₐ[K] AlgebraicClosure K)

instance finiteDimensional_rayClassFieldInAlgCl {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) : FiniteDimensional K (rayClassFieldInAlgCl 𝔪) :=
  (rayClassFieldInAlgClEquiv 𝔪).toLinearEquiv.finiteDimensional

instance isAbelianGalois_rayClassFieldInAlgCl {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) : IsAbelianGalois K (rayClassFieldInAlgCl 𝔪) :=
  IsAbelianGalois.of_algHom (rayClassFieldInAlgClEquiv 𝔪).symm.toAlgHom

theorem rayClassFieldInAlgCl_le_maxUnramifiedOutside {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (𝔪 : Modulus K) (hsupp : 𝔪.support ⊆ S) :
    rayClassFieldInAlgCl 𝔪 ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _) := by
  refine le_maxUnramifiedOutside fun v hv ↦ ?_
  have hv_not : v ∉ 𝔪.support := fun hmem ↦ hv (Finset.mem_coe.mpr (hsupp hmem))
  have hunr : Algebra.IsUnramifiedIn (𝓞 (rayClassField 𝔪)) v.asIdeal := fun Q hQp hQl ↦ by
    let w : HeightOneSpectrum (𝓞 (rayClassField 𝔪)) :=
      ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    have hw_not : w.under (𝓞 K) ∉ 𝔪.support := by
      have hEq : w.under (𝓞 K) = v := HeightOneSpectrum.ext hQl.over.symm
      rwa [hEq]
    exact (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAt_of_notMem_support hw_not w
  exact ((NumberField.RingOfIntegers.mapAlgEquiv (rayClassFieldInAlgClEquiv 𝔪)).isUnramifiedIn_iff
    v.asIdeal).mp hunr

/-- Canonical homomorphism `abGaloisGroupS K S →* RayClassGroup 𝔪` for any modulus `𝔪` with
`𝔪.support ⊆ S`. -/
def abGalS_toRayClass (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (𝔪 : Modulus K) (hsupp : 𝔪.support ⊆ S) :
    abGaloisGroupS K S →* RayClassGroup 𝔪 :=
  let res := Lib.Iwasawa.abGalS_resToSub K S (rayClassFieldInAlgCl 𝔪)
    (rayClassFieldInAlgCl_le_maxUnramifiedOutside S 𝔪 hsupp)
  let eqv : (rayClassFieldInAlgCl 𝔪 ≃ₐ[K] rayClassFieldInAlgCl 𝔪) ≃* RayClassGroup 𝔪 :=
    (AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪).symm).trans (rayClassArtinEquiv 𝔪).symm
  eqv.toMonoidHom.comp res.toMonoidHom

theorem isLocallyConstant_abGalS_toRayClass (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (𝔪 : Modulus K) (hsupp : 𝔪.support ⊆ S) :
    IsLocallyConstant (abGalS_toRayClass K S 𝔪 hsupp) := by
  let res := Lib.Iwasawa.abGalS_resToSub K S (rayClassFieldInAlgCl 𝔪)
    (rayClassFieldInAlgCl_le_maxUnramifiedOutside S 𝔪 hsupp)
  let eqv : (rayClassFieldInAlgCl 𝔪 ≃ₐ[K] rayClassFieldInAlgCl 𝔪) ≃* RayClassGroup 𝔪 :=
    (AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪).symm).trans (rayClassArtinEquiv 𝔪).symm
  exact (IsLocallyConstant.of_discrete eqv).comp_continuous res.continuous

private lemma abGalS_resToSub_coe {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _))
    (σ : galoisGroupS K (AlgebraicClosure K) (S : Set _)) (x : L) :
    ((Lib.Iwasawa.abGalS_resToSub K S L hL (QuotientGroup.mk σ) x : L) : AlgebraicClosure K) =
      (σ ⟨(x : AlgebraicClosure K), hL x.2⟩ : AlgebraicClosure K) := by
  let M_S := maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)
  let L_S : IntermediateField K M_S := L.restrict hL
  let eL : L_S ≃ₐ[K] L := (IntermediateField.restrictAlgEquiv hL).symm
  have : Normal K L_S := Normal.of_algEquiv eL.symm
  let xS : L_S := ⟨⟨(x : AlgebraicClosure K), hL x.2⟩, (IntermediateField.mem_restrict hL _).mpr x.2⟩
  have hcomm := AlgEquiv.restrictNormal_commutes σ L_S xS
  have h1 : ((Lib.Iwasawa.abGalS_resToSub K S L hL (QuotientGroup.mk σ) x : L) :
      AlgebraicClosure K) =
      (((IntermediateField.restrictAlgEquiv hL).symm
        (AlgEquiv.restrictNormal σ L_S xS) : L) : AlgebraicClosure K) := by
    simp only [Lib.Iwasawa.abGalS_resToSub, Lib.Iwasawa.abGalSLiftToAbelian,
      ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, QuotientGroup.lift_mk,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AlgEquiv.autCongr_apply,
      AlgEquiv.trans_apply, AlgEquiv.symm_symm]
    rfl
  have hfwd : ∀ z : L,
      (((IntermediateField.restrictAlgEquiv hL z : L_S) : M_S) : AlgebraicClosure K) =
        (z : AlgebraicClosure K) := fun _ ↦ rfl
  have hback : ∀ y : L_S,
      (((IntermediateField.restrictAlgEquiv hL).symm y : L) : AlgebraicClosure K) =
        ((algebraMap L_S M_S y : M_S) : AlgebraicClosure K) := fun y ↦ by
    rw [← hfwd ((IntermediateField.restrictAlgEquiv hL).symm y), AlgEquiv.apply_symm_apply]
    rfl
  rw [h1, hback]
  exact congrArg Subtype.val hcomm

theorem abGalS_toRayClass_surjective (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (𝔪 : Modulus K) (hsupp : 𝔪.support ⊆ S) :
    Function.Surjective (abGalS_toRayClass K S 𝔪 hsupp) := by
  intro r
  let K_𝔪 := rayClassFieldInAlgCl 𝔪
  let hle := rayClassFieldInAlgCl_le_maxUnramifiedOutside S 𝔪 hsupp
  let M_S := maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)
  let K_𝔪_S : IntermediateField K M_S := K_𝔪.restrict hle
  let eL : K_𝔪_S ≃ₐ[K] K_𝔪 := (IntermediateField.restrictAlgEquiv hle).symm
  have : Normal K K_𝔪_S := Normal.of_algEquiv eL.symm
  let target : K_𝔪 ≃ₐ[K] K_𝔪 :=
    AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪) (rayClassArtinEquiv 𝔪 r)
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective M_S
    ((AlgEquiv.autCongr eL).symm target)
  refine ⟨QuotientGroup.mk σ, ?_⟩
  change (rayClassArtinEquiv 𝔪).symm
      (AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪).symm
        (AlgEquiv.autCongr eL (AlgEquiv.restrictNormalHom K_𝔪_S σ))) = r
  rw [hσ, MulEquiv.apply_symm_apply]
  have hsimp : AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪).symm target =
      rayClassArtinEquiv 𝔪 r := by
    ext x
    simp [target]
  rw [hsimp, MulEquiv.symm_apply_apply]

/-- Compatibility of `abGalS_toRayClass` with `abGalS_resToSub` for any finite abelian subextension
`L ≤ K_S` admitting `𝔪`. -/
theorem rayClassArtinMap_abGalS_toRayClass (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (𝔪 : Modulus K) (hsupp : 𝔪.support ⊆ S)
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _))
    (hadm : letI : NumberField L := NumberField.of_module_finite K L; IsAdmissibleModulus K L 𝔪)
    (g : abGaloisGroupS K S) :
    letI : NumberField L := NumberField.of_module_finite K L
    rayClassArtinMap 𝔪 hadm (abGalS_toRayClass K S 𝔪 hsupp g) =
      Lib.Iwasawa.abGalS_resToSub K S L hL g := by
  have : NumberField L := NumberField.of_module_finite K L
  let ι_sep : SeparableClosure K →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let ι_L : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hrange_le : ι_L.fieldRange ≤ rayClassField 𝔪 :=
    (isAdmissibleModulus_iff_le_rayClassField 𝔪 ι_L).mp hadm
  -- Embed `L` into `rayClassFieldInAlgCl 𝔪` and show `L ≤ rayClassFieldInAlgCl 𝔪`
  have hL_le : L ≤ rayClassFieldInAlgCl 𝔪 := by
    have hle_back : (ι_sep.comp ι_L).fieldRange ≤ L := by
      rintro _ ⟨x, rfl⟩
      have hsplit : ((minpoly K x).map (algebraMap K L)).Splits :=
        @Normal.splits K L _ _ _ IsGalois.to_normal x
      have hroot : Polynomial.IsRoot ((minpoly K x).map (algebraMap K (AlgebraicClosure K)))
          (ι_sep (ι_L x)) := by
        rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
        change Polynomial.aeval (ι_sep (ι_L x)) (minpoly K x) = 0
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, minpoly.aeval,
          map_zero, map_zero]
      have hprod : ((minpoly K x).map (algebraMap K L)).map L.val.toRingHom =
          (minpoly K x).map (algebraMap K (AlgebraicClosure K)) := by
        rw [Polynomial.map_map]
        rfl
      have hmem_roots := (Polynomial.mem_roots
        (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K) x)))).mpr
        hroot
      rw [← hprod, hsplit.roots_map L.val.toRingHom, Multiset.mem_map] at hmem_roots
      obtain ⟨y, _, hy⟩ := hmem_roots
      exact hy ▸ y.2
    have hfin_eq : Module.finrank K (ι_sep.comp ι_L).fieldRange = Module.finrank K L :=
      (ι_sep.comp ι_L).equivFieldRange.symm.toLinearEquiv.finrank_eq
    have hnorm_eq : (ι_sep.comp ι_L).fieldRange = L :=
      IntermediateField.eq_of_le_of_finrank_eq hle_back hfin_eq
    rw [← hnorm_eq]
    rintro _ ⟨x, rfl⟩
    exact ⟨ι_L x, hrange_le ⟨x, rfl⟩, rfl⟩
  let f : L →ₐ[K] rayClassField 𝔪 :=
    (rayClassFieldInAlgClEquiv 𝔪).symm.toAlgHom.comp (IntermediateField.inclusion hL_le)
  -- `f.restrictNormalHom ∘ rayClassArtinEquiv 𝔪 = rayClassArtinMap 𝔪 hadm`
  have hart_eq : ∀ r : RayClassGroup 𝔪,
      f.restrictNormalHom (rayClassArtinEquiv 𝔪 r) = rayClassArtinMap 𝔪 hadm r := by
    intro r
    obtain ⟨c, rfl⟩ := rayClassQuotient_surjective 𝔪 r
    rw [rayClassArtinEquiv_apply, rayClassArtinMap_rayClassQuotient,
      rayClassArtinMap_rayClassQuotient]
    exact restrictNormalHom_ideleClassArtinMap f c
  rw [← hart_eq]
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  let M_S := maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)
  let K_𝔪 := rayClassFieldInAlgCl 𝔪
  let hK_𝔪 := rayClassFieldInAlgCl_le_maxUnramifiedOutside S 𝔪 hsupp
  have hr_eq : rayClassArtinEquiv 𝔪 (abGalS_toRayClass K S 𝔪 hsupp (QuotientGroup.mk σ)) =
      AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪).symm
        (Lib.Iwasawa.abGalS_resToSub K S K_𝔪 hK_𝔪 (QuotientGroup.mk σ)) := by
    change rayClassArtinEquiv 𝔪 ((rayClassArtinEquiv 𝔪).symm _) = _
    exact MulEquiv.apply_symm_apply _ _
  rw [hr_eq]
  ext x
  have h1 : (IntermediateField.inclusion hL_le
      (f.restrictNormalHom (AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪).symm
        (Lib.Iwasawa.abGalS_resToSub K S K_𝔪 hK_𝔪 (QuotientGroup.mk σ))) x) : K_𝔪) =
      Lib.Iwasawa.abGalS_resToSub K S K_𝔪 hK_𝔪 (QuotientGroup.mk σ)
        (IntermediateField.inclusion hL_le x) := by
    have h := congrArg (rayClassFieldInAlgClEquiv 𝔪)
      (f.restrictNormalHom_commutes (AlgEquiv.autCongr (rayClassFieldInAlgClEquiv 𝔪).symm
        (Lib.Iwasawa.abGalS_resToSub K S K_𝔪 hK_𝔪 (QuotientGroup.mk σ))) x)
    simpa only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.autCongr_apply,
      AlgEquiv.trans_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply] using h
  have hLHS := abGalS_resToSub_coe S K_𝔪 hK_𝔪 σ (IntermediateField.inclusion hL_le x)
  have hRHS := abGalS_resToSub_coe S L hL σ x
  exact (congrArg Subtype.val h1).trans (hLHS.trans hRHS.symm)

/-- Compatibility of `abGalS_toRayClass` with `classMap h : RayClassGroup 𝔫 →* RayClassGroup 𝔪`
for `𝔪 ∣ 𝔫`. -/
theorem classMap_abGalS_toRayClass (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (hsupp_𝔪 : 𝔪.support ⊆ S) (hsupp_𝔫 : 𝔫.support ⊆ S) (g : abGaloisGroupS K S) :
    classMap h (abGalS_toRayClass K S 𝔫 hsupp_𝔫 g) = abGalS_toRayClass K S 𝔪 hsupp_𝔪 g := by
  let K_𝔪 := rayClassFieldInAlgCl 𝔪
  have hK_𝔪 := rayClassFieldInAlgCl_le_maxUnramifiedOutside S 𝔪 hsupp_𝔪
  have : NumberField K_𝔪 := NumberField.of_module_finite K K_𝔪
  have hadm_𝔪 : IsAdmissibleModulus K K_𝔪 𝔪 := by
    rw [isAdmissibleModulus_iff, range_ideleClassNormMap_eq_of_algEquiv (rayClassFieldInAlgClEquiv 𝔪).symm,
      range_ideleClassNormMap_rayClassField]
  have hadm_𝔫 : IsAdmissibleModulus K K_𝔪 𝔫 :=
    isAdmissibleModulus_iff.mpr ((raySubgroup_antitone h).trans (isAdmissibleModulus_iff.mp hadm_𝔪))
  have h1 := rayClassArtinMap_abGalS_toRayClass K S 𝔫 hsupp_𝔫 K_𝔪 hK_𝔪 hadm_𝔫 g
  have h2 := rayClassArtinMap_abGalS_toRayClass K S 𝔪 hsupp_𝔪 K_𝔪 hK_𝔪 hadm_𝔪 g
  have hcomp : ∀ r : RayClassGroup 𝔫,
      rayClassArtinMap 𝔫 hadm_𝔫 r = rayClassArtinMap 𝔪 hadm_𝔪 (classMap h r) := by
    intro r
    obtain ⟨c, rfl⟩ := rayClassQuotient_surjective 𝔫 r
    rw [classMap_rayClassQuotient, rayClassArtinMap_rayClassQuotient,
      rayClassArtinMap_rayClassQuotient]
  have heq : rayClassArtinMap 𝔪 hadm_𝔪 (classMap h (abGalS_toRayClass K S 𝔫 hsupp_𝔫 g)) =
      rayClassArtinMap 𝔪 hadm_𝔪 (abGalS_toRayClass K S 𝔪 hsupp_𝔪 g) := by
    rw [← hcomp, h1, h2]
  -- `rayClassArtinMap 𝔪 hadm_𝔪` is injective because `K_𝔪 ≃ rayClassField 𝔪`
  have hinj : Function.Injective (rayClassArtinMap 𝔪 hadm_𝔪) := by
    rw [← MonoidHom.ker_eq_bot_iff, ker_rayClassArtinMap,
      range_ideleClassNormMap_eq_of_algEquiv (rayClassFieldInAlgClEquiv 𝔪).symm,
      range_ideleClassNormMap_rayClassField, Subgroup.map_eq_bot_iff, ker_rayClassQuotient]
  exact hinj heq

/-- Every finite abelian `L ≤ K_S` admits a full-real modulus `𝔪` with `𝔪.support = S` and
`𝔪.finitePart ≤ powMod K 2 M` (assuming `primesDividing K 2 ⊆ S`). -/
theorem exists_admissible_fullModulus (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS2 : Lib.Iwasawa.primesDividing K 2 ⊆ S)
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)) (M : ℕ) :
    have : NumberField L := NumberField.of_module_finite K L
    ∃ 𝔪 : Modulus K,
      IsFullRealModulus 𝔪 ∧ 𝔪.support = S ∧ 𝔪.finitePart ≤ powMod K 2 M ∧
      IsAdmissibleModulus K L 𝔪 := by
  have : NumberField L := NumberField.of_module_finite K L
  let cond := abelianConductor K L
  have hcond_supp : cond.support ⊆ S := by
    intro v hv
    by_contra hvS
    have hunr : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal :=
      (le_maxUnramifiedOutside_iff.mp hL) v (Finset.mem_coe.not.mpr hvS)
    obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
    have hw_lies : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
    have hw_unr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := hunr w.asIdeal w.isPrime hw_lies
    have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
    have hexp0 : cond.exponent v = 0 := by
      rw [exponent_abelianConductor v w, TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff,
        TauCeti.isUnramified_iff_ramificationIndex_eq_one,
        HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]
      exact hw_unr
    have hpos := Modulus.exponent_pos_of_mem_support hv
    omega
  let 𝔣 : Ideal (𝓞 K) := cond.finitePart * (∏ v ∈ S, v.asIdeal) * powMod K 2 M
  have hprod_ne : (∏ v ∈ S, v.asIdeal) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    intro v _
    rw [Ideal.zero_eq_bot]
    exact v.ne_bot
  have h𝔣_ne : 𝔣 ≠ ⊥ :=
    mul_ne_zero (mul_ne_zero cond.finitePart_ne_bot hprod_ne) (powMod_ne_bot (by norm_num) M)
  let 𝔪 : Modulus K := fullRealModulus 𝔣 h𝔣_ne
  refine ⟨𝔪, isFullRealModulus_fullRealModulus 𝔣 h𝔣_ne, ?_, ?_, ?_⟩
  · ext v
    rw [Modulus.mem_support_iff]
    change v.asIdeal ∣ 𝔣 ↔ v ∈ S
    constructor
    · intro hdvd
      rcases (HeightOneSpectrum.prime v).dvd_or_dvd hdvd with h12 | h2M
      · rcases (HeightOneSpectrum.prime v).dvd_or_dvd h12 with hc | hp
        · exact hcond_supp ((Modulus.mem_support_iff cond v).mpr hc)
        · obtain ⟨w, hw, hvw⟩ := ((HeightOneSpectrum.prime v).dvd_finsetProd_iff
            (fun w : HeightOneSpectrum (𝓞 K) ↦ w.asIdeal)).mp hp
          exact GroundTheory.Global.heightOneSpectrum_eq_of_dvd hvw ▸ hw
      · have h2pow : (2 : 𝓞 K) ^ M ∈ v.asIdeal :=
          Ideal.span_singleton_le_iff_mem _ |>.mp (Ideal.le_of_dvd h2M)
        have h2mem : (2 : 𝓞 K) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem M h2pow
        exact hS2 (Lib.Iwasawa.mem_primesDividing.mpr h2mem)
    · intro hvS
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hvS) _) _
  · exact Ideal.le_of_dvd (dvd_mul_left _ _)
  · rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff]
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
      fun w _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)⟩

/-- Every open normal subgroup `U` of `abGaloisGroupS K S` corresponds to a finite abelian
subextension `L ≤ K_S` with `abGaloisGroupS K S ⧸ U ≃* Gal(L / K)` intertwining `QuotientGroup.mk`
and `abGalS_resToSub`. -/
theorem openNormalSubgroup_corresp (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (U : OpenNormalSubgroup (abGaloisGroupS K S)) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L)
      (_ : IsAbelianGalois K L)
      (hL : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _))
      (e : (abGaloisGroupS K S ⧸ U.toSubgroup) ≃* (L ≃ₐ[K] L)),
      ∀ g : abGaloisGroupS K S,
        e (QuotientGroup.mk g) = Lib.Iwasawa.abGalS_resToSub K S L hL g := by
  let M_S := maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)
  let q : galoisGroupS K (AlgebraicClosure K) (S : Set _) →* abGaloisGroupS K S :=
    QuotientGroup.mk' _
  have hq_cont : Continuous q := QuotientGroup.continuous_mk
  let H : Subgroup (galoisGroupS K (AlgebraicClosure K) (S : Set _)) := U.toSubgroup.comap q
  have hH_open : IsOpen (H : Set (galoisGroupS K (AlgebraicClosure K) (S : Set _))) :=
    U.isOpen'.preimage hq_cont
  have hH_normal : H.Normal := U.isNormal'.comap q
  let L_S : IntermediateField K M_S := IntermediateField.fixedField H
  have hL_S_fin : FiniteDimensional K L_S :=
    IntermediateField.finiteDimensional_fixedField_of_isOpen hH_open
  have hfix : L_S.fixingSubgroup = H :=
    IntermediateField.fixingSubgroup_fixedField_of_isOpen hH_open
  have hL_S_gal : IsGalois K L_S :=
    (InfiniteGalois.normal_iff_isGalois L_S).mp (hfix ▸ hH_normal)
  have hL_S_norm : Normal K L_S := inferInstance
  -- Push `L_S` into `AlgebraicClosure K`
  let L : IntermediateField K (AlgebraicClosure K) := L_S.map M_S.val
  have hL_le : L ≤ M_S := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  let eL : L_S ≃ₐ[K] L := L_S.equivMap M_S.val
  have hL_fin : FiniteDimensional K L := eL.toLinearEquiv.finiteDimensional
  have hL_norm : Normal K L := Normal.of_algEquiv eL
  have hL_gal : IsGalois K L := IsGalois.mk
  have hcomm_le : (commutator (galoisGroupS K (AlgebraicClosure K) (S : Set _))).topologicalClosure ≤
      H := by
    intro σ hσ
    change QuotientGroup.mk σ ∈ U.toSubgroup
    have h1 : (QuotientGroup.mk σ : abGaloisGroupS K S) = 1 :=
      (QuotientGroup.eq_one_iff σ).mpr hσ
    rw [h1]
    exact U.one_mem
  have hL_ab : IsAbelianGalois K L := by
    have : IsMulCommutative (L ≃ₐ[K] L) := ⟨⟨fun a b ↦ by
      obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective M_S ((AlgEquiv.autCongr eL).symm a)
      obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective M_S ((AlgEquiv.autCongr eL).symm b)
      have hmul : ⁅σ, τ⁆ ∈ H := hcomm_le (Subgroup.le_topologicalClosure _
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ)))
      rw [← hfix, ← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker,
        map_commutatorElement, commutatorElement_eq_one_iff_commute] at hmul
      have hcomm_ab : Commute ((AlgEquiv.autCongr eL).symm a) ((AlgEquiv.autCongr eL).symm b) := by
        rwa [← hσ, ← hτ]
      exact (AlgEquiv.autCongr eL).symm.injective
        (by rw [map_mul, map_mul]; exact hcomm_ab.eq)⟩⟩
    exact IsAbelianGalois.mk
  -- `abGalS_resToSub K S L hL` is surjective with kernel `U.toSubgroup`
  let res := Lib.Iwasawa.abGalS_resToSub K S L hL_le
  have hres_ker : res.toMonoidHom.ker = U.toSubgroup := by
    ext g
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [MonoidHom.mem_ker]
    have hres_eq : res (QuotientGroup.mk σ) =
        AlgEquiv.autCongr eL (AlgEquiv.restrictNormalHom L_S σ) := by
      ext x
      change ((Lib.Iwasawa.abGalS_resToSub K S L hL_le (QuotientGroup.mk σ) x : L) :
          AlgebraicClosure K) =
        ((AlgEquiv.autCongr eL (AlgEquiv.restrictNormalHom L_S σ) x : L) : AlgebraicClosure K)
      have hLHS := abGalS_resToSub_coe S L hL_le σ x
      have hRHS : ((AlgEquiv.autCongr eL (AlgEquiv.restrictNormalHom L_S σ) x : L) :
          AlgebraicClosure K) = (σ ⟨(x : AlgebraicClosure K), hL_le x.2⟩ : AlgebraicClosure K) := by
        have hcomm := AlgEquiv.restrictNormal_commutes σ L_S (eL.symm x)
        have hx_val : algebraMap L_S M_S (eL.symm x) = ⟨(x : AlgebraicClosure K), hL_le x.2⟩ := by
          apply Subtype.ext
          have h := congrArg Subtype.val (eL.apply_symm_apply x)
          exact h
        rw [hx_val] at hcomm
        exact congrArg Subtype.val hcomm
      exact hLHS.trans hRHS.symm
    change res (QuotientGroup.mk σ) = 1 ↔ QuotientGroup.mk σ ∈ U.toSubgroup
    rw [hres_eq, map_eq_one_iff _ (AlgEquiv.autCongr eL).injective, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, hfix]
    rfl
  have hres_surj : Function.Surjective res := by
    intro τ
    let L_res := L.restrict hL_le
    let eR : L_res ≃ₐ[K] L := (IntermediateField.restrictAlgEquiv hL_le).symm
    have : Normal K L_res := Normal.of_algEquiv eR.symm
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective M_S ((AlgEquiv.autCongr eR).symm τ)
    refine ⟨QuotientGroup.mk σ, ?_⟩
    change AlgEquiv.autCongr eR (AlgEquiv.restrictNormalHom L_res σ) = τ
    rw [hσ, MulEquiv.apply_symm_apply]
  let e : (abGaloisGroupS K S ⧸ U.toSubgroup) ≃* (L ≃ₐ[K] L) :=
    QuotientGroup.liftEquiv U.toSubgroup hres_surj hres_ker.symm
  exact ⟨L, hL_fin, hL_ab, hL_le, e, fun _ ↦ rfl⟩

/-! ### Section 4: `abGalS_cycCharacter` modulo `2^M` equals `Ideal.absNorm 𝔠` -/

/-- In any integral domain `R` and prime ideal `Q` with `(2 : R) ∉ Q`, if `η ^ (2 ^ M) = 1` and
`η - 1 ∈ Q`, then `η = 1`. -/
private lemma eq_one_of_pow_two_pow_eq_one_of_sub_one_mem {R : Type*} [CommRing R] [IsDomain R]
    {Q : Ideal R} (hQ2 : (2 : R) ∉ Q) {M : ℕ} {η : R} (hpow : η ^ (2 ^ M) = 1)
    (hmem : η - 1 ∈ Q) : η = 1 := by
  induction M generalizing η with
  | zero => simpa using hpow
  | succ m ih =>
    have hsq : (η ^ (2 ^ m)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact hpow
    rcases sq_eq_one_iff.mp hsq with h1 | hneg1
    · exact ih h1 hmem
    · exfalso
      have hpow_mem : η ^ (2 ^ m) - 1 ∈ Q := by
        have hdvd := sub_dvd_pow_sub_pow η 1 (2 ^ m)
        rw [one_pow] at hdvd
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]
        exact Q.mul_mem_right c hmem
      rw [hneg1] at hpow_mem
      have h2 : (2 : R) = -(-1 - 1) := by ring
      exact hQ2 (h2 ▸ Q.neg_mem hpow_mem)

/-- `cycPowSubfield K (AlgebraicClosure K) 2 M` is a finite abelian subextension of `K_S` whenever
`primesDividing K 2 ⊆ S`. -/
theorem cycPowSubfield_props (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS2 : Lib.Iwasawa.primesDividing K 2 ⊆ S) (M : ℕ) :
    let L_M := Lib.Iwasawa.cycPowSubfield K (AlgebraicClosure K) 2 M
    FiniteDimensional K L_M ∧ IsAbelianGalois K L_M ∧
      L_M ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L_M := Lib.Iwasawa.cycPowSubfield K (AlgebraicClosure K) 2 M
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (2 ^ M)
  have hL_eq : L_M = IntermediateField.adjoin K {ζ₀} := by
    refine le_antisymm ?_ ?_
    · change IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ 2 ^ M = 1} ≤
          IntermediateField.adjoin K {ζ₀}
      rw [IntermediateField.adjoin_le_iff]
      intro ζ hζ
      obtain ⟨i, -, rfl⟩ := hζ₀.eq_pow_of_pow_eq_one hζ
      exact pow_mem (IntermediateField.subset_adjoin K _ rfl) i
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin K _ hζ₀.pow_eq_one
  have hfin : FiniteDimensional K L_M := by
    rw [hL_eq]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ₀)
  have hnorm : Normal K L_M := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun σ ↦ ?_
    rw [IntermediateField.map_le_iff_le_comap]
    change IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ 2 ^ M = 1} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    change σ z ∈ L_M
    exact IntermediateField.subset_adjoin K _ (by
      change (σ z) ^ 2 ^ M = 1
      rw [← map_pow, hz, map_one])
  have hgal : IsGalois K L_M := IsGalois.mk
  have hab : IsAbelianGalois K L_M := by
    have : IsMulCommutative (L_M ≃ₐ[K] L_M) := ⟨⟨fun a b ↦ by
      ext x
      let ζL : L_M := ⟨ζ₀, IntermediateField.subset_adjoin K _ hζ₀.pow_eq_one⟩
      have hx : x ∈ IntermediateField.adjoin K ({ζL} : Set L_M) := by
        have hx_alg : (x : AlgebraicClosure K) ∈ IntermediateField.adjoin K ({ζ₀} : Set (AlgebraicClosure K)) :=
          hL_eq ▸ x.2
        have hmap : IntermediateField.adjoin K ({ζ₀} : Set (AlgebraicClosure K)) ≤
            (IntermediateField.adjoin K ({ζL} : Set L_M)).map L_M.val := by
          rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact ⟨ζL, IntermediateField.subset_adjoin K _ rfl, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hmap hx_alg
        obtain rfl : y = x := Subtype.ext hyx
        exact hy
      have hζL_pow : ζL ^ 2 ^ M = 1 := Subtype.ext hζ₀.pow_eq_one
      have haζ : (a ζL : AlgebraicClosure K) ^ 2 ^ M = 1 := by
        have h1 : a ζL ^ 2 ^ M = 1 := by rw [← map_pow, hζL_pow, map_one]
        simpa [IntermediateField.coe_pow] using congrArg Subtype.val h1
      have hbζ : (b ζL : AlgebraicClosure K) ^ 2 ^ M = 1 := by
        have h1 : b ζL ^ 2 ^ M = 1 := by rw [← map_pow, hζL_pow, map_one]
        simpa [IntermediateField.coe_pow] using congrArg Subtype.val h1
      obtain ⟨ia, -, hia⟩ := hζ₀.eq_pow_of_pow_eq_one haζ
      obtain ⟨ib, -, hib⟩ := hζ₀.eq_pow_of_pow_eq_one hbζ
      have ha_eq : a ζL = ζL ^ ia := Subtype.ext hia.symm
      have hb_eq : b ζL = ζL ^ ib := Subtype.ext hib.symm
      have hcomm_ζ : (a * b) ζL = (b * a) ζL := by
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha_eq, hb_eq, map_pow, map_pow, ha_eq, hb_eq,
          ← pow_mul, ← pow_mul, mul_comm]
      have hsub : IntermediateField.adjoin K ({ζL} : Set L_M) ≤
          (AlgHom.equalizer (a * b).toAlgHom (b * a).toAlgHom).toIntermediateField
            (by intro y hy; change (a * b) y⁻¹ = (b * a) y⁻¹; rw [map_inv₀, map_inv₀]; exact congrArg (·⁻¹) hy) := by
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact hcomm_ζ
      exact congrArg Subtype.val (hsub hx)⟩⟩
    exact IsAbelianGalois.mk
  have hle : L_M ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _) := by
    rw [hL_eq, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_maxUnramifiedOutside_of_pow_eq_one hζ₀.pow_eq_one (pow_ne_zero M two_ne_zero)
      fun v hv hpow ↦ by
        have h2 : (2 : 𝓞 K) ∈ v.asIdeal := by
          rw [Nat.cast_pow, Nat.cast_ofNat] at hpow
          exact v.isPrime.mem_of_pow_mem M hpow
        exact hv (Finset.mem_coe.mpr (hS2 (Lib.Iwasawa.mem_primesDividing.mpr h2)))
  exact ⟨hfin, hab, hle⟩

/-- **Cyclotomic character mod `2^M` equals ideal norm**: if `𝔪` has support `S ⊇ S_2(K)` and is
admissible for `K(μ_{2^M})`, and a prime ideal `𝔠` prime to `𝔪` represents `g` in
`RayClassGroup 𝔪`, then `PadicInt.toZModPow M (abGalS_cycCharacter K S 2 g) = N(𝔠) mod 2^M`. -/
theorem cycCharacter_toZModPow_eq_absNorm (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS2 : Lib.Iwasawa.primesDividing K 2 ⊆ S) (M : ℕ)
    (𝔪 : Modulus K) (hsupp : 𝔪.support = S)
    (hL_fin : FiniteDimensional K (Lib.Iwasawa.cycPowSubfield K (AlgebraicClosure K) 2 M))
    (hL_ab : IsAbelianGalois K (Lib.Iwasawa.cycPowSubfield K (AlgebraicClosure K) 2 M))
    (hadm : letI : NumberField (Lib.Iwasawa.cycPowSubfield K (AlgebraicClosure K) 2 M) :=
        NumberField.of_module_finite K _
      IsAdmissibleModulus K (Lib.Iwasawa.cycPowSubfield K (AlgebraicClosure K) 2 M) 𝔪)
    (g : abGaloisGroupS K S) (𝔠 : integralIdealsPrimeTo 𝔪) (h𝔠p : 𝔠.1.IsPrime)
    (hcls : idealClass 𝔪 𝔠 = abGalS_toRayClass K S 𝔪 hsupp.subset g) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    PadicInt.toZModPow M (Lib.Iwasawa.abGalS_cycCharacter K S 2 g : ℤ_[2]) =
      (Ideal.absNorm 𝔠.1 : ZMod (2 ^ M)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L_M := Lib.Iwasawa.cycPowSubfield K (AlgebraicClosure K) 2 M
  have : NumberField L_M := NumberField.of_module_finite K L_M
  have hLM_le : L_M ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _) :=
    (cycPowSubfield_props K S hS2 M).2.2
  have hart : rayClassArtinMap 𝔪 hadm (idealClass 𝔪 𝔠) =
      Lib.Iwasawa.abGalS_resToSub K S L_M hLM_le g := by
    rw [hcls]
    exact rayClassArtinMap_abGalS_toRayClass K S 𝔪 hsupp.subset L_M hLM_le hadm g
  -- Pick a primitive `2^M`-th root of unity `ζ` in `L_M` (and hence in `𝓞 L_M` and `M_S`)
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (2 ^ M)
  have hζ₀_mem : ζ₀ ∈ L_M := IntermediateField.subset_adjoin K _ hζ₀.pow_eq_one
  let ζL : L_M := ⟨ζ₀, hζ₀_mem⟩
  have hζL_pow : ζL ^ 2 ^ M = 1 := Subtype.ext hζ₀.pow_eq_one
  have hζL_int : IsIntegral ℤ ζL :=
    IsIntegral.of_pow (pow_pos (by norm_num) M) (hζL_pow ▸ isIntegral_one)
  let ζO : 𝓞 L_M := ⟨ζL, hζL_int⟩
  have hζO_pow : ζO ^ 2 ^ M = 1 := Subtype.ext hζL_pow
  -- Pick a prime `Q` of `𝓞 L_M` above `𝔠`
  have h𝔠_ne : 𝔠.1 ≠ ⊥ := ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr 𝔠.2).1
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (𝔠.1.primesOver (𝓞 L_M)))
  have hFrob := isArithFrobAt_rayClassArtinMap_idealClass hadm 𝔠 Q
  set τ := rayClassArtinMap 𝔪 hadm (idealClass 𝔪 𝔠)
  have hFrob_ζ : τ • ζO - ζO ^ Ideal.absNorm 𝔠.1 ∈ Q := by
    have hx := hFrob ζO
    change τ • ζO - ζO ^ Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ∈ Q at hx
    rwa [← Ideal.over_def Q 𝔠.1, ← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot h𝔠_ne] at hx
  have h2_not_Q : (2 : 𝓞 L_M) ∉ Q := by
    intro h2Q
    have h2K : (2 : 𝓞 K) ∈ 𝔠.1 := by
      have : (2 : 𝓞 K) ∈ Q.under (𝓞 K) := by
        change algebraMap (𝓞 K) (𝓞 L_M) (2 : 𝓞 K) ∈ Q
        rwa [map_ofNat]
      rwa [← Ideal.over_def Q 𝔠.1] at this
    let v : HeightOneSpectrum (𝓞 K) := ⟨𝔠.1, h𝔠p, h𝔠_ne⟩
    have hvS : v ∈ 𝔪.support := hsupp ▸ hS2 (Lib.Iwasawa.mem_primesDividing.mpr h2K)
    exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔠.2)).2 v hvS dvd_rfl
  -- Show `τ • ζO = ζO ^ N(𝔠)` via `eq_one_of_pow_two_pow_eq_one_of_sub_one_mem`
  have hτ_pow : (τ • ζO) ^ 2 ^ M = 1 := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [map_pow, NumberField.algebraMap_smul_eq_apply, ← map_pow, map_one]
    change τ (ζL ^ 2 ^ M) = 1
    rw [hζL_pow, map_one]
  -- Multiply by `ζO ^ (2^M * N(𝔠) - N(𝔠))` to get a ratio `η`
  let inv_pow : 𝓞 L_M := ζO ^ (2 ^ M * Ideal.absNorm 𝔠.1 - Ideal.absNorm 𝔠.1)
  have hinv_mul : ζO ^ Ideal.absNorm 𝔠.1 * inv_pow = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) M)),
      pow_mul, hζO_pow, one_pow]
  let η : 𝓞 L_M := (τ • ζO) * inv_pow
  have hη_pow : η ^ 2 ^ M = 1 := by
    rw [mul_pow, hτ_pow, one_mul, ← pow_mul, mul_comm, pow_mul, hζO_pow, one_pow]
  have hη_mem : η - 1 ∈ Q := by
    have heq : η - 1 = (τ • ζO - ζO ^ Ideal.absNorm 𝔠.1) * inv_pow := by
      rw [sub_mul, hinv_mul]
    rw [heq]
    exact Q.mul_mem_right _ hFrob_ζ
  have hη1 : η = 1 := eq_one_of_pow_two_pow_eq_one_of_sub_one_mem h2_not_Q hη_pow hη_mem
  have hτζO : τ • ζO = ζO ^ Ideal.absNorm 𝔠.1 := by
    calc τ • ζO = (τ • ζO) * 1 := (mul_one _).symm
      _ = (τ • ζO) * (inv_pow * ζO ^ Ideal.absNorm 𝔠.1) := by rw [mul_comm inv_pow, hinv_mul]
      _ = η * ζO ^ Ideal.absNorm 𝔠.1 := by rw [mul_assoc]
      _ = ζO ^ Ideal.absNorm 𝔠.1 := by rw [hη1, one_mul]
  have hτζ : (τ ζL : AlgebraicClosure K) = ζ₀ ^ Ideal.absNorm 𝔠.1 := by
    have h := congrArg (algebraMap (𝓞 L_M) L_M) hτζO
    rw [NumberField.algebraMap_smul_eq_apply, map_pow] at h
    exact congrArg Subtype.val h
  -- Compare with `abGalS_cycCharacter` on `M_S`
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  let M_S := maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)
  have : ∀ i : ℕ, HasEnoughRootsOfUnity M_S (2 ^ i) := fun i ↦ by
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (2 ^ i)
    have hξ_mem : ξ ∈ M_S :=
      mem_maxUnramifiedOutside_of_pow_eq_one hξ.pow_eq_one (pow_ne_zero i two_ne_zero)
        fun v hv hpow ↦ by
          have h2 : (2 : 𝓞 K) ∈ v.asIdeal := by
            rw [Nat.cast_pow, Nat.cast_ofNat] at hpow
            exact v.isPrime.mem_of_pow_mem i hpow
          exact hv (Finset.mem_coe.mpr (hS2 (Lib.Iwasawa.mem_primesDividing.mpr h2)))
    let ξS : M_S := ⟨ξ, hξ_mem⟩
    have hξS : IsPrimitiveRoot ξS (2 ^ i) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hξ
    exact ⟨⟨ξS, hξS⟩, rootsOfUnity.isCyclic _ _⟩
  let ζS : M_S := ⟨ζ₀, hLM_le hζ₀_mem⟩
  have hζS_pow : ζS ^ 2 ^ M = 1 := Subtype.ext hζ₀.pow_eq_one
  have hspec := cyclotomicCharacter.spec 2 (n := M) σ.toRingEquiv ζS hζS_pow
  have hσ_eq_τ : (σ ζS : AlgebraicClosure K) = (τ ζL : AlgebraicClosure K) := by
    rw [hart]
    exact (abGalS_resToSub_coe S L_M hLM_le σ ζL).symm
  have hcyc_eq : (Lib.Iwasawa.abGalS_cycCharacter K S 2 (QuotientGroup.mk σ) : ℤ_[2]) =
      (cyclotomicCharacter M_S 2 σ.toRingEquiv : ℤ_[2]) := rfl
  rw [hcyc_eq]
  have hpow_eq : ζ₀ ^ (PadicInt.toZModPow M (cyclotomicCharacter M_S 2 σ.toRingEquiv : ℤ_[2])).val =
      ζ₀ ^ Ideal.absNorm 𝔠.1 := by
    have h1 : (σ ζS : AlgebraicClosure K) =
        ζ₀ ^ (PadicInt.toZModPow M (cyclotomicCharacter M_S 2 σ.toRingEquiv : ℤ_[2])).val := by
      have h := congrArg Subtype.val hspec
      simpa [ζS] using h
    rw [← h1, hσ_eq_τ, hτζ]
  rw [pow_eq_pow_mod (Ideal.absNorm 𝔠.1) hζ₀.pow_eq_one] at hpow_eq
  have hval_eq := hζ₀.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (pow_pos (by norm_num) M)) hpow_eq
  rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow M _), hval_eq, ZMod.natCast_mod]

/-! ### Section 5: `sDepletedHeckeL` as a ray-class partial-zeta sum for arbitrary `ℂ`-valued `ψ` -/

theorem galHeckeCharOfAbSub_isUnramifiedAt {K : Type} [Field K] [NumberField K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (ψ : (L ≃ₐ[K] L) →* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
    (hv : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    (Lib.Iwasawa.galHeckeCharOfAbSub K L ψ).IsUnramifiedAt v := by
  have : NumberField L := NumberField.of_module_finite K L
  rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]
  intro u
  have hu_unit : IsUnit ((u : v.adicCompletionIntegers K) : v.adicCompletion K) :=
    IsUnit.map (v.adicCompletionIntegers K).subtype u.isUnit
  have hu_val : Valued.v ((u : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
  have hu_valu : ValuativeRel.valuation (v.adicCompletion K) (hu_unit.unit : v.adicCompletion K) = 1 := by
    have heqv : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).IsEquiv
        (ValuativeRel.valuation (v.adicCompletion K)) := ValuativeRel.isEquiv _ _
    exact le_antisymm
      (by have h := (heqv (hu_unit.unit : v.adicCompletion K) 1).mp; rw [map_one, map_one] at h; exact h hu_val.le)
      (by have h := (heqv 1 (hu_unit.unit : v.adicCompletion K)).mp; rw [map_one, map_one] at h; exact h hu_val.ge)
  have hu_norm : normalizedValuation (v.adicCompletion K) hu_unit.unit = 1 :=
    (TauCeti.normalizedValuation_eq_one_iff hu_unit.unit).mpr hu_valu
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have hw_lies : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
  have hw_unr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := hv w.asIdeal w.isPrime hw_lies
  have hart_loc : localArtinAt K L v hu_unit.unit = 1 :=
    localArtinAt_eq_one_of_normalizedValuation_eq_one v w hu_norm
  have hart_glob : ideleClassArtinMap K L
      (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v hu_unit.unit) = 1 := by
    refine Group.Abelianization.of_injective ?_
    have h1 := of_ideleClassArtinMap K L IsSepClosed.lift
      (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v hu_unit.unit)
    rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul] at h1
    rw [IdeleClassGroup.ofAdicCompletion_apply, h1, hart_loc, map_one]
  change (NumberField.HeckeCharacter.restrict (Lib.Iwasawa.galHeckeCharOfAbSub K L ψ) v)
      (hu_unit.unit : v.adicCompletion K) = 1
  rw [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  dsimp only [MonoidHom.comp_apply, MonoidHom.coe_toHomUnits, Lib.Iwasawa.galHeckeCharOfAbSub,
    ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hart_glob, map_one, Units.val_one]

theorem galHeckeCharOfAbSub_localValue {K : Type} [Field K] [NumberField K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (ψ : (L ≃ₐ[K] L) →* ℂˣ) (𝔪 : Modulus K)
    (hadm : letI : NumberField L := NumberField.of_module_finite K L; IsAdmissibleModulus K L 𝔪)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ 𝔪.support) :
    have : NumberField L := NumberField.of_module_finite K L
    (Lib.Iwasawa.galHeckeCharOfAbSub K L ψ).localValue v =
      (ψ (rayClassArtinMap 𝔪 hadm (idealClass 𝔪
        ⟨v.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩)) : ℂ) := by
  have : NumberField L := NumberField.of_module_finite K L
  have hv_unr : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := fun Q hQp hQl ↦ by
    let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    have hw : w.under (𝓞 K) ∉ 𝔪.support := by
      have hEq : w.under (𝓞 K) = v := HeightOneSpectrum.ext hQl.over.symm
      rwa [hEq]
    exact hadm.isUnramifiedAt_of_notMem_support hw w
  have hu : (Lib.Iwasawa.galHeckeCharOfAbSub K L ψ).IsUnramifiedAt v :=
    galHeckeCharOfAbSub_isUnramifiedAt L ψ v hv_unr
  obtain ⟨π, hπ_tau, hprime⟩ := exists_isUniformizer_primeIdeleClass_eq K v
  -- Bridge `TauCeti.IsUniformizer` to `Valued.v.IsUniformizer`
  have hπ_val : (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))).IsUniformizer (π : v.adicCompletion K) := by
    have hnorm : normalizedValuation (v.adicCompletion K) π = Multiplicative.ofAdd (1 : ℤ) :=
      (TauCeti.isUniformizer_def π).mp hπ_tau
    have hvwz : normalizedValuationWithZero (v.adicCompletion K) (π : v.adicCompletion K) =
        WithZero.exp (1 : ℤ) := by
      rw [normalizedValuationWithZero_coe, hnorm]
      rfl
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at hvwz
    have hv_eq : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
      have h1 := congrArg (·⁻¹) hvwz
      simpa using h1
    rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      ⟨(π : v.adicCompletion K), hv_eq⟩]
    exact hv_eq
  rw [hu.localValue_eq (π : v.adicCompletion K) hπ_val]
  simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
    NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
    MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, dite_eq_left π.isUnit]
  have hunit_eq : π.isUnit.unit = π := Units.ext rfl
  rw [hunit_eq]
  change (ψ (ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)) : ℂ) = _
  rw [← hprime, ← rayClassArtinMap_rayClassQuotient hadm]
  congr 3
  let Iv : integralIdealsPrimeTo 𝔪 :=
    ⟨v.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩
  rw [idealClass_apply]
  exact rayClassQuotient_primeIdeleClass (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support Iv)
    (NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support Iv)

open Classical in
/-- Exact evaluation of `sDepletedHeckeL S (galHeckeCharOfAbSub K L ψ) hfin (1 - n)` as a finite
ray-class partial-zeta sum over `RayClassGroup 𝔪` for any full-real admissible modulus `𝔪` with
`𝔪.support = S` and any `n ≥ 1`. -/
theorem sDepletedHeckeL_eq_rayZetaSum {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (ψ : (L ≃ₐ[K] L) →* ℂˣ)
    (hfin : HeckeCharacterIsFiniteOrder (Lib.Iwasawa.galHeckeCharOfAbSub K L ψ))
    (𝔪 : Modulus K) (hreal : IsFullRealModulus 𝔪) (hsupp : 𝔪.support = S)
    (hadm : letI : NumberField L := NumberField.of_module_finite K L; IsAdmissibleModulus K L 𝔪)
    {n : ℕ} (hn : 1 ≤ n) :
    have : NumberField L := NumberField.of_module_finite K L
    letI := Fintype.ofFinite (RayClassGroup 𝔪)
    Lib.Iwasawa.sDepletedHeckeL S (Lib.Iwasawa.galHeckeCharOfAbSub K L ψ) hfin
        (1 - (n : ℤ) : ℂ) =
      ∑ b : RayClassGroup 𝔪,
        (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * (rayZetaValMod 𝔪 b n hn : ℂ) := by
  have : NumberField L := NumberField.of_module_finite K L
  let : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  let χ := Lib.Iwasawa.galHeckeCharOfAbSub K L ψ
  let χa := New.Tower.toAlpogeHecke χ hfin
  -- Multiplicative ideal weight for `χ`
  let wχ : MultiplicativeIdealWeight K :=
    { toMonoidWithZeroHom :=
        { toFun := χa.coeff
          map_zero' := χa.coeff_bot
          map_one' := by rw [Ideal.one_eq_top]; exact χa.coeff_top
          map_mul' := χa.coeff_mul }
      finite_setOf_apply_eq_zero := by
        let cond := χa.conductor
        have hcond_ne : cond ≠ ⊥ := GroundTheory.Global.HeckeCharacter.conductor_ne_bot _
        have hcond_pos : 0 < Ideal.absNorm cond :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hcond_ne)
        refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
          (Ideal.absNorm cond)).subset fun v hv ↦ ?_
        have hdvd : v.asIdeal ∣ cond := by
          by_contra hndvd
          have hne : χa.coeff v.asIdeal ≠ 0 := by
            rw [GroundTheory.Global.HeckeCharacter.coeff_asIdeal_of_not_dvd _ hndvd]
            exact Circle.coe_ne_zero _
          exact hne hv
        exact Nat.le_of_dvd hcond_pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)) }
  -- Agreement of `wχ` with `ψ ∘ rayClassArtinMap 𝔪 hadm ∘ idealClass 𝔪` on `integralIdealsPrimeTo 𝔪`
  have hwχ_eq : ∀ I : integralIdealsPrimeTo 𝔪,
      wχ I.1 = (ψ (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 I)) : ℂ) := by
    intro I
    have hind : ∀ (J : Ideal (𝓞 K))
        (hJp : Ideal.IsPrimeTo J (𝔪.support : Set (HeightOneSpectrum (𝓞 K)))),
        wχ J = (ψ (rayClassArtinMap 𝔪 hadm
          (idealClass 𝔪 ⟨J, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hJp⟩)) : ℂ) := by
      intro J hJp
      refine hJp.induction_on
        (motive := fun x ↦ ∀ hx : Ideal.IsPrimeTo x (𝔪.support : Set (HeightOneSpectrum (𝓞 K))),
          wχ x = (ψ (rayClassArtinMap 𝔪 hadm
            (idealClass 𝔪 ⟨x, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩)) : ℂ))
        (fun hx ↦ ?_) (fun P J₀ hP_not hJ₀_cop ih hx ↦ ?_) hJp
      · have h1 : (⟨⊤, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
            integralIdealsPrimeTo 𝔪) = 1 := Subtype.ext Ideal.one_eq_top.symm
        rw [wχ.apply_top, h1, map_one, map_one, map_one, Units.val_one]
      · have hP_mem : P.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
          NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
            (Ideal.isPrimeTo_asIdeal_iff.mpr hP_not)
        have hJ₀_mem : J₀ ∈ integralIdealsPrimeTo 𝔪 :=
          NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hJ₀_cop
        have hmul_sub : (⟨P.asIdeal * J₀,
              NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
              integralIdealsPrimeTo 𝔪) =
            ⟨P.asIdeal, hP_mem⟩ * ⟨J₀, hJ₀_mem⟩ := Subtype.ext rfl
        rw [map_mul, hmul_sub, map_mul, map_mul, map_mul, Units.val_mul, ih hJ₀_cop]
        congr 1
        have hP_unr : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal := fun Q hQp hQl ↦ by
          let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q⟩
          have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
          have hw : w.under (𝓞 K) ∉ 𝔪.support := by
            have hEq : w.under (𝓞 K) = P := HeightOneSpectrum.ext hQl.over.symm
            rwa [hEq]
          exact hadm.isUnramifiedAt_of_notMem_support hw w
        have hPu : χ.IsUnramifiedAt P := galHeckeCharOfAbSub_isUnramifiedAt L ψ P hP_unr
        change χa.coeff P.asIdeal = _
        rw [New.Tower.alpogeCoeff_asIdeal_eq χ hfin P, ite_eq_left hPu]
        exact galHeckeCharOfAbSub_localValue L ψ 𝔪 hadm P hP_not
    exact hind I.1 (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp I.2)
  -- Pick representative ideal per ray class `b : RayClassGroup 𝔪`
  let rep : RayClassGroup 𝔪 → integralIdealsPrimeTo 𝔪 := fun b ↦ (idealClass_surjective 𝔪 b).choose
  have hrep : ∀ b : RayClassGroup 𝔪, idealClass 𝔪 (rep b) = b :=
    fun b ↦ (idealClass_surjective 𝔪 b).choose_spec
  let Z : RayClassGroup 𝔪 → ℂ → ℂ := fun b ↦
    canonicalRayZeta K 𝔪.finitePart (rep b).1 𝔪.finitePart_ne_bot
      ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr (rep b).2)
  have hZ : ∀ b : RayClassGroup 𝔪, IsRayZeta 𝔪.finitePart (rep b).1 (Z b) := fun b ↦
    isRayZeta_canonicalRayZeta K 𝔪.finitePart (rep b).1 𝔪.finitePart_ne_bot _
  let L_lhs : ℂ → ℂ := fun s ↦ ∑ b : RayClassGroup 𝔪, (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * Z b s
  let L_rhs : ℂ → ℂ := fun s ↦ Lib.Iwasawa.sDepletedHeckeL S χ hfin s
  have hdiff_lhs : DifferentiableOn ℂ L_lhs {1}ᶜ := fun s hs ↦
    DifferentiableWithinAt.fun_sum fun b _ ↦
      (differentiableWithinAt_const _).mul ((hZ b).1 s hs)
  have hdiff_rhs : DifferentiableOn ℂ L_rhs {1}ᶜ := by
    have hdiff_prod : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), DifferentiableOn ℂ (fun s : ℂ ↦ ∏ v ∈ T,
        ((1 : ℂ) - Lib.Iwasawa.localEulerCoeff χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) {1}ᶜ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
      | insert P s_fin hPs ih =>
        have hNP : ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
        have hfac : DifferentiableOn ℂ (fun s : ℂ ↦
            (1 : ℂ) - Lib.Iwasawa.localEulerCoeff χ P * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) {1}ᶜ :=
          ((differentiable_const _).sub ((differentiable_const _).mul
            (Differentiable.const_cpow differentiable_neg (Or.inl hNP)))).differentiableOn
        have hfun : (fun s : ℂ ↦ ∏ v ∈ insert P s_fin,
            ((1 : ℂ) - Lib.Iwasawa.localEulerCoeff χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
            (fun s : ℂ ↦ ((1 : ℂ) - Lib.Iwasawa.localEulerCoeff χ P *
              (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) *
              ∏ v ∈ s_fin, ((1 : ℂ) - Lib.Iwasawa.localEulerCoeff χ v *
                (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) :=
          funext fun s ↦ Finset.prod_insert hPs
        rw [hfun]
        exact hfac.mul ih
    exact (New.Tower.heckeLContinued_differentiableOn χ hfin).mul (hdiff_prod S)
  have heq_gt : ∀ s : ℂ, 1 < s.re → L_lhs s = L_rhs s := by
    intro s hs
    have hsum_wχ : Summable (idealTerm K wχ.toIdealArithmeticFunction s) := by
      refine summable_idealTerm_of_bounded_of_one_lt_re (C := 1) (fun I ↦ ?_) hs
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      exact χa.norm_coeff_le I.1
    have hL_wχ : LSeries (normCoeff K wχ.toIdealArithmeticFunction) s = New.Tower.heckeLContinued χ hfin s := by
      rw [New.Tower.heckeLContinued_eq_LSeries χ hfin hs]
      refine LSeries_congr (fun {m} hm ↦ ?_) s
      rw [normCoeff_eq_sum_normFiber, New.Tower.heckeLFunction_eq_alpogeLCoeff χ hfin m,
        GroundTheory.Global.HeckeCharacter.LCoeff]
      let e : normFiber K m ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
        { toFun := fun I ↦ ⟨I.1.1, (mem_normFiber K).mp I.2⟩
          invFun := fun I ↦
            ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero fun h ↦
              hm (by rw [← I.2, h, Ideal.zero_eq_bot, Ideal.absNorm_bot])⟩,
              (mem_normFiber K).mpr I.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← e.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      rfl
    have hrest := MultiplicativeIdealWeight.LSeries_restrictAway wχ S hsum_wχ
    rw [hL_wχ] at hrest
    let wχ_res := wχ.restrictAway S S.finite_toSet
    have hsum_res : Summable (idealTerm K wχ_res.toIdealArithmeticFunction s) := by
      have hdata : EulerProductData.ofMultiplicativeIdealWeight wχ_res =
          (EulerProductData.ofMultiplicativeIdealWeight wχ).restrictAway ↑S :=
        EulerProductData.ext fun I ↦ by simp [wχ_res]
      rw [show wχ_res.toIdealArithmeticFunction =
          (EulerProductData.ofMultiplicativeIdealWeight wχ_res).toIdealArithmeticFunction by simp,
        hdata]
      exact EulerProductData.summable_idealTerm_restrictAway
        (EulerProductData.ofMultiplicativeIdealWeight wχ) ↑S (by simpa using hsum_wχ)
    have hnorm_res := LSeries_normCoeff K hsum_res
    have h_rhs_eq : L_rhs s = New.Tower.heckeLContinued χ hfin s *
        ∏ v ∈ S, (1 - wχ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s) := by
      refine congrArg (New.Tower.heckeLContinued χ hfin s * ·) (Finset.prod_congr rfl fun v _ ↦ ?_)
      have hc_eq : wχ v.asIdeal = Lib.Iwasawa.localEulerCoeff χ v :=
        New.Tower.alpogeCoeff_asIdeal_eq χ hfin v
      rw [← hc_eq, div_eq_mul_inv, ← Complex.cpow_neg]
    rw [h_rhs_eq, ← hrest, hnorm_res]
    have hZ_sum : ∀ b : RayClassGroup 𝔪, HasSum
        (fun I : (Ideal (𝓞 K))⁰ ↦
          if CoprimeTo K 𝔪.finitePart I.1 ∧ RayRel K 𝔪.finitePart I.1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0)
        ((ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * Z b s) := by
      intro b
      let ι : {I : Ideal (𝓞 K) // CoprimeTo K 𝔪.finitePart I ∧ RayRel K 𝔪.finitePart I (rep b).1} →
          (Ideal (𝓞 K))⁰ := fun I ↦ ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1.1⟩
      have hinj : Function.Injective ι := fun x y hxy ↦
        Subtype.ext (congrArg (fun z : (Ideal (𝓞 K))⁰ ↦ z.1) hxy)
      rw [← hinj.hasSum_iff (f := fun I : (Ideal (𝓞 K))⁰ ↦
          if CoprimeTo K 𝔪.finitePart I.1 ∧ RayRel K 𝔪.finitePart I.1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0) (fun I hI ↦ by
            rw [ite_eq_right]
            intro hmem
            exact hI ⟨⟨I.1, hmem⟩, rfl⟩)]
      have hcomp : (fun I : {I : Ideal (𝓞 K) // CoprimeTo K 𝔪.finitePart I ∧ RayRel K 𝔪.finitePart I (rep b).1} ↦
          if CoprimeTo K 𝔪.finitePart (ι I).1 ∧ RayRel K 𝔪.finitePart (ι I).1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm (ι I).1 : ℕ) : ℂ) ^ (-s)
          else 0) =
          fun I ↦ (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
        funext I
        exact ite_eq_left I.2
      rw [Function.comp_def, hcomp]
      exact ((hZ b).2 s hs).mul_left _
    have htotal := hasSum_sum (s := Finset.univ)
      fun b (_ : b ∈ (Finset.univ : Finset (RayClassGroup 𝔪))) ↦ hZ_sum b
    have hterm_eq : (fun I : (Ideal (𝓞 K))⁰ ↦
        ∑ b : RayClassGroup 𝔪,
          if CoprimeTo K 𝔪.finitePart I.1 ∧ RayRel K 𝔪.finitePart I.1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0) =
        idealTerm K wχ_res.toIdealArithmeticFunction s := by
      funext I
      rw [idealTerm_def, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.restrictAway_apply]
      by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (S : Set (HeightOneSpectrum (𝓞 K)))
      · rw [ite_eq_left hI]
        have hImem : (I : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo 𝔪 :=
          NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr (hsupp ▸ hI)
        have hIcop : CoprimeTo K 𝔪.finitePart I.1 :=
          (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr hImem
        let b₀ := idealClass 𝔪 ⟨I.1, hImem⟩
        have hrel₀ : RayRel K 𝔪.finitePart I.1 (rep b₀).1 :=
          (idealClass_eq_iff_rayRel 𝔪 hreal).mp (hrep b₀).symm
        rw [Finset.sum_eq_single b₀]
        · rw [ite_eq_left ⟨hIcop, hrel₀⟩, div_eq_mul_inv, ← Complex.cpow_neg]
          congr 1
          exact (hwχ_eq ⟨I.1, hImem⟩).symm
        · intro b _ hb
          rw [ite_eq_right]
          rintro ⟨_, hIb⟩
          have heq : idealClass 𝔪 ⟨I.1, hImem⟩ = idealClass 𝔪 (rep b) :=
            (idealClass_eq_iff_rayRel 𝔪 hreal).mpr hIb
          rw [hrep b] at heq
          exact hb heq.symm
        · simp
      · rw [ite_eq_right hI, zero_div]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right]
        intro hmem
        have hI' := NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp
          ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hmem.1)
        exact hI (hsupp ▸ hI')
    rw [hterm_eq] at htotal
    exact htotal.tsum_eq.symm
  have h1n_ne : (1 - (n : ℤ) : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    intro h
    have hC : ((1 - (n : ℤ) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by simpa using h
    have hZ_eq : (1 - (n : ℤ)) = 1 := Int.cast_injective hC
    omega
  have heq := (Integrality.eqOn_compl_one hdiff_lhs hdiff_rhs heq_gt h1n_ne).symm
  refine heq.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  congr 1
  have hcast : (1 - (n : ℤ) : ℂ) = 1 - (n : ℂ) := by push_cast; rfl
  rw [hcast]
  dsimp only [Z]
  rw [canonicalRayZeta_at_one_sub _ _ _ _ _ n hn]
  conv_rhs => rw [← hrep b]
  rw [rayZetaValMod_idealClass 𝔪 hreal (rep b) n hn]

end Lib.DeligneRibet.PadicLFunction
