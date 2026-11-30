module

public import Lib.DeligneRibet.Bridge
public import Lib.DeligneRibet.PadicLFunction.ShintaniCongruence
public import Lib.BrumerStark.IwasawaStickelberger
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.RingTheory.DedekindDomain.Ideal.Congruence

/-!
# Ray-Class and `rayZetaValMod` Bridge

Connects full-real ray class groups `RayClassGroup 𝔪` to `RayRel` and canonical
ray-class partial-zeta values `rayZetaValMod`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain
open Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
  TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField BigOperators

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

end Lib.DeligneRibet.PadicLFunction
