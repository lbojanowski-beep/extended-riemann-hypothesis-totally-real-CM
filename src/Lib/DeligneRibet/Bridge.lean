module

public import Lib.DeligneRibet.NotDvdAbsNorm
public import Lib.LFunctions.Hecke
public import Lib.BrumerStark.Annihilator
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import Lib.TateThesis.HeckeCharRayClass
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.Frobenius

/-!
# Bridge from `Lib.DeligneRibet` to `heckeLContinued` and `New.Tower.IsStickelbergerAnnihilator`

Connects the self-contained Shintani / Deligne–Ribet partial-zeta stack (`Lib.DeligneRibet.*`)
to `New.Tower.heckeLContinued` (`Lib.LFunctions.Hecke`) and `New.Tower.IsStickelbergerAnnihilator`
(`New.Analytic.Interfaces`).

## Main results

* `Lib.DeligneRibet.rayRel_idealClass_eq`: ideals related by `RayRel F 𝔪.finitePart` define the
  same class in `RayClassGroup 𝔪`.
* `Lib.DeligneRibet.two_pow_conductor_isAdmissible`: any abelian extension `H / F` unramified
  outside `2` admits a modulus `𝔪₀` whose finite part is `Ideal.span {(2 : 𝓞 F) ^ N}` (`N ≥ 1`)
  and whose infinite part consists of all real places of `F`.
* `Lib.DeligneRibet.heckeLContinued_mul_deletedTwo_eq_rayZetaSum`: the `(S₂)`-depleted
  continuation of `L(s, χ)` equals a ray-class partial-zeta linear combination on `ℂ \ {1}`.
* `Lib.DeligneRibet.exists_isStickelbergerAnnihilator`: unconditional construction of an
  integral group-ring element `Θ : MonoidAlgebra ℤ (H ≃ₐ[F] H)` satisfying
  `New.Tower.IsStickelbergerAnnihilator p₁ p₂ Θ` for every totally real `F`, abelian Galois extension
  `H / F` unramified outside primes above `2`, and distinct odd rational primes `p₁ ≠ p₂`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain Filter Set
open Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
  GlobalTheory.CompanionTheory.DegOneRay
  TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField BigOperators AdicCompletionExtension

namespace Lib.DeligneRibet

/-! ### Section 1: Modulus, `RayRel`, and `abelianConductor` helpers -/

private lemma coprimeTo_iff_mem_integralIdealsPrimeTo {F : Type} [Field F] [NumberField F]
    (𝔪 : Modulus F) {I : Ideal (𝓞 F)} :
    CoprimeTo F 𝔪.finitePart I ↔ I ∈ integralIdealsPrimeTo 𝔪 := by
  rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
  rfl

private lemma coprimeTo_two_pow_iff_notMem {F : Type} [Field F] [NumberField F]
    {N : ℕ} (hN : 1 ≤ N) (P : HeightOneSpectrum (𝓞 F)) :
    (2 : 𝓞 F) ∈ P.asIdeal ↔ P.asIdeal ∣ Ideal.span {(2 : 𝓞 F) ^ N} := by
  constructor
  · intro h2
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact P.asIdeal.pow_mem_of_mem h2 N hN
  · intro hdvd
    have hpow : (2 : 𝓞 F) ^ N ∈ P.asIdeal :=
      Ideal.span_singleton_le_iff_mem _ |>.mp (Ideal.le_of_dvd hdvd)
    exact P.isPrime.mem_of_pow_mem N hpow

private lemma coprimeTo_span_two_pow_of_notMem {F : Type} [Field F] [NumberField F]
    {N : ℕ} {P : HeightOneSpectrum (𝓞 F)} (h2 : (2 : 𝓞 F) ∉ P.asIdeal) :
    CoprimeTo F (Ideal.span {(2 : 𝓞 F) ^ N}) P.asIdeal := by
  refine ⟨P.ne_bot, ?_⟩
  have hcop : P.asIdeal ⊔ Ideal.span {(2 : 𝓞 F)} = ⊤ := by
    by_contra hne
    have heq := P.isMaximal.eq_of_le hne le_sup_left
    exact h2 (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  rw [← Ideal.span_singleton_pow, ← Ideal.isCoprime_iff_sup_eq]
  exact (Ideal.isCoprime_iff_sup_eq.mpr hcop).pow_right

private lemma coprimeTo_of_le {F : Type} [Field F] [NumberField F] {𝔣₁ 𝔣₂ I : Ideal (𝓞 F)}
    (hle : 𝔣₁ ≤ 𝔣₂) (hI : CoprimeTo F 𝔣₁ I) : CoprimeTo F 𝔣₂ I :=
  ⟨hI.1, top_le_iff.mp (hI.2.ge.trans (sup_le_sup_left hle _))⟩

private lemma mapRingEquiv_eq_smul {F H : Type} [Field F] [Field H] [Algebra F H]
    (σ : H ≃ₐ[F] H) (x : 𝓞 H) :
    NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x = σ • x := by
  apply NumberField.RingOfIntegers.coe_injective
  rw [NumberField.algebraMap_smul_eq_apply]
  rfl

/-- Ideals related by `RayRel F 𝔪.finitePart` define the same class in `RayClassGroup 𝔪`. -/
theorem rayRel_idealClass_eq {F : Type} [Field F] [NumberField F]
    (𝔪 : Modulus F) {I J : integralIdealsPrimeTo 𝔪}
    (hrel : RayRel F 𝔪.finitePart I.1 J.1) :
    idealClass 𝔪 I = idealClass 𝔪 J := by
  obtain ⟨a, b, ha0, hb0, ha1, hb1, hpos, hab⟩ := hrel
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha0
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0
  let ua : Fˣ := Units.mk0 (a : F) haF
  let ub : Fˣ := Units.mk0 (b : F) hbF
  have hua : ua ∈ congruenceSubgroup 𝔪 := by
    rw [mem_congruenceSubgroup, isCongrOne_iff_mem_congruenceSubgroup_and_pos]
    refine ⟨(Ideal.mem_congruenceSubgroup_iff_sub_one_mem (m := 𝔪.finitePart)
      (hm := 𝔪.finitePart_ne_bot) (a := a) rfl).mpr ha1, fun w _ ↦ ?_⟩
    exact (hpos (InfinitePlace.embedding_of_isReal w.property)).1
  have hub : ub ∈ congruenceSubgroup 𝔪 := by
    rw [mem_congruenceSubgroup, isCongrOne_iff_mem_congruenceSubgroup_and_pos]
    refine ⟨(Ideal.mem_congruenceSubgroup_iff_sub_one_mem (m := 𝔪.finitePart)
      (hm := 𝔪.finitePart_ne_bot) (a := b) rfl).mpr hb1, fun w _ ↦ ?_⟩
    exact (hpos (InfinitePlace.embedding_of_isReal w.property)).2
  have hx_congr : IsCongrOne 𝔪 (ub * ua⁻¹) :=
    mem_congruenceSubgroup.mp ((congruenceSubgroup 𝔪).mul_mem hub ((congruenceSubgroup 𝔪).inv_mem hua))
  have hIJ_mem : NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support I *
      (NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support J)⁻¹ ∈ ray 𝔪 := by
    rw [mem_ray_iff]
    refine ⟨ub * ua⁻¹, hx_congr, Units.ext ?_⟩
    have hIJ_coe : (((NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support I *
        (NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support J)⁻¹ :
          idealsPrimeTo 𝔪) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
          FractionalIdeal (𝓞 F)⁰ F) =
        (I.1 : FractionalIdeal (𝓞 F)⁰ F) * (J.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
        TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
    rw [coe_toPrincipalIdeal, hIJ_coe]
    have hI0 : (I.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      (FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 F) (K := F)).mpr
        (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪 |>.mpr I.2).1
    have hJ0 : (J.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      (FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 F) (K := F)).mpr
        (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪 |>.mpr J.2).1
    have hspan : FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I.1 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) * (J.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h := congrArg (fun M : Ideal (𝓞 F) ↦ (M : FractionalIdeal (𝓞 F)⁰ F)) hab
      simpa only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] using h
    have ha_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) ≠ 0 := by
      simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using haF
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F))⁻¹ =
      (I.1 : FractionalIdeal (𝓞 F)⁰ F) * (J.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹
    apply mul_right_cancel₀ hJ0
    rw [show (I.1 : FractionalIdeal (𝓞 F)⁰ F) * (J.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        (J.1 : FractionalIdeal (𝓞 F)⁰ F) = (I.1 : FractionalIdeal (𝓞 F)⁰ F) by
      rw [mul_assoc, inv_mul_cancel₀ hJ0, mul_one]]
    apply mul_right_cancel₀ ha_sp
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F))⁻¹ * (J.1 : FractionalIdeal (𝓞 F)⁰ F) *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F)
        = FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) * (J.1 : FractionalIdeal (𝓞 F)⁰ F) *
            ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F))⁻¹ *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F)) := by ring
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
            rw [inv_mul_cancel₀ ha_sp, mul_one, hspan]
      _ = (I.1 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) := by ring
  have h1 : idealClass 𝔪 I * (idealClass 𝔪 J)⁻¹ = 1 := by
    rw [idealClass_apply, idealClass_apply, ← map_inv, ← map_mul, rayClassMk_eq_one_iff]
    exact hIJ_mem
  exact mul_inv_eq_one.mp h1

/-- If `H / F` is an abelian Galois extension of number fields that is unramified outside primes
above `2`, then there exists `N ≥ 1` such that `𝔪₀` with finite part `Ideal.span {(2 : 𝓞 F) ^ N}`
and all real places of `F` in its infinite part is admissible for `H / F`. -/
theorem two_pow_conductor_isAdmissible {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (h_unr : ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime], Q.IsMaximal →
      (2 : 𝓞 F) ∉ Q.under (𝓞 F) → Algebra.IsUnramifiedAt (𝓞 F) Q) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ hbot : Ideal.span {(2 : 𝓞 F) ^ N} ≠ ⊥,
      IsAdmissibleModulus F H
        ⟨Ideal.span {(2 : 𝓞 F) ^ N}, hbot,
          (Set.finite_univ (α := {w : InfinitePlace F // w.IsReal})).toFinset⟩ := by
  let cond := abelianConductor F H
  let N : ℕ := max 1 (cond.support.sup cond.exponent)
  have hN1 : 1 ≤ N := le_max_left 1 _
  have h2ne : ((2 : 𝓞 F) ^ N) ≠ 0 := pow_ne_zero N (by norm_num)
  have hbot : Ideal.span {(2 : 𝓞 F) ^ N} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h2ne
  refine ⟨N, hN1, hbot, ?_⟩
  rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff]
  refine ⟨?_, fun w _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)⟩
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  refine Modulus.mem_finitePart_of_forall_mem_pow_exponent cond fun v hv ↦ ?_
  have hv_mem : v ∈ cond.support := (Modulus.mem_support_iff cond v).mpr hv
  have hv_pos : 0 < cond.exponent v := Modulus.exponent_pos_of_mem_support hv_mem
  have h2v : (2 : 𝓞 F) ∈ v.asIdeal := by
    by_contra h2not
    obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
    have hQ₀ne : Q₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀
    have hQ₀max : Q₀.IsMaximal := hQ₀p.isMaximal hQ₀ne
    have h2under : (2 : 𝓞 F) ∉ Q₀.under (𝓞 F) := by
      rwa [← Ideal.over_def Q₀ v.asIdeal]
    have hur : Algebra.IsUnramifiedAt (𝓞 F) Q₀ := h_unr Q₀ hQ₀max h2under
    let w : HeightOneSpectrum (𝓞 H) := ⟨Q₀, hQ₀p, hQ₀ne⟩
    have : w.asIdeal.LiesOver v.asIdeal := hQ₀lo
    have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
    have hexp0 : cond.exponent v = 0 := by
      rw [exponent_abelianConductor v w, TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff,
        TauCeti.isUnramified_iff_ramificationIndex_eq_one,
        HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]
      exact hur
    omega
  have hleN : cond.exponent v ≤ N := le_max_of_le_right (Finset.le_sup hv_mem)
  have hpow : (2 : 𝓞 F) ^ cond.exponent v ∈ v.asIdeal ^ cond.exponent v :=
    Ideal.pow_mem_pow h2v (cond.exponent v)
  have hmul : (2 : 𝓞 F) ^ N =
      (2 : 𝓞 F) ^ cond.exponent v * (2 : 𝓞 F) ^ (N - cond.exponent v) := by
    rw [← pow_add, Nat.add_sub_cancel' hleN]
  rw [hmul]
  exact Ideal.mul_mem_right _ _ hpow

/-! ### Section 2: `MultiplicativeIdealWeight` and ray-class partial-zeta L-series identity -/

open Classical in
/-- Package a finite-order Mathlib Hecke character unramified outside `2` as a
`TauCeti.MultiplicativeIdealWeight F`. -/
private def heckeIdealWeight {F : Type} [Field F] [NumberField F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ)
    (hunr : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∉ v.asIdeal → χ.IsUnramifiedAt v) :
    MultiplicativeIdealWeight F where
  toMonoidWithZeroHom :=
    { toFun := (New.Tower.toAlpogeHecke χ hχ).coeff
      map_zero' := (New.Tower.toAlpogeHecke χ hχ).coeff_bot
      map_one' := by
        rw [Ideal.one_eq_top]
        exact (New.Tower.toAlpogeHecke χ hχ).coeff_top
      map_mul' := (New.Tower.toAlpogeHecke χ hχ).coeff_mul }
  finite_setOf_apply_eq_zero := by
    have hfin : {v : HeightOneSpectrum (𝓞 F) |
        Ideal.absNorm v.asIdeal ≤ Ideal.absNorm (Ideal.span {(2 : 𝓞 F)})}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) _
    refine hfin.subset fun v hv ↦ ?_
    have hv_ram : ¬ χ.IsUnramifiedAt v := by
      intro hu
      have hcoef := New.Tower.alpogeCoeff_asIdeal_eq χ hχ v
      rw [ite_eq_left hu] at hcoef
      have h0 : χ.localValue v = 0 := hcoef.symm.trans hv
      obtain ⟨π, hπ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
      have hπu : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer
          (π : v.adicCompletion F) := by
        rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
          ⟨(π : v.adicCompletion F), hπ⟩]
        exact hπ
      rw [hu.localValue_eq (π : v.adicCompletion F) hπu] at h0
      simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
        NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
        MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h0
      have hunit : IsUnit (π : v.adicCompletion F) := π.isUnit
      rw [dite_eq_left hunit] at h0
      obtain ⟨n, hn, hpow⟩ := id hχ
      have hpow0 := (congrArg (· ^ n) h0).symm.trans (hpow _)
      rw [zero_pow hn.ne'] at hpow0
      exact zero_ne_one hpow0
    have h2mem : (2 : 𝓞 F) ∈ v.asIdeal := by
      by_contra h2not
      exact hv_ram (hunr v h2not)
    have hsp : Ideal.span {(2 : 𝓞 F)} ≤ v.asIdeal := Ideal.span_singleton_le_iff_mem _ |>.mpr h2mem
    have h2bot : (Ideal.span {(2 : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp (by norm_num)
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h2bot))
      (Ideal.absNorm_dvd_absNorm_of_le hsp)

private lemma heckeIdealWeight_apply_eq_galois {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (𝔪₀ : Modulus F) (hadm : IsAdmissibleModulus F H 𝔪₀)
    (h2supp : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ 𝔪₀.support ↔ (2 : 𝓞 F) ∈ v.asIdeal)
    (ψ : (H ≃ₐ[F] H) →* ℂˣ) (χ : NumberField.HeckeCharacter (𝓞 F) F)
    (hχ : HeckeCharacterIsFiniteOrder χ)
    (hunr : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∉ v.asIdeal → χ.IsUnramifiedAt v)
    (hfrob : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (σ : H ≃ₐ[F] H),
      (2 : 𝓞 F) ∉ v.asIdeal → w.asIdeal.LiesOver v.asIdeal →
      (∀ x : 𝓞 H, NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x -
        x ^ Ideal.absNorm v.asIdeal ∈ w.asIdeal) →
      χ.localValue v = (ψ σ⁻¹ : ℂ))
    (I : integralIdealsPrimeTo 𝔪₀) :
    heckeIdealWeight χ hχ hunr I.1 =
      (ψ ((rayClassArtinMap 𝔪₀ hadm (idealClass 𝔪₀ I))⁻¹) : ℂ) := by
  classical
  let wχ := heckeIdealWeight χ hχ hunr
  have hcomm : ∀ a b : H ≃ₐ[F] H, a * b = b * a :=
    (inferInstance : IsAbelianGalois F H).is_comm.comm
  let hinv_hom : integralIdealsPrimeTo 𝔪₀ →* ℂˣ :=
    { toFun := fun J ↦ ψ ((rayClassArtinMap 𝔪₀ hadm (idealClass 𝔪₀ J))⁻¹)
      map_one' := by simp
      map_mul' := fun J₁ J₂ ↦ by
        rw [map_mul, map_mul, mul_inv_rev, hcomm, map_mul] }
  have hind : ∀ (J : Ideal (𝓞 F))
      (hJp : Ideal.IsPrimeTo J (𝔪₀.support : Set (HeightOneSpectrum (𝓞 F)))),
      wχ J = (hinv_hom ⟨J, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hJp⟩ : ℂ) := by
    intro J hJp
    refine hJp.induction_on
      (motive := fun x ↦ ∀ hx : Ideal.IsPrimeTo x (𝔪₀.support : Set (HeightOneSpectrum (𝓞 F))),
        wχ x = (hinv_hom ⟨x, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ : ℂ))
      (fun hx ↦ ?_) (fun P K hP_not hK_cop ih hx ↦ ?_) hJp
    · have h1 : (⟨⊤, NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
          integralIdealsPrimeTo 𝔪₀) = 1 := Subtype.ext Ideal.one_eq_top.symm
      rw [wχ.apply_top, h1, map_one, Units.val_one]
    · have hP_mem : P.asIdeal ∈ integralIdealsPrimeTo 𝔪₀ :=
        NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hP_not)
      have hK_mem : K ∈ integralIdealsPrimeTo 𝔪₀ :=
        NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hK_cop
      have hmul_sub : (⟨P.asIdeal * K,
            NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
            integralIdealsPrimeTo 𝔪₀) =
          ⟨P.asIdeal, hP_mem⟩ * ⟨K, hK_mem⟩ := Subtype.ext rfl
      rw [map_mul, hmul_sub, map_mul, Units.val_mul, ih hK_cop]
      congr 1
      have h2not : (2 : 𝓞 F) ∉ P.asIdeal := (h2supp P).not.mp hP_not
      have hPu : χ.IsUnramifiedAt P := hunr P h2not
      obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 H)))
      let w : HeightOneSpectrum (𝓞 H) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q₀⟩
      have : w.asIdeal.LiesOver P.asIdeal := hQ₀lo
      let σP := rayClassArtinMap 𝔪₀ hadm (idealClass 𝔪₀ ⟨P.asIdeal, hP_mem⟩)
      have hFrobP : IsArithFrobAt (𝓞 F) σP w.asIdeal :=
        isArithFrobAt_rayClassArtinMap_idealClass hadm ⟨P.asIdeal, hP_mem⟩ w.asIdeal
      have hcond : ∀ x : 𝓞 H, NumberField.RingOfIntegers.mapRingEquiv σP.toRingEquiv x -
          x ^ Ideal.absNorm P.asIdeal ∈ w.asIdeal := fun x ↦ by
        rw [mapRingEquiv_eq_smul]
        have hx := hFrobP x
        change σP • x - x ^ Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) ∈ w.asIdeal at hx
        rwa [← Ideal.over_def w.asIdeal P.asIdeal, ← Submodule.cardQuot_apply,
          ← Ideal.absNorm_of_ne_bot P.ne_bot] at hx
      have hval := hfrob P w σP h2not hQ₀lo hcond
      have hcoe : wχ P.asIdeal = (New.Tower.toAlpogeHecke χ hχ).coeff P.asIdeal := rfl
      have hinv : (hinv_hom ⟨P.asIdeal, hP_mem⟩ : ℂ) = (ψ σP⁻¹ : ℂ) := rfl
      rw [hcoe, hinv, New.Tower.alpogeCoeff_asIdeal_eq χ hχ P, ite_eq_left hPu, hval]
  have hres := hind I.1 (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp I.2)
  dsimp only [wχ, hinv_hom] at hres
  exact hres

private lemma LSeries_heckeIdealWeight_eq_heckeLContinued {F : Type} [Field F] [NumberField F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ)
    (hunr : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∉ v.asIdeal → χ.IsUnramifiedAt v)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff F (heckeIdealWeight χ hχ hunr).toIdealArithmeticFunction) s =
      New.Tower.heckeLContinued χ hχ s := by
  classical
  rw [New.Tower.heckeLContinued_eq_LSeries χ hχ hs]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  rw [normCoeff_eq_sum_normFiber, New.Tower.heckeLFunction_eq_alpogeLCoeff χ hχ n,
    GroundTheory.Global.HeckeCharacter.LCoeff]
  let e : normFiber F n ≃ {I : Ideal (𝓞 F) // Ideal.absNorm I = n} :=
    { toFun := fun I ↦ ⟨I.1.1, (mem_normFiber F).mp I.2⟩
      invFun := fun I ↦
        ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero fun h ↦
          hn (by rw [← I.2, h, Ideal.zero_eq_bot, Ideal.absNorm_bot])⟩,
          (mem_normFiber F).mpr I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  rfl

open Classical in
/-- Analytic identity relating `heckeLContinued χ hχ` times the deleted `2`-Euler factors to
the ray-class partial-zeta combination at all `s ∈ {1}ᶜ` (including `s = 0`). -/
theorem heckeLContinued_mul_deletedTwo_eq_rayZetaSum {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (N : ℕ) (hN : 1 ≤ N) (hbot : Ideal.span {(2 : 𝓞 F) ^ N} ≠ ⊥)
    (hadm : IsAdmissibleModulus F H
      ⟨Ideal.span {(2 : 𝓞 F) ^ N}, hbot,
        (Set.finite_univ (α := {w : InfinitePlace F // w.IsReal})).toFinset⟩)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ a ∈ S, CoprimeTo F (Ideal.span {(2 : 𝓞 F) ^ N}) a)
    (hd : ∀ a ∈ S, ∀ b ∈ S, RayRel F (Ideal.span {(2 : 𝓞 F) ^ N}) a b → a = b)
    (hc : ∀ I, CoprimeTo F (Ideal.span {(2 : 𝓞 F) ^ N}) I →
      ∃ a ∈ S, RayRel F (Ideal.span {(2 : 𝓞 F) ^ N}) I a)
    (Z : S → ℂ → ℂ) (hZ : ∀ c, IsRayZeta (Ideal.span {(2 : 𝓞 F) ^ N}) c.1 (Z c))
    (ψ : (H ≃ₐ[F] H) →* ℂˣ) (χ : NumberField.HeckeCharacter (𝓞 F) F)
    (hχ : HeckeCharacterIsFiniteOrder χ)
    (hunr : ∀ v : HeightOneSpectrum (𝓞 F), (2 : 𝓞 F) ∉ v.asIdeal → χ.IsUnramifiedAt v)
    (hfrob : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (σ : H ≃ₐ[F] H),
      (2 : 𝓞 F) ∉ v.asIdeal → w.asIdeal.LiesOver v.asIdeal →
      (∀ x : 𝓞 H, NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x -
        x ^ Ideal.absNorm v.asIdeal ∈ w.asIdeal) →
      χ.localValue v = (ψ σ⁻¹ : ℂ))
    {s : ℂ} (hs1 : s ≠ 1) :
    let 𝔪₀ : Modulus F :=
      ⟨Ideal.span {(2 : 𝓞 F) ^ N}, hbot,
        (Set.finite_univ (α := {w : InfinitePlace F // w.IsReal})).toFinset⟩
    let art : S → H ≃ₐ[F] H := fun c ↦
      rayClassArtinMap 𝔪₀ hadm
        (idealClass 𝔪₀ ⟨c.1,
          by rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
             exact hS c.1 c.2⟩)
    ∑ c : S, (ψ (art c)⁻¹ : ℂ) * Z c s =
      New.Tower.heckeLContinued χ hχ s *
        ∏ P ∈ 𝔪₀.support,
          ((1 : ℂ) - (if χ.IsUnramifiedAt P then χ.localValue P else 0) *
            ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  let 𝔪₀ : Modulus F :=
    ⟨Ideal.span {(2 : 𝓞 F) ^ N}, hbot,
      (Set.finite_univ (α := {w : InfinitePlace F // w.IsReal})).toFinset⟩
  let art : S → H ≃ₐ[F] H := fun c ↦
    rayClassArtinMap 𝔪₀ hadm
      (idealClass 𝔪₀ ⟨c.1,
        by rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
           exact hS c.1 c.2⟩)
  let wχ := heckeIdealWeight χ hχ hunr
  have h2supp : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ 𝔪₀.support ↔ (2 : 𝓞 F) ∈ v.asIdeal :=
    fun v ↦ by
      rw [Modulus.mem_support_iff]
      exact (coprimeTo_two_pow_iff_notMem hN v).symm
  let L_lhs : ℂ → ℂ := fun z ↦ ∑ c : S, (ψ (art c)⁻¹ : ℂ) * Z c z
  let L_rhs : ℂ → ℂ := fun z ↦ New.Tower.heckeLContinued χ hχ z *
    ∏ P ∈ 𝔪₀.support,
      ((1 : ℂ) - (if χ.IsUnramifiedAt P then χ.localValue P else 0) *
        ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-z))
  have hdiff_lhs : DifferentiableOn ℂ L_lhs {1}ᶜ := by
    intro z hz
    refine DifferentiableWithinAt.fun_sum fun c _ ↦ ?_
    exact (differentiableWithinAt_const _).mul ((hZ c).1 z hz)
  have hdiff_rhs : DifferentiableOn ℂ L_rhs {1}ᶜ := by
    have hdiff_prod : DifferentiableOn ℂ (fun z : ℂ ↦ ∏ P ∈ 𝔪₀.support,
        ((1 : ℂ) - (if χ.IsUnramifiedAt P then χ.localValue P else 0) *
          ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-z))) {1}ᶜ := by
      induction 𝔪₀.support using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact differentiableOn_const _
      | insert P s hPs ih =>
        simp only [Finset.prod_insert hPs]
        have hNP : ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
        have hfac : DifferentiableOn ℂ (fun z : ℂ ↦
            (1 : ℂ) - (if χ.IsUnramifiedAt P then χ.localValue P else 0) *
              ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-z)) {1}ᶜ :=
          ((differentiable_const _).sub ((differentiable_const _).mul
            (Differentiable.const_cpow differentiable_neg (Or.inl hNP)))).differentiableOn
        exact hfac.mul ih
    exact (New.Tower.heckeLContinued_differentiableOn χ hχ).mul hdiff_prod
  have heq_gt : ∀ z : ℂ, 1 < z.re → L_lhs z = L_rhs z := by
    intro z hz
    have hsum_wχ : Summable (idealTerm F wχ.toIdealArithmeticFunction z) := by
      refine summable_idealTerm_of_bounded_of_one_lt_re (C := 1) (fun I ↦ ?_) hz
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      exact (New.Tower.toAlpogeHecke χ hχ).norm_coeff_le I.1
    have hrest := MultiplicativeIdealWeight.LSeries_restrictAway wχ 𝔪₀.support hsum_wχ
    rw [LSeries_heckeIdealWeight_eq_heckeLContinued χ hχ hunr hz] at hrest
    let wχ_res := wχ.restrictAway 𝔪₀.support 𝔪₀.support.finite_toSet
    have hsum_res : Summable (idealTerm F wχ_res.toIdealArithmeticFunction z) := by
      have hdata : EulerProductData.ofMultiplicativeIdealWeight wχ_res =
          (EulerProductData.ofMultiplicativeIdealWeight wχ).restrictAway ↑𝔪₀.support :=
        EulerProductData.ext fun I ↦ by simp [wχ_res]
      rw [show wχ_res.toIdealArithmeticFunction =
          (EulerProductData.ofMultiplicativeIdealWeight wχ_res).toIdealArithmeticFunction by simp,
        hdata]
      exact EulerProductData.summable_idealTerm_restrictAway
        (EulerProductData.ofMultiplicativeIdealWeight wχ) ↑𝔪₀.support (by simpa using hsum_wχ)
    have hnorm_res := LSeries_normCoeff F hsum_res
    have h_rhs_eq : L_rhs z = New.Tower.heckeLContinued χ hχ z *
        ∏ P ∈ 𝔪₀.support, (1 - wχ P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ z) := by
      refine congrArg (New.Tower.heckeLContinued χ hχ z * ·) (Finset.prod_congr rfl fun P _ ↦ ?_)
      have hc_eq : wχ P.asIdeal = if χ.IsUnramifiedAt P then χ.localValue P else 0 :=
        New.Tower.alpogeCoeff_asIdeal_eq χ hχ P
      rw [← hc_eq, div_eq_mul_inv, ← Complex.cpow_neg]
    rw [h_rhs_eq, ← hrest, hnorm_res]
    -- Expand `∑' I, idealTerm F wχ_res z I` over ray classes `c : S`
    have hZ_sum : ∀ c : S, HasSum
        (fun I : (Ideal (𝓞 F))⁰ ↦
          if hI : CoprimeTo F 𝔪₀.finitePart I.1 ∧ RayRel F 𝔪₀.finitePart I.1 c.1 then
            (ψ (art c)⁻¹ : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-z)
          else 0)
        ((ψ (art c)⁻¹ : ℂ) * Z c z) := by
      intro c
      let ι : {I : Ideal (𝓞 F) // CoprimeTo F 𝔪₀.finitePart I ∧ RayRel F 𝔪₀.finitePart I c.1} →
          (Ideal (𝓞 F))⁰ := fun I ↦ ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1.1⟩
      have hinj : Function.Injective ι := fun a b hab ↦
        Subtype.ext (congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ x.1) hab)
      rw [← hinj.hasSum_iff (f := fun I : (Ideal (𝓞 F))⁰ ↦
          if hI : CoprimeTo F 𝔪₀.finitePart I.1 ∧ RayRel F 𝔪₀.finitePart I.1 c.1 then
            (ψ (art c)⁻¹ : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-z)
          else 0) (fun I hI ↦ by
            rw [dite_eq_right]
            intro hmem
            exact hI ⟨⟨I.1, hmem⟩, rfl⟩)]
      have hsub : ((fun I : (Ideal (𝓞 F))⁰ ↦
          if hI : CoprimeTo F 𝔪₀.finitePart I.1 ∧ RayRel F 𝔪₀.finitePart I.1 c.1 then
            (ψ (art c)⁻¹ : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-z)
          else 0) ∘ ι) =
          fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔪₀.finitePart I ∧ RayRel F 𝔪₀.finitePart I c.1} ↦
            (ψ (art c)⁻¹ : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-z) := by
        funext I
        exact dite_eq_left I.2
      rw [hsub]
      exact ((hZ c).2 z hz).mul_left _
    have htotal := hasSum_sum (s := Finset.univ) fun c (_ : c ∈ (Finset.univ : Finset S)) ↦ hZ_sum c
    have hterm_eq : (fun I : (Ideal (𝓞 F))⁰ ↦
        ∑ c : S, if _ : CoprimeTo F 𝔪₀.finitePart I.1 ∧ RayRel F 𝔪₀.finitePart I.1 c.1 then
          (ψ (art c)⁻¹ : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-z) else 0) =
        idealTerm F wχ_res.toIdealArithmeticFunction z := by
      funext I
      rw [idealTerm_def, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.restrictAway_apply]
      by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (𝔪₀.support : Set (HeightOneSpectrum (𝓞 F)))
      · rw [ite_eq_left hI]
        have hImem : (I : Ideal (𝓞 F)) ∈ integralIdealsPrimeTo 𝔪₀ :=
          NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hI
        have hIcop : CoprimeTo F 𝔪₀.finitePart I.1 :=
          (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mpr hImem
        obtain ⟨a, ha, hIa⟩ := hc I.1 hIcop
        rw [Finset.sum_eq_single (⟨a, ha⟩ : S)]
        · rw [dite_eq_left ⟨hIcop, hIa⟩, div_eq_mul_inv, ← Complex.cpow_neg]
          congr 1
          rw [heckeIdealWeight_apply_eq_galois 𝔪₀ hadm h2supp ψ χ hχ hunr hfrob ⟨I.1, hImem⟩]
          congr 2
          exact (congrArg (·⁻¹) (congrArg (rayClassArtinMap 𝔪₀ hadm)
            (rayRel_idealClass_eq 𝔪₀ (I := ⟨I.1, hImem⟩)
              (J := ⟨a, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp (hS a ha)⟩) hIa))).symm
        · intro b _ hb
          rw [dite_eq_right]
          rintro ⟨_, hIb⟩
          exact hb (Subtype.ext (hd _ b.2 _ ha (rayRel_trans (rayRel_symm hIb) hIa)))
        · simp
      · rw [ite_eq_right hI, zero_div]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [dite_eq_right]
        intro hmem
        exact hI (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp
          ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp hmem.1))
    rw [hterm_eq] at htotal
    exact htotal.tsum_eq.symm
  exact Integrality.eqOn_compl_one hdiff_lhs hdiff_rhs heq_gt hs1

/-! ### Section 3: Fixed-modulus `l`-coprime Shintani integrality -/

private lemma dvd_absNorm_of_natCast_mem {F : Type} [Field F] [NumberField F]
    {l : ℕ} (hl : l.Prime) {a : Ideal (𝓞 F)} (ha_p : a.IsPrime)
    (hlmem : (l : 𝓞 F) ∈ a) : l ∣ Ideal.absNorm a := by
  have : Fact l.Prime := ⟨hl⟩
  have hunder : (l : ℤ) ∈ a.under ℤ := by
    change algebraMap ℤ (𝓞 F) (l : ℤ) ∈ a
    simpa using hlmem
  have hle : Ideal.span {(l : ℤ)} ≤ a.under ℤ :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr hunder
  have hlZ_ne : (l : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hl.ne_zero
  have hsp_prime : (Ideal.span {(l : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime hlZ_ne).mpr (Nat.prime_iff_prime_int.mp hl)
  have hsp_bot : (Ideal.span {(l : ℤ)} : Ideal ℤ) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hlZ_ne
  have hsp_max : (Ideal.span {(l : ℤ)} : Ideal ℤ).IsMaximal := hsp_prime.isMaximal hsp_bot
  have hprime_under : (a.under ℤ).IsPrime := Ideal.IsPrime.under ℤ a
  have heq : Ideal.span {(l : ℤ)} = a.under ℤ := hsp_max.eq_of_le hprime_under.ne_top hle
  have : a.LiesOver (Ideal.span {(l : ℤ)}) := ⟨heq⟩
  have ha_ne : a ≠ ⊥ :=
    nonZeroDivisors.ne_zero (NumberField.mem_nonZeroDivisors_of_prime_of_liesOver hl a)
  have : a.IsMaximal := ha_p.isMaximal ha_ne
  have hinertia : Ideal.absNorm a = l ^ a.inertiaDeg ℤ := (Ideal.pow_inertiaDeg l a).symm
  have hd_pos : 0 < a.inertiaDeg ℤ := Ideal.inertiaDeg_pos a ℤ
  exact hinertia ▸ dvd_pow_self l hd_pos.ne'

private lemma not_mem_of_lt_absNorm_prime {F : Type} [Field F] [NumberField F]
    {l : ℕ} (hl : l.Prime) {a : Ideal (𝓞 F)} (ha_p : a.IsPrime)
    (ha_norm : (Ideal.absNorm a).Prime) (h_lt : l < Ideal.absNorm a) : (l : 𝓞 F) ∉ a := by
  intro hmem
  have hdvd := dvd_absNorm_of_natCast_mem hl ha_p hmem
  have hl_eq := (Nat.prime_dvd_prime_iff_eq hl ha_norm).mp hdvd
  omega

/-- Fixed-modulus version of `PositivityTheory.PfDRL.smoothed` that produces `ClassParam` ideals
`𝔟_c` coprime to a given rational prime `l` (even when `l` does not divide `𝔣`), for any integer
`k ≥ 1` (`s = 1 - k`). -/
private lemma exists_avoid_one_coprime_prime_k {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥)
    (S : Finset (Ideal (𝓞 F))) (hSc : ∀ a ∈ S, CoprimeTo F 𝔣 a)
    (hSinj : ∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b)
    (hScov : ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a)
    (Z : S → ℂ → ℂ) (hZ : ∀ c, IsRayZeta 𝔣 c.1 (Z c))
    (k : ℕ) (hk : 1 ≤ k)
    (z : S → ℚ) (hz : ∀ c, Z c (1 - (k : ℂ)) = (z c : ℂ))
    (l : ℕ) (hl : l.Prime) :
    ∃ W : Finset (𝓞 F), (∀ x ∈ W, x ≠ 0) ∧
      ∀ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime → CoprimeTo F 𝔣 𝔠 →
        (∀ x ∈ W, x ∉ 𝔠) →
        ∃ τ : Equiv.Perm S, (∀ c, RayRel F 𝔣 (𝔠 * (τ c).1) c.1) ∧
          ∀ c : S, ∃ q : ℚ,
            ((Ideal.absNorm 𝔠 : ℚ) ^ k * z (τ c) - z c = q) ∧
            (l ≠ Ideal.absNorm 𝔠 → 0 ≤ padicValRat l q) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨ι, _, r, v, hdom⟩ := exists_coneDomain F 𝔣 h𝔣
  have hl0 : (l : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have hl_bot : (Ideal.span {(l : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hl0
  let 𝔣l : Ideal (𝓞 F) := Ideal.span {(l : 𝓞 F)} * 𝔣
  have h𝔣l : 𝔣l ≠ ⊥ := mul_ne_zero hl_bot h𝔣
  have hdat : ∀ c : S, ∃ (a' 𝔟 : Ideal (𝓞 F)) (J : Type) (_ : Fintype J)
      (r' : J → ℕ) (y : J → 𝓞 F) (v' : ∀ j, Fin (r' j) → 𝓞 F),
      RayRel F 𝔣 a' c.1 ∧ ClassParam 𝔣 a' 𝔟 r' y v' ∧ ¬ l ∣ Ideal.absNorm 𝔟 := by
    intro c
    obtain ⟨a', ha'p, ha'Np, ha'lt, ha'cop, ha'rel, -⟩ :=
      exists_degOne_prime_in_rayClass F 𝔣 c.1 h𝔣 (hSc c.1 c.2) ∅ l
        fun _ h ↦ absurd h (Finset.notMem_empty _)
    have ha'l_not : (l : 𝓞 F) ∉ a' :=
      not_mem_of_lt_absNorm_prime hl ha'p ha'Np ha'lt
    have ha'l_cop : a' ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ := by
      by_contra hne
      have heq := (ha'p.isMaximal ha'cop.1).eq_of_le hne le_sup_left
      exact ha'l_not (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have ha'cop_fl : CoprimeTo F 𝔣l a' :=
      ⟨ha'cop.1, Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr ha'l_cop).mul_right
          (Ideal.isCoprime_iff_sup_eq.mpr ha'cop.2))⟩
    obtain ⟨𝔟, x₀, hb, hx0, hx1, hxp, hab⟩ := exists_complement h𝔣l ha'cop_fl
    obtain ⟨M_sc, w, hM_sc, hw⟩ := exists_scaled (𝔪 := 𝔟 * 𝔣) (mul_ne_zero hb.1 h𝔣) r v
    have hd := hdom.scale hM_sc (u := fun u i ↦ (w u i : F)) (fun u i ↦ (hw u i).2)
    obtain ⟨J, hJf, r', y, v', hP⟩ := classParam_of_scaled hb.1 hx0
      (Ideal.mul_le_right hx1) hxp hab hd
      (fun u i ↦ (Ideal.mul_le_left : 𝔟 * 𝔣 ≤ 𝔟) (hw u i).1)
      (fun u i ↦ (Ideal.mul_le_right : 𝔟 * 𝔣 ≤ 𝔣) (hw u i).1)
    have hb_l : 𝔟 ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ :=
      top_le_iff.mp (hb.2.ge.trans (sup_le_sup_left Ideal.mul_le_left 𝔟))
    exact ⟨a', 𝔟, J, hJf, r', y, v', ha'rel, hP, PositivityTheory.PfDRL.not_dvd_absNorm hl hb_l⟩
  choose a' 𝔟 J hJf r' y v' hrel_a' hP hnd_b using hdat
  let W : Finset (𝓞 F) := Finset.univ.biUnion
    fun c : S ↦ (Finset.univ : Finset ((j : J c) × Fin (r' c j))).image fun p ↦ v' c p.1 p.2
  have hmemW : ∀ c j i, v' c j i ∈ W := fun c j i ↦
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨j, i⟩, Finset.mem_univ _, rfl⟩⟩
  refine ⟨W, fun x hx ↦ ?_, fun 𝔠 h𝔠p h𝔠N h𝔠_cop hW ↦ ?_⟩
  · simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨c, p, rfl⟩ := hx
    exact fun h0 ↦ TotPos.ne_zero ((hP c).2.2.1 p.1 p.2).2 (by simp [h0])
  · obtain ⟨τ, hshift⟩ := shift_perm F 𝔣 𝔠 S h𝔠_cop.1 h𝔠_cop.2 hSc hSinj hScov
    have hτ : ∀ c : S, RayRel F 𝔣 (𝔠 * (τ c).1) c.1 := fun c ↦ by
      obtain ⟨e, he⟩ := hshift c
      have h0 := (e ⟨(τ c).1, hSc _ (τ c).2, rayRel_refl _⟩).2.1.2
      rw [he] at h0
      exact h0
    refine ⟨τ, hτ, fun c ↦ ?_⟩
    have hN0 : ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h𝔠N.ne_zero
    have hd1 : Differentiable ℂ (fun s : ℂ ↦ ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s)) :=
      Differentiable.const_cpow differentiable_neg (Or.inl hN0)
    let Tc : ℂ → ℂ := fun s ↦
      ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * Z (τ c) s - Z c s
    have hdiff : DifferentiableOn ℂ Tc {1}ᶜ :=
      (((differentiableOn_const _).mul hd1.differentiableOn).mul (hZ (τ c)).1).sub (hZ c).1
    have hsum_c : ∀ s : ℂ, 1 < s.re → HasSum
        (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} ↦
          (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))
        (Tc s) := by
      intro s hs
      have hA := (hZ c).2 s hs
      have hB := (hZ (τ c)).2 s hs
      obtain ⟨e, he⟩ := hshift c
      let ι_c : {I : Ideal (𝓞 F) // (CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1) ∧ I ≤ 𝔠} →
          {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} := fun I ↦ ⟨I.1, I.2.1⟩
      have hι_inj : Function.Injective ι_c := fun x y hxy ↦
        Subtype.ext (congrArg (fun z : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} ↦ z.1) hxy)
      let f : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} → ℂ := fun I ↦
        if I.1 ≤ 𝔠 then ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) else 0
      have hf : HasSum f (((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * Z (τ c) s) := by
        rw [← (hι_inj.comp e.injective).hasSum_iff (f := f) fun I hI ↦ by
          by_cases hle : I.1 ≤ 𝔠
          · exfalso
            obtain ⟨J, hJ⟩ := e.surjective ⟨I.1, I.2, hle⟩
            exact hI ⟨J, Subtype.ext (congrArg Subtype.val (congrArg ι_c hJ))⟩
          · simp [f, hle]]
        have hcomp : f ∘ (ι_c ∘ e) = fun J ↦
            ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) := by
          funext J
          simp only [Function.comp_apply, f, ι_c]
          rw [ite_eq_left (he J ▸ (e J).2.2), he J, map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]
        rw [hcomp]
        exact hB.mul_left _
      have hC := (hf.mul_left ((Ideal.absNorm 𝔠 : ℕ) : ℂ)).sub hA
      have he2 : (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} ↦
          (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) =
          fun I ↦ ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * f I - ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
        funext I
        simp only [f, classWeight]
        split_ifs <;> push_cast <;> ring
      rw [he2, show Tc s =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * (((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * Z (τ c) s) - Z c s by
        simp only [Tc]; ring]
      exact hC
    let e_ray : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I (a' c)} ≃
        {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} :=
      { toFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 (hrel_a' c)⟩
        invFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 (rayRel_symm (hrel_a' c))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum_a' : ∀ s : ℂ, 1 < s.re → HasSum
        (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I (a' c)} ↦
          (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))
        (Tc s) := fun s hs ↦
      (e_ray.hasSum_iff).mpr (hsum_c s hs)
    have hvin : ∀ j i, v' c j i ∉ 𝔠 * 𝔟 c := fun j i hmem ↦
      hW (v' c j i) (hmemW c j i) (Ideal.mul_le_left hmem)
    obtain ⟨q, hqv, hqval⟩ :=
      Integrality.classTwist_value_int F 𝔣 (a' c) (𝔟 c) 𝔠 (J c) (r' c) (y c) (v' c)
        (hP c) h𝔠p h𝔠N hvin Tc hdiff hsum_a' k hk
    have hq_eq : (Ideal.absNorm 𝔠 : ℚ) ^ k * z (τ c) - z c = q := by
      have he : -(1 - (k : ℂ)) = ((k - 1 : ℕ) : ℂ) := by
        push_cast [Nat.cast_sub hk]
        ring
      have hpow : ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-(1 - (k : ℂ))) =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ k := by
        rw [he, Complex.cpow_natCast, ← pow_succ', Nat.sub_add_cancel hk]
      have h0 : Tc (1 - ((k : ℕ) : ℂ)) =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ k * Z (τ c) (1 - (k : ℂ)) - Z c (1 - (k : ℂ)) := by
        simp only [Tc]
        rw [hpow]
      rw [h0, hz (τ c), hz c] at hqv
      exact_mod_cast hqv
    exact ⟨q, hq_eq, fun hlne ↦ hqval l hl hlne (hnd_b c)⟩

/-- `k = 1` specialization of `exists_avoid_one_coprime_prime_k`. -/
private lemma exists_avoid_one_coprime_prime {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥)
    (S : Finset (Ideal (𝓞 F))) (hSc : ∀ a ∈ S, CoprimeTo F 𝔣 a)
    (hSinj : ∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b)
    (hScov : ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a)
    (Z : S → ℂ → ℂ) (hZ : ∀ c, IsRayZeta 𝔣 c.1 (Z c))
    (z : S → ℚ) (hz : ∀ c, Z c (1 - (1 : ℂ)) = (z c : ℂ))
    (l : ℕ) (hl : l.Prime) :
    ∃ W : Finset (𝓞 F), (∀ x ∈ W, x ≠ 0) ∧
      ∀ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime → CoprimeTo F 𝔣 𝔠 →
        (∀ x ∈ W, x ∉ 𝔠) →
        ∃ τ : Equiv.Perm S, (∀ c, RayRel F 𝔣 (𝔠 * (τ c).1) c.1) ∧
          ∀ c : S, ∃ q : ℚ,
            ((Ideal.absNorm 𝔠 : ℚ) * z (τ c) - z c = q) ∧
            (l ≠ Ideal.absNorm 𝔠 → 0 ≤ padicValRat l q) := by
  simpa only [pow_one] using
    exists_avoid_one_coprime_prime_k 𝔣 h𝔣 S hSc hSinj hScov Z hZ 1 le_rfl z (by simpa using hz) l hl

/-! ### Section 4: `ℤ`-integrality and `exists_isStickelbergerAnnihilator` -/

private lemma rat_eq_intCast_of_forall_padicValRat_nonneg (q : ℚ)
    (hq : ∀ l : ℕ, l.Prime → 0 ≤ padicValRat l q) : ∃ z : ℤ, q = (z : ℚ) := by
  by_cases hq0 : q = 0
  · exact ⟨0, by simp [hq0]⟩
  have hden : q.den = 1 := by
    by_contra hne1
    obtain ⟨l, hl, hdvd⟩ := Nat.exists_prime_and_dvd hne1
    have : Fact l.Prime := ⟨hl⟩
    have hval := hq l hl
    have hmult_den : 1 ≤ multiplicity l q.den := one_le_multiplicity_of_dvd q.den_nz hdvd
    have hnot_num : ¬ l ∣ q.num.natAbs := fun hnum ↦
      hl.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hnum hdvd)
    have hnot_numZ : ¬ (l : ℤ) ∣ q.num := fun h ↦ hnot_num (Int.natCast_dvd.mp h)
    have hmult_num : multiplicity (l : ℤ) q.num = 0 := multiplicity_eq_zero_of_not_dvd hnot_numZ
    rw [padicValRat.multiplicity_sub_multiplicity, hmult_num, Int.natCast_zero, zero_sub] at hval
    have hge1 : (1 : ℤ) ≤ (multiplicity l q.den : ℤ) := by exact_mod_cast hmult_den
    omega
  refine ⟨q.num, ?_⟩
  conv_lhs => rw [← Rat.num_div_den q, hden]
  simp

private def intToRatMA {G : Type*} [Fintype G] [Monoid G]
    (a : MonoidAlgebra ℤ G) : MonoidAlgebra ℚ G :=
  ∑ g : G, MonoidAlgebra.single g (a.coeff g : ℚ)

@[simp]
private lemma coeff_intToRatMA {G : Type*} [Fintype G] [Monoid G] [DecidableEq G]
    (a : MonoidAlgebra ℤ G) (g : G) :
    (intToRatMA a).coeff g = (a.coeff g : ℚ) := by
  simp [intToRatMA, Finsupp.single_apply]

private lemma coeff_mul_fintype {R G : Type*} [Semiring R] [Fintype G] [Monoid G]
    [DecidableEq G] (x y : MonoidAlgebra R G) (m : G) :
    (x * y).coeff m = ∑ g₁ : G, ∑ g₂ : G, if g₁ * g₂ = m then x.coeff g₁ * y.coeff g₂ else 0 := by
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]

private lemma intToRatMA_one {G : Type*} [Fintype G] [Monoid G] [DecidableEq G] :
    intToRatMA (1 : MonoidAlgebra ℤ G) = 1 := by
  ext g
  have h1z : (1 : MonoidAlgebra ℤ G) = MonoidAlgebra.single 1 1 := rfl
  have h1q : (1 : MonoidAlgebra ℚ G) = MonoidAlgebra.single 1 1 := rfl
  rw [coeff_intToRatMA, h1z, h1q, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply]

private lemma intToRatMA_mul {G : Type*} [Fintype G] [Monoid G] [DecidableEq G]
    (a b : MonoidAlgebra ℤ G) :
    intToRatMA (a * b) = intToRatMA a * intToRatMA b := by
  ext g
  rw [coeff_intToRatMA, coeff_mul_fintype, coeff_mul_fintype]
  push_cast
  refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
  split_ifs <;> simp

private lemma intToRatMA_listProd {ι G : Type*} [Fintype G] [Monoid G] [DecidableEq G]
    (L : List ι) (f : ι → MonoidAlgebra ℤ G) :
    intToRatMA (L.map f).prod = (L.map (fun x ↦ intToRatMA (f x))).prod := by
  induction L with
  | nil => simp [intToRatMA_one]
  | cons a t ih => simp [List.map_cons, List.prod_cons, intToRatMA_mul, ih]

private lemma val_coeff_mul_intToRatMA {l : ℕ} [Fact l.Prime] {G : Type*} [Fintype G] [Group G]
    [DecidableEq G] (a : MonoidAlgebra ℤ G) (b : MonoidAlgebra ℚ G)
    (hb : ∀ g, 0 ≤ padicValRat l (b.coeff g)) (g : G) :
    0 ≤ padicValRat l ((intToRatMA a * b).coeff g) := by
  rw [coeff_mul_fintype]
  refine PositivityTheory.PfDRL.val_sum_nonneg _ _ fun g₁ _ ↦ ?_
  refine PositivityTheory.PfDRL.val_sum_nonneg _ _ fun g₂ _ ↦ ?_
  split_ifs with hmul
  · refine PositivityTheory.PfDRL.val_mul_nonneg ?_ (hb g₂)
    rw [coeff_intToRatMA, padicValRat.of_int]
    exact Nat.cast_nonneg _
  · simp

private lemma coeff_single_mul_left {R G : Type*} [CommRing R] [Group G] [DecidableEq G]
    (σ : G) (r : R) (x : MonoidAlgebra R G) (g : G) :
    (MonoidAlgebra.single σ r * x).coeff g = r * x.coeff (σ⁻¹ * g) :=
  MonoidAlgebra.coeff_single_mul_eq_mul_coeff (σ⁻¹ * g) fun m _ ↦
    ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩

private lemma list_prod_erase_of_commute {α R : Type*} [BEq α] [LawfulBEq α] [Monoid R]
    (L : List α) (f : α → R) (hf : ∀ x y, Commute (f x) (f y)) {a : α} (ha : a ∈ L) :
    (L.map f).prod = f a * ((L.erase a).map f).prod := by
  induction L with
  | nil => exact absurd ha (by simp)
  | cons b t ih =>
    by_cases hab : b = a
    · subst hab
      simp
    · have hat : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hab)
      have hbeq : ¬ ((b == a) = true) := fun h ↦ hab (beq_iff_eq.mp h)
      rw [List.erase_cons, ite_eq_right hbeq, List.map_cons, List.map_cons,
        List.prod_cons, List.prod_cons, ih hat, ← mul_assoc, ← mul_assoc, (hf b a).eq]

private lemma monoidAlgebra_comm {R G : Type*} [CommSemiring R] [Fintype G] [Monoid G]
    (hcomm : ∀ a b : G, a * b = b * a) (x y : MonoidAlgebra R G) :
    x * y = y * x := by
  classical
  ext m
  rw [coeff_mul_fintype, coeff_mul_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
  rw [hcomm g₂ g₁, mul_comm (x.coeff g₂)]

private def evalMA {G : Type*} [Fintype G] [Group G]
    (ψ : G →* ℂˣ) (x : MonoidAlgebra ℚ G) : ℂ :=
  ∑ g : G, (x.coeff g : ℂ) * (ψ g : ℂ)

private lemma evalMA_single {G : Type*} [Fintype G] [Group G]
    (ψ : G →* ℂˣ) (σ : G) (q : ℚ) :
    evalMA ψ (MonoidAlgebra.single σ q) = (q : ℂ) * (ψ σ : ℂ) := by
  classical
  simp only [evalMA, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro g _ hg
    simp [hg.symm]
  · simp

private lemma evalMA_sub {G : Type*} [Fintype G] [Group G]
    (ψ : G →* ℂˣ) (x y : MonoidAlgebra ℚ G) :
    evalMA ψ (x - y) = evalMA ψ x - evalMA ψ y := by
  classical
  simp only [evalMA, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, Rat.cast_sub,
    sub_mul, Finset.sum_sub_distrib]

private lemma evalMA_mul {G : Type*} [Fintype G] [Group G]
    (ψ : G →* ℂˣ) (x y : MonoidAlgebra ℚ G) :
    evalMA ψ (x * y) = evalMA ψ x * evalMA ψ y := by
  classical
  simp only [evalMA]
  have h1 : ∀ g : G, ((x * y).coeff g : ℂ) * (ψ g : ℂ) =
      ∑ a : G, ∑ b : G, if a * b = g then ((x.coeff a : ℂ) * (y.coeff b : ℂ)) * (ψ g : ℂ) else 0 := by
    intro g
    rw [coeff_mul_fintype, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∀ a : G, ∑ g : G, ∑ b : G,
      (if a * b = g then ((x.coeff a : ℂ) * (y.coeff b : ℂ)) * (ψ g : ℂ) else 0) =
      ∑ b : G, ∑ g : G,
        (if a * b = g then ((x.coeff a : ℂ) * (y.coeff b : ℂ)) * (ψ g : ℂ) else 0) :=
    fun a ↦ Finset.sum_comm
  calc ∑ a : G, ∑ g : G, ∑ b : G,
        (if a * b = g then ((x.coeff a : ℂ) * (y.coeff b : ℂ)) * (ψ g : ℂ) else 0)
      = ∑ a : G, ∑ b : G, ∑ g : G,
        (if a * b = g then ((x.coeff a : ℂ) * (y.coeff b : ℂ)) * (ψ g : ℂ) else 0) :=
        Finset.sum_congr rfl fun a _ ↦ hswap a
    _ = ∑ a : G, ∑ b : G, ((x.coeff a : ℂ) * (y.coeff b : ℂ)) * (ψ (a * b) : ℂ) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_ite_eq Finset.univ (a * b)]
        simp
    _ = (∑ a : G, (x.coeff a : ℂ) * (ψ a : ℂ)) * (∑ b : G, (y.coeff b : ℂ) * (ψ b : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [map_mul, Units.val_mul]
        ring

private lemma evalMA_listProd {ι G : Type*} [Fintype G] [Group G]
    (L : List ι) (f : ι → MonoidAlgebra ℚ G) (ψ : G →* ℂˣ) :
    evalMA ψ (L.map f).prod = (L.map (fun i ↦ evalMA ψ (f i))).prod := by
  induction L with
  | nil =>
    have h1 : (1 : MonoidAlgebra ℚ G) = MonoidAlgebra.single 1 1 := rfl
    simp only [List.map_nil, List.prod_nil, h1, evalMA_single]
    simp
  | cons a t ih =>
    simp [List.map_cons, List.prod_cons, evalMA_mul, ih]

private lemma mem_finset_of_absNorm_dvd {F : Type} [Field F] [NumberField F]
    {x : 𝓞 F} (hx : x ≠ 0) {P : Ideal (𝓞 F)} (hxP : x ∈ P) :
    P ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F)
      (Ideal.absNorm (Ideal.span {x}))).toFinset := by
  rw [Set.Finite.mem_toFinset]
  have hsp_ne : (Ideal.span {x} : Ideal (𝓞 F)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hnorm_pos : 0 < Ideal.absNorm (Ideal.span {x}) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hsp_ne)
  exact Nat.le_of_dvd hnorm_pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hxP))

private lemma exists_heightOne_over_odd_prime {F : Type} [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ v₀ : HeightOneSpectrum (𝓞 F),
      (p : 𝓞 F) ∈ v₀.asIdeal ∧ (2 : 𝓞 F) ∉ v₀.asIdeal ∧
      ∀ l : ℕ, l.Prime → l ≠ p → ¬ l ∣ Ideal.absNorm v₀.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q₀, hQ₀p, hQ₀lo⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 F)))
  have hQ₀ne : Q₀ ≠ ⊥ :=
    nonZeroDivisors.ne_zero (NumberField.mem_nonZeroDivisors_of_prime_of_liesOver hp Q₀)
  let v₀ : HeightOneSpectrum (𝓞 F) := ⟨Q₀, hQ₀p, hQ₀ne⟩
  have hv₀_p : (p : 𝓞 F) ∈ v₀.asIdeal := by
    have hmemZ : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self (p : ℤ)
    rw [Ideal.over_def Q₀ (Ideal.span {(p : ℤ)})] at hmemZ
    simpa [v₀] using hmemZ
  have hv₀_2 : (2 : 𝓞 F) ∉ v₀.asIdeal := by
    intro h2
    have h2Z : (2 : ℤ) ∈ Q₀.under ℤ := by
      change algebraMap ℤ (𝓞 F) (2 : ℤ) ∈ Q₀
      simpa [v₀] using h2
    rw [← Ideal.over_def Q₀ (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at h2Z
    have h2nat : p ∣ 2 := Int.natCast_dvd_natCast.mp h2Z
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2nat |>.resolve_left hp.ne_one)
  refine ⟨v₀, hv₀_p, hv₀_2, fun l hl hlp hdvd ↦ ?_⟩
  have hinertia : Ideal.absNorm v₀.asIdeal = p ^ Q₀.inertiaDeg ℤ := (Ideal.pow_inertiaDeg p Q₀).symm
  rw [hinertia] at hdvd
  exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hdvd))

/-- **Stickelberger annihilator existence (`New.Tower.IsStickelbergerAnnihilator`):**
For every totally real number field `F`, finite abelian Galois extension `H / F` unramified outside
primes above `2`, and distinct odd rational primes `p₁ ≠ p₂`, there unconditionally exists an
integral group-ring element `Θ : MonoidAlgebra ℤ (H ≃ₐ[F] H)` satisfying
`New.Tower.IsStickelbergerAnnihilator p₁ p₂ Θ`. -/
theorem exists_isStickelbergerAnnihilator {F H : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (h_unr : ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime], Q.IsMaximal →
      (2 : 𝓞 F) ∉ Q.under (𝓞 F) → Algebra.IsUnramifiedAt (𝓞 F) Q)
    (p₁ p₂ : ℕ) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2)
    (hp₁₂ : p₁ ≠ p₂) :
    ∃ Θ : MonoidAlgebra ℤ (H ≃ₐ[F] H), New.Tower.IsStickelbergerAnnihilator p₁ p₂ Θ := by
  classical
  obtain ⟨N, hN1, hbot, hadm⟩ := two_pow_conductor_isAdmissible h_unr
  let 𝔣₀ : Ideal (𝓞 F) := Ideal.span {(2 : 𝓞 F) ^ N}
  let 𝔪₀ : Modulus F :=
    ⟨𝔣₀, hbot, (Set.finite_univ (α := {w : InfinitePlace F // w.IsReal})).toFinset⟩
  have h2supp : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ 𝔪₀.support ↔ (2 : 𝓞 F) ∈ v.asIdeal :=
    fun v ↦ by
      rw [Modulus.mem_support_iff]
      exact (coprimeTo_two_pow_iff_notMem hN1 v).symm
  obtain ⟨S, hSc, hSinj, hScov⟩ := finRay F 𝔣₀ hbot
  obtain ⟨Z, hZ⟩ := exists_classZeta F 𝔣₀ hbot S hSc hSinj hScov
  choose z hz using fun c : S ↦ (hZ c).2 1 le_rfl
  let art : S → H ≃ₐ[F] H := fun c ↦
    rayClassArtinMap 𝔪₀ hadm
      (idealClass 𝔪₀ ⟨c.1, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp (hSc c.1 c.2)⟩)
  let Θ_S2 : MonoidAlgebra ℚ (H ≃ₐ[F] H) :=
    ∑ c : S, MonoidAlgebra.single (art c)⁻¹ (z c)
  -- Define `S_T : Finset (HeightOneSpectrum (𝓞 F))` matching the `p₁ * p₂` Euler-factor filter
  have hT_fin : {v : HeightOneSpectrum (𝓞 F) |
      (p₁ : 𝓞 F) ∈ v.asIdeal ∨ (p₂ : 𝓞 F) ∈ v.asIdeal}.Finite := by
    have hsp_ne : ((p₁ * p₂ : ℕ) : 𝓞 F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)
    have hsp_bot : (Ideal.span {((p₁ * p₂ : ℕ) : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp hsp_ne
    refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F)
      (Ideal.absNorm (Ideal.span {((p₁ * p₂ : ℕ) : 𝓞 F)}))).subset fun v hv ↦ ?_
    have hv_mem : ((p₁ * p₂ : ℕ) : 𝓞 F) ∈ v.asIdeal := by
      rw [Nat.cast_mul]
      rcases hv with h1 | h2
      · exact Ideal.mul_mem_right _ _ h1
      · exact Ideal.mul_mem_left _ _ h2
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hsp_bot))
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hv_mem))
  let S_T : Finset (HeightOneSpectrum (𝓞 F)) := hT_fin.toFinset
  have hST_not2 : ∀ v ∈ S_T, (2 : 𝓞 F) ∉ v.asIdeal := by
    intro v hv h2v
    have hv_p : (p₁ : 𝓞 F) ∈ v.asIdeal ∨ (p₂ : 𝓞 F) ∈ v.asIdeal := hT_fin.mem_toFinset.mp hv
    have h1_in : ∀ p : ℕ, p.Prime → p ≠ 2 → (p : 𝓞 F) ∈ v.asIdeal → (1 : 𝓞 F) ∈ v.asIdeal := by
      intro p hp hp2 hpv
      have hcop : Nat.Coprime 2 p := (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)).symm
      have hab := Nat.gcd_eq_gcd_ab 2 p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hab
      have hab' : (2 : 𝓞 F) * (Nat.gcdA 2 p : 𝓞 F) + (p : 𝓞 F) * (Nat.gcdB 2 p : 𝓞 F) = 1 := by
        exact_mod_cast hab.symm
      rw [← hab']
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ h2v) (v.asIdeal.mul_mem_right _ hpv)
    rcases hv_p with h1 | h2
    · exact v.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.mpr (h1_in p₁ hp₁ hp₁2 h1))
    · exact v.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.mpr (h1_in p₂ hp₂ hp₂2 h2))
  have hST_cop : ∀ v : HeightOneSpectrum (𝓞 F), v ∈ S_T → CoprimeTo F 𝔣₀ v.asIdeal :=
    fun v hv ↦ coprimeTo_span_two_pow_of_notMem (hST_not2 v hv)
  let σv : ∀ v : S_T, H ≃ₐ[F] H := fun v ↦
    rayClassArtinMap 𝔪₀ hadm
      (idealClass 𝔪₀ ⟨v.1.asIdeal,
        (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp (hST_cop v.1 v.2)⟩)
  let factor : S_T → MonoidAlgebra ℤ (H ≃ₐ[F] H) := fun v ↦
    MonoidAlgebra.single (1 : H ≃ₐ[F] H) 1 -
      MonoidAlgebra.single (σv v)⁻¹ (Ideal.absNorm v.1.asIdeal : ℤ)
  let L_T : List S_T := (Finset.univ : Finset S_T).toList
  let δ_T : MonoidAlgebra ℤ (H ≃ₐ[F] H) := (L_T.map factor).prod
  let Θ_rat : MonoidAlgebra ℚ (H ≃ₐ[F] H) := intToRatMA δ_T * Θ_S2
  have hcomm : ∀ a b : H ≃ₐ[F] H, a * b = b * a :=
    (inferInstance : IsAbelianGalois F H).is_comm.comm
  have hΘ_int : ∀ (l : ℕ) (hl : l.Prime) (g : H ≃ₐ[F] H), 0 ≤ padicValRat l (Θ_rat.coeff g) := by
    intro l hl g
    have : Fact l.Prime := ⟨hl⟩
    obtain ⟨v₀, hv₀_l⟩ : ∃ v₀ : S_T, ¬ l ∣ Ideal.absNorm v₀.1.asIdeal := by
      by_cases hlp1 : l = p₁
      · obtain ⟨v₀, hv₀p, _, hv₀l⟩ := exists_heightOne_over_odd_prime (F := F) hp₂ hp₂2
        exact ⟨⟨v₀, hT_fin.mem_toFinset.mpr (Or.inr hv₀p)⟩, hv₀l l hl (hlp1 ▸ hp₁₂)⟩
      · obtain ⟨v₀, hv₀p, _, hv₀l⟩ := exists_heightOne_over_odd_prime (F := F) hp₁ hp₁2
        exact ⟨⟨v₀, hT_fin.mem_toFinset.mpr (Or.inl hv₀p)⟩, hv₀l l hl hlp1⟩
    have hv₀_memL : v₀ ∈ L_T := Finset.mem_toList.mpr (Finset.mem_univ v₀)
    have hδ_split : δ_T = factor v₀ * ((L_T.erase v₀).map factor).prod :=
      list_prod_erase_of_commute L_T factor
        (fun x y ↦ monoidAlgebra_comm hcomm (factor x) (factor y)) hv₀_memL
    let δ_rem : MonoidAlgebra ℤ (H ≃ₐ[F] H) := ((L_T.erase v₀).map factor).prod
    have hΘ_split : Θ_rat = intToRatMA δ_rem * (intToRatMA (factor v₀) * Θ_S2) := by
      simp only [Θ_rat, hδ_split, intToRatMA_mul, δ_rem]
      rw [monoidAlgebra_comm hcomm (intToRatMA (factor v₀)) (intToRatMA δ_rem), mul_assoc]
    rw [hΘ_split]
    refine val_coeff_mul_intToRatMA δ_rem (intToRatMA (factor v₀) * Θ_S2) (fun σ ↦ ?_) g
    -- Prove `0 ≤ padicValRat l ((intToRatMA (factor v₀) * Θ_S2).coeff σ)`
    let m : ℕ := 1 + S.attach.sup fun c ↦ (padicValRat l (z c)).natAbs
    have hm1 : 1 ≤ m := Nat.le_add_right _ _
    have hpowm_ne : powMod F l m ≠ ⊥ := powMod_ne_bot hl.ne_zero m
    let 𝔣m : Ideal (𝓞 F) := powMod F l m * 𝔣₀
    have h𝔣m : 𝔣m ≠ ⊥ := mul_ne_zero hpowm_ne hbot
    have hl_not_v₀ : (l : 𝓞 F) ∉ v₀.1.asIdeal :=
      fun hlmem ↦ hv₀_l (dvd_absNorm_of_natCast_mem hl v₀.1.isPrime hlmem)
    have hv₀_l_cop : v₀.1.asIdeal ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ := by
      by_contra hne
      have heq := v₀.1.isMaximal.eq_of_le hne le_sup_left
      exact hl_not_v₀ (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hv₀_powm : v₀.1.asIdeal ⊔ powMod F l m = ⊤ := by
      rw [powMod, ← Ideal.span_singleton_pow, ← Ideal.isCoprime_iff_sup_eq]
      exact (Ideal.isCoprime_iff_sup_eq.mpr hv₀_l_cop).pow_right
    have hv₀_m : CoprimeTo F 𝔣m v₀.1.asIdeal :=
      ⟨v₀.1.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hv₀_powm).mul_right
          (Ideal.isCoprime_iff_sup_eq.mpr (hST_cop v₀.1 v₀.2).2))⟩
    obtain ⟨W, hW0, hW⟩ :=
      exists_avoid_one_coprime_prime 𝔣₀ hbot S hSc hSinj hScov Z (fun c ↦ (hZ c).1) z
        (fun c ↦ by simpa using hz c) l hl
    obtain ⟨𝔠', h𝔠'p, h𝔠'Np, h𝔠'lt, h𝔠'm, hrel_m, hav⟩ :=
      exists_degOne_prime_in_rayClass F 𝔣m v₀.1.asIdeal h𝔣m hv₀_m W l hW0
    have h𝔠'0 : CoprimeTo F 𝔣₀ 𝔠' := coprimeTo_of_le (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) h𝔠'm
    have hrel_0 : RayRel F 𝔣₀ 𝔠' v₀.1.asIdeal :=
      PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) hrel_m
    have hrel_lm : RayRel F (powMod F l m) 𝔠' v₀.1.asIdeal :=
      PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_left : 𝔣m ≤ powMod F l m) hrel_m
    have hl_ne_N : l ≠ Ideal.absNorm 𝔠' := Nat.ne_of_lt h𝔠'lt
    obtain ⟨τ, hτ, hq⟩ := hW 𝔠' h𝔠'p h𝔠'Np h𝔠'0 hav
    choose q hqv hqval using hq
    have hmod : Ideal.absNorm 𝔠' ≡ Ideal.absNorm v₀.1.asIdeal [MOD l ^ m] :=
      PositivityTheory.PfDRL.absNorm_modEq F l m hrel_lm
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod.symm
    have hcast_t : (Ideal.absNorm 𝔠' : ℚ) - (Ideal.absNorm v₀.1.asIdeal : ℚ) =
        (l : ℚ) ^ m * (t : ℚ) := by
      have h := congrArg (fun u : ℤ ↦ (u : ℚ)) ht
      push_cast at h
      exact h
    have hterm_val : ∀ c : S,
        0 ≤ padicValRat l (z c - (Ideal.absNorm v₀.1.asIdeal : ℚ) * z (τ c)) := by
      intro c
      have hsplit_q : z c - (Ideal.absNorm v₀.1.asIdeal : ℚ) * z (τ c) =
          -(q c) + ((Ideal.absNorm 𝔠' : ℚ) - (Ideal.absNorm v₀.1.asIdeal : ℚ)) * z (τ c) := by
        rw [← hqv c]
        ring
      rw [hsplit_q]
      refine PositivityTheory.PfDRL.val_add_nonneg ?_ ?_
      · rw [padicValRat.neg]
        exact hqval c hl_ne_N
      · rw [hcast_t]
        by_cases ht0 : t = 0
        · simp [ht0]
        by_cases hz0 : z (τ c) = 0
        · simp [hz0]
        have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
        have ht0' : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht0
        have hlm : padicValRat l ((l : ℚ) ^ m) = m := by
          rw [show ((l : ℚ) ^ m) = ((l ^ m : ℕ) : ℚ) by push_cast; rfl,
            padicValRat.of_nat, Nat.multiplicity_prime_pow]
        rw [mul_assoc, padicValRat.mul (pow_ne_zero _ hl0) (mul_ne_zero ht0' hz0),
          padicValRat.mul ht0' hz0, hlm]
        have hvt : 0 ≤ padicValRat l (t : ℚ) := by
          rw [padicValRat.of_int]
          exact Nat.cast_nonneg _
        have hle_sup : (padicValRat l (z (τ c))).natAbs ≤ m :=
          le_trans (Finset.le_sup (f := fun c : S ↦ (padicValRat l (z c)).natAbs)
            (Finset.mem_attach S (τ c))) (Nat.le_add_left _ 1)
        have hleZ : ((padicValRat l (z (τ c))).natAbs : ℤ) ≤ (m : ℤ) :=
          Int.ofNat_le.mpr hle_sup
        have key : -(padicValRat l (z (τ c))) ≤ (m : ℤ) := by
          refine le_trans ?_ hleZ
          rw [← Int.natAbs_neg]
          exact Int.le_natAbs
        linarith
    have hart_τ : ∀ c : S, σv v₀ * art (τ c) = art c := by
      intro c
      have h1 : RayRel F 𝔣₀ (v₀.1.asIdeal * (τ c).1) (𝔠' * (τ c).1) := by
        simpa only [mul_comm] using rayRel_mul_left (τ c).1 (rayRel_symm hrel_0)
      have hrel_prod : RayRel F 𝔣₀ (v₀.1.asIdeal * (τ c).1) c.1 := rayRel_trans h1 (hτ c)
      let Iv₀ : integralIdealsPrimeTo 𝔪₀ :=
        ⟨v₀.1.asIdeal, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp (hST_cop v₀.1 v₀.2)⟩
      let Iτc : integralIdealsPrimeTo 𝔪₀ :=
        ⟨(τ c).1, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp (hSc _ (τ c).2)⟩
      let Ic : integralIdealsPrimeTo 𝔪₀ :=
        ⟨c.1, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp (hSc _ c.2)⟩
      have heq_cls := rayRel_idealClass_eq 𝔪₀ (I := Iv₀ * Iτc) (J := Ic) hrel_prod
      rw [map_mul] at heq_cls
      exact (map_mul (rayClassArtinMap 𝔪₀ hadm) _ _).symm.trans
        (congrArg (rayClassArtinMap 𝔪₀ hadm) heq_cls)
    have hcoeff_eq : (intToRatMA (factor v₀) * Θ_S2).coeff σ =
        ∑ c : S, if (art c)⁻¹ = σ then
          z c - (Ideal.absNorm v₀.1.asIdeal : ℚ) * z (τ c) else 0 := by
      have hfac_eq : intToRatMA (factor v₀) =
          MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℚ) -
            MonoidAlgebra.single (σv v₀)⁻¹ (Ideal.absNorm v₀.1.asIdeal : ℚ) := by
        ext k
        simp [factor, coeff_intToRatMA, Finsupp.single_apply]
      rw [hfac_eq, sub_mul, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
      have h1 : (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℚ) * Θ_S2).coeff σ = Θ_S2.coeff σ := by
        rw [coeff_single_mul_left, inv_one, one_mul, one_mul]
      have h2 : (MonoidAlgebra.single (σv v₀)⁻¹ (Ideal.absNorm v₀.1.asIdeal : ℚ) * Θ_S2).coeff σ =
          (Ideal.absNorm v₀.1.asIdeal : ℚ) * Θ_S2.coeff (σv v₀ * σ) := by
        rw [coeff_single_mul_left, inv_inv]
      have hΘ_eval : ∀ g : H ≃ₐ[F] H, Θ_S2.coeff g = ∑ c : S, if (art c)⁻¹ = g then z c else 0 :=
        fun g ↦ by simp [Θ_S2, MonoidAlgebra.coeff_sum, Finsupp.single_apply]
      have hreind : Θ_S2.coeff (σv v₀ * σ) = ∑ c : S, if (art c)⁻¹ = σ then z (τ c) else 0 := by
        rw [hΘ_eval]
        refine (Fintype.sum_equiv τ _ _ fun c ↦ ?_).symm
        have hcond : ((art (τ c))⁻¹ = σv v₀ * σ) ↔ ((art c)⁻¹ = σ) := by
          have hmul : (σv v₀)⁻¹ * (art (τ c))⁻¹ = (art c)⁻¹ := by
            rw [← mul_inv_rev, hcomm (art (τ c)) (σv v₀), hart_τ c]
          constructor
          · intro h
            rw [← hmul, h, inv_mul_cancel_left]
          · intro h
            rw [← h, ← hmul, mul_inv_cancel_left]
        rw [hcond]
      rw [h1, h2, hΘ_eval, hreind, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs <;> ring
    rw [hcoeff_eq]
    refine PositivityTheory.PfDRL.val_sum_nonneg _ _ fun c _ ↦ ?_
    split_ifs
    · exact hterm_val c
    · simp
  choose coeffZ hcoeffZ using fun g ↦
    rat_eq_intCast_of_forall_padicValRat_nonneg (Θ_rat.coeff g) (fun l hl ↦ hΘ_int l hl g)
  let Θ : MonoidAlgebra ℤ (H ≃ₐ[F] H) := ∑ g : H ≃ₐ[F] H, MonoidAlgebra.single g (coeffZ g)
  have hΘ_rat_eq : intToRatMA Θ = Θ_rat := by
    ext g
    simp [Θ, coeff_intToRatMA, MonoidAlgebra.coeff_sum, Finsupp.single_apply, hcoeffZ g]
  refine ⟨Θ, fun ψ χ hχ hunr_χ hfrob_χ ↦ ?_⟩
  have heval_lhs : (∑ σ : H ≃ₐ[F] H, (Θ.coeff σ : ℂ) * (ψ σ : ℂ)) = evalMA ψ Θ_rat := by
    rw [← hΘ_rat_eq]
    simp [evalMA, coeff_intToRatMA]
  have heval_mul : evalMA ψ Θ_rat = evalMA ψ (intToRatMA δ_T) * evalMA ψ Θ_S2 := by
    rw [evalMA_mul]
  have heval_S2 : evalMA ψ Θ_S2 =
      New.Tower.continuedLSeries χ.LFunction 0 *
        ∏ P ∈ 𝔪₀.support, ((1 : ℂ) - if χ.IsUnramifiedAt P then χ.localValue P else 0) := by
    have hsum_S2 : evalMA ψ Θ_S2 = ∑ c : S, (ψ (art c)⁻¹ : ℂ) * Z c 0 := by
      simp only [Θ_S2, evalMA]
      have hcoeff : ∀ g : H ≃ₐ[F] H,
          ((∑ c : S, MonoidAlgebra.single (art c)⁻¹ (z c)).coeff g : ℂ) =
            ∑ c : S, if (art c)⁻¹ = g then (z c : ℂ) else 0 := fun g ↦ by
        have hq : (∑ c : S, MonoidAlgebra.single (art c)⁻¹ (z c)).coeff g =
            ∑ c : S, if (art c)⁻¹ = g then z c else 0 := by
          simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
        rw [hq, Rat.cast_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs <;> simp
      simp_rw [hcoeff, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hz0 : Z c 0 = (z c : ℂ) := by
        simpa [sub_self] using hz c
      rw [hz0, mul_comm]
    have hL0 := heckeLContinued_mul_deletedTwo_eq_rayZetaSum N hN1 hbot hadm
      S hSc hSinj hScov Z (fun c ↦ (hZ c).1) ψ χ hχ hunr_χ hfrob_χ (by norm_num : (0 : ℂ) ≠ 1)
    have hcont0 : New.Tower.continuedLSeries χ.LFunction 0 = New.Tower.heckeLContinued χ hχ 0 :=
      New.Tower.continuedLSeries_eq_of_differentiableOn
        (New.Tower.heckeLContinued_differentiableOn χ hχ)
        (fun _ hs ↦ New.Tower.heckeLContinued_hasSum χ hχ hs) (by norm_num : (0 : ℂ) ≠ 1)
    rw [hsum_S2, hL0, hcont0]
    congr 1
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    simp
  have heval_δ : evalMA ψ (intToRatMA δ_T) =
      ∏ v : S_T, ((1 : ℂ) - (Ideal.absNorm v.1.asIdeal : ℂ) *
        if χ.IsUnramifiedAt v.1 then χ.localValue v.1 else 0) := by
    let qfactor : S_T → MonoidAlgebra ℚ (H ≃ₐ[F] H) := fun v ↦
      MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℚ) -
        MonoidAlgebra.single (σv v)⁻¹ (Ideal.absNorm v.1.asIdeal : ℚ)
    have hfac_q : ∀ v : S_T, intToRatMA (factor v) = qfactor v := fun v ↦ by
      ext g
      simp [factor, qfactor, coeff_intToRatMA, Finsupp.single_apply]
    have hδ_rat : intToRatMA δ_T = (L_T.map qfactor).prod := by
      dsimp only [δ_T]
      rw [intToRatMA_listProd]
      congr 1
      exact List.map_congr_left fun v _ ↦ hfac_q v
    rw [hδ_rat, evalMA_listProd]
    have hprod_list : (L_T.map (fun v ↦ evalMA ψ (qfactor v))).prod =
        ∏ v : S_T, evalMA ψ (qfactor v) := by
      have hcoe : (L_T : Multiset S_T) = (Finset.univ : Finset S_T).val := by
        simp [L_T]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, hcoe]
      rfl
    rw [hprod_list]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [qfactor]
    rw [evalMA_sub, evalMA_single, evalMA_single, map_one, Units.val_one, Rat.cast_one, mul_one,
      Rat.cast_natCast]
    have hv_not2 : (2 : 𝓞 F) ∉ v.1.asIdeal := hST_not2 v.1 v.2
    have hvu : χ.IsUnramifiedAt v.1 := hunr_χ v.1 hv_not2
    obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 H)))
    let w : HeightOneSpectrum (𝓞 H) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q₀⟩
    have : w.asIdeal.LiesOver v.1.asIdeal := hQ₀lo
    have hFrobv : IsArithFrobAt (𝓞 F) (σv v) w.asIdeal :=
      isArithFrobAt_rayClassArtinMap_idealClass hadm
        ⟨v.1.asIdeal, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp (hST_cop v.1 v.2)⟩ w.asIdeal
    have hcond : ∀ x : 𝓞 H, NumberField.RingOfIntegers.mapRingEquiv (σv v).toRingEquiv x -
        x ^ Ideal.absNorm v.1.asIdeal ∈ w.asIdeal := fun x ↦ by
      rw [mapRingEquiv_eq_smul]
      have hx := hFrobv x
      change σv v • x - x ^ Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) ∈ w.asIdeal at hx
      rwa [← Ideal.over_def w.asIdeal v.1.asIdeal, ← Submodule.cardQuot_apply,
        ← Ideal.absNorm_of_ne_bot v.1.ne_bot] at hx
    have hloc := hfrob_χ v.1 w (σv v) hv_not2 hQ₀lo hcond
    rw [ite_eq_left hvu, hloc]
  obtain ⟨v_def, -⟩ := exists_heightOne_over_odd_prime (F := F) hp₁ hp₁2
  have hprod2 : (∏ P ∈ 𝔪₀.support, ((1 : ℂ) - if χ.IsUnramifiedAt P then χ.localValue P else 0)) =
      ∏ P ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F)
          (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}))).toFinset.filter
          (fun P : Ideal (𝓞 F) ↦ P.IsMaximal ∧ (2 : 𝓞 F) ∈ P),
        ((1 : ℂ) - if hP : P.IsPrime ∧ P ≠ ⊥ then
          let hv : HeightOneSpectrum (𝓞 F) := ⟨P, hP.1, hP.2⟩
          if χ.IsUnramifiedAt hv then χ.localValue hv else 0 else 0) := by
    refine Finset.prod_nbij' (fun v ↦ v.asIdeal)
      (fun P ↦ if h : P.IsPrime ∧ P ≠ ⊥ then ⟨P, h.1, h.2⟩ else v_def)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨mem_finset_of_absNorm_dvd (by norm_num)
        ((h2supp v).mp hv), v.isMaximal, (h2supp v).mp hv⟩)
      (fun P hP ↦ ?_) (fun v _ ↦ by simp [v.isPrime, v.ne_bot])
      (fun P hP ↦ ?_) (fun v _ ↦ by simp [v.isPrime, v.ne_bot])
    · obtain ⟨_, hPm, h2P⟩ := Finset.mem_filter.mp hP
      have hPne : P ≠ ⊥ := fun hbot ↦ by
        rw [hbot, Ideal.mem_bot] at h2P
        exact absurd h2P (by norm_num)
      rw [dite_eq_left ⟨hPm.isPrime, hPne⟩]
      exact (h2supp _).mpr h2P
    · obtain ⟨_, hPm, h2P⟩ := Finset.mem_filter.mp hP
      have hPne : P ≠ ⊥ := fun hbot ↦ by
        rw [hbot, Ideal.mem_bot] at h2P
        exact absurd h2P (by norm_num)
      rw [dite_eq_left ⟨hPm.isPrime, hPne⟩]
  have hprodT : (∏ v : S_T, ((1 : ℂ) - (Ideal.absNorm v.1.asIdeal : ℂ) *
        if χ.IsUnramifiedAt v.1 then χ.localValue v.1 else 0)) =
      ∏ P ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F)
          (Ideal.absNorm (Ideal.span {((p₁ * p₂ : ℕ) : 𝓞 F)}))).toFinset.filter
          (fun P : Ideal (𝓞 F) ↦ P.IsMaximal ∧ (((p₁ : 𝓞 F) ∈ P) ∨ ((p₂ : 𝓞 F) ∈ P))),
        ((1 : ℂ) - (Ideal.absNorm P : ℂ) *
          if hP : P.IsPrime ∧ P ≠ ⊥ then
            let hv : HeightOneSpectrum (𝓞 F) := ⟨P, hP.1, hP.2⟩
            if χ.IsUnramifiedAt hv then χ.localValue hv else 0 else 0) := by
    rw [Finset.prod_coe_sort S_T (fun v : HeightOneSpectrum (𝓞 F) ↦
      (1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ) * if χ.IsUnramifiedAt v then χ.localValue v else 0)]
    have hp12_ne : ((p₁ * p₂ : ℕ) : 𝓞 F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero hp₁.ne_zero hp₂.ne_zero)
    refine Finset.prod_nbij' (fun v ↦ v.asIdeal)
      (fun P ↦ if h : P.IsPrime ∧ P ≠ ⊥ then ⟨P, h.1, h.2⟩ else v_def)
      (fun v hv ↦ ?_) (fun P hP ↦ ?_)
      (fun v _ ↦ by simp [v.isPrime, v.ne_bot])
      (fun P hP ↦ ?_) (fun v _ ↦ by simp [v.isPrime, v.ne_bot])
    · have hv_p : (p₁ : 𝓞 F) ∈ v.asIdeal ∨ (p₂ : 𝓞 F) ∈ v.asIdeal := hT_fin.mem_toFinset.mp hv
      have hv_prod : ((p₁ * p₂ : ℕ) : 𝓞 F) ∈ v.asIdeal := by
        rw [Nat.cast_mul]
        rcases hv_p with h1 | h2
        · exact Ideal.mul_mem_right _ _ h1
        · exact Ideal.mul_mem_left _ _ h2
      exact Finset.mem_filter.mpr
        ⟨mem_finset_of_absNorm_dvd hp12_ne hv_prod, v.isMaximal, hv_p⟩
    · obtain ⟨_, hPm, hpP⟩ := Finset.mem_filter.mp hP
      have hPne : P ≠ ⊥ := fun hbot ↦ by
        rw [hbot] at hpP
        rcases hpP with h1 | h2
        · exact hp₁.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp h1))
        · exact hp₂.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp h2))
      rw [dite_eq_left ⟨hPm.isPrime, hPne⟩]
      exact hT_fin.mem_toFinset.mpr hpP
    · obtain ⟨_, hPm, hpP⟩ := Finset.mem_filter.mp hP
      have hPne : P ≠ ⊥ := fun hbot ↦ by
        rw [hbot] at hpP
        rcases hpP with h1 | h2
        · exact hp₁.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp h1))
        · exact hp₂.ne_zero (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp h2))
      rw [dite_eq_left ⟨hPm.isPrime, hPne⟩]
  rw [heval_lhs, heval_mul, heval_δ, heval_S2, hprod2, hprodT]
  ring

/-! ### Section 5: Unconditional `(S, T)`-smoothed rationality and `ℓ`-adic integrality -/

open Classical in
private lemma isUnramifiedAt_localValue_ne_zero {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {v : HeightOneSpectrum (𝓞 K)} (hu : χ.IsUnramifiedAt v) :
    χ.localValue v ≠ 0 := by
  obtain ⟨π, hπ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
  have hπu : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).IsUniformizer
      (π : v.adicCompletion K) := by
    rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      ⟨(π : v.adicCompletion K), hπ⟩]
    exact hπ
  rw [hu.localValue_eq (π : v.adicCompletion K) hπu]
  simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
    NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
    MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, dite_eq_left π.isUnit]
  intro h0
  obtain ⟨n, hn, hpow⟩ := id hχ
  have hpow0 := (congrArg (· ^ n) h0).symm.trans (hpow _)
  rw [zero_pow hn.ne'] at hpow0
  exact zero_ne_one hpow0

open Classical in
private lemma heckeIdealWeight_coeff_eq_zero_imp_dvd_conductor {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {v : HeightOneSpectrum (𝓞 K)}
    (hv : (New.Tower.toAlpogeHecke χ hχ).coeff v.asIdeal = 0) :
    v.asIdeal ∣ (New.Tower.toAlpogeHecke χ hχ).conductor := by
  by_contra hndvd
  have hne : (New.Tower.toAlpogeHecke χ hχ).coeff v.asIdeal ≠ 0 := by
    rw [GroundTheory.Global.HeckeCharacter.coeff_asIdeal_of_not_dvd _ hndvd]
    exact Circle.coe_ne_zero _
  exact hne hv

open Classical in
private def heckeIdealWeightS {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun := (New.Tower.toAlpogeHecke χ hχ).coeff
      map_zero' := (New.Tower.toAlpogeHecke χ hχ).coeff_bot
      map_one' := by
        rw [Ideal.one_eq_top]
        exact (New.Tower.toAlpogeHecke χ hχ).coeff_top
      map_mul' := (New.Tower.toAlpogeHecke χ hχ).coeff_mul }
  finite_setOf_apply_eq_zero := by
    let cond := (New.Tower.toAlpogeHecke χ hχ).conductor
    have hcond_ne : cond ≠ ⊥ := GroundTheory.Global.HeckeCharacter.conductor_ne_bot _
    have hcond_pos : 0 < Ideal.absNorm cond :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hcond_ne)
    refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K)
      (Ideal.absNorm cond)).subset fun v hv ↦ ?_
    have hdvd : v.asIdeal ∣ cond := heckeIdealWeight_coeff_eq_zero_imp_dvd_conductor χ hχ hv
    exact Nat.le_of_dvd hcond_pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))

private lemma LSeries_heckeIdealWeightS_eq_heckeLContinued {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K (heckeIdealWeightS χ hχ).toIdealArithmeticFunction) s =
      New.Tower.heckeLContinued χ hχ s := by
  classical
  rw [New.Tower.heckeLContinued_eq_LSeries χ hχ hs]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  rw [normCoeff_eq_sum_normFiber, New.Tower.heckeLFunction_eq_alpogeLCoeff χ hχ n,
    GroundTheory.Global.HeckeCharacter.LCoeff]
  let e : normFiber K n ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    { toFun := fun I ↦ ⟨I.1.1, (mem_normFiber K).mp I.2⟩
      invFun := fun I ↦
        ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero fun h ↦
          hn (by rw [← I.2, h, Ideal.zero_eq_bot, Ideal.absNorm_bot])⟩,
          (mem_normFiber K).mpr I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
  rfl

private lemma toIdele_ofInfinite_infinitePositive_eq_one {K : Type} [Field K] [NumberField K]
    [IsTotallyReal K] (χ : NumberField.HeckeCharacter (𝓞 K) K)
    (hfin : HeckeCharacterIsFiniteOrder χ) (hquad : ∀ c, χ c ^ 2 = 1)
    {t : (InfiniteAdeleRing K)ˣ} (ht : t ∈ GroundTheory.Global.IdeleGroup.infinitePositive K) :
    (New.Tower.toAlpogeHecke χ hfin).toIdele (GroundTheory.Global.IdeleGroup.ofInfinite t) = 1 := by
  classical
  have hsq : ∀ w : InfinitePlace K, ∃ u : (w.Completion)ˣ,
      u ^ 2 = (ContinuousMulEquiv.piUnits t) w := by
    intro w
    have hw : w.IsReal := IsTotallyReal.isReal w
    set r : ℝ := InfinitePlace.Completion.extensionEmbeddingOfIsReal hw ((t : InfiniteAdeleRing K) w)
    have hr : 0 < r := ht w hw
    obtain ⟨a, ha⟩ := InfinitePlace.Completion.surjective_extensionEmbeddingOfIsReal hw (Real.sqrt r)
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ha
      exact (Real.sqrt_pos.mpr hr).ne' ha.symm
    let u : (w.Completion)ˣ := Units.mk0 a ha0
    refine ⟨u, Units.ext ?_⟩
    apply (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw).injective
    change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a ^ 2) = r
    rw [map_pow, ha, Real.sq_sqrt hr.le]
  choose u hu using hsq
  let s : (InfiniteAdeleRing K)ˣ := ContinuousMulEquiv.piUnits.symm u
  have hs2 : s ^ 2 = t := by
    apply ContinuousMulEquiv.piUnits.injective
    rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
    ext w
    exact congrArg Units.val (hu w)
  rw [← hs2, map_pow, pow_two, map_mul]
  apply Subtype.ext
  rw [Circle.coe_mul, Circle.coe_one, ← pow_two, New.Tower.coe_toAlpogeHecke_toIdele]
  exact hquad _

private lemma finiteProj_diagonal_mem_unitsLevel {K : Type} [Field K] [NumberField K]
    (𝔣₀ : Ideal (𝓞 K)) (h𝔣₀ : 𝔣₀ ≠ ⊥) {c : 𝓞 K} (hc0 : c ≠ 0) (hc1 : c - 1 ∈ 𝔣₀)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∣ 𝔣₀) :
    GroundTheory.Global.IdeleGroup.finiteProj v
        (GroundTheory.Global.IdeleGroup.diagonal K
          (Units.mk0 (c : K) (by exact_mod_cast hc0))) ∈
      GroundTheory.Global.unitsLevel v (multiplicity v.asIdeal 𝔣₀) := by
  have hm1 : 1 ≤ multiplicity v.asIdeal 𝔣₀ :=
    multiplicity_pos_of_dvd hv (Ideal.finiteMultiplicity v.isPrime.ne_top h𝔣₀)
  rw [GroundTheory.Global.mem_unitsLevel_of_one_le hm1,
    GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal, Units.val_mk0]
  have hsub : ((c : K) : v.adicCompletion K) - 1 = (((c - 1 : 𝓞 K) : K) : v.adicCompletion K) := by
    have hcoe : ∀ x : K, (x : v.adicCompletion K) = algebraMap K (v.adicCompletion K) x :=
      fun _ ↦ rfl
    rw [hcoe, hcoe, ← (algebraMap K (v.adicCompletion K)).map_one,
      ← (algebraMap K (v.adicCompletion K)).map_sub]
    congr 1
  rw [hsub, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuation_of_algebraMap]
  have hc_pow : c - 1 ∈ v.asIdeal ^ multiplicity v.asIdeal 𝔣₀ :=
    Ideal.le_of_dvd (pow_multiplicity_dvd v.asIdeal 𝔣₀) hc1
  exact (v.intValuation_le_pow_iff_mem (c - 1) _).mpr hc_pow

private lemma hecke_coeff_rayRel_eq {K : Type} [Field K] [NumberField K] [IsTotallyReal K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (hquad : ∀ c, χ c ^ 2 = 1) {𝔣₀ : Ideal (𝓞 K)} (h𝔣₀ : 𝔣₀ ≠ ⊥)
    (hcond : (New.Tower.toAlpogeHecke χ hfin).conductor ∣ 𝔣₀)
    {I J : Ideal (𝓞 K)} (hI : CoprimeTo K 𝔣₀ I) (hJ : CoprimeTo K 𝔣₀ J)
    (hrel : RayRel K 𝔣₀ I J) :
    (New.Tower.toAlpogeHecke χ hfin).coeff I = (New.Tower.toAlpogeHecke χ hfin).coeff J := by
  let χa := New.Tower.toAlpogeHecke χ hfin
  have hI_cond : IsCoprime I χa.conductor :=
    Ideal.isCoprime_iff_sup_eq.mpr (top_le_iff.mp (hI.2.ge.trans (sup_le_sup_left (Ideal.le_of_dvd hcond) I)))
  have hJ_cond : IsCoprime J χa.conductor :=
    Ideal.isCoprime_iff_sup_eq.mpr (top_le_iff.mp (hJ.2.ge.trans (sup_le_sup_left (Ideal.le_of_dvd hcond) J)))
  have hI_pt : GroundTheory.Global.idealUnit I hI.1 ∈ GroundTheory.Global.idealsPrimeTo 𝔣₀ :=
    GroundTheory.Global.idealUnit_mem_idealsPrimeTo hI.1 (Ideal.isCoprime_iff_sup_eq.mpr hI.2)
  have hJ_pt : GroundTheory.Global.idealUnit J hJ.1 ∈ GroundTheory.Global.idealsPrimeTo 𝔣₀ :=
    GroundTheory.Global.idealUnit_mem_idealsPrimeTo hJ.1 (Ideal.isCoprime_iff_sup_eq.mpr hJ.2)
  obtain ⟨x, hx, hxI⟩ := GroundTheory.Global.IdeleGroup.exists_mem_primeToLevel hI_pt
  obtain ⟨y, hy, hyJ⟩ := GroundTheory.Global.IdeleGroup.exists_mem_primeToLevel hJ_pt
  have hmult_le : ∀ v : HeightOneSpectrum (𝓞 K),
      multiplicity v.asIdeal χa.conductor ≤ multiplicity v.asIdeal 𝔣₀ := fun v ↦
    HeightOneSpectrum.multiplicity_le_of_ideal_ge v (Ideal.le_of_dvd hcond) h𝔣₀
  have hpt_sub : GroundTheory.Global.IdeleGroup.primeToLevel 𝔣₀ ≤
      GroundTheory.Global.IdeleGroup.primeToLevel χa.conductor := by
    intro w hw
    rw [GroundTheory.Global.IdeleGroup.mem_primeToLevel] at hw ⊢
    exact ⟨hw.1, fun v hv ↦ GroundTheory.Global.unitsLevel_antitone v (hmult_le v)
      (hw.2 v (hv.trans hcond))⟩
  have hx_val : χa.coeff I = (χa.toIdele x : ℂ) := by
    rw [χa.coeff_of_mem ⟨hI.1, hI_cond⟩]
    congr 1
    exact χa.idealCharacter_apply (hpt_sub hx) _ hxI
  have hy_val : χa.coeff J = (χa.toIdele y : ℂ) := by
    rw [χa.coeff_of_mem ⟨hJ.1, hJ_cond⟩]
    congr 1
    exact χa.idealCharacter_apply (hpt_sub hy) _ hyJ
  rw [hx_val, hy_val]
  obtain ⟨a, b, ha0, hb0, ha1, hb1, hpos, hab⟩ := hrel
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha0
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb0
  let ua : Kˣ := Units.mk0 (a : K) haK
  let ub : Kˣ := Units.mk0 (b : K) hbK
  let u : Kˣ := ub * ua⁻¹
  let z : GroundTheory.Global.IdeleGroup K := x * y⁻¹ * (GroundTheory.Global.IdeleGroup.diagonal K u)⁻¹
  have hz_frac : GroundTheory.Global.IdeleGroup.toFractionalIdeal z = 1 := by
    have h1 : (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K) =
        (I : FractionalIdeal (𝓞 K)⁰ K) * (J : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      have hI0 : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        (FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 K) (K := K)).mpr hI.1
      have hJ0 : (J : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        (FractionalIdeal.coeIdeal_ne_zero (R := 𝓞 K) (K := K)).mpr hJ.1
      have hspan : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * (I : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) * (J : FractionalIdeal (𝓞 K)⁰ K) := by
        have h := congrArg (fun M : Ideal (𝓞 K) ↦ (M : FractionalIdeal (𝓞 K)⁰ K)) hab
        simpa only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] using h
      have ha_sp : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) ≠ 0 := by
        simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using haK
      rw [coe_toPrincipalIdeal]
      change FractionalIdeal.spanSingleton (𝓞 K)⁰ ((b : K) * (a : K)⁻¹) =
        (I : FractionalIdeal (𝓞 K)⁰ K) * (J : FractionalIdeal (𝓞 K)⁰ K)⁻¹
      rw [map_mul, map_inv₀]
      apply mul_right_cancel₀ hJ0
      rw [show (I : FractionalIdeal (𝓞 K)⁰ K) * (J : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
          (J : FractionalIdeal (𝓞 K)⁰ K) = (I : FractionalIdeal (𝓞 K)⁰ K) by
        rw [mul_assoc, inv_mul_cancel₀ hJ0, mul_one]]
      apply mul_right_cancel₀ ha_sp
      calc FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K))⁻¹ *
              (J : FractionalIdeal (𝓞 K)⁰ K) *
            FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)
          = FractionalIdeal.spanSingleton (𝓞 K)⁰ (b : K) * (J : FractionalIdeal (𝓞 K)⁰ K) *
              ((FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K))⁻¹ *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)) := by ring
        _ = FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) * (I : FractionalIdeal (𝓞 K)⁰ K) := by
              rw [inv_mul_cancel₀ ha_sp, mul_one, hspan]
        _ = (I : FractionalIdeal (𝓞 K)⁰ K) * FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) := by ring
    have hu_eq : GroundTheory.Global.idealUnit I hI.1 * (GroundTheory.Global.idealUnit J hJ.1)⁻¹ =
        toPrincipalIdeal (𝓞 K) K u :=
      Units.ext (by
        rw [Units.val_mul, Units.val_inv_eq_inv_val]
        exact h1.symm)
    simp only [z, map_mul, map_inv, hxI, hyJ, GroundTheory.Global.IdeleGroup.toFractionalIdeal_diagonal,
      hu_eq, mul_inv_cancel]
  have hz_fin : GroundTheory.Global.IdeleGroup.toFinite K z ∈
      GroundTheory.Global.IdeleGroup.idealLevel 𝔣₀ := by
    rw [GroundTheory.Global.IdeleGroup.idealLevel, GroundTheory.Global.IdeleGroup.mem_finiteLevel]
    intro v
    rw [GroundTheory.Global.IdeleGroup.finiteComponent_toFinite]
    by_cases hv : v.asIdeal ∣ 𝔣₀
    · have hxv := (GroundTheory.Global.IdeleGroup.mem_primeToLevel.mp hx).2 v hv
      have hyv := (GroundTheory.Global.IdeleGroup.mem_primeToLevel.mp hy).2 v hv
      have hua := finiteProj_diagonal_mem_unitsLevel 𝔣₀ h𝔣₀ ha0 ha1 hv
      have hub := finiteProj_diagonal_mem_unitsLevel 𝔣₀ h𝔣₀ hb0 hb1 hv
      have hu_mem : GroundTheory.Global.IdeleGroup.finiteProj v
            (GroundTheory.Global.IdeleGroup.diagonal K u) ∈
          GroundTheory.Global.unitsLevel v (multiplicity v.asIdeal 𝔣₀) := by
        change GroundTheory.Global.IdeleGroup.finiteProj v
          (GroundTheory.Global.IdeleGroup.diagonal K (ub * ua⁻¹)) ∈ _
        rw [map_mul, map_inv, map_mul, map_inv]
        exact mul_mem hub (inv_mem hua)
      simpa only [z, map_mul, map_inv] using
        mul_mem (mul_mem hxv (inv_mem hyv)) (inv_mem hu_mem)
    · have hord0 : GroundTheory.Global.IdeleGroup.ord v z = 0 := by
        rw [← GroundTheory.Global.IdeleGroup.count_toFractionalIdeal, hz_frac, Units.val_one,
          FractionalIdeal.count_one]
      change GroundTheory.Global.IdeleGroup.finiteProj v z ∈
        GroundTheory.Global.unitsLevel v (multiplicity v.asIdeal 𝔣₀)
      rw [multiplicity_eq_zero_of_not_dvd hv, GroundTheory.Global.unitsLevel_zero,
        Submonoid.mem_units_iff]
      exact (GroundTheory.Global.IdeleGroup.ord_eq_zero_iff v z).1 hord0
  have hz_inf : GroundTheory.Global.IdeleGroup.toInfinite K z ∈
      GroundTheory.Global.IdeleGroup.infinitePositive K := by
    have hxinf := (GroundTheory.Global.IdeleGroup.mem_primeToLevel.mp hx).1
    have hyinf := (GroundTheory.Global.IdeleGroup.mem_primeToLevel.mp hy).1
    have htz : GroundTheory.Global.IdeleGroup.toInfinite K z =
        (GroundTheory.Global.IdeleGroup.toInfinite K
          (GroundTheory.Global.IdeleGroup.diagonal K u))⁻¹ := by
      simp only [z, map_mul, map_inv, hxinf, hyinf, inv_one, mul_one, one_mul]
    rw [htz]
    refine inv_mem (fun w hw ↦ ?_)
    have hemb_u : InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (((GroundTheory.Global.IdeleGroup.toInfinite K
          (GroundTheory.Global.IdeleGroup.diagonal K u) : (InfiniteAdeleRing K)ˣ) :
            InfiniteAdeleRing K) w) =
        InfinitePlace.embedding_of_isReal hw (u : K) := by
      change InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (algebraMap K (InfiniteAdeleRing K) (u : K) w) = _
      rw [InfiniteAdeleRing.algebraMap_apply]
      simp
    rw [hemb_u]
    have hσ := hpos (InfinitePlace.embedding_of_isReal hw)
    change 0 < InfinitePlace.embedding_of_isReal hw ((b : K) * (a : K)⁻¹)
    rw [map_mul, map_inv₀]
    exact mul_pos hσ.2 (inv_pos.mpr hσ.1)
  have hz_ker_fin : χa.toIdele (GroundTheory.Global.IdeleGroup.ofFinite
      (GroundTheory.Global.IdeleGroup.toFinite K z)) = 1 := by
    have hlev : GroundTheory.Global.IdeleGroup.idealLevel 𝔣₀ ≤
        GroundTheory.Global.IdeleGroup.idealLevel χa.conductor :=
      GroundTheory.Global.IdeleGroup.finiteLevel_antitone hmult_le
    exact (MonoidHom.mem_ker.mp (χa.map_idealLevel_conductor_le_ker
      ⟨_, hlev hz_fin, rfl⟩))
  have hz_ker_inf : χa.toIdele (GroundTheory.Global.IdeleGroup.ofInfinite
      (GroundTheory.Global.IdeleGroup.toInfinite K z)) = 1 :=
    toIdele_ofInfinite_infinitePositive_eq_one χ hfin hquad hz_inf
  have hz1 : χa.toIdele z = 1 := by
    rw [← GroundTheory.Global.IdeleGroup.ofFinite_mul_ofInfinite z, map_mul, hz_ker_fin, hz_ker_inf,
      one_mul]
  have hdiag1 : χa.toIdele (GroundTheory.Global.IdeleGroup.diagonal K u) = 1 :=
    χa.toIdele_diagonal u
  simp only [z, map_mul, map_inv, hdiag1, inv_one, mul_one] at hz1
  rw [mul_inv_eq_one.mp hz1]

open Classical in
private lemma differentiableOn_eulerProd {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      ∏ v ∈ S, ((1 : ℂ) - (if χ.IsUnramifiedAt v then χ.localValue v else 0) *
        ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) {1}ᶜ := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableOn_const _
  | insert P s_fin hPs ih =>
    have hNP : ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
    have hfac : DifferentiableOn ℂ (fun s : ℂ ↦
        (1 : ℂ) - (if χ.IsUnramifiedAt P then χ.localValue P else 0) *
          ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-s)) {1}ᶜ :=
      ((differentiable_const _).sub ((differentiable_const _).mul
        (Differentiable.const_cpow differentiable_neg (Or.inl hNP)))).differentiableOn
    have hfun : (fun s : ℂ ↦ ∏ v ∈ insert P s_fin,
        ((1 : ℂ) - (if χ.IsUnramifiedAt v then χ.localValue v else 0) *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) =
        (fun s : ℂ ↦
          ((1 : ℂ) - (if χ.IsUnramifiedAt P then χ.localValue P else 0) *
            ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ^ (-s)) *
          ∏ v ∈ s_fin, ((1 : ℂ) - (if χ.IsUnramifiedAt v then χ.localValue v else 0) *
            ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))) :=
      funext fun s ↦ Finset.prod_insert hPs
    rw [hfun]
    exact hfac.mul ih

open Classical in
private lemma heckeSDepleted_eq_rayZetaSum {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (𝔣₀ : Ideal (𝓞 K)) (h𝔣₀_ne : 𝔣₀ ≠ ⊥)
    (hdvd_iff : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔣₀ ↔ v ∈ S)
    (ε : Ideal (𝓞 K) → ℚ)
    (hε_cast : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔣₀ I →
      ((ε I : ℚ) : ℂ) = (New.Tower.toAlpogeHecke χ hfin).coeff I)
    (hε_ray : IsRayFun 𝔣₀ ε)
    (S_ray : Finset (Ideal (𝓞 K))) (hSc : ∀ a ∈ S_ray, CoprimeTo K 𝔣₀ a)
    (hSinj : ∀ a ∈ S_ray, ∀ b ∈ S_ray, RayRel K 𝔣₀ a b → a = b)
    (hScov : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔣₀ I → ∃ a ∈ S_ray, RayRel K 𝔣₀ I a)
    (Z : S_ray → ℂ → ℂ) (hZ : ∀ c : S_ray, IsRayZeta 𝔣₀ c.1 (Z c)) :
    ∀ s ∈ ({1}ᶜ : Set ℂ),
      ∑ c : S_ray, (ε c.1 : ℂ) * Z c s =
        New.Tower.heckeLContinued χ hfin s *
          ∏ v ∈ S, ((1 : ℂ) - (if χ.IsUnramifiedAt v then χ.localValue v else 0) *
            ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  let χa := New.Tower.toAlpogeHecke χ hfin
  let 𝔪₀ : Modulus K :=
    ⟨𝔣₀, h𝔣₀_ne, (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset⟩
  have hsupp_eq : 𝔪₀.support = S := by
    ext v
    rw [Modulus.mem_support_iff]
    exact hdvd_iff v
  let L_lhs : ℂ → ℂ := fun s ↦ ∑ c : S_ray, (ε c.1 : ℂ) * Z c s
  let L_rhs : ℂ → ℂ := fun s ↦ New.Tower.heckeLContinued χ hfin s *
    ∏ v ∈ S, ((1 : ℂ) - (if χ.IsUnramifiedAt v then χ.localValue v else 0) *
      ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s))
  have hdiff_lhs : DifferentiableOn ℂ L_lhs {1}ᶜ := fun s hs ↦
    DifferentiableWithinAt.fun_sum fun c _ ↦
      (differentiableWithinAt_const _).mul ((hZ c).1 s hs)
  have hdiff_rhs : DifferentiableOn ℂ L_rhs {1}ᶜ :=
    (New.Tower.heckeLContinued_differentiableOn χ hfin).mul (differentiableOn_eulerProd S χ)
  have heq_gt : ∀ s : ℂ, 1 < s.re → L_lhs s = L_rhs s := by
    intro s hs
    let wχ := heckeIdealWeightS χ hfin
    have hsum_wχ : Summable (idealTerm K wχ.toIdealArithmeticFunction s) := by
      refine summable_idealTerm_of_bounded_of_one_lt_re (C := 1) (fun I ↦ ?_) hs
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      exact χa.norm_coeff_le I.1
    have hrest := MultiplicativeIdealWeight.LSeries_restrictAway wχ S hsum_wχ
    rw [LSeries_heckeIdealWeightS_eq_heckeLContinued χ hfin hs] at hrest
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
      have hc_eq : wχ v.asIdeal = if χ.IsUnramifiedAt v then χ.localValue v else 0 :=
        New.Tower.alpogeCoeff_asIdeal_eq χ hfin v
      rw [← hc_eq, div_eq_mul_inv, ← Complex.cpow_neg]
    rw [h_rhs_eq, ← hrest, hnorm_res]
    have hZ_sum : ∀ c : S_ray, HasSum
        (fun I : (Ideal (𝓞 K))⁰ ↦
          if hI : CoprimeTo K 𝔣₀ I.1 ∧ RayRel K 𝔣₀ I.1 c.1 then
            (ε c.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0)
        ((ε c.1 : ℂ) * Z c s) := by
      intro c
      let ι : {I : Ideal (𝓞 K) // CoprimeTo K 𝔣₀ I ∧ RayRel K 𝔣₀ I c.1} →
          (Ideal (𝓞 K))⁰ := fun I ↦ ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1.1⟩
      have hinj : Function.Injective ι := fun a b hab ↦
        Subtype.ext (congrArg (fun x : (Ideal (𝓞 K))⁰ ↦ x.1) hab)
      rw [← hinj.hasSum_iff (f := fun I : (Ideal (𝓞 K))⁰ ↦
          if hI : CoprimeTo K 𝔣₀ I.1 ∧ RayRel K 𝔣₀ I.1 c.1 then
            (ε c.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0) (fun I hI ↦ by
            rw [dite_eq_right]
            intro hmem
            exact hI ⟨⟨I.1, hmem⟩, rfl⟩)]
      have hsub : ((fun I : (Ideal (𝓞 K))⁰ ↦
          if hI : CoprimeTo K 𝔣₀ I.1 ∧ RayRel K 𝔣₀ I.1 c.1 then
            (ε c.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0) ∘ ι) =
          fun I : {I : Ideal (𝓞 K) // CoprimeTo K 𝔣₀ I ∧ RayRel K 𝔣₀ I c.1} ↦
            (ε c.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
        funext I
        exact dite_eq_left I.2
      rw [hsub]
      exact ((hZ c).2 s hs).mul_left _
    have htotal := hasSum_sum (s := Finset.univ)
      fun c (_ : c ∈ (Finset.univ : Finset S_ray)) ↦ hZ_sum c
    have hterm_eq : (fun I : (Ideal (𝓞 K))⁰ ↦
        ∑ c : S_ray, if _ : CoprimeTo K 𝔣₀ I.1 ∧ RayRel K 𝔣₀ I.1 c.1 then
          (ε c.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) else 0) =
        idealTerm K wχ_res.toIdealArithmeticFunction s := by
      funext I
      rw [idealTerm_def, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.restrictAway_apply]
      by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) (S : Set (HeightOneSpectrum (𝓞 K)))
      · rw [ite_eq_left hI]
        have hI' : Ideal.IsPrimeTo (I : Ideal (𝓞 K))
            (𝔪₀.support : Set (HeightOneSpectrum (𝓞 K))) := hsupp_eq ▸ hI
        have hImem : (I : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo 𝔪₀ :=
          NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hI'
        have hIcop : CoprimeTo K 𝔣₀ I.1 := (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mpr hImem
        obtain ⟨a, ha, hIa⟩ := hScov I.1 hIcop
        rw [Finset.sum_eq_single (⟨a, ha⟩ : S_ray)]
        · rw [dite_eq_left ⟨hIcop, hIa⟩, div_eq_mul_inv, ← Complex.cpow_neg]
          congr 1
          have hεeq : (ε a : ℂ) = wχ I.1 := by
            rw [← hε_ray I.1 a hIcop (hSc a ha) hIa, hε_cast I.1 hIcop]
            rfl
          exact hεeq
        · intro b _ hb
          rw [dite_eq_right]
          rintro ⟨_, hIb⟩
          exact hb (Subtype.ext (hSinj _ b.2 _ ha (rayRel_trans (rayRel_symm hIb) hIa)))
        · simp
      · rw [ite_eq_right hI, zero_div]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [dite_eq_right]
        intro hmem
        have hI' := NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp
          ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp hmem.1)
        exact hI (hsupp_eq ▸ hI')
    rw [hterm_eq] at htotal
    exact htotal.tsum_eq.symm
  exact fun s hs ↦ Integrality.eqOn_compl_one hdiff_lhs hdiff_rhs heq_gt hs

open Classical in
private lemma rayZetaSum_smoothed_val_nonneg {K : Type} [Field K] [NumberField K]
    [IsTotallyReal K] (𝔣₀ : Ideal (𝓞 K)) (h𝔣₀_ne : 𝔣₀ ≠ ⊥)
    (S_ray : Finset (Ideal (𝓞 K))) (hSc : ∀ a ∈ S_ray, CoprimeTo K 𝔣₀ a)
    (hSinj : ∀ a ∈ S_ray, ∀ b ∈ S_ray, RayRel K 𝔣₀ a b → a = b)
    (hScov : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔣₀ I → ∃ a ∈ S_ray, RayRel K 𝔣₀ I a)
    (Z : S_ray → ℂ → ℂ) (hZ : ∀ c : S_ray, IsRayZeta 𝔣₀ c.1 (Z c))
    {n : ℕ} (hn : 2 ≤ n) (z : S_ray → ℚ)
    (hz : ∀ c : S_ray, Z c (1 - (n : ℕ) : ℂ) = z c)
    (ε : Ideal (𝓞 K) → ℚ) (hε_mem : ∀ I, CoprimeTo K 𝔣₀ I → ε I = 1 ∨ ε I = -1)
    (hε_mul : ∀ I J, CoprimeTo K 𝔣₀ I → CoprimeTo K 𝔣₀ J → ε (I * J) = ε I * ε J)
    (hε_ray : IsRayFun 𝔣₀ ε)
    {q : HeightOneSpectrum (𝓞 K)} (hq_cop : CoprimeTo K 𝔣₀ q.asIdeal)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_not_q : (ℓ : 𝓞 K) ∉ q.asIdeal) :
    0 ≤ padicValRat ℓ ((1 - ε q.asIdeal * (Ideal.absNorm q.asIdeal : ℚ) ^ n) *
      ∑ c : S_ray, ε c.1 * z c) := by
  have hℓ : ℓ.Prime := Fact.out
  let m : ℕ := 1 + S_ray.attach.sup fun c ↦ (padicValRat ℓ (z c)).natAbs
  have hpowm_ne : powMod K ℓ m ≠ ⊥ := powMod_ne_bot hℓ.ne_zero m
  let 𝔣m : Ideal (𝓞 K) := powMod K ℓ m * 𝔣₀
  have h𝔣m : 𝔣m ≠ ⊥ := mul_ne_zero hpowm_ne h𝔣₀_ne
  have hq_ℓ_cop : q.asIdeal ⊔ Ideal.span {(ℓ : 𝓞 K)} = ⊤ := by
    by_contra hne
    have heq := q.isMaximal.eq_of_le hne le_sup_left
    exact hℓ_not_q (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hq_powm : q.asIdeal ⊔ powMod K ℓ m = ⊤ := by
    rw [powMod, ← Ideal.span_singleton_pow, ← Ideal.isCoprime_iff_sup_eq]
    exact (Ideal.isCoprime_iff_sup_eq.mpr hq_ℓ_cop).pow_right
  have hq_m : CoprimeTo K 𝔣m q.asIdeal :=
    ⟨q.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_iff_sup_eq.mpr hq_powm).mul_right
        (Ideal.isCoprime_iff_sup_eq.mpr hq_cop.2))⟩
  obtain ⟨W, hW0, hW⟩ := exists_avoid_one_coprime_prime_k 𝔣₀ h𝔣₀_ne S_ray hSc hSinj hScov Z
    hZ n (by omega) z hz ℓ hℓ
  obtain ⟨𝔠', h𝔠'p, h𝔠'Np, h𝔠'lt, h𝔠'm, hrel_m, hav⟩ :=
    exists_degOne_prime_in_rayClass K 𝔣m q.asIdeal h𝔣m hq_m W ℓ hW0
  have h𝔠'0 : CoprimeTo K 𝔣₀ 𝔠' := coprimeTo_of_le (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) h𝔠'm
  have hrel_0 : RayRel K 𝔣₀ 𝔠' q.asIdeal :=
    PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) hrel_m
  have hrel_lm : RayRel K (powMod K ℓ m) 𝔠' q.asIdeal :=
    PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_left : 𝔣m ≤ powMod K ℓ m) hrel_m
  have hℓ_ne_N : ℓ ≠ Ideal.absNorm 𝔠' := Nat.ne_of_lt h𝔠'lt
  obtain ⟨τ, hτ, hq_twist⟩ := hW 𝔠' h𝔠'p h𝔠'Np h𝔠'0 hav
  choose q_c hqv hqval using hq_twist
  have hmod : Ideal.absNorm 𝔠' ^ n ≡ Ideal.absNorm q.asIdeal ^ n [MOD ℓ ^ m] :=
    (PositivityTheory.PfDRL.absNorm_modEq K ℓ m hrel_lm).pow n
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod.symm
  have hcast_t : (Ideal.absNorm 𝔠' : ℚ) ^ n - (Ideal.absNorm q.asIdeal : ℚ) ^ n =
      (ℓ : ℚ) ^ m * (t : ℚ) := by
    have h := congrArg (fun u : ℤ ↦ (u : ℚ)) ht
    push_cast at h
    exact h
  have hterm_val : ∀ c : S_ray,
      0 ≤ padicValRat ℓ (z c - (Ideal.absNorm q.asIdeal : ℚ) ^ n * z (τ c)) := by
    intro c
    have hsplit_q : z c - (Ideal.absNorm q.asIdeal : ℚ) ^ n * z (τ c) =
        -(q_c c) + ((Ideal.absNorm 𝔠' : ℚ) ^ n - (Ideal.absNorm q.asIdeal : ℚ) ^ n) * z (τ c) := by
      rw [← hqv c]
      ring
    rw [hsplit_q]
    refine PositivityTheory.PfDRL.val_add_nonneg ?_ ?_
    · rw [padicValRat.neg]
      exact hqval c hℓ_ne_N
    · rw [hcast_t]
      by_cases ht0 : t = 0
      · simp [ht0]
      by_cases hz0 : z (τ c) = 0
      · simp [hz0]
      have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      have ht0' : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht0
      have hℓm : padicValRat ℓ ((ℓ : ℚ) ^ m) = m := by
        rw [show ((ℓ : ℚ) ^ m) = ((ℓ ^ m : ℕ) : ℚ) by push_cast; rfl,
          padicValRat.of_nat, Nat.multiplicity_prime_pow]
      rw [mul_assoc, padicValRat.mul (pow_ne_zero _ hℓ0) (mul_ne_zero ht0' hz0),
        padicValRat.mul ht0' hz0, hℓm]
      have hvt : 0 ≤ padicValRat ℓ (t : ℚ) := by
        rw [padicValRat.of_int]
        exact Nat.cast_nonneg _
      have hle_sup : (padicValRat ℓ (z (τ c))).natAbs ≤ m :=
        le_trans (Finset.le_sup (f := fun c : S_ray ↦ (padicValRat ℓ (z c)).natAbs)
          (Finset.mem_attach S_ray (τ c))) (Nat.le_add_left _ 1)
      have hleZ : ((padicValRat ℓ (z (τ c))).natAbs : ℤ) ≤ (m : ℤ) :=
        Int.ofNat_le.mpr hle_sup
      have key : -(padicValRat ℓ (z (τ c))) ≤ (m : ℤ) := by
        refine le_trans ?_ hleZ
        rw [← Int.natAbs_neg]
        exact Int.le_natAbs
      linarith
  have hε_τ : ∀ c : S_ray, ε q.asIdeal * ε (τ c).1 = ε c.1 := by
    intro c
    have hmul_rel : RayRel K 𝔣₀ (q.asIdeal * (τ c).1) (𝔠' * (τ c).1) := by
      simpa only [mul_comm] using rayRel_mul_left (τ c).1 (rayRel_symm hrel_0)
    have hrel_c : RayRel K 𝔣₀ (q.asIdeal * (τ c).1) c.1 := rayRel_trans hmul_rel (hτ c)
    rw [← hε_mul q.asIdeal (τ c).1 hq_cop (hSc _ (τ c).2)]
    exact hε_ray (q.asIdeal * (τ c).1) c.1 (coprimeTo_mul hq_cop (hSc _ (τ c).2)) (hSc _ c.2) hrel_c
  have hprod_eq : (1 - ε q.asIdeal * (Ideal.absNorm q.asIdeal : ℚ) ^ n) * (∑ c : S_ray, ε c.1 * z c) =
      ∑ c : S_ray, ε c.1 * (z c - (Ideal.absNorm q.asIdeal : ℚ) ^ n * z (τ c)) := by
    have hreind : (∑ c : S_ray, ε c.1 * z c) = ∑ c : S_ray, ε (τ c).1 * z (τ c) :=
      (Fintype.sum_equiv τ _ _ fun _ ↦ rfl).symm
    rw [sub_mul, one_mul]
    conv_lhs =>
      arg 2
      rw [hreind, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmul_c : ε q.asIdeal * (Ideal.absNorm q.asIdeal : ℚ) ^ n * (ε (τ c).1 * z (τ c)) =
        ε c.1 * ((Ideal.absNorm q.asIdeal : ℚ) ^ n * z (τ c)) := by
      calc ε q.asIdeal * (Ideal.absNorm q.asIdeal : ℚ) ^ n * (ε (τ c).1 * z (τ c))
          = (ε q.asIdeal * ε (τ c).1) * ((Ideal.absNorm q.asIdeal : ℚ) ^ n * z (τ c)) := by ring
        _ = ε c.1 * ((Ideal.absNorm q.asIdeal : ℚ) ^ n * z (τ c)) := by rw [hε_τ c]
    rw [hmul_c, ← mul_sub]
  rw [hprod_eq]
  refine PositivityTheory.PfDRL.val_sum_nonneg _ _ fun c _ ↦
    PositivityTheory.PfDRL.val_mul_nonneg ?_ (hterm_val c)
  rcases hε_mem c.1 (hSc _ c.2) with hc1 | hc1 <;> simp [hc1]

open Classical in
/-- Deligne–Ribet `(S, T)`-smoothed rationality and `ℓ`-adic integrality for any finite-order
quadratic Hecke character `χ` over any totally real number field `K`, using `classTwist_value_int`
and `exists_degOne_prime_in_rayClass`. -/
theorem heckeSDepleted_smoothed_integrality {K : Type} [Field K] [NumberField K]
    [IsTotallyReal K]
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (hunram : ∀ v ∉ S, χ.IsUnramifiedAt v) (hquad : ∀ c, χ c ^ 2 = 1)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ L_S : ℚ,
      (L_S : ℂ) = New.Tower.heckeLContinued χ hfin (1 - (n : ℤ) : ℂ) *
        ∏ v ∈ S, ((1 : ℂ) - (if χ.IsUnramifiedAt v then χ.localValue v else 0) *
          ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-(1 - (n : ℤ) : ℂ))) ∧
      ∀ q ∈ T, ∀ p_rat : ℕ, p_rat.Prime → (p_rat : 𝓞 K) ∈ q.asIdeal →
        (∀ v ∈ S, ¬ ((p_rat : 𝓞 K) ∈ v.asIdeal)) →
        ∀ ℓ : ℕ, [Fact ℓ.Prime] → ℓ ≠ p_rat →
          ‖(((1 : ℚ) - (if χ.IsUnramifiedAt q then (if χ.localValue q = 1 then (1 : ℚ) else -1) else 0) *
            (Ideal.absNorm q.asIdeal : ℚ) ^ n) * L_S : ℚ_[ℓ])‖ ≤ 1 := by
  let χa := New.Tower.toAlpogeHecke χ hfin
  let 𝔣₀ : Ideal (𝓞 K) := χa.conductor * ∏ v ∈ S, v.asIdeal
  have h𝔣₀_ne : 𝔣₀ ≠ ⊥ := by
    refine mul_ne_zero χa.conductor_ne_bot ?_
    rw [Finset.prod_ne_zero_iff]
    intro v _
    rw [Submodule.zero_eq_bot]
    exact v.ne_bot
  have hcond_dvd : χa.conductor ∣ 𝔣₀ := dvd_mul_right _ _
  have hdvd_iff : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔣₀ ↔ v ∈ S := by
    intro v
    constructor
    · intro hv
      rcases (HeightOneSpectrum.prime v).dvd_or_dvd hv with hc | hp
      · by_contra hvS
        have hu : χ.IsUnramifiedAt v := hunram v hvS
        have h0 : χa.coeff v.asIdeal = 0 := GroundTheory.Global.HeckeCharacter.coeff_asIdeal_of_dvd _ hc
        have hloc := New.Tower.alpogeCoeff_asIdeal_eq χ hfin v
        rw [ite_eq_left hu] at hloc
        exact isUnramifiedAt_localValue_ne_zero χ hfin hu (hloc.symm.trans h0)
      · obtain ⟨w, hw, hvw⟩ := ((HeightOneSpectrum.prime v).dvd_finsetProd_iff
          (fun w : HeightOneSpectrum (𝓞 K) ↦ w.asIdeal)).mp hp
        exact GroundTheory.Global.heightOneSpectrum_eq_of_dvd hvw ▸ hw
    · intro hv
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) _
  let ε : Ideal (𝓞 K) → ℚ := fun I ↦
    if CoprimeTo K 𝔣₀ I then (if χa.coeff I = 1 then 1 else -1) else 0
  have hcoeff_sq : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔣₀ I → χa.coeff I ^ 2 = 1 := by
    intro I hI
    have hI_cond : IsCoprime I χa.conductor :=
      Ideal.isCoprime_iff_sup_eq.mpr
        (top_le_iff.mp (hI.2.ge.trans (sup_le_sup_left (Ideal.le_of_dvd hcond_dvd) I)))
    obtain ⟨y, hy, hyI⟩ := GroundTheory.Global.IdeleGroup.exists_mem_primeToLevel
      (GroundTheory.Global.idealUnit_mem_idealsPrimeTo hI.1 hI_cond)
    rw [χa.coeff_of_mem ⟨hI.1, hI_cond⟩, χa.idealCharacter_apply hy _ hyI, pow_two,
      ← Circle.coe_mul, ← map_mul, New.Tower.coe_toAlpogeHecke_toIdele, map_mul, map_mul, ← pow_two]
    exact hquad _
  have hε_cast : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔣₀ I → ((ε I : ℚ) : ℂ) = χa.coeff I := by
    intro I hI
    simp only [ε, ite_eq_left hI]
    rcases sq_eq_one_iff.mp (hcoeff_sq I hI) with h1 | hneg1
    · simp [h1]
    · have hne1 : χa.coeff I ≠ 1 := by rw [hneg1]; norm_num
      rw [ite_eq_right hne1, hneg1]
      norm_num
  have hε_mem : ∀ I : Ideal (𝓞 K), CoprimeTo K 𝔣₀ I → ε I = 1 ∨ ε I = -1 := by
    intro I hI
    simp only [ε, ite_eq_left hI]
    split_ifs <;> simp
  have hε_mul : ∀ I J : Ideal (𝓞 K), CoprimeTo K 𝔣₀ I → CoprimeTo K 𝔣₀ J →
      ε (I * J) = ε I * ε J := by
    intro I J hI hJ
    have hIJ : CoprimeTo K 𝔣₀ (I * J) := coprimeTo_mul hI hJ
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_mul, hε_cast (I * J) hIJ, hε_cast I hI, hε_cast J hJ, χa.coeff_mul]
  have hε_ray : IsRayFun 𝔣₀ ε := fun I J hI hJ hrel ↦ by
    apply Rat.cast_injective (α := ℂ)
    rw [hε_cast I hI, hε_cast J hJ]
    exact hecke_coeff_rayRel_eq χ hfin hquad h𝔣₀_ne hcond_dvd hI hJ hrel
  have hε_prime : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ε v.asIdeal = (if χ.IsUnramifiedAt v then (if χ.localValue v = 1 then 1 else -1) else 0) := by
    intro v hvS
    have hv_cop : CoprimeTo K 𝔣₀ v.asIdeal := by
      refine ⟨v.ne_bot, Ideal.isCoprime_iff_sup_eq.mp ?_⟩
      exact (GroundTheory.Global.isCoprime_asIdeal_iff v 𝔣₀).mpr (fun hd ↦ hvS ((hdvd_iff v).mp hd))
    have hu : χ.IsUnramifiedAt v := hunram v hvS
    have hloc : χa.coeff v.asIdeal = χ.localValue v := by
      have h := New.Tower.alpogeCoeff_asIdeal_eq χ hfin v
      rwa [ite_eq_left hu] at h
    apply Rat.cast_injective (α := ℂ)
    rw [hε_cast v.asIdeal hv_cop, hloc, ite_eq_left hu]
    have hloc_sq : χ.localValue v ^ 2 = 1 := hloc ▸ hcoeff_sq v.asIdeal hv_cop
    rcases sq_eq_one_iff.mp hloc_sq with h1 | hneg1
    · simp [h1]
    · have hne1 : χ.localValue v ≠ 1 := by rw [hneg1]; norm_num
      rw [ite_eq_right hne1, hneg1]
      norm_num
  obtain ⟨S_ray, hSc, hSinj, hScov⟩ := finRay K 𝔣₀ h𝔣₀_ne
  obtain ⟨Z, hZ⟩ := exists_classZeta K 𝔣₀ h𝔣₀_ne S_ray hSc hSinj hScov
  choose z hz using fun c : S_ray ↦ (hZ c).2 n (by omega)
  refine ⟨∑ c : S_ray, ε c.1 * z c, ?_, ?_⟩
  · have h1n_ne : (1 - (n : ℤ) : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
      rw [Set.mem_compl_singleton_iff]
      intro h
      have hC : ((1 - (n : ℤ) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by simpa using h
      have hZ_eq : (1 - (n : ℤ)) = 1 := Int.cast_injective hC
      omega
    have heq_at := heckeSDepleted_eq_rayZetaSum S χ hfin 𝔣₀ h𝔣₀_ne hdvd_iff ε hε_cast hε_ray
      S_ray hSc hSinj hScov Z (fun c ↦ (hZ c).1) (1 - (n : ℤ) : ℂ) h1n_ne
    refine Eq.trans ?_ heq_at
    simp only [Rat.cast_sum, Rat.cast_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    have hcast : (1 - (n : ℤ) : ℂ) = 1 - (n : ℂ) := by push_cast; rfl
    rw [hcast, hz c]
  · intro q _hq p_rat hp_rat hqp hS_p ℓ hfact_ℓ hℓ_ne
    have hℓ : ℓ.Prime := Fact.out
    have hq_notS : q ∉ S := fun hqS ↦ hS_p q hqS hqp
    have hq_cop : CoprimeTo K 𝔣₀ q.asIdeal :=
      ⟨q.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
        ((GroundTheory.Global.isCoprime_asIdeal_iff q 𝔣₀).mpr fun hd ↦
          hq_notS ((hdvd_iff q).mp hd))⟩
    have hℓ_not_q : (ℓ : 𝓞 K) ∉ q.asIdeal := by
      intro hℓq
      have hcop_nat : Nat.Coprime ℓ p_rat :=
        (Nat.coprime_primes hℓ hp_rat).mpr hℓ_ne
      have hab := Nat.gcd_eq_gcd_ab ℓ p_rat
      rw [hcop_nat, Nat.cast_one] at hab
      have h1 : (1 : 𝓞 K) = (ℓ : 𝓞 K) * (Nat.gcdA ℓ p_rat : 𝓞 K) +
          (p_rat : 𝓞 K) * (Nat.gcdB ℓ p_rat : 𝓞 K) := by
        exact_mod_cast hab
      have h1q : (1 : 𝓞 K) ∈ q.asIdeal :=
        h1 ▸ q.asIdeal.add_mem (q.asIdeal.mul_mem_right _ hℓq) (q.asIdeal.mul_mem_right _ hqp)
      exact q.isPrime.ne_top ((Ideal.eq_top_iff_one q.asIdeal).mpr h1q)
    have hpadic_val := rayZetaSum_smoothed_val_nonneg 𝔣₀ h𝔣₀_ne S_ray hSc hSinj hScov Z
      (fun c ↦ (hZ c).1) hn z hz ε hε_mem hε_mul hε_ray hq_cop hℓ_not_q
    rw [hε_prime q hq_notS] at hpadic_val
    have hval_cast :
        (((1 : ℚ) - (if χ.IsUnramifiedAt q then (if χ.localValue q = 1 then (1 : ℚ) else -1) else 0) *
            (Ideal.absNorm q.asIdeal : ℚ) ^ n) * (∑ c : S_ray, ε c.1 * z c) : ℚ_[ℓ]) =
          ((((1 : ℚ) - (if χ.IsUnramifiedAt q then (if χ.localValue q = 1 then (1 : ℚ) else -1) else 0) *
            (Ideal.absNorm q.asIdeal : ℚ) ^ n) * (∑ c : S_ray, ε c.1 * z c) : ℚ) : ℚ_[ℓ]) := by
      push_cast
      rfl
    rw [hval_cast, Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast]
    exact hpadic_val

end Lib.DeligneRibet

