module

public import Lib.LFunctions.Hecke
public import New.Analytic.Defs
import New.Analytic.Chain
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Positivity

/-!
# Zero-free region for finite-order Hecke L-functions

For any number field `K` and any finite-order unitary Hecke character
`χ : GroundTheory.Global.HeckeCharacter K`, this file proves:

* `New.General.norm_rootNumber_eq_one`: `‖χ.rootNumber‖ = 1` via Schwarz reflection at `Re s = 1/2`.
* `New.General.entireLHecke` and `New.General.regularLHecke`: the entire continuation of `L(s, χ)` (with
  the simple pole at `s = 1` removed when `χ = 1`) and its regularized version divided by `s + 2`
  when `χ = 1`.
* `New.General.norm_regularLHecke_le_poly`: uniform polynomial bound in `Re s ≥ 1/2` via the
  functional equation and `PhragmenLindelof.vertical_strip` on `[-1/2, 3/2]`.
* `New.General.entireLHecke_one_ne_zero_of_sq_eq_one`: `entireLHecke χ 1 ≠ 0` for `χ = 1` (residue)
  and for nontrivial quadratic `χ` (`χ ^ 2 = 1`) via `LSeries.positive_of_differentiable_of_eqOn`
  and the trivial zero `ζ_K(-2) = 0`.
* `New.General.exists_norm_logDeriv_entireLHecke_le` and `New.General.eventually_norm_logDeriv_entireLHecke_le`:
  uniform polynomial zero-free region and `logDeriv` bound `‖(L'/L)(s, χ)‖ ≤ 2 l^25` on
  `Re s ≥ 1 - l⁻²⁵`, `‖s‖ ≤ exp l`.
* `New.General.LSeriesHasSum_hecke_mul_idealVonMangoldt`: the Dirichlet series identity
  `∑_I χ(I) Λ_K(I) (N I)^(-s) = δ_{χ=1} / (s - 1) - logDeriv (entireLHecke χ) s` on `Re s > 1`.
-/

@[expose] public section

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric Asymptotics
  NumberField InfinitePlace IsDedekindDomain HadamardThreeLines
  GroundTheory.Global
open scoped NumberField.AdeleRing ComplexConjugate Classical ComplexOrder

namespace New.General
open New

variable {K : Type} [Field K] [NumberField K]

/-! ### Section 1: Finite-order Hecke characters and `‖χ.rootNumber‖ = 1` -/

/-- A Tate-thesis unitary Hecke character has finite order if some positive power is trivial. -/
def IsFiniteOrderHecke (χ : HeckeCharacter K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ c : GroundTheory.Global.IdeleClassGroup K, χ c ^ n = 1

lemma isFiniteOrderHecke_one : IsFiniteOrderHecke (1 : HeckeCharacter K) :=
  ⟨1, one_pos, fun _ ↦ by simp⟩

lemma IsFiniteOrderHecke.inv {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ) :
    IsFiniteOrderHecke χ⁻¹ := by
  obtain ⟨n, hn, hpow⟩ := hχ
  refine ⟨n, hn, fun c ↦ ?_⟩
  change (χ c)⁻¹ ^ n = 1
  rw [inv_pow, hpow c, inv_one]

lemma IsFiniteOrderHecke.mul {χ₁ χ₂ : HeckeCharacter K}
    (h₁ : IsFiniteOrderHecke χ₁) (h₂ : IsFiniteOrderHecke χ₂) :
    IsFiniteOrderHecke (χ₁ * χ₂) := by
  obtain ⟨n₁, hn₁, hp₁⟩ := h₁
  obtain ⟨n₂, hn₂, hp₂⟩ := h₂
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, fun c ↦ ?_⟩
  change (χ₁ c * χ₂ c) ^ (n₁ * n₂) = 1
  rw [mul_pow, pow_mul, hp₁ c, one_pow, one_mul, mul_comm, pow_mul, hp₂ c, one_pow]

lemma IsFiniteOrderHecke.pow {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ) (k : ℕ) :
    IsFiniteOrderHecke (χ ^ k) := by
  obtain ⟨n, hn, hpow⟩ := hχ
  have hpow_apply : ∀ (m : ℕ) (c : GroundTheory.Global.IdeleClassGroup K),
      (χ ^ m) c = χ c ^ m := fun m c ↦ by
    induction m with
    | zero => rfl
    | succ r ihr =>
      rw [pow_succ, pow_succ]
      exact congrArg (· * χ c) ihr
  refine ⟨n, hn, fun c ↦ ?_⟩
  rw [hpow_apply k c, ← pow_mul, mul_comm, pow_mul, hpow c, one_pow]

lemma isFiniteOrderHecke_toAlpogeHecke (χ : NumberField.HeckeCharacter (𝓞 K) K)
    (hχ : HeckeCharacterIsFiniteOrder χ) :
    IsFiniteOrderHecke (New.Tower.toAlpogeHecke χ hχ) := by
  obtain ⟨n, hn, hpow⟩ := hχ
  refine ⟨n, hn, fun c ↦ Subtype.ext ?_⟩
  rw [Circle.coe_pow, Circle.coe_one]
  exact hpow _

/-- A nontrivial finite-order Hecke character is never of the form `x ↦ |x|^(i τ)`. -/
lemma IsFiniteOrderHecke.not_exists_eq_ideleModule_cpow {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) (hχ1 : χ ≠ 1) :
    ¬ ∃ τ : ℝ, ∀ x : GroundTheory.Global.IdeleGroup K,
      (χ.toIdele x : ℂ) = ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by
  rintro ⟨τ, hτ⟩
  obtain ⟨n, hn, hpow⟩ := hχ
  by_cases hτ0 : τ = 0
  · apply hχ1
    ext c
    obtain ⟨x, rfl⟩ := GroundTheory.Global.IdeleClassGroup.mk_surjective K c
    have hx := hτ x
    simp only [hτ0, ofReal_zero, zero_mul, cpow_zero] at hx
    exact hx
  · let r : {t : ℝ // 0 < t} := ⟨Real.exp (Real.pi / (n * τ)), Real.exp_pos _⟩
    obtain ⟨x, hx⟩ := GroundTheory.Global.IdeleGroup.ideleModule_surjective (K := K) r
    have hval := hτ x
    rw [hx] at hval
    have h1 : ((χ.toIdele x : Circle) : ℂ) ^ n = 1 := by
      rw [← Circle.coe_pow, HeckeCharacter.toIdele_apply, hpow, Circle.coe_one]
    rw [hval] at h1
    have hexp : ((r : ℝ) : ℂ) ^ ((τ : ℂ) * I) =
        Complex.exp (((Real.pi / (n * τ) : ℝ) : ℂ) * ((τ : ℂ) * I)) := by
      rw [show ((r : ℝ) : ℂ) = Complex.exp ((Real.pi / (n * τ) : ℝ) : ℂ) by
        simp [r, Complex.ofReal_exp]]
      rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
      · rw [Complex.ofReal_im]; linarith [Real.pi_pos]
      · rw [Complex.ofReal_im]; linarith [Real.pi_pos]
    rw [hexp, ← Complex.exp_natCast_mul] at h1
    have harg : (n : ℂ) * (((Real.pi / (n * τ) : ℝ) : ℂ) * ((τ : ℂ) * I)) = (Real.pi : ℂ) * I := by
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ0
      push_cast
      field_simp [hn', hτ']
    rw [harg, Complex.exp_pi_mul_I] at h1
    norm_num at h1

lemma IsFiniteOrderHecke.infiniteTau_eq_zero {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) (w : InfinitePlace K) : χ.infiniteTau w = 0 := by
  obtain ⟨n, hn, hpow⟩ := hχ
  have key : ∀ t : ℝ, Complex.exp (((n * w.mult * χ.infiniteTau w : ℝ) : ℂ) * t * I) =
      Complex.exp (((0 : ℝ) : ℂ) * t * I) := by
    intro t
    obtain ⟨a, ha⟩ := exists_extensionEmbedding_eq_ofReal w (Real.exp t)
    have ha0 : a ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at ha
      exact (Real.exp_pos t).ne' (by exact_mod_cast ha.symm)
    have hnorm : ‖a‖ = Real.exp t := by
      rw [← norm_extensionEmbedding', ha, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t)]
    have h1 : (χ.infiniteComponent w (Units.mk0 a ha0) : ℂ) ^ n = 1 := by
      rw [← Circle.coe_pow, HeckeCharacter.infiniteComponent_apply, HeckeCharacter.toIdele_apply,
        hpow, Circle.coe_one]
    rw [χ.infiniteComponent_eq, Units.val_mk0, ha, hnorm,
      div_self (by exact_mod_cast (Real.exp_pos t).ne' : ((Real.exp t : ℝ) : ℂ) ≠ 0),
      one_zpow, one_mul, ← Real.exp_natCast_mul, ofReal_exp_cpow, ← Complex.exp_natCast_mul] at h1
    rw [ofReal_zero, zero_mul, zero_mul, Complex.exp_zero, ← h1]
    congr 1
    push_cast
    ring
  have h0 : (n : ℝ) * (w.mult : ℝ) * χ.infiniteTau w = 0 := eq_of_forall_exp_mul_I key
  have hM1 : (1 : ℝ) ≤ (w.mult : ℝ) := InfinitePlace.one_le_mult
  have hM0 : (n : ℝ) * (w.mult : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (by linarith)
  exact (mul_eq_zero.mp h0).resolve_left hM0

lemma IsFiniteOrderHecke.infiniteWeight_eq_zero_of_isComplex {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) {w : InfinitePlace K} (hw : w.IsComplex) :
    χ.infiniteWeight w = 0 := by
  have htau : χ.infiniteTau w = 0 := hχ.infiniteTau_eq_zero w
  obtain ⟨n, hn, hpow⟩ := hχ
  have key : ∀ θ : ℝ, Complex.exp ((((n : ℤ) * χ.infiniteWeight w : ℤ) : ℝ) * θ * I) =
      Complex.exp (((0 : ℝ) : ℂ) * θ * I) := by
    intro θ
    obtain ⟨a, ha⟩ := InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex hw
      (Complex.exp (θ * I))
    have ha0 : a ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at ha
      exact Complex.exp_ne_zero _ ha.symm
    have hnorm : ‖a‖ = 1 := by
      rw [← norm_extensionEmbedding', ha, Complex.norm_exp_ofReal_mul_I]
    have h1 : (χ.infiniteComponent w (Units.mk0 a ha0) : ℂ) ^ n = 1 := by
      rw [← Circle.coe_pow, HeckeCharacter.infiniteComponent_apply, HeckeCharacter.toIdele_apply,
        hpow, Circle.coe_one]
    rw [χ.infiniteComponent_eq, htau, Units.val_mk0, ha, hnorm,
      ofReal_one, div_one, one_pow, ofReal_one, ofReal_zero, zero_mul, cpow_zero, mul_one,
      ← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul] at h1
    rw [ofReal_zero, zero_mul, zero_mul, Complex.exp_zero, ← h1]
    congr 1
    push_cast
    ring
  have h0 : (((n : ℤ) * χ.infiniteWeight w : ℤ) : ℝ) = 0 := eq_of_forall_exp_mul_I key
  have h0' : (n : ℤ) * χ.infiniteWeight w = 0 := by exact_mod_cast h0
  exact (mul_eq_zero.mp h0').resolve_left (by exact_mod_cast hn.ne')

lemma IsFiniteOrderHecke.archExponent_eq_zero {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) (w : InfinitePlace K) : archExponent w χ = 0 := by
  obtain ⟨n, hn, hpow⟩ := hχ
  have key : ∀ t : ℝ, Complex.exp (((n * archExponent w χ : ℝ) : ℂ) * t * I) =
      Complex.exp (((0 : ℝ) : ℂ) * t * I) := by
    intro t
    let r : {x : ℝ // 0 < x} := ⟨Real.exp t, Real.exp_pos t⟩
    have h1 : (χ.toIdele (GroundTheory.Global.moduleSection w r) : ℂ) ^ n = 1 := by
      rw [← Circle.coe_pow, HeckeCharacter.toIdele_apply, hpow, Circle.coe_one]
    rw [archExponent_spec, show ((r : ℝ) : ℂ) = ((Real.exp t : ℝ) : ℂ) from rfl,
      ofReal_exp_cpow, ← Complex.exp_natCast_mul] at h1
    rw [ofReal_zero, zero_mul, zero_mul, Complex.exp_zero, ← h1]
    congr 1
    push_cast
    ring
  have h0 := eq_of_forall_exp_mul_I key
  exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hn.ne')

lemma IsFiniteOrderHecke.gammaFactor_inv_conj {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) (s : ℂ) :
    χ⁻¹.gammaFactor (conj s) = conj (χ.gammaFactor s) := by
  rw [HeckeCharacter.gammaFactor, HeckeCharacter.gammaFactor, map_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  unfold HeckeCharacter.infiniteGamma
  rw [hχ.infiniteTau_eq_zero w, hχ.inv.infiniteTau_eq_zero w]
  split_ifs with hw
  · rw [χ.infiniteWeight_inv_of_isReal hw]
    simp only [ofReal_zero, zero_mul, add_zero]
    rw [← Gammaℝ_conj, map_add, map_intCast]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [hχ.infiniteWeight_eq_zero_of_isComplex hc, hχ.inv.infiniteWeight_eq_zero_of_isComplex hc]
    simp only [ofReal_zero, zero_mul, add_zero, Int.natAbs_zero, Nat.cast_zero, zero_div]
    rw [Gammaℂ_conj]

lemma coeff_inv_eq_conj (χ : HeckeCharacter K) (I : Ideal (𝓞 K)) :
    χ⁻¹.coeff I = conj (χ.coeff I) := by
  by_cases hmem : I ≠ ⊥ ∧ IsCoprime I χ.conductor
  · have hmem' : I ≠ ⊥ ∧ IsCoprime I χ⁻¹.conductor := by rwa [HeckeCharacter.conductor_inv]
    rw [χ.coeff_of_mem hmem, χ⁻¹.coeff_of_mem hmem', ← Circle.coe_inv_eq_conj]
    congr 1
    obtain ⟨x, hx, hxeq⟩ := GroundTheory.Global.IdeleGroup.exists_mem_primeToLevel
      (idealUnit_mem_idealsPrimeTo hmem.1 hmem.2)
    have hx' : x ∈ GroundTheory.Global.IdeleGroup.primeToLevel χ⁻¹.conductor := by
      rwa [HeckeCharacter.conductor_inv]
    rw [χ.idealCharacter_apply hx _ hxeq, χ⁻¹.idealCharacter_apply hx' _ hxeq]
    rfl
  · have hmem' : ¬ (I ≠ ⊥ ∧ IsCoprime I χ⁻¹.conductor) := by rwa [HeckeCharacter.conductor_inv]
    rw [χ.coeff_of_not hmem, χ⁻¹.coeff_of_not hmem', map_zero]

lemma LFunction_inv_conj (χ : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    χ⁻¹.LFunction (conj s) = conj (χ.LFunction s) := by
  have hcs : 1 < (conj s).re := by simpa using hs
  rw [χ.LFunction_eq_tsum_coeffTerm hs, χ⁻¹.LFunction_eq_tsum_coeffTerm hcs]
  have hsum : HasSum (fun I ↦ conj (χ.coeffTerm s I)) (conj (∑' I, χ.coeffTerm s I)) :=
    ((χ.summable_norm_coeffTerm hs).of_norm.hasSum).map (starRingEnd ℂ) Complex.continuous_conj
  refine (hsum.congr_fun fun I ↦ ?_).tsum_eq
  rw [HeckeCharacter.coeffTerm_apply, HeckeCharacter.coeffTerm_apply, map_div₀, coeff_inv_eq_conj]
  congr 1
  simpa [conj_natCast] using
    Complex.cpow_conj (Ideal.absNorm I : ℂ) s (by simp [Real.pi_ne_zero.symm])

lemma IsFiniteOrderHecke.completedLFunction_inv_conj {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    χ⁻¹.completedLFunction (conj s) = conj (χ.completedLFunction s) := by
  let U : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  have hU_open : IsOpen U := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
  have hU_conn : IsPreconnected U := by
    refine (Set.Countable.isConnected_compl_of_one_lt_rank ?_
      (Set.toFinite ({0, 1} : Set ℂ)).countable).isPreconnected
    rw [Complex.rank_real_complex]
    norm_num
  have hdiff_c : ∀ (ψ : HeckeCharacter K), IsFiniteOrderHecke ψ →
      DifferentiableOn ℂ ψ.completedLFunction U := by
    intro ψ hψ
    by_cases hψ1 : ψ = 1
    · subst hψ1
      have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
          ((1 : HeckeCharacter K).toIdele x : ℂ) =
            ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := fun x ↦ by
        simp [HeckeCharacter.toIdele]
      intro z hz
      simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
      exact (HeckeCharacter.differentiableAt_completedLFunction_of_forall hτ
        (by simpa using hz.1) (by simpa using hz.2)).differentiableWithinAt
    · exact (ψ.differentiable_completedLFunction
        (hψ.not_exists_eq_ideleModule_cpow hψ1)).differentiableOn
  let g₁ : ℂ → ℂ := fun z ↦ χ⁻¹.completedLFunction z
  let g₂ : ℂ → ℂ := fun z ↦ conj (χ.completedLFunction (conj z))
  have hg₁ : AnalyticOnNhd ℂ g₁ U := (hdiff_c χ⁻¹ hχ.inv).analyticOnNhd hU_open
  have hg₂ : AnalyticOnNhd ℂ g₂ U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hcz : conj z ∈ U := by
      simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz ⊢
      exact ⟨fun h ↦ hz.1 (by simpa using congrArg conj h),
        fun h ↦ hz.2 (by simpa using congrArg conj h)⟩
    have hd := (hdiff_c χ hχ).differentiableAt (hU_open.mem_nhds hcz)
    simpa [g₂, Function.comp_def] using
      hd.hasDerivAt.conj_conj.differentiableAt.differentiableWithinAt (s := U)
  have h2U : (2 : ℂ) ∈ U := by
    simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    norm_num
  have hgerm : g₁ =ᶠ[𝓝 (2 : ℂ)] g₂ := by
    have hhp : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hhp.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz
    have hcz : 1 < (conj z).re := by simpa using hz
    simp only [g₁, g₂]
    rw [χ⁻¹.completedLFunction_eq hz, χ.completedLFunction_eq hcz, map_mul, map_mul,
      HeckeCharacter.discrNormConductor_inv]
    have hcpow : conj ((χ.discrNormConductor : ℂ) ^ (conj z / 2)) =
        (χ.discrNormConductor : ℂ) ^ (z / 2) := by
      have harg : (χ.discrNormConductor : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg χ.discrNormConductor_pos.le]
        exact Real.pi_ne_zero.symm
      simpa [conj_ofReal, map_div₀, map_ofNat] using
        (Complex.cpow_conj (χ.discrNormConductor : ℂ) (conj z / 2) harg).symm
    have hΓ := hχ.gammaFactor_inv_conj (conj z)
    rw [conj_conj] at hΓ
    have hL := LFunction_inv_conj χ hcz
    rw [conj_conj] at hL
    rw [hcpow, hΓ, hL]
  have hcsU : conj s ∈ U := by
    simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hs0 (by simpa using congrArg conj h),
      fun h ↦ hs1 (by simpa using congrArg conj h)⟩
  have heq := hg₁.eqOn_of_preconnected_of_eventuallyEq hg₂ hU_conn h2U hgerm hcsU
  simpa [g₁, g₂] using heq

/-- Every finite-order Hecke character has root number of modulus `1`. -/
theorem norm_rootNumber_eq_one {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ) :
    ‖χ.rootNumber‖ = 1 := by
  have hex : ∃ s : ℂ, s.re = 1 / 2 ∧ χ.completedLFunction s ≠ 0 := by
    by_contra hall
    push Not at hall
    let U : Set ℂ := ({0, 1} : Set ℂ)ᶜ
    have hU_open : IsOpen U := (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl
    have hU_conn : IsPreconnected U := by
      refine (Set.Countable.isConnected_compl_of_one_lt_rank ?_
        (Set.toFinite ({0, 1} : Set ℂ)).countable).isPreconnected
      rw [Complex.rank_real_complex]
      norm_num
    have hdiff : DifferentiableOn ℂ χ.completedLFunction U := by
      by_cases hχ1 : χ = 1
      · subst hχ1
        have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
            ((1 : HeckeCharacter K).toIdele x : ℂ) =
              ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := fun x ↦ by
          simp [HeckeCharacter.toIdele]
        intro z hz
        simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact (HeckeCharacter.differentiableAt_completedLFunction_of_forall hτ
          (by simpa using hz.1) (by simpa using hz.2)).differentiableWithinAt
      · exact (χ.differentiable_completedLFunction
          (hχ.not_exists_eq_ideleModule_cpow hχ1)).differentiableOn
    have hana : AnalyticOnNhd ℂ χ.completedLFunction U := hdiff.analyticOnNhd hU_open
    let z₀ : ℂ := 1 / 2 + I
    have hz₀U : z₀ ∈ U := by
      simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      constructor <;> intro h <;> have := congrArg Complex.re h <;> simp [z₀] at this
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, χ.completedLFunction z = 0 := by
      rw [Filter.frequently_iff]
      intro V hV
      rw [mem_nhdsWithin] at hV
      obtain ⟨W, hW_open, hz₀W, hWV⟩ := hV
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀W
      let z : ℂ := 1 / 2 + (1 + ε / 2) * I
      have hz_ne : z ≠ z₀ := by
        intro h
        have := congrArg Complex.im h
        simp [z, z₀] at this
        linarith
      have hz_dist : dist z z₀ < ε := by
        rw [Complex.dist_eq]
        have hsub : z - z₀ = ((ε / 2 : ℝ) : ℂ) * I := by simp [z, z₀]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε),
          Complex.norm_I, mul_one]
        linarith
      exact ⟨z, hWV ⟨hball hz_dist, hz_ne⟩, hall z (by simp [z])⟩
    have h2U : (2 : ℂ) ∈ U := by
      simp only [U, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      norm_num
    exact χ.completedLFunction_two_ne_zero
      (hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn hz₀U hfreq h2U)
  obtain ⟨s, hs_re, hs_ne⟩ := hex
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re
  have h1s : 1 - s = conj s := by
    apply Complex.ext
    · simp [hs_re]; norm_num
    · simp
  have hfe : χ.completedLFunction s = χ.rootNumber * χ⁻¹.completedLFunction (1 - s) := by
    refine χ.completedLFunction_eq_rootNumber_mul fun τ hτ ↦ ?_
    constructor <;> intro h <;> have := congrArg Complex.re h <;> simp [hs_re] at this
  rw [h1s, hχ.completedLFunction_inv_conj hs0 hs1] at hfe
  have hnorm := congrArg norm hfe
  rw [norm_mul, Complex.norm_conj] at hnorm
  have hpos : 0 < ‖χ.completedLFunction s‖ := norm_pos_iff.mpr hs_ne
  exact mul_right_cancel₀ hpos.ne' (by linarith)

/-! ### Section 2: `entireLHecke`, `regularLHecke`, and uniform polynomial bound -/

/-- The entire function attached to `χ`: `χ.continuedLFunction` for `χ ≠ 1`, and the removable
singularity fill of `(s - 1) * χ.continuedLFunction s` at `s = 1` for `χ = 1`. -/
def entireLHecke (χ : HeckeCharacter K) : ℂ → ℂ :=
  if χ = 1 then
    Function.update (fun s ↦ (s - 1) * χ.continuedLFunction s) 1
      (limUnder (𝓝[≠] (1 : ℂ)) (fun s ↦ (s - 1) * χ.continuedLFunction s))
  else
    χ.continuedLFunction

lemma entireLHecke_of_ne_one {χ : HeckeCharacter K} (hχ : χ ≠ 1) :
    entireLHecke χ = χ.continuedLFunction := by
  rw [entireLHecke, ite_eq_right hχ]

lemma entireLHecke_one_of_ne {s : ℂ} (hs : s ≠ 1) :
    entireLHecke (1 : HeckeCharacter K) s = (s - 1) * (1 : HeckeCharacter K).continuedLFunction s := by
  rw [entireLHecke, ite_eq_left rfl, Function.update_of_ne hs]

lemma exists_residue_continuedLFunction_one :
    ∃ r : ℂ, r ≠ 0 ∧
      Tendsto (fun s ↦ (s - 1) * (1 : HeckeCharacter K).continuedLFunction s) (𝓝[≠] (1 : ℂ))
        (𝓝 r) := by
  have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
      ((1 : HeckeCharacter K).toIdele x : ℂ) =
        ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := fun x ↦ by
    simp [HeckeCharacter.toIdele]
  obtain ⟨G, hG_diff, hG_eq, r, hr_ne, hG_lim⟩ :=
    HeckeCharacter.exists_LFunction_continuation_of_forall hτ
  simp only [ofReal_zero, zero_mul, sub_zero] at hG_diff hG_lim
  have hcont_diff : DifferentiableOn ℂ (1 : HeckeCharacter K).continuedLFunction ({1}ᶜ : Set ℂ) := by
    simpa using HeckeCharacter.differentiableOn_continuedLFunction_of_forall hτ
  have hU_open : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hU_conn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have h2U : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hgerm : G =ᶠ[𝓝 (2 : ℂ)] (1 : HeckeCharacter K).continuedLFunction := by
    have hhp : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hhp.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz
    rw [hG_eq z hz, (1 : HeckeCharacter K).continuedLFunction_eq hz]
  have heq : EqOn G (1 : HeckeCharacter K).continuedLFunction ({1}ᶜ : Set ℂ) :=
    (hG_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hcont_diff.analyticOnNhd hU_open) hU_conn h2U hgerm
  refine ⟨r, hr_ne, hG_lim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [heq hz]

lemma entireLHecke_one_at_one_ne_zero : entireLHecke (1 : HeckeCharacter K) 1 ≠ 0 := by
  obtain ⟨r, hr_ne, hr_lim⟩ := exists_residue_continuedLFunction_one (K := K)
  rw [entireLHecke, ite_eq_left rfl, Function.update_self, hr_lim.limUnder_eq]
  exact hr_ne

lemma differentiable_entireLHecke {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ) :
    Differentiable ℂ (entireLHecke χ) := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
        ((1 : HeckeCharacter K).toIdele x : ℂ) =
          ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := fun x ↦ by
      simp [HeckeCharacter.toIdele]
    have hcont_diff : DifferentiableOn ℂ (1 : HeckeCharacter K).continuedLFunction ({1}ᶜ : Set ℂ) := by
      simpa using HeckeCharacter.differentiableOn_continuedLFunction_of_forall hτ
    obtain ⟨r, -, hr_lim⟩ := exists_residue_continuedLFunction_one (K := K)
    rw [← differentiableOn_univ]
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (s := Set.univ) (c := (1 : ℂ)) Filter.univ_mem).mp ⟨?_, ?_⟩
    · refine DifferentiableOn.congr (fun z hz ↦ ?_) fun z hz ↦
        entireLHecke_one_of_ne hz.2
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (hcont_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hz.2))).differentiableWithinAt
    · rw [entireLHecke, ite_eq_left rfl, continuousAt_update_same, hr_lim.limUnder_eq]
      exact hr_lim
  · rw [entireLHecke_of_ne_one hχ1]
    exact χ.differentiable_continuedLFunction (hχ.not_exists_eq_ideleModule_cpow hχ1)

@[fun_prop]
lemma analyticAt_entireLHecke {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ) (s : ℂ) :
    AnalyticAt ℂ (entireLHecke χ) s :=
  (differentiable_entireLHecke hχ).analyticAt s

/-- Regularized Hecke L-function: `entireLHecke χ s`, divided by `s + 2` when `χ = 1`.
Dividing by `s + 2` avoids any pole on the closed strip `-1/2 ≤ Re s ≤ 3/2`, satisfies
`‖(s - 1) / (s + 2)‖ = 1` on `Re s = -1/2`, and `‖(s - 1) / (s + 2)‖ ≤ 1` for all `Re s ≥ -1/2`. -/
def regularLHecke (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  entireLHecke χ s / (if χ = 1 then s + 2 else 1)

lemma differentiableAt_regularLHecke {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ)
    {s : ℂ} (hs : -2 < s.re) : DifferentiableAt ℂ (regularLHecke χ) s := by
  unfold regularLHecke
  split_ifs
  · refine (differentiable_entireLHecke hχ s).div (by fun_prop) ?_
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  · simpa using differentiable_entireLHecke hχ s

lemma norm_sub_one_div_add_two_le {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re) :
    ‖s - 1‖ / ‖s + 2‖ ≤ 1 := by
  have hpos : 0 < ‖s + 2‖ := by
    have : (0 : ℝ) < (s + 2).re := by simp; linarith
    exact this.trans_le (Complex.re_le_norm _)
  rw [div_le_one hpos, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im,
    re_ofNat, im_ofNat]
  nlinarith

lemma norm_regularLHecke_le_norm_continued {χ : HeckeCharacter K} {s : ℂ}
    (hs : -(1 / 2 : ℝ) ≤ s.re) (hs1 : s ≠ 1) :
    ‖regularLHecke χ s‖ ≤ ‖χ.continuedLFunction s‖ := by
  unfold regularLHecke
  by_cases hχ : χ = 1
  · subst hχ
    rw [ite_eq_left rfl, entireLHecke_one_of_ne hs1, norm_div, norm_mul, mul_div_right_comm]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_sub_one_div_add_two_le hs)
  · rw [ite_eq_right hχ, entireLHecke_of_ne_one hχ, div_one]

/-- On `Re s = 3/2`, every Hecke L-function is bounded by the fixed constant `ζ_K(3/2)`. -/
def zetaThreeHalves (K : Type) [Field K] [NumberField K] : ℝ :=
  ∑' I : Ideal (𝓞 K), ((Ideal.absNorm I : ℝ) ^ (3 / 2 : ℝ))⁻¹

lemma zetaThreeHalves_nonneg : 0 ≤ zetaThreeHalves K :=
  tsum_nonneg fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma norm_LFunction_le_zetaThreeHalves (χ : HeckeCharacter K) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ zetaThreeHalves K := by
  have hs1 : 1 < s.re := by linarith
  rw [χ.LFunction_eq_tsum_coeffTerm hs1]
  have hsum : Summable (fun I : Ideal (𝓞 K) ↦ ((Ideal.absNorm I : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    UpperTheory.Reformulated.B.Qp7.summable_absNorm_rpow_inv (K := K) (σ := (3 / 2 : ℝ))
      (by norm_num)
  refine tsum_of_norm_bounded hsum.hasSum fun I ↦ ?_
  calc ‖χ.coeffTerm s I‖ ≤ ((Ideal.absNorm I : ℝ) ^ s.re)⁻¹ := χ.norm_coeffTerm_le I
    _ ≤ ((Ideal.absNorm I : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      by_cases hI : I = ⊥
      · subst hI
        simp [Real.zero_rpow (show s.re ≠ 0 by linarith)]
      · have hpos : (1 : ℝ) ≤ Ideal.absNorm I := by
          have hne : Ideal.absNorm I ≠ 0 := by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hpos) _)
          (Real.rpow_le_rpow_of_exponent_le hpos hs)

lemma one_le_discrNormConductor (χ : HeckeCharacter K) : 1 ≤ χ.discrNormConductor := by
  rw [HeckeCharacter.discrNormConductor]
  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hd : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hd
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ (Ideal.absNorm χ.conductor : ℝ) := by
    have hne : Ideal.absNorm χ.conductor ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff).not.mpr χ.conductor_ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  nlinarith

/-- On `Re z = -1/2`, the archimedean gamma ratio `‖Γ_v(1 - z) / Γ_v(z)‖` is bounded by
`‖z + 3‖ ^ v.mult`. -/
lemma norm_infiniteGamma_ratio_le_of_re_eq_neg_half {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) (w : InfinitePlace K) {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    χ.infiniteGamma w z ≠ 0 ∧
      ‖χ⁻¹.infiniteGamma w (1 - z) / χ.infiniteGamma w z‖ ≤ ‖z + 3‖ ^ w.mult := by
  have hz3_ge_re : (5 / 2 : ℝ) ≤ ‖z + 3‖ := by
    have : (z + 3).re = 5 / 2 := by simp [hz]; norm_num
    exact this ▸ Complex.re_le_norm (z + 3)
  have hz3_ge_im : |z.im| ≤ ‖z + 3‖ := by
    have : (z + 3).im = z.im := by simp
    exact this ▸ Complex.abs_im_le_norm (z + 3)
  unfold HeckeCharacter.infiniteGamma
  rw [hχ.infiniteTau_eq_zero w, hχ.inv.infiniteTau_eq_zero w]
  simp only [ofReal_zero, zero_mul, add_zero]
  by_cases hw : w.IsReal
  · rw [ite_eq_left hw, ite_eq_left hw, χ.infiniteWeight_inv_of_isReal hw,
      InfinitePlace.mult, ite_eq_left hw, pow_one]
    have ha := χ.infiniteWeight_of_isReal hw
    set a : ℤ := χ.infiniteWeight w
    have ha_cases : a = 0 ∨ a = 1 := by omega
    have hza_ne : z + (a : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rcases ha_cases with h | h
      · simp [hz, h] at this
      · simp [hz, h] at this; norm_num at this
    have hΓz_ne : Gammaℝ (z + (a : ℂ)) ≠ 0 := by
      rw [Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      rcases ha_cases with h | h
      · rw [h] at this; simp [hz] at this
        rcases n with _ | n
        · simp at this
        · push_cast at this; linarith
      · rw [h] at this; simp [hz] at this
        linarith [show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity]
    refine ⟨hΓz_ne, ?_⟩
    have h1z : 1 - z + (a : ℂ) = conj (z + (a : ℂ)) + 2 := by
      apply Complex.ext
      · simp [hz]; ring
      · simp
    have hhalf_ne : conj (z + (a : ℂ)) / 2 ≠ 0 :=
      div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hza_ne) two_ne_zero
    have hΓℝ_shift : Gammaℝ (1 - z + (a : ℂ)) =
        (Real.pi : ℂ)⁻¹ * (conj (z + (a : ℂ)) / 2) * Gammaℝ (conj (z + (a : ℂ))) := by
      rw [h1z, Gammaℝ_def, Gammaℝ_def]
      have hdiv : (conj (z + (a : ℂ)) + 2) / 2 = conj (z + (a : ℂ)) / 2 + 1 := by ring
      have hneg : -(conj (z + (a : ℂ)) + 2) / 2 = -(conj (z + (a : ℂ))) / 2 + (-1 : ℂ) := by ring
      rw [hdiv, Gamma_add_one _ hhalf_ne, hneg,
        cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), cpow_neg_one]
      ring
    rw [hΓℝ_shift, Gammaℝ_conj, mul_div_assoc]
    simp only [norm_mul, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hΓz_ne), mul_one, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two]
    have hnum : ‖z + (a : ℂ)‖ ≤ 2 * ‖z + 3‖ := by
      have hre : |(z + (a : ℂ)).re| ≤ 1 / 2 := by
        rcases ha_cases with h | h
        · simp [hz, h]
        · simp [hz, h]; norm_num
      have him : |(z + (a : ℂ)).im| = |z.im| := by simp
      have hle : ‖z + (a : ℂ)‖ ≤ |(z + (a : ℂ)).re| + |(z + (a : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      linarith
    have hpi : (Real.pi : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    calc (Real.pi : ℝ)⁻¹ * (‖z + (a : ℂ)‖ / 2) ≤ 1 * ((2 * ‖z + 3‖) / 2) := by gcongr
      _ = ‖z + 3‖ := by ring
  · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [ite_eq_right hw, ite_eq_right hw, hχ.infiniteWeight_eq_zero_of_isComplex hc,
      hχ.inv.infiniteWeight_eq_zero_of_isComplex hc, InfinitePlace.mult, ite_eq_right hw]
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero]
    have hΓz_ne : Gammaℂ z ≠ 0 := by
      rw [Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
      · rw [Ne, cpow_eq_zero_iff, not_and_or]
        exact Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      · refine Gamma_ne_zero fun n hn ↦ ?_
        have := congrArg Complex.re hn
        simp [hz] at this
        rcases n with _ | n
        · simp at this
        · push_cast at this; linarith
    refine ⟨hΓz_ne, ?_⟩
    have h1z : 1 - z = conj z + 2 := by
      apply Complex.ext
      · simp [hz]; ring
      · simp
    have hcz_ne : conj z ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [hz] at this
    have hcz1_ne : conj z + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp [hz] at this; norm_num at this
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hΓℂ_shift : Gammaℂ (1 - z) =
        ((2 * (Real.pi : ℂ)) ^ (2 : ℕ))⁻¹ * (conj z + 1) * conj z * Gammaℂ (conj z) := by
      have h2pow : (2 * (Real.pi : ℂ)) ^ (-((2 : ℕ) : ℂ)) = ((2 * (Real.pi : ℂ)) ^ (2 : ℕ))⁻¹ := by
        rw [cpow_neg, cpow_natCast]
      rw [h1z, Gammaℂ_def, Gammaℂ_def,
        show conj z + 2 = (conj z + 1) + 1 by ring,
        Gamma_add_one _ hcz1_ne, Gamma_add_one _ hcz_ne,
        show -(conj z + 1 + 1) = -conj z + (-((2 : ℕ) : ℂ)) by push_cast; ring,
        cpow_add _ _ h2pi_ne, h2pow]
      ring
    rw [hΓℂ_shift, Gammaℂ_conj, mul_div_assoc]
    simp only [norm_mul, norm_div, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hΓz_ne), mul_one]
    have h2pi_inv : ‖((2 * (Real.pi : ℂ)) ^ (2 : ℕ))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have hz_le : ‖z‖ ≤ ‖z + 3‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖z + 3‖ ^ 2 := by
        simp only [Complex.sq_norm, normSq_apply, add_re, add_im, re_ofNat, im_ofNat, hz]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hcz1_le : ‖conj z + 1‖ ≤ ‖z + 3‖ := by
      have hsq : ‖conj z + 1‖ ^ 2 ≤ ‖z + 3‖ ^ 2 := by
        simp only [Complex.sq_norm, normSq_apply, add_re, add_im, conj_re, conj_im, one_re, one_im,
          re_ofNat, im_ofNat, hz]
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc ‖((2 * (Real.pi : ℂ)) ^ (2 : ℕ))⁻¹‖ * ‖conj z + 1‖ * ‖z‖
        ≤ 1 * ‖z + 3‖ * ‖z + 3‖ := by gcongr
      _ = ‖z + 3‖ ^ 2 := by ring

/-- Auxiliary bound: `‖(Γ u)⁻¹‖ ≤ C * exp (π * |u.im|)` on `-1/2 ≤ u.re ≤ 5/2`, `|u.im| ≥ 1/2`. -/
private lemma exists_norm_gamma_inv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, -(1 / 2 : ℝ) ≤ u.re → u.re ≤ 5 / 2 → 1 / 2 ≤ |u.im| →
      ‖(Complex.Gamma u)⁻¹‖ ≤ C * Real.exp (Real.pi * |u.im|) := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 / 2 : ℝ) (7 / 2)) := fun t ht ↦
    (Real.differentiableAt_Gamma fun m ↦ by
      linarith [ht.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨4 * max M 0 / Real.pi, by positivity, fun u hu1 hu2 him ↦ ?_⟩
  have hu1_ne : u - 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this
    linarith [show |u.im| = 0 by simp [this]]
  have hu2_ne : u - 2 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this
    linarith [show |u.im| = 0 by simp [this]]
  have hshift : Complex.Gamma u = (u - 1) * (u - 2) * Complex.Gamma (u - 2) := by
    conv_lhs => rw [show u = (u - 1) + 1 by ring]
    rw [Complex.Gamma_add_one _ hu1_ne,
      show u - 1 = (u - 2) + 1 by ring, Complex.Gamma_add_one _ hu2_ne]
    ring
  have hrefl : Complex.Gamma (u - 2) * Complex.Gamma (3 - u) =
      (Real.pi : ℂ) / Complex.sin (Real.pi * (u - 2)) := by
    simpa [show 1 - (u - 2) = 3 - u by ring] using Complex.Gamma_mul_Gamma_one_sub (u - 2)
  have hsin_ne : Complex.sin (Real.pi * (u - 2)) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp only [mul_im, ofReal_re, ofReal_im, sub_im, im_ofNat, sub_zero, zero_mul, mul_zero,
      add_zero, intCast_im] at this
    have : u.im = 0 := (mul_eq_zero.mp this).resolve_left Real.pi_ne_zero
    simp [this] at him
    norm_num at him
  have hΓ2_ne : Complex.Gamma (u - 2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrefl
    exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hsin_ne hrefl.symm
  have hΓ_ne : Complex.Gamma u ≠ 0 := by
    rw [hshift]
    exact mul_ne_zero (mul_ne_zero hu1_ne hu2_ne) hΓ2_ne
  have hinv : (Complex.Gamma u)⁻¹ =
      (u - 1)⁻¹ * (u - 2)⁻¹ * Complex.Gamma (3 - u) * Complex.sin (Real.pi * (u - 2)) / Real.pi := by
    have h1 : Complex.Gamma (u - 2) * Complex.Gamma (3 - u) * Complex.sin (Real.pi * (u - 2)) =
        (Real.pi : ℂ) := by
      have := congrArg (· * Complex.sin (Real.pi * (u - 2))) hrefl
      rwa [div_mul_cancel₀ _ hsin_ne] at this
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    calc (Complex.Gamma u)⁻¹
        = ((u - 1) * (u - 2) * Complex.Gamma (u - 2))⁻¹ := by rw [hshift]
      _ = (u - 1)⁻¹ * (u - 2)⁻¹ * (Complex.Gamma (u - 2))⁻¹ := by rw [mul_inv, mul_inv]
      _ = (u - 1)⁻¹ * (u - 2)⁻¹ *
            (Complex.Gamma (3 - u) * Complex.sin (Real.pi * (u - 2)) / Real.pi) := by
          congr 1
          rw [eq_div_iff hpi, inv_mul_eq_iff_eq_mul₀ hΓ2_ne, ← mul_assoc, h1]
      _ = _ := by ring
  have h3u_re : (3 - u).re ∈ Set.Icc (1 / 2 : ℝ) (7 / 2) := by
    simp only [Set.mem_Icc, sub_re, re_ofNat]
    constructor <;> linarith
  have h3u_pos : 0 < (3 - u).re := by linarith [h3u_re.1]
  have hΓ3_le : ‖Complex.Gamma (3 - u)‖ ≤ max M 0 := by
    have hle : ‖Complex.Gamma (3 - u)‖ ≤ Real.Gamma (3 - u).re := by
      rw [Complex.Gamma_eq_integral h3u_pos, Real.Gamma_eq_integral h3u_pos,
        Complex.GammaIntegral]
      calc ‖∫ x in Ioi (0 : ℝ), Real.exp (-x) • (x : ℂ) ^ ((3 - u) - 1)‖
          ≤ ∫ x in Ioi (0 : ℝ), ‖Real.exp (-x) • (x : ℂ) ^ ((3 - u) - 1)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ ((3 - u).re - 1) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
              Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
    have hM' := hM (3 - u).re h3u_re
    rw [Real.norm_eq_abs] at hM'
    exact hle.trans ((le_abs_self _).trans (hM'.trans (le_max_left _ _)))
  have hsin_le : ‖Complex.sin (Real.pi * (u - 2))‖ ≤ Real.exp (Real.pi * |u.im|) := by
    rw [Complex.sin]
    have him_eq : (Real.pi * (u - 2)).im = Real.pi * u.im := by simp
    calc ‖((Complex.exp (-(Real.pi * (u - 2)) * I) - Complex.exp (Real.pi * (u - 2) * I)) * I) / 2‖
        = ‖Complex.exp (-(Real.pi * (u - 2)) * I) - Complex.exp (Real.pi * (u - 2) * I)‖ / 2 := by
          rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
      _ ≤ (‖Complex.exp (-(Real.pi * (u - 2)) * I)‖ + ‖Complex.exp (Real.pi * (u - 2) * I)‖) / 2 := by
          gcongr; exact norm_sub_le _ _
      _ = (Real.exp (Real.pi * u.im) + Real.exp (-(Real.pi * u.im))) / 2 := by
          simp only [Complex.norm_exp, mul_I_re, neg_im, him_eq, neg_neg]
      _ ≤ (Real.exp (Real.pi * |u.im|) + Real.exp (Real.pi * |u.im|)) / 2 := by
          have h1 : Real.pi * u.im ≤ Real.pi * |u.im| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le
          have h2 : -(Real.pi * u.im) ≤ Real.pi * |u.im| := by
            rw [← mul_neg]
            exact mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le
          gcongr
      _ = Real.exp (Real.pi * |u.im|) := by ring
  have h1_inv : ‖(u - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hge : (1 / 2 : ℝ) ≤ ‖u - 1‖ :=
      him.trans (by simpa using Complex.abs_im_le_norm (u - 1))
    exact (inv_le_comm₀ (by linarith) two_pos).mpr (by norm_num; exact hge)
  have h2_inv : ‖(u - 2)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hge : (1 / 2 : ℝ) ≤ ‖u - 2‖ :=
      him.trans (by simpa using Complex.abs_im_le_norm (u - 2))
    exact (inv_le_comm₀ (by linarith) two_pos).mpr (by norm_num; exact hge)
  rw [hinv, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc ‖(u - 1)⁻¹‖ * ‖(u - 2)⁻¹‖ * ‖Complex.Gamma (3 - u)‖ * ‖Complex.sin (Real.pi * (u - 2))‖ / Real.pi
      ≤ 2 * 2 * max M 0 * Real.exp (Real.pi * |u.im|) / Real.pi := by gcongr
    _ = 4 * max M 0 / Real.pi * Real.exp (Real.pi * |u.im|) := by ring

/-- Qualitative vertical-strip growth of `regularLHecke χ` inside `-1/2 < Re z < 3/2` for
`PhragmenLindelof.vertical_strip`. -/
private lemma isBigO_regularLHecke_strip {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ) :
    ∃ c < Real.pi / ((3 / 2 : ℝ) - -(1 / 2 : ℝ)), ∃ B : ℝ,
      (fun z ↦ regularLHecke χ z / (z + 3) ^ Module.finrank ℚ K) =O[
        comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
  let w₀ : InfinitePlace K := Classical.arbitrary _
  let P : WeakFEPair ℂ := thetaPair w₀ χ.testFunction_mem χ
  have hconv_lo := (P.isStrongFEPair_toStrongFEPair.hasMellin (-(1 / 2 : ℂ))).1.norm
  have hconv_hi := (P.isStrongFEPair_toStrongFEPair.hasMellin (3 / 2 : ℂ)).1.norm
  let M_mellin : ℝ := ∫ x in Ioi (0 : ℝ),
    (‖(x : ℂ) ^ ((-(1 / 2 : ℂ)) - 1) • P.f_modif x‖ +
     ‖(x : ℂ) ^ ((3 / 2 : ℂ) - 1) • P.f_modif x‖)
  have hΛ₀_le : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 2 → ‖P.Λ₀ z‖ ≤ M_mellin := by
    intro z hz1 hz2
    rw [WeakFEPair.Λ₀, mellin]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on (P.isStrongFEPair_toStrongFEPair.hasMellin z).1.norm
      (hconv_lo.add hconv_hi) measurableSet_Ioi fun x hx ↦ ?_
    simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, neg_re,
      div_ofNat_re, re_ofNat]
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_total x 1 with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))
  obtain ⟨CΓ, hCΓ_nonneg, hCΓ⟩ := exists_norm_gamma_inv_le
  have hgamma_inv : ∃ AΓ : ℝ, 0 ≤ AΓ ∧ ∀ z : ℂ,
      -(1 / 2 : ℝ) < z.re → z.re < 3 / 2 → 1 ≤ |z.im| →
        ‖(χ.gammaFactor z)⁻¹‖ ≤ AΓ * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|) := by
    let fac (w : InfinitePlace K) : ℝ :=
      if w.IsReal then Real.pi ^ (5 / 4 : ℝ) * CΓ
      else (2 * Real.pi) ^ (3 / 2 : ℝ) * CΓ
    refine ⟨∏ w : InfinitePlace K, fac w, Finset.prod_nonneg fun w _ ↦ by
      dsimp only [fac]; split_ifs <;> positivity, fun z hz1 hz2 him ↦ ?_⟩
    rw [HeckeCharacter.gammaFactor, ← Finset.prod_inv_distrib, norm_prod]
    have hprod_exp : Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|) =
        ∏ w : InfinitePlace K, Real.exp ((w.mult : ℝ) * Real.pi * |z.im|) := by
      rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        ← NumberField.InfinitePlace.sum_mult_eq (K := K), Nat.cast_sum]
    rw [hprod_exp, ← Finset.prod_mul_distrib]
    gcongr with w _
    unfold HeckeCharacter.infiniteGamma
    rw [hχ.infiniteTau_eq_zero w]
    simp only [ofReal_zero, zero_mul, add_zero]
    by_cases hw : w.IsReal
    · rw [ite_eq_left hw, InfinitePlace.mult, ite_eq_left hw, Gammaℝ_def, mul_inv, norm_mul,
        ← cpow_neg, show -(-(z + (χ.infiniteWeight w : ℂ)) / 2) = (z + (χ.infiniteWeight w : ℂ)) / 2 by
          ring,
        Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      dsimp only [fac]
      rw [ite_eq_left hw]
      have ha := χ.infiniteWeight_of_isReal hw
      have hu_re1 : -(1 / 2 : ℝ) ≤ ((z + (χ.infiniteWeight w : ℂ)) / 2).re := by
        simp; have : (0 : ℝ) ≤ χ.infiniteWeight w := by exact_mod_cast ha.1
        linarith
      have hu_re2 : ((z + (χ.infiniteWeight w : ℂ)) / 2).re ≤ 5 / 2 := by
        simp; have : (χ.infiniteWeight w : ℝ) ≤ 1 := by
          exact_mod_cast (show χ.infiniteWeight w ≤ 1 by omega)
        linarith
      have hu_im : 1 / 2 ≤ |((z + (χ.infiniteWeight w : ℂ)) / 2).im| := by
        simp [abs_div]; linarith
      have hpi_le : Real.pi ^ ((z + (χ.infiniteWeight w : ℂ)) / 2).re ≤ Real.pi ^ (5 / 4 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) ?_
        simp; have : (χ.infiniteWeight w : ℝ) ≤ 1 := by
          exact_mod_cast (show χ.infiniteWeight w ≤ 1 by omega)
        linarith
      have hΓ_le := hCΓ _ hu_re1 hu_re2 hu_im
      have him_le : Real.exp (Real.pi * |((z + (χ.infiniteWeight w : ℂ)) / 2).im|) ≤
          Real.exp (((1 : ℕ) : ℝ) * Real.pi * |z.im|) := by
        apply Real.exp_le_exp.mpr
        simp only [add_im, intCast_im, add_zero, div_ofNat_im, abs_div, abs_two, Nat.cast_one,
          one_mul]
        nlinarith [Real.pi_pos, abs_nonneg z.im]
      calc Real.pi ^ ((z + (χ.infiniteWeight w : ℂ)) / 2).re *
              ‖(Complex.Gamma ((z + (χ.infiniteWeight w : ℂ)) / 2))⁻¹‖
          ≤ Real.pi ^ (5 / 4 : ℝ) *
              (CΓ * Real.exp (Real.pi * |((z + (χ.infiniteWeight w : ℂ)) / 2).im|)) := by gcongr
        _ ≤ Real.pi ^ (5 / 4 : ℝ) * (CΓ * Real.exp (((1 : ℕ) : ℝ) * Real.pi * |z.im|)) := by gcongr
        _ = Real.pi ^ (5 / 4 : ℝ) * CΓ * Real.exp (((1 : ℕ) : ℝ) * Real.pi * |z.im|) := by ring
    · have hc := InfinitePlace.not_isReal_iff_isComplex.mp hw
      rw [ite_eq_right hw, hχ.infiniteWeight_eq_zero_of_isComplex hc, InfinitePlace.mult,
        ite_eq_right hw]
      simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero]
      rw [Gammaℂ_def, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv, Complex.norm_two,
        ← cpow_neg, neg_neg, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      dsimp only [fac]
      rw [ite_eq_right hw]
      have h2pi_le : (2 * Real.pi) ^ z.re ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hz2.le
      have hΓ_le := hCΓ z hz1.le (by linarith) (by linarith)
      have him_le : Real.exp (Real.pi * |z.im|) ≤
          Real.exp (((2 : ℕ) : ℝ) * Real.pi * |z.im|) := by
        apply Real.exp_le_exp.mpr
        simp only [Nat.cast_ofNat]
        nlinarith [Real.pi_pos, abs_nonneg z.im]
      calc (2 : ℝ)⁻¹ * (2 * Real.pi) ^ z.re * ‖(Complex.Gamma z)⁻¹‖
          ≤ 1 * (2 * Real.pi) ^ (3 / 2 : ℝ) * (CΓ * Real.exp (Real.pi * |z.im|)) := by
            gcongr; norm_num
        _ ≤ 1 * (2 * Real.pi) ^ (3 / 2 : ℝ) *
              (CΓ * Real.exp (((2 : ℕ) : ℝ) * Real.pi * |z.im|)) := by gcongr
        _ = (2 * Real.pi) ^ (3 / 2 : ℝ) * CΓ * Real.exp (((2 : ℕ) : ℝ) * Real.pi * |z.im|) := by
            ring
  obtain ⟨AΓ, hAΓ_nonneg, hAΓ⟩ := hgamma_inv
  refine ⟨1, by linarith [Real.pi_gt_three], (Module.finrank ℚ K : ℝ) * Real.pi, ?_⟩
  let A_const : ℝ :=
    χ.discrNormConductor ^ (1 : ℝ) * (Real.pi ^ nrComplexPlaces K)⁻¹ *
      (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖) * AΓ
  have hA_nonneg : 0 ≤ A_const := by
    have := χ.discrNormConductor_pos.le
    dsimp only [A_const]; positivity
  refine Asymptotics.IsBigO.of_bound A_const ?_
  rw [Filter.eventually_inf_principal]
  have hev : ∀ᶠ z : ℂ in comap (_root_.abs ∘ Complex.im) atTop, 1 ≤ |z.im| :=
    Filter.eventually_comap.mpr
      ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun b hb a hab ↦ by
        change |a.im| = b at hab; linarith)
  filter_upwards [hev] with z him' hz_strip
  obtain ⟨hz1, hz2⟩ : -(1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2 := hz_strip
  have hz_ne0 : z ≠ 0 := fun h0 ↦ by simp [h0] at him'; norm_num at him'
  have hz_ne1 : z ≠ 1 := fun h0 ↦ by simp [h0] at him'; norm_num at him'
  have hz_norm : 1 ≤ ‖z‖ := him'.trans (Complex.abs_im_le_norm z)
  have h1z_norm : 1 ≤ ‖1 - z‖ := by
    have : |(1 - z).im| = |z.im| := by simp
    exact him'.trans (this ▸ Complex.abs_im_le_norm (1 - z))
  have hz3_norm : 1 ≤ ‖z + 3‖ := by
    have : (5 / 2 : ℝ) ≤ (z + 3).re := by simp; linarith
    exact (by linarith : (1 : ℝ) ≤ 5 / 2).trans (this.trans (Complex.re_le_norm _))
  have hcont_eq : χ.continuedLFunction z = χ.normalizedLFunction z := by
    by_cases hχ1 : χ = 1
    · subst hχ1
      have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
          ((1 : HeckeCharacter K).toIdele x : ℂ) =
            ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := fun x ↦ by
        simp [HeckeCharacter.toIdele]
      exact HeckeCharacter.continuedLFunction_of_ne hτ (by simpa using hz_ne0)
    · rw [χ.continuedLFunction_of_not (hχ.not_exists_eq_ideleModule_cpow hχ1)]
  have hΛ_le : ‖P.Λ z‖ ≤ max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖ := by
    rw [WeakFEPair.Λ]
    have h1 : ‖(1 / z) • P.f₀‖ ≤ ‖P.f₀‖ := by
      rw [norm_smul, norm_div, norm_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ hz_norm (by positivity))
    have h2 : ‖(P.ε / ((P.k : ℂ) - z)) • P.g₀‖ ≤ ‖P.g₀‖ := by
      have hk : (P.k : ℂ) = 1 := by simp [P, thetaPair]
      have hε : P.ε = 1 := rfl
      rw [hk, hε, norm_smul, norm_div, norm_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ h1z_norm (by positivity))
    calc ‖P.Λ₀ z - (1 / z) • P.f₀ - (P.ε / ((P.k : ℂ) - z)) • P.g₀‖
        ≤ ‖P.Λ₀ z - (1 / z) • P.f₀‖ + ‖(P.ε / ((P.k : ℂ) - z)) • P.g₀‖ := norm_sub_le _ _
      _ ≤ ‖P.Λ₀ z‖ + ‖(1 / z) • P.f₀‖ + ‖(P.ε / ((P.k : ℂ) - z)) • P.g₀‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖ := by
          gcongr; exact (hΛ₀_le z hz1.le hz2.le).trans (le_max_left _ _)
  have htate_eq : tateZeta χ.testFunction χ z = P.Λ z := by
    rw [tateZeta, tateZetaAt_eq w₀ χ.testFunction_mem, hχ.archExponent_eq_zero w₀]
    simp [P]
  have hcomp_le : ‖χ.completedLFunction z‖ ≤
      (Real.pi ^ nrComplexPlaces K)⁻¹ * χ.discrNormConductor ^ (z.re / 2) *
        (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖) := by
    rw [HeckeCharacter.completedLFunction, htate_eq, norm_mul, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos χ.discrNormConductor_pos, div_ofNat_re]
    exact mul_le_mul_of_nonneg_left hΛ_le
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le _))
        (Real.rpow_nonneg χ.discrNormConductor_pos.le _))
  have hcpow_cancel : χ.discrNormConductor ^ (-(z.re / 2)) * χ.discrNormConductor ^ (z.re / 2) = 1 := by
    rw [← Real.rpow_add χ.discrNormConductor_pos, neg_add_cancel, Real.rpow_zero]
  have hnorm_cont : ‖χ.continuedLFunction z‖ ≤
      A_const * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|) := by
    rw [hcont_eq, HeckeCharacter.normalizedLFunction, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos χ.discrNormConductor_pos, neg_re, div_ofNat_re]
    have hdiscr1 : (1 : ℝ) ≤ χ.discrNormConductor ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact one_le_discrNormConductor χ
    have hD_neg_nn : 0 ≤ χ.discrNormConductor ^ (-(z.re / 2)) :=
      Real.rpow_nonneg χ.discrNormConductor_pos.le _
    have hAΓ_exp_nn : 0 ≤ AΓ * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|) :=
      mul_nonneg hAΓ_nonneg (Real.exp_pos _).le
    have hstep1 : χ.discrNormConductor ^ (-(z.re / 2)) * ‖(χ.gammaFactor z)⁻¹‖ *
          ‖χ.completedLFunction z‖ ≤
        χ.discrNormConductor ^ (-(z.re / 2)) *
          (AΓ * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|)) *
          ((Real.pi ^ nrComplexPlaces K)⁻¹ * χ.discrNormConductor ^ (z.re / 2) *
            (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hAΓ z hz1 hz2 him') hD_neg_nn)
        hcomp_le (norm_nonneg _) (mul_nonneg hD_neg_nn hAΓ_exp_nn)
    have hnn_mid : 0 ≤ (Real.pi ^ nrComplexPlaces K)⁻¹ * (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖) * AΓ *
        Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|) := by
      have : 0 ≤ max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖ := by positivity
      positivity
    calc χ.discrNormConductor ^ (-(z.re / 2)) * ‖(χ.gammaFactor z)⁻¹‖ * ‖χ.completedLFunction z‖
        ≤ χ.discrNormConductor ^ (-(z.re / 2)) *
            (AΓ * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|)) *
            ((Real.pi ^ nrComplexPlaces K)⁻¹ * χ.discrNormConductor ^ (z.re / 2) *
              (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖)) := hstep1
      _ = (χ.discrNormConductor ^ (-(z.re / 2)) * χ.discrNormConductor ^ (z.re / 2)) *
            ((Real.pi ^ nrComplexPlaces K)⁻¹ * (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖) * AΓ *
            Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|)) := by ring
      _ = 1 * ((Real.pi ^ nrComplexPlaces K)⁻¹ * (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖) * AΓ *
            Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|)) := by rw [hcpow_cancel]
      _ ≤ χ.discrNormConductor ^ (1 : ℝ) *
            ((Real.pi ^ nrComplexPlaces K)⁻¹ * (max M_mellin 0 + ‖P.f₀‖ + ‖P.g₀‖) * AΓ *
            Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|)) :=
          mul_le_mul_of_nonneg_right hdiscr1 hnn_mid
      _ = A_const * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|) := by
          dsimp only [A_const]; ring
  rw [norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖regularLHecke χ z‖ / ‖z + 3‖ ^ Module.finrank ℚ K
      ≤ ‖regularLHecke χ z‖ := div_le_self (norm_nonneg _) (one_le_pow₀ hz3_norm)
    _ ≤ ‖χ.continuedLFunction z‖ := norm_regularLHecke_le_norm_continued hz1.le hz_ne1
    _ ≤ A_const * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * |z.im|) := hnorm_cont
    _ ≤ A_const * Real.exp ((Module.finrank ℚ K : ℝ) * Real.pi * Real.exp (1 * |z.im|)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA_nonneg
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |z.im|]) (by positivity)

/-- **Uniform polynomial vertical-strip bound:** for every finite-order Hecke character `χ` on `K`
and every `z` with `Re z ≥ -1/2`,
`‖regularLHecke χ z‖ ≤ zetaThreeHalves K * χ.discrNormConductor * (‖z‖ + 3) ^ [K : ℚ]`. -/
theorem norm_regularLHecke_le_poly {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ)
    {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    ‖regularLHecke χ z‖ ≤
      zetaThreeHalves K * χ.discrNormConductor * (‖z‖ + 3) ^ Module.finrank ℚ K := by
  have hz3_le : ‖z + 3‖ ≤ ‖z‖ + 3 := by
    simpa [Complex.norm_ofNat] using norm_add_le z (3 : ℂ)
  rcases le_total z.re (3 / 2 : ℝ) with hz_strip | hz_right
  · let d := Module.finrank ℚ K
    let h : ℂ → ℂ := fun s ↦ regularLHecke χ s / (s + 3) ^ d
    have hdiff : DiffContOnCl ℂ h (Complex.re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2)) := by
      refine DifferentiableOn.diffContOnCl fun s hs ↦ ?_
      rw [Complex.closure_preimage_re, closure_Ioo (by norm_num : (-(1 / 2 : ℝ)) ≠ 3 / 2)] at hs
      have hs2 : -2 < s.re := by linarith [hs.1]
      have hs3 : s + 3 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [hs.1]
      exact ((differentiableAt_regularLHecke hχ hs2).div
        ((differentiableAt_id.add (differentiableAt_const 3)).pow d)
        (pow_ne_zero d hs3)).differentiableWithinAt
    have hright : ∀ s : ℂ, s.re = 3 / 2 → ‖h s‖ ≤ zetaThreeHalves K * χ.discrNormConductor := by
      intro s hs
      have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs; norm_num at hs
      have hs3 : (1 : ℝ) ≤ ‖s + 3‖ := by
        have : (9 / 2 : ℝ) ≤ (s + 3).re := by simp [hs]; norm_num
        exact (by norm_num : (1 : ℝ) ≤ 9 / 2).trans (this.trans (Complex.re_le_norm _))
      calc ‖h s‖ = ‖regularLHecke χ s‖ / ‖s + 3‖ ^ d := by simp [h]
        _ ≤ ‖regularLHecke χ s‖ := div_le_self (norm_nonneg _) (one_le_pow₀ hs3)
        _ ≤ ‖χ.continuedLFunction s‖ := norm_regularLHecke_le_norm_continued (by linarith) hs1
        _ = ‖χ.LFunction s‖ := by rw [χ.continuedLFunction_eq (by linarith)]
        _ ≤ zetaThreeHalves K := norm_LFunction_le_zetaThreeHalves χ hs.ge
        _ ≤ zetaThreeHalves K * χ.discrNormConductor :=
            le_mul_of_one_le_right zetaThreeHalves_nonneg (one_le_discrNormConductor χ)
    have hleft : ∀ s : ℂ, s.re = -(1 / 2 : ℝ) →
        ‖h s‖ ≤ zetaThreeHalves K * χ.discrNormConductor := by
      intro s hs
      have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs; norm_num at hs
      have h1s_re : (1 - s).re = 3 / 2 := by simp [hs]; norm_num
      have hΓs : χ.gammaFactor s ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun w _ ↦
          (norm_infiniteGamma_ratio_le_of_re_eq_neg_half hχ w hs).1
      have hΓ1s : χ⁻¹.gammaFactor (1 - s) ≠ 0 :=
        χ⁻¹.gammaFactor_ne_zero (by linarith)
      have hfe := χ.continuedLFunction_functional_equation hΓs hΓ1s
      have hA_ne : (χ.discrNormConductor : ℂ) ^ (s / 2) ≠ 0 :=
        χ.discrNormConductor_cpow_ne_zero _
      have hcont_eq : χ.continuedLFunction s =
          χ.rootNumber *
            ((χ.discrNormConductor : ℂ) ^ ((1 - s) / 2) / (χ.discrNormConductor : ℂ) ^ (s / 2)) *
            (χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s) *
            χ⁻¹.continuedLFunction (1 - s) := by
        field_simp [hA_ne, hΓs]
        linear_combination hfe
      have hA_ratio : ‖(χ.discrNormConductor : ℂ) ^ ((1 - s) / 2) /
          (χ.discrNormConductor : ℂ) ^ (s / 2)‖ = χ.discrNormConductor := by
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos χ.discrNormConductor_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos χ.discrNormConductor_pos,
          ← Real.rpow_sub χ.discrNormConductor_pos]
        have hexp : ((1 - s) / 2).re - (s / 2).re = 1 := by simp [hs]; norm_num
        rw [hexp, Real.rpow_one]
      have hΓ_ratio : ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ ≤ ‖s + 3‖ ^ d := by
        rw [HeckeCharacter.gammaFactor, HeckeCharacter.gammaFactor, ← Finset.prod_div_distrib,
          norm_prod]
        have hstep : ∏ w : InfinitePlace K, ‖χ⁻¹.infiniteGamma w (1 - s) / χ.infiniteGamma w s‖ ≤
            ∏ w : InfinitePlace K, ‖s + 3‖ ^ w.mult := by
          gcongr with w _
          exact (norm_infiniteGamma_ratio_le_of_re_eq_neg_half hχ w hs).2
        calc ∏ w : InfinitePlace K, ‖χ⁻¹.infiniteGamma w (1 - s) / χ.infiniteGamma w s‖
            ≤ ∏ w : InfinitePlace K, ‖s + 3‖ ^ w.mult := hstep
          _ = ‖s + 3‖ ^ (∑ w : InfinitePlace K, w.mult) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = ‖s + 3‖ ^ d := by rw [NumberField.InfinitePlace.sum_mult_eq]
      have hL1s : ‖χ⁻¹.continuedLFunction (1 - s)‖ ≤ zetaThreeHalves K := by
        rw [χ⁻¹.continuedLFunction_eq (by linarith)]
        exact norm_LFunction_le_zetaThreeHalves χ⁻¹ h1s_re.ge
      have hs3_pos : 0 < ‖s + 3‖ ^ d := by
        have : (0 : ℝ) < (s + 3).re := by simp [hs]; norm_num
        exact pow_pos (this.trans_le (Complex.re_le_norm _)) d
      rw [show ‖h s‖ = ‖regularLHecke χ s‖ / ‖s + 3‖ ^ d by simp [h], div_le_iff₀ hs3_pos]
      calc ‖regularLHecke χ s‖ ≤ ‖χ.continuedLFunction s‖ :=
            norm_regularLHecke_le_norm_continued hs.ge hs1
        _ = ‖χ.rootNumber‖ *
              ‖(χ.discrNormConductor : ℂ) ^ ((1 - s) / 2) / (χ.discrNormConductor : ℂ) ^ (s / 2)‖ *
              ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ *
              ‖χ⁻¹.continuedLFunction (1 - s)‖ := by
            rw [hcont_eq, norm_mul, norm_mul, norm_mul]
        _ ≤ 1 * χ.discrNormConductor * ‖s + 3‖ ^ d * zetaThreeHalves K := by
            rw [norm_rootNumber_eq_one hχ, hA_ratio]
            have hD0 : 0 ≤ χ.discrNormConductor := χ.discrNormConductor_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ_ratio (by linarith)) hL1s
              (norm_nonneg _) (mul_nonneg (by linarith) hs3_pos.le)
        _ = zetaThreeHalves K * χ.discrNormConductor * ‖s + 3‖ ^ d := by ring
    have hPL := PhragmenLindelof.vertical_strip hdiff (isBigO_regularLHecke_strip hχ)
      hleft hright hz hz_strip
    have hz3_pos : 0 < ‖z + 3‖ ^ d := by
      have : (0 : ℝ) < (z + 3).re := by simp; linarith
      exact pow_pos (this.trans_le (Complex.re_le_norm _)) d
    have h1 : ‖regularLHecke χ z‖ ≤ zetaThreeHalves K * χ.discrNormConductor * ‖z + 3‖ ^ d := by
      rwa [show ‖h z‖ = ‖regularLHecke χ z‖ / ‖z + 3‖ ^ d by simp [h], div_le_iff₀ hz3_pos] at hPL
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz3_le d)
      (mul_nonneg zetaThreeHalves_nonneg χ.discrNormConductor_pos.le))
  · have hz1 : z ≠ 1 := fun h0 ↦ by simp [h0] at hz_right; norm_num at hz_right
    have hz3_ge : (1 : ℝ) ≤ ‖z‖ + 3 := by linarith [norm_nonneg z]
    calc ‖regularLHecke χ z‖ ≤ ‖χ.continuedLFunction z‖ :=
          norm_regularLHecke_le_norm_continued hz hz1
      _ = ‖χ.LFunction z‖ := by rw [χ.continuedLFunction_eq (by linarith)]
      _ ≤ zetaThreeHalves K := norm_LFunction_le_zetaThreeHalves χ hz_right
      _ ≤ zetaThreeHalves K * χ.discrNormConductor * (‖z‖ + 3) ^ Module.finrank ℚ K := by
          have h1 := one_le_discrNormConductor χ
          have h2 : (1 : ℝ) ≤ (‖z‖ + 3) ^ Module.finrank ℚ K := one_le_pow₀ hz3_ge
          have h0 := zetaThreeHalves_nonneg (K := K)
          nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]

/-! ### Section 3: Linear bound near `Re s = 1`, Hadamard three lines, and Cauchy estimate -/

lemma regularLHecke_eq {χ : HeckeCharacter K} {s : ℂ} (hs : 1 < s.re) :
    regularLHecke χ s =
      χ.LFunction s * (if χ = 1 then (s - 1) / (s + 2) else 1) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  unfold regularLHecke
  by_cases hχ : χ = 1
  · subst hχ
    rw [ite_eq_left rfl, ite_eq_left rfl, entireLHecke_one_of_ne hs1,
      (1 : HeckeCharacter K).continuedLFunction_eq hs]
    ring
  · rw [ite_eq_right hχ, ite_eq_right hχ, entireLHecke_of_ne_one hχ,
      χ.continuedLFunction_eq hs, div_one, mul_one]

/-- On `Re s ≥ 1 + 1 / A` (`A > 0`), `‖χ.LFunction s‖ ≤ C_K * (1 + A)` for a constant `C_K`
depending only on `K` (from the simple pole of `ζ_K` at `s = 1`). -/
lemma exists_norm_LFunction_le_const_mul (K : Type) [Field K] [NumberField K] :
    ∃ C_K : ℝ, 1 ≤ C_K ∧ ∀ (χ : HeckeCharacter K) {s : ℂ} {A : ℝ},
      0 < A → 1 + 1 / A ≤ s.re → ‖χ.LFunction s‖ ≤ C_K * (1 + A) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ entireLHecke (1 : HeckeCharacter K) t) (Set.Icc 1 2) :=
    ((differentiable_entireLHecke isFiniteOrderHecke_one).continuous.comp
      Complex.continuous_ofReal).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C_K : ℝ := max 1 (max M (zetaThreeHalves K))
  refine ⟨C_K, le_max_left _ _, fun χ s A hA hs ↦ ?_⟩
  have hs1 : 1 < s.re := by linarith [one_div_pos.mpr hA]
  have hle_zeta : ‖χ.LFunction s‖ ≤ ‖(1 : HeckeCharacter K).LFunction s.re‖ := by
    rw [χ.LFunction_eq_tsum_coeffTerm hs1, (1 : HeckeCharacter K).LFunction_eq_tsum_coeffTerm
      (by simpa using hs1)]
    have hsum_pos : HasSum (fun I : Ideal (𝓞 K) ↦ ((Ideal.absNorm I : ℝ) ^ s.re)⁻¹)
        ((∑' I : Ideal (𝓞 K), (1 : HeckeCharacter K).coeffTerm s.re I).re) := by
      have hs' := ((1 : HeckeCharacter K).summable_norm_coeffTerm (s := (s.re : ℂ))
        (by simpa using hs1)).of_norm.hasSum
      have hre := Complex.hasSum_re hs'
      refine hre.congr_fun fun I ↦ ?_
      by_cases hI : I = ⊥
      · subst hI
        simp [Real.zero_rpow (show s.re ≠ 0 by linarith)]
      · rw [HeckeCharacter.coeffTerm_apply, HeckeCharacter.coeff_one hI, one_div,
          show ((Ideal.absNorm I : ℂ) ^ (s.re : ℂ)) = (((Ideal.absNorm I : ℝ) ^ s.re : ℝ) : ℂ) by
            rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _)],
          ← Complex.ofReal_inv, Complex.ofReal_re]
    calc ‖∑' I, χ.coeffTerm s I‖
        ≤ (∑' I : Ideal (𝓞 K), (1 : HeckeCharacter K).coeffTerm s.re I).re :=
          tsum_of_norm_bounded hsum_pos χ.norm_coeffTerm_le
      _ ≤ ‖∑' I : Ideal (𝓞 K), (1 : HeckeCharacter K).coeffTerm s.re I‖ :=
          Complex.re_le_norm _
  rcases le_total s.re 2 with hs2 | hs2
  · have hne : (s.re : ℂ) ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith
    have hent : entireLHecke (1 : HeckeCharacter K) s.re =
        ((s.re : ℂ) - 1) * (1 : HeckeCharacter K).LFunction s.re := by
      rw [entireLHecke_one_of_ne hne,
        (1 : HeckeCharacter K).continuedLFunction_eq (by simpa using hs1)]
    have hsub_pos : 0 < s.re - 1 := sub_pos.mpr hs1
    have hnorm_sub : ‖(s.re : ℂ) - 1‖ = s.re - 1 := by
      rw [show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsub_pos]
    have hM' : ‖entireLHecke (1 : HeckeCharacter K) s.re‖ ≤ M := hM s.re ⟨hs1.le, hs2⟩
    have hL_le : ‖(1 : HeckeCharacter K).LFunction s.re‖ ≤ M / (s.re - 1) := by
      rw [le_div_iff₀ hsub_pos, mul_comm, ← hnorm_sub, ← norm_mul, ← hent]
      exact hM'
    have hinv_le : 1 / (s.re - 1) ≤ A := (one_div_le hsub_pos hA).mpr (by linarith)
    calc ‖χ.LFunction s‖ ≤ ‖(1 : HeckeCharacter K).LFunction s.re‖ := hle_zeta
      _ ≤ M / (s.re - 1) := hL_le
      _ = M * (1 / (s.re - 1)) := by rw [mul_one_div]
      _ ≤ C_K * A := by
          have hMC : M ≤ C_K := (le_max_left _ _).trans (le_max_right _ _)
          have hC0 : 0 ≤ C_K := zero_le_one.trans (le_max_left _ _)
          exact mul_le_mul hMC hinv_le (by positivity) hC0
      _ ≤ C_K * (1 + A) := by
          have hC0 : 0 ≤ C_K := zero_le_one.trans (le_max_left _ _)
          nlinarith
  · calc ‖χ.LFunction s‖ ≤ ‖(1 : HeckeCharacter K).LFunction s.re‖ := hle_zeta
      _ ≤ zetaThreeHalves K := norm_LFunction_le_zetaThreeHalves 1 (by simp; linarith)
      _ ≤ C_K * (1 + A) := by
          have hZC : zetaThreeHalves K ≤ C_K := (le_max_right _ _).trans (le_max_right _ _)
          have hC0 : 0 ≤ C_K := zero_le_one.trans (le_max_left _ _)
          nlinarith

lemma norm_LFunction_le_mul_norm_regularLHecke {χ : HeckeCharacter K} {s : ℂ} {l : ℝ}
    (hs : 1 < s.re) (hl : 1 ≤ l) (h_far : χ = 1 → 1 / l ≤ ‖s - 1‖) :
    ‖χ.LFunction s‖ ≤ 4 * l * ‖regularLHecke χ s‖ := by
  by_cases hχ : χ = 1
  · subst hχ
    have h1 : 1 ≤ ‖s - 1‖ * l := (div_le_iff₀ (by linarith)).mp (h_far rfl)
    have hs1_pos : 0 < ‖s - 1‖ := by nlinarith
    have hs2_le : ‖s + 2‖ ≤ 4 * l * ‖s - 1‖ := by
      have htri : ‖s + 2‖ ≤ ‖s - 1‖ + 3 := by
        simpa [show (s - 1) + (3 : ℂ) = s + 2 by ring, Complex.norm_ofNat] using
          norm_add_le (s - 1) (3 : ℂ)
      nlinarith
    have hreg := regularLHecke_eq (χ := (1 : HeckeCharacter K)) hs
    rw [ite_eq_left rfl] at hreg
    have hnorm_reg : ‖regularLHecke (1 : HeckeCharacter K) s‖ =
        ‖(1 : HeckeCharacter K).LFunction s‖ * (‖s - 1‖ / ‖s + 2‖) := by
      rw [hreg, norm_mul, norm_div]
    have hs2_pos : 0 < ‖s + 2‖ := by
      have : (0 : ℝ) < (s + 2).re := by simp; linarith
      exact this.trans_le (Complex.re_le_norm _)
    rw [hnorm_reg]
    have hratio : 1 ≤ 4 * l * (‖s - 1‖ / ‖s + 2‖) := by
      rw [← mul_div_assoc, one_le_div hs2_pos]
      exact hs2_le
    calc ‖(1 : HeckeCharacter K).LFunction s‖
        = ‖(1 : HeckeCharacter K).LFunction s‖ * 1 := (mul_one _).symm
      _ ≤ ‖(1 : HeckeCharacter K).LFunction s‖ * (4 * l * (‖s - 1‖ / ‖s + 2‖)) := by gcongr
      _ = 4 * l * (‖(1 : HeckeCharacter K).LFunction s‖ * (‖s - 1‖ / ‖s + 2‖)) := by ring
  · rw [regularLHecke_eq hs, ite_eq_right hχ, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

/-- **Three-lines bound** for finite-order Hecke L-functions. -/
theorem exists_norm_regularLHecke_le_sq (K : Type) [Field K] [NumberField K] :
    ∃ L₀ : ℝ, 10 ^ 10 ≤ L₀ ∧ ∀ (χ : HeckeCharacter K), IsFiniteOrderHecke χ →
      ∀ {s : ℂ} {l : ℝ}, L₀ ≤ l → (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp l →
        1 - 1 / l ≤ s.re → ‖s‖ ≤ 3 * Real.exp l → ‖regularLHecke χ s‖ ≤ l ^ 2 := by
  obtain ⟨C_K, hC_K1, hC_K⟩ := exists_norm_LFunction_le_const_mul K
  let d := Module.finrank ℚ K
  let A₀ : ℝ := max 1 (zetaThreeHalves K * |(NumberField.discr K : ℝ)| * 5 ^ d)
  let L₀ : ℝ := max (10 ^ 10) (max A₀ (2 ^ d * Real.exp (6 * (d + 2)) * (2 * C_K)))
  refine ⟨L₀, le_max_left _ _, fun χ hχ s l hl hcond h_re h_norm ↦ ?_⟩
  have hl10 : (10 ^ 10 : ℝ) ≤ l := (le_max_left _ _).trans hl
  have hA₀_le : A₀ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hK_le : 2 ^ d * Real.exp (6 * (d + 2)) * (2 * C_K) ≤ l :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have inv_pos : 0 < 1 / l := by positivity
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have exp_ge : l + 1 ≤ Real.exp l := Real.add_one_le_exp l
  set a : ℝ := s.re + 2 * (1 / l) - 1 / 3 with ha
  let g (z : ℂ) : ℂ := regularLHecke χ z / (z - (s - 2)) ^ d
  have denom_ge (z : ℂ) (hz : a ≤ z.re) : 1 ≤ ‖z - (s - 2)‖ :=
    le_trans (by simp; linarith) (Complex.re_le_norm _)
  have g_le_exp_pow (z : ℂ) (hz : a ≤ z.re) : ‖g z‖ ≤ Real.exp l ^ (d + 2) := by
    have h_denom : 1 ≤ ‖z - (s - 2)‖ := denom_ge z hz
    have hz_norm : ‖z‖ + 3 ≤ 5 * Real.exp l * ‖z - (s - 2)‖ := by
      have h_exp : 6 ≤ Real.exp l := by linarith only [hl10, exp_ge]
      have h_center : ‖s - 2‖ ≤ 3 * Real.exp l + 2 := by
        calc ‖s - 2‖ ≤ ‖s‖ + ‖(2 : ℂ)‖ := norm_sub_le s 2
          _ ≤ 3 * Real.exp l + 2 := by simpa [Complex.norm_two] using add_le_add_left h_norm 2
      calc ‖z‖ + 3 ≤ ‖z - (s - 2)‖ + ‖s - 2‖ + 3 := by
            linarith [norm_le_norm_sub_add z (s - 2)]
        _ ≤ ‖z - (s - 2)‖ + (3 * Real.exp l + 5) := by linarith
        _ ≤ ‖z - (s - 2)‖ + (3 * Real.exp l + 5) * ‖z - (s - 2)‖ := by
            nlinarith [show (0 : ℝ) ≤ 3 * Real.exp l + 5 by positivity]
        _ = (3 * Real.exp l + 6) * ‖z - (s - 2)‖ := by ring
        _ ≤ 5 * Real.exp l * ‖z - (s - 2)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hdiscr_eq : χ.discrNormConductor =
        |(NumberField.discr K : ℝ)| * (Ideal.absNorm χ.conductor : ℝ) := rfl
    have hZ_nn : 0 ≤ zetaThreeHalves K := zetaThreeHalves_nonneg
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith) d)]
    calc ‖regularLHecke χ z‖
        ≤ zetaThreeHalves K * χ.discrNormConductor * (‖z‖ + 3) ^ d :=
          norm_regularLHecke_le_poly hχ (by linarith)
      _ ≤ zetaThreeHalves K * (|(NumberField.discr K : ℝ)| * Real.exp l) *
            (5 * Real.exp l * ‖z - (s - 2)‖) ^ d := by
          rw [hdiscr_eq]
          gcongr
      _ = (zetaThreeHalves K * |(NumberField.discr K : ℝ)| * 5 ^ d) *
            Real.exp l ^ (d + 1) * ‖z - (s - 2)‖ ^ d := by
          rw [mul_pow, mul_pow, pow_succ]; ring
      _ ≤ Real.exp l * Real.exp l ^ (d + 1) * ‖z - (s - 2)‖ ^ d := by
          have h1 : zetaThreeHalves K * |(NumberField.discr K : ℝ)| * 5 ^ d ≤ Real.exp l :=
            ((le_max_right _ _).trans hA₀_le).trans (by linarith)
          gcongr
      _ = Real.exp l ^ (d + 2) * ‖z - (s - 2)‖ ^ d := by
          rw [show d + 2 = (d + 1) + 1 by omega, pow_succ]; ring
  have right_edge (z : ℂ) (hz : z.re = a + 1 / 3) : ‖g z‖ ≤ C_K * (1 + l) := by
    have hz1 : z ≠ 1 := fun h0 ↦ by simp [h0] at hz; linarith
    calc ‖g z‖ = ‖regularLHecke χ z‖ / ‖z - (s - 2)‖ ^ d := by simp [g]
      _ ≤ ‖regularLHecke χ z‖ := div_le_self (norm_nonneg _) (one_le_pow₀ (denom_ge z (by linarith)))
      _ ≤ ‖χ.continuedLFunction z‖ := norm_regularLHecke_le_norm_continued (by linarith) hz1
      _ = ‖χ.LFunction z‖ := by rw [χ.continuedLFunction_eq (by linarith)]
      _ ≤ C_K * (1 + l) := hC_K χ (by linarith) (by linarith)
  have g_diff : DiffContOnCl ℂ g (verticalStrip a (a + 1 / 3)) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by linarith)] at hz
    have h_denom : z - (s - 2) ≠ 0 := norm_pos_iff.mp (one_pos.trans_le (denom_ge z hz.1))
    have hz_gt : -2 < z.re := by linarith [hz.1, h_re, inv_pos, ha]
    exact ((differentiableAt_regularLHecke hχ hz_gt).div
      ((differentiableAt_id.sub (differentiableAt_const (s - 2))).pow d)
      (pow_ne_zero d h_denom)).differentiableWithinAt
  have weight : (s.re - a) / (a + 1 / 3 - a) = 1 - 6 / l := by rw [ha]; ring
  have three_lines : ‖g s‖ ≤
      (Real.exp l ^ (d + 2)) ^ (1 - (1 - 6 / l)) * (C_K * (1 + l)) ^ (1 - 6 / l) := by
    have hs_strip : s ∈ verticalClosedStrip a (a + 1 / 3) := ⟨by linarith, by linarith⟩
    have g_bdd : BddAbove ((norm ∘ g) '' verticalClosedStrip a (a + 1 / 3)) :=
      ⟨Real.exp l ^ (d + 2), forall_mem_image.2 fun z ⟨hz, _⟩ ↦ g_le_exp_pow z hz⟩
    rw [← weight]
    exact norm_le_interp_of_mem_verticalClosedStrip' (by linarith) hs_strip g_diff g_bdd
      (fun z hz ↦ g_le_exp_pow z hz.ge) right_edge
  have left_factor : (Real.exp l ^ (d + 2)) ^ (1 - (1 - 6 / l)) = Real.exp (6 * (d + 2)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_mul]
    congr 1
    push_cast
    field_simp [show l ≠ 0 by linarith]
    ring
  have right_factor : (C_K * (1 + l)) ^ (1 - 6 / l) ≤ C_K * (1 + l) :=
    rpow_le_self_of_one_le (by nlinarith) (sub_le_self 1 (by positivity))
  have hgs : ‖regularLHecke χ s‖ = 2 ^ d * ‖g s‖ := by
    have h2 : s - (s - 2) = (2 : ℂ) := by ring
    simp [g, h2]
    field_simp
  have hC0 : 0 ≤ C_K := zero_le_one.trans hC_K1
  calc ‖regularLHecke χ s‖ = 2 ^ d * ‖g s‖ := hgs
    _ ≤ 2 ^ d * (Real.exp (6 * (d + 2)) * (C_K * (1 + l))) := by
        grw [three_lines, left_factor, right_factor]
    _ ≤ 2 ^ d * (Real.exp (6 * (d + 2)) * (C_K * (2 * l))) := by
        have h1l : 1 + l ≤ 2 * l := by linarith
        gcongr
    _ = (2 ^ d * Real.exp (6 * (d + 2)) * (2 * C_K)) * l := by ring
    _ ≤ l * l := by gcongr
    _ = l ^ 2 := by ring

/-- **Cauchy derivative bound** from `exists_norm_regularLHecke_le_sq`. -/
lemma norm_deriv_regularLHecke_le {L₀ : ℝ}
    (hsq : ∀ (χ : HeckeCharacter K), IsFiniteOrderHecke χ →
      ∀ {s : ℂ} {l : ℝ}, L₀ ≤ l → (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp l →
        1 - 1 / l ≤ s.re → ‖s‖ ≤ 3 * Real.exp l → ‖regularLHecke χ s‖ ≤ l ^ 2)
    (hL₀ : 10 ^ 10 ≤ L₀) {χ : HeckeCharacter K} (hχ : IsFiniteOrderHecke χ) {s : ℂ} {l : ℝ}
    (hl : L₀ ≤ l) (hcond : (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp l)
    (h_re : 1 - 1 / l / 2 ≤ s.re) (h_norm : ‖s‖ ≤ 2 * Real.exp l) :
    ‖deriv (regularLHecke χ) s‖ ≤ 2 * l ^ 3 := by
  have hl10 : (10 ^ 10 : ℝ) ≤ l := hL₀.trans hl
  let R : ℝ := 1 / (2 * l)
  have hR_pos : 0 < R := by positivity
  have hhalf : 1 / (2 * l) = 1 / l / 2 := by ring
  have hdiff : DiffContOnCl ℂ (regularLHecke χ) (Metric.ball s R) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    have hz' : ‖z - s‖ ≤ R := mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hz)
    have hre : 1 - 1 / l ≤ z.re := by
      have hdist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using Complex.abs_re_le_norm (z - s)
      have := (abs_le.mp (hdist.trans hz')).1
      dsimp only [R] at this
      linarith
    have h1l : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (differentiableAt_regularLHecke hχ (by linarith)).differentiableWithinAt
  have hsphere : ∀ z ∈ Metric.sphere s R, ‖regularLHecke χ z‖ ≤ l ^ 2 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre : 1 - 1 / l ≤ z.re := by
      have hdist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using Complex.abs_re_le_norm (z - s)
      have := (abs_le.mp (hdist.trans hz.le)).1
      dsimp only [R] at this
      linarith
    have hzn : ‖z‖ ≤ 3 * Real.exp l := by
      have hR1 : R ≤ Real.exp l := by
        have : R ≤ 1 := by dsimp only [R]; rw [div_le_one (by positivity)]; linarith
        linarith [Real.add_one_le_exp l]
      linarith [norm_le_norm_sub_add z s]
    exact hsq χ hχ hl hcond hre hzn
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hdiff hsphere
  calc ‖deriv (regularLHecke χ) s‖ ≤ l ^ 2 / R := hcauchy
    _ = 2 * l ^ 3 := by dsimp only [R]; field_simp [show l ≠ 0 by linarith]

/-! ### Section 4: Ideal convolution helper, `L(1, χ) ≠ 0` for quadratic `χ`, and `logDeriv` series -/

/-- The finite set of ideal divisors of a nonzero ideal `A` in `𝓞 K`. -/
private def idealDivisorsFinset {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) : Finset (Ideal (𝓞 K)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) (Ideal.absNorm A)).subset
    (t := {J : Ideal (𝓞 K) | J ∣ A}) fun _ hJ ↦
      Nat.le_of_dvd (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hA))
        (map_dvd Ideal.absNorm hJ)).toFinset

private lemma mem_idealDivisorsFinset {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) {J : Ideal (𝓞 K)} :
    J ∈ idealDivisorsFinset hA ↔ J ∣ A := by
  simp [idealDivisorsFinset]

/-- Convolution of two ideal-norm Dirichlet series equals the ideal-divisor sum. -/
private lemma convolution_idealSum (f g : Ideal (𝓞 K) → ℂ) (hf0 : f ⊥ = 0) (hg0 : g ⊥ = 0)
    (n : ℕ) :
    LSeries.convolution
      (fun m ↦ ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = m}, f I.1)
      (fun m ↦ ∑' J : {J : Ideal (𝓞 K) // Ideal.absNorm J = m}, g J.1) n =
    ∑' A : {A : Ideal (𝓞 K) // Ideal.absNorm A = n},
      ∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1}, f p.1.1 * g p.1.2 := by
  by_cases hn : n = 0
  · subst hn
    rw [LSeries.convolution_map_zero]
    symm
    refine (tsum_congr fun A ↦ ?_).trans tsum_zero
    have hA : A.1 = ⊥ := Ideal.absNorm_eq_zero_iff.mp A.2
    refine (tsum_congr fun p ↦ ?_).trans tsum_zero
    have hp : p.1.1 * p.1.2 = ⊥ := p.2.trans hA
    rcases Ideal.mul_eq_bot.mp hp with h1 | h2
    · rw [h1, hf0, zero_mul]
    · rw [h2, hg0, mul_zero]
  · rw [LSeries.convolution_def]
    let LHS := Σ ab : n.divisorsAntidiagonal,
      {I : Ideal (𝓞 K) // Ideal.absNorm I = ab.1.1} ×
      {J : Ideal (𝓞 K) // Ideal.absNorm J = ab.1.2}
    let RHS := Σ A : {A : Ideal (𝓞 K) // Ideal.absNorm A = n},
      {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1}
    have hfinI (m : ℕ) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) m
    have hfinP (A : {A : Ideal (𝓞 K) // Ideal.absNorm A = n}) :
        Finite {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} := by
      have hA : A.1 ≠ ⊥ := fun h ↦ hn (by rw [← A.2, h, Ideal.absNorm_bot])
      refine Finite.of_injective
        (fun p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} ↦
          (⟨p.1.1, (mem_idealDivisorsFinset hA).mpr ⟨p.1.2, p.2.symm⟩⟩ :
            idealDivisorsFinset hA)) ?_
      rintro ⟨⟨I₁, J₁⟩, h₁⟩ ⟨⟨I₂, J₂⟩, h₂⟩ hEq
      have hI : I₁ = I₂ := congrArg Subtype.val hEq
      subst hI
      have hI0 : I₁ ≠ 0 := fun h0 ↦ hA (by rw [← h₁, show I₁ = ⊥ from h0, Ideal.bot_mul])
      have hJ : J₁ = J₂ := mul_left_cancel₀ hI0 (h₁.trans h₂.symm)
      subst hJ
      rfl
    let phi : LHS → RHS := fun ⟨ab, I, J⟩ ↦
      ⟨⟨I.1 * J.1, by rw [map_mul, I.2, J.2]; exact (Nat.mem_divisorsAntidiagonal.mp ab.2).1⟩,
        ⟨(I.1, J.1), rfl⟩⟩
    have hphi_bij : Function.Bijective phi := by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨a₁, b₁⟩, hab₁⟩, ⟨I₁, hI₁⟩, ⟨J₁, hJ₁⟩⟩
               ⟨⟨⟨a₂, b₂⟩, hab₂⟩, ⟨I₂, hI₂⟩, ⟨J₂, hJ₂⟩⟩ hEq
        have hpair : (I₁, J₁) = (I₂, J₂) := by
          have := congrArg (fun y : RHS ↦ y.2.1) hEq
          simpa [phi] using this
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have ha : a₁ = a₂ := hI₁.symm.trans hI₂
        have hb : b₁ = b₂ := hJ₁.symm.trans hJ₂
        subst ha; subst hb; rfl
      · rintro ⟨⟨A, hA⟩, ⟨⟨I, J⟩, hp⟩⟩
        dsimp only at hp
        subst hp
        have hab : (Ideal.absNorm I, Ideal.absNorm J) ∈ n.divisorsAntidiagonal :=
          Nat.mem_divisorsAntidiagonal.mpr ⟨by rw [← map_mul, hA], hn⟩
        exact ⟨⟨⟨(Ideal.absNorm I, Ideal.absNorm J), hab⟩, ⟨I, rfl⟩, ⟨J, rfl⟩⟩, rfl⟩
    let e : LHS ≃ RHS := Equiv.ofBijective phi hphi_bij
    let _ : Fintype {A : Ideal (𝓞 K) // Ideal.absNorm A = n} := Fintype.ofFinite _
    let _ (A : {A : Ideal (𝓞 K) // Ideal.absNorm A = n}) :
        Fintype {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} := Fintype.ofFinite _
    let _ (m : ℕ) : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := Fintype.ofFinite _
    rw [tsum_fintype]
    simp_rw [tsum_fintype]
    have hLHS : ∑ ab ∈ n.divisorsAntidiagonal,
        (∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = ab.1}, f I.1) *
        (∑ J : {J : Ideal (𝓞 K) // Ideal.absNorm J = ab.2}, g J.1) =
        ∑ x : LHS, f x.2.1.1 * g x.2.2.1 := by
      rw [← Finset.sum_coe_sort, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.mul_sum]
    have hRHS : ∑ A : {A : Ideal (𝓞 K) // Ideal.absNorm A = n},
        ∑ p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1}, f p.1.1 * g p.1.2 =
        ∑ y : RHS, f y.2.1.1 * g y.2.1.2 :=
      (Fintype.sum_sigma (fun y : RHS ↦ f y.2.1.1 * g y.2.1.2)).symm
    rw [hLHS, hRHS]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Bijection between factorizations `(I, J)` of `A ≠ ⊥` and ideal divisors `J ∣ A`. -/
private def idealFactorEquivDivisors {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) :
    {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A} ≃ idealDivisorsFinset hA :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.2, (mem_idealDivisorsFinset hA).mpr ⟨p.1.1, by rw [mul_comm, p.2]⟩⟩)
    ⟨fun ⟨⟨I₁, J₁⟩, h₁⟩ ⟨⟨I₂, J₂⟩, h₂⟩ hEq ↦ by
      have hJ : J₁ = J₂ := congrArg Subtype.val hEq
      subst hJ
      have hJ0 : J₁ ≠ 0 := fun h0 ↦ hA (by rw [← h₁, show J₁ = ⊥ from h0, Ideal.mul_bot])
      have hI : I₁ = I₂ := mul_right_cancel₀ hJ0 (h₁.trans h₂.symm)
      subst hI; rfl,
    fun ⟨J, hJ⟩ ↦ by
      obtain ⟨I, hIJ⟩ := (mem_idealDivisorsFinset hA).mp hJ
      exact ⟨⟨(I, J), by rw [mul_comm, ← hIJ]⟩, rfl⟩⟩

private lemma idealFactorEquivDivisors_apply {A : Ideal (𝓞 K)} (hA : A ≠ ⊥)
    (p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A}) :
    (idealFactorEquivDivisors hA p).1 = p.1.2 :=
  rfl

/-- Multiplicativity of divisor sums on coprime ideals. -/
private lemma idealDivisorsFinset_mul_of_isCoprime {B C : Ideal (𝓞 K)}
    (hB : B ≠ ⊥) (hC : C ≠ ⊥) (hcop : IsCoprime B C)
    (h : Ideal (𝓞 K) → ℂ) (hmul : ∀ I J, h (I * J) = h I * h J) :
    ∑ D ∈ idealDivisorsFinset (show B * C ≠ ⊥ from fun h0 ↦
      (Ideal.mul_eq_bot.mp h0).elim hB hC), h D =
      (∑ D₁ ∈ idealDivisorsFinset hB, h D₁) * (∑ D₂ ∈ idealDivisorsFinset hC, h D₂) := by
  have hBC : B * C ≠ ⊥ := fun h0 ↦ (Ideal.mul_eq_bot.mp h0).elim hB hC
  let f : idealDivisorsFinset hB × idealDivisorsFinset hC → idealDivisorsFinset hBC :=
    fun ⟨D₁, D₂⟩ ↦ ⟨D₁.1 * D₂.1, (mem_idealDivisorsFinset hBC).mpr
      (mul_dvd_mul ((mem_idealDivisorsFinset hB).mp D₁.2) ((mem_idealDivisorsFinset hC).mp D₂.2))⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩ ⟨⟨E₁, hE₁⟩, ⟨E₂, hE₂⟩⟩ hEq
      have hprod : D₁ * D₂ = E₁ * E₂ := congrArg Subtype.val hEq
      have hD₁B := (mem_idealDivisorsFinset hB).mp hD₁
      have hD₂C := (mem_idealDivisorsFinset hC).mp hD₂
      have hE₁B := (mem_idealDivisorsFinset hB).mp hE₁
      have hE₂C := (mem_idealDivisorsFinset hC).mp hE₂
      have hcop12 : IsCoprime D₁ E₂ :=
        IsCoprime.of_isCoprime_of_dvd_right (IsCoprime.of_isCoprime_of_dvd_left hcop hD₁B) hE₂C
      have hcop21 : IsCoprime E₁ D₂ :=
        IsCoprime.of_isCoprime_of_dvd_right (IsCoprime.of_isCoprime_of_dvd_left hcop hE₁B) hD₂C
      have hd1 : D₁ ∣ E₁ := hcop12.dvd_of_dvd_mul_right ⟨D₂, hprod.symm⟩
      have hd2 : E₁ ∣ D₁ := hcop21.dvd_of_dvd_mul_right ⟨E₂, hprod⟩
      have h1 : D₁ = E₁ := le_antisymm (Ideal.le_of_dvd hd2) (Ideal.le_of_dvd hd1)
      subst h1
      have hD₁0 : D₁ ≠ 0 := fun h0 ↦ hB (by
        obtain ⟨Q, hQ⟩ := hD₁B; rw [hQ, show D₁ = ⊥ from h0, Ideal.bot_mul])
      have h2 : D₂ = E₂ := mul_left_cancel₀ hD₁0 hprod
      subst h2; rfl
    · rintro ⟨D, hD⟩
      have hDBC := (mem_idealDivisorsFinset hBC).mp hD
      let D₁ := D ⊔ B
      let D₂ := D ⊔ C
      have hD₁B : D₁ ∣ B := Ideal.dvd_iff_le.mpr le_sup_right
      have hD₂C : D₂ ∣ C := Ideal.dvd_iff_le.mpr le_sup_right
      have hD_eq : D₁ * D₂ = D := by
        have hsup : B ⊔ C = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
        have hle1 : D ≤ D₁ * D₂ := by
          have : D = D * (B ⊔ C) := by rw [hsup, Ideal.mul_top]
          rw [this, Ideal.mul_sup]
          refine sup_le ?_ ?_
          · rw [mul_comm D₁ D₂]
            exact Ideal.mul_mono le_sup_left le_sup_right
          · exact Ideal.mul_mono le_sup_left le_sup_right
        have hle2 : D₁ * D₂ ≤ D := by
          have h1 : D₁ * D₂ = (D * D ⊔ B * D) ⊔ (D * C ⊔ B * C) := by
            simp only [D₁, D₂, Ideal.sup_mul, Ideal.mul_sup]
          rw [h1]
          exact sup_le
            (sup_le Ideal.mul_le_left Ideal.mul_le_right)
            (sup_le Ideal.mul_le_left (Ideal.le_of_dvd hDBC))
        exact le_antisymm hle2 hle1
      exact ⟨(⟨D₁, (mem_idealDivisorsFinset hB).mpr hD₁B⟩,
        ⟨D₂, (mem_idealDivisorsFinset hC).mpr hD₂C⟩), Subtype.ext hD_eq⟩
  let e := Equiv.ofBijective f hf_bij
  calc ∑ D ∈ idealDivisorsFinset hBC, h D
      = ∑ y : idealDivisorsFinset hBC, h y.1 := (Finset.sum_coe_sort _ _).symm
    _ = ∑ x : idealDivisorsFinset hB × idealDivisorsFinset hC, h (x.1.1 * x.2.1) :=
        (Fintype.sum_equiv e (fun x ↦ h (x.1.1 * x.2.1)) (fun y ↦ h y.1) (fun _ ↦ rfl)).symm
    _ = ∑ D₁ : idealDivisorsFinset hB, ∑ D₂ : idealDivisorsFinset hC, h D₁.1 * h D₂.1 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun D₁ _ ↦ Finset.sum_congr rfl fun D₂ _ ↦ hmul D₁.1 D₂.1
    _ = (∑ D₁ : idealDivisorsFinset hB, h D₁.1) * (∑ D₂ : idealDivisorsFinset hC, h D₂.1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D₁ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ D₁ ∈ idealDivisorsFinset hB, h D₁) * (∑ D₂ ∈ idealDivisorsFinset hC, h D₂) := by
        rw [Finset.sum_coe_sort, Finset.sum_coe_sort]

/-- Divisors of a prime power `v.asIdeal ^ k` are exactly `v.asIdeal ^ j` for `0 ≤ j ≤ k`. -/
private lemma sum_idealDivisorsFinset_prime_pow (v : HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (h : Ideal (𝓞 K) → ℂ) :
    ∑ D ∈ idealDivisorsFinset (show v.asIdeal ^ k ≠ ⊥ from by
      simpa [Submodule.zero_eq_bot] using pow_ne_zero k (show v.asIdeal ≠ 0 from v.ne_bot)),
      h D = ∑ j ∈ Finset.range (k + 1), h (v.asIdeal ^ j) := by
  have hvk : v.asIdeal ^ k ≠ ⊥ := by
    simpa [Submodule.zero_eq_bot] using pow_ne_zero k (show v.asIdeal ≠ 0 from v.ne_bot)
  have hprime : Prime v.asIdeal := HeightOneSpectrum.prime v
  have hinj : Function.Injective (fun j : ℕ ↦ v.asIdeal ^ j) :=
    pow_injective_of_not_isUnit (fun hu ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp hu))
      (show v.asIdeal ≠ 0 from v.ne_bot)
  have heq : idealDivisorsFinset hvk = (Finset.range (k + 1)).image (fun j ↦ v.asIdeal ^ j) := by
    ext D
    rw [mem_idealDivisorsFinset, Finset.mem_image]
    constructor
    · intro hD
      obtain ⟨j, hj, hassoc⟩ := (dvd_prime_pow hprime k).mp hD
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), (associated_iff_eq.mp hassoc).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact pow_dvd_pow _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [heq, Finset.sum_image fun _ _ _ _ he ↦ hinj he]

/-- For a quadratic Hecke character `χ` (`χ ^ 2 = 1`), the divisor sum `∑_{J ∣ A} χ(J)` is a
nonnegative real (in `ComplexOrder`) for every nonzero ideal `A`. -/
private lemma zero_le_sum_idealDivisors_of_sq_eq_one {χ : HeckeCharacter K} (hsq : χ ^ 2 = 1)
    {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) :
    (0 : ℂ) ≤ ∑ D ∈ idealDivisorsFinset hA, χ.coeff D := by
  induction hn : Ideal.absNorm A using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    by_cases htop : A = ⊤
    · subst htop
      have hdiv : idealDivisorsFinset (top_ne_bot (α := Ideal (𝓞 K))) = {⊤} := by
        ext D
        rw [mem_idealDivisorsFinset, Finset.mem_singleton, Ideal.dvd_iff_le]
        exact ⟨fun h ↦ top_le_iff.mp h, fun h ↦ h ▸ le_rfl⟩
      rw [hdiv, Finset.sum_singleton, HeckeCharacter.coeff_top]
      exact zero_le_one
    · obtain ⟨v, hv⟩ := exists_heightOneSpectrum_dvd hA htop
      have hA0 : A ≠ 0 := by simpa [Submodule.zero_eq_bot] using hA
      have hfin : FiniteMultiplicity v.asIdeal A :=
        FiniteMultiplicity.of_not_isUnit (fun h ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp h)) hA0
      set k := multiplicity v.asIdeal A
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        exact hfin.not_pow_dvd_of_multiplicity_lt (by omega : k < 1) (by simpa using hv)
      obtain ⟨B, hAB⟩ := pow_multiplicity_dvd v.asIdeal A
      have hB : B ≠ ⊥ := fun h0 ↦ hA (by rw [hAB, h0, Ideal.mul_bot])
      have hvB : ¬ v.asIdeal ∣ B := fun hd ↦
        hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k)
          (by rw [pow_succ, hAB]; exact mul_dvd_mul_left _ hd)
      have hcop : IsCoprime (v.asIdeal ^ k) B :=
        ((isCoprime_asIdeal_iff v B).mpr hvB).pow_left
      have hvk : v.asIdeal ^ k ≠ ⊥ := by
        simpa [Submodule.zero_eq_bot] using pow_ne_zero k (show v.asIdeal ≠ 0 from v.ne_bot)
      have hnormB : Ideal.absNorm B < m := by
        rw [← hn, hAB, map_mul, map_pow]
        have hv_gt : 1 < Ideal.absNorm v.asIdeal := by
          have h1 : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
          have h2 : Ideal.absNorm v.asIdeal ≠ 1 :=
            (Ideal.absNorm_eq_one_iff).not.mpr v.isPrime.ne_top
          omega
        have hB_pos : 0 < Ideal.absNorm B :=
          Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hB)
        exact lt_mul_of_one_lt_left hB_pos (one_lt_pow₀ hv_gt hk_pos.ne')
      have hmul := idealDivisorsFinset_mul_of_isCoprime hvk hB hcop χ.coeff χ.coeff_mul
      have hAB' : ∑ D ∈ idealDivisorsFinset hA, χ.coeff D =
          (∑ D₁ ∈ idealDivisorsFinset hvk, χ.coeff D₁) *
          (∑ D₂ ∈ idealDivisorsFinset hB, χ.coeff D₂) := by
        convert hmul using 1
        congr 1
        ext D
        rw [mem_idealDivisorsFinset, mem_idealDivisorsFinset, hAB]
      rw [hAB']
      refine mul_nonneg ?_ (ih (Ideal.absNorm B) hnormB hB rfl)
      rw [sum_idealDivisorsFinset_prime_pow]
      have hcoeff_pow : ∀ j, χ.coeff (v.asIdeal ^ j) = χ.coeff v.asIdeal ^ j := fun j ↦ by
        induction j with
        | zero => simp [Ideal.one_eq_top]
        | succ r ihr => rw [pow_succ, pow_succ, χ.coeff_mul, ihr]
      simp_rw [hcoeff_pow]
      have hval : χ.coeff v.asIdeal = 0 ∨ χ.coeff v.asIdeal = 1 ∨ χ.coeff v.asIdeal = -1 := by
        by_cases hdv : v.asIdeal ∣ χ.conductor
        · exact Or.inl (χ.coeff_asIdeal_of_dvd hdv)
        · right
          have hsqv : χ.coeff v.asIdeal ^ 2 = 1 := by
            rw [χ.coeff_asIdeal_of_not_dvd hdv]
            obtain ⟨x, hx, hxeq⟩ := GroundTheory.Global.IdeleGroup.exists_mem_primeToLevel
              (primeIdealUnit_mem_idealsPrimeTo hdv)
            rw [χ.idealCharacter_apply hx _ hxeq, ← Circle.coe_pow]
            have h2 : χ.toIdele x ^ 2 = 1 := by
              have := DFunLike.congr_fun hsq (GroundTheory.Global.IdeleClassGroup.mk K x)
              simpa [HeckeCharacter.toIdele_apply, sq] using this
            rw [h2, Circle.coe_one]
          exact sq_eq_one_iff.mp hsqv
      rcases hval with h0 | h1 | hm1
      · rw [h0, Finset.sum_range_succ']
        simp
      · rw [h1]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.cast_nonneg (k + 1)
      · rw [hm1]
        have hsum_neg : ∀ n : ℕ, (0 : ℂ) ≤ ∑ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ j := by
          intro n
          rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · have : ∑ j ∈ Finset.range (t + t + 1), (-1 : ℂ) ^ j = 1 := by
              induction t with
              | zero => simp
              | succ m ihm =>
                rw [show (m + 1) + (m + 1) + 1 = (m + m + 1) + 1 + 1 by omega,
                  Finset.sum_range_succ, Finset.sum_range_succ, ihm]
                have ho : Odd (m + m + 1) := ⟨m, by omega⟩
                rw [ho.neg_one_pow, show m + m + 1 + 1 = (m + 1) + (m + 1) by omega,
                  (show Even ((m + 1) + (m + 1)) from ⟨m + 1, rfl⟩).neg_one_pow]
                ring
            rw [this]; exact zero_le_one
          · have : ∑ j ∈ Finset.range (2 * t + 1 + 1), (-1 : ℂ) ^ j = 0 := by
              induction t with
              | zero => simp
              | succ m ihm =>
                rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 1 + 1 by omega,
                  Finset.sum_range_succ, Finset.sum_range_succ, ihm]
                have he : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
                have ho : Odd (2 * m + 1 + 1 + 1) := ⟨m + 1, by omega⟩
                rw [he.neg_one_pow, ho.neg_one_pow]
                ring
            rw [this]
        exact hsum_neg k

/-- **Nonvanishing at `s = 1`** for trivial or quadratic finite-order Hecke characters. -/
theorem entireLHecke_one_ne_zero_of_sq_eq_one {χ : HeckeCharacter K} (hsq : χ ^ 2 = 1) :
    entireLHecke χ 1 ≠ 0 := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    exact entireLHecke_one_at_one_ne_zero
  · have hχ : IsFiniteOrderHecke χ := ⟨2, two_pos, fun c ↦ by
      have := DFunLike.congr_fun hsq c
      simpa [sq] using this⟩
    rw [entireLHecke_of_ne_one hχ1]
    intro hzero
    have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
        ((1 : HeckeCharacter K).toIdele x : ℂ) =
          ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := fun x ↦ by
      simp [HeckeCharacter.toIdele]
    have hζ_diff : DifferentiableOn ℂ (1 : HeckeCharacter K).continuedLFunction ({1}ᶜ : Set ℂ) := by
      simpa using HeckeCharacter.differentiableOn_continuedLFunction_of_forall hτ
    have hL_diff : Differentiable ℂ χ.continuedLFunction :=
      χ.differentiable_continuedLFunction (hχ.not_exists_eq_ideleModule_cpow hχ1)
    obtain ⟨r, -, hr_lim⟩ := exists_residue_continuedLFunction_one (K := K)
    let f : ℂ → ℂ := Function.update
      (fun s ↦ (1 : HeckeCharacter K).continuedLFunction s * χ.continuedLFunction s) 1
      (r * deriv χ.continuedLFunction 1)
    have hf_diff : Differentiable ℂ f := by
      rw [← differentiableOn_univ]
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (s := Set.univ) (c := (1 : ℂ)) Filter.univ_mem).mp ⟨?_, ?_⟩
      · refine DifferentiableOn.congr (fun z hz ↦ ?_) fun z hz ↦ Function.update_of_ne hz.2 _ _
        exact ((hζ_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hz.2)).mul
          (hL_diff z)).differentiableWithinAt
      · rw [continuousAt_update_same]
        have hslope : Tendsto (fun z ↦ (z - 1)⁻¹ * χ.continuedLFunction z) (𝓝[≠] (1 : ℂ))
            (𝓝 (deriv χ.continuedLFunction 1)) := by
          refine (hasDerivAt_iff_tendsto_slope.mp (hL_diff 1).hasDerivAt).congr fun z ↦ ?_
          simp only [slope_fun_def_field, hzero, sub_zero, div_eq_inv_mul]
        refine (hr_lim.mul hslope).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
        field_simp [hz1]
    let a : ℕ → ℂ := LSeries.convolution (1 : HeckeCharacter K).LCoeff χ.LCoeff
    have ha₀ : (0 : ℕ → ℂ) ≤ a := fun n ↦ by
      change (0 : ℂ) ≤ a n
      rw [show a n = ∑' A : {A : Ideal (𝓞 K) // Ideal.absNorm A = n},
          ∑' p : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1},
            (1 : HeckeCharacter K).coeff p.1.1 * χ.coeff p.1.2 from
        convolution_idealSum _ _ (1 : HeckeCharacter K).coeff_bot χ.coeff_bot n]
      have : Finite {A : Ideal (𝓞 K) // Ideal.absNorm A = n} :=
        Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
      let _ : Fintype {A : Ideal (𝓞 K) // Ideal.absNorm A = n} := Fintype.ofFinite _
      rw [tsum_fintype]
      refine Finset.sum_nonneg fun A _ ↦ ?_
      by_cases hA : A.1 = ⊥
      · refine (tsum_congr fun p ↦ ?_).trans tsum_zero |>.ge
        rcases Ideal.mul_eq_bot.mp (p.2.trans hA) with h1 | h2
        · rw [h1, HeckeCharacter.coeff_bot, zero_mul]
        · rw [h2, HeckeCharacter.coeff_bot, mul_zero]
      · have hfinP : Finite {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} :=
          Finite.of_equiv _ (idealFactorEquivDivisors hA).symm
        let _ : Fintype {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} := Fintype.ofFinite _
        rw [tsum_fintype, Fintype.sum_equiv (idealFactorEquivDivisors hA) _
          (fun D ↦ χ.coeff D.1) fun p ↦ ?_, Finset.sum_coe_sort]
        · exact zero_le_sum_idealDivisors_of_sq_eq_one hsq hA
        · have hp1 : p.1.1 ≠ ⊥ := fun h0 ↦ hA (by rw [← p.2, h0, Ideal.bot_mul])
          rw [idealFactorEquivDivisors_apply, HeckeCharacter.coeff_one hp1, one_mul]
    have ha₁ : (0 : ℂ) < a 1 := by
      have h1 : a 1 = (1 : HeckeCharacter K).LCoeff 1 * χ.LCoeff 1 := by
        simp [a, LSeries.convolution_def]
      have hL1 (ψ : HeckeCharacter K) : ψ.LCoeff 1 = 1 := by
        rw [HeckeCharacter.LCoeff]
        let _ : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
          { default := ⟨⊤, Ideal.absNorm_top⟩
            uniq := fun ⟨I, hI⟩ ↦ Subtype.ext (Ideal.absNorm_eq_one_iff.mp hI) }
        rw [tsum_fintype, Fintype.sum_unique]
        exact ψ.coeff_top
      rw [h1, hL1, hL1, mul_one]
      exact zero_lt_one
    have habs : LSeries.abscissaOfAbsConv a ≤ 1 := by
      refine (LSeries.abscissaOfAbsConv_convolution_le _ _).trans ?_
      exact max_le (1 : HeckeCharacter K).abscissaOfAbsConv_LCoeff_le
        χ.abscissaOfAbsConv_LCoeff_le
    have hfeq : {s : ℂ | (1 : ℝ) < s.re}.EqOn f (LSeries a) := by
      intro s hs
      have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs
      dsimp only [f]
      rw [Function.update_of_ne hs1, (1 : HeckeCharacter K).continuedLFunction_eq hs,
        χ.continuedLFunction_eq hs, GroundTheory.Global.HeckeCharacter.LFunction,
        GroundTheory.Global.HeckeCharacter.LFunction,
        ← LSeries_convolution' ((1 : HeckeCharacter K).LSeriesSummable_LCoeff hs)
          (χ.LSeriesSummable_LCoeff hs)]
    have hpos : (0 : ℂ) < f (-2 : ℝ) :=
      LSeries.positive_of_differentiable_of_eqOn ha₀ ha₁ hf_diff habs hfeq (-2)
    have hneg2_ne0 : ((-2 : ℝ) : ℂ) ≠ 0 := by norm_num
    have hneg2_ne1 : ((-2 : ℝ) : ℂ) ≠ 1 := by norm_num
    have hΓneg2 : (1 : HeckeCharacter K).gammaFactor ((-2 : ℝ) : ℂ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary (InfinitePlace K))) ?_
      unfold HeckeCharacter.infiniteGamma
      rw [HeckeCharacter.infiniteTau_of_forall hτ, HeckeCharacter.infiniteWeight_of_forall hτ]
      split_ifs
      · rw [show ((-2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I + ((0 : ℤ) : ℂ) = -(2 * ((1 : ℕ) : ℂ)) by
          push_cast; ring]
        exact Gammaℝ_eq_zero_iff.mpr ⟨1, by push_cast; ring⟩
      · rw [show ((-2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I + (((0 : ℤ).natAbs : ℕ) : ℂ) / 2 =
            -((2 : ℕ) : ℂ) by push_cast; ring,
          Gammaℂ_def, Complex.Gamma_neg_nat_eq_zero 2, mul_zero]
    have hζ_neg2 : (1 : HeckeCharacter K).continuedLFunction ((-2 : ℝ) : ℂ) = 0 := by
      rw [HeckeCharacter.continuedLFunction_of_ne hτ (by simp),
        HeckeCharacter.normalizedLFunction, hΓneg2, inv_zero, mul_zero, zero_mul]
    have hf_neg2 : f ((-2 : ℝ) : ℂ) = 0 := by
      dsimp only [f]
      rw [Function.update_of_ne hneg2_ne1, hζ_neg2, zero_mul]
    rw [hf_neg2] at hpos
    exact lt_irrefl (0 : ℂ) hpos

/-- For `Re s > 1`, the ideal von Mangoldt Dirichlet series of `χ`. -/
def heckeVonMangoldtCoeff (χ : HeckeCharacter K) (n : ℕ) : ℂ :=
  ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, χ.coeff I.1 * (New.Tower.idealVonMangoldt K I.1 : ℂ)

private lemma idealVonMangoldt_bot : New.Tower.idealVonMangoldt K ⊥ = 0 := by
  unfold New.Tower.idealVonMangoldt
  refine dite_eq_right ?_
  rintro ⟨P, k, hP, hk, hbot⟩
  have hP0 : P ≠ 0 := by simpa [Submodule.zero_eq_bot] using New.Tower.isMaximal_ne_bot K hP
  exact pow_ne_zero k hP0 (by simpa [Submodule.zero_eq_bot] using hbot.symm)

private lemma sum_idealDivisors_idealVonMangoldt {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) :
    ∑ D ∈ idealDivisorsFinset hA, (New.Tower.idealVonMangoldt K D : ℂ) =
      Complex.log (Ideal.absNorm A : ℂ) := by
  have hreal : ∑ D ∈ idealDivisorsFinset hA, New.Tower.idealVonMangoldt K D =
      Real.log (Ideal.absNorm A) := by
    induction hn : Ideal.absNorm A using Nat.strong_induction_on generalizing A with
    | ind m ih =>
      by_cases htop : A = ⊤
      · subst htop
        have hdiv : idealDivisorsFinset (top_ne_bot (α := Ideal (𝓞 K))) = {⊤} := by
          ext D
          rw [mem_idealDivisorsFinset, Finset.mem_singleton, Ideal.dvd_iff_le]
          exact ⟨fun h ↦ top_le_iff.mp h, fun h ↦ h ▸ le_rfl⟩
        rw [← hn, hdiv, Finset.sum_singleton, Ideal.absNorm_top, Nat.cast_one, Real.log_one]
        unfold New.Tower.idealVonMangoldt
        refine dite_eq_right ?_
        rintro ⟨P, k, hP, hk, htop'⟩
        have hle : P ^ k ≤ P := Ideal.pow_le_self hk.ne'
        exact hP.ne_top (top_le_iff.mp (htop' ▸ hle))
      · obtain ⟨v, hv⟩ := exists_heightOneSpectrum_dvd hA htop
        have hA0 : A ≠ 0 := by simpa [Submodule.zero_eq_bot] using hA
        have hfin : FiniteMultiplicity v.asIdeal A :=
          FiniteMultiplicity.of_not_isUnit (fun h ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp h)) hA0
        set k := multiplicity v.asIdeal A
        have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          exact hfin.not_pow_dvd_of_multiplicity_lt (by omega : k < 1) (by simpa using hv)
        obtain ⟨B, hAB⟩ := pow_multiplicity_dvd v.asIdeal A
        have hB : B ≠ ⊥ := fun h0 ↦ hA (by rw [hAB, h0, Ideal.mul_bot])
        have hvB : ¬ v.asIdeal ∣ B := fun hd ↦
          hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k)
            (by rw [pow_succ, hAB]; exact mul_dvd_mul_left _ hd)
        have hnormB : Ideal.absNorm B < m := by
          rw [← hn, hAB, map_mul, map_pow]
          have hv_gt : 1 < Ideal.absNorm v.asIdeal := by
            have h1 : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
            have h2 : Ideal.absNorm v.asIdeal ≠ 1 :=
              (Ideal.absNorm_eq_one_iff).not.mpr v.isPrime.ne_top
            omega
          have hB_pos : 0 < Ideal.absNorm B :=
            Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hB)
          exact lt_mul_of_one_lt_left hB_pos (one_lt_pow₀ hv_gt hk_pos.ne')
        have hdisj : Disjoint ((Finset.Icc 1 k).image fun j ↦ v.asIdeal ^ j)
            (idealDivisorsFinset hB) := by
          rw [Finset.disjoint_left]
          intro D hD1 hD2
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hD1
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          exact hvB (dvd_trans (dvd_pow_self _ (by omega)) ((mem_idealDivisorsFinset hB).mp hD2))
        have hsub : ((Finset.Icc 1 k).image fun j ↦ v.asIdeal ^ j) ∪ idealDivisorsFinset hB ⊆
            idealDivisorsFinset hA := by
          intro D hD
          rw [mem_idealDivisorsFinset]
          rcases Finset.mem_union.mp hD with h1 | h2
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
            rw [hAB]
            exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.mem_Icc.mp hj).2) B
          · rw [hAB]
            exact dvd_mul_of_dvd_right ((mem_idealDivisorsFinset hB).mp h2) _
        have hzero_out : ∀ D ∈ idealDivisorsFinset hA,
            D ∉ ((Finset.Icc 1 k).image fun j ↦ v.asIdeal ^ j) ∪ idealDivisorsFinset hB →
              New.Tower.idealVonMangoldt K D = 0 := by
          intro D hD hnot
          unfold New.Tower.idealVonMangoldt
          refine dite_eq_right ?_
          rintro ⟨P, r, hP, hr, rfl⟩
          have hPr_dvd : P ^ r ∣ v.asIdeal ^ k * B := hAB ▸ (mem_idealDivisorsFinset hA).mp hD
          have hP_dvd : P ∣ v.asIdeal ^ k * B := dvd_trans (dvd_pow_self P hr.ne') hPr_dvd
          have hP_prime : Prime P :=
            Ideal.prime_of_isPrime (New.Tower.isMaximal_ne_bot K hP) hP.isPrime
          rcases hP_prime.dvd_or_dvd hP_dvd with hPv | hPB
          · have hPv' : P ∣ v.asIdeal := hP_prime.dvd_of_dvd_pow hPv
            have hP_eq : P = v.asIdeal :=
              associated_iff_eq.mp (hP_prime.associated_of_dvd (HeightOneSpectrum.prime v) hPv')
            subst hP_eq
            have hr_le : r ≤ k := by
              by_contra hgt
              have : v.asIdeal ^ (k + 1) ∣ A :=
                dvd_trans (pow_dvd_pow _ (by omega : k + 1 ≤ r))
                  ((mem_idealDivisorsFinset hA).mp hD)
              exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k) this
            exact hnot (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr, hr_le⟩, rfl⟩))
          · have hcopPB : IsCoprime (v.asIdeal ^ k) (P ^ r) := by
              refine ((isCoprime_asIdeal_iff v P).mpr ?_).pow_left.pow_right
              intro hvP
              have : v.asIdeal = P :=
                associated_iff_eq.mp ((HeightOneSpectrum.prime v).associated_of_dvd hP_prime hvP)
              exact hvB (this ▸ hPB)
            exact hnot (Finset.mem_union_right _
              ((mem_idealDivisorsFinset hB).mpr (hcopPB.symm.dvd_of_dvd_mul_left hPr_dvd)))
        rw [← Finset.sum_subset hsub hzero_out, Finset.sum_union hdisj, ih _ hnormB hB rfl]
        have hinj : Function.Injective (fun j : ℕ ↦ v.asIdeal ^ j) :=
          pow_injective_of_not_isUnit (fun hu ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp hu))
            (show v.asIdeal ≠ 0 from v.ne_bot)
        rw [Finset.sum_image fun _ _ _ _ he ↦ hinj he]
        have hterm : ∀ j ∈ Finset.Icc 1 k,
            New.Tower.idealVonMangoldt K (v.asIdeal ^ j) = Real.log (Ideal.absNorm v.asIdeal) :=
          fun j hj ↦ New.Tower.idealVonMangoldt_prime_pow K v.isMaximal (Finset.mem_Icc.mp hj).1
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
          show k + 1 - 1 = k by omega, nsmul_eq_mul, ← hn, hAB, map_mul, map_pow, Nat.cast_mul,
          Nat.cast_pow, Real.log_mul
            (pow_ne_zero k (Nat.cast_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot)))
            (Nat.cast_ne_zero.mpr ((Ideal.absNorm_eq_zero_iff).not.mpr hB)),
          Real.log_pow]
  have hpos : (0 : ℝ) < Ideal.absNorm A :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hA))
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le, ← hreal, Complex.ofReal_sum]

lemma norm_heckeVonMangoldtCoeff_le (χ : HeckeCharacter K) (n : ℕ) :
    ‖heckeVonMangoldtCoeff χ n‖ ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
  let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Fintype.ofFinite _
  rw [heckeVonMangoldtCoeff, tsum_fintype]
  have h1 : ‖∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      χ.coeff I.1 * (New.Tower.idealVonMangoldt K I.1 : ℂ)‖ ≤
      ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, New.Tower.idealVonMangoldt K I.1 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (New.Tower.idealVonMangoldt_nonneg K I.1)]
    exact mul_le_of_le_one_left (New.Tower.idealVonMangoldt_nonneg K I.1) (χ.norm_coeff_le I.1)
  have h2 : ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, New.Tower.idealVonMangoldt K I.1 =
      ∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), New.Tower.idealVonMangoldt K I := by
    have hfin : {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).subset fun _ h ↦ h.2
    rw [show (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), New.Tower.idealVonMangoldt K I) =
        ∑ᶠ I ∈ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}, New.Tower.idealVonMangoldt K I from rfl,
      finsum_mem_eq_finite_toFinset_sum _ hfin]
    by_cases hn : n = 0
    · subst hn
      have hemp : hfin.toFinset = ∅ := by
        ext I; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
        rintro ⟨hI, hN⟩; exact hI (Ideal.absNorm_eq_zero_iff.mp hN)
      rw [hemp, Finset.sum_empty]
      refine Finset.sum_eq_zero fun I _ ↦ ?_
      rw [Ideal.absNorm_eq_zero_iff.mp I.2, idealVonMangoldt_bot]
    · let e : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ≃ hfin.toFinset :=
        { toFun := fun I ↦ ⟨I.1, hfin.mem_toFinset.mpr
            ⟨fun h0 ↦ hn (by rw [← I.2, h0, Ideal.absNorm_bot]), I.2⟩⟩
          invFun := fun I ↦ ⟨I.1, (hfin.mem_toFinset.mp I.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.sum_equiv e (fun I ↦ New.Tower.idealVonMangoldt K I.1)
        (fun I ↦ New.Tower.idealVonMangoldt K I.1) (fun _ ↦ rfl)).trans (Finset.sum_coe_sort _ _)
  exact h1.trans (h2.symm ▸ New.Tower.sum_idealVonMangoldt_le_finrank_mul_vonMangoldt K n)

lemma LSeriesSummable_heckeVonMangoldtCoeff (χ : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (heckeVonMangoldtCoeff χ) s := by
  have hvm : Summable (fun n ↦ ‖LSeries.term (fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) s n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  refine Summable.of_norm_bounded (hvm.mul_left (Module.finrank ℚ K : ℝ)) fun n ↦ ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (norm_heckeVonMangoldtCoeff_le χ n) (by positivity)

theorem LSeriesHasSum_hecke_mul_idealVonMangoldt {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (heckeVonMangoldtCoeff χ) s
      ((if χ = 1 then (1 : ℂ) else 0) / (s - 1) - logDeriv (entireLHecke χ) s) := by
  have hsum := LSeriesSummable_heckeVonMangoldtCoeff χ hs
  refine LSeriesHasSum_iff.mpr ⟨hsum, ?_⟩
  have hconv : LSeries.convolution (heckeVonMangoldtCoeff χ) χ.LCoeff =
      LSeries.logMul χ.LCoeff := by
    funext n
    change LSeries.convolution
      (fun m ↦ ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = m},
        χ.coeff I.1 * (New.Tower.idealVonMangoldt K I.1 : ℂ))
      (fun m ↦ ∑' J : {J : Ideal (𝓞 K) // Ideal.absNorm J = m}, χ.coeff J.1) n =
      LSeries.logMul χ.LCoeff n
    rw [convolution_idealSum (f := fun I ↦ χ.coeff I * (New.Tower.idealVonMangoldt K I : ℂ))
      (g := χ.coeff) (by simp [HeckeCharacter.coeff_bot]) χ.coeff_bot n,
      LSeries.logMul, HeckeCharacter.LCoeff]
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, Complex.log_zero, zero_mul]
      refine (tsum_congr fun A ↦ ?_).trans tsum_zero
      have hA : A.1 = ⊥ := Ideal.absNorm_eq_zero_iff.mp A.2
      refine (tsum_congr fun p ↦ ?_).trans tsum_zero
      rcases Ideal.mul_eq_bot.mp (p.2.trans hA) with h1 | h2
      · rw [h1, HeckeCharacter.coeff_bot, zero_mul, zero_mul]
      · rw [h2, HeckeCharacter.coeff_bot, mul_zero]
    · have : Finite {A : Ideal (𝓞 K) // Ideal.absNorm A = n} :=
        Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
      let _ : Fintype {A : Ideal (𝓞 K) // Ideal.absNorm A = n} := Fintype.ofFinite _
      rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hA : A.1 ≠ ⊥ := fun h0 ↦ hn (by rw [← A.2, h0, Ideal.absNorm_bot])
      let e := idealFactorEquivDivisors hA
      have hfinP : Finite {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} :=
        Finite.of_equiv _ e.symm
      let _ : Fintype {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} := Fintype.ofFinite _
      let e' : {p : Ideal (𝓞 K) × Ideal (𝓞 K) // p.1 * p.2 = A.1} ≃ idealDivisorsFinset hA :=
        (Equiv.subtypeEquiv (Equiv.prodComm _ _) fun p ↦ by simp [mul_comm]).trans e
      rw [tsum_fintype, Fintype.sum_equiv e' _ (fun D ↦ χ.coeff A.1 * (New.Tower.idealVonMangoldt K D.1 : ℂ))
        fun p ↦ by
          have : χ.coeff p.1.1 * (New.Tower.idealVonMangoldt K p.1.1 : ℂ) * χ.coeff p.1.2 =
              χ.coeff (p.1.1 * p.1.2) * (New.Tower.idealVonMangoldt K p.1.1 : ℂ) := by
            rw [χ.coeff_mul]; ring
          rw [this, p.2]; rfl,
        Finset.sum_coe_sort (idealDivisorsFinset hA)
          (fun D ↦ χ.coeff A.1 * (New.Tower.idealVonMangoldt K D : ℂ)),
        ← Finset.mul_sum, sum_idealDivisors_idealVonMangoldt hA, A.2, mul_comm]
  have hderiv : deriv χ.LFunction s = -LSeries (LSeries.logMul χ.LCoeff) s := by
    have habs : LSeries.abscissaOfAbsConv χ.LCoeff < s.re :=
      χ.abscissaOfAbsConv_LCoeff_le.trans_lt (by exact_mod_cast hs)
    exact LSeries_deriv habs
  have hmul := LSeries_convolution' hsum (χ.LSeriesSummable_LCoeff hs)
  rw [hconv] at hmul
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero hs
  have hseries : LSeries (heckeVonMangoldtCoeff χ) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [GroundTheory.Global.HeckeCharacter.LFunction] at hL_ne
    rw [hderiv, neg_neg, hmul, GroundTheory.Global.HeckeCharacter.LFunction,
      mul_div_cancel_right₀ _ hL_ne]
  have hhp : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hcont_eq : χ.continuedLFunction =ᶠ[𝓝 s] χ.LFunction := by
    filter_upwards [hhp] with z hz using χ.continuedLFunction_eq hz
  have hderiv_cont : deriv χ.continuedLFunction s = deriv χ.LFunction s := hcont_eq.deriv_eq
  have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hs
  rw [hseries, ← χ.continuedLFunction_eq hs, ← hderiv_cont, logDeriv_apply]
  by_cases hχ1 : χ = 1
  · subst hχ1
    rw [ite_eq_left rfl]
    have hent_eq : entireLHecke (1 : HeckeCharacter K) =ᶠ[𝓝 s]
        fun z ↦ (z - 1) * (1 : HeckeCharacter K).continuedLFunction z := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      exact entireLHecke_one_of_ne hz
    have hdiff_c : DifferentiableAt ℂ (1 : HeckeCharacter K).continuedLFunction s := by
      have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
          ((1 : HeckeCharacter K).toIdele x : ℂ) =
            ((IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := fun x ↦ by
        simp [HeckeCharacter.toIdele]
      exact (HeckeCharacter.differentiableOn_continuedLFunction_of_forall hτ).differentiableAt
        (by simpa using isOpen_compl_singleton.mem_nhds hs1)
    have hd : deriv (entireLHecke (1 : HeckeCharacter K)) s =
        (1 : HeckeCharacter K).continuedLFunction s +
          (s - 1) * deriv (1 : HeckeCharacter K).continuedLFunction s := by
      rw [hent_eq.deriv_eq]
      simpa [one_mul] using ((hasDerivAt_id' s |>.sub_const 1).fun_mul hdiff_c.hasDerivAt).deriv
    rw [entireLHecke_one_of_ne hs1, hd]
    have hLc_ne : (1 : HeckeCharacter K).continuedLFunction s ≠ 0 := by
      rwa [(1 : HeckeCharacter K).continuedLFunction_eq hs]
    field_simp [sub_ne_zero.mpr hs1, hLc_ne]
    ring
  · rw [ite_eq_right hχ1, entireLHecke_of_ne_one hχ1, zero_div, zero_sub, neg_div]

/-! ### Section 5: 3-4-1 inequality and zero-free region for `entireLHecke` -/

private lemma one_le_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 1 ≤ f i) : 1 ≤ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **3-4-1 Euler product inequality** for Hecke L-functions (handles possibly imprimitive `χ ^ 2`). -/
theorem norm_LFunction_product_ge_one (χ : HeckeCharacter K) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖(1 : HeckeCharacter K).LFunction σ‖ ^ 3 *
        ‖χ.LFunction (σ + t * I)‖ ^ 4 *
        ‖(χ ^ 2).LFunction (σ + 2 * t * I)‖ := by
  have h1 : 1 < (σ : ℂ).re := by simpa using hσ
  have h2 : 1 < (σ + (t : ℂ) * I).re := by simp [hσ]
  have h3 : 1 < (σ + 2 * (t : ℂ) * I).re := by simp [hσ]
  have hp1 := ((1 : HeckeCharacter K).LFunction_hasProd_all h1).norm.pow 3
  have hp2 := (χ.LFunction_hasProd_all h2).norm.pow 4
  have hp3 := ((χ ^ 2).LFunction_hasProd_all h3).norm
  have hprod := (hp1.mul hp2).mul hp3
  refine ge_of_tendsto hprod (Filter.Eventually.of_forall fun S ↦ ?_)
  refine one_le_finset_prod S _ fun v _ ↦ ?_
  set r : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)
  have hv_gt : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    have h1' : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
    have h2' : Ideal.absNorm v.asIdeal ≠ 1 := (Ideal.absNorm_eq_one_iff).not.mpr v.isPrime.ne_top
    exact_mod_cast (show 1 < Ideal.absNorm v.asIdeal by omega)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans hv_gt) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hv_gt (by linarith)
  have hcpow1 : ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))) = (r : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      Complex.ofReal_cpow (zero_le_one.trans hv_gt.le)]
  have h1fac : ‖(1 - (1 : HeckeCharacter K).coeff v.asIdeal *
      (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹‖ = (1 - r)⁻¹ := by
    rw [HeckeCharacter.coeff_one v.ne_bot, one_mul, hcpow1, norm_inv,
      show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_lt1)]
  by_cases hdv : v.asIdeal ∣ χ.conductor
  · rw [χ.coeff_asIdeal_of_dvd hdv, zero_mul, sub_zero, inv_one, norm_one, one_pow, mul_one, h1fac]
    have h3_ge : (1 + r)⁻¹ ≤ ‖(1 - (χ ^ 2).coeff v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I)))⁻¹‖ := by
      rw [norm_inv]
      have hle : ‖1 - (χ ^ 2).coeff v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I))‖ ≤ 1 + r := by
        have hcp : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I))‖ = r := by
          rw [← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hv_gt)]
          simp [r]
        calc ‖1 - (χ ^ 2).coeff v.asIdeal *
                (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I))‖
            ≤ ‖(1 : ℂ)‖ + ‖(χ ^ 2).coeff v.asIdeal *
                (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I))‖ := norm_sub_le _ _
          _ ≤ 1 + 1 * r := by
              rw [norm_one, norm_mul, hcp]
              gcongr
              exact (χ ^ 2).norm_coeff_le v.asIdeal
          _ = 1 + r := by ring
      have hpos : 0 < ‖1 - (χ ^ 2).coeff v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I))‖ := by
        have hlt : ‖(χ ^ 2).coeff v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I))‖ < 1 := by
          have hre : (-(σ + 2 * (t : ℂ) * I)).re = -σ := by simp
          rw [norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hv_gt), hre]
          exact (mul_le_of_le_one_left hr_pos.le ((χ ^ 2).norm_coeff_le _)).trans_lt hr_lt1
        exact norm_pos_iff.mpr (IsUnit.one_sub_of_norm_lt_one hlt).ne_zero
      exact inv_anti₀ hpos hle
    calc (1 : ℝ) ≤ (1 - r)⁻¹ ^ 3 * (1 + r)⁻¹ := by
          rw [inv_pow, ← mul_inv,
            one_le_inv₀ (mul_pos (pow_pos (sub_pos.mpr hr_lt1) 3) (by linarith))]
          nlinarith [sq_nonneg r, sq_nonneg (1 - r)]
      _ ≤ (1 - r)⁻¹ ^ 3 * ‖(1 - (χ ^ 2).coeff v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I)))⁻¹‖ := by gcongr
  · have hdv2 : ¬ v.asIdeal ∣ (χ ^ 2).conductor := by
      rw [HeckeCharacter.not_dvd_conductor_iff] at hdv ⊢
      intro a ha
      rw [MonoidHom.mem_ker]
      have h1' : χ.localComponent v a = 1 := hdv ha
      change χ.toIdele (GroundTheory.Global.IdeleGroup.finiteEmbedding v a) ^ 2 = 1
      rw [← HeckeCharacter.localComponent_apply, h1', one_pow]
    have hsq_coeff : (χ ^ 2).coeff v.asIdeal = χ.coeff v.asIdeal ^ 2 := by
      rw [χ.coeff_asIdeal_of_not_dvd hdv, (χ ^ 2).coeff_asIdeal_of_not_dvd hdv2]
      obtain ⟨ϖ, hϖ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
      rw [χ.idealCharacter_primeIdealUnit hdv hϖ, (χ ^ 2).idealCharacter_primeIdealUnit hdv2 hϖ,
        ← Circle.coe_pow]
      rfl
    let u : ℂ := χ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(t : ℂ) * I)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_mul, χ.coeff_asIdeal_of_not_dvd hdv, Circle.norm_coe, one_mul,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hv_gt)]
      simp
    have hfac2 : χ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + (t : ℂ) * I)) =
        (r : ℂ) * u := by
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hv_gt).ne'
      rw [show -(σ + (t : ℂ) * I) = -(σ : ℂ) + (-(t : ℂ) * I) by ring,
        Complex.cpow_add _ _ hne, hcpow1]
      dsimp only [u]; ring
    have hfac3 : (χ ^ 2).coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ + 2 * (t : ℂ) * I)) =
        (r : ℂ) * u ^ 2 := by
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hv_gt).ne'
      rw [hsq_coeff,
        show -(σ + 2 * (t : ℂ) * I) = -(σ : ℂ) + (-(t : ℂ) * I) + (-(t : ℂ) * I) by ring,
        Complex.cpow_add _ _ hne, Complex.cpow_add _ _ hne, hcpow1]
      dsimp only [u]; ring
    rw [h1fac, hfac2, hfac3]
    have hlog_eq (w : ℂ) (hw : ‖w‖ < 1) :
        HasSum (fun k : ℕ ↦ (w ^ (k + 1) / (k + 1 : ℂ)).re) (Real.log ‖(1 - w)⁻¹‖) := by
      have hhs := Complex.hasSum_taylorSeries_neg_log hw
      have hre := Complex.hasSum_re hhs
      have hval : (-Complex.log (1 - w)).re = Real.log ‖(1 - w)⁻¹‖ := by
        rw [neg_re, Complex.log_re, norm_inv, Real.log_inv]
      rw [hval] at hre
      have hshift : HasSum (fun k : ℕ ↦ ((w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re))
          (Real.log ‖(1 - w)⁻¹‖) := by
        have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (w ^ n / (n : ℂ)).re) 1).mpr hre
        simpa [Finset.sum_range_one] using h1
      simpa [Nat.cast_add, Nat.cast_one] using hshift
    have hr1 : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_pos hr_pos] using hr_lt1
    have hru1 : ‖(r : ℂ) * u‖ < 1 := by rw [norm_mul, hu_norm, mul_one]; exact hr1
    have hru2 : ‖(r : ℂ) * u ^ 2‖ < 1 := by
      rw [norm_mul, norm_pow, hu_norm, one_pow, mul_one]; exact hr1
    have hS1 := (hlog_eq (r : ℂ) hr1).mul_left 3
    have hS2 := (hlog_eq ((r : ℂ) * u) hru1).mul_left 4
    have hS3 := hlog_eq ((r : ℂ) * u ^ 2) hru2
    have hS := (hS1.add hS2).add hS3
    have hnonneg : 0 ≤ 3 * Real.log ‖(1 - (r : ℂ))⁻¹‖ + 4 * Real.log ‖(1 - (r : ℂ) * u)⁻¹‖ +
        Real.log ‖(1 - (r : ℂ) * u ^ 2)⁻¹‖ := by
      refine hS.nonneg fun k ↦ ?_
      set m := k + 1
      have hm_pos : (0 : ℝ) < m := by positivity
      have hre_div (z : ℂ) : (z / (m : ℂ)).re = z.re / m := by
        rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
      have hrm : ((r : ℂ) ^ m).re = r ^ m := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hrum : (((r : ℂ) * u) ^ m).re = r ^ m * (u ^ m).re := by
        rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hru2m : (((r : ℂ) * u ^ 2) ^ m).re = r ^ m * (u ^ (2 * m)).re := by
        rw [mul_pow, ← pow_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      have hsq_u : (u ^ (2 * m)).re = 2 * (u ^ m).re ^ 2 - 1 := by
        have hnorm_um : (u ^ m).re ^ 2 + (u ^ m).im ^ 2 = 1 := by
          have h1 : ‖u ^ m‖ ^ 2 = 1 := by rw [norm_pow, hu_norm, one_pow, one_pow]
          rwa [Complex.sq_norm, normSq_apply, ← sq, ← sq] at h1
        rw [show 2 * m = m + m by ring, pow_add, mul_re]
        nlinarith
      simp only [show ((k : ℂ) + 1) = (m : ℂ) by push_cast [m]; rfl, hre_div, hrm, hrum, hru2m,
        hsq_u]
      have : 3 * (r ^ m / m) + 4 * (r ^ m * (u ^ m).re / m) +
          r ^ m * (2 * (u ^ m).re ^ 2 - 1) / m =
          2 * (r ^ m / m) * (1 + (u ^ m).re) ^ 2 := by ring
      rw [this]
      positivity
    have h1r_norm : ‖(1 - (r : ℂ))⁻¹‖ = (1 - r)⁻¹ := by
      rw [norm_inv, show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_lt1)]
    have hpos1 : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr_lt1)
    have hpos2 : 0 < ‖(1 - (r : ℂ) * u)⁻¹‖ :=
      norm_pos_iff.mpr (inv_ne_zero (IsUnit.one_sub_of_norm_lt_one hru1).ne_zero)
    have hpos3 : 0 < ‖(1 - (r : ℂ) * u ^ 2)⁻¹‖ :=
      norm_pos_iff.mpr (inv_ne_zero (IsUnit.one_sub_of_norm_lt_one hru2).ne_zero)
    have hexp := Real.exp_le_exp.mpr hnonneg
    rw [Real.exp_zero, Real.exp_add, Real.exp_add,
      show 3 * Real.log ‖(1 - (r : ℂ))⁻¹‖ = ((3 : ℕ) : ℝ) * Real.log (1 - r)⁻¹ by
        rw [h1r_norm]; norm_num,
      show 4 * Real.log ‖(1 - (r : ℂ) * u)⁻¹‖ = ((4 : ℕ) : ℝ) * Real.log ‖(1 - (r : ℂ) * u)⁻¹‖ by
        norm_num,
      Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hpos1, Real.exp_log hpos2,
      Real.exp_log hpos3] at hexp
    exact hexp

lemma eventually_le_norm_regularLHecke {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) (hne : entireLHecke χ 1 ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s : ℂ, ‖s - 1‖ ≤ r → r ≤ ‖regularLHecke χ s‖ := by
  have h_pos : 0 < ‖regularLHecke χ 1‖ := by
    unfold regularLHecke
    split_ifs
    · rw [norm_div]
      exact div_pos (norm_pos_iff.mpr hne) (by norm_num)
    · simpa using norm_pos_iff.mpr hne
  have h_near : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), ‖regularLHecke χ 1‖ / 2 ≤ ‖regularLHecke χ s‖ :=
    (differentiableAt_regularLHecke hχ (by norm_num)).continuousAt.norm.eventually_const_le
      (half_lt_self h_pos)
  filter_upwards [eventually_le_nhds (half_pos h_pos), eventually_closedBall_subset h_near]
    with r hr h_ball s hs using hr.trans (h_ball (mem_closedBall_iff_norm.mpr hs))

/-- **Uniform zero-free region and `logDeriv` bound for all finite-order Hecke characters on `K`.** -/
theorem exists_norm_logDeriv_entireLHecke_le (K : Type) [Field K] [NumberField K] :
    ∃ L₁ : ℝ, 10 ^ 10 ≤ L₁ ∧ ∀ (χ : HeckeCharacter K), IsFiniteOrderHecke χ →
      ∀ {s : ℂ} {l : ℝ}, L₁ ≤ l → (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp l →
        (χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularLHecke χ z‖) →
        1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        entireLHecke χ s ≠ 0 ∧ ‖logDeriv (entireLHecke χ) s‖ ≤ 2 * l ^ 25 := by
  obtain ⟨L₀, hL₀_10, hsq⟩ := exists_norm_regularLHecke_le_sq K
  obtain ⟨C_K, hC_K1, hC_K⟩ := exists_norm_LFunction_le_const_mul K
  let L₁ : ℝ := max L₀ ((2 * C_K) ^ 3 * 4 ^ 5 * 12 ^ 4)
  refine ⟨L₁, hL₀_10.trans (le_max_left _ _), fun χ hχ s l hl hcond h_near h_re h_norm ↦ ?_⟩
  have hl0 : L₀ ≤ l := (le_max_left _ _).trans hl
  have hl10 : (10 ^ 10 : ℝ) ≤ l := hL₀_10.trans hl0
  have hl1 : 1 ≤ l := by linarith
  have hconst_le : (2 * C_K) ^ 3 * 4 ^ 5 * 12 ^ 4 ≤ l ^ 6 :=
    ((le_max_right _ _).trans hl).trans (le_self_pow₀ hl1 (by norm_num : 6 ≠ 0))
  have hlow (v : ℂ) (hv_re : 1 + 1 / l ^ 25 ≤ v.re) (hv_norm : ‖v‖ ≤ 3 / 2 * Real.exp l) :
      12 / l ^ 22 ≤ ‖regularLHecke χ v‖ := by
    by_cases h_far : χ ^ 2 = 1 → 1 / l ≤ ‖v - 1‖
    · let η : ℝ := 1 / l ^ 25
      have hη : 0 < η := by positivity
      have hη_le : η ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hl1) (by positivity)
      let v₂ : ℂ := v + v.im * I
      have hv₂_re : v₂.re = v.re := by simp [v₂]
      have hv₂_norm : ‖v₂‖ ≤ 3 * Real.exp l := by
        have him : ‖(v.im : ℂ) * I‖ ≤ ‖v‖ := by simpa using Complex.abs_im_le_norm v
        linarith [norm_add_le v (v.im * I)]
      have hdist₂ : ‖v - 1‖ ≤ ‖v₂ - 1‖ := by
        have hsq_d : ‖v₂ - 1‖ ^ 2 = ‖v - 1‖ ^ 2 + 3 * v.im ^ 2 := by
          have him₂ : v₂.im = 2 * v.im := by simp [v₂, two_mul]
          simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, hv₂_re, him₂, one_im]
          ring
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg v.im])
      have h341 : 1 ≤ ‖(1 : HeckeCharacter K).LFunction v.re‖ ^ 3 *
          ‖χ.LFunction v‖ ^ 4 * ‖(χ ^ 2).LFunction v₂‖ := by
        have hv_eq : (v.re : ℂ) + (v.im : ℂ) * I = v := Complex.re_add_im v
        have hv₂_eq : (v.re : ℂ) + 2 * (v.im : ℂ) * I = v₂ := by linear_combination hv_eq
        simpa only [hv_eq, hv₂_eq] using
          norm_LFunction_product_ge_one χ (by linarith : 1 < v.re) v.im
      have htriv : ‖(1 : HeckeCharacter K).LFunction v.re‖ ≤ 2 * C_K / η := by
        calc ‖(1 : HeckeCharacter K).LFunction v.re‖
            ≤ C_K * (1 + 1 / η) := hC_K 1 (one_div_pos.mpr hη) (by simp; linarith)
          _ ≤ C_K * (1 / η + 1 / η) := by
              gcongr
              exact one_le_one_div hη hη_le
          _ = 2 * C_K / η := by ring
      have hchar : ‖χ.LFunction v‖ ≤ 4 * l * ‖regularLHecke χ v‖ :=
        norm_LFunction_le_mul_norm_regularLHecke (by linarith) hl1 fun h1 ↦ h_far (by simp [h1])
      have hcond2 : (Ideal.absNorm (χ ^ 2).conductor : ℝ) ≤ Real.exp l := by
        have hdvd : (χ ^ 2).conductor ∣ χ.conductor := by
          rw [← (χ ^ 2).map_idealLevel_le_ker_iff χ.conductor_ne_bot]
          intro x hx
          have h1' : χ.toIdele x = 1 := χ.map_idealLevel_conductor_le_ker hx
          rw [MonoidHom.mem_ker]
          change χ.toIdele x ^ 2 = 1
          rw [h1', one_pow]
        have hle : Ideal.absNorm (χ ^ 2).conductor ≤ Ideal.absNorm χ.conductor :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr χ.conductor_ne_bot))
            (map_dvd Ideal.absNorm hdvd)
        exact (Nat.cast_le.mpr hle).trans hcond
      have hsq_char : ‖(χ ^ 2).LFunction v₂‖ ≤ 4 * l * l ^ 2 := by
        have hfar₂ : χ ^ 2 = 1 → 1 / l ≤ ‖v₂ - 1‖ := fun h1 ↦ (h_far h1).trans hdist₂
        have hre₂ : 1 - 1 / l ≤ v₂.re := by linarith [one_div_pos.mpr (zero_lt_one.trans_le hl1)]
        grw [norm_LFunction_le_mul_norm_regularLHecke (by linarith) hl1 hfar₂,
          hsq (χ ^ 2) (hχ.pow 2) hl0 hcond2 hre₂ hv₂_norm]
      have hprod_le : η ^ 3 ≤ (2 * C_K) ^ 3 * 4 ^ 5 * l ^ 7 * ‖regularLHecke χ v‖ ^ 4 := by
        calc η ^ 3 ≤ η ^ 3 * ((2 * C_K / η) ^ 3 * (4 * l * ‖regularLHecke χ v‖) ^ 4 *
                (4 * l * l ^ 2)) := by
              grw [← htriv, ← hchar, ← hsq_char, ← h341, mul_one]
          _ = (2 * C_K) ^ 3 * 4 ^ 5 * l ^ 7 * ‖regularLHecke χ v‖ ^ 4 := by
              field_simp [hη.ne']
      have hmul : (2 * C_K) ^ 3 * 4 ^ 5 * l ^ 7 * (12 / l ^ 22) ^ 4 ≤
          (2 * C_K) ^ 3 * 4 ^ 5 * l ^ 7 * ‖regularLHecke χ v‖ ^ 4 := by
        calc (2 * C_K) ^ 3 * 4 ^ 5 * l ^ 7 * (12 / l ^ 22) ^ 4
            = ((2 * C_K) ^ 3 * 4 ^ 5 * 12 ^ 4) / l ^ 81 := by
              field_simp [show l ≠ 0 by linarith]
          _ ≤ l ^ 6 / l ^ 81 := by gcongr
          _ = η ^ 3 := by dsimp only [η]; field_simp [show l ≠ 0 by linarith]
          _ ≤ _ := hprod_le
      exact le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg _)
        (le_of_mul_le_mul_left hmul (by positivity))
    · push Not at h_far
      obtain ⟨h2, hclose⟩ := h_far
      calc 12 / l ^ 22 ≤ l / l ^ 2 := by gcongr <;> linarith
        _ = 1 / l := by field_simp [show l ≠ 0 by linarith]
        _ ≤ ‖regularLHecke χ v‖ := h_near h2 v hclose.le
  have exp_ge : l + 1 ≤ Real.exp l := Real.add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let η : ℝ := 1 / l ^ 25
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / l ^ 25 ≤ 1 / l ^ 2 := by gcongr; linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have bounds (z : ℂ) (hz : z ∈ closedBall s (2 * η)) :
      1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * Real.exp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using Complex.abs_re_le_norm (z - s)
    exact ⟨by linarith [(abs_le.mp (h_dist.trans hz)).1], by linarith [norm_le_norm_sub_add z s]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall s (2 * η)) : ‖deriv (regularLHecke χ) z‖ ≤ 2 * l ^ 3 :=
    norm_deriv_regularLHecke_le hsq hL₀_10 hχ hl0 hcond (bounds z hz).1 (bounds z hz).2
  have hs_mem : s ∈ closedBall s (2 * η) := mem_closedBall_self (by positivity)
  let v : ℂ := s + (2 * η : ℝ)
  have dist_v : ‖v - s‖ = 2 * η := by simp [v, hη_pos.le]
  have re_v : v.re = s.re + 2 * η := by simp [v]
  have change_le : ‖regularLHecke χ v - regularLHecke χ s‖ ≤ 4 / l ^ 22 := calc
    _ ≤ 2 * l ^ 3 * ‖v - s‖ :=
      (convex_closedBall s (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularLHecke hχ (by linarith [(bounds z hz).1]))
        deriv_le hs_mem (mem_closedBall_iff_norm.mpr dist_v.le)
    _ = 4 / l ^ 22 := by rw [dist_v]; dsimp only [η]; field_simp [show l ≠ 0 by linarith]; ring
  have large_v : 12 / l ^ 22 ≤ ‖regularLHecke χ v‖ :=
    hlow v (by dsimp only [η] at re_v; linarith)
      (by have : ‖v‖ ≤ ‖v - s‖ + ‖s‖ := norm_le_norm_sub_add v s; linarith)
  have large_s : 8 / l ^ 22 ≤ ‖regularLHecke χ s‖ := by
    have h8 : 8 / l ^ 22 = 12 / l ^ 22 - 4 / l ^ 22 := by ring
    linarith [norm_sub_norm_le (regularLHecke χ v) (regularLHecke χ s)]
  have hreg_ne : regularLHecke χ s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) large_s)
  have hreg_logd : ‖logDeriv (regularLHecke χ) s‖ ≤ l ^ 25 := calc
    ‖logDeriv (regularLHecke χ) s‖ ≤ 2 * l ^ 3 / (8 / l ^ 22) := by
      grw [logDeriv_apply, norm_div, deriv_le s hs_mem, ← large_s]
    _ = l ^ 25 / 4 := by field_simp [show l ≠ 0 by linarith]; ring
    _ ≤ l ^ 25 := div_le_self (by positivity) (by norm_num)
  have two_le : 2 ≤ l ^ 25 := by linarith [le_self_pow₀ hl1 (by norm_num : 25 ≠ 0)]
  let u (z : ℂ) : ℂ := if χ = 1 then z + 2 else 1
  have h_eq : regularLHecke χ = entireLHecke χ / u := by
    ext z; by_cases hχ1 : χ = 1 <;> simp [regularLHecke, u, hχ1]
  obtain ⟨h_entire, hu⟩ : entireLHecke χ s ≠ 0 ∧ u s ≠ 0 := by
    rwa [h_eq, Pi.div_apply, div_ne_zero_iff] at hreg_ne
  have u_diff : DifferentiableAt ℂ u s := by
    by_cases hχ1 : χ = 1 <;> simp [u, hχ1]
  have h_split : logDeriv (entireLHecke χ) s = logDeriv (regularLHecke χ) s + logDeriv u s := by
    have h_div := logDeriv_div s h_entire hu (analyticAt_entireLHecke hχ s).differentiableAt u_diff
    rw [h_eq, h_div, sub_add_cancel]
  have u_bound : ‖logDeriv u s‖ ≤ 2 := by
    have hs2_norm : (1 / 2 : ℝ) ≤ ‖s + 2‖ := by
      have : (5 / 2 : ℝ) ≤ (s + 2).re := by
        simp; linarith [one_div_le_one_div_of_le two_pos two_le]
      exact (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2).trans (this.trans (Complex.re_le_norm _))
    by_cases hχ1 : χ = 1
    · have hlu : logDeriv u s = (s + 2)⁻¹ := by
        have h1 : u = fun z ↦ z + 2 := funext fun z ↦ by simp [u, hχ1]
        rw [h1, logDeriv_apply, ((hasDerivAt_id' s).add_const 2).deriv, one_div]
      rw [hlu, norm_inv]
      exact (inv_le_comm₀ (by linarith) two_pos).mpr (by norm_num; exact hs2_norm)
    · have h1 : u = fun _ ↦ (1 : ℂ) := funext fun z ↦ by simp [u, hχ1]
      rw [h1, logDeriv_const, Pi.zero_apply, norm_zero]
      norm_num
  refine ⟨h_entire, ?_⟩
  rw [h_split]
  linarith [norm_add_le (logDeriv (regularLHecke χ) s) (logDeriv u s)]

/-- **Fixed-character zero-free region** for any finite-order Hecke character `χ` on `K`. -/
theorem eventually_norm_logDeriv_entireLHecke_le {χ : HeckeCharacter K}
    (hχ : IsFiniteOrderHecke χ) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
      entireLHecke χ s ≠ 0 ∧ ‖logDeriv (entireLHecke χ) s‖ ≤ 2 * l ^ 25 := by
  obtain ⟨L₁, -, hL₁⟩ := exists_norm_logDeriv_entireLHecke_le K
  have hinv : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  by_cases hsq : χ ^ 2 = 1
  · filter_upwards [eventually_ge_atTop L₁,
      eventually_ge_atTop (Ideal.absNorm χ.conductor : ℝ),
      hinv.eventually (eventually_le_norm_regularLHecke hχ
        (entireLHecke_one_ne_zero_of_sq_eq_one hsq))] with l hl hcond hnear s hre hnorm
    exact hL₁ χ hχ hl (by linarith [Real.add_one_le_exp l]) (fun _ ↦ hnear) hre hnorm
  · filter_upwards [eventually_ge_atTop L₁,
      eventually_ge_atTop (Ideal.absNorm χ.conductor : ℝ)] with l hl hcond s hre hnorm
    exact hL₁ χ hχ hl (by linarith [Real.add_one_le_exp l]) (fun h ↦ absurd h hsq) hre hnorm

end New.General
