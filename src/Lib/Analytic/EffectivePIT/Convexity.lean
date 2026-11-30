module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.EulerProduct.ExpLog
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Growth
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Convexity and Euler-product bounds for Dedekind zeta functions

This module establishes degree-only Euler-product bounds on `Re s > 1` and a uniform
Phragmén–Lindelöf convexity bound on the half-plane `Re s ≥ -1/2` for the pole-cleared
Dedekind zeta function `entireDedekindZeta K s = (s - 1) * dedekindZetaC K s`.

All explicit constants depend only on `[K : ℚ]` and `|discr K|` (never on the class number
or regulator).
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace IsDedekindDomain Set
  TauCeti TauCeti.LFunctions
open scoped NumberField Topology ComplexConjugate Real

namespace Lib.EffectivePIT

variable (K : Type*) [Field K] [NumberField K]

/-! ### The pole-cleared Dedekind zeta function -/

/-- The entire completion of `(s - 1) * ζ_K(s)`, taking the value `dedekindZeta_residue K` at
`s = 1`. -/
def entireDedekindZeta : ℂ → ℂ :=
  Function.update (fun s ↦ (s - 1) * dedekindZetaC K s) 1 (dedekindZeta_residue K : ℂ)

/-- The regularized Dedekind zeta function `(s - 1) ζ_K(s) / (s + 2)`, analytic on `Re s > -2`
and bounded by `ζ_K(3/2)` on `Re s ≥ 3/2`. -/
def regularDedekindZeta (s : ℂ) : ℂ :=
  entireDedekindZeta K s / (s + 2)

variable {K}

theorem entireDedekindZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    entireDedekindZeta K s = (s - 1) * dedekindZetaC K s :=
  Function.update_of_ne hs _ _

@[simp]
theorem entireDedekindZeta_one :
    entireDedekindZeta K 1 = (dedekindZeta_residue K : ℂ) :=
  Function.update_self 1 _ _

theorem entireDedekindZeta_one_ne_zero : entireDedekindZeta K 1 ≠ 0 := by
  rw [entireDedekindZeta_one]
  exact ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)

theorem entireDedekindZeta_eq_mul_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    entireDedekindZeta K s = (s - 1) * dedekindZeta K s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [entireDedekindZeta_of_ne_one hs1, dedekindZetaC_eq_dedekindZeta K hs]

@[fun_prop]
theorem differentiable_entireDedekindZeta : Differentiable ℂ (entireDedekindZeta K) := by
  have hdiff : DifferentiableOn ℂ (entireDedekindZeta K) (univ \ {1}) := by
    intro s hs
    have hs1 : s ≠ 1 := Set.mem_compl_singleton_iff.mp (by simpa using hs)
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (z - 1) * dedekindZetaC K z) s :=
      (differentiableAt_id.sub_const 1).mul (analyticAt_dedekindZetaC K hs1).differentiableAt
    have heq : entireDedekindZeta K =ᶠ[𝓝 s] fun z ↦ (z - 1) * dedekindZetaC K z := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      exact entireDedekindZeta_of_ne_one hz
    exact (h1.congr_of_eventuallyEq heq).differentiableWithinAt
  have hcont : ContinuousAt (entireDedekindZeta K) 1 := by
    rw [continuousAt_iff_punctured_nhds, entireDedekindZeta_one]
    refine (tendsto_sub_one_mul_dedekindZetaC K).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (entireDedekindZeta_of_ne_one hs).symm
  exact differentiableOn_univ.mp <|
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp
      ⟨hdiff, hcont⟩

@[fun_prop]
theorem analyticAt_entireDedekindZeta (s : ℂ) : AnalyticAt ℂ (entireDedekindZeta K) s :=
  (differentiable_entireDedekindZeta (K := K)).analyticAt s

theorem analyticOnNhd_entireDedekindZeta (S : Set ℂ) :
    AnalyticOnNhd ℂ (entireDedekindZeta K) S :=
  fun s _ ↦ analyticAt_entireDedekindZeta s

theorem entireDedekindZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    entireDedekindZeta K s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1
    exact entireDedekindZeta_one_ne_zero
  · rw [entireDedekindZeta_of_ne_one hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (dedekindZetaC_ne_zero_of_one_le_re K hs hs1)

theorem entireDedekindZeta_eq_zero_iff {s : ℂ} (hs : s ≠ 1) :
    entireDedekindZeta K s = 0 ↔ dedekindZetaC K s = 0 := by
  rw [entireDedekindZeta_of_ne_one hs, mul_eq_zero]
  simp [sub_ne_zero.mpr hs]

theorem entireDedekindZeta_conj (s : ℂ) :
    entireDedekindZeta K (conj s) = conj (entireDedekindZeta K s) := by
  have hoff : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      entireDedekindZeta K (conj z) = conj (entireDedekindZeta K z) := by
    intro z hz0 hz1
    have hcz0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
    have hcz1 : conj z ≠ 1 := fun h ↦ hz1 <| by
      simpa using congrArg (starRingEnd ℂ) h
    have hD := ofReal_cpow_conj (r := ((discr K).natAbs : ℝ)) (by positivity) (-z / 2)
    rw [ofReal_natCast, map_div₀, map_neg, map_ofNat] at hD
    rw [entireDedekindZeta_of_ne_one hcz1, entireDedekindZeta_of_ne_one hz1,
      dedekindZetaC_eq_mul_completedDedekindZeta K hcz0 hcz1,
      dedekindZetaC_eq_mul_completedDedekindZeta K hz0 hz1]
    simp only [Int.abs_eq_natAbs, Int.cast_natCast, completedDedekindZeta_conj, Gammaℝ_conj,
      Gammaℂ_conj, hD, map_mul, map_sub, map_one, map_pow, map_inv₀]
  by_cases hs1 : s = 1
  · subst hs1
    simp [entireDedekindZeta_one]
  by_cases hs0 : s = 0
  · subst hs0
    have hcont1 : Tendsto (fun z : ℂ ↦ entireDedekindZeta K (conj z)) (𝓝[≠] 0)
        (𝓝 (entireDedekindZeta K (conj 0))) :=
      (((differentiable_entireDedekindZeta (K := K)).continuous.comp
        continuous_conj).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hcont2 : Tendsto (fun z : ℂ ↦ conj (entireDedekindZeta K z)) (𝓝[≠] 0)
        (𝓝 (conj (entireDedekindZeta K 0))) :=
      ((continuous_conj.comp
        (differentiable_entireDedekindZeta (K := K)).continuous).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have heq : (fun z : ℂ ↦ entireDedekindZeta K (conj z)) =ᶠ[𝓝[≠] 0]
        fun z : ℂ ↦ conj (entireDedekindZeta K z) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1))] with z hz0 hz1
      exact hoff z hz0 hz1
    exact tendsto_nhds_unique (hcont1.congr' heq) hcont2
  · exact hoff s hs0 hs1

theorem logDeriv_entireDedekindZeta_eq {s : ℂ} (hs : s ≠ 1) (hζ : dedekindZetaC K s ≠ 0) :
    logDeriv (entireDedekindZeta K) s = (s - 1)⁻¹ + logDeriv (dedekindZetaC K) s := by
  have heq : entireDedekindZeta K =ᶠ[𝓝 s] fun z ↦ (z - 1) * dedekindZetaC K z := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact entireDedekindZeta_of_ne_one hz
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s := differentiableAt_id.sub_const 1
  have hd2 : DifferentiableAt ℂ (dedekindZetaC K) s := (analyticAt_dedekindZetaC K hs).differentiableAt
  rw [logDeriv_fun_mul (f := fun z : ℂ ↦ z - 1) (g := dedekindZetaC K) (x := s)
    (sub_ne_zero.mpr hs) hζ hd1 hd2, logDeriv_apply]
  have hd : deriv (fun z : ℂ ↦ z - 1) s = 1 := by simp
  rw [hd, one_div]

theorem analyticOrderNatAt_entireDedekindZeta_eq {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt (entireDedekindZeta K) s = analyticOrderNatAt (dedekindZetaC K) s := by
  have heq : entireDedekindZeta K =ᶠ[𝓝 s] fun z ↦ (z - 1) * dedekindZetaC K z := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact entireDedekindZeta_of_ne_one hz
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) s := analyticAt_id.sub analyticAt_const
  have h2 : AnalyticAt ℂ (dedekindZetaC K) s := analyticAt_dedekindZetaC K hs
  have hord1 : analyticOrderAt (fun z : ℂ ↦ z - 1) s = 0 :=
    h1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs)
  have hord : analyticOrderAt (entireDedekindZeta K) s = analyticOrderAt (dedekindZetaC K) s := by
    rw [analyticOrderAt_congr heq]
    simpa [smul_eq_mul, hord1] using analyticOrderAt_fun_smul h1 h2
  simp only [analyticOrderNatAt, hord]

/-! ### Degree-only Euler-product bounds on `Re s > 1` -/

/-- Explicit upper bound `∑' n : ℕ, n ^ (-σ) ≤ 1 + 1 / (σ - 1)` for `σ > 1`. -/
theorem tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let g : ℝ → ℝ := fun x ↦ -(x ^ (1 - σ)) / (σ - 1)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (x ^ (-σ)) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - σ)) ((1 - σ) * x ^ ((1 - σ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have h2 : HasDerivAt g (-((1 - σ) * x ^ ((1 - σ) - 1)) / (σ - 1)) x :=
      (h1.neg).div_const (σ - 1)
    convert h2 using 1
    have hsub : (1 - σ) - 1 = -σ := by ring
    rw [hsub]
    field_simp [hσ1.ne']
    ring
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) ^ (-σ) ≤ g (k + 1) - g k := fun k hk ↦ by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hlt : (k : ℝ) < (k : ℝ) + 1 := by linarith
    have hcont : ContinuousOn g (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := fun x hx ↦
      (hderiv x (hkpos.trans_le hx.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt g (x ^ (-σ)) x := fun x hx ↦
      hderiv x (hkpos.trans hx.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ x ^ (-σ)) hlt hcont hdiff
    have hdiff1 : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
    rw [hdiff1, div_one] at hslope
    rw [← hslope]
    push_cast
    exact Real.rpow_le_rpow_of_nonpos (hkpos.trans hc.1) hc.2.le (by linarith)
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun M ↦ ?_
  rcases M with _ | M
  · simp; positivity
  rcases M with _ | M
  · simp [Real.zero_rpow (show -σ ≠ 0 by linarith)]; positivity
  · have hsplit : ∑ n ∈ Finset.range (M + 2), (n : ℝ) ^ (-σ) =
        1 + ∑ j ∈ Finset.range M, ((j + 2 : ℕ) : ℝ) ^ (-σ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, Real.zero_rpow (show -σ ≠ 0 by linarith), add_zero, zero_add,
        Nat.cast_one, Real.one_rpow, Nat.add_assoc]
      rw [add_comm]
    rw [hsplit]
    have htele : ∑ j ∈ Finset.range M, ((j + 2 : ℕ) : ℝ) ^ (-σ) ≤
        ∑ j ∈ Finset.range M, (g ((j + 1 : ℕ) + 1) - g (j + 1 : ℕ)) :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa [Nat.add_assoc] using hstep (j + 1) (Nat.succ_le_succ (Nat.zero_le j))
    have hsum_sub : ∑ j ∈ Finset.range M, (g ((j + 1 : ℕ) + 1) - g (j + 1 : ℕ)) =
        g (M + 1) - g 1 := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        Finset.sum_range_sub (fun j : ℕ ↦ g ((j : ℝ) + 1)) M
    have hg_le : g (M + 1) - g 1 ≤ 1 / (σ - 1) := by
      dsimp only [g]
      rw [Real.one_rpow]
      have hnonneg : 0 ≤ ((M : ℝ) + 1) ^ (1 - σ) / (σ - 1) := by positivity
      linarith [show -(((M : ℝ) + 1) ^ (1 - σ)) / (σ - 1) - -(1 : ℝ) / (σ - 1) =
        1 / (σ - 1) - ((M : ℝ) + 1) ^ (1 - σ) / (σ - 1) by ring]
    linarith

/-- For real `σ > 1`, `exp (∑' p : Nat.Primes, -log (1 - p ^ (-σ))) = ∑' n : ℕ, n ^ (-σ)`. -/
private theorem exp_tsum_primes_neg_log_one_sub {σ : ℝ} (hσ : 1 < σ) :
    Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ))) =
      ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n ↦ (n : ℂ) ^ (-(σ : ℂ))
      map_zero' := by
        rw [Nat.cast_zero, zero_cpow]
        exact neg_ne_zero.mpr (ofReal_ne_zero.mpr (by linarith))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        rw [Nat.cast_mul, ← ofReal_natCast, Complex.ofReal_mul_cpow (Nat.cast_nonneg a)] }
  have hfnorm : ∀ n : ℕ, ‖f n‖ = (n : ℝ) ^ (-σ) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, Real.zero_rpow (show -σ ≠ 0 by linarith),
        Complex.zero_cpow (neg_ne_zero.mpr (ofReal_ne_zero.mpr (by linarith)))]
    · dsimp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn), neg_re, ofReal_re]
  have hsum : Summable fun n ↦ ‖f n‖ := by
    simp_rw [hfnorm]
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hEP := EulerProduct.exp_tsum_primes_log_eq_tsum hsum
  have hLHS : ∑' p : Nat.Primes, -Complex.log (1 - f p) =
      ((∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hp_le : (p : ℝ) ^ (-σ) ≤ 1 / 2 := Real.rpow_neg_le_half hp2 hσ.le
    have hpos : 0 ≤ 1 - (p : ℝ) ^ (-σ) := by linarith
    have hfp : f p = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      dsimp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      rw [← ofReal_natCast, ← ofReal_neg, ofReal_cpow (Nat.cast_nonneg _)]
    rw [hfp, Complex.ofReal_neg, Complex.ofReal_log hpos]
    push_cast
    rfl
  have hRHS : ∑' n : ℕ, f n = ((∑' n : ℕ, (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, Real.zero_rpow (show -σ ≠ 0 by linarith),
        Complex.zero_cpow (neg_ne_zero.mpr (ofReal_ne_zero.mpr (by linarith)))]
    · dsimp only [f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
      rw [← ofReal_natCast, ← ofReal_neg, ofReal_cpow (Nat.cast_nonneg _)]
  rw [hLHS, hRHS, ← Complex.ofReal_exp] at hEP
  exact Complex.ofReal_injective hEP

/-- **Degree-only upper bound for `ζ_K(σ)` on `σ > 1`**:
`ζ_K(σ) ≤ (1 + 1 / (σ - 1)) ^ [K : ℚ]`. -/
theorem dedekindZeta_re_le_pow {σ : ℝ} (hσ : 1 < σ) :
    (dedekindZeta K σ).re ≤ (1 + 1 / (σ - 1)) ^ Module.finrank ℚ K := by
  let g : ℕ → ℝ := fun m ↦ if m.Prime then -Real.log (1 - (m : ℝ) ^ (-σ)) else 0
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by
    dsimp only [g]
    split_ifs with hm
    · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.two_le
      have hle : (m : ℝ) ^ (-σ) ≤ 1 / 2 := Real.rpow_neg_le_half h2 hσ.le
      exact Real.neg_log_one_sub_nonneg (by positivity) (by linarith)
    · exact le_rfl
  have hg_sum : Summable g := by
    refine ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).mul_left 2).of_nonneg_of_le
      hg_nonneg fun m ↦ ?_
    dsimp only [g]
    split_ifs with hm
    · have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.two_le
      have hx0 : 0 ≤ (m : ℝ) ^ (-σ) := by positivity
      have hx : (m : ℝ) ^ (-σ) ≤ 1 / 2 := Real.rpow_neg_le_half h2 hσ.le
      nlinarith [Real.neg_log_one_sub_le_add_two_mul_sq hx]
    · positivity
  have htsum_le : ∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)) ≤
      Module.finrank ℚ K * ∑' m : ℕ, g m := by
    refine Real.tsum_le_of_sum_le (fun P ↦ ?_) fun F ↦ ?_
    · exact Real.neg_log_one_sub_nonneg (by positivity)
        (by linarith [P.absNorm_rpow_neg_le_half hσ.le])
    · refine (Finset.sum_le_sum fun P _ ↦ ?_).trans
        (sum_comp_rationalPrimeBelow_le_finrank_mul_tsum hg_nonneg hg_sum F)
      have hp : (rationalPrimeBelow P).Prime := prime_rationalPrimeBelow P
      have hp2 : (2 : ℝ) ≤ rationalPrimeBelow P := by exact_mod_cast hp.two_le
      have hpN : (rationalPrimeBelow P : ℝ) ≤ Ideal.absNorm P.asIdeal := by
        exact_mod_cast (pow_one (rationalPrimeBelow P)).symm.trans_le
          (rationalPrimeBelow_pow_le_absNorm (P.asIdeal.inertiaDeg_pos ℤ))
      have hpow : (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ) ≤ (rationalPrimeBelow P : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hpN (by linarith)
      have hp_half : (rationalPrimeBelow P : ℝ) ^ (-σ) ≤ 1 / 2 :=
        Real.rpow_neg_le_half hp2 hσ.le
      simp only [g, hp, ite_true, neg_le_neg_iff]
      exact Real.log_le_log (by linarith) (by linarith)
  have hg_primes : ∑' m : ℕ, g m = ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ)) := by
    have hind : g = Set.indicator {m : ℕ | m.Prime}
        (fun m ↦ -Real.log (1 - (m : ℝ) ^ (-σ))) := by
      ext m
      simp [g, Set.indicator]
    rw [hind, ← tsum_subtype {m : ℕ | m.Prime}]
    rfl
  rw [dedekindZeta_re_eq_exp hσ]
  calc Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
        -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)))
      ≤ Real.exp (Module.finrank ℚ K * ∑' m : ℕ, g m) := Real.exp_le_exp.mpr htsum_le
    _ = (Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ)))) ^ Module.finrank ℚ K := by
        rw [hg_primes, Real.exp_natCast_mul]
    _ = (∑' n : ℕ, (n : ℝ) ^ (-σ)) ^ Module.finrank ℚ K := by
        rw [exp_tsum_primes_neg_log_one_sub hσ]
    _ ≤ (1 + 1 / (σ - 1)) ^ Module.finrank ℚ K := by
        exact pow_le_pow_left₀ (tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (tsum_nat_rpow_neg_le hσ) _

/-- Exponential norm representation of `‖dedekindZeta K s‖` on `Re s > 1`. -/
private theorem norm_dedekindZeta_eq_exp_tsum {s : ℂ} (hs : 1 < s.re) :
    ‖dedekindZeta K s‖ = Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖) ∧
    Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      -Real.log ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖) := by
  have hsum : Summable
      (idealTerm K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction s) := by
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one]
    exact summable_idealTerm_one_iff.mpr hs
  have hlogsum := (1 : MultiplicativeIdealWeight K).summable_neg_log_one_sub hsum
  have hEP := (1 : MultiplicativeIdealWeight K).exp_tsum_neg_log_one_sub_eq_LSeries hsum
  rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    ← dedekindZeta_eq_LSeries_normCoeff_one] at hEP
  have hre : ∀ P : HeightOneSpectrum (𝓞 K),
      (-Complex.log (1 - (1 : MultiplicativeIdealWeight K) P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ s)).re =
        -Real.log ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ := fun P ↦ by
    rw [MultiplicativeIdealWeight.one_apply, ite_eq_right P.ne_bot, one_div, ← cpow_neg,
      neg_re, Complex.log_re]
  have hre_sum : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      -Real.log ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖) :=
    (Complex.reCLM.summable hlogsum).congr fun P ↦ by
      simpa only [Complex.reCLM_apply] using hre P
  refine ⟨?_, hre_sum⟩
  rw [← hEP, Complex.norm_exp, Complex.re_tsum hlogsum]
  congr 1
  exact tsum_congr hre

/-- On `Re s > 1`, `‖ζ_K(s)‖ ≤ ζ_K(Re s)`. -/
theorem norm_dedekindZeta_le_re {s : ℂ} (hs : 1 < s.re) :
    ‖dedekindZeta K s‖ ≤ (dedekindZeta K s.re).re := by
  obtain ⟨heq, hre_sum⟩ := norm_dedekindZeta_eq_exp_tsum (K := K) hs
  rw [heq, dedekindZeta_re_eq_exp hs]
  refine Real.exp_le_exp.mpr (hre_sum.tsum_le_tsum (fun P ↦ ?_)
    (summable_neg_log_one_sub_absNorm_rpow hs))
  have hNpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    linarith [TauCeti.two_le_absNorm_asIdeal_real P]
  have hnorm : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNpos, neg_re]
  have hx_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) ≤ 1 / 2 := P.absNorm_rpow_neg_le_half hs.le
  have hrev : 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) ≤
      ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ := by
    rw [← hnorm]
    simpa [norm_one] using norm_sub_norm_le (1 : ℂ) ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
  rw [neg_le_neg_iff]
  exact Real.log_le_log (by linarith) hrev

/-- On `Re s > 1`, `ζ_K(Re s)⁻¹ ≤ ‖ζ_K(s)‖`. -/
theorem inv_dedekindZeta_re_le_norm {s : ℂ} (hs : 1 < s.re) :
    ((dedekindZeta K s.re).re)⁻¹ ≤ ‖dedekindZeta K s‖ := by
  obtain ⟨heq, hre_sum⟩ := norm_dedekindZeta_eq_exp_tsum (K := K) hs
  rw [heq, dedekindZeta_re_eq_exp hs, ← Real.exp_neg, ← tsum_neg]
  refine Real.exp_le_exp.mpr ((summable_neg_log_one_sub_absNorm_rpow hs).neg.tsum_le_tsum
    (fun P ↦ ?_) hre_sum)
  have hNpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    linarith [TauCeti.two_le_absNorm_asIdeal_real P]
  have hnorm : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hNpos, neg_re]
  have hx0 : 0 ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by positivity
  have hx_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) ≤ 1 / 2 := P.absNorm_rpow_neg_le_half hs.le
  have hpos1 : 0 < 1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by linarith
  have hpos_norm : 0 < ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
    rw [norm_one, hnorm] at this
    linarith
  have htri : ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ ≤
      (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re))⁻¹ := by
    have h1 : ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ ≤
        1 + (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
      simpa [norm_one, hnorm] using norm_sub_le (1 : ℂ) ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))
    refine h1.trans ?_
    rw [← one_div, le_div_iff₀ hpos1]
    nlinarith
  have hlog : Real.log ‖1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ ≤
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log hpos_norm htri
  linarith

theorem norm_dedekindZeta_le_pow {s : ℂ} (hs : 1 < s.re) :
    ‖dedekindZeta K s‖ ≤ (1 + 1 / (s.re - 1)) ^ Module.finrank ℚ K :=
  (norm_dedekindZeta_le_re hs).trans (dedekindZeta_re_le_pow hs)

theorem inv_pow_le_norm_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    ((1 + 1 / (s.re - 1)) ^ Module.finrank ℚ K)⁻¹ ≤ ‖dedekindZeta K s‖ :=
  (inv_anti₀ (dedekindZeta_re_pos hs) (dedekindZeta_re_le_pow hs)).trans
    (inv_dedekindZeta_re_le_norm hs)

theorem norm_entireDedekindZeta_ge_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (s.re - 1) * ((1 + 1 / (s.re - 1)) ^ Module.finrank ℚ K)⁻¹ ≤
      ‖entireDedekindZeta K s‖ := by
  rw [entireDedekindZeta_eq_mul_dedekindZeta hs, norm_mul]
  have hsre : s.re - 1 ≤ ‖s - 1‖ := by
    simpa [sub_re, one_re] using Complex.re_le_norm (s - 1)
  exact mul_le_mul hsre (inv_pow_le_norm_dedekindZeta hs) (by positivity) (norm_nonneg _)

/-! ### Phragmén–Lindelöf convexity bound on `Re s ≥ -1/2` -/

private lemma norm_sub_one_div_add_two_le {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    ‖(z - 1) / (z + 2)‖ ≤ 1 := by
  have hz2 : z + 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [norm_div, div_le_one (norm_pos_iff.mpr hz2)]
  have hsq : ‖z - 1‖ ^ 2 ≤ ‖z + 2‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im,
      re_ofNat, im_ofNat]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_regularDedekindZeta_le_of_three_halves_le_re {z : ℂ}
    (hz : (3 / 2 : ℝ) ≤ z.re) :
    ‖regularDedekindZeta K z‖ ≤ 3 ^ Module.finrank ℚ K := by
  have hz1 : 1 < z.re := by linarith
  rw [regularDedekindZeta, entireDedekindZeta_eq_mul_dedekindZeta hz1, mul_div_right_comm,
    norm_mul]
  have hfac : ‖(z - 1) / (z + 2)‖ ≤ 1 := norm_sub_one_div_add_two_le (by linarith)
  have hζ : ‖dedekindZeta K z‖ ≤ 3 ^ Module.finrank ℚ K := by
    refine (norm_dedekindZeta_le_pow hz1).trans ?_
    gcongr
    have h1 : 1 / (z.re - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  calc ‖(z - 1) / (z + 2)‖ * ‖dedekindZeta K z‖
      ≤ 1 * 3 ^ Module.finrank ℚ K := mul_le_mul hfac hζ (norm_nonneg _) zero_le_one
    _ = 3 ^ Module.finrank ℚ K := one_mul _

private lemma norm_Gammaℝ_one_sub_div_le {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    Gammaℝ z ≠ 0 ∧ ‖(Gammaℝ z)⁻¹ * Gammaℝ (1 - z)‖ ≤ ‖z + 3‖ := by
  have hz3_ge_re : (5 / 2 : ℝ) ≤ ‖z + 3‖ := by
    have : (z + 3).re = 5 / 2 := by simp [hz]; norm_num
    exact this ▸ Complex.re_le_norm (z + 3)
  have hz3_ge_im : |z.im| ≤ ‖z + 3‖ := by
    have : (z + 3).im = z.im := by simp
    exact this ▸ Complex.abs_im_le_norm (z + 3)
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp [hz] at this
  have hΓz_ne : Gammaℝ z ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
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
  have hhalf_ne : conj z / 2 ≠ 0 :=
    div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hz_ne) two_ne_zero
  have hshift : Gammaℝ (1 - z) = (Real.pi : ℂ)⁻¹ * (conj z / 2) * Gammaℝ (conj z) := by
    rw [h1z, Gammaℝ_def, Gammaℝ_def]
    have hdiv : (conj z + 2) / 2 = conj z / 2 + 1 := by ring
    have hneg : -(conj z + 2) / 2 = -(conj z) / 2 + (-1 : ℂ) := by ring
    rw [hdiv, Gamma_add_one _ hhalf_ne, hneg,
      cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero), cpow_neg_one]
    ring
  rw [hshift, Gammaℝ_conj, mul_comm (Gammaℝ z)⁻¹, mul_assoc, ← div_eq_mul_inv]
  simp only [norm_mul, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hΓz_ne), mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_two]
  have hnum : ‖z‖ ≤ 2 * ‖z + 3‖ := by
    have hre : |z.re| = 1 / 2 := by simp [hz]
    have hle : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hpi : (Real.pi : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc (Real.pi : ℝ)⁻¹ * (‖z‖ / 2) ≤ 1 * ((2 * ‖z + 3‖) / 2) := by gcongr
    _ = ‖z + 3‖ := by ring

private lemma norm_Gammaℂ_one_sub_div_le {z : ℂ} (hz : z.re = -(1 / 2 : ℝ)) :
    Gammaℂ z ≠ 0 ∧ ‖(Gammaℂ z)⁻¹ * Gammaℂ (1 - z)‖ ≤ ‖z + 3‖ ^ 2 := by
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
  have hshift : Gammaℂ (1 - z) =
      ((2 * (Real.pi : ℂ)) ^ (2 : ℕ))⁻¹ * (conj z + 1) * conj z * Gammaℂ (conj z) := by
    have h2pow : (2 * (Real.pi : ℂ)) ^ (-((2 : ℕ) : ℂ)) = ((2 * (Real.pi : ℂ)) ^ (2 : ℕ))⁻¹ := by
      rw [cpow_neg, cpow_natCast]
    rw [h1z, Gammaℂ_def, Gammaℂ_def,
      show conj z + 2 = (conj z + 1) + 1 by ring,
      Gamma_add_one _ hcz1_ne, Gamma_add_one _ hcz_ne,
      show -(conj z + 1 + 1) = -conj z + (-((2 : ℕ) : ℂ)) by push_cast; ring,
      cpow_add _ _ h2pi_ne, h2pow]
    ring
  rw [hshift, Gammaℂ_conj, mul_comm (Gammaℂ z)⁻¹, mul_assoc, ← div_eq_mul_inv]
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

private lemma norm_regularDedekindZeta_le_of_re_eq_neg_half {z : ℂ}
    (hz : z.re = -(1 / 2 : ℝ)) :
    ‖regularDedekindZeta K z‖ ≤
      3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * ‖z + 3‖ ^ Module.finrank ℚ K := by
  have hz0 : z ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [hz] at this
  have hz1 : z ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [hz] at this; norm_num at this
  have h1z_re : (1 - z).re = 3 / 2 := by simp [hz]; norm_num
  have h1z_gt : 1 < (1 - z).re := by linarith
  have hfe : dedekindZetaC K z =
      ((|discr K| : ℤ) : ℂ) ^ (-z / 2) * ((|discr K| : ℤ) : ℂ) ^ ((1 - z) / 2) *
        ((Gammaℝ z)⁻¹ * Gammaℝ (1 - z)) ^ nrRealPlaces K *
        ((Gammaℂ z)⁻¹ * Gammaℂ (1 - z)) ^ nrComplexPlaces K *
        dedekindZeta K (1 - z) := by
    rw [dedekindZetaC_eq_mul_completedDedekindZeta K hz0 hz1,
      ← completedDedekindZeta_one_sub K z,
      completedDedekindZeta_eq_mul_dedekindZeta K h1z_gt, mul_pow, mul_pow]
    ring
  have hDpos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hDcast : ((|discr K| : ℤ) : ℂ) = ((|(discr K : ℝ)| : ℝ) : ℂ) := by
    rw [← Int.cast_abs, ofReal_intCast]
  have hDnorm : ‖((|discr K| : ℤ) : ℂ) ^ (-z / 2)‖ * ‖((|discr K| : ℤ) : ℂ) ^ ((1 - z) / 2)‖ =
      |(discr K : ℝ)| := by
    rw [hDcast, norm_cpow_eq_rpow_re_of_pos hDpos, norm_cpow_eq_rpow_re_of_pos hDpos,
      ← Real.rpow_add hDpos]
    have hexp : (-z / 2).re + ((1 - z) / 2).re = 1 := by
      simp [div_ofNat_re, hz]; ring
    rw [hexp, Real.rpow_one]
  have hζ : ‖dedekindZeta K (1 - z)‖ ≤ 3 ^ Module.finrank ℚ K := by
    refine (norm_dedekindZeta_le_pow h1z_gt).trans ?_
    rw [h1z_re]
    norm_num
  have hR := (norm_Gammaℝ_one_sub_div_le hz).2
  have hC := (norm_Gammaℂ_one_sub_div_le hz).2
  have hdeg : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have hfac : ‖(z - 1) / (z + 2)‖ ≤ 1 := norm_sub_one_div_add_two_le (by linarith)
  rw [regularDedekindZeta, entireDedekindZeta_of_ne_one hz1, mul_div_right_comm, norm_mul, hfe]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖(z - 1) / (z + 2)‖ *
        (‖((|discr K| : ℤ) : ℂ) ^ (-z / 2)‖ * ‖((|discr K| : ℤ) : ℂ) ^ ((1 - z) / 2)‖ *
          ‖(Gammaℝ z)⁻¹ * Gammaℝ (1 - z)‖ ^ nrRealPlaces K *
          ‖(Gammaℂ z)⁻¹ * Gammaℂ (1 - z)‖ ^ nrComplexPlaces K *
          ‖dedekindZeta K (1 - z)‖)
      ≤ 1 * (|(discr K : ℝ)| * ‖z + 3‖ ^ nrRealPlaces K *
          (‖z + 3‖ ^ 2) ^ nrComplexPlaces K * 3 ^ Module.finrank ℚ K) := by
        rw [hDnorm]
        gcongr
    _ = 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * ‖z + 3‖ ^ Module.finrank ℚ K := by
        rw [← pow_mul, mul_assoc (|(discr K : ℝ)|), ← pow_add, hdeg]
        ring

private lemma isBigO_regularDedekindZeta_div_strip :
    ∃ c < Real.pi / (3 / 2 - -(1 / 2 : ℝ)), ∃ B : ℝ,
      (fun z : ℂ ↦ regularDedekindZeta K z / (z + 3) ^ Module.finrank ℚ K)
        =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
  obtain ⟨CΛ, hCΛ_pos, hCΛ⟩ :=
    exists_norm_toMeromorphicNFOn_mul_completedDedekindZeta_le_exp_mul_log K
  let Ctot : ℝ := CΛ + 15 * nrRealPlaces K + 36 * nrComplexPlaces K
  have hCtot : 0 ≤ Ctot := by positivity
  have hDpos : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  refine ⟨1, ?_, 12 * Ctot, Asymptotics.IsBigO.of_bound (|(discr K : ℝ)|) ?_⟩
  · have hpi := Real.pi_gt_three
    norm_num
    linarith
  · have hev : ∀ᶠ z : ℂ in comap (_root_.abs ∘ im) atTop ⊓
        𝓟 (re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2)),
        2 ≤ |z.im| ∧ -(1 / 2 : ℝ) < z.re ∧ z.re < 3 / 2 := by
      refine Filter.Eventually.and
        ((Filter.eventually_ge_atTop (2 : ℝ)).comap (_root_.abs ∘ im) |>.filter_mono inf_le_left)
        (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    filter_upwards [hev] with z ⟨him, hre_lo, hre_hi⟩
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him; linarith
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at him; linarith
    have hz2 : z + 2 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hz3_ge : (1 : ℝ) ≤ ‖z + 3‖ := by
      have hre3 : (5 / 2 : ℝ) ≤ (z + 3).re := by simp; linarith
      linarith [Complex.re_le_norm (z + 3)]
    have hnorm_div : ‖regularDedekindZeta K z / (z + 3) ^ Module.finrank ℚ K‖ ≤
        ‖regularDedekindZeta K z‖ := by
      rw [norm_div, norm_pow]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hz3_ge)
    -- Express `regularDedekindZeta K z` via the pole-cleared completion
    have hmer : Meromorphic (fun w : ℂ ↦ w * (w - 1) * completedDedekindZeta K w) := by fun_prop
    have han : AnalyticAt ℂ (fun w : ℂ ↦ w * (w - 1) * completedDedekindZeta K w) z :=
      (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
        (analyticAt_completedDedekindZeta K hz0 hz1)
    have hnf : toMeromorphicNFOn (fun w : ℂ ↦ w * (w - 1) * completedDedekindZeta K w) univ z =
        z * (z - 1) * completedDedekindZeta K z :=
      toMeromorphicNFOn_apply_of_analyticAt hmer han
    have hreg_eq : regularDedekindZeta K z =
        (z * (z + 2))⁻¹ * ((|discr K| : ℤ) : ℂ) ^ (-z / 2) *
          (Gammaℝ z)⁻¹ ^ nrRealPlaces K * (Gammaℂ z)⁻¹ ^ nrComplexPlaces K *
          toMeromorphicNFOn (fun w : ℂ ↦ w * (w - 1) * completedDedekindZeta K w) univ z := by
      rw [regularDedekindZeta, entireDedekindZeta_of_ne_one hz1,
        dedekindZetaC_eq_mul_completedDedekindZeta K hz0 hz1, hnf]
      field_simp [hz0, hz2]
    have hinv_le : ‖(z * (z + 2))⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul]
      have h1 : (1 : ℝ) ≤ ‖z‖ := by linarith [Complex.abs_im_le_norm z]
      have h2 : (1 : ℝ) ≤ ‖z + 2‖ := by
        have : (3 / 2 : ℝ) ≤ (z + 2).re := by simp; linarith
        linarith [Complex.re_le_norm (z + 2)]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hDpow : ‖((|discr K| : ℤ) : ℂ) ^ (-z / 2)‖ ≤ |(discr K : ℝ)| := by
      have hDcast : ((|discr K| : ℤ) : ℂ) = ((|(discr K : ℝ)| : ℝ) : ℂ) := by
        rw [← Int.cast_abs, ofReal_intCast]
      rw [hDcast, norm_cpow_eq_rpow_re_of_pos hDpos]
      have hexp : (-z / 2).re ≤ 1 := by simp [div_ofNat_re]; linarith
      simpa using Real.rpow_le_rpow_of_exponent_le hD1 hexp
    have hreg_le : ‖regularDedekindZeta K z‖ ≤
        |(discr K : ℝ)| * Real.exp (Ctot * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
      rw [hreg_eq]
      simp only [norm_mul, norm_pow]
      have hR := pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_inv_Gammaℝ_le_exp_mul_log z)
        (nrRealPlaces K)
      have hC := pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_inv_Gammaℂ_le_exp_mul_log z)
        (nrComplexPlaces K)
      rw [← Real.exp_natCast_mul] at hR hC
      have hL := hCΛ z
      calc ‖(z * (z + 2))⁻¹‖ * ‖((|discr K| : ℤ) : ℂ) ^ (-z / 2)‖ *
            ‖(Gammaℝ z)⁻¹‖ ^ nrRealPlaces K * ‖(Gammaℂ z)⁻¹‖ ^ nrComplexPlaces K *
            ‖toMeromorphicNFOn (fun w : ℂ ↦ w * (w - 1) * completedDedekindZeta K w) univ z‖
          ≤ 1 * |(discr K : ℝ)| *
            Real.exp (nrRealPlaces K * (15 * (1 + ‖z‖) * Real.log (2 + ‖z‖))) *
            Real.exp (nrComplexPlaces K * (36 * (1 + ‖z‖) * Real.log (2 + ‖z‖))) *
            Real.exp (CΛ * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
              gcongr
        _ = |(discr K : ℝ)| * Real.exp (Ctot * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := by
              rw [one_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
              congr 2
              dsimp only [Ctot]
              ring
    have hz_le : ‖z‖ ≤ 2 + |z.im| := by
      have habs : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [Complex.norm_le_abs_re_add_abs_im z]
    have hpoly : (1 + ‖z‖) * Real.log (2 + ‖z‖) ≤ 12 * Real.exp (1 * |z.im|) := by
      have hlog : Real.log (2 + ‖z‖) ≤ 1 + ‖z‖ := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + ‖z‖ by positivity)]
      have hlog0 : 0 ≤ Real.log (2 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
      have h1z : 1 + ‖z‖ ≤ 3 + |z.im| := by linarith
      have hsq : (1 + ‖z‖) * Real.log (2 + ‖z‖) ≤ (3 + |z.im|) ^ 2 := by
        calc (1 + ‖z‖) * Real.log (2 + ‖z‖)
            ≤ (1 + ‖z‖) * (1 + ‖z‖) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ ≤ (3 + |z.im|) * (3 + |z.im|) :=
              mul_le_mul h1z h1z (by positivity) (by positivity)
          _ = (3 + |z.im|) ^ 2 := by ring
      have hexp : 1 + |z.im| + |z.im| ^ 2 / 2 ≤ Real.exp |z.im| := by
        have h3 := Real.sum_le_exp_of_nonneg (abs_nonneg z.im) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h3
        rw [sq_abs]
        linarith
      rw [one_mul]
      nlinarith [abs_nonneg z.im]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc ‖regularDedekindZeta K z / (z + 3) ^ Module.finrank ℚ K‖
        ≤ ‖regularDedekindZeta K z‖ := hnorm_div
      _ ≤ |(discr K : ℝ)| * Real.exp (Ctot * (1 + ‖z‖) * Real.log (2 + ‖z‖)) := hreg_le
      _ ≤ |(discr K : ℝ)| * Real.exp (12 * Ctot * Real.exp (1 * |z.im|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          have : Ctot * (1 + ‖z‖) * Real.log (2 + ‖z‖) =
              Ctot * ((1 + ‖z‖) * Real.log (2 + ‖z‖)) := by ring
          rw [this]
          nlinarith

/-- **Uniform convexity bound on `Re z ≥ -1/2` for `regularDedekindZeta K`**:
`‖(z - 1) ζ_K(z) / (z + 2)‖ ≤ 3 ^ [K : ℚ] * |discr K| * (‖z‖ + 3) ^ [K : ℚ]`. -/
theorem norm_regularDedekindZeta_le_of_neg_half_le_re {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    ‖regularDedekindZeta K z‖ ≤
      3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * (‖z‖ + 3) ^ Module.finrank ℚ K := by
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hz3_le : ‖z + 3‖ ≤ ‖z‖ + 3 := by
    simpa [Complex.norm_ofNat] using norm_add_le z (3 : ℂ)
  have hz3_ge : (1 : ℝ) ≤ ‖z + 3‖ := by
    have : (5 / 2 : ℝ) ≤ (z + 3).re := by simp; linarith
    linarith [Complex.re_le_norm (z + 3)]
  by_cases hhi : (3 / 2 : ℝ) ≤ z.re
  · calc ‖regularDedekindZeta K z‖
        ≤ 3 ^ Module.finrank ℚ K := norm_regularDedekindZeta_le_of_three_halves_le_re hhi
      _ = 3 ^ Module.finrank ℚ K * 1 * 1 := by ring
      _ ≤ 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * (‖z‖ + 3) ^ Module.finrank ℚ K := by
          gcongr
          exact one_le_pow₀ (by linarith [norm_nonneg z])
  · push Not at hhi
    let g : ℂ → ℂ := fun w ↦ regularDedekindZeta K w / (w + 3) ^ Module.finrank ℚ K
    have hdiff : DiffContOnCl ℂ g (re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2)) := by
      have hsub : closure (re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2)) ⊆ {w : ℂ | -(1 : ℝ) < w.re} := by
        have hcl : closure (re ⁻¹' Ioo (-(1 / 2 : ℝ)) (3 / 2)) ⊆
            re ⁻¹' Icc (-(1 / 2 : ℝ)) (3 / 2) :=
          closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
        exact hcl.trans fun w hw ↦ by
          change -(1 : ℝ) < w.re
          exact lt_of_lt_of_le (by norm_num) hw.1
      have hd : DifferentiableOn ℂ g {w : ℂ | -(1 : ℝ) < w.re} := fun w hw ↦ by
        have hw2 : w + 2 ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [show -(1 : ℝ) < w.re from hw]
        have hw3 : w + 3 ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [show -(1 : ℝ) < w.re from hw]
        exact ((((differentiable_entireDedekindZeta (K := K)).differentiableAt.div
          (differentiableAt_id.add_const 2) hw2)).div
          ((differentiableAt_id.add_const 3).pow _) (pow_ne_zero _ hw3)).differentiableWithinAt
      exact ⟨hd.mono ((subset_closure.trans hsub)),
        hd.continuousOn.mono hsub⟩
    have hle_a : ∀ w : ℂ, w.re = -(1 / 2 : ℝ) →
        ‖g w‖ ≤ 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| := fun w hw ↦ by
      have hw3 : 0 < ‖w + 3‖ := by
        have : (5 / 2 : ℝ) ≤ (w + 3).re := by simp [hw]; norm_num
        linarith [Complex.re_le_norm (w + 3)]
      dsimp only [g]
      rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hw3 _)]
      exact norm_regularDedekindZeta_le_of_re_eq_neg_half hw
    have hle_b : ∀ w : ℂ, w.re = 3 / 2 →
        ‖g w‖ ≤ 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| := fun w hw ↦ by
      have hw3 : (1 : ℝ) ≤ ‖w + 3‖ := by
        have : (9 / 2 : ℝ) ≤ (w + 3).re := by simp [hw]; norm_num
        linarith [Complex.re_le_norm (w + 3)]
      dsimp only [g]
      rw [norm_div, norm_pow]
      calc ‖regularDedekindZeta K w‖ / ‖w + 3‖ ^ Module.finrank ℚ K
          ≤ ‖regularDedekindZeta K w‖ := div_le_self (norm_nonneg _) (one_le_pow₀ hw3)
        _ ≤ 3 ^ Module.finrank ℚ K := norm_regularDedekindZeta_le_of_three_halves_le_re hw.ge
        _ ≤ 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| := le_mul_of_one_le_right (by positivity) hD1
    have hPL := PhragmenLindelof.vertical_strip hdiff (isBigO_regularDedekindZeta_div_strip (K := K))
      hle_a hle_b hz hhi.le
    dsimp only [g] at hPL
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith) _)] at hPL
    exact hPL.trans (by gcongr)

/-- **Uniform convexity bound on `Re z ≥ -1/2` for `entireDedekindZeta K`**:
`‖(z - 1) ζ_K(z)‖ ≤ 3 ^ [K : ℚ] * |discr K| * (‖z‖ + 3) ^ ([K : ℚ] + 1)`. -/
theorem norm_entireDedekindZeta_le_of_neg_half_le_re {z : ℂ} (hz : -(1 / 2 : ℝ) ≤ z.re) :
    ‖entireDedekindZeta K z‖ ≤
      3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * (‖z‖ + 3) ^ (Module.finrank ℚ K + 1) := by
  have hz2 : z + 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have heq : entireDedekindZeta K z = regularDedekindZeta K z * (z + 2) := by
    rw [regularDedekindZeta, div_mul_cancel₀ _ hz2]
  have hz2_le : ‖z + 2‖ ≤ ‖z‖ + 3 := by
    calc ‖z + 2‖ ≤ ‖z‖ + ‖(2 : ℂ)‖ := norm_add_le z 2
      _ = ‖z‖ + 2 := by rw [Complex.norm_ofNat]
      _ ≤ ‖z‖ + 3 := by linarith
  rw [heq, norm_mul, pow_succ]
  calc ‖regularDedekindZeta K z‖ * ‖z + 2‖
      ≤ (3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * (‖z‖ + 3) ^ Module.finrank ℚ K) *
          (‖z‖ + 3) :=
        mul_le_mul (norm_regularDedekindZeta_le_of_neg_half_le_re hz) hz2_le (norm_nonneg _)
          (by positivity)
    _ = 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| *
          ((‖z‖ + 3) ^ Module.finrank ℚ K * (‖z‖ + 3)) := by ring

end Lib.EffectivePIT
