module

public import Lib.Analytic.EffectivePIT.EffectivePNT
public import Lib.Analytic.EffectivePIT.QuadraticExclusion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff

/-!
# Partial-summation and improper-integral identities for quadratic twists

For any fixed number field `H` and quadratic extension `L / H`, this module proves:
1. Exact partial-summation and improper-integral identities:
   - `-(logDeriv L_q 1).re = ∫ t in Set.Ioi 1, psiDiff H L t / t ^ 2`
   - `tendsto_partialSum_sub_neg_re_logDeriv`: convergence of the Riesz partial sum to
     `-(logDeriv L_q 1).re`.
2. Explicit exponential-root tail integration:
   - `∫ t in Set.Ioi y, exp (-c * √(log t)) / t ≤ (4 / c ^ 2) * exp (-(c / 2) * √(log y))`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric NumberField IsDedekindDomain Set
  TauCeti TauCeti.LFunctions TauCeti.LSeries
open scoped NumberField Topology Real nonZeroDivisors

namespace Lib.EffectivePIT

/-! ### Part 1: Difference Chebyshev function and Lemma 5.1 tail sum -/

/-- Difference of Chebyshev prime-power summatory functions `ψ_L(t) - ψ_H(t)`.
For a quadratic extension `L = H(√a)` with `ζ_L = ζ_H * L_q`, this equals `Ψ_{H, a}(t) = ∑_{n ≤ t} a_H(n) χ(n)`. -/
def psiDiff (H L : Type*) [Field H] [NumberField H] [Field L] [NumberField L] (t : ℝ) : ℝ :=
  primePsi L Set.univ t - primePsi H Set.univ t

theorem psiDiff_eq_sum_Icc (H L : Type*) [Field H] [NumberField H] [Field L] [NumberField L]
    (t : ℝ) :
    psiDiff H L t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
      (primeVonMangoldtCoeff L Set.univ n - primeVonMangoldtCoeff H Set.univ n) := by
  unfold psiDiff
  rw [primePsi_eq_sum_Icc, primePsi_eq_sum_Icc, Finset.sum_sub_distrib]

/-! ### Part 2: Exact improper integral of `exp (-c * √(log t)) / t` -/

section TailIntegral

private def expNegSqrtLogAntideriv (c t : ℝ) : ℝ :=
  -(2 / c ^ 2) * (c * Real.sqrt (Real.log t) + 1) * Real.exp (-c * Real.sqrt (Real.log t))

private lemma hasDerivAt_expNegSqrtLogAntideriv {c t : ℝ} (hc : 0 < c) (ht : 1 < t) :
    HasDerivAt (expNegSqrtLogAntideriv c) (Real.exp (-c * Real.sqrt (Real.log t)) / t) t := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hsqrt_pos : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.mpr hlog_pos
  have hu : HasDerivAt (fun x ↦ c * Real.sqrt (Real.log x))
      (c * ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹)) t := by
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun x ↦ Real.sqrt (Real.log x))
        ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹) t := by
      have hsq := (Real.hasDerivAt_sqrt hlog_pos.ne').comp t h1
      convert hsq using 1
      · rfl
      · rw [one_div]
    exact h2.const_mul c
  have hu1 : HasDerivAt (fun x ↦ c * Real.sqrt (Real.log x) + 1)
      (c * ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹)) t := hu.add_const 1
  have hexp : HasDerivAt (fun x ↦ Real.exp (-c * Real.sqrt (Real.log x)))
      (Real.exp (-c * Real.sqrt (Real.log t)) * -(c * ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹))) t := by
    have hneg : HasDerivAt (fun x ↦ -(c * Real.sqrt (Real.log x)))
        (-(c * ((2 * Real.sqrt (Real.log t))⁻¹ * t⁻¹))) t := hu.neg
    have he := hneg.exp
    simpa [neg_mul] using he
  have hprod := hu1.mul hexp
  have hfull := hprod.const_mul (-(2 / c ^ 2))
  convert hfull using 1
  · ext x
    unfold expNegSqrtLogAntideriv
    simp only [Pi.mul_apply]
    ring
  · field_simp [hc.ne', ht0, hsqrt_pos.ne']
    ring

private lemma tendsto_expNegSqrtLogAntideriv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (expNegSqrtLogAntideriv c) atTop (𝓝 0) := by
  have hu_top : Tendsto (fun t : ℝ ↦ c * Real.sqrt (Real.log t)) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hsum : Tendsto (fun u : ℝ ↦ -(2 / c ^ 2) * (u * Real.exp (-u) + Real.exp (-u)))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).const_mul (-(2 / c ^ 2))
  have hcomp := hsum.comp hu_top
  refine hcomp.congr fun t ↦ ?_
  unfold expNegSqrtLogAntideriv
  simp only [Function.comp_apply, neg_mul]
  ring

/-- `t ↦ exp (-c * √(log t)) / t` is integrable on `(y, ∞)` for every `c > 0`, `y > 1`. -/
theorem integrableOn_expNegSqrtLog_div {c y : ℝ} (hc : 0 < c) (hy : 1 < y) :
    IntegrableOn (fun t ↦ Real.exp (-c * Real.sqrt (Real.log t)) / t) (Set.Ioi y) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht ↦ hasDerivAt_expNegSqrtLogAntideriv hc (lt_of_lt_of_le hy ht))
    (fun t ht ↦ div_nonneg (Real.exp_pos _).le (by linarith [ht.out]))
    (tendsto_expNegSqrtLogAntideriv_atTop hc)

/-- Exact evaluation:
`∫ t in Ioi y, exp (-c * √(log t)) / t = (2 / c ^ 2) * (c * √(log y) + 1) * exp (-c * √(log y))`. -/
theorem integral_Ioi_expNegSqrtLog_div {c y : ℝ} (hc : 0 < c) (hy : 1 < y) :
    ∫ t in Set.Ioi y, Real.exp (-c * Real.sqrt (Real.log t)) / t =
      (2 / c ^ 2) * (c * Real.sqrt (Real.log y) + 1) * Real.exp (-c * Real.sqrt (Real.log y)) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t ht ↦ hasDerivAt_expNegSqrtLogAntideriv hc (lt_of_lt_of_le hy ht))
    (fun t ht ↦ div_nonneg (Real.exp_pos _).le (by linarith [ht.out]))
    (tendsto_expNegSqrtLogAntideriv_atTop hc)
  rw [h, zero_sub]
  unfold expNegSqrtLogAntideriv
  ring

/-- Absorbed bound:
`∫ t in Ioi y, exp (-c * √(log t)) / t ≤ (4 / c ^ 2) * exp (-(c / 2) * √(log y))`. -/
theorem integral_Ioi_expNegSqrtLog_div_le {c y : ℝ} (hc : 0 < c) (hy : 1 < y) :
    ∫ t in Set.Ioi y, Real.exp (-c * Real.sqrt (Real.log t)) / t ≤
      (4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt (Real.log y)) := by
  rw [integral_Ioi_expNegSqrtLog_div hc hy]
  set u : ℝ := c * Real.sqrt (Real.log y)
  have hu : 0 ≤ u := mul_nonneg hc.le (Real.sqrt_nonneg _)
  have hexp : u + 1 ≤ 2 * Real.exp (u / 2) := by
    have h := Real.add_one_le_exp (u / 2)
    linarith
  have hmul : (u + 1) * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
    calc (u + 1) * Real.exp (-u)
        ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = 2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
      _ = 2 * Real.exp (u / 2 + -u) := by rw [← Real.exp_add]
      _ = 2 * Real.exp (-(u / 2)) := by congr 2; ring
  have h2c : 0 ≤ 2 / c ^ 2 := by positivity
  rw [show Real.exp (-c * Real.sqrt (Real.log y)) = Real.exp (-u) by dsimp only [u]; rw [neg_mul]]
  calc (2 / c ^ 2) * (u + 1) * Real.exp (-u)
      = (2 / c ^ 2) * ((u + 1) * Real.exp (-u)) := by ring
    _ ≤ (2 / c ^ 2) * (2 * Real.exp (-(u / 2))) := mul_le_mul_of_nonneg_left hmul h2c
    _ = (4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt (Real.log y)) := by
        rw [show -(u / 2) = -(c / 2) * Real.sqrt (Real.log y) by dsimp only [u]; ring]
        ring

end TailIntegral

/-! ### Part 3: General quotient L-function integral & partial-summation identities -/

section QuotientIdentities

variable {H L : Type*} [Field H] [NumberField H] [Field L] [NumberField L]

/-- Continuity extension of `ζ_L = ζ_H * L_q` to `entireDedekindZeta L s = entireDedekindZeta H s * L_q s`
for every `s : ℂ`. -/
theorem entireDedekindZeta_eq_mul_of_quot {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s) (s : ℂ) :
    entireDedekindZeta L s = entireDedekindZeta H s * L_q s := by
  by_cases hs : s = 1
  · subst hs
    have hcont₁ : ContinuousAt (entireDedekindZeta L) 1 :=
      differentiable_entireDedekindZeta.continuous.continuousAt
    have hcont₂ : ContinuousAt (fun z ↦ entireDedekindZeta H z * L_q z) 1 :=
      (differentiable_entireDedekindZeta.continuous.mul hLq.continuous).continuousAt
    have hev : entireDedekindZeta L =ᶠ[𝓝[≠] (1 : ℂ)]
        fun z ↦ entireDedekindZeta H z * L_q z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [entireDedekindZeta_of_ne_one hz, entireDedekindZeta_of_ne_one hz, hfac z hz]
      ring
    exact tendsto_nhds_unique (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont₂.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · rw [entireDedekindZeta_of_ne_one hs, entireDedekindZeta_of_ne_one hs, hfac s hs]
    ring

theorem quot_ne_zero_of_one_le_re {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s)
    {s : ℂ} (hs : 1 ≤ s.re) : L_q s ≠ 0 := by
  intro h0
  have heq := entireDedekindZeta_eq_mul_of_quot hLq hfac s
  rw [h0, mul_zero] at heq
  exact entireDedekindZeta_ne_zero_of_one_le_re (K := L) hs heq

theorem logDeriv_quot_eq_sub {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s)
    {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv L_q s = logDeriv (entireDedekindZeta L) s - logDeriv (entireDedekindZeta H) s := by
  have heq : entireDedekindZeta L = fun z ↦ entireDedekindZeta H z * L_q z :=
    funext (entireDedekindZeta_eq_mul_of_quot hLq hfac)
  have hH_nz : entireDedekindZeta H s ≠ 0 := entireDedekindZeta_ne_zero_of_one_le_re hs
  have hLq_nz : L_q s ≠ 0 := quot_ne_zero_of_one_le_re hLq hfac hs
  have hld : logDeriv (entireDedekindZeta L) s =
      logDeriv (entireDedekindZeta H) s + logDeriv L_q s := by
    rw [heq]
    exact logDeriv_fun_mul (f := entireDedekindZeta H) (g := L_q) (x := s)
      hH_nz hLq_nz (differentiable_entireDedekindZeta s) (hLq s)
  linear_combination -hld

private lemma LSeriesSummable_normCoeff_vonMangoldt (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normCoeff K IdealArithmeticFunction.vonMangoldt) s := by
  have habs : idealAbscissaOfAbsConv K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction <
      s.re := by
    refine idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun A ↦ ?_) hs
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one, Pi.one_apply, norm_one]
  have hhas := (1 : MultiplicativeIdealWeight K).LSeriesHasSum_normCoeff_vonMangoldtTransform habs
  simpa only [MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    IdealArithmeticFunction.vonMangoldtTransform_one] using hhas.LSeriesSummable

theorem LSeries_normCoeff_vonMangoldt_sub_eq {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun m ↦ normCoeff L IdealArithmeticFunction.vonMangoldt m -
        normCoeff H IdealArithmeticFunction.vonMangoldt m) s = -logDeriv L_q s := by
  have hSL := LSeriesSummable_normCoeff_vonMangoldt L hs
  have hSH := LSeriesSummable_normCoeff_vonMangoldt H hs
  change LSeries (⇑(normCoeff L IdealArithmeticFunction.vonMangoldt) -
    ⇑(normCoeff H IdealArithmeticFunction.vonMangoldt)) s = -logDeriv L_q s
  rw [LSeries_sub hSL hSH, LSeries_normCoeff_vonMangoldt_eq hs,
    LSeries_normCoeff_vonMangoldt_eq hs, logDeriv_quot_eq_sub hLq hfac hs.le]
  ring

/-- For any two number fields `H, L`, `t ↦ psiDiff H L t / t ^ 2` is integrable on `(1, ∞)`. -/
theorem integrableOn_psiDiff_div_sq (H L : Type*) [Field H] [NumberField H]
    [Field L] [NumberField L] :
    IntegrableOn (fun t : ℝ ↦ psiDiff H L t / t ^ 2) (Set.Ioi 1) := by
  obtain ⟨CL, hCL, cL, hcL, XL, hXL, hpsiL⟩ := exists_effective_PNT_fixed L
  obtain ⟨CH, hCH, cH, hcH, XH, hXH, hpsiH⟩ := exists_effective_PNT_fixed H
  let Y₀ : ℝ := max XL XH
  have hY₀_ge3 : 3 ≤ Y₀ := le_trans hXL (le_max_left _ _)
  have hY₀_gt1 : 1 < Y₀ := by linarith
  let c_min : ℝ := min cL cH
  have hc_min : 0 < c_min := lt_min hcL hcH
  let c : ℕ → ℝ := fun n ↦ primeVonMangoldtCoeff L Set.univ n - primeVonMangoldtCoeff H Set.univ n
  -- Local integrability on `[1, ∞)` via `locallyIntegrableOn_mul_sum_Icc`.
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ psiDiff H L t / t ^ 2) (Set.Ici 1) := by
    have hinv_loc : LocallyIntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Ici 1) :=
      ContinuousOn.locallyIntegrableOn
        (fun t ht ↦ (((continuous_pow 2).continuousAt).inv₀
          (pow_ne_zero 2 (by linarith [ht.out]))).continuousWithinAt)
        measurableSet_Ici
    have hmul := locallyIntegrableOn_mul_sum_Icc c (m := 1) zero_le_one hinv_loc
    have heq : (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) =
        fun t : ℝ ↦ psiDiff H L t / t ^ 2 := funext fun t ↦ by
      rw [psiDiff_eq_sum_Icc, div_eq_mul_inv, mul_comm]
    rwa [heq] at hmul
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ psiDiff H L t / t ^ 2) (Set.Ioc 1 Y₀) :=
    (hloc.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ psiDiff H L t / t ^ 2) (Set.Ioi Y₀) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (CL + CH) * (Real.exp (-c_min * Real.sqrt (Real.log t)) / t))
        (Set.Ioi Y₀) :=
      (integrableOn_expNegSqrtLog_div hc_min hY₀_gt1).const_mul (CL + CH)
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ psiDiff H L t / t ^ 2)
        (volume.restrict (Set.Ioi Y₀)) :=
      (hloc.mono_set (Set.Ioi_subset_Ici hY₀_gt1.le)).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := by linarith [ht.out]
    have htL : XL ≤ t := le_trans (le_max_left _ _) ht.out.le
    have htH : XH ≤ t := le_trans (le_max_right _ _) ht.out.le
    have h1 := hpsiL t htL
    have h2 := hpsiH t htH
    have hexpL : Real.exp (-cL * Real.sqrt (Real.log t)) ≤ Real.exp (-c_min * Real.sqrt (Real.log t)) := by
      apply Real.exp_le_exp.mpr
      have : c_min ≤ cL := min_le_left _ _
      nlinarith [Real.sqrt_nonneg (Real.log t)]
    have hexpH : Real.exp (-cH * Real.sqrt (Real.log t)) ≤ Real.exp (-c_min * Real.sqrt (Real.log t)) := by
      apply Real.exp_le_exp.mpr
      have : c_min ≤ cH := min_le_right _ _
      nlinarith [Real.sqrt_nonneg (Real.log t)]
    have hdiff : |psiDiff H L t| ≤ (CL + CH) * t * Real.exp (-c_min * Real.sqrt (Real.log t)) := by
      have heq : psiDiff H L t = (primePsi L Set.univ t - t) - (primePsi H Set.univ t - t) := by
        unfold psiDiff; ring
      rw [heq]
      calc |(primePsi L Set.univ t - t) - (primePsi H Set.univ t - t)|
          ≤ |primePsi L Set.univ t - t| + |primePsi H Set.univ t - t| := abs_sub _ _
        _ ≤ CL * t * Real.exp (-cL * Real.sqrt (Real.log t)) +
              CH * t * Real.exp (-cH * Real.sqrt (Real.log t)) := add_le_add h1 h2
        _ ≤ CL * t * Real.exp (-c_min * Real.sqrt (Real.log t)) +
              CH * t * Real.exp (-c_min * Real.sqrt (Real.log t)) := by gcongr
        _ = (CL + CH) * t * Real.exp (-c_min * Real.sqrt (Real.log t)) := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
    calc |psiDiff H L t| / t ^ 2
        ≤ ((CL + CH) * t * Real.exp (-c_min * Real.sqrt (Real.log t))) / t ^ 2 := by gcongr
      _ = (CL + CH) * (Real.exp (-c_min * Real.sqrt (Real.log t)) / t) := by
          field_simp [ht_pos.ne']
  rw [← Set.Ioc_union_Ioi_eq_Ioi hY₀_gt1.le]
  exact hint_Ioc.union hint_Ioi

/-- Improper integral representation of `-(logDeriv L_q 1).re` via Abel summation + DCT as `σ → 1⁺`. -/
theorem neg_re_logDeriv_quot_one_eq_integral {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s) :
    -(logDeriv L_q 1).re = ∫ t in Set.Ioi (1 : ℝ), psiDiff H L t / t ^ 2 := by
  let a : ℕ → ℂ := fun m ↦
    normCoeff L IdealArithmeticFunction.vonMangoldt m -
      normCoeff H IdealArithmeticFunction.vonMangoldt m
  -- Partial sums of `a` are `O(n ^ 1)` from unconditional fixed-field PNT.
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    obtain ⟨CL, hCL, cL, hcL, XL, hXL, hpsiL⟩ := exists_effective_PNT_fixed L
    obtain ⟨CH, hCH, cH, hcH, XH, hXH, hpsiH⟩ := exists_effective_PNT_fixed H
    refine Asymptotics.IsBigO.of_bound (CL + CH) ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (max XL XH))] with n hn
    have hne : max XL XH ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hnL : XL ≤ (n : ℝ) := (le_max_left _ _).trans hne
    have hnH : XH ≤ (n : ℝ) := (le_max_right _ _).trans hne
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by linarith) hnL
    have hsum : ∑ k ∈ Finset.Icc 1 n, a k = ((psiDiff H L (n : ℝ) : ℝ) : ℂ) := by
      simp_rw [a, normCoeff_vonMangoldt, ← Complex.ofReal_sub, ← Complex.ofReal_sum]
      congr 1
      rw [psiDiff_eq_sum_Icc, Nat.floor_natCast]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, Real.norm_of_nonneg hn_pos.le]
    have h1 := hpsiL (n : ℝ) hnL
    have h2 := hpsiH (n : ℝ) hnH
    have he1 : Real.exp (-cL * Real.sqrt (Real.log (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))])
    have he2 : Real.exp (-cH * Real.sqrt (Real.log (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))])
    have heq : psiDiff H L (n : ℝ) =
        (primePsi L Set.univ (n : ℝ) - (n : ℝ)) - (primePsi H Set.univ (n : ℝ) - (n : ℝ)) := by
      unfold psiDiff; ring
    rw [heq]
    calc |(primePsi L Set.univ (n : ℝ) - (n : ℝ)) - (primePsi H Set.univ (n : ℝ) - (n : ℝ))|
        ≤ |primePsi L Set.univ (n : ℝ) - (n : ℝ)| + |primePsi H Set.univ (n : ℝ) - (n : ℝ)| :=
          abs_sub _ _
      _ ≤ CL * (n : ℝ) * 1 + CH * (n : ℝ) * 1 := by
          have h1' := h1.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
          have h2' := h2.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
          linarith
      _ = (CL + CH) * (n : ℝ) := by ring
  -- Integral identity for every real `σ > 1`.
  have hrep : ∀ σ : ℝ, 1 < σ →
      -(logDeriv L_q (σ : ℂ)).re =
        σ * ∫ t in Set.Ioi (1 : ℝ), psiDiff H L t * t ^ (-(σ + 1)) := fun σ hσ ↦ by
    have hσC : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
    have hS : LSeriesSummable a (σ : ℂ) :=
      (LSeriesSummable_normCoeff_vonMangoldt L hσC).sub
        (LSeriesSummable_normCoeff_vonMangoldt H hσC)
    have hL := LSeries_normCoeff_vonMangoldt_sub_eq hLq hfac hσC
    have hint := LSeries_eq_mul_integral a zero_le_one hσC hS hO
    have hcongr : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
        ((∫ t in Set.Ioi (1 : ℝ), psiDiff H L t * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      have h1 : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), ((psiDiff H L t * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 ≤ t := by linarith [ht.out]
        have hsum : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, a k = ((psiDiff H L t : ℝ) : ℂ) := by
          simp_rw [a, normCoeff_vonMangoldt, ← Complex.ofReal_sub, ← Complex.ofReal_sum]
          congr 1
          exact (psiDiff_eq_sum_Icc H L t).symm
        rw [hsum, show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht0, Complex.ofReal_mul]
      rw [h1]
      have hof := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (1 : ℝ)))
        (f := fun t : ℝ ↦ psiDiff H L t * t ^ (-(σ + 1)))
      simpa only [RCLike.ofReal_eq_complex_ofReal] using hof
    rw [hcongr, ← Complex.ofReal_mul] at hint
    have hre := congrArg Complex.re (hL.symm.trans hint)
    simpa using hre
  -- Pass to the limit `σ → 1⁺` via dominated convergence.
  have hlhs : Tendsto (fun σ : ℝ ↦ -(logDeriv L_q (σ : ℂ)).re) (𝓝[>] (1 : ℝ))
      (𝓝 (-(logDeriv L_q 1).re)) := by
    have hLq1 : L_q 1 ≠ 0 := quot_ne_zero_of_one_le_re hLq hfac le_rfl
    have hcont_ld : ContinuousAt (logDeriv L_q) ((1 : ℝ) : ℂ) := by
      have hd : DifferentiableAt ℂ (fun w ↦ deriv L_q w / L_q w) 1 :=
        ((hLq.analyticAt 1).deriv.differentiableAt).div (hLq 1) hLq1
      have heq : logDeriv L_q = fun w ↦ deriv L_q w / L_q w := by ext w; simp [logDeriv_apply]
      rw [heq]
      simpa using hd.continuousAt
    have hcont : ContinuousAt (fun σ : ℝ ↦ -(logDeriv L_q (σ : ℂ)).re) (1 : ℝ) :=
      (Complex.continuous_re.continuousAt.comp
        (hcont_ld.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))))).neg
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint_dom : IntegrableOn (fun t : ℝ ↦ |psiDiff H L t| / t ^ 2) (Set.Ioi 1) := by
    have h := (integrableOn_psiDiff_div_sq H L).norm
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans ht))]
  have hmeas_psi : AEStronglyMeasurable (fun t : ℝ ↦ psiDiff H L t)
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 := (integrableOn_psiDiff_div_sq H L).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (continuous_pow 2).aestronglyMeasurable
    refine (h1.mul h2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    simp [div_mul_cancel₀ _ (pow_ne_zero 2 ht0)]
  have hint_lim : Tendsto
      (fun σ : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), psiDiff H L t * t ^ (-(σ + 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Set.Ioi (1 : ℝ), psiDiff H L t / t ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ |psiDiff H L t| / t ^ 2) ?_ ?_ hint_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with σ _
      refine hmeas_psi.mul (ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi)
      exact (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_ge1 : (1 : ℝ) ≤ t := ht.out.le
      have ht_pos : (0 : ℝ) < t := zero_lt_one.trans ht
      have hpow : t ^ (-(σ + 1)) ≤ (t ^ 2)⁻¹ := by
        calc t ^ (-(σ + 1))
            ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [hσ.out])
          _ = (t ^ 2)⁻¹ := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
                Real.rpow_natCast]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : (0 : ℝ) < t := zero_lt_one.trans ht
      have hpow_lim : Tendsto (fun σ : ℝ ↦ t ^ (-(σ + 1))) (𝓝[>] (1 : ℝ)) (𝓝 ((t ^ 2)⁻¹)) := by
        have h1 : Tendsto (fun σ : ℝ ↦ -(σ + 1)) (𝓝[>] (1 : ℝ)) (𝓝 (-2 : ℝ)) := by
          have hc : Continuous (fun σ : ℝ ↦ -(σ + 1)) := by fun_prop
          have h1' : Tendsto (fun σ : ℝ ↦ -(σ + 1)) (𝓝[>] (1 : ℝ)) (𝓝 (-((1 : ℝ) + 1))) :=
            (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          rwa [show -((1 : ℝ) + 1) = (-2 : ℝ) by norm_num] at h1'
        have h2 : Tendsto (fun σ : ℝ ↦ t ^ (-(σ + 1))) (𝓝[>] (1 : ℝ)) (𝓝 (t ^ (-2 : ℝ))) :=
          (Real.continuousAt_const_rpow ht_pos.ne').tendsto.comp h1
        rwa [show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
            Real.rpow_natCast]] at h2
      simpa [div_eq_mul_inv] using hpow_lim.const_mul (psiDiff H L t)
  have hrhs : Tendsto (fun σ : ℝ ↦ σ * ∫ t in Set.Ioi (1 : ℝ), psiDiff H L t * t ^ (-(σ + 1)))
      (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Set.Ioi (1 : ℝ), psiDiff H L t / t ^ 2)) := by
    simpa [one_mul] using (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hint_lim
  have hev : (fun σ : ℝ ↦ -(logDeriv L_q (σ : ℂ)).re) =ᶠ[𝓝[>] (1 : ℝ)]
      fun σ : ℝ ↦ σ * ∫ t in Set.Ioi (1 : ℝ), psiDiff H L t * t ^ (-(σ + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ using hrep σ hσ
  exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)

/-- Abel summation identity on `[1, y]`:
`∑_{1 ≤ n ≤ y} (a_L(n) - a_H(n)) (n⁻¹ - y⁻¹) = ∫ t in Ioc 1 y, psiDiff H L t / t ^ 2`. -/
theorem sum_mul_inv_sub_inv_eq_integral (H L : Type*) [Field H] [NumberField H]
    [Field L] [NumberField L] {y : ℝ} (_hy : 1 ≤ y) :
    ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (primeVonMangoldtCoeff L Set.univ n - primeVonMangoldtCoeff H Set.univ n) *
          ((n : ℝ)⁻¹ - y⁻¹) =
      ∫ t in Set.Ioc 1 y, psiDiff H L t / t ^ 2 := by
  let c : ℕ → ℝ := fun n ↦ primeVonMangoldtCoeff L Set.univ n - primeVonMangoldtCoeff H Set.univ n
  have hc0 : c 0 = 0 := by simp [c]
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) y, DifferentiableAt ℝ (fun x : ℝ ↦ x⁻¹) t :=
    fun t ht ↦ differentiableAt_inv (by linarith [ht.1])
  have hderiv_eq : ∀ t ∈ Set.Icc (1 : ℝ) y, deriv (fun x : ℝ ↦ x⁻¹) t = -(t ^ 2)⁻¹ :=
    fun t ht ↦ (hasDerivAt_inv (by linarith [ht.1])).deriv
  have hint_deriv : IntegrableOn (deriv (fun x : ℝ ↦ x⁻¹)) (Set.Icc 1 y) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc 1 y) := fun t ht ↦
      ((((continuous_pow 2).continuousAt).inv₀ (pow_ne_zero 2 (by linarith [ht.1]))).neg).continuousWithinAt
    exact (hcont.integrableOn_Icc).congr_fun (fun t ht ↦ (hderiv_eq t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 y hdiff hint_deriv
  have hsum_zero : ∀ m : ℕ, ∑ k ∈ Finset.Icc 0 m, c k = ∑ k ∈ Finset.Icc 1 m, c k := fun m ↦ by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le m), Finset.sum_insert (by simp),
      hc0, zero_add, zero_add]
  have hsum_f : ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, (k : ℝ)⁻¹ * c k =
      ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (k : ℝ)⁻¹ * c k := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.sum_insert (by simp),
      hc0, mul_zero, zero_add, zero_add]
  have hint_eq : ∫ t in Set.Ioc 1 y, deriv (fun x : ℝ ↦ x⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      - ∫ t in Set.Ioc 1 y, psiDiff H L t / t ^ 2 := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hderiv_eq t (Set.Ioc_subset_Icc_self ht), hsum_zero ⌊t⌋₊, ← psiDiff_eq_sum_Icc H L t]
    ring
  rw [hsum_f, hsum_zero ⌊y⌋₊, hint_eq, sub_neg_eq_add] at habel
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n * ((n : ℝ)⁻¹ - y⁻¹) =
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ)⁻¹ * c n) - y⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, c n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsplit, habel]
  ring

/-- **Interface glue for `Lib.Analytic.PrimeSelection`**:
The partial sum `z ↦ ∑_{1 ≤ n ≤ z} (a_L(n) - a_H(n)) (n⁻¹ - z⁻¹)` tends to `-(logDeriv L_q 1).re`
as `z → ∞`. -/
theorem tendsto_partialSum_sub {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s) :
    Tendsto
      (fun z : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊,
        (primeVonMangoldtCoeff L Set.univ n - primeVonMangoldtCoeff H Set.univ n) *
          ((n : ℝ)⁻¹ - z⁻¹))
      atTop (𝓝 (-(logDeriv L_q 1).re)) := by
  rw [neg_re_logDeriv_quot_one_eq_integral hLq hfac]
  have hint := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) (integrableOn_psiDiff_div_sq H L)
    tendsto_id
  refine hint.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  dsimp only [id]
  rw [intervalIntegral.integral_of_le hz, ← sum_mul_inv_sub_inv_eq_integral H L hz]

end QuotientIdentities

end Lib.EffectivePIT
