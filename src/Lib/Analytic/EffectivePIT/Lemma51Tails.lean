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
# Exceptional-zero exclusion and tail bounds for quadratic twists

For any fixed number field `H` and nonzero `β : 𝓞 H` (`β = 1` gives the standard quadratic twists
`L_{H, d}`; `H(√β) = K(ζ_{2^{v+1}})` gives the extra twist `ψ₂ · χ_{-d} ∘ N_K`), this module
proves:
1. Exact partial-summation and improper-integral identities:
   - `-(logDeriv L_q 1).re = ∫ t in Set.Ioi 1, psiDiff H L t / t ^ 2`
   - `tailSum H L L_q y = - ∫ t in Set.Ioi y, psiDiff H L t / t ^ 2`
2. Explicit exponential-root tail integration:
   - `∫ t in Set.Ioi y, exp (-c * √(log t)) / t ≤ (4 / c ^ 2) * exp (-(c / 2) * √(log y))`
3. **Exclusion & tail bounds (`lemma51_exclusion_and_tails`, `lemma51_standard`)**
   parameterized by an arbitrary `Q ≥ Q₀(H, β)` (supporting both `Q = x` and `Q = x^6`):
   - At most one odd prime `d ≤ Q` (unramified in `H`, `¬ d ∣ N(β)`) has a real zero of
     `quadLOf H _` in `[1 - c_H / log Q, 1)`.
   - Every non-exceptional prime `d ≤ Q` has `quadLOf H _ z ≠ 0` on the full complex disk
     `‖z - 1‖ ≤ c_H / log Q`.
   - Every non-exceptional prime `d` with `Q ≤ 3 * d` and `d ≤ Q` (in particular `Q / 2 ≤ d ≤ Q`)
     satisfies both:
     - `(7)`: `‖logDeriv (quadLOf H _) 1‖ ≤ C_H * (log Q) ^ 2`
     - `(6)`: `∀ y ≥ exp ((log Q) ^ 3), |tailSum H (quadField H β d) (quadLOf H _) y| ≤ C_H * exp (-c'_H * √(log y))`.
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

/-- The Lemma 5.1 tail sum
`S(y) = ∑_{1 ≤ n ≤ y} (a_L(n) - a_H(n)) (n⁻¹ - y⁻¹) + Re (L_q'(1) / L_q(1))`. -/
def tailSum (H L : Type*) [Field H] [NumberField H] [Field L] [NumberField L]
    (L_q : ℂ → ℂ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
    (primeVonMangoldtCoeff L Set.univ n - primeVonMangoldtCoeff H Set.univ n) * ((n : ℝ)⁻¹ - y⁻¹) +
    (logDeriv L_q 1).re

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

/-- Tail integral formula for `S(y)`:
`tailSum H L L_q y = - ∫ t in Set.Ioi y, psiDiff H L t / t ^ 2`. -/
theorem tailSum_eq_neg_integral {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s)
    {y : ℝ} (hy : 1 ≤ y) :
    tailSum H L L_q y = - ∫ t in Set.Ioi y, psiDiff H L t / t ^ 2 := by
  unfold tailSum
  rw [sum_mul_inv_sub_inv_eq_integral H L hy]
  have h1 := neg_re_logDeriv_quot_one_eq_integral hLq hfac
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), psiDiff H L t / t ^ 2 =
      (∫ t in Set.Ioc 1 y, psiDiff H L t / t ^ 2) +
        (∫ t in Set.Ioi y, psiDiff H L t / t ^ 2) := by
    have hint := integrableOn_psiDiff_div_sq H L
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy] at hint ⊢
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.subset_union_left) (hint.mono_set Set.subset_union_right)
  linarith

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

/-- `limUnder` form of `tendsto_partialSum_sub`, identifying `PrimeSelection`'s `twistConst` with
`-(logDeriv L_q 1).re` (analogous to `New.General`'s `crossConst_rat_eq_re_logDerivMean`). -/
theorem limUnder_partialSum_sub {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s) :
    limUnder atTop
      (fun z : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊,
        (primeVonMangoldtCoeff L Set.univ n - primeVonMangoldtCoeff H Set.univ n) *
          ((n : ℝ)⁻¹ - z⁻¹)) = -(logDeriv L_q 1).re :=
  (tendsto_partialSum_sub hLq hfac).limUnder_eq

/-- General exponential-root bound on `|tailSum H L L_q y|` from a tail bound on `|psiDiff H L t|`. -/
theorem abs_tailSum_le_of_psiDiff_bound {L_q : ℂ → ℂ} (hLq : Differentiable ℂ L_q)
    (hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s)
    {y C c : ℝ} (hy : 1 < y) (hC : 0 ≤ C) (hc : 0 < c)
    (hpsi : ∀ t : ℝ, y < t → |psiDiff H L t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t))) :
    |tailSum H L L_q y| ≤ C * (4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt (Real.log y)) := by
  rw [tailSum_eq_neg_integral hLq hfac hy.le, abs_neg]
  have hint_psi : IntegrableOn (fun t : ℝ ↦ psiDiff H L t / t ^ 2) (Set.Ioi y) :=
    (integrableOn_psiDiff_div_sq H L).mono_set (Set.Ioi_subset_Ioi hy.le)
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C * (Real.exp (-c * Real.sqrt (Real.log t)) / t))
      (Set.Ioi y) :=
    (integrableOn_expNegSqrtLog_div hc hy).const_mul C
  have hnorm_le : |∫ t in Set.Ioi y, psiDiff H L t / t ^ 2| ≤
      ∫ t in Set.Ioi y, C * (Real.exp (-c * Real.sqrt (Real.log t)) / t) := by
    calc |∫ t in Set.Ioi y, psiDiff H L t / t ^ 2|
        = ‖∫ t in Set.Ioi y, psiDiff H L t / t ^ 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi y, ‖psiDiff H L t / t ^ 2‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi y, C * (Real.exp (-c * Real.sqrt (Real.log t)) / t) := by
          refine setIntegral_mono_on hint_psi.norm hint_dom measurableSet_Ioi fun t ht ↦ ?_
          have ht_pos : 0 < t := zero_lt_one.trans (hy.trans ht)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
          calc |psiDiff H L t| / t ^ 2
              ≤ (C * t * Real.exp (-c * Real.sqrt (Real.log t))) / t ^ 2 := by gcongr; exact hpsi t ht
            _ = C * (Real.exp (-c * Real.sqrt (Real.log t)) / t) := by field_simp [ht_pos.ne']
  rw [integral_const_mul] at hnorm_le
  calc |∫ t in Set.Ioi y, psiDiff H L t / t ^ 2|
      ≤ C * ∫ t in Set.Ioi y, Real.exp (-c * Real.sqrt (Real.log t)) / t := hnorm_le
    _ ≤ C * ((4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt (Real.log y))) :=
        mul_le_mul_of_nonneg_left (integral_Ioi_expNegSqrtLog_div_le hc hy) hC
    _ = C * (4 / c ^ 2) * Real.exp (-(c / 2) * Real.sqrt (Real.log y)) := by ring

end QuotientIdentities

/-! ### Part 4: Combined exclusion, complex-disk non-vanishing, and tail bounds -/

section Lemma51

/-- **Exceptional-zero exclusion and tail bounds** (general quadratic twist `H(√(-d * β))` for
arbitrary `Q ≥ Q₀`, supporting `Q = x`, `Q = x^6`, and both `β = 1` and `ψ₂ · χ_{-d} ∘ N_K`):
For any fixed number field `H` and any nonzero `β : 𝓞 H`, there exist explicit positive constants
`c_H, C_H, c'_H > 0` and threshold `Q₀ ≥ 3` (depending ONLY on `H` and `β`) such that for every
`Q ≥ Q₀`:
1. **(Biquadratic exclusion)** Among all odd primes `d ≤ Q` with `¬ (d : ℤ) ∣ discr H` and
   `¬ d ∣ (Algebra.norm ℤ β).natAbs`, **at most one** prime `d` has a real zero of `quadLOf H _` in
   `[1 - c_H / Real.log Q, 1)`.
2. **(Full complex-disk non-vanishing)** For every non-exceptional prime `d ≤ Q`,
   `quadLOf H _ z ≠ 0` for all `z : ℂ` with `‖z - 1‖ ≤ c_H / Real.log Q`.
3. **(Tail bounds `(7)` and `(6)`)** For every non-exceptional prime `d` with `Q ≤ 3 * d` and `d ≤ Q`
   (in particular for every dyadic prime `Q / 2 ≤ d ≤ Q`):
   - `(7)`: `‖logDeriv (quadLOf H _) 1‖ ≤ C_H * (Real.log Q) ^ 2`
   - `(6)`: `∀ y ≥ Real.exp ((Real.log Q) ^ 3), |tailSum H (quadField H β d) (quadLOf H _) y| ≤ C_H * Real.exp (-c'_H * Real.sqrt (Real.log y))`. -/
theorem lemma51_exclusion_and_tails (H : Type) [Field H] [NumberField H]
    (β : 𝓞 H) (hβ0 : β ≠ 0) :
    ∃ c_H > 0, ∃ C_H > 0, ∃ c'_H > 0, ∃ Q₀ ≥ (3 : ℝ),
      ∀ (Q : ℝ), Q₀ ≤ Q →
        -- (1) At most one exceptional odd prime `d ≤ Q`
        (∀ {d₁ d₂ : ℕ}
          (hd₁ : d₁.Prime) (_ : d₁ ≠ 2) (_ : (d₁ : ℝ) ≤ Q)
          (hunram₁ : ¬ (d₁ : ℤ) ∣ discr H) (hβ₁ : ¬ d₁ ∣ (Algebra.norm ℤ β).natAbs)
          (hd₂ : d₂.Prime) (_ : d₂ ≠ 2) (_ : (d₂ : ℝ) ≤ Q)
          (hunram₂ : ¬ (d₂ : ℤ) ∣ discr H) (hβ₂ : ¬ d₂ ∣ (Algebra.norm ℤ β).natAbs)
          {r₁ r₂ : ℝ},
          (1 - c_H / Real.log Q ≤ r₁ ∧ r₁ < 1) →
          (1 - c_H / Real.log Q ≤ r₂ ∧ r₂ < 1) →
          quadLOf H (not_isSquare_neg_prime_mul hd₁ hunram₁ hβ₁) (r₁ : ℂ) = 0 →
          quadLOf H (not_isSquare_neg_prime_mul hd₂ hunram₂ hβ₂) (r₂ : ℂ) = 0 →
          d₁ = d₂) ∧
        -- (2) Full complex-disk non-vanishing for every non-exceptional prime `d ≤ Q`
        (∀ {d : ℕ} (hd : d.Prime) (_ : (d : ℝ) ≤ Q)
          (hunram : ¬ (d : ℤ) ∣ discr H) (hβ : ¬ d ∣ (Algebra.norm ℤ β).natAbs),
          (∀ r : ℝ, 1 - c_H / Real.log Q ≤ r → r < 1 →
            quadLOf H (not_isSquare_neg_prime_mul hd hunram hβ) (r : ℂ) ≠ 0) →
          ∀ z : ℂ, ‖z - 1‖ ≤ c_H / Real.log Q →
            quadLOf H (not_isSquare_neg_prime_mul hd hunram hβ) z ≠ 0) ∧
        -- (3) Bounds (7) and (6) for every non-exceptional prime `d` with `Q ≤ 3 * d` and `d ≤ Q`
        (∀ {d : ℕ} (hd : d.Prime) (_ : Q ≤ 3 * (d : ℝ)) (_ : (d : ℝ) ≤ Q)
          (hunram : ¬ (d : ℤ) ∣ discr H) (hβ : ¬ d ∣ (Algebra.norm ℤ β).natAbs),
          (∀ r : ℝ, 1 - c_H / Real.log Q ≤ r → r < 1 →
            quadLOf H (not_isSquare_neg_prime_mul hd hunram hβ) (r : ℂ) ≠ 0) →
          ‖logDeriv (quadLOf H (not_isSquare_neg_prime_mul hd hunram hβ)) 1‖ ≤
            C_H * (Real.log Q) ^ 2 ∧
          ∀ y : ℝ, Real.exp ((Real.log Q) ^ 3) ≤ y →
            |tailSum H (quadField H β d)
              (quadLOf H (not_isSquare_neg_prime_mul hd hunram hβ)) y| ≤
              C_H * Real.exp (-c'_H * Real.sqrt (Real.log y))) := by
  let nH : ℕ := Module.finrank ℚ H
  let c_H : ℝ := twistExclusionConst H β
  have hc_H_pos : 0 < c_H := twistExclusionConst_pos H hβ0
  have hc_H_le : c_H ≤ zfrConstant (2 * nH) := twistExclusionConst_le_zfrConstant H hβ0
  obtain ⟨c_base, hc_base_pos, hc_base_le, hno_H⟩ := exists_noRealZeroIn H nH
  obtain ⟨C_Hpnt, hC_Hpnt, c'_Hpnt, hc'_Hpnt, X_H, hX_H3, hpsiH⟩ := exists_effective_PNT_fixed H
  let C_pre : ℝ := 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * |(Algebra.norm ℤ β : ℝ)| ^ 4
  have hNβ_ge : (1 : ℝ) ≤ |(Algebra.norm ℤ β : ℝ)| := by
    have : (1 : ℝ) ≤ ((Algebra.norm ℤ β).natAbs : ℝ) := by
      exact_mod_cast natAbs_norm_pos_of_ne_zero hβ0
    simpa [Int.cast_abs] using this
  have hD_ge : (1 : ℝ) ≤ |(discr H : ℝ)| := one_le_abs_discr H
  have hCpre_ge : (3 : ℝ) ≤ C_pre := by
    dsimp only [C_pre]
    have h123 : (1 : ℝ) ≤ |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * |(Algebra.norm ℤ β : ℝ)| ^ 4 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD_ge) (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ hNβ_ge)
    linarith
  let K_log : ℝ := Real.log C_pre + 4 * (nH : ℝ)
  have hKlog_pos : 0 < K_log := by
    have : 0 < Real.log C_pre := Real.log_pos (by linarith)
    positivity
  let L_H : ℝ := Real.log (3 * |(discr H : ℝ)|)
  have hLH_ge1 : 1 ≤ L_H := by simpa [logScale_zero] using one_le_logScale H 0
  let C_7 : ℝ := logDerivConstantOf (2 * nH) c_H * K_log ^ 2 +
      logDerivConstantOf nH c_base * L_H ^ 2
  have hC7_pos : 0 < C_7 := by
    have h1 : 0 < logDerivConstantOf (2 * nH) c_H * K_log ^ 2 :=
      mul_pos (logDerivConstantOf_pos _ hc_H_pos) (sq_pos_of_pos hKlog_pos)
    have h2 : 0 < logDerivConstantOf nH c_base * L_H ^ 2 :=
      mul_pos (logDerivConstantOf_pos _ hc_base_pos) (by positivity)
    linarith
  let c_min : ℝ := min (pntExpOf c_H) c'_Hpnt
  have hc_min_pos : 0 < c_min := lt_min (pntExpOf_pos hc_H_pos) hc'_Hpnt
  let C_tot : ℝ := pntCOf (2 * nH) c_H + C_Hpnt
  have hCtot_pos : 0 < C_tot := add_pos (pntCOf_pos _ hc_H_pos) hC_Hpnt
  let C_6 : ℝ := C_tot * (4 / c_min ^ 2)
  have hC6_pos : 0 < C_6 := by positivity
  let C_H : ℝ := max C_7 C_6
  let c'_H : ℝ := c_min / 2
  let logQ₀ : ℝ := max (max 1 ((c_H / c_base) * L_H))
      (max (pntThresholdOf c_H * K_log ^ 2) (Real.log X_H))
  let Q₀ : ℝ := max 3 (Real.exp logQ₀)
  refine ⟨c_H, hc_H_pos, C_H, lt_of_lt_of_le hC7_pos (le_max_left _ _),
    c'_H, div_pos hc_min_pos (by norm_num), Q₀, le_max_left _ _, fun Q hQ ↦ ?_⟩
  have hQ3 : 3 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : 0 < Q := by linarith
  have hlogQ_ge : logQ₀ ≤ Real.log Q :=
    (Real.le_log_iff_exp_le hQ_pos).mpr ((le_max_right _ _).trans hQ)
  have hlogQ_ge1 : 1 ≤ Real.log Q :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hlogQ_ge
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Biquadratic exclusion
    intro d₁ d₂ hd₁ hd₁_odd hd₁_Q hunram₁ hβ₁ hd₂ hd₂_odd hd₂_Q hunram₂ hβ₂ r₁ r₂ hr₁ hr₂ hz₁ hz₂
    exact atMostOne_exceptional_prime_twist_explicit H hβ0 hQ3 hd₁ hd₁_odd hd₁_Q hunram₁ hβ₁
      hd₂ hd₂_odd hd₂_Q hunram₂ hβ₂ hr₁ hr₂ hz₁ hz₂
  · -- (2) Full complex-disk non-vanishing
    intro d hd hd_Q hunram hβ hno_real z hz
    exact quadLOf_ne_zero_of_norm_sub_one_le H hβ0 hQ3 hd hd_Q hunram hβ hno_real hz
  · -- (3) Bounds (7) and (6) for non-exceptional `d` with `Q ≤ 3 * d` and `d ≤ Q`
    intro d hd hd_lo hd_Q hunram hβ hno_real
    let hna := not_isSquare_neg_prime_mul hd hunram hβ
    let L := quadField H β d
    let L_q := quadLOf H hna
    have hLq_diff : Differentiable ℂ L_q := differentiable_quadLOf H hna
    have hfac : ∀ s : ℂ, s ≠ 1 → dedekindZetaC L s = dedekindZetaC H s * L_q s :=
      fun _ hs ↦ dedekindZetaC_quadFieldOf_eq_mul H hna hs
    have hdegL : Module.finrank ℚ L ≤ 2 * nH := by
      have h1 : Module.finrank ℚ L = Module.finrank ℚ H * Module.finrank H L :=
        (Module.finrank_mul_finrank ℚ H L).symm
      rw [h1, show L = quadFieldOf H (-(d : H) * (β : H)) from rfl, finrank_quadFieldOf H hna]
      dsimp only [nH]
      omega
    -- Lower bound: `Real.log Q ≤ Real.log (3 * |discr L|)`.
    have hlogL_ge : Real.log Q ≤ Real.log (3 * |(discr L : ℝ)|) := by
      have hd_le := prime_le_abs_discr_quadField H hd hunram hβ
      exact Real.log_le_log hQ_pos (by linarith)
    -- Upper bound: `Real.log (3 * |discr L|) ≤ K_log * Real.log Q`.
    have hlogL_le : Real.log (3 * |(discr L : ℝ)|) ≤ K_log * Real.log Q := by
      have hnH1 : 1 ≤ nH := Module.finrank_pos
      have hd_le := abs_discr_quadField_le H hβ0 hd hunram hβ
      have h4_pow : (4 : ℝ) ^ nH ≤ (4 : ℝ) ^ (4 * nH) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hD4 : |(discr H : ℝ)| ^ 2 ≤ |(discr H : ℝ)| ^ 4 :=
        pow_le_pow_right₀ hD_ge (by norm_num)
      have hN4 : |(Algebra.norm ℤ β : ℝ)| ≤ |(Algebra.norm ℤ β : ℝ)| ^ 4 :=
        le_self_pow₀ hNβ_ge (by norm_num)
      have hQ4 : Q ^ nH ≤ Q ^ (4 * nH) := pow_le_pow_right₀ (by linarith) (by omega)
      have h3D : 3 * |(discr L : ℝ)| ≤ C_pre * Q ^ (4 * nH) := by
        calc 3 * |(discr L : ℝ)|
            ≤ 3 * (|(discr H : ℝ)| ^ 2 * (4 * (d : ℝ)) ^ nH * |(Algebra.norm ℤ β : ℝ)|) := by gcongr
          _ ≤ 3 * (|(discr H : ℝ)| ^ 2 * (4 * Q) ^ nH * |(Algebra.norm ℤ β : ℝ)|) := by gcongr
          _ = 3 * |(discr H : ℝ)| ^ 2 * (4 : ℝ) ^ nH * |(Algebra.norm ℤ β : ℝ)| * Q ^ nH := by
                rw [mul_pow]; ring
          _ ≤ 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * |(Algebra.norm ℤ β : ℝ)| ^ 4 *
                Q ^ (4 * nH) := by gcongr
          _ = C_pre * Q ^ (4 * nH) := rfl
      calc Real.log (3 * |(discr L : ℝ)|)
          ≤ Real.log (C_pre * Q ^ (4 * nH)) :=
            Real.log_le_log (by linarith [one_le_abs_discr L]) h3D
        _ = Real.log C_pre + (4 * nH : ℕ) * Real.log Q := by
            rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
        _ ≤ K_log * Real.log Q := by
            dsimp only [K_log]
            push_cast
            have hCpre_ge1 : (1 : ℝ) ≤ C_pre := by linarith
            have := le_mul_of_one_le_right (Real.log_nonneg hCpre_ge1) hlogQ_ge1
            linarith
    -- Deduce `NoRealZeroIn L c_H`.
    have hno_L : NoRealZeroIn L c_H := by
      intro r hr_lo hr_lt
      have hr_Q : 1 - c_H / Real.log Q ≤ r := by
        have : c_H / Real.log (3 * |(discr L : ℝ)|) ≤ c_H / Real.log Q :=
          div_le_div_of_nonneg_left hc_H_pos.le (by linarith) hlogL_ge
        linarith
      have hLq_nz : L_q (r : ℂ) ≠ 0 := hno_real r hr_Q hr_lt
      have hr_H : 1 - c_base / L_H ≤ r := by
        have h1 : (c_H / c_base) * L_H ≤ Real.log Q :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans hlogQ_ge
        have h2 : c_H / Real.log Q ≤ c_base / L_H := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have h3 := mul_le_mul_of_nonneg_left h1 hc_base_pos.le
          have hcancel : c_base * ((c_H / c_base) * L_H) = c_H * L_H := by
            field_simp [hc_base_pos.ne']
          linarith
        linarith
      have hH_nz : dedekindZetaC H (r : ℂ) ≠ 0 := hno_H r hr_H hr_lt
      have hr1 : (r : ℂ) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [hfac (r : ℂ) hr1]
      exact mul_ne_zero hH_nz hLq_nz
    constructor
    · -- Bound (7): `‖logDeriv L_q 1‖ ≤ C_H * (Real.log Q) ^ 2`
      rw [logDeriv_quot_eq_sub hLq_diff hfac le_rfl]
      have hL1 := norm_logDeriv_entireDedekindZeta_one_le_of_noRealZeroIn (K := L)
        hc_H_pos hc_H_le hdegL hno_L
      have hH1 := norm_logDeriv_entireDedekindZeta_one_le_of_noRealZeroIn (K := H)
        hc_base_pos hc_base_le le_rfl hno_H
      have hlogL_sq : (Real.log (3 * |(discr L : ℝ)|)) ^ 2 ≤ K_log ^ 2 * (Real.log Q) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [one_le_logScale L 0, logScale_zero L]) hlogL_le 2
      have h1_le_logQ2 : (1 : ℝ) ≤ (Real.log Q) ^ 2 := one_le_pow₀ hlogQ_ge1
      calc ‖logDeriv (entireDedekindZeta L) 1 - logDeriv (entireDedekindZeta H) 1‖
          ≤ ‖logDeriv (entireDedekindZeta L) 1‖ + ‖logDeriv (entireDedekindZeta H) 1‖ :=
            norm_sub_le _ _
        _ ≤ logDerivConstantOf (2 * nH) c_H * (Real.log (3 * |(discr L : ℝ)|)) ^ 2 +
              logDerivConstantOf nH c_base * L_H ^ 2 := add_le_add hL1 hH1
        _ ≤ logDerivConstantOf (2 * nH) c_H * (K_log ^ 2 * (Real.log Q) ^ 2) +
              (logDerivConstantOf nH c_base * L_H ^ 2) * (Real.log Q) ^ 2 := by
            have hA := mul_le_mul_of_nonneg_left hlogL_sq (logDerivConstantOf_pos (2 * nH) hc_H_pos).le
            have hB := le_mul_of_one_le_right
              (mul_nonneg (logDerivConstantOf_pos nH hc_base_pos).le (sq_nonneg L_H)) h1_le_logQ2
            linarith
        _ = C_7 * (Real.log Q) ^ 2 := by dsimp only [C_7]; ring
        _ ≤ C_H * (Real.log Q) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    · -- Bound (6): `|tailSum H L L_q y| ≤ C_H * Real.exp (-c'_H * Real.sqrt (Real.log y))`
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
      have hlogy_ge : (Real.log Q) ^ 3 ≤ Real.log y :=
        (Real.le_log_iff_exp_le hy_pos).mpr hy
      have hlogy_ge1 : 1 ≤ Real.log y := (one_le_pow₀ hlogQ_ge1).trans hlogy_ge
      have hy_gt1 : 1 < y := by
        have : Real.exp 0 < Real.exp (Real.log y) := Real.exp_lt_exp.mpr (by linarith)
        simpa [Real.exp_log hy_pos] using this
      have hy_geXH : X_H ≤ y := by
        have h1 : Real.log X_H ≤ Real.log Q :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hlogQ_ge
        have h2 : Real.log Q ≤ (Real.log Q) ^ 3 := le_self_pow₀ hlogQ_ge1 (by norm_num)
        have h3 : Real.log X_H ≤ Real.log y := h1.trans (h2.trans hlogy_ge)
        exact (Real.log_le_log_iff (by linarith) hy_pos).mp h3
      have hpsi_tail : ∀ t : ℝ, y < t →
          |psiDiff H L t| ≤ C_tot * t * Real.exp (-c_min * Real.sqrt (Real.log t)) := fun t ht ↦ by
        have ht_geXH : X_H ≤ t := hy_geXH.trans ht.le
        have ht3 : 3 ≤ t := hX_H3.trans ht_geXH
        have hlogt_ge : (Real.log Q) ^ 3 ≤ Real.log t :=
          hlogy_ge.trans (Real.log_le_log hy_pos ht.le)
        have hthresh : pntThresholdOf c_H * (Real.log (3 * |(discr L : ℝ)|)) ^ 2 ≤ Real.log t := by
          have h1 : pntThresholdOf c_H * K_log ^ 2 ≤ Real.log Q :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans hlogQ_ge
          have hlogL_sq : (Real.log (3 * |(discr L : ℝ)|)) ^ 2 ≤ K_log ^ 2 * (Real.log Q) ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by linarith [one_le_logScale L 0, logScale_zero L]) hlogL_le 2
          calc pntThresholdOf c_H * (Real.log (3 * |(discr L : ℝ)|)) ^ 2
              ≤ pntThresholdOf c_H * (K_log ^ 2 * (Real.log Q) ^ 2) :=
                mul_le_mul_of_nonneg_left hlogL_sq (pntThresholdOf_pos hc_H_pos).le
            _ = (pntThresholdOf c_H * K_log ^ 2) * (Real.log Q) ^ 2 := by ring
            _ ≤ Real.log Q * (Real.log Q) ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = (Real.log Q) ^ 3 := by ring
            _ ≤ Real.log t := hlogt_ge
        have hL_pnt := abs_primePsi_sub_le_of_noRealZeroIn hc_H_pos hc_H_le hdegL hno_L ht3 hthresh
        have hH_pnt := hpsiH t ht_geXH
        have heL : Real.exp (-pntExpOf c_H * Real.sqrt (Real.log t)) ≤
            Real.exp (-c_min * Real.sqrt (Real.log t)) := by
          apply Real.exp_le_exp.mpr
          have : c_min ≤ pntExpOf c_H := min_le_left _ _
          nlinarith [Real.sqrt_nonneg (Real.log t)]
        have heH : Real.exp (-c'_Hpnt * Real.sqrt (Real.log t)) ≤
            Real.exp (-c_min * Real.sqrt (Real.log t)) := by
          apply Real.exp_le_exp.mpr
          have : c_min ≤ c'_Hpnt := min_le_right _ _
          nlinarith [Real.sqrt_nonneg (Real.log t)]
        have heq : psiDiff H L t = (primePsi L Set.univ t - t) - (primePsi H Set.univ t - t) := by
          unfold psiDiff; ring
        rw [heq]
        have ht0 : 0 ≤ t := by linarith
        calc |(primePsi L Set.univ t - t) - (primePsi H Set.univ t - t)|
            ≤ |primePsi L Set.univ t - t| + |primePsi H Set.univ t - t| := abs_sub _ _
          _ ≤ pntCOf (2 * nH) c_H * t * Real.exp (-pntExpOf c_H * Real.sqrt (Real.log t)) +
                C_Hpnt * t * Real.exp (-c'_Hpnt * Real.sqrt (Real.log t)) := add_le_add hL_pnt hH_pnt
          _ ≤ pntCOf (2 * nH) c_H * t * Real.exp (-c_min * Real.sqrt (Real.log t)) +
                C_Hpnt * t * Real.exp (-c_min * Real.sqrt (Real.log t)) := by
              have hA := mul_le_mul_of_nonneg_left heL
                (mul_nonneg (pntCOf_pos (2 * nH) hc_H_pos).le ht0)
              have hB := mul_le_mul_of_nonneg_left heH (mul_nonneg hC_Hpnt.le ht0)
              linarith
          _ = C_tot * t * Real.exp (-c_min * Real.sqrt (Real.log t)) := by dsimp only [C_tot]; ring
      have hbound := abs_tailSum_le_of_psiDiff_bound hLq_diff hfac hy_gt1 hCtot_pos.le
        hc_min_pos hpsi_tail
      calc |tailSum H L L_q y|
          ≤ C_6 * Real.exp (-c'_H * Real.sqrt (Real.log y)) := by
            simpa [C_6, c'_H, neg_mul] using hbound
        _ ≤ C_H * Real.exp (-c'_H * Real.sqrt (Real.log y)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Specialization of `lemma51_exclusion_and_tails` to `β = 1` (the standard quadratic twist
`L_{H, d}` of `H(√(-d)) / H`). -/
theorem lemma51_standard (H : Type) [Field H] [NumberField H] :
    ∃ c_H > 0, ∃ C_H > 0, ∃ c'_H > 0, ∃ Q₀ ≥ (3 : ℝ),
      ∀ (Q : ℝ), Q₀ ≤ Q →
        (∀ {d₁ d₂ : ℕ}
          (hd₁ : d₁.Prime) (_ : d₁ ≠ 2) (_ : (d₁ : ℝ) ≤ Q)
          (hunram₁ : ¬ (d₁ : ℤ) ∣ discr H)
          (hd₂ : d₂.Prime) (_ : d₂ ≠ 2) (_ : (d₂ : ℝ) ≤ Q)
          (hunram₂ : ¬ (d₂ : ℤ) ∣ discr H)
          {r₁ r₂ : ℝ},
          (1 - c_H / Real.log Q ≤ r₁ ∧ r₁ < 1) →
          (1 - c_H / Real.log Q ≤ r₂ ∧ r₂ < 1) →
          quadLOf H (not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd₁ hunram₁ (by simp [hd₁.ne_one])) (r₁ : ℂ) = 0 →
          quadLOf H (not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd₂ hunram₂ (by simp [hd₂.ne_one])) (r₂ : ℂ) = 0 →
          d₁ = d₂) ∧
        (∀ {d : ℕ} (hd : d.Prime) (_ : (d : ℝ) ≤ Q) (hunram : ¬ (d : ℤ) ∣ discr H),
          (∀ r : ℝ, 1 - c_H / Real.log Q ≤ r → r < 1 →
            quadLOf H (not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd hunram (by simp [hd.ne_one])) (r : ℂ) ≠ 0) →
          ∀ z : ℂ, ‖z - 1‖ ≤ c_H / Real.log Q →
            quadLOf H (not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd hunram (by simp [hd.ne_one])) z ≠ 0) ∧
        (∀ {d : ℕ} (hd : d.Prime) (_ : Q / 2 ≤ (d : ℝ)) (_ : (d : ℝ) ≤ Q)
          (hunram : ¬ (d : ℤ) ∣ discr H),
          (∀ r : ℝ, 1 - c_H / Real.log Q ≤ r → r < 1 →
            quadLOf H (not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd hunram (by simp [hd.ne_one])) (r : ℂ) ≠ 0) →
          ‖logDeriv (quadLOf H (not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd hunram (by simp [hd.ne_one]))) 1‖ ≤
            C_H * (Real.log Q) ^ 2 ∧
          ∀ y : ℝ, Real.exp ((Real.log Q) ^ 3) ≤ y →
            |tailSum H (quadField H 1 d)
              (quadLOf H (not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd hunram (by simp [hd.ne_one]))) y| ≤
              C_H * Real.exp (-c'_H * Real.sqrt (Real.log y))) := by
  obtain ⟨c_H, hc_H, C_H, hC_H, c'_H, hc'_H, Q₀, hQ₀, hmain⟩ :=
    lemma51_exclusion_and_tails H (1 : 𝓞 H) one_ne_zero
  refine ⟨c_H, hc_H, C_H, hC_H, c'_H, hc'_H, Q₀, hQ₀, fun Q hQ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hmain Q hQ
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ hd₁ hd₁_odd hd₁_Q hunram₁ hd₂ hd₂_odd hd₂_Q hunram₂ r₁ r₂ hr₁ hr₂ hz₁ hz₂
    exact h1 hd₁ hd₁_odd hd₁_Q hunram₁ (by simp [hd₁.ne_one]) hd₂ hd₂_odd hd₂_Q hunram₂
      (by simp [hd₂.ne_one]) hr₁ hr₂ hz₁ hz₂
  · intro d hd hd_Q hunram hno z hz
    exact h2 hd hd_Q hunram (by simp [hd.ne_one]) hno z hz
  · intro d hd hd_lo hd_Q hunram hno
    exact h3 hd (by linarith) hd_Q hunram (by simp [hd.ne_one]) hno

end Lemma51

end Lib.EffectivePIT
