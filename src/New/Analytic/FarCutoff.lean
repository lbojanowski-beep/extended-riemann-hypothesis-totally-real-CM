module

import Lib.Analytic.EntireLFunction
public import Lib.Analytic.PrimeNumberTheorem.Tauberian
public import Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
public import New.Analytic.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.NormCoeff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Ideal
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Lipschitz
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Mellin
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.SummatoryTail
import TauCeti.NumberTheory.Chebyshev.DeLaValleePoussin
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.EulerKronecker
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# Far cut-off bounds and constant identification for smoothed tower prime sums

This file establishes the far cut-off decay (`O((log y) ^ (-B))` for every `B : ℕ`) and the
unique evaluation of the constant term for the smoothed remainders (`Rhit` and `Roff`), via
two self-contained routes:

1. **Tauberian / zero-free-region route**: combining Lipschitz regularity in `log y`, the partial
   summation Mellin/Laplace identity from `TauCeti.integral_rieszSum_mul_cpow`, and
   `New.eventually_abs_le_inv_pow_of_transform` under polynomial bounds on the logarithmic
   derivative in a zero-free region `Re s ≥ 1 - l ^ (-A)`, `‖s‖ ≤ exp l`.
2. **Classical summatory error route**: combining `TauCeti.rieszSum_div_sub_log_sub_eq_neg_integral_of_tendsto`
   with `t / (log t) ^ B` (or `t * exp (-c * sqrt (log t))`) error bounds on the unsmoothed
   summatory function.

We also provide ideal-sum regrouping and quadratic-twist coefficient bounds matching the hit and
cross remainders over number fields (`idealHitSum`, `idealCrossSum`, `idealHitConst`,
`idealCrossConst`), evaluating the hit constant in terms of `NumberField.eulerKroneckerConstant` and
`(L' / L)(1, η)` (or `γ_{ML_δ} - 2 γ_M - 1` when `L_eta = ζ_{ML_δ} / ζ_M`), and the cross
constant unconditionally on the rational side via `Real.eulerMascheroniConstant`,
`New.eventually_norm_logDeriv_entireL_le`, and `Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log`.

## Relation to the literature

Known result: Far cut-off decay `R_{M'', δ}(y), R_off(y) = O(exp(-c' √log y))` and uniqueness of
the constants `c_{M'', δ} = (L'/L)(1, η) - γ_{M''} - 1` and
`c_off = -1 - γ + (1/g) Re (L'_F/L_F)(1, η)` (compare Landau 1903/1918; Fogels 1962).
Here we prove both the general Tauberian reduction from a zero-free `logDeriv` region (matching
`New.eventually_abs_primeRemainder_exp_le_inv_pow`) and the classical summatory-error reduction.
-/

@[expose] public section

open Complex Filter Finset MeasureTheory Nat Real Topology
open scoped ArithmeticFunction.vonMangoldt NumberField nonZeroDivisors

namespace New.Tower

/-! ### Generic Riesz remainders and regularity -/

/-- Weighted first Riesz sum `∑_{1 ≤ n ≤ z} a(n) (1/n - 1/z)` for real coefficients. -/
noncomputable def rieszWeightedSum (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊z⌋₊, a n * (1 / (n : ℝ) - 1 / z)

/-- The smoothed remainder before subtracting the constant at infinity:
`∑_{1 ≤ n ≤ z} a(n) (1/n - 1/z) - κ log z`. -/
noncomputable def rieszRemainder₀ (a : ℕ → ℝ) (κ z : ℝ) : ℝ :=
  rieszWeightedSum a z - κ * Real.log z

/-- The limit constant `lim_{z → ∞} (∑_{1 ≤ n ≤ z} a(n) (1/n - 1/z) - κ log z)`. -/
noncomputable def rieszRemainderConst (a : ℕ → ℝ) (κ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (rieszRemainder₀ a κ)

/-- Full smoothed remainder `∑_{1 ≤ n ≤ z} a(n) (1/n - 1/z) - κ log z - c`. -/
noncomputable def rieszRemainder (a : ℕ → ℝ) (κ c z : ℝ) : ℝ :=
  rieszWeightedSum a z - κ * Real.log z - c

/-- For `z ≤ 1`, the weighted first Riesz sum vanishes. -/
@[simp]
lemma rieszWeightedSum_eq_zero_of_le_one (a : ℕ → ℝ) {z : ℝ} (hz : z ≤ 1) :
    rieszWeightedSum a z = 0 := by
  rw [rieszWeightedSum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
  have hnz : (n : ℝ) ≤ z := (Nat.le_floor_iff' (by omega)).mp (mem_Icc.mp hn).2
  have hn_eq : n = 1 := le_antisymm (by exact_mod_cast hnz.trans hz) hn1
  have hz_eq : z = 1 := le_antisymm hz ((by exact_mod_cast hn1 : (1 : ℝ) ≤ n).trans hnz)
  subst hn_eq hz_eq
  simp

/-- Complex cast of `rieszWeightedSum a z` equals `TauCeti.rieszSum (a · : ℕ → ℂ) z / z`. -/
lemma rieszWeightedSum_eq_rieszSum_div (a : ℕ → ℝ) (z : ℝ) :
    (rieszWeightedSum a z : ℂ) = TauCeti.rieszSum (fun n ↦ (a n : ℂ)) z / (z : ℂ) := by
  rcases le_or_gt z 1 with hz | hz
  · rw [rieszWeightedSum_eq_zero_of_le_one a hz, Complex.ofReal_zero,
      TauCeti.rieszSum_eq_zero_of_le_one _ hz, zero_div]
  · have hz_pos : 0 < z := zero_lt_one.trans hz
    rw [TauCeti.rieszSum_def, Finset.sum_div, rieszWeightedSum]
    push_cast
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt (mem_Icc.mp hn).1)
    have hz_ne : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    field_simp [hn_ne, hz_ne]

/-- The map `z ↦ ∑_{1 ≤ n ≤ z} a(n)` is measurable. -/
private lemma measurable_sum_Icc_one (a : ℕ → ℝ) :
    Measurable fun z : ℝ ↦ ∑ n ∈ Icc 1 ⌊z⌋₊, a n := by
  have hcomp : (fun z : ℝ ↦ ∑ n ∈ Icc 1 ⌊z⌋₊, a n) =
      (fun k : ℕ ↦ ∑ n ∈ Icc 1 k, a n) ∘ (Nat.floor : ℝ → ℕ) := rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp Nat.measurable_floor

/-- The map `z ↦ rieszWeightedSum a z` is measurable. -/
lemma measurable_rieszWeightedSum (a : ℕ → ℝ) : Measurable (rieszWeightedSum a) := by
  have heq : rieszWeightedSum a = fun z : ℝ ↦
      (TauCeti.rieszSum (fun n ↦ (a n : ℂ)) z).re / z := by
    ext z
    have h := congrArg Complex.re (rieszWeightedSum_eq_rieszSum_div a z)
    simpa [Complex.div_ofReal_re] using h
  rw [heq]
  have hcont : Continuous (fun z : ℝ ↦ (TauCeti.rieszSum (fun n ↦ (a n : ℂ)) z).re) :=
    Complex.continuous_re.comp (TauCeti.continuous_rieszSum _)
  exact hcont.measurable.div measurable_id

/-- The map `v ↦ rieszRemainder a κ c (Real.exp v)` is measurable. -/
lemma measurable_rieszRemainder_exp (a : ℕ → ℝ) (κ c : ℝ) :
    Measurable fun v : ℝ ↦ rieszRemainder a κ c (Real.exp v) := by
  unfold rieszRemainder
  exact ((measurable_rieszWeightedSum a).comp Real.measurable_exp).sub
    (measurable_const.mul (Real.measurable_log.comp Real.measurable_exp)) |>.sub measurable_const

/-- Chebyshev bound for any sequence dominated by `C₀ * Λ(n)`: for `z ≥ 0`,
`∑_{1 ≤ n ≤ z} |a(n)| ≤ 6 * C₀ * z`. -/
lemma sum_Icc_abs_le_six_mul {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) {z : ℝ} (hz : 0 ≤ z) :
    ∑ n ∈ Icc 1 ⌊z⌋₊, |a n| ≤ 6 * C₀ * z := by
  have hψ : Chebyshev.psi z ≤ 6 * z := by
    have h := Chebyshev.psi_le_const_mul_self hz
    have hlog : Real.log 4 + 4 ≤ 6 := by linarith [Real.log_four_eq, Real.log_two_lt_d9]
    exact h.trans (mul_le_mul_of_nonneg_right hlog hz)
  have hsum_ψ : ∑ n ∈ Icc 1 ⌊z⌋₊, Λ n = Chebyshev.psi z := by
    rw [Chebyshev.psi_eq_sum_Icc z, Finset.sum_Icc_zero_eq_sum_Icc_one (by simp)]
  calc
    ∑ n ∈ Icc 1 ⌊z⌋₊, |a n| ≤ ∑ n ∈ Icc 1 ⌊z⌋₊, C₀ * Λ n :=
      Finset.sum_le_sum fun n _ ↦ ha n
    _ = C₀ * ∑ n ∈ Icc 1 ⌊z⌋₊, Λ n := by rw [← Finset.mul_sum]
    _ = C₀ * Chebyshev.psi z := by rw [hsum_ψ]
    _ ≤ C₀ * (6 * z) := mul_le_mul_of_nonneg_left hψ hC₀
    _ = 6 * C₀ * z := by ring

/-- Linear bound on the unsmoothed summatory error when `|a(n)| ≤ C₀ * Λ(n)`. -/
lemma abs_summatory_sub_le {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |(∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t| ≤ (6 * C₀ + |κ|) * t := by
  have h1 : |∑ n ∈ Icc 1 ⌊t⌋₊, a n| ≤ 6 * C₀ * t :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_Icc_abs_le_six_mul hC₀ ha ht)
  have h2 : |κ * t| = |κ| * t := by rw [abs_mul, abs_of_nonneg ht]
  calc
    |(∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t| ≤ |∑ n ∈ Icc 1 ⌊t⌋₊, a n| + |κ * t| := abs_sub _ _
    _ ≤ 6 * C₀ * t + |κ| * t := add_le_add h1 h2.le
    _ = (6 * C₀ + |κ|) * t := by ring

/-- Abel integral representation for `rieszRemainder₀ a κ y` (`1 ≤ y`). -/
lemma rieszRemainder₀_eq_integral (a : ℕ → ℝ) (κ : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    rieszRemainder₀ a κ y =
      ∫ t in Set.Ioc (1 : ℝ) y, ((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2 := by
  have hC := TauCeti.rieszSum_div_sub_log_eq_integral (fun n ↦ (a n : ℂ)) (κ : ℂ) hy
  rw [← rieszWeightedSum_eq_rieszSum_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hC
  have hC_int : (∫ t in Set.Ioc (1 : ℝ) y,
      (((∑ n ∈ Icc 1 ⌊t⌋₊, (a n : ℂ)) - (κ : ℂ) * t) / (t : ℂ) ^ 2)) =
      ((∫ t in Set.Ioc (1 : ℝ) y, ((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp [← Complex.ofReal_sum]
  rw [hC_int] at hC
  exact Complex.ofReal_injective hC

/-- Local integrability of the weighted summatory error on `[y, z]` for `1 ≤ y ≤ z`. -/
lemma intervalIntegrable_summatory_sub_div_sq (a : ℕ → ℝ) (κ : ℝ) {y z : ℝ}
    (hy : 1 ≤ y) (hyz : y ≤ z) :
    IntervalIntegrable (fun t : ℝ ↦ ((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2) volume y z := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have h_ne (t : ℝ) (ht : t ∈ Set.Icc y z) : t ^ 2 ≠ 0 := by positivity [hy_pos.trans_le ht.1]
  have hsum : IntegrableOn
      (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, (if n = 0 then (0 : ℝ) else a n))
      (Set.Icc y z) :=
    integrableOn_mul_sum_Icc _ (zero_le_one.trans hy)
      (ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption)))
  have hmain : IntegrableOn (fun t : ℝ ↦ κ * t / t ^ 2) (Set.Icc y z) :=
    ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyz]
  refine (hsum.sub hmain).congr (.of_forall fun t ↦ ?_)
  have hIcc : ∑ n ∈ Icc 0 ⌊t⌋₊, (if n = 0 then (0 : ℝ) else a n) = ∑ n ∈ Icc 1 ⌊t⌋₊, a n := by
    rw [Finset.sum_Icc_zero_eq_sum_Icc_one (by simp)]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [Nat.ne_zero_of_lt (mem_Icc.mp hn).1]
  change (t ^ 2)⁻¹ * (∑ n ∈ Icc 0 ⌊t⌋₊, if n = 0 then 0 else a n) - κ * t / t ^ 2 = _
  rw [hIcc]
  ring

/-- Slow variation: `|R(z) - R(y)| ≤ (6 * C₀ + |κ|) * ((z - y) / y)` for `1 ≤ y ≤ z`. -/
lemma abs_rieszRemainder_sub_le {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) (κ c : ℝ) {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |rieszRemainder a κ c z - rieszRemainder a κ c y| ≤ (6 * C₀ + |κ|) * ((z - y) / y) := by
  have hz : 1 ≤ z := hy.trans hyz
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hdiff : rieszRemainder a κ c z - rieszRemainder a κ c y =
      ∫ t in y..z, ((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2 := by
    simp only [rieszRemainder]
    have hsub : rieszWeightedSum a z - κ * Real.log z - c -
        (rieszWeightedSum a y - κ * Real.log y - c) =
        rieszRemainder₀ a κ z - rieszRemainder₀ a κ y := by
      simp only [rieszRemainder₀]
      ring
    rw [hsub, rieszRemainder₀_eq_integral a κ hz, rieszRemainder₀_eq_integral a κ hy,
      ← intervalIntegral.integral_of_le hz, ← intervalIntegral.integral_of_le hy,
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_summatory_sub_div_sq a κ le_rfl hz)
        (intervalIntegrable_summatory_sub_div_sq a κ le_rfl hy)]
  have hbound (t : ℝ) (ht : t ∈ Set.uIoc y z) :
      ‖((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2‖ ≤ (6 * C₀ + |κ|) / y := by
    rw [Set.uIoc_of_le hyz] at ht
    have ht_pos : 0 < t := hy_pos.trans ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht_pos 2)]
    calc
      |(∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t| / t ^ 2 ≤ (6 * C₀ + |κ|) * t / t ^ 2 :=
        div_le_div_of_nonneg_right (abs_summatory_sub_le hC₀ ha κ ht_pos.le) (by positivity)
      _ = (6 * C₀ + |κ|) / t := by field_simp
      _ ≤ (6 * C₀ + |κ|) / y :=
        div_le_div_of_nonneg_left (by positivity) hy_pos ht.1.le
  calc
    |rieszRemainder a κ c z - rieszRemainder a κ c y|
        = ‖∫ t in y..z, ((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2‖ := by
          rw [hdiff, Real.norm_eq_abs]
    _ ≤ (6 * C₀ + |κ|) / y * |z - y| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (6 * C₀ + |κ|) * ((z - y) / y) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hyz)]
        ring

/-- Log-scale Lipschitz bound: for `0 ≤ u ≤ v ≤ u + 1`,
`|R(exp v) - R(exp u)| ≤ 2 * (6 * C₀ + |κ|) * (v - u)`. -/
lemma abs_rieszRemainder_exp_sub_le {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) (κ c : ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hvu : v ≤ u + 1) :
    |rieszRemainder a κ c (Real.exp v) - rieszRemainder a κ c (Real.exp u)| ≤
      2 * (6 * C₀ + |κ|) * (v - u) := by
  have hexp : Real.exp (v - u) - 1 ≤ 2 * (v - u) := by
    have h_abs : |v - u| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
    have h := (abs_le.mp (Real.abs_exp_sub_one_le h_abs)).2
    linarith [abs_of_nonneg (sub_nonneg.mpr huv)]
  have hsub := abs_rieszRemainder_sub_le hC₀ ha κ c (Real.one_le_exp hu) (Real.exp_le_exp.mpr huv)
  have hdiv : (Real.exp v - Real.exp u) / Real.exp u = Real.exp (v - u) - 1 := by
    rw [Real.exp_sub]
    field_simp
  rw [hdiv] at hsub
  calc
    |rieszRemainder a κ c (Real.exp v) - rieszRemainder a κ c (Real.exp u)|
        ≤ (6 * C₀ + |κ|) * (Real.exp (v - u) - 1) := hsub
    _ ≤ (6 * C₀ + |κ|) * (2 * (v - u)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * (6 * C₀ + |κ|) * (v - u) := by ring

/-- Exponential growth bound on `R(exp v)` for `v ≥ 0`. -/
lemma abs_rieszRemainder_exp_le {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) (κ c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    |rieszRemainder a κ c (Real.exp v)| ≤ (6 * C₀ + |κ| + |c|) * Real.exp v := by
  have h1 : rieszRemainder a κ c (Real.exp 0) = -c := by
    simp [rieszRemainder]
  have hdiff := abs_rieszRemainder_sub_le hC₀ ha κ c (Real.one_le_exp (le_refl 0))
    (Real.exp_le_exp.mpr hv)
  rw [h1, Real.exp_zero, div_one] at hdiff
  have hexp : Real.exp v - 1 ≤ Real.exp v := by linarith
  have htri : |rieszRemainder a κ c (Real.exp v)| ≤
      |rieszRemainder a κ c (Real.exp v) - (-c)| + |c| := by
    calc
      |rieszRemainder a κ c (Real.exp v)|
          = |(rieszRemainder a κ c (Real.exp v) - (-c)) + (-c)| := by ring_nf
      _ ≤ |rieszRemainder a κ c (Real.exp v) - (-c)| + |-c| := abs_add_le _ _
      _ = |rieszRemainder a κ c (Real.exp v) - (-c)| + |c| := by rw [abs_neg]
  calc
    |rieszRemainder a κ c (Real.exp v)|
        ≤ (6 * C₀ + |κ|) * (Real.exp v - 1) + |c| := by linarith
    _ ≤ (6 * C₀ + |κ|) * Real.exp v + |c| * Real.exp v := by
        gcongr
        · exact le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_exp hv)
    _ = (6 * C₀ + |κ| + |c|) * Real.exp v := by ring

/-! ### Dirichlet series and Laplace transform -/

/-- Absolute summability of `∑ a(n) n ^ (-s)` for `1 < Re s` when `|a(n)| ≤ C₀ * Λ(n)`. -/
lemma LSeriesSummable_of_abs_le_mul_vonMangoldt {a : ℕ → ℝ} {C₀ : ℝ} (_hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (a n : ℂ)) s := by
  refine ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left C₀).of_norm_bounded
    fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ha n) (norm_nonneg _)

/-- Laplace transform of `v ↦ rieszWeightedSum a (exp v)` on `(0, ∞)` for `1 < Re s`. -/
lemma integral_rieszWeightedSum_mul_cexp {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) {s : ℂ} (hs : 1 < s.re) :
    ∫ v in Set.Ioi (0 : ℝ),
        (rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) =
      LSeries (fun n ↦ (a n : ℂ)) s / (s * (s - 1)) := by
  have hsum := LSeriesSummable_of_abs_le_mul_vonMangoldt hC₀ ha hs
  have hMellin := TauCeti.integral_rieszSum_mul_cpow hs hsum
  have hsub (v : ℝ) :
      Real.exp v • (TauCeti.rieszSum (fun n ↦ (a n : ℂ)) (Real.exp v) *
        ((Real.exp v : ℂ) ^ (-s - 1))) =
      (rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) := by
    rw [rieszWeightedSum_eq_rieszSum_div, Complex.real_smul]
    have hexp_ne : (Real.exp v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'
    have hcpow : ((Real.exp v : ℂ)) ^ (-s - 1) =
        ((Real.exp v : ℂ))⁻¹ * Complex.exp (-s * v) := by
      rw [Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log (Real.exp_pos v).le,
        Real.log_exp, show (-s - 1 : ℂ) = (-1 : ℂ) + (-s) by ring, mul_add, Complex.exp_add]
      have hexp_log : Complex.exp ((v : ℂ) * (-1)) = ((Real.exp v : ℂ))⁻¹ := by
        rw [mul_neg_one, Complex.exp_neg, Complex.ofReal_exp]
      rw [hexp_log]
      ring_nf
    have hexp_one : Complex.exp ((1 - s) * v) = (Real.exp v : ℂ) * Complex.exp (-s * v) := by
      rw [sub_mul, one_mul, Complex.exp_sub, Complex.ofReal_exp, div_eq_mul_inv,
        ← Complex.exp_neg]
      ring_nf
    rw [hcpow, hexp_one]
    field_simp [hexp_ne]
  rw [← hMellin, ← Real.exp_zero, ← MeasureTheory.integral_comp_exp_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ (hsub v).symm

/-- Laplace transform identity for `v ↦ rieszRemainder a κ c (exp v)` at `2 < Re s`:
given `LSeries a s = κ * s / (s - 1) + G s` on `1 < Re s` and `F s = G s / s`, the transform
equals `(F s - c) / (s - 1)`. -/
lemma integral_rieszRemainder_mul_cexp {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) (κ c : ℝ) {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = κ * s / (s - 1) + G s)
    {s : ℂ} (hs : 2 < s.re) :
    ∫ v in Set.Ioi (0 : ℝ),
        (rieszRemainder a κ c (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) =
      (G s / s - c) / (s - 1) := by
  have hs1 : 1 < s.re := by linarith
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne Complex.re hs1.ne')
  have hS_int : IntegrableOn
      (fun v : ℝ ↦ (rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v))
      (Set.Ioi 0) := by
    refine integrableOn_laplace_of_abs_le (C := 6 * C₀)
      ((measurable_rieszWeightedSum a).comp Real.measurable_exp)
      (fun v hv ↦ ?_) hs
    simpa [rieszRemainder] using abs_rieszRemainder_exp_le hC₀ ha 0 0 hv
  let P (k : ℕ) (v : ℝ) : ℂ := (v : ℂ) ^ k * Complex.exp ((1 - s) * v)
  have hP_val (k : ℕ) :
      ∫ v in Set.Ioi (0 : ℝ), P k v = k ! / (s - 1) ^ (k + 1) := by
    simpa only [P, neg_sub] using laplace_pow (s := s - 1) (by simpa using hs1) k
  have hP_int (k : ℕ) :
      IntegrableOn (P k) (Set.Ioi 0) :=
    .of_integral_ne_zero (by simp [hP_val, k.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) :
      (rieszRemainder a κ c (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) =
        ((rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
          (κ : ℂ) * P 1 v) - (c : ℂ) * P 0 v := by
    simp only [rieszRemainder, P, Real.log_exp, pow_one, pow_zero, one_mul,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have h1_int : IntegrableOn (fun v : ℝ ↦ (κ : ℂ) * P 1 v) (Set.Ioi 0) :=
    (hP_int 1).const_mul (κ : ℂ)
  have h0_int : IntegrableOn (fun v : ℝ ↦ (c : ℂ) * P 0 v) (Set.Ioi 0) :=
    (hP_int 0).const_mul (c : ℂ)
  have hS1_int : IntegrableOn
      (fun v : ℝ ↦ (rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
        (κ : ℂ) * P 1 v) (Set.Ioi 0) :=
    hS_int.sub h1_int
  calc
    ∫ v in Set.Ioi (0 : ℝ),
        (rieszRemainder a κ c (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v)
        = ∫ v in Set.Ioi (0 : ℝ),
            ((rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
              (κ : ℂ) * P 1 v) - (c : ℂ) * P 0 v :=
          setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ h_split v
    _ = (∫ v in Set.Ioi (0 : ℝ),
            (rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) -
              (κ : ℂ) * P 1 v) -
          ∫ v in Set.Ioi (0 : ℝ), (c : ℂ) * P 0 v := integral_sub hS1_int h0_int
    _ = ((∫ v in Set.Ioi (0 : ℝ),
            (rieszWeightedSum a (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v)) -
          ∫ v in Set.Ioi (0 : ℝ), (κ : ℂ) * P 1 v) -
          ∫ v in Set.Ioi (0 : ℝ), (c : ℂ) * P 0 v := by rw [integral_sub hS_int h1_int]
    _ = (LSeries (fun n ↦ (a n : ℂ)) s / (s * (s - 1)) -
          (κ : ℂ) * ((1 : ℕ)! / (s - 1) ^ (1 + 1))) -
          (c : ℂ) * ((0 : ℕ)! / (s - 1) ^ (0 + 1)) := by
          rw [integral_rieszWeightedSum_mul_cexp hC₀ ha hs1, integral_const_mul,
            integral_const_mul, hP_val 1, hP_val 0]
    _ = (G s / s - c) / (s - 1) := by
          rw [hG s hs1]
          simp only [Nat.factorial_one, Nat.cast_one, Nat.factorial_zero, zero_add]
          norm_num only
          field_simp [hs_ne, hs_sub_ne]
          ring

/-- If `G s = LSeries (a ·) s - κ * s / (s - 1)` on `1 < Re s` for real coefficients `a` and `κ`,
and `z ↦ G z / z` is continuous at `1`, then `G 1` is real. -/
lemma im_apply_one_eq_zero_of_continuousAt {a : ℕ → ℝ} {κ : ℝ} {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = κ * s / (s - 1) + G s)
    (hcont : ContinuousAt (fun z : ℂ ↦ G z / z) 1) :
    (G 1).im = 0 := by
  have hreal : ∀ x : ℝ, 1 < x → ((G (x : ℂ) / (x : ℂ)).im = 0) := by
    intro x hx
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    have hL_im : (LSeries (fun n ↦ (a n : ℂ)) (x : ℂ)).im = 0 := by
      have heq : ∀ n : ℕ, LSeries.term (fun k ↦ (a k : ℂ)) (x : ℂ) n =
          ((if n = 0 then (0 : ℝ) else a n / (n : ℝ) ^ x : ℝ) : ℂ) := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hn, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      simp only [LSeries, heq, ← Complex.ofReal_tsum, Complex.ofReal_im]
    have hG_eq : G (x : ℂ) = LSeries (fun n ↦ (a n : ℂ)) (x : ℂ) -
        (((κ * x / (x - 1) : ℝ) : ℂ)) := by
      have h := hG (x : ℂ) hx_re
      push_cast
      linear_combination -h
    have hG_im : (G (x : ℂ)).im = 0 := by
      rw [hG_eq, Complex.sub_im, hL_im, Complex.ofReal_im, sub_zero]
    rw [Complex.div_ofReal_im, hG_im, zero_div]
  have hcont_re : ContinuousAt (fun x : ℝ ↦ (G (x : ℂ) / (x : ℂ)).im) 1 := by
    have hcont1 : ContinuousAt (fun z : ℂ ↦ G z / z) ((1 : ℝ) : ℂ) := by
      simpa using hcont
    exact (Complex.continuous_im.continuousAt.comp hcont1).comp
      Complex.continuous_ofReal.continuousAt
  have htend : Tendsto (fun x : ℝ ↦ (G (x : ℂ) / (x : ℂ)).im) (𝓝[>] 1) (𝓝 (G 1 / 1).im) := by
    simpa using hcont_re.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have htend0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 1) (𝓝 (G 1 / 1).im) :=
    htend.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact hreal x hx)
  have h0 : (0 : ℝ) = (G 1 / 1).im := tendsto_nhds_unique tendsto_const_nhds htend0
  simpa using h0.symm

/-! ### Generic far cut-off theorems (Tauberian and Classical Summatory Error routes) -/

/-- **Generic far cut-off theorem (Tauberian route)**: if `|a(n)| ≤ C₀ * Λ(n)` and
`L(a, s) = κ s / (s - 1) + G(s)` on `Re s > 1` where `s ↦ G(s)/s` is analytic with polynomial
bound `‖G(s)/s‖ ≤ l^A` in `Re s ≥ 1 - l^(-A), ‖s‖ ≤ exp l` for large `l`, then:
1. `G(1)` is real;
2. `|(rieszRemainder a κ (G 1).re y)| ≤ 1 / (log y)^B` for every `B : ℕ` and large `y`;
3. `rieszRemainderConst a κ = (G 1).re`;
4. the same far cut-off holds with `rieszRemainderConst a κ`. -/
theorem eventually_abs_rieszRemainder_le_of_transform {a : ℕ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (ha : ∀ n, |a n| ≤ C₀ * Λ n) (κ : ℝ) {G : ℂ → ℂ}
    (hG : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = κ * s / (s - 1) + G s)
    {A : ℕ}
    (hG_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ G z / z) s ∧ ‖G s / s‖ ≤ l ^ A) :
    (G 1).im = 0 ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |rieszRemainder a κ (G 1).re y| ≤ 1 / Real.log y ^ B) ∧
      Filter.Tendsto (rieszRemainder₀ a κ) atTop (𝓝 (G 1).re) ∧
      rieszRemainderConst a κ = (G 1).re ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
        |rieszRemainder a κ (rieszRemainderConst a κ) y| ≤ 1 / Real.log y ^ B) := by
  have hdiff1 : DifferentiableAt ℂ (fun z : ℂ ↦ G z / z) 1 := by
    obtain ⟨l, hl⟩ := (hG_bound.and (eventually_ge_atTop (1 : ℝ))).exists
    have hl0 : 0 ≤ l := by linarith [hl.2]
    refine (hl.1 1 ?_ ?_).1
    · have : 0 ≤ 1 / l ^ A := by positivity
      simpa using this
    · simpa using Real.one_le_exp hl0
  have him : (G 1).im = 0 := im_apply_one_eq_zero_of_continuousAt hG hdiff1.continuousAt
  have hG1_eq : ((G 1).re : ℂ) = G 1 := Complex.ext rfl (by simp [him])
  have hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
      |rieszRemainder a κ (G 1).re y| ≤ 1 / Real.log y ^ B := by
    intro B
    let F : ℂ → ℂ := fun z ↦ G z / z
    have h_tr (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
        ∫ v : ℝ in Set.Ioi 0,
          (rieszRemainder a κ (G 1).re (Real.exp v) : ℂ) * Complex.exp ((1 - s) * v) := by
      have h1 : F 1 = ((G 1).re : ℂ) := by simp [F, hG1_eq]
      rw [h1, integral_rieszRemainder_mul_cexp hC₀ ha κ (G 1).re hG hs]
    have h_exp : ∀ᶠ v : ℝ in atTop,
        |rieszRemainder a κ (G 1).re (Real.exp v)| ≤ 1 / v ^ B :=
      New.eventually_abs_le_inv_pow_of_transform
        (measurable_rieszRemainder_exp a κ (G 1).re)
        (fun u v ↦ abs_rieszRemainder_exp_sub_le hC₀ ha κ (G 1).re)
        h_tr hG_bound B
    filter_upwards [Real.tendsto_log_atTop.eventually h_exp, eventually_gt_atTop (0 : ℝ)]
      with y hy hy_pos
    rwa [Real.exp_log hy_pos] at hy
  have htend : Filter.Tendsto (rieszRemainder₀ a κ) atTop (𝓝 (G 1).re) := by
    have h1 := hfar 1
    have hinv : Filter.Tendsto (fun y : ℝ ↦ 1 / Real.log y ^ 1) atTop (𝓝 0) := by
      have ht := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      refine ht.congr fun y ↦ ?_
      simp [one_div]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
    filter_upwards [h1] with y hy
    simpa [rieszRemainder, rieszRemainder₀, Real.norm_eq_abs] using hy
  have hconst : rieszRemainderConst a κ = (G 1).re := htend.limUnder_eq
  refine ⟨him, hfar, htend, hconst, fun B ↦ ?_⟩
  simpa [hconst] using hfar B

/-- Helper converting a bound on `H(s) = L(a, s) - κ / (s - 1)` (the `logDeriv` form without the
constant `-κ` subtracted) into the Tauberian growth bound on `G(s) / s = (H(s) - κ) / s`. -/
lemma eventually_div_norm_le_of_compensated_bound {H : ℂ → ℂ} (κ : ℝ) {A : ℕ}
    (hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ H s ∧ ‖H s‖ ≤ l ^ A) :
    ∃ A' : ℕ, ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A' ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ (H z - (κ : ℂ)) / z) s ∧
        ‖(H s - (κ : ℂ)) / s‖ ≤ l ^ A' := by
  let k := max A 1
  refine ⟨k + 1, ?_⟩
  filter_upwards [hH_bound, eventually_ge_atTop (max (2 + 2 * |κ|) 2 : ℝ)] with l hlH hl_ge s
    hre hnorm
  have hl_two : 2 ≤ l := le_trans (le_max_right _ _) hl_ge
  have hl_one : 1 ≤ l := by linarith
  have hk_ge_1 : 1 ≤ k := le_max_right A 1
  have hk_ge_A : A ≤ k := le_max_left A 1
  have hre' : 1 - 1 / l ^ A ≤ s.re := by
    have hle : 1 / l ^ (k + 1) ≤ 1 / l ^ A :=
      one_div_le_one_div_of_le (pow_pos (by linarith) A)
        (pow_le_pow_right₀ hl_one (hk_ge_A.trans (Nat.le_succ k)))
    linarith
  have hs_re : 1 / 2 ≤ s.re := by
    have hpow2 : (2 : ℝ) ≤ l ^ (k + 1) :=
      calc
        (2 : ℝ) ≤ l := hl_two
        _ = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ (k + 1) := pow_le_pow_right₀ hl_one (by omega)
    have hinv : 1 / l ^ (k + 1) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hpow2
    linarith
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  obtain ⟨hdiff, hHnorm⟩ := hlH s hre' hnorm
  refine ⟨(hdiff.sub (differentiableAt_const _)).div differentiableAt_id hs_ne, ?_⟩
  have h1_le_lk : 1 ≤ l ^ k := one_le_pow₀ hl_one
  have h_num : ‖H s - (κ : ℂ)‖ ≤ l ^ k + |κ| := by
    have h_κ : ‖(κ : ℂ)‖ ≤ |κ| := by simp [Complex.norm_real]
    have h_pow : l ^ A ≤ l ^ k := pow_le_pow_right₀ hl_one hk_ge_A
    calc
      ‖H s - (κ : ℂ)‖ ≤ ‖H s‖ + ‖(κ : ℂ)‖ := norm_sub_le _ _
      _ ≤ l ^ A + |κ| := add_le_add hHnorm h_κ
      _ ≤ l ^ k + |κ| := add_le_add h_pow (le_refl |κ|)
  have h_s_ge : 1 / 2 ≤ ‖s‖ := hs_re.trans (Complex.re_le_norm s)
  have h_mul : 2 * |κ| ≤ (2 * |κ|) * l ^ k := le_mul_of_one_le_right (by positivity) h1_le_lk
  calc
    ‖(H s - (κ : ℂ)) / s‖ = ‖H s - (κ : ℂ)‖ / ‖s‖ := norm_div _ _
    _ ≤ (l ^ k + |κ|) / (1 / 2) :=
        div_le_div₀ (by positivity) h_num (by positivity) h_s_ge
    _ = 2 * l ^ k + 2 * |κ| := by ring
    _ ≤ 2 * l ^ k + (2 * |κ|) * l ^ k := by linarith
    _ = (2 + 2 * |κ|) * l ^ k := by ring
    _ ≤ l * l ^ k := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hl_ge) (by positivity)
    _ = l ^ (k + 1) := (_root_.pow_succ' l k).symm

/-- **Generic far cut-off theorem (`logDeriv`-style compensated transform)**: if
`L(a, s) = κ / (s - 1) + H(s)` on `Re s > 1` and `H` is analytic with `‖H(s)‖ ≤ l^A` on
`Re s ≥ 1 - l^(-A), ‖s‖ ≤ exp l`, then `H(1)` is real, `rieszRemainderConst a κ = (H 1).re - κ`,
and the far cut-off bound `≤ 1 / (log y)^B` holds. -/
theorem eventually_abs_rieszRemainder_le_of_compensated_transform {a : ℕ → ℝ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (ha : ∀ n, |a n| ≤ C₀ * Λ n) (κ : ℝ) {H : ℂ → ℂ}
    (hH : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = κ / (s - 1) + H s)
    {A : ℕ}
    (hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ H s ∧ ‖H s‖ ≤ l ^ A) :
    (H 1).im = 0 ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
        |rieszRemainder a κ ((H 1).re - κ) y| ≤ 1 / Real.log y ^ B) ∧
      Filter.Tendsto (rieszRemainder₀ a κ) atTop (𝓝 ((H 1).re - κ)) ∧
      rieszRemainderConst a κ = (H 1).re - κ ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
        |rieszRemainder a κ (rieszRemainderConst a κ) y| ≤ 1 / Real.log y ^ B) := by
  let G : ℂ → ℂ := fun z ↦ H z - (κ : ℂ)
  have hG : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = κ * s / (s - 1) + G s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_apply_ne Complex.re (by simpa using hs.ne'))
    rw [hH s hs]
    dsimp [G]
    field_simp [hs1]
    ring
  obtain ⟨A', hG_bound⟩ := eventually_div_norm_le_of_compensated_bound κ hH_bound
  have hres := eventually_abs_rieszRemainder_le_of_transform hC₀ ha κ hG hG_bound
  have him : (H 1).im = 0 := by simpa [G, Complex.sub_im] using hres.1
  have hre : (G 1).re = (H 1).re - κ := by simp [G]
  simpa [hre] using And.intro him hres.2

/-- Exact improper integral `∫_{y}^∞ (t * (log t)^(B + 2))⁻¹ dt = ((B + 1) * (log y)^(B + 1))⁻¹`
for `1 < y`. -/
lemma integrableOn_and_integral_inv_mul_log_pow {y : ℝ} (hy : 1 < y) (B : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t * Real.log t ^ (B + 2))⁻¹) (Set.Ioi y) ∧
      ∫ t in Set.Ioi y, (t * Real.log t ^ (B + 2))⁻¹ =
        (((B + 1 : ℕ) : ℝ) * Real.log y ^ (B + 1))⁻¹ := by
  let k : ℕ := B + 1
  let f : ℝ → ℝ := fun t ↦ -(((k : ℝ) * Real.log t ^ k)⁻¹)
  have hderiv : ∀ t ∈ Set.Ici y, HasDerivAt f ((t * Real.log t ^ (B + 2))⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := hy.trans_le ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hpow : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * Real.log x ^ k)
        ((k : ℝ) * (k * Real.log t ^ (k - 1) * t⁻¹)) t :=
      ((Real.hasDerivAt_log ht_pos.ne').pow k).const_mul (k : ℝ)
    have hden_ne : (k : ℝ) * Real.log t ^ k ≠ 0 := by positivity
    have hinv := (hpow.inv hden_ne).neg
    refine hinv.congr_deriv ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B)
    have hk_sub : B + 2 = (k - 1) + 2 := by simp [k]
    rw [neg_div, neg_neg, hk_sub]
    have hl_ne : Real.log t ≠ 0 := hlog_pos.ne'
    have hpow_eq : Real.log t ^ (2 * k) = Real.log t ^ (k - 1 + 2) * Real.log t ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      ((k : ℝ) * ((k : ℝ) * Real.log t ^ (k - 1) * t⁻¹)) / ((k : ℝ) * Real.log t ^ k) ^ 2
          = ((k : ℝ) ^ 2) * (Real.log t ^ (k - 1) * t⁻¹) / (((k : ℝ) ^ 2) * Real.log t ^ (2 * k)) := by
            ring
      _ = (Real.log t ^ (k - 1) * t⁻¹) / Real.log t ^ (2 * k) :=
            mul_div_mul_left _ _ (pow_ne_zero 2 hk_ne)
      _ = (t * Real.log t ^ (k - 1 + 2))⁻¹ := by
            rw [hpow_eq]
            field_simp [ht_pos.ne', hl_ne]
  have hnonneg : ∀ t ∈ Set.Ioi y, 0 ≤ (t * Real.log t ^ (B + 2))⁻¹ := fun t ht ↦ by
    have ht1 : 1 < t := hy.trans ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    positivity
  have htend : Tendsto f atTop (𝓝 0) := by
    have hlog_pow : Tendsto (fun t : ℝ ↦ (k : ℝ) * Real.log t ^ k) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero B)).comp Real.tendsto_log_atTop
        |>.const_mul_atTop (by positivity)
    simpa [f] using (tendsto_inv_atTop_zero.comp hlog_pow).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  simpa [f, k] using hint

/-- Convert `O(t * exp(-c * √(log t)))` into `|f t| ≤ t / (log t)^B` for every `B : ℕ`. -/
lemma eventually_abs_le_div_log_pow_of_exp_neg_sqrt_log {f : ℝ → ℝ} {c C : ℝ}
    (hc : 0 < c) (hf : ∀ᶠ t : ℝ in atTop, |f t| ≤ C * t * Real.exp (-c * √(Real.log t)))
    (B : ℕ) :
    ∀ᶠ t : ℝ in atTop, |f t| ≤ t / Real.log t ^ B := by
  let k : ℕ := 2 * B + 1
  let M : ℝ := (|C| + 1) * (k ! / c ^ k)
  have htend_sqrt : Tendsto (fun t : ℝ ↦ √(Real.log t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hf, eventually_ge_atTop (Real.exp 1), htend_sqrt.eventually_ge_atTop M]
    with t hft ht_exp ht_sqrt
  have hlog_ge : 1 ≤ Real.log t := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) ht_exp
  have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht_exp
  have hsqrt_pos : 0 < √(Real.log t) := Real.sqrt_pos.mpr (by linarith)
  have hexp_bound : (c * √(Real.log t)) ^ k / k ! ≤ Real.exp (c * √(Real.log t)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hneg_exp : Real.exp (-c * √(Real.log t)) ≤ (k ! / c ^ k) / √(Real.log t) ^ k := by
    rw [neg_mul, Real.exp_neg]
    have hpos_pow : 0 < (c * √(Real.log t)) ^ k := by positivity
    calc
      (Real.exp (c * √(Real.log t)))⁻¹ ≤ ((c * √(Real.log t)) ^ k / k !)⁻¹ :=
        inv_anti₀ (div_pos hpos_pow (by positivity)) hexp_bound
      _ = (k ! / c ^ k) / √(Real.log t) ^ k := by rw [inv_div, mul_pow]; ring
  have hsqrt_pow : √(Real.log t) ^ (2 * B) = Real.log t ^ B := by
    rw [pow_mul, Real.sq_sqrt (by linarith)]
  have hpow_k : √(Real.log t) ^ k = Real.log t ^ B * √(Real.log t) := by
    simp [k, pow_succ, hsqrt_pow]
  have hC_bound : C * Real.exp (-c * √(Real.log t)) ≤ 1 / Real.log t ^ B := by
    calc
      C * Real.exp (-c * √(Real.log t))
          ≤ |C| * Real.exp (-c * √(Real.log t)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ (|C| + 1) * ((k ! / c ^ k) / √(Real.log t) ^ k) := by
            gcongr; linarith
      _ = M / (Real.log t ^ B * √(Real.log t)) := by rw [hpow_k]; ring
      _ = (M / √(Real.log t)) / Real.log t ^ B := by ring
      _ ≤ 1 / Real.log t ^ B := by
            gcongr
            exact (div_le_one hsqrt_pos).mpr ht_sqrt
  calc
    |f t| ≤ C * t * Real.exp (-c * √(Real.log t)) := hft
    _ = t * (C * Real.exp (-c * √(Real.log t))) := by ring
    _ ≤ t * (1 / Real.log t ^ B) := mul_le_mul_of_nonneg_left hC_bound ht_pos.le
    _ = t / Real.log t ^ B := by rw [mul_one_div]

/-- **Generic far cut-off theorem (classical summatory error route)**: if the unsmoothed summatory
error satisfies `|(∑_{n ≤ t} a(n)) - κ t| ≤ t / (log t)^B` for every `B` and large `t`, and the
compensated Dirichlet series `L(a, σ) - κ σ / (σ - 1)` tends to `c : ℂ` as `σ → 1⁺`, then
`rieszRemainderConst a κ = c` and `|rieszRemainder a κ c y| ≤ 1 / (log y)^B` for every `B` and
large `y`. -/
theorem eventually_abs_rieszRemainder_le_of_summatory_error {a : ℕ → ℝ} {κ c : ℝ}
    (ha_sum : ∀ᶠ σ : ℝ in 𝓝[>] 1, LSeriesSummable (fun n ↦ (a n : ℂ)) (σ : ℂ))
    (hE : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t| ≤ t / Real.log t ^ B)
    (hc : Tendsto (fun σ : ℝ ↦ LSeries (fun n ↦ (a n : ℂ)) (σ : ℂ) -
      (κ : ℂ) * σ / ((σ : ℂ) - 1)) (𝓝[>] 1) (𝓝 (c : ℂ))) :
    (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |rieszRemainder a κ c y| ≤ 1 / Real.log y ^ B) ∧
      Filter.Tendsto (rieszRemainder₀ a κ) atTop (𝓝 c) ∧
      rieszRemainderConst a κ = c ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
        |rieszRemainder a κ (rieszRemainderConst a κ) y| ≤ 1 / Real.log y ^ B) := by
  let E_c : ℝ → ℂ := fun t ↦ ((∑ n ∈ Icc 1 ⌊t⌋₊, (a n : ℂ)) - (κ : ℂ) * t) / (t : ℂ) ^ 2
  have hE_cast (t : ℝ) : E_c t = ((((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2 : ℝ) : ℂ) := by
    simp [E_c, ← Complex.ofReal_sum]
  have hE_meas : Measurable E_c := by
    have hE_r : Measurable fun t : ℝ ↦ (((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2 : ℝ) :=
      ((measurable_sum_Icc_one a).sub (measurable_const.mul measurable_id)).div
        (measurable_id.pow_const 2)
    have hE_eq : E_c = fun t ↦ ((((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2 : ℝ) : ℂ) :=
      funext hE_cast
    rw [hE_eq]
    exact Complex.continuous_ofReal.measurable.comp hE_r
  have hE_int : IntegrableOn E_c (Set.Ioi 1) := by
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (hE 2)
    let M : ℝ := max Y (Real.exp 1)
    have hM1 : 1 < M := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) (le_max_right _ _)
    have hIcc : IntegrableOn E_c (Set.Ioc 1 M) := by
      have hII := intervalIntegrable_summatory_sub_div_sq a κ le_rfl hM1.le
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM1.le] at hII
      have hII_c : IntegrableOn
          (fun t : ℝ ↦ ((((∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t) / t ^ 2 : ℝ) : ℂ)) (Set.Ioc 1 M) :=
        Complex.ofRealCLM.integrable_comp hII
      exact hII_c.congr_fun (fun t _ ↦ (hE_cast t).symm) measurableSet_Ioc
    have hIoi_maj : IntegrableOn (fun t : ℝ ↦ (t * Real.log t ^ (0 + 2))⁻¹) (Set.Ioi M) :=
      (integrableOn_and_integral_inv_mul_log_pow hM1 0).1
    have hIoi : IntegrableOn E_c (Set.Ioi M) := by
      refine Integrable.mono' hIoi_maj hE_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_Y : Y ≤ t := (le_max_left Y _).trans ht.le
      have ht_pos : 0 < t := zero_lt_one.trans (hM1.trans ht)
      rw [hE_cast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht_pos 2)]
      calc
        |(∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t| / t ^ 2
            ≤ (t / Real.log t ^ 2) / t ^ 2 :=
              div_le_div_of_nonneg_right (hY t ht_Y) (by positivity)
        _ = (t * Real.log t ^ (0 + 2))⁻¹ := by field_simp
    have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 M ∪ Set.Ioi M :=
      (Set.Ioc_union_Ioi_eq_Ioi hM1.le).symm
    rw [hsplit]
    exact hIcc.union hIoi
  have hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |rieszRemainder a κ c y| ≤ 1 / Real.log y ^ B := by
    intro B
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (hE (B + 2))
    filter_upwards [eventually_ge_atTop (max Y (Real.exp 1))] with y hy
    have hyY : Y ≤ y := le_trans (le_max_left _ _) hy
    have hy_exp : Real.exp 1 ≤ y := le_trans (le_max_right _ _) hy
    have hy1 : 1 < y := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hy_exp
    have hlog_ge : 1 ≤ Real.log y := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) hy_exp
    have hy_tail := TauCeti.rieszSum_div_sub_log_sub_eq_neg_integral_of_tendsto ha_sum hE_int hc hy1.le
    rw [← rieszWeightedSum_eq_rieszSum_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub] at hy_tail
    have hR_eq : (rieszRemainder a κ c y : ℂ) = -(∫ t in Set.Ioi y, E_c t) := hy_tail
    obtain ⟨hbound_int, hbound_val⟩ := integrableOn_and_integral_inv_mul_log_pow hy1 B
    have hnorm_le : ‖∫ t in Set.Ioi y, E_c t‖ ≤ ∫ t in Set.Ioi y, (t * Real.log t ^ (B + 2))⁻¹ := by
      refine norm_integral_le_of_norm_le hbound_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htY : Y ≤ t := hyY.trans ht.le
      have ht_pos : 0 < t := zero_lt_one.trans (hy1.trans ht)
      rw [hE_cast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht_pos 2)]
      calc
        |(∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t| / t ^ 2
            ≤ (t / Real.log t ^ (B + 2)) / t ^ 2 :=
              div_le_div_of_nonneg_right (hY t htY) (by positivity)
        _ = (t * Real.log t ^ (B + 2))⁻¹ := by field_simp
    have h_abs : |rieszRemainder a κ c y| = ‖∫ t in Set.Ioi y, E_c t‖ := by
      have hR_norm : ‖(rieszRemainder a κ c y : ℂ)‖ = ‖∫ t in Set.Ioi y, E_c t‖ := by
        rw [hR_eq, norm_neg]
      simpa [Complex.norm_real, Real.norm_eq_abs] using hR_norm
    have h_fin : (((B + 1 : ℕ) : ℝ) * Real.log y ^ (B + 1))⁻¹ ≤ 1 / Real.log y ^ B := by
      rw [one_div]
      refine inv_anti₀ (pow_pos (by linarith) B) ?_
      have h1 : (1 : ℝ) ≤ (B + 1 : ℕ) := by exact_mod_cast Nat.succ_pos B
      calc
        Real.log y ^ B ≤ Real.log y ^ B * Real.log y :=
          le_mul_of_one_le_right (by positivity) hlog_ge
        _ = Real.log y ^ (B + 1) := (pow_succ (Real.log y) B).symm
        _ ≤ ((B + 1 : ℕ) : ℝ) * Real.log y ^ (B + 1) :=
          le_mul_of_one_le_left (by positivity) h1
    exact h_abs.trans_le (hnorm_le.trans (hbound_val.le.trans h_fin))
  have htend : Filter.Tendsto (rieszRemainder₀ a κ) atTop (𝓝 c) := by
    have h1 := hfar 1
    have hinv : Filter.Tendsto (fun y : ℝ ↦ 1 / Real.log y ^ 1) atTop (𝓝 0) := by
      have ht := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      refine ht.congr fun y ↦ ?_
      simp [one_div]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
    filter_upwards [h1] with y hy
    simpa [rieszRemainder, rieszRemainder₀, Real.norm_eq_abs] using hy
  have hconst : rieszRemainderConst a κ = c := htend.limUnder_eq
  refine ⟨hfar, htend, hconst, fun B ↦ ?_⟩
  simpa [hconst] using hfar B

/-- Corollary of `eventually_abs_rieszRemainder_le_of_summatory_error` when the unsmoothed error
has stretched-exponential decay `O(t * exp (-c' * √(log t)))` (e.g., Fogels / Landau AN-5). -/
theorem eventually_abs_rieszRemainder_le_of_exp_sqrt_log_error {a : ℕ → ℝ} {κ c c' C : ℝ}
    (hc' : 0 < c')
    (ha_sum : ∀ᶠ σ : ℝ in 𝓝[>] 1, LSeriesSummable (fun n ↦ (a n : ℂ)) (σ : ℂ))
    (hE : ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, a n) - κ * t| ≤ C * t * Real.exp (-c' * √(Real.log t)))
    (hc : Tendsto (fun σ : ℝ ↦ LSeries (fun n ↦ (a n : ℂ)) (σ : ℂ) -
      (κ : ℂ) * σ / ((σ : ℂ) - 1)) (𝓝[>] 1) (𝓝 (c : ℂ))) :
    (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |rieszRemainder a κ c y| ≤ 1 / Real.log y ^ B) ∧
      Filter.Tendsto (rieszRemainder₀ a κ) atTop (𝓝 c) ∧
      rieszRemainderConst a κ = c ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
        |rieszRemainder a κ (rieszRemainderConst a κ) y| ≤ 1 / Real.log y ^ B) :=
  eventually_abs_rieszRemainder_le_of_summatory_error ha_sum
    (eventually_abs_le_div_log_pow_of_exp_neg_sqrt_log hc' hE) hc

/-! ### Ideal-sum regrouping and quadratic-twist coefficients -/

/-- Weighted first Riesz sum over nonzero integral ideals of `𝓞 K` with `N(I) ≤ z`. -/
noncomputable def rieszIdealSum (K : Type) [Field K] [NumberField K]
    (b : Ideal (𝓞 K) → ℝ) (z : ℝ) : ℝ :=
  ∑ᶠ I ∈ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ z},
    b I * (1 / (Ideal.absNorm I : ℝ) - 1 / z)

/-- Regroup any ideal Riesz sum by absolute norm into `rieszWeightedSum` of its real norm
coefficients `TauCeti.normCoeff K`. -/
theorem rieszIdealSum_eq_rieszWeightedSum (K : Type) [Field K] [NumberField K]
    (b : Ideal (𝓞 K) → ℝ) (z : ℝ) :
    rieszIdealSum K b z =
      rieszWeightedSum
        (fun n ↦ (TauCeti.normCoeff K (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ)) n).re)
        z := by
  let S : Set (Ideal (𝓞 K)) := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ z}
  have hS_eq : S = Subtype.val '' (TauCeti.idealsLE K z : Set ((Ideal (𝓞 K))⁰)) := by
    ext I
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, TauCeti.idealsLE,
      TauCeti.mem_normLE, Subtype.exists, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨hI, hN⟩
      exact ⟨I, hI, hN, rfl⟩
    · rintro ⟨J, hJ, hN, rfl⟩
      exact ⟨hJ, hN⟩
  have hS_fin : S.Finite := by
    rw [hS_eq]
    exact (TauCeti.idealsLE K z).finite_toSet.image Subtype.val
  have hsum_ideal : rieszIdealSum K b z =
      ∑ A ∈ TauCeti.idealsLE K z,
        b (A : Ideal (𝓞 K)) * (1 / (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) - 1 / z) := by
    rw [rieszIdealSum]
    change ∑ᶠ I ∈ S, b I * (1 / (Ideal.absNorm I : ℝ) - 1 / z) = _
    rw [finsum_mem_eq_finite_toFinset_sum _ hS_fin]
    have hto : hS_fin.toFinset = (TauCeti.idealsLE K z).image Subtype.val := by
      ext I
      simp only [Set.Finite.mem_toFinset, Finset.mem_image, hS_eq, Set.mem_image, Finset.mem_coe]
    rw [hto, Finset.sum_image (fun x _ y _ h ↦ Subtype.val_injective h)]
  have hle_one : ∀ {w : ℝ}, w ≤ 1 → rieszIdealSum K b w = 0 := by
    intro w hw
    rw [rieszIdealSum]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun I hI ↦ ?_
    have hI0 : I ≠ ⊥ := hI.1
    have hN1 : 1 ≤ Ideal.absNorm I := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI0)
    have hNw : (Ideal.absNorm I : ℝ) ≤ w := hI.2
    have hw_eq : w = 1 := le_antisymm hw (le_trans (by exact_mod_cast hN1) hNw)
    have hN_eq : Ideal.absNorm I = 1 :=
      le_antisymm (by exact_mod_cast hNw.trans hw) hN1
    subst hw_eq
    simp [hN_eq]
  rcases le_or_gt z 1 with hz | hz
  · rw [hle_one hz, rieszWeightedSum_eq_zero_of_le_one _ hz]
  · have hz_pos : 0 < z := zero_lt_one.trans hz
    have hC := TauCeti.sum_idealsLE_mul_div_absNorm_sub_one_eq_rieszSum_normCoeff K
      (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ)) z
    have hC_re : (∑ A ∈ TauCeti.idealsLE K z,
        b (A : Ideal (𝓞 K)) * (z / (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) - 1)) =
        (TauCeti.rieszSum
          (TauCeti.normCoeff K (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ))) z).re := by
      have hsum_cast : ((∑ A ∈ TauCeti.idealsLE K z,
          b (A : Ideal (𝓞 K)) * (z / (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) - 1) : ℝ) : ℂ) =
          ∑ A ∈ TauCeti.idealsLE K z,
            (b (A : Ideal (𝓞 K)) : ℂ) *
              ((z : ℂ) / Ideal.absNorm (A : Ideal (𝓞 K)) - 1) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        push_cast
        rfl
      rw [← hsum_cast] at hC
      have := congrArg Complex.re hC
      simpa using this
    have hR_re : rieszWeightedSum
        (fun n ↦ (TauCeti.normCoeff K (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ)) n).re)
        z =
        (TauCeti.rieszSum
          (TauCeti.normCoeff K (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ))) z).re / z := by
      have hdiv := rieszWeightedSum_eq_rieszSum_div
        (fun n ↦ (TauCeti.normCoeff K (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ)) n).re)
        z
      have him_zero : ∀ n,
          (TauCeti.normCoeff K (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ)) n).im = 0 := by
        intro n
        rw [TauCeti.normCoeff_eq_sum_normFiber]
        simp
      have hcoeff_eq : (fun n ↦ ((TauCeti.normCoeff K
          (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ)) n).re : ℂ)) =
          TauCeti.normCoeff K (fun A : (Ideal (𝓞 K))⁰ ↦ (b (A : Ideal (𝓞 K)) : ℂ)) := by
        ext n
        exact Complex.ext rfl (by simp [him_zero n])
      rw [hcoeff_eq] at hdiv
      have hre := congrArg Complex.re hdiv
      simpa [Complex.div_ofReal_re] using hre
    rw [hsum_ideal, hR_re, ← hC_re, Finset.sum_div]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hA_ne : (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp A.2))
    field_simp [hA_ne, hz_pos.ne']

/-- Local copy of `idealVonMangoldt` (from `New.Analytic.Defs`, without colliding on name):
`log N𝔭` if `I = 𝔭 ^ k` (`k ≥ 1`, `𝔭` maximal), `0` otherwise. -/
noncomputable def idealLambda (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)) : ℝ :=
  open Classical in
  if h : ∃ (P : Ideal (𝓞 K)) (k : ℕ), P.IsMaximal ∧ 0 < k ∧ I = P ^ k then
    Real.log (Ideal.absNorm h.choose : ℝ) else 0

/-- Local copy of `quadCharPrime` (without colliding on name). -/
noncomputable def quadTwistPrime {K : Type} [Field K] [NumberField K]
    (δ : 𝓞 K) (P : Ideal (𝓞 K)) : ℤ :=
  open Classical in
  if hP : P.IsMaximal then
    if (δ : 𝓞 K) ∈ P then 0 else if (2 : 𝓞 K) ∈ P then 1 else
      haveI : P.IsMaximal := hP
      letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
      letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
      quadraticChar (𝓞 K ⧸ P) (Ideal.Quotient.mk P (-δ))
  else 0

/-- Local copy of `quadChar` (without colliding on name). -/
noncomputable def quadTwistChar {K : Type} [Field K] [NumberField K]
    (δ : 𝓞 K) (I : Ideal (𝓞 K)) : ℤ :=
  open Classical in
  if I = ⊥ then 0 else ((UniqueFactorizationMonoid.normalizedFactors I).map (quadTwistPrime δ)).prod

/-- `|quadTwistPrime δ P| ≤ 1` for every ideal `P`. -/
lemma abs_quadTwistPrime_le_one {K : Type} [Field K] [NumberField K]
    (δ : 𝓞 K) (P : Ideal (𝓞 K)) : |quadTwistPrime δ P| ≤ 1 := by
  classical
  unfold quadTwistPrime
  split_ifs with hP hδ h2
  · simp
  · simp
  · have : P.IsMaximal := hP
    let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    have hval := quadraticChar_isQuadratic (𝓞 K ⧸ P) (Ideal.Quotient.mk P (-δ))
    rcases hval with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]; norm_num
  · simp

/-- `|quadTwistChar δ I| ≤ 1` for every ideal `I`. -/
lemma abs_quadTwistChar_le_one {K : Type} [Field K] [NumberField K]
    (δ : 𝓞 K) (I : Ideal (𝓞 K)) : |quadTwistChar δ I| ≤ 1 := by
  classical
  unfold quadTwistChar
  split_ifs
  · simp
  · refine Multiset.induction_on (UniqueFactorizationMonoid.normalizedFactors I) (by simp) ?_
    intro P s ih
    rw [Multiset.map_cons, Multiset.prod_cons, abs_mul]
    calc
      |quadTwistPrime δ P| * |((s.map (quadTwistPrime δ)).prod)|
          ≤ 1 * |((s.map (quadTwistPrime δ)).prod)| :=
            mul_le_mul_of_nonneg_right (abs_quadTwistPrime_le_one δ P) (abs_nonneg _)
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ih zero_le_one
      _ = 1 := one_mul 1

/-- Real absolute bound for `quadTwistChar δ (Ideal.relNorm (𝓞 F) I)`. -/
lemma abs_quadTwistChar_relNorm_le_one {F M : Type} [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M] (δ : 𝓞 F) (I : Ideal (𝓞 M)) :
    |(quadTwistChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)| ≤ 1 := by
  exact_mod_cast abs_quadTwistChar_le_one δ (Ideal.relNorm (𝓞 F) I)

/-- `idealLambda K` at a nonzero ideal agrees with `TauCeti.IdealArithmeticFunction.vonMangoldt`. -/
lemma idealLambda_eq_vonMangoldt (K : Type) [Field K] [NumberField K] (A : (Ideal (𝓞 K))⁰) :
    (idealLambda K (A : Ideal (𝓞 K)) : ℂ) = TauCeti.IdealArithmeticFunction.vonMangoldt A := by
  classical
  have hiff : (∃ (P : Ideal (𝓞 K)) (k : ℕ), P.IsMaximal ∧ 0 < k ∧ (A : Ideal (𝓞 K)) = P ^ k) ↔
      IsPrimePow (A : Ideal (𝓞 K)) := by
    constructor
    · rintro ⟨P, k, hP, hk, hpow⟩
      exact ⟨P, k, Ideal.prime_of_isPrime hP.ne_bot_of_isIntegral_int hP.isPrime, hk, hpow.symm⟩
    · rintro ⟨P, k, hP, hk, hpow⟩
      have hPp : P.IsPrime := Ideal.isPrime_of_prime hP
      exact ⟨P, k, hPp.isMaximal hP.ne_zero, hk, hpow.symm⟩
  by_cases h : ∃ (P : Ideal (𝓞 K)) (k : ℕ), P.IsMaximal ∧ 0 < k ∧ (A : Ideal (𝓞 K)) = P ^ k
  · obtain ⟨k, hP, hk, hpow⟩ := h.choose_spec
    have hP_prime : Prime h.choose := Ideal.prime_of_isPrime hP.ne_bot_of_isIntegral_int hP.isPrime
    rw [idealLambda, dite_eq_left h,
      TauCeti.IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow hP_prime hk hpow.symm]
  · rw [idealLambda, dite_eq_right h,
      TauCeti.IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow (mt hiff.mpr h)]
    simp

/-- `idealLambda K ⊥ = 0`. -/
@[simp]
lemma idealLambda_bot (K : Type) [Field K] [NumberField K] : idealLambda K ⊥ = 0 := by
  classical
  unfold idealLambda
  split_ifs with h
  · obtain ⟨P, k, hP, hk, hpow⟩ := h
    have hP_prime : Prime P := Ideal.prime_of_isPrime hP.ne_bot_of_isIntegral_int hP.isPrime
    have hpow_ne : P ^ k ≠ ⊥ := by
      simpa [Ideal.zero_eq_bot] using pow_ne_zero k hP_prime.ne_zero
    exact absurd hpow.symm hpow_ne
  · rfl

/-- Real norm-regrouped hit coefficients `∑_{N(I)=n} Λ_M(I) (1 - η(I))` for `η : Ideal (𝓞 M) → ℝ`. -/
noncomputable def idealHitCoeff (M : Type) [Field M] [NumberField M]
    (η : Ideal (𝓞 M) → ℝ) (n : ℕ) : ℝ :=
  (TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n).re -
    (TauCeti.normCoeff M
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ)) n).re

/-- Hit smoothed sum over ideals of `M` for an ideal weight `η : Ideal (𝓞 M) → ℝ`. -/
noncomputable def idealHitSum (M : Type) [Field M] [NumberField M]
    (η : Ideal (𝓞 M) → ℝ) (z : ℝ) : ℝ :=
  rieszIdealSum M (fun I ↦ idealLambda M I * (1 - η I)) z

/-- Hit constant `lim_{z → ∞} (idealHitSum M η z - log z)`. -/
noncomputable def idealHitConst (M : Type) [Field M] [NumberField M] (η : Ideal (𝓞 M) → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun z : ℝ ↦ idealHitSum M η z - Real.log z

/-- Hit remainder `idealHitSum M η z - log z - idealHitConst M η`. -/
noncomputable def idealRhit (M : Type) [Field M] [NumberField M]
    (η : Ideal (𝓞 M) → ℝ) (z : ℝ) : ℝ :=
  idealHitSum M η z - Real.log z - idealHitConst M η

/-- Real cross coefficients `w_cross(n) = Λ(n) - (1 / g) ∑_{N(𝔟) = n} Λ_F(𝔟) η(𝔟)`. -/
noncomputable def idealCrossCoeff (F : Type) [Field F] [NumberField F]
    (η : Ideal (𝓞 F) → ℝ) (n : ℕ) : ℝ :=
  Λ n - (Module.finrank ℚ F : ℝ)⁻¹ *
    (TauCeti.normCoeff F
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re

/-- Cross smoothed sum `∑_{1 ≤ n ≤ z} w_cross(n) (1/n - 1/z)`. -/
noncomputable def idealCrossSum (F : Type) [Field F] [NumberField F]
    (η : Ideal (𝓞 F) → ℝ) (z : ℝ) : ℝ :=
  rieszWeightedSum (idealCrossCoeff F η) z

/-- Cross constant `lim_{z → ∞} (idealCrossSum F η z - log z)`. -/
noncomputable def idealCrossConst (F : Type) [Field F] [NumberField F] (η : Ideal (𝓞 F) → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun z : ℝ ↦ idealCrossSum F η z - Real.log z

/-- Cross remainder `idealCrossSum F η z - log z - idealCrossConst F η`. -/
noncomputable def idealRoff (F : Type) [Field F] [NumberField F]
    (η : Ideal (𝓞 F) → ℝ) (z : ℝ) : ℝ :=
  idealCrossSum F η z - Real.log z - idealCrossConst F η

/-- `idealHitSum M η z` equals `rieszWeightedSum (idealHitCoeff M η) z`. -/
lemma idealHitSum_eq_rieszWeightedSum (M : Type) [Field M] [NumberField M]
    (η : Ideal (𝓞 M) → ℝ) (z : ℝ) :
    idealHitSum M η z = rieszWeightedSum (idealHitCoeff M η) z := by
  rw [idealHitSum, rieszIdealSum_eq_rieszWeightedSum]
  congr 1
  ext n
  have hfun : (fun A : (Ideal (𝓞 M))⁰ ↦ ((idealLambda M (A : Ideal (𝓞 M)) * (1 - η (A : Ideal (𝓞 M))) : ℝ) : ℂ)) =
      TauCeti.IdealArithmeticFunction.vonMangoldt -
        TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ) := by
    ext A
    simp only [Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply, idealLambda_eq_vonMangoldt]
    ring
  rw [hfun, map_sub]
  rfl

/-- Bound `|idealHitCoeff M η n| ≤ 2 * [M : ℚ] * Λ(n)` whenever `|η I| ≤ 1` for nonzero `I`. -/
lemma abs_idealHitCoeff_le (M : Type) [Field M] [NumberField M] {η : Ideal (𝓞 M) → ℝ}
    (hη : ∀ A : (Ideal (𝓞 M))⁰, |η (A : Ideal (𝓞 M))| ≤ 1) (n : ℕ) :
    |idealHitCoeff M η n| ≤ 2 * (Module.finrank ℚ M : ℝ) * Λ n := by
  have h1 : ‖TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n‖ ≤
      (Module.finrank ℚ M : ℝ) * Λ n := by
    simpa [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one] using
      TauCeti.IdealArithmeticFunction.norm_normCoeff_vonMangoldtTransform_le
        (K := M) 1 (fun _ _ ↦ by simp) n
  have h2 : ‖TauCeti.normCoeff M
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ)) n‖ ≤
      (Module.finrank ℚ M : ℝ) * Λ n :=
    TauCeti.IdealArithmeticFunction.norm_normCoeff_vonMangoldtTransform_le
      (K := M) (fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))
      (fun A _ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hη A) n
  have hr1 : |(TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n).re| ≤
      (Module.finrank ℚ M : ℝ) * Λ n :=
    (Complex.abs_re_le_norm _).trans h1
  have hr2 : |(TauCeti.normCoeff M
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ)) n).re| ≤
      (Module.finrank ℚ M : ℝ) * Λ n :=
    (Complex.abs_re_le_norm _).trans h2
  calc
    |idealHitCoeff M η n|
        ≤ |(TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n).re| +
            |(TauCeti.normCoeff M
              (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ)) n).re| :=
          abs_sub _ _
    _ ≤ (Module.finrank ℚ M : ℝ) * Λ n + (Module.finrank ℚ M : ℝ) * Λ n := add_le_add hr1 hr2
    _ = 2 * (Module.finrank ℚ M : ℝ) * Λ n := by ring

/-- Bound `|idealCrossCoeff F η n| ≤ 2 * Λ(n)` whenever `|η I| ≤ 1` for nonzero `I`. -/
lemma abs_idealCrossCoeff_le (F : Type) [Field F] [NumberField F] {η : Ideal (𝓞 F) → ℝ}
    (hη : ∀ A : (Ideal (𝓞 F))⁰, |η (A : Ideal (𝓞 F))| ≤ 1) (n : ℕ) :
    |idealCrossCoeff F η n| ≤ 2 * Λ n := by
  have hg_pos : (0 : ℝ) < Module.finrank ℚ F := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h2 : ‖TauCeti.normCoeff F
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n‖ ≤
      (Module.finrank ℚ F : ℝ) * Λ n :=
    TauCeti.IdealArithmeticFunction.norm_normCoeff_vonMangoldtTransform_le
      (K := F) (fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))
      (fun A _ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hη A) n
  have h2_re : |(Module.finrank ℚ F : ℝ)⁻¹ * (TauCeti.normCoeff F
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re| ≤
      Λ n := by
    rw [abs_mul, abs_inv, abs_of_pos hg_pos]
    calc
      (Module.finrank ℚ F : ℝ)⁻¹ * |(TauCeti.normCoeff F
          (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re|
          ≤ (Module.finrank ℚ F : ℝ)⁻¹ * ((Module.finrank ℚ F : ℝ) * Λ n) :=
            mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h2) (by positivity)
      _ = Λ n := inv_mul_cancel_left₀ hg_pos.ne' _
  calc
    |idealCrossCoeff F η n|
        ≤ |Λ n| + |(Module.finrank ℚ F : ℝ)⁻¹ * (TauCeti.normCoeff F
            (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re| :=
          abs_sub _ _
    _ ≤ Λ n + Λ n :=
          add_le_add (by rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]) h2_re
    _ = 2 * Λ n := by ring

/-- Imaginary part of `normCoeff K (vonMangoldtTransform (η · : ℝ)) n` vanishes. -/
private lemma im_normCoeff_vonMangoldtTransform_real (K : Type) [Field K] [NumberField K]
    (η : Ideal (𝓞 K) → ℝ) (n : ℕ) :
    (TauCeti.normCoeff K
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 K)) : ℂ)) n).im =
      0 := by
  rw [TauCeti.normCoeff_eq_sum_normFiber]
  simp [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
    TauCeti.IdealArithmeticFunction.vonMangoldt_im]

/-- Dirichlet series of `idealHitCoeff M η` on `1 < Re s` in terms of `dedekindZeta M` and the
Dirichlet series of the twisted von Mangoldt transform. -/
lemma LSeries_idealHitCoeff (M : Type) [Field M] [NumberField M] {η : Ideal (𝓞 M) → ℝ}
    (hη : ∀ A : (Ideal (𝓞 M))⁰, |η (A : Ideal (𝓞 M))| ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (idealHitCoeff M η n : ℂ)) s =
      -logDeriv (NumberField.dedekindZeta M) s -
        LSeries (TauCeti.normCoeff M
          (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))) s := by
  have h1_eq : (fun n ↦ ((TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n).re : ℂ)) =
      fun n ↦ (TauCeti.primeVonMangoldtCoeff M Set.univ n : ℂ) := by
    ext n
    have him : (TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n).im = 0 := by
      have h1 : (TauCeti.IdealArithmeticFunction.vonMangoldt : TauCeti.IdealArithmeticFunction M) =
          TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun _ ↦ ((1 : ℝ) : ℂ) := by
        ext A; simp [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply]
      rw [h1]
      exact im_normCoeff_vonMangoldtTransform_real M (fun _ ↦ 1) n
    have hre_eq : ((TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n).re : ℂ) =
        TauCeti.normCoeff M TauCeti.IdealArithmeticFunction.vonMangoldt n :=
      Complex.ext rfl (by simp [him])
    rw [hre_eq, TauCeti.normCoeff_vonMangoldt]
  have h2_eq : (fun n ↦ ((TauCeti.normCoeff M
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ)) n).re : ℂ)) =
      TauCeti.normCoeff M
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ)) := by
    ext n
    exact Complex.ext rfl (by simp [im_normCoeff_vonMangoldtTransform_real])
  have hsum1 : LSeriesSummable (fun n ↦ (TauCeti.primeVonMangoldtCoeff M Set.univ n : ℂ)) s :=
    (TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ hs).LSeriesSummable
  have hsum2 : LSeriesSummable
      (TauCeti.normCoeff M
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))) s := by
    rw [← h2_eq]
    refine LSeriesSummable_of_abs_le_mul_vonMangoldt (C₀ := (Module.finrank ℚ M : ℝ))
      (by positivity) (fun n ↦ ?_) hs
    have hle := TauCeti.IdealArithmeticFunction.norm_normCoeff_vonMangoldtTransform_le
      (K := M) (fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))
      (fun A _ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hη A) n
    exact (Complex.abs_re_le_norm _).trans hle
  have hterm : ∀ n : ℕ, LSeries.term (fun k ↦ (idealHitCoeff M η k : ℂ)) s n =
      LSeries.term (fun k ↦ (TauCeti.primeVonMangoldtCoeff M Set.univ k : ℂ)) s n -
        LSeries.term (TauCeti.normCoeff M
          (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))) s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, idealHitCoeff, Complex.ofReal_sub,
        congrFun h1_eq n, congrFun h2_eq n, sub_div]
  have hsub : LSeries (fun n ↦ (idealHitCoeff M η n : ℂ)) s =
      LSeries (fun n ↦ (TauCeti.primeVonMangoldtCoeff M Set.univ n : ℂ)) s -
        LSeries (TauCeti.normCoeff M
          (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))) s := by
    rw [LSeries, tsum_congr hterm, hsum1.tsum_sub hsum2]
    rfl
  rw [hsub, TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hs,
    logDeriv_apply, neg_div]

/-- Dirichlet series of `idealCrossCoeff F η` on `1 < Re s` in terms of `riemannZeta` and the
Dirichlet series of the twisted von Mangoldt transform. -/
lemma LSeries_idealCrossCoeff (F : Type) [Field F] [NumberField F] {η : Ideal (𝓞 F) → ℝ}
    (hη : ∀ A : (Ideal (𝓞 F))⁰, |η (A : Ideal (𝓞 F))| ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (idealCrossCoeff F η n : ℂ)) s =
      -logDeriv riemannZeta s - (Module.finrank ℚ F : ℂ)⁻¹ *
        LSeries (TauCeti.normCoeff F
          (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))) s := by
  have h2_eq : (fun n ↦ ((TauCeti.normCoeff F
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re : ℂ)) =
      TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) := by
    ext n
    exact Complex.ext rfl (by simp [im_normCoeff_vonMangoldtTransform_real])
  have hsum1 : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hs2 : LSeriesSummable
      (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))) s := by
    rw [← h2_eq]
    refine LSeriesSummable_of_abs_le_mul_vonMangoldt (C₀ := (Module.finrank ℚ F : ℝ))
      (by positivity) (fun n ↦ ?_) hs
    have hle := TauCeti.IdealArithmeticFunction.norm_normCoeff_vonMangoldtTransform_le
      (K := F) (fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))
      (fun A _ ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hη A) n
    exact (Complex.abs_re_le_norm _).trans hle
  have hterm : ∀ n : ℕ, LSeries.term (fun k ↦ (idealCrossCoeff F η k : ℂ)) s n =
      LSeries.term (fun k ↦ (Λ k : ℂ)) s n -
        (Module.finrank ℚ F : ℂ)⁻¹ * LSeries.term (TauCeti.normCoeff F
          (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))) s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, idealCrossCoeff, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, congrFun h2_eq n]
      ring
  have hsub : LSeries (fun n ↦ (idealCrossCoeff F η n : ℂ)) s =
      LSeries (fun n ↦ (Λ n : ℂ)) s - (Module.finrank ℚ F : ℂ)⁻¹ *
        LSeries (TauCeti.normCoeff F
          (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))) s := by
    rw [LSeries, tsum_congr hterm, hsum1.tsum_sub (hs2.mul_left _), tsum_mul_left]
    rfl
  rw [hsub, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    logDeriv_apply, neg_div]

/-! ### Concrete far cut-off and constant evaluation (WA Prop. 4.1) -/

/-- Local congruence of `logDeriv` on neighborhoods. -/
private lemma logDeriv_eq_of_eventuallyEq {f g : ℂ → ℂ} {s : ℂ} (h : f =ᶠ[𝓝 s] g) :
    logDeriv f s = logDeriv g s := by
  simp [logDeriv_apply, h.deriv_eq, h.eq_of_nhds]

/-- Relating `-logDeriv (dedekindZeta K) s` to `-logDeriv (dedekindZetaPoleRemoved K) s` on
`1 < Re s`: `-logDeriv ζ_K(s) = 1 / (s - 1) - logDeriv ((s - 1) ζ_K(s))`. -/
lemma neg_logDeriv_dedekindZeta_eq_inv_sub_poleRemoved (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (NumberField.dedekindZeta K) s =
      1 / (s - 1) - logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved K) s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ_ne : TauCeti.LFunctions.dedekindZetaC K s ≠ 0 :=
    TauCeti.LFunctions.dedekindZetaC_ne_zero_of_one_le_re K hs.le hs1
  have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
  have hlog_eq : logDeriv (NumberField.dedekindZeta K) s =
      logDeriv (TauCeti.LFunctions.dedekindZetaC K) s := by
    refine logDeriv_eq_of_eventuallyEq ?_
    filter_upwards [hnhds] with z hz
    exact (TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta K hz).symm
  have hpole_eq : TauCeti.LFunctions.dedekindZetaPoleRemoved K =ᶠ[𝓝 s]
      fun z : ℂ ↦ (z - 1) * TauCeti.LFunctions.dedekindZetaC K z := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact TauCeti.LFunctions.dedekindZetaPoleRemoved_apply_of_ne_one K hz
  have hlog_pole : logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved K) s =
      1 / (s - 1) + logDeriv (TauCeti.LFunctions.dedekindZetaC K) s := by
    rw [logDeriv_eq_of_eventuallyEq hpole_eq,
      logDeriv_fun_mul (f := fun z ↦ z - 1) s hsub hζ_ne
        (differentiableAt_id.sub_const 1)
        (TauCeti.LFunctions.analyticAt_dedekindZetaC K hs1).differentiableAt,
      logDeriv_apply (· - 1), deriv_sub_const, deriv_id'', one_div]
  rw [hlog_eq, hlog_pole]
  ring

/-- Relating `-logDeriv riemannZeta s` to `-logDeriv riemannZeta₁ s` on `1 < Re s`:
`-logDeriv ζ(s) = 1 / (s - 1) - logDeriv ((s - 1) ζ(s))`. -/
lemma neg_logDeriv_riemannZeta_eq_inv_sub_riemannZeta₁ {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = 1 / (s - 1) - logDeriv riemannZeta₁ s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hpole_eq : riemannZeta₁ =ᶠ[𝓝 s] fun z : ℂ ↦ (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    rw [riemannZeta_eq_inv_sub_mul hz, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
  have hdiff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hlog_pole : logDeriv riemannZeta₁ s = 1 / (s - 1) + logDeriv riemannZeta s := by
    rw [logDeriv_eq_of_eventuallyEq hpole_eq,
      logDeriv_fun_mul (f := fun z ↦ z - 1) s hsub hζ_ne (differentiableAt_id.sub_const 1) hdiff,
      logDeriv_apply (· - 1), deriv_sub_const, deriv_id'', one_div]
  rw [hlog_pole]
  ring

/-- Unconditional zero-free-region bound for `logDeriv riemannZeta₁` on `Re s ≥ 1 - l ^ (-25)`,
`‖s‖ ≤ exp l`, derived from `New.eventually_norm_logDeriv_entireL_le (1 : DirichletCharacter ℂ 1)`. -/
lemma eventually_norm_logDeriv_riemannZeta₁_le :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (logDeriv riemannZeta₁) s ∧ ‖logDeriv riemannZeta₁ s‖ ≤ 2 * l ^ 25 := by
  have h_zeta : New.entireL (1 : DirichletCharacter ℂ 1) = riemannZeta₁ := by
    have h_eq (s : ℂ) (hs : s ≠ 1) : (s - 1) * riemannZeta s = riemannZeta₁ s := by
      rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.2 hs)]
    simpa [New.entireL, Function.update_eq_iff] using h_eq
  filter_upwards [New.eventually_norm_logDeriv_entireL_le (1 : DirichletCharacter ℂ 1)]
    with l hl s hre hnorm
  obtain ⟨hne, hle⟩ := hl s hre hnorm
  rw [h_zeta] at hne hle
  have hdiff : DifferentiableAt ℂ (logDeriv riemannZeta₁) s := by
    have han := (differentiable_riemannZeta₁.analyticAt s).logDeriv hne
    exact han.differentiableAt
  exact ⟨hdiff, hle⟩

/-- **Hit remainder far cut-off and constant evaluation (Tauberian route)**:
for a number field `M` and ideal weight `η : Ideal (𝓞 M) → ℝ` with `|η I| ≤ 1`, if
`-logDeriv (dedekindZetaPoleRemoved M) + logDeriv L_eta` has an analytic zero-free-region
polynomial bound and `L_eta` continues the Dirichlet series of `Λ_M · η` on `Re s > 1`, then:
1. `(logDeriv L_eta 1).im = 0`;
2. `idealHitConst M η = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1`;
3. `∀ B : ℕ, ∀ᶠ y in atTop, |idealRhit M η y| ≤ 1 / (Real.log y) ^ B`. -/
theorem hit_far_cutoff_and_const_of_transform (M : Type) [Field M] [NumberField M]
    {η : Ideal (𝓞 M) → ℝ} (hη : ∀ A : (Ideal (𝓞 M))⁰, |η (A : Ideal (𝓞 M))| ≤ 1)
    {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff M
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))) s =
        -logDeriv L_eta s)
    {A : ℕ}
    (hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z : ℂ ↦
        -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) z + logDeriv L_eta z) s ∧
      ‖-logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) s + logDeriv L_eta s‖ ≤ l ^ A) :
    (logDeriv L_eta 1).im = 0 ∧
      idealHitConst M η = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |idealRhit M η y| ≤ 1 / Real.log y ^ B) := by
  let H : ℂ → ℂ := fun z ↦
    -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) z + logDeriv L_eta z
  have hH_eq : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ (idealHitCoeff M η n : ℂ)) s = 1 / (s - 1) + H s := by
    intro s hs
    rw [LSeries_idealHitCoeff M hη hs, neg_logDeriv_dedekindZeta_eq_inv_sub_poleRemoved M hs,
      hL s hs]
    dsimp [H]
    ring
  have hres := eventually_abs_rieszRemainder_le_of_compensated_transform
    (C₀ := 2 * (Module.finrank ℚ M : ℝ)) (by positivity)
    (abs_idealHitCoeff_le M hη) 1 hH_eq hH_bound
  have hH1 : H 1 = -(NumberField.eulerKroneckerConstant M : ℂ) + logDeriv L_eta 1 := by
    simp [H, NumberField.logDeriv_dedekindZetaPoleRemoved_one]
  have hH1_re : (H 1).re - 1 = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 := by
    rw [hH1]
    simp
    ring
  have him : (logDeriv L_eta 1).im = 0 := by
    have h1 := hres.1
    rw [hH1] at h1
    simpa using h1
  have hconst_eq : idealHitConst M η =
      (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 := by
    have heq : (fun z : ℝ ↦ idealHitSum M η z - Real.log z) =
        rieszRemainder₀ (idealHitCoeff M η) 1 := by
      ext z
      simp [idealHitSum_eq_rieszWeightedSum, rieszRemainder₀]
    rw [idealHitConst, heq, ← rieszRemainderConst]
    exact hres.2.2.2.1.trans hH1_re
  refine ⟨him, hconst_eq, fun B ↦ ?_⟩
  filter_upwards [hres.2.1 B] with y hy
  have hR_eq : idealRhit M η y =
      rieszRemainder (idealHitCoeff M η) 1 ((H 1).re - 1) y := by
    simp [idealRhit, idealHitSum_eq_rieszWeightedSum, rieszRemainder, hconst_eq, hH1_re]
  rwa [hR_eq]

/-- Quotient specialization of `hit_far_cutoff_and_const_of_transform` when `L_eta` agrees with
`dedekindZetaC ML / dedekindZetaC M` near `1` (the unramified / `FamilyDmax` case):
`idealHitConst M η = γ_{ML} - 2 γ_M - 1`. -/
theorem hit_const_eq_eulerKronecker_of_quotient (M ML : Type) [Field M] [NumberField M]
    [Field ML] [NumberField ML] {η : Ideal (𝓞 M) → ℝ}
    {L_eta : ℂ → ℂ} (hQ : L_eta =ᶠ[𝓝 1] fun s ↦
      TauCeti.LFunctions.dedekindZetaPoleRemoved ML s /
        TauCeti.LFunctions.dedekindZetaPoleRemoved M s)
    (hconst : idealHitConst M η =
      (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1) :
    idealHitConst M η =
      NumberField.eulerKroneckerConstant ML - 2 * NumberField.eulerKroneckerConstant M - 1 := by
  have hQ_log : logDeriv L_eta 1 =
      logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved ML) 1 -
        logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) 1 := by
    rw [logDeriv_eq_of_eventuallyEq hQ]
    exact logDeriv_div 1
      (by simp [NumberField.dedekindZeta_residue_ne_zero])
      (by simp [NumberField.dedekindZeta_residue_ne_zero])
      (TauCeti.LFunctions.analyticAt_dedekindZetaPoleRemoved ML 1).differentiableAt
      (TauCeti.LFunctions.analyticAt_dedekindZetaPoleRemoved M 1).differentiableAt
  rw [hQ_log, NumberField.logDeriv_dedekindZetaPoleRemoved_one ML,
    NumberField.logDeriv_dedekindZetaPoleRemoved_one M, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_re] at hconst
  linarith

/-- **Hit remainder far cut-off and constant evaluation (classical summatory error route)**:
from `|(∑_{N(I) ≤ t} Λ_M(I) (1 - η(I))) - t| ≤ t / (log t)^B` and the right-hand limit of
`logDeriv L_eta` at `1⁺`, deduces `idealHitConst M η = (logDeriv L_eta 1).re - γ_M - 1` and
`∀ B, ∀ᶠ y in atTop, |idealRhit M η y| ≤ 1 / (log y)^B`. -/
theorem hit_far_cutoff_and_const_of_summatory_error (M : Type) [Field M] [NumberField M]
    {η : Ideal (𝓞 M) → ℝ} (hη : ∀ A : (Ideal (𝓞 M))⁰, |η (A : Ideal (𝓞 M))| ≤ 1)
    {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff M
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 M)) : ℂ))) s =
        -logDeriv L_eta s)
    (hE : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, idealHitCoeff M η n) - t| ≤ t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) :
    idealHitConst M η = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |idealRhit M η y| ≤ 1 / Real.log y ^ B) := by
  let c : ℝ := (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1
  have hc_eq : (c : ℂ) = -(NumberField.eulerKroneckerConstant M : ℂ) + logDeriv L_eta 1 - 1 := by
    apply Complex.ext
    · simp [c]
      ring
    · simp [hL_im]
  have ha_sum : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      LSeriesSummable (fun n ↦ (idealHitCoeff M η n : ℂ)) (σ : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact LSeriesSummable_of_abs_le_mul_vonMangoldt (by positivity)
      (abs_idealHitCoeff_le M hη) (by simpa using hσ)
  have hζ_tend : Tendsto
      (fun σ : ℝ ↦ -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) (σ : ℂ))
      (𝓝[>] 1) (𝓝 (-(NumberField.eulerKroneckerConstant M : ℂ))) := by
    have han : ContinuousAt (fun z : ℂ ↦
        -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) z) ((1 : ℝ) : ℂ) := by
      simpa using (TauCeti.LFunctions.analyticAt_logDeriv_dedekindZetaPoleRemoved_one M).continuousAt.neg
    have hcont_re : ContinuousAt (fun σ : ℝ ↦
        -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) (σ : ℂ)) 1 :=
      han.comp Complex.continuous_ofReal.continuousAt
    simpa [NumberField.logDeriv_dedekindZetaPoleRemoved_one] using
      hcont_re.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hc_tend : Tendsto (fun σ : ℝ ↦ LSeries (fun n ↦ (idealHitCoeff M η n : ℂ)) (σ : ℂ) -
      (1 : ℂ) * σ / ((σ : ℂ) - 1)) (𝓝[>] 1) (𝓝 (c : ℂ)) := by
    have hsum_tend := ((hζ_tend.add hL_tend).sub (tendsto_const_nhds (x := (1 : ℂ))))
    rw [← hc_eq] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
    have hσ_sub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ.ne')
    rw [LSeries_idealHitCoeff M hη hσ_re, neg_logDeriv_dedekindZeta_eq_inv_sub_poleRemoved M hσ_re,
      hL _ hσ_re]
    field_simp [hσ_sub]
    ring
  have hres := eventually_abs_rieszRemainder_le_of_summatory_error ha_sum
    (by simpa only [one_mul] using hE) hc_tend
  have hconst_eq : idealHitConst M η = c := by
    have heq : (fun z : ℝ ↦ idealHitSum M η z - Real.log z) =
        rieszRemainder₀ (idealHitCoeff M η) 1 := by
      ext z
      simp [idealHitSum_eq_rieszWeightedSum, rieszRemainder₀]
    rw [idealHitConst, heq, ← rieszRemainderConst]
    exact hres.2.2.1
  refine ⟨hconst_eq, fun B ↦ ?_⟩
  filter_upwards [hres.1 B] with y hy
  have hR_eq : idealRhit M η y = rieszRemainder (idealHitCoeff M η) 1 c y := by
    simp [idealRhit, idealHitSum_eq_rieszWeightedSum, rieszRemainder, hconst_eq]
  rwa [hR_eq]

/-- **Cross remainder far cut-off and constant evaluation (Tauberian route, `ℚ`-side unconditional)**:
for a number field `F` of degree `g = [F : ℚ]` and weight `η : Ideal (𝓞 F) → ℝ` with `|η I| ≤ 1`,
if `L_eta` continues the Dirichlet series of `Λ_F · η` on `Re s > 1` with polynomial
`logDeriv` bound in `Re s ≥ 1 - l^(-A), ‖s‖ ≤ exp l` (the `ℚ` side `logDeriv riemannZeta₁` is
discharged unconditionally via `New.eventually_norm_logDeriv_entireL_le`), then:
1. `(logDeriv L_eta 1).im = 0`;
2. `idealCrossConst F η = -1 - Real.eulerMascheroniConstant + (g : ℝ)⁻¹ * (logDeriv L_eta 1).re`;
3. `∀ B : ℕ, ∀ᶠ y in atTop, |idealRoff F η y| ≤ 1 / (Real.log y) ^ B`. -/
theorem cross_far_cutoff_and_const_of_transform (F : Type) [Field F] [NumberField F]
    {η : Ideal (𝓞 F) → ℝ} (hη : ∀ A : (Ideal (𝓞 F))⁰, |η (A : Ideal (𝓞 F))| ≤ 1)
    {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    {A : ℕ}
    (hL_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (logDeriv L_eta) s ∧ ‖logDeriv L_eta s‖ ≤ l ^ A) :
    (logDeriv L_eta 1).im = 0 ∧
      idealCrossConst F η = -1 - Real.eulerMascheroniConstant +
        (Module.finrank ℚ F : ℝ)⁻¹ * (logDeriv L_eta 1).re ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |idealRoff F η y| ≤ 1 / Real.log y ^ B) := by
  let g : ℝ := Module.finrank ℚ F
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  let H : ℂ → ℂ := fun z ↦ -logDeriv riemannZeta₁ z + (g : ℂ)⁻¹ * logDeriv L_eta z
  have hH_eq : ∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ (idealCrossCoeff F η n : ℂ)) s = 1 / (s - 1) + H s := by
    intro s hs
    rw [LSeries_idealCrossCoeff F hη hs, neg_logDeriv_riemannZeta_eq_inv_sub_riemannZeta₁ hs,
      hL s hs]
    dsimp [H, g]
    ring
  let K : ℕ := max A 25 + 1
  have hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ K ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ H s ∧ ‖H s‖ ≤ l ^ K := by
    filter_upwards [eventually_norm_logDeriv_riemannZeta₁_le, hL_bound,
      eventually_ge_atTop (max (3 : ℝ) (2 + g⁻¹))] with l hlζ hlL hl_ge s hre hnorm
    have hl_one : 1 ≤ l := by linarith [le_max_left (3 : ℝ) (2 + g⁻¹)]
    have hm_ge_A : A ≤ max A 25 := le_max_left A 25
    have hm_ge_25 : 25 ≤ max A 25 := le_max_right A 25
    have hre25 : 1 - 1 / l ^ 25 ≤ s.re := by
      have hle : 1 / l ^ K ≤ 1 / l ^ 25 :=
        one_div_le_one_div_of_le (pow_pos (by linarith) 25)
          (pow_le_pow_right₀ hl_one (hm_ge_25.trans (Nat.le_succ _)))
      linarith
    have hreA : 1 - 1 / l ^ A ≤ s.re := by
      have hle : 1 / l ^ K ≤ 1 / l ^ A :=
        one_div_le_one_div_of_le (pow_pos (by linarith) A)
          (pow_le_pow_right₀ hl_one (hm_ge_A.trans (Nat.le_succ _)))
      linarith
    obtain ⟨hdiffζ, hleζ⟩ := hlζ s hre25 hnorm
    obtain ⟨hdiffL, hleL⟩ := hlL s hreA hnorm
    refine ⟨hdiffζ.neg.add (hdiffL.const_mul _), ?_⟩
    have hm_pos : 0 ≤ l ^ max A 25 := by positivity
    calc
      ‖H s‖ = ‖-logDeriv riemannZeta₁ s + (g : ℂ)⁻¹ * logDeriv L_eta s‖ := rfl
      _ ≤ ‖logDeriv riemannZeta₁ s‖ + g⁻¹ * ‖logDeriv L_eta s‖ := by
          simpa [norm_neg, _root_.norm_inv, Complex.norm_real, abs_of_pos hg_pos] using
            norm_add_le (-logDeriv riemannZeta₁ s) ((g : ℂ)⁻¹ * logDeriv L_eta s)
      _ ≤ 2 * l ^ 25 + g⁻¹ * l ^ A := by gcongr
      _ ≤ 2 * l ^ max A 25 + g⁻¹ * l ^ max A 25 := by
          gcongr
      _ = (2 + g⁻¹) * l ^ max A 25 := by ring
      _ ≤ l * l ^ max A 25 :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hl_ge) hm_pos
      _ = l ^ K := (_root_.pow_succ' l (max A 25)).symm
  have hres := eventually_abs_rieszRemainder_le_of_compensated_transform
    (C₀ := 2) (by norm_num) (abs_idealCrossCoeff_le F hη) 1 hH_eq hH_bound
  have hζ1 : logDeriv riemannZeta₁ 1 = (Real.eulerMascheroniConstant : ℂ) := by
    simp [logDeriv_apply, riemannZeta₁_one, deriv_riemannZeta₁_one]
  have hH1 : H 1 = -(Real.eulerMascheroniConstant : ℂ) + (g : ℂ)⁻¹ * logDeriv L_eta 1 := by
    simp [H, hζ1]
  have him : (logDeriv L_eta 1).im = 0 := by
    have h1 := hres.1
    rw [hH1, ← Complex.ofReal_inv] at h1
    have h_im : g⁻¹ * (logDeriv L_eta 1).im = 0 := by
      simpa [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im] using h1
    exact (mul_eq_zero.mp h_im).resolve_left (inv_ne_zero hg_pos.ne')
  have hH1_re : (H 1).re - 1 =
      -1 - Real.eulerMascheroniConstant + g⁻¹ * (logDeriv L_eta 1).re := by
    rw [hH1, ← Complex.ofReal_inv]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hconst_eq : idealCrossConst F η =
      -1 - Real.eulerMascheroniConstant + g⁻¹ * (logDeriv L_eta 1).re := by
    have heq : (fun z : ℝ ↦ idealCrossSum F η z - Real.log z) =
        rieszRemainder₀ (idealCrossCoeff F η) 1 := by
      ext z
      simp only [idealCrossSum, rieszRemainder₀, one_mul]
    rw [idealCrossConst, heq, ← rieszRemainderConst]
    exact hres.2.2.2.1.trans hH1_re
  refine ⟨him, hconst_eq, fun B ↦ ?_⟩
  filter_upwards [hres.2.1 B] with y hy
  have hR_eq : idealRoff F η y =
      rieszRemainder (idealCrossCoeff F η) 1 ((H 1).re - 1) y := by
    simp [idealRoff, idealCrossSum, rieszRemainder, hconst_eq, hH1_re]
  rwa [hR_eq]

/-- **Cross remainder far cut-off and constant evaluation (classical summatory error route)**:
uses TauCeti's unconditional `Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log` for the
`ℚ` part, so only the twisted summatory error `∑_{n ≤ t} ∑_{N(𝔟)=n} Λ_F(𝔟) η(𝔟) = O(t / (log t)^B)`
and the right-hand limit of `logDeriv L_eta` at `1⁺` are required. -/
theorem cross_far_cutoff_and_const_of_summatory_error (F : Type) [Field F] [NumberField F]
    {η : Ideal (𝓞 F) → ℝ} (hη : ∀ A : (Ideal (𝓞 F))⁰, |η (A : Ideal (𝓞 F))| ≤ 1)
    {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    (hE_tw : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re| ≤
        t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) :
    idealCrossConst F η = -1 - Real.eulerMascheroniConstant +
        (Module.finrank ℚ F : ℝ)⁻¹ * (logDeriv L_eta 1).re ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |idealRoff F η y| ≤ 1 / Real.log y ^ B) := by
  let g : ℝ := Module.finrank ℚ F
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hψ_div : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, Λ n) - t| ≤ t / Real.log t ^ B := by
    intro B
    obtain ⟨c₀, hc₀, C₀, hC₀⟩ := Chebyshev.exists_abs_psi_sub_le_mul_exp_neg_mul_sqrt_log
    refine eventually_abs_le_div_log_pow_of_exp_neg_sqrt_log (C := C₀) hc₀ ?_ B
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have hψ : ∑ n ∈ Icc 1 ⌊t⌋₊, Λ n = Chebyshev.psi t := by
      rw [Chebyshev.psi_eq_sum_Icc t, Finset.sum_Icc_zero_eq_sum_Icc_one (by simp)]
    simpa [hψ] using hC₀ t ht
  have hE : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, idealCrossCoeff F η n) - 1 * t| ≤ t / Real.log t ^ B := by
    intro B
    have hlog_ge : ∀ᶠ t : ℝ in atTop, (1 : ℝ) + g⁻¹ ≤ Real.log t :=
      Real.tendsto_log_atTop.eventually_ge_atTop (1 + g⁻¹)
    filter_upwards [hψ_div (B + 1), hE_tw (B + 1), hlog_ge, eventually_ge_atTop (Real.exp 1)]
      with t htψ htη ht_log ht_exp
    have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht_exp
    have hlog1 : 1 ≤ Real.log t := by
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 1) ht_exp
    have hlog_pos : 0 < Real.log t := zero_lt_one.trans_le hlog1
    have hsplit : (∑ n ∈ Icc 1 ⌊t⌋₊, idealCrossCoeff F η n) - 1 * t =
        ((∑ n ∈ Icc 1 ⌊t⌋₊, Λ n) - t) -
          g⁻¹ * ∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
            (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re := by
      simp [idealCrossCoeff, Finset.sum_sub_distrib, ← Finset.mul_sum, g]
      ring
    rw [hsplit]
    calc
      |((∑ n ∈ Icc 1 ⌊t⌋₊, Λ n) - t) - g⁻¹ * ∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
            (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re|
          ≤ |(∑ n ∈ Icc 1 ⌊t⌋₊, Λ n) - t| +
              |g⁻¹ * ∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
                (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re| :=
            abs_sub _ _
      _ = |(∑ n ∈ Icc 1 ⌊t⌋₊, Λ n) - t| +
              g⁻¹ * |∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
                (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦ (η (A : Ideal (𝓞 F)) : ℂ)) n).re| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hg_pos)]
      _ ≤ t / Real.log t ^ (B + 1) + g⁻¹ * (t / Real.log t ^ (B + 1)) := by gcongr
      _ = (1 + g⁻¹) * t / (Real.log t * Real.log t ^ B) := by rw [_root_.pow_succ']; ring
      _ ≤ (Real.log t) * t / (Real.log t * Real.log t ^ B) := by gcongr
      _ = t / Real.log t ^ B := by field_simp [hlog_pos.ne']
  let c : ℝ := -1 - Real.eulerMascheroniConstant + g⁻¹ * (logDeriv L_eta 1).re
  have hc_eq : (c : ℂ) = -(Real.eulerMascheroniConstant : ℂ) + (g : ℂ)⁻¹ * logDeriv L_eta 1 - 1 := by
    rw [← Complex.ofReal_inv]
    apply Complex.ext
    · simp [c]
      ring
    · simp [hL_im]
  have ha_sum : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      LSeriesSummable (fun n ↦ (idealCrossCoeff F η n : ℂ)) (σ : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact LSeriesSummable_of_abs_le_mul_vonMangoldt (C₀ := 2) (by norm_num)
      (abs_idealCrossCoeff_le F hη) (by simpa using hσ)
  have hζ1 : logDeriv riemannZeta₁ 1 = (Real.eulerMascheroniConstant : ℂ) := by
    simp [logDeriv_apply, riemannZeta₁_one, deriv_riemannZeta₁_one]
  have hζ_tend : Tendsto (fun σ : ℝ ↦ -logDeriv riemannZeta₁ (σ : ℂ))
      (𝓝[>] 1) (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have han : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta₁ z) ((1 : ℝ) : ℂ) := by
      simpa using ((differentiable_riemannZeta₁.analyticAt (1 : ℂ)).logDeriv (by simp)).continuousAt.neg
    have hcont_re : ContinuousAt (fun σ : ℝ ↦ -logDeriv riemannZeta₁ (σ : ℂ)) 1 :=
      han.comp Complex.continuous_ofReal.continuousAt
    simpa [hζ1] using hcont_re.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hc_tend : Tendsto (fun σ : ℝ ↦ LSeries (fun n ↦ (idealCrossCoeff F η n : ℂ)) (σ : ℂ) -
      (1 : ℂ) * σ / ((σ : ℂ) - 1)) (𝓝[>] 1) (𝓝 (c : ℂ)) := by
    have hsum_tend := (hζ_tend.add (hL_tend.const_mul (g : ℂ)⁻¹)).sub
      (tendsto_const_nhds (x := (1 : ℂ)))
    rw [← hc_eq] at hsum_tend
    refine hsum_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
    have hσ_sub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ.ne')
    rw [LSeries_idealCrossCoeff F hη hσ_re, neg_logDeriv_riemannZeta_eq_inv_sub_riemannZeta₁ hσ_re,
      hL _ hσ_re]
    dsimp [g]
    field_simp [hσ_sub]
    ring
  have hres := eventually_abs_rieszRemainder_le_of_summatory_error ha_sum hE hc_tend
  have hconst_eq : idealCrossConst F η = c := by
    have heq : (fun z : ℝ ↦ idealCrossSum F η z - Real.log z) =
        rieszRemainder₀ (idealCrossCoeff F η) 1 := by
      ext z
      simp only [idealCrossSum, rieszRemainder₀, one_mul]
    rw [idealCrossConst, heq, ← rieszRemainderConst]
    exact hres.2.2.1
  refine ⟨hconst_eq, fun B ↦ ?_⟩
  filter_upwards [hres.1 B] with y hy
  have hR_eq : idealRoff F η y = rieszRemainder (idealCrossCoeff F η) 1 c y := by
    simp [idealRoff, idealCrossSum, rieszRemainder, hconst_eq]
  rwa [hR_eq]

/-! ### Wiring to `New.Analytic.Defs` -/

/-- Regrouping any `finsum` over nonzero ideals of fixed absolute norm `n` to a finite sum over
`TauCeti.normFiber K n`. -/
private lemma finsum_absNorm_eq_sum_normFiber {K α : Type} [Field K] [NumberField K]
    [AddCommMonoid α] (f : Ideal (𝓞 K) → α) (n : ℕ) :
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), f I) =
      ∑ A ∈ TauCeti.normFiber K n, f (A : Ideal (𝓞 K)) := by
  classical
  let S : Set (Ideal (𝓞 K)) := {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}
  have hS_eq : S = Subtype.val '' (TauCeti.normFiber K n : Set ((Ideal (𝓞 K))⁰)) := by
    ext I
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, TauCeti.mem_normFiber,
      Subtype.exists, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨hI, hN⟩; exact ⟨I, hI, hN, rfl⟩
    · rintro ⟨J, hJ, hN, rfl⟩; exact ⟨hJ, hN⟩
  have hS_fin : S.Finite := by
    rw [hS_eq]
    exact (TauCeti.normFiber K n).finite_toSet.image Subtype.val
  have hto : hS_fin.toFinset = (TauCeti.normFiber K n).image Subtype.val := by
    ext I
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, hS_eq, Set.mem_image, Finset.mem_coe]
  rw [show (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), f I) = ∑ᶠ I ∈ S, f I from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hS_fin, hto,
    Finset.sum_image (fun x _ y _ h ↦ Subtype.val_injective h)]

lemma idealVonMangoldt_eq_idealLambda (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    idealVonMangoldt K I = idealLambda K I := rfl

lemma quadCharPrime_eq_quadTwistPrime {K : Type} [Field K] [NumberField K]
    (δ : 𝓞 K) (P : Ideal (𝓞 K)) : quadCharPrime δ P = quadTwistPrime δ P := rfl

lemma quadChar_eq_quadTwistChar {K : Type} [Field K] [NumberField K]
    (δ : 𝓞 K) (I : Ideal (𝓞 K)) : quadChar δ I = quadTwistChar δ I := rfl

lemma hitSum_eq_idealHitSum (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) (z : ℝ) :
    hitSum F M δ z = idealHitSum M (fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) z := rfl

lemma hitConst_eq_idealHitConst (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) :
    hitConst F M δ = idealHitConst M (fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) := rfl

lemma Rhit_eq_idealRhit (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) (z : ℝ) :
    Rhit F M δ z = idealRhit M (fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) z := rfl

lemma hitTwistCoeff_eq_normCoeff (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) (n : ℕ) :
    hitTwistCoeff F M δ n =
      TauCeti.normCoeff M
        (fun A : (Ideal (𝓞 M))⁰ ↦ (quadChar δ (Ideal.relNorm (𝓞 F) (A : Ideal (𝓞 M))) : ℂ))
        n := by
  rw [hitTwistCoeff, finsum_absNorm_eq_sum_normFiber, TauCeti.normCoeff_eq_sum_normFiber]

lemma crossWeight_eq_idealCrossCoeff (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) (n : ℕ) :
    crossWeight F δ n = idealCrossCoeff F (fun I ↦ (quadChar δ I : ℝ)) n := by
  rw [crossWeight, idealCrossCoeff, finsum_absNorm_eq_sum_normFiber,
    TauCeti.normCoeff_eq_sum_normFiber, Complex.re_sum]
  congr 2
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [idealVonMangoldt_eq_idealLambda, TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
    ← idealLambda_eq_vonMangoldt]
  simp [mul_comm]

lemma crossSum_eq_idealCrossSum (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) (z : ℝ) :
    crossSum F δ z = idealCrossSum F (fun I ↦ (quadChar δ I : ℝ)) z := by
  rw [crossSum, idealCrossSum, rieszWeightedSum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [crossWeight_eq_idealCrossCoeff]

lemma crossConst_eq_idealCrossConst (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) :
    crossConst F δ = idealCrossConst F (fun I ↦ (quadChar δ I : ℝ)) := by
  simp only [crossConst, idealCrossConst, crossSum_eq_idealCrossSum]

lemma Roff_eq_idealRoff (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) (z : ℝ) :
    Roff F δ z = idealRoff F (fun I ↦ (quadChar δ I : ℝ)) z := by
  rw [Roff, idealRoff, crossSum_eq_idealCrossSum, crossConst_eq_idealCrossConst]

lemma quadChar_mul {K : Type} [Field K] [NumberField K] (δ : 𝓞 K) (I J : Ideal (𝓞 K)) :
    quadChar δ (I * J) = quadChar δ I * quadChar δ J := by
  classical
  by_cases hI : I = ⊥
  · simp [hI, quadChar_bot]
  by_cases hJ : J = ⊥
  · simp [hJ, quadChar_bot]
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  unfold quadChar
  rw [ite_eq_right (fun h ↦ hIJ h), ite_eq_right (fun h ↦ hI h), ite_eq_right (fun h ↦ hJ h),
    UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

/-- Any nonzero ideal where `quadChar δ` vanishes has a maximal prime factor containing `δ`. -/
private lemma exists_prime_mem_of_quadChar_eq_zero {K : Type} [Field K] [NumberField K]
    {δ : 𝓞 K} {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (h0 : quadChar δ I = 0) :
    ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.IsMaximal ∧ Q ∣ I ∧ δ ∈ Q := by
  classical
  have hprod : ((UniqueFactorizationMonoid.normalizedFactors I).map (quadCharPrime δ)).prod = 0 := by
    simpa [quadChar, hI] using h0
  obtain ⟨Q, hQ_mem, hQz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
  have hQ_prime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ_mem
  have hQ_isPrime : Q.IsPrime := Ideal.isPrime_of_prime hQ_prime
  have hQ_max : Q.IsMaximal := hQ_isPrime.isMaximal hQ_prime.ne_zero
  have hδ : δ ∈ Q := by
    by_contra hδ_not
    unfold quadCharPrime at hQz
    rw [dite_eq_left hQ_max, ite_eq_right (fun h ↦ hδ_not h)] at hQz
    have : Q.IsMaximal := hQ_max
    let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
    let : Fintype (𝓞 K ⧸ Q) := Fintype.ofFinite _
    split_ifs at hQz with h2
    · exact one_ne_zero hQz
    · have : Ideal.Quotient.mk Q (-δ) = 0 := (quadraticChar_eq_zero_iff).mp hQz
      rw [Ideal.Quotient.eq_zero_iff_mem, Q.neg_mem_iff] at this
      exact hδ_not this
  exact ⟨Q, hQ_isPrime, hQ_max, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ_mem, hδ⟩

/-- Finiteness of `{I | span {a} ≤ I}` for nonzero `a : 𝓞 K`. -/
private lemma finite_ideal_span_le {K : Type} [Field K] [NumberField K] {a : 𝓞 K} (ha : a ≠ 0) :
    {I : Ideal (𝓞 K) | Ideal.span {a} ≤ I}.Finite := by
  have hspan_ne : Ideal.span {a} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using ha
  refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K)
    (Ideal.absNorm (Ideal.span {a}))).subset fun I hI ↦ ?_
  have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {a}) :=
    map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hI)
  have hpos : 0 < Ideal.absNorm (Ideal.span {a}) :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hspan_ne)
  exact Nat.le_of_dvd hpos hdvd

/-- For `δ ≠ 0`, `fun I ↦ (quadChar δ I : ℂ)` is a `TauCeti.MultiplicativeIdealWeight F`. -/
noncomputable def quadCharWeight (F : Type) [Field F] [NumberField F] {δ : 𝓞 F} (hδ : δ ≠ 0) :
    TauCeti.MultiplicativeIdealWeight F where
  toMonoidWithZeroHom :=
    { toFun := fun I ↦ (quadChar δ I : ℂ)
      map_zero' := by simp [quadChar_bot]
      map_one' := by simp [quadChar_top]
      map_mul' := fun I J ↦ by simp [quadChar_mul] }
  finite_setOf_apply_eq_zero := by
    refine ((finite_ideal_span_le hδ).preimage
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
    rintro P hP
    have hP0 : quadChar δ P.asIdeal = 0 := by simpa using hP
    obtain ⟨Q, hQ_prime, _, hQdvd, hδQ⟩ := exists_prime_mem_of_quadChar_eq_zero P.ne_bot hP0
    have hPQ : P.asIdeal = Q := (P.isPrime.isMaximal P.ne_bot).eq_of_le hQ_prime.ne_top
      (Ideal.dvd_iff_le.mp hQdvd)
    exact (Ideal.span_singleton_le_iff_mem P.asIdeal).mpr (hPQ ▸ hδQ)

/-- For `δ ≠ 0`, `fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℂ)` is a
`TauCeti.MultiplicativeIdealWeight M`. -/
noncomputable def quadCharRelNormWeight (F M : Type) [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) :
    TauCeti.MultiplicativeIdealWeight M where
  toMonoidWithZeroHom :=
    { toFun := fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℂ)
      map_zero' := by simp [quadChar_bot]
      map_one' := by simp [quadChar_top]
      map_mul' := fun I J ↦ by simp [map_mul, quadChar_mul] }
  finite_setOf_apply_eq_zero := by
    let δM : 𝓞 M := algebraMap (𝓞 F) (𝓞 M) δ
    have hδM : δM ≠ 0 := by
      intro h0
      have h1 := congrArg (algebraMap (𝓞 M) M) h0
      have h2 : (algebraMap (𝓞 M) M) δM = algebraMap F M (δ : F) := by
        dsimp [δM]
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 M) M δ,
          IsScalarTower.algebraMap_apply (𝓞 F) F M δ]
      rw [h2, map_zero, map_eq_zero] at h1
      exact hδ (Subtype.ext h1)
    refine ((finite_ideal_span_le hδM).preimage
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn).subset ?_
    rintro P hP
    have hP0 : quadChar δ (Ideal.relNorm (𝓞 F) P.asIdeal) = 0 := by simpa using hP
    have hrel_ne : Ideal.relNorm (𝓞 F) P.asIdeal ≠ ⊥ :=
      Ideal.relNorm_eq_bot_iff.not.mpr P.ne_bot
    obtain ⟨Q, hQ_prime, _, hQdvd, hδQ⟩ := exists_prime_mem_of_quadChar_eq_zero hrel_ne hP0
    have : P.asIdeal.LiesOver (P.asIdeal.under (𝓞 F)) := ⟨rfl⟩
    have : (P.asIdeal.under (𝓞 F)).IsPrime := Ideal.IsPrime.under (𝓞 F) P.asIdeal
    obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P.asIdeal (P.asIdeal.under (𝓞 F))
    have hs_ne : s ≠ 0 := by
      rintro rfl
      rw [pow_zero, Ideal.one_eq_top] at hs
      have hle : (⊤ : Ideal (𝓞 F)) ≤ Q := hs ▸ Ideal.dvd_iff_le.mp hQdvd
      exact hQ_prime.ne_top (top_le_iff.mp hle)
    have hunder_le : P.asIdeal.under (𝓞 F) ≤ Q := by
      have hpow_le : (P.asIdeal.under (𝓞 F)) ^ s ≤ Q := hs ▸ Ideal.dvd_iff_le.mp hQdvd
      exact hQ_prime.le_of_pow_le hpow_le
    have hunder_ne : P.asIdeal.under (𝓞 F) ≠ ⊥ := by
      intro hbot
      rw [hbot, ← Ideal.zero_eq_bot, zero_pow hs_ne, Ideal.zero_eq_bot] at hs
      exact hrel_ne hs
    have hunder_eq : P.asIdeal.under (𝓞 F) = Q :=
      (this.isMaximal hunder_ne).eq_of_le hQ_prime.ne_top hunder_le
    have hδ_under : δ ∈ P.asIdeal.under (𝓞 F) := hunder_eq ▸ hδQ
    exact (Ideal.span_singleton_le_iff_mem P.asIdeal).mpr hδ_under

/-- From `δ ≠ 0` and `LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s)` for `Re s > 1`,
`TauCeti.MultiplicativeIdealWeight` automatically gives the logarithmic-derivative identity for the
von Mangoldt transform on `Re s > 1`. -/
theorem LSeries_normCoeff_vonMangoldtTransform_relNorm_eq_neg_logDeriv
    (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    {δ : 𝓞 F} (hδ : δ ≠ 0) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (TauCeti.normCoeff M (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
      fun A : (Ideal (𝓞 M))⁰ ↦ (quadChar δ (Ideal.relNorm (𝓞 F) (A : Ideal (𝓞 M))) : ℂ))) s =
      -logDeriv L_eta s := by
  let χ := quadCharRelNormWeight F M hδ
  have hto : χ.toIdealArithmeticFunction =
      fun A : (Ideal (𝓞 M))⁰ ↦ (quadChar δ (Ideal.relNorm (𝓞 F) (A : Ideal (𝓞 M))) : ℂ) := by
    ext A
    rw [TauCeti.MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
    rfl
  have habs : TauCeti.idealAbscissaOfAbsConv M χ.toIdealArithmeticFunction < s.re := by
    refine TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun A ↦ ?_) hs
    rw [hto]
    have hle : |(quadChar δ (Ideal.relNorm (𝓞 F) (A : Ideal (𝓞 M))) : ℝ)| ≤ 1 := by
      exact_mod_cast abs_quadTwistChar_le_one δ (Ideal.relNorm (𝓞 F) (A : Ideal (𝓞 M)))
    simpa [Complex.norm_real, Real.norm_eq_abs] using hle
  have hhas := χ.LSeriesHasSum_normCoeff_vonMangoldtTransform habs
  have heq : L_eta =ᶠ[𝓝 s] LSeries (TauCeti.normCoeff M χ.toIdealArithmeticFunction) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    have hcoeff : hitTwistCoeff F M δ = TauCeti.normCoeff M χ.toIdealArithmeticFunction := by
      ext n
      rw [hitTwistCoeff_eq_normCoeff, hto]
    exact (hL z hz).LSeries_eq.symm.trans (by rw [hcoeff])
  rw [← hto, hhas.LSeries_eq, logDeriv_eq_of_eventuallyEq heq]

/-- Primary Tauberian far cut-off and constant theorem on `Defs.lean` (`hitConst`, `Rhit`,
`hitTwistCoeff`): assuming `δ ≠ 0`, `LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s)` for
`Re s > 1`, and a polynomial zero-free-region bound for
`-logDeriv (dedekindZetaPoleRemoved M) + logDeriv L_eta`, proves `(logDeriv L_eta 1).im = 0`,
`hitConst F M δ = (logDeriv L_eta 1).re - γ_M - 1`, and
`∀ B, ∀ᶠ y in atTop, |Rhit F M δ y| ≤ (Real.log y ^ B)⁻¹`. -/
theorem hit_far_cutoff_and_const (F M : Type) [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    {A : ℕ}
    (hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z : ℂ ↦
        -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) z + logDeriv L_eta z) s ∧
      ‖-logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) s + logDeriv L_eta s‖ ≤ l ^ A) :
    (logDeriv L_eta 1).im = 0 ∧
      hitConst F M δ = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |Rhit F M δ y| ≤ (Real.log y ^ B)⁻¹) := by
  have hres := hit_far_cutoff_and_const_of_transform M
    (η := fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ))
    (fun A ↦ by exact_mod_cast abs_quadTwistChar_le_one δ (Ideal.relNorm (𝓞 F) (A : Ideal (𝓞 M))))
    (fun s hs ↦ LSeries_normCoeff_vonMangoldtTransform_relNorm_eq_neg_logDeriv F M hδ hL hs)
    hH_bound
  refine ⟨hres.1, hres.2.1, fun B ↦ ?_⟩
  simpa [Rhit_eq_idealRhit, one_div] using hres.2.2 B

/-- Far cut-off decay for `Rhit F M δ`. -/
theorem far_cutoff_Rhit (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    {A : ℕ}
    (hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z : ℂ ↦
        -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) z + logDeriv L_eta z) s ∧
      ‖-logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) s + logDeriv L_eta s‖ ≤ l ^ A)
    (B : ℕ) : ∀ᶠ y : ℝ in atTop, |Rhit F M δ y| ≤ (Real.log y ^ B)⁻¹ :=
  (hit_far_cutoff_and_const F M hδ hL hH_bound).2.2 B

/-- Evaluation of the hit constant `hitConst F M δ`. -/
theorem hitConst_eq (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    {A : ℕ}
    (hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z : ℂ ↦
        -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) z + logDeriv L_eta z) s ∧
      ‖-logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) s + logDeriv L_eta s‖ ≤ l ^ A) :
    hitConst F M δ = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 :=
  (hit_far_cutoff_and_const F M hδ hL hH_bound).2.1

/-- `ContinuationPackage`-aligned form of `hitConst_eq`: for any entire `Z` extending
`(s - 1) * dedekindZeta M s`, `hitConst F M δ = (logDeriv L_eta 1 - logDeriv Z 1 - 1).re`. -/
theorem hitConst_eq_poleRemoved (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) {Z L_eta : ℂ → ℂ}
    (hZ_entire : Differentiable ℂ Z)
    (hZ_eq : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta M s)
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    {A : ℕ}
    (hH_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (fun z : ℂ ↦
        -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) z + logDeriv L_eta z) s ∧
      ‖-logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved M) s + logDeriv L_eta s‖ ≤ l ^ A) :
    hitConst F M δ = (logDeriv L_eta 1 - logDeriv Z 1 - 1).re := by
  have hP_entire : Differentiable ℂ (TauCeti.LFunctions.dedekindZetaPoleRemoved M) := fun z ↦
    (TauCeti.LFunctions.analyticAt_dedekindZetaPoleRemoved M z).differentiableAt
  have heq_nhds : Z =ᶠ[𝓝 (2 : ℂ)] TauCeti.LFunctions.dedekindZetaPoleRemoved M := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    rw [hZ_eq z hz, TauCeti.LFunctions.dedekindZetaPoleRemoved_apply_of_ne_one M hz1,
      TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta M hz]
  have hon : Set.EqOn Z (TauCeti.LFunctions.dedekindZetaPoleRemoved M) Set.univ :=
    (hZ_entire.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hP_entire.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 2)
      heq_nhds
  have hZ_fun : Z = TauCeti.LFunctions.dedekindZetaPoleRemoved M := funext fun z ↦ hon (Set.mem_univ z)
  rw [hitConst_eq F M hδ hL hH_bound, hZ_fun, NumberField.logDeriv_dedekindZetaPoleRemoved_one M]
  simp

/-- Euler–Kronecker quotient formula for `hitConst F M δ` when `L_eta` matches
`dedekindZetaPoleRemoved ML / dedekindZetaPoleRemoved M` near `s = 1`. -/
theorem hitConst_eq_eulerKronecker (F M ML : Type) [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Field ML] [NumberField ML] {δ : 𝓞 F} {L_eta : ℂ → ℂ}
    (hQ : L_eta =ᶠ[𝓝 1] fun s ↦
      TauCeti.LFunctions.dedekindZetaPoleRemoved ML s /
        TauCeti.LFunctions.dedekindZetaPoleRemoved M s)
    (hconst : hitConst F M δ = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1) :
    hitConst F M δ =
      NumberField.eulerKroneckerConstant ML - 2 * NumberField.eulerKroneckerConstant M - 1 :=
  hit_const_eq_eulerKronecker_of_quotient M ML hQ hconst

/-- Classical summatory-error form of far cut-off and constant evaluation for `hitSum` / `Rhit` /
`hitConst`. -/
theorem hitConst_eq_and_far_cutoff_of_summatory_error (F M : Type) [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    (hE : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, idealHitCoeff M (fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) n) - t| ≤
        t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) :
    hitConst F M δ = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |Rhit F M δ y| ≤ (Real.log y ^ B)⁻¹) := by
  have hres := hit_far_cutoff_and_const_of_summatory_error M
    (η := fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ))
    (fun A ↦ by exact_mod_cast abs_quadTwistChar_le_one δ (Ideal.relNorm (𝓞 F) (A : Ideal (𝓞 M))))
    (fun s hs ↦ LSeries_normCoeff_vonMangoldtTransform_relNorm_eq_neg_logDeriv F M hδ hL hs)
    hE hL_tend hL_im
  refine ⟨hres.1, fun B ↦ ?_⟩
  simpa [Rhit_eq_idealRhit, one_div] using hres.2 B

theorem far_cutoff_Rhit_of_summatory_error (F M : Type) [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    (hE : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, idealHitCoeff M (fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) n) - t| ≤
        t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, |Rhit F M δ y| ≤ (Real.log y ^ B)⁻¹ :=
  (hitConst_eq_and_far_cutoff_of_summatory_error F M hδ hL hE hL_tend hL_im).2 B

theorem hitConst_eq_of_summatory_error (F M : Type) [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M] {δ : 𝓞 F} (hδ : δ ≠ 0) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M δ) s (L_eta s))
    (hE : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |(∑ n ∈ Icc 1 ⌊t⌋₊, idealHitCoeff M (fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) n) - t| ≤
        t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) :
    hitConst F M δ = (logDeriv L_eta 1).re - NumberField.eulerKroneckerConstant M - 1 :=
  (hitConst_eq_and_far_cutoff_of_summatory_error F M hδ hL hE hL_tend hL_im).1

/-- Primary Tauberian far cut-off and constant theorem for `crossSum` / `crossConst` / `Roff`
(the `ℚ` term is unconditional from the rational prime number theorem). -/
theorem cross_far_cutoff_and_const (F : Type) [Field F] [NumberField F] (δ : 𝓞 F)
    {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    {A : ℕ}
    (hL_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (logDeriv L_eta) s ∧ ‖logDeriv L_eta s‖ ≤ l ^ A) :
    (logDeriv L_eta 1).im = 0 ∧
      crossConst F δ = -1 - Real.eulerMascheroniConstant +
        (Module.finrank ℚ F : ℝ)⁻¹ * (logDeriv L_eta 1).re ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |Roff F δ y| ≤ (Real.log y ^ B)⁻¹) := by
  have hres := cross_far_cutoff_and_const_of_transform F
    (η := fun I ↦ (quadChar δ I : ℝ))
    (fun A ↦ by exact_mod_cast abs_quadTwistChar_le_one δ (A : Ideal (𝓞 F)))
    hL hL_bound
  refine ⟨hres.1, ?_, fun B ↦ ?_⟩
  · simpa [crossConst_eq_idealCrossConst] using hres.2.1
  · simpa [Roff_eq_idealRoff, one_div] using hres.2.2 B

/-- Far cut-off decay for `Roff F δ`. -/
theorem far_cutoff_Roff (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    {A : ℕ}
    (hL_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (logDeriv L_eta) s ∧ ‖logDeriv L_eta s‖ ≤ l ^ A)
    (B : ℕ) : ∀ᶠ y : ℝ in atTop, |Roff F δ y| ≤ (Real.log y ^ B)⁻¹ :=
  (cross_far_cutoff_and_const F δ hL hL_bound).2.2 B

/-- Evaluation of the off-`a`-place constant `crossConst F δ`. -/
theorem crossConst_eq (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    {A : ℕ}
    (hL_bound : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ Real.exp l →
      DifferentiableAt ℂ (logDeriv L_eta) s ∧ ‖logDeriv L_eta s‖ ≤ l ^ A) :
    crossConst F δ = -1 - Real.eulerMascheroniConstant +
      (Module.finrank ℚ F : ℝ)⁻¹ * (logDeriv L_eta 1).re :=
  (cross_far_cutoff_and_const F δ hL hL_bound).2.1

/-- Classical summatory-error form of far cut-off and constant evaluation for `crossSum` / `Roff` /
`crossConst` (only the twisted prime ideal error over `F` is assumed; the `ℚ` term uses TauCeti's
unconditional PNT error). -/
theorem crossConst_eq_and_far_cutoff_of_summatory_error (F : Type) [Field F] [NumberField F]
    (δ : 𝓞 F) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    (hE_tw : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ)) n).re| ≤
        t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) :
    crossConst F δ = -1 - Real.eulerMascheroniConstant +
        (Module.finrank ℚ F : ℝ)⁻¹ * (logDeriv L_eta 1).re ∧
      (∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |Roff F δ y| ≤ (Real.log y ^ B)⁻¹) := by
  have hres := cross_far_cutoff_and_const_of_summatory_error F
    (η := fun I ↦ (quadChar δ I : ℝ))
    (fun A ↦ by exact_mod_cast abs_quadTwistChar_le_one δ (A : Ideal (𝓞 F)))
    hL hE_tw hL_tend hL_im
  refine ⟨?_, fun B ↦ ?_⟩
  · simpa [crossConst_eq_idealCrossConst] using hres.1
  · simpa [Roff_eq_idealRoff, one_div] using hres.2 B

theorem far_cutoff_Roff_of_summatory_error (F : Type) [Field F] [NumberField F]
    (δ : 𝓞 F) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    (hE_tw : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ)) n).re| ≤
        t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, |Roff F δ y| ≤ (Real.log y ^ B)⁻¹ :=
  (crossConst_eq_and_far_cutoff_of_summatory_error F δ hL hE_tw hL_tend hL_im).2 B

theorem crossConst_eq_of_summatory_error (F : Type) [Field F] [NumberField F]
    (δ : 𝓞 F) {L_eta : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ))) s =
        -logDeriv L_eta s)
    (hE_tw : ∀ B : ℕ, ∀ᶠ t : ℝ in atTop,
      |∑ n ∈ Icc 1 ⌊t⌋₊, (TauCeti.normCoeff F
        (TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          fun A : (Ideal (𝓞 F))⁰ ↦ (quadChar δ (A : Ideal (𝓞 F)) : ℂ)) n).re| ≤
        t / Real.log t ^ B)
    (hL_tend : Tendsto (fun σ : ℝ ↦ logDeriv L_eta (σ : ℂ)) (𝓝[>] 1) (𝓝 (logDeriv L_eta 1)))
    (hL_im : (logDeriv L_eta 1).im = 0) :
    crossConst F δ = -1 - Real.eulerMascheroniConstant +
      (Module.finrank ℚ F : ℝ)⁻¹ * (logDeriv L_eta 1).re :=
  (crossConst_eq_and_far_cutoff_of_summatory_error F δ hL hE_tw hL_tend hL_im).1

end New.Tower
