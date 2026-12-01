module

public import New.Analytic.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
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
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.EulerKronecker
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-!
# Riesz remainders and ideal prime sums for the analytic endgame

Generic first Riesz sums `rieszWeightedSum a z = ∑_{n ≤ z} a n (1 - n / z)` and their remainders
`rieszRemainder a κ c z`, with a Lipschitz-type bound on the remainder when the summatory function
of `a` is close to `κ z` (`abs_rieszRemainder_sub_le`). Ideal sums over a number field are regrouped
by norm (`rieszIdealSum_eq_rieszWeightedSum`), the ideal von Mangoldt function is identified with
the coefficients of `-ζ_K' / ζ_K` (`idealLambda_eq_vonMangoldt`), and the hit sums of
`New.Analytic.Defs` are written as such ideal sums (`hitSum_eq_idealHitSum`,
`idealHitSum_eq_rieszWeightedSum`). Finally
`-ζ_K' / ζ_K = 1 / (s - 1) - ((s - 1) ζ_K)' / ((s - 1) ζ_K)` on `1 < Re s`
(`neg_logDeriv_dedekindZeta_eq_inv_sub_poleRemoved`).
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
        rw [TauCeti.normCoeff_eq_sum_absNormFiber]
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

/-! ### The logarithmic derivative of the Dedekind zeta function -/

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

/-! ### Wiring to `New.Analytic.Defs` -/

lemma hitSum_eq_idealHitSum (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) (z : ℝ) :
    hitSum F M δ z = idealHitSum M (fun I ↦ (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) z := rfl

end New.Tower
