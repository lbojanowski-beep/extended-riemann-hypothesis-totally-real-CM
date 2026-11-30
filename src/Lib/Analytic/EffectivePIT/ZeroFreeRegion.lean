module

public import Lib.Analytic.EffectivePIT.Convexity
public import Mathlib.Analysis.Meromorphic.Divisor

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.LocalLogDeriv
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.LSeries.ThreeFourOne

/-!
# Explicit Landau–Page zero-free region for Dedekind zeta functions

For every degree bound `n : ℕ`, we construct an explicit constant `zfrConstant n > 0`
(depending only on `n`, independent of the discriminant `|discr K|`) such that for every
number field `K` with `[K : ℚ] ≤ n`:

1. `dedekindZetaC K` has no non-real zeros in the region
   `1 - zfrConstant n / log (|discr K| * (|Im s| + 3)) ≤ Re s`.
2. In the real interval `[1 - zfrConstant n / log (3 * |discr K|), 1)`, the total zero
   multiplicity `∑ β ∈ S, analyticOrderNatAt (dedekindZetaC K) β` is at most `1`
   (i.e. at most one real zero, which must be simple).

This covers Lagarias–Odlyzko (1977) Theorem 1.3 and Lemma 8.1 for bounded-degree number
fields without Hadamard products or zero-density estimates, using only Landau's local
logarithmic-derivative lemma (`TauCeti.Analysis.Complex.LocalLogDeriv`) and the
`3-4-1` positivity inequality (`TauCeti.NumberTheory.LSeries.ThreeFourOne`).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric MeromorphicOn NumberField IsDedekindDomain Set
  TauCeti TauCeti.LFunctions TauCeti.LSeries
open scoped NumberField Topology ComplexConjugate Real nonZeroDivisors

namespace Lib.EffectivePIT

/-! ### Explicit degree-only constants and growth scale -/

/-- Explicit Landau constant depending only on the degree bound `n`. -/
def landauConstant (n : ℕ) : ℝ :=
  48 * (31 * (n : ℝ) + 9)

/-- Explicit Landau–Page zero-free region constant depending only on the degree bound `n`. -/
def zfrConstant (n : ℕ) : ℝ :=
  1 / (2000 * landauConstant n)

theorem landauConstant_pos (n : ℕ) : 0 < landauConstant n := by
  unfold landauConstant
  positivity

theorem one_le_landauConstant (n : ℕ) : 1 ≤ landauConstant n := by
  unfold landauConstant
  linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]

theorem landauConstant_mono {m n : ℕ} (h : m ≤ n) : landauConstant m ≤ landauConstant n := by
  unfold landauConstant
  have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h
  linarith

theorem zfrConstant_pos (n : ℕ) : 0 < zfrConstant n := by
  unfold zfrConstant
  have := landauConstant_pos n
  positivity

theorem zfrConstant_le (n : ℕ) : zfrConstant n ≤ 1 / 2000 := by
  unfold zfrConstant
  have h1 := one_le_landauConstant n
  rw [one_div, one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

theorem zfrConstant_anti {m n : ℕ} (h : m ≤ n) : zfrConstant n ≤ zfrConstant m := by
  unfold zfrConstant
  have hm := landauConstant_pos m
  have hmn := landauConstant_mono h
  rw [one_div, one_div]
  exact inv_anti₀ (by positivity) (by linarith)

/-- Standard logarithmic growth scale `log (|discr K| * (|t| + 3))`. -/
def logScale (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  Real.log (|(discr K : ℝ)| * (|t| + 3))

theorem one_le_abs_discr (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ |(discr K : ℝ)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

theorem three_le_discr_mul_add_three (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    (3 : ℝ) ≤ |(discr K : ℝ)| * (|t| + 3) := by
  have hD := one_le_abs_discr K
  have ht : (3 : ℝ) ≤ |t| + 3 := by linarith [abs_nonneg t]
  nlinarith

theorem one_le_logScale (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    1 ≤ logScale K t := by
  unfold logScale
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 := three_le_discr_mul_add_three K t
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (|(discr K : ℝ)| * (|t| + 3)) :=
        Real.log_le_log (Real.exp_pos 1) (he.le.trans h3)

theorem logScale_pos (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    0 < logScale K t :=
  lt_of_lt_of_le zero_lt_one (one_le_logScale K t)

theorem logScale_zero (K : Type*) [Field K] [NumberField K] :
    logScale K 0 = Real.log (3 * |(discr K : ℝ)|) := by
  unfold logScale
  rw [abs_zero, zero_add, mul_comm]

theorem logScale_zero_le (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    logScale K 0 ≤ logScale K t := by
  unfold logScale
  have hD : (0 : ℝ) < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_abs_discr K)
  refine Real.log_le_log (by positivity) ?_
  rw [abs_zero]
  have : (0 : ℝ) ≤ |t| := abs_nonneg t
  nlinarith

theorem logScale_two_mul_le (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    logScale K (2 * t) ≤ 2 * logScale K t := by
  unfold logScale
  have hD : (0 : ℝ) < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_abs_discr K)
  have hpos : (0 : ℝ) < |(discr K : ℝ)| * (|t| + 3) := by positivity
  have hle : |(discr K : ℝ)| * (|2 * t| + 3) ≤ 2 * (|(discr K : ℝ)| * (|t| + 3)) := by
    rw [abs_mul (2 : ℝ) t, show |(2 : ℝ)| = 2 by norm_num]
    nlinarith
  have hlog2 : Real.log 2 ≤ logScale K t := by
    have h2 : (2 : ℝ) ≤ |(discr K : ℝ)| * (|t| + 3) :=
      le_trans (by norm_num) (three_le_discr_mul_add_three K t)
    exact Real.log_le_log two_pos h2
  calc Real.log (|(discr K : ℝ)| * (|2 * t| + 3))
      ≤ Real.log (2 * (|(discr K : ℝ)| * (|t| + 3))) := Real.log_le_log (by positivity) hle
    _ = Real.log 2 + Real.log (|(discr K : ℝ)| * (|t| + 3)) :=
        Real.log_mul two_ne_zero hpos.ne'
    _ ≤ 2 * Real.log (|(discr K : ℝ)| * (|t| + 3)) := by
        unfold logScale at hlog2
        linarith

/-! ### The `3-4-1` inequality and positivity of `-ζ'_K / ζ_K` on `Re s > 1` -/

section ThreeFourOne

variable {K : Type*} [Field K] [NumberField K]

private lemma neg_logDeriv_dedekindZetaC_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (dedekindZetaC K) s =
      ∑' A : (Ideal (𝓞 K))⁰, idealTerm K IdealArithmeticFunction.vonMangoldt s A := by
  have habs : idealAbscissaOfAbsConv K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction <
      s.re := by
    refine idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun A ↦ ?_) hs
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one, Pi.one_apply, norm_one]
  have heq : dedekindZetaC K =ᶠ[𝓝 s]
      LSeries (normCoeff K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    rw [dedekindZetaC_eq_dedekindZeta K hz, MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      dedekindZeta_eq_LSeries_normCoeff_one]
  have hld : logDeriv (dedekindZetaC K) s =
      logDeriv (LSeries (normCoeff K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction)) s := by
    rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply]
  rw [hld, (1 : MultiplicativeIdealWeight K).logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform habs,
    neg_neg, MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
    IdealArithmeticFunction.vonMangoldtTransform_one]

private lemma summable_idealTerm_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm K IdealArithmeticFunction.vonMangoldt s) := by
  have habs : idealAbscissaOfAbsConv K (1 : IdealArithmeticFunction K) < s.re :=
    idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun _ ↦ by simp) hs
  simpa only [IdealArithmeticFunction.vonMangoldtTransform_one] using
    IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (K := K) (f := 1) habs

private lemma re_idealTerm_vonMangoldt {σ t : ℝ} (A : (Ideal (𝓞 K))⁰) :
    (idealTerm K IdealArithmeticFunction.vonMangoldt ((σ : ℂ) + t * I) A).re =
      ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A).re *
        (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ (-σ) *
        (Complex.exp (-(t * Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) * I)).re := by
  have hNpos : (0 : ℝ) < Ideal.absNorm (A : Ideal (𝓞 K)) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors A)
  have hNne : (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ≠ 0 := by
    exact_mod_cast hNpos.ne'
  have hcpow : ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ ((σ : ℂ) + t * I))⁻¹ =
      (((Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ (-σ) : ℝ) : ℂ) *
        Complex.exp (-(t * Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) * I) := by
    rw [← cpow_neg, cpow_def_of_ne_zero hNne, ← ofReal_natCast, ← ofReal_log hNpos.le,
      Real.rpow_def_of_pos hNpos, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [idealTerm_def, div_eq_mul_inv, hcpow]
  have him : ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A).im = 0 :=
    IdealArithmeticFunction.vonMangoldt_im
  simp only [mul_re, ofReal_re, ofReal_im, mul_im, him, zero_mul, sub_zero, add_zero]
  ring

/-- For real `σ > 1`, `-Re (ζ'_K(σ) / ζ_K(σ)) ≥ 0`. -/
theorem neg_re_logDeriv_dedekindZetaC_nonneg {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (dedekindZetaC K) (σ : ℂ)).re := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [neg_logDeriv_dedekindZetaC_eq_tsum hre, Complex.re_tsum (summable_idealTerm_vonMangoldt hre)]
  refine tsum_nonneg fun A ↦ ?_
  have hterm := re_idealTerm_vonMangoldt (K := K) (σ := σ) (t := 0) A
  simp only [ofReal_zero, zero_mul, add_zero, neg_zero, Complex.exp_zero, one_re, mul_one] at hterm
  rw [hterm]
  exact mul_nonneg IdealArithmeticFunction.vonMangoldt_re_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- **The `3-4-1` inequality for `-Re (ζ'_K / ζ_K)`** on `Re s > 1`. -/
theorem threeFourOne_neg_re_logDeriv_dedekindZetaC {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ 3 * (-logDeriv (dedekindZetaC K) (σ : ℂ)).re +
        4 * (-logDeriv (dedekindZetaC K) ((σ : ℂ) + t * I)).re +
        (-logDeriv (dedekindZetaC K) ((σ : ℂ) + 2 * t * I)).re := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + t * I).re := by simp [hσ]
  have h2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simp [hσ]
  have hs0 : Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      (idealTerm K IdealArithmeticFunction.vonMangoldt (σ : ℂ) A).re) :=
    Complex.reCLM.summable (summable_idealTerm_vonMangoldt (K := K) h0)
  have hs1 : Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      (idealTerm K IdealArithmeticFunction.vonMangoldt ((σ : ℂ) + t * I) A).re) :=
    Complex.reCLM.summable (summable_idealTerm_vonMangoldt (K := K) h1)
  have hs2 : Summable (fun A : (Ideal (𝓞 K))⁰ ↦
      (idealTerm K IdealArithmeticFunction.vonMangoldt ((σ : ℂ) + 2 * t * I) A).re) :=
    Complex.reCLM.summable (summable_idealTerm_vonMangoldt (K := K) h2)
  rw [neg_logDeriv_dedekindZetaC_eq_tsum h0, neg_logDeriv_dedekindZetaC_eq_tsum h1,
    neg_logDeriv_dedekindZetaC_eq_tsum h2,
    Complex.re_tsum (summable_idealTerm_vonMangoldt h0),
    Complex.re_tsum (summable_idealTerm_vonMangoldt h1),
    Complex.re_tsum (summable_idealTerm_vonMangoldt h2)]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hs0.mul_left 3) (hs1.mul_left 4),
    ← Summable.tsum_add ((hs0.mul_left 3).add (hs1.mul_left 4)) hs2]
  refine tsum_nonneg fun A ↦ ?_
  have ht0 := re_idealTerm_vonMangoldt (K := K) (σ := σ) (t := 0) A
  have ht1 := re_idealTerm_vonMangoldt (K := K) (σ := σ) (t := t) A
  have ht2 := re_idealTerm_vonMangoldt (K := K) (σ := σ) (t := 2 * t) A
  simp only [ofReal_zero, zero_mul, add_zero, neg_zero, Complex.exp_zero, one_re, mul_one] at ht0
  have h2t : ((σ : ℂ) + 2 * t * I) = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [h2t, ht0, ht1, ht2]
  set z : ℂ := Complex.exp (-(t * Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) * I)
  have hz_sq : Complex.exp (-(((2 * t : ℝ) : ℂ) * Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) * I) =
      z ^ 2 := by
    dsimp only [z]
    rw [pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hz_norm : ‖z‖ ≤ 1 := by
    dsimp only [z]
    rw [show -((t : ℂ) * (Real.log (Ideal.absNorm (A : Ideal (𝓞 K))) : ℂ)) * I =
      ((-(t * Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hz_sq]
  have hcomb : 0 ≤ threeFourOneCombination z := threeFourOneCombination_nonneg hz_norm
  rw [threeFourOneCombination_def] at hcomb
  have hfac : 0 ≤ ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) A).re *
      (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) ^ (-σ) :=
    mul_nonneg IdealArithmeticFunction.vonMangoldt_re_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  nlinarith

end ThreeFourOne

/-! ### Uniform Landau retained-zero bound for bounded-degree number fields -/

section LandauBound

variable {K : Type*} [Field K] [NumberField K]

/-- Relating the divisor of `entireDedekindZeta K` on any closed ball to `analyticOrderNatAt`
of `dedekindZetaC K` away from `s = 1`. -/
theorem divisor_entireDedekindZeta_eq_analyticOrderNatAt {z₀ ρ : ℂ} {r : ℝ}
    (hρ : ρ ∈ closedBall z₀ r) (hρ1 : ρ ≠ 1) :
    divisor (entireDedekindZeta K) (closedBall z₀ r) ρ =
      (analyticOrderNatAt (dedekindZetaC K) ρ : ℤ) := by
  have han : AnalyticOnNhd ℂ (entireDedekindZeta K) (closedBall z₀ r) :=
    analyticOnNhd_entireDedekindZeta _
  have hne_top : analyticOrderAt (entireDedekindZeta K) ρ ≠ ⊤ := by
    have heq : entireDedekindZeta K =ᶠ[𝓝 ρ] fun z ↦ (z - 1) * dedekindZetaC K z := by
      filter_upwards [isOpen_ne.mem_nhds hρ1] with z hz
      exact entireDedekindZeta_of_ne_one hz
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) ρ := analyticAt_id.sub analyticAt_const
    have h2 : AnalyticAt ℂ (dedekindZetaC K) ρ := analyticAt_dedekindZetaC K hρ1
    have hord1 : analyticOrderAt (fun z : ℂ ↦ z - 1) ρ = 0 :=
      h1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1)
    have hord : analyticOrderAt (entireDedekindZeta K) ρ = analyticOrderAt (dedekindZetaC K) ρ := by
      rw [analyticOrderAt_congr heq]
      simpa [smul_eq_mul, hord1] using analyticOrderAt_fun_smul h1 h2
    rw [hord]
    intro htop
    have hm := meromorphicOrderAt_dedekindZetaC_ne_top K ρ
    rw [h2.meromorphicOrderAt_eq, htop] at hm
    exact hm rfl
  rw [han.divisor_apply hρ, ← Nat.cast_analyticOrderNatAt hne_top,
    analyticOrderNatAt_entireDedekindZeta_eq hρ1]
  simp

/-- **Uniform retained-zero Landau bound** for `entireDedekindZeta K` of degree `[K : ℚ] ≤ n`,
centered at `z₀ = 5/4 + t * I` with outer radius `1` and inner radius `1/2`. -/
theorem neg_re_logDeriv_entireDedekindZeta_add_sum_divisor_le {n : ℕ}
    (hn : Module.finrank ℚ K ≤ n) {σ t : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 5 / 4) (S : Finset ℂ) :
    -(logDeriv (entireDedekindZeta K) ((σ : ℂ) + t * I)).re +
        ∑ ρ ∈ S, (divisor (entireDedekindZeta K)
          (closedBall ((5 / 4 : ℂ) + t * I) (1 / 2)) ρ : ℝ) *
          ((((σ : ℂ) + t * I) - ρ)⁻¹).re ≤
      landauConstant n * logScale K t := by
  set z₀ : ℂ := (5 / 4 : ℂ) + t * I
  set z : ℂ := (σ : ℂ) + t * I
  set L : ℝ := logScale K t
  have hL1 : 1 ≤ L := one_le_logScale K t
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := one_le_abs_discr K
  have hcenter : (1 / 4 : ℝ) * ((5 : ℝ) ^ n)⁻¹ ≤ ‖entireDedekindZeta K z₀‖ := by
    have hz₀_re : z₀.re = 5 / 4 := by simp [z₀]
    have hgt : 1 < z₀.re := by linarith
    have hge := norm_entireDedekindZeta_ge_of_one_lt_re (K := K) hgt
    rw [hz₀_re] at hge
    norm_num at hge
    refine le_trans ?_ hge
    have hpow : (5 : ℝ) ^ Module.finrank ℚ K ≤ (5 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hn
    have hinv : ((5 : ℝ) ^ n)⁻¹ ≤ ((5 : ℝ) ^ Module.finrank ℚ K)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    linarith
  set M : ℝ := 8 * (30 : ℝ) ^ n * (|(discr K : ℝ)| * (|t| + 3)) ^ (n + 1)
  have hM_bound : ∀ w ∈ sphere z₀ 1, ‖entireDedekindZeta K w‖ ≤ M * ‖entireDedekindZeta K z₀‖ := by
    intro w hw
    have hw_dist : ‖w - z₀‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hw
    have hw_re : -(1 / 2 : ℝ) ≤ w.re := by
      have hre : |w.re - 5 / 4| ≤ 1 := by
        have := Complex.abs_re_le_norm (w - z₀)
        simp only [sub_re, z₀, add_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero, hw_dist] at this
        linarith
      linarith [(abs_le.mp hre).1]
    have hw_norm : ‖w‖ ≤ |t| + 9 / 4 := by
      have hz₀_norm : ‖z₀‖ ≤ 5 / 4 + |t| := by
        have := norm_add_le (5 / 4 : ℂ) ((t : ℂ) * I)
        simpa [z₀, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_div, Complex.norm_ofNat] using this
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z₀) z₀
      linarith
    have hw3 : ‖w‖ + 3 ≤ 2 * (|t| + 3) := by linarith [abs_nonneg t]
    have hstrip := norm_entireDedekindZeta_le_of_neg_half_le_re (K := K) hw_re
    have h3pow : (3 : ℝ) ^ Module.finrank ℚ K ≤ (3 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hn
    have hw3_pow : (‖w‖ + 3) ^ (Module.finrank ℚ K + 1) ≤ (2 * (|t| + 3)) ^ (n + 1) := by
      calc (‖w‖ + 3) ^ (Module.finrank ℚ K + 1)
          ≤ (2 * (|t| + 3)) ^ (Module.finrank ℚ K + 1) :=
            pow_le_pow_left₀ (by positivity) hw3 _
        _ ≤ (2 * (|t| + 3)) ^ (n + 1) :=
            pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.add_le_add_right hn 1)
    have hDpow : |(discr K : ℝ)| ≤ |(discr K : ℝ)| ^ (n + 1) :=
      le_self_pow₀ hD1 (Nat.succ_ne_zero n)
    have hw_upper : ‖entireDedekindZeta K w‖ ≤
        (3 : ℝ) ^ n * 2 ^ (n + 1) * (|(discr K : ℝ)| * (|t| + 3)) ^ (n + 1) := by
      calc ‖entireDedekindZeta K w‖
          ≤ 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * (‖w‖ + 3) ^ (Module.finrank ℚ K + 1) := hstrip
        _ ≤ 3 ^ n * |(discr K : ℝ)| ^ (n + 1) * (2 * (|t| + 3)) ^ (n + 1) := by
            gcongr
        _ = 3 ^ n * 2 ^ (n + 1) * (|(discr K : ℝ)| * (|t| + 3)) ^ (n + 1) := by
            rw [mul_pow, mul_pow]
            ring
    have h1le : (1 : ℝ) ≤ 4 * (5 : ℝ) ^ n * ‖entireDedekindZeta K z₀‖ := by
      have hpos : (0 : ℝ) < 4 * (5 : ℝ) ^ n := by positivity
      have := mul_le_mul_of_nonneg_left hcenter hpos.le
      have hcancel : 4 * (5 : ℝ) ^ n * ((1 / 4 : ℝ) * ((5 : ℝ) ^ n)⁻¹) = 1 := by
        field_simp
      linarith
    have hMeq : 3 ^ n * 2 ^ (n + 1) * (|(discr K : ℝ)| * (|t| + 3)) ^ (n + 1) *
        (4 * (5 : ℝ) ^ n) = M := by
      dsimp only [M]
      rw [pow_succ, show (30 : ℝ) ^ n = (3 : ℝ) ^ n * (2 : ℝ) ^ n * (5 : ℝ) ^ n by
        rw [← mul_pow, ← mul_pow]; norm_num]
      ring
    calc ‖entireDedekindZeta K w‖
        ≤ 3 ^ n * 2 ^ (n + 1) * (|(discr K : ℝ)| * (|t| + 3)) ^ (n + 1) := hw_upper
      _ ≤ 3 ^ n * 2 ^ (n + 1) * (|(discr K : ℝ)| * (|t| + 3)) ^ (n + 1) *
          (4 * (5 : ℝ) ^ n * ‖entireDedekindZeta K z₀‖) :=
          le_mul_of_one_le_right (by positivity) h1le
      _ = M * ‖entireDedekindZeta K z₀‖ := by rw [← mul_assoc, hMeq]
  have hz_dist : ‖z - z₀‖ ≤ (1 : ℝ) / 4 := by
    have hsub : z - z₀ = ((σ - 5 / 4 : ℝ) : ℂ) := by
      dsimp only [z, z₀]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hfz : entireDedekindZeta K z ≠ 0 :=
    entireDedekindZeta_ne_zero_of_one_le_re (by simp [z, hσ1])
  have hre : ∀ ρ ∈ closedBall z₀ ((1 : ℝ) / 2), ρ ∉ S →
      entireDedekindZeta K ρ = 0 → ρ.re ≤ z.re := fun ρ _ _ hfρ ↦ by
    have hlt : ρ.re < 1 := by
      by_contra hge
      push Not at hge
      exact entireDedekindZeta_ne_zero_of_one_le_re hge hfρ
    simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    linarith
  have hlandau := (analyticOnNhd_entireDedekindZeta (K := K) (closedBall z₀ 1)).neg_re_logDeriv_add_sum_divisor_half_le
    one_ne_zero hM_bound hz_dist hfz S hre
  have hlogM : Real.log M ≤ (31 * (n : ℝ) + 9) * L := by
    have hpos3 : (0 : ℝ) < |(discr K : ℝ)| * (|t| + 3) :=
      lt_of_lt_of_le (by norm_num) (three_le_discr_mul_add_three K t)
    have hlog8 : Real.log 8 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hlog30 : Real.log 30 ≤ 30 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30)]
    dsimp only [M]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    change Real.log 8 + (n : ℝ) * Real.log 30 + ((n + 1 : ℕ) : ℝ) * L ≤ (31 * (n : ℝ) + 9) * L
    push_cast
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  rw [div_one] at hlandau
  have hconst : 48 * Real.log M ≤ landauConstant n * L := by
    unfold landauConstant
    nlinarith
  simpa only [z, z₀, L, one_div] using hlandau.trans hconst

end LandauBound

/-! ### Main Landau–Page zero-free region theorems -/

section MainZFR

variable {K : Type*} [Field K] [NumberField K]

/-- Helper identity relating `-Re (logDeriv entireDedekindZeta)` and `-Re (logDeriv dedekindZetaC)`
for `Re z > 1`. -/
private lemma neg_re_logDeriv_entireDedekindZeta_eq {z : ℂ} (hz : 1 < z.re) :
    -(logDeriv (entireDedekindZeta K) z).re =
      -(((z - 1)⁻¹).re) + (-logDeriv (dedekindZetaC K) z).re := by
  have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
  have hζ : dedekindZetaC K z ≠ 0 := dedekindZetaC_ne_zero_of_one_le_re K hz.le hz1
  rw [logDeriv_entireDedekindZeta_eq hz1 hζ, add_re, neg_re]
  ring

/-- Helper formula for `((a + b * I)⁻¹).re = a / (a ^ 2 + b ^ 2)`. -/
private lemma inv_re_ofReal_add_mul_I (a b : ℝ) :
    ((((a : ℂ) + b * I)⁻¹)).re = a / (a ^ 2 + b ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp [sq]

/-- **Case 1 (Real zeros — at most one, and simple)**:
For any number field `K` of degree `[K : ℚ] ≤ n`, the sum of zero multiplicities of
`dedekindZetaC K` over any finite set of real points in
`[1 - zfrConstant n / log (3 * |discr K|), 1)` is at most `1`. -/
theorem sum_analyticOrderNatAt_real_zeros_le_one {n : ℕ} (hn : Module.finrank ℚ K ≤ n)
    (S : Finset ℝ)
    (hS : ∀ β ∈ S, 1 - zfrConstant n / Real.log (3 * |(discr K : ℝ)|) ≤ β ∧ β < 1) :
    ∑ β ∈ S, analyticOrderNatAt (dedekindZetaC K) (β : ℂ) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set A : ℝ := landauConstant n
  set L : ℝ := logScale K 0
  set δ : ℝ := zfrConstant n / L
  have hA1 : 1 ≤ A := one_le_landauConstant n
  have hL1 : 1 ≤ L := one_le_logScale K 0
  have hδ_pos : 0 < δ := div_pos (zfrConstant_pos n) (logScale_pos K 0)
  have hδ_eq : δ = 1 / (2000 * A * L) := by
    dsimp only [δ, zfrConstant, A]
    field_simp
  have hδ_small : δ ≤ 1 / 2000 := by
    rw [hδ_eq, one_div, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  set σ : ℝ := 1 + 2 * δ
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 5 / 4 := by linarith
  let Sℂ : Finset ℂ := S.image ((↑) : ℝ → ℂ)
  have hlandau := neg_re_logDeriv_entireDedekindZeta_add_sum_divisor_le (K := K) hn (t := 0)
    hσ1.le hσ2 Sℂ
  have h54_0 : (5 / 4 : ℂ) + ((0 : ℝ) : ℂ) * I = (5 / 4 : ℂ) := by simp
  rw [h54_0] at hlandau
  simp only [ofReal_zero, zero_mul, add_zero] at hlandau
  have hld_ge : -(2 * δ)⁻¹ ≤ -(logDeriv (entireDedekindZeta K) (σ : ℂ)).re := by
    have heq := neg_re_logDeriv_entireDedekindZeta_eq (K := K) (z := (σ : ℂ)) (by simpa using hσ1)
    have hnonneg := neg_re_logDeriv_dedekindZetaC_nonneg (K := K) hσ1
    have hsub : (((σ : ℂ) - 1)⁻¹).re = (2 * δ)⁻¹ := by
      rw [show (σ : ℂ) - 1 = ((2 * δ : ℝ) : ℂ) by dsimp only [σ]; push_cast; ring,
        ← Complex.ofReal_inv, Complex.ofReal_re]
    linarith
  have hsum_ge : (2 : ℝ) * (3 * δ)⁻¹ ≤
      ∑ ρ ∈ Sℂ, (divisor (entireDedekindZeta K) (closedBall (5 / 4 : ℂ) (1 / 2)) ρ : ℝ) *
        ((((σ : ℂ) - ρ)⁻¹)).re := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Complex.ofReal_injective h)]
    have hterm : ∀ β ∈ S,
        (analyticOrderNatAt (dedekindZetaC K) (β : ℂ) : ℝ) * (3 * δ)⁻¹ ≤
          (divisor (entireDedekindZeta K) (closedBall (5 / 4 : ℂ) (1 / 2)) (β : ℂ) : ℝ) *
            ((((σ : ℂ) - (β : ℂ))⁻¹)).re := fun β hβ ↦ by
      obtain ⟨hβ_lo, hβ_hi⟩ := hS β hβ
      rw [← logScale_zero] at hβ_lo
      have hβ_mem : (β : ℂ) ∈ closedBall (5 / 4 : ℂ) (1 / 2) := by
        rw [mem_closedBall, dist_eq_norm,
          show (β : ℂ) - (5 / 4 : ℂ) = ((β - 5 / 4 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hβ1 : (β : ℂ) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [divisor_entireDedekindZeta_eq_analyticOrderNatAt hβ_mem hβ1, Int.cast_natCast]
      have hdiff : (((σ : ℂ) - (β : ℂ))⁻¹).re = (σ - β)⁻¹ := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [hdiff]
      have hinv : (3 * δ)⁻¹ ≤ (σ - β)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
    calc (2 : ℝ) * (3 * δ)⁻¹
        ≤ (∑ β ∈ S, (analyticOrderNatAt (dedekindZetaC K) (β : ℂ) : ℝ)) * (3 * δ)⁻¹ := by
          gcongr
          exact_mod_cast hgt
      _ = ∑ β ∈ S, (analyticOrderNatAt (dedekindZetaC K) (β : ℂ) : ℝ) * (3 * δ)⁻¹ :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ β ∈ S, (divisor (entireDedekindZeta K) (closedBall (5 / 4 : ℂ) (1 / 2)) (β : ℂ) : ℝ) *
            ((((σ : ℂ) - (β : ℂ))⁻¹)).re := Finset.sum_le_sum hterm
  have hcomb : (6 * δ)⁻¹ ≤ A * L := by
    have hcalc : -(2 * δ)⁻¹ + 2 * (3 * δ)⁻¹ = (6 * δ)⁻¹ := by
      field_simp [hδ_pos.ne']
      ring
    linarith
  have hcontra : (6 * δ)⁻¹ = (1000 / 3) * (A * L) := by
    rw [hδ_eq]
    field_simp [(landauConstant_pos n).ne', (logScale_pos K 0).ne']
    ring
  rw [hcontra] at hcomb
  nlinarith

/-- At most one real zero of `dedekindZetaC K` lies in
`[1 - zfrConstant n / log (3 * |discr K|), 1)`. -/
theorem dedekindZetaC_real_zero_unique {n : ℕ} (hn : Module.finrank ℚ K ≤ n)
    {β₁ β₂ : ℝ}
    (h1 : 1 - zfrConstant n / Real.log (3 * |(discr K : ℝ)|) ≤ β₁ ∧ β₁ < 1)
    (h2 : 1 - zfrConstant n / Real.log (3 * |(discr K : ℝ)|) ≤ β₂ ∧ β₂ < 1)
    (hz1 : dedekindZetaC K β₁ = 0) (hz2 : dedekindZetaC K β₂ = 0) :
    β₁ = β₂ := by
  by_contra hne
  have hsum := sum_analyticOrderNatAt_real_zeros_le_one (K := K) hn {β₁, β₂} (fun β hβ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl <;> assumption)
  rw [Finset.sum_pair hne] at hsum
  have hord : ∀ β : ℝ, β < 1 → dedekindZetaC K β = 0 →
      1 ≤ analyticOrderNatAt (dedekindZetaC K) (β : ℂ) := fun β hβ hzero ↦ by
    have hβ1 : (β : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have han : AnalyticAt ℂ (dedekindZetaC K) (β : ℂ) := analyticAt_dedekindZetaC K hβ1
    have hne_top : analyticOrderAt (dedekindZetaC K) (β : ℂ) ≠ ⊤ := by
      have hm := meromorphicOrderAt_dedekindZetaC_ne_top K (β : ℂ)
      rw [han.meromorphicOrderAt_eq] at hm
      simpa using hm
    have hpos : 0 < analyticOrderAt (dedekindZetaC K) (β : ℂ) := by
      rw [pos_iff_ne_zero]
      intro h0
      exact han.analyticOrderAt_eq_zero.mp h0 hzero
    rw [← Nat.cast_analyticOrderNatAt hne_top] at hpos
    exact_mod_cast hpos
  have := hord β₁ h1.2 hz1
  have := hord β₂ h2.2 hz2
  omega

/-- Any real zero of `dedekindZetaC K` in `[1 - zfrConstant n / log (3 * |discr K|), 1)` is
simple. -/
theorem dedekindZetaC_real_zero_simple {n : ℕ} (hn : Module.finrank ℚ K ≤ n) {β : ℝ}
    (hβ : 1 - zfrConstant n / Real.log (3 * |(discr K : ℝ)|) ≤ β ∧ β < 1)
    (hz : dedekindZetaC K β = 0) :
    analyticOrderNatAt (dedekindZetaC K) (β : ℂ) = 1 := by
  have hsum := sum_analyticOrderNatAt_real_zeros_le_one (K := K) hn {β} (fun x hx ↦ by
    simpa [Finset.mem_singleton.mp hx] using hβ)
  rw [Finset.sum_singleton] at hsum
  have hβ1 : (β : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hβ.2]
  have han : AnalyticAt ℂ (dedekindZetaC K) (β : ℂ) := analyticAt_dedekindZetaC K hβ1
  have hne_top : analyticOrderAt (dedekindZetaC K) (β : ℂ) ≠ ⊤ := by
    have hm := meromorphicOrderAt_dedekindZetaC_ne_top K (β : ℂ)
    rw [han.meromorphicOrderAt_eq] at hm
    simpa using hm
  have hpos : 0 < analyticOrderAt (dedekindZetaC K) (β : ℂ) := by
    rw [pos_iff_ne_zero]
    intro h0
    exact han.analyticOrderAt_eq_zero.mp h0 hz
  rw [← Nat.cast_analyticOrderNatAt hne_top] at hpos
  have hge : 1 ≤ analyticOrderNatAt (dedekindZetaC K) (β : ℂ) := by exact_mod_cast hpos
  omega

/-- **Cases 2 & 3 (Non-real zeros)**:
For every number field `K` of degree `[K : ℚ] ≤ n`, `dedekindZetaC K` has no non-real zero
in `1 - zfrConstant n / log (|discr K| * (|Im ρ| + 3)) ≤ Re ρ`. -/
theorem dedekindZetaC_ne_zero_of_im_ne_zero {n : ℕ} (hn : Module.finrank ℚ K ≤ n) {ρ : ℂ}
    (him : ρ.im ≠ 0) (hre : 1 - zfrConstant n / logScale K ρ.im ≤ ρ.re) :
    dedekindZetaC K ρ ≠ 0 := by
  intro hzero
  have hρ_lt : ρ.re < 1 := by
    by_contra hge
    push Not at hge
    have hρ1 : ρ ≠ 1 := fun h ↦ him (by simp [h])
    exact dedekindZetaC_ne_zero_of_one_le_re K hge hρ1 hzero
  have hρ1 : ρ ≠ 1 := fun h ↦ him (by simp [h])
  have hfρ : entireDedekindZeta K ρ = 0 := (entireDedekindZeta_eq_zero_iff hρ1).mpr hzero
  set A : ℝ := landauConstant n
  set L : ℝ := logScale K ρ.im
  set δ : ℝ := zfrConstant n / L
  have hA1 : 1 ≤ A := one_le_landauConstant n
  have hL1 : 1 ≤ L := one_le_logScale K ρ.im
  have hδ_pos : 0 < δ := div_pos (zfrConstant_pos n) (logScale_pos K ρ.im)
  have hδ_eq : δ = 1 / (2000 * A * L) := by
    dsimp only [δ, zfrConstant, A]
    field_simp
  have hδ_small : δ ≤ 1 / 2000 := by
    rw [hδ_eq, one_div, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  by_cases hlow : |ρ.im| < 20 * δ
  · -- Case 2: Low non-real zero (`0 < |γ| < 20 δ`), use `ρ` and `conj ρ` at `σ = 1 + 25 δ`.
    set σ : ℝ := 1 + 25 * δ
    have hσ1 : 1 < σ := by linarith
    have hσ2 : σ ≤ 5 / 4 := by linarith
    have hconj_ne : conj ρ ≠ ρ := fun h ↦ by
      have := congrArg Complex.im h
      simp at this
      exact him (by linarith)
    have hconj_zero : entireDedekindZeta K (conj ρ) = 0 := by
      rw [entireDedekindZeta_conj, hfρ, map_zero]
    have hρ_mem : ρ ∈ closedBall (5 / 4 : ℂ) (1 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      have htri := Complex.norm_le_abs_re_add_abs_im (ρ - (5 / 4 : ℂ))
      have hre_abs : |(ρ - (5 / 4 : ℂ)).re| = 5 / 4 - ρ.re := by
        simp only [sub_re, div_ofNat_re, re_ofNat]
        rw [abs_of_neg (by linarith)]
        ring
      have him_abs : |(ρ - (5 / 4 : ℂ)).im| = |ρ.im| := by simp
      linarith
    have hconj_mem : conj ρ ∈ closedBall (5 / 4 : ℂ) (1 / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      have : conj ρ - (5 / 4 : ℂ) = conj (ρ - (5 / 4 : ℂ)) := by
        simp [map_div₀, map_ofNat]
      rw [this, Complex.norm_conj]
      simpa [mem_closedBall, dist_eq_norm] using hρ_mem
    have hlandau := neg_re_logDeriv_entireDedekindZeta_add_sum_divisor_le (K := K) hn (t := 0)
      hσ1.le hσ2 ({ρ, conj ρ} : Finset ℂ)
    have h54_0 : (5 / 4 : ℂ) + ((0 : ℝ) : ℂ) * I = (5 / 4 : ℂ) := by simp
    rw [h54_0] at hlandau
    simp only [ofReal_zero, zero_mul, add_zero] at hlandau
    rw [Finset.sum_pair hconj_ne.symm] at hlandau
    have hld_ge : -(25 * δ)⁻¹ ≤ -(logDeriv (entireDedekindZeta K) (σ : ℂ)).re := by
      have heq := neg_re_logDeriv_entireDedekindZeta_eq (K := K) (z := (σ : ℂ)) (by simpa using hσ1)
      have hnonneg := neg_re_logDeriv_dedekindZetaC_nonneg (K := K) hσ1
      have hsub : (((σ : ℂ) - 1)⁻¹).re = (25 * δ)⁻¹ := by
        rw [show (σ : ℂ) - 1 = ((25 * δ : ℝ) : ℂ) by dsimp only [σ]; push_cast; ring,
          ← Complex.ofReal_inv, Complex.ofReal_re]
      linarith
    have hterm_ge : ∀ w : ℂ, w ∈ closedBall (5 / 4 : ℂ) (1 / 2) → entireDedekindZeta K w = 0 →
        w.re = ρ.re → |w.im| = |ρ.im| →
        25 / (1076 * δ) ≤ (divisor (entireDedekindZeta K) (closedBall (5 / 4 : ℂ) (1 / 2)) w : ℝ) *
          ((((σ : ℂ) - w)⁻¹)).re := fun w hw hfw hwre hwim ↦ by
      have han := analyticOnNhd_entireDedekindZeta (K := K) (closedBall (5 / 4 : ℂ) (1 / 2))
      have h0 : ∃ u ∈ closedBall (5 / 4 : ℂ) (1 / 2), entireDedekindZeta K u ≠ 0 :=
        ⟨5 / 4, mem_closedBall_self (by norm_num),
          entireDedekindZeta_ne_zero_of_one_le_re (by norm_num)⟩
      have hdiv := han.sub_inv_re_le_divisor_mul (z := (σ : ℂ))
        (convex_closedBall _ _).isPreconnected h0 hw hfw (by simp [hwre]; linarith)
      have hre_calc : ((((σ : ℂ) - w)⁻¹)).re = (σ - w.re) / ((σ - w.re) ^ 2 + (-w.im) ^ 2) := by
        have : (σ : ℂ) - w = ((σ - w.re : ℝ) : ℂ) + ((-w.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [this, inv_re_ofReal_add_mul_I]
      have hden_pos : 0 < (σ - w.re) ^ 2 + (-w.im) ^ 2 := by nlinarith
      have hden_le : (σ - w.re) ^ 2 + (-w.im) ^ 2 ≤ 1076 * δ ^ 2 := by
        have h1 : σ - w.re ≤ 26 * δ := by rw [hwre]; linarith
        have h2 : 0 ≤ σ - w.re := by rw [hwre]; linarith
        have h3 : (-w.im) ^ 2 ≤ (20 * δ) ^ 2 := by
          rw [neg_sq, ← sq_abs, hwim]
          exact sq_le_sq' (by linarith [abs_nonneg ρ.im]) hlow.le
        nlinarith
      have hnum_ge : 25 * δ ≤ σ - w.re := by rw [hwre]; linarith
      have hquot : 25 / (1076 * δ) ≤ (σ - w.re) / ((σ - w.re) ^ 2 + (-w.im) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      linarith
    have h1 := hterm_ge ρ hρ_mem hfρ rfl rfl
    have h2 := hterm_ge (conj ρ) hconj_mem hconj_zero (by simp) (by simp)
    have hL0_le : logScale K 0 ≤ L := logScale_zero_le K ρ.im
    have hcomb : 174 / (26900 * δ) ≤ A * L := by
      have hcalc : -(25 * δ)⁻¹ + 25 / (1076 * δ) + 25 / (1076 * δ) = 174 / (26900 * δ) := by
        field_simp [hδ_pos.ne']
        ring
      have hAL : A * logScale K 0 ≤ A * L := mul_le_mul_of_nonneg_left hL0_le (by linarith)
      linarith
    have hcontra : 174 / (26900 * δ) = (174 * 2000 / 26900) * (A * L) := by
      rw [hδ_eq]
      field_simp [(landauConstant_pos n).ne', (logScale_pos K ρ.im).ne']
    rw [hcontra] at hcomb
    nlinarith
  · -- Case 3: High non-real zero (`|γ| ≥ 20 δ`), use `3-4-1` at `σ = 1 + 4 δ`.
    push Not at hlow
    set σ : ℝ := 1 + 4 * δ
    have hσ1 : 1 < σ := by linarith
    have hσ2 : σ ≤ 5 / 4 := by linarith
    have h341 := threeFourOne_neg_re_logDeriv_dedekindZetaC (K := K) (σ := σ) (t := ρ.im) hσ1
    have hld0 := neg_re_logDeriv_entireDedekindZeta_add_sum_divisor_le (K := K) hn hσ1.le hσ2
      (t := 0) ∅
    have hld1 := neg_re_logDeriv_entireDedekindZeta_add_sum_divisor_le (K := K) hn hσ1.le hσ2
      (t := ρ.im) {ρ}
    have hld2 := neg_re_logDeriv_entireDedekindZeta_add_sum_divisor_le (K := K) hn hσ1.le hσ2
      (t := 2 * ρ.im) ∅
    simp only [Finset.sum_empty, add_zero, ofReal_zero, zero_mul] at hld0 hld2
    have hld1' : -(logDeriv (entireDedekindZeta K) ((σ : ℂ) + ρ.im * I)).re + (σ - ρ.re)⁻¹ ≤
        A * L := by
      have h54 : (((5 / 4 : ℝ) : ℂ) + ρ.im * I) = (5 / 4 : ℂ) + ρ.im * I := by push_cast; ring
      refine (analyticOnNhd_entireDedekindZeta (K := K)
        (closedBall (((5 / 4 : ℝ) : ℂ) + ρ.im * I) (1 / 2))).neg_re_logDeriv_add_sub_inv_le
        (σ₀ := 5 / 4) (r := 1 / 2)
        (entireDedekindZeta_ne_zero_of_one_le_re (by simp; norm_num)) ?_ hfρ (by linarith) ?_
      · rw [abs_le]
        constructor <;> linarith
      · rw [h54]
        exact hld1
    have hinv_ρ : 1 / (5 * δ) ≤ (σ - ρ.re)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by linarith) (by linarith)
    have h0_bound : (-logDeriv (dedekindZetaC K) (σ : ℂ)).re ≤ 1 / (4 * δ) + A * L := by
      have heq := neg_re_logDeriv_entireDedekindZeta_eq (K := K) (z := (σ : ℂ)) (by simpa using hσ1)
      have hpole : (((σ : ℂ) - 1)⁻¹).re = 1 / (4 * δ) := by
        rw [show (σ : ℂ) - 1 = ((4 * δ : ℝ) : ℂ) by dsimp only [σ]; push_cast; ring,
          ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
      have hL0 : A * logScale K 0 ≤ A * L :=
        mul_le_mul_of_nonneg_left (logScale_zero_le K ρ.im) (by linarith)
      linarith
    have h1_bound : (-logDeriv (dedekindZetaC K) ((σ : ℂ) + ρ.im * I)).re ≤
        1 / (104 * δ) + A * L - 1 / (5 * δ) := by
      have heq := neg_re_logDeriv_entireDedekindZeta_eq (K := K) (z := (σ : ℂ) + ρ.im * I)
        (by simp [hσ1])
      have hpole : ((((σ : ℂ) + ρ.im * I - 1)⁻¹)).re ≤ 1 / (104 * δ) := by
        have hsub : (σ : ℂ) + ρ.im * I - 1 = ((4 * δ : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
          dsimp only [σ]; push_cast; ring
        rw [hsub, inv_re_ofReal_add_mul_I]
        have hγ2 : (20 * δ) ^ 2 ≤ ρ.im ^ 2 := by
          rw [← sq_abs ρ.im]
          exact pow_le_pow_left₀ (by positivity) hlow 2
        have hden : 416 * δ ^ 2 ≤ (4 * δ) ^ 2 + ρ.im ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      linarith
    have h2_bound : (-logDeriv (dedekindZetaC K) ((σ : ℂ) + 2 * ρ.im * I)).re ≤
        1 / (404 * δ) + 2 * A * L := by
      have hz2_eq : (σ : ℂ) + 2 * (ρ.im : ℂ) * I = (σ : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I := by
        push_cast; ring
      have heq := neg_re_logDeriv_entireDedekindZeta_eq (K := K) (z := (σ : ℂ) + 2 * ρ.im * I)
        (by simp [hσ1])
      have hpole : ((((σ : ℂ) + 2 * ρ.im * I - 1)⁻¹)).re ≤ 1 / (404 * δ) := by
        have hsub : (σ : ℂ) + 2 * ρ.im * I - 1 = ((4 * δ : ℝ) : ℂ) + ((2 * ρ.im : ℝ) : ℂ) * I := by
          dsimp only [σ]; push_cast; ring
        rw [hsub, inv_re_ofReal_add_mul_I]
        have hγ2 : (20 * δ) ^ 2 ≤ ρ.im ^ 2 := by
          rw [← sq_abs ρ.im]
          exact pow_le_pow_left₀ (by positivity) hlow 2
        have hden : 1616 * δ ^ 2 ≤ (4 * δ) ^ 2 + (2 * ρ.im) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        nlinarith
      have hL2 : A * logScale K (2 * ρ.im) ≤ 2 * A * L := by
        have := mul_le_mul_of_nonneg_left (logScale_two_mul_le K ρ.im) (by linarith : 0 ≤ A)
        linarith
      rw [← hz2_eq] at hld2
      linarith
    have hcomb : 119 / (13130 * δ) ≤ 9 * (A * L) := by
      have hcalc : 3 * (1 / (4 * δ)) + 4 * (1 / (104 * δ) - 1 / (5 * δ)) + 1 / (404 * δ) =
          -(119 / (13130 * δ)) := by
        field_simp [hδ_pos.ne']
        ring
      linarith
    have hcontra : 119 / (13130 * δ) = (119 * 2000 / 13130) * (A * L) := by
      rw [hδ_eq]
      field_simp [(landauConstant_pos n).ne', (logScale_pos K ρ.im).ne']
    rw [hcontra] at hcomb
    nlinarith

/-- Corollary: `entireDedekindZeta K` has no non-real zero in the Landau–Page zero-free region. -/
theorem entireDedekindZeta_ne_zero_of_im_ne_zero {n : ℕ} (hn : Module.finrank ℚ K ≤ n) {ρ : ℂ}
    (him : ρ.im ≠ 0) (hre : 1 - zfrConstant n / logScale K ρ.im ≤ ρ.re) :
    entireDedekindZeta K ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := fun h ↦ him (by simp [h])
  rw [ne_eq, entireDedekindZeta_eq_zero_iff hρ1]
  exact dedekindZetaC_ne_zero_of_im_ne_zero hn him hre

/-- **Lagarias–Odlyzko (1977) Theorem 1.3 / Lemma 8.1 (bounded-degree Landau–Page ZFR)**:
For every degree bound `n`, there exists `c > 0` such that for every number field `K` with
`[K : ℚ] ≤ n`, `dedekindZetaC K` has no non-real zeros in
`1 - c / log (|discr K| * (|Im ρ| + 3)) ≤ Re ρ` and at most one real zero (counted with
multiplicity) in `[1 - c / log (3 * |discr K|), 1)`. -/
theorem dedekindZeta_zeroFreeRegion (n : ℕ) :
    ∃ c > 0, ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
      (∀ ρ : ℂ, ρ.im ≠ 0 →
          1 - c / Real.log (|(discr K : ℝ)| * (|ρ.im| + 3)) ≤ ρ.re →
          dedekindZetaC K ρ ≠ 0) ∧
      (∀ S : Finset ℝ,
          (∀ β ∈ S, 1 - c / Real.log (3 * |(discr K : ℝ)|) ≤ β ∧ β < 1) →
          ∑ β ∈ S, analyticOrderNatAt (dedekindZetaC K) (β : ℂ) ≤ 1) :=
  ⟨zfrConstant n, zfrConstant_pos n, fun _ _ _ hn ↦
    ⟨fun _ him hre ↦ dedekindZetaC_ne_zero_of_im_ne_zero hn him hre,
     fun S hS ↦ sum_analyticOrderNatAt_real_zeros_le_one hn S hS⟩⟩

end MainZFR

end Lib.EffectivePIT
