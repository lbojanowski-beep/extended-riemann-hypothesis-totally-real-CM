module

public import Lib.Analytic.EffectivePIT.ZeroFreeRegion

import TauCeti.Analysis.Complex.BorelCaratheodory

/-!
# Uniform logarithmic-derivative bounds inside the zero-free region

Given a degree bound `n : ℕ` and a width `0 < c ≤ zfrConstant n`, if `dedekindZetaC K` has
no real zero in `[1 - c / log (3 * |discr K|), 1)` (`NoRealZeroIn K c`), then
`entireDedekindZeta K` is zero-free on `1 - c / logScale K (Im s) ≤ Re s`.

Applying Borel–Carathéodory (`Complex.norm_logDeriv_le_of_forall_mem_ball_norm_le_mul`) to
`entireDedekindZeta K` yields the uniform bound
`‖logDeriv (entireDedekindZeta K) z‖ ≤ logDerivConstantOf n c * (logScale K z.im) ^ 2`
for all `z` with `1 - c / (8 * logScale K z.im) ≤ z.re ≤ 2`.

Specializing to `c = zfrConstant n` gives `NoExceptionalZero K n` with constant
`logDerivConstant n` depending only on `n`; specializing to a fixed number field `H` via
`exists_noRealZeroIn` gives an unconditional bound for `H`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField Set TauCeti TauCeti.LFunctions
open scoped NumberField Topology Real

namespace Lib.EffectivePIT

/-- Hypothesis that `dedekindZetaC K` has no real zero in
`[1 - c / log (3 * |discr K|), 1)`. -/
def NoRealZeroIn (K : Type*) [Field K] [NumberField K] (c : ℝ) : Prop :=
  ∀ β : ℝ, 1 - c / Real.log (3 * |(discr K : ℝ)|) ≤ β → β < 1 →
    dedekindZetaC K (β : ℂ) ≠ 0

/-- Hypothesis that `dedekindZetaC K` has no real zero in the Landau–Page interval
`[1 - zfrConstant n / log (3 * |discr K|), 1)`. -/
def NoExceptionalZero (K : Type*) [Field K] [NumberField K] (n : ℕ) : Prop :=
  NoRealZeroIn K (zfrConstant n)

/-- Every fixed number field `K` satisfies `NoRealZeroIn K c` for some `0 < c ≤ zfrConstant n`,
because `entireDedekindZeta K` is continuous and nonzero at `s = 1`. -/
theorem exists_noRealZeroIn (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ zfrConstant n ∧ NoRealZeroIn K c := by
  have hcont : ContinuousAt (entireDedekindZeta K) 1 :=
    (differentiable_entireDedekindZeta (K := K)).continuous.continuousAt
  have hne : entireDedekindZeta K 1 ≠ 0 := entireDedekindZeta_one_ne_zero
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually_ne hne)
  set L₀ : ℝ := Real.log (3 * |(discr K : ℝ)|)
  have hL₀_pos : 0 < L₀ := by simpa [logScale_zero] using logScale_pos K 0
  set c : ℝ := min (zfrConstant n) ((δ / 2) * L₀)
  refine ⟨c, lt_min (zfrConstant_pos n) (by positivity), min_le_left _ _, fun β hβ_lo hβ_hi ↦ ?_⟩
  have hc_le : c ≤ (δ / 2) * L₀ := min_le_right _ _
  have hdist : dist (β : ℂ) 1 < δ := by
    rw [dist_eq_norm, show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hdiv : c / L₀ ≤ δ / 2 := (div_le_iff₀ hL₀_pos).mpr hc_le
    linarith
  have hβ1 : (β : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  exact (entireDedekindZeta_eq_zero_iff hβ1).not.mp (hδ hdist)

/-- Explicit constant for the uniform `‖logDeriv (entireDedekindZeta K) z‖` bound inside the
zero-free region of width `c`, depending only on `(n, c)`. -/
def logDerivConstantOf (n : ℕ) (c : ℝ) : ℝ :=
  (32 / c) * (9 * (n : ℝ) + 5 + ((n : ℝ) + 1) * (2 / c + 2))

/-- Explicit degree-only constant at the Landau–Page width `c = zfrConstant n`. -/
def logDerivConstant (n : ℕ) : ℝ :=
  logDerivConstantOf n (zfrConstant n)

theorem logDerivConstantOf_pos (n : ℕ) {c : ℝ} (hc : 0 < c) : 0 < logDerivConstantOf n c := by
  unfold logDerivConstantOf
  positivity

theorem logDerivConstant_pos (n : ℕ) : 0 < logDerivConstant n :=
  logDerivConstantOf_pos n (zfrConstant_pos n)

theorem logScale_add_two_le (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    logScale K (|t| + 2) ≤ 2 * logScale K t := by
  unfold logScale
  have hD : (0 : ℝ) < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_abs_discr K)
  have hpos : (0 : ℝ) < |(discr K : ℝ)| * (|t| + 3) := by positivity
  have habs : |(|t| + 2)| = |t| + 2 := abs_of_nonneg (by linarith [abs_nonneg t])
  have hle : |(discr K : ℝ)| * (|(|t| + 2)| + 3) ≤ 2 * (|(discr K : ℝ)| * (|t| + 3)) := by
    rw [habs]
    nlinarith [abs_nonneg t]
  have hlog2 : Real.log 2 ≤ logScale K t := by
    have h2 : (2 : ℝ) ≤ |(discr K : ℝ)| * (|t| + 3) :=
      le_trans (by norm_num) (three_le_discr_mul_add_three K t)
    exact Real.log_le_log two_pos h2
  calc Real.log (|(discr K : ℝ)| * (|(|t| + 2)| + 3))
      ≤ Real.log (2 * (|(discr K : ℝ)| * (|t| + 3))) := Real.log_le_log (by positivity) hle
    _ = Real.log 2 + Real.log (|(discr K : ℝ)| * (|t| + 3)) :=
        Real.log_mul two_ne_zero hpos.ne'
    _ ≤ 2 * Real.log (|(discr K : ℝ)| * (|t| + 3)) := by
        unfold logScale at hlog2
        linarith

theorem logScale_mono_abs (K : Type*) [Field K] [NumberField K] {t₁ t₂ : ℝ} (h : |t₁| ≤ |t₂|) :
    logScale K t₁ ≤ logScale K t₂ := by
  unfold logScale
  have hD : (0 : ℝ) < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_abs_discr K)
  refine Real.log_le_log (by positivity) ?_
  nlinarith

section Bounds

variable {K : Type*} [Field K] [NumberField K]

/-- Under `NoRealZeroIn K c` with `c ≤ zfrConstant n`, `entireDedekindZeta K` has no zeros in
the region `1 - c / logScale K s.im ≤ s.re`. -/
theorem entireDedekindZeta_ne_zero_of_noRealZeroIn {n : ℕ} {c : ℝ} (hc_le : c ≤ zfrConstant n)
    (hn : Module.finrank ℚ K ≤ n) (hno : NoRealZeroIn K c) {s : ℂ}
    (hs : 1 - c / logScale K s.im ≤ s.re) :
    entireDedekindZeta K s ≠ 0 := by
  by_cases hge : 1 ≤ s.re
  · exact entireDedekindZeta_ne_zero_of_one_le_re hge
  · push Not at hge
    by_cases him : s.im = 0
    · have hs_eq : s = (s.re : ℂ) := by apply Complex.ext <;> simp [him]
      have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
      rw [ne_eq, entireDedekindZeta_eq_zero_iff hs1, hs_eq]
      rw [him, logScale_zero] at hs
      exact hno s.re hs hge
    · have hdiv : c / logScale K s.im ≤ zfrConstant n / logScale K s.im :=
        div_le_div_of_nonneg_right hc_le (logScale_pos K s.im).le
      exact entireDedekindZeta_ne_zero_of_im_ne_zero hn him (by linarith)

/-- Under `NoExceptionalZero K n`, `entireDedekindZeta K` has no zeros in the entire
Landau–Page zero-free region `1 - zfrConstant n / logScale K s.im ≤ s.re`. -/
theorem entireDedekindZeta_ne_zero_of_noExceptionalZero {n : ℕ} (hn : Module.finrank ℚ K ≤ n)
    (hno : NoExceptionalZero K n) {s : ℂ} (hs : 1 - zfrConstant n / logScale K s.im ≤ s.re) :
    entireDedekindZeta K s ≠ 0 :=
  entireDedekindZeta_ne_zero_of_noRealZeroIn le_rfl hn hno hs

/-- **Uniform logarithmic-derivative bound inside a zero-free region of width `c ≤ zfrConstant n`**:
If `[K : ℚ] ≤ n`, `0 < c ≤ zfrConstant n`, and `NoRealZeroIn K c` holds, then for every `z : ℂ`
with `1 - c / (8 * logScale K z.im) ≤ z.re ≤ 2`,
`‖logDeriv (entireDedekindZeta K) z‖ ≤ logDerivConstantOf n c * (logScale K z.im) ^ 2`. -/
theorem norm_logDeriv_entireDedekindZeta_le_of_noRealZeroIn {n : ℕ} {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ zfrConstant n)
    (hn : Module.finrank ℚ K ≤ n) (hno : NoRealZeroIn K c) {z : ℂ}
    (hre_lo : 1 - c / (8 * logScale K z.im) ≤ z.re) (hre_hi : z.re ≤ 2) :
    ‖logDeriv (entireDedekindZeta K) z‖ ≤ logDerivConstantOf n c * (logScale K z.im) ^ 2 := by
  set L : ℝ := logScale K z.im
  set L2 : ℝ := logScale K (|z.im| + 2)
  set η : ℝ := c / L2
  have hL1 : 1 ≤ L := one_le_logScale K z.im
  have hL2_1 : 1 ≤ L2 := one_le_logScale K (|z.im| + 2)
  have hL2_le : L2 ≤ 2 * L := logScale_add_two_le K z.im
  have hη_pos : 0 < η := div_pos hc_pos (logScale_pos K (|z.im| + 2))
  have hc_small : c ≤ 1 / 2000 := hc_le.trans (zfrConstant_le n)
  have hη_le : η ≤ 1 / 2000 := by
    have : c / L2 ≤ c := div_le_self hc_pos.le hL2_1
    linarith
  have hη4_ge : c / (8 * L) ≤ η / 4 := by
    dsimp only [η]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set σc : ℝ := max (1 + η / 2) z.re
  set z₀ : ℂ := (σc : ℂ) + z.im * I
  set r : ℝ := (3 / 2 : ℝ) * η
  have hσc_lo : 1 + η / 2 ≤ σc := le_max_left _ _
  have hσc_hi : σc ≤ 2 := max_le (by linarith) hre_hi
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := by dsimp only [r]; linarith
  have hball_nz : ∀ w ∈ ball z₀ r, entireDedekindZeta K w ≠ 0 := fun w hw ↦ by
    have hw_dist : ‖w - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
    have hw_re_diff : |w.re - σc| < r := by
      have := (Complex.abs_re_le_norm (w - z₀)).trans_lt hw_dist
      simpa [z₀] using this
    have hw_im_diff : |w.im - z.im| < r := by
      have := (Complex.abs_im_le_norm (w - z₀)).trans_lt hw_dist
      simpa [z₀] using this
    have hw_im : |w.im| ≤ |(|z.im| + 2)| := by
      have hnonneg : 0 ≤ |z.im| + 2 := by linarith [abs_nonneg z.im]
      rw [abs_of_nonneg hnonneg]
      have h1 : |w.im| ≤ |z.im| + |w.im - z.im| := by
        have h := abs_add_le (w.im - z.im) z.im
        rw [sub_add_cancel] at h
        linarith
      linarith
    have hLw : logScale K w.im ≤ L2 := logScale_mono_abs K hw_im
    have hη_w : η ≤ c / logScale K w.im := by
      dsimp only [η]
      exact div_le_div_of_nonneg_left hc_pos.le (logScale_pos K w.im) hLw
    have hw_re : 1 - c / logScale K w.im ≤ w.re := by
      have h1 : σc - r < w.re := by linarith [(abs_lt.mp hw_re_diff).1]
      dsimp only [r] at h1
      linarith
    exact entireDedekindZeta_ne_zero_of_noRealZeroIn hc_le hn hno hw_re
  have hcenter : (η / 2) * ((3 / η) ^ n)⁻¹ ≤ ‖entireDedekindZeta K z₀‖ := by
    have hz₀_re : z₀.re = σc := by simp [z₀]
    have hgt : 1 < z₀.re := by linarith
    have hσc1_pos : 0 < σc - 1 := by linarith
    have hge := norm_entireDedekindZeta_ge_of_one_lt_re (K := K) hgt
    rw [hz₀_re] at hge
    have h1 : 1 + 1 / (σc - 1) ≤ 3 / η := by
      have hinv : 1 / (σc - 1) ≤ 2 / η := by
        rw [div_le_div_iff₀ hσc1_pos hη_pos]
        linarith
      have h1le : (1 : ℝ) ≤ 1 / η := by
        rw [one_le_div hη_pos]
        linarith
      have hsum : 1 / η + 2 / η = 3 / η := by ring
      linarith
    have hpow : (1 + 1 / (σc - 1)) ^ Module.finrank ℚ K ≤ (3 / η) ^ n := by
      calc (1 + 1 / (σc - 1)) ^ Module.finrank ℚ K
          ≤ (3 / η) ^ Module.finrank ℚ K := pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ (3 / η) ^ n := pow_le_pow_right₀ (by rw [le_div_iff₀ hη_pos]; linarith) hn
    have hinv_pow : ((3 / η) ^ n)⁻¹ ≤ ((1 + 1 / (σc - 1)) ^ Module.finrank ℚ K)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    calc (η / 2) * ((3 / η) ^ n)⁻¹
        ≤ (σc - 1) * ((1 + 1 / (σc - 1)) ^ Module.finrank ℚ K)⁻¹ :=
          mul_le_mul (by linarith) hinv_pow (by positivity) hσc1_pos.le
      _ ≤ ‖entireDedekindZeta K z₀‖ := hge
  set M : ℝ := 2 * (3 : ℝ) ^ (3 * n + 1) * η⁻¹ ^ (n + 1) *
      (|(discr K : ℝ)| * (|z.im| + 3)) ^ (n + 1)
  have hM_bound : ∀ w ∈ ball z₀ r, ‖entireDedekindZeta K w‖ ≤ M * ‖entireDedekindZeta K z₀‖ := by
    intro w hw
    have hw_dist : ‖w - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
    have hw_re_diff : |w.re - σc| < r := by
      have := (Complex.abs_re_le_norm (w - z₀)).trans_lt hw_dist
      simpa [z₀] using this
    have hw_im_diff : |w.im - z.im| < r := by
      have := (Complex.abs_im_le_norm (w - z₀)).trans_lt hw_dist
      simpa [z₀] using this
    have hw_re_lo : -(1 / 2 : ℝ) ≤ w.re := by linarith [(abs_lt.mp hw_re_diff).1]
    have hw_re_abs : |w.re| ≤ 3 := by
      rw [abs_le]
      constructor <;> linarith [(abs_lt.mp hw_re_diff).1, (abs_lt.mp hw_re_diff).2]
    have hw_im_abs : |w.im| ≤ |z.im| + 2 := by
      have h1 : |w.im| ≤ |z.im| + |w.im - z.im| := by
        have h := abs_add_le (w.im - z.im) z.im
        rw [sub_add_cancel] at h
        linarith
      linarith
    have hw3 : ‖w‖ + 3 ≤ 3 * (|z.im| + 3) := by
      have := Complex.norm_le_abs_re_add_abs_im w
      linarith [abs_nonneg z.im]
    have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := one_le_abs_discr K
    have hDpow : |(discr K : ℝ)| ≤ |(discr K : ℝ)| ^ (n + 1) :=
      le_self_pow₀ hD1 (Nat.succ_ne_zero n)
    have h3pow : (3 : ℝ) ^ Module.finrank ℚ K ≤ (3 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hn
    have hw3_pow : (‖w‖ + 3) ^ (Module.finrank ℚ K + 1) ≤ (3 * (|z.im| + 3)) ^ (n + 1) := by
      calc (‖w‖ + 3) ^ (Module.finrank ℚ K + 1)
          ≤ (3 * (|z.im| + 3)) ^ (Module.finrank ℚ K + 1) :=
            pow_le_pow_left₀ (by positivity) hw3 _
        _ ≤ (3 * (|z.im| + 3)) ^ (n + 1) :=
            pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (Nat.add_le_add_right hn 1)
    have hupper : ‖entireDedekindZeta K w‖ ≤
        (3 : ℝ) ^ (2 * n + 1) * (|(discr K : ℝ)| * (|z.im| + 3)) ^ (n + 1) := by
      calc ‖entireDedekindZeta K w‖
          ≤ 3 ^ Module.finrank ℚ K * |(discr K : ℝ)| * (‖w‖ + 3) ^ (Module.finrank ℚ K + 1) :=
            norm_entireDedekindZeta_le_of_neg_half_le_re hw_re_lo
        _ ≤ 3 ^ n * |(discr K : ℝ)| ^ (n + 1) * (3 * (|z.im| + 3)) ^ (n + 1) := by gcongr
        _ = (3 : ℝ) ^ (2 * n + 1) * (|(discr K : ℝ)| * (|z.im| + 3)) ^ (n + 1) := by
            rw [mul_pow, mul_pow, show 2 * n + 1 = n + (n + 1) by omega, pow_add]
            ring
    have h1le : (1 : ℝ) ≤ (2 / η) * (3 / η) ^ n * ‖entireDedekindZeta K z₀‖ := by
      have hpos : (0 : ℝ) < (2 / η) * (3 / η) ^ n := by positivity
      have := mul_le_mul_of_nonneg_left hcenter hpos.le
      have hcancel : (2 / η) * (3 / η) ^ n * ((η / 2) * ((3 / η) ^ n)⁻¹) = 1 := by
        field_simp [hη_pos.ne']
      linarith
    have hMeq : (3 : ℝ) ^ (2 * n + 1) * (|(discr K : ℝ)| * (|z.im| + 3)) ^ (n + 1) *
        ((2 / η) * (3 / η) ^ n) = M := by
      dsimp only [M]
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, inv_pow,
        show 3 * n + 1 = (2 * n + 1) + n by omega, pow_add, pow_succ]
      ring
    calc ‖entireDedekindZeta K w‖
        ≤ (3 : ℝ) ^ (2 * n + 1) * (|(discr K : ℝ)| * (|z.im| + 3)) ^ (n + 1) := hupper
      _ ≤ (3 : ℝ) ^ (2 * n + 1) * (|(discr K : ℝ)| * (|z.im| + 3)) ^ (n + 1) *
            ((2 / η) * (3 / η) ^ n * ‖entireDedekindZeta K z₀‖) :=
          le_mul_of_one_le_right (by positivity) h1le
      _ = M * ‖entireDedekindZeta K z₀‖ := by rw [← mul_assoc, hMeq]
  have hz_dist : ‖z - z₀‖ ≤ r / 2 := by
    have hsub : z - z₀ = ((z.re - σc : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp only [r, σc]
    constructor
    · have : z.re - max (1 + η / 2) z.re ≥ -(3 / 4) * η := by
        rcases le_total (1 + η / 2) z.re with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      linarith
    · linarith [le_max_right (1 + η / 2) z.re]
  have hz_lt : ‖z - z₀‖ < r := lt_of_le_of_lt hz_dist (by linarith)
  have hBC := Complex.norm_logDeriv_le_of_forall_mem_ball_norm_le_mul
    ((differentiable_entireDedekindZeta (K := K)).differentiableOn) hball_nz hM_bound hz_lt
  have hpref : 4 * (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 ≤ 32 / c * L := by
    have h1 : 4 * (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 ≤ 4 * (r + r / 2) / (r - r / 2) ^ 2 := by
      have hpos : 0 < r - r / 2 := by linarith
      gcongr
    have h2 : 4 * (r + r / 2) / (r - r / 2) ^ 2 = 16 / η := by
      dsimp only [r]
      field_simp [hη_pos.ne']
      ring
    have h3 : 16 / η ≤ 32 / c * L := by
      dsimp only [η]
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hc_pos hc_pos]
      nlinarith
    linarith
  have hlogM_nonneg : 0 ≤ Real.log M := by
    have h1 : (1 : ℝ) ≤ η⁻¹ := (one_le_inv₀ hη_pos).mpr (by linarith)
    have h2 : (1 : ℝ) ≤ |(discr K : ℝ)| * (|z.im| + 3) :=
      le_trans (by norm_num) (three_le_discr_mul_add_three K z.im)
    have h3 : (1 : ℝ) ≤ 2 * (3 : ℝ) ^ (3 * n + 1) := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ (3 * n + 1) := one_le_pow₀ (by norm_num)
      linarith
    have h4 : (1 : ℝ) ≤ η⁻¹ ^ (n + 1) := one_le_pow₀ h1
    have h5 : (1 : ℝ) ≤ (|(discr K : ℝ)| * (|z.im| + 3)) ^ (n + 1) := one_le_pow₀ h2
    have hM1 : 1 ≤ M :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) h5
    exact Real.log_nonneg hM1
  have hlogM : Real.log M ≤ (9 * (n : ℝ) + 5 + ((n : ℝ) + 1) * (2 / c + 2)) * L := by
    have hpos3 : (0 : ℝ) < |(discr K : ℝ)| * (|z.im| + 3) :=
      lt_of_lt_of_le (by norm_num) (three_le_discr_mul_add_three K z.im)
    have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hη_inv : η⁻¹ ≤ (2 / c) * L := by
      have hEq : η⁻¹ = L2 / c := by
        dsimp only [η]
        rw [inv_div]
      rw [hEq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hL2_le hc_pos.le
    have hlog_ηinv : Real.log (η⁻¹) ≤ (2 / c + 1) * L := by
      have h1 : Real.log (η⁻¹) ≤ Real.log ((2 / c) * L) :=
        Real.log_le_log (inv_pos.mpr hη_pos) hη_inv
      have h2 : Real.log ((2 / c) * L) = Real.log (2 / c) + Real.log L :=
        Real.log_mul (by positivity) (by linarith)
      have h3 : Real.log (2 / c) ≤ 2 / c := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / c by positivity)]
      have h4 : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
      have h5 : (2 / c) * 1 ≤ (2 / c) * L :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      linarith
    dsimp only [M]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    change Real.log 2 + ((3 * n + 1 : ℕ) : ℝ) * Real.log 3 +
        ((n + 1 : ℕ) : ℝ) * Real.log (η⁻¹) + ((n + 1 : ℕ) : ℝ) * L ≤ _
    push_cast
    have hlog_const : Real.log 2 + (3 * (n : ℝ) + 1) * Real.log 3 ≤ (9 * (n : ℝ) + 5) * L := by
      have : Real.log 2 + (3 * (n : ℝ) + 1) * Real.log 3 ≤ 9 * (n : ℝ) + 5 := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      nlinarith [show (0 : ℝ) ≤ 9 * (n : ℝ) + 5 by positivity]
    have hlog_ηterm : ((n : ℝ) + 1) * Real.log (η⁻¹) ≤ ((n : ℝ) + 1) * ((2 / c + 1) * L) :=
      mul_le_mul_of_nonneg_left hlog_ηinv (by positivity)
    linarith
  calc ‖logDeriv (entireDedekindZeta K) z‖
      ≤ 4 * (r + ‖z - z₀‖) / (r - ‖z - z₀‖) ^ 2 * Real.log M := hBC
    _ ≤ (32 / c * L) * ((9 * (n : ℝ) + 5 + ((n : ℝ) + 1) * (2 / c + 2)) * L) :=
        mul_le_mul hpref hlogM hlogM_nonneg (by positivity)
    _ = logDerivConstantOf n c * L ^ 2 := by
        unfold logDerivConstantOf
        ring

/-- **Uniform logarithmic-derivative bound inside the Landau–Page zero-free region**:
If `[K : ℚ] ≤ n` and `NoExceptionalZero K n` holds, then for every `z : ℂ` with
`1 - zfrConstant n / (8 * logScale K z.im) ≤ z.re ≤ 2`,
`‖logDeriv (entireDedekindZeta K) z‖ ≤ logDerivConstant n * (logScale K z.im) ^ 2`. -/
theorem norm_logDeriv_entireDedekindZeta_le {n : ℕ} (hn : Module.finrank ℚ K ≤ n)
    (hno : NoExceptionalZero K n) {z : ℂ}
    (hre_lo : 1 - zfrConstant n / (8 * logScale K z.im) ≤ z.re) (hre_hi : z.re ≤ 2) :
    ‖logDeriv (entireDedekindZeta K) z‖ ≤ logDerivConstant n * (logScale K z.im) ^ 2 :=
  norm_logDeriv_entireDedekindZeta_le_of_noRealZeroIn (zfrConstant_pos n) le_rfl hn hno hre_lo hre_hi

/-- **Corollary at `z = 1` for arbitrary width `0 < c ≤ zfrConstant n`**. -/
theorem norm_logDeriv_entireDedekindZeta_one_le_of_noRealZeroIn {n : ℕ} {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ zfrConstant n)
    (hn : Module.finrank ℚ K ≤ n) (hno : NoRealZeroIn K c) :
    ‖logDeriv (entireDedekindZeta K) 1‖ ≤
      logDerivConstantOf n c * (Real.log (3 * |(discr K : ℝ)|)) ^ 2 := by
  have hpos : 0 ≤ c / (8 * logScale K 0) :=
    div_nonneg hc_pos.le (mul_nonneg (by norm_num) (logScale_pos K 0).le)
  have h := norm_logDeriv_entireDedekindZeta_le_of_noRealZeroIn (K := K) hc_pos hc_le hn hno
    (z := 1) (by simp; linarith) (by norm_num)
  simpa [logScale_zero] using h

/-- **Corollary at `z = 1`**:
If `[K : ℚ] ≤ n` and `NoExceptionalZero K n` holds, then
`‖logDeriv (entireDedekindZeta K) 1‖ ≤ logDerivConstant n * (Real.log (3 * |discr K|)) ^ 2`. -/
theorem norm_logDeriv_entireDedekindZeta_one_le {n : ℕ} (hn : Module.finrank ℚ K ≤ n)
    (hno : NoExceptionalZero K n) :
    ‖logDeriv (entireDedekindZeta K) 1‖ ≤
      logDerivConstant n * (Real.log (3 * |(discr K : ℝ)|)) ^ 2 :=
  norm_logDeriv_entireDedekindZeta_one_le_of_noRealZeroIn (zfrConstant_pos n) le_rfl hn hno

end Bounds

end Lib.EffectivePIT
