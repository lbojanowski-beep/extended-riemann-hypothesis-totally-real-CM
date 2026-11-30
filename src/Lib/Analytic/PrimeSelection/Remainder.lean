module

public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Twisted prime remainders

For a real arithmetic function `c` (in the application `c n = a_H(n) χ_{-d}(n)`, the coefficients
of `-L'_{H,d}/L_{H,d}`), we define

* `New.General.twistPsi c t = ∑_{n ≤ t} c n`,
* `New.General.partialSum c z = ∑_{1 ≤ n ≤ z} c n (1/n - 1/z)`,
* `New.General.twistConst c = lim_{z → ∞} partialSum c z` (this is `-L'/L(1)`),
* `New.General.twistRem c z = partialSum c z - twistConst c`, the remainder `S_{H,d}(z)`.

Abel summation gives `partialSum c y = ∫₁^y Ψ(t) t⁻² dt` (`partialSum_eq_integral`). From a
de la Vallée Poussin bound `|Ψ(t)| ≤ C t exp(-a √(log t))` for `t ≥ T` we deduce that the limit
exists and that `|twistRem c z| ≤ (384 C / a⁴) exp(-(a/2) √(log z))` for `z ≥ T`
(`abs_twistRem_le`). With the Chebyshev bound `|c n| ≤ g Λ(n)` this also gives
`|twistConst c| ≤ 7 g log T + 384 C / a⁴` (`abs_twistConst_le`).
-/

@[expose] public section

open Finset Filter Real MeasureTheory ArithmeticFunction
open scoped Topology

noncomputable section

namespace New.General

variable (c : ℕ → ℝ)

/-- The summatory function `Ψ(t) = ∑_{0 ≤ n ≤ t} c n`. -/
def twistPsi (t : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊t⌋₊, c n

/-- The weighted partial sum `∑_{1 ≤ n ≤ z} c n (1/n - 1/z)`. -/
def partialSum (z : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊z⌋₊, c n * (1 / (n : ℝ) - 1 / z)

/-- The limit `lim_{z → ∞} partialSum c z`; for `c` the coefficients of `-L'/L` this is
`-L'/L(1)`. -/
def twistConst : ℝ := limUnder atTop (partialSum c)

/-- The remainder `S(z) = partialSum c z - twistConst c`. For `c n = a_H(n) χ_{-d}(n)` this is
`∑_n a_H(n) χ(n) (1/n - 1/z)₊ + L'_{H,d}/L_{H,d}(1)`. -/
def twistRem (z : ℝ) : ℝ := partialSum c z - twistConst c

/-- The constant `384 C / a⁴` in the tail bound. -/
def tailConst (C a : ℝ) : ℝ := C * 384 / a ^ 4

variable {c}

lemma sum_Icc_zero_eq_sum_Icc_one {f : ℕ → ℝ} (hf : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Icc 0 N, f n = ∑ n ∈ Icc 1 N, f n := by
  refine (sum_subset (Icc_subset_Icc_left zero_le_one) fun n hn hn' ↦ ?_).symm
  have : n = 0 := by simp only [mem_Icc] at hn hn'; omega
  rw [this, hf]

/-- **Abel summation.** If `c 0 = 0` then `partialSum c y = ∫₁^y Ψ(t) t⁻² dt` for `y ≥ 1`. -/
theorem partialSum_eq_integral (hc0 : c 0 = 0) {y : ℝ} (hy : 1 ≤ y) :
    partialSum c y = ∫ t in (1 : ℝ)..y, twistPsi c t / t ^ 2 := by
  have h_sq_ne (t : ℝ) (ht : t ∈ Set.Icc 1 y) : t ^ 2 ≠ 0 := by positivity [ht.1]
  have h_abel : ∑ n ∈ Icc 0 ⌊y⌋₊, c n / n =
      (∑ n ∈ Icc 0 ⌊y⌋₊, c n) / y + ∫ t in Set.Ioc 1 y, (∑ n ∈ Icc 0 ⌊t⌋₊, c n) / t ^ 2 := by
    have h_int : IntegrableOn (deriv fun t : ℝ ↦ t⁻¹) (Set.Icc 1 y) := by
      rw [deriv_inv']
      exact ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption))
    simpa only [deriv_inv', neg_mul, integral_neg, sub_neg_eq_add, ← div_eq_inv_mul] using
      sum_mul_eq_sub_integral_mul₀ c hc0 y
        (fun t ht ↦ differentiableAt_inv (by positivity [ht.1])) h_int
  have h1 : ∑ n ∈ Icc 0 ⌊y⌋₊, c n / n = ∑ n ∈ Icc 1 ⌊y⌋₊, c n / n :=
    sum_Icc_zero_eq_sum_Icc_one (f := fun n ↦ c n / n) (by simp [hc0]) _
  have h2 : ∑ n ∈ Icc 0 ⌊y⌋₊, c n = ∑ n ∈ Icc 1 ⌊y⌋₊, c n := sum_Icc_zero_eq_sum_Icc_one hc0 _
  rw [intervalIntegral.integral_of_le hy]
  unfold twistPsi
  rw [← sub_eq_iff_eq_add'.mpr h_abel, h1, h2, partialSum]
  simp only [mul_sub, sum_sub_distrib, ← sum_div, mul_one_div]

/-- `Ψ(t) t⁻²` is integrable on `[1, w]`. -/
lemma intervalIntegrable_twistPsi_div_sq {w : ℝ} (hw : 1 ≤ w) {z : ℝ} (hz : 1 ≤ z) :
    IntervalIntegrable (fun t ↦ twistPsi c t / t ^ 2) volume z w := by
  have key : ∀ {u v : ℝ}, 1 ≤ u → u ≤ v →
      IntervalIntegrable (fun t ↦ twistPsi c t / t ^ 2) volume u v := by
    intro u v hu huv
    have h_ne (t : ℝ) (ht : t ∈ Set.Icc u v) : t ^ 2 ≠ 0 := by positivity [hu.trans ht.1]
    have h : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹ * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) (Set.Icc u v) :=
      integrableOn_mul_sum_Icc c (zero_le_one.trans hu)
        (ContinuousOn.integrableOn_Icc (by fun_prop (disch := assumption)))
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    exact h.congr (.of_forall fun t ↦ by simp [twistPsi, div_eq_inv_mul])
  rcases le_total z w with h | h
  · exact key hz h
  · exact (key hw h).symm

/-- The difference of partial sums is the integral of `Ψ(t) t⁻²`. -/
lemma partialSum_sub_eq_integral (hc0 : c 0 = 0) {z w : ℝ} (hz : 1 ≤ z) (hzw : z ≤ w) :
    partialSum c w - partialSum c z = ∫ t in z..w, twistPsi c t / t ^ 2 := by
  rw [partialSum_eq_integral hc0 (hz.trans hzw), partialSum_eq_integral hc0 hz,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_twistPsi_div_sq (hz.trans hzw) le_rfl)
      (intervalIntegrable_twistPsi_div_sq hz le_rfl)]

/-- `exp(-a √u) ≤ exp(-(a/2) √v) · 384 / (a⁴ u²)` for `0 < v ≤ u`, `a > 0`. -/
lemma exp_neg_mul_sqrt_le {a u v : ℝ} (ha : 0 < a) (hv : 0 < v) (hvu : v ≤ u) :
    exp (-a * √u) ≤ exp (-(a / 2) * √v) * (384 / (a ^ 4 * u ^ 2)) := by
  have hu : 0 < u := hv.trans_le hvu
  have hsu : 0 < √u := Real.sqrt_pos.mpr hu
  have hsvu : √v ≤ √u := Real.sqrt_le_sqrt hvu
  have h1 : exp (-(a / 2) * √u) ≤ exp (-(a / 2) * √v) :=
    exp_le_exp.mpr (by nlinarith)
  have h2 : exp (-(a / 2) * √u) ≤ 384 / (a ^ 4 * u ^ 2) := by
    have hx : 0 ≤ a / 2 * √u := by positivity
    have hf := Real.pow_div_factorial_le_exp _ hx 4
    have h4 : (a / 2 * √u) ^ 4 / (Nat.factorial 4 : ℝ) = a ^ 4 * u ^ 2 / 384 := by
      have hsq : √u ^ 2 = u := Real.sq_sqrt hu.le
      have : (a / 2 * √u) ^ 4 = a ^ 4 * (√u ^ 2) ^ 2 / 16 := by ring
      rw [this, hsq]; norm_num [Nat.factorial]; ring
    rw [h4] at hf
    have hpos : 0 < a ^ 4 * u ^ 2 / 384 := by positivity
    rw [show -(a / 2) * √u = -(a / 2 * √u) by ring, exp_neg]
    calc (exp (a / 2 * √u))⁻¹ ≤ (a ^ 4 * u ^ 2 / 384)⁻¹ := inv_anti₀ hpos hf
      _ = 384 / (a ^ 4 * u ^ 2) := by rw [inv_div]
  calc exp (-a * √u) = exp (-(a / 2) * √u) * exp (-(a / 2) * √u) := by
        rw [← exp_add]; ring_nf
    _ ≤ exp (-(a / 2) * √v) * (384 / (a ^ 4 * u ^ 2)) :=
        mul_le_mul h1 h2 (exp_pos _).le (exp_pos _).le

/-- **Tail bound.** Suppose `c 0 = 0` and `|Ψ(t)| ≤ C t exp(-a √(log t))` for `t ≥ T`, where
`a > 0` and `T ≥ e`. Then `|partialSum c w - partialSum c z| ≤ (384 C / a⁴) exp(-(a/2) √(log z))`
for `T ≤ z ≤ w`. -/
theorem abs_partialSum_sub_le (hc0 : c 0 = 0) {C a T : ℝ} (ha : 0 < a) (hT : exp 1 ≤ T)
    (hΨ : ∀ t, T ≤ t → |twistPsi c t| ≤ C * t * exp (-a * √(Real.log t))) {z w : ℝ}
    (hz : T ≤ z) (hzw : z ≤ w) :
    |partialSum c w - partialSum c z| ≤ tailConst C a * exp (-(a / 2) * √(Real.log z)) := by
  have hT1 : 1 ≤ T := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogT : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith)).mpr hT
  have hz1 : 1 ≤ z := hT1.trans hz
  have hlogz : 1 ≤ Real.log z := hlogT.trans (Real.log_le_log (by linarith) hz)
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hΨ T le_rfl)
    have hpos : 0 < T * exp (-a * √(Real.log T)) := by positivity
    nlinarith
  set E := exp (-(a / 2) * √(Real.log z)) with hE
  set G : ℝ → ℝ := fun t ↦ C * E * 384 / a ^ 4 * ((Real.log t ^ 2)⁻¹ * t⁻¹) with hG
  have hpt : ∀ t, z ≤ t → ‖twistPsi c t / t ^ 2‖ ≤ G t := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hlogt : Real.log z ≤ Real.log t := Real.log_le_log (by linarith) ht
    have hlt : 0 < Real.log t := by linarith
    have hb := exp_neg_mul_sqrt_le ha (by linarith : 0 < Real.log z) hlogt
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
    calc |twistPsi c t| / t ^ 2 ≤ C * t * exp (-a * √(Real.log t)) / t ^ 2 :=
          div_le_div_of_nonneg_right (hΨ t (hz.trans ht)) (by positivity)
      _ = C * exp (-a * √(Real.log t)) * t⁻¹ := by field_simp
      _ ≤ C * (E * (384 / (a ^ 4 * Real.log t ^ 2))) * t⁻¹ := by gcongr
      _ = G t := by simp only [hG]; field_simp
  -- `G` has antiderivative `-(C E 384 / a⁴) / log t`.
  have hderiv : ∀ t ∈ Set.uIcc z w, HasDerivAt (fun t ↦ -(C * E * 384 / a ^ 4) * (Real.log t)⁻¹)
      (G t) t := by
    intro t ht
    rw [Set.uIcc_of_le hzw] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := by
      have : Real.log z ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      linarith
    have h1 := ((Real.hasDerivAt_log ht0.ne').inv hlt).const_mul (-(C * E * 384 / a ^ 4))
    convert h1 using 1
    simp only [hG]; field_simp
  have hGcont : ContinuousOn G (Set.uIcc z w) := by
    rw [Set.uIcc_of_le hzw]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : Real.log t ≠ 0 := by
      have : Real.log z ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      linarith
    exact (continuousAt_const.mul (((Real.continuousAt_log ht0.ne').pow 2).inv₀ (pow_ne_zero 2 hlt)
      |>.mul (continuousAt_inv₀ ht0.ne'))).continuousWithinAt
  have hGint : IntervalIntegrable G volume z w := hGcont.intervalIntegrable
  have hint : ∫ t in z..w, G t = C * E * 384 / a ^ 4 * ((Real.log z)⁻¹ - (Real.log w)⁻¹) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hGint]
    ring
  rw [partialSum_sub_eq_integral hc0 hz1 hzw, ← Real.norm_eq_abs]
  have hlogw : 0 < Real.log w := by
    have : Real.log z ≤ Real.log w := Real.log_le_log (by linarith) hzw
    linarith
  calc ‖∫ t in z..w, twistPsi c t / t ^ 2‖ ≤ ∫ t in z..w, G t :=
        intervalIntegral.norm_integral_le_of_norm_le hzw
          (.of_forall fun t ht ↦ hpt t ht.1.le) hGint
    _ = C * E * 384 / a ^ 4 * ((Real.log z)⁻¹ - (Real.log w)⁻¹) := hint
    _ ≤ C * E * 384 / a ^ 4 * 1 := by
        gcongr
        have h1 : (Real.log z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogz
        have h2 : 0 ≤ (Real.log w)⁻¹ := inv_nonneg.mpr hlogw.le
        linarith
    _ = tailConst C a * E := by unfold tailConst; ring

/-- Under the hypotheses of `abs_partialSum_sub_le`, `partialSum c z → twistConst c`. -/
theorem tendsto_partialSum (hc0 : c 0 = 0) {C a T : ℝ} (ha : 0 < a) (hT : exp 1 ≤ T)
    (hΨ : ∀ t, T ≤ t → |twistPsi c t| ≤ C * t * exp (-a * √(Real.log t))) :
    Tendsto (partialSum c) atTop (𝓝 (twistConst c)) := by
  have hdecay : Tendsto (fun z ↦ tailConst C a * exp (-(a / 2) * √(Real.log z))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z ↦ √(Real.log z)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun z ↦ -(a / 2) * √(Real.log z)) atTop atBot :=
      h1.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (tailConst C a)
  have hcauchy : CauchySeq (partialSum c) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdecay) ε hε
    refine ⟨max N T, fun n hn ↦ ?_⟩
    have hNT : T ≤ max N T := le_max_right _ _
    rw [Real.dist_eq]
    refine (abs_partialSum_sub_le hc0 ha hT hΨ hNT hn).trans_lt ?_
    have := hN (max N T) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- **Far-cutoff remainder decay.** Under the hypotheses of `abs_partialSum_sub_le`,
`|twistRem c z| ≤ (384 C / a⁴) exp(-(a/2) √(log z))` for `z ≥ T`. -/
theorem abs_twistRem_le (hc0 : c 0 = 0) {C a T : ℝ} (ha : 0 < a) (hT : exp 1 ≤ T)
    (hΨ : ∀ t, T ≤ t → |twistPsi c t| ≤ C * t * exp (-a * √(Real.log t))) {z : ℝ}
    (hz : T ≤ z) :
    |twistRem c z| ≤ tailConst C a * exp (-(a / 2) * √(Real.log z)) := by
  have hlim := tendsto_partialSum hc0 ha hT hΨ
  have h : Tendsto (fun w ↦ |partialSum c w - partialSum c z|) atTop
      (𝓝 |twistConst c - partialSum c z|) := (hlim.sub_const _).abs
  rw [twistRem, abs_sub_comm]
  exact le_of_tendsto h ((eventually_ge_atTop z).mono fun w hw ↦
    abs_partialSum_sub_le hc0 ha hT hΨ hz hw)

/-- **Chebyshev bound for `Ψ`.** If `|c n| ≤ g Λ(n)` then `|Ψ(t)| ≤ 7 g t` for `t ≥ 0`. -/
lemma abs_twistPsi_le {g : ℝ} (hc : ∀ n, |c n| ≤ g * Λ n) {t : ℝ} (ht : 0 ≤ t) :
    |twistPsi c t| ≤ 7 * g * t := by
  have hψ : ∑ n ∈ Icc 0 ⌊t⌋₊, Λ n ≤ 7 * t :=
    calc ∑ n ∈ Icc 0 ⌊t⌋₊, Λ n = Chebyshev.psi t := (Chebyshev.psi_eq_sum_Icc t).symm
      _ ≤ (Real.log 4 + 4) * t := Chebyshev.psi_le_const_mul_self ht
      _ ≤ 7 * t := by
          gcongr
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
          linarith
  have hg : 0 ≤ g := by
    have h := (abs_nonneg _).trans (hc 2)
    have hΛ : 0 < Λ 2 := by
      rw [vonMangoldt_apply_prime Nat.prime_two]; exact Real.log_pos (by norm_num)
    nlinarith
  calc |twistPsi c t| ≤ ∑ n ∈ Icc 0 ⌊t⌋₊, |c n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 0 ⌊t⌋₊, g * Λ n := sum_le_sum fun n _ ↦ hc n
    _ = g * ∑ n ∈ Icc 0 ⌊t⌋₊, Λ n := (mul_sum _ _ _).symm
    _ ≤ g * (7 * t) := mul_le_mul_of_nonneg_left hψ hg
    _ = 7 * g * t := by ring

/-- If `c 0 = 0` and `|c n| ≤ g Λ(n)` then `|partialSum c y| ≤ 7 g log y` for `y ≥ 1`. -/
theorem abs_partialSum_le (hc0 : c 0 = 0) {g : ℝ} (hc : ∀ n, |c n| ≤ g * Λ n) {y : ℝ}
    (hy : 1 ≤ y) : |partialSum c y| ≤ 7 * g * Real.log y := by
  rw [partialSum_eq_integral hc0 hy, ← Real.norm_eq_abs]
  have hpt : ∀ t, 1 ≤ t → ‖twistPsi c t / t ^ 2‖ ≤ 7 * g * (1 / t) := by
    intro t ht
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2)]
    calc |twistPsi c t| / t ^ 2 ≤ 7 * g * t / t ^ 2 :=
          div_le_div_of_nonneg_right (abs_twistPsi_le hc ht0.le) (by positivity)
      _ = 7 * g * (1 / t) := by field_simp
  have hint : IntervalIntegrable (fun t : ℝ ↦ 7 * g * (1 / t)) volume 1 y := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [Set.uIcc_of_le hy]
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    exact (continuousAt_const.mul (continuousAt_const.div continuousAt_id ht0.ne')).continuousWithinAt
  calc ‖∫ t in (1 : ℝ)..y, twistPsi c t / t ^ 2‖ ≤ ∫ t in (1 : ℝ)..y, 7 * g * (1 / t) :=
        intervalIntegral.norm_integral_le_of_norm_le hy
          (.of_forall fun t ht ↦ hpt t ht.1.le) hint
    _ = 7 * g * Real.log y := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos one_pos (by linarith),
          div_one]

/-- **Logarithmic-derivative constant bound.** If `c 0 = 0`, `|c n| ≤ g Λ(n)` and
`|Ψ(t)| ≤ C t exp(-a √(log t))` for
`t ≥ T ≥ e`, then `|twistConst c| ≤ 7 g log T + 384 C / a⁴`. -/
theorem abs_twistConst_le (hc0 : c 0 = 0) {g : ℝ} (hc : ∀ n, |c n| ≤ g * Λ n) {C a T : ℝ}
    (ha : 0 < a) (hT : exp 1 ≤ T)
    (hΨ : ∀ t, T ≤ t → |twistPsi c t| ≤ C * t * exp (-a * √(Real.log t))) :
    |twistConst c| ≤ 7 * g * Real.log T + tailConst C a := by
  have hT1 : 1 ≤ T := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogT : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith)).mpr hT
  have h1 := abs_twistRem_le hc0 ha hT hΨ le_rfl
  have h2 := abs_partialSum_le hc0 hc hT1
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hΨ T le_rfl)
    have hpos : 0 < T * exp (-a * √(Real.log T)) := by positivity
    nlinarith
  have hE : exp (-(a / 2) * √(Real.log T)) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ √(Real.log T) := Real.sqrt_nonneg _
    nlinarith
  have htc : 0 ≤ tailConst C a := by unfold tailConst; positivity
  have h3 : tailConst C a * exp (-(a / 2) * √(Real.log T)) ≤ tailConst C a :=
    mul_le_of_le_one_right htc hE
  rw [twistRem] at h1
  calc |twistConst c| = |partialSum c T - (partialSum c T - twistConst c)| := by ring_nf
    _ ≤ |partialSum c T| + |partialSum c T - twistConst c| := abs_sub _ _
    _ ≤ 7 * g * Real.log T + tailConst C a := by linarith

end New.General
