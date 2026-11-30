module

public import New.Reduction.Data.HeckeZeroFree
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# `L-a2`: Quantitative Borel–Carathéodory Near-1 Lower Bound

Given a finite-order quadratic Hecke character `χ` on `K` (`χ ^ 2 = 1`) whose regularized
`L`-function `regularLHecke χ` has no zero in the disc `‖z - 1‖ ≤ r_zf` and whose conductor norm
satisfies `N(χ.conductor) ≤ exp B_cond`, we combine `New.General.exists_norm_regularLHecke_le_sq` with
`Complex.borelCaratheodory` on the disc `ball (1 + 1/(4 l₀)) (1/(2 l₀))` to prove:
* `lower_bound_regularLHecke_of_zeroFree`: `∀ z, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularLHecke χ z‖`
  with `l = l₀ ^ 26` (`C = 26`, polynomial in `1/r_zf + B_cond`, hence polynomial in `log Q_lev`
  when `r_zf = c / log Q_lev` and `B_cond = [K : ℚ] * log Q_lev`).
* `norm_logDeriv_entireLHecke_le_of_zeroFree`: immediate dispatch to
  `New.General.exists_norm_logDeriv_entireLHecke_le` at this explicit `l`, and also for arbitrary
  `l' ≥ l₀ ^ 26`.
* `exists_zeroFreeRadius_of_sq_eq_one`: fixed `K`-only radius for fixed quadratic characters (`1`, `ψ₂`).
-/

@[expose] public section

noncomputable section

open Complex Real Filter Topology Metric NumberField IsDedekindDomain
  GroundTheory.Global
open scoped NumberField

namespace New.General.SplitPrimeCount

/-- Helper: `1 / (l₀ ^ 2) ≤ ‖regularLHecke χ z₀‖` at `z₀ = 1 + 1 / (4 * l₀)` when `χ ^ 2 = 1`,
`10 ^ 10 ≤ l₀`, and `5 * C_K ≤ l₀`. -/
private lemma inv_sq_le_norm_regularLHecke_base {K : Type} [Field K] [NumberField K]
    (C_K l₀ : ℝ) (hCK : 1 ≤ C_K) (hl₀_10 : 10 ^ 10 ≤ l₀) (hl₀_CK : 5 * C_K ≤ l₀)
    (hC_K : ∀ (ψ : HeckeCharacter K) {s : ℂ} {A : ℝ},
      0 < A → 1 + 1 / A ≤ s.re → ‖ψ.LFunction s‖ ≤ C_K * (1 + A))
    {χ : HeckeCharacter K} (hsq : χ ^ 2 = 1) :
    1 / l₀ ^ 2 ≤ ‖New.General.regularLHecke χ ((1 + 1 / (4 * l₀) : ℝ) : ℂ)‖ := by
  have hl₀_pos : 0 < l₀ := by linarith
  have hl₀_1 : 1 ≤ l₀ := by linarith
  let z₀ : ℂ := ((1 + 1 / (4 * l₀) : ℝ) : ℂ)
  have hz₀_re : z₀.re = 1 + 1 / (4 * l₀) := rfl
  have hz₀_gt1 : 1 < z₀.re := by rw [hz₀_re]; linarith [show 0 < 1 / (4 * l₀) by positivity]
  have hζ_le : ‖(1 : HeckeCharacter K).LFunction z₀‖ ≤ l₀ ^ 2 := by
    have h1 := hC_K 1 (A := 4 * l₀) (by positivity) (by rw [hz₀_re])
    calc ‖(1 : HeckeCharacter K).LFunction z₀‖
        ≤ C_K * (1 + 4 * l₀) := h1
      _ ≤ C_K * (5 * l₀) := by nlinarith
      _ = (5 * C_K) * l₀ := by ring
      _ ≤ l₀ * l₀ := mul_le_mul_of_nonneg_right hl₀_CK hl₀_pos.le
      _ = l₀ ^ 2 := (sq l₀).symm
  have hprod : 1 ≤ ‖(1 : HeckeCharacter K).LFunction z₀.re‖ ^ 3 *
      ‖χ.LFunction z₀‖ ^ 4 * ‖(χ ^ 2).LFunction z₀‖ := by
    simpa [z₀, hz₀_re] using New.General.norm_LFunction_product_ge_one χ hz₀_gt1 0
  have hz₀_eq_re : (z₀.re : ℂ) = z₀ := rfl
  rw [hz₀_eq_re, hsq] at hprod
  by_cases hχ1 : χ = 1
  · subst hχ1
    have h8 : 1 ≤ ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 8 := by
      calc 1 ≤ ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 3 *
              ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 4 *
              ‖(1 : HeckeCharacter K).LFunction z₀‖ := hprod
        _ = ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 8 := by ring
    have hζ_ge1' : 1 ≤ ‖(1 : HeckeCharacter K).LFunction z₀‖ := by
      by_contra hlt
      push Not at hlt
      have : ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 8 < 1 :=
        pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
      linarith
    have hreg := New.General.regularLHecke_eq (χ := (1 : HeckeCharacter K)) hz₀_gt1
    rw [ite_eq_left rfl] at hreg
    have hnum : ‖z₀ - 1‖ = 1 / (4 * l₀) := by
      have hsub : z₀ - 1 = ((1 / (4 * l₀) : ℝ) : ℂ) := by dsimp only [z₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hden : ‖z₀ + 2‖ ≤ 4 := by
      have hadd : z₀ + 2 = ((3 + 1 / (4 * l₀) : ℝ) : ℂ) := by dsimp only [z₀]; push_cast; ring
      rw [hadd, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [show 0 < 1 / (4 * l₀) by positivity])]
      have hinv : 1 / (4 * l₀) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hden_pos : 0 < ‖z₀ + 2‖ := by
      have hadd : z₀ + 2 = ((3 + 1 / (4 * l₀) : ℝ) : ℂ) := by dsimp only [z₀]; push_cast; ring
      rw [hadd, Complex.norm_real, Real.norm_eq_abs]
      positivity
    have h16 : 16 * l₀ ≤ l₀ ^ 2 := by nlinarith
    calc 1 / l₀ ^ 2 ≤ 1 / (16 * l₀) :=
          one_div_le_one_div_of_le (by positivity) h16
      _ = 1 * ((1 / (4 * l₀)) / 4) := by ring
      _ ≤ ‖(1 : HeckeCharacter K).LFunction z₀‖ * (‖z₀ - 1‖ / ‖z₀ + 2‖) := by
          rw [hnum]
          exact mul_le_mul hζ_ge1' (div_le_div_of_nonneg_left (by positivity) hden_pos hden)
            (by positivity) (by positivity)
      _ = ‖New.General.regularLHecke 1 z₀‖ := by rw [hreg, norm_mul, norm_div]
  · have hreg := New.General.regularLHecke_eq (χ := χ) hz₀_gt1
    rw [ite_eq_right hχ1, mul_one] at hreg
    have h4 : 1 ≤ (l₀ ^ 2 * ‖New.General.regularLHecke χ z₀‖) ^ 4 := by
      calc 1 ≤ ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 4 * ‖χ.LFunction z₀‖ ^ 4 := by
              linarith [show ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 3 *
                ‖χ.LFunction z₀‖ ^ 4 * ‖(1 : HeckeCharacter K).LFunction z₀‖ =
                ‖(1 : HeckeCharacter K).LFunction z₀‖ ^ 4 * ‖χ.LFunction z₀‖ ^ 4 by ring]
        _ ≤ (l₀ ^ 2) ^ 4 * ‖χ.LFunction z₀‖ ^ 4 := by gcongr
        _ = (l₀ ^ 2 * ‖New.General.regularLHecke χ z₀‖) ^ 4 := by rw [hreg]; ring
    have hmul_ge : 1 ≤ l₀ ^ 2 * ‖New.General.regularLHecke χ z₀‖ := by
      by_contra hlt
      push Not at hlt
      have : (l₀ ^ 2 * ‖New.General.regularLHecke χ z₀‖) ^ 4 < 1 :=
        pow_lt_one₀ (by positivity) hlt (by norm_num)
      linarith
    exact (div_le_iff₀' (by positivity)).mpr hmul_ge

/-- **`L-a2` (Quantitative Borel–Carathéodory lower bound near `s = 1`)**:
There exists `M_K ≥ 10 ^ 10` depending only on `K` such that for any finite-order quadratic Hecke
character `χ` (`χ ^ 2 = 1`), if `regularLHecke χ` has no zero on `‖z - 1‖ ≤ r_zf` (`0 < r_zf ≤ 1`),
`Ideal.absNorm χ.conductor ≤ exp B_cond`, and `l₀ ≥ max M_K (max (1 / r_zf) B_cond)`, then
setting `l := l₀ ^ 26` gives `∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularLHecke χ z‖` (and hence
the same holds for every `l' ≥ l₀ ^ 26`).

When `r_zf = c / log Q_lev` and `B_cond = [K : ℚ] * log Q_lev`, `l₀ ≍ log Q_lev`, so `l = O_K((log Q_lev)^26)`. -/
theorem exists_lower_bound_regularLHecke_of_zeroFree (K : Type) [Field K] [NumberField K] :
    ∃ M_K : ℝ, 10 ^ 10 ≤ M_K ∧
      ∀ (χ : HeckeCharacter K), New.General.IsFiniteOrderHecke χ → χ ^ 2 = 1 →
        ∀ {r_zf B_cond l₀ : ℝ}, 0 < r_zf → r_zf ≤ 1 →
          (∀ z : ℂ, ‖z - 1‖ ≤ r_zf → New.General.regularLHecke χ z ≠ 0) →
          (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp B_cond →
          max M_K (max (1 / r_zf) B_cond) ≤ l₀ →
          ∀ (l : ℝ), l₀ ^ 26 ≤ l →
          ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖New.General.regularLHecke χ z‖ := by
  obtain ⟨L₀, hL₀_10, hsq_bound⟩ := New.General.exists_norm_regularLHecke_le_sq K
  obtain ⟨C_K, hC_K1, hC_K⟩ := New.General.exists_norm_LFunction_le_const_mul K
  obtain ⟨L₁, hL₁_10, _⟩ := New.General.exists_norm_logDeriv_entireLHecke_le K
  let M_K := max L₁ (max L₀ (5 * C_K))
  have hMK_10 : 10 ^ 10 ≤ M_K := hL₁_10.trans (le_max_left _ _)
  refine ⟨M_K, hMK_10, fun χ hχ hχ_sq {r_zf B_cond l₀} hr_pos hr_le1 h_zf hcond hl₀ l hl z hz ↦ ?_⟩
  have hL₁_le : L₁ ≤ l₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hl₀
  have hL₀_le : L₀ ≤ l₀ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hl₀
  have hCK_le : 5 * C_K ≤ l₀ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hl₀
  have hr_le_l₀ : 1 / r_zf ≤ l₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hl₀
  have hB_le_l₀ : B_cond ≤ l₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hl₀
  have hl₀_10 : 10 ^ 10 ≤ l₀ := hL₁_10.trans hL₁_le
  have hl₀_pos : 0 < l₀ := by linarith
  have hl₀_gt1 : 1 < l₀ := by linarith
  have hcond_l₀ : (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp l₀ :=
    hcond.trans (Real.exp_le_exp.mpr hB_le_l₀)
  let R : ℝ := 1 / (2 * l₀)
  have hR_pos : 0 < R := by positivity
  let z₀ : ℂ := ((1 + 1 / (4 * l₀) : ℝ) : ℂ)
  have hball_info : ∀ w ∈ Metric.ball z₀ R,
      ‖w - 1‖ ≤ r_zf ∧ -2 < w.re ∧ New.General.regularLHecke χ w ≠ 0 ∧
      ‖New.General.regularLHecke χ w‖ ≤ l₀ ^ 2 := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hz₀_dist : ‖z₀ - 1‖ = 1 / (4 * l₀) := by
      have hsub : z₀ - 1 = ((1 / (4 * l₀) : ℝ) : ℂ) := by dsimp only [z₀]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hw1 : ‖w - 1‖ ≤ 1 / l₀ := by
      calc ‖w - 1‖ ≤ ‖w - z₀‖ + ‖z₀ - 1‖ := norm_sub_le_norm_sub_add_norm_sub w z₀ 1
        _ ≤ R + 1 / (4 * l₀) := add_le_add hw.le hz₀_dist.le
        _ = 3 / (4 * l₀) := by dsimp only [R]; ring
        _ ≤ 1 / l₀ := by
            have : (3 : ℝ) / 4 ≤ 1 := by norm_num
            rw [show (3 : ℝ) / (4 * l₀) = (3 / 4) * (1 / l₀) by ring]
            exact mul_le_of_le_one_left (by positivity) this
    have hw_zf : ‖w - 1‖ ≤ r_zf := hw1.trans ((one_div_le hl₀_pos hr_pos).mpr hr_le_l₀)
    have hw_re : 1 - 1 / l₀ ≤ w.re := by
      have hre : |1 - w.re| ≤ ‖(1 : ℂ) - w‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (1 - w)
      rw [norm_sub_rev] at hre
      linarith [(abs_le.mp (hre.trans hw1)).2]
    have hw_re2 : -2 < w.re := by
      have : 1 / l₀ ≤ 1 := by rw [div_le_one hl₀_pos]; linarith
      linarith
    have hw_norm : ‖w‖ ≤ 3 * Real.exp l₀ := by
      have h1e : 1 + 1 / l₀ ≤ 2 := by
        have : 1 / l₀ ≤ 1 := by rw [div_le_one hl₀_pos]; linarith
        linarith
      have h2e : (2 : ℝ) ≤ 3 * Real.exp l₀ := by
        have hexp1 : 1 ≤ Real.exp l₀ := Real.one_le_exp hl₀_pos.le
        linarith
      calc ‖w‖ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (w - 1) 1
        _ ≤ 1 / l₀ + 1 := by simpa using add_le_add_right hw1 1
        _ ≤ 3 * Real.exp l₀ := by linarith
    refine ⟨hw_zf, hw_re2, h_zf w hw_zf, hsq_bound χ hχ hL₀_le hcond_l₀ hw_re hw_norm⟩
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR_pos
  have hz₀_ne : New.General.regularLHecke χ z₀ ≠ 0 := (hball_info z₀ hz₀_mem).2.2.1
  have hz₀_low : 1 / l₀ ^ 2 ≤ ‖New.General.regularLHecke χ z₀‖ :=
    inv_sq_le_norm_regularLHecke_base C_K l₀ hC_K1 hl₀_10 hCK_le hC_K hχ_sq
  -- Construct holomorphic logarithm `H` of `w ↦ regularLHecke χ (z₀ + w) / regularLHecke χ z₀`
  -- on `ball 0 R`.
  let B : ℂ → ℂ := fun u ↦ New.General.regularLHecke χ (z₀ + u) / New.General.regularLHecke χ z₀
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 R) := by
    intro u hu
    have hu' : z₀ + u ∈ Metric.ball z₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    exact ((New.General.differentiableAt_regularLHecke hχ (hball_info _ hu').2.1).comp u
      (differentiableAt_const z₀ |>.add differentiableAt_id)).div_const _ |>.differentiableWithinAt
  have hB_ne : 0 ∉ B '' Metric.ball (0 : ℂ) R := by
    rintro ⟨u, hu, h0⟩
    exact div_ne_zero (hball_info _ (by simpa [Metric.mem_ball, dist_eq_norm] using hu)).2.2.1
      hz₀_ne h0
  obtain ⟨L, hLd, hL⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp (U := Metric.ball (0 : ℂ) R)
    ((convex_ball 0 R).isSimplyConnected ⟨0, Metric.mem_ball_self hR_pos⟩) Metric.isOpen_ball
    hB_diff hB_ne
  let H : ℂ → ℂ := fun u ↦ L u - L 0
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 R) := hLd.sub_const _
  have hH0 : H 0 = 0 := sub_self _
  have hH_exp : ∀ u ∈ Metric.ball (0 : ℂ) R,
      Complex.exp (H u) = New.General.regularLHecke χ (z₀ + u) / New.General.regularLHecke χ z₀ := by
    intro u hu
    have h₁ := hL hu
    have h₂ := hL (Metric.mem_ball_self hR_pos)
    simp only [Function.comp_apply] at h₁ h₂
    simp [H, Complex.exp_sub, h₁, h₂, B, div_self hz₀_ne]
  let M_re : ℝ := 4 * Real.log l₀
  have hM_pos : 0 < M_re := mul_pos (by norm_num) (Real.log_pos hl₀_gt1)
  have hH_re : Set.MapsTo H (Metric.ball 0 R) {w : ℂ | w.re ≤ M_re} := by
    intro u hu
    have hu' : z₀ + u ∈ Metric.ball z₀ R := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hup := (hball_info _ hu').2.2.2
    have hdiv_le : ‖New.General.regularLHecke χ (z₀ + u) / New.General.regularLHecke χ z₀‖ ≤ l₀ ^ 4 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz₀_ne)]
      calc ‖New.General.regularLHecke χ (z₀ + u)‖ ≤ l₀ ^ 2 := hup
        _ = l₀ ^ 4 * (1 / l₀ ^ 2) := by field_simp [hl₀_pos.ne']
        _ ≤ l₀ ^ 4 * ‖New.General.regularLHecke χ z₀‖ :=
            mul_le_mul_of_nonneg_left hz₀_low (by positivity)
    have hM_eq : M_re = Real.log (l₀ ^ 4) := by
      rw [Real.log_pow]; dsimp only [M_re]; push_cast; rfl
    rw [Set.mem_ofPred_eq, hM_eq, Real.le_log_iff_exp_le (by positivity), ← Complex.norm_exp,
      hH_exp u hu]
    exact hdiv_le
  -- Bound `‖z - 1‖ ≤ 1 / (8 * l₀)` from `‖z - 1‖ ≤ 1 / l` and `l ≥ l₀ ^ 26`.
  have h8_le_l : 8 * l₀ ≤ l := by
    have h8_le_l₀ : 8 ≤ l₀ := by linarith
    have h26 : l₀ ^ 26 = l₀ * l₀ * l₀ ^ 24 := by ring
    have hl24 : 1 ≤ l₀ ^ 24 := one_le_pow₀ hl₀_gt1.le
    calc 8 * l₀ ≤ l₀ * l₀ := mul_le_mul_of_nonneg_right h8_le_l₀ hl₀_pos.le
      _ ≤ l₀ * l₀ * l₀ ^ 24 := le_mul_of_one_le_right (by positivity) hl24
      _ = l₀ ^ 26 := h26.symm
      _ ≤ l := hl
  have hz_8 : ‖z - 1‖ ≤ 1 / (8 * l₀) :=
    hz.trans (one_div_le_one_div_of_le (by positivity) h8_le_l)
  let u : ℂ := z - z₀
  have hz₀_dist : ‖1 - z₀‖ = 1 / (4 * l₀) := by
    have hsub : 1 - z₀ = ((-(1 / (4 * l₀)) : ℝ) : ℂ) := by dsimp only [z₀]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  have hu_le : ‖u‖ ≤ 3 / 4 * R := by
    calc ‖u‖ = ‖z - z₀‖ := rfl
      _ ≤ ‖z - 1‖ + ‖1 - z₀‖ := norm_sub_le_norm_sub_add_norm_sub z 1 z₀
      _ ≤ 1 / (8 * l₀) + 1 / (4 * l₀) := add_le_add hz_8 hz₀_dist.le
      _ = 3 / 4 * R := by dsimp only [R]; ring
  have hu_ball : u ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu_le.trans_lt (by linarith)
  have hbc := Complex.borelCaratheodory hM_pos hH_diff hH_re hR_pos hu_ball
  have hR_sub : R / 4 ≤ R - ‖u‖ := by linarith
  have hbc_num : ‖H u‖ ≤ 24 * Real.log l₀ := by
    calc ‖H u‖ ≤ 2 * M_re * ‖u‖ / (R - ‖u‖) + ‖H 0‖ * (R + ‖u‖) / (R - ‖u‖) := hbc
      _ = 2 * M_re * ‖u‖ / (R - ‖u‖) := by rw [hH0, norm_zero, zero_mul, zero_div, add_zero]
      _ ≤ 2 * M_re * (3 / 4 * R) / (R / 4) := by
          gcongr
      _ = 24 * Real.log l₀ := by
          dsimp only [M_re]
          field_simp [hR_pos.ne']
          ring
  have hre_lower : -(24 * Real.log l₀) ≤ (H u).re := by
    have hre_abs : |(H u).re| ≤ 24 * Real.log l₀ := (Complex.abs_re_le_norm _).trans hbc_num
    linarith [(abs_le.mp hre_abs).1]
  have hexp_lower : 1 / l₀ ^ 24 ≤ Real.exp (H u).re := by
    have hlog : -(24 * Real.log l₀) = Real.log (1 / l₀ ^ 24) := by
      rw [one_div, Real.log_inv, Real.log_pow]
      push_cast; ring
    rw [hlog] at hre_lower
    exact (Real.log_le_iff_le_exp (by positivity)).mp hre_lower
  have hz_eq : z₀ + u = z := by dsimp only [u]; ring
  have hnorm_exp : ‖New.General.regularLHecke χ z‖ / ‖New.General.regularLHecke χ z₀‖ = Real.exp (H u).re := by
    rw [← norm_div, ← hz_eq, ← hH_exp u hu_ball, Complex.norm_exp]
  have hl26_le : l₀ ^ 26 ≤ l := hl
  calc 1 / l ≤ 1 / l₀ ^ 26 := one_div_le_one_div_of_le (by positivity) hl26_le
    _ = (1 / l₀ ^ 2) * (1 / l₀ ^ 24) := by ring
    _ ≤ ‖New.General.regularLHecke χ z₀‖ * Real.exp (H u).re := by
        exact mul_le_mul hz₀_low hexp_lower (by positivity) (norm_nonneg _)
    _ = ‖New.General.regularLHecke χ z‖ := by
        rw [← hnorm_exp, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₀_ne)]

/-- **Combined `L-a2` + `New.General.exists_norm_logDeriv_entireLHecke_le` wrapper:**
From a zero-free disc `‖z - 1‖ ≤ r_zf` for `regularLHecke χ` (needed only when `χ ^ 2 = 1`)
and conductor bound `N(χ.conductor) ≤ exp B_cond`, every `l ≥ l₀ ^ 26` with
`l₀ ≥ max M_K (max (1 / r_zf) B_cond)` satisfies both the `1 / l` near-1 lower bound and the
uniform zero-free + `logDeriv` bound `‖(L'/L)(s, χ)‖ ≤ 2 * l ^ 25` on
`Re s ≥ 1 - 1 / l ^ 25`, `‖s‖ ≤ exp l`. -/
theorem exists_norm_logDeriv_entireLHecke_le_of_zeroFree (K : Type) [Field K] [NumberField K] :
    ∃ M_K : ℝ, 10 ^ 10 ≤ M_K ∧
      ∀ (χ : HeckeCharacter K), New.General.IsFiniteOrderHecke χ →
        ∀ {r_zf B_cond l₀ : ℝ}, 0 < r_zf → r_zf ≤ 1 →
          (χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ r_zf → New.General.regularLHecke χ z ≠ 0) →
          (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp B_cond →
          max M_K (max (1 / r_zf) B_cond) ≤ l₀ →
          ∀ {l : ℝ}, l₀ ^ 26 ≤ l →
          (χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖New.General.regularLHecke χ z‖) ∧
          (∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
            New.General.entireLHecke χ s ≠ 0 ∧ ‖logDeriv (New.General.entireLHecke χ) s‖ ≤ 2 * l ^ 25) := by
  obtain ⟨M₁, hM₁_10, hlow⟩ := exists_lower_bound_regularLHecke_of_zeroFree K
  obtain ⟨L₁, hL₁_10, hZFR⟩ := New.General.exists_norm_logDeriv_entireLHecke_le K
  let M_K := max M₁ L₁
  refine ⟨M_K, hM₁_10.trans (le_max_left _ _),
    fun χ hχ {r_zf B_cond l₀} hr_pos hr_le1 h_zf hcond hl₀ {l} hl ↦ ?_⟩
  have hl₀_M₁ : max M₁ (max (1 / r_zf) B_cond) ≤ l₀ := by
    have h1 : M₁ ≤ M_K := le_max_left _ _
    have h2 : M_K ≤ l₀ := (le_max_left _ _).trans hl₀
    exact max_le (h1.trans h2) ((le_max_right _ _).trans hl₀)
  have hl₀_10 : 10 ^ 10 ≤ l₀ := hM₁_10.trans ((le_max_left _ _).trans hl₀_M₁)
  have hl₀_ge1 : 1 ≤ l₀ := by linarith
  have hl₀_le_l : l₀ ≤ l := (le_self_pow₀ hl₀_ge1 (by norm_num : 26 ≠ 0)).trans hl
  have hnear : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖New.General.regularLHecke χ z‖ :=
    fun hsq ↦ hlow χ hχ hsq hr_pos hr_le1 (h_zf hsq) hcond hl₀_M₁ l hl
  have hL₁_le_l : L₁ ≤ l :=
    ((le_max_right M₁ L₁).trans ((le_max_left _ _).trans hl₀)).trans hl₀_le_l
  have hB_le_l : B_cond ≤ l :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hl₀).trans hl₀_le_l
  have hcond_l : (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp l :=
    hcond.trans (Real.exp_le_exp.mpr hB_le_l)
  exact ⟨hnear, fun s hre hnorm ↦ hZFR χ hχ hL₁_le_l hcond_l hnear hre hnorm⟩

/-- Any fixed quadratic Hecke character `χ ^ 2 = 1` automatically has a fixed `K, χ`-only
zero-free disc `‖z - 1‖ ≤ r_zf` for `regularLHecke χ` (`r_zf ∈ (0, 1]`). Used for `1` and `ψ₂`. -/
theorem exists_zeroFreeRadius_of_sq_eq_one {K : Type} [Field K] [NumberField K]
    {χ : HeckeCharacter K} (hχ : New.General.IsFiniteOrderHecke χ) (hsq : χ ^ 2 = 1) :
    ∃ r_zf : ℝ, 0 < r_zf ∧ r_zf ≤ 1 ∧
      ∀ z : ℂ, ‖z - 1‖ ≤ r_zf → New.General.regularLHecke χ z ≠ 0 := by
  have hne1 : New.General.entireLHecke χ 1 ≠ 0 := New.General.entireLHecke_one_ne_zero_of_sq_eq_one hsq
  have hreg_ne1 : New.General.regularLHecke χ 1 ≠ 0 := by
    unfold New.General.regularLHecke
    split_ifs
    · exact div_ne_zero hne1 (by norm_num)
    · simpa using hne1
  have hcont : ContinuousAt (New.General.regularLHecke χ) 1 :=
    (New.General.differentiableAt_regularLHecke hχ (by norm_num)).continuousAt
  have h_ev : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), New.General.regularLHecke χ z ≠ 0 :=
    hcont.eventually_ne hreg_ne1
  rw [Metric.eventually_nhds_iff] at h_ev
  obtain ⟨ε, hε_pos, hε⟩ := h_ev
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε_pos) one_pos, min_le_right _ _, fun z hz ↦ ?_⟩
  apply hε
  rw [Complex.dist_eq]
  exact hz.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos))

end New.General.SplitPrimeCount
