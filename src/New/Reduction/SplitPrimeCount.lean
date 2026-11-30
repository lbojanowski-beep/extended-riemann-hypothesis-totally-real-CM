module

public import New.Reduction.SplitPrimeCount.Classification
public import New.Reduction.SplitPrimeCount.LowerBound
public import New.Reduction.SplitPrimeCount.DyadicCount
public import New.Reduction.SplitPrimeCount.LFunctionBridge

/-!
# Effective dyadic split-prime count `(12)` without fixed-field Siegel–Walfisz

This module combines the three components of the effective dyadic split-prime count:

* **`L-a1`** (`New.Reduction.SplitPrimeCount.Classification`):
  `sq_eq_one_alpogeDirichletBaseChange_classification` classifies every quadratic Hecke character
  `χ = alpogeDirichletBaseChange K ξ` (`ξ mod Q_lev`, `Q_lev = (d * q₀ ^ (s + 6)) ^ 2`) into
  `{1, ψ₂, χ_d, ψ₂ * χ_d}`, where `ψ₂ = fixedQuadraticHecke K q₀` is independent of `d, s`.
* **`L-a2`** (`New.Reduction.SplitPrimeCount.LowerBound`):
  `exists_norm_logDeriv_entireLHecke_le_of_zeroFree` turns a disc zero-free hypothesis
  `regularLHecke χ z ≠ 0` on `‖z - 1‖ ≤ r_zf` into the `1 / l` near-1 lower bound and
  polynomial `logDeriv` region bound required by `New.General.exists_norm_logDeriv_entireLHecke_le`.
* **`L-a3`** (`New.Reduction.SplitPrimeCount.DyadicCount`):
  `eventually_card_splitCompletely_modEq_one_dyadic_ge_of_zeroFree` and the unified wrapper
  `eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev` give
  `#{p ∈ (Y, 2Y] : p.Prime ∧ IsSplitCompletely K p ∧ p ≡ 1 [MOD Q_lev]} ≥ (1 / (32 [K:ℚ])) * Y / (Q_lev * log Y)`
  for all `Q_lev ≤ (Real.log Y) ^ A₀`, assuming only nonvanishing on `‖z - 1‖ ≤ c / (Real.log Q_lev)^α`
  for the two `d`-dependent quadratic twists `χ_d` and `ψ₂ * χ_d`.
-/

@[expose] public section

noncomputable section

open Complex Real Filter Topology NumberField
open scoped NumberField Topology BigOperators Classical

namespace New.General.SplitPrimeCount

/-- **Effective dyadic split-prime count:**
For a finite Galois extension `K / ℚ` containing `ℚ(ζ_{q₀})` with `16 ∣ q₀` and
`K ∩ ℚ(ζ_m) ≤ ℚ(ζ_{q₀})` (`q₀ ∣ m`), fix any exponent `A₀ : ℝ` and zero-free disc parameters
`c_zf > 0`, `α : ℕ` (typically `α = 1`, radius `c_zf / Real.log Q_lev`). For all sufficiently
large `Y`, for EVERY odd prime `d ∤ q₀` and `s : ℕ`, setting `Q_lev = (d * q₀ ^ (s + 6)) ^ 2`,
if `Q_lev ≤ (Real.log Y) ^ A₀` and the two quadratic twists `χ_d = chiKHecke K d` and
`ψ₂ * χ_d = fixedQuadraticHecke K q₀ * chiKHecke K d` satisfy `regularLHecke χ z ≠ 0` on
`‖z - 1‖ ≤ c_zf / (1 + Real.log Q_lev) ^ α`, then
`#{p ∈ (Y, 2Y] : p.Prime ∧ IsSplitCompletely K p ∧ p ≡ 1 [MOD Q_lev]} ≥ (1 / (32 [K:ℚ])) * Y / (Q_lev * log Y)`
(and likewise the sharper `kerBaseChangeCard / (32 [K:ℚ] * φ(Q_lev)) * Y / log Y` bound). -/
theorem eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (q₀ : ℕ) [NeZero q₀] (hq16 : 16 ∣ q₀)
    (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hK_inter : ∀ m : ℕ, m ≠ 0 → q₀ ∣ m → K ⊓ New.General.cycloField_ℂ m ≤ New.General.cycloField_ℂ q₀)
    (A₀ c_zf : ℝ) (hc_zf : 0 < c_zf) (α : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (d : ℕ) [Fact d.Prime], Odd d → ¬ d ∣ q₀ → ∀ s : ℕ,
      let Q_lev := (d * q₀ ^ (s + 6)) ^ 2
      (Q_lev : ℝ) ≤ (Real.log Y) ^ A₀ →
      (∀ z : ℂ, ‖z - 1‖ ≤ c_zf / (1 + Real.log Q_lev) ^ α →
        New.General.regularLHecke (chiKHecke K d) z ≠ 0 ∧
        New.General.regularLHecke (fixedQuadraticHecke K q₀ * chiKHecke K d) z ≠ 0) →
      (kerBaseChangeCard (↥K) Q_lev : ℝ) /
          (32 * (Module.finrank ℚ (↥K) : ℝ) * (Q_lev.totient : ℝ)) * (Y / Real.log Y) ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely (↥K) p ∧ p ≡ 1 [MOD Q_lev])).card : ℝ) ∧
      1 / (32 * (Module.finrank ℚ (↥K) : ℝ)) * (Y / (Q_lev * Real.log Y)) ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely (↥K) p ∧ p ≡ 1 [MOD Q_lev])).card : ℝ) := by
  have hq2 : 2 ∣ q₀ := dvd_trans (by norm_num : 2 ∣ 16) hq16
  obtain ⟨r₁, hr₁_pos, -, hr₁_zf⟩ := exists_zeroFreeRadius_of_sq_eq_one
    (K := ↥K) (New.General.isFiniteOrderHecke_one) (one_pow 2)
  have hψ₂_fin : New.General.IsFiniteOrderHecke (fixedQuadraticHecke (↥K) q₀) :=
    New.General.isFiniteOrderHecke_alpogeDirichletBaseChange (↥K) (fixedQuadraticModChar q₀)
  have hψ₂_sq : fixedQuadraticHecke K q₀ ^ 2 = 1 :=
    fixedQuadraticHecke_sq_eq_one K hq2 hC_le_K
  obtain ⟨r₂, hr₂_pos, -, hr₂_zf⟩ := exists_zeroFreeRadius_of_sq_eq_one (K := ↥K) hψ₂_fin hψ₂_sq
  let C_zf : ℝ := max (1 / r₁) (max (1 / r₂) (1 / c_zf))
  have hC_zf : 0 < C_zf := lt_of_lt_of_le (one_div_pos.mpr hr₁_pos) (le_max_left _ _)
  filter_upwards [eventually_card_splitCompletely_modEq_one_dyadic_ge_of_zeroFree
      (↥K) A₀ C_zf hC_zf α] with Y hY d hd hd_odd hd_ndvd s Q_lev hQ_bound h_d_zf
  have hq₀_pos : 0 < q₀ := NeZero.pos q₀
  have hd_pos : 0 < d := hd.out.pos
  have : NeZero Q_lev := ⟨pow_ne_zero 2 (mul_ne_zero hd_pos.ne' (pow_ne_zero _ hq₀_pos.ne'))⟩
  have hQ_ge1 : (1 : ℝ) ≤ Q_lev := by exact_mod_cast NeZero.pos Q_lev
  have hlog_nn : 0 ≤ Real.log Q_lev := Real.log_nonneg hQ_ge1
  have h1_log_ge1 : (1 : ℝ) ≤ (1 + Real.log Q_lev) ^ α := one_le_pow₀ (by linarith)
  have h_inv_le_r₁ : (C_zf * (1 + Real.log Q_lev) ^ α)⁻¹ ≤ r₁ := by
    have hr1_le : 1 / r₁ ≤ C_zf * (1 + Real.log Q_lev) ^ α :=
      (le_max_left _ _).trans (le_mul_of_one_le_right hC_zf.le h1_log_ge1)
    have h1 := one_div_le_one_div_of_le (one_div_pos.mpr hr₁_pos) hr1_le
    simpa [one_div] using h1
  have h_inv_le_r₂ : (C_zf * (1 + Real.log Q_lev) ^ α)⁻¹ ≤ r₂ := by
    have hr2_le : 1 / r₂ ≤ C_zf * (1 + Real.log Q_lev) ^ α :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans
        (le_mul_of_one_le_right hC_zf.le h1_log_ge1)
    have h1 := one_div_le_one_div_of_le (one_div_pos.mpr hr₂_pos) hr2_le
    simpa [one_div] using h1
  have h_inv_le_czf : (C_zf * (1 + Real.log Q_lev) ^ α)⁻¹ ≤
      c_zf / (1 + Real.log Q_lev) ^ α := by
    have hc_le : 1 / c_zf ≤ C_zf := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1c : 1 ≤ C_zf * c_zf := by
      have h := mul_le_mul_of_nonneg_right hc_le hc_zf.le
      rwa [one_div_mul_cancel hc_zf.ne'] at h
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * (1 + Real.log Q_lev) ^ α ≤ (C_zf * c_zf) * (1 + Real.log Q_lev) ^ α :=
          mul_le_mul_of_nonneg_right h1c (by positivity)
      _ = c_zf * (C_zf * (1 + Real.log Q_lev) ^ α) := by ring
  refine hY Q_lev hQ_bound fun χ hχ_sq z hz ↦ ?_
  rcases sq_eq_one_alpogeDirichletBaseChange_classification K q₀ hq16 hC_le_K hK_inter
      d hd_odd hd_ndvd s χ hχ_sq with h1 | h2 | h3 | h4
  · rw [h1]; exact hr₁_zf z (hz.trans h_inv_le_r₁)
  · rw [h2]; exact hr₂_zf z (hz.trans h_inv_le_r₂)
  · rw [h3]; exact (h_d_zf z (hz.trans h_inv_le_czf)).1
  · rw [h4]; exact (h_d_zf z (hz.trans h_inv_le_czf)).2

/-- Specialization of `eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev` to the
clean `c_zf / Real.log Q_lev` zero-free radius (`α = 1`). -/
theorem eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev_log
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (q₀ : ℕ) [NeZero q₀] (hq16 : 16 ∣ q₀)
    (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hK_inter : ∀ m : ℕ, m ≠ 0 → q₀ ∣ m → K ⊓ New.General.cycloField_ℂ m ≤ New.General.cycloField_ℂ q₀)
    (A₀ c_zf : ℝ) (hc_zf : 0 < c_zf) :
    ∀ᶠ Y : ℝ in atTop, ∀ (d : ℕ) [Fact d.Prime], Odd d → ¬ d ∣ q₀ → ∀ s : ℕ,
      let Q_lev := (d * q₀ ^ (s + 6)) ^ 2
      (Q_lev : ℝ) ≤ (Real.log Y) ^ A₀ →
      (∀ z : ℂ, ‖z - 1‖ ≤ c_zf / Real.log Q_lev →
        New.General.regularLHecke (chiKHecke K d) z ≠ 0 ∧
        New.General.regularLHecke (fixedQuadraticHecke K q₀ * chiKHecke K d) z ≠ 0) →
      (kerBaseChangeCard (↥K) Q_lev : ℝ) /
          (32 * (Module.finrank ℚ (↥K) : ℝ) * (Q_lev.totient : ℝ)) * (Y / Real.log Y) ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely (↥K) p ∧ p ≡ 1 [MOD Q_lev])).card : ℝ) ∧
      1 / (32 * (Module.finrank ℚ (↥K) : ℝ)) * (Y / (Q_lev * Real.log Y)) ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely (↥K) p ∧ p ≡ 1 [MOD Q_lev])).card : ℝ) := by
  filter_upwards [eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev
      K q₀ hq16 hC_le_K hK_inter A₀ c_zf hc_zf 1]
    with Y hY d hd hd_odd hd_ndvd s Q_lev hQ_bound h_d_zf
  refine hY d hd_odd hd_ndvd s hQ_bound fun z hz ↦ h_d_zf z (hz.trans ?_)
  have hQ_ge2 : (2 : ℝ) ≤ Q_lev := by
    have hd_ge2 : 2 ≤ d := hd.out.two_le
    have h_nat : 2 ≤ Q_lev := by
      dsimp only [Q_lev]
      have h1 : 2 ≤ d * q₀ ^ (s + 6) :=
        (Nat.le_mul_of_pos_right d (pow_pos (NeZero.pos q₀) _)).trans' hd_ge2
      exact h1.trans (Nat.le_self_pow (by norm_num) _)
    exact_mod_cast h_nat
  have hlog_pos : 0 < Real.log Q_lev := Real.log_pos (by linarith)
  rw [pow_one]
  exact div_le_div_of_nonneg_left hc_zf.le hlog_pos (by linarith)

end New.General.SplitPrimeCount
