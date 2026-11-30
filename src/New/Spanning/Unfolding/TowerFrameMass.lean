module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Rat.Cast.OfScientific
public import New.Spanning.Bessel.TowerFillingData
import Lib.SiegelWeil.OneVector.SiegelClassSum

/-!
# Masses of spheres and of frames

For the data `D : New.Tower.Data P` and an infinite place `v`, the file defines the sphere
mass `sph_l = (2 π)^l / (rd^(l - 1/2) (l - 1)!)` (using `D.rootDisc`, keeping the product ratio
with `mass D.E l` exact with zero `μ`-drift) and `frameMass v = N^k sph_{k+1} ⋯ sph_r`, bounds the
product of `frameMass v` over infinite places against `mass D.E D.k / mass D.E D.r`, and matches
`(∏ fr_v) c_G^f |disc E|^(ϱ/2)` with `siegelConst * N^(2kf) * vol(Ô)^(ϱ + 1 + 2ϱ(ϱ + k))`.
-/

@[expose] public section

noncomputable section

namespace New.Tower.Data

open Finset Real _root_.New.Tower.Filling _root_.New.Shape NumberField

variable {P : Parameters} (D : Data P)

/-- Logarithm of `N^k / (N^k - 1)` is at most `2 / N`. -/
lemma log_pow_div_pow_sub_one_le : log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ (2 / D.N : ℝ) := by
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have N_le_pow : D.N ≤ D.N ^ D.k := Nat.le_self_pow D.k_pos.ne' D.N
  have pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 :=
    sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne')
  calc _ ≤ (D.N ^ D.k : ℝ) / (D.N ^ D.k - 1) - 1 := log_le_sub_one_of_pos (by positivity)
    _ = 1 / (D.N ^ D.k - 1) := by field
    _ ≤ 2 / D.N := by
      field_simp
      norm_cast
      lia

/-- The `r - k` errors `2 / 2 ^ ϱ` (`ϱ = m / 2 - 1`) of the mass formula add up to at most
`log (1 + b⁻⁹) - 2 f · 2/N`. -/
lemma sum_two_div_two_pow_le_log_sub :
    ∑ _i ∈ Ico D.k D.r, (2 / 2 ^ (D.m / 2 - 1) : ℝ) ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  have : D.HasLogLower ((2 : ℝ) ^ (D.m / 2 - 1)) (20 * D.logB) := D.hasLogLower_two_pow_half_m
  have h_diff_le : ((D.r - D.k : ℝ)) * (2 / 2 ^ (D.m / 2 - 1)) + 2 * (D.f * (2 / D.N)) ≤
      D.r * (2 / 2 ^ (D.m / 2 - 1)) + 2 * (D.f * (2 / D.N)) := by
    have hk_pos : (0 : ℝ) ≤ D.k := Nat.cast_nonneg _
    have h_sub : (D.r : ℝ) - D.k ≤ D.r := sub_le_self _ hk_pos
    gcongr
  have hb1 : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have h0 : 0 ≤ D.b⁻¹ ^ 9 := by positivity
  have h9 : D.b⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb1)
  have h_half : D.b⁻¹ ^ 9 / 2 ≤ 2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith
  have h_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hb_exp : D.b ≤ Real.exp D.logB := (le_abs_self D.b).trans (D.hasLogUpper_iff.1 inferInstance)
  have : D.HasLogLower (D.b⁻¹ ^ 9 / 2) (-9 * D.logB - 1) := by
    refine D.hasLogLower_iff.2 ?_
    have hb_pow : D.b ^ 9 ≤ Real.exp (9 * D.logB) := by
      calc D.b ^ 9 ≤ Real.exp D.logB ^ 9 := pow_le_pow_left₀ (by positivity) hb_exp 9
        _ = Real.exp (9 * D.logB) := by rw [← Real.exp_natCast_mul]; norm_num
    rw [show (-9 * D.logB - 1 : ℝ) = -(9 * D.logB) - 1 by ring, Real.exp_sub, Real.exp_neg,
      inv_pow]
    calc (Real.exp (9 * D.logB))⁻¹ / Real.exp 1
        ≤ (D.b ^ 9)⁻¹ / Real.exp 1 := by gcongr
      _ ≤ (D.b ^ 9)⁻¹ / 2 := div_le_div_of_nonneg_left (by positivity) two_pos h_two
  have h_bound : (D.r : ℝ) * (2 / 2 ^ (D.m / 2 - 1)) + 2 * (D.f * (2 / D.N)) ≤
      D.b⁻¹ ^ 9 / 2 := D.le_of_hasLogBound
  have h_error_budget := h_diff_le.trans (h_bound.trans h_half)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub D.k_le_r]
  linarith [le_log_one_add_of_nonneg (x := D.b⁻¹ ^ 9) (by positivity)]

/-- Sum over `k ≤ i < r` of differences between `log (mass_{i+1} / mass_i)` and the main term. -/
lemma abs_sum_log_mass_ratio_sub_le [WeilData D.E] :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  have : D.HasLogLower ((2 : ℝ) ^ (D.m / 2 - 1)) (20 * D.logB) := D.hasLogLower_two_pow_half_m
  have h_places : 8 * D.f ≤ 2 ^ (D.m / 2 - 1) := D.nat_le_of_hasLogBound
  have h_rank : 4 * (D.m / 2 - 1) + 12 ≤ D.k := by
    have h_m_le : 4 * D.m + 12 ≤ D.k := D.nat_le_of_hasLogBound
    omega
  refine (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum fun i hi ↦ abs_log_mass_ratio_sub_le D.E i (D.m / 2 - 1) h_places
      (le_trans h_rank (mem_Ico.mp hi).1)).trans
      D.sum_two_div_two_pow_le_log_sub

/-- Unit sphere mass `(2π)^l / (rd^(l - 1/2) (l - 1)!)` (`rd = D.rootDisc`), matching
the geometric average of `|ϖ|_v` in `FrameMass` with exact `A^0` cancellation. -/
def unitSphereMass (l : ℕ) (v : D.Φ) : ℝ :=
  let _ := v
  (2 * π) ^ l / (D.rootDisc ^ (l - 1 / 2 : ℝ) * (l - 1).factorial)

/-- `fr_v = N ^ k sph_{k+1} ⋯ sph_r` at `v`. -/
def frameMass (v : D.Φ) : ℝ :=
  D.N ^ D.k * ∏ i ∈ Ico D.k D.r, D.unitSphereMass (i + 1) v

lemma unitSphereMass_pos (l : ℕ) (v : D.Φ) : 0 < D.unitSphereMass l v := by
  have hrd_pos : 0 < D.rootDisc := rootDiscr_pos D.E
  unfold unitSphereMass
  positivity

lemma frameMass_pos (v : D.Φ) : 0 < D.frameMass v :=
  mul_pos (pow_pos (mod_cast D.N_prime.pos) _) (prod_pos fun _ _ ↦ D.unitSphereMass_pos _ v)

lemma r_eq_k_add_two_mul_half_m_add_one : D.r = D.k + (2 * (D.m / 2 - 1) + 1) := by
  have hm_even := Nat.even_iff.1 D.m_even
  have hm2 : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  have h1 : 2 * (D.m / 2 - 1) + 2 = D.m := by omega
  have h2 := D.r_add_one
  omega

lemma cast_card_Ico_k_r : ((Ico D.k D.r).card : ℝ) = 2 * (D.m / 2 - 1 : ℕ) + 1 := by
  have h := D.r_eq_k_add_two_mul_half_m_add_one
  have : (Ico D.k D.r).card = 2 * (D.m / 2 - 1) + 1 := by rw [Nat.card_Ico]; omega
  exact_mod_cast this

/-- `log (∏_v sph_{i+1}) = -f ((i + 1/2) log rd + log i! - (i + 1) log 2π)`. -/
lemma log_prod_unitSphereMass (i : ℕ) :
    log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) =
      -(D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))) := by
  have hrd_pos : 0 < D.rootDisc := rootDiscr_pos D.E
  simp only [unitSphereMass, prod_const, card_univ, Nat.add_sub_cancel]
  rw [log_pow, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_rpow hrd_pos]
  push_cast
  ring

/-- For `i ≥ k`, `|log (∏_v sph_{i+1}) - log (mass_i / mass_{i+1})| ≤ 2 / 2 ^ ϱ`. -/
lemma abs_log_prod_unitSphereMass_sub_le [WeilData D.E] {i : ℕ} (hi : D.k ≤ i) :
    |log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) - (log (mass D.E i) - log (mass D.E (i + 1)))| ≤
      2 / 2 ^ (D.m / 2 - 1) := by
  have : D.HasLogLower ((2 : ℝ) ^ (D.m / 2 - 1)) (20 * D.logB) := D.hasLogLower_two_pow_half_m
  have h_places : 8 * D.f ≤ 2 ^ (D.m / 2 - 1) := D.nat_le_of_hasLogBound
  have h_rank : 4 * (D.m / 2 - 1) + 12 ≤ D.k := by
    have h_m_le : 4 * D.m + 12 ≤ D.k := D.nat_le_of_hasLogBound
    omega
  rw [log_prod_unitSphereMass, ← neg_sub (log (mass D.E (i + 1))), neg_sub_neg]
  exact abs_log_mass_ratio_sub_le D.E i (D.m / 2 - 1) h_places (h_rank.trans hi)

lemma prod_unitSphereMass_pos (l : ℕ) : 0 < ∏ v : D.Φ, D.unitSphereMass l v :=
  prod_pos fun v _ ↦ D.unitSphereMass_pos l v

lemma prod_prod_unitSphereMass_pos :
    0 < ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v :=
  prod_pos fun i _ ↦ D.prod_unitSphereMass_pos (i + 1)

lemma prod_frameMass_eq_mul_prod :
    ∏ v : D.Φ, D.frameMass v =
      (D.N ^ D.k) ^ D.f * ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v := by
  simp only [frameMass, prod_mul_distrib, prod_const, card_univ]
  rw [prod_comm]

/-- Product bound `(∏_v fr_v) mass_r (N^k / (N^k - 1))^(2f) ≤ (1 + b⁻⁹) N^(kf) mass_k`. -/
lemma prod_frameMass_mul_le [WeilData D.E] :
    (∏ v : D.Φ, D.frameMass v) * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) ≤
      (1 + D.b⁻¹ ^ 9) * ((D.N ^ D.k) ^ D.f * mass D.E D.k) := by
  let sphereProd : ℝ := ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v
  have sphereProd_pos : 0 < sphereProd := D.prod_prod_unitSphereMass_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have ratio_pos : (0 : ℝ) < D.N ^ D.k / (D.N ^ D.k - 1) := div_pos
    (mod_cast pow_pos D.N_prime.pos _)
    (sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne'))
  have log_sphereProd_add_le : log (mass D.E D.r) - log (mass D.E D.k) + log sphereProd ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
    rw [log_prod fun i _ ↦ (D.prod_unitSphereMass_pos (i + 1)).ne',
      ← sum_Ico_sub (fun i : ℕ ↦ log (mass D.E i)) D.k_le_r, ← sum_add_distrib]
    refine (sum_le_sum fun i hi ↦ ?_).trans D.sum_two_div_two_pow_le_log_sub
    linarith only [le_of_abs_le (D.abs_log_prod_unitSphereMass_sub_le (mem_Ico.mp hi).1)]
  have h_ratio : D.f * log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f * (2 / D.N) :=
    mul_le_mul_of_nonneg_left D.log_pow_div_pow_sub_one_le D.f.cast_nonneg
  have sphereProd_mul_mass_le :
      sphereProd * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) ≤
        (1 + D.b⁻¹ ^ 9) * mass D.E D.k := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  rw [D.prod_frameMass_eq_mul_prod]
  linear_combination ((D.N : ℝ) ^ D.k) ^ D.f * sphereProd_mul_mass_le

lemma sum_Ico_k_r_cast :
    ∑ i ∈ Ico D.k D.r, (i : ℝ) = (2 * (D.m / 2 - 1 : ℕ) + 1) * (D.k + (D.m / 2 - 1 : ℕ)) := by
  have h_gauss : (∑ i ∈ range (2 * (D.m / 2 - 1) + 1), i) * 2 =
      (2 * (D.m / 2 - 1) + 1) * (2 * (D.m / 2 - 1)) :=
    sum_range_id_mul_two _
  rw [← Nat.cast_sum _ fun i : ℕ ↦ i, sum_Ico_eq_sum_range, D.r_eq_k_add_two_mul_half_m_add_one,
    add_tsub_cancel_left, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  norm_cast
  linarith

lemma log_prod_frameMass :
    log (∏ v : D.Φ, D.frameMass v) =
      D.f * (D.k * log D.N - ∑ i ∈ Ico D.k D.r, log i.factorial + (2 * (D.m / 2 - 1 : ℕ) + 1) *
        ((D.k + (D.m / 2 - 1 : ℕ) + 1) * (log 2 + log π) -
          (D.k + (D.m / 2 - 1 : ℕ) + 1 / 2) * log D.rootDisc)) := by
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  rw [prod_frameMass_eq_mul_prod, log_mul (by positivity) D.prod_prod_unitSphereMass_pos.ne',
    log_prod fun i _ ↦ (D.prod_unitSphereMass_pos (i + 1)).ne', log_pow, log_pow]
  simp only [log_prod_unitSphereMass, sum_neg_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, sum_const, nsmul_eq_mul, sum_Ico_k_r_cast, cast_card_Ico_k_r,
    log_mul two_ne_zero pi_ne_zero]
  ring

/-- Logarithm of `D.shape.towerOpenCellConst`. -/
lemma log_openCellConst :
    log D.shape.towerOpenCellConst =
      log 2 + D.k * log π - log (D.k - 1).factorial + ∑ i ∈ Ico D.k D.r, log i.factorial -
        (2 * D.shape.ϱ + 1) * (log 2 + (D.k + D.shape.ϱ + 1) * log π) := by
  have h_vol : volU D.r = volU D.k * ∏ i ∈ Ico D.k D.r, 2 * π ^ (i + 1) / i.factorial := by
    simp only [volU, sphereDensity, add_tsub_cancel_right, one_pow, mul_one,
      prod_range_mul_prod_Ico _ D.k_le_r]
  have h_cell : D.shape.towerOpenCellConst = (∏ i ∈ Ico D.k D.r, 2 * π ^ (i + 1) / i.factorial)⁻¹ *
      (2 * π ^ D.k / (D.k - 1).factorial) := by
    rw [towerOpenCellConst, show D.shape.k = D.k from D.card_X₀,
      show D.shape.r = D.r from D.card_rowIndex, h_vol,
      div_mul_cancel_left₀ (volU_pos _).ne', sphereDensity, one_pow, mul_one]
  rw [h_cell, log_mul (by positivity) (by positivity), log_inv, log_prod fun i _ ↦ by positivity]
  have hϱ : D.ϱ = D.m / 2 - 1 := rfl
  simp (disch := positivity) only [log_div, log_mul, log_pow, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, sum_const, nsmul_eq_mul, Nat.cast_succ, sum_Ico_k_r_cast, cast_card_Ico_k_r, hϱ]
  ring

/-- Product identity `(∏ fr_v) c_G^f |disc E|^(ϱ/2) = c_S N^(2kf) vol(Ô)^(ϱ + 1 + 2ϱ(ϱ + k))`. -/
lemma prod_frameMass_mul_openCellConst_eq :
    (∏ v : D.Φ, D.frameMass v) *
        (D.shape.towerOpenCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.shape.ϱ) ^ 2) =
      D.filling.siegelConst * ((D.N ^ D.k) ^ D.f) ^ 2 *
        volÔ D.E ^ (D.shape.ϱ + 1 + 2 * (D.shape.ϱ * (D.shape.ϱ + D.k))) := by
  have hϱ : D.ϱ = D.m / 2 - 1 := rfl
  have rd_pos : 0 < D.rootDisc := rootDiscr_pos D.E
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  have frame_pos : 0 < ∏ v : D.Φ, D.frameMass v := prod_pos fun v _ ↦ D.frameMass_pos v
  have cell_pos : 0 < D.shape.towerOpenCellConst := D.shape.towerOpenCellConst_pos
  have h_root : √√|(NumberField.discr D.E : ℝ)| = √(D.rootDisc ^ D.f) := by
    rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (by positivity)]
  have h_siegel : D.filling.siegelConst = (π ^ D.k / (D.k - 1).factorial / D.N ^ D.k) ^ D.f *
      √(D.rootDisc ^ D.f) * ((D.rootDisc / 2) ^ D.f)⁻¹ ^ D.k := by
    rw [siegelConst, volÔ_eq, h_root, show D.shape.k = D.k from D.card_X₀,
      show D.filling.N = D.N from rfl]
  rw [h_siegel, volÔ_eq, h_root]
  refine log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_inv, log_sqrt,
    log_prod_frameMass, D.log_openCellConst, hϱ]
  push_cast
  ring

end New.Tower.Data

end
