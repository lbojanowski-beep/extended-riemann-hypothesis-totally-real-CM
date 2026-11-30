module

public import New.Analytic.Endgame
public import New.Reduction.Data.GeneralAdmissibleData
public import New.Reduction.PrimeSelection
import Mathlib.Analysis.Complex.Exponential
import New.Reduction.Data.Existence
import New.Reduction.Data.LevelPrimes
import New.Reduction.Data.GeneralMagnitudes
import New.Reduction.MainInequality
import New.Reduction.PrimeSums

/-!
# Uniform One-Sided Bound for Fixed `FieldData`

Combines:
1. `New.General.exists_good_prime_for_fieldData` (`New.Reduction.PrimeSelection`);
2. `New.General.exists_data_of_goodPrime` (`New.Reduction.Data.Existence`, `d`-uniform data);
3. `New.General.star_inequality` (`New.Reduction.MainInequality`, using the unconditional odd-class
   theorem `New.General.exists_length_shaOdd_le_of_base_le`) and `New.General.Data.totalRemainder_eq`
   (`New.Reduction.PrimeSums`);
4. the exact remainder decompositions `Rhit = R_{ζ_{M''}} - S_{M'', d}` and
   `Roff = R_{ζ_ℚ} - S_{ℚ, d}` plus fixed-field exponential-root decay
   `exists_abs_dedekindZetaRieszRemainder_le_exp_neg_sqrt_log`

to prove:
* `New.General.exists_data_uniform`: `d`-uniform admissible data at every sufficiently large `x : ℕ`
  over a fixed `P₀ : New.General.FieldData`, bundled with the `GoodPrime` remainder estimates `(5)`/`(6)`
  and `star_inequality`;
* `New.General.natOSB_dedekindZetaRieszRemainder` (aliased as `New.General.natOSB_of_fieldData`):
  `New.General.Analytic.NatOSB (New.General.Analytic.dedekindZetaRieszRemainder P₀.M'') (1 / 2)`.
-/

@[expose] public section

noncomputable section

open Filter Finset Real
open scoped NumberField

namespace New.General

/-! ### Section 1: `GoodPrime.toParameters` and `exists_data_uniform` -/

/-- Build `New.General.Parameters` directly from a `GoodPrime`. -/
def GoodPrime.toParameters {P₀ : FieldData} {η C_Q c_Q C_M c_M : ℝ} {x : ℕ}
    (gp : GoodPrime P₀ η C_Q c_Q C_M c_M x) : Parameters :=
  ⟨gp.toParametersCore⟩

/-- **`d`-uniform existence of admissible data and good-prime estimates:**
For any fixed `P₀ : FieldData`, `0 < ε < 1 / 100`, and `0 < η`, there exist `P₀, ε, η`-only
constants `C_Q, c_Q, C_M, c_M` (`c_Q, c_M > 0`) and a threshold `X₀ : ℕ` such that for every
`x ≥ X₀` there exist `gp : GoodPrime P₀ η C_Q c_Q C_M c_M x` and `D : Data gp.toParameters`
satisfying `D.natX = x`, `x^(1/2) ≤ D.m`, `D.logB ≤ 2 x^ε`, `x^(ε/6) - 1 ≤ D.logX₁`,
`64 (log x)³ ≤ D.logX₁`, and the main inequality `D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5`. -/
theorem exists_data_uniform (P₀ : FieldData) {ε η : ℝ}
    (hε : 0 < ε) (hε_lt : ε < 1 / 100) (hη : 0 < η) :
    ∃ (C_Q c_Q C_M c_M : ℝ), 0 < c_Q ∧ 0 < c_M ∧ ∃ X₀ : ℕ,
      ∀ x : ℕ, X₀ ≤ x →
        ∃ (gp : GoodPrime P₀ η C_Q c_Q C_M c_M x) (D : Data gp.toParameters),
          D.natX = x ∧
          (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧
          D.logB ≤ 2 * (x : ℝ) ^ ε ∧
          (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
          64 * Real.log x ^ 3 ≤ D.logX₁ ∧
          D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨C_Q, c_Q, C_M, c_M, hc_Q, hc_M, X₁, hgp⟩ := exists_good_prime_for_fieldData P₀ hη
  obtain ⟨X₂, hdata⟩ := exists_data_of_goodPrime P₀ hε hε_lt P₀.zeroFreeConst_pos
  refine ⟨C_Q, c_Q, C_M, c_M, hc_Q, hc_M, max (max X₁ X₂) 2, fun x hx ↦ ?_⟩
  have hx₁ : X₁ ≤ x := (le_max_left X₁ X₂).trans ((le_max_left _ 2).trans hx)
  have hx₂ : X₂ ≤ x := (le_max_right X₁ X₂).trans ((le_max_left _ 2).trans hx)
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (le_max_right _ 2).trans hx
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨gp⟩ := hgp x hx₁
  let P : Parameters := gp.toParameters
  have hexp4 : Real.exp (4 * Real.log (x : ℝ)) = (x : ℝ) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul, Real.exp_log hx_pos]
  have hd_le : (P.d : ℝ) ≤ Real.exp (4 * Real.log (x : ℝ)) := by
    rw [hexp4]
    exact gp.d_le
  have hd_ge : Real.exp (4 * Real.log (x : ℝ)) / 2 ≤ (P.d : ℝ) := by
    rw [hexp4]
    exact gp.d_ge
  have hcs : |New.chowlaSelbergConst P.d| ≤ 8 * Real.log (x : ℝ) :=
    gp.abs_chowlaSelbergConst_le
  have hzf : P₀.LevelPrimeZeroFree P.d P₀.zeroFreeConst := fun s z hz ↦
    gp.regularLHecke_ne_zero_Q_lev s z hz
  obtain ⟨D, hx_eq, -, -, -, -, hlogX₁_ge, hlogX₁_cube, hlogB_mem⟩ :=
    hdata x hx₂ P rfl hd_le hd_ge hcs hzf
  have hD_logX : D.logX = Real.log (x : ℝ) := by
    rw [← hx_eq, ← D.exp_logX, Real.log_exp]
  have hm_ge : (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m := by
    have hrpow : (x : ℝ) ^ (1 / 2 : ℝ) = Real.exp (D.logX / 2) := by
      rw [Real.rpow_def_of_pos hx_pos, hD_logX]
      congr 1
      ring
    rw [hrpow]
    exact D.m_mem.1
  have hlogB_le : D.logB ≤ 2 * (x : ℝ) ^ ε := by
    have h1 : (1 : ℝ) ≤ (x : ℝ) ^ ε := Real.one_le_rpow hx_ge1 hε.le
    linarith [hlogB_mem.2]
  exact ⟨gp, D, hx_eq, hm_ge, hlogB_le, hlogX₁_ge, hlogX₁_cube, New.General.star_inequality D⟩

/-! ### Section 2: Algebraic reduction of `star_inequality` and elementary exponential decay -/

/-- Algebraic consequence of `star_inequality D` and `D.totalRemainder_eq`:
isolating `Rhit D.x` gives the main error `(degM'')² (log b)⁶ / m` plus the two far-cutoff terms
`|Rhit D.x₁|` and `degM'' · (log b) · |Roff D.x₁|`. -/
lemma Rhit_le_of_data {P : Parameters} (D : Data P) :
    New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x ≤
      (P.degM'' : ℝ) ^ 2 * D.logB ^ 6 / D.m +
        |New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x₁| +
        (P.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁| := by
  have hm_pos : (0 : ℝ) < D.m := Data.HasLogBound.pos D
  have ha_pos : (0 : ℝ) < (D.a : ℝ) := Data.HasLogBound.pos D
  have hlogB_pos : 0 < D.logB := Data.HasLogBound.pos D
  have hdeg_pos : (0 : ℝ) < (P.degM'' : ℝ) := Nat.cast_pos.mpr (NeZero.pos P.degM'')
  have hnA_pos : (0 : ℝ) < (D.aPlaces.card : ℝ) := by
    rw [D.card_aPlaces]
    exact Nat.cast_pos.mpr (NeZero.pos _)
  have hnA_le : (D.aPlaces.card : ℝ) ≤ (D.bPlaces.card : ℝ) * D.logB := by
    rw [D.card_aPlaces]
    exact D.towerDeg_le_card_bPlaces_mul
  have hnB_pos : (0 : ℝ) < (D.bPlaces.card : ℝ) :=
    (mul_pos_iff_of_pos_right hlogB_pos).mp (hnA_pos.trans_le hnA_le)
  have hf_eq : (D.f : ℝ) = (D.aPlaces.card : ℝ) * (P.degM'' : ℝ) := by
    have hnat : D.f = D.aPlaces.card * P.degM'' := by
      rw [Data.f, P.numInfPlaces_E D.towerExp, D.card_aPlaces]
    exact_mod_cast hnat
  set r : ℝ := (D.aPlaces.card : ℝ) / (D.bPlaces.card : ℝ)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_le : r ≤ D.logB := (div_le_iff₀ hnB_pos).mpr (by rw [mul_comm]; exact hnA_le)
  have hst : (D.m : ℝ) * D.totalRemainder ≤ (D.f : ℝ) * (D.a : ℝ) * D.logB ^ 5 :=
    New.General.star_inequality D
  rw [D.totalRemainder_eq, hf_eq] at hst
  set scale : ℝ := (P.degM'' : ℝ) / ((D.m : ℝ) * (D.a : ℝ) * (D.bPlaces.card : ℝ))
  have hscale_pos : 0 < scale := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hst hscale_pos.le
  have hLHS :
      (D.m : ℝ) * ((D.a : ℝ) *
        ((D.bPlaces.card : ℝ) *
            ((New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x - New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x₁) /
              (P.degM'' : ℝ)) +
          (D.aPlaces.card : ℝ) * New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁)) * scale =
      New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x - New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x₁ +
        (P.degM'' : ℝ) * r * New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁ := by
    dsimp only [scale, r]
    field_simp [hm_pos.ne', ha_pos.ne', hnB_pos.ne', hdeg_pos.ne']
  have hRHS :
      ((D.aPlaces.card : ℝ) * (P.degM'' : ℝ) * (D.a : ℝ) * D.logB ^ 5) * scale =
      (P.degM'' : ℝ) ^ 2 * r * D.logB ^ 5 / (D.m : ℝ) := by
    dsimp only [scale, r]
    field_simp [hm_pos.ne', ha_pos.ne', hnB_pos.ne', hdeg_pos.ne']
  rw [hLHS, hRHS] at hscaled
  have hRHS_le :
      (P.degM'' : ℝ) ^ 2 * r * D.logB ^ 5 / (D.m : ℝ) ≤
        (P.degM'' : ℝ) ^ 2 * D.logB ^ 6 / (D.m : ℝ) := by
    calc (P.degM'' : ℝ) ^ 2 * r * D.logB ^ 5 / (D.m : ℝ)
        ≤ (P.degM'' : ℝ) ^ 2 * D.logB * D.logB ^ 5 / (D.m : ℝ) := by gcongr
      _ = (P.degM'' : ℝ) ^ 2 * D.logB ^ 6 / (D.m : ℝ) := by ring
  have h_roff :
      -((P.degM'' : ℝ) * r * New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁) ≤
        (P.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁| := by
    calc -((P.degM'' : ℝ) * r * New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁)
        = (P.degM'' : ℝ) * r * (-New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁) := by ring
      _ ≤ (P.degM'' : ℝ) * r * |New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁| := by
          gcongr
          exact neg_le_abs _
      _ ≤ (P.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁| := by gcongr
  linarith [le_abs_self (New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x₁)]

/-- Elementary stretched-exponential dominance: for `c > 0`, `β > 0`, and any `C, α, γ : ℝ`,
`C * x ^ α * exp (-c * x ^ β) ≤ x ^ γ` for all sufficiently large `x : ℕ`. -/
private lemma eventually_mul_rpow_exp_neg_le_rpow
    {C c α β γ : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∀ᶠ x : ℕ in Filter.atTop,
      C * (x : ℝ) ^ α * Real.exp (-c * (x : ℝ) ^ β) ≤ (x : ℝ) ^ γ := by
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  obtain ⟨k, hk⟩ := exists_nat_gt ((max (α - γ) 0 + 1) / β)
  have hk_mul : max (α - γ) 0 + 1 < (k : ℝ) * β := (div_lt_iff₀ hβ).mp hk
  have hexp_le : α - (k : ℝ) * β ≤ γ - 1 := by
    have := le_max_left (α - γ) 0
    linarith
  let K : ℝ := C' * (k.factorial : ℝ) / c ^ k
  have hK_nonneg : 0 ≤ K := by positivity
  filter_upwards [Filter.eventually_ge_atTop (max 2 ⌈K⌉₊)] with x hx
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (le_max_left _ _).trans hx
  have hxK : K ≤ x := (Nat.le_ceil K).trans (by exact_mod_cast (le_max_right _ _).trans hx)
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  have ht_pos : 0 < c * (x : ℝ) ^ β := by positivity
  have hexp_ge : (c * (x : ℝ) ^ β) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * (x : ℝ) ^ β) :=
    Real.pow_div_factorial_le_exp (c * (x : ℝ) ^ β) ht_pos.le k
  have hinv : Real.exp (-c * (x : ℝ) ^ β) ≤ (k.factorial : ℝ) / (c * (x : ℝ) ^ β) ^ k := by
    rw [show -c * (x : ℝ) ^ β = -(c * (x : ℝ) ^ β) by ring, Real.exp_neg]
    have h1 : ((c * (x : ℝ) ^ β) ^ k / (k.factorial : ℝ))⁻¹ =
        (k.factorial : ℝ) / (c * (x : ℝ) ^ β) ^ k := inv_div _ _
    rw [← h1]
    exact inv_anti₀ (by positivity) hexp_ge
  have hpow_eq : (c * (x : ℝ) ^ β) ^ k = c ^ k * (x : ℝ) ^ ((k : ℝ) * β) := by
    rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ β) k, ← Real.rpow_mul hx_pos.le, mul_comm β]
  calc C * (x : ℝ) ^ α * Real.exp (-c * (x : ℝ) ^ β)
      ≤ C' * (x : ℝ) ^ α * Real.exp (-c * (x : ℝ) ^ β) := by
        gcongr
        exact le_max_left C 0
    _ ≤ C' * (x : ℝ) ^ α * ((k.factorial : ℝ) / (c * (x : ℝ) ^ β) ^ k) := by gcongr
    _ = K * ((x : ℝ) ^ α / (x : ℝ) ^ ((k : ℝ) * β)) := by
        rw [hpow_eq]
        dsimp only [K]
        ring
    _ = K * (x : ℝ) ^ (α - (k : ℝ) * β) := by rw [← Real.rpow_sub hx_pos]
    _ ≤ K * (x : ℝ) ^ (γ - 1) := by gcongr
    _ ≤ (x : ℝ) * (x : ℝ) ^ (γ - 1) := by gcongr
    _ = (x : ℝ) ^ (1 : ℝ) * (x : ℝ) ^ (γ - 1) := by rw [Real.rpow_one]
    _ = (x : ℝ) ^ γ := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        ring

/-! ### Section 3: The `ℕ`-only one-sided bound `NatOSB` for `P₀.M''` -/

/-- **Uniform One-Sided Bound:**
For any fixed `P₀ : New.General.FieldData`, the untwisted Dedekind zeta Riesz remainder
`dedekindZetaRieszRemainder P₀.M''` satisfies `NatOSB _ (1 / 2)`. -/
theorem natOSB_dedekindZetaRieszRemainder (P₀ : FieldData) :
    New.General.Analytic.NatOSB (New.General.Analytic.dedekindZetaRieszRemainder (↥P₀.M'')) (1 / 2) := by
  intro ε_tgt hε_tgt
  let ε : ℝ := min (ε_tgt / 7) (1 / 200)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_lt : ε < 1 / 100 := (min_le_right _ _).trans_lt (by norm_num)
  have h6ε_le : 6 * ε ≤ ε_tgt := by linarith [min_le_left (ε_tgt / 7) (1 / 200)]
  obtain ⟨C_Q, c_Q, C_M, c_M, hc_Q, hc_M, X₀, hunif⟩ :=
    exists_data_uniform P₀ hε hε_lt hε_tgt
  obtain ⟨C₁, hC₁, c₁, hc₁, hR_M''⟩ :=
    exists_abs_dedekindZetaRieszRemainder_le_exp_neg_sqrt_log (↥P₀.M'')
  obtain ⟨C₂, hC₂, c₂, hc₂, hR_Q⟩ :=
    exists_abs_dedekindZetaRieszRemainder_le_exp_neg_sqrt_log ℚ
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp hR_M''
  obtain ⟨Y₂, hY₂⟩ := Filter.eventually_atTop.mp hR_Q
  let c_min : ℝ := min (min c₁ c_M) (min c₂ c_Q)
  have hc_min : 0 < c_min := lt_min (lt_min hc₁ hc_M) (lt_min hc₂ hc_Q)
  let c_far : ℝ := c_min / 2
  have hc_far : 0 < c_far := by positivity
  let C_far : ℝ :=
    (C₁ + max C_M 0) + 2 * (P₀.degM'' : ℝ) * (C₂ + max C_Q 0)
  let L_cut : ℝ := max (Real.log (max Y₁ 1)) (Real.log (max Y₂ 1)) + 1
  have h_rpow_atTop : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  refine ⟨64 * (P₀.degM'' : ℝ) ^ 2 + 2, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max X₀ 2),
    h_rpow_atTop.eventually_ge_atTop (max 2 L_cut),
    eventually_mul_rpow_exp_neg_le_rpow (C := C_far) (α := ε) (β := ε / 12)
      (γ := -(1 / 2 : ℝ) + ε_tgt) hc_far (by positivity)]
    with x hx h_rpow h_far_small
  have hx_X₀ : X₀ ≤ x := (le_max_left X₀ 2).trans hx
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (le_max_right X₀ 2).trans hx
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  obtain ⟨gp, D, hx_eq, hm_ge, hlogB_le, hlogX₁_ge, hlogX₁_cube, -⟩ := hunif x hx_X₀
  let _ : Fact gp.d.Prime := ⟨gp.d_prime⟩
  have hDx : D.x = (x : ℝ) := by rw [Data.x, D.exp_logX, hx_eq]
  have hlog_Dx₁ : Real.log D.x₁ = D.logX₁ := by rw [Data.x₁, Real.log_exp]
  have hDx₁_far : Real.exp ((4 * Real.log (x : ℝ)) ^ 3) ≤ D.x₁ := by
    rw [Data.x₁]
    exact Real.exp_le_exp.mpr (by
      have hcube : (4 * Real.log (x : ℝ)) ^ 3 = 64 * Real.log (x : ℝ) ^ 3 := by ring
      linarith)
  have h_rpow2 : (2 : ℝ) ≤ (x : ℝ) ^ (ε / 6) := (le_max_left 2 L_cut).trans h_rpow
  have h_rpowL : L_cut ≤ (x : ℝ) ^ (ε / 6) := (le_max_right 2 L_cut).trans h_rpow
  have hDx₁_Y₁ : Y₁ ≤ D.x₁ := by
    have h1 : Real.log (max Y₁ 1) ≤ D.logX₁ := by
      have := le_max_left (Real.log (max Y₁ 1)) (Real.log (max Y₂ 1))
      linarith
    calc Y₁ ≤ max Y₁ 1 := le_max_left Y₁ 1
      _ = Real.exp (Real.log (max Y₁ 1)) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right Y₁ 1))).symm
      _ ≤ Real.exp D.logX₁ := Real.exp_le_exp.mpr h1
      _ = D.x₁ := rfl
  have hDx₁_Y₂ : Y₂ ≤ D.x₁ := by
    have h2 : Real.log (max Y₂ 1) ≤ D.logX₁ := by
      have := le_max_right (Real.log (max Y₁ 1)) (Real.log (max Y₂ 1))
      linarith
    calc Y₂ ≤ max Y₂ 1 := le_max_left Y₂ 1
      _ = Real.exp (Real.log (max Y₂ 1)) :=
          (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right Y₂ 1))).symm
      _ ≤ Real.exp D.logX₁ := Real.exp_le_exp.mpr h2
      _ = D.x₁ := rfl
  have hsqrt_ge : (1 / 2 : ℝ) * (x : ℝ) ^ (ε / 12) ≤ Real.sqrt D.logX₁ := by
    have hsq : ((1 / 2 : ℝ) * (x : ℝ) ^ (ε / 12)) ^ 2 ≤ D.logX₁ := by
      have hr : ((x : ℝ) ^ (ε / 12)) ^ 2 = (x : ℝ) ^ (ε / 6) := by
        rw [← Real.rpow_natCast ((x : ℝ) ^ (ε / 12)) 2, ← Real.rpow_mul hx_pos.le]
        congr 1
        norm_num
        ring
      have hsq_eq : ((1 / 2 : ℝ) * (x : ℝ) ^ (ε / 12)) ^ 2 = (1 / 4 : ℝ) * (x : ℝ) ^ (ε / 6) := by
        rw [mul_pow, hr]
        ring
      rw [hsq_eq]
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hexp_le_far {c : ℝ} (hc_ge : c_min ≤ c) :
      Real.exp (-c * Real.sqrt D.logX₁) ≤ Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : c_min * ((1 / 2 : ℝ) * (x : ℝ) ^ (ε / 12)) ≤ c * Real.sqrt D.logX₁ :=
      mul_le_mul hc_ge hsqrt_ge (by positivity) (by linarith)
    dsimp only [c_far]
    linarith
  -- Step 1: Decompose `R_{ζ_{M''}}(x) = Rhit(x) + S_{M'', d}(x)` and apply `Rhit_le_of_data`.
  have h_split_x :
      New.General.Analytic.dedekindZetaRieszRemainder (↥P₀.M'') (x : ℝ) =
        New.Tower.Rhit ℚ P₀.M'' (gp.d : 𝓞 ℚ) D.x +
          New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c gp.d) (x : ℝ) := by
    rw [hDx, Rhit_rat_eq_dedekindZetaRieszRemainder_sub_twistRem (↥P₀.M'') gp.d_mod_eight
      gp.unram_M'' (x : ℝ)]
    ring
  have h_rhit_x :
      New.Tower.Rhit ℚ P₀.M'' (gp.d : 𝓞 ℚ) D.x ≤
        (P₀.degM'' : ℝ) ^ 2 * D.logB ^ 6 / D.m +
          |New.Tower.Rhit ℚ P₀.M'' (gp.d : 𝓞 ℚ) D.x₁| +
          (P₀.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (gp.d : 𝓞 ℚ) D.x₁| :=
    Rhit_le_of_data D
  -- Step 2: Bound the main error `(degM'')² (log b)⁶ / m ≤ 64 (degM'')² x^(-1/2 + ε_tgt)`.
  have hlogB_pow : D.logB ^ 6 ≤ 64 * (x : ℝ) ^ (6 * ε) := by
    calc D.logB ^ 6
        ≤ (2 * (x : ℝ) ^ ε) ^ 6 := pow_le_pow_left₀ (Data.HasLogBound.pos D).le hlogB_le 6
      _ = 64 * ((x : ℝ) ^ ε) ^ 6 := by ring
      _ = 64 * (x : ℝ) ^ (6 * ε) := by
          rw [← Real.rpow_natCast ((x : ℝ) ^ ε) 6, ← Real.rpow_mul hx_pos.le]
          congr 2
          norm_num
          ring
  have h_main_err :
      (P₀.degM'' : ℝ) ^ 2 * D.logB ^ 6 / D.m ≤
        64 * (P₀.degM'' : ℝ) ^ 2 * (x : ℝ) ^ (-(1 / 2 : ℝ) + ε_tgt) := by
    calc (P₀.degM'' : ℝ) ^ 2 * D.logB ^ 6 / D.m
        ≤ (P₀.degM'' : ℝ) ^ 2 * (64 * (x : ℝ) ^ (6 * ε)) / (x : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = 64 * (P₀.degM'' : ℝ) ^ 2 * ((x : ℝ) ^ (6 * ε) / (x : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 64 * (P₀.degM'' : ℝ) ^ 2 * (x : ℝ) ^ (6 * ε - 1 / 2) := by rw [← Real.rpow_sub hx_pos]
      _ ≤ 64 * (P₀.degM'' : ℝ) ^ 2 * (x : ℝ) ^ (-(1 / 2 : ℝ) + ε_tgt) := by
          gcongr
          linarith
  -- Step 3: Bound the far-cutoff terms `|Rhit D.x₁|` and `degM'' * logB * |Roff D.x₁|`.
  have h_rhit_x₁ :
      |New.Tower.Rhit ℚ P₀.M'' (gp.d : 𝓞 ℚ) D.x₁| ≤
        (C₁ + max C_M 0) * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
    rw [Rhit_rat_eq_dedekindZetaRieszRemainder_sub_twistRem (↥P₀.M'') gp.d_mod_eight
      gp.unram_M'' D.x₁]
    have h1 : |New.General.Analytic.dedekindZetaRieszRemainder (↥P₀.M'') D.x₁| ≤
        C₁ * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
      have hraw := hY₁ D.x₁ hDx₁_Y₁
      rw [hlog_Dx₁] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_left
        (hexp_le_far ((min_le_left _ _).trans (min_le_left _ _))) hC₁.le)
    have h2 : |New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c gp.d) D.x₁| ≤
        max C_M 0 * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
      have hraw := gp.twistRem_M''_far_le D.x₁ hDx₁_far
      rw [hlog_Dx₁] at hraw
      calc |New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c gp.d) D.x₁|
          ≤ C_M * Real.exp (-c_M * Real.sqrt D.logX₁) := hraw
        _ ≤ max C_M 0 * Real.exp (-c_M * Real.sqrt D.logX₁) :=
            mul_le_mul_of_nonneg_right (le_max_left C_M 0) (Real.exp_pos _).le
        _ ≤ max C_M 0 * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) :=
            mul_le_mul_of_nonneg_left
              (hexp_le_far ((min_le_left _ _).trans (min_le_right _ _))) (le_max_right C_M 0)
    calc |New.General.Analytic.dedekindZetaRieszRemainder (↥P₀.M'') D.x₁ -
            New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c gp.d) D.x₁|
        ≤ |New.General.Analytic.dedekindZetaRieszRemainder (↥P₀.M'') D.x₁| +
            |New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c gp.d) D.x₁| := abs_sub _ _
      _ ≤ (C₁ + max C_M 0) * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by linarith
  have h_roff_x₁ :
      |New.Tower.Roff ℚ (gp.d : 𝓞 ℚ) D.x₁| ≤
        (C₂ + max C_Q 0) * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
    rw [Roff_rat_eq_dedekindZetaRieszRemainder_sub_twistRem gp.d_mod_eight D.x₁]
    have h1 : |New.General.Analytic.dedekindZetaRieszRemainder ℚ D.x₁| ≤
        C₂ * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
      have hraw := hY₂ D.x₁ hDx₁_Y₂
      rw [hlog_Dx₁] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_left
        (hexp_le_far ((min_le_right _ _).trans (min_le_left _ _))) hC₂.le)
    have h2 : |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c gp.d) D.x₁| ≤
        max C_Q 0 * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
      have hraw := gp.twistRem_rat_far_le D.x₁ hDx₁_far
      rw [hlog_Dx₁] at hraw
      calc |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c gp.d) D.x₁|
          ≤ C_Q * Real.exp (-c_Q * Real.sqrt D.logX₁) := hraw
        _ ≤ max C_Q 0 * Real.exp (-c_Q * Real.sqrt D.logX₁) :=
            mul_le_mul_of_nonneg_right (le_max_left C_Q 0) (Real.exp_pos _).le
        _ ≤ max C_Q 0 * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) :=
            mul_le_mul_of_nonneg_left
              (hexp_le_far ((min_le_right _ _).trans (min_le_right _ _))) (le_max_right C_Q 0)
    calc |New.General.Analytic.dedekindZetaRieszRemainder ℚ D.x₁ -
            New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c gp.d) D.x₁|
        ≤ |New.General.Analytic.dedekindZetaRieszRemainder ℚ D.x₁| +
            |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c gp.d) D.x₁| := abs_sub _ _
      _ ≤ (C₂ + max C_Q 0) * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by linarith
  have h_far_combined :
      |New.Tower.Rhit ℚ P₀.M'' (gp.d : 𝓞 ℚ) D.x₁| +
        (P₀.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (gp.d : 𝓞 ℚ) D.x₁| ≤
      (x : ℝ) ^ (-(1 / 2 : ℝ) + ε_tgt) := by
    have hxε : (1 : ℝ) ≤ (x : ℝ) ^ ε := Real.one_le_rpow hx_ge1 hε.le
    have h1 : (C₁ + max C_M 0) * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) ≤
        (C₁ + max C_M 0) * (x : ℝ) ^ ε * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
      have hnn : 0 ≤ C₁ + max C_M 0 := by linarith [le_max_right C_M 0]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hnn hxε) (Real.exp_pos _).le
    have h2 : (P₀.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (gp.d : 𝓞 ℚ) D.x₁| ≤
        (2 * (P₀.degM'' : ℝ) * (C₂ + max C_Q 0)) * (x : ℝ) ^ ε *
          Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
      calc (P₀.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (gp.d : 𝓞 ℚ) D.x₁|
          ≤ (P₀.degM'' : ℝ) * (2 * (x : ℝ) ^ ε) *
              ((C₂ + max C_Q 0) * Real.exp (-c_far * (x : ℝ) ^ (ε / 12))) := by
            gcongr
        _ = (2 * (P₀.degM'' : ℝ) * (C₂ + max C_Q 0)) * (x : ℝ) ^ ε *
              Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by ring
    calc |New.Tower.Rhit ℚ P₀.M'' (gp.d : 𝓞 ℚ) D.x₁| +
          (P₀.degM'' : ℝ) * D.logB * |New.Tower.Roff ℚ (gp.d : 𝓞 ℚ) D.x₁|
        ≤ C_far * (x : ℝ) ^ ε * Real.exp (-c_far * (x : ℝ) ^ (ε / 12)) := by
          dsimp only [C_far]
          linarith
      _ ≤ (x : ℝ) ^ (-(1 / 2 : ℝ) + ε_tgt) := h_far_small
  -- Step 4: Bound `S_{M'', d}(x) ≤ x ^ (-1/2 + ε_tgt)` and sum all three pieces.
  have h_twist_x :
      New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c gp.d) (x : ℝ) ≤
        (x : ℝ) ^ (-(1 / 2 : ℝ) + ε_tgt) :=
    (le_abs_self _).trans gp.twistRem_M''_x_le
  have hexp_eq : (1 / 2 : ℝ) - 1 + ε_tgt = -(1 / 2 : ℝ) + ε_tgt := by ring
  rw [h_split_x, hexp_eq]
  linarith

/-- Alias for `natOSB_dedekindZetaRieszRemainder`. -/
abbrev natOSB_of_fieldData := @natOSB_dedekindZetaRieszRemainder

end New.General

end
