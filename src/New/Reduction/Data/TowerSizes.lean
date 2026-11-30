module

import Mathlib.Data.Rat.Cast.OfScientific
import Lib.General.NumberTheory.SUnitsAndClassNumber
public import New.Reduction.Data.TowerAdmissibleData
public import New.Analytic.Interfaces

/-!
# Tower Sizes, Logarithmic Bounds, and `ScaleDatum` Bridge

Provides the `Data.HasLogBound` / `HasLogUpper` / `HasLogLower` magnitude framework, rank and
scale bounds (`rankFloor_le_m : max 10000 (6 * P.g + 16) ≤ D.m`, `ramifiedRad_le_k_mul_t`,
`nSharp` bounds), unconditional `rootDisc_mem_Icc : D.rootDisc ∈ [x¹⁰, x¹²]`, class-number bound
`log_classNumber_le`, weight/level/period bounds (both averaged `bigOmega` and `(S∞)` pointwise
`Ω_jet`), and the frozen-interface bridge `Data.toScaleDatum : ScaleDatum P.degM'' P.constantBound`.
-/

@[expose] public section

noncomputable section

open Real Set Finset NeZero

namespace New.Tower.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-! ### Core logarithmic magnitude class and parameter-constant inequalities -/

/-- Logarithmic size bound: `|F| ≤ exp l` if `u = true` (`HasLogUpper`), `exp l ≤ F` if `u = false`
(`HasLogLower`). -/
class HasLogBound (D : Data P) (u : Bool) (F : ℝ) (l : outParam ℝ) where
  /-- The upper bound `|F| ≤ exp l` if `u = true`, and lower bound `exp l ≤ F` if `u = false`. -/
  out : if u then |F| ≤ exp l else exp l ≤ F

/-- `P.constantBound` bounds every parameter-only constant appearing in the tower reduction. -/
lemma le_constantBound :
    64 ≤ P.constantBound ∧
    (P.q₀ : ℝ) ≤ P.constantBound ∧
    (P.ellDelta : ℝ) ≤ P.constantBound ∧
    (P.degM'' : ℝ) ≤ P.constantBound ∧
    (P.degM'' : ℝ) ^ 2 ≤ P.constantBound ∧
    (P.ramifiedRad : ℝ) ≤ P.constantBound ∧
    (P.absDiscBase : ℝ) ≤ P.constantBound ∧
    (6 * P.g + 16 : ℝ) ≤ P.constantBound ∧
    |P.logDerivConst| ≤ P.constantBound ∧
    P.C_Omega ≤ P.constantBound ∧
    (Nat.totient P.q₀ : ℝ) ≤ P.constantBound := by
  have hq₀ : (18480 : ℝ) ≤ P.q₀ := mod_cast Nat.le_of_dvd P.q₀_pos P.dvd_q₀
  have hφ : (Nat.totient P.q₀ : ℝ) ≤ P.q₀ := mod_cast Nat.totient_le P.q₀
  have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    sum_nonneg fun _ _ ↦ abs_nonneg _
  have hv := P.vacuumBoundConst_nonneg
  have ho := P.omegaVacConst_nonneg
  have hd2 := P.D₂_nonneg
  have hdp := P.D_proj_nonneg
  have hcb := P.C_BPhi_nonneg
  have hco := P.C_Omega_nonneg
  have ha := abs_nonneg P.logDerivConst
  have hdeg2 : (0 : ℝ) ≤ (P.degM'' : ℝ) ^ 2 := sq_nonneg _
  have h1 : (0 : ℝ) ≤ P.g := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ P.degM'' := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ P.ramifiedRad := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ P.absDiscBase := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ P.ellDelta := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ P.mStar := Nat.cast_nonneg _
  unfold Parameters.constantBound
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The five scale inequalities bundled in one lemma for `grind`. -/
lemma scale_inequalities :
    1e12 * P.constantBound ≤ log D.logB ∧
    100 * log D.logB ≤ D.logX ∧
    1e6 * D.logX ≤ D.logX₁ ∧
    1e6 * D.logX₁ ≤ D.logB ∧
    6 * log D.logX₁ ≤ log D.logB :=
  ⟨D.constantBound_le, D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX₁_le_logB,
    D.log_logX₁_le_log_logB⟩

/-- Unconditional upper bound `(PlaceEmbedding.Φ w √-δ).im ≤ √D.b` (`h_delta_im`), discharged from
`P.C_Omega_delta_ge` and `D.constantBound_le`. -/
lemma im_phi_sqrtNegDeltaInE_le_sqrt_b (w : NumberField.InfinitePlace (P.E D.towerExp)) :
    (PlaceEmbedding.Φ w (P.sqrtNegDeltaInE D.towerExp)).im ≤ Real.sqrt D.b := by
  let z : ℂ := PlaceEmbedding.Φ w (P.sqrtNegDeltaInE D.towerExp)
  let v : NumberField.InfinitePlace P.F := w.comap (algebraMap P.F (P.E D.towerExp))
  have him_sq : z.im ^ 2 ≤ ‖z ^ 2‖ := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re]
  have hz_sq : z ^ 2 = -(PlaceEmbedding.Φ w (algebraMap P.F (P.E D.towerExp) (P.δ : P.F))) := by
    dsimp [z]
    rw [← map_pow, P.sqrtNegDeltaInE_sq D.towerExp, map_neg]
  have hnorm_phi : ‖PlaceEmbedding.Φ w (algebraMap P.F (P.E D.towerExp) (P.δ : P.F))‖ = v (P.δ : P.F) := by
    change ‖PlaceEmbedding.Φ w (algebraMap P.F (P.E D.towerExp) (P.δ : P.F))‖ =
      w (algebraMap P.F (P.E D.towerExp) (P.δ : P.F))
    rw [← NumberField.InfinitePlace.apply, PlaceEmbedding.mk_Φ w]
  have hv_le : v (P.δ : P.F) ≤ deltaImBound P.F P.δ :=
    Finset.single_le_sum (fun (u : NumberField.InfinitePlace P.F) _ ↦ u.1.nonneg _) (mem_univ v)
  have hlogB_pos : 0 < D.logB := by
    have h64 : (64 : ℝ) ≤ P.constantBound := le_constantBound.1
    linarith [D.scale_inequalities.1, D.scale_inequalities.2.1, D.scale_inequalities.2.2.1,
      D.scale_inequalities.2.2.2.1]
  have hC_le_b : P.C_Omega ≤ D.b := by
    have h1 : P.C_Omega ≤ P.constantBound := le_constantBound.2.2.2.2.2.2.2.2.2.1
    have h2 : (64 : ℝ) ≤ P.constantBound := le_constantBound.1
    have hlog_le : log D.logB ≤ D.logB - 1 := Real.log_le_sub_one_of_pos hlogB_pos
    have hexp_ge : D.logB + 1 ≤ D.b := Real.add_one_le_exp D.logB
    linarith [D.scale_inequalities.1]
  refine Real.le_sqrt_of_sq_le ?_
  calc z.im ^ 2 ≤ ‖z ^ 2‖ := him_sq
    _ = ‖PlaceEmbedding.Φ w (algebraMap P.F (P.E D.towerExp) (P.δ : P.F))‖ := by
        rw [hz_sq, norm_neg]
    _ = v (P.δ : P.F) := hnorm_phi
    _ ≤ deltaImBound P.F P.δ := hv_le
    _ ≤ P.C_Omega := P.C_Omega_delta_ge
    _ ≤ D.b := hC_le_b

/-- Canonical alias `D.h_delta_im` for `Data.im_phi_sqrtNegDeltaInE_le_sqrt_b`. -/
lemma h_delta_im (w : NumberField.InfinitePlace (P.E D.towerExp)) :
    (PlaceEmbedding.Φ w (P.sqrtNegDeltaInE D.towerExp)).im ≤ Real.sqrt D.b :=
  D.im_phi_sqrtNegDeltaInE_le_sqrt_b w

lemma cast_a : (D.a : ℝ) = D.x * D.b := by
  rw [a, Nat.cast_mul, ← D.exp_logX, ← D.exp_logB]

lemma q₁_mul_natX₁_dvd_a : D.q₁ * D.natX₁ ∣ D.a := D.dvd_natB.mul_left D.natX

lemma cast_offWeight : (D.offWeight : ℝ) = D.a / D.x₁ := by
  rw [offWeight, Nat.cast_div_charZero ((dvd_mul_left D.natX₁ D.q₁).trans D.q₁_mul_natX₁_dvd_a),
    ← D.exp_logX₁]

lemma cast_natB : (D.natB : ℝ) = D.b := D.exp_logB.symm

lemma weight_eq_ite (σ : D.Φ) : D.weight σ = if σ ∈ D.bPlaces then D.natB else D.offWeight :=
  D.weight_eq σ

lemma cast_weight (σ : D.Φ) : (D.weight σ : ℝ) = D.a / if σ ∈ D.bPlaces then D.x else D.x₁ := by
  rw [weight_eq_ite]
  split
  · rw [cast_natB, cast_a, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  · exact D.cast_offWeight

lemma weight_le_natB_add_offWeight (σ : D.Φ) : D.weight σ ≤ D.natB + D.offWeight := by
  rw [weight_eq_ite]
  split <;> omega

lemma q₁_dvd_weight (σ : D.Φ) : D.q₁ ∣ D.weight σ := by
  rw [weight_eq_ite]
  split
  · exact (dvd_mul_right D.q₁ D.natX₁).trans D.dvd_natB
  · exact Nat.dvd_div_of_mul_dvd ((mul_comm D.natX₁ D.q₁).dvd.trans D.q₁_mul_natX₁_dvd_a)

lemma liftWeight_eq (j : ℕ) (σ : D.Φ) : D.liftWeight j σ = D.weight σ + j * D.gap + D.halfGap := by
  rw [liftWeight, shiftedWeight, gap]
  ring

lemma levelPrime_modEq_one (i : Fin 2) : D.levelPrime i ≡ 1 [MOD P.q₁ D.towerExp] :=
  (D.levelPrime_modEq_one_q₂_sq i).of_dvd (Parameters.q₁_dvd_q₂.trans (dvd_pow_self _ two_ne_zero))

lemma dvd_levelPrime_sub_one (i : Fin 2) : P.q₂ D.towerExp ^ 2 ∣ D.levelPrime i - 1 :=
  (Nat.modEq_iff_dvd' (D.levelPrime_prime i).one_le).1 (D.levelPrime_modEq_one_q₂_sq i).symm

lemma N_modEq_one : D.N ≡ 1 [MOD D.q₁] :=
  D.N_modEq_one_q₂_sq.of_dvd (Parameters.q₁_dvd_q₂.trans (dvd_pow_self _ two_ne_zero))

lemma r_odd : Odd D.r := by
  obtain ⟨e, hr⟩ : ∃ e : ℕ, D.r = 3 ^ (e + 1) := D.exists_r_eq_three_pow
  rw [hr]
  exact Odd.pow (by decide)

lemma m_even : Even D.m := by
  obtain ⟨e, hm, -⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  simp [hm, parity_simps]

attribute [grind! .] le_constantBound r_odd m_even

/-! ### Upper and lower logarithmic bounds and arithmetic propagation -/

/-- The upper bound `|F| ≤ exp l`. -/
abbrev HasLogUpper : ℝ → outParam ℝ → Prop := D.HasLogBound true

/-- The lower bound `exp l ≤ F`. -/
abbrev HasLogLower : ℝ → outParam ℝ → Prop := D.HasLogBound false

lemma hasLogUpper_iff : D.HasLogUpper F l ↔ |F| ≤ exp l :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

lemma hasLogLower_iff : D.HasLogLower F l ↔ exp l ≤ F :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F :=
  (exp_pos l).trans_le (D.hasLogLower_iff.1 inferInstance)

section

variable {D}

lemma HasLogBound.of_mem_Icc {F l l' c : ℝ} {u : Bool} (G H : ℝ)
    [D.HasLogLower G l] [D.HasLogUpper H l']
    (h_mem : F ∈ Set.Icc G H) (h_exp : if u then l' ≤ c else c ≤ l) :
    HasLogBound D u F c := by
  obtain ⟨hG, hH⟩ : G ≤ F ∧ F ≤ H := h_mem
  have h_lower : exp l ≤ F := (D.hasLogLower_iff.1 inferInstance).trans hG
  have h_upper : F ≤ exp l' :=
    hH.trans ((le_abs_self H).trans (D.hasLogUpper_iff.1 inferInstance))
  cases u
  · exact D.hasLogLower_iff.2 ((exp_le_exp.2 h_exp).trans h_lower)
  · have h_abs : |F| = F := abs_of_pos ((exp_pos l).trans_le h_lower)
    exact D.hasLogUpper_iff.2 (h_abs.trans_le (h_upper.trans (exp_le_exp.2 h_exp)))

lemma HasLogBound.of_lower_of_upper {F l l' c : ℝ} {u : Bool}
    [D.HasLogLower F l] [D.HasLogUpper F l']
    (h_exp : if u then l' ≤ c else c ≤ l) : HasLogBound D u F c :=
  .of_mem_Icc F F ⟨le_rfl, le_rfl⟩ h_exp

instance (priority := low) hasLogBound_natCast [NeZero A] :
    HasLogBound D u A (if u then A else 0) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    simpa using NeZero.one_le (n := A)
  · refine D.hasLogUpper_iff.2 ?_
    have h_le : (A : ℝ) + 1 ≤ exp A := add_one_le_exp A
    rw [abs_of_nonneg A.cast_nonneg, ite_eq_left rfl]
    linarith

instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (if u then ofNat(A) else 0) :=
  hasLogBound_natCast

instance : HasLogBound D u 1 0 := ⟨by cases u <;> simp⟩

instance : HasLogBound D u (Real.exp c) c := ⟨by cases u <;> simp⟩

variable [HasLogBound D u F l]

instance : HasLogBound D u (F ^ A) (A * l) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    rw [exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos l).le (D.hasLogLower_iff.1 inferInstance) A
  · refine D.hasLogUpper_iff.2 ?_
    rw [exp_natCast_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg F) (D.hasLogUpper_iff.1 inferInstance) A

instance : HasLogBound D u √F (l / 2) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    rw [exp_half]
    exact sqrt_le_sqrt (D.hasLogLower_iff.1 inferInstance)
  · refine D.hasLogUpper_iff.2 ?_
    rw [exp_half, abs_of_nonneg (sqrt_nonneg F)]
    exact sqrt_le_sqrt ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))

variable [HasLogBound D u G l']

instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    rw [exp_add]
    exact mul_le_mul hF hG (exp_pos l').le ((exp_pos l).le.trans hF)
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    rw [exp_add, abs_mul]
    exact mul_le_mul hF hG (abs_nonneg G) (exp_pos l).le

instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + if u then 1 else 0) := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    simp only [Bool.false_eq_true, ite_false, add_zero]
    calc exp (max l l') = max (exp l) (exp l') := exp_monotone.map_max
      _ ≤ exp l + exp l' := max_le_add_of_nonneg (exp_pos l).le (exp_pos l').le
      _ ≤ F + G := add_le_add hF hG
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    simp only [ite_true]
    calc |F + G| ≤ |F| + |G| := abs_add_le F G
      _ ≤ exp (max l l') + exp (max l l') :=
        add_le_add (hF.trans (exp_le_exp.2 (le_max_left l l')))
          (hG.trans (exp_le_exp.2 (le_max_right l l')))
      _ = exp (max l l') * 2 := (mul_two _).symm
      _ ≤ exp (max l l') * exp 1 := by gcongr; exact exp_one_gt_two.le
      _ = exp (max l l' + 1) := (exp_add (max l l') 1).symm

instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by
  refine D.hasLogUpper_iff.2 ?_
  rw [abs_of_pos (inv_pos.2 (HasLogBound.pos D)), exp_neg]
  exact inv_anti₀ (exp_pos l) (D.hasLogLower_iff.1 inferInstance)

instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by
  refine D.hasLogLower_iff.2 ?_
  rw [exp_neg]
  exact inv_anti₀ (HasLogBound.pos D) ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))

instance [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l') := hasLogBound_mul

instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by simpa

instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by simpa

instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by simpa

instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (if u then c else l) := by
  grind [HasLogBound, Nat.one_le_cast, Nat.ceil_lt_add_one, Nat.le_ceil, Nat.ceil_eq_zero]

instance : HasLogBound D u D.logB (Real.log D.logB) := by
  grind [D.scale_inequalities, HasLogBound, exp_log]

instance : HasLogBound D u D.logX₁ (Real.log D.logX₁) := by
  grind [D.scale_inequalities, HasLogBound, exp_log]

instance : D.HasLogUpper D.towerExp (Real.log D.logX₁) := by
  grind [D.scale_inequalities, HasLogBound, exp_log, towerExp_le]

lemma hasLogUpper_of_abs_le [D.HasLogUpper F l] (hGF : |G| ≤ F) : D.HasLogUpper G l :=
  D.hasLogUpper_iff.2 (hGF.trans ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance)))

lemma hasLogUpper_of_le_of_nonneg [D.HasLogUpper F l] (hGF : G ≤ F) (hG : 0 ≤ G) :
    D.HasLogUpper G l :=
  hasLogUpper_of_abs_le ((abs_of_nonneg hG).trans_le hGF)

instance [D.HasLogUpper F l] : D.HasLogUpper |F| l := by grind [HasLogBound]

instance [D.HasLogUpper F l] [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1) :=
  hasLogUpper_of_abs_le (abs_sub F G)

instance (priority := low) [D.HasLogUpper F l] [D.HasLogLower F l'] :
    D.HasLogUpper (Real.log F) (max (99 + Real.log D.logB) (max l (-l') - 99 * D.logB) + 1) := by
  have h_pos : 0 < F := HasLogBound.pos D
  have h_lower : l' ≤ Real.log F :=
    (le_log_iff_exp_le h_pos).2 (D.hasLogLower_iff.1 inferInstance)
  have h_upper : Real.log F ≤ l :=
    (log_le_iff_le_exp h_pos).2 ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))
  have h_abs : |Real.log F| ≤ max l (-l') :=
    abs_le.2 ⟨by linarith [le_max_right l (-l')], h_upper.trans (le_max_left l (-l'))⟩
  have h_le : |Real.log F| ≤ 99 * D.logB + exp (max l (-l') - 99 * D.logB) := by
    linarith [add_one_le_exp (max l (-l') - 99 * D.logB)]
  exact hasLogUpper_of_abs_le h_le

end

lemma hasLogUpper_of_le [D.HasLogUpper A l] (hBA : B ≤ A) : D.HasLogUpper B l :=
  hasLogUpper_of_le_of_nonneg (Nat.cast_le.2 hBA) B.cast_nonneg

lemma hasLogLower_of_le [D.HasLogLower G l'] (hGF : G ≤ F) : D.HasLogLower F l' :=
  D.hasLogLower_iff.2 ((D.hasLogLower_iff.1 inferInstance).trans hGF)

/-! ### Comparing two quantities by their exponents -/

section

variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']

include D
protected lemma lt_of_hasLogBound
    (h_exp : l < l' := by
      clear_aux_decl
      clear * - D
      repeat clear ‹_›
      grind [D.scale_inequalities]) :
    F < G :=
  calc F ≤ |F| := le_abs_self F
    _ ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    _ < exp l' := exp_lt_exp.2 h_exp
    _ ≤ G := D.hasLogLower_iff.1 inferInstance

protected lemma le_of_hasLogBound
    (h_exp : l < l' := by
      clear_aux_decl
      clear * - D
      repeat clear ‹_›
      grind [D.scale_inequalities]) :
    F ≤ G := (D.lt_of_hasLogBound h_exp).le

lemma nat_lt_of_hasLogBound
    (h_exp : l < l' := by
      clear_aux_decl
      clear * - D
      repeat clear ‹_›
      grind [D.scale_inequalities]) :
    A < B := Nat.cast_lt.mp (D.lt_of_hasLogBound h_exp)

lemma nat_le_of_hasLogBound
    (h_exp : l < l' := by
      clear_aux_decl
      clear * - D
      repeat clear ‹_›
      grind [D.scale_inequalities]) :
    A ≤ B := (D.nat_lt_of_hasLogBound h_exp).le

end

instance : HasLogBound D u π (if u then 4 else 0) := by
  grind [two_le_pi, pi_le_four, HasLogBound, exp_zero, add_one_le_exp]

instance : HasLogBound D u D.m (D.logX / 2 + (if u then 2 else 0)) :=
  .of_mem_Icc (exp (D.logX / 2)) (2 * exp (D.logX / 2)) D.m_mem
    (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u D.r (5 * D.logX + (if u then 3 else 0)) :=
  .of_mem_Icc (exp (5 * D.logX)) (3 * exp (5 * D.logX)) D.r_mem
    (by cases u <;> grind [D.scale_inequalities])

instance : D.HasLogUpper P.constantBound P.constantBound :=
  D.hasLogUpper_iff.2 (by
    rw [abs_of_nonneg (by linarith [(le_constantBound (P := P)).1])]
    linarith [add_one_le_exp P.constantBound])

instance instNeZeroDegM'' : NeZero P.degM'' := ⟨P.degM''_pos.ne'⟩

instance instNeZeroRamifiedRad : NeZero P.ramifiedRad := ⟨P.ramifiedRad_pos.ne'⟩

instance : HasLogBound D u P.degM'' (if u then P.constantBound else 0) :=
  .of_mem_Icc 1 P.constantBound ⟨mod_cast P.degM''_pos, (le_constantBound (P := P)).2.2.2.1⟩
    (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u P.absDiscBase (if u then P.constantBound else 0) :=
  .of_mem_Icc 1 P.constantBound ⟨mod_cast P.absDiscBase_pos, (le_constantBound (P := P)).2.2.2.2.2.2.1⟩
    (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u P.ramifiedRad (if u then P.constantBound else 0) :=
  .of_mem_Icc 1 P.constantBound ⟨mod_cast P.ramifiedRad_pos, (le_constantBound (P := P)).2.2.2.2.2.1⟩
    (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u P.q₀ (if u then P.constantBound else 0) :=
  .of_mem_Icc 1 P.constantBound ⟨mod_cast P.q₀_pos, (le_constantBound (P := P)).2.1⟩
    (by cases u <;> grind [D.scale_inequalities])

/-! ### Ranks, rank floor, tower invariants, and `rootDisc` -/

lemma ten_thousand_le_m : 10000 ≤ D.m := D.nat_le_of_hasLogBound

/-- The rank floor `max 10000 (6 * P.g + 16) ≤ D.m`. -/
lemma rankFloor_le_m : P.rankFloor ≤ D.m := by
  refine max_le D.ten_thousand_le_m ?_
  have h1 : (6 * P.g + 16 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).2.2.2.2.2.2.2.1
  have h2 : P.constantBound ≤ D.m := D.le_of_hasLogBound
  exact_mod_cast h1.trans h2

@[grind! .]
lemma r_add_one : D.r + 1 = D.k + D.m := by
  have h_le : D.m ≤ D.r + 1 := D.nat_le_of_hasLogBound
  rw [k, Nat.sub_add_cancel h_le]

lemma k_le_r : D.k ≤ D.r := by grind [ten_thousand_le_m]

instance : HasLogBound D u D.k (5 * D.logX + (if u then 3 else -2)) := by
  have m_le : D.m ≤ (D.r / 2 : ℝ) := D.le_of_hasLogBound
  have h_mem : (D.k : ℝ) ∈ Set.Icc (D.r / 2 : ℝ) D.r := by
    grind [ten_thousand_le_m, k, Nat.cast_sub, Nat.one_le_cast]
  exact .of_mem_Icc (D.r / 2) D.r h_mem (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u D.t (5 * D.logX + (if u then 8 else 0)) := by
  rw [t]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance [HasLogBound D u (D.m ^ 22) l] : HasLogBound D u (ofNat(2) ^ D.towerExp) l := by
  obtain ⟨e, hm, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  have h_pow : (2 : ℝ) ^ D.towerExp = D.m ^ 22 := by simp [hm, hs, pow_mul]
  rwa [h_pow]

instance :
    HasLogBound D u (towerDeg D.towerExp)
      (11 * D.logX + (if u then Real.log D.logB / 5 else 0)) := by
  have h_succ : D.HasLogUpper (D.towerExp + 1 : ℕ) (max (Real.log D.logX₁) 1 + 1) :=
    .of_lower_of_upper (by grind [D.scale_inequalities])
  have h_pow : D.HasLogUpper (3 ^ Nat.log 3 D.towerExp : ℕ) (max (Real.log D.logX₁) 1 + 1) :=
    D.hasLogUpper_of_le (Nat.pow_log_le_add_one 3 D.towerExp)
  rw [towerDeg, pow_add]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance hasLogBound_f :
    HasLogBound D u D.f (11 * D.logX + if u then Real.log D.logB / 5 + P.constantBound else 0) := by
  rw [f, P.numInfPlaces_E]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ S)

instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + (if u then 12 else 0)) := by
  rw [n]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance (i : Fin 2) : HasLogBound D u (D.levelPrime i) ((if u then 11 else 10) * D.logB) :=
  .of_mem_Icc (D.b ^ 10) (D.b ^ 11) (D.levelPrime_mem i)
    (by cases u <;> grind [D.scale_inequalities])

lemma M_mem_Icc : (D.M : ℝ) ∈ Set.Icc (D.b ^ 20) (D.b ^ 22) := by
  rw [M, Nat.cast_mul]
  constructor
  · grw [← (D.levelPrime_mem 0).1, ← (D.levelPrime_mem 1).1, ← pow_add]
  · grw [(D.levelPrime_mem 0).2, (D.levelPrime_mem 1).2, ← pow_add]

instance : HasLogBound D u D.M ((if u then 22 else 20) * D.logB) := by
  rw [M]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u D.halfGap (40 * D.logX + (if u then 25 else 0)) := by
  rw [halfGap]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u D.gap (40 * D.logX + (if u then 27 else 0)) := by
  rw [gap]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u D.a (D.logB + D.logX) := by
  rw [cast_a]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u D.natB D.logB := by
  rw [cast_natB]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance : HasLogBound D u D.offWeight (D.logB - D.logX₁ + D.logX) := by
  rw [cast_offWeight]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

instance {κ : Type*} {S : Finset κ} {v : κ → ℝ} [D.HasLogUpper #S l]
    [hv : ∀ y : κ, D.HasLogUpper (v y) l'] :
    D.HasLogUpper (∑ y ∈ S, v y) (l + l') := by
  have h_term : ∀ y ∈ S, |v y| ≤ exp l' := fun y _ ↦ D.hasLogUpper_iff.1 (hv y)
  have h_sum : |∑ y ∈ S, v y| ≤ #S * exp l' :=
    calc |∑ y ∈ S, v y| ≤ ∑ y ∈ S, |v y| := abs_sum_le_sum_abs v S
      _ ≤ ∑ _y ∈ S, exp l' := sum_le_sum h_term
      _ = #S * exp l' := by simp
  exact hasLogUpper_of_abs_le h_sum

instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (Real.log (F * G)) l := by
  grind [HasLogBound, log_mul]

instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (Real.log (F ^ A)) l := by simpa

instance [D.HasLogUpper (A * Real.log A) l] : D.HasLogUpper (Real.log A.factorial) l := by
  have h_le : Real.log A.factorial ≤ Real.log (A ^ A) := by
    grw [Nat.factorial_le_pow, Nat.cast_pow]
  exact hasLogUpper_of_le_of_nonneg h_le (log_natCast_nonneg A.factorial)

lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := D.nat_le_of_hasLogBound

@[simp]
lemma k_pos : 0 < D.k := by
  have h_one : 1 ≤ D.k := D.nat_le_of_hasLogBound
  exact h_one

lemma n_mono : Monotone D.n := fun i j hij ↦ by
  simp only [n]
  gcongr

lemma k_even : Even D.k := by grind

attribute [grind] t gap

attribute [grind =] liftWeight_eq

lemma t_odd : Odd D.t := by grind

lemma r_add_six_le_t : D.r + 6 ≤ D.t := by
  obtain ⟨e, hr⟩ : ∃ e : ℕ, D.r = 3 ^ (e + 1) := D.exists_r_eq_three_pow
  have h_three : 3 ≤ D.r := by
    rw [hr]
    exact Nat.le_self_pow e.succ_ne_zero 3
  rw [t]
  omega

lemma k_add_t_add_one_le_halfGap : D.k + D.t + 1 ≤ D.halfGap := D.nat_le_of_hasLogBound

lemma ramifiedRad_le_k_mul_t : P.ramifiedRad ≤ D.k * D.t := D.nat_le_of_hasLogBound

lemma ramifiedRad_lt_x₁ : (P.ramifiedRad : ℝ) < D.x₁ := D.lt_of_hasLogBound

lemma nSharp_mem_Icc : (D.nSharp : ℝ) ∈ Set.Icc (6 * D.b / D.k) (7 * D.b / D.k) := by
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  have h1 : (1 : ℝ) ≤ D.b / D.k := D.le_of_hasLogBound
  refine ⟨Nat.le_ceil _, ?_⟩
  have hlt : (D.nSharp : ℝ) < 6 * D.b / D.k + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_div_assoc] at hlt ⊢
  linarith

attribute [grind! .] k_add_t_add_one_le_halfGap k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t

/-! ### Tower exponent, `f`, `q₂`, `rootDisc`, and class number -/

lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  obtain ⟨e, -, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  omega

lemma x₁_pow_le_sqrt_b : D.x₁ ^ (3 * l₀ D.towerExp ^ 2) ≤ √D.b := by
  have hl₀_le : (l₀ D.towerExp : ℝ) ≤ 81 * D.towerExp := mod_cast l₀_le_mul D.towerExp_ne_zero
  have h_logX₁_pos : 0 < D.logX₁ := HasLogBound.pos D
  rw [x₁, b, ← exp_natCast_mul, ← exp_half, exp_le_exp]
  push_cast
  calc 3 * (l₀ D.towerExp : ℝ) ^ 2 * D.logX₁ ≤ 3 * (81 * D.towerExp) ^ 2 * D.logX₁ := by gcongr
    _ ≤ D.logB / 2 := D.le_of_hasLogBound

lemma m_pow_eq_two_pow_towerExp : D.m ^ 22 = 2 ^ D.towerExp := by
  obtain ⟨e, hm, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  rw [hm, hs, pow_mul]

lemma m_pow_le_two_pow_l₀ : D.m ^ 594 ≤ 2 ^ l₀ D.towerExp :=
  calc D.m ^ 594 = (D.m ^ 22) ^ 27 := by rw [← pow_mul]
    _ = 2 ^ (27 * D.towerExp) := by rw [m_pow_eq_two_pow_towerExp, ← pow_mul, mul_comm]
    _ ≤ 2 ^ l₀ D.towerExp := Nat.pow_le_pow_right two_pos (mul_lt_l₀ D.towerExp).le

lemma f_mem_Icc : D.f ∈ Set.Icc (D.m ^ 22) (P.degM'' * D.q₁) := by
  rw [show D.f = towerDeg D.towerExp * P.degM'' from P.numInfPlaces_E D.towerExp]
  constructor
  · calc D.m ^ 22 = 2 ^ D.towerExp := D.m_pow_eq_two_pow_towerExp
      _ ≤ towerDeg D.towerExp := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ towerDeg D.towerExp * P.degM'' := Nat.le_mul_of_pos_right _ P.degM''_pos
  · rw [q₁, mul_comm (towerDeg D.towerExp), Parameters.q₁]
    exact Nat.mul_le_mul_left P.degM'' (Nat.le_mul_of_pos_left _ P.q₀_pos)

lemma f_even : Even D.f := by
  rw [f, P.numInfPlaces_E, towerDeg]
  simp [Nat.even_pow, D.towerExp_ne_zero]

lemma q₂_le : (P.q₂ D.towerExp : ℝ) ≤ D.x ^ (33 * P.q₀) := by
  have h_exponent : (D.towerExp + 6 : ℝ) ≤ 33 * D.logX := by
    linarith [D.towerExp_le, D.constantBound_le, D.mul_log_logB_le_logX,
      (le_constantBound (P := P)).1]
  calc (P.q₂ D.towerExp : ℝ) = (P.q₀ : ℝ) ^ (D.towerExp + 6) := by rw [Parameters.q₂, Nat.cast_pow]
    _ ≤ exp (P.q₀ : ℕ) ^ (D.towerExp + 6) := by
      gcongr
      linarith only [add_one_le_exp (P.q₀ : ℝ)]
    _ = exp ((D.towerExp + 6) * (P.q₀ : ℕ)) := by
      rw [← exp_natCast_mul, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ exp (33 * D.logX * (P.q₀ : ℕ)) := by gcongr
    _ = D.x ^ (33 * P.q₀) := by simp [← exp_natCast_mul, mul_right_comm]

/-- Unconditional root-discriminant range `x¹⁰ ≤ rd_E ≤ x¹²` via `two_pow_le_rootDiscr` and
`rootDiscr_le_absDiscBase_mul_q₁`. -/
lemma rootDisc_mem_Icc : D.rootDisc ∈ Set.Icc (D.x ^ 10) (D.x ^ 12) := by
  constructor
  · calc D.x ^ 10 ≤ (2 : ℝ) ^ D.towerExp := D.le_of_hasLogBound
      _ ≤ D.rootDisc := P.two_pow_le_rootDiscr D.towerExp
  · calc D.rootDisc ≤ (P.absDiscBase * P.q₁ D.towerExp : ℕ) :=
          P.rootDiscr_le_absDiscBase_mul_q₁ D.towerExp
      _ ≤ D.x ^ 12 := D.le_of_hasLogBound

instance : HasLogBound D u D.rootDisc ((if u then 12 else 10) * D.logX) :=
  .of_mem_Icc (D.x ^ 10) (D.x ^ 12) D.rootDisc_mem_Icc
    (by cases u <;> grind [D.scale_inequalities])

lemma log_classNumber_le : log (NumberField.classNumber D.E) ≤ D.x ^ 30 := by
  have h_discr : ((NumberField.discr D.E).natAbs : ℝ) = (D.rootDisc ^ D.f) ^ 2 := by
    have hdeg : Module.finrank ℚ D.E = 2 * D.f := New.finrank_eq_two_mul_card_infinitePlace D.E
    have hpos : (0 : ℝ) < Module.finrank ℚ D.E := mod_cast Module.finrank_pos (R := ℚ) (M := D.E)
    rw [rootDisc, NumberField.rootDiscr_def, ← pow_mul, mul_comm D.f 2, ← hdeg,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpos.ne',
      Real.rpow_one, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h_bound : (NumberField.classNumber D.E : ℝ) ≤
      (2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1) := by
    rw [f, ← New.finrank_eq_two_mul_card_infinitePlace, ← h_discr]
    exact_mod_cast New.classNumber_le D.E
  have hlog2 : log 2 ≤ 1 := by
    rw [log_le_iff_le_exp two_pos]
    exact exp_one_gt_two.le
  have hlogrd : log D.rootDisc ≤ 12 * D.logX := by
    have h2 := D.rootDisc_mem_Icc.2
    have hrd_pos : 0 < D.rootDisc := New.rootDiscr_pos D.E
    simpa [x, log_pow] using log_le_log hrd_pos h2
  have hlog_step : log ((2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1)) ≤
      (2 * D.f + 1) * (2 * D.f * (1 + 12 * D.logX)) := by
    have hrd_pos : 0 < D.rootDisc := New.rootDiscr_pos D.E
    rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    push_cast
    have h_in : 2 * (D.f : ℝ) * log 2 + 2 * ((D.f : ℝ) * log D.rootDisc) ≤
        2 * (D.f : ℝ) * (1 + 12 * D.logX) := by
      nlinarith [hlog2, hlogrd, (show (0 : ℝ) ≤ D.f from Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left h_in (by positivity)
  have hlogX_le : 1 + 12 * D.logX ≤ D.x := by
    have h1 : (1 : ℝ) + 12 * D.logX ≤ 13 * D.logX := by
      have := D.scale_inequalities
      have := (le_constantBound (P := P)).1
      linarith
    have h2 : 13 * D.logX ≤ D.x := by
      have h13 : (13 : ℝ) * D.logX ≤ D.logX₁ := by linarith [D.scale_inequalities.2.2.1]
      have h_exp : 13 * D.logX ≤ exp D.logX := by
        have hx100 : 100 ≤ D.logX := by
          have := D.scale_inequalities
          have := (le_constantBound (P := P)).1
          linarith
        have hsq := add_one_le_exp (D.logX / 2)
        have : exp D.logX = exp (D.logX / 2) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
        nlinarith [exp_pos (D.logX / 2)]
      exact h_exp
    linarith
  have h_final : (2 * (D.f : ℝ) + 1) * (2 * D.f * D.x) ≤ D.x ^ 30 := D.le_of_hasLogBound
  calc log (NumberField.classNumber D.E)
      ≤ log ((2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1)) :=
        log_le_log (mod_cast NumberField.classNumber_pos D.E) h_bound
    _ ≤ (2 * D.f + 1) * (2 * D.f * (1 + 12 * D.logX)) := hlog_step
    _ ≤ (2 * D.f + 1) * (2 * D.f * D.x) := by gcongr
    _ ≤ D.x ^ 30 := h_final

/-! ### Weights, level `N`, and averaged / `(S∞)` period bounds -/

lemma weight_mem_Icc (σ : D.Φ) : (D.weight σ : ℝ) ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  have h_le : (D.a / D.x₁ : ℝ) ≤ D.a / D.x := D.le_of_hasLogBound
  rw [cast_weight]
  split_ifs
  exacts [⟨h_le, le_rfl⟩, ⟨le_rfl, h_le⟩]

instance (σ : D.Φ) : D.HasLogBound u (D.weight σ) (D.logB + if u then 0 else -D.logX₁) :=
  .of_mem_Icc (D.a / D.x₁) (D.a / D.x) (D.weight_mem_Icc σ)
    (by cases u <;> grind [D.scale_inequalities])

lemma weight_le_b (σ : D.Φ) : (D.weight σ : ℝ) ≤ D.b :=
  (D.weight_mem_Icc σ).2.trans_eq <| by rw [cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX)]

lemma weight_add_x_pow_le_two_mul_b (σ : D.Φ) : (D.weight σ : ℝ) + D.x ^ 42 ≤ 2 * D.b := by
  have h_pow : D.x ^ 42 ≤ D.b := D.le_of_hasLogBound
  linarith [D.weight_le_b σ]

lemma weight_le_liftWeight_sub (j : ℕ) (σ : D.Φ) :
    (D.weight σ : ℝ) ≤ D.liftWeight j σ - D.halfGap := by
  have h_nonneg : (0 : ℝ) ≤ j * D.gap := by positivity
  rw [liftWeight_eq]
  push_cast
  linarith

lemma shiftedWeight_mem_Icc {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    (D.shiftedWeight i σ : ℝ) ∈ Icc (D.weight σ : ℝ) (D.weight σ + D.x ^ 42) := by
  have h_gap : ((4 * D.m + 1) * D.halfGap : ℝ) ≤ D.x ^ 42 := D.le_of_hasLogBound
  have hi_real : (i : ℝ) ≤ 4 * D.m := mod_cast hi
  rw [shiftedWeight]
  push_cast
  exact ⟨le_add_of_nonneg_right (by positivity), by grw [hi_real, h_gap]⟩

lemma log_shiftedWeight_le {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    log (D.shiftedWeight i σ) ≤ log (D.weight σ) + D.x⁻¹ := by
  have h_pos : (0 : ℝ) < D.weight σ := HasLogBound.pos D
  have h_pow : D.x ^ 42 ≤ D.weight σ * D.x⁻¹ := D.le_of_hasLogBound
  obtain ⟨h_lower, h_upper⟩ := D.shiftedWeight_mem_Icc hi σ
  rw [log_le_iff_le_exp (h_pos.trans_le h_lower), exp_add, exp_log h_pos]
  calc (D.shiftedWeight i σ : ℝ) ≤ D.weight σ + D.x ^ 42 := h_upper
    _ ≤ D.weight σ * (D.x⁻¹ + 1) := by linarith
    _ ≤ D.weight σ * exp D.x⁻¹ := by grw [add_one_le_exp]

lemma liftWeight_le_weight_add {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ D.weight σ + D.x ^ 42 :=
  (D.shiftedWeight_mem_Icc (by omega) σ).2

lemma liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ 2 * D.b :=
  (D.liftWeight_le_weight_add hj σ).trans (D.weight_add_x_pow_le_two_mul_b σ)

instance (σ : D.Φ) : D.HasLogUpper (D.liftWeight 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.liftWeight_le_two_mul_b (Nat.zero_le (2 * D.m)) σ)
    (D.liftWeight 0 σ).cast_nonneg

instance (j : ℕ) (σ : D.Φ) {l : ℝ} [D.HasLogLower (D.weight σ) l] :
    D.HasLogLower (D.liftWeight j σ) l :=
  D.hasLogLower_of_le <| (D.weight_le_liftWeight_sub j σ).trans
    (sub_le_self _ D.halfGap.cast_nonneg)

lemma log_liftWeight_le {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    log (D.liftWeight j σ) ≤ log (D.weight σ) + D.x⁻¹ :=
  D.log_shiftedWeight_le (i := 2 * j) (by omega) σ

instance : D.HasLogBound u (P.bigOmega D.towerExp) (if u then 0 else -13 * D.logX) := by
  have h_small : |P.logDerivConst| + 6 ≤ D.logX := by
    have hc : |P.logDerivConst| ≤ P.constantBound := (le_constantBound (P := P)).2.2.2.2.2.2.2.2.1
    have hlog : 1e12 * P.constantBound ≤ log D.logB := D.constantBound_le
    have hx : 100 * log D.logB ≤ D.logX := D.mul_log_logB_le_logX
    have h64 : 64 ≤ P.constantBound := (le_constantBound (P := P)).1
    linarith
  have hpos : 0 < P.bigOmega D.towerExp := P.bigOmega_pos D.towerExp
  have hrd_pos : 0 < D.rootDisc := New.rootDiscr_pos D.E
  obtain ⟨hrd_lo, hrd_hi⟩ := D.rootDisc_mem_Icc
  have hc_abs := abs_le.1 (le_refl |P.logDerivConst|)
  have h2pi_lo : 1 ≤ 2 * π := by linarith [two_le_pi]
  have h2pi_hi : 2 * π ≤ exp 4 := by
    have h4 : (4 : ℝ) + 1 ≤ exp 4 := add_one_le_exp 4
    have h2 : exp 2 ^ 2 = exp 4 := by rw [← exp_natCast_mul]; norm_num
    have h1 : (3 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
    nlinarith [pi_le_four]
  cases u
  · refine D.hasLogLower_iff.2 ?_
    change exp (-13 * D.logX) ≤ exp P.logDerivConst * (2 * π / D.rootDisc)
    have h1 : exp (-13 * D.logX) = exp (-D.logX) * (1 / exp (12 * D.logX)) := by
      rw [one_div, ← exp_neg, ← exp_add]; ring_nf
    rw [h1]
    have h_exp_c : exp (-D.logX) ≤ exp P.logDerivConst := exp_le_exp.2 (by linarith)
    have h_div : 1 / exp (12 * D.logX) ≤ 2 * π / D.rootDisc := by
      rw [div_le_div_iff₀ (exp_pos _) hrd_pos]
      calc 1 * D.rootDisc ≤ 1 * D.x ^ 12 := by linarith
        _ = exp (12 * D.logX) := by rw [one_mul, x, ← exp_natCast_mul]; norm_num
        _ ≤ 2 * π * exp (12 * D.logX) := by nlinarith [exp_pos (12 * D.logX)]
    exact mul_le_mul h_exp_c h_div (by positivity) (exp_pos _).le
  · refine D.hasLogUpper_iff.2 ?_
    simp only [ite_true]
    rw [abs_of_pos hpos, exp_zero]
    change exp P.logDerivConst * (2 * π / D.rootDisc) ≤ 1
    have h_rd_eq : D.x ^ 10 = exp (10 * D.logX) := by rw [x, ← exp_natCast_mul]; norm_num
    calc exp P.logDerivConst * (2 * π / D.rootDisc)
        ≤ exp P.logDerivConst * (exp 4 / exp (10 * D.logX)) := by
          gcongr
          rwa [← h_rd_eq]
      _ = exp (P.logDerivConst + 4 - 10 * D.logX) := by
          rw [← exp_sub, ← exp_add, add_sub_assoc]
      _ ≤ exp 0 := exp_le_exp.2 (by linarith)
      _ = 1 := exp_zero

def logLevelTarget : ℝ :=
  P.logLevelMin D.towerExp D.m D.weight D.M D.logB

lemma logLevelTarget_mem_Icc : D.logLevelTarget ∈ Icc (D.m * D.logB) (24 * D.m * D.logB) := by
  have h_one_le_weight (τ : D.Φ) : (1 : ℝ) ≤ D.weight τ := D.le_of_hasLogBound
  have h_two_le_m : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  exact P.logLevelMin_mem_Icc h_two_le_m D.le_of_hasLogBound
    (fun τ ↦ ⟨h_one_le_weight τ, D.weight_le_b τ⟩) D.M_mem_Icc D.le_of_hasLogBound

lemma log_N_mem_Icc_logLevelTarget :
    Real.log D.N ∈ Icc D.logLevelTarget (D.logLevelTarget + √D.logB) :=
  D.log_N_mem

lemma log_N_mem_Icc : Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  have h_sqrt : √D.logB ≤ 6 * D.m * D.logB := D.le_of_hasLogBound
  obtain ⟨h_min_ge, h_min_le⟩ := D.logLevelTarget_mem_Icc
  obtain ⟨h_log_ge, h_log_le⟩ := D.log_N_mem_Icc_logLevelTarget
  constructor <;> linarith

instance :
    D.HasLogBound u (Real.log D.N) (D.logX / 2 + Real.log D.logB + (if u then 32 else 0)) :=
  .of_mem_Icc (D.m * D.logB) (30 * D.m * D.logB) D.log_N_mem_Icc
    (by cases u <;> grind [D.scale_inequalities])

instance : D.HasLogLower D.N (101 * D.logB) := by
  have h_log : 101 * D.logB ≤ Real.log D.N := D.le_of_hasLogBound
  exact D.hasLogLower_iff.2 ((Real.le_log_iff_exp_le (HasLogBound.pos D)).1 h_log)

lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N :=
  ⟨D.lt_of_hasLogBound, D.lt_of_hasLogBound⟩

lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by
  simpa using le_of_abs_le (D.hasLogUpper_iff.1
    (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))

lemma log_M_div_bigOmega_mem_Icc :
    log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  have h_lower : D.b ^ 20 ≤ D.M / P.bigOmega D.towerExp :=
    D.M_mem_Icc.1.trans (le_div_self (by positivity) (P.bigOmega_pos D.towerExp) D.bigOmega_le_one)
  have h_upper : D.M / P.bigOmega D.towerExp ≤ D.b ^ 23 := D.le_of_hasLogBound
  constructor
  · simpa using log_le_log (by positivity) h_lower
  · simpa using log_le_log (HasLogBound.pos D) h_upper

lemma abs_log_M_mul_rootDisc_le : |log (D.M * D.rootDisc / (2 * π))| ≤ 23 * D.logB := by
  have h_lower : 1 ≤ D.M * D.rootDisc / (2 * π) := D.le_of_hasLogBound
  have h_upper : D.M * D.rootDisc / (2 * π) ≤ D.b ^ 23 := D.le_of_hasLogBound
  rw [abs_of_nonneg (log_nonneg h_lower)]
  simpa using log_le_log (one_pos.trans_le h_lower) h_upper

/-- Pointwise period control: any positive `Ω_jet` obeying
`|log (Ω_jet * rd_E)| ≤ P.C_Omega` satisfies `Ω_jet ≤ 1` and
`log (D.M / Ω_jet) ∈ [20 log b, 23 log b]`. -/
lemma log_M_div_omegaJet_mem_Icc {Ω_jet : ℝ} (hΩ_pos : 0 < Ω_jet)
    (hS : |log (Ω_jet * D.rootDisc)| ≤ P.C_Omega) :
    Ω_jet ≤ 1 ∧ log (D.M / Ω_jet) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  have hrd_pos : 0 < D.rootDisc := New.rootDiscr_pos D.E
  have hM_pos : (0 : ℝ) < D.M := mod_cast NeZero.pos D.M
  have hC : P.C_Omega ≤ D.logX := by
    have h1 := (le_constantBound (P := P)).2.2.2.2.2.2.2.2.2.1
    have h2 := D.constantBound_le
    have h3 := D.mul_log_logB_le_logX
    have h4 := (le_constantBound (P := P)).1
    linarith
  have hlog_rd : log D.rootDisc ∈ Icc (10 * D.logX) (12 * D.logX) := by
    obtain ⟨h1, h2⟩ := D.rootDisc_mem_Icc
    exact ⟨by simpa using log_le_log (by positivity) h1,
      by simpa using log_le_log hrd_pos h2⟩
  have hlog_prod : log (Ω_jet * D.rootDisc) = log Ω_jet + log D.rootDisc :=
    log_mul hΩ_pos.ne' hrd_pos.ne'
  obtain ⟨hS_lo, hS_hi⟩ := abs_le.1 hS
  have hlogΩ_hi : log Ω_jet ≤ 0 := by linarith [hlog_rd.1, D.scale_inequalities.2.1]
  have hlogΩ_lo : -13 * D.logX ≤ log Ω_jet := by linarith [hlog_rd.2]
  have hΩ_le : Ω_jet ≤ 1 := by
    simpa [Real.exp_zero] using (Real.log_le_iff_le_exp hΩ_pos).1 hlogΩ_hi
  have hlogM : log D.M ∈ Icc (20 * D.logB) (22 * D.logB) := by
    obtain ⟨h1, h2⟩ := D.M_mem_Icc
    exact ⟨by simpa using log_le_log (by positivity) h1,
      by simpa using log_le_log hM_pos h2⟩
  have h13x : 13 * D.logX ≤ D.logB := by
    have := D.scale_inequalities
    linarith
  refine ⟨hΩ_le, ?_⟩
  rw [log_div hM_pos.ne' hΩ_pos.ne']
  exact ⟨by linarith [hlogM.1], by linarith [hlogM.2]⟩

/-! ### Bridge to `ScaleDatum` -/

/-- The numeric shadow `ScaleDatum P.degM'' P.constantBound` extracted from admissible tower data `D`. -/
def toScaleDatum : ScaleDatum P.degM'' P.constantBound where
  x := D.natX
  x₁ := D.natX₁
  b := D.natB
  m := D.m
  nA := D.aPlaces.card
  nB := D.bPlaces.card
  f := D.f
  loglog_b := by
    have hlogB : log (D.natB : ℝ) = D.logB := by rw [← D.exp_logB, log_exp]
    rw [hlogB]
    simpa [show (10 : ℝ) ^ 12 = 1e12 by norm_num] using D.constantBound_le
  logb_pow_le := by
    have hlogB : log (D.natB : ℝ) = D.logB := by rw [← D.exp_logB, log_exp]
    have hlogB_pos : 0 < D.logB := HasLogBound.pos D
    rw [hlogB, ← D.exp_logX]
    calc D.logB ^ 100 = exp (100 * log D.logB) := by
          rw [show (100 : ℝ) * log D.logB = ((100 : ℕ) : ℝ) * log D.logB by norm_num,
            exp_natCast_mul, exp_log hlogB_pos]
      _ ≤ exp D.logX := exp_le_exp.2 D.mul_log_logB_le_logX
  x_pow_le := by
    rw [← D.exp_logX, ← D.exp_logX₁, ← exp_natCast_mul]
    exact exp_le_exp.2 (by push_cast; linarith [D.logX_le_logX₁])
  x₁_pow_le := by
    rw [← D.exp_logX₁, ← D.exp_logB, ← exp_natCast_mul]
    exact exp_le_exp.2 (by push_cast; linarith [D.logX₁_le_logB])
  m_mem := by
    have hsqrt : √(D.natX : ℝ) = exp (D.logX / 2) := by
      rw [← D.exp_logX, ← exp_half]
    rw [hsqrt]
    exact D.m_mem
  nB_pos := by
    by_contra h0
    have hcard0 : D.bPlaces.card = 0 := by omega
    have hle := D.towerDeg_le_card_bPlaces_mul
    rw [hcard0, Nat.cast_zero, zero_mul] at hle
    have hpos : (0 : ℝ) < towerDeg D.towerExp := mod_cast NeZero.pos (towerDeg D.towerExp)
    linarith
  nA_le := by
    have hlogB : log (D.natB : ℝ) = D.logB := by rw [← D.exp_logB, log_exp]
    rw [hlogB, P.card_aPlaces_eq_towerDeg D.towerExp]
    exact D.towerDeg_le_card_bPlaces_mul
  f_eq := by
    rw [f, P.numInfPlaces_E D.towerExp, P.card_aPlaces_eq_towerDeg D.towerExp, mul_comm]

end New.Tower.Data

end
