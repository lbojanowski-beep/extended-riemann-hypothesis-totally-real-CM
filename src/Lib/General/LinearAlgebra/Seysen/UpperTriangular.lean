module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Balanced halving reduction for upper-triangular real matrices

Given an `n × n` upper-triangular real matrix `R` (`n ≥ 1`) with positive diagonal entries
`r i = R i i > 0`, we construct an integer unit-upper-triangular matrix `U` (together with its
integer inverse `U_inv` and the real inverse `R'_inv` of `R' = R * U`) such that every column of
`R'` and every column of `(R')⁻ᵀ` satisfies the recursive Seysen-type norm bounds:

* `colNorm R' i ≤ seysenConst n * max_{t ≤ i} r t`,
* `colNorm (R'_invᵀ) i ≤ seysenConst n * max_{i ≤ t} (r t)⁻¹`,

where `seysenConst n = exp (2 * (log (2 * n)) ^ 2)`.
-/

@[expose] public section

open Finset Matrix Real

namespace Lib.Seysen

/-- A square matrix `A` is upper triangular if all entries strictly below the diagonal vanish. -/
def IsUpperTriangular {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j < i → A i j = 0

/-- A square matrix `U` is unit upper triangular if it is upper triangular with `1` on the
diagonal. -/
def IsUnitUpperTriangular {n : ℕ} {R : Type*} [Zero R] [One R]
    (U : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, U i i = 1) ∧ IsUpperTriangular U

/-- Squared Euclidean norm of column `j` of a real matrix `A`. -/
noncomputable def colNormSq {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (j : κ) : ℝ :=
  ∑ i : ι, (A i j) ^ 2

/-- Euclidean norm of column `j` of a real matrix `A`. -/
noncomputable def colNorm {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (j : κ) : ℝ :=
  Real.sqrt (colNormSq A j)

/-- Upper bound constant for the recursive upper-triangular halving construction:
`exp (2 * (log (2 * n)) ^ 2)`. -/
noncomputable def seysenConst (n : ℕ) : ℝ :=
  Real.exp (2 * (Real.log (2 * (n : ℝ))) ^ 2)

lemma seysenConst_pos (n : ℕ) : 0 < seysenConst n :=
  Real.exp_pos _

lemma seysenConst_one_ge_one : 1 ≤ seysenConst 1 := by
  dsimp [seysenConst]
  exact Real.one_le_exp (by positivity)

lemma seysenConst_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    seysenConst a ≤ seysenConst b := by
  dsimp [seysenConst]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have ha1 : (1 : ℝ) ≤ 2 * (a : ℝ) := by
    have : (1 : ℝ) ≤ a := Nat.one_le_cast.2 ha
    linarith
  have hlog_nn : 0 ≤ Real.log (2 * (a : ℝ)) := Real.log_nonneg ha1
  have hlog_le : Real.log (2 * (a : ℝ)) ≤ Real.log (2 * (b : ℝ)) :=
    Real.log_le_log (by linarith) (by gcongr)
  exact pow_le_pow_left₀ hlog_nn hlog_le 2

lemma colNorm_nonneg {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (j : κ) :
    0 ≤ colNorm A j :=
  Real.sqrt_nonneg _

lemma colNormSq_nonneg {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (j : κ) :
    0 ≤ colNormSq A j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma colNorm_sq {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (j : κ) :
    colNorm A j ^ 2 = colNormSq A j :=
  Real.sq_sqrt (colNormSq_nonneg A j)

lemma colNorm_eq_sqrt_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (j : κ) :
    colNorm A j = Real.sqrt (∑ i : ι, (A i j) ^ 2) :=
  rfl

lemma colNorm_of_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    colNorm A 0 = |A 0 0| := by
  simp [colNorm, colNormSq, Real.sqrt_sq_eq_abs]

private lemma colNorm_vector_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    Real.sqrt (∑ i, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i, (u i) ^ 2) + Real.sqrt (∑ i, (v i) ^ 2) := by
  have hu : 0 ≤ ∑ i, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs : (∑ i, u i * v i) ^ 2 ≤ (∑ i, (u i) ^ 2) * (∑ i, (v i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hprod : ∑ i, u i * v i ≤ Real.sqrt (∑ i, (u i) ^ 2) * Real.sqrt (∑ i, (v i) ^ 2) := by
    rw [← Real.sqrt_mul hu]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ i, (u i + v i) ^ 2 =
      (∑ i, (u i) ^ 2) + 2 * (∑ i, u i * v i) + (∑ i, (v i) ^ 2) := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

private lemma colNorm_vector_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    Real.sqrt (∑ i, (c * u i) ^ 2) = |c| * Real.sqrt (∑ i, (u i) ^ 2) := by
  simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma colNorm_vector_sum_le {ι : Type*} [Fintype ι] {α : Type*} (s : Finset α)
    (f : α → ι → ℝ) :
    Real.sqrt (∑ i, (∑ k ∈ s, f k i) ^ 2) ≤ ∑ k ∈ s, Real.sqrt (∑ i, (f k i) ^ 2) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (colNorm_vector_add_le (f a) (fun i => ∑ k ∈ s, f k i)).trans
      (add_le_add le_rfl ih)

/-- Euclidean norm of a linear combination of matrix columns bounded entrywise by `c`. -/
lemma colNorm_mul_le {ι ρ κ : Type*} [Fintype ι] [Fintype ρ] (M : Matrix ι ρ ℝ)
    (X : Matrix ρ κ ℝ) (j : κ) {c : ℝ}
    (hX : ∀ k : ρ, |X k j| ≤ c) :
    colNorm (M * X) j ≤ c * ∑ k : ρ, colNorm M k := by
  have h1 : colNorm (M * X) j =
      Real.sqrt (∑ i : ι, (∑ k : ρ, X k j * M i k) ^ 2) := by
    simp [colNorm, colNormSq, Matrix.mul_apply, mul_comm]
  rw [h1]
  refine (colNorm_vector_sum_le Finset.univ (fun k i => X k j * M i k)).trans ?_
  calc
    ∑ k : ρ, Real.sqrt (∑ i : ι, (X k j * M i k) ^ 2)
      = ∑ k : ρ, |X k j| * colNorm M k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [colNorm_vector_smul, colNorm, colNormSq]
    _ ≤ ∑ k : ρ, c * colNorm M k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hX k) (colNorm_nonneg M k)
    _ = c * ∑ k : ρ, colNorm M k := by rw [← Finset.mul_sum]

private lemma colNorm_neg {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℝ) (j : κ) :
    colNorm (-A) j = colNorm A j := by
  simp [colNorm, colNormSq]

private lemma colNorm_reindex_apply {ι κ ι' κ' : Type*} [Fintype ι] [Fintype ι']
    (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (A : Matrix ι κ ℝ) (j : κ) :
    colNorm (Matrix.reindex e₁ e₂ A) (e₂ j) = colNorm A j := by
  dsimp [colNorm, colNormSq]
  congr 1
  rw [← Equiv.sum_comp e₁]
  simp

private lemma reindex_mul_self {ι : Type*} {n : ℕ} [Fintype ι] {R : Type*} [Semiring R]
    (e : ι ≃ Fin n) (A B : Matrix ι ι R) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e]
  simp

private lemma colNorm_fromBlocks_inl {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₁ κ₂ ℝ) (C : Matrix ι₂ κ₁ ℝ) (D : Matrix ι₂ κ₂ ℝ)
    (i : κ₁) :
    colNorm (fromBlocks A B C D) (Sum.inl i) ≤ colNorm A i + colNorm C i := by
  have hsq : colNormSq (fromBlocks A B C D) (Sum.inl i) = colNormSq A i + colNormSq C i := by
    simp [colNormSq, Fintype.sum_sum_type]
  rw [colNorm, hsq]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (colNorm_nonneg A i) (colNorm_nonneg C i), ?_⟩
  rw [add_sq, colNorm_sq, colNorm_sq]
  linarith [mul_nonneg (colNorm_nonneg A i) (colNorm_nonneg C i)]

private lemma colNorm_fromBlocks_inr {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₁ κ₂ ℝ) (C : Matrix ι₂ κ₁ ℝ) (D : Matrix ι₂ κ₂ ℝ)
    (j : κ₂) :
    colNorm (fromBlocks A B C D) (Sum.inr j) ≤ colNorm B j + colNorm D j := by
  have hsq : colNormSq (fromBlocks A B C D) (Sum.inr j) = colNormSq B j + colNormSq D j := by
    simp [colNormSq, Fintype.sum_sum_type]
  rw [colNorm, hsq]
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (colNorm_nonneg B j) (colNorm_nonneg D j), ?_⟩
  rw [add_sq, colNorm_sq, colNorm_sq]
  linarith [mul_nonneg (colNorm_nonneg B j) (colNorm_nonneg D j)]

private lemma colNorm_fromBlocks_zero_inl {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ κ₁ ℝ) (B : Matrix ι₁ κ₂ ℝ) (D : Matrix ι₂ κ₂ ℝ) (i : κ₁) :
    colNorm (fromBlocks A B 0 D) (Sum.inl i) = colNorm A i := by
  simp [colNorm, colNormSq, Fintype.sum_sum_type]

private lemma colNorm_fromBlocks_zero_inr {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ κ₁ ℝ) (C : Matrix ι₂ κ₁ ℝ) (D : Matrix ι₂ κ₂ ℝ) (j : κ₂) :
    colNorm (fromBlocks A 0 C D) (Sum.inr j) = colNorm D j := by
  simp [colNorm, colNormSq, Fintype.sum_sum_type]

section BlockReindex

private lemma finSumFinEquiv_lt_inl_inl {k m : ℕ} (i i' : Fin k) :
    (finSumFinEquiv (Sum.inl i' : Fin k ⊕ Fin m)) <
      finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin m) ↔ i' < i := by
  rw [Fin.lt_def, Fin.lt_def]
  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]

private lemma not_finSumFinEquiv_lt_inr_inl {k m : ℕ} (i : Fin k) (j' : Fin m) :
    ¬ (finSumFinEquiv (Sum.inr j' : Fin k ⊕ Fin m)) <
      finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin m) := by
  rw [Fin.lt_def]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd]
  omega

private lemma finSumFinEquiv_lt_inr_inr {k m : ℕ} (j j' : Fin m) :
    (finSumFinEquiv (Sum.inr j' : Fin k ⊕ Fin m)) <
      finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin m) ↔ j' < j := by
  rw [Fin.lt_def, Fin.lt_def]
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
  omega

private lemma finSumFinEquiv_le_inl_inl {k m : ℕ} (a b : Fin k) :
    (finSumFinEquiv (Sum.inl a : Fin k ⊕ Fin m)) ≤
      finSumFinEquiv (Sum.inl b : Fin k ⊕ Fin m) ↔ a ≤ b := by
  rw [Fin.le_def, Fin.le_def]
  simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]

private lemma finSumFinEquiv_le_inl_inr {k m : ℕ} (a : Fin k) (b : Fin m) :
    (finSumFinEquiv (Sum.inl a : Fin k ⊕ Fin m)) ≤
      finSumFinEquiv (Sum.inr b : Fin k ⊕ Fin m) := by
  rw [Fin.le_def]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
    Fin.val_natAdd]
  omega

private lemma finSumFinEquiv_le_inr_inr {k m : ℕ} (a b : Fin m) :
    (finSumFinEquiv (Sum.inr a : Fin k ⊕ Fin m)) ≤
      finSumFinEquiv (Sum.inr b : Fin k ⊕ Fin m) ↔ a ≤ b := by
  rw [Fin.le_def, Fin.le_def]
  simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]
  omega

lemma isUpperTriangular_reindex_fromBlocks {k m n : ℕ} {R : Type*} [Zero R]
    (e : Fin k ⊕ Fin m ≃ Fin n)
    (he : ∀ a b : Fin k ⊕ Fin m, e b < e a ↔ finSumFinEquiv b < finSumFinEquiv a)
    {A : Matrix (Fin k) (Fin k) R} {B : Matrix (Fin k) (Fin m) R}
    {D : Matrix (Fin m) (Fin m) R}
    (hA : IsUpperTriangular A) (hD : IsUpperTriangular D) :
    IsUpperTriangular (Matrix.reindex e e (fromBlocks A B 0 D)) := by
  intro a b hba
  obtain ⟨a', rfl⟩ := e.surjective a
  obtain ⟨b', rfl⟩ := e.surjective b
  rw [he] at hba
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases a' with i | j <;> rcases b' with i' | j'
  · rw [finSumFinEquiv_lt_inl_inl] at hba
    simpa using hA i i' hba
  · exact absurd hba (not_finSumFinEquiv_lt_inr_inl i j')
  · simp
  · rw [finSumFinEquiv_lt_inr_inr] at hba
    simpa using hD j j' hba

lemma isUnitUpperTriangular_reindex_fromBlocks {k m n : ℕ} {R : Type*} [Zero R] [One R]
    (e : Fin k ⊕ Fin m ≃ Fin n)
    (he : ∀ a b : Fin k ⊕ Fin m, e b < e a ↔ finSumFinEquiv b < finSumFinEquiv a)
    {A : Matrix (Fin k) (Fin k) R} {B : Matrix (Fin k) (Fin m) R}
    {D : Matrix (Fin m) (Fin m) R}
    (hA : IsUnitUpperTriangular A) (hD : IsUnitUpperTriangular D) :
    IsUnitUpperTriangular (Matrix.reindex e e (fromBlocks A B 0 D)) := by
  refine ⟨fun a => ?_, isUpperTriangular_reindex_fromBlocks e he hA.2 hD.2⟩
  obtain ⟨a', rfl⟩ := e.surjective a
  rcases a' with i | j <;> simp [hA.1, hD.1]

end BlockReindex

section SeysenConstRecurrence

private lemma log_div_five_thirds_gt_half : (1 / 2 : ℝ) < Real.log (5 / 3 : ℝ) := by
  have h_e : Real.exp 1 < (5 / 3 : ℝ) ^ 2 := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog : (1 : ℝ) < Real.log ((5 / 3 : ℝ) ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h_e
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_div_three_halves_gt_third : (1 / 3 : ℝ) < Real.log (3 / 2 : ℝ) := by
  have h_e : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  have hlog : (1 : ℝ) < Real.log ((3 / 2 : ℝ) ^ 3) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h_e
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma exp_add_le_seysen (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) * seysenConst ((n + 1) / 2) ≤ seysenConst n := by
  set m : ℕ := (n + 1) / 2
  have hm1 : 1 ≤ m := by omega
  have h2m_ge : n ≤ 2 * m := by omega
  have hm_lt : m < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  suffices hdiff : Real.log (n : ℝ) ≤
      2 * ((Real.log (2 * (n : ℝ))) ^ 2 - (Real.log (2 * (m : ℝ))) ^ 2) by
    dsimp only [seysenConst]
    calc
      (n : ℝ) * Real.exp (2 * (Real.log (2 * (m : ℝ))) ^ 2)
        = Real.exp (Real.log (n : ℝ)) * Real.exp (2 * (Real.log (2 * (m : ℝ))) ^ 2) := by
            rw [Real.exp_log hn_pos]
      _ = Real.exp (Real.log (n : ℝ) + 2 * (Real.log (2 * (m : ℝ))) ^ 2) :=
            (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * (Real.log (2 * (n : ℝ))) ^ 2) :=
            Real.exp_le_exp.2 (by linarith)
  have hsq : (Real.log (2 * (n : ℝ))) ^ 2 - (Real.log (2 * (m : ℝ))) ^ 2 =
      (Real.log (2 * (n : ℝ)) - Real.log (2 * (m : ℝ))) *
        (Real.log (2 * (n : ℝ)) + Real.log (2 * (m : ℝ))) := by ring
  rw [hsq, ← Real.log_div h2n_pos.ne' h2m_pos.ne']
  by_cases hn2 : n = 2
  · subst hn2
    have hm_eq : m = 1 := rfl
    rw [hm_eq]
    have hlog2 := log_two_gt_half
    have h4 : Real.log (2 * ((2 : ℕ) : ℝ)) = 2 * Real.log 2 := by
      rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have h2 : Real.log (2 * ((1 : ℕ) : ℝ)) = Real.log 2 := by norm_num
    have hdiv : (2 * ((2 : ℕ) : ℝ)) / (2 * ((1 : ℕ) : ℝ)) = 2 := by norm_num
    have hcast2 : Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
    rw [h4, h2, hdiv, hcast2]
    nlinarith
  · by_cases hn3 : n = 3
    · subst hn3
      have hm_eq : m = 2 := rfl
      rw [hm_eq]
      have hdiv : (2 * ((3 : ℕ) : ℝ)) / (2 * ((2 : ℕ) : ℝ)) = 3 / 2 := by norm_num
      have h32 := log_div_three_halves_gt_third
      have h3_lt : Real.log ((3 : ℕ) : ℝ) < 2 := by
        have hlt : (3 : ℝ) < Real.exp 2 := by
          have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith
        have : ((3 : ℕ) : ℝ) < Real.exp 2 := by norm_num; exact hlt
        rwa [Real.log_lt_iff_lt_exp (by norm_num)]
      have h24_gt : 3 < Real.log (2 * ((3 : ℕ) : ℝ)) + Real.log (2 * ((2 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        have hlt : Real.exp 3 < 2 * ((3 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ)) := by
          have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
          have hpow : Real.exp 3 < 2.72 ^ 3 := by
            rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
            have hep : 0 < Real.exp 1 := Real.exp_pos 1
            nlinarith
          norm_num at hpow ⊢
          linarith
        calc
          (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
          _ < Real.log (2 * ((3 : ℕ) : ℝ) * (2 * ((2 : ℕ) : ℝ))) :=
              Real.log_lt_log (Real.exp_pos 3) hlt
      rw [hdiv]
      calc
        Real.log ((3 : ℕ) : ℝ) ≤ 2 := h3_lt.le
        _ = 2 * ((1 / 3 : ℝ) * 3) := by norm_num
        _ ≤ 2 * (Real.log (3 / 2 : ℝ) *
              (Real.log (2 * ((3 : ℕ) : ℝ)) + Real.log (2 * ((2 : ℕ) : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul h32.le h24_gt.le (by norm_num) ?_)
              (by norm_num)
            linarith
    · have hn4 : 4 ≤ n := by omega
      have h5m : 5 * m ≤ 3 * n := by omega
      have hratio : (5 / 3 : ℝ) ≤ (2 * (n : ℝ)) / (2 * (m : ℝ)) := by
        rw [le_div_iff₀ h2m_pos]
        have hnat : (5 : ℝ) * (2 * (m : ℝ)) ≤ 3 * (2 * (n : ℝ)) := by
          exact_mod_cast (by omega : 5 * (2 * m) ≤ 3 * (2 * n))
        linarith
      have hlog_ratio : (1 / 2 : ℝ) < Real.log ((2 * (n : ℝ)) / (2 * (m : ℝ))) :=
        lt_of_lt_of_le log_div_five_thirds_gt_half (Real.log_le_log (by norm_num) hratio)
      have h2m_real : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m_ge
      have hlog_2m : Real.log (n : ℝ) ≤ Real.log (2 * (m : ℝ)) :=
        Real.log_le_log hn_pos h2m_real
      have hlog_2n : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log hn_pos (by linarith)
      have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      nlinarith

end SeysenConstRecurrence

private lemma mem_Iic_le_sup {n : ℕ} (f : Fin n → ℝ) (i t : Fin n) (ht : t ≤ i) :
    f t ≤ (Finset.Iic i).sup' ⟨i, Finset.mem_Iic.2 le_rfl⟩ f :=
  Finset.le_sup' f (Finset.mem_Iic.2 ht)

private lemma mem_Ici_le_sup {n : ℕ} (f : Fin n → ℝ) (i t : Fin n) (ht : i ≤ t) :
    f t ≤ (Finset.Ici i).sup' ⟨i, Finset.mem_Ici.2 le_rfl⟩ f :=
  Finset.le_sup' f (Finset.mem_Ici.2 ht)

/-- **Balanced halving reduction for upper-triangular real matrices.**
Every `n × n` upper-triangular real matrix `R` (`n ≥ 1`) with positive diagonal entries admits a
unit-upper-triangular integer unimodular right factor `U` such that every column of `R * U` and
every column of `(R * U)⁻ᵀ` satisfies the recursive Seysen norm bound against `seysenConst n`
and the diagonal suprema. -/
theorem exists_unitUpperTriangular_seysen_bound :
    ∀ (n : ℕ), 0 < n → ∀ (R : Matrix (Fin n) (Fin n) ℝ),
      IsUpperTriangular R → (∀ i : Fin n, 0 < R i i) →
      ∃ (U U_inv : Matrix (Fin n) (Fin n) ℤ) (R'_inv : Matrix (Fin n) (Fin n) ℝ),
        IsUnitUpperTriangular U ∧ IsUnitUpperTriangular U_inv ∧
        U * U_inv = 1 ∧ U_inv * U = 1 ∧
        IsUpperTriangular (R * U.map (Int.cast : ℤ → ℝ)) ∧
        (∀ i : Fin n, (R * U.map (Int.cast : ℤ → ℝ)) i i = R i i) ∧
        (R * U.map (Int.cast : ℤ → ℝ)) * R'_inv = 1 ∧
        R'_inv * (R * U.map (Int.cast : ℤ → ℝ)) = 1 ∧
        (∀ i : Fin n, colNorm (R * U.map (Int.cast : ℤ → ℝ)) i ≤
          seysenConst n * (Finset.Iic i).sup' ⟨i, Finset.mem_Iic.2 le_rfl⟩ (fun t => R t t)) ∧
        (∀ i : Fin n, colNorm R'_invᵀ i ≤
          seysenConst n * (Finset.Ici i).sup' ⟨i, Finset.mem_Ici.2 le_rfl⟩ (fun t => (R t t)⁻¹))
  | n, hn, R, hR, hdiag => by
    by_cases hn1 : n = 1
    · subst hn1
      have h1 : IsUnitUpperTriangular (1 : Matrix (Fin 1) (Fin 1) ℤ) :=
        ⟨fun i => by simp, fun i j hij => by fin_cases i; fin_cases j; simp at hij⟩
      refine ⟨1, 1, Matrix.diagonal (fun i => (R i i)⁻¹), h1, h1, mul_one 1, mul_one 1,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Matrix.map_one] using hR
      · simp [Matrix.map_one]
      · ext i j
        fin_cases i; fin_cases j
        simp [Matrix.map_one, Matrix.mul_diagonal, (hdiag 0).ne']
      · ext i j
        fin_cases i; fin_cases j
        simp [Matrix.map_one, Matrix.diagonal_mul, (hdiag 0).ne']
      · intro i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have hpos : 0 < R 0 0 := hdiag 0
        have hsup : (Finset.Iic (0 : Fin 1)).sup' ⟨0, Finset.mem_Iic.2 le_rfl⟩ (fun t => R t t) =
            R 0 0 := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun t _ => ?_
            obtain rfl : t = 0 := Subsingleton.elim t 0
            exact le_rfl
          · exact Finset.le_sup' (fun t => R t t) (Finset.mem_Iic.2 le_rfl)
        rw [hsup]
        have hm1 : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
          simp [Matrix.map_one]
        rw [hm1, Matrix.mul_one, colNorm_of_fin_one, abs_of_pos hpos]
        exact le_mul_of_one_le_left hpos.le seysenConst_one_ge_one
      · intro i
        obtain rfl : i = 0 := Subsingleton.elim i 0
        have hpos : 0 < (R 0 0)⁻¹ := inv_pos.2 (hdiag 0)
        have hsup : (Finset.Ici (0 : Fin 1)).sup' ⟨0, Finset.mem_Ici.2 le_rfl⟩
            (fun t => (R t t)⁻¹) = (R 0 0)⁻¹ := by
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun t _ => ?_
            obtain rfl : t = 0 := Subsingleton.elim t 0
            exact le_rfl
          · exact Finset.le_sup' (fun t => (R t t)⁻¹) (Finset.mem_Ici.2 le_rfl)
        rw [hsup, Matrix.diagonal_transpose]
        rw [colNorm_of_fin_one, Matrix.diagonal_apply_eq, abs_of_pos hpos]
        exact le_mul_of_one_le_left hpos.le seysenConst_one_ge_one
    · have hn2 : 2 ≤ n := by omega
      set k : ℕ := n / 2
      set m : ℕ := n - k
      have hk_pos : 0 < k := by omega
      have hm_pos : 0 < m := by omega
      have hkm : k + m = n := by omega
      have hk_lt : k < n := by omega
      have hm_lt : m < n := by omega
      let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
      let Rb := Matrix.reindex e.symm e.symm R
      let R₁ : Matrix (Fin k) (Fin k) ℝ := Rb.toBlocks₁₁
      let C : Matrix (Fin k) (Fin m) ℝ := Rb.toBlocks₁₂
      let R₂ : Matrix (Fin m) (Fin m) ℝ := Rb.toBlocks₂₂
      have he_lt : ∀ a b : Fin k ⊕ Fin m,
          e b < e a ↔ finSumFinEquiv b < finSumFinEquiv a := by
        intro a b
        rw [Fin.lt_def, Fin.lt_def]
        simp [e]
      have he_le : ∀ a b : Fin k ⊕ Fin m,
          e a ≤ e b ↔ finSumFinEquiv a ≤ finSumFinEquiv b := by
        intro a b
        rw [Fin.le_def, Fin.le_def]
        simp [e]
      have hR₁_entry : ∀ i t : Fin k, R₁ i t = R (e (Sum.inl i)) (e (Sum.inl t)) := fun _ _ => rfl
      have hR₂_entry : ∀ j t : Fin m, R₂ j t = R (e (Sum.inr j)) (e (Sum.inr t)) := fun _ _ => rfl
      have hR₁ : IsUpperTriangular R₁ := by
        intro i j hij
        refine hR (e (Sum.inl i)) (e (Sum.inl j)) ?_
        rw [he_lt, finSumFinEquiv_lt_inl_inl]
        exact hij
      have hR₂ : IsUpperTriangular R₂ := by
        intro i j hij
        refine hR (e (Sum.inr i)) (e (Sum.inr j)) ?_
        rw [he_lt, finSumFinEquiv_lt_inr_inr]
        exact hij
      have hRb21 : Rb.toBlocks₂₁ = 0 := by
        ext j i
        refine hR (e (Sum.inr j)) (e (Sum.inl i)) ?_
        rw [he_lt, Fin.lt_def]
        simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
          Fin.val_natAdd]
        omega
      have hRb_eq : Rb = fromBlocks R₁ C 0 R₂ := by
        rw [← fromBlocks_toBlocks Rb, hRb21]
      have hd₁ : ∀ i : Fin k, 0 < R₁ i i := fun i => hdiag (e (Sum.inl i))
      have hd₂ : ∀ j : Fin m, 0 < R₂ j j := fun j => hdiag (e (Sum.inr j))
      obtain ⟨U₁, U₁_inv, R'₁_inv, hU₁, hU₁_inv, hU₁_mul, hU₁_inv_mul,
          hR'₁_tri, hR'₁_diag, hR'₁_mul, hR'₁_inv_mul, hR'₁_col, hR'₁_dual⟩ :=
        exists_unitUpperTriangular_seysen_bound k hk_pos R₁ hR₁ hd₁
      obtain ⟨U₂, U₂_inv, R'₂_inv, hU₂, hU₂_inv, hU₂_mul, hU₂_inv_mul,
          hR'₂_tri, hR'₂_diag, hR'₂_mul, hR'₂_inv_mul, hR'₂_col, hR'₂_dual⟩ :=
        exists_unitUpperTriangular_seysen_bound m hm_pos R₂ hR₂ hd₂
      let R'₁ : Matrix (Fin k) (Fin k) ℝ := R₁ * U₁.map (Int.cast : ℤ → ℝ)
      let R'₂ : Matrix (Fin m) (Fin m) ℝ := R₂ * U₂.map (Int.cast : ℤ → ℝ)
      let M : Matrix (Fin k) (Fin m) ℝ := R'₁_inv * C * U₂.map (Int.cast : ℤ → ℝ)
      let Y : Matrix (Fin k) (Fin m) ℤ := fun i j => -round (M i j)
      let A : Matrix (Fin k) (Fin m) ℝ := M + Y.map (Int.cast : ℤ → ℝ)
      have hA_abs : ∀ i j, |A i j| ≤ 1 / 2 := fun i j => by
        change |M i j + ((-round (M i j) : ℤ) : ℝ)| ≤ 1 / 2
        rw [Int.cast_neg, ← sub_eq_add_neg]
        exact abs_sub_round (M i j)
      let Ub : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ := fromBlocks U₁ (U₁ * Y) 0 U₂
      let Ub_inv : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ :=
        fromBlocks U₁_inv (-Y * U₂_inv) 0 U₂_inv
      let R'b : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ := fromBlocks R'₁ (R'₁ * A) 0 R'₂
      let R'b_inv : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
        fromBlocks R'₁_inv (-A * R'₂_inv) 0 R'₂_inv
      have hUb_mul : Ub * Ub_inv = 1 := by
        have h12 : U₁ * (-Y * U₂_inv) + U₁ * Y * U₂_inv = 0 := by
          rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, neg_add_cancel]
        dsimp [Ub, Ub_inv]
        rw [fromBlocks_multiply, hU₁_mul, hU₂_mul, h12, ← fromBlocks_one]
        simp
      have hUb_inv_mul : Ub_inv * Ub = 1 := by
        have h12 : U₁_inv * (U₁ * Y) + (-Y * U₂_inv) * U₂ = 0 := by
          rw [← Matrix.mul_assoc U₁_inv U₁ Y, hU₁_inv_mul, Matrix.one_mul,
            Matrix.mul_assoc (-Y) U₂_inv U₂, hU₂_inv_mul, Matrix.mul_one, add_neg_cancel]
        dsimp [Ub, Ub_inv]
        rw [fromBlocks_multiply, hU₁_inv_mul, hU₂_inv_mul, h12, ← fromBlocks_one]
        simp
      have hR'b_eq : Rb * Ub.map (Int.cast : ℤ → ℝ) = R'b := by
        have hmap : Ub.map (Int.cast : ℤ → ℝ) =
            fromBlocks (U₁.map (Int.cast : ℤ → ℝ))
              (U₁.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ)) 0
              (U₂.map (Int.cast : ℤ → ℝ)) := by
          ext a b
          rcases a with i | j <;> rcases b with i' | j' <;>
            simp [Ub, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
        have h12 : R₁ * (U₁.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ)) +
            C * U₂.map (Int.cast : ℤ → ℝ) = R'₁ * A := by
          calc
            R₁ * (U₁.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ)) +
                C * U₂.map (Int.cast : ℤ → ℝ)
              = R'₁ * Y.map (Int.cast : ℤ → ℝ) +
                  (R'₁ * R'₁_inv) * (C * U₂.map (Int.cast : ℤ → ℝ)) := by
                  rw [hR'₁_mul, Matrix.one_mul, Matrix.mul_assoc R₁]
            _ = R'₁ * (Y.map (Int.cast : ℤ → ℝ) + M) := by
                  simp [M, Matrix.mul_add, Matrix.mul_assoc]
            _ = R'₁ * A := by simp [A, add_comm]
        dsimp [R'b]
        rw [hRb_eq, hmap, fromBlocks_multiply, h12]
        simp [R'₁, R'₂]
      have hR'b_mul : R'b * R'b_inv = 1 := by
        have h12 : R'₁ * (-A * R'₂_inv) + R'₁ * A * R'₂_inv = 0 := by
          rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, neg_add_cancel]
        dsimp [R'b, R'b_inv]
        rw [fromBlocks_multiply, hR'₁_mul, hR'₂_mul, h12, ← fromBlocks_one]
        simp
      have hR'b_inv_mul : R'b_inv * R'b = 1 := by
        have h12 : R'₁_inv * (R'₁ * A) + (-A * R'₂_inv) * R'₂ = 0 := by
          rw [← Matrix.mul_assoc R'₁_inv R'₁ A, hR'₁_inv_mul, Matrix.one_mul,
            Matrix.mul_assoc (-A) R'₂_inv R'₂, hR'₂_inv_mul, Matrix.mul_one, add_neg_cancel]
        dsimp [R'b, R'b_inv]
        rw [fromBlocks_multiply, hR'₁_inv_mul, hR'₂_inv_mul, h12, ← fromBlocks_one]
        simp
      let U : Matrix (Fin n) (Fin n) ℤ := Matrix.reindex e e Ub
      let U_inv : Matrix (Fin n) (Fin n) ℤ := Matrix.reindex e e Ub_inv
      let R'_inv : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex e e R'b_inv
      have hU_mul : U * U_inv = 1 := by
        change Matrix.reindex e e Ub * Matrix.reindex e e Ub_inv = 1
        rw [reindex_mul_self, hUb_mul]
        ext a b; simp [Matrix.one_apply]
      have hU_inv_mul : U_inv * U = 1 := by
        change Matrix.reindex e e Ub_inv * Matrix.reindex e e Ub = 1
        rw [reindex_mul_self, hUb_inv_mul]
        ext a b; simp [Matrix.one_apply]
      have hR'_eq : R * U.map (Int.cast : ℤ → ℝ) = Matrix.reindex e e R'b := by
        have hR_eq : R = Matrix.reindex e e Rb := by simp [Rb]
        have hUm : U.map (Int.cast : ℤ → ℝ) = Matrix.reindex e e (Ub.map (Int.cast : ℤ → ℝ)) := by
          ext a b; simp [U]
        rw [hR_eq, hUm, reindex_mul_self, hR'b_eq]
      have hR'_mul : (R * U.map (Int.cast : ℤ → ℝ)) * R'_inv = 1 := by
        rw [hR'_eq]
        change Matrix.reindex e e R'b * Matrix.reindex e e R'b_inv = 1
        rw [reindex_mul_self, hR'b_mul]
        ext a b; simp [Matrix.one_apply]
      have hR'_inv_mul : R'_inv * (R * U.map (Int.cast : ℤ → ℝ)) = 1 := by
        rw [hR'_eq]
        change Matrix.reindex e e R'b_inv * Matrix.reindex e e R'b = 1
        rw [reindex_mul_self, hR'b_inv_mul]
        ext a b; simp [Matrix.one_apply]
      have hU_tri : IsUnitUpperTriangular U :=
        isUnitUpperTriangular_reindex_fromBlocks e he_lt hU₁ hU₂
      have hU_inv_tri : IsUnitUpperTriangular U_inv :=
        isUnitUpperTriangular_reindex_fromBlocks e he_lt hU₁_inv hU₂_inv
      have hR'_tri : IsUpperTriangular (R * U.map (Int.cast : ℤ → ℝ)) := by
        rw [hR'_eq]
        exact isUpperTriangular_reindex_fromBlocks e he_lt hR'₁_tri hR'₂_tri
      have hR'_diag : ∀ i : Fin n, (R * U.map (Int.cast : ℤ → ℝ)) i i = R i i := by
        intro a
        obtain ⟨a', rfl⟩ := e.surjective a
        rw [hR'_eq]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        dsimp [R'b, R'₁, R'₂]
        rcases a' with i | j
        · simpa [hR₁_entry] using hR'₁_diag i
        · simpa [hR₂_entry] using hR'₂_diag j
      -- Monotonicity bounds for `seysenConst k` and `seysenConst m` against `seysenConst ((n + 1) / 2)`.
      have hCk_le : seysenConst k ≤ seysenConst ((n + 1) / 2) :=
        seysenConst_mono hk_pos (by omega)
      have hCm_le : seysenConst m ≤ seysenConst ((n + 1) / 2) :=
        seysenConst_mono hm_pos (by omega)
      have hCn_le : seysenConst ((n + 1) / 2) ≤ seysenConst n :=
        seysenConst_mono (by omega) (by omega)
      have hC_step_k : (1 + (k : ℝ) / 2) * seysenConst ((n + 1) / 2) ≤ seysenConst n := by
        have h1 : 1 + (k : ℝ) / 2 ≤ (n : ℝ) := by
          have hk_real : (k : ℝ) + 2 ≤ 2 * (n : ℝ) := by
            exact_mod_cast (by omega : k + 2 ≤ 2 * n)
          linarith
        calc
          (1 + (k : ℝ) / 2) * seysenConst ((n + 1) / 2)
            ≤ (n : ℝ) * seysenConst ((n + 1) / 2) :=
                mul_le_mul_of_nonneg_right h1 (seysenConst_pos _).le
          _ ≤ seysenConst n := exp_add_le_seysen n hn2
      have hC_step_m : (1 + (m : ℝ) / 2) * seysenConst ((n + 1) / 2) ≤ seysenConst n := by
        have h1 : 1 + (m : ℝ) / 2 ≤ (n : ℝ) := by
          have hm_real : (m : ℝ) + 2 ≤ 2 * (n : ℝ) := by
            exact_mod_cast (by omega : m + 2 ≤ 2 * n)
          linarith
        calc
          (1 + (m : ℝ) / 2) * seysenConst ((n + 1) / 2)
            ≤ (n : ℝ) * seysenConst ((n + 1) / 2) :=
                mul_le_mul_of_nonneg_right h1 (seysenConst_pos _).le
          _ ≤ seysenConst n := exp_add_le_seysen n hn2
      refine ⟨U, U_inv, R'_inv, hU_tri, hU_inv_tri, hU_mul, hU_inv_mul, hR'_tri, hR'_diag,
        hR'_mul, hR'_inv_mul, ?_, ?_⟩
      · intro a
        obtain ⟨a', rfl⟩ := e.surjective a
        rw [hR'_eq, colNorm_reindex_apply e e R'b a']
        dsimp [R'b]
        rcases a' with i | j
        · rw [colNorm_fromBlocks_zero_inl]
          have hsup_le : (Finset.Iic i).sup' ⟨i, Finset.mem_Iic.2 le_rfl⟩ (fun t => R₁ t t) ≤
              (Finset.Iic (e (Sum.inl i))).sup' ⟨e (Sum.inl i), Finset.mem_Iic.2 le_rfl⟩
                (fun t => R t t) := by
            refine Finset.sup'_le _ _ fun t ht => ?_
            have hti : t ≤ i := Finset.mem_Iic.1 ht
            have hle : e (Sum.inl t) ≤ e (Sum.inl i) :=
              (he_le (Sum.inl t) (Sum.inl i)).2 ((finSumFinEquiv_le_inl_inl t i).2 hti)
            rw [hR₁_entry t t]
            exact mem_Iic_le_sup (fun s => R s s) (e (Sum.inl i)) (e (Sum.inl t)) hle
          calc
            colNorm R'₁ i
              ≤ seysenConst k * (Finset.Iic i).sup' ⟨i, Finset.mem_Iic.2 le_rfl⟩
                  (fun t => R₁ t t) := hR'₁_col i
            _ ≤ seysenConst n * (Finset.Iic (e (Sum.inl i))).sup'
                  ⟨e (Sum.inl i), Finset.mem_Iic.2 le_rfl⟩ (fun t => R t t) :=
                  mul_le_mul (hCk_le.trans hCn_le) hsup_le
                    (le_trans (hd₁ i).le (Finset.le_sup' (fun t => R₁ t t)
                      (Finset.mem_Iic.2 le_rfl)))
                    (seysenConst_pos n).le
        · refine (colNorm_fromBlocks_inr R'₁ (R'₁ * A) 0 R'₂ j).trans ?_
          set S : ℝ := (Finset.Iic (e (Sum.inr j))).sup'
            ⟨e (Sum.inr j), Finset.mem_Iic.2 le_rfl⟩ (fun t => R t t)
          have hS_pos : 0 < S :=
            lt_of_lt_of_le (hdiag (e (Sum.inr j))) (Finset.le_sup' (fun t => R t t)
              (Finset.mem_Iic.2 le_rfl))
          have h1_le : ∀ i : Fin k, colNorm R'₁ i ≤ seysenConst ((n + 1) / 2) * S := fun i => by
            have hsup : (Finset.Iic i).sup' ⟨i, Finset.mem_Iic.2 le_rfl⟩ (fun t => R₁ t t) ≤ S := by
              refine Finset.sup'_le _ _ fun t _ => ?_
              have hle : e (Sum.inl t) ≤ e (Sum.inr j) :=
                (he_le (Sum.inl t) (Sum.inr j)).2 (finSumFinEquiv_le_inl_inr t j)
              rw [hR₁_entry t t]
              exact mem_Iic_le_sup (fun s => R s s) (e (Sum.inr j)) (e (Sum.inl t)) hle
            exact (hR'₁_col i).trans (mul_le_mul hCk_le hsup
              (le_trans (hd₁ i).le (Finset.le_sup' (fun t => R₁ t t) (Finset.mem_Iic.2 le_rfl)))
              (seysenConst_pos _).le)
          have hmul : colNorm (R'₁ * A) j ≤ (k : ℝ) / 2 * (seysenConst ((n + 1) / 2) * S) := by
            refine (colNorm_mul_le R'₁ A j (fun i => hA_abs i j)).trans ?_
            have hsum : ∑ i : Fin k, colNorm R'₁ i ≤ (k : ℝ) * (seysenConst ((n + 1) / 2) * S) := by
              calc
                ∑ i : Fin k, colNorm R'₁ i
                  ≤ ∑ _i : Fin k, seysenConst ((n + 1) / 2) * S :=
                      Finset.sum_le_sum fun i _ => h1_le i
                _ = (k : ℝ) * (seysenConst ((n + 1) / 2) * S) := by simp
            nlinarith
          have h2_le : colNorm R'₂ j ≤ seysenConst ((n + 1) / 2) * S := by
            have hsup : (Finset.Iic j).sup' ⟨j, Finset.mem_Iic.2 le_rfl⟩ (fun t => R₂ t t) ≤ S := by
              refine Finset.sup'_le _ _ fun t ht => ?_
              have hti : t ≤ j := Finset.mem_Iic.1 ht
              have hle : e (Sum.inr t) ≤ e (Sum.inr j) :=
                (he_le (Sum.inr t) (Sum.inr j)).2 ((finSumFinEquiv_le_inr_inr t j).2 hti)
              rw [hR₂_entry t t]
              exact mem_Iic_le_sup (fun s => R s s) (e (Sum.inr j)) (e (Sum.inr t)) hle
            exact (hR'₂_col j).trans (mul_le_mul hCm_le hsup
              (le_trans (hd₂ j).le (Finset.le_sup' (fun t => R₂ t t) (Finset.mem_Iic.2 le_rfl)))
              (seysenConst_pos _).le)
          calc
            colNorm (R'₁ * A) j + colNorm R'₂ j
              ≤ (k : ℝ) / 2 * (seysenConst ((n + 1) / 2) * S) +
                  seysenConst ((n + 1) / 2) * S := add_le_add hmul h2_le
            _ = ((1 + (k : ℝ) / 2) * seysenConst ((n + 1) / 2)) * S := by ring
            _ ≤ seysenConst n * S := mul_le_mul_of_nonneg_right hC_step_k hS_pos.le
      · intro a
        obtain ⟨a', rfl⟩ := e.surjective a
        have hT_eq : R'_invᵀ = Matrix.reindex e e (R'b_invᵀ) := by
          ext x y; simp [R'_inv]
        have hR'bT : R'b_invᵀ = fromBlocks (R'₁_invᵀ) 0 (-(R'₂_invᵀ * Aᵀ)) (R'₂_invᵀ) := by
          ext x y
          rcases x with t | s <;> rcases y with t' | s' <;>
            simp [R'b_inv, Matrix.mul_apply, mul_comm]
        rw [hT_eq, colNorm_reindex_apply e e (R'b_invᵀ) a', hR'bT]
        rcases a' with i | j
        · refine (colNorm_fromBlocks_inl (R'₁_invᵀ) 0 (-(R'₂_invᵀ * Aᵀ)) (R'₂_invᵀ) i).trans ?_
          set S : ℝ := (Finset.Ici (e (Sum.inl i))).sup'
            ⟨e (Sum.inl i), Finset.mem_Ici.2 le_rfl⟩ (fun t => (R t t)⁻¹)
          have hS_pos : 0 < S :=
            lt_of_lt_of_le (inv_pos.2 (hdiag (e (Sum.inl i))))
              (Finset.le_sup' (fun t => (R t t)⁻¹) (Finset.mem_Ici.2 le_rfl))
          have h1_le : colNorm (R'₁_invᵀ) i ≤ seysenConst ((n + 1) / 2) * S := by
            have hsup : (Finset.Ici i).sup' ⟨i, Finset.mem_Ici.2 le_rfl⟩
                (fun t => (R₁ t t)⁻¹) ≤ S := by
              refine Finset.sup'_le _ _ fun t ht => ?_
              have hit : i ≤ t := Finset.mem_Ici.1 ht
              have hle : e (Sum.inl i) ≤ e (Sum.inl t) :=
                (he_le (Sum.inl i) (Sum.inl t)).2 ((finSumFinEquiv_le_inl_inl i t).2 hit)
              rw [hR₁_entry t t]
              exact mem_Ici_le_sup (fun s => (R s s)⁻¹) (e (Sum.inl i)) (e (Sum.inl t)) hle
            exact (hR'₁_dual i).trans (mul_le_mul hCk_le hsup
              (le_trans (inv_pos.2 (hd₁ i)).le (Finset.le_sup' (fun t => (R₁ t t)⁻¹)
                (Finset.mem_Ici.2 le_rfl)))
              (seysenConst_pos _).le)
          have h2_le_pt : ∀ j : Fin m,
              colNorm (R'₂_invᵀ) j ≤ seysenConst ((n + 1) / 2) * S := fun j => by
            have hsup : (Finset.Ici j).sup' ⟨j, Finset.mem_Ici.2 le_rfl⟩
                (fun t => (R₂ t t)⁻¹) ≤ S := by
              refine Finset.sup'_le _ _ fun t _ => ?_
              have hle : e (Sum.inl i) ≤ e (Sum.inr t) :=
                (he_le (Sum.inl i) (Sum.inr t)).2 (finSumFinEquiv_le_inl_inr i t)
              rw [hR₂_entry t t]
              exact mem_Ici_le_sup (fun s => (R s s)⁻¹) (e (Sum.inl i)) (e (Sum.inr t)) hle
            exact (hR'₂_dual j).trans (mul_le_mul hCm_le hsup
              (le_trans (inv_pos.2 (hd₂ j)).le (Finset.le_sup' (fun t => (R₂ t t)⁻¹)
                (Finset.mem_Ici.2 le_rfl)))
              (seysenConst_pos _).le)
          have hmul : colNorm (-(R'₂_invᵀ * Aᵀ)) i ≤
              (m : ℝ) / 2 * (seysenConst ((n + 1) / 2) * S) := by
            rw [colNorm_neg]
            refine (colNorm_mul_le (R'₂_invᵀ) (Aᵀ) i (fun j => by
              simpa using hA_abs i j)).trans ?_
            have hsum : ∑ j : Fin m, colNorm (R'₂_invᵀ) j ≤
                (m : ℝ) * (seysenConst ((n + 1) / 2) * S) := by
              calc
                ∑ j : Fin m, colNorm (R'₂_invᵀ) j
                  ≤ ∑ _j : Fin m, seysenConst ((n + 1) / 2) * S :=
                      Finset.sum_le_sum fun j _ => h2_le_pt j
                _ = (m : ℝ) * (seysenConst ((n + 1) / 2) * S) := by simp
            nlinarith
          calc
            colNorm (R'₁_invᵀ) i + colNorm (-(R'₂_invᵀ * Aᵀ)) i
              ≤ seysenConst ((n + 1) / 2) * S +
                  (m : ℝ) / 2 * (seysenConst ((n + 1) / 2) * S) := add_le_add h1_le hmul
            _ = ((1 + (m : ℝ) / 2) * seysenConst ((n + 1) / 2)) * S := by ring
            _ ≤ seysenConst n * S := mul_le_mul_of_nonneg_right hC_step_m hS_pos.le
        · rw [colNorm_fromBlocks_zero_inr]
          have hsup_le : (Finset.Ici j).sup' ⟨j, Finset.mem_Ici.2 le_rfl⟩ (fun t => (R₂ t t)⁻¹) ≤
              (Finset.Ici (e (Sum.inr j))).sup' ⟨e (Sum.inr j), Finset.mem_Ici.2 le_rfl⟩
                (fun t => (R t t)⁻¹) := by
            refine Finset.sup'_le _ _ fun t ht => ?_
            have hjt : j ≤ t := Finset.mem_Ici.1 ht
            have hle : e (Sum.inr j) ≤ e (Sum.inr t) :=
              (he_le (Sum.inr j) (Sum.inr t)).2 ((finSumFinEquiv_le_inr_inr j t).2 hjt)
            rw [hR₂_entry t t]
            exact mem_Ici_le_sup (fun s => (R s s)⁻¹) (e (Sum.inr j)) (e (Sum.inr t)) hle
          calc
            colNorm (R'₂_invᵀ) j
              ≤ seysenConst m * (Finset.Ici j).sup' ⟨j, Finset.mem_Ici.2 le_rfl⟩
                  (fun t => (R₂ t t)⁻¹) := hR'₂_dual j
            _ ≤ seysenConst n * (Finset.Ici (e (Sum.inr j))).sup'
                  ⟨e (Sum.inr j), Finset.mem_Ici.2 le_rfl⟩ (fun t => (R t t)⁻¹) :=
                  mul_le_mul (hCm_le.trans hCn_le) hsup_le
                    (le_trans (inv_pos.2 (hd₂ j)).le (Finset.le_sup' (fun t => (R₂ t t)⁻¹)
                      (Finset.mem_Ici.2 le_rfl)))
                    (seysenConst_pos n).le

end Lib.Seysen
