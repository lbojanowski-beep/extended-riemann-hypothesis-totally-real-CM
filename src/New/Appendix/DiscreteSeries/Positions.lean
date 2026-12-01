module

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Position
public import New.Appendix.DiscreteSeries.SteepParameters
public import Lib.General.LinearAlgebra.IntegralLattices

/-!
# Positions of a smaller unitary group, and the two traces

A position of `U(η)` in `U(ε)` consists of independent vectors `v₁, …, v_{j₀}` and an isometry `i₀`
into their orthogonal complement. It is stationary for two weights `μ`, `μ'` if `μ` moves `v_j` to
`v_{j + 1}` for `j < j₀` and compresses to `μ'` on the image of `i₀`, and `i₀` is the identity on
the common coordinates `X`. For a matrix `Y` that lowers the flag of the `v_j` together with its
adjoint, and induces `Y'` on the image of `i₀`, we compute `tr Y - tr Y'` and `tr μ Y - tr μ' Y'`.

Notions from other files:
* `signMatrix ε` is the diagonal matrix of the signs `ε i = ±1`, and `USign ε` its unitary group.
* `HCParam ε` consists of the integer vectors on `n`, used as doubled Harish-Chandra parameters
  `l = 2 λ`; `l.lowestKType` is the weight of the lowest `K`-type and `intDiagonal w` the diagonal
  matrix of a weight `w`.
* `l.phase k (Y, Y')` is `tr μ Y - tr μ' Y'` for the weights `μ`, `μ'` of the lowest `K`-types of
  `l` and `k`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ComplexConjugate

namespace New.DiscreteSeries

variable {n m X : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The adjoint `A†` of `A : (ℂ^m, η) → (ℂ^n, ε)` for the two hermitian forms. -/
def formAdjoint (ε : n → ℤˣ) (η : m → ℤˣ) (A : Matrix n m ℂ) : Matrix m n ℂ :=
  signMatrix η * Aᴴ * signMatrix ε

/-- The columns `v₁, …, v_{j₀ - 1}` of `v = (v₁, …, v_{j₀})`, where `j₀ = d + 1`. -/
def initCols {d : ℕ} (v : Matrix n (Fin (d + 1)) ℂ) : Matrix n (Fin d) ℂ :=
  v.submatrix id Fin.castSucc

/-- A position of `U(η)` in `U(ε)`, where the ranks differ by `2 j₀ - 1` and `j₀ = d + 1`. It
consists of independent vectors `v₁, …, v_{j₀}`, the columns of `v`, whose pairings for the form
`ε` vanish except that the pairing of `v_{j₀}` with itself is `±1`, and of an isometry `i₀` into
their orthogonal complement. -/
structure IsPosition (ε : n → ℤˣ) (η : m → ℤˣ) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop where
  /-- The ranks differ by `2 j₀ - 1`. -/
  card_eq : Fintype.card n = Fintype.card m + 2 * d + 1
  /-- The vectors `v₁, …, v_{j₀}` are independent. -/
  independent : LinearIndependent ℂ v.col
  /-- The product of `v_i` and `v_j` vanishes unless `i = j = j₀`. -/
  gram_eq_zero (a b : Fin (d + 1)) :
    a ≠ Fin.last d ∨ b ≠ Fin.last d → (vᴴ * signMatrix ε * v) a b = 0
  /-- The pairing of `v_{j₀}` with itself, which can be negative, is `±1`. -/
  gram_last_eq_sign : (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = 1 ∨
    (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = -1
  /-- The map `i₀` is an isometry. -/
  isometry : i₀ᴴ * signMatrix ε * i₀ = signMatrix η
  /-- The image of `i₀` is orthogonal to `v₁, …, v_{j₀}`. -/
  orthogonal : i₀ᴴ * signMatrix ε * v = 0

/-- Let `A_{≤ j}` be the span of the columns `v₁, …, v_j` of `v`. Then `Y` maps `A_{≤ j}` into
`A_{≤ j - 1}` for `j ≤ j₀ = d + 1`, and `σ` is the sum of the coefficients of `v_j` in
`Y v_{j + 1}` over `j < j₀`, which is determined by `Y` if the `v_j` are independent. -/
def LowersFlag (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (Y : Matrix n n ℂ) (σ : ℂ) : Prop :=
  ∃ N : Matrix (Fin d) (Fin (d + 1)) ℂ,
    (∀ (a : Fin d) (b : Fin (d + 1)), b.val ≤ a.val → N a b = 0) ∧
    Y * v = initCols v * N ∧
    ∑ a : Fin d, N a a.succ = σ

/-- `Y` acts by `Y'` on the image of `i₀`, modulo the span `A_{≤ j₀ - 1}` of `v₁, …, v_{j₀ - 1}`. -/
def InducesOn (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ) (Y : Matrix n n ℂ)
    (Y' : Matrix m m ℂ) : Prop :=
  ∃ C : Matrix (Fin d) m ℂ, Y * i₀ = i₀ * Y' + initCols v * C

/-- A stationary position. Let `μ`, `μ'` be the weights of the lowest `K`-types of `l`, `k`, as
diagonal matrices. Then `μ` moves `v_j` to `v_{j + 1}` for `j < j₀` and compresses to `μ'`, and `i₀`
is the identity on `ℂ^X`, where `e` and `e'` place `X` among the coordinates `n` and `m`. -/
structure IsStationary {ε : n → ℤˣ} {η : m → ℤˣ} (l : HCParam ε) (k : HCParam η) {L L' : ℕ}
    (e : X ⊕ Fin L ≃ n) (e' : X ⊕ Fin L' ≃ m) (d : ℕ) (v : Matrix n (Fin (d + 1)) ℂ)
    (i₀ : Matrix n m ℂ) : Prop extends IsPosition ε η d v i₀ where
  /-- `μ v_j = v_{j + 1}` for `j < j₀`. -/
  shift : intDiagonal l.lowestKType * initCols v = v.submatrix id Fin.succ
  /-- `i₀† μ i₀ = μ'`. -/
  adjoint_weight_mul_eq : formAdjoint ε η i₀ * intDiagonal l.lowestKType * i₀ = intDiagonal
    k.lowestKType
  /-- `i₀ = 1` on `ℂ^X`. -/
  apply_inl (i : n) (x : X) : i₀ i (e' (Sum.inl x)) = if i = e (Sum.inl x) then 1 else 0

variable {ε : n → ℤˣ} {η : m → ℤˣ} {d : ℕ} {v : Matrix n (Fin (d + 1)) ℂ} {i₀ : Matrix n m ℂ}

section Adjoint

/-- The adjoint for the forms reverses products: `(A A')† = A'† A†`. -/
lemma formAdjoint_mul {p : Type} [Fintype p] {κ : p → ℤˣ} [DecidableEq p] (A : Matrix n m ℂ)
    (A' : Matrix m p ℂ) : formAdjoint ε κ (A * A') = formAdjoint η κ A' * formAdjoint ε η A := by
  simp only [formAdjoint, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (signMatrix η) (signMatrix η), signMatrix_mul_self, Matrix.one_mul]

lemma formAdjoint_sub (A A' : Matrix n m ℂ) :
    formAdjoint ε η (A - A') = formAdjoint ε η A - formAdjoint ε η A' := by
  simp only [formAdjoint, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma formAdjoint_formAdjoint (A : Matrix n m ℂ) : formAdjoint η ε (formAdjoint ε η A) = A := by
  simp [formAdjoint, conjTranspose_mul, IsHermitianInvolution.isHermitian.eq, Matrix.mul_assoc,
    signMatrix_mul_self, ← Matrix.mul_assoc (signMatrix ε) (signMatrix ε)]

/-- An integer diagonal matrix `intDiagonal w` is fixed by
`formAdjoint ε ε`. -/
lemma formAdjoint_intDiagonal (w : n → ℤ) : formAdjoint ε ε (intDiagonal w) = intDiagonal w := by
  have h_comm : signMatrix ε * (intDiagonal w)ᴴ = intDiagonal w * signMatrix ε := by
    simp [signMatrix, diagonal_conjTranspose, mul_comm]
  rw [formAdjoint, h_comm, Matrix.mul_assoc, signMatrix_mul_self, Matrix.mul_one]

/-- Applying `formAdjoint ε ε` to the identity matrix gives `1`. -/
lemma formAdjoint_one : formAdjoint ε ε (1 : Matrix n n ℂ) = 1 := by
  rw [formAdjoint, conjTranspose_one, Matrix.mul_one, signMatrix_mul_self]

/-- On the group `U(ε)` the adjoint for the form is the inverse. -/
lemma formAdjoint_val (g : USign ε) :
    formAdjoint ε ε ((g : GL n ℂ) : Matrix n n ℂ) = ((g⁻¹ : USign ε) : Matrix n n ℂ) :=
  (U.coe_inv IsHermitianInvolution.mul_self g).symm

/-- For `g` in `U(ε)` the adjoint of `g - 1` is `g⁻¹ - 1`. -/
lemma formAdjoint_sub_one (g : USign ε) :
    formAdjoint ε ε (((g : GL n ℂ) : Matrix n n ℂ) - 1) =
      ((g⁻¹ : USign ε) : Matrix n n ℂ) - 1 := by
  rw [formAdjoint_sub, formAdjoint_val, formAdjoint_one]

/-- A map `A` with `A† A = 1` is an isometry. -/
lemma isometry_of_formAdjoint_mul_self {A : Matrix n m ℂ} (hA : formAdjoint ε η A * A = 1) :
    Aᴴ * signMatrix ε * A = signMatrix η := by
  simpa [formAdjoint, ← Matrix.mul_assoc, signMatrix_mul_self] using
    congrArg (signMatrix η * ·) hA

/-- Let `τ` take values among the coordinates of sign `+1`. Then the adjoint for the forms `ε` and
`1` of the matrix with columns the standard vectors at `τ x` is its usual adjoint. -/
lemma formAdjoint_inclMatrix [Fintype X] [DecidableEq X] {τ : X → n} (hτ : ∀ x : X, ε (τ x) = 1) :
    formAdjoint ε 1 (inclMatrix ℂ τ) = (inclMatrix ℂ τ)ᴴ := by
  ext x i
  rcases eq_or_ne i (τ x) with rfl | hi
  · simp [formAdjoint, signMatrix, inclMatrix, Matrix.one_apply, hτ]
  · simp [formAdjoint, signMatrix, inclMatrix, hi, hi.symm]

end Adjoint

private lemma isUnit_det_signMatrix {p : Type} [Fintype p] [DecidableEq p] (κ : p → ℤˣ) :
    IsUnit (signMatrix κ).det :=
  (isUnit_iff_isUnit_det _).mp IsHermitianInvolution.isUnit

private lemma formAdjoint_eq_matrix_formAdjoint {p q : Type} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (κ : p → ℤˣ) (τ : q → ℤˣ) (A : Matrix p q ℂ) :
    formAdjoint κ τ A = Matrix.formAdjoint (signMatrix τ) (signMatrix κ) A := by
  rw [formAdjoint, Matrix.formAdjoint_def, inv_eq_left_inv (signMatrix_mul_self τ)]

namespace IsPosition

private lemma toTauCeti (hP : IsPosition ε η d v i₀) :
    TauCeti.IsUnitaryPosition (signMatrix ε) (signMatrix η) d v i₀ :=
  ⟨hP.card_eq, hP.independent, hP.gram_eq_zero, hP.gram_last_eq_sign, hP.isometry, hP.orthogonal⟩

/-- In a position, the adjoint `i₀†` of the isometry `i₀` satisfies `i₀† i₀ = 1`. -/
lemma formAdjoint_mul_self (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * i₀ = 1 := by
  rw [formAdjoint_eq_matrix_formAdjoint]
  exact hP.toTauCeti.formAdjoint_mul_self (isUnit_det_signMatrix η)

/-- In a position, the adjoint `i₀†` of `i₀` kills the columns of `v`: `i₀† v = 0`. -/
lemma formAdjoint_mul_vec (hP : IsPosition ε η d v i₀) : formAdjoint ε η i₀ * v = 0 := by
  rw [formAdjoint_eq_matrix_formAdjoint]
  exact hP.toTauCeti.formAdjoint_mul_eq_zero

/-- In a position, the columns of `v` are orthogonal to the image of `i₀` for the form `ε`:
`vᴴ * signMatrix ε * i₀ = 0`. -/
lemma vec_orthogonal (hP : IsPosition ε η d v i₀) : vᴴ * signMatrix ε * i₀ = 0 :=
  hP.toTauCeti.conjTranspose_mul_mul_eq_zero IsHermitianInvolution.isHermitian

/-- In a position, the first `d` columns `initCols v` of `v` are orthogonal to the image of `i₀`
for the form `ε`. -/
lemma initCols_orthogonal (hP : IsPosition ε η d v i₀) : (initCols v)ᴴ * signMatrix ε * i₀ = 0 :=
  show (vᴴ * signMatrix ε * i₀).submatrix Fin.castSucc id = 0 by simp [hP.vec_orthogonal]

/-- Let `(v, i₀)` be a position (`IsPosition`): the columns `v₁, …, v_{j₀}` of `v`, where
`j₀ = d + 1`, are independent, and `i₀` is an isometry into their orthogonal complement for the
forms with signs `η` and `ε`. Then some matrix `Z` gives coordinates along the first `j₀ - 1` of
these vectors, the columns of `initCols v`, and vanishes on the image of `i₀`. -/
lemma exists_mul_eq_zero_and_mul_initCols_eq_one (hP : IsPosition ε η d v i₀) :
    ∃ Z : Matrix (Fin d) n ℂ, Z * i₀ = 0 ∧ Z * initCols v = 1 :=
  hP.toTauCeti.exists_mul_eq_zero_and_mul_submatrix_eq_one (isUnit_det_signMatrix η)

/-- The columns of `i₀` and the vectors `v₁, …, v_{j₀}` of a position are independent. -/
lemma hasLeftInv (hP : IsPosition ε η d v i₀) : HasLeftInv (fromCols i₀ v) :=
  hP.toTauCeti.exists_mul_fromCols_eq_one (isUnit_det_signMatrix η)

/-- Let `(v, i₀)` be a position of `U(η)` in `U(ε)` (`IsPosition`): the columns `v₁, …, v_{j₀}` of
`v`, where `j₀ = d + 1`, are independent, their pairings for the form with signs `ε` vanish except
that of `v_{j₀}` with itself, which is `±1`, and `i₀` is an isometry into their orthogonal
complement. Let `A` be the span of `v₁, …, v_{j₀ - 1}`, the columns of `initCols v`. If the columns
of `M` are orthogonal to `A`, then they are linear combinations, with coefficient matrix `T`, of
the columns of `i₀` and of `v`. -/
lemma exists_eq_of_orthogonal (hP : IsPosition ε η d v i₀) {p : Type} {M : Matrix n p ℂ}
    (hM : (initCols v)ᴴ * signMatrix ε * M = 0) :
    ∃ T : Matrix (m ⊕ Fin (d + 1)) p ℂ, M = fromCols i₀ v * T :=
  hP.toTauCeti.exists_eq_mul_of_orthogonal IsHermitianInvolution.isHermitian
    (isUnit_det_signMatrix ε) (isUnit_det_signMatrix η) hM

/-- Let `(v, i₀)` be a position (`IsPosition`); only the independence of the columns
`v₁, …, v_{j₀}` of `v`, where `j₀ = d + 1`, matters here. Let `Y` lower their flag
(`LowersFlag`): it sends `v₁` to `0` and each `v_{j + 1}` into the span of `v₁, …, v_j`. Then the
sum `σ` of the coefficients of `v_j` in `Y v_{j + 1}` is determined by `Y`. -/
lemma lowersFlag_unique (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {σ σ' : ℂ}
    (hσ : LowersFlag d v Y σ) (hσ' : LowersFlag d v Y σ') : σ = σ' :=
  TauCeti.LowersFlag.sum_eq_of_linearIndependent hP.independent
    (TauCeti.lowersFlag_iff.mpr hσ) (TauCeti.lowersFlag_iff.mpr hσ')

end IsPosition

/-- Let `g₁ - 1` and `g₂ - 1` lower the flag of the columns `v₁, …, v_{d + 1}` of `v`
(`LowersFlag`): they send `v₁` to `0` and each `v_{j + 1}` into the span of `v₁, …, v_j`, and the
coefficients of `v_j` in the images of the `v_{j + 1}` add up to `σ₁` and to `σ₂`. Then
`g₁ g₂ - 1` lowers the flag with sum `σ₁ + σ₂`, as `(g₁ - 1) (g₂ - 1)` lowers it by two steps. -/
lemma LowersFlag.mul {g₁ g₂ : Matrix n n ℂ} {σ₁ σ₂ : ℂ} (h₁ : LowersFlag d v (g₁ - 1) σ₁)
    (h₂ : LowersFlag d v (g₂ - 1) σ₂) : LowersFlag d v (g₁ * g₂ - 1) (σ₁ + σ₂) := by
  have h_prod : g₁ * g₂ - 1 = g₁ - 1 + (g₂ - 1) + (g₁ - 1) * (g₂ - 1) := by noncomm_ring
  rw [h_prod]
  generalize g₁ - 1 = Y₁, g₂ - 1 = Y₂ at h₁ h₂ ⊢
  obtain ⟨N₁, hN₁_tri, hN₁, rfl⟩ := h₁
  obtain ⟨N₂, hN₂_tri, hN₂, rfl⟩ := h₂
  have h_two_steps (a : Fin d) (b : Fin (d + 1)) (hba : b.val ≤ a.val + 1) :
      (N₁.submatrix id Fin.castSucc * N₂) a b = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun (t : Fin d) _ ↦ mul_eq_zero.2 ?_
    exact (le_or_gt t.val a.val).imp (hN₁_tri a t.castSucc) fun hat ↦ hN₂_tri t b (by omega)
  have hN₁_init : Y₁ * initCols v = initCols v * N₁.submatrix id Fin.castSucc :=
    congrArg (·.submatrix id Fin.castSucc) hN₁
  refine ⟨N₁ + N₂ + N₁.submatrix id Fin.castSucc * N₂, fun a b hba ↦ ?_, ?_, ?_⟩
  · simp [hN₁_tri a b hba, hN₂_tri a b hba, h_two_steps a b (by omega)]
  · show (Y₁ + Y₂ + Y₁ * Y₂) * v =
      initCols v * (N₁ + N₂ + N₁.submatrix id Fin.castSucc * N₂)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hN₁, hN₂]
    rw [← Matrix.mul_assoc, hN₁_init, Matrix.mul_assoc]
  · -- The product term vanishes next to the diagonal.
    simp [sum_add_distrib, h_two_steps]

variable {l : HCParam ε} {k : HCParam η} {L L' : ℕ} {e : X ⊕ Fin L ≃ n} {e' : X ⊕ Fin L' ≃ m}

private lemma IsStationary.toTauCeti (hP : IsStationary l k e e' d v i₀) :
    TauCeti.IsStationaryPosition (signMatrix ε) (signMatrix η) (intDiagonal l.lowestKType)
      (intDiagonal k.lowestKType) (e ∘ Sum.inl) (e' ∘ Sum.inl) d v i₀ where
  toIsUnitaryPosition := hP.toIsPosition.toTauCeti
  mul_submatrix_castSucc := hP.shift
  formAdjoint_mul_mul := by
    rw [← formAdjoint_eq_matrix_formAdjoint]
    exact hP.adjoint_weight_mul_eq
  col_eq_single x := funext fun i ↦ by
    simpa [Matrix.col_apply, Pi.single_apply, Function.comp_apply] using hP.apply_inl i x

/-- In a stationary position `(v, i₀)` for the parameters `l` and `k` let `μ` be the weight of the
lowest `K`-type of `l`, as a diagonal matrix. Then `μ ^ a v₁ = v_{a + 1}` for `a < j₀ = d + 1`. -/
lemma IsStationary.pow_mulVec_col_zero (hP : IsStationary l k e e' d v i₀) (a : Fin (d + 1)) :
    intDiagonal l.lowestKType ^ a.val *ᵥ v.col 0 = v.col a :=
  hP.toTauCeti.pow_mulVec_col_zero a

/-- Let `μ`, `μ'` be the weights of the lowest `K`-types of the parameters `l` of `U(ε)` and `k` of
`U(η)`, as diagonal matrices. Let `(v, i₀)` be a stationary position (`IsStationary`): a position in
which `μ v_j = v_{j + 1}` for `j < j₀ = d + 1`, and `i₀† μ i₀ = μ'`. If `a + b ≤ 2 d`, the pairing
of `μ ^ a v₁` and `μ ^ b v₁` for the hermitian form with signs `ε` is the pairing of `v_{j₀}` with
itself (which is `±1`) if `a + b = 2 d`, and `0` otherwise. -/
lemma IsStationary.gram_pow_mulVec (hP : IsStationary l k e e' d v i₀) {a b : ℕ}
    (hab : a + b ≤ 2 * d) :
    star (intDiagonal l.lowestKType ^ a *ᵥ v.col 0) ⬝ᵥ
        signMatrix ε *ᵥ intDiagonal l.lowestKType ^ b *ᵥ v.col 0 =
      if a + b = 2 * d then (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) else 0 :=
  hP.toTauCeti.star_dotProduct_pow_mulVec (isUnit_det_signMatrix ε)
    ((formAdjoint_eq_matrix_formAdjoint ε ε _).symm.trans (formAdjoint_intDiagonal l.lowestKType))
    hab

/-- Let `(v, i₀)` be a position of `U(η)` in `U(ε)` (`IsPosition`): the columns `v₁, …, v_{j₀}` of
`v`, where `j₀ = d + 1`, are independent with vanishing pairings for the form with signs `ε`,
except that of `v_{j₀}` with itself, and `i₀` is an isometry into their orthogonal complement. Let
`Y` and its adjoint `Y†` for the form lower the flag of the `v_j` (`LowersFlag`: each `v_j` goes
into the span of the earlier ones), and let `Y` act by `Y'` on the image of `i₀` modulo the span of
`v₁, …, v_{j₀ - 1}` (`InducesOn`). Then `tr Y = tr Y'`. -/
lemma IsPosition.trace_eq (hP : IsPosition ε η d v i₀) {Y : Matrix n n ℂ} {Y' : Matrix m m ℂ}
    {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : Y.trace = Y'.trace :=
  hP.toTauCeti.trace_eq IsHermitianInvolution.isHermitian (isUnit_det_signMatrix ε)
    (isUnit_det_signMatrix η) (TauCeti.lowersFlag_iff.mpr hY) (TauCeti.inducesModFlag_iff.mpr hY')
    (TauCeti.lowersFlag_iff.mpr ((formAdjoint_eq_matrix_formAdjoint ε ε Y) ▸ hYadj))

/-- Let `μ`, `μ'` be the weights of the lowest `K`-types of the parameters `l` of `U(ε)` and `k` of
`U(η)`, as diagonal matrices. Let `(v, i₀)` be a stationary position (`IsStationary`): a position in
which `μ v_j = v_{j + 1}` for `j < j₀ = d + 1`, and `i₀† μ i₀ = μ'`. Let `Y` and its adjoint `Y†`
lower the flag of the `v_j` (`LowersFlag`), with sums `σ` and `σ'` of the coefficients next to the
diagonal, and let `Y` act by `Y'` on the image of `i₀` modulo the span of `v₁, …, v_{j₀ - 1}`
(`InducesOn`). Then the phase `l.phase k (Y, Y') = tr μ Y - tr μ' Y'` equals `σ + conj σ'`. -/
lemma IsStationary.phase_eq (hP : IsStationary l k e e' d v i₀) {Y : Matrix n n ℂ}
    {Y' : Matrix m m ℂ} {σ σ' : ℂ} (hY : LowersFlag d v Y σ) (hY' : InducesOn d v i₀ Y Y')
    (hYadj : LowersFlag d v (formAdjoint ε ε Y) σ') : l.phase k (Y, Y') = σ + conj σ' :=
  hP.toTauCeti.trace_mul_sub_trace_mul_eq IsHermitianInvolution.isHermitian
    (isUnit_det_signMatrix ε) (isUnit_det_signMatrix η)
    ((formAdjoint_eq_matrix_formAdjoint ε ε _).symm.trans (formAdjoint_intDiagonal l.lowestKType))
    (TauCeti.lowersFlag_iff.mpr hY) (TauCeti.inducesModFlag_iff.mpr hY')
    (TauCeti.lowersFlag_iff.mpr ((formAdjoint_eq_matrix_formAdjoint ε ε Y) ▸ hYadj))

end New.DiscreteSeries

end
