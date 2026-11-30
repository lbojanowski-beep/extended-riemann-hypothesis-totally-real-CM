module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
public import New.Spanning.RemainingTerms.Data
public import New.Spanning.RemainingTerms.FrameCount
import New.Spanning.Unfolding.ReducedPoints

/-!
# The part in `X₀` of a frame, moves, and lifts of a lattice

The lemmas that are used to count, round by round, the frames over a lattice `L ⊆ Λ ∩ X₀`, where `Λ`
is the lattice of a class. A move is a unipotent element of the congruence level `M` that fixes the
standard frame. For a term, `Ξ₀` consists of the first `ϱ` rows of the matrix of products, and `δ`
is the leading minor of that matrix whose order is the cell rank of the term.

Notions from other files:
* The frame is `e₁, …, e_ϱ, z`, `A` is the isotropic space spanned by the `e_i`, and `X₀` is the
  space with the indices `𝔰.κ`; `frameMiddle` takes the coordinates in `X₀ ⊕ Ez` of a frame.
* `frameProducts γ` is the matrix of products of the frame with its image under `γ`.
* `translateByClassReps c c' γ` is `h_c⁻¹ γ h_c'`, and `γ ∈ termsOver c s c'` says that it
  stabilises the standard lattice and has the reduction `s`.
* `classCoordX₀ c` gives the coordinates of vectors of `X₀` in the lattice `Λ` of the class `c`;
  `classLatticeX₀ c` is `Λ ∩ X₀`.
* `termLattice c c' γ` consists of the vectors `v` of `Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ A)` is orthogonal to the frame of `γ`.

## Main definitions and results

* `New.Filling.exists_framePartX₀_mul_eq_sub_smul`: every row `η` of vectors of `Λ ∩ X₀` gives a
  move, which subtracts `M η Ξ₀` from the part in `X₀` of a frame.
* `New.Filling.exists_isLift`, `New.Filling.exists_conjTranspose_mul_eq_of_row_mem`: if `L` lies in
  the lattice of a term, it lifts linearly to vectors orthogonal to the frame; two lifts in one
  coset of the products with vectors of `L` differ by the products with a rational row `η`.
* `New.Filling.complementLattice`: the lattice `P = Λ ∩ X₀ ∩ L^⊥`, which has the corank of `L` as
  its rank.
* `New.Filling.HasCellRank.exists_framePartX₀_sub_eq`: parts in `X₀` that are congruent modulo
  `M δ` differ by `M η Ξ₀`.
-/

@[expose] public section

namespace New.Tower.Filling
open New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E]

/-! ## Matrices and lattices over the finite adeles -/

lemma finAdeleMatrix_mul {l m n : Type} [Fintype m] (A : Matrix l m E) (B : Matrix m n E) :
    finAdeleMatrix (A * B) = finAdeleMatrix A * finAdeleMatrix B :=
  Matrix.map_mul (f := algebraMap E (𝔸f E))

lemma finAdeleMatrix_add {m n : Type} (A B : Matrix m n E) :
    finAdeleMatrix (A + B) = finAdeleMatrix A + finAdeleMatrix B :=
  Matrix.map_add _ (map_add (algebraMap E (𝔸f E))) A B

/-- A linear system `M w = T` over `E` that has a solution `s` over the finite adeles
(`finAdeleMatrix` reads a rational matrix there) has rational solutions near `s`: every open set
that contains `s` contains one. -/
lemma exists_mul_eq_of_finAdeleMatrix_mul_eq {m n ι : Type} [Fintype m] [Fintype n]
    {M : Matrix m n E}
    {T : Matrix m ι E} {U : Set (Matrix n ι (𝔸f E))} (hU : IsOpen U) {s : Matrix n ι (𝔸f E)}
    (hs : s ∈ U) (h_solves : finAdeleMatrix M * s = finAdeleMatrix T) :
    ∃ w : Matrix n ι E, finAdeleMatrix w ∈ U ∧ M * w = T := by
  -- Take a basis `y` of the kernel of `M` and write `1 = y e + b M`. The solutions are the matrices
  -- `y t + b T`, and `t` can be approximated by a rational matrix.
  classical
  let d : ℕ := finrank E M.mulVecLin.ker
  obtain ⟨y, -, hy⟩ : ∃ y : Matrix n (Fin d) E, HasLeftInv y ∧ colSpan y = M.mulVecLin.ker :=
    exists_hasLeftInv_colSpan_eq M.mulVecLin.ker
  obtain ⟨e, b, h_one⟩ : ∃ (e : Matrix (Fin d) n E) (b : Matrix n m E), y * e + b * M = 1 :=
    exists_mul_add_mul_eq_one hy.ge
  have h_ker : M * y = 0 := mul_eq_zero_of_colSpan_le_ker hy.le
  have h_split : finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T) = s :=
    calc finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T)
        = finAdeleMatrix (y * e + b * M) * s := by
          rw [finAdeleMatrix_mul b T, ← h_solves]
          simp [finAdeleMatrix_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = s := by simp [h_one]
  have h_special : M * (b * T) = T := by
    apply Matrix.map_injective (algebraMap E (𝔸f E)).injective
    calc finAdeleMatrix (M * (b * T))
        = finAdeleMatrix M *
          (finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T)) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc (finAdeleMatrix M), ← finAdeleMatrix_mul,
            ← finAdeleMatrix_mul, h_ker]
          simp
      _ = finAdeleMatrix T := by rw [h_split, h_solves]
  let V : Set (Matrix (Fin d) ι (𝔸f E)) := {t | finAdeleMatrix y * t + finAdeleMatrix (b * T) ∈ U}
  have h_mem : finAdeleMatrix e * s ∈ V := by rwa [Set.mem_ofPred_eq, h_split]
  have h_dense : DenseRange (finAdeleMatrix : Matrix (Fin d) ι E → Matrix (Fin d) ι (𝔸f E)) :=
    .piMap fun _ ↦ .piMap fun _ ↦ denseRange_algebraMap_finAdele
  obtain ⟨t, ht⟩ : ∃ t : Matrix (Fin d) ι E, finAdeleMatrix t ∈ V :=
    h_dense.exists_mem_open (hU.preimage (by fun_prop)) ⟨finAdeleMatrix e * s, h_mem⟩
  refine ⟨y * t + b * T, ?_, ?_⟩
  · rwa [finAdeleMatrix_add, finAdeleMatrix_mul]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, h_ker, Matrix.zero_mul, zero_add, h_special]

/-- A matrix whose columns lie in the column lattice of `ξ` is `ξ` times an integral matrix. -/
lemma exists_isIntMatrix_mul_eq_of_col_mem {σ τ ι : Type} [Fintype ι] {M : Matrix σ τ (𝔸f E)}
    {ξ : Matrix σ ι (𝔸f E)} (h_col : ∀ j : τ, M.col j ∈ colLattice (Ô E) ξ) :
    ∃ W : Matrix ι τ (𝔸f E), IsIntMatrix (Ô E) W ∧ ξ * W = M := by
  obtain ⟨w, hw⟩ : ∃ w : τ → ι → 𝔸f E, ∀ j : τ, w j ∈ intVectors (Ô E) ι ∧ ξ *ᵥ w j = M.col j :=
    Classical.skolem.1 h_col
  exact ⟨(of w)ᵀ, fun i j ↦ (hw j).left i, Matrix.ext fun i j ↦ congrFun (hw j).right i⟩

/-- Scaling a matrix by an idele scales the lattice spanned by its columns. -/
lemma colLattice_smul {σ ι : Type} [Fintype ι] (a : (𝔸f E)ˣ) (M : Matrix σ ι (𝔸f E)) :
    colLattice (Ô E) (a • M) = a • colLattice (Ô E) M := by
  ext w
  simp [colLattice, Submodule.mem_smul_pointwise_iff_exists, Units.smul_def]

/-- Multiplication by an adelic matrix with a left inverse is injective. -/
lemma injective_restrictScalars_mulVecLin {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} {l : Matrix τ κ (𝔸f E)} (hl : l * m = 1) :
    Function.Injective (m.mulVecLin.restrictScalars (Ô E)) :=
  Function.LeftInverse.injective (g := l.mulVec) fun v ↦ by simp [hl]

/-- Let the idele `d` be the nonzero number `δ`. If the columns of the rational matrix `v` lie in
`d` times the lattice of the vectors that `H` makes integral, then `H` makes `δ⁻¹ v` integral. -/
lemma isIntMatrix_mul_finAdeleMatrix_inv_smul {σ κ n : Type} [Fintype κ] {H : Matrix σ κ (𝔸f E)}
    {v : Matrix κ n E} {δ : E} (hδ : δ ≠ 0) {d : (𝔸f E)ˣ} (hd : d.val = δ)
    (h_mem : ∀ i : n, ((↑) : E → 𝔸f E) ∘ v.col i ∈ d • preimageLattice (Ô E) H) :
    IsIntMatrix (Ô E) (H * finAdeleMatrix (δ⁻¹ • v)) := by
  intro r i
  obtain ⟨x, hx, h_multiple⟩ := h_mem i
  have h_col : (finAdeleMatrix (δ⁻¹ • v)).col i = x := by
    funext a
    have h_entry : d.val * x a = v a i := congrFun h_multiple a
    change ((δ⁻¹ * v a i : E) : 𝔸f E) = x a
    rw [map_mul, ← h_entry, hd, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul]
  change (H *ᵥ (finAdeleMatrix (δ⁻¹ • v)).col i) r ∈ Ô E
  rw [h_col]
  exact hx r

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Let `m` have a left inverse, and let `A` be invertible over the finite adeles, with integral
entries. Then the lattice spanned by the columns of `m A` has index `[det A]`, the generalised
index, in the lattice spanned by the columns of `m`. -/
lemma submoduleIndex_colLattice_mul {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} (hm : HasLeftInv m) {A : GL τ (𝔸f E)} (hA : IsIntMatrix (Ô E) A.val) :
    submoduleIndex (colLattice (Ô E) (m * A.val)) (colLattice (Ô E) m) = genIndex A.val.det := by
  obtain ⟨l, hl⟩ := hm
  have h_inj : Function.Injective (m.mulVecLin.restrictScalars (Ô E)).toAddMonoidHom :=
    injective_restrictScalars_mulVecLin hl
  have h_unfold : colLattice (Ô E) m =
      (intVectors (Ô E) τ).map (m.mulVecLin.restrictScalars (Ô E)) := rfl
  rw [← submoduleIndex_colLattice_intVectors hA, colLattice_mul, h_unfold, submoduleIndex,
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
  exact congrArg Nat.cast (AddSubgroup.relIndex_map_map_of_injective _ _ h_inj)

/-- Let the columns of the rational matrix `y` be independent, and let `L` be the lattice with the
basis `B = y a`, where `Bᴴ B` is integral. The rows of the products of `B` with the vectors of `L`
are the integral combinations of the rows of `Bᴴ B`. Their index among all integral rows, that is
the index of `L` in its dual lattice, is the square of `discriminant r L`, which is by definition
the square root of the generalised index of the Gram determinant `det (Bᴴ B)`. -/
lemma submoduleIndex_colLattice_gram_transpose {κ : Type} [Fintype κ] {r : ℕ}
    {y : Matrix κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (h_int : IsIntMatrix (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by
  have h_disc_pos : 0 < discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) :=
    IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩
  rw [discriminant_colLattice hy] at h_disc_pos ⊢
  set Γ : Matrix (Fin r) (Fin r) (𝔸f E) := (finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val)
  have h_pos : 0 < genIndex Γ.det := Real.sqrt_pos.1 h_disc_pos
  obtain ⟨G, hG⟩ : IsUnit Γᵀ := (isUnit_transpose Γ).2
    ((isUnit_iff_isUnit_det Γ).2 (genIndex.apply_ne_zero_iff.1 h_pos.ne'))
  have hG_int : IsIntMatrix (Ô E) G.val := by
    rw [hG]
    exact h_int.transpose
  rw [Real.sq_sqrt h_pos.le, ← hG, submoduleIndex_colLattice_intVectors hG_int, hG, det_transpose]

section Saturated

variable {κ P : Type} [Fintype κ] [DecidableEq κ] [Fintype P] {H' : Matrix κ P (𝔸f E)}
  {H : Matrix P κ (𝔸f E)}

/-- Let the adelic matrix `H` have a left inverse. A rational vector of the subspace `V` that `H`
makes integral lies in the saturated lattice of `V`, the lattice of the vectors in the adelic span
of `V` that `H` makes integral. -/
lemma coe_mem_saturatedLattice (h_inv : H' * H = 1) {V : Submodule E (κ → E)} {v : κ → E}
    (hv : v ∈ V) (hv_int : ((↑) : E → 𝔸f E) ∘ v ∈ preimageLattice (Ô E) H) :
    ((↑) : E → 𝔸f E) ∘ v ∈ saturatedLattice h_inv V := by
  classical
  -- The vector has coordinates `s` in the basis `m` of the saturated lattice. They are integral,
  -- since `H m` has an integral left inverse `p`.
  let m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_inv V).val
  obtain ⟨⟨-, p, hp_int, hp⟩, y, a, -, hy, hm⟩ : IsPrimitiveMatrix (Ô E) (H * m) ∧
      ∃ y : Matrix κ (Fin (finrank E V)) E, ∃ a : GL (Fin (finrank E V)) (𝔸f E),
        HasLeftInv y ∧ colSpan y = V ∧ m = finAdeleMatrix y * a.val :=
    (sublatticeBasis h_inv V).property
  obtain ⟨t, rfl⟩ : ∃ t : Fin (finrank E V) → E, y *ᵥ t = v := hy.ge hv
  obtain ⟨s, hs⟩ : ∃ s : Fin (finrank E V) → 𝔸f E, m *ᵥ s = ((↑) : E → 𝔸f E) ∘ (y *ᵥ t) :=
    ⟨a⁻¹.val *ᵥ (((↑) : E → 𝔸f E) ∘ t), funext fun i ↦ by
      simp [hm, Matrix.mul_assoc, (algebraMap E (𝔸f E)).map_mulVec]⟩
  have hs_int : p *ᵥ H *ᵥ m *ᵥ s ∈ intVectors (Ô E) (Fin (finrank E V)) := by
    rw [hs]
    exact hp_int.mulVec hv_int
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hp, one_mulVec] at hs_int
  exact ⟨s, hs_int, hs⟩

/-- Let the adelic matrix `H` have the left inverse `H'`, and let `Λ` be the saturated lattice of
the subspace `V`, the lattice of the vectors in the adelic span of `V` that `H` makes integral. For
a finite idele `d` in `Ô`, the index of `d Λ` in `Λ` as additive groups is `[d] ^ dim V`. Here
`[d] = genIndex d` is the generalised index, the inverse of the factor by which `d` scales Haar
measure on the finite adeles. -/
lemma submoduleIndex_smul_saturatedLattice (h_inv : H' * H = 1) (V : Submodule E (κ → E))
    {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • saturatedLattice h_inv V) (saturatedLattice h_inv V) : ℝ) =
      genIndex d.val ^ finrank E V := by
  -- If `m` is the basis of `Λ`, then `d Λ` has the basis `m A`, with `A` the scalar matrix of `d`.
  let m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_inv V).val
  let A : GL (Fin (finrank E V)) (𝔸f E) := d • 1
  obtain ⟨p, -, hp : p * (H * m) = 1⟩ := (isPrimitiveMatrix_mul_sublatticeBasis h_inv V).right
  have hm : HasLeftInv m := ⟨p * H, by rw [Matrix.mul_assoc, hp]⟩
  have hA : A.val = d.val • 1 := rfl
  have h_basis : d • saturatedLattice h_inv V = colLattice (Ô E) (m * A.val) := by
    rw [hA, Matrix.mul_smul, Matrix.mul_one, saturatedLattice, ← colLattice_smul, Units.smul_def]
  calc (submoduleIndex (d • saturatedLattice h_inv V) (saturatedLattice h_inv V) : ℝ)
      = genIndex A.val.det := by
        rw [h_basis]
        exact submoduleIndex_colLattice_mul hm (.smul hd .one)
    _ = genIndex d.val ^ finrank E V := by simp [hA]

end Saturated

/-! ## The part in `X₀` of a frame, and moves -/

/-- The part in `X₀` of the frame of `γ`: the coordinates at the indices `𝔰.κ` of the images of the
frame vectors. -/
def framePartX₀ (γ : S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (frameMiddle γ.val.val).toRows₁

omit [HasPrimitiveRoot5040 E] in
/-- The product of an isotropic frame vector with the image of a frame vector is the coordinate of
the image at the dual isotropic vector. -/
lemma frameProducts_castSucc_apply (γ : S.G E) (i : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ i.castSucc a = γ.val.val (.inr (.inr i)) (𝔰.besselFrame a) := by
  simp [frameGram, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- The product of `z` with the image of a frame vector is `-N` times the coordinate of the image
along `z`. -/
lemma frameProducts_top_apply (γ : S.G E) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ 𝔰.top a = -(S.N : E) * γ.val.val 𝔰.z (𝔰.besselFrame a) := by
  simp [frameGram, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Two frames with the same products and the same part in `X₀` agree outside the isotropic
space. -/
lemma apply_inr_besselFrame_eq {γ γ' : S.G E} (hZ : S.frameProducts γ' = S.frameProducts γ)
    (h_part : framePartX₀ γ' = framePartX₀ γ) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    γ'.val (.inr i) (𝔰.besselFrame a) = γ.val (.inr i) (𝔰.besselFrame a) := by
  rcases i with (i | i) | i
  · exact congrFun₂ h_part i a
  · simpa [frameProducts_top_apply, S.N_prime.ne_zero] using congrFun₂ hZ 𝔰.top a
  · simpa [frameProducts_castSucc_apply] using congrFun₂ hZ i.castSucc a

/-- Let `E` contain a primitive 5040th root of unity, let `S` be a filling of shape `𝔰` with the
congruence level `M = S.M`, and let the `ϱ` columns of `η` be rational vectors of `Λ ∩ X₀`. Then
there is a move `u`, that is, a rational unipotent element of level `M` for `Λ` that fixes the
standard frame, with the following property. For every `γ`, the coordinates in `X₀` of the frame of
`u γ` (`framePartX₀`) are those of the frame of `γ` minus `M η Ξ₀`. -/
lemma exists_framePartX₀_mul_eq_sub_smul (c : S.Classes) {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hη : IsIntMatrix (Ô E)
      (S.classCoordX₀ c * finAdeleMatrix η *
        Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val))) :
    ∃ u ∈ S.classUnipotent₀ c, ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) •
        (η * isotropicRows (S.frameProducts γ)) := by
  -- The Eichler map made from `η` fixes the standard frame, as `η` is orthogonal to it.
  let v : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := fromRows 0 ((η.fromRows 0).fromRows 0)
  let x : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := inclMatrix E Sum.inl
  have hv_int : IsIntMatrix (Ô E)
      (S.classCoord c * finAdeleMatrix v *
        Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) := by
    simpa [v, classCoord_eq_fromBlocks, IsIntMatrix, Matrix.mul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_apply] using hη
  have hv_frame (b : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
      (vᴴ * S.ratGram) b (𝔰.besselFrame a) = 0 := by
    cases a using Fin.lastCases <;> simp [v, Shape.Form.splitGram, Shape.middleGram,
      Matrix.mul_apply]
  obtain ⟨u, -, hu, τ, hu_eq⟩ : ∃ u ∈ S.classUnipotent c,
      ((∀ (b : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)), (vᴴ * S.ratGram) b (𝔰.besselFrame a) = 0) →
        u ∈ S.classUnipotent₀ c) ∧
      ∃ τ : E, u.val.val = 1 + (S.M : E) •
        (x * (vᴴ * S.ratGram) - (v + x * (τ • (vᴴ * S.ratGram * v) - 0)) * (xᴴ * S.ratGram)) :=
    S.exists_mem_classUnipotent_eq_one_add_smul c id v 0 (by simp [v]) (by simp) hv_int
      (by simp [IsIntMatrix]) rfl
  refine ⟨u, hu hv_frame, fun γ ↦ Matrix.ext fun i b ↦ ?_⟩
  -- In the coordinates of `X₀` the rows of `x` vanish, and those of `v` are those of `η`.
  change (u.val.val * frameImage γ.val.val) (𝔰.indexX₀ i) b =
    (framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ))) i b
  have h_products :
      xᴴ * (S.ratGram * frameImage γ.val.val) = isotropicRows (S.frameProducts γ) := by
    rw [← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_frameImage]
  have hx (Y : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E) : (x * Y) (𝔰.indexX₀ i) b = 0 := by
    simp [x, inclMatrix, Matrix.mul_apply]
  have hv (Y : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E) : (v * Y) (𝔰.indexX₀ i) b = (η * Y) i b :=
    rfl
  simp only [hu_eq, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.one_mul, h_products]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hx, Matrix.add_apply, hx, hv,
    Matrix.sub_apply, Matrix.smul_apply, zero_sub, add_zero, smul_neg, ← sub_eq_add_neg]
  rfl

omit [HasPrimitiveRoot5040 E] in
/-- The middle part of the frame of the translate by class representatives `h_c⁻¹ γ h_c'`, in the
coordinates of the lattice of the class `c`: the part in `X₀` is carried over by `S.classCoordX₀ c`,
and the part along `z` stays. -/
lemma frameMiddle_translateByClassReps (c c' : S.Classes) (γ : S.G E) :
    frameMiddle (S.translateByClassReps c c' γ).val.val =
      (S.classCoordX₀ c).fromCols (fromRows 0 (1 : Matrix Unit Unit (𝔸f E))) *
        finAdeleMatrix (frameMiddle γ.val.val) *
        diagonal fun b : Fin (𝔰.ϱ + 1) ↦ S.uFin.val ^ (𝔰.ϱ - b.val) := by
  refine Matrix.ext fun i b ↦ ?_
  simp [frameMiddle, frameImage_translateByClassReps, classCoord_eq_fromBlocks, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- The `frameMiddle` of the translate gives the coordinates in `X₀ ⊕ Ez` of the image of the frame
under `γ`, in the basis of the lattice `h_c Λ₀` of `c`. Take the products of these vectors with the
columns of `S.classCoordX₀ c`, using the Gram matrix `S.latticeMiddle (𝔸f E)` of `X₀ ⊕ Ez` in the
lattice basis. They equal `diag(u_f^(ϱ - b))` times the conjugate transpose of `framePartX₀ γ`,
the coordinates in `X₀` of that image, embedded in the finite adeles. -/
lemma frameMiddle_translateByClassReps_mul_classCoordX₀ (c c' : S.Classes) (γ : S.G E) :
    (frameMiddle (S.translateByClassReps c c' γ).val.val)ᴴ * S.latticeMiddle (𝔸f E) *
        S.classCoordX₀ c =
      diagonal (fun b : Fin (𝔰.ϱ + 1) ↦ S.uFin.val ^ (𝔰.ϱ - b.val)) *
        (finAdeleMatrix (framePartX₀ γ))ᴴ := by
  have h_diag_herm :
      (diagonal fun b : Fin (𝔰.ϱ + 1) ↦ S.uFin.val ^ (𝔰.ϱ - b.val))ᴴ =
        diagonal fun b : Fin (𝔰.ϱ + 1) ↦ S.uFin.val ^ (𝔰.ϱ - b.val) := by
    refine Matrix.ext fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [star_pow, S.star_uFin]
    · simp [hxy, Ne.symm hxy]
  -- The basis of `X₀` is orthonormal and orthogonal to `z`.
  have h_gram : ((S.classCoordX₀ c).fromCols (fromRows 0 (1 : Matrix Unit Unit (𝔸f E))))ᴴ *
      S.latticeMiddle (𝔸f E) * S.classCoordX₀ c = (S.ratMiddle (𝔸f E)).toCols₁ :=
    Matrix.ext fun i k ↦ by
      simpa [classCoord_eq_fromBlocks, splitGram, fromBlocks_conjTranspose, fromBlocks_multiply]
        using congrFun₂ (classCoord_conj_splitGram c) (.inr (.inl i)) (𝔰.indexX₀ k)
  rw [frameMiddle_translateByClassReps, conjTranspose_mul, h_diag_herm, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ _ (S.classCoordX₀ c), h_gram]
  refine Matrix.ext fun b k ↦ ?_
  simp [framePartX₀, middleGram, Matrix.mul_apply, Matrix.one_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Let `Λ` be the lattice of the class `c`. After multiplying column `i` by `u_f^(ϱ - i)`, the
parts in `X₀` of two frames of terms over `c` with the same matrix of products differ by vectors of
`Λ ∩ X₀`. -/
lemma col_framePartX₀_sub_mem {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s' c'')
    (hZ : S.frameProducts γ' = S.frameProducts γ) (i : Fin (𝔰.ϱ + 1)) :
    S.uFin.val ^ (𝔰.ϱ - i.val) • (((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) ∈
      S.classLatticeX₀ c := by
  -- Both frames lie in `Λ`, and they have the same part along `z`.
  have hz_eq : γ'.val.val 𝔰.z (𝔰.besselFrame i) = γ.val.val 𝔰.z (𝔰.besselFrame i) := by
    simpa [frameProducts_top_apply, S.N_prime.ne_zero] using congrFun₂ hZ 𝔰.top i
  intro k
  have h_entry :
      (S.classCoordX₀ c *ᵥ
          (S.uFin.val ^ (𝔰.ϱ - i.val) •
            (((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i))) k =
        frameMiddle (S.translateByClassReps c c'' γ').val.val k i -
          frameMiddle (S.translateByClassReps c c' γ).val.val k i := by
    rw [frameMiddle_translateByClassReps, frameMiddle_translateByClassReps,
      Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp [framePartX₀, hz_eq, Matrix.mul_apply, mulVec, dotProduct, mul_sub]
    simp only [add_mul, add_sub_add_right_eq_sub, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  change (S.classCoordX₀ c *ᵥ _) k ∈ Ô E
  rw [h_entry]
  exact sub_mem (termsOver.isIntMatrix_translateByClassReps h_over' _ _)
    (termsOver.isIntMatrix_translateByClassReps h_over _ _)

omit [HasPrimitiveRoot5040 E] in
/-- Variant of `col_framePartX₀_sub_mem` with rational multiplier `(c_W : E) ^ ϱ`. -/
lemma col_cW_pow_smul_framePartX₀_sub_mem {c c' c'' : S.Classes} {s s' : S.ResidueGL}
    {γ γ' : S.G E} (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s' c'')
    (hZ : S.frameProducts γ' = S.frameProducts γ) (i : Fin (𝔰.ϱ + 1)) :
    (S.cW : 𝔸f E) ^ 𝔰.ϱ • (((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) ∈
      S.classLatticeX₀ c := by
  have hi : i.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 i.isLt
  have h_mem := col_framePartX₀_sub_mem h_over h_over' hZ i
  let q : 𝔸f E := (S.cW : 𝔸f E) ^ i.val * ((S.cW : 𝔸f E) * S.uFin⁻¹.val) ^ (𝔰.ϱ - i.val)
  have hq_mem : q ∈ Ô E :=
    mul_mem (pow_mem (natCast_mem (Ô E) S.cW) i.val) (pow_mem S.uFin_dvd_cW (𝔰.ϱ - i.val))
  have hq_eq : q * S.uFin.val ^ (𝔰.ϱ - i.val) = (S.cW : 𝔸f E) ^ 𝔰.ϱ := by
    dsimp [q]
    rw [mul_pow, mul_assoc, mul_assoc, ← mul_pow, S.uFin.inv_mul, one_pow, mul_one, ← pow_add,
      Nat.add_sub_cancel' hi]
  have h_smul := Submodule.smul_mem (S.classLatticeX₀ c) ⟨q, hq_mem⟩ h_mem
  have h_eq_vec : (⟨q, hq_mem⟩ : Ô E) • (S.uFin.val ^ (𝔰.ϱ - i.val) •
        (((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i)) =
      (S.cW : 𝔸f E) ^ 𝔰.ϱ • (((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) := by
    rw [Subring.smul_def, smul_smul, hq_eq]
  rwa [h_eq_vec] at h_smul

/-! ## Lifts of a lattice -/

/-- Let `L` be the lattice with the basis `y a`, where `y` is rational and `a` is adelic, let
`e_1, …, e_ϱ` be the basis of the isotropic space `A` and of the lattice `Λ ∩ A`, and let `M = S.M`.
The matrix `w` gives a linear map from `L` to `M (Λ ∩ A)`, namely `y t ↦ M ∑ e_i (w t)_i`, such that
each vector of `L` plus its image is orthogonal to the frame of `γ`. -/
structure IsLift {r : ℕ} (γ : S.G E) (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E))
    (w : Matrix (Fin 𝔰.ϱ) (Fin r) E) : Prop where
  /-- The map takes the basis `y a` into `M (Λ ∩ A)` with `D_A⁻¹` scaling. -/
  isIntMatrix : IsIntMatrix (Ô E)
    (Matrix.diagonal (fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) * finAdeleMatrix w * a.val)
  /-- The lifted vectors are orthogonal to the frame of `γ`. -/
  orthogonal : (framePartX₀ γ)ᴴ * y + (S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w) = 0

omit [HasPrimitiveRoot5040 E] in
/-- The lattice `L_γ = S.termLattice c c' γ` consists of the vectors `v` of `Λ ∩ X₀` such that some
vector of `v + M (Λ ∩ A)` is orthogonal to the frame of `γ`. If the lattice spanned by the columns
of `y a` lies in `L_γ`, then it has a rational lift: a linear map to `M (Λ ∩ A)`, given by a
rational matrix `w`, such that each vector plus its image is orthogonal to the frame of `γ`. -/
lemma exists_isLift {c c' : S.Classes} {γ : S.G E} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)}
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c c' γ) :
    ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsLift γ y a w := by
  -- By the definition of `L_γ`, each vector of the basis `y a` has a lift over the finite adeles.
  let lift : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) E := (S.M : E) • (isotropicRows (S.frameProducts γ))ᴴ
  let D_A : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) (𝔸f E) :=
    diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin.val ^ (𝔰.ϱ - b.val)
  let D_A_inv : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) (𝔸f E) :=
    diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)
  have hDA_inv : D_A_inv * D_A = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [← mul_pow, S.uFin.inv_mul]
    · simp [hxy]
  obtain ⟨W, hW_int, hW⟩ : ∃ W : Matrix (Fin 𝔰.ϱ) (Fin r) (𝔸f E),
      IsIntMatrix (Ô E) (D_A_inv * W) ∧
      finAdeleMatrix lift * W =
        (finAdeleMatrix (framePartX₀ γ))ᴴ * (finAdeleMatrix y * a.val) := by
    let D_F : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
      diagonal fun b : Fin (𝔰.ϱ + 1) ↦ S.uFin.val ^ (𝔰.ϱ - b.val)
    let D_F_inv : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
      diagonal fun b : Fin (𝔰.ϱ + 1) ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)
    let P_k : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
      (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ
    have hD_F_herm : D_Fᴴ = D_F := by
      refine Matrix.ext fun x y ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp [D_F, star_pow, S.star_uFin]
      · simp [D_F, hxy, Ne.symm hxy]
    have hD_A_herm : D_Aᴴ = D_A := by
      refine Matrix.ext fun x y ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp [D_A, star_pow, S.star_uFin]
      · simp [D_A, hxy, Ne.symm hxy]
    have h_iso : isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
          (S.translateByClassReps c c' γ)) =
        D_A * isotropicRows (finAdeleMatrix (S.frameProducts γ)) * D_F := by
      rw [frameGram_translateByClassReps]
      refine Matrix.ext fun b i ↦ ?_
      simp [isotropicRows, D_A, D_F, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hP_k : S.ideleM • P_k = D_F * finAdeleMatrix lift * D_A := by
      have h_lift : finAdeleMatrix lift =
          S.ideleM • (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ := by
        refine Matrix.ext fun b i ↦ ?_
        simp [lift, Units.smul_def, ideleM_val]
      calc S.ideleM • P_k
          = S.ideleM • (D_F * ((isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * D_A)) := by
            rw [show P_k = (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
                  (S.translateByClassReps c c' γ)))ᴴ from rfl,
              h_iso, conjTranspose_mul, conjTranspose_mul, hD_F_herm, hD_A_herm]
        _ = D_F * (S.ideleM • (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ) * D_A := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = D_F * finAdeleMatrix lift * D_A := by rw [h_lift]
    have hDF_inv : D_F_inv * D_F = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      refine Matrix.ext fun x y ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp [← mul_pow, S.uFin.inv_mul]
      · simp [hxy]
    obtain ⟨W', hW'_int, hW'⟩ : ∃ W' : Matrix (Fin 𝔰.ϱ) (Fin r) (𝔸f E), IsIntMatrix (Ô E) W' ∧
        (S.ideleM • P_k) * W' =
          D_F * ((finAdeleMatrix (framePartX₀ γ))ᴴ * (finAdeleMatrix y * a.val)) := by
      refine exists_isIntMatrix_mul_eq_of_col_mem fun k ↦ ?_
      obtain ⟨-, h_mem⟩ := h_le (col_mem_colLattice k)
      rw [frameMiddle_translateByClassReps_mul_classCoordX₀, ← colLattice_smul] at h_mem
      rw [← Matrix.mul_assoc D_F]
      exact h_mem
    refine ⟨D_A * W', ?_, ?_⟩
    · simpa [← Matrix.mul_assoc, hDA_inv, Matrix.one_mul] using hW'_int
    · calc finAdeleMatrix lift * (D_A * W')
          = (D_F_inv * D_F) * (finAdeleMatrix lift * (D_A * W')) := by rw [hDF_inv, Matrix.one_mul]
        _ = D_F_inv * ((D_F * finAdeleMatrix lift * D_A) * W') := by
            simp only [Matrix.mul_assoc]
        _ = D_F_inv * (D_F * ((finAdeleMatrix (framePartX₀ γ))ᴴ * (finAdeleMatrix y * a.val))) := by
            rw [← hP_k, hW']
        _ = (finAdeleMatrix (framePartX₀ γ))ᴴ * (finAdeleMatrix y * a.val) := by
            rw [← Matrix.mul_assoc D_F_inv, hDF_inv, Matrix.one_mul]
  -- The lifts solve a rational linear system, so there is a rational one near `-W a⁻¹`.
  obtain ⟨w, hw_int, hw⟩ : ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E,
      IsIntMatrix (Ô E) (D_A_inv * finAdeleMatrix w * a.val) ∧ lift * w = -((framePartX₀ γ)ᴴ * y) := by
    refine exists_mul_eq_of_finAdeleMatrix_mul_eq
      (U := {s | IsIntMatrix (Ô E) (D_A_inv * s * a.val)})
      (isOpen_Ô.matrix.preimage (by fun_prop)) (s := -(W * a⁻¹.val))
      ?_ ?_
    · simpa [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc] using hW_int.neg
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, hW]
      simp [Matrix.mul_assoc, finAdeleMatrix_conjTranspose, Matrix.map_neg]
  exact ⟨w, hw_int, by rw [← Matrix.smul_mul, hw, add_neg_cancel]⟩

/-- Let `E` contain a primitive 5040th root of unity. Let `L ⊆ Λ ∩ X₀` have the basis `B = y a`,
where `Λ` is the lattice of the class `c` and the columns of `y` are independent. The lattice
spanned by the rows of `Bᴴ B` has the index `(disc L) ^ 2` in the integral rows: this is the index
of `L` in its dual. -/
lemma submoduleIndex_gram_eq_discriminant_sq {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * (finAdeleMatrix y * a.val)) :=
    colLattice_le_preimageLattice_iff.1 h_le
  exact submoduleIndex_colLattice_gram_transpose hy a
    (isIntMatrix_conjTranspose_mul_of_classCoordX₀ h_int h_int)

omit [HasPrimitiveRoot5040 E] in
/-- Let `Λ` be the lattice of the class `c`, and let `L ⊆ Λ ∩ X₀` have the basis `m = y a`, where
the columns of the rational matrix `y` are independent. Let `w` be a rational matrix such that each
row of `w a` is an integral combination of the rows of the Gram matrix `mᴴ m`; that is, the map
`y t ↦ w t` is given by products with vectors of `L` over the finite adeles. Then it is given by the
products with a row `η` of rational vectors of `Λ ∩ X₀`. -/
lemma exists_conjTranspose_mul_eq_of_row_mem {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} {w : Matrix (Fin 𝔰.ϱ) (Fin r) E} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_rows : ∀ i : Fin 𝔰.ϱ,
      (Matrix.diagonal (fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) *
          finAdeleMatrix w * a.val) i ∈
        colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E)
        (S.classCoordX₀ c * finAdeleMatrix η *
          Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) ∧
      ηᴴ * y = w := by
  let m : Matrix 𝔰.κ (Fin r) (𝔸f E) := finAdeleMatrix y * a.val
  let D : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) (𝔸f E) :=
    Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin.val ^ (𝔰.ϱ - b.val)
  let Dinv : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.ϱ) (𝔸f E) :=
    Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)
  have hD_herm : Dᴴ = D := by
    refine Matrix.ext fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [D, star_pow, S.star_uFin]
    · simp [D, hxy, Ne.symm hxy]
  have hD_Dinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    refine Matrix.ext fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [← mul_pow, S.uFin.mul_inv]
    · simp [hxy]
  have h_unit : IsUnit (yᴴ * y).det := (det_gram_ne_zero hy).isUnit
  obtain ⟨T, hT_int, hT⟩ : ∃ T : Matrix (Fin r) (Fin 𝔰.ϱ) (𝔸f E),
      IsIntMatrix (Ô E) T ∧ (mᴴ * m)ᵀ * T = (Dinv * finAdeleMatrix w * a.val)ᵀ :=
    exists_isIntMatrix_mul_eq_of_col_mem h_rows
  let t : Matrix (Fin r) (Fin 𝔰.ϱ) (𝔸f E) := Tᵀᴴ
  have h_products_tw : Dinv * finAdeleMatrix w = (m * t)ᴴ * finAdeleMatrix y := by
    refine a.val.mul_left_inj_of_invertible.1 ?_
    rw [← transpose_transpose (Dinv * finAdeleMatrix w * a.val), ← hT, transpose_mul,
      transpose_transpose, conjTranspose_mul m, conjTranspose_conjTranspose, Matrix.mul_assoc,
      Matrix.mul_assoc]
  have h_products : finAdeleMatrix w = (m * t * D)ᴴ * finAdeleMatrix y := by
    calc finAdeleMatrix w
        = D * (Dinv * finAdeleMatrix w) := by
          rw [← Matrix.mul_assoc, hD_Dinv, Matrix.one_mul]
      _ = D * ((m * t)ᴴ * finAdeleMatrix y) := by rw [h_products_tw]
      _ = (m * t * D)ᴴ * finAdeleMatrix y := by
          simp only [m, conjTranspose_mul, hD_herm, Matrix.mul_assoc]
  let η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E := y * (yᴴ * y)⁻¹ * wᴴ
  have h_adelic : finAdeleMatrix η = m * t * D :=
    calc finAdeleMatrix η
        = finAdeleMatrix (y * (yᴴ * y)⁻¹) * ((finAdeleMatrix y)ᴴ * (m * t * D)) := by
          rw [finAdeleMatrix_mul, finAdeleMatrix_conjTranspose w, h_products, conjTranspose_mul,
            conjTranspose_conjTranspose]
      _ = finAdeleMatrix (y * ((yᴴ * y)⁻¹ * (yᴴ * y))) * a.val * t * D := by
        simp only [m, Matrix.map_mul, finAdeleMatrix_conjTranspose, Matrix.mul_assoc]
      _ = m * t * D := by rw [nonsing_inv_mul _ h_unit, Matrix.mul_one]
  refine ⟨η, ?_, ?_⟩
  · rw [h_adelic, Matrix.mul_assoc (S.classCoordX₀ c), Matrix.mul_assoc (m * t), hD_Dinv,
      Matrix.mul_one, ← Matrix.mul_assoc]
    exact (colLattice_le_preimageLattice_iff.1 h_le).mul hT_int.transpose.conjTranspose
  · simp [η, conjTranspose_nonsing_inv, Matrix.mul_assoc, nonsing_inv_mul _ h_unit]

/-- Let `L ⊆ Λ ∩ X₀` have the basis `m = y a`, with `Λ` the lattice of the class `c` and the columns
of `y` independent. Let `M = S.M` be the congruence level, let `Ξ₀` be the first `ϱ` rows of the
matrix of products of the standard frame with its image under `γ`, and write `F(γ) = framePartX₀ γ`
for the coordinates in `X₀` of that image. Let `w` be a lift of `L` for `γ`: `D_A⁻¹ w a` is
integral and `F(γ)ᴴ y + M Ξ₀ᴴ w = 0`. Let each row of `D_A⁻¹ (w' - w) a` be an integral combination
of the rows of `mᴴ m`. Then `F(u γ)ᴴ y = -M Ξ₀ᴴ w'` for some move `u ∈ S.classUnipotent₀ c`. -/
lemma IsLift.exists_conjTranspose_framePartX₀_mul_eq_neg {c : S.Classes} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {γ : S.G E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsLift γ y a w) (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_congr : ∀ i : Fin 𝔰.ϱ,
      (Matrix.diagonal (fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) *
          finAdeleMatrix w' * a.val) i -
        (Matrix.diagonal (fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) *
          finAdeleMatrix w * a.val) i ∈
      colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * γ))ᴴ * y = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w')) := by
  have h_sub : finAdeleMatrix (w' - w) = finAdeleMatrix w' - finAdeleMatrix w :=
    Matrix.map_sub _ (map_sub (algebraMap E (𝔸f E))) w' w
  obtain ⟨η, hη, h_product⟩ : ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E)
        (S.classCoordX₀ c * finAdeleMatrix η *
          Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) ∧
      ηᴴ * y = w' - w := by
    refine exists_conjTranspose_mul_eq_of_row_mem hy h_le fun i ↦ ?_
    rw [h_sub, Matrix.mul_sub, Matrix.sub_mul]
    exact h_congr i
  obtain ⟨u, hu, h_moved⟩ : ∃ u ∈ S.classUnipotent₀ c, ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ)) :=
    exists_framePartX₀_mul_eq_sub_smul c hη
  have h_orth : (framePartX₀ γ)ᴴ * y = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w)) :=
    eq_neg_of_add_eq_zero_left hw.orthogonal
  refine ⟨u, hu, ?_⟩
  calc (framePartX₀ (u * γ))ᴴ * y
      = (framePartX₀ γ)ᴴ * y - (S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * (ηᴴ * y)) := by
        simp [h_moved, Matrix.sub_mul, Matrix.mul_assoc]
    _ = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w')) := by
        rw [h_orth, h_product, Matrix.mul_sub, smul_sub]
        abel

/-! ## The lattice orthogonal to `L` -/

/-- The lattice `P = Λ ∩ X₀ ∩ L^⊥`, where `Λ` is the lattice of the class `c` and the columns of `y`
span the same space as `L`. -/
noncomputable def complementLattice (S : Filling E 𝔰) {r : ℕ} (c : S.Classes)
    (y : Matrix 𝔰.κ (Fin r) E) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (LinearMap.ker yᴴ.mulVecLin)

/-- Let `Λ` be the lattice of the class `c`. A rational vector of `Λ ∩ X₀` that is orthogonal to the
columns of `y` lies in the lattice `P = complementLattice c y`. -/
lemma coe_mem_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E} {v : 𝔰.κ → E}
    (h_orthogonal : yᴴ *ᵥ v = 0) (hv : ((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c) :
    ((↑) : E → 𝔸f E) ∘ v ∈ S.complementLattice c y :=
  coe_mem_saturatedLattice (S.gram_classCoordX₀ c) h_orthogonal hv

/-- Let `Λ` be the lattice of the class `c`, and let `P` be the lattice of the vectors of `Λ ∩ X₀`
orthogonal to the columns of `y`. If these `r` columns are independent and `r + l = k`, then `P` has
the rank `l`: for a finite idele `d` in `Ô`, the index of `d P` in `P` is `[d] ^ l`, where `[d]` is
the generalised index. -/
lemma submoduleIndex_smul_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {l : ℕ} (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • S.complementLattice c y) (S.complementLattice c y) : ℝ) =
      genIndex d.val ^ l := by
  rw [complementLattice, submoduleIndex_smul_saturatedLattice _ _ hd,
    finrank_ker_conjTranspose h_rank hy]

/-! ## Congruent parts in `X₀` -/

variable {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ γ' : S.G E}

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` have the same matrix `Z` of products of the standard frame with its image, and
the cell rank `j`. For `γ` this means, with `D_i` the leading minor of order `i` of `Z`: for some
`t` with `t star t = 1` and every index `a ≥ j`, the flags of the frame and of its image share a
vector with leading coefficients `t` and `1` at `a`; `D_j ≠ 0`; and
`S.termDisc γ = |D_{ϱ+1}|² - N² |D_ϱ|²`, with `N = S.N`, is nonzero exactly when `j = ϱ + 1`. Let
`Y` be the first `j` rows of `Z` completed by rows of `1`, and let `v` be the difference of the
coordinates in `X₀` of the two images of the frame. The last column and the columns `k ≥ j` of
`v Y⁻¹` have length below `1` under the complex embedding `Φ w` of every infinite place `w`, as each
is the difference of two vectors of squared length at most `1/5`. -/
lemma HasCellRank.sum_norm_sq_sub_mul_inv_lt_one (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val ∨ k = 𝔰.top) (w : InfinitePlace E) :
    ∑ i : 𝔰.κ, ‖Φ w (((framePartX₀ γ' - framePartX₀ γ) *
      (paddedLeading j (S.frameProducts γ))⁻¹) i k)‖ ^ 2 < 1 := by
  let y (g : S.G E) (i : 𝔰.κ) : E :=
    (frameImage g.val.val *ᵥ (paddedLeading j (S.frameProducts γ))⁻¹.col k) (𝔰.indexX₀ i)
  have hk_top : k.val < j.val → k = 𝔰.top := fun h_lt ↦ hk.resolve_left h_lt.not_ge
  have h_short : 5 * ∑ i : 𝔰.κ, ‖Φ w (y γ i)‖ ^ 2 ≤ 1 :=
    (hγ.mulVec_eStar_eq_zero_and_sum_indexX₀_le k hk_top).right w
  have h_short' : 5 * ∑ i : 𝔰.κ, ‖Φ w (y γ' i)‖ ^ 2 ≤ 1 := by
    simpa only [y, hZ] using (hγ'.mulVec_eStar_eq_zero_and_sum_indexX₀_le k hk_top).right w
  have h_col (i : 𝔰.κ) : ((framePartX₀ γ' - framePartX₀ γ) *
      (paddedLeading j (S.frameProducts γ))⁻¹) i k = y γ' i - y γ i := by
    rw [Matrix.sub_mul]
    rfl
  calc ∑ i : 𝔰.κ, ‖Φ w (((framePartX₀ γ' - framePartX₀ γ) *
          (paddedLeading j (S.frameProducts γ))⁻¹) i k)‖ ^ 2
      = ∑ i : 𝔰.κ, ‖Φ w (y γ' i) - Φ w (y γ i)‖ ^ 2 := by simp only [h_col, map_sub]
    _ ≤ ∑ i : 𝔰.κ, 2 * (‖Φ w (y γ' i)‖ ^ 2 + ‖Φ w (y γ i)‖ ^ 2) := by
      grw [norm_sub_le, add_sq_le]
    _ < 1 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith

omit [HasPrimitiveRoot5040 E] in
/-- Let `E` contain a primitive 5040th root of unity, and let `S` have the congruence level
`M = S.M`. Let `γ` and `γ'` have the same integral matrix `Z = S.frameProducts γ` of products of the
standard frame with its image, with the leading minor `δ` of order `j`. Let both have the cell rank
`j`: the flags of the frame and of its image share vectors at all indices from `j` on, up to a
number of norm one, `δ ≠ 0`, and `S.termDisc`, formed from the last two leading minors of `Z`, is
nonzero exactly when `j = ϱ + 1`. Let the idele `d` be the number `M δ`. If the coordinates in `X₀`
of the images of the frame under `γ'` and `γ` (`framePartX₀`) are congruent modulo `d (Λ ∩ X₀)`,
with `Λ` the lattice of the class `c`, then they differ by `M η Ξ₀`, where the columns of `η` are
rational vectors of `Λ ∩ X₀` and `Ξ₀` consists of the first `ϱ` rows of `Z`. -/
lemma HasCellRank.exists_framePartX₀_sub_eq {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val =
      (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * leadingMinor (S.frameProducts γ) j) : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1),
      IsIntegral ℤ ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      (S.cW : 𝔸f E) ^ 𝔰.ϱ • (((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) ∈
        d • S.classLatticeX₀ c) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E)
        (S.classCoordX₀ c * finAdeleMatrix η *
          Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) ∧
      framePartX₀ γ' - framePartX₀ γ = (S.M : E) • (η * isotropicRows (S.frameProducts γ)) := by
  -- Let `v` be the difference and `Y` the first `j` rows of `Z` completed by rows of `1`. Then
  -- `v Y⁻¹ = M η'` with `(c_W ^ (ϱ n)) • η'` in `Λ ∩ X₀`.
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeading j (S.frameProducts γ)
  set v : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := framePartX₀ γ' - framePartX₀ γ
  have hcW_ne : (S.cW : E) ≠ 0 := Nat.cast_ne_zero.2 S.cW_pos.ne'
  have hM_ne : (S.M : E) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_two.trans_le two_le_M).ne'
  have hδ : Y.det = leadingMinor (S.frameProducts γ) j := det_paddedLeading
  have h_det : Y.det ≠ 0 := hδ.trans_ne hγ.leadingMinor_ne_zero
  rw [← hδ] at hd
  let η_int : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E :=
    (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * Y.det))⁻¹ • ((S.cW : E) ^ 𝔰.ϱ • v)) *
      (((S.cW : E) ^ (2 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ)) • Y.adjugate)
  let η' : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := ((S.cW : E) ^ (𝔰.ϱ * 𝔰.n)) • η_int
  have hη_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η_int) := by
    let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
    have : IsStarStable O := isStarStable_comap_Ô
    let cW2 : E := (S.cW : E) ^ (2 * 𝔰.ϱ)
    have hY_scale : IsIntMatrix O (cW2 • Y) := by
      intro a b
      rw [Matrix.smul_apply, smul_eq_mul]
      dsimp [Y]
      rw [paddedLeading, of_apply]
      split_ifs
      · have ha : a.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 a.isLt
        have hb : b.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 b.isLt
        have h_exp : 2 * 𝔰.ϱ = (a.val + b.val) + (2 * 𝔰.ϱ - a.val - b.val) := by omega
        rw [show cW2 * S.frameProducts γ a b =
            (S.cW : E) ^ (a.val + b.val) *
              ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * S.frameProducts γ a b) by
          simp only [cW2, ← mul_assoc, ← pow_add, ← h_exp]]
        exact algebraMap_mem_Ô.2 ((isIntegral_natCast _).pow _ |>.mul (hZ_int a b))
      · rw [mul_one]
        exact algebraMap_mem_Ô.2 ((isIntegral_natCast S.cW).pow (2 * 𝔰.ϱ))
      · simp
    have hY_adj : IsIntMatrix O ((cW2 ^ 𝔰.ϱ) • Y.adjugate) := by
      have h_adj : (cW2 • Y).adjugate = (cW2 ^ 𝔰.ϱ) • Y.adjugate := by
        simpa using Matrix.adjugate_smul cW2 Y
      rw [← h_adj]
      exact hY_scale.adjugate
    have hY_adj' : IsIntMatrix O (((S.cW : E) ^ (2 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ)) • Y.adjugate) := by
      have h_exp : 2 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ = 𝔰.ϱ + 2 * 𝔰.ϱ * 𝔰.ϱ := by
        have hn : 𝔰.n = 𝔰.ϱ + 1 := rfl
        have h_le : 𝔰.ϱ ≤ 2 * 𝔰.ϱ * 𝔰.n := by rw [hn]; nlinarith
        rw [hn]; zify [h_le]; ring
      have h_eq : ((S.cW : E) ^ (2 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ)) • Y.adjugate =
          (S.cW : E) ^ 𝔰.ϱ • ((cW2 ^ 𝔰.ϱ) • Y.adjugate) := by
        rw [smul_smul, show cW2 = (S.cW : E) ^ (2 * 𝔰.ϱ) from rfl, ← pow_mul,
          ← pow_add, h_exp]
      rw [h_eq]
      exact hY_adj.smul (algebraMap_mem_Ô.2 ((isIntegral_natCast S.cW).pow _))
    have h_congr' : ∀ i : Fin (𝔰.ϱ + 1),
        ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • v).col i ∈ d • S.classLatticeX₀ c := by
      intro i
      have h_vec : ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • v).col i =
          (S.cW : 𝔸f E) ^ 𝔰.ϱ • (((↑) : E → 𝔸f E) ∘ v.col i) := by
        ext k
        simp
      rw [h_vec]
      exact h_congr i
    have h_ne : (S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * Y.det) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hcW_ne) (mul_ne_zero hM_ne h_det)
    have h_hd : d.val = (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * Y.det) : E) : 𝔸f E) := by
      simpa [mul_assoc] using hd
    dsimp [η_int]
    rw [finAdeleMatrix_mul, ← Matrix.mul_assoc]
    exact (isIntMatrix_mul_finAdeleMatrix_inv_smul h_ne h_hd h_congr').mul hY_adj'
  have hη' : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η') := by
    rw [show η' = ((S.cW : E) ^ (𝔰.ϱ * 𝔰.n)) • η_int from rfl, finAdeleMatrix_smul,
      Matrix.mul_smul, map_pow, map_natCast]
    exact hη_int.smul (pow_mem (natCast_mem (Ô E) S.cW) _)
  have hη'_eq : η' = (S.M * Y.det)⁻¹ • v * Y.adjugate := by
    have h_exp : 3 * 𝔰.ϱ * 𝔰.n = 𝔰.ϱ + (2 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ) + 𝔰.ϱ * 𝔰.n := by
      have hn : 𝔰.n = 𝔰.ϱ + 1 := rfl
      have h_le : 𝔰.ϱ ≤ 2 * 𝔰.ϱ * 𝔰.n := by rw [hn]; nlinarith
      rw [hn]; zify [h_le]; ring
    simp only [η', η_int, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    rw [mul_inv]
    calc
      (S.cW : E) ^ (𝔰.ϱ * 𝔰.n) * ((S.cW : E) ^ (2 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ) *
          (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n))⁻¹ * (S.M * Y.det)⁻¹ * (S.cW : E) ^ 𝔰.ϱ))
        = ((S.cW : E) ^ (𝔰.ϱ + (2 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ) + 𝔰.ϱ * 𝔰.n) *
            ((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n))⁻¹) * (S.M * Y.det)⁻¹ := by
          simp only [pow_add]; ring
      _ = (S.M * Y.det)⁻¹ := by
          rw [← h_exp, mul_inv_cancel₀ (pow_ne_zero _ hcW_ne), one_mul]
  have h_inv : v * Y⁻¹ = (S.M : E) • η' := by
    simp only [hη'_eq, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv, mul_inv_cancel_left₀ hM_ne]
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix (v * Y⁻¹)) := by
    simpa [h_inv, finAdeleMatrix_smul, Matrix.mul_smul] using hη'.smul (natCast_mem (Ô E) S.M)
  have h_zero (i : 𝔰.κ) (k : Fin (𝔰.ϱ + 1)) (hk : j.val ≤ k.val ∨ k = 𝔰.top) : η' i k = 0 := by
    have h_col : (v * Y⁻¹).col k = 0 :=
      col_eq_zero_of_norm_lt_one h_int (hγ.sum_norm_sq_sub_mul_inv_lt_one hγ' hZ hk)
    rw [h_inv] at h_col
    exact (smul_eq_zero_iff_right hM_ne).1 (congrFun h_col i)
  refine ⟨η'.submatrix id Fin.castSucc, fun r i ↦ ?_, ?_⟩
  · have h_fin_sub :
        finAdeleMatrix (η'.submatrix id Fin.castSucc) =
          (S.cW : 𝔸f E) ^ (𝔰.ϱ * 𝔰.n) • (finAdeleMatrix η_int).submatrix id Fin.castSucc := by
      ext a b
      simp [η', finAdeleMatrix]
    have h_entry :
        (S.classCoordX₀ c * finAdeleMatrix (η'.submatrix id Fin.castSucc) *
            Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) r i =
          (S.classCoordX₀ c * finAdeleMatrix η_int) r i.castSucc *
            ((S.cW : 𝔸f E) ^ (𝔰.ϱ * 𝔰.n - (𝔰.ϱ - i.val)) *
              ((S.cW : 𝔸f E) * S.uFin⁻¹.val) ^ (𝔰.ϱ - i.val)) := by
      have h_rem : 𝔰.ϱ - i.val ≤ 𝔰.ϱ * 𝔰.n := by
        have : 𝔰.n = 𝔰.ϱ + 1 := rfl
        nlinarith [Nat.sub_le 𝔰.ϱ i.val]
      have h_cW_pow : (S.cW : 𝔸f E) ^ (𝔰.ϱ * 𝔰.n) * S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) =
          (S.cW : 𝔸f E) ^ (𝔰.ϱ * 𝔰.n - (𝔰.ϱ - i.val)) *
            ((S.cW : 𝔸f E) * S.uFin⁻¹.val) ^ (𝔰.ϱ - i.val) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h_rem]
      rw [h_fin_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      rw [mul_left_comm, h_cW_pow]
    rw [h_entry]
    exact mul_mem (hη_int r i.castSucc)
      (mul_mem (pow_mem (natCast_mem (Ô E) S.cW) _) (pow_mem S.uFin_dvd_cW _))
  · calc v = v * Y⁻¹ * Y := (Y.nonsing_inv_mul_cancel_right v h_det.isUnit).symm
      _ = (S.M : E) • (η'.submatrix id Fin.castSucc * isotropicRows (S.frameProducts γ)) := by
        rw [h_inv, Matrix.smul_mul, mul_paddedLeading_eq_submatrix_mul_isotropicRows h_zero]

/-- Let `γ` and `γ'` have the same matrix `Z = S.frameProducts γ` (rescaled-integral by
`c_W ^ (2 ϱ - a - b)`) and cell rank `j`, with `d = c_W ^ (3 ϱ n) * M δ`. If `(c_W ^ ϱ) •
(framePartX₀ γ' - framePartX₀ γ)` is congruent to zero modulo `d (Λ ∩ X₀)`, then
`framePartX₀ (u γ') = framePartX₀ γ` for some `u ∈ S.classUnipotent₀ c`. -/
lemma HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val =
      (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * leadingMinor (S.frameProducts γ) j) : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1),
      IsIntegral ℤ ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      (S.cW : 𝔸f E) ^ 𝔰.ϱ • (((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) ∈
        d • S.classLatticeX₀ c) :
    ∃ u ∈ S.classUnipotent₀ c, framePartX₀ (u * γ') = framePartX₀ γ := by
  obtain ⟨η, hη, h_diff⟩ : ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E)
          (S.classCoordX₀ c * finAdeleMatrix η *
            Matrix.diagonal fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) ∧
        framePartX₀ γ' - framePartX₀ γ = (S.M : E) • (η * isotropicRows (S.frameProducts γ)) :=
    hγ.exists_framePartX₀_sub_eq hγ' hZ hd hZ_int h_congr
  obtain ⟨u, hu, h_moved⟩ : ∃ u ∈ S.classUnipotent₀ c, ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ)) :=
    exists_framePartX₀_mul_eq_sub_smul c hη
  exact ⟨u, hu, by rw [h_moved, hZ, ← h_diff, _root_.sub_sub_cancel]⟩

/-! ## The moduli of the second and the third round -/

variable [S.IsAdmissible]

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- An element of `E` whose squared absolute value is at most `b ^ e` at every infinite place has
generalised index at most `b ^ (e f)`, where `b = S.b` and `f` is the number of infinite places. -/
lemma genIndex_algebraMap_le_pow_of_norm_sq_le {x : E} {e : ℕ}
    (h_place : ∀ v : InfinitePlace E, ‖Φ v x‖ ^ 2 ≤ S.b ^ e) :
    genIndex (x : 𝔸f E) ≤ S.b ^ (e * numInfPlaces E) := by
  grw [genIndex_algebraMap, abs_norm_eq_prod_norm_sq, pow_mul, h_place]
  simp

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
private lemma genIndex_le_of_norm_le_frame_bound {x : E}
    (h : ∀ v : InfinitePlace E, ‖Φ v x‖ ≤ S.M * S.b ^ (280 * 𝔰.n ^ 2)) :
    genIndex (x : 𝔸f E) ≤ S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by
  refine genIndex_algebraMap_le_pow_of_norm_sq_le fun v ↦ ?_
  have hb : 0 < S.b := b_pos
  calc ‖Φ v x‖ ^ 2 ≤ (S.b ^ 23 * S.b ^ (280 * 𝔰.n ^ 2)) ^ 2 := by grw [h, M_le_b_pow]
    _ ≤ S.b ^ (2 * 𝔰.n ^ 3) := by
      rw [← pow_add, ← pow_mul]
      refine pow_le_pow_right₀ S.one_le_b ?_
      have hn : 10 ^ 5 ≤ 𝔰.n := Nat.le_trans S.ten_pow_five_le_varrho (Nat.le_succ _)
      have h_cube : 300 * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := calc
        300 * 𝔰.n ^ 2 ≤ 𝔰.n * 𝔰.n ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = 𝔰.n ^ 3 := by ring
      have hn2 : 23 ≤ 20 * 𝔰.n ^ 2 := calc
        23 ≤ 𝔰.n := by omega
        _ ≤ 𝔰.n * 𝔰.n := Nat.le_mul_self _
        _ = 𝔰.n ^ 2 := (sq _).symm
        _ ≤ 20 * 𝔰.n ^ 2 := by omega
      omega

omit [HasPrimitiveRoot5040 E] in
/-- For a near term `γ`, the generalised index of `c_W ^ (3 ϱ n) M δ` is at most `b ^ (2 n³ f)`. -/
lemma IsNear.genIndex_M_mul_leadingMinor_le {γ : S.G E} (j : Fin (𝔰.ϱ + 2)) (h_near : S.IsNear γ) :
    genIndex (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * leadingMinor (S.frameProducts γ) j) : E) :
        𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by
  refine genIndex_le_of_norm_le_frame_bound fun v ↦ ?_
  have hb : 1 ≤ S.b ^ (270 * 𝔰.n ^ 2) := one_le_pow₀ S.one_le_b
  have h_minor : ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ≤ S.b ^ (135 * 𝔰.n ^ 2) := by
    have h_one_cW : 1 ≤ (S.cW : ℝ) ^ (2 * ∑ a ∈ Finset.range j.val, (𝔰.ϱ - a)) :=
      one_le_pow₀ (Nat.one_le_cast.2 S.cW_pos)
    have h_sq : ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2 ≤ (S.b ^ (135 * 𝔰.n ^ 2)) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _)
        (le_mul_of_one_le_left (norm_nonneg _) h_one_cW) 2).trans
        ((h_near.cW_pow_mul_norm_map_leadingMinor_sq_le j v).trans
          (le_of_eq (by rw [← pow_mul]; ring_nf)))
    exact le_of_sq_le_sq h_sq (pow_nonneg (zero_le_one.trans S.one_le_b) _)
  have hcW : (S.cW : ℝ) ^ (3 * 𝔰.ϱ * 𝔰.n) ≤ S.b ^ (3 * 𝔰.n ^ 2) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) S.cW_le_b _).trans
      (pow_le_pow_right₀ S.one_le_b (by nlinarith [Nat.le_succ 𝔰.ϱ]))
  simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
  calc (S.cW : ℝ) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * ‖Φ v (leadingMinor (S.frameProducts γ) j)‖)
      ≤ S.b ^ (3 * 𝔰.n ^ 2) * (S.M * S.b ^ (135 * 𝔰.n ^ 2)) :=
        mul_le_mul hcW (mul_le_mul_of_nonneg_left h_minor (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
          (pow_nonneg (zero_le_one.trans S.one_le_b) _)
    _ = S.M * S.b ^ (138 * 𝔰.n ^ 2) := by rw [mul_left_comm, ← pow_add]; ring
    _ ≤ S.M * S.b ^ (280 * 𝔰.n ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ S.one_le_b (by norm_num)) (Nat.cast_nonneg _)

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- If `c_W ^ (2 ϱ - a - b) * Z a b` is integral for all entries `a, b`, then
`c_W ^ (5 ϱ n) * frameModulus j Z` is integral in `Ô E`. -/
lemma frameModulus_mem_integralAdeles_of_isIntegral {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * Z a b)) :
    (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z : E) : 𝔸f E) ∈ Ô E := by
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have : IsStarStable O := isStarStable_comap_Ô
  let cW2 : E := (S.cW : E) ^ (2 * 𝔰.ϱ)
  have hY_scale : IsIntMatrix O (cW2 • paddedLeading j Z) := by
    intro a b
    rw [Matrix.smul_apply, smul_eq_mul, paddedLeading, of_apply]
    split_ifs
    · have ha : a.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 a.isLt
      have hb : b.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 b.isLt
      have h_exp : 2 * 𝔰.ϱ = (a.val + b.val) + (2 * 𝔰.ϱ - a.val - b.val) := by omega
      rw [show cW2 * Z a b =
          (S.cW : E) ^ (a.val + b.val) * ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * Z a b) by
        simp only [cW2, ← mul_assoc, ← pow_add, ← h_exp]]
      exact algebraMap_mem_Ô.2 ((isIntegral_natCast _).pow _ |>.mul (hZ a b))
    · rw [mul_one]
      exact algebraMap_mem_Ô.2 ((isIntegral_natCast S.cW).pow (2 * 𝔰.ϱ))
    · simp
  have h_det :
      (S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z =
        (S.cW : E) ^ (𝔰.ϱ * 𝔰.n) *
          ((S.M : E) * ((cW2 • paddedLeading j Z) * (cW2 • paddedLeading j Z)ᴴ).det) := by
    have h_mul :
        cW2 ^ 𝔰.n * (cW2 ^ 𝔰.n * (S.cW : E) ^ (𝔰.ϱ * 𝔰.n)) = (S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) := by
      simp only [cW2, ← pow_mul, ← pow_add]
      congr 1
      have : 𝔰.n = 𝔰.ϱ + 1 := rfl
      ring
    calc
      (S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z
        = (cW2 ^ 𝔰.n * (cW2 ^ 𝔰.n * (S.cW : E) ^ (𝔰.ϱ * 𝔰.n))) *
            ((S.M : E) * (paddedLeading j Z * (paddedLeading j Z)ᴴ).det) := by
          rw [h_mul, frameModulus, nsmul_eq_mul]
      _ = (S.cW : E) ^ (𝔰.ϱ * 𝔰.n) *
            ((S.M : E) * ((cW2 • paddedLeading j Z) * (cW2 • paddedLeading j Z)ᴴ).det) := by
          simp only [Matrix.conjTranspose_smul, show star cW2 = cW2 by simp [cW2],
            Matrix.smul_mul, Matrix.mul_smul, Matrix.det_smul, Fintype.card_fin]
          ring
  change algebraMap E (𝔸f E) ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z) ∈ Ô E
  rw [h_det, map_mul]
  refine mul_mem (Subring.mem_comap.1 (Subring.pow_mem _ (natCast_mem O S.cW) _)) ?_
  rw [map_mul, map_natCast]
  exact mul_mem (natCast_mem (Ô E) S.M)
    (Subring.mem_comap.1 (hY_scale.mul hY_scale.conjTranspose).det_mem)

omit [HasPrimitiveRoot5040 E] in
/-- For a near term `γ`, the generalised index of `c_W ^ (5 ϱ n) * S.frameModulus j (S.frameProducts γ)`
is at most `b ^ (2 n³ f)`. -/
lemma IsNear.genIndex_frameModulus_le {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h_near : S.IsNear γ) :
    genIndex (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j (S.frameProducts γ) : E) : 𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by
  refine genIndex_le_of_norm_le_frame_bound fun v ↦ ?_
  have h_one_cW : 1 ≤ (S.cW : ℝ) ^ (2 * ∑ a ∈ Finset.range j.val, (𝔰.ϱ - a)) :=
    one_le_pow₀ (Nat.one_le_cast.2 S.cW_pos)
  have h_minor_sq : ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg _) h_one_cW) 2).trans
      (h_near.cW_pow_mul_norm_map_leadingMinor_sq_le j v)
  have hcW : (S.cW : ℝ) ^ (5 * 𝔰.ϱ * 𝔰.n) ≤ S.b ^ (5 * 𝔰.n ^ 2) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) S.cW_le_b _).trans
      (pow_le_pow_right₀ S.one_le_b (by nlinarith [Nat.le_succ 𝔰.ϱ]))
  have h_mod : ‖Φ v (S.frameModulus j (S.frameProducts γ))‖ ≤ S.M * S.b ^ (270 * 𝔰.n ^ 2) := by
    simpa [frameModulus, sq, mul_assoc] using
      mul_le_mul_of_nonneg_left h_minor_sq (Nat.cast_nonneg S.M)
  simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
  calc (S.cW : ℝ) ^ (5 * 𝔰.ϱ * 𝔰.n) * ‖Φ v (S.frameModulus j (S.frameProducts γ))‖
      ≤ S.b ^ (5 * 𝔰.n ^ 2) * (S.M * S.b ^ (270 * 𝔰.n ^ 2)) :=
        mul_le_mul hcW h_mod (norm_nonneg _) (pow_nonneg (zero_le_one.trans S.one_le_b) _)
    _ = S.M * S.b ^ (275 * 𝔰.n ^ 2) := by rw [mul_left_comm, ← pow_add]; ring
    _ ≤ S.M * S.b ^ (280 * 𝔰.n ^ 2) := by
        gcongr
        · exact S.one_le_b
        · norm_num

end New.Tower.Filling
