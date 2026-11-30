module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Submodule.Zeta
import TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
public import Lib.SiegelWeil.Mass
public import New.Spanning.RemainingTerms.SiegelLemma
import Lib.Adelic.Adeles.LocalFactors
import Lib.Adelic.Unitary.CongruenceLevels
import Lib.General.NumberTheory.LatticeCovolumes

/-!
# Discriminants of lattices and sums over sublattices

Thin wrappers over `TauCeti.LinearAlgebra.Submodule.Zeta`,
`TauCeti.NumberTheory.NumberField.Global.Adeles.Lattice`,
`TauCeti.NumberTheory.NumberField.CMField.AdelicLattice`, and
`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal`, together with the saturated
sublattice bridge to `New.Spanning.RemainingTerms.SiegelLemma`.
-/

public section

noncomputable section

namespace New.Tower.Filling
open New.Filling

open NumberField Matrix Module ENNReal
open scoped NumberField.AdeleRing

section Columns

variable {A l m n : Type} [CommRing A] {R : Subring A} [Fintype m] [Fintype n]

/-- The lattice of the columns of `B * C` is the image under `B` of that of the columns of `C`. -/
lemma colLattice_mul (B : Matrix l m A) (C : Matrix m n A) :
    colLattice R (B * C) = (colLattice R C).map (B.mulVecLin.restrictScalars R) := by
  rw [colLattice, colLattice, ← Submodule.map_comp, mulVecLin_mul, LinearMap.restrictScalars_comp]

/-- If `U` has entries in `R`, then the lattice of the columns of `B * U` lies in that of the
columns of `B`. -/
lemma colLattice_mul_le (B : Matrix l m A) {U : Matrix m n A} (hU : IsIntMatrix R U) :
    colLattice R (B * U) ≤ colLattice R B := by
  rw [colLattice_mul]
  exact Submodule.map_mono (colLattice_le fun j i ↦ hU i j)

end Columns

section TauCetiBridge

private lemma hasLeftInv_iff_linearIndependent_col {E κ : Type} [Field E] [Fintype κ] {r : ℕ}
    {x : Matrix κ (Fin r) E} : HasLeftInv x ↔ LinearIndependent E x.col := by
  refine ⟨fun hx ↦ ?_, Matrix.exists_mul_eq_one_of_linearIndependent_col⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmul : x *ᵥ g = 0 := by
    ext i
    simpa [Finset.sum_apply, mulVec, dotProduct, mul_comm] using congrFun hg i
  exact congrFun (hx.injective_mulVec (hmul.trans x.mulVec_zero.symm))

variable {E : Type} [Field E] [NumberField E]

private def integralAdelesEquiv :
    Ô E ≃+* IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def toTC {ι : Type*} (L : Submodule (Ô E) (ι → 𝔸f E)) :
    Submodule (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E) (ι → 𝔸ᶠ[E]) where
  carrier := L
  add_mem' := L.add_mem
  zero_mem' := L.zero_mem
  smul_mem' c _ hx := L.smul_mem ⟨c.1, c.2⟩ hx

private lemma toTC_injective {ι : Type*} : Function.Injective (toTC (E := E) (ι := ι)) :=
  fun _ _ h ↦ SetLike.ext fun x ↦ SetLike.ext_iff.1 h x

private lemma toTC_colLattice {ι : Type*} {s : ℕ} (B : Matrix ι (Fin s) (𝔸f E)) :
    toTC (colLattice (Ô E) B) =
      Submodule.span (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E) (Set.range B.col) := by
  ext v
  change v ∈ colLattice (Ô E) B ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨fun j ↦ ⟨w j, hw j⟩, funext fun i ↦ ?_⟩
    simp [Finset.sum_apply, mulVec, dotProduct, mul_comm, Subalgebra.smul_def]
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ (c j : 𝔸f E), fun j ↦ (c j).2, funext fun i ↦ ?_⟩
    simp [Finset.sum_apply, mulVec, dotProduct, mul_comm, Subalgebra.smul_def]

private lemma star_eq_finiteAdeleConj [IsCMField E] (a : 𝔸f E) :
    star a = NumberField.IsCMField.finiteAdeleConj E a := by
  rw [NumberField.IsCMField.finiteAdeleConj_def]
  exact denseRange_algebraMap_finAdele.eq
    (fun x ↦ by
      rw [star_algebraMap_finAdele, TauCeti.GlobalNumberFields.finiteAdeleEquiv_algebraMap]
      rfl)
    continuous_star (TauCeti.GlobalNumberFields.continuous_finiteAdeleEquiv E E _) a

private lemma genIndex_eq_tauCeti_of_mem {g : IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E}
    (hg : IsUnit (g : 𝔸f E)) :
    genIndex (g : 𝔸f E) = (NumberField.FiniteAdeleRing.genIndex E g : ℝ) := by
  rw [genIndex_eq_card isOpen_Ô isCompact_Ô g.2 hg,
    NumberField.FiniteAdeleRing.genIndex_eq_cardQuot hg, Rat.cast_natCast, Submodule.cardQuot_apply]
  have hI : Ideal.span {g} =
      Ideal.map (integralAdelesEquiv (E := E)) (Ideal.span {(⟨g.1, g.2⟩ : Ô E)}) := by
    simp [Ideal.map_span, integralAdelesEquiv]
  exact congrArg Nat.cast (Nat.card_congr (Ideal.quotientEquiv _ _ integralAdelesEquiv hI).toEquiv)

private lemma genIndex_eq_tauCeti (a : 𝔸f E) :
    genIndex a = (NumberField.FiniteAdeleRing.genIndex E a : ℝ) := by
  by_cases ha : IsUnit a
  · obtain ⟨N, hN, hNa⟩ := exists_forall_mul_mem_Ô (fun _ : Unit ↦ a)
    have hN_mem : (N : 𝔸f E) ∈ IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E :=
      natCast_mem _ N
    have hN_unit : IsUnit (N : 𝔸f E) := isUnit_natCast_finAdele hN
    have h1 : genIndex (N : 𝔸f E) = (NumberField.FiniteAdeleRing.genIndex E (N : 𝔸f E) : ℝ) :=
      genIndex_eq_tauCeti_of_mem (g := ⟨(N : 𝔸f E), hN_mem⟩) hN_unit
    have h2 : genIndex ((N : 𝔸f E) * a) =
        (NumberField.FiniteAdeleRing.genIndex E ((N : 𝔸f E) * a) : ℝ) :=
      genIndex_eq_tauCeti_of_mem (g := ⟨(N : 𝔸f E) * a, hNa ()⟩) (hN_unit.mul ha)
    simp only [map_mul, Rat.cast_mul, ← h1] at h2
    exact mul_left_cancel₀ (genIndex_pos hN_unit.unit).ne' h2
  · rw [MulChar.map_nonunit _ ha, NumberField.FiniteAdeleRing.genIndex_of_not_isUnit ha,
      Rat.cast_zero]

private lemma gramDet_eq_det_gram [IsCMField E] {κ : Type} [Fintype κ] {r : ℕ}
    (B : Matrix κ (Fin r) (𝔸f E)) :
    NumberField.IsCMField.gramDet B = (Bᴴ * B).det := by
  rw [NumberField.IsCMField.gramDet_def]
  congr 2
  ext i j
  simp [conjTranspose_apply, star_eq_finiteAdeleConj]

end TauCetiBridge

variable {E κ P : Type} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] [Fintype κ]
  [Fintype P] {r : ℕ}

/-- Let `𝔸f E` be the finite adeles of the number field `E` and `Ô E` the integral ones. An
`Ô E`-submodule `L` of `(𝔸f E) ^ κ` is a lattice of rank `r` if it is spanned over `Ô E` by the
columns of `x a`, where the `r` columns of `x` are independent vectors in `E ^ κ` and `a` is an
invertible `r × r` matrix over `𝔸f E`. -/
@[expose] def IsLatticeOfRank (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : Prop :=
  ∃ (x : Matrix κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
    HasLeftInv x ∧ colLattice (Ô E) (finAdeleMatrix x * a.val) = L

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
private lemma isLatticeOfRank_iff_tauCeti {L : Submodule (Ô E) (κ → 𝔸f E)} :
    IsLatticeOfRank r L ↔ NumberField.FiniteAdeleRing.IsLatticeOfRank r (toTC L) := by
  rw [IsLatticeOfRank, NumberField.FiniteAdeleRing.isLatticeOfRank_iff]
  refine exists_congr fun x ↦ exists_congr fun a ↦ and_congr hasLeftInv_iff_linearIndependent_col ?_
  rw [← toTC_injective.eq_iff, toTC_colLattice]

/-- The discriminant of a lattice `L` of rank `r`: the square root of `genIndex (det (Bᴴ * B))` for
some chosen basis `B = x a`. The value is `0` if `L` is not a lattice of rank `r`. -/
def discriminant (r : ℕ) (L : Submodule (Ô E) (κ → 𝔸f E)) : ℝ :=
  NumberField.IsCMField.latticeDiscriminant r (toTC L)

omit [HasPrimitiveRoot5040 E] in
/-- Let `x` be a matrix over `E` with a left inverse, `a` an invertible matrix over `𝔸f E`, and
`B = finAdeleMatrix x * a`. The discriminant of `colLattice (Ô E) B` is `√(genIndex (Bᴴ * B).det)`. -/
lemma discriminant_colLattice {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) (a : GL (Fin r) (𝔸f E)) :
    discriminant r (colLattice (Ô E) (finAdeleMatrix x * a.val)) =
      √(genIndex ((finAdeleMatrix x * a.val)ᴴ * (finAdeleMatrix x * a.val)).det) := by
  rw [discriminant, toTC_colLattice]
  change NumberField.IsCMField.latticeDiscriminant r
      (Submodule.span _ (Set.range (x.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin r) (Fin r) 𝔸ᶠ[E])).col)) = _
  rw [NumberField.IsCMField.latticeDiscriminant_span_col (hasLeftInv_iff_linearIndependent_col.1 hx) a,
    genIndex_eq_tauCeti, gramDet_eq_det_gram]

omit [HasPrimitiveRoot5040 E] in
/-- If the columns of `x` are independent over `E` (`x` has a left inverse), then their Gram
determinant `det (xᴴ * x)` for the standard hermitian form is not zero. -/
lemma det_gram_ne_zero {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) : (xᴴ * x).det ≠ 0 := by
  have h := NumberField.IsCMField.det_transpose_map_complexConj_mul_ne_zero
    (hasLeftInv_iff_linearIndependent_col.1 hx)
  convert h using 2
  ext i j
  rfl

omit [HasPrimitiveRoot5040 E] in
/-- The discriminant of a lattice of rank `r` is positive. -/
lemma IsLatticeOfRank.discriminant_pos {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) : 0 < discriminant r L := by
  rw [discriminant]
  exact (isLatticeOfRank_iff_tauCeti.1 hL).latticeDiscriminant_pos

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- If an `Ô E`-submodule `M` of `intVectors (Ô E) n` has finite index, then it is the `Ô E`-span
of the columns of a matrix invertible over `𝔸f E`. -/
lemma exists_colLattice_eq_of_submoduleIndex_ne_zero {n : Type} [Fintype n] [DecidableEq n]
    {M : Submodule (Ô E) (n → 𝔸f E)} (h_le : M ≤ intVectors (Ô E) n)
    (h_index : submoduleIndex M (intVectors (Ô E) n) ≠ 0) :
    ∃ A : GL n (𝔸f E), colLattice (Ô E) A.val = M := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let B : Matrix n (Fin (Fintype.card n)) (𝔸f E) := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have hB_span : colLattice (Ô E) B = intVectors (Ô E) n := by
    ext v
    refine ⟨fun hv i ↦ ?_, fun hv ↦ ⟨fun j ↦ v (e.symm j), fun j ↦ hv _, funext fun i ↦ ?_⟩⟩
    · rcases hv with ⟨w, hw, rfl⟩
      simpa [B, mulVec, dotProduct] using hw (e i)
    · simp [B, mulVec, dotProduct]
  have h_le' : toTC M ≤ Submodule.span (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E)
      (Set.range B.col) := by
    rw [← toTC_colLattice, hB_span]
    exact h_le
  have h_idx' : (toTC M).toAddSubgroup.relIndex
      (Submodule.span (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E)
        (Set.range B.col)).toAddSubgroup ≠ 0 := by
    rw [← toTC_colLattice, hB_span]
    exact h_index
  obtain ⟨A₀, hA₀_unit, hA₀_span, -⟩ :=
    NumberField.FiniteAdeleRing.exists_span_col_mul_eq h_le' h_idx'
  let A_mat : Matrix n n (𝔸f E) := (B * A₀).submatrix id e
  have hA_det : A_mat.det = A₀.det := by
    have hBA : (B * A₀).submatrix e.symm id = A₀ := by
      refine Matrix.ext fun i j ↦ ?_
      simp [B, Matrix.mul_apply]
    have hsub : A_mat = A₀.submatrix e e := by
      refine Matrix.ext fun i j ↦ ?_
      have h := congrFun (congrFun hBA (e i)) (e j)
      simpa only [A_mat, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq] using h
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have hA_unit : IsUnit A_mat := (Matrix.isUnit_iff_isUnit_det A_mat).2 (hA_det ▸ hA₀_unit)
  refine ⟨hA_unit.unit, ?_⟩
  apply toTC_injective
  have h_col_eq : toTC (colLattice (Ô E) A_mat) = toTC (colLattice (Ô E) (B * A₀)) := by
    ext v
    change v ∈ colLattice (Ô E) A_mat ↔ v ∈ colLattice (Ô E) (B * A₀)
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun j ↦ w (e.symm j), fun j ↦ hw _, funext fun i ↦ ?_⟩
      change ((B * A₀) *ᵥ fun j ↦ w (e.symm j)) i = (A_mat *ᵥ w) i
      simp only [mulVec, dotProduct, A_mat, Matrix.submatrix_apply, id_eq]
      exact (e.sum_comp fun j ↦ (B * A₀) i j * w (e.symm j)).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by rw [Equiv.symm_apply_apply])
    · rintro ⟨w, hw, rfl⟩
      refine ⟨fun j ↦ w (e j), fun j ↦ hw _, funext fun i ↦ ?_⟩
      change (A_mat *ᵥ fun j ↦ w (e j)) i = ((B * A₀) *ᵥ w) i
      simp only [mulVec, dotProduct, A_mat, Matrix.submatrix_apply, id_eq]
      exact e.sum_comp fun j ↦ (B * A₀) i j * w j
  rw [IsUnit.unit_spec, h_col_eq, toTC_colLattice]
  exact hA₀_span

/-- For an adelic matrix `B` and an invertible adelic matrix `A`, passing from `B` to `B * A`
multiplies the square root of `genIndex` of the Gram determinant by `genIndex (det A)`. -/
private lemma sqrt_genIndex_det_gram_mul (B : Matrix κ (Fin r) (𝔸f E)) (A : GL (Fin r) (𝔸f E)) :
    √(genIndex ((B * A.val)ᴴ * (B * A.val)).det) =
      √(genIndex (Bᴴ * B).det) * genIndex A.val.det := by
  have h_gram : (B * A.val)ᴴ * (B * A.val) = A.valᴴ * (Bᴴ * B) * A.val := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h_gram, genIndex_det_conj, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq]
  exact (genIndex_pos A.det).le

omit [HasPrimitiveRoot5040 E] in
/-- An `Ô E`-submodule `M` of finite index in a lattice `L` of rank `r` is a lattice of the same
rank, and its discriminant is the discriminant of `L` times `submoduleIndex M L`. -/
lemma IsLatticeOfRank.of_le_and_discriminant_eq_mul_index {L M : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (h_le : M ≤ L) (h_index : submoduleIndex M L ≠ 0) :
    IsLatticeOfRank r M ∧ discriminant r M = discriminant r L * submoduleIndex M L := by
  rw [discriminant, discriminant]
  exact ⟨isLatticeOfRank_iff_tauCeti.2 ((isLatticeOfRank_iff_tauCeti.1 hL).of_le h_le h_index),
    (isLatticeOfRank_iff_tauCeti.1 hL).latticeDiscriminant_eq_mul_relIndex h_le h_index⟩

omit [IsCMField E] [HasPrimitiveRoot5040 E] in
/-- The `Ô`-span `colLattice` of the columns of `B` lies in `preimageLattice (Ô E) H` if and only
if `H * B` has all entries in `Ô`. -/
lemma colLattice_le_preimageLattice_iff {σ τ : Type} [Fintype τ] {H : Matrix σ κ (𝔸f E)}
    {B : Matrix κ τ (𝔸f E)} :
    colLattice (Ô E) B ≤ preimageLattice (Ô E) H ↔ IsIntMatrix (Ô E) (H * B) := by
  classical
  exact ⟨fun h_le i j ↦ h_le (col_mem_colLattice j) i,
    fun h_int ↦ colLattice_le fun j i ↦ h_int i j⟩

variable [DecidableEq κ]

omit [IsCMField E] [HasPrimitiveRoot5040 E] [DecidableEq κ] in
private lemma map_colLattice_finAdeleMatrix_mul (η : Matrix κ κ E) (x : Matrix κ (Fin r) E)
    (a : Matrix (Fin r) (Fin r) (𝔸f E)) :
    (colLattice (Ô E) (finAdeleMatrix x * a)).map
        ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E)) =
      colLattice (Ô E) (finAdeleMatrix (η * x) * a) := by
  have h_map : finAdeleMatrix (η * x) = finAdeleMatrix η * finAdeleMatrix x := Matrix.map_mul
  rw [h_map, Matrix.mul_assoc, colLattice_mul (finAdeleMatrix η)]

omit [HasPrimitiveRoot5040 E] in
/-- An isometry `η` of the standard hermitian form over `E` (`ηᴴ * η = 1`) maps a lattice of rank
`r` to a lattice of rank `r` with the same discriminant. -/
lemma IsLatticeOfRank.map_of_unitary {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) {η : Matrix κ κ E} (hη : ηᴴ * η = 1) :
    IsLatticeOfRank r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) ∧
    discriminant r (L.map ((finAdeleMatrix η).mulVecLin.restrictScalars (Ô E))) =
      discriminant r L := by
  obtain ⟨x, a, ⟨xInv, hxInv⟩, rfl⟩ := hL
  have h_inv : xInv * ηᴴ * (η * x) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ηᴴ, hη, Matrix.one_mul, hxInv]
  have hη_adelic : (finAdeleMatrix η)ᴴ * finAdeleMatrix η = 1 := by
    simp [← finAdeleMatrix_conjTranspose, ← Matrix.map_mul, hη]
  have h_gram : (finAdeleMatrix (η * x) * a.val)ᴴ * (finAdeleMatrix (η * x) * a.val) =
      (finAdeleMatrix x * a.val)ᴴ * (finAdeleMatrix x * a.val) := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc (finAdeleMatrix η)ᴴ, hη_adelic]
  refine ⟨⟨η * x, a, ⟨xInv * ηᴴ, h_inv⟩, (map_colLattice_finAdeleMatrix_mul η x a.val).symm⟩, ?_⟩
  rw [map_colLattice_finAdeleMatrix_mul, discriminant_colLattice ⟨xInv * ηᴴ, h_inv⟩,
    discriminant_colLattice ⟨xInv, hxInv⟩, h_gram]

section Saturated

variable {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)}

/-- The saturated lattice of a subspace `V` of `E ^ κ` for a matrix `H` with left inverse `H'`. -/
@[expose] def saturatedLattice (u : H' * H = 1) (V : Submodule E (κ → E)) :
    Submodule (Ô E) (κ → 𝔸f E) :=
  colLattice (Ô E) (sublatticeBasis u V).val

/-- The matrix `H`, which has the left inverse `H'`, maps the saturated lattice of `V` to integral
vectors. -/
lemma saturatedLattice_le (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    saturatedLattice h_left_inv V ≤ preimageLattice (Ô E) H :=
  colLattice_le_preimageLattice_iff.2 (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv V).left

/-- The saturated lattice of `V` is a lattice whose rank is the dimension of `V`. -/
lemma isLatticeOfRank_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    IsLatticeOfRank (finrank E V) (saturatedLattice h_left_inv V) := by
  obtain ⟨y, a, hy_inv, -, h_basis⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul h_left_inv V
  exact ⟨y, a, hy_inv, by rw [saturatedLattice, h_basis]⟩

/-- The discriminant of the saturated lattice of `V` is `sublatticeDiscriminant h_left_inv V`. -/
lemma discriminant_saturatedLattice (h_left_inv : H' * H = 1) (V : Submodule E (κ → E)) :
    discriminant (finrank E V) (saturatedLattice h_left_inv V) =
      sublatticeDiscriminant h_left_inv V := by
  obtain ⟨y, a, hy_inv, -, h_basis⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul h_left_inv V
  rw [saturatedLattice, sublatticeDiscriminant, h_basis, discriminant_colLattice hy_inv]

/-- If `H * m` integral implies `mᴴ * m` integral, then `1 ≤ sublatticeDiscriminant h_left_inv V`. -/
lemma one_le_sublatticeDiscriminant (h_left_inv : H' * H = 1) (V : Submodule E (κ → E))
    (h_int : ∀ m : Matrix κ (Fin (finrank E V)) (𝔸f E),
      IsIntMatrix (Ô E) (H * m) → IsIntMatrix (Ô E) (mᴴ * m)) :
    1 ≤ sublatticeDiscriminant h_left_inv V := by
  have h_pos : 0 < sublatticeDiscriminant h_left_inv V := by
    simpa [discriminant_saturatedLattice] using
      (isLatticeOfRank_saturatedLattice h_left_inv V).discriminant_pos
  set m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_left_inv V).val with hm
  rw [sublatticeDiscriminant, ← hm] at h_pos ⊢
  have h_unit : IsUnit (mᴴ * m).det := genIndex.apply_ne_zero_iff.1 (Real.sqrt_pos.1 h_pos).ne'
  have h_gram_int : IsIntMatrix (Ô E) (mᴴ * m) :=
    h_int m (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv V).left
  exact Real.one_le_sqrt.2 (one_le_genIndex h_gram_int.det_mem h_unit)

/-- Every lattice `L` of rank `r` mapped by `H` into integral vectors has basis `S * A` with `S`
the saturated basis of a subspace `W` of dimension `r` and `A` integral and invertible over `𝔸f E`. -/
lemma IsLatticeOfRank.exists_eq_colLattice_sublatticeBasis_mul {L : Submodule (Ô E) (κ → 𝔸f E)}
    {H' : Matrix κ P (𝔸f E)} {H : Matrix P κ (𝔸f E)} (h_left_inv : H' * H = 1)
    (hL : IsLatticeOfRank r L) (h_le : L ≤ preimageLattice (Ô E) H) :
    ∃ (W : Submodule E (κ → E)) (A : GL (Fin (finrank E W)) (𝔸f E)),
      finrank E W = r ∧
      IsIntMatrix (Ô E) A.val ∧
      colLattice (Ô E) ((sublatticeBasis h_left_inv W).val * A.val) = L ∧
      discriminant r L = sublatticeDiscriminant h_left_inv W * genIndex A.val.det := by
  classical
  obtain ⟨x, a, hx, rfl⟩ := hL
  obtain ⟨W, hW⟩ : ∃ W : Submodule E (κ → E), colSpan x = W := ⟨colSpan x, rfl⟩
  obtain rfl : finrank E W = r := by
    rw [← hW, LinearMap.finrank_range_of_inj hx.injective_mulVec, Module.finrank_fin_fun]
  obtain ⟨y, b, -, hy_span, h_basis⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul h_left_inv W
  set S : Matrix κ (Fin (finrank E W)) (𝔸f E) := (sublatticeBasis h_left_inv W).val with hS
  obtain ⟨T, hT : y * T = x⟩ := exists_mul_eq_of_range_le fun i ↦
    hy_span.ge (hW.le ⟨Pi.single i 1, x.mulVec_single_one i⟩)
  let ⟨xInv, hxInv⟩ := hx
  have hT_unit : IsUnit T := .of_mul_eq_one_right (xInv * y) (by rw [Matrix.mul_assoc, hT, hxInv])
  let A : GL (Fin (finrank E W)) (𝔸f E) :=
    b⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) hT_unit.unit * a
  have hA : S * A.val = finAdeleMatrix x * a.val := by simp [h_basis, ← hT, A, Matrix.mul_assoc]
  have hA_int : IsIntMatrix (Ô E) A.val := by
    obtain ⟨p, hp_int, hp : p * (H * S) = 1⟩ :=
      (isPrimitiveMatrix_mul_sublatticeBasis h_left_inv W).right
    have h_int : IsIntMatrix (Ô E) (p * (H * (finAdeleMatrix x * a.val))) :=
      hp_int.mul (colLattice_le_preimageLattice_iff.1 h_le)
    rwa [← hA, ← Matrix.mul_assoc H, ← Matrix.mul_assoc p, hp, Matrix.one_mul] at h_int
  refine ⟨W, A, rfl, hA_int, by rw [← hS, hA], ?_⟩
  rw [discriminant_colLattice hx, ← hA, sqrt_genIndex_det_gram_mul, sublatticeDiscriminant, ← hS]

end Saturated

omit [IsCMField E] [HasPrimitiveRoot5040 E] [DecidableEq κ] in
/-- For a lattice `L` of rank `r`, the sum of `[L : M] ^ (-(r + μ))` over the sublattices `M` of
finite index is at most `idealZeta (Ô E) μ ^ r`. -/
theorem IsLatticeOfRank.tsum_submoduleIndex_inv_pow_le {L : Submodule (Ô E) (κ → 𝔸f E)}
    (hL : IsLatticeOfRank r L) (μ : ℕ) :
    ∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ L ∧ submoduleIndex M L ≠ 0},
      (submoduleIndex M.val L : ℝ≥0∞)⁻¹ ^ (r + μ) ≤ idealZeta (Ô E) μ ^ r := by
  let Ô' := IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E
  have h_tc := (isLatticeOfRank_iff_tauCeti.1 hL).submoduleZeta_le μ
  have hq_comap (M : Submodule (Ô E) (κ → 𝔸f E)) :
      ((toTC M).comap (toTC L).subtype).cardQuot = submoduleIndex M L := by
    change (M.toAddSubgroup.comap L.toAddSubgroup.subtype).index =
      M.toAddSubgroup.relIndex L.toAddSubgroup
    rw [AddSubgroup.index_comap, AddSubgroup.range_subtype]
  have h_lhs :
      (∑' M : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ L ∧ submoduleIndex M L ≠ 0},
        (submoduleIndex M.val L : ℝ≥0∞)⁻¹ ^ (r + μ)) =
      Module.submoduleZeta Ô' (toTC L) (r + μ) := by
    rw [Module.submoduleZeta_def]
    let e : {M : Submodule (Ô E) (κ → 𝔸f E) // M ≤ L ∧ submoduleIndex M L ≠ 0} ≃
        {M : Submodule Ô' (toTC L) // M.cardQuot ≠ 0} :=
      { toFun := fun M ↦ ⟨(toTC M.1).comap (toTC L).subtype, (hq_comap M.1).trans_ne M.2.2⟩
        invFun := fun M ↦
          let M' : Submodule (Ô E) (κ → 𝔸f E) :=
            { carrier := (M.1.map (toTC L).subtype : Set (κ → 𝔸f E))
              add_mem' := (M.1.map (toTC L).subtype).add_mem
              zero_mem' := (M.1.map (toTC L).subtype).zero_mem
              smul_mem' := fun c _ hx ↦ (M.1.map (toTC L).subtype).smul_mem ⟨c.1, c.2⟩ hx }
          ⟨M', fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2, by
            have hcomap : (toTC M').comap (toTC L).subtype = M.1 :=
              Submodule.comap_map_eq_of_injective Subtype.val_injective M.1
            have hq : M.1.cardQuot = submoduleIndex M' L := hcomap ▸ hq_comap M'
            exact hq ▸ M.2⟩
        left_inv := fun M ↦ Subtype.ext (SetLike.ext fun x ↦ by
          change x ∈ ((toTC M.1).comap (toTC L).subtype).map (toTC L).subtype ↔ x ∈ M.1
          rw [Submodule.map_comap_eq, Submodule.range_subtype,
            inf_eq_right.2 (show toTC M.1 ≤ toTC L from M.2.1)]; rfl)
        right_inv := fun M ↦ Subtype.ext (Submodule.comap_map_eq_of_injective Subtype.val_injective M.1) }
    rw [← e.tsum_eq (fun M ↦ (M.1.cardQuot : ℝ≥0∞)⁻¹ ^ (r + μ))]
    exact tsum_congr fun M ↦ by simp only [e, Equiv.coe_fn_mk, hq_comap]
  have h_rhs : Module.submoduleZeta Ô' Ô' μ = idealZeta (Ô E) μ := by
    rw [Module.submoduleZeta_def, idealZeta]
    let eR := integralAdelesEquiv (E := E)
    have hq_map (I : Ideal Ô') : (Ideal.map eR.symm.toRingHom I).cardQuot = I.cardQuot := by
      rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply]
      exact Nat.card_congr (Ideal.quotientEquiv _ _ eR.symm rfl).symm.toEquiv
    let eI : {I : Ideal Ô' // I.cardQuot ≠ 0} ≃ {I : Ideal (Ô E) // I.cardQuot ≠ 0} :=
      { toFun := fun I ↦ ⟨Ideal.map eR.symm.toRingHom I.1, (hq_map I.1).trans_ne I.2⟩
        invFun := fun I ↦ ⟨Ideal.map eR.toRingHom I.1, by
          have hq : (Ideal.map eR.toRingHom I.1).cardQuot = I.1.cardQuot := by
            rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply]
            exact Nat.card_congr (Ideal.quotientEquiv _ _ eR rfl).symm.toEquiv
          exact hq.trans_ne I.2⟩
        left_inv := fun I ↦ Subtype.ext (by
          dsimp only
          rw [Ideal.map_map]
          exact (congrFun (congrArg Ideal.map (RingHom.ext fun _ ↦ rfl)) I.1).trans
            (Ideal.map_id I.1))
        right_inv := fun I ↦ Subtype.ext (by
          dsimp only
          rw [Ideal.map_map]
          exact (congrFun (congrArg Ideal.map (RingHom.ext fun _ ↦ rfl)) I.1).trans
            (Ideal.map_id I.1)) }
    rw [← eI.tsum_eq (fun I ↦ (I.1.cardQuot : ℝ≥0∞)⁻¹ ^ μ)]
    exact tsum_congr fun I ↦ by simp only [eI, Equiv.coe_fn_mk, hq_map]
  rw [h_lhs, ← h_rhs]
  exact h_tc

end New.Tower.Filling

end
