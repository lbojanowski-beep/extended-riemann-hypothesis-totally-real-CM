module

import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Topology.UniformSpace.Uniformizable
public import Lib.General.NumberTheory.LatticeCovolumes
public import New.Spanning.RemainingTerms.SiegelLemma
public import New.Spanning.Unfolding.BesselLevelStructure
import Lib.Cohomology.Etale.Basic
import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import New.Spanning.Unfolding.Packing
import New.Spanning.Unfolding.ReducedPoints

/-!
# The Bessel kernel and the integral of a class cutoff over the real unipotent group

This file proves that the kernel `New.Filling.besselKernel`, the tensor
`besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions at the infinite places, is continuous.
It bounds the amplitude `New.Filling.amplitude` by the integral of the norms
`New.Filling.amplitudeMajorant`. It then computes the integral of a class cutoff
`S.classCutoff c` over the real unipotent group as `S.unipotentCovolume`. The group is unfolded
one coordinate at a time (`New.Filling.rowCoords`). The integral is then a product of covolumes of
explicit lattices.

## Main definitions and results

* `New.Filling.enorm_amplitude_le`: the norm of the amplitude
  `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of the norm of its integrand.
* `New.Filling.lintegral_classCutoff_eq_unipotentCovolume`: let `E` contain a primitive 5040th
  root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the
  integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the
  product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`.

Notions from other files:
* `New.Filling.besselFn`: for a tuple `i` of coordinates (`New.Filling.BesselCoord`), the product
  over the places `v` of the `i v`-th coordinate of `W side (y v)`.
* `New.Filling.M`, `New.Filling.classUnipotent`: the level M = p₀ p₁, the product of the two primes
  `S.levelPrime`; the rational points u of 𝖴 with h_c⁻¹ u h_c in the principal congruence
  subgroup K(M).
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`: the group 𝖴 of block upper unitriangular
  isometries, and the Bessel subgroup, which 𝖴 generates together with the unitary group of the
  standard form on κ.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.unipotentCovolume`: an explicit positive number built from M, N, |κ|, ϱ, the
  discriminant of E and the scales of the frame at the infinite places.
-/

@[expose] public section

/-!
## Continuity of the Bessel kernel and the bound of an amplitude

First facts on the kernel `New.Filling.besselKernel`, the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*`
of Bessel functions at the infinite places. The amplitude `New.Filling.amplitude`, its integral
against the cutoffs `New.Filling.classCutoff`, is bounded by the integral of the norms
`New.Filling.amplitudeMajorant` (`New.Filling.enorm_amplitude_le`).
-/

section AmplitudeBounds

open Fintype NumberField

namespace New.Tower.Filling
open New.Filling

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰} {γ : S.G E}
  {side : FullOrCut}

/-- Each coordinate of the product of the local Bessel functions is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselFn (i : S.BesselCoord) :
    Continuous fun y : InfinitePlace E → 𝔰.G₁ ↦ S.besselFn side y i := by
  fun_prop [besselFn]

/-- The kernel `y ↦ W(y) ⊗ W(γ⁻¹ y)^*` is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselKernel : Continuous (S.besselKernel side γ) := by fun_prop [besselKernel]

/-- The norm of `W(y) ⊗ W(γ⁻¹ y)^*` is the product of the norms of the local factors. The factor at
the infinite place `v` is the Bessel function `(S.besselSystem v).besselFn side`, full or cut
according to `side`, and `S.ratToInf γ` is the image in G_∞ of the rational element `γ`. -/
lemma enorm_besselKernel (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y‖ₑ =
      (∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  -- Square both sides: the sum over pairs of tuples of indices of the squared coordinates factors
  -- as a product over the places, for each of the two tensor factors.
  simp only [eNorm_eq_nnNorm]
  norm_cast
  rw [← sq_eq_sq₀ zero_le zero_le]
  simp [EuclideanSpace.nnNorm_eq, besselKernel, besselFn, mul_pow, ← Finset.prod_pow, sum_prod_type,
    prod_sum, sum_mul_sum]

/-- The norm of the amplitude `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of
the norm of its integrand. -/
lemma enorm_amplitude_le (c c' : S.Classes) :
    ‖S.amplitude side c c' γ‖ₑ ≤ S.amplitudeMajorant side c c' γ := by
  grw [amplitude, MeasureTheory.eNorm_integral_le_lintegral_eNorm, enorm_toReal_smul_le,
    amplitudeMajorant]

end New.Tower.Filling

end AmplitudeBounds

/-!
## Integral of a class cutoff over the real unipotent group

`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` computes the covolume of the arithmetic
unipotent group `S.classUnipotent c` of a class `c` in the real unipotent group (a copy of
`New.Shape.Form.besselU` at each infinite place, with the Haar measure `New.Shape.besselHaar`): the
cutoff `S.classCutoff c`, whose translates under `S.classUnipotent c` sum to `1`, has integral
`S.unipotentCovolume`.

The group is unfolded one coordinate at a time by `New.Filling.existsUnique_mul_mem_box`. The basis
is e_a, the middle block, e*_a (`New.Shape.BesselIndex`); the coordinates of a unipotent element are
the free entries of each row e_a (positions `New.RealPlace.IsFreeEntry`) and the imaginary part of
its entry at e*_a. Each coordinate is additive once the earlier ones vanish; the integral is then a
product of covolumes of explicit lattices.
-/

section UnipotentCovolume

namespace New.Tower.Filling
open New.Filling

open NumberField MeasureTheory Matrix Complex Finset _root_.New.RealPlace Sum ENNReal Function
  Fintype Pointwise

/-- Additivity of an entry in the row of e_a, for x and u in the Bessel unipotent group of G₁. Let
the column j be e*_a or free for the row (`IsFreeEntry`: e_b or e*_b with b > a, or a column of the
middle block). If the free entries of u vanish in the rows e_b with b > a and in the row e_b with
j = e*_b, and the entries of u at (e_b, e*_b), b > a, are real, then the (e_a, j) entry of x·u is
the sum of those of u and x. -/
lemma besselU_mul_apply_eq_add {𝔰 : Shape} (x u : (𝔰.middleGram (1 : ℂ)).besselU) {a : Fin 𝔰.ϱ}
    {j : 𝔰.BesselIndex} (hj : j = eStar a ∨ IsFreeEntry (a, j))
    (h_im : ∀ b : Fin 𝔰.ϱ, a < b →
      ((u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) (eStar b)).im = 0)
    (h_zero : ∀ (b : Fin 𝔰.ϱ) (k : 𝔰.BesselIndex), a < b ∨ j = eStar b → IsFreeEntry (b, k) →
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) k = 0) :
    (↑(x * u) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j =
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j := by
  set X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑x with hX
  set U' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑u with hU'
  -- It suffices that ((X − 1)(U' − 1))(e_a, j) = 0, and this holds term by term.
  suffices h_prod : ((X - 1) * (U' - 1)) (inl a) j = 0 by
    have h_ne : inl a ≠ j := by grind [IsFreeEntry]
    simpa [hX, hU', Matrix.one_apply, h_ne, sub_eq_iff_eq_add', mul_sub, sub_mul] using h_prod
  -- Outside the columns e*_d, the rows of U' that matter below are those of 1.
  have h_row (k l : 𝔰.BesselIndex) (hk : ∀ b, k = inl b → a < b ∨ j = eStar b)
      (hl : ∀ d, l ≠ eStar d) : U' k l = if k = l then 1 else 0 := by
    have h_low (hkl : BesselIndex.level l ≤ BesselIndex.level k) :
        U' k l = if k = l then 1 else 0 := mem_besselU.1 u.property k l hkl
    rcases k with b | i | b <;> rcases l with b' | i' | b' <;>
      simp only [BesselIndex.level, elim_inl, elim_inr] at h_low <;>
      grind [IsFreeEntry]
  refine sum_eq_zero fun k _ ↦ mul_eq_zero.2 ?_
  by_cases hk : BesselIndex.level k ≤ BesselIndex.level (inl a : 𝔰.BesselIndex)
  · exact .inl (sub_eq_zero.2 (mem_besselU.1 x.property _ k hk))
  -- Here k has higher level than e_a, and we show that U'(k, j) is the entry of 1.
  refine .inr (sub_eq_zero.2 ?_)
  have hk_row (b : Fin 𝔰.ϱ) (hb : k = inl b) : a < b ∨ j = eStar b :=
    .inl (by simpa [hb, BesselIndex.level] using hk)
  by_cases! hj_star : ∀ d, j ≠ eStar d
  · exact h_row k j hk_row hj_star
  obtain ⟨c, rfl⟩ := hj_star
  -- In the column e*_c use U' · (J U'ᴴ J) = 1.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  have h_inv : U' * (J * U'ᴴ * J) = 1 := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self u.val]
    exact u.val.val.mul_inv
  have h_unitary : ∑ d, U' k (inl d) * starRingEnd ℂ (U' (inl c) (eStar d)) + U' k (eStar c) =
      if k = eStar c then 1 else 0 := by
    simpa [Matrix.one_apply, J, Shape.Form.splitGram, h_row (inl c), Matrix.mul_apply] using
      congrFun₂ h_inv k (eStar c)
  have h_col (d : Fin 𝔰.ϱ) : U' k (inl d) = if k = inl d then 1 else 0 :=
    h_row k _ hk_row (by simp)
  rcases k with d | i | d
  · -- For c ≠ d one of the two entries is free, hence zero; for c = d the entry is real.
    have h_skew : starRingEnd ℂ (U' (inl c) (eStar d)) + U' (inl d) (eStar c) = 0 := by
      simpa [h_col] using h_unitary
    have had : a < d := by simpa [BesselIndex.level] using hk
    suffices U' (inl d) (eStar c) = 0 by simpa
    grind [conj_eq_iff_im, IsFreeEntry]
  · simpa [h_col] using h_unitary
  · simpa [h_col, Matrix.one_apply] using h_unitary

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The basis matrix
`classBasis c` of the lattice of the class `c` differs from the identity only in its middle block
`M`, and the generalised index (`genIndex`, the inverse Haar modulus) of `det M` is `N ^ (-f)`.
Here `N = S.N` is the prime `π π̄` of `S` and `f` is the number of infinite places of `E`. -/
lemma exists_classBasis_eq_fromBlocks {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    {𝔰 : Shape} {S : Filling E 𝔰} (c : S.Classes) :
    ∃ M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex (𝔸f E),
      (classBasis c).val =
        fromBlocks (diagonal fun a : Fin 𝔰.ϱ ↦ S.uFin.val ^ (𝔰.ϱ - a.val)) 0 0
          (fromBlocks M 0 0 (diagonal fun a : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - a.val))) ∧
      genIndex M.det = 1 / S.N ^ numInfPlaces E := by
  -- The diagonal twist `S.diagU` acts on the outer `e_a` and `e*_a` blocks and is `1` on middle.
  have h_diag : S.diagU.val =
      fromBlocks (diagonal fun a : Fin 𝔰.ϱ ↦ S.uFin.val ^ (𝔰.ϱ - a.val)) 0 0
        (fromBlocks 1 0 0 (diagonal fun a : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - a.val))) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with a | (k | ⟨⟩) | a <;> rcases j with b | (l | ⟨⟩) | b <;>
      simp [diagU, diagEntries, Matrix.diagonal_apply, Matrix.one_apply, Units.val_pow_eq_pow_val]
  -- The witness `M` is read off from the product of the block matrices that define `classBasis c`.
  use ?_, by
    simp [Matrix.fromBlocks_multiply, classBasis, latticeBasis, toBesselH, besselLatticeBasis,
      h_diag]
    rfl
  -- det M is the determinant of the unitary representative of c over the conjugate of `S.piN`.
  -- Apply `genIndex` to the unitarity relation and to `piN_mul_star`, and take positive square
  -- roots.
  have h_unitary : genIndex c.out.val.val.det = 1 := by
    have h_sq : genIndex c.out.val.val.det ^ 2 = 1 := by
      simpa [← sq] using congrArg (fun A ↦ genIndex (det A))
          (show c.out.val.valᴴ * 1 * c.out.val.val = 1 from
        mem_unitaryGroupOf_iff.1 c.out.property)
    exact (pow_eq_one_iff_of_nonneg (genIndex_pos c.out.val.det).le two_ne_zero).1 h_sq
  have h_norm : genIndex (S.piN : 𝔸f E) = S.N ^ numInfPlaces E := by
    have h_sq : genIndex (S.piN * star S.piN.val : 𝔸f E) = genIndex (S.N : 𝔸f E) :=
      congrArg genIndex S.piN_mul_star
    simpa [genIndex_natCast, ← sq, (genIndex_pos S.piN).le] using h_sq
  simp [h_unitary, h_norm]

/-- Row integrality for `S.classUnipotent c`: multiplying the `e_a` row of
`M⁻¹ (γ - 1) * classBasis c` by `S.uFin⁻¹.val ^ (ϱ - a)` makes every entry integral in `Ô E`. -/
lemma classUnipotent_sub_one_div_M_row_integral {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰} {c : S.Classes}
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
    S.uFin⁻¹.val ^ (𝔰.ϱ - a.val) *
      (finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a) ᵥ*
        (classBasis c).val) j ∈ Ô E := by
  -- Conjugation by the basis turns γ into `S.translateByClassReps c c γ`, which lies in
  -- `S.principalLevel`.
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c γ
  have h_conj : finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) *
      (classBasis c).val = (classBasis c).val * S.ideleM⁻¹ • (k - 1) := by
    simp [k, coe_translateByClassReps, Matrix.map_sub, -Nat.cast_mul, sub_mul, mul_assoc, mul_sub]
    rfl
  have h_level : S.translateByClassReps c c γ ∈ S.principalLevel := γ.property.2
  have h_int : (S.ideleM⁻¹ • (k - 1)) (inl a) j ∈ Ô E :=
    (S.principalLevel_eq_unitaryLevel.le h_level).2 _ j
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [← mul_apply_eq_vecMul, h_conj]
  have h_entry : ((classBasis c).val * S.ideleM⁻¹ • (k - 1)) (inl a) j =
      S.uFin.val ^ (𝔰.ϱ - a.val) * (S.ideleM⁻¹ • (k - 1)) (inl a) j := by
    simp [Matrix.one_apply, h_basis, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [h_entry, ← mul_assoc, ← mul_pow, S.uFin.inv_mul, one_pow, one_mul]
  exact h_int

attribute [local simp] BesselIndex.level frameScaleSq

attribute [local grind] IsFreeEntry

section FreeBlock

variable {R : Type*} [CommRing R] {𝔰 : Shape} {b : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R}
  {M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R}

open scoped Classical in
/-- If `b` has diagonal inverse blocks `d₁`, `d₂` on the outer indices and `M` in the middle
block, then its square block on the free columns (`IsFreeEntry`) of the row `e_a` has determinant
`b.det`. -/
lemma det_toSquareBlockProp_isFreeEntry {d₁ d₂ : Fin 𝔰.ϱ → R} (hd : ∀ x, d₁ x * d₂ x = 1)
    (hb : b = fromBlocks (diagonal d₁) 0 0 (fromBlocks M 0 0 (diagonal d₂))) (a : Fin 𝔰.ϱ) :
    (b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j)).det = b.det := by
  have h_rest : (b.toSquareBlockProp fun j ↦ ¬IsFreeEntry (a, j)).det = 1 := by
    have h_diag : (b.toSquareBlockProp fun j ↦ ¬IsFreeEntry (a, j)) =
        diagonal fun j : {j : 𝔰.BesselIndex // ¬IsFreeEntry (a, j)} ↦ b j.val j.val := by
      refine Matrix.ext fun i j ↦ ?_
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      rcases i with b₁ | m₁ | b₁ <;> rcases j with b₂ | m₂ | b₂ <;>
        simp [toSquareBlockProp, hb, Matrix.diagonal_apply, IsFreeEntry, Subtype.ext_iff] at hi hj ⊢
    have h_prod : (∏ j : {j : 𝔰.BesselIndex // ¬IsFreeEntry (a, j)}, b j.val j.val) =
        ∏ j : 𝔰.BesselIndex, if ¬IsFreeEntry (a, j) then b j j else 1 := by
      rw [← Finset.prod_subtype (Finset.univ.filter fun j : 𝔰.BesselIndex ↦ ¬IsFreeEntry (a, j))
        (fun _ ↦ by simp) (fun j ↦ b j j), Finset.prod_filter]
    rw [h_diag, det_diagonal, h_prod]
    rw [show (∏ j : 𝔰.BesselIndex, if ¬IsFreeEntry (a, j) then b j j else 1) =
        (∏ b₁ : Fin 𝔰.ϱ, if b₁ ≤ a then d₁ b₁ else 1) *
          (∏ b₂ : Fin 𝔰.ϱ, if b₂ ≤ a then d₂ b₂ else 1) by
      simp only [hb, Fintype.prod_sum_type, IsFreeEntry, fromBlocks_apply₁₁,
        fromBlocks_apply₂₂, diagonal_apply, not_true_eq_false, ite_false,
        Finset.prod_const_one, one_mul]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun x _ ↦ by split_ifs <;> first | rfl | omega)
        (Finset.prod_congr rfl fun x _ ↦ by split_ifs <;> first | rfl | omega)]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    by_cases hx : x ≤ a <;> simp [hx, hd x]
  have h_triangular : ∀ i, ¬IsFreeEntry (a, i) → ∀ j, IsFreeEntry (a, j) → b i j = 0 := by
    intro i hi j hj
    rcases i with b₁ | m₁ | b₁ <;> rcases j with b₂ | m₂ | b₂ <;>
      simp [hb, Matrix.diagonal_apply, IsFreeEntry] at hi hj ⊢ <;> omega
  simp [b.twoBlockTriangular_det (fun j ↦ IsFreeEntry (a, j)) h_triangular, h_rest]

open scoped Classical in
/-- If `b` has diagonal blocks `d₁`, `d₂` on the outer indices and `M` in the middle block, then
the entries of `l ᵥ* b` in the free columns (`IsFreeEntry`) of row `e_a` depend only on the entries
of `l` in these columns. -/
lemma transpose_toSquareBlockProp_mulVec {d₁ d₂ : Fin 𝔰.ϱ → R}
    (hb : b = fromBlocks (diagonal d₁) 0 0 (fromBlocks M 0 0 (diagonal d₂)))
    (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → R) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j))ᵀ *ᵥ l ∘ Subtype.val) j =
      (l ᵥ* b) j := by
  refine sum_of_injective _ Subtype.val_injective _ _ ?_ fun k ↦ mul_comm _ (l k)
  intro k hk
  rcases k with b₁ | m₁ | b₁ <;> rcases j with ⟨b₂ | m₂ | b₂, hj⟩ <;>
    simp [hb, Matrix.diagonal_apply, IsFreeEntry] at hk hj ⊢ <;> omega

end FreeBlock

section Coordinates

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The embedding of `S.classUnipotent c` into the real unipotent group 𝖴_∞, the product over the
infinite places of the Bessel unipotent group of G₁. -/
noncomputable def classUnipotentToInf (c : S.Classes) :
    S.classUnipotent c →* InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU :=
  .mk' (fun γ v ↦ ⟨S.ratToInf γ v, γ.property.1.ratToInf_mem_agreeWithOneOn v⟩) (by aesop)

lemma coe_classUnipotentToInf_apply {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E) :
    (classUnipotentToInf c γ v : 𝔰.G₁) = S.ratToInf γ v := rfl

lemma classUnipotentToInf_injective (c : S.Classes) : Injective (classUnipotentToInf c) := by
  intro _
  simp [funext_iff, coe_classUnipotentToInf_apply, ← SetLike.coe_eq_coe, GeneralLinearGroup.ext_iff,
    (RingHom.injective _).eq_iff]

/-- The free entries (`IsFreeEntry`) of the row e_a of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def freeRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) : ℂ :=
  (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j

/-- The imaginary parts of the entry at (e_a, e*_a) of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def imRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (v : InfinitePlace E) : ℝ :=
  ((u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)).im

/-- The coordinates of a point `u` of the real unipotent group 𝖴_∞, grouped by rows: for each row
e_a, its free entries (`freeRowCoords`) and the imaginary parts of its entry at e*_a
(`imRowCoords`), at all infinite places. -/
def rowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
    (∀ a : Fin 𝔰.ϱ, {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) ×
      (Fin 𝔰.ϱ → InfinitePlace E → ℝ) :=
  (freeRowCoords u, imRowCoords u)

open scoped Classical in
/-- The map `rowCoords` sends a point of the real unipotent group 𝖴_∞ to the free entries of its
rows e_a and the imaginary parts (real numbers) of its entries at (e_a, e*_a), at all infinite
places of `E`. It carries the product over the infinite places of the Haar measure `besselHaar` to
Lebesgue measure on these coordinates. -/
lemma measurePreserving_rowCoords :
    MeasurePreserving (rowCoords (E := E) (𝔰 := 𝔰)) (.pi fun _ ↦ 𝔰.besselHaar)
      (volume.prod volume) := by
  -- Use `measurePreserving_freeEntries_besselHaar` at each place, then regroup the coordinates by
  -- rows instead of places.
  exact ((((measurePreserving_sigma
    (.symm (.subtypeProdEquivSigmaSubtype fun a j ↦ IsFreeEntry (𝔰 := 𝔰) (a, j)))).comp
      measurePreserving_flip).prod measurePreserving_flip).comp
        (measurePreserving_arrowProdEquivProdArrow ..)).comp
    (measurePreserving_pi _ _ fun _ : InfinitePlace E ↦ measurePreserving_freeEntries_besselHaar)

open scoped Pointwise in
/-- Unfolding. Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The
cutoff `S.classCutoff c` is a measurable function G_∞ → [0, ∞], on tuples `y` of points of `G₁` at
the infinite places, whose left translates under the congruence group `S.classUnipotent c` of
rational unipotent elements add up to `1`. Let `B` be a measurable subset of the real unipotent
group 𝖴_∞ that meets each coset `u Γ` of the image `Γ` of `S.classUnipotent c` under
`classUnipotentToInf c` in exactly one point. Then the integral over 𝖴_∞ of
`u ↦ S.classCutoff c (u y)` is the measure of `B`, both for the product of the Haar measures
`𝔰.besselHaar`. -/
lemma lintegral_classCutoff_eq_measure [HasPrimitiveRoot5040 E] [S.IsAdmissible] (c : S.Classes)
    (y : InfinitePlace E → 𝔰.G₁)
    {B : Set (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)} (hB_meas : MeasurableSet B)
    (hB_unique : ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
      ∃! γ : (classUnipotentToInf c).range, u * γ ∈ B) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      Measure.pi (fun _ ↦ 𝔰.besselHaar) B := by
  let Γ : Subgroup (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    (classUnipotentToInf c).range
  -- The inverse of `B` is a fundamental domain for the left translations by `Γ`.
  have h_fund : IsFundamentalDomain Γ B⁻¹ (.pi fun _ ↦ 𝔰.besselHaar) :=
    .mk' hB_meas.inv.nullMeasurableSet fun u ↦
      ((Equiv.inv Γ).existsUnique_congr fun γ ↦ by simp [Subgroup.smul_def]).1 (hB_unique u⁻¹)
  have h_sum (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
      ∑' γ : Γ, S.classCutoff c (fun v ↦ (γ • u) v * y v) = 1 := by
    rw [← ((classUnipotentToInf c).ofInjective (classUnipotentToInf_injective c)).tsum_eq,
      ← tsum_classCutoff_eq_one c fun v ↦ u v * y v]
    exact tsum_congr fun γ ↦ congrArg (S.classCutoff c) (funext fun v ↦ mul_assoc ..)
  have : Countable Γ := (classUnipotentToInf c).rangeRestrict_surjective.countable
  have : MeasurableConstSMul Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    ⟨fun γ ↦ measurable_const_mul γ.val⟩
  have : SMulInvariantMeasure Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
      (.pi fun _ ↦ 𝔰.besselHaar) :=
    ⟨fun γ s _ ↦ measure_preimage_mul _ γ.val s⟩
  -- The translates of the cutoff add up to 1, and the measure is inversion invariant.
  rw [h_fund.lintegral_eq_tsum'', ← lintegral_tsum (by fun_prop), lintegral_congr h_sum]
  simp [Set.univ_inter]

/-- Let `γ ∈ S.classUnipotent c`. If, at an infinite place `v`, right multiplication by `γ` adds the
(e_a, e*_a) entry of `γ` to that of every unipotent `x`, then the (e_a, e*_a) entry of `γ` divided
by the level `S.M` is skew: the complex conjugation `star` of the CM field `E` changes its sign. -/
lemma star_inv_mul_apply_eStar_eq_neg {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E)
    (a : Fin 𝔰.ϱ)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    star ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) =
      -((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) := by
  -- Take x = γ⁻¹ = J γᴴ J.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  let Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := classUnipotentToInf c γ v
  have h_inv : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      Y (inl a) (eStar a) + (J * Yᴴ * J) (inl a) (eStar a) := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self]
    simpa using h_add (classUnipotentToInf c γ v)⁻¹
  apply (Φ v).injective
  simpa [Matrix.mul_apply, J, Y, coe_classUnipotentToInf_apply, basisScale, Complex.ext_iff,
    self_eq_neg, ← two_mul, Nat.Prime.ne_zero, -ofReal_div] using h_inv

/-- Integrality at `(e_a, e*_a)`: `(γ (e_a, e*_a) / M)` lies in `u_f^(2(ϱ - a)) Ô E`. -/
lemma isIntegral_inv_mul_apply_eStar [HasPrimitiveRoot5040 E] {c : S.Classes}
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) :
    S.uFin⁻¹.val ^ (2 * (𝔰.ϱ - a.val)) *
        algebraMap E (𝔸f E)
          ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) ∈ Ô E := by
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  have h_row := classUnipotent_sub_one_div_M_row_integral γ a (eStar a)
  have h_entry :
      (finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a) ᵥ*
          (classBasis c).val) (eStar a) =
        algebraMap E (𝔸f E) ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) *
          S.uFin⁻¹.val ^ (𝔰.ϱ - a.val) := by
    simp [vecMul_fromBlocks, h_basis, finAdeleMatrix, Matrix.vecMul_diagonal, mul_assoc]
  rw [h_entry, ← mul_assoc, mul_comm (_ * _), ← mul_assoc, ← pow_add, ← two_mul] at h_row
  exact h_row

open scoped Classical in
/-- Free-entry covolume factor for row `e_a`. -/
lemma prod_norm_basisScale_sq_div_eq (S : Filling E 𝔰) (a : Fin 𝔰.ϱ) :
    (∏ v : InfinitePlace E, ‖∏ j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)},
        (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j‖ ^ 2) /
        ((genIndex S.uFin.val : ℝ)⁻¹ ^
            ((𝔰.ϱ - a.val) * Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) /
          (S.N : ℝ) ^ numInfPlaces E) /
        volÔ E ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} =
      ((genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) *
          (∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) := by
  have h_card : Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} =
      a.rev + (𝔰.k + 1) + a.rev := by
    simp [Fintype.card_subtype, card_filter, ↓sum_sum_type, filter_lt_eq_Ioi,
      Shape.k, Fin.card_Ioi, Fin.rev]
    omega
  have h_orig :
      (∏ v : InfinitePlace E, ‖∏ j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)},
          (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j‖ ^ 2) /
          (1 / (S.N : ℝ) ^ numInfPlaces E) /
          volÔ E ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} =
        ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
          (a.rev + (𝔰.k + 1) + a.rev : ℕ) := by
    simp [div_pow, prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
      Fintype.card_subtype, card_filter, basisScale, ↓prod_sum_type,
      ← prod_subtype _ mem_filter_univ, ↓sum_sum_type, prod_filter, filter_lt_eq_Ioi, mul_pow,
      pow_right_comm _ _ 2, prod_ite]
    field [prod_eq_zero_iff, Nat.Prime.ne_zero]
  have h_gen : (genIndex S.uFin.val : ℝ) ≠ 0 := (genIndex_pos S.uFin).ne'
  rw [h_card] at h_orig ⊢
  rw [inv_pow, mul_div_assoc ((genIndex S.uFin.val : ℝ) ^ _), mul_pow, ← pow_mul, mul_comm (𝔰.ϱ - a.val)]
  calc
    _ = ((genIndex S.uFin.val : ℝ) ^ ((a.rev + (𝔰.k + 1) + a.rev) * (𝔰.ϱ - a.val))) *
          ((∏ v : InfinitePlace E, ‖∏ j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)},
            (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j‖ ^ 2) /
            (1 / (S.N : ℝ) ^ numInfPlaces E) /
            volÔ E ^ (a.rev + (𝔰.k + 1) + a.rev)) := by
          field [h_gen]
    _ = ((genIndex S.uFin.val : ℝ) ^ ((a.rev + (𝔰.k + 1) + a.rev) * (𝔰.ϱ - a.val))) *
          ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
            (a.rev + (𝔰.k + 1) + a.rev) := by
          rw [h_orig]
    _ = _ := by ring

/-- The number `S.unipotentCovolume` is the product over rows `e_a` of the twisted free and
skew covolumes (where the `genIndex S.uFin.val` factors sum to `S.covolumeShiftExp`). -/
lemma unipotentCovolume_eq_prod (S : Filling E 𝔰) :
    S.unipotentCovolume =
      (∏ a : Fin 𝔰.ϱ, ((genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) *
          (∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
          (a.rev + (𝔰.k + 1) + a.rev : ℕ)) *
        ∏ a : Fin 𝔰.ϱ, ((genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) *
          ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) *
            √√|NumberField.discr E|)) := by
  have h_exponent (k : ℕ) (a : Fin 𝔰.ϱ) :
      k + 2 * (𝔰.ϱ - a) = a.rev + (k + 1) + a.rev + 1 := by grind
  have h_shift :
      ∑ a : Fin 𝔰.ϱ, ((𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev) + (𝔰.ϱ - a.val)) =
        S.covolumeShiftExp := by
    rw [covolumeShiftExp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h_card : a.rev + (𝔰.k + 1) + a.rev + 1 = 𝔰.k + 2 * (𝔰.ϱ - a.val) := by
      have ha : a.val < 𝔰.ϱ := a.isLt
      simp [Fin.rev]
      omega
    calc
      (𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev) + (𝔰.ϱ - a.val)
        = (𝔰.ϱ - a.val) * (a.rev + (𝔰.k + 1) + a.rev + 1) := by ring
      _ = (𝔰.ϱ - a.val) * (𝔰.k + 2 * (𝔰.ϱ - a.val)) := by rw [h_card]
  have h_gen_prod :
      (∏ a : Fin 𝔰.ϱ, ((genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) *
          (∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
          (a.rev + (𝔰.k + 1) + a.rev : ℕ)) *
        (∏ a : Fin 𝔰.ϱ, (genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) *
          ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) * √√|NumberField.discr E|)) =
      (genIndex S.uFin.val : ℝ) ^ S.covolumeShiftExp *
        ((∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
            (a.rev + (𝔰.k + 1) + a.rev : ℕ)) *
          ∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) *
            √√|NumberField.discr E|)) := by
    simp_rw [mul_div_assoc ((genIndex S.uFin.val : ℝ) ^ _), mul_pow, ← pow_mul,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [mul_mul_mul_comm, ← pow_add, ← Finset.sum_add_distrib, h_shift]
  rw [h_gen_prod, unipotentCovolume, ← sum_range_reflect, sum_range, frameScaleProd, prod_comm,
    Fin.prod_univ_castSucc]
  simp [div_pow, pow_mul', prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Finset.sum_add_distrib, mul_pow, abs_div, pow_right_comm _ _ 2,
    pow_succ _ (_ + _), prod_pow_eq_pow_sum, h_exponent]
  field [prod_eq_zero_iff, Nat.Prime.ne_zero]

lemma inl_ne_coe_isFreeEntry (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    inl a ≠ j.val := by grind

lemma coe_isFreeEntry_ne_eStar (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    j.val ≠ eStar a := by grind

omit [CMType E] in
lemma rowCoords_one : rowCoords (1 : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) = 0 := by
  simp [rowCoords, freeRowCoords, imRowCoords, Prod.ext_iff, funext_iff, inl_ne_coe_isFreeEntry]

omit [CMType E] in
lemma rowCoords_injective : Injective (rowCoords (E := E) (𝔰 := 𝔰)) := by
  intro u u' h_eq
  obtain ⟨h_free, h_im⟩ := Prod.ext_iff.1 h_eq
  exact funext fun v ↦ injective_freeEntries_besselU (Prod.ext
    (funext fun ⟨(a, j), hj⟩ ↦ congrFun₂ (congrFun h_free a) ⟨j, hj⟩ v)
    (funext fun a ↦ congrFun₂ h_im a v))

omit [CMType E] in
/-- If the free entries (`freeRowCoords`) and the imaginary parts of the (e_d, e*_d) entry
(`imRowCoords`) of `u` vanish in every row e_d with d > a, then the free entries of `x * u` in the
row e_a are the sum of those of `u` and of `x`. -/
lemma rowCoords_mul_fst (x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
    {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
    (h_free : ∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) :
    freeRowCoords (x * u) a = freeRowCoords u a + freeRowCoords x a := by
  funext j v
  refine besselU_mul_apply_eq_add (x v) (u v) (.inr j.property) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  -- If the free column `j` is e*_d, then d > a.
  grind

omit [CMType E] in
/-- If the free entries of `u` vanish in the rows e_d with d ≥ a and the imaginary parts at
(e_d, e*_d) vanish for d > a, then at each place right multiplication by `u` adds the (e_a, e*_a)
entry of `u` to that of `x`. -/
lemma mul_apply_eStar_of_rowCoords {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU}
    {a : Fin 𝔰.ϱ} (h_free : ∀ d : Fin 𝔰.ϱ, a ≤ d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) (v : InfinitePlace E)
    (x : (𝔰.middleGram (1 : ℂ)).besselU) :
    (↑(x * u v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) := by
  refine besselU_mul_apply_eq_add x (u v) (.inl rfl) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  simpa [le_iff_lt_or_eq] using hd

section Lattices

/-! In this section `c` is a class and e_a is a row; `S` is admissible unless this is omitted. -/

open scoped Classical

variable [HasPrimitiveRoot5040 E]

private lemma star_uFin_inv {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} :
    star S.uFin⁻¹.val = S.uFin⁻¹.val := by
  refine S.uFin.isUnit.mul_left_cancel ?_
  calc
    S.uFin.val * star S.uFin⁻¹.val = star S.uFin.val * star S.uFin⁻¹.val := by rw [S.star_uFin]
    _ = star (S.uFin.val * S.uFin⁻¹.val) := (star_mul' _ _).symm
    _ = 1 := by rw [S.uFin.mul_inv, star_one]
    _ = S.uFin.val * S.uFin⁻¹.val := S.uFin.mul_inv.symm

/-- The twisted free block: `u_f⁻¹^(ϱ - a)` times the transpose of the square block of
`classBasis c` on the free columns (`IsFreeEntry`) of row `e_a`. -/
noncomputable def freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    GL {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} (𝔸f E) :=
  let b := ((classBasis c).val.toSquareBlockProp fun j ↦ IsFreeEntry (a, j))ᵀ
  have hb_unit : IsUnit b.det := by
    obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
    have hd : ∀ x : Fin 𝔰.ϱ, S.uFin.val ^ (𝔰.ϱ - x.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - x.val) = 1 :=
      fun x ↦ by rw [← mul_pow, S.uFin.mul_inv, one_pow]
    have hcb_unit : IsUnit (classBasis c).val.det :=
      isUnit_iff_exists_inv.2 ⟨(classBasis c)⁻¹.val.det,
        by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]⟩
    dsimp [b]
    rw [Matrix.det_transpose, det_toSquareBlockProp_isFreeEntry hd h_basis]
    exact hcb_unit
  { val := S.uFin⁻¹.val ^ (𝔰.ϱ - a.val) • b
    inv := S.uFin.val ^ (𝔰.ϱ - a.val) • (GeneralLinearGroup.mk'' b hb_unit)⁻¹.val
    val_inv := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, S.uFin.inv_mul, one_pow,
        one_smul]
      exact (GeneralLinearGroup.mk'' b hb_unit).mul_inv
    inv_val := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, S.uFin.mul_inv, one_pow,
        one_smul]
      exact (GeneralLinearGroup.mk'' b hb_unit).inv_mul }

lemma freeBlock_mulVec (c : S.Classes) (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → 𝔸f E)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((freeBlock c a).val *ᵥ l ∘ Subtype.val) j =
      S.uFin⁻¹.val ^ (𝔰.ϱ - a.val) * (l ᵥ* (classBasis c).val) j := by
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  have hval : (freeBlock c a).val = S.uFin⁻¹.val ^ (𝔰.ϱ - a.val) •
      ((classBasis c).val.toSquareBlockProp fun j ↦ IsFreeEntry (a, j))ᵀ := rfl
  rw [hval, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    transpose_toSquareBlockProp_mulVec h_basis a l j]

lemma genIndex_det_freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    genIndex (freeBlock c a).val.det =
      (genIndex S.uFin.val)⁻¹ ^ ((𝔰.ϱ - a.val) * Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) /
        S.N ^ numInfPlaces E := by
  obtain ⟨M, h_basis, h_index⟩ := exists_classBasis_eq_fromBlocks c
  have hd : ∀ x : Fin 𝔰.ϱ, S.uFin.val ^ (𝔰.ϱ - x.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - x.val) = 1 :=
    fun x ↦ by rw [← mul_pow, S.uFin.mul_inv, one_pow]
  have h_det :
      (freeBlock c a).val.det =
        (S.uFin⁻¹.val ^ (𝔰.ϱ - a.val)) ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} *
          M.det := by
    have hval : (freeBlock c a).val = S.uFin⁻¹.val ^ (𝔰.ϱ - a.val) •
        ((classBasis c).val.toSquareBlockProp fun j ↦ IsFreeEntry (a, j))ᵀ := rfl
    rw [hval, det_smul, det_transpose, det_toSquareBlockProp_isFreeEntry hd h_basis, h_basis]
    have h_d12 :
        (diagonal (fun x : Fin 𝔰.ϱ ↦ S.uFin.val ^ (𝔰.ϱ - x.val))).det *
          (diagonal (fun x : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - x.val))).det = 1 := by
      simp [det_diagonal, ← Finset.prod_mul_distrib, hd]
    rw [det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]
    calc (S.uFin⁻¹.val ^ (𝔰.ϱ - a.val)) ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} *
          ((diagonal fun x : Fin 𝔰.ϱ ↦ S.uFin.val ^ (𝔰.ϱ - x.val)).det *
            (M.det * (diagonal fun x : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - x.val)).det))
        = (S.uFin⁻¹.val ^ (𝔰.ϱ - a.val)) ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} *
            (((diagonal fun x : Fin 𝔰.ϱ ↦ S.uFin.val ^ (𝔰.ϱ - x.val)).det *
              (diagonal fun x : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - x.val)).det) * M.det) := by ring
      _ = (S.uFin⁻¹.val ^ (𝔰.ϱ - a.val)) ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} *
            M.det := by rw [h_d12, one_mul]
  have h_gen_inv : genIndex S.uFin⁻¹.val = (genIndex S.uFin.val)⁻¹ :=
    (inv_eq_of_mul_eq_one_left (by rw [← map_mul, S.uFin.inv_mul, map_one])).symm
  rw [h_det, map_mul, h_index, map_pow, map_pow, h_gen_inv, ← pow_mul,
    mul_comm (𝔰.ϱ - a.val), mul_one_div]

omit [HasPrimitiveRoot5040 E] in
variable (S) in
/-- For each `a`, the scales `S.M / S.basisScale v (inl a) * S.basisScale v j` are nonzero for all
infinite places `v` and all `j` with `IsFreeEntry (a, j)`. Here `inl a` indexes the basis vector
e_a. So this family of scales is a unit. -/
lemma isUnit_basisScale_ratio (a : Fin 𝔰.ϱ) :
    IsUnit fun (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) ↦
      (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j := by
  simp [Nat.Prime.ne_zero, Pi.isUnit_iff]

/-- The lattice of free entries of the row e_a for the class `c`: the vectors with entries
`S.M / S.basisScale v e_a * S.basisScale v j * Φ v (x j)`, for the rational vectors `x` on the free
columns `j` such that `freeBlock c a *ᵥ x` is integral. Here `S.basisScale v j` is the scale of the
basis vector `j` at the infinite place `v`, and `Φ v` is the chosen complex embedding at `v`. -/
noncomputable def freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) :
    AddSubmonoid ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) :=
  (Variety.classLattice (freeBlock c a)⁻¹ ⊥
    (ContinuousLinearEquiv.smulLeft (isUnit_basisScale_ratio S a).unit)).toAddSubmonoid

/-- Fundamental domain of `freeLattice c a`, carrying `(genIndex S.uFin.val)^(ϱ - a)`
covolume boost per free column. -/
lemma exists_fundamental_domain_freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) :
    ∃ F : Set ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ),
      MeasurableSet F ∧
      volume.real F = ((genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) *
          (∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) ∧
      ∀ x : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ,
        ∃! l : freeLattice c a, l.val + x ∈ F := by
  obtain ⟨F, hF_meas, hF_vol, hF_fund⟩ :=
    exists_fundamental_domain_classLattice _ (isUnit_basisScale_ratio S a) (freeBlock c a)
  exact ⟨F, hF_meas, by rw [hF_vol, genIndex_det_freeBlock, prod_norm_basisScale_sq_div_eq],
    hF_fund⟩

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The free entries
(`IsFreeEntry`) of the row e_a of the real image of any `γ ∈ S.classUnipotent c` lie in
`freeLattice c a`, the lattice of rescaled rational vectors `x` on the free columns with
`freeBlock c a *ᵥ x` integral. -/
lemma rowCoords_fst_mem_freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c) :
    freeRowCoords (classUnipotentToInf c γ) a ∈ freeLattice c a := by
  let row : 𝔰.BesselIndex → 𝔸f E :=
    finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a)
  have h_int (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
      ((freeBlock c a).val *ᵥ row ∘ Subtype.val) j ∈ Ô E := by
    simpa only [freeBlock_mulVec] using classUnipotent_sub_one_div_M_row_integral γ a j
  refine ⟨_, torsionClass_eq_zero.2 h_int, ?_⟩
  have hM : (S.M : ℂ) ≠ 0 := by simp [Nat.Prime.ne_zero]
  simp [funext_iff, mul_assoc, freeRowCoords, coe_classUnipotentToInf_apply,
    inl_ne_coe_isFreeEntry, field, -Nat.cast_mul]

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Fix a class `c` and
a row e_a; its free columns (`IsFreeEntry`) are e_b and e*_b with b > a and the middle block. Let
`l` lie in `freeLattice c a`: its entries are the rescaled complex embeddings of a rational vector
`x` on the free columns with `freeBlock c a *ᵥ x` integral, `freeBlock c a` being the transposed
block of the lattice basis of `c` on these columns. Then `l` is the vector of free entries in the
row e_a of the real image of some `γ ∈ S.classUnipotent c`, for which all coordinates `rowCoords`
vanish in the rows e_d with d > a. -/
lemma exists_rowCoords_fst_eq (c : S.Classes) (a : Fin 𝔰.ϱ)
    {l : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ}
    (hl : l ∈ freeLattice c a) :
    ∃ γ : S.classUnipotent c,
      freeRowCoords (classUnipotentToInf c γ) a = l ∧
      (∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords (classUnipotentToInf c γ) d = 0) ∧
      ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨x, hx, hxl⟩ := hl
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [← extend_comp Subtype.val_injective x 0] at hx hxl
  have hx_int :
      S.uFin⁻¹.val ^ (𝔰.ϱ - a.val) •
          (algebraMap E (𝔸f E) ∘ extend Subtype.val x 0 ᵥ* (classBasis c).val) ∈
        intVectors (Ô E) 𝔰.BesselIndex := by
    intro j
    by_cases hj : IsFreeEntry (a, j)
    · rw [Pi.smul_apply, smul_eq_mul, ← freeBlock_mulVec c a _ ⟨j, hj⟩]
      exact torsionClass_eq_zero.1 hx _
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h_zero : (algebraMap E (𝔸f E) ∘ extend Subtype.val x 0 ᵥ* (classBasis c).val) j = 0 := by
        rw [h_basis]
        rcases j with j₁ | j₂ | j₃
        · by_cases hj' : j₁ ≤ a
          · have hnf : ¬IsFreeEntry (a, inl j₁) := by simp [IsFreeEntry]; exact hj'
            simp [vecMul_fromBlocks, vecMul_diagonal, extend_apply', hnf]
          · exact absurd (by simp [IsFreeEntry]; exact lt_of_not_ge hj') hj
        · exact absurd (by simp [IsFreeEntry]) hj
        · by_cases hj' : j₃ ≤ a
          · have hnf : ¬IsFreeEntry (a, eStar j₃) := by simp [IsFreeEntry]; exact hj'
            simp [vecMul_fromBlocks, vecMul_diagonal, extend_apply', hnf]
          · exact absurd (by simp [IsFreeEntry]; exact lt_of_not_ge hj') hj
      rw [h_zero, mul_zero]
      exact zero_mem _
  obtain ⟨γ, hγ⟩ :=
    exists_eichler_classUnipotent c a (fun _ hj ↦ extend_val_apply' (g := x) hj) hx_int 0 (by simp)
  refine ⟨γ, ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · simp [funext_iff, mul_assoc, ← hxl, freeRowCoords, coe_classUnipotentToInf_apply, basisScale,
      field, inl_ne_coe_isFreeEntry, coe_isFreeEntry_ne_eStar, hγ]
  · have h_col (j : {j : 𝔰.BesselIndex // IsFreeEntry (d, j)}) : j.val ≠ eStar a := by grind
    simp [funext_iff, freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ,
      h_col, hd.ne']
  · simp [funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd.ne']

/-- The subgroup of `skewAdjoint (𝓞 E)` divisible by `u` in `Ô E`. -/
noncomputable def skewAdjointDiv (u : (𝔸f E)ˣ) : AddSubgroup (skewAdjoint (𝓞 E)) where
  carrier := {s : skewAdjoint (𝓞 E) | u⁻¹.val * algebraMap E (𝔸f E) (s.val : E) ∈ Ô E}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_add, map_add, mul_add] at *
    exact add_mem hx hy
  zero_mem' := by simp [zero_mem]
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_neg, map_neg, mul_neg] at *
    exact neg_mem hx

noncomputable def imSkewUFin (t : InfinitePlace E → ℝ) (u : (𝔸f E)ˣ) :
    AddSubgroup (InfinitePlace E → ℝ) :=
  (skewAdjointDiv u).map
    (AddMonoidHom.comp
      (AddMonoidHom.mk' (fun (s : 𝓞 E) (v : InfinitePlace E) ↦ t v * (Φ v s.val).im)
        (by simp [funext_iff, mul_add]))
      (skewAdjoint (𝓞 E)).subtype)

omit [HasPrimitiveRoot5040 E] in
private lemma imSkewUFin_le_imSkewLattice (t : InfinitePlace E → ℝ) (u : (𝔸f E)ˣ) :
    imSkewUFin t u ≤ imSkewLattice t := by
  rintro l ⟨s, -, rfl⟩
  exact ⟨s.val, s.property, rfl⟩

private lemma imSkewLattice_quot_card_sq (t : InfinitePlace E → ℝ)
    (ht : ∀ v : InfinitePlace E, t v ≠ 0) (u : (𝔸f E)ˣ) (hu_mem : u.val ∈ Ô E)
    (hu_star : star u.val = u.val) :
    (Nat.card (imSkewLattice t ⧸ (imSkewUFin t u).addSubgroupOf (imSkewLattice t)) : ℝ) ^ 2 =
      genIndex u.val := by
  classical
  have hu_inv_star : star u⁻¹.val = u⁻¹.val := by
    refine u.isUnit.mul_left_cancel ?_
    calc
      u.val * star u⁻¹.val = star u.val * star u⁻¹.val := by rw [hu_star]
      _ = star (u.val * u⁻¹.val) := (star_mul' _ _).symm
      _ = 1 := by simp
      _ = u.val * u⁻¹.val := by simp
  obtain ⟨ι, ω, hι_sq, hι_star, hω_trace, -⟩ :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  let ιf : 𝔸f E := algebraMap E (𝔸f E) (ι : E)
  let ωf : 𝔸f E := algebraMap E (𝔸f E) (ω : E)
  have hιf_mem : ιf ∈ Ô E := coe_mem_Ô ι
  have hωf_mem : ωf ∈ Ô E := coe_mem_Ô ω
  have hιf_sq : ιf * ιf = -1 := by
    dsimp [ιf]
    rw [← map_mul (algebraMap E (𝔸f E)), ← map_mul (algebraMap (𝓞 E) E), hι_sq, map_neg, map_one,
      map_neg, map_one]
  have hιf_star : star ιf = -ιf := by
    simpa [ιf, star_algebraMap_finAdele, ← coe_star_ringOfIntegers] using
      congrArg (fun z : 𝓞 E ↦ algebraMap E (𝔸f E) z.val) hι_star
  have hωf_trace : ωf + star ωf = 1 := by
    simpa [ωf, star_algebraMap_finAdele, ← coe_star_ringOfIntegers] using
      congrArg (fun z : 𝓞 E ↦ algebraMap E (𝔸f E) z.val) hω_trace
  let Oreal : AddSubgroup (𝔸f E) :=
    { carrier := {x : 𝔸f E | x ∈ Ô E ∧ star x = x}
      add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [star_add, ha.2, hb.2]⟩
      zero_mem' := ⟨zero_mem _, star_zero _⟩
      neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [star_neg, ha.2]⟩ }
  let Oskew : AddSubgroup (𝔸f E) :=
    { carrier := {x : 𝔸f E | x ∈ Ô E ∧ star x = -x}
      add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [star_add, ha.2, hb.2, neg_add]⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [star_neg, ha.2, neg_neg]⟩ }
  let uOreal : AddSubgroup Oreal :=
    { carrier := {x : Oreal | u⁻¹.val * x.val ∈ Ô E}
      add_mem' {a b} ha hb := by
        simpa only [Set.mem_ofPred_eq, AddSubgroup.coe_add, mul_add] using add_mem ha hb
      zero_mem' := by simp [zero_mem]
      neg_mem' {a} ha := by simpa [mul_neg] using neg_mem ha }
  let uOskew : AddSubgroup Oskew :=
    { carrier := {x : Oskew | u⁻¹.val * x.val ∈ Ô E}
      add_mem' {a b} ha hb := by
        simpa only [Set.mem_ofPred_eq, AddSubgroup.coe_add, mul_add] using add_mem ha hb
      zero_mem' := by simp [zero_mem]
      neg_mem' {a} ha := by simpa [mul_neg] using neg_mem ha }
  -- Step 1: `imSkewLattice t ⧸ imSkewUFin t u ≃+ Oskew ⧸ uOskew`.
  let toVec : skewAdjoint (𝓞 E) →+ (InfinitePlace E → ℝ) :=
    AddMonoidHom.comp
      (AddMonoidHom.mk' (fun (s : 𝓞 E) (v : InfinitePlace E) ↦ t v * (Φ v s.val).im)
        (by simp [funext_iff, mul_add]))
      (skewAdjoint (𝓞 E)).subtype
  have h_toVec_inj : Injective toVec := by
    intro s₁ s₂ hs
    have h_sub : toVec (s₁ - s₂) = 0 := by rw [map_sub, hs, sub_self]
    suffices (s₁ - s₂ : skewAdjoint (𝓞 E)) = 0 from sub_eq_zero.1 this
    apply Subtype.ext
    apply RingOfIntegers.ext
    apply (Φ Classical.ofNonempty).injective
    have h_im : ((Φ Classical.ofNonempty) (((s₁ - s₂ : skewAdjoint (𝓞 E)).val : 𝓞 E) : E)).im = 0 := by
      have h0 := congrFun h_sub Classical.ofNonempty
      simpa [toVec, ht Classical.ofNonempty] using h0
    have h_re : ((Φ Classical.ofNonempty) (((s₁ - s₂ : skewAdjoint (𝓞 E)).val : 𝓞 E) : E)).re = 0 := by
      have h_skew := (s₁ - s₂).property
      have hΦ : star (Φ Classical.ofNonempty (((s₁ - s₂ : skewAdjoint (𝓞 E)).val : 𝓞 E) : E)) =
          -Φ Classical.ofNonempty (((s₁ - s₂ : skewAdjoint (𝓞 E)).val : 𝓞 E) : E) := by
        simpa [← map_star_complex, ← coe_star_ringOfIntegers] using
          congrArg (fun z : 𝓞 E ↦ Φ Classical.ofNonempty z.val) h_skew
      have h_eq_re := congrArg Complex.re hΦ
      simp only [Complex.star_def, conj_re, neg_re] at h_eq_re
      linarith
    exact Complex.ext (by simpa using h_re) (by simpa using h_im)
  have h_range_toVec : toVec.range = imSkewLattice t := by
    ext l
    simp [imSkewLattice, toVec]
  let eL : imSkewLattice t ≃+ skewAdjoint (𝓞 E) :=
    (AddEquiv.ofBijective (toVec.codRestrict (imSkewLattice t) fun s ↦ ⟨s.val, s.2, rfl⟩)
      ⟨fun a b h ↦ h_toVec_inj (congrArg Subtype.val h),
       fun ⟨_, s, hs, rfl⟩ ↦ ⟨⟨s, hs⟩, rfl⟩⟩).symm
  have h_eL_sub : (imSkewUFin t u).addSubgroupOf (imSkewLattice t) =
      (skewAdjointDiv u).comap eL.toAddMonoidHom := by
    ext ⟨l, s, hs, rfl⟩
    constructor
    · rintro ⟨s', hs', heq⟩
      have hs_eq : (⟨s, hs⟩ : skewAdjoint (𝓞 E)) = s' := h_toVec_inj heq.symm
      change eL ⟨toVec ⟨s, hs⟩, _⟩ ∈ skewAdjointDiv u
      have he : eL ⟨toVec ⟨s, hs⟩, s, hs, rfl⟩ = ⟨s, hs⟩ := eL.apply_symm_apply ⟨s, hs⟩
      rw [he, hs_eq]
      exact hs'
    · intro hmem
      have he : eL ⟨toVec ⟨s, hs⟩, s, hs, rfl⟩ = ⟨s, hs⟩ := eL.apply_symm_apply ⟨s, hs⟩
      exact ⟨⟨s, hs⟩, by rwa [← he], rfl⟩
  let toOskew : skewAdjoint (𝓞 E) →+ Oskew :=
    { toFun s := ⟨algebraMap E (𝔸f E) (s.val : E), coe_mem_Ô _,
        by simp [star_algebraMap_finAdele, ← coe_star_ringOfIntegers]⟩
      map_zero' := by ext; simp
      map_add' x y := by ext; simp }
  let qMap : skewAdjoint (𝓞 E) →+ Oskew ⧸ uOskew := (QuotientAddGroup.mk' uOskew).comp toOskew
  have hqMap_surj : Surjective qMap := by
    rintro ⟨x⟩
    let a₀ : 𝔸f E := -ιf * x.val
    have ha₀_mem : a₀ ∈ Ô E := mul_mem (neg_mem hιf_mem) x.2.1
    have ha₀_star : star a₀ = a₀ := by
      simp [a₀, star_mul', hιf_star, x.2.2]
    let U : Set (𝔸f E) := {y : 𝔸f E | u⁻¹.val * (y - ωf * a₀) ∈ Ô E}
    have hU_open : IsOpen U := isOpen_Ô.preimage (by fun_prop)
    have hU_nonempty : (ωf * a₀) ∈ U := by simp [U, zero_mem]
    obtain ⟨r, hr⟩ : ∃ r : E, algebraMap E (𝔸f E) r ∈ U :=
      denseRange_algebraMap_finAdele.exists_mem_open hU_open ⟨_, hU_nonempty⟩
    have hr_star : u⁻¹.val * (star (algebraMap E (𝔸f E) r) - star ωf * a₀) ∈ Ô E := by
      have h_conj :
          star (u⁻¹.val * (algebraMap E (𝔸f E) r - ωf * a₀)) =
            u⁻¹.val * (star (algebraMap E (𝔸f E) r) - star ωf * a₀) := by
        rw [star_mul', hu_inv_star, star_sub, star_mul', ha₀_star]
      rw [← h_conj]
      exact star_mem_Ô hr
    have h_sum_mem : u⁻¹.val * (algebraMap E (𝔸f E) (r + star r) - a₀) ∈ Ô E := by
      have h_eq :
          u⁻¹.val * (algebraMap E (𝔸f E) (r + star r) - a₀) =
            u⁻¹.val * (algebraMap E (𝔸f E) r - ωf * a₀) +
              u⁻¹.val * (star (algebraMap E (𝔸f E) r) - star ωf * a₀) := by
        rw [map_add, star_algebraMap_finAdele]
        linear_combination u⁻¹.val * (a₀ * hωf_trace)
      rw [h_eq]
      exact add_mem hr hr_star
    have hz_int : IsIntegral ℤ (r + star r) := by
      rw [← algebraMap_mem_Ô (E := E)]
      have h_diff : algebraMap E (𝔸f E) (r + star r) - a₀ ∈ Ô E := by
        have h_mul_eq :
            u.val * (u⁻¹.val * (algebraMap E (𝔸f E) (r + star r) - a₀)) =
              algebraMap E (𝔸f E) (r + star r) - a₀ := by
          rw [← mul_assoc, u.mul_inv, one_mul]
        rw [← h_mul_eq]
        exact mul_mem hu_mem h_sum_mem
      simpa using add_mem h_diff ha₀_mem
    let z : 𝓞 E := IsIntegralClosure.mk' (𝓞 E) (r + star r) hz_int
    have hz_val : (z : E) = r + star r := IsIntegralClosure.algebraMap_mk' (𝓞 E) (r + star r) hz_int
    have hz_star : star z = z := RingOfIntegers.ext <| by
      rw [coe_star_ringOfIntegers, hz_val, star_add, star_star, add_comm]
    let s : skewAdjoint (𝓞 E) := ⟨ι * z, by
      show star (ι * z) = -(ι * z)
      rw [star_mul, hz_star, hι_star, mul_neg, mul_comm]⟩
    refine ⟨s, QuotientAddGroup.eq.2 ?_⟩
    change u⁻¹.val * (-((toOskew s).val : 𝔸f E) + x.val) ∈ Ô E
    have hx_eq : x.val = ιf * a₀ := by
      calc
        x.val = 1 * x.val := (one_mul _).symm
        _ = (ιf * (-ιf)) * x.val := by rw [mul_neg, hιf_sq, neg_neg]
        _ = ιf * a₀ := by simp [a₀, mul_assoc]
    have h_diff_eq :
        u⁻¹.val * (-((toOskew s).val : 𝔸f E) + x.val) =
          -(ιf * (u⁻¹.val * (algebraMap E (𝔸f E) (r + star r) - a₀))) := by
      have hs_val : ((toOskew s).val : 𝔸f E) = ιf * algebraMap E (𝔸f E) (r + star r) := by
        simp [toOskew, s, ιf, hz_val]
      rw [hs_val, hx_eq]
      ring
    rw [h_diff_eq]
    exact neg_mem (mul_mem hιf_mem h_sum_mem)
  have hqMap_ker : qMap.ker = skewAdjointDiv u := by
    ext s
    simp [qMap, skewAdjointDiv, toOskew, QuotientAddGroup.eq_zero_iff, uOskew]
  have h_step1 :
      Nat.card (imSkewLattice t ⧸ (imSkewUFin t u).addSubgroupOf (imSkewLattice t)) =
        Nat.card (Oskew ⧸ uOskew) := by
    let ψ : imSkewLattice t ⧸ (imSkewUFin t u).addSubgroupOf (imSkewLattice t) →+
        Oskew ⧸ uOskew :=
      QuotientAddGroup.lift _ (qMap.comp eL.toAddMonoidHom) fun x hx ↦ by
        rw [h_eL_sub] at hx
        rw [← hqMap_ker] at hx
        exact AddMonoidHom.mem_ker.1 hx
    have hψ_bij : Bijective ψ := by
      refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
        refine QuotientAddGroup.eq.2 ?_
        rw [h_eL_sub]
        change -a + b ∈ (skewAdjointDiv u).comap eL.toAddMonoidHom
        rw [AddSubgroup.mem_comap, ← hqMap_ker, AddMonoidHom.mem_ker, map_add, map_neg, map_add,
          map_neg]
        change qMap (eL.toAddMonoidHom a) = qMap (eL.toAddMonoidHom b) at hab
        rw [hab, neg_add_cancel]
      · obtain ⟨s, rfl⟩ := hqMap_surj y
        exact ⟨QuotientAddGroup.mk (eL.symm s), by simp [ψ]⟩
    exact Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
  -- Step 2: `Oreal ⧸ uOreal ≃+ Oskew ⧸ uOskew` via multiplication by `ιf`.
  let eRealSkew : Oreal ≃+ Oskew :=
    { toFun x := ⟨ιf * x.val, mul_mem hιf_mem x.2.1,
        by rw [star_mul', hιf_star, x.2.2, neg_mul, mul_comm]⟩
      invFun y := ⟨-ιf * y.val, mul_mem (neg_mem hιf_mem) y.2.1,
        by rw [star_mul', star_neg, hιf_star, neg_neg, y.2.2]; ring⟩
      left_inv x := by ext; simp [← mul_assoc, hιf_sq]
      right_inv y := by ext; simp [← mul_assoc, hιf_sq]
      map_add' x y := by ext; simp [mul_add] }
  have h_eRealSkew_sub : ∀ x : Oreal, x ∈ uOreal ↔ eRealSkew x ∈ uOskew := by
    intro x
    constructor
    · intro hx
      change u⁻¹.val * (ιf * x.val) ∈ Ô E
      rw [mul_left_comm]
      exact mul_mem hιf_mem hx
    · intro hy
      change u⁻¹.val * (ιf * x.val) ∈ Ô E at hy
      have h_eq : u⁻¹.val * x.val = -ιf * (u⁻¹.val * (ιf * x.val)) := by
        calc
          u⁻¹.val * x.val = -(ιf * ιf) * (u⁻¹.val * x.val) := by rw [hιf_sq, neg_neg, one_mul]
          _ = -ιf * (u⁻¹.val * (ιf * x.val)) := by ring
      change u⁻¹.val * x.val ∈ Ô E
      rw [h_eq]
      exact mul_mem (neg_mem hιf_mem) hy
  have h_step2 : Nat.card (Oskew ⧸ uOskew) = Nat.card (Oreal ⧸ uOreal) := by
    let ψ : Oreal ⧸ uOreal →+ Oskew ⧸ uOskew :=
      QuotientAddGroup.lift _ ((QuotientAddGroup.mk' uOskew).comp eRealSkew.toAddMonoidHom)
        fun x hx ↦ (QuotientAddGroup.eq_zero_iff _).2 ((h_eRealSkew_sub x).1 hx)
    have hψ_bij : Bijective ψ := by
      refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
        refine QuotientAddGroup.eq.2 ?_
        rw [h_eRealSkew_sub, map_add, map_neg]
        exact QuotientAddGroup.eq.1 hab
      · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact ⟨QuotientAddGroup.mk (eRealSkew.symm y), by simp [ψ]⟩
    exact (Nat.card_congr (Equiv.ofBijective ψ hψ_bij)).symm
  -- Step 3: `Oreal × Oreal ≃+ Ô E` matching `uOreal × uOreal` with `Ideal.span {u}`.
  let uO : Ô E := ⟨u.val, hu_mem⟩
  let eSplit : Oreal × Oreal ≃+ Ô E :=
    { toFun p := ⟨p.1.val + ιf * ωf * p.2.val,
        add_mem p.1.2.1 (mul_mem (mul_mem hιf_mem hωf_mem) p.2.2.1)⟩
      invFun z :=
        let b : 𝔸f E := -ιf * (z.val - star z.val)
        have hb_mem : b ∈ Ô E := mul_mem (neg_mem hιf_mem) (sub_mem z.2 (star_mem_Ô z.2))
        have hb_star : star b = b := by
          rw [star_mul', star_neg, hιf_star, neg_neg, star_sub, star_star]
          ring
        let a : 𝔸f E := z.val - ιf * ωf * b
        have ha_mem : a ∈ Ô E := sub_mem z.2 (mul_mem (mul_mem hιf_mem hωf_mem) hb_mem)
        have ha_star : star a = a := by
          have hιb : ιf * b = z.val - star z.val := by
            simp [b, ← mul_assoc, hιf_sq]
          rw [star_sub, star_mul', star_mul', hιf_star, hb_star]
          linear_combination hιb + ιf * b * hωf_trace
        (⟨a, ha_mem, ha_star⟩, ⟨b, hb_mem, hb_star⟩)
      left_inv p := by
        obtain ⟨x, y⟩ := p
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · have hz : x.val + ιf * ωf * y.val - star (x.val + ιf * ωf * y.val) = ιf * y.val := by
            rw [star_add, star_mul', star_mul', hιf_star, x.2.2, y.2.2]
            linear_combination ιf * y.val * hωf_trace
          change x.val + ιf * ωf * y.val -
              ιf * ωf * (-ιf * (x.val + ιf * ωf * y.val - star (x.val + ιf * ωf * y.val))) = x.val
          rw [hz]
          have hy' : -ιf * (ιf * y.val) = y.val := by
            rw [← mul_assoc, neg_mul, hιf_sq, neg_neg, one_mul]
          rw [hy']
          ring
        · have hz : x.val + ιf * ωf * y.val - star (x.val + ιf * ωf * y.val) = ιf * y.val := by
            rw [star_add, star_mul', star_mul', hιf_star, x.2.2, y.2.2]
            linear_combination ιf * y.val * hωf_trace
          change -ιf * (x.val + ιf * ωf * y.val - star (x.val + ιf * ωf * y.val)) = y.val
          rw [hz]
          linear_combination -y.val * hιf_sq
      right_inv z := by
        refine Subtype.ext ?_
        simp
      map_add' p q := by
        ext
        simp [mul_add]
        ring }
  have h_span_iff (z : Ô E) : z ∈ (Ideal.span {uO}).toAddSubgroup ↔ u⁻¹.val * z.val ∈ Ô E := by
    rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨r, hr⟩
      have hru : r.val * u.val = z.val := congrArg Subtype.val hr
      have h_eq : u⁻¹.val * z.val = r.val := by
        rw [← hru, mul_left_comm, u.inv_mul, mul_one]
      rw [h_eq]
      exact r.2
    · intro hz
      refine ⟨⟨u⁻¹.val * z.val, hz⟩, Subtype.ext ?_⟩
      change (u⁻¹.val * z.val) * u.val = z.val
      rw [mul_assoc, mul_comm z.val, ← mul_assoc, u.inv_mul, one_mul]
  have h_eSplit_sub : ∀ p : Oreal × Oreal,
      p ∈ uOreal.prod uOreal ↔ eSplit p ∈ (Ideal.span {uO}).toAddSubgroup := by
    intro p
    rw [h_span_iff, AddSubgroup.mem_prod]
    constructor
    · rintro ⟨hx, hy⟩
      change u⁻¹.val * (p.1.val + ιf * ωf * p.2.val) ∈ Ô E
      rw [mul_add, mul_left_comm u⁻¹.val (ιf * ωf)]
      exact add_mem hx (mul_mem (mul_mem hιf_mem hωf_mem) hy)
    · intro hz
      change u⁻¹.val * (eSplit p).val ∈ Ô E at hz
      have h_symm := eSplit.symm_apply_apply p
      have hp1 : p.1 = (eSplit.symm (eSplit p)).1 := congrArg Prod.fst h_symm.symm
      have hp2 : p.2 = (eSplit.symm (eSplit p)).2 := congrArg Prod.snd h_symm.symm
      set z : Ô E := eSplit p
      have hz_star : u⁻¹.val * star z.val ∈ Ô E := by
        rw [← hu_inv_star, ← star_mul']
        exact star_mem_Ô hz
      have hy_mem : u⁻¹.val * (eSplit.symm z).2.val ∈ Ô E := by
        change u⁻¹.val * (-ιf * (z.val - star z.val)) ∈ Ô E
        rw [mul_left_comm, mul_sub]
        exact mul_mem (neg_mem hιf_mem) (sub_mem hz hz_star)
      have hx_mem : u⁻¹.val * (eSplit.symm z).1.val ∈ Ô E := by
        change u⁻¹.val * (z.val - ιf * ωf * (eSplit.symm z).2.val) ∈ Ô E
        rw [mul_sub, mul_left_comm u⁻¹.val (ιf * ωf)]
        exact sub_mem hz (mul_mem (mul_mem hιf_mem hωf_mem) hy_mem)
      exact ⟨by rwa [hp1], by rwa [hp2]⟩
  have h_step3 :
      Nat.card (Ô E ⧸ Ideal.span {uO}) = Nat.card (Oreal ⧸ uOreal) ^ 2 := by
    let ψ : Oreal × Oreal →+ (Oreal ⧸ uOreal) × (Oreal ⧸ uOreal) :=
      { toFun p := (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2)
        map_zero' := by simp
        map_add' p q := by simp }
    let π₁ : (Oreal × Oreal) ⧸ uOreal.prod uOreal →+ (Oreal ⧸ uOreal) × (Oreal ⧸ uOreal) :=
      QuotientAddGroup.lift _ ψ fun p hp ↦ by
        rw [AddSubgroup.mem_prod] at hp
        exact Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 hp.1)
          ((QuotientAddGroup.eq_zero_iff _).2 hp.2)
    have hπ₁_bij : Bijective π₁ := by
      refine ⟨fun a b hab ↦ ?_, fun ⟨y₁, y₂⟩ ↦ ?_⟩
      · obtain ⟨⟨a₁, a₂⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨⟨b₁, b₂⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
        refine QuotientAddGroup.eq.2 (AddSubgroup.mem_prod.2 ⟨?_, ?_⟩)
        · exact QuotientAddGroup.eq.1 (congrArg Prod.fst hab)
        · exact QuotientAddGroup.eq.1 (congrArg Prod.snd hab)
      · obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective y₁
        obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective y₂
        exact ⟨QuotientAddGroup.mk (x₁, x₂), rfl⟩
    let π₂ : (Oreal × Oreal) ⧸ uOreal.prod uOreal →+ Ô E ⧸ (Ideal.span {uO}).toAddSubgroup :=
      QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp eSplit.toAddMonoidHom) fun p hp ↦
        (QuotientAddGroup.eq_zero_iff _).2 ((h_eSplit_sub p).1 hp)
    have hπ₂_bij : Bijective π₂ := by
      refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
        refine QuotientAddGroup.eq.2 ?_
        rw [h_eSplit_sub, map_add, map_neg]
        exact QuotientAddGroup.eq.1 hab
      · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact ⟨QuotientAddGroup.mk (eSplit.symm y), by simp [π₂]⟩
    calc
      Nat.card (Ô E ⧸ Ideal.span {uO})
        = Nat.card ((Oreal × Oreal) ⧸ uOreal.prod uOreal) :=
            (Nat.card_congr (Equiv.ofBijective π₂ hπ₂_bij)).symm
      _ = Nat.card ((Oreal ⧸ uOreal) × (Oreal ⧸ uOreal)) :=
            Nat.card_congr (Equiv.ofBijective π₁ hπ₁_bij)
      _ = Nat.card (Oreal ⧸ uOreal) ^ 2 := by rw [Nat.card_prod, sq]
  calc
    (Nat.card (imSkewLattice t ⧸ (imSkewUFin t u).addSubgroupOf (imSkewLattice t)) : ℝ) ^ 2
      = (Nat.card (Oreal ⧸ uOreal) : ℝ) ^ 2 := by rw [h_step1, h_step2]
    _ = ((Nat.card (Oreal ⧸ uOreal) ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    _ = (Nat.card (Ô E ⧸ Ideal.span {uO}) : ℝ) := by rw [h_step3]
    _ = genIndex u.val := (genIndex_eq_card isOpen_Ô isCompact_Ô hu_mem u.isUnit).symm

/-- Fundamental domain for `imSkewUFin t u`, scaling the covolume by `√(genIndex u.val)`. -/
private lemma exists_fundamental_domain_imSkewUFin
    (t : InfinitePlace E → ℝ) (ht : ∀ v : InfinitePlace E, t v ≠ 0)
    (u : (𝔸f E)ˣ) (hu_mem : u.val ∈ Ô E) (hu_star : star u.val = u.val) :
    ∃ F : Set (InfinitePlace E → ℝ),
      MeasurableSet F ∧
      volume.real F =
        √(genIndex u.val) * ((∏ v : InfinitePlace E, |t v|) * √√|NumberField.discr E|) ∧
      ∀ x : InfinitePlace E → ℝ, ∃! l : imSkewUFin t u, l.val + x ∈ F := by
  classical
  let M : AddSubgroup (InfinitePlace E → ℝ) := imSkewLattice t
  let L : AddSubgroup (InfinitePlace E → ℝ) := imSkewUFin t u
  have hLM : L ≤ M := imSkewUFin_le_imSkewLattice t u
  let Q := M ⧸ L.addSubgroupOf M
  have h_sq : (Nat.card Q : ℝ) ^ 2 = genIndex u.val :=
    imSkewLattice_quot_card_sq t ht u hu_mem hu_star
  have h_pos : (0 : ℝ) < genIndex u.val := genIndex_pos u
  have h_card_ne : Nat.card Q ≠ 0 := by
    intro h0
    simp [h0] at h_sq
    exact h_pos.ne' h_sq.symm
  have : Finite Q := Nat.finite_of_card_ne_zero h_card_ne
  cases nonempty_fintype Q
  have h_card_real : (Nat.card Q : ℝ) = √(genIndex u.val) := by
    rw [← h_sq, Real.sqrt_sq (Nat.cast_nonneg _)]
  obtain ⟨F₀, hF₀_meas, hF₀_vol, hF₀_fund⟩ := exists_fundamental_domain_im_skew t ht
  let F : Set (InfinitePlace E → ℝ) := ⋃ q : Q, (-q.out.val) +ᵥ F₀
  refine ⟨F, MeasurableSet.iUnion fun q ↦ hF₀_meas.const_vadd _, ?_, fun x ↦ ?_⟩
  · have h_disj : Pairwise (Disjoint on fun q : Q ↦ (-q.out.val) +ᵥ F₀) := by
      intro q₁ q₂ hne
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      rintro y ⟨y₁, hy₁, hy₁_eq⟩ ⟨y₂, hy₂, hy₂_eq⟩
      have hy₁' : q₁.out.val + y ∈ F₀ := by
        have h_eq : q₁.out.val + y = y₁ := by
          have := hy₁_eq
          dsimp at this
          linear_combination -this
        rwa [h_eq]
      have hy₂' : q₂.out.val + y ∈ F₀ := by
        have h_eq : q₂.out.val + y = y₂ := by
          have := hy₂_eq
          dsimp at this
          linear_combination -this
        rwa [h_eq]
      have h_out : q₁.out = q₂.out := (hF₀_fund y).unique hy₁' hy₂'
      exact hne (by rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂, h_out])
    have h_vol : volume F = ∑ q : Q, volume ((-q.out.val) +ᵥ F₀) :=
      (measure_iUnion h_disj fun q ↦ hF₀_meas.const_vadd _).trans (tsum_fintype _)
    have h_eq_vol : volume F = (Nat.card Q : ℝ≥0∞) * volume F₀ := by
      simp_rw [h_vol, measure_vadd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]
    rw [measureReal_def, h_eq_vol, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def,
      hF₀_vol, h_card_real]
  · obtain ⟨m₀, hm₀, hm₀_uniq⟩ := hF₀_fund x
    let q₀ : Q := QuotientAddGroup.mk m₀
    have hl₀_mem : m₀.val - q₀.out.val ∈ L := by
      have h_eq : QuotientAddGroup.mk q₀.out = QuotientAddGroup.mk m₀ := QuotientAddGroup.out_eq' q₀
      have h_sub : -q₀.out + m₀ ∈ L.addSubgroupOf M := QuotientAddGroup.eq.1 h_eq
      change (-q₀.out + m₀).val ∈ L at h_sub
      simpa [sub_eq_add_neg, add_comm] using h_sub
    let l₀ : L := ⟨m₀.val - q₀.out.val, hl₀_mem⟩
    refine ⟨l₀, ?_, ?_⟩
    · refine Set.mem_iUnion.2 ⟨q₀, m₀.val + x, hm₀, ?_⟩
      change (-q₀.out.val) + (m₀.val + x) = l₀.val + x
      simp [l₀]
      abel
    · rintro l hl
      obtain ⟨q, y, hy₀, hy_eq⟩ := Set.mem_iUnion.1 hl
      have hy_m : (q.out + ⟨l.val, hLM l.2⟩).val + x ∈ F₀ := by
        have h_eq : (q.out + ⟨l.val, hLM l.2⟩).val + x = y := by
          have := hy_eq
          dsimp at this
          change q.out.val + l.val + x = y
          linear_combination -this
        rwa [h_eq]
      have hm_eq : q.out + ⟨l.val, hLM l.2⟩ = m₀ := hm₀_uniq _ hy_m
      have hq_eq : q = q₀ := by
        have h_mk := congrArg (QuotientAddGroup.mk (s := L.addSubgroupOf M)) hm_eq
        have hl_zero : (QuotientAddGroup.mk ⟨l.val, hLM l.2⟩ : Q) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).2 l.2
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', hl_zero, add_zero] at h_mk
        exact h_mk
      subst hq_eq
      ext v
      have h_val := congrArg (fun z : M ↦ z.val v) hm_eq
      change q₀.out.val v + l.val v = m₀.val v at h_val
      change l.val v = m₀.val v - q₀.out.val v
      linarith

/-- Let `E` contain a primitive 5040th root of unity. If right multiplication by
`classUnipotentToInf c γ v` adds its `(e_a, e*_a)` entry to that of every `x` in `besselU`, then
`imRowCoords (classUnipotentToInf c γ) a` lies in `imSkewUFin` at `S.uFin ^ (2 * (ϱ - a))`. -/
lemma rowCoords_snd_mem_imSkewLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c)
    (v : InfinitePlace E)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    imRowCoords (classUnipotentToInf c γ) a ∈
      imSkewUFin (fun w : InfinitePlace E ↦ S.M / S.frameScaleSq w a)
        (S.uFin ^ (2 * (𝔰.ϱ - a.val))) := by
  let s_raw : E :=
    (S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)
  have hs_int : S.uFin⁻¹.val ^ (2 * (𝔰.ϱ - a.val)) * algebraMap E (𝔸f E) s_raw ∈ Ô E :=
    isIntegral_inv_mul_apply_eStar γ a
  have hs_Ô : IsIntegral ℤ s_raw := by
    rw [← algebraMap_mem_Ô (E := E)]
    have h_mul_eq :
        S.uFin.val ^ (2 * (𝔰.ϱ - a.val)) *
            (S.uFin⁻¹.val ^ (2 * (𝔰.ϱ - a.val)) * algebraMap E (𝔸f E) s_raw) =
          algebraMap E (𝔸f E) s_raw := by
      rw [← mul_assoc, ← mul_pow, S.uFin.mul_inv, one_pow, one_mul]
    rw [← h_mul_eq]
    exact mul_mem (pow_mem S.uFin_mem _) hs_int
  let s₀ : 𝓞 E := IsIntegralClosure.mk' (𝓞 E) s_raw hs_Ô
  have hs₀_coe : (s₀ : E) = s_raw := IsIntegralClosure.algebraMap_mk' (𝓞 E) s_raw hs_Ô
  refine ⟨⟨s₀, ?_⟩, ?_, ?_⟩
  · apply RingOfIntegers.ext
    simpa [hs₀_coe, s_raw] using star_inv_mul_apply_eStar_eq_neg γ v a h_add
  · change (S.uFin ^ (2 * (𝔰.ϱ - a.val)))⁻¹.val * algebraMap E (𝔸f E) (s₀ : E) ∈ Ô E
    rw [hs₀_coe, ← inv_pow, Units.val_pow_eq_pow_val]
    exact hs_int
  · have hM : (S.M : ℝ) ≠ 0 := by simp [Nat.Prime.ne_zero]
    simp [hs₀_coe, s_raw, pow_mul', funext_iff, imRowCoords, coe_classUnipotentToInf_apply,
      basisScale, field, -Nat.cast_mul, -ofReal_div]

/-- Let `E` contain a primitive 5040th root of unity. Any vector in
`imSkewUFin (fun v ↦ S.M / S.frameScaleSq v a) (S.uFin ^ (2 * (ϱ - a)))` is realized as
`imRowCoords` of some `γ ∈ S.classUnipotent c` whose other `rowCoords` vanish. -/
lemma exists_rowCoords_snd_eq (c : S.Classes) (a : Fin 𝔰.ϱ) {l : InfinitePlace E → ℝ}
    (hl : l ∈ imSkewUFin (fun v : InfinitePlace E ↦ S.M / S.frameScaleSq v a)
      (S.uFin ^ (2 * (𝔰.ϱ - a.val)))) :
    ∃ γ : S.classUnipotent c,
      imRowCoords (classUnipotentToInf c γ) a = l ∧
      freeRowCoords (classUnipotentToInf c γ) = 0 ∧
      ∀ d : Fin 𝔰.ϱ, d ≠ a → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨s, hs_div, hsl⟩ := hl
  have hs_uFin : S.uFin⁻¹.val ^ (2 * (𝔰.ϱ - a.val)) * algebraMap E (𝔸f E) (s.val : E) ∈ Ô E := by
    simpa [skewAdjointDiv, inv_pow, Units.val_pow_eq_pow_val] using hs_div
  obtain ⟨γ, hγ⟩ :=
    exists_eichler_classUnipotent c a (l := 0) (by simp) (by simp) s hs_uFin
  refine ⟨γ, ?_, ?_, fun d hd ↦ ?_⟩
  · simp [pow_mul', funext_iff, mul_assoc, ← hsl, imRowCoords, coe_classUnipotentToInf_apply,
      basisScale, field, hγ, -ofReal_div]
  · funext d j v
    by_cases hd : d = a
    · subst hd
      simp [freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry,
        coe_isFreeEntry_ne_eStar, hγ]
    · simp [freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ, hd]
  · simp [funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd]

end Lattices

open scoped Classical in
/-- Let `S` be admissible and `c` a class, with finite adelic representative h_c. The group
`S.classUnipotent c` consists of the rational unipotent `γ` with h_c⁻¹ γ h_c in the principal
congruence subgroup of level `S.M`; let `Γ` be its image in the real unipotent group 𝖴_∞. In the
basis e₁, …, e_ϱ, middle block, e*₁, …, e*_ϱ, the map `rowCoords` sends a point of 𝖴_∞ to the free
entries of each row e_a and the imaginary parts of the entries at (e_a, e*_a), at all infinite
places. There are measurable sets `F a` and `F' a` such that each coset `u Γ` has exactly one point
with coordinates in the box over them. The product of the volumes of all `F a` and `F' a` is the
explicit number `S.unipotentCovolume`, which does not depend on `c`. -/
lemma exists_box_existsUnique_rowCoords_mem [HasPrimitiveRoot5040 E]
    (c : S.Classes) :
    ∃ (F : ∀ a : Fin 𝔰.ϱ, Set ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ))
      (F' : Fin 𝔰.ϱ → Set (InfinitePlace E → ℝ)),
      (∀ a : Fin 𝔰.ϱ, MeasurableSet (F a)) ∧
      (∀ a : Fin 𝔰.ϱ, MeasurableSet (F' a)) ∧
      (∏ a : Fin 𝔰.ϱ, volume.real (F a)) * ∏ a : Fin 𝔰.ϱ, volume.real (F' a) = S.unipotentCovolume ∧
      ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        ∃! γ : (classUnipotentToInf c).range,
          rowCoords (u * γ.val) ∈ Set.univ.pi F ×ˢ Set.univ.pi F' := by
  -- The group translates the coordinates by explicit lattices, in a triangular way. So
  -- `existsUnique_mul_mem_box` applies to fundamental domains of these lattices.
  choose F hF_meas hF_vol hF_fund using exists_fundamental_domain_freeLattice c
  have hF'_ex : ∀ a : Fin 𝔰.ϱ,
      ∃ F' : Set (InfinitePlace E → ℝ),
        MeasurableSet F' ∧
        volume.real F' = (genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) *
          ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) * √√|NumberField.discr E|) ∧
        ∀ x : InfinitePlace E → ℝ,
          ∃! l : imSkewUFin (fun v : InfinitePlace E ↦ S.M / S.frameScaleSq v a)
            (S.uFin ^ (2 * (𝔰.ϱ - a.val))), l.val + x ∈ F' := by
    intro a
    obtain ⟨F', hF'_meas, hF'_vol, hF'_fund⟩ := exists_fundamental_domain_imSkewUFin
      (fun v ↦ S.M / S.frameScaleSq v a) (by simp [Nat.Prime.ne_zero])
      (S.uFin ^ (2 * (𝔰.ϱ - a.val))) (pow_mem S.uFin_mem _)
      (by rw [Units.val_pow_eq_pow_val, star_pow, S.star_uFin])
    refine ⟨F', hF'_meas, ?_, hF'_fund⟩
    have h_sqrt : √(genIndex (S.uFin ^ (2 * (𝔰.ϱ - a.val))).val) =
        (genIndex S.uFin.val : ℝ) ^ (𝔰.ϱ - a.val) := by
      rw [Units.val_pow_eq_pow_val, map_pow, mul_comm 2, pow_mul,
        Real.sqrt_sq (pow_nonneg (genIndex_pos S.uFin).le _)]
    rwa [h_sqrt] at hF'_vol
  choose F' hF'_meas hF'_vol hF'_fund using hF'_ex
  refine ⟨F, F', hF_meas, hF'_meas, ?_, fun u ↦ ?_⟩
  · simp only [hF_vol, hF'_vol, unipotentCovolume_eq_prod]
  -- The coordinates as one family: `inl a` for the free entries of the row e_a, `inr a` for the
  -- imaginary parts. The type names the additive group in which each coordinate lies.
  let coord (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) : ∀ i : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (Sum.elim (fun a ↦ .of ({j // IsFreeEntry (a, j)} → InfinitePlace E → ℂ))
        (fun _ ↦ .of (InfinitePlace E → ℝ)) i : AddGrpCat) :=
    Sum.rec (freeRowCoords u) (imRowCoords u)
  have h_coord_inj : coord.Injective := fun _ _ h ↦
    rowCoords_injective (Prod.ext (funext (congrFun h <| inl ·)) (funext (congrFun h <| inr ·)))
  have h_coord_one_inl (d : Fin 𝔰.ϱ) : coord 1 (inl d) = 0 :=
    congrFun (congrArg Prod.fst rowCoords_one) d
  have h_coord_one_inr (d : Fin 𝔰.ϱ) : coord 1 (inr d) = 0 :=
    congrFun (congrArg Prod.snd rowCoords_one) d
  -- The last rows come first; in one row the free entries come before the imaginary part.
  let deg : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → ℕ := Sum.elim (fun a ↦ 2 * a.rev) fun a ↦ 2 * a.rev + 1
  -- What the vanishing of the coordinates of lower degree means, row by row.
  have h_low_inl {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inl a) → coord x i = coord 1 i) :
      (∀ d, a < d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  have h_low_inr {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inr a) → coord x i = coord 1 i) :
      (∀ d, a ≤ d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  refine (existsUnique_congr fun _ ↦ Sum.forall).1
    (existsUnique_mul_mem_box deg coord h_coord_inj (classUnipotentToInf c).range
      (Sum.rec (freeLattice c)
        fun a ↦ (imSkewUFin (fun v ↦ S.M / S.frameScaleSq v a)
          (S.uFin ^ (2 * (𝔰.ϱ - a.val)))).toAddSubmonoid)
      (Sum.rec F F') (Sum.rec hF_fund hF'_fund) ?attained ?in_lattice ?translates u)
  case translates =>
    rintro γ (a | a) h_low x
    · obtain ⟨h_free, h_im⟩ := h_low_inl h_low
      exact rowCoords_mul_fst x h_free h_im
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact funext fun v ↦ congrArg im (mul_apply_eStar_of_rowCoords h_free h_im v (x v))
  case in_lattice =>
    rintro ⟨_, γ, rfl⟩ (a | a) h_low
    · exact rowCoords_fst_mem_freeLattice c a γ
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact rowCoords_snd_mem_imSkewLattice c a γ Classical.ofNonempty
        (mul_apply_eStar_of_rowCoords h_free h_im _)
  case attained =>
    rintro (a | a) l hl
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_fst_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne h_deg
      · exact (h_free d (by grind)).trans (h_coord_one_inl d).symm
      · exact (h_im d (by grind)).trans (h_coord_one_inr d).symm
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_snd_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne -
      · exact (congrFun h_free d).trans (h_coord_one_inl d).symm
      · exact (h_im d fun hd ↦ h_ne (congrArg inr hd)).trans (h_coord_one_inr d).symm

end Coordinates

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. For every class `c`
and archimedean point `y`, the integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real
unipotent group 𝖴_∞, for the product of the Haar measures `New.Shape.besselHaar`, is the number
`S.unipotentCovolume`, which depends neither on `c` nor on `y`.

A case of the covolume computation for Heisenberg radicals, with a fixed product Haar measure in
place of Tate's self-dual measures. -/
lemma lintegral_classCutoff_eq_unipotentCovolume {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} (S : Filling E 𝔰) (c : S.Classes) [S.IsAdmissible]
    (y : InfinitePlace E → 𝔰.G₁) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      .ofReal S.unipotentCovolume := by
  classical
  -- The integral is the measure of a box that meets each coset of `S.classUnipotent c` once.
  obtain ⟨F, F', hF_meas, hF'_meas, h_vol, h_unique⟩ := exists_box_existsUnique_rowCoords_mem c
  have h_box : MeasurableSet (Set.univ.pi F ×ˢ Set.univ.pi F') :=
    (MeasurableSet.univ_pi hF_meas).prod (.univ_pi hF'_meas)
  have h_real : ((∏ a, volume (F a)) * ∏ a, volume (F' a)).toReal = S.unipotentCovolume := by
    simp [← h_vol, measureReal_def]
  rw [lintegral_classCutoff_eq_measure c y (measurePreserving_rowCoords.measurable h_box) h_unique,
    measurePreserving_rowCoords.measure_preimage h_box.nullMeasurableSet, Measure.prod_prod,
    volume_pi_pi, volume_pi_pi, ← h_real, ofReal_toReal]
  -- An infinite measure would have real value 0, but `S.unipotentCovolume` is positive.
  exact fun h_top ↦ S.unipotentCovolume_pos.ne (by simpa [h_top] using h_real)

end New.Tower.Filling

end UnipotentCovolume
