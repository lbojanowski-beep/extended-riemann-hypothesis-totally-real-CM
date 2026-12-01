module

public import New.UpperBound.Objects.RowChain
import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic

/-!
# Orders of block triangular groups and Gram forms of chains in triangles

The group `New.parabolic (New.blockNumber j)` consists of the invertible block upper triangular
matrices whose diagonal blocks are one copy of `N` and `j` copies of `T`. Its order is
`#GL N R * (#GL T R) ^ j` times a power of `#R` whose exponent does not depend on the commutative
ring `R`.

The abstract triangle of inner product spaces and Gram forms of weighted chains are thin wrappers
over `TauCeti.Analysis.InnerProductSpace.ArrowTriangle`.
-/

@[expose] public section

/-! ## Order of a group of block triangular matrices -/

namespace New.General
open New

open Matrix Fintype

variable {N T : Type}

/-- A matrix indexed by `BlockIndex N T (j + 1) = BlockIndex N T j ⊕ T`, the union of `N` and
`j + 1` copies of `T`, is block upper triangular for the numbering `blockNumber` of the blocks
exactly when its upper left corner is block upper triangular and its lower left corner vanishes. -/
lemma blockTriangular_fromBlocks_blockNumber_succ_iff {R : Type*} [Zero R] {j : ℕ}
    {A : Matrix (BlockIndex N T j) (BlockIndex N T j) R} {B : Matrix (BlockIndex N T j) T R}
    {C : Matrix T (BlockIndex N T j) R} {D : Matrix T T R} :
    (fromBlocks A B C D).BlockTriangular (blockNumber (R := N) (T := T) (j + 1)) ↔
      A.BlockTriangular (blockNumber (R := N) (T := T) j) ∧ C = 0 := by
  refine ⟨fun h ↦ ⟨fun a b hlt ↦ h (i := .inl a) (j := .inl b) (by simpa [blockNumber] using hlt),
    Matrix.ext fun a b ↦ h (i := .inr a) (j := .inl b) (by simp [blockNumber])⟩, ?_⟩
  rintro ⟨hA, rfl⟩ (a | a) (b | b) hlt
  · exact hA (by simpa [blockNumber] using hlt)
  · simp [blockNumber, ← Fin.top_eq_last] at hlt
  · simp
  · simp [blockNumber] at hlt

variable (N T) [Fintype N] [Fintype T] [DecidableEq T] [DecidableEq N]

/-- An invertible block upper triangular matrix with blocks `N` and `j + 1` copies of `T` is a
triple: such a matrix with `j` copies of `T`, an arbitrary upper right block and an invertible last
diagonal block. Hence the orders multiply. -/
lemma card_parabolic_blockNumber_succ (R : Type*) [CommRing R] (j : ℕ) :
    Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) (j + 1))) =
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) *
        (Nat.card (Matrix (BlockIndex N T j) T R) * Nat.card (GL T R)) := by
  let P (k : ℕ) : Subgroup (GL (BlockIndex N T k) R) := parabolic (blockNumber k)
  let mat (u : P (j + 1)) : Matrix (BlockIndex N T j ⊕ T) (BlockIndex N T j ⊕ T) R :=
    (u : GL (BlockIndex N T (j + 1)) R).val
  have h_corners (u : P (j + 1)) :
      (mat u).toBlocks₁₁.BlockTriangular (blockNumber j) ∧ (mat u).toBlocks₂₁ = 0 := by
    rw [← blockTriangular_fromBlocks_blockNumber_succ_iff, fromBlocks_toBlocks]
    exact u.property
  have h_blocks (u : P (j + 1)) :
      fromBlocks (mat u).toBlocks₁₁ (mat u).toBlocks₁₂ 0 (mat u).toBlocks₂₂ = mat u := by
    rw [← (h_corners u).right, fromBlocks_toBlocks]
  have h_unit (u : P (j + 1)) : IsUnit (mat u).toBlocks₁₁ ∧ IsUnit (mat u).toBlocks₂₂ := by
    rw [← isUnit_fromBlocks_zero₂₁, h_blocks]
    exact Units.isUnit _
  let e : P (j + 1) ≃ P j × Matrix (BlockIndex N T j) T R × GL T R :=
    { toFun u :=
        (⟨(h_unit u).left.unit, (h_corners u).left⟩, (mat u).toBlocks₁₂, (h_unit u).right.unit)
      invFun := fun (x, y, z) ↦
        ⟨(isUnit_fromBlocks_zero₂₁ (B := y).mpr ⟨x.val.isUnit, z.isUnit⟩).unit,
          blockTriangular_fromBlocks_blockNumber_succ_iff.mpr ⟨x.property, rfl⟩⟩
      left_inv u := Subtype.ext (Units.ext (h_blocks u))
      right_inv := fun (x, y, z) ↦
        Prod.ext (Subtype.ext (Units.ext rfl)) (Prod.ext rfl (Units.ext rfl)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]

/-- The group `parabolic (blockNumber j)` of invertible block upper triangular matrices with one
diagonal block indexed by `N` and `j` diagonal blocks indexed by `T` has order
`#GL N R * (#GL T R) ^ j * #R ^ k`, with `k` independent of the commutative ring `R`. -/
lemma exists_card_parabolic_blockNumber_eq.{u} (j : ℕ) :
    ∃ k : ℕ, ∀ (R : Type u) [CommRing R],
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) =
        Nat.card (GL N R) * Nat.card (GL T R) ^ j * Nat.card R ^ k := by
  induction j with
  | zero =>
    refine ⟨0, fun R _ ↦ ?_⟩
    have h_top : parabolic (R := R) (blockNumber (R := N) (T := T) 0) = (⊤ : Subgroup (GL N R)) :=
      eq_top_iff.mpr fun g _ a b hlt ↦ by simp [blockNumber] at hlt
    rw [h_top, pow_zero, pow_zero, mul_one, mul_one]
    exact Subgroup.card_top
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + card (BlockIndex N T j) * card T, fun R _ ↦ ?_⟩
    have h_matrix : Nat.card (Matrix (BlockIndex N T j) T R) =
        Nat.card R ^ (card (BlockIndex N T j) * card T) := by
      simp [Matrix, Nat.card_fun, ← pow_mul, mul_comm]
    rw [card_parabolic_blockNumber_succ, hk, h_matrix]
    ring

end New.General

/-! ## Triangles of arrows: injectivity and Gram forms of chains -/

section TriangleNorms

open ComplexInnerProductSpace Finset Module ComplexConjugate

namespace New.General.Exchange
open New New.Exchange

variable {I V : Type}
  {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
  [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (m : ℕ) (w : I → ℕ → ℕ) (M : (I → ℂ) → (I → ℝ) → Prop) (L : ℕ → ℕ → I → ℝ)
  (a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1))
  (d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n) (j : ∀ i : ℕ, V →ₗᵢ[ℂ] F i 0)

/-- The square at `(i, n)` commutes up to `β`: on `F i (n + 1)`, `w t n` times `a ∘ d` equals
`w t (n + 2) / conj (β t)` times `d ∘ a`. Where `β t = 0` the second scalar is `0`. -/
def SquareCommutes (i n : ℕ) (β : I → ℂ) : Prop :=
  ∀ (t : I) (y : F i (n + 1)),
    (w t n : ℂ) • a t (i + 1) n (d t i n y) =
      (w t (n + 2) / conj (β t) : ℂ) • d t i (n + 1) (a t i (n + 1) y)

/-- The adjoint law of the square at `(i, n)` with constant `κ`: every `z` in `F i (n + 2)` has an
adjoint vector `x` for `a`, and `⟪d x, y⟫ = κ t * ⟪d z, a y⟫` for all `y`. -/
def SquareAdjoint (i n : ℕ) (κ : I → ℂ) : Prop :=
  ∀ (t : I) (z : F i (n + 1 + 1)), ∃ x : F i (n + 1),
    (∀ y : F i (n + 1), ⟪a t i (n + 1) y, z⟫ = ⟪y, x⟫) ∧
    ∀ y : F (i + 1) n, ⟪d t i n x, y⟫ = κ t * ⟪d t i (n + 1) z, a t (i + 1) n y⟫

/-- A triangle of size `m` of inner product spaces `F i n` with arrows
`a t i n : F i n → F i (n + 1)` and `d t i n : F i (n + 1) → F (i + 1) n`, weights `w t n` and
isometries `j i : V → F i 0`. The squares commute up to scalars. On the copies of `V`, `a` is
adjoint to `d`, and `d ∘ a` maps each copy injectively to the next. -/
structure IsTriangle : Prop where
  /-- Each square, for `i + n + 2 ≤ m`, commutes up to a scalar function. -/
  square_commutes (i n : ℕ) (h : i + (n + 1) < m) : ∃ β : I → ℂ, SquareCommutes w a d i n β
  /-- On the copies of `V`, the first arrow `a` of row `i` is adjoint to `d`. -/
  first_adjoint (i : ℕ) (hi : i < m) (t : I) (y : V) (z : F i (0 + 1)) :
    ⟪z, a t i 0 (j i y)⟫ = ⟪d t i 0 z, j (i + 1) y⟫
  /-- `d ∘ a` maps the copy of `V` in row `i` to the copy of `V` in row `i + 1`. -/
  comp_mem_range (i : ℕ) (hi : i < m) (t : I) (y : V) :
    d t i 0 (a t i 0 (j i y)) ∈ Set.range (j (i + 1))
  /-- `d ∘ a` has trivial kernel on the copy of `V` in row `i`. -/
  eq_zero_of_first (i : ℕ) (hi : i < m) (t : I) (y : V) (hy : d t i 0 (a t i 0 (j i y)) = 0) : y = 0

/-- The moduli of the constants of the squares of a triangle of size `m`, and the adjoint law. -/
structure HasSquareModuli : Prop where
  /-- The constant `1` has modulus `1`. -/
  modulus_one : M 1 1
  /-- Moduli multiply. -/
  modulus_mul {c c' : I → ℂ} {f f' : I → ℝ} (hc : M c f) (hc' : M c' f') : M (c * c') (f * f')
  /-- The square at `(i, n)`, for `i + n + 2 ≤ m`, commutes up to a scalar function of modulus
  `L (i + 1) (i + 1 + n + 1)`. -/
  exists_modulus_commutes (i n : ℕ) (h : i + (n + 1) < m) :
    ∃ β : I → ℂ, M β (L (i + 1) (i + 1 + n + 1)) ∧ SquareCommutes w a d i n β
  /-- Each square, for `i + n + 2 ≤ m`, obeys the adjoint law with a constant of modulus `1`. -/
  square_adjoint (i n : ℕ) (h : i + (n + 1) < m) : ∃ κ : I → ℂ, M κ 1 ∧ SquareAdjoint a d i n κ

/-- The composite `F i 0 → F i n` of the first `n` arrows `a t i k` (`k < n`) of row `i`, each
multiplied by its weight `w t k`. -/
noncomputable abbrev weightedChain (t : I) (i : ℕ) : ∀ n : ℕ, F i 0 →ₗ[ℂ] F i n :=
  compUpTo fun k : ℕ ↦ (w t k : ℂ) • a t i k

lemma weightedChain_zero_apply (t : I) (i : ℕ) (y : F i 0) : weightedChain w a t i 0 y = y :=
  rfl

lemma weightedChain_succ_apply (t : I) (i n : ℕ) (y : F i 0) :
    weightedChain w a t i (n + 1) y = (w t n : ℂ) • a t i n (weightedChain w a t i n y) :=
  rfl

variable {m w M L a d j}

private lemma weightedChain_eq_tauCeti (t : I) (i n : ℕ) (y : F i 0) :
    weightedChain w a t i n y =
      TauCeti.ArrowTriangle.weightedChain (fun t k ↦ (w t k : ℝ)) a t i n y := by
  induction n with
  | zero => simp [weightedChain_zero_apply]
  | succ n ih => simp [weightedChain_succ_apply, ih]

private lemma IsTriangle.toArrowTriangle [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) :
    TauCeti.IsArrowTriangle m (fun t k ↦ (w t k : ℝ)) a d j where
  weight_ne_zero t n := Nat.cast_ne_zero.2 (NeZero.ne (w t n))
  square_commutes i n h := by
    obtain ⟨β, hβ⟩ := h_tri.square_commutes i n h
    exact ⟨β, TauCeti.ArrowTriangle.squareCommutes_iff.2 fun t y ↦ by simpa using hβ t y⟩
  first_adjoint := h_tri.first_adjoint
  comp_mem_range := h_tri.comp_mem_range
  eq_zero_of_comp_eq_zero := h_tri.eq_zero_of_first

private lemma HasSquareModuli.toArrowTriangle (h_moduli : HasSquareModuli m w M L a d) :
    TauCeti.ArrowTriangle.HasSquareModuli m (fun t k ↦ (w t k : ℝ)) M L a d where
  modulus_one := h_moduli.modulus_one
  modulus_mul := h_moduli.modulus_mul
  exists_modulus_commutes i n h := by
    obtain ⟨β, hM, hβ⟩ := h_moduli.exists_modulus_commutes i n h
    exact ⟨β, hM, TauCeti.ArrowTriangle.squareCommutes_iff.2 fun t y ↦ by simpa using hβ t y⟩
  square_adjoint i n h := by
    obtain ⟨κ, hM, hκ⟩ := h_moduli.square_adjoint i n h
    exact ⟨κ, hM, TauCeti.ArrowTriangle.squareAdjoint_iff.2 hκ⟩

/-- For `i + n ≤ m` and any parameter `t : I`, the weighted composite of the first `n` arrows of
row `i` is injective on the image of `V`: if it kills `j i y`, then `y = 0`. -/
lemma IsTriangle.eq_zero_of_weightedChain_eq_zero [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) {t : I} (n i : ℕ) (hi : i + n ≤ m) (y : V)
    (hy : weightedChain w a t i n (j i y) = 0) :
    y = 0 :=
  h_tri.toArrowTriangle.eq_zero_of_weightedChain_eq_zero n i hi y
    (by rwa [← weightedChain_eq_tauCeti])

/-- Gram form of a full chain in a triangle of size `m` with `HasSquareModuli`. -/
lemma IsTriangle.exists_inner_weightedChain_eq [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (h_moduli : HasSquareModuli m w M L a d)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {s : U → V} (S : I → ℕ → End ℂ U) {C : ℕ → I → ℂ} (hC : ∀ i : ℕ, M (C i) 1)
    (hS : ∀ i < m, ∀ (t : I) (x : V) (y : U),
      w t 0 * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫ = C i t * ⟪x, s (S t i y)⟫)
    (n i : ℕ) (hi : i + n = m) :
    ∃ κ : I → ℂ,
      M κ (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, L r k) ∧
      ∀ (t : I) (x : V) (y : U),
        ⟪weightedChain w a t i n (j i x), weightedChain w a t i n (j i (s y))⟫ =
          κ t * (w t 0 * w t 1 ^ n / w t n) * ⟪x, s (((List.range' i n).map (S t)).prod y)⟫ := by
  obtain ⟨κ, hκ, h_eq⟩ := h_tri.toArrowTriangle.exists_inner_weightedChain_eq
    h_moduli.toArrowTriangle S hC (fun i hi t x y ↦ by simpa using hS i hi t x y) n i hi
  exact ⟨κ, hκ, fun t x y ↦ by simpa [weightedChain_eq_tauCeti] using h_eq t x y⟩

end New.General.Exchange

end TriangleNorms
