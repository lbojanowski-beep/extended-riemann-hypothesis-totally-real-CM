module

import Mathlib.Algebra.Order.Star.Real
public import New.Spanning.RemainingTerms.FrameParts
import New.Spanning.Unfolding.ReducedPoints

/-!
# Counting frames over a lattice of small discriminant

Modulo moves, few frames of near terms have a lattice `L_γ^M` that contains a given lattice `L` of
small discriminant (`New.Filling.IsFrameSet.encard_le`, and for the terms of one label
`New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le`). After the cell rank and the matrix
of products are fixed, the frames are sorted in three rounds: by the lift of `L`, by the part in
`X₀`, and by the part in the isotropic space.

Notions from other files:

* `New.frameImage γ`: the frame `γ f` of `γ`, the image of the standard frame
  `f = (e₁, …, e_ϱ, z)` of `n = ϱ + 1` vectors; `S.frameProducts γ` is the matrix of products of
  `f` with `γ f`.
* `S.classUnipotent₀ c`: the group of moves for the class `c`.
* `S.HasCellRank j γ`: the element `γ` has cell rank `j ≤ ϱ + 1`: from the index `j` on, the flags
  of `f` and `γ f` share vectors whose two leading coefficients have the same norm, and the leading
  minor of order `j` of the matrix of products is nonzero; a further condition singles out
  `j = ϱ + 1`.
* `S.sharedVectors j γ`: the matrix whose columns `k ≥ j` are the coordinates in the isotropic
  space of the columns of `γ f · adj Y`, the others being `0`. Here `Y` consists of the first `j`
  rows of the matrix of products completed by rows of `1`; for `γ` of cell rank `j` these columns
  lie in the spans of both frames.
* `S.termLattice c c' γ`: the lattice `L_γ^M` of the `v ∈ Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ X)` is orthogonal to `γ f`, where `Λ` is the lattice of `c` and `X` is the isotropic
  space spanned by `e₁, …, e_ϱ`.
* `New.genIndex d`: the generalised index of an idele `d`, the inverse of the factor by which `d`
  scales Haar measure.
-/

@[expose] public section

namespace New.Tower.Filling
open New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

/-- Colour the elements of `A` by `φ` with at most `N` colours, so that elements of one colour are
related by `R`. If every nonempty set of pairwise related elements of `A` has at most `x` elements,
then `A` has at most `N * x` elements. -/
lemma encard_le_of_encard_range_le {α β : Type} {A : Set α} {R : α → α → Prop} {N x : ℝ≥0∞}
    (φ : A → β) (h_colours : (Set.range φ).encard ≤ N) (h_rel : ∀ a b : A, φ a = φ b → R a b)
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B, (∀ a ∈ B, ∀ b ∈ B, R a b) → B.encard ≤ x) :
    A.encard ≤ N * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_of_encard_range_le (w := fun _ ↦ 1) φ h_colours h_rel fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- Let `E` be a CM field with a primitive 5040-th root of unity. Let `K` and `K'` be modules of
vectors of finite adeles over the ring `Ô E` of integral finite adeles, with `K ∩ K'` of finite
index in `K'`. Attach to each element of `A` a family `f a`, indexed by `ι`, of vectors of `K'`. If
every nonempty subset of `A` whose families are congruent modulo `K` has at most `x` elements, then
`A` has at most `[K' : K ∩ K'] ^ card ι * x` elements. -/
lemma encard_le_of_colouring {E : Type} [Field E] [CMType E]
    {α ι σ : Type} [Fintype ι] {A : Set α} (f : α → ι → σ → 𝔸f E)
    {K K' : Submodule (Ô E) (σ → 𝔸f E)} (h_index : submoduleIndex K K' ≠ 0)
    (hf : ∀ a ∈ A, ∀ i : ι, f a i ∈ K') {x : ℝ≥0∞}
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B,
      (∀ a ∈ B, ∀ b ∈ B, ∀ i : ι, f a i - f b i ∈ K) → B.encard ≤ x) :
    A.encard ≤ ENNReal.ofReal (submoduleIndex K K' ^ card ι) * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_relIndex_pow_mul f h_index hf (fun _ ↦ 1) x fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- For `b ≥ 3` we have `1 + 2 b ^ m ≤ b ^ m'` whenever `m < m'`. -/
private lemma one_add_two_mul_pow_le_pow {b : ℝ} (hb : 3 ≤ b) {m m' : ℕ} (h_lt : m < m') :
    1 + 2 * b ^ m ≤ b ^ m' := by
  calc 1 + 2 * b ^ m ≤ b ^ (m + 1) := by
        nlinarith [pow_succ b m, one_le_pow₀ (a := b) (n := m) (by linarith)]
    _ ≤ b ^ m' := pow_le_pow_right₀ (by linarith) h_lt

section FrameSets

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

section Moves

variable {c : S.Classes} {u γ : S.G E}

/-- A move fixes the standard frame. -/
private lemma mem_besselU0_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c) : u ∈ besselU0 :=
  (Subgroup.mem_inf.1 hu).2

/-- A move for the class `c` keeps the set of terms over `(c, s, c')`. -/
private lemma mul_mem_termsOver_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c)
    {s : S.ResidueGL}
    {c' : S.Classes} (hγ : γ ∈ S.termsOver c s c') : u * γ ∈ S.termsOver c s c' := by
  -- That `h_c⁻¹ u h_c` lies in the principal level says that `u` is a term over `(c, 1, c)`.
  have h_over : u ∈ S.termsOver c 1 c := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).2
  simpa using termsOver.mul h_over hγ

/-- A move keeps the cell rank of an element. -/
private lemma HasCellRank.mul_of_mem_classUnipotent₀ {j : Fin (𝔰.ϱ + 2)}
    (h_cellRank : S.HasCellRank j γ) (hu : u ∈ S.classUnipotent₀ c) :
    S.HasCellRank j (u * γ) := by
  have h_stable : S.HasCellRank j (u⁻¹⁻¹ * γ * 1) ↔ S.HasCellRank j γ :=
    isStable_hasCellRank j u⁻¹ (inv_mem (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).1) 1
      (one_mem _) γ
  simpa [h_cellRank] using h_stable

end Moves

variable (S) in
/-- A frame set for the class `c`: a set of near terms `(c', γ)` over blocks `(c, s, c')`, for any
`s`, whose frames are different modulo moves, the elements of the unipotent group of level `M`
that fix the standard frame. -/
structure IsFrameSet (c : S.Classes) (B : Set (S.Classes × S.G E)) : Prop where
  /-- The terms are near. -/
  near : ∀ p ∈ B, S.IsNear p.2
  /-- The terms lie over blocks with the first class `c`. -/
  mem_termsOver : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1
  /-- Terms whose frames agree after moves are equal. -/
  separated : ∀ p ∈ B, ∀ q ∈ B, ∀ u ∈ S.classUnipotent₀ c, ∀ u' ∈ S.classUnipotent₀ c,
    frameImage (u * p.2).val.val = frameImage (u' * q.2).val.val → p = q

/-- A subset of a frame set is a frame set. -/
lemma IsFrameSet.mono {c : S.Classes} {B : Set (S.Classes × S.G E)} (hB : S.IsFrameSet c B)
    {D : Set (S.Classes × S.G E)} (hD : D ⊆ B) : S.IsFrameSet c D where
  near p hp := hB.near p (hD hp)
  mem_termsOver p hp := hB.mem_termsOver p (hD hp)
  separated p hp q hq := hB.separated p (hD hp) q (hD hq)

variable [S.IsAdmissible] {c : S.Classes} {B : Set (S.Classes × S.G E)}

omit [S.IsAdmissible] in
/-- The matrix of products of the standard frame with the frame of a term of a frame set has
rescaled-integral entries `c_W ^ (2 ϱ - a - b) * Z a b`. -/
lemma IsFrameSet.isIntegral_frameProducts (hB : S.IsFrameSet c B) {p : S.Classes × S.G E}
    (hp : p ∈ B) (a b : Fin (𝔰.ϱ + 1)) :
    IsIntegral ℤ ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * S.frameProducts p.2 a b) := by
  obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
  exact isIntegral_pow_mul_frameProducts h_over a b

/-- Let `E` be a CM field, `S` admissible filling data over `E`, and `c` a class. Let `B` be a frame
set for `c`: near terms over blocks with the first class `c`, whose frames differ modulo moves, the
unipotent elements of level `M` that fix the standard frame. The terms of `B` have at most
`b ^ (270 n³ f)` matrices of products of the standard frame with their frame. Here `b = S.b` is the
size parameter of `S`, `n` is the length of the frame and `f` the number of infinite places. -/
lemma IsFrameSet.encard_range_frameProducts_le (hB : S.IsFrameSet c B) :
    (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤
      ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) := by
  -- The rescaled entries `c_W ^ (2 ϱ - a - b) * Z a b` are integral and bounded at every place.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hcW : (S.cW : E) ≠ 0 := Nat.cast_ne_zero.2 S.cW_pos.ne'
  let rescale (Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E) :
      Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E :=
    of fun a b ↦ (S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * Z a b
  have h_inj : Function.Injective rescale := fun Z₁ Z₂ h ↦ by
    ext a b
    have h_entry := congrFun₂ h a b
    exact mul_left_cancel₀ (pow_ne_zero _ hcW) h_entry
  have h_card : (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤
      (Set.range fun p : B ↦ rescale (S.frameProducts p.val.2)).encard := by
    rw [show (Set.range fun p : B ↦ rescale (S.frameProducts p.val.2)) =
      rescale '' Set.range fun p : B ↦ S.frameProducts p.val.2 from
        Set.range_comp rescale fun p : B ↦ S.frameProducts p.val.2]
    exact (h_inj.encard_image _).symm.le
  have h_packing : (Set.range fun p : B ↦ rescale (S.frameProducts p.val.2)).encard ≤ ENNReal.ofReal
      ((1 + 2 * S.b ^ (134 * 𝔰.n)) ^ (card (Fin 𝔰.n × Fin 𝔰.n) * numInfPlaces E * 2)) := by
    refine encard_le_of_isIntegral_norm_le Function.uncurry (by positivity) ?_
      Function.uncurry_injective.injOn
    rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, b⟩
    refine ⟨hB.isIntegral_frameProducts hp a b, fun v ↦ ?_⟩
    simpa [rescale, Function.uncurry, of_apply, map_mul, map_pow, map_natCast, norm_mul, norm_pow,
      Complex.norm_natCast] using (hB.near p hp).pow_mul_norm_frameProducts_le v a b
  have h_radius : 1 + 2 * S.b ^ (134 * 𝔰.n) ≤ S.b ^ (135 * 𝔰.n) :=
    one_add_two_mul_pow_le_pow (by linarith) (by lia)
  grw [h_card, h_packing, h_radius, ← pow_mul, card_prod, Fintype.card_fin]
  exact le_of_eq (by ring_nf)

omit [S.IsAdmissible] in
/-- There are `ϱ + 2` cell ranks, and `ϱ + 2 ≤ b ^ (2 f)` with `f` the number of infinite places. -/
private lemma varrho_add_two_le_b_pow : ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ (2 * numInfPlaces E) :=
  calc ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ 2 := by
        have h_succ : ((𝔰.ϱ + 1 : ℕ) : ℝ) ≤ S.b := S.succ_le_b
        push_cast at h_succ ⊢
        nlinarith [S.thousand_le_b]
    _ ≤ S.b ^ (2 * numInfPlaces E) :=
      pow_le_pow_right₀ S.one_le_b (Nat.le_mul_of_pos_right 2 Fintype.card_pos)

end FrameSets

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible]

section Rounds

variable {j : Fin (𝔰.ϱ + 2)} {c : S.Classes} {B : Set (S.Classes × S.G E)}
  {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- Let `γ` be a term over `(c, s, c')`. The entries of `S.sharedVectors j γ`, scaled by
`(c_W : E) ^ (2 * ∑_{b < ϱ} (ϱ - b))`, are algebraic integers. -/
lemma isIntegral_cW_pow_mul_sharedVectors {γ : S.G E} {s : S.ResidueGL} {c' : S.Classes}
    (h_over : γ ∈ S.termsOver c s c') (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) :
    IsIntegral ℤ
      ((S.cW : E) ^ (2 * ∑ b ∈ Finset.range 𝔰.ϱ, (𝔰.ϱ - b)) * S.sharedVectors j γ a k) := by
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have hcW : (S.cW : E) ≠ 0 := Nat.cast_ne_zero.2 S.cW_pos.ne'
  let S₁ : ℕ := ∑ b ∈ Finset.range 𝔰.ϱ, (𝔰.ϱ - b)
  let d : Fin (𝔰.ϱ + 1) → E := fun b ↦ (S.cW : E) ^ (𝔰.ϱ - b.val)
  let d_inv : Fin (𝔰.ϱ + 1) → E := fun b ↦ ((S.cW : E)⁻¹) ^ (𝔰.ϱ - b.val)
  let D : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := diagonal d
  let D_inv : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := diagonal d_inv
  have hDD : D * D_inv = 1 := by
    dsimp [D, D_inv]
    rw [Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases hxy : x = y <;> simp [d, d_inv, hxy, Matrix.one_apply, pow_ne_zero _ hcW]
  have hDD' : D_inv * D = 1 := by
    dsimp [D, D_inv]
    rw [Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases hxy : x = y <;> simp [d, d_inv, hxy, Matrix.one_apply, pow_ne_zero _ hcW]
  have hD_det : D.det = (S.cW : E) ^ S₁ := by
    simp only [D, d, det_diagonal, Finset.prod_pow_eq_pow_sum, S₁]
    congr 1
    rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range]
    simp
  have hD_adj : D.adjugate = (S.cW : E) ^ S₁ • D_inv := calc
    D.adjugate = (D_inv * D) * D.adjugate := by rw [hDD', Matrix.one_mul]
    _ = D_inv * (D * D.adjugate) := Matrix.mul_assoc ..
    _ = D_inv * (D.det • 1) := by rw [Matrix.mul_adjugate]
    _ = (S.cW : E) ^ S₁ • D_inv := by rw [hD_det, Matrix.mul_smul, Matrix.mul_one]
  let Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeading j (S.frameProducts γ)
  have hY_scale : IsIntMatrix O (D * Y * D) := by
    intro r b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp [Y, d]
    rw [paddedLeading, of_apply]
    split_ifs
    · have hr : r.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 r.isLt
      have hb : b.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 b.isLt
      have h_exp : (𝔰.ϱ - r.val) + (𝔰.ϱ - b.val) = 2 * 𝔰.ϱ - r.val - b.val := by omega
      rw [mul_right_comm, ← pow_add, h_exp]
      exact algebraMap_mem_Ô.2 (isIntegral_pow_mul_frameProducts h_over r b)
    · rw [mul_one, ← pow_add]
      exact algebraMap_mem_Ô.2 ((isIntegral_natCast _).pow _)
    · simp
  have h_frame_scale : IsIntMatrix O ((frameImage γ.val.val).toRows₁ * D) := by
    intro i b
    have h_entry : frameImage (S.translateByClassReps c c' γ).val.val (.inl i) b ∈ Ô E :=
      termsOver.isIntMatrix_translateByClassReps h_over (.inl i) (𝔰.besselFrame b)
    have h_entry_eq : frameImage (S.translateByClassReps c c' γ).val.val (.inl i) b =
        S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) * algebraMap E (𝔸f E) (frameImage γ.val.val (.inl i) b) *
          S.uFin.val ^ (𝔰.ϱ - b.val) := by
      rw [frameImage_translateByClassReps, classCoord_eq_fromBlocks, Matrix.mul_diagonal]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, finAdeleMatrix]
    have h_mul_mem :
        S.uFin.val ^ (𝔰.ϱ - i.val) *
            frameImage (S.translateByClassReps c c' γ).val.val (.inl i) b *
            ((S.cW : 𝔸f E) * S.uFin⁻¹.val) ^ (𝔰.ϱ - b.val) ∈ Ô E :=
      mul_mem (mul_mem (pow_mem S.uFin_mem _) h_entry) (pow_mem S.uFin_dvd_cW _)
    have h_eq_af :
        S.uFin.val ^ (𝔰.ϱ - i.val) *
            frameImage (S.translateByClassReps c c' γ).val.val (.inl i) b *
            ((S.cW : 𝔸f E) * S.uFin⁻¹.val) ^ (𝔰.ϱ - b.val) =
          algebraMap E (𝔸f E) (((frameImage γ.val.val).toRows₁ * D) i b) := by
      rw [h_entry_eq, Matrix.mul_diagonal]
      simp only [d, map_mul, map_pow, map_natCast, mul_pow]
      have h1 : S.uFin.val ^ (𝔰.ϱ - i.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) = 1 := by
        rw [← mul_pow, S.uFin.mul_inv, one_pow]
      have h2 : S.uFin.val ^ (𝔰.ϱ - b.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - b.val) = 1 := by
        rw [← mul_pow, S.uFin.mul_inv, one_pow]
      calc S.uFin.val ^ (𝔰.ϱ - i.val) *
            (S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) * algebraMap E (𝔸f E) (frameImage γ.val.val (.inl i) b) *
              S.uFin.val ^ (𝔰.ϱ - b.val)) *
            ((S.cW : 𝔸f E) ^ (𝔰.ϱ - b.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - b.val))
          = (S.uFin.val ^ (𝔰.ϱ - i.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - i.val)) *
              algebraMap E (𝔸f E) (frameImage γ.val.val (.inl i) b) *
              ((S.uFin.val ^ (𝔰.ϱ - b.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) *
                (S.cW : 𝔸f E) ^ (𝔰.ϱ - b.val)) := by ring
        _ = algebraMap E (𝔸f E) (frameImage γ.val.val (.inl i) b) * (S.cW : 𝔸f E) ^ (𝔰.ϱ - b.val) := by
            rw [h1, h2, one_mul, one_mul]
        _ = _ := rfl
    rwa [Subring.mem_comap, ← h_eq_af]
  have hD_int : IsIntMatrix O D := by
    intro r b
    rw [Subring.mem_comap]
    by_cases hrb : r = b
    · subst hrb
      have hcW_int : IsIntegral ℤ (S.cW : E) := isIntegral_natCast S.cW
      simpa [D, d] using algebraMap_mem_Ô.2 (hcW_int.pow (𝔰.ϱ - r.val))
    · simp [D, hrb]
  have h_prod_eq :
      ((frameImage γ.val.val).toRows₁ * D) * (D * Y * D).adjugate * D =
        (S.cW : E) ^ (2 * S₁) • ((frameImage γ.val.val).toRows₁ * Y.adjugate) := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hD_adj]
    calc ((frameImage γ.val.val).toRows₁ * D) *
          (((S.cW : E) ^ S₁ • D_inv) * (Y.adjugate * ((S.cW : E) ^ S₁ • D_inv))) * D
        = (S.cW : E) ^ S₁ • ((S.cW : E) ^ S₁ •
            ((frameImage γ.val.val).toRows₁ * (D * D_inv) * Y.adjugate * (D_inv * D))) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = (S.cW : E) ^ (2 * S₁) • ((frameImage γ.val.val).toRows₁ * Y.adjugate) := by
          rw [hDD, hDD', Matrix.mul_one, Matrix.mul_one, smul_smul, ← pow_add,
            show S₁ + S₁ = 2 * S₁ by ring]
  have h_prod_int : IsIntMatrix O
      ((S.cW : E) ^ (2 * S₁) • ((frameImage γ.val.val).toRows₁ * Y.adjugate)) := by
    rw [← h_prod_eq]
    exact (h_frame_scale.mul hY_scale.adjugate).mul hD_int
  rw [sharedVectors, of_apply]
  split_ifs
  · simpa [O, S₁, smul_eq_mul, toRows₁, Matrix.mul_apply] using algebraMap_mem_Ô.1 (h_prod_int a k)
  · simp [isIntegral_zero]

omit [HasPrimitiveRoot5040 E] in
/-- Let `B` be a frame set whose terms all have cell rank `j`: from the index `j` on, the flags of
the standard frame `f` and of the frame `γ f` share vectors, and the leading minor of order `j` of
their matrix of products is nonzero. Then there are at most `b ^ (366 n⁴ f')` matrices
`S.sharedVectors j γ`. Here `b = S.b` is the size parameter of `S`, `n = ϱ + 1` the length of the
frame and `f'` the number of infinite places. -/
lemma IsFrameSet.encard_range_sharedVectors_le (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) :
    (Set.range fun p : B ↦ S.sharedVectors j p.val.2).encard ≤
      ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) := by
  -- The rescaled entries `c_W ^ (2 S₁) * sharedVectors j γ a k` are integral and bounded.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have hcW : (S.cW : E) ≠ 0 := Nat.cast_ne_zero.2 S.cW_pos.ne'
  let S₁ : ℕ := ∑ b ∈ Finset.range 𝔰.ϱ, (𝔰.ϱ - b)
  let rescale (M : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E) :
      Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) E :=
    ((S.cW : E) ^ (2 * S₁)) • M
  have h_inj : Function.Injective rescale := fun M₁ M₂ h ↦
    smul_right_injective _ (pow_ne_zero _ hcW) h
  have h_card : ((Set.range fun p : B ↦ S.sharedVectors j p.val.2).encard : ℝ≥0∞) ≤
      (Set.range fun p : B ↦ rescale (S.sharedVectors j p.val.2)).encard := by
    rw [show (Set.range fun p : B ↦ rescale (S.sharedVectors j p.val.2)) =
      rescale '' Set.range fun p : B ↦ S.sharedVectors j p.val.2 from
        Set.range_comp rescale fun p : B ↦ S.sharedVectors j p.val.2]
    exact mod_cast (h_inj.encard_image _).symm.le
  refine h_card.trans ((encard_le_of_isIntegral_norm_le Function.uncurry
    (by positivity : 0 ≤ S.b ^ (182 * 𝔰.n ^ 2)) ?_
    Function.uncurry_injective.injOn).trans (ofReal_le_ofReal ?_))
  · rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, k⟩
    obtain ⟨s, h_over⟩ := hB.mem_termsOver p hp
    refine ⟨isIntegral_cW_pow_mul_sharedVectors h_over a k, fun v ↦ ?_⟩
    change ‖Φ v ((S.cW : E) ^ (2 * S₁) * S.sharedVectors j p.2 a k)‖ ≤ _
    exact (h_cellRank p hp).cW_pow_mul_norm_sharedVectors_le (hB.near p hp) v a k
  · grw [one_add_two_mul_pow_le_pow (m' := 183 * 𝔰.n ^ 2) (by linarith) (by lia), ← pow_mul,
      card_prod, Fintype.card_fin, Fintype.card_fin]
    exact pow_le_pow_right₀ (by linarith) (by lia)

omit [S.IsAdmissible] in
/-- Variant of `exists_mem_classUnipotent₀_frameImage_mul_eq` when the first `ϱ` rows of the frames of
`h_c⁻¹ γ h_c'` and `h_c⁻¹ γ' h_c''` are congruent modulo `d = c_W ^ (5 ϱ n) * S.frameModulus j Z`. -/
private lemma exists_frameImage_mul_eq_of_sub_mem {γ γ' : S.G E} {c' c'' : S.Classes}
    (hγ : S.frameProducts γ = Z) (hγ' : S.frameProducts γ' = Z)
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1),
      IsIntegral ℤ ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * Z a b))
    (h_minor : leadingMinor Z j ≠ 0)
    (h_shared : S.sharedVectors j γ' = S.sharedVectors j γ)
    (h_part : framePartX₀ γ' = framePartX₀ γ)
    {d : (𝔸f E)ˣ} (hd : d.val =
      (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z : E) : 𝔸f E))
    (h_congr : ∀ i : Fin 𝔰.ϱ, (frameImage (S.translateByClassReps c c'' γ').val.val).toRows₁ i -
      (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ i ∈ d • intVectors (Ô E)
        (Fin 𝔰.n)) :
    ∃ u ∈ S.classUnipotent₀ c, frameImage (u * γ).val.val = frameImage γ'.val.val := by
  subst hγ
  have hcW : (S.cW : E) ≠ 0 := Nat.cast_ne_zero.2 S.cW_pos.ne'
  have hd_ne : (S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j (S.frameProducts γ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hcW) (frameModulus_ne_zero h_minor)
  let ξ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) E := (frameImage γ'.val.val - frameImage γ.val.val).toRows₁
  -- In lattice coordinates, entry `(i, b)` of the difference picks up `u_f⁻¹^(ϱ - i) * u_f^(ϱ - b)`.
  have h_diff_entry (i : Fin 𝔰.ϱ) (b : Fin 𝔰.n) :
      ((frameImage (S.translateByClassReps c c'' γ').val.val).toRows₁ i -
          (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ i) b =
        S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) * algebraMap E (𝔸f E) (ξ i b) * S.uFin.val ^ (𝔰.ϱ - b.val) := by
    have h_row (c₁ : S.Classes) (γ₁ : S.G E) :
        (frameImage (S.translateByClassReps c c₁ γ₁).val.val).toRows₁ i b =
          S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) *
            algebraMap E (𝔸f E) (frameImage γ₁.val.val (.inl i) b) *
            S.uFin.val ^ (𝔰.ϱ - b.val) := by
      rw [toRows₁, of_apply, frameImage_translateByClassReps, classCoord_eq_fromBlocks,
        Matrix.mul_diagonal]
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, finAdeleMatrix]
    simp only [Pi.sub_apply]
    rw [h_row, h_row]
    simp only [ξ, toRows₁, of_apply, Matrix.sub_apply, map_sub]
    ring
  have hξ_scale_mem (i : Fin 𝔰.ϱ) (b : Fin 𝔰.n) :
      algebraMap E (𝔸f E) (((S.cW : E) ^ 𝔰.ϱ • ξ) i b) ∈
        d.val • (Ô E : Set (𝔸f E)) := by
    obtain ⟨v, hv, h_row⟩ : ∃ v ∈ intVectors (Ô E) (Fin 𝔰.n),
        d.val • v = (frameImage (S.translateByClassReps c c'' γ').val.val).toRows₁ i -
          (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ i :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h_congr i)
    have h_entry : d.val * v b =
        S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) * algebraMap E (𝔸f E) (ξ i b) * S.uFin.val ^ (𝔰.ϱ - b.val) := by
      simpa [← h_diff_entry i b] using congrFun h_row b
    have hb_le : b.val ≤ 𝔰.ϱ := Nat.lt_succ_iff.1 b.isLt
    let q : 𝔸f E :=
      S.uFin.val ^ (𝔰.ϱ - i.val) * ((S.cW : 𝔸f E) ^ b.val *
        ((S.cW : 𝔸f E) * S.uFin⁻¹.val) ^ (𝔰.ϱ - b.val))
    have hq_mem : q ∈ Ô E :=
      mul_mem (pow_mem S.uFin_mem _)
        (mul_mem (pow_mem (natCast_mem (Ô E) S.cW) _) (pow_mem S.uFin_dvd_cW _))
    have h_scaled : algebraMap E (𝔸f E) (((S.cW : E) ^ 𝔰.ϱ • ξ) i b) = d.val * (q * v b) := by
      calc algebraMap E (𝔸f E) (((S.cW : E) ^ 𝔰.ϱ • ξ) i b)
          = (S.cW : 𝔸f E) ^ 𝔰.ϱ * algebraMap E (𝔸f E) (ξ i b) := by
            simp [Matrix.smul_apply, smul_eq_mul]
        _ = (S.uFin.val ^ (𝔰.ϱ - i.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - i.val)) *
              ((S.cW : 𝔸f E) ^ b.val * ((S.cW : 𝔸f E) ^ (𝔰.ϱ - b.val) *
                (S.uFin⁻¹.val ^ (𝔰.ϱ - b.val) * S.uFin.val ^ (𝔰.ϱ - b.val)))) *
              algebraMap E (𝔸f E) (ξ i b) := by
            have h1 : S.uFin.val ^ (𝔰.ϱ - i.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) = 1 := by
              rw [← mul_pow, S.uFin.mul_inv, one_pow]
            have h2 : S.uFin.val ^ (𝔰.ϱ - b.val) * S.uFin⁻¹.val ^ (𝔰.ϱ - b.val) = 1 := by
              rw [← mul_pow, S.uFin.mul_inv, one_pow]
            rw [h1, one_mul, mul_comm (S.uFin⁻¹.val ^ _), h2, mul_one, ← pow_add,
              Nat.add_sub_cancel' hb_le]
        _ = q * (S.uFin⁻¹.val ^ (𝔰.ϱ - i.val) * algebraMap E (𝔸f E) (ξ i b) *
              S.uFin.val ^ (𝔰.ϱ - b.val)) := by
            dsimp [q]; rw [mul_pow]; ring
        _ = q * (d.val * v b) := by rw [← h_entry]
        _ = d.val * (q * v b) := by ring
    rw [h_scaled]
    exact Set.mem_smul_set.2 ⟨q * v b, mul_mem hq_mem (hv b), rfl⟩
  let X : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.n)) E :=
    ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j (S.frameProducts γ))⁻¹ •
      ((S.cW : E) ^ 𝔰.ϱ • ξ)
  have hξ : IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E))) X := by
    intro i b
    obtain ⟨w, hw, hw_eq⟩ := Set.mem_smul_set.1 (hξ_scale_mem i b)
    have h_entry : algebraMap E (𝔸f E) ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) *
        S.frameModulus j (S.frameProducts γ)) * w =
        algebraMap E (𝔸f E) (((S.cW : E) ^ 𝔰.ϱ • ξ) i b) := by
      simpa [hd, smul_eq_mul] using hw_eq
    have h_quotient : algebraMap E (𝔸f E) (X i b) = w := by
      have h_entry' : algebraMap E (𝔸f E) ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) *
          S.frameModulus j (S.frameProducts γ)) * w =
          algebraMap E (𝔸f E) ((S.cW : E) ^ 𝔰.ϱ * ξ i b) := h_entry
      dsimp [X]
      rw [map_mul, ← h_entry', ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul]
    rw [Subring.mem_comap, h_quotient]
    exact hw
  have h_exp : 5 * 𝔰.ϱ * 𝔰.n = 𝔰.ϱ + (5 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ) :=
    (Nat.add_sub_cancel' (show 𝔰.ϱ ≤ 5 * 𝔰.ϱ * 𝔰.n by
      nlinarith [show 1 ≤ 𝔰.n from Nat.succ_pos _])).symm
  have h_diff_X : ξ =
      ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ) * S.frameModulus j (S.frameProducts γ)) • X := by
    dsimp [X]
    rw [smul_smul, smul_smul, mul_assoc _ _ ((S.cW : E) ^ 𝔰.ϱ)]
    have h_sc : ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ) * S.frameModulus j (S.frameProducts γ)) *
        (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j (S.frameProducts γ))⁻¹ *
          (S.cW : E) ^ 𝔰.ϱ) = 1 := by
      rw [mul_inv, ← mul_assoc _ _ ((S.cW : E) ^ 𝔰.ϱ)]
      calc _ = ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ) * (S.cW : E) ^ 𝔰.ϱ) *
            ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n))⁻¹ *
            (S.frameModulus j (S.frameProducts γ) *
              (S.frameModulus j (S.frameProducts γ))⁻¹) := by ring
        _ = 1 := by
            rw [← pow_add, add_comm (5 * 𝔰.ϱ * 𝔰.n - 𝔰.ϱ), ← h_exp,
              mul_inv_cancel₀ (pow_ne_zero _ hcW),
              mul_inv_cancel₀ (frameModulus_ne_zero h_minor), one_mul]
    rw [h_sc, one_smul]
  exact exists_mem_classUnipotent₀_frameImage_mul_eq c hγ' hZ_int h_minor h_shared
    (apply_inr_besselFrame_eq hγ' h_part) hξ h_diff_X

omit [S.IsAdmissible] in
/-- Let `E` be a CM field with a primitive 5040-th root of unity and `S` admissible filling data
over `E`. Take near terms of cell rank `j` (from the index `j` on, the flags of the standard frame
and of the frame of the term share vectors, and the leading minor of order `j` of their matrix of
products is nonzero), with frames different modulo moves and one matrix of products `Z`. Let `Y` be
the first `j` rows of `Z` completed by rows of `1`. Suppose that the terms have the same matrix of
shared vectors (the coordinates in the isotropic space of the columns `k ≥ j` of `γ f · adj Y`,
which lie in the spans of both frames) and that their frames have one part in the anisotropic space
`X₀` after the moves `u`, unipotent elements of level `M` that fix the standard frame. Let
`d = c_W ^ (5 ϱ n) M det (Y Yᴴ)`. Then there are at most `[d] ^ (n ϱ)` terms, where `[d]` is the
generalised index and `n = ϱ + 1`. -/
lemma IsFrameSet.encard_le_of_sharedVectors_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    (h_shared : ∀ p ∈ B, ∀ q ∈ B, S.sharedVectors j p.2 = S.sharedVectors j q.2)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_part : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p * p.2) = framePartX₀ (u q * q.2))
    {d : (𝔸f E)ˣ} (hd : d.val =
      (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
  -- A term is determined by the first `ϱ` rows of its moved frame modulo `d`.
  obtain rfl | ⟨p₁, hp₁⟩ := B.eq_empty_or_nonempty
  · simp
  obtain rfl : S.frameProducts p₁.2 = Z := hZ p₁ hp₁
  have hZ_int (a b : Fin (𝔰.ϱ + 1)) :
      IsIntegral ℤ ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * S.frameProducts p₁.2 a b) :=
    hB.isIntegral_frameProducts hp₁ a b
  have h_fix (p : S.Classes × S.G E) (hp : p ∈ B) : u p ∈ besselU0 :=
    mem_besselU0_of_mem_classUnipotent₀ (hu p hp)
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) :
      S.frameProducts (u p * p.2) = S.frameProducts p₁.2 :=
    (frameProducts_mul_of_mem_besselU0 (h_fix p hp) p.2).trans (hZ p hp)
  have hd_int : d.val ∈ Ô E := by simpa only [hd] using
                                    frameModulus_mem_integralAdeles_of_isIntegral hZ_int
  let block (p : S.Classes × S.G E) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) (𝔸f E) :=
    (frameImage (S.translateByClassReps c p.1 (u p * p.2)).val.val).toRows₁
  have h_block_int (p : S.Classes × S.G E) (hp : p ∈ B) (i : Fin 𝔰.ϱ) :
      block p i ∈ intVectors (Ô E) (Fin 𝔰.n) := by
    obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
    exact fun a ↦ termsOver.isIntMatrix_translateByClassReps
      (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p hp) h_over) (.inl i) (𝔰.besselFrame a)
  have h_unique (p : S.Classes × S.G E) (hp : p ∈ B) (q : S.Classes × S.G E) (hq : q ∈ B)
      (h_congr : ∀ i : Fin 𝔰.ϱ, block q i - block p i ∈ d • intVectors (Ô E) (Fin 𝔰.n)) :
      p = q := by
    have h_shared_moved : S.sharedVectors j (u q * q.2) = S.sharedVectors j (u p * p.2) := by
      rw [(h_cellRank q hq).sharedVectors_mul_of_mem_besselU0 (h_fix q hq),
        (h_cellRank p hp).sharedVectors_mul_of_mem_besselU0 (h_fix p hp), h_shared q hq p hp]
    obtain ⟨v, hv, h_frame⟩ : ∃ v ∈ S.classUnipotent₀ c,
        frameImage (v * (u p * p.2)).val.val = frameImage (u q * q.2).val.val :=
      exists_frameImage_mul_eq_of_sub_mem (hZ_moved p hp) (hZ_moved q hq) hZ_int
        (h_cellRank p₁ hp₁).leadingMinor_ne_zero h_shared_moved (h_part q hq p hp) hd h_congr
    rw [← mul_assoc] at h_frame
    exact hB.separated p hp q hq (v * u p) (mul_mem hv (hu p hp)) (u q) (hu q hq) h_frame
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (submoduleIndex (d • intVectors (Ô E) (Fin 𝔰.n))
          (intVectors (Ô E) (Fin 𝔰.n)) ^ card (Fin 𝔰.ϱ)) * 1 := by
        refine encard_le_of_colouring block (submoduleIndex_smul_ne_zero hd_int) h_block_int
          fun C hC _ _ h_congr ↦ ?_
        exact_mod_cast Set.encard_le_one_iff.2 fun p q hp hq ↦
          h_unique p (hC hp) q (hC hq) (h_congr q hq p hp)
    _ = ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
        rw [submoduleIndex_smul_intVectors hd_int, Fintype.card_fin, Fintype.card_fin, mul_one]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- **The part in the isotropic space.** -/
lemma IsFrameSet.encard_le_of_framePartX₀_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_part : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p * p.2) = framePartX₀ (u q * q.2))
    {d : (𝔸f E)ˣ} (hd : d.val =
      (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) *
      ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
  refine encard_le_of_encard_range_le (fun p : B ↦ S.sharedVectors j p.val.2)
    (hB.encard_range_sharedVectors_le h_cellRank)
    (R := fun p q ↦ S.sharedVectors j p.2 = S.sharedVectors j q.2) (fun _ _ h ↦ h) ?_
  intro D hD _ _ h_shared
  exact (hB.mono hD).encard_le_of_sharedVectors_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) h_shared (fun p hp ↦ hu p (hD hp))
    (fun p hp q hq ↦ h_part p (hD hp) q (hD hq)) hd

/-- **The part in `X₀`, the anisotropic space.** -/
lemma IsFrameSet.encard_le_of_conjTranspose_mul_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B) (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_orth : ∀ p ∈ B, (framePartX₀ (u p * p.2))ᴴ * y = (framePartX₀ (u p₀ * p₀.2))ᴴ * y)
    {d d' : (𝔸f E)ˣ}
    (hd : d.val = (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * leadingMinor Z j) : E) : 𝔸f E))
    (hd' : d'.val = (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
      (ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) *
        ENNReal.ofReal ((genIndex d'.val ^ 𝔰.n) ^ 𝔰.ϱ)) := by
  -- The scaled parts `(c_W ^ ϱ) • x p` in `X₀` differ from `(c_W ^ ϱ) • x p₀` by vectors of `P`.
  let x (p : S.Classes × S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := framePartX₀ (u p * p.2)
  let P : Submodule (Ô E) (𝔰.κ → 𝔸f E) := S.complementLattice c y
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) : S.frameProducts (u p * p.2) = Z :=
    (frameProducts_mul_of_mem_besselU0 (mem_besselU0_of_mem_classUnipotent₀ (hu p hp)) p.2).trans
      (hZ p hp)
  have hZ_int (a b : Fin (𝔰.ϱ + 1)) :
      IsIntegral ℤ ((S.cW : E) ^ (2 * 𝔰.ϱ - a.val - b.val) * Z a b) :=
    by simpa [hZ p₀ hp₀] using hB.isIntegral_frameProducts hp₀ a b
  have hd_int : d.val ∈ Ô E := by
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
        exact algebraMap_mem_Ô.2 ((isIntegral_natCast _).pow _ |>.mul (hZ_int a b))
      · have hcW_int : IsIntegral ℤ (S.cW : E) := isIntegral_natCast S.cW
        exact Subring.mem_comap.2 (by simpa [cW2] using algebraMap_mem_Ô.2 (hcW_int.pow (2 * 𝔰.ϱ)))
      · simp [O]
    have h_det :
        ((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * leadingMinor Z j)) =
          (S.cW : E) ^ (𝔰.ϱ * 𝔰.n) * (S.M * (cW2 • paddedLeading j Z).det) := by
      rw [Matrix.det_smul, Fintype.card_fin, det_paddedLeading,
        show cW2 = (S.cW : E) ^ (2 * 𝔰.ϱ) from rfl, ← pow_mul]
      conv_rhs =>
        rw [mul_left_comm (S.M : E), ← mul_assoc, ← mul_assoc _ _ (leadingMinor Z j), ← pow_add,
          show 𝔰.ϱ * 𝔰.n + 2 * 𝔰.ϱ * 𝔰.n = 3 * 𝔰.ϱ * 𝔰.n by ring, mul_assoc]
    rw [hd]
    change algebraMap E (𝔸f E) _ ∈ Ô E
    rw [h_det, map_mul, map_mul, map_pow, map_natCast, map_natCast]
    exact mul_mem (pow_mem (natCast_mem (Ô E) S.cW) _)
      (mul_mem (natCast_mem (Ô E) S.M) hY_scale.det_mem)
  have h_mem (p : S.Classes × S.G E) (hp : p ∈ B) (i : Fin (𝔰.ϱ + 1)) :
      ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • (x p - x p₀)).col i ∈ P := by
    obtain ⟨s, h_over⟩ : ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := hB.mem_termsOver p hp
    obtain ⟨s₀, h_over₀⟩ : ∃ s : S.ResidueGL, p₀.2 ∈ S.termsOver c s p₀.1 := hB.mem_termsOver p₀ hp₀
    have h_zero : yᴴ * ((S.cW : E) ^ 𝔰.ϱ • (x p - x p₀)) = 0 := by
      rw [Matrix.mul_smul, ← conjTranspose_eq_zero, conjTranspose_smul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_sub, Matrix.sub_mul, h_orth p hp, sub_self,
        smul_zero]
    have h_col : yᴴ *ᵥ ((S.cW : E) ^ 𝔰.ϱ • (x p - x p₀)).col i = 0 := funext fun a ↦ by
      simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun₂ h_zero a i
    have h_class_mem :
        ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • (x p - x p₀)).col i ∈ S.classLatticeX₀ c := by
      have h_eq : ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • (x p - x p₀)).col i =
          (S.cW : 𝔸f E) ^ 𝔰.ϱ • (((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i) := by
        ext a; simp [smul_eq_mul]
      rw [h_eq]
      exact col_cW_pow_smul_framePartX₀_sub_mem
        (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p₀ hp₀) h_over₀)
        (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p hp) h_over)
        ((hZ_moved p hp).trans (hZ_moved p₀ hp₀).symm) i
    exact coe_mem_complementLattice h_col h_class_mem
  have h_index : (submoduleIndex (d • P) P : ℝ) = genIndex d.val ^ l :=
    submoduleIndex_smul_complementLattice hy h_rank hd_int
  have h_index_ne : submoduleIndex (d • P) P ≠ 0 := by
    exact_mod_cast h_index.trans_ne (pow_pos (genIndex_pos d) l).ne'
  have h_factor : ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) =
      ENNReal.ofReal ((submoduleIndex (d • P) P : ℝ) ^ card (Fin 𝔰.n)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring
    (fun p i ↦ ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • (x p - x p₀)).col i) h_index_ne h_mem
    fun D hD p₁ hp₁ h_congr ↦ ?_
  -- In one class `D` the parts in `X₀` are congruent modulo `d`; a move removes the difference.
  have h_join : ∀ p ∈ D, ∃ u' ∈ S.classUnipotent₀ c, framePartX₀ (u' * p.2) = x p₁ := by
    intro p hp
    have h_multiple (i : Fin (𝔰.ϱ + 1)) :
        (S.cW : 𝔸f E) ^ 𝔰.ϱ • (((↑) : E → 𝔸f E) ∘ (x p - x p₁).col i) ∈
          d • S.classLatticeX₀ c := by
      obtain ⟨v, hv, h_value⟩ : ∃ v ∈ P, d.val • v =
          ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • (x p - x p₀)).col i -
            ((↑) : E → 𝔸f E) ∘ ((S.cW : E) ^ 𝔰.ϱ • (x p₁ - x p₀)).col i :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h_congr p hp p₁ hp₁ i)
      refine ⟨v, saturatedLattice_le _ _ hv, h_value.trans (funext fun a ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, Matrix.col_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, map_mul, map_pow,
          map_natCast, map_sub]
        ring)⟩
    have h_moved_cellRank (q : S.Classes × S.G E) (hq : q ∈ B) : S.HasCellRank j (u q * q.2) :=
      (h_cellRank q hq).mul_of_mem_classUnipotent₀ (hu q hq)
    have hZ₁ : S.frameProducts (u p₁ * p₁.2) = Z := hZ_moved p₁ (hD hp₁)
    have hZ_eq : S.frameProducts (u p * p.2) = S.frameProducts (u p₁ * p₁.2) :=
      (hZ_moved p (hD hp)).trans hZ₁.symm
    obtain ⟨v, hv, h_moved⟩ : ∃ v ∈ S.classUnipotent₀ c, framePartX₀ (v * (u p * p.2)) = x p₁ :=
      (h_moved_cellRank p₁ (hD hp₁)).exists_framePartX₀_mul_eq_of_sub_mem
        (h_moved_cellRank p (hD hp)) hZ_eq (by rw [hZ₁, hd]) (by rwa [hZ₁]) h_multiple
    exact ⟨v * u p, mul_mem hv (hu p (hD hp)), by rwa [mul_assoc]⟩
  choose! u' hu' h_eq using h_join
  exact (hB.mono hD).encard_le_of_framePartX₀_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hu' (fun p hp q hq ↦ (h_eq p hp).trans (h_eq q hq).symm) hd'

/-- **Lifts of `L`.** -/
lemma IsFrameSet.encard_le_of_le_termLattice (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2)
    {d d' : (𝔸f E)ˣ}
    (hd : d.val = (((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * leadingMinor Z j) : E) : 𝔸f E))
    (hd' : d'.val = (((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) *
        (ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
          (ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) *
            ENNReal.ofReal ((genIndex d'.val ^ 𝔰.n) ^ 𝔰.ϱ))) := by
  -- Sort the rows of the lifts modulo the lattice `K` spanned by the Gram matrix of the basis of
  -- `L`; its index is the square of the discriminant.
  have h_lift : ∀ p ∈ B, ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsLift p.2 y a w :=
    fun p hp ↦ exists_isLift (h_le_termLattice p hp)
  choose! w hw using h_lift
  let K : Submodule (Ô E) (Fin r → 𝔸f E) :=
    colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ
  have h_index : (submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 :=
    submoduleIndex_gram_eq_discriminant_sq hy h_le_classLattice
  have h_index_ne : submoduleIndex K (intVectors (Ô E) (Fin r)) ≠ 0 := by
    exact_mod_cast h_index.trans_ne
      (pow_pos (IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩) 2).ne'
  have h_factor :
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) =
        ENNReal.ofReal ((submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) ^ card (Fin 𝔰.ϱ)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring
    (fun p i ↦ (Matrix.diagonal (fun b : Fin 𝔰.ϱ ↦ S.uFin⁻¹.val ^ (𝔰.ϱ - b.val)) *
      finAdeleMatrix (w p) * a.val) i)
    h_index_ne (fun p hp i ↦ (hw p hp).isIntMatrix i) fun D hD p₁ hp₁ h_congr ↦ ?_
  -- In one class `D` a move gives every frame the lift of `p₁`.
  have h_join : ∀ p ∈ D, ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * p.2))ᴴ * y = -((S.M : E) • ((isotropicRows Z)ᴴ * w p₁)) := by
    intro p hp
    rw [← hZ p (hD hp)]
    exact (hw p (hD hp)).exists_conjTranspose_framePartX₀_mul_eq_neg hy h_le_classLattice
      (h_congr p₁ hp₁ p hp)
  choose! u hu h_eq using h_join
  exact (hB.mono hD).encard_le_of_conjTranspose_mul_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hp₁ hy h_rank hu
    (fun p hp ↦ (h_eq p hp).trans (h_eq p₁ hp₁).symm) hd hd'


/-- The terms of a frame set with one cell rank `j` and one matrix of products `Z`, whose lattices
`L_γ^M` contain a lattice `L` of corank `l` and discriminant at most `b ^ (n³ f)`, number at most
`b ^ ((366 n⁴ + 2 n³ (ϱ + l n + n ϱ)) f)`; here `n = ϱ + 1` is the length of the frame and `f` the
number of infinite places. -/
private lemma IsFrameSet.encard_le_of_frameProducts_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B)
    (hZ : ∀ p ∈ B, S.frameProducts p.2 = S.frameProducts p₀.2) (hy : HasLeftInv y)
    (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ≤ S.discriminantBound)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ ((366 * 𝔰.n ^ 4 +
      2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ)) * numInfPlaces E)) := by
  have hb : 1 ≤ S.b := S.one_le_b
  let N : ℝ := S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E)
  have h_pos : 0 < discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) :=
    IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩
  have h_disc_sq : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 ≤ N := by
    grw [h_disc, discriminantBound, ← pow_mul]
    exact pow_le_pow_right₀ hb (by lia)
  have h_minor : leadingMinor (S.frameProducts p₀.2) j ≠ 0 :=
    (h_cellRank p₀ hp₀).leadingMinor_ne_zero
  have hcW : (S.cW : E) ≠ 0 := Nat.cast_ne_zero.2 S.cW_pos.ne'
  have hM_ne : (S.M : E) ≠ 0 := by simp [S.levelPrime_prime_and_ne, Nat.Prime.ne_zero]
  let d : (𝔸f E)ˣ := principalIdele
    (Units.mk0 ((S.cW : E) ^ (3 * 𝔰.ϱ * 𝔰.n) * (S.M * leadingMinor (S.frameProducts p₀.2) j))
      (mul_ne_zero (pow_ne_zero _ hcW) (mul_ne_zero hM_ne h_minor)))
  let d' : (𝔸f E)ˣ := principalIdele
    (Units.mk0 ((S.cW : E) ^ (5 * 𝔰.ϱ * 𝔰.n) * S.frameModulus j (S.frameProducts p₀.2))
      (mul_ne_zero (pow_ne_zero _ hcW) (S.frameModulus_ne_zero h_minor)))
  have hd_pos : 0 < genIndex d.val := genIndex_pos d
  have hd'_pos : 0 < genIndex d'.val := genIndex_pos d'
  have hd_le : genIndex d.val ≤ N := (hB.near p₀ hp₀).genIndex_M_mul_leadingMinor_le j
  have hd'_le : genIndex d'.val ≤ N := (hB.near p₀ hp₀).genIndex_frameModulus_le
  -- The three rounds, with every index replaced by the common bound `N = b ^ (2 n³ f)`.
  grw [hB.encard_le_of_le_termLattice (d := d) (d' := d') h_cellRank hZ hy h_rank h_le_classLattice
    h_le_termLattice (hd := rfl) (hd' := rfl), h_disc_sq, hd_le, hd'_le]
  simp (disch := positivity) only [← ofReal_mul]
  simp only [N, ← pow_mul, ← pow_add]
  exact le_of_eq (by ring_nf)

/-- **Frames over a lattice.** Let `L ⊆ Λ ∩ X₀` be a lattice of corank `l` and discriminant at most
`b ^ (n³ f)`, and `B` a frame set for the class `c`: near terms `(c', γ)` with `γ` over some block
`(c, s, c')` (that is, `h_c⁻¹ γ h_c'` is integral with reduction `s`), whose frames are different
modulo moves. Suppose that each term has a cell rank `j` and that `L ⊆ L_γ^M`. Then `B` has at most
`b ^ (2000 n⁶ (l + 1) f)` elements. Here `L_γ^M` is the lattice of the `v ∈ Λ ∩ X₀` such that some
vector of `v + M (Λ ∩ X)` is orthogonal to the frame of `γ`, where `Λ` is the lattice of `c`, `X`
the isotropic and `X₀` the anisotropic space; `b = S.b` is the size parameter, `n` the length of the
frame and `f` the number of infinite places. -/
theorem IsFrameSet.encard_le (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j p.2)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c) (h_disc : discriminant r L ≤ S.discriminantBound)
    (h_le_termLattice : ∀ p ∈ B, L ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) := by
  -- Fix the cell rank and the matrix of products; then sort in three rounds.
  have hb : 1 ≤ S.b := S.one_le_b
  obtain ⟨y, a, hy, rfl⟩ : ∃ (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
      HasLeftInv y ∧ colLattice (Ô E) (finAdeleMatrix y * a.val) = L := hL
  choose! rankOf h_rankOf using h_cellRank
  have h_ranks : (Set.range fun p : B ↦ rankOf p).encard ≤
      ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) := by
    grw [Set.encard_le_card, ← varrho_add_two_le_b_pow, ofReal_natCast]
    simp
  let count : ℝ≥0∞ := ENNReal.ofReal (S.b ^ ((366 * 𝔰.n ^ 4 +
    2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ)) * numInfPlaces E))
  have h_one_rank (j : Fin (𝔰.ϱ + 2)) (D : Set (S.Classes × S.G E)) (hD : D ⊆ B)
      (h_cellRank : ∀ p ∈ D, S.HasCellRank j p.2) :
      D.encard ≤ ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) * count := by
    refine encard_le_of_encard_range_le (fun p : D ↦ S.frameProducts p.val.2)
      (hB.mono hD).encard_range_frameProducts_le
      (R := fun p q ↦ S.frameProducts p.2 = S.frameProducts q.2) (fun _ _ h ↦ h) ?_
    intro C hC p₀ hp₀ hZ
    exact (hB.mono (hC.trans hD)).encard_le_of_frameProducts_eq
      (fun p hp ↦ h_cellRank p (hC hp)) hp₀ (fun p hp ↦ hZ p hp p₀ hp₀) hy h_rank
      h_le_classLattice h_disc fun p hp ↦ h_le_termLattice p (hD (hC hp))
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) *
          (ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) * count) := by
        refine encard_le_of_encard_range_le (fun p : B ↦ rankOf p) h_ranks
          (R := fun p q ↦ rankOf p = rankOf q) (fun _ _ h ↦ h) ?_
        intro D hD p₀ hp₀ h_same
        refine h_one_rank (rankOf p₀) D hD fun p hp ↦ ?_
        rw [← h_same p hp p₀ hp₀]
        exact h_rankOf p (hD hp)
    _ = ENNReal.ofReal (S.b ^ ((2 + 270 * 𝔰.n ^ 3 + (366 * 𝔰.n ^ 4 +
          2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ))) * numInfPlaces E)) := by
        simp (disch := positivity) only [count, ← ofReal_mul, ← pow_add]
        ring_nf
    _ ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) :=
        ofReal_le_ofReal (pow_le_pow_right₀ hb (Nat.mul_le_mul_right _ (by lia)))

end Rounds

/-- Let `E` be a CM field with a primitive 5040-th root of unity and `S` admissible filling data
over `E`, of level `M = p₀ p₁` (`S.M`) and size parameter `b = S.b`. Let `Λ` be the lattice of the
class `c`, `X₀` the anisotropic space (of dimension `𝔰.k`), `X` the isotropic space, `n` the length
of the frame and `f` the number of infinite places. Let `L ⊆ Λ ∩ X₀` be a lattice of rank `r`, with
`r + l = 𝔰.k`, and discriminant at most `b ^ (n³ f)`. Then at most `b ^ (2000 n⁶ (l + 1) f)` pairs
`p = (c', γ)` with `S.IsNearTermAt c t p` have `L ⊆ S.termLattice c c' γ`. The condition
`S.IsNearTermAt c t p` says three things. First, `γ` is a near term from `c'` to `c` and is the
representative picked in its double coset. Second, `γ` has some cell rank `j`: from the index `j`
on, the flags of the standard frame and of `γ`'s frame share vectors, and the leading minor of order
`j` of their matrix of products is nonzero. Third, `γ` has label `t`, the position of its reduction
in its coset of `S.reducedImage besselS`, the image in `S.ResidueGL` of the integral points of the
Bessel group. -/
theorem encard_setOf_isNearTermAt_and_le_termLattice_le {c : S.Classes} {r l : ℕ}
    (t : S.reducedImage besselS)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r L ≤ S.discriminantBound) :
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}.encard ≤
      ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) := by
  let B : Set (S.Classes × S.G E) :=
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}
  have h_near : ∀ p ∈ B, S.IsNear p.2 := by
    rintro p ⟨⟨⟨⟨h_near, -⟩, -⟩, -⟩, -⟩
    exact h_near
  have h_over : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := by
    rintro p ⟨⟨-, s, h_over, -⟩, -⟩
    exact ⟨s, h_over⟩
  have h_cellRank : ∀ p ∈ B, ∃ i : Fin (𝔰.ϱ + 2), S.HasCellRank i p.2 := by
    rintro p ⟨⟨⟨-, h_cellRank⟩, -⟩, -⟩
    exact h_cellRank
  -- Terms of one label are determined by their frames modulo moves.
  have h_frames : S.IsFrameSet c B :=
    ⟨h_near, h_over, fun p hp q hq u hu u' hu' ↦ hp.1.eq_of_frameImage_eq hu hu' hq.1⟩
  exact h_frames.encard_le h_cellRank h_rank hL h_le_classLattice h_disc fun p hp ↦ hp.2

end New.Tower.Filling
