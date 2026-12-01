module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RepresentationTheory.Basic
public import Lib.Speed
public import TauCeti.LinearAlgebra.Spreading
public import TauCeti.Analysis.InnerProductSpace.NearIsometry.Basic
import TauCeti.Analysis.InnerProductSpace.NearIsometry.SecondMoment
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Few translates fill

Thin wrappers over `TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace`,
`TauCeti.Analysis.InnerProductSpace.NearIsometry.{Basic,SecondMoment}`,
`TauCeti.LinearAlgebra.Spreading`, and `TauCeti.LinearAlgebra.Dimension.Submodule`.
-/

@[expose] public section

open Module LinearMap Finset TauCeti.UnitarilyInvariantSeminorm

open scoped InnerProductSpace

namespace New.Tower

section Spread

open Submodule

variable {Θ V : Type} [AddCommGroup V] [Module ℂ V]

/-- The maps `B s` spread: for every subspace `F` of `W`, with share `α` of the dimension, the
preimage of `F` under one of them has dimension at most `((1 + α) / 2 + η) dim V`. The share is the
quotient of the two values of `finrank`, so it is `0` if `finrank W = 0`. -/
def IsSpread {W : Type*} [AddCommMonoid W] [Module ℂ W] (B : Θ → V →ₗ[ℂ] W) (η : ℝ) : Prop :=
  ∀ F : Submodule ℂ W, let α : ℝ := finrank ℂ F / finrank ℂ W
  ∃ s : Θ, finrank ℂ (comap (B s) F) ≤ ((1 + α) / 2 + η) * finrank ℂ V

end Spread

section HilbertSchmidt

open Complex

variable {S T T' : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T']

/-- The values of a linear map on an orthonormal basis of the source, as one vector of a Hilbert
space. Its inner product is the Hilbert–Schmidt inner product of maps. -/
noncomputable def hilbertSchmidtVector : (S →ₗ[ℂ] T) →ₗ[ℂ] PiLp 2 fun _ : Fin (finrank ℂ S) ↦
  T where
  toFun A := WithLp.toLp 2 fun i ↦ A (stdOrthonormalBasis ℂ S i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hilbert–Schmidt norm of a linear map. -/
noncomputable def hilbertSchmidtNorm (A : S →ₗ[ℂ] T) : ℝ := ‖hilbertSchmidtVector A‖

private lemma hilbertSchmidtNorm_eq_frobenius (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A = frobenius ℂ S T A := by
  change ‖WithLp.toLp 2 fun i ↦ A (stdOrthonormalBasis ℂ S i)‖ = frobenius ℂ S T A
  rw [PiLp.norm_eq_of_L2, frobenius_apply (stdOrthonormalBasis ℂ S)]

lemma hilbertSchmidtNorm_nonneg (A : S →ₗ[ℂ] T) : 0 ≤ hilbertSchmidtNorm A := norm_nonneg _

/-- The inner product of `hilbertSchmidtVector A` and `hilbertSchmidtVector B`, the vectors of the
values of `A` and `B` on an orthonormal basis, is the trace of `A* B`: the Hilbert–Schmidt inner
product. -/
lemma inner_hilbertSchmidtVector [FiniteDimensional ℂ T] (A B : S →ₗ[ℂ] T) :
    ⟪hilbertSchmidtVector A, hilbertSchmidtVector B⟫_ℂ = trace ℂ S (A.adjoint ∘ₗ B) := by
  rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℂ S), PiLp.inner_apply]
  exact sum_congr rfl fun i _ ↦ (adjoint_inner_right A _ _).symm

lemma hilbertSchmidtNorm_sq_eq_trace [FiniteDimensional ℂ T] (A : S →ₗ[ℂ] T) :
    ((hilbertSchmidtNorm A ^ 2 : ℝ) : ℂ) = trace ℂ S (A.adjoint ∘ₗ A) := by
  rw [hilbertSchmidtNorm_eq_frobenius]
  exact sq_frobenius_eq_trace A

/-- The squared Hilbert–Schmidt norm of `A` is the sum of `‖A (b i)‖ ^ 2` over the vectors `b i` of
any orthonormal basis `b` of `S`. -/
lemma hilbertSchmidtNorm_sq_eq_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ i : ι, ‖A (b i)‖ ^ 2 := by
  rw [hilbertSchmidtNorm_eq_frobenius, sq_frobenius_apply b]

/-- The squared Hilbert–Schmidt norm is the sum of the squared moduli of the matrix entries. -/
lemma hilbertSchmidtNorm_sq_eq_sum_entries [FiniteDimensional ℂ T] {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : OrthonormalBasis ι ℂ S) (c : OrthonormalBasis κ ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ j : κ, ∑ i : ι, ‖⟪A (b i), c j⟫_ℂ‖ ^ 2 := by
  rw [hilbertSchmidtNorm_sq_eq_sum b, sum_comm]
  exact sum_congr rfl fun i _ ↦ (c.sum_sq_norm_inner_left _).symm

lemma hilbertSchmidtNorm_adjoint [FiniteDimensional ℂ T] (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A.adjoint = hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm_eq_frobenius, hilbertSchmidtNorm_eq_frobenius, frobenius_adjoint]

/-- If `‖A x‖ ≤ ‖B x‖` for all `x`, then the Hilbert–Schmidt norm of `A` is at most that of `B`. -/
lemma hilbertSchmidtNorm_le_of_norm_le {A : S →ₗ[ℂ] T} {B : S →ₗ[ℂ] T'}
    (h_le : ∀ x : S, ‖A x‖ ≤ ‖B x‖) :
    hilbertSchmidtNorm A ≤ hilbertSchmidtNorm B := by
  rw [hilbertSchmidtNorm_eq_frobenius, hilbertSchmidtNorm_eq_frobenius]
  exact frobenius_le_frobenius_of_norm_le h_le

/-- `A` is almost an isometry from below in mean square, with the error `ε`: on every subspace `U`
its squared Hilbert–Schmidt norm `‖A pr_U‖²` is at least `dim U - ε dim S`. -/
def IsNearIsometry (A : S →ₗ[ℂ] T) (ε : ℝ) : Prop :=
  LinearMap.IsNearIsometry A ε

/-- If the squared Hilbert–Schmidt norm of `A* A - 1` is at most `ε² dim S`, then
`IsNearIsometry A ε`: on every subspace `U` the squared Hilbert–Schmidt norm of `A` is at least
`dim U - ε dim S`. -/
lemma isNearIsometry_of_hilbertSchmidtNorm_le [FiniteDimensional ℂ T] {A : S →ₗ[ℂ] T} {ε : ℝ}
    (hε : 0 ≤ ε)
    (h_defect : hilbertSchmidtNorm (A.adjoint ∘ₗ A - 1) ^ 2 ≤ ε ^ 2 * finrank ℂ S) :
      IsNearIsometry A ε :=
  LinearMap.isNearIsometry_of_sq_frobenius_le hε (by rwa [← hilbertSchmidtNorm_eq_frobenius])

/-- A near isometry with the error `ε` is one with any larger error. -/
lemma IsNearIsometry.mono {A : S →ₗ[ℂ] T} {ε ε' : ℝ} (hA : IsNearIsometry A ε) (h_le : ε ≤ ε') :
    IsNearIsometry A ε' :=
  LinearMap.IsNearIsometry.mono hA h_le

/-- Let `pr₀` be any endomorphism. If `pr₀ B` is almost an isometry from below in mean square, with
an error `ε` below `1`, and the source `S` is not zero, then the range of `pr₀` is not zero. -/
lemma IsNearIsometry.finrank_range_pos [FiniteDimensional ℂ T] [Nontrivial S] {pr₀ : T →ₗ[ℂ] T}
    {B : S →ₗ[ℂ] T} {ε : ℝ} (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε) (hε : ε < 1) :
    0 < finrank ℂ (range pr₀) := by
  refine Nat.pos_of_ne_zero fun h_zero ↦ ?_
  obtain rfl : pr₀ = 0 := range_eq_bot.1 (Submodule.finrank_eq_zero.1 h_zero)
  exact LinearMap.IsNearIsometry.ne_zero h_isom hε (by simp)

/-- For an orthogonal projection `p` and any `q`: in squared Hilbert–Schmidt norm, the part
`(1 - p q) A` that `p q` misses is at most the sum of the parts that `p` and `q` miss. -/
lemma hilbertSchmidtNorm_one_sub_mul_comp_sq_le {p : T →ₗ[ℂ] T} (hp : p.IsSymmetricProjection)
    (q : T →ₗ[ℂ] T) (A : S →ₗ[ℂ] T) : hilbertSchmidtNorm ((1 - p * q) ∘ₗ A) ^ 2 ≤
      hilbertSchmidtNorm ((1 - p) ∘ₗ A) ^ 2 + hilbertSchmidtNorm ((1 - q) ∘ₗ A) ^ 2 := by
  simp only [hilbertSchmidtNorm_eq_frobenius]
  exact sq_frobenius_one_sub_mul_comp_le hp q A

/-- Let `IsNearIsometry A ε`: `dim U - ε dim S ≤ ‖A pr_U‖²` in Hilbert–Schmidt norm for all
subspaces `U`. If an orthogonal projection `pr` misses at most `δ dim S` of the squared norm of
`A`, then `IsNearIsometry (pr A) (ε + δ)`. -/
lemma IsNearIsometry.proj_comp [FiniteDimensional ℂ T] {A : S →ₗ[ℂ] T} {ε δ : ℝ}
    (hA : IsNearIsometry A ε) {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (h_rest : hilbertSchmidtNorm ((1 - pr) ∘ₗ A) ^ 2 ≤ δ * finrank ℂ S) :
    IsNearIsometry (pr ∘ₗ A) (ε + δ) :=
  LinearMap.IsNearIsometry.comp_of_isSymmetricProjection hA hpr
    (by rwa [← hilbertSchmidtNorm_eq_frobenius])

variable {Γ : Type} [Group Γ] {ρ : Representation ℂ Γ T}

private lemma norm_rep_of_unitary (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (s : Γ) (x : T) : ‖ρ s x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]

lemma adjoint_rep_of_unitary [FiniteDimensional ℂ T]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : Γ) :
    (ρ s).adjoint = ρ s⁻¹ :=
  ρ.adjoint_eq_inv (norm_rep_of_unitary hρ) s

/-- Let `ρ` be a unitary representation of `Γ` on `T`. The inner product of `s B B* s⁻¹` and
`t B B* t⁻¹` in Hilbert–Schmidt norm is the squared Hilbert–Schmidt norm of `B* s⁻¹ t B`. -/
lemma inner_hilbertSchmidtVector_translate [FiniteDimensional ℂ T]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (B : S →ₗ[ℂ] T) (s t : Γ) :
    ⟪hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ B) ∘ₗ (ρ t ∘ₗ B).adjoint)⟫_ℂ =
      (hilbertSchmidtNorm (B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B) ^ 2 : ℝ) := by
  rw [inner_hilbertSchmidtVector, hilbertSchmidtNorm_eq_frobenius]
  exact TauCeti.trace_adjoint_comp_eq_sq_frobenius_adjoint_comp_comp
    (norm_rep_of_unitary hρ) B s t

/-- **One translate.** Let a finite group `Γ` act unitarily on `T` by `ρ`, and let `pr₀` be the
orthogonal projection onto a stable subspace `T₀`, so that `pr₀ s = s pr₀`. Suppose that `pr₀ B` is
almost an isometry in mean square with the error `ε`, and that `dim T₀` times the mean of
`‖B* s B‖²` is at most `(1 + ε) (dim S)²`. Then the maps `pr₀ s B` spread (`IsSpread`). -/
theorem isSpread_of_second_moment [FiniteDimensional ℂ T] [Fintype Γ]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    IsSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) (3 / 2 * ε) := by
  set T₀ : Submodule ℂ T := range pr₀
  have h_star (x : T) : T₀.starProjection x = pr₀ x := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := T₀)
      (mem_range_self pr₀ x) ?_
    rintro _ ⟨y, rfl⟩
    simp [← hpr₀.isSymmetric _ y, ← mul_apply_eq_comp pr₀ pr₀, hpr₀.isIdempotentElem.eq]
  have h_proj_eq : (T₀.orthogonalProjectionOnto : T →ₗ[ℂ] T₀) = pr₀.rangeRestrict := by
    ext x
    rw [ContinuousLinearMap.coe_coe, ← Submodule.starProjection_apply]
    exact h_star x
  have h_comm' (s : Γ) (x : T) : T₀.starProjection (ρ s x) = ρ s (T₀.starProjection x) := by
    rw [h_star, h_star, ← mul_apply_eq_comp, (h_comm s).eq, mul_apply_eq_comp]
  have h_isom' : ((T₀.orthogonalProjectionOnto : T →ₗ[ℂ] T₀) ∘ₗ B).IsNearIsometry ε := by
    rw [LinearMap.isNearIsometry_iff]
    intro U
    have h_eq : (pr₀ ∘ₗ B) ∘ₗ (U.starProjection : S →ₗ[ℂ] S) =
        T₀.subtypeₗᵢ.toLinearMap ∘ₗ
          (((T₀.orthogonalProjectionOnto : T →ₗ[ℂ] T₀) ∘ₗ B) ∘ₗ (U.starProjection : S →ₗ[ℂ] S)) := by
      ext x
      simp [h_proj_eq]
    have hU := LinearMap.isNearIsometry_iff.1 h_isom U
    rwa [h_eq, LinearMap.frobenius_linearIsometry_comp] at hU
  have h_spread := TauCeti.isSpread_of_sum_sq_frobenius_le (norm_rep_of_unitary hρ) h_comm' hε h_isom'
    (by simpa only [hilbertSchmidtNorm_eq_frobenius] using h_moment)
  rw [h_proj_eq, TauCeti.isSpread_iff] at h_spread
  exact h_spread

end HilbertSchmidt

section FewTranslates

open Submodule Real

variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- **Few maps span almost everything.** Let `V` and `W` be nonzero finite-dimensional spaces, let
`0 < ε < 1 / 16`, and let the maps `B s : V → W` spread with the error `3 ε / 2`. Then the images of
at most `(5/2) (1 + log (1 / (16 ε))) dim W / dim V` of them span a subspace of dimension at least
`(1 - 16 ε) dim W`. -/
theorem IsSpread.exists_few_le_finrank_iSup_range [Nontrivial V] {B : Θ → V →ₗ[ℂ] W} {ε : ℝ}
    (h_spread : IsSpread B (3 / 2 * ε))
    (_hW : 0 < finrank ℂ W) (hε : 0 < ε) (hε_lt : ε < 1 / 16) :
    ∃ t : Finset Θ,
      #t * finrank ℂ V ≤ 5 / 2 * (1 + log (16 * ε)⁻¹) * finrank ℂ W ∧
      (1 - 16 * ε) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, range (B s)) :=
  (TauCeti.isSpread_iff.2 h_spread).exists_card_mul_finrank_le_and_le_finrank_biSup_range
    finrank_pos hε hε_lt

/-- Restricting finitely many maps to a subspace `U` lowers the dimension of the span of their
images by at most the codimension of `U` for each map. -/
lemma finrank_biSup_range_le (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (U : Submodule ℂ V) :
    finrank ℂ ↥(⨆ s ∈ t, (B s).range) ≤
      finrank ℂ ↥(⨆ s ∈ t, U.map (B s)) + #t * (finrank ℂ V - finrank ℂ U : ℝ) := by
  have h := TauCeti.finrank_biSup_range_le B t U
  have hU : finrank ℂ U ≤ finrank ℂ V := U.finrank_le
  have h' : (finrank ℂ ↥(⨆ s ∈ t, (B s).range) : ℝ) ≤
      finrank ℂ ↥(⨆ s ∈ t, U.map (B s)) + #t * ((finrank ℂ V - finrank ℂ U : ℕ) : ℝ) := by
    exact_mod_cast h
  rwa [Nat.cast_sub hU] at h'

end FewTranslates

end New.Tower
