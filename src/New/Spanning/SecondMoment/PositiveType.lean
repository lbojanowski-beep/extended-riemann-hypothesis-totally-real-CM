module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Lib.General.LinearAlgebra.IntegralLattices
import TauCeti.GroupTheory.PositiveDefinite.GramSum
import TauCeti.RepresentationTheory.SingularMinor

/-!
# Functions of positive type and singular minors

Thin wrappers over `TauCeti.GroupTheory.PositiveDefinite.GramSum` and
`TauCeti.RepresentationTheory.SingularMinor`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace
open Finset Matrix

namespace New.Tower

variable {G H k n m : Type*} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Field k] [Fintype n] [DecidableEq n] [Fintype m] {u : G → H}

/-- If the inner product of two families of vectors indexed by a finite group `G` has the form
`⟪u a, v b⟫ = f (a⁻¹ * b)`, then `⟪∑ a, u a, ∑ a, v a⟫ = |G| · ∑ s, f s`. -/
lemma inner_sum_sum_eq_card_mul {v : G → H} (f : G → ℂ)
    (h : ∀ a b : G, ⟪u a, v b⟫_ℂ = f (a⁻¹ * b)) :
    ⟪∑ a : G, u a, ∑ a : G, v a⟫_ℂ = Fintype.card G * ∑ s : G, f s :=
  TauCeti.inner_sum_sum_eq_card_mul_sum f h

/-- Let `π` be a representation of a finite group `G` by `n × n` matrices over a field with `q`
elements, and let `π' s` be the inverse transpose of `π s`. Let `A₀` and `A₁` be two `n × m`
matrices, and let `Θ ≥ 0` be of positive type: `Θ (a⁻¹ * b) = ⟪u a, u b⟫`. Suppose that, for every
`v ≠ 0`, each of two sums of `Θ` is at most `Y ≥ 0`: the sum over the `s` with `π s` fixing `A₀ v`,
and the sum over the `s` with `π' s` fixing `A₁ v`. Then `q · Θ {s | det (A₁ᵀ π(s) A₀) = 0} ≤ 2
Θ(G) + q ^ (|m| + |n| / 2) Y`. -/
lemma card_mul_sum_det_eq_zero_le [DecidableEq m] [Fintype k] [DecidableEq k] (π : G →* GL n k)
    (A₀ A₁ : Matrix n m k) {Θ : G → ℝ} (hΘ : ∀ s : G, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) (Y : ℝ) (hY : 0 ≤ Y)
    (h_fix₀ : ∀ v : m → k, v ≠ 0 → ∑ s : G with A₀ *ᵥ v = π s • A₀ *ᵥ v, Θ s ≤ Y)
    (h_fix₁ : ∀ v : m → k, v ≠ 0 →
      ∑ s : G with A₁ *ᵥ v = invTransposeGL (π s) • A₁ *ᵥ v, Θ s ≤ Y) :
    Fintype.card k * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤
      2 * ∑ s : G, Θ s +
        Fintype.card k ^ Fintype.card m * √(Fintype.card k ^ Fintype.card n) * Y := by
  have h_col (g : GL n k) (x : n → k) :
      (g : Matrix n n k) *ᵥ x = x ↔ x = g • x := by
    rw [eq_comm]; rfl
  have h_row (g : GL n k) (x : n → k) :
      x ᵥ* (g : Matrix n n k) = x ↔ x = invTransposeGL g • x := by
    have h_inv : (invTransposeGL g)⁻¹ = transposeGL g := by simp [invTransposeGL, transposeGL]
    have h_act : transposeGL g • x = x ᵥ* (g : Matrix n n k) := by
      change (g : Matrix n n k)ᵀ *ᵥ x = x ᵥ* (g : Matrix n n k)
      rw [mulVec_transpose]
    rw [← h_act, ← h_inv, inv_smul_eq_iff]
  exact TauCeti.PositiveType.card_mul_sum_det_eq_zero_le π A₀ A₁ hΘ hu hY
    (fun v hv ↦ by simpa only [h_col] using h_fix₀ v hv)
    (fun v hv ↦ by simpa only [h_row] using h_fix₁ v hv)

end New.Tower
