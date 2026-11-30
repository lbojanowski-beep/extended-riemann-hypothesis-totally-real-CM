module

public import Lib.General.NumberTheory.EmbeddingsAndDifferent
public import TauCeti.RingTheory.Localization.DenIdeal
import TauCeti.NumberTheory.NumberField.FrequencySum

/-!
# Sums over frequencies

Thin wrappers over `TauCeti.NumberTheory.NumberField.FrequencySum` and
`TauCeti.RingTheory.Localization.DenIdeal` for the denominator ideal and frequency sum bound.
-/

@[expose] public section

open NumberField Finset

noncomputable section

namespace New.Tower

variable {E : Type} [Field E] [NumberField E]

/-- The denominator of `ν`: the ideal of the integers `a` such that `a ν` is integral. -/
abbrev denominator (ν : E) : Ideal (𝓞 E) := Algebra.denIdeal E ν

omit [NumberField E] in
lemma mem_denominator {ν : E} {a : 𝓞 E} :
    a ∈ denominator ν ↔ IsIntegral ℤ (algebraMap (𝓞 E) E a * ν) := by
  rw [denominator, Algebra.mem_denIdeal_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.isIntegral_coe, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩

lemma denominator_ne_bot (ν : E) : denominator ν ≠ ⊥ :=
  Algebra.denIdeal_ne_bot E (nonZeroDivisors (𝓞 E)) ν

variable [PlaceEmbedding E]

/-- Let `E` be a totally complex number field with `f = Core.numInfPlaces E` infinite places. For a
finite set `X ⊂ E`, the sum of `∏_v [ν]_v ^ (-3)` over `ν ∈ X` is at most
`(64 * 38 * e ^ 4) ^ f`. -/
theorem sum_height_inv_cube_le [IsTotallyComplex E] (X : Finset E) :
    ∑ ν ∈ X, (∏ v : InfinitePlace E, (max 1 ‖Φ v ν‖)⁻¹ ^ 6) *
      (Ideal.absNorm (denominator ν) : ℝ)⁻¹ ^ 3 ≤
      (64 * 38 * Real.exp 4) ^ Core.numInfPlaces E := by
  simpa only [PlaceEmbedding.norm_apply] using
    NumberField.sum_prod_inv_max_one_pow_six_mul_inv_absNorm_denIdeal_pow_three_le X

end New.Tower

end
