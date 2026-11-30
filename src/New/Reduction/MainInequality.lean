module

import Mathlib.Data.Rat.Cast.OfScientific
public import New.Reduction.AvgComparison
public import New.Reduction.PrimeSums
import New.Determinant.Twist.LongForms
import New.Reduction.ShortAndEnough

/-!
# The main inequality for a non-Galois extension over `ℚ` (`New.General.star_inequality`)

Proves `D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5` by instantiating
`New.AvgComparisonInputs` (`H1` Theorem 5.1) with `map := D.projectedPoincare`,
`gain := D.gainDivisor`, `sizeLevel := ⊥`, `sizeFn := fun _ ↦ D.shortLogBound`, and the averaged
lower bound `D.integral_forms_long_avg`.
-/

@[expose] public section

namespace New.General
open New

open Real Finset Data Module Submodule

/-- **Main inequality (non-Galois case over `ℚ`).** For admissible data `D`,
`D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5`. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  obtain ⟨h_dim_pos, t, h_translate_budget, h_span_dim⟩ := D.enough_forms
  let sizeError : ℝ := D.f * D.a * D.logB ^ 4
  let indexBudgetPerDim : ℝ := 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit
  let inputs : AvgComparisonInputs :=
    { Source := D.ramifiedSourceForms
      Target := D.targetForms
      Twist := D.MFoldTwist
      Translate := D.chosenGL
      L := D.targetLattice
      integralSrc := D.integralRamified
      map := D.projectedPoincare
      t := t
      main := D.mainAmount
      rem := D.totalRemainder
      loss := sizeError
      ipd := indexBudgetPerDim
      m := D.m
      budget := D.f * D.a * D.logB ^ 5
      share := 4 / D.b ^ 2
      indexPerTranslate := finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)
      sizeLevel := ⊥
      sizeFn := fun _ ↦ D.shortLogBound
      gain := D.gainDivisor
      h_dim_pos := h_dim_pos
      h_short_span := by
        refine eq_top_mono (span_mono ?_) D.span_short_integralRamified_projectedPoincare_eq_top
        rintro φ ⟨hφ_int, hφ_short⟩
        refine ⟨hφ_int, fun s _ σ ↦ ?_⟩
        rw [normSqAt_targetLattice]
        exact hφ_short s σ
      h_size_avg := by
        simpa [avgOver_const, sizeError] using D.shortLogBound_sub_two_mul_gainDivisor_degree_le
      h_index := fun s _ n z hz ↦ D.avgIndexLe_of_mem_image_projectedPoincare s hz
      h_translate_budget := by
        have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
        calc (#t : ℝ) * (finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit))
            = (#t * finrank ℂ D.ramifiedSourceForms : ℝ) * (2 * D.errorUnit) := by ring
          _ ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) * (2 * D.errorUnit) := by
              grw [h_translate_budget]
          _ = D.targetDim * indexBudgetPerDim := by ring
      h_span_dim := h_span_dim
      h_long_forms := fun n y k _ c δ hy hn hc hδ ↦
        D.integral_forms_long_avg hy hn hc hδ
      h_sign := add_nonneg D.mainAmount_nonneg (HasLogBound.pos D).le
      h_share := D.le_of_hasLogBound
      h_budget := D.le_of_hasLogBound }
  exact inputs.main_inequality

end New.General
