module

public import New.UpperBound.Objects.Rows
public import New.UpperBound.Seesaw.TowerEdgePairEvaluation

/-!
# Gradings of the spaces `Y_k` and finite evaluation of consecutive edge pairs

The Data-free finite zero-term and double-lift evaluation machinery is imported directly from
`New.UpperBound.Seesaw.TowerEdgePairEvaluation`. This module retains only the `New.General.Data`
instantiation: the gradings `D.gradingY`, `D.lastGrading`, `D.doubleLiftEvalY`,
`D.residueMatrixCount`, `D.translatedPointDatumY`, and `D.evaluatedDatum`.
-/

@[expose] public section

noncomputable section

namespace New.General.Data

open _root_.New.Seesaw _root_.New.Tower.Seesaw _root_.New.General.Seesaw _root_.New.WeilData NeZero

variable {P : Parameters} {D : Data P}

/-- The grading of `Y_k` as `X_k` plus a string of length `2 ϱ + 1 - k`, indexed by
`D.indexEquivY k`. As `D.m = 2 ϱ + 2`, the hypothesis says `k < D.m` and the length is
`D.m - 1 - k`. The constant of the generic character, `-(j * (D.M * D.deltaE))⁻¹` with
`j` the purely imaginary element of `New.WeilData`, does not depend on `k`. -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) :
    Grading (D.spaceY k) D.N (D.X k) (2 * D.ϱ + 1 - k) where
  indexEquiv := D.indexEquivY k (by grind)
  gram_eq := D.spaceY_gram_eq k (by grind)
  N_ne_zero_and_star_eq := by simp [ne]
  genericConst :=
    ⟨-(j * (D.M * (D.deltaE : D.E)))⁻¹, by
      have hδ_ne : (D.deltaE : D.E) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.2 D.deltaE_ne_zero
      have hδ_star : star (D.deltaE : D.E) = -(D.deltaE : D.E) := by
        rw [← coe_star_ringOfIntegers, D.star_deltaE]
        exact map_neg (algebraMap (NumberField.RingOfIntegers D.E) D.E) _
      simp [ne, hδ_ne, hδ_star, j_ne_zero]⟩

/-- For `M = D.m`, the grading of `Y_M` (whose Gram matrix is `1`) as `D.InitIndex M`, a set of
`n_M - 1` indices in grade 0, plus a string of length 0. -/
def lastGrading {M : ℕ} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 :=
  e ▸ { indexEquiv := (Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).trans D.lastIndexEquiv.symm
        gram_eq := D.isStd_spaceY_last.std_induction
          (funext₂ (by simp [gradedGram, Matrix.one_apply]))
        N_ne_zero_and_star_eq := by simp [ne]
        genericConst := ⟨1, by simp⟩ }

/-- The finite evaluation `New.Tower.Seesaw.DoubleLiftData.finEval` of the double lift
Y_{2i} → Y_{2i+1} → Y_{2i+2}: for the middle double lift if i < ϱ, the last double lift if i = ϱ,
and 0 beyond. -/
def doubleLiftEvalY (i : ℕ) :=
  if _ : i < D.ϱ then
    (middleDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2))
      ⟨by grind, by grind, by grind, by simp [gradingY]⟩ (by simp; grind) (by grind)).finEval
  else if _ : D.ϱ = i then
    -- the last pair, which ends in the space with the trivial grading
    (lastDoubleLift (p := (D.piN : D.E)) (D.gradingY (2 * i)) (D.gradingY (2 * i + 1))
      (D.lastGrading (M := 2 * i + 2) (by grind))
      ⟨by grind, by grind, by grind, by simp [gradingY]⟩ (by simp; grind)
      (by exact_mod_cast D.piN_mul_star) (by grind)).finEval
  else 0

/-- The natural number `M ^ (f n²)`, with `M = p₀ p₁`, `f` the number of infinite places of `E` and
`n = n_m` the rank `D.n D.m`. -/
abbrev residueMatrixCount : ℕ := D.M ^ (D.f * D.n D.m ^ 2)

/-- For finite adelic points `y k` of the unitary groups, the datum `New.Data.pointDatumY ϑ k` on
Hom(Y_k, Y_{k+1}) moved by `(y k, y (k + 1))` under the finite Weil representation
`New.Tower.Seesaw.liftWeilFin` with the character `D.chainChar ϑ (k + 1)` of lift `k + 1`. -/
def translatedPointDatumY (ϑ : D.TameChar) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

/-- The finite evaluation `New.Data.doubleLiftEvalY` of pair i on the data of lifts 2i+1 and 2i+2,
moved by (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `New.Data.translatedPointDatumY`. -/
def evaluatedDatum (ϑ : D.TameChar) y (i : ℕ) :=
  D.doubleLiftEvalY i
    (arrowProduct (translatedPointDatumY ϑ y (2 * i)).1 (translatedPointDatumY ϑ y (2 * i + 1)).1)

end New.General.Data

end
