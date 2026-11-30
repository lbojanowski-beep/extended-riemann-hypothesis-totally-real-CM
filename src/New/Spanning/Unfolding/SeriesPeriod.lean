module

public import New.Spanning.Unfolding.TowerSeriesPeriod
public import New.Spanning.Unfolding.FillingAdmissible
public import New.UpperBound.Objects.PoincareMap

/-!
# The Poincaré map as a Poincaré series of the Bessel function (`New.General.Data` tail)

The abstract `Fits.exists_integral_poincareSeries_eq_period` unfolding theorem is imported from
`New.Spanning.Unfolding.TowerSeriesPeriod`; this file applies it to `D : New.General.Data P` to define
`D.besselPoint`, `D.besselForm`, and `D.poincare`.
-/

@[expose] public section

noncomputable section

namespace New.General.Data

open New

variable {P : Parameters} (D : Data P)

/-- Let `D` be admissible data for the parameters `P`. They give the CM field `D.E`, the hermitian
spaces `X₀` and `Y₀`, the source forms and the filling data `D.filling` with their Bessel function.
For a real point `g` of the unitary group of `Y₀` and a linear form `t` on the space of values of
the source forms, `D.poincareAt g t φ` is the form on `Y₀` of the chosen type and level whose
Petersson product with every such form is the Bessel period of the source form `φ` (Riesz
representation). There are `g` and `t` such that, for every `φ`, it is the Poincaré series of the
Bessel function with the coefficients `D.sourceFormCoords φ`: the values at the class
representatives of the translate of `φ` by the central element `D.latticeScale 0`, in the
coordinates of the Bessel function. -/
theorem exists_poincareAt_eq_poincareMap_comp :
    ∃ (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ),
      D.poincareAt g t = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap := by
  -- Both forms have the same inner product, the Bessel period, with every form `y`.
  obtain ⟨g, t, h_period⟩ := D.filling_fits.exists_integral_poincareSeries_eq_period
    (by
      simp [gradingY, filling, M, field]
      rw [mul_assoc, mul_assoc, ← div_div, div_self WeilData.j_ne_zero, one_div]
      simp only [mul_inv_rev]
      ac_rfl)
  refine ⟨g, t, LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_⟩
  have hf_level : HasLevel (star (y.val : New.G D.E (D.signsY 0) → ℂ))
      D.filling.stdPrincipalLevel.toSubgroup := fun k hk x ↦
    congrArg star <| (congrFun (congrArg Subtype.val (y.property ⟨k, hk⟩)) x).trans (by simp)
  have h_back : algFormRep D.columnCount 0 (scalarFin (D.X 0) (D.latticeScale 0))⁻¹
      (D.centralRep (D.latticeScale 0) φ).val = φ.val :=
    (algFormRep D.columnCount 0).inv_self_apply _ φ.val
  refine (D.inner_poincareAt g t φ y).trans ?_
  rw [← h_back]
  refine (h_period (D.centralRep (D.latticeScale 0) φ) y.val.property.conj hf_level).symm.trans ?_
  change _ = inner ℂ y (D.filling_fits.poincareMap (D.sourceFormCoords φ))
  rw [← D.filling_fits.coe_poincareMap]
  rfl

/-- A chosen real point `g` at which, for a suitable linear form `t`, the form `D.poincareAt g t φ`
that represents the Bessel period of every source form `φ` is the Poincaré series of the Bessel
function. -/
def besselPoint : GInf D.E (D.signsY 0) := D.exists_poincareAt_eq_poincareMap_comp.choose

/-- A chosen linear form for which, at the point `D.besselPoint`, the Bessel period is represented
by the Poincaré series. -/
def besselForm : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ :=
  D.exists_poincareAt_eq_poincareMap_comp.choose_spec.choose

/-- The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
def poincare : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.poincareAt D.besselPoint D.besselForm

/-- The Poincaré map sends a source form `φ` to the Poincaré series of the Bessel function with the
coefficients `D.sourceFormCoords φ`, the values at the class representatives of the central
translate of `φ` by `D.latticeScale 0`. -/
theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap :=
  D.exists_poincareAt_eq_poincareMap_comp.choose_spec.choose_spec

end New.General.Data

end
