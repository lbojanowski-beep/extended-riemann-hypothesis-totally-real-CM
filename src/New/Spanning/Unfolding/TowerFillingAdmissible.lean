module

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Rat.Cast.OfScientific
public import Lib.Adelic.AutomorphicForms.RealConvolution
public import Lib.Adelic.Unitary.CongruenceLevels
public import New.Spanning.Unfolding.TowerFrameMass
import Lib.SiegelWeil.Mass
public import New.Spanning.Unfolding.PoincareSeries
public import New.UpperBound.Seesaw.TowerEdgePairEvaluation
public import New.UpperBound.Size.TowerShortColumns
import Lib.GLn.SchurModule.SchurMatrix
import Lib.General.Groups.IndexOfProduct
import Lib.Weil.DualPair.FiniteAction
import New.Spanning.Unfolding.Climbing
import New.Spanning.Unfolding.ReducedGroups

/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D : New.Tower.Data P`, this file shows directly that `D.filling` fits
`D.spaceY 0` (`D.filling_fits`), proves the Bessel coordinate/degree/second-moment/Siegel bounds
directly on `D`, and provides the unconditional `Filling.IsAdmissible` instance `D.isAdmissible`.
-/

@[expose] public section

noncomputable section

/-! ## Fit to Y₀ and source forms in coordinates -/

namespace New.Tower.Data

open Matrix Shape Unitary Units _root_.New.Tower.Filling

variable {P : Parameters} (D : Data P)

/-- The filling data of `D` fit the hermitian space `Y₀ = D.spaceY 0` in the sense of
`New.Tower.Filling.Fits`. -/
lemma filling_fits :
    D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ := by
  obtain ⟨γ, hγ_red, (hγ : (D.spaceY 0).xFin.val =
      gradedLatticeBasis D.shape.towerBesselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0)
          D.uFin *
        γ.val.val)⟩ :=
    D.exists_spaceY_xFin_eq 0 (by linarith [D.ten_thousand_le_m])
  have h_lat :
      gradedLatticeBasis D.shape.towerBesselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0)
          D.uFin =
        (Unitary.toUnits (D.latticeScale 0) •
            (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).val *
          D.filling.latticeBasis).val := by
    have h_embed (a : Gf D.E D.shape.κ) : (toBesselH D.shape (D.N : 𝔸f D.E) a).val.val =
        fromBlocks 1 0 0 (fromBlocks (fromBlocks a.val.val 0 0 1) 0 0 1) := rfl
    have h_unit (c : 𝔸f D.E) : (D.latticeScale 0).val * (star (D.latticeScale 0).val * c) = c := by
      simp [← mul_assoc]
    have h_diagU : D.filling.diagU.val = Matrix.diagonal (fun k ↦ (D.filling.diagEntries k).val) :=
      rfl
    have h_odd : Odd (2 * D.ϱ + 1) := ⟨D.ϱ, rfl⟩
    have h_str_inl (a : Fin D.ϱ) :
        D.uFin ^ _root_.New.Tower.stringExponent (2 * D.ϱ + 1) a.val =
          (D.uFin ^ (D.ϱ - a.val))⁻¹ := by
      have := a.isLt
      rw [show _root_.New.Tower.stringExponent (2 * D.ϱ + 1) a.val = -((D.ϱ - a.val : ℕ) : ℤ) by
        simp only [_root_.New.Tower.stringExponent]; omega, _root_.zpow_neg, zpow_natCast]
    have h_str_mid :
        D.uFin ^ _root_.New.Tower.stringExponent (2 * D.ϱ + 1) D.ϱ = 1 := by
      rw [show _root_.New.Tower.stringExponent (2 * D.ϱ + 1) D.ϱ = 0 by
        simp only [_root_.New.Tower.stringExponent]; omega, zpow_zero]
    have h_str_inr (a : Fin D.ϱ) :
        D.uFin ^ _root_.New.Tower.stringExponent (2 * D.ϱ + 1) (2 * D.ϱ - a.val) =
          D.uFin ^ (D.ϱ - a.val) := by
      have := a.isLt
      rw [show _root_.New.Tower.stringExponent (2 * D.ϱ + 1) (2 * D.ϱ - a.val) = ((D.ϱ - a.val : ℕ) : ℤ) by
        simp only [_root_.New.Tower.stringExponent]; omega, zpow_natCast]
    rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_embed, ← map_inv, Filling.latticeBasis,
      Units.val_mul, h_diagU, ← Matrix.mul_assoc]
    simp [h_unit, h_odd, ← ext_iff, filling, besselLatticeBasis, diagEntries,
      _root_.New.Filling.scaleAt, fromBlocks_multiply, scalarFin, ← Unitary.star_eq_inv,
      Shape.towerBesselIndexEquiv, gradedLatticeBasis, diagonal_apply, smul_def, Matrix.mul_diagonal,
      Matrix.one_apply, Fin.ext_iff, Fin.val_rev, h_str_inl, h_str_mid, h_str_inr,
      mul_comm D.piNIdele⁻¹.val (star D.piNIdele⁻¹.val)]
    and_intros <;> grind
  rw [h_lat] at hγ
  exact
    { isDiscreteSeriesBessel := D.isDiscreteSeriesBessel_filling_besselSystem
      index_eq := rfl
      isIdempotentKernel := D.isCuspKernel_typeKernel_paramW.toIsIdempotentKernel
      exists_point_eq := ⟨γ, fun i w ↦ hγ_red ⟨i, w⟩, toUnits (D.latticeScale 0), Units.ext hγ⟩
      central a := (Seesaw.commute_scalarFin a).inv_left }

/-- Coordinates of source forms via central translation by `D.latticeScale 0` and
`D.filling_fits`. -/
def sourceFormCoords :
    ↥D.SourceForm ≃ₗ[ℂ] EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) :=
  (LinearEquiv.ofLinearMap (D.centralRep (D.latticeScale 0)) (D.centralRep (D.latticeScale 0)⁻¹)
    (LinearMap.ext fun φ ↦ by
      change (D.centralRep (D.latticeScale 0) * D.centralRep (D.latticeScale 0)⁻¹) φ = φ
      rw [← map_mul, mul_inv_cancel, map_one]; rfl)
    (LinearMap.ext fun φ ↦ by
      change (D.centralRep (D.latticeScale 0)⁻¹ * D.centralRep (D.latticeScale 0)) φ = φ
      rw [← map_mul, inv_mul_cancel, map_one]; rfl)) ≪≫ₗ D.filling_fits.sourceFormCoords

end New.Tower.Data

/-!
## Bessel systems: number of coordinates, target parameter and degree
-/

section DegreeBounds

open Nat Finset Real

namespace New.Tower.Data

variable {P : Parameters} (D : Data P)

/-- At each infinite place `v`, the Bessel system of `D` has at most `(k + a) ^ k` coordinates. -/
lemma card_besselSystem_le_add_pow (v : D.Φ) :
    Fintype.card (D.filling.besselSystem v).Index ≤ (D.k + D.a) ^ D.k := by
  obtain ⟨A, A', hAA', hA'A, -⟩ :=
    (D.filling_fits.isDiscreteSeriesBessel v).exists_conj_rep_eq_schur
  have h_degree : D.columnCount v 1 ≤ D.a := by
    by_cases hv : v ∈ D.aPlaces <;> simp [columnCount, hv]
  have one_lt_k : 1 < D.k := D.nat_lt_of_hasLogBound
  have h_row (i : ℕ) (_ : 0 < i) (hi_lt : i < Fintype.card (D.X 0)) :
      D.columnCount v i = if i = 1 then D.columnCount v 1 else 0 := by
    rw [D.card_X₀] at hi_lt
    by_cases hi_one : i = 1 <;> simp [columnCount, hi_one, hi_lt.ne, hi_lt.not_gt]
  obtain ⟨(e : WeylIndexFamily (fun _ ↦ D.X 0) (fun _ ↦ D.columnCount v) ≃
      Monomials (D.X 0) (D.columnCount v 1)), -⟩ :=
    exists_equiv_schur_one_row_eq_symPowMatrix (.refl (D.X 0))
      (one_lt_k.trans_eq D.card_X₀.symm) h_row
  calc Fintype.card (D.filling.besselSystem v).Index
    _ = #((univ : Finset (D.X 0)).finsuppAntidiag (D.columnCount v 1)) := by
      rw [A'.square_of_invertible A hA'A hAA', ← Finset.card_eq_of_equiv_fintype e.symm]
    _ = (D.k + D.columnCount v 1 - 1).choose (D.columnCount v 1) := by
      rw [card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, D.card_X₀]
    _ ≤ (D.k + D.columnCount v 1).choose D.k := by grw [sub_le, choose_symm_add]
    _ ≤ (D.k + D.a) ^ D.k := by grw [choose_le_pow, h_degree]

/-- At each infinite place `v`, the number of coordinates of the Bessel system is at most `b^(2k)`. -/
lemma card_besselSystem_le_pow (v : D.Φ) :
    (Fintype.card (D.filling.besselSystem v).Index : ℝ) ≤ D.b ^ (2 * D.k) := by
  calc (Fintype.card (D.filling.besselSystem v).Index : ℝ)
    _ ≤ (D.k + D.a : ℝ) ^ D.k := mod_cast D.card_besselSystem_le_add_pow v
    _ ≤ (D.b ^ 2) ^ D.k := pow_le_pow_left₀ (by positivity) D.le_of_hasLogBound _
    _ = D.b ^ (2 * D.k) := (pow_mul _ _ _).symm

/-- The tensor product of the Bessel systems has at most `b ^ (2 k f)` coordinates. -/
lemma card_besselCoord_le_pow :
    (Fintype.card D.filling.BesselCoord : ℝ) ≤ D.b ^ (2 * D.k * D.f) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ _v : D.Φ, D.b ^ (2 * D.k) := by
      gcongr with v
      exact D.card_besselSystem_le_pow v
    _ = D.b ^ (2 * D.k * D.f) := by rw [prod_const, Finset.card_univ, ← pow_mul]

/-- `d ((k - 1)!)^f ≤ (b^{5/4})^{k f}`, where `d = Fintype.card D.filling.BesselCoord`. -/
lemma card_besselCoord_mul_factorial_le :
    (Fintype.card D.filling.BesselCoord * (D.k - 1)! ^ D.f : ℝ) ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by
  have h_coords : Fintype.card D.filling.BesselCoord ≤ ((D.k + D.a) ^ D.k) ^ D.f := by
    simpa [Fintype.card_pi] using prod_le_pow_card univ _ _ fun v _ ↦
      D.card_besselSystem_le_add_pow v
  have h_factorial : (D.k - 1)! ≤ D.k ^ D.k := by grw [sub_le, factorial_le_pow]
  have h_size : (D.k + D.a : ℝ) * D.k ≤ √√D.b ^ 5 := D.le_of_hasLogBound
  calc
    _ ≤ ((D.k + D.a : ℝ) ^ D.k) ^ D.f * ((D.k : ℝ) ^ D.k) ^ D.f := by
      exact_mod_cast Nat.mul_le_mul h_coords (Nat.pow_le_pow_left h_factorial D.f)
    _ = (((D.k + D.a : ℝ) * D.k) ^ D.k) ^ D.f := by simp [mul_pow]
    _ ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by gcongr

/-- For `i < l`, `D.targetParameter v i - D.targetParameter v l ∈ [1, D.liftWeight (l+2-k) v]`. -/
lemma targetParameter_sub_mem_Icc (v : D.Φ) {i l : ℕ} (hil : i < l) :
    (D.targetParameter v i - D.targetParameter v l : ℝ) ∈ Set.Icc 1
      ↑(D.liftWeight (l + 2 - D.k) v) := by
  have h_anti : D.targetParameter v l < D.targetParameter v i :=
    D.targetParameter_strictAnti v hil
  rw [Set.mem_Icc]
  norm_cast
  grind [targetParameter_eq]

/-- Formula for `D.filling.besselDegree` as exponential of sum over infinite places. -/
lemma filling_besselDegree_eq_exp_sum :
    D.filling.besselDegree = exp (∑ v : D.Φ, ∑ l ∈ Ico (D.k - 1) D.r,
      (∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) - Real.log l !)) := by
  push_cast [Filling.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq,
    ↓D.card_rowIndex, exp_sum, exp_sub, weylDimensionPoly, ↓D.paramW_lt_iff, paramW]
  congr! with v
  simp [prod_comm, prod_filter, reindex_equiv D.basisNumber.symm, prod_fin_eq_prod_range,
    ← mem_range, ← prod_div_distrib]
  refine prod_congr_of_eq_on_inter (fun l hl _ ↦ ?_)
    (fun l hl hl' ↦ absurd (mem_range.2 (mem_Ico.1 hl).2) hl') (fun l hl _ ↦ ?_)
  · field_simp
    norm_cast
    rw [min_eq_right (mem_range.1 hl).le,
      prod_congr rfl (g := fun i ↦ ((l - 1 - i : ℕ) : ℤ) + 1)
        fun i hi ↦ by grind [targetParameter_eq]]
    simp [prod_range_reflect (fun i : ℕ ↦ (i : ℤ) + 1), ← prod_range_add_one_eq_factorial]
  · rw [min_eq_right (mem_range.1 hl).le, exp_log (mod_cast l.factorial_pos)]
    refine congrArg (· / (l ! : ℝ)) (prod_congr rfl fun i hi ↦ ?_)
    rw [exp_log (one_pos.trans_le (D.targetParameter_sub_mem_Icc v (mem_range.1 hi)).1)]
    ring

/-- Two-sided log bound for `D.filling.besselDegree`. -/
lemma log_filling_besselDegree_mem_Icc :
    Real.log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, Real.log l ! ∈ Set.Icc
      (∑ v : D.Φ, D.m * ((D.k - 1) * Real.log (D.weight v)))
      (∑ v : D.Φ, D.m * (D.r * (Real.log (D.weight v) + D.x⁻¹))) := by
  have deg_eq := D.filling_besselDegree_eq_exp_sum
  have h_low (v : D.Φ) (l : ℕ) (hl : l ∈ Ico (D.k - 1) D.r) :
      (D.k - 1) * Real.log (D.weight v) ≤
        ∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) := by
    have h_diff (i : ℕ) (hi : i ∈ range (D.k - 1)) :
        (D.weight v : ℝ) ≤ D.targetParameter v i - D.targetParameter v l :=
      (D.weight_le_liftWeight_sub 0 v).trans (by norm_cast; grind [targetParameter_eq])
    calc
      _ ≤ ∑ i ∈ range (D.k - 1), log (D.targetParameter v i - D.targetParameter v l) := by
        simpa using sum_le_sum fun i hi ↦ log_le_log (Data.HasLogBound.pos D) (h_diff i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (mem_Ico.1 hl).1) fun i hi _ ↦
        log_nonneg (D.targetParameter_sub_mem_Icc v (mem_range.1 hi)).1
  have h_up (v : D.Φ) (l : ℕ) (hl : l ∈ Ico (D.k - 1) D.r) :
      ∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) ≤
        D.r * (Real.log (D.weight v) + D.x⁻¹) := by
    have hr_sub_le : (l + 2 - D.k : ℕ) ≤ 2 * D.m := by
      have := D.r_add_one
      have := (mem_Ico.1 hl).2
      omega
    calc
      _ ≤ ∑ i ∈ range l, Real.log (D.liftWeight (l + 2 - D.k) v) := sum_le_sum fun i hi ↦ by
        obtain ⟨h_one_le, h_le_w⟩ := D.targetParameter_sub_mem_Icc v (mem_range.1 hi)
        exact log_le_log (one_pos.trans_le h_one_le) h_le_w
      _ = l * Real.log (D.liftWeight (l + 2 - D.k) v) := by simp
      _ ≤ D.r * (Real.log (D.weight v) + D.x⁻¹) := by
        grw [(mem_Ico.1 hl).2, D.log_liftWeight_le hr_sub_le]
  have h_card : D.r - (D.k - 1) = D.m := by grind [D.r_add_one, D.k_pos]
  constructor
  · simpa [deg_eq, h_card] using sum_le_sum (s := univ) fun (v : D.Φ) _ ↦ sum_le_sum (h_low v)
  · simpa [deg_eq, h_card] using sum_le_sum (s := univ) fun (v : D.Φ) _ ↦ sum_le_sum (h_up v)

end New.Tower.Data

end DegreeBounds

/-!
## Number of classes, mean values and the standing hypotheses
-/

namespace New.Tower.Data

open Finset Real _root_.New.Tower.Filling Subgroup MulAction Fintype _root_.New.Shape NeZero NumberField

variable {P : Parameters} (D : Data P)

/-- Index `(N^k - 1)^f` of `D.filling.latticeStabilizer.comap D.filling.inclHFin` in `stdLevel`. -/
lemma relIndex_latticeStabilizer :
    (D.filling.latticeStabilizer.comap D.filling.inclHFin).relIndex (stdLevel D.E D.shape.κ) =
      (D.N ^ D.k - 1 : ℝ) ^ D.f := by
  let stab (w : D.piNPlaces) : Subgroup (GL (D.X 0) (ResField w.val)) :=
    (stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap
      invTransposeGL.toMonoidHom
  have h_level :
      D.filling.latticeStabilizer.comap D.filling.inclHFin = levelOf Subtype.val (pi ⊤ stab) := by
    ext x
    rw [Subgroup.mem_comap, mem_levelOf, D.filling.inclHFin_mem_latticeStabilizer_iff]
    change (x.val ∈ intGL D.shape.κ (Ô D.E) ∧ ∀ (_ : Unit) (j : D.shape.κ),
      (x.val.val - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val) ↔ _
    refine exists_prop.symm.trans (exists_congr fun hx : x.val ∈ intGL D.shape.κ (Ô D.E) ↦ ?_)
    let r (j : D.shape.κ) : Ô D.E :=
      ⟨x.val.val D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ - if j = D.shape.k₀ then 1 else 0
    have hπ : D.piNIdele.val = algebraMap D.E (𝔸f D.E) (D.piN : D.E) := rfl
    have h_mem (j : D.shape.κ) : (x.val.val - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val ↔
        algebraMap (RingOfIntegers D.E) (Ô D.E) D.piN ∣ r j := by
      by_cases hj : j = D.shape.k₀ <;>
        simp [hj, Ne.symm, r, Submodule.mem_span_singleton, dvd_def, Subtype.ext_iff,
          Subring.smul_def, hπ] <;>
        exact exists_congr fun _ ↦ and_congr_right' (by rw [mul_comm, eq_comm])
    have h_fix (w : D.piNPlaces) :
        stdLevel.reduceFamily (Subtype.val : D.piNPlaces → FinPlace D.E) ⟨x, hx⟩ w ∈ stab w ↔
          ∀ j : D.shape.κ, reduceAt w.val (r j) = 0 := by
      have h_mem_H (M : GL (D.X 0) (ResField w.val)) : M ∈ stab w ↔
          (transposeGL M)⁻¹ ∈ stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.val) := .rfl
      rw [h_mem_H]
      have h_entry (j : D.shape.κ) :
          (stdLevel.reduceFamily (Subtype.val : D.piNPlaces → FinPlace D.E) ⟨x, hx⟩ w).1
            D.shape.k₀ j = reduceAt w.val ⟨x.val.val D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ :=
        rfl
      simp [r, h_entry, funext_iff, Units.smul_def, -reduceAt_eq_zero, -Sum.forall, Pi.single_apply]
      refine forall_congr' fun j ↦ ?_
      rw [eq_comm, sub_eq_zero, eq_comm]
    simp only [Subgroup.mem_pi, h_mem,
      dvd_iff_reduceAt_eq_zero (fun {w} hw ↦ D.intValuation_piN hw), h_fix,
      forall_const, ← D.mem_piNPlaces]
    exact ⟨fun h w _ j ↦ h j w.val w.property, fun h j w hw ↦ h ⟨w, hw⟩ trivial j⟩
  have h_apart : IsConjApart (Subtype.val : D.piNPlaces → FinPlace D.E) :=
    ⟨Subtype.val_injective, fun i j h_eq ↦
      D.isSplitLevel_piNPlaces.star_notMem _ i.property (h_eq ▸ j.property)⟩
  have := h_apart
  rw [h_level, relIndex_levelOf]
  simp [Seesaw.index_pi_univ, stab, index_comap, index_stabilizer_GL_vector, card_ResField,
    D.isSplitLevel_piNPlaces.q_eq, ↓D.card_X₀, Fin.pos', D.card_piNPlaces]

/-- The number of classes of `D.filling` on `U(X₀)` is `|H̄| (N^k - 1)^f mass_k`. -/
lemma card_classes_eq_card_mul_pow_mul_mass :
    (Fintype.card D.filling.Classes : ℝ) =
      Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by
  let _ : HasFiniteType stdRatPoints (D.levelX 0) :=
    (stdSpace D.E D.shape.κ).hasFiniteType_of_isLevel
  have h_cls : (Nat.card (DoubleCosets stdRatPoints (D.levelX 0)) : ℝ) =
      classSum stdRatPoints (D.levelX 0) 1 :=
    card_classes_eq_classSum D.classAut_levelX_zero_eq_bot
  rw [Fintype.card_eq_nat_card,
    show Nat.card D.filling.Classes = Nat.card (DoubleCosets stdRatPoints (D.levelX 0)) from rfl,
    h_cls]
  rw [classSum_one_of_le IsLevel.le, classSum_stdRatPoints_eq_mass, D.card_X₀,
    ← relIndex_mul_relIndex _ (D.filling.latticeStabilizer.comap D.filling.inclHFin) _
      (D.levelX_zero_eq_comap.trans_le (comap_mono (map_subtype_le _)))
      fun x hx ↦ (D.filling.inclHFin_mem_latticeStabilizer_iff.1 hx).1,
    D.levelX_zero_eq_comap, D.filling.relIndex_comap_principalLevel]
  simp [D.relIndex_latticeStabilizer]

lemma prod_frameMass_mul_div_eq :
    ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
        (D.filling.besselSystem v).deg =
      (∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
        D.filling.besselDegree := by
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, Fintype.card_pi, Nat.cast_prod, besselDegree]

lemma prod_unitSphereMass_mul_div_eq :
    ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
        Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) =
      (D.N ^ D.k) ^ D.f * ((∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
        D.filling.besselDegree) := by
  have h_const : ((D.N : ℝ) ^ D.k) ^ D.f = ∏ _v : D.Φ, (D.N : ℝ) ^ D.k := by simp
  rw [← D.prod_frameMass_mul_div_eq, h_const, ← prod_mul_distrib]
  congr! 1 with v
  field_simp [(D.unitSphereMass_pos D.k v).ne']

lemma filling_mainSecondMoment_eq :
    D.filling.mainSecondMoment =
      (Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k *
        Fintype.card D.filling.BesselCoord) ^ 2 / (D.filling.besselDegree * mass D.E D.r) := by
  rw [mainSecondMoment, sourceDim, Nat.cast_mul, D.card_classes_eq_card_mul_pow_mul_mass,
    Shape.r, D.card_rowIndex]

lemma pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne')

theorem card_sq_mul_mass_mul_prod_le :
    Nat.card (D.filling.reducedImage besselH) ^ 2 * mass D.E D.k *
        ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
          Fintype.card (D.filling.besselSystem v).Index ^ 2 /
            (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
  let multiplier : ℝ := D.filling.mainSecondMoment / ((D.N ^ D.k) ^ D.f * mass D.E D.k)
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  have multiplier_nonneg : 0 ≤ multiplier := by
    simp only [multiplier, D.filling_mainSecondMoment_eq]
    positivity
  rw [D.prod_unitSphereMass_mul_div_eq]
  calc
    _ = (∏ v : D.Φ, D.frameMass v) * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) *
        multiplier := by
      simp only [multiplier, D.filling_mainSecondMoment_eq, div_pow, mul_comm 2 D.f, pow_mul]
      field_simp
    _ ≤ (1 + D.b⁻¹ ^ 9) * ((D.N ^ D.k) ^ D.f * mass D.E D.k) * multiplier :=
      mul_le_mul_of_nonneg_right D.prod_frameMass_mul_le multiplier_nonneg
    _ = (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
      simp only [multiplier]
      field_simp

theorem card_mul_card_classes_mul_prod_le :
    Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
  let cH : ℝ := Nat.card (D.filling.reducedImage besselH)
  let Q : ℝ := (∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
    D.filling.besselDegree
  have frame_pos : 0 < ∏ v : D.Φ, D.frameMass v := prod_pos fun v _ ↦ D.frameMass_pos v
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  rw [D.prod_frameMass_mul_div_eq, D.card_classes_eq_card_mul_pow_mul_mass]
  calc
    _ = cH ^ 2 * mass D.E D.k * ((D.N ^ D.k - 1) ^ D.f * Q) := by ring
    _ ≤ cH ^ 2 * mass D.E D.k * ((D.N ^ D.k) ^ D.f * Q) := by
      gcongr
      linarith
    _ ≤ (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
      rw [← D.prod_unitSphereMass_mul_div_eq]
      exact D.card_sq_mul_mass_mul_prod_le

/-- Bound on `scaledSiegelConst` using `tildeFrameScaleProd` and `unipotentCovolume_eq_tilde`. -/
lemma scaledSiegelConst_le : D.filling.scaledSiegelConst ≤
    (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * D.filling.besselDegree *
      D.shape.towerOpenCellConst ^ D.f / volÔ D.E ^ D.shape.n *
      (D.filling.unipotentCovolume * D.filling.tildeFrameScaleProd /
        Fintype.card D.filling.BesselCoord) ^ 2 := by
  let scale : ℝ := D.filling.besselDegree * D.shape.towerOpenCellConst ^ D.f / volÔ D.E ^ D.shape.n *
    (D.filling.unipotentCovolume * D.filling.tildeFrameScaleProd /
      Fintype.card D.filling.BesselCoord) ^ 2
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have cell_pos : 0 < D.shape.towerOpenCellConst := D.shape.towerOpenCellConst_pos
  have vol_pos : (0 : ℝ) < volÔ D.E := by
    rw [volÔ_eq]
    positivity [rootDiscr_pos D.E]
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  have h_rank : ∑ a ∈ range D.shape.ϱ, (a + (D.k + 1) + a) =
      D.shape.ϱ * (D.shape.ϱ + D.k) := by
    induction D.shape.ϱ with
    | zero => simp
    | succ n ih => grind [sum_range_succ]
  have h_covolume : D.filling.unipotentCovolume * D.filling.tildeFrameScaleProd =
      D.filling.unipotentOrder / (D.N ^ D.k) ^ D.f / volÔ D.E ^ (D.shape.ϱ * (D.shape.ϱ + D.k)) *
        √√|NumberField.discr D.E| ^ D.shape.ϱ := by
    have h_order : ((D.filling.M : ℝ) ^ (2 * (D.shape.ϱ * (D.shape.ϱ + D.k)) + D.shape.ϱ)) ^ D.f =
        D.filling.unipotentOrder := by
      rw [← pow_mul, unipotentOrder, Shape.k, D.card_X₀, Nat.cast_pow]
      ring
    rw [Filling.unipotentCovolume_eq_tilde,
      div_mul_cancel₀ _ D.filling.tildeFrameScaleProd_pos.ne', Shape.k, D.card_X₀, h_rank,
      div_pow, show numInfPlaces D.E = D.f from rfl, h_order]
    rfl
  have h_siegel : D.filling.siegelConst = (∏ v : D.Φ, D.frameMass v) *
      (D.shape.towerOpenCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.shape.ϱ) ^ 2) /
        (((D.N ^ D.k) ^ D.f) ^ 2 * volÔ D.E ^ (D.shape.ϱ + 1 + 2 * (D.shape.ϱ * (D.shape.ϱ + D.k)))) := by
    rw [D.prod_frameMass_mul_openCellConst_eq, mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  calc
    _ = Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        (∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg) * scale := by
      rw [D.prod_frameMass_mul_div_eq, scaledSiegelConst, card_reducedImage_besselS, h_siegel]
      simp only [scale, h_covolume, Shape.n]
      push_cast
      field
    _ ≤ (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * scale :=
      mul_le_mul_of_nonneg_right D.card_mul_card_classes_mul_prod_le (by positivity)
    _ = _ := by ring

/-- Reduction at chosen places maps `D.filling.latticeStabilizer` onto `D.filling.ResidueGL`. -/
lemma filling_reduction_surjective : Function.Surjective D.filling.reduction := by
  intro x
  let lift : stdLevel D.E D.shape.BesselIndex :=
    liftResidue (w := D.chosenPlace) (Sigma.uncurry x)
  obtain ⟨h_mem, h_reduction⟩ := (D.filling_fits.reduction_finiteEquiv_iff lift.val x).mpr
    ⟨lift.property, reduceFamily_liftResidue (w := D.chosenPlace) (Sigma.uncurry x)⟩
  exact ⟨⟨D.filling_fits.finiteEquiv lift.val, h_mem⟩, h_reduction⟩

lemma mainSecondMoment_div_identitySecondMoment_eq :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment =
      Fintype.card D.filling.BesselCoord * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k /
        (D.filling.besselDegree * mass D.E D.r * D.filling.unipotentOrder) := by
  have h_rank : D.shape.r = D.r := D.card_rowIndex
  have card_image_ne_zero : (Nat.card (D.filling.reducedImage besselH) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_dim : (D.filling.sourceDim : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_pos Fintype.card_pos Fintype.card_pos).ne'
  calc
    _ = D.filling.sourceDim / (Nat.card (D.filling.reducedImage besselS) *
        (D.filling.besselDegree * mass D.E D.r)) := by
      rw [mainSecondMoment, identitySecondMoment, h_rank]
      field_simp
    _ = _ := by
      rw [sourceDim, card_reducedImage_besselS, Nat.cast_mul, Nat.cast_mul,
        D.card_classes_eq_card_mul_pow_mul_mass]
      field_simp

lemma abs_log_mainSecondMoment_div_identitySecondMoment_sub_le :
    |log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f))| ≤
      D.f * D.k * D.logB / 4 := by
  have k_le_r : D.k ≤ D.r := D.k_le_r
  have k_pos : 0 < D.k := D.k_pos
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  have M_pos : 0 < D.M := pos D.M
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have rd_pos : 0 < rootDiscr D.E := rootDiscr_pos D.E
  have dim_pos : 0 < Fintype.card D.filling.BesselCoord := Fintype.card_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have h_order : (D.filling.unipotentOrder : ℝ) =
      D.M ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))) := by
    rw [unipotentOrder, Shape.k, D.card_X₀, Nat.cast_pow]
    rfl
  have log_N : (D.f * D.k) • log D.N ∈
      Set.Icc ((D.f * D.k) • D.logLevelTarget) ((D.f * D.k) • (D.logLevelTarget + √D.logB)) :=
    (nsmul_right_mono _).mapsTo_Icc D.log_N_mem_Icc_logLevelTarget
  have log_pred_le : D.f • log (D.N ^ D.k - 1) ≤ D.f • log (D.N ^ D.k) :=
    nsmul_le_nsmul_right (log_le_log pred_pos (sub_one_lt _).le) _
  have log_ratio : D.f • log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f • (2 / D.N : ℝ) :=
    nsmul_le_nsmul_right D.log_pow_div_pow_sub_one_le _
  have mul_mean_log_weight_eq :
      D.k * D.m * (D.f * ((∑ v : D.Φ, log (D.weight v)) / D.f)) =
      D.k * D.m * ∑ v : D.Φ, log (D.weight v) := by
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne D.f))]
  have log_deg := D.log_filling_besselDegree_mem_Icc
  have mass_ratio := D.abs_sum_log_mass_ratio_sub_le
  have first_factorial : D.f * ∑ i ∈ Ico (D.k - 1) D.k, log i.factorial =
      D.f * ∑ i ∈ {D.k - 1}, log i.factorial := by rw [D.k.Ico_pred_singleton k_pos]
  have : D.HasLogUpper (D.ϱ : ℝ) (D.logX / 2 + 2) :=
    D.hasLogUpper_of_le (by exact_mod_cast (show D.ϱ ≤ D.m from by change D.m / 2 - 1 ≤ D.m; omega))
  have rest_small :
      |D.f * (D.m - 1) * (D.ϱ * log (D.M * D.rootDisc / 2 / π) + log (√D.rootDisc / 2 / π)) -
      D.m * ∑ v : D.Φ, log (D.weight v)| ≤ D.f * D.k * D.logB / 4 - (log (1 + D.b⁻¹ ^ 9) +
        D.m * (D.m * ∑ v : D.Φ, log (D.weight v) + D.f * D.r * D.x⁻¹) + D.f * D.k * √D.logB) :=
    le_sub_iff_add_le.mpr D.le_of_hasLogBound
  rw [D.mainSecondMoment_div_identitySecondMoment_eq, h_order]
  simp only [eq_tsub_of_add_eq D.r_add_one] at *
  simp (disch := intros; first | positivity | omega) only [log_div, log_mul, log_pow, log_sqrt,
    sum_add_distrib, sum_const, Finset.card_range, nsmul_eq_mul, sum_range_id,
    ← Nat.choose_two_right, card_univ, logLevelTarget, New.Tower.Parameters.logLevelMin,
    abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum,
    sum_singleton, ← sum_mul, ← Nat.cast_sum _ (·), ↓sum_range_sub (log <| mass D.E ·)] at *
  push_cast (disch := apply D.nat_le_of_hasLogBound) [Nat.cast_choose_two, ← add_assoc,
    D.m_eq_two_mul_varrho_add_two] at *
  constructor <;> linarith

theorem mainSecondMoment_div_identitySecondMoment_mem_Icc :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment ∈
      Set.Icc (D.b ^ (11 * (D.k * D.f))) ((D.M / D.b ^ 6) ^ (D.k * D.f)) := by
  have M_pos : (0 : ℝ) < D.M := Nat.cast_pos.2 (pos D.M)
  have ratio_pos : 0 < D.filling.mainSecondMoment / D.filling.identitySecondMoment := by
    have order_pos : 0 < D.filling.unipotentOrder := by simp [← card_reducedImage_besselU]
    rw [D.mainSecondMoment_div_identitySecondMoment_eq]
    positivity [D.filling.besselDegree_pos, mass_pos D.E D.k, mass_pos D.E D.r, D.pow_sub_one_pos]
  have log_factor_nonneg :
      0 ≤ log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f) :=
    mod_cast log_natCast_nonneg (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)
  have log_factor_le : log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f) ≤
      D.f * D.k * (5 / 4 * D.logB) := by
    refine (log_le_log (by positivity) D.card_besselCoord_mul_factorial_le).trans_eq ?_
    rw [log_pow, log_pow, log_pow, log_sqrt (sqrt_nonneg _), log_sqrt (exp_nonneg _), log_exp]
    linarith
  have level_ge : (D.f * D.k : ℝ) * (19 * D.logB) ≤ D.f * D.k * log D.M := by
    gcongr
    simpa using log_le_log (by positivity) (D.le_of_hasLogBound : D.b ^ 19 ≤ D.M)
  have one_le_logB : 1 ≤ D.logB := D.le_of_hasLogBound
  obtain ⟨h_lower, h_upper⟩ := abs_le.1 D.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le
  constructor
  · rw [← log_le_log_iff (by positivity) ratio_pos, log_pow, log_exp]
    push_cast
    linarith
  · rw [← log_le_log_iff ratio_pos (by positivity), log_pow, log_div M_pos.ne' (by positivity),
      log_pow, log_exp]
    push_cast
    linarith

lemma N_le_pow : (D.N : ℝ) ≤ D.b ^ (60 * D.shape.n) := by
  have h_log : log D.N ≤ 30 * (2 * D.ϱ + 2) * D.logB := by
    simpa [D.m_eq_two_mul_varrho_add_two] using D.log_N_mem_Icc.2
  rw [← log_le_log_iff (Nat.cast_pos.2 D.N_prime.pos) (by positivity), log_pow, log_exp]
  push_cast
  linarith

lemma pow_div_le_pow_sub_one : (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k - 1 := by
  have two_le_b : 2 ≤ D.b := D.le_of_hasLogBound
  have two_le_pow : (2 : ℝ) ≤ D.N ^ D.k :=
    mod_cast D.N_prime.two_le.trans (Nat.le_self_pow D.k_pos.ne' _)
  calc (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k / 2 := by gcongr
    _ ≤ D.N ^ D.k - 1 := by linarith

/-- The filling data `D.filling` unconditionally satisfy the standing hypotheses
`Filling.IsAdmissible`. -/
instance isAdmissible [WeilData D.E] : D.filling.IsAdmissible := by
  have h_energy : 0 < D.filling.identitySecondMoment :=
    mul_pos (Nat.cast_pos.2 Nat.card_pos)
      (Nat.cast_pos.2 (Nat.mul_pos Fintype.card_pos Fintype.card_pos))
  have h_rank : D.shape.k = D.k := D.card_X₀
  have h_b : D.filling.b = D.b := rfl
  have h_varpi (v : InfinitePlace D.E) : ‖New.Φ v D.filling.deltaE.val‖ = v D.deltaE.val := by
    rw [← InfinitePlace.apply, mk_Φ]
    rfl
  exact
    { sourceLevel_eq := D.levelX_zero_eq_comap
      reduction_surjective := D.filling_reduction_surjective
      norm_deltaE_le := fun v ↦ by
        rw [h_varpi v, h_b]
        exact (D.apply_deltaE_mem_Icc v).2
      one_le_abs_realM := fun v ↦
        (Nat.one_le_cast.2 D.cW_pos).trans (by rw [abs_realM_eq]; exact D.cW_le_abs_realM v)
      abs_realM_le := fun v ↦ by
        rw [abs_realM_eq, h_b]
        have hM : (D.M : ℝ) ≤ D.b ^ 22 := D.M_mem_Icc.2
        have hv : ‖New.Φ v D.filling.deltaE.val‖ ≤ D.b := by
          rw [h_varpi v]
          exact (D.apply_deltaE_mem_Icc v).2
        have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
        calc (D.filling.M : ℝ) * ‖New.Φ v D.filling.deltaE.val‖ / (2 * π)
            ≤ D.M * ‖New.Φ v D.filling.deltaE.val‖ := div_le_self (by positivity) hpi
          _ ≤ D.b ^ 22 * D.b := by gcongr
          _ = D.b ^ 23 := by ring
      N_le := D.N_le_pow
      mul_identitySecondMoment_le := by
        rw [h_rank]
        exact (le_div_iff₀ h_energy).1 D.mainSecondMoment_div_identitySecondMoment_mem_Icc.1
      mainSecondMoment_le := by
        rw [h_rank]
        exact (div_le_iff₀ h_energy).1 D.mainSecondMoment_div_identitySecondMoment_mem_Icc.2
      card_besselCoord_le := by
        rw [h_rank]
        exact D.card_besselCoord_le_pow
      le_relIndex := by
        rw [D.relIndex_latticeStabilizer, h_rank]
        exact pow_le_pow_left₀ (by positivity) D.pow_div_le_pow_sub_one _
      cW_le_b := D.cW_le_b
      cW_le_abs_realM := fun v ↦ by
        rw [abs_realM_eq]
        exact D.cW_le_abs_realM v
      scaledSiegelConst_le := D.scaledSiegelConst_le }

end New.Tower.Data

end
