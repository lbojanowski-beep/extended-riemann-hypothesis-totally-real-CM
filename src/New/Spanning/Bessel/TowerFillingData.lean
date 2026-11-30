module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Monotonicity.Lemmas
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.DiscreteSeries.Bessel.SchurBound
public import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
public import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
public import Lib.GLn.SchurModule.SchurOrthogonality
public import New.Appendix.DiscreteSeries.SteepParameters
public import New.Reduction.Data.TowerSizes
public import New.Spanning.Bessel.LargeFunction
public import New.Spanning.Frames.RealPlaceGauge
public import New.Spanning.Unfolding.TowerSetup
public import New.UpperBound.Objects.TowerColumns
public import New.UpperBound.Objects.TowerRows
public import New.UpperBound.Seesaw.TowerAdmissibleCombinations
import Lib.Adelic.Adeles.StrongApproximation
import Lib.DiscreteSeries.Character.FormalDegree
import Lib.GLn.SchurModule.SchurNorm
import Lib.GLn.SchurModule.WeylKernel
import Lib.Weil.Periods.Grading
import New.Derivatives.Field.TowerWeilData
import New.Spanning.Bessel.CutTailBound
import New.Spanning.Bessel.SchurBound
import New.Spanning.Frames.RealBandLimits
import New.Spanning.Unfolding.Climbing

/-!
# Filling data from admissible data, with Bessel systems at the real places

Given admissible data `D : New.Tower.Data P`, this file constructs the relative-different
and ratio data `(deltaE, deltaFin, uFin, cW)` and steepness helpers directly on `D`, proves
the numerical bounds (`apply_deltaE_mem_Icc`, `cW_le_b`, `cW_le_abs_realM`), constructs a
Bessel system at each infinite place, and assembles `New.Tower.Filling D.E D.shape` together with the
identification of `D.levelX 0` with the preimage of `principalLevel`.
-/

@[expose] public section

open _root_.New.Tower.Filling _root_.New.Tower.RealPlace _root_.New.Tower.DiscreteSeries
  _root_.New.Tower.Floors

namespace New.Tower.Data

section SchurAndDiscreteSeries

open MeasureTheory Matrix Finset Fintype Norms.L2Operator CStarRing MatrixOrder ConjAct

/-- The Schur matrices of weight `w`, written in an orthonormal basis for their Gram form, give a
continuous unitary representation of U(n), with n = `𝔰.κ`, which is conjugate to the transposed
Schur matrices of transposes and is irreducible: only scalars commute with it. If `u` is the
Harish-Chandra parameter of the weight `w`, then `dsCoeff`, the coefficient attached to `u`, is a
diagonal matrix coefficient of it, seen as operators by `besselValueRep`. -/
lemma exists_unitary_schur_rep {𝔰 : Shape} {w : Unit → ℕ → ℕ} {u : Unit → HCParam (n := 𝔰.κ) 1}
    (hu : IsHCParam w 0 u) :
    ∃ rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ,
      -- (a) `rep` is conjugate to the transposed Schur matrices of the transposes
      (∃ C : (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ)ˣ, ∀ h : U 1,
        C.val * (rep h).val = (schur w fun _ : Unit ↦ h.val.valᵀ)ᵀ * C.val) ∧
      -- (b) only scalars commute with `rep`
      (∀ M : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
        (∀ h : U 1, Commute M (rep h).val) → M ∈ Set.range (scalar (WeylIndex 𝔰.κ w))) ∧
      -- (c) continuity
      Continuous rep ∧
      -- (d) `dsCoeff` is a diagonal matrix coefficient
      ∃ v : EuclideanSpace ℂ (WeylIndex 𝔰.κ w), ∀ k : U 1,
        inner ℂ v ((_root_.New.DiscreteSeries.besselValueRep rep k).val v) = (u ()).dsCoeff k := by
  obtain ⟨_, ⟨B, rfl⟩, h_gram⟩ : ∃ b : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
      IsUnit b ∧ weylGramOver = star b * b :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp weylGramOver_posDef.isStrictlyPositive
  let φ :=
    MulSemiringAction.toAlgEquiv ℂ (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) (toConjAct B)
  have hφ (A : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) : φ A = B.val * A * B.val⁻¹ := by
    simp [φ, units_smul_def]
  have h_unitary (g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      φ (schur w fun _ : Unit ↦ g.val.val) ∈ unitaryGroup (WeylIndex 𝔰.κ w) ℂ := by
    have h_form : (schur w fun _ : Unit ↦ g.val.val)ᴴ *
        (weylGramOver * schur w fun _ : Unit ↦ g.val.val) = weylGramOver (R := ℂ) := by
      simpa [← U.inv_val_eq_conjTranspose] using GL.schur_conjTranspose_weylGram_schur .refl
        (κ := w) (fun _ : Unit ↦ g.val.val) (fun _ : Unit ↦ g.val.val)
    rw [mem_unitaryGroup_iff', hφ]
    simpa [h_gram, star_eq_conjTranspose, conjTranspose_nonsing_inv, mul_assoc] using
      congrArg (fun A ↦ B.valᴴ⁻¹ * A * B.val⁻¹) h_form
  let rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ :=
    .mk' (fun g ↦ ⟨φ (schur w fun _ : Unit ↦ g.val.val), h_unitary g⟩) (by simp [schur_mul_left])
  refine ⟨rep, ⟨star B, fun g ↦ ?_⟩, fun M hM ↦ ?_, ?_,
    .toLp 2 (B.val *ᵥ highestVector w u), fun k ↦ ?_⟩
  · have h_adjoint : (weylGramOver * schur w fun _ : Unit ↦ g.val.val) =
        (schur w fun _ : Unit ↦ g.val.valᵀ)ᵀ * weylGramOver := weylGramOver_mul_schur (R := ℂ) _
    rw [h_gram] at h_adjoint
    simp [rep, hφ, ← mul_assoc, h_adjoint]
  · obtain ⟨c, hc⟩ : φ.symm M ∈ Set.range (scalar (WeylIndex 𝔰.κ w)) :=
      mem_range_scalar_of_commute_schur fun g hg ↦ by
        simpa [rep] using! (hM (U.of isUnit_one (g ()) (by simp [hg]))).map φ.symm
    exact ⟨c, (φ.commutes c).symm.trans (φ.eq_symm_apply.mp hc)⟩
  · refine Continuous.subtype_mk ?_ h_unitary
    simp only [hφ]
    fun_prop
  · obtain ⟨p, hp⟩ := exists_equiv_decreasingPosition (hu ()).1
    set x : WeylIndex 𝔰.κ w → ℂ := highestVector w u with hx
    calc _ = star (B.val *ᵥ x) ⬝ᵥ φ (schur w fun _ : Unit ↦ k.val.val) *ᵥ B.val *ᵥ x :=
          dotProduct_comm _ _
      _ = x ⬝ᵥ weylGramOver *ᵥ (schur w fun _ : Unit ↦ k.val.val) *ᵥ x := by
          simp [hx, hφ, h_gram, star_mulVec, star_highestVector, dotProduct_mulVec, mul_assoc,
            star_eq_conjTranspose]
      _ = (u ()).dsCoeff k := by
          simpa [hx, weylRep, hp, highestVector, funext (hu.lowestKType_eq _),
            dsCoeff_of_mem_maxCompactU (hu.hasGap () 0) (k := ⟨k, _⟩) k.prop] using!
            weylRep_coeff_eq_prod_weightMinors (κ := w) (e := 0) (fun _ : Unit ↦ p) _

end SchurAndDiscreteSeries

section

open Matrix MeasureTheory

/-- Let `l` be a parameter of large gap, with coefficient `c_l` on G₁ and formal degree `deg`. If a
Bessel function `F` is fixed by convolution with `deg * c_l`, then each coordinate of `F` is fixed
by right convolution with the kernel `l.dsKernel`, carried over from `USign ε` by the frame. -/
lemma _root_.New.IsBesselFunction.tower_integral_dsKernel_mul_eq_of_convolve_eq {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [_root_.New.DiscreteSeries.SignFrame 𝔰.J₁ ε]
    [IsHermitianInvolution 𝔰.J₁] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (hF_fix : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (y : 𝔰.G₁) (j : I) :
    ∫ g : USign ε, l.dsKernel g * F (y * _root_.New.DiscreteSeries.frameEquiv.symm g) j = F y j := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (_root_.New.DiscreteSeries.frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  calc ∫ g : USign ε, l.dsKernel g * F (y * _root_.New.DiscreteSeries.frameEquiv.symm g) j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j := by
        simp [← _root_.New.DiscreteSeries.integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j :=
        (eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j).symm
    _ = F y j := by rw [hF_fix]

end

/-! ## Pure `Data P` helpers for `ϱ = D.m / 2 - 1` and `piN` -/

open NumberField Valued Subgroup

section PureHelpers

open Finset Fintype Real _root_.New.Tower.Parameters

variable {P : Parameters} (D : Data P)

lemma volU_div_volU_le : volU D.k / volU D.r ≤ (D.b ^ D.r) ^ D.r := by
  have h_factor (i : ℕ) (hi : i < D.r) : (sphereDensity (i + 1) 1)⁻¹ ≤ D.b ^ D.r := by
    calc (sphereDensity (i + 1) 1)⁻¹ = i.factorial / (2 * Real.pi ^ (i + 1)) := by
          simp [sphereDensity, div_eq_mul_inv]
      _ ≤ (D.r : ℝ) ^ D.r := by
          grw [← show 1 ≤ 2 * Real.pi ^ (i + 1) by bound [Real.two_le_pi], div_one,
            Nat.factorial_le hi.le, Nat.factorial_le_pow, Nat.cast_pow]
      _ ≤ D.b ^ D.r := pow_le_pow_left₀ D.r.cast_nonneg D.le_of_hasLogBound _
  calc volU D.k / volU D.r = ∏ i ∈ Ico D.k D.r, (sphereDensity (i + 1) 1)⁻¹ := by
        rw [volU.eq_1 D.r, ← prod_range_mul_prod_Ico _ D.k_le_r, ← volU, prod_inv_distrib,
          div_mul_cancel_left₀ (volU_pos _).ne']
    _ ≤ ∏ _ ∈ Ico D.k D.r, D.b ^ D.r := by
        gcongr with i hi
        exact h_factor i (mem_Ico.1 hi).2
    _ ≤ (D.b ^ D.r) ^ D.r := by
        grw [prod_const, Nat.card_Ico, tsub_le_self]
        exact one_le_pow₀ D.le_of_hasLogBound

lemma hasLogLower_two_pow_half_m :
    D.HasLogLower ((2 : ℝ) ^ (D.m / 2 - 1)) (20 * D.logB) := by
  have h_log : 20 * D.logB ≤ ((D.m / 2 - 1 : ℕ) : ℝ) * Real.log 2 := by
    have h_m : 200 * D.logB ≤ D.m := D.le_of_hasLogBound
    have hm_even := D.m_even
    have hm2 : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
    have h_m_div : (D.m / 2 : ℕ) * 2 = D.m := Nat.div_mul_cancel hm_even.two_dvd
    have h_vr : ((D.m / 2 - 1 : ℕ) : ℝ) = D.m / 2 - 1 := by
      have hm_pos : 1 ≤ D.m / 2 := by omega
      rw [Nat.cast_sub hm_pos, Nat.cast_one]
      have h_eq : ((D.m / 2 : ℕ) : ℝ) * 2 = D.m := by exact_mod_cast h_m_div
      linarith
    have one_le_logB : 1 ≤ D.logB := D.le_of_hasLogBound
    have h_log2 := Real.log_two_gt_d9
    rw [h_vr]
    nlinarith [h_m, h_log2, one_le_logB]
  refine D.hasLogLower_iff.2 ?_
  simpa [← Real.le_log_iff_exp_le (by positivity : 0 < (2 : ℝ) ^ (D.m / 2 - 1)), Real.log_pow]
    using h_log

end PureHelpers

/-! ## Relative-different / ratio data and numerical bounds -/

section DifferentData

open Ideal NumberField IsDedekindDomain Real

variable {P : Parameters} (D : Data P)

lemma card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- Purely imaginary different multiple `ϖ_{E_W}` attached to `D`. -/
noncomputable def deltaE : RingOfIntegers D.E := (toTowerDatum P D.towerExp).deltaE

lemma star_deltaE : star D.deltaE = -D.deltaE :=
  (toTowerDatum P D.towerExp).star_deltaE

lemma deltaE_ne_zero : D.deltaE ≠ 0 :=
  (toTowerDatum P D.towerExp).deltaE_ne_zero

lemma deltaE_mem_different : D.deltaE ∈ differentIdeal ℤ (RingOfIntegers D.E) :=
  (toTowerDatum P D.towerExp).deltaE_mem_differentIdeal

/-- Finite-adelic generator `δ_f = (j · α · ᾱ)⁻¹` of the different of `D.E / ℚ`. -/
noncomputable def deltaFin : (𝔸f D.E)ˣ :=
  (principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
    WeilData.α * star WeilData.α)⁻¹

lemma star_deltaFin : star D.deltaFin.val = -D.deltaFin.val := by
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have hx_val : x.val = algebraMap D.E (𝔸f D.E) (WeilData.j : D.E) *
      (WeilData.α : (𝔸f D.E)ˣ).val * star (WeilData.α : (𝔸f D.E)ˣ).val := rfl
  have hx_star : star x.val = -x.val := by
    rw [hx_val, star_mul', star_mul', star_algebraMap_finAdele, WeilData.star_j, map_neg,
      star_star]
    ring
  have h1 : star D.deltaFin.val * (-x.val) = (-D.deltaFin.val) * (-x.val) := by
    have hmul : D.deltaFin.val * x.val = 1 := x.inv_mul
    calc star D.deltaFin.val * (-x.val)
        = star D.deltaFin.val * star x.val := by rw [hx_star]
      _ = star (D.deltaFin.val * x.val) := (star_mul' _ _).symm
      _ = 1 := by rw [hmul, star_one]
      _ = (-D.deltaFin.val) * (-x.val) := by rw [neg_mul_neg]; exact hmul.symm
  have hunit : IsUnit (-x.val) := x.isUnit.neg
  exact hunit.mul_right_cancel h1

lemma uFin_mul_deltaFin : D.uFin.val * D.deltaFin.val = algebraMap D.E (𝔸f D.E) D.deltaE.val := by
  let p : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (D.deltaE : D.E) (RingOfIntegers.coe_ne_zero_iff.2 D.deltaE_ne_zero))
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have hu : D.uFin = p * x := rfl
  have hd : D.deltaFin = x⁻¹ := rfl
  rw [hu, hd, Units.val_mul, mul_assoc]
  have hxinv : x.val * (x⁻¹).val = 1 := x.mul_inv
  rw [hxinv, mul_one]
  rfl

private lemma multiplicity_le_of_dvd_ideal {E : Type} [Field E] [NumberField E]
    (w : FinPlace E) {I J : Ideal (𝓞 E)} (_hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hdvd : I ∣ J) :
    multiplicity w.asIdeal I ≤ multiplicity w.asIdeal J := by
  obtain ⟨K, rfl⟩ := hdvd
  have hfin : FiniteMultiplicity w.asIdeal (I * K) := FiniteMultiplicity.of_prime_left w.prime hJ
  rw [multiplicity_mul w.prime hfin]
  exact Nat.le_add_right _ _

lemma uFin_mem : (D.uFin : 𝔸f D.E) ∈ Ô D.E := by
  rw [mem_Ô]
  intro w
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have hu_w : D.uFin.val w =
      algebraMap D.E (LocField w) D.deltaE.val * x.val w := rfl
  have h_delta_ne : D.deltaE ≠ 0 := D.deltaE_ne_zero
  have h_span_ne : Ideal.span {D.deltaE} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 h_delta_ne
  have h_diff_ne : differentIdeal ℤ (𝓞 D.E) ≠ ⊥ := differentIdeal_ne_bot
  have h_le : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) ≤
      multiplicity w.asIdeal (Ideal.span {D.deltaE}) :=
    multiplicity_le_of_dvd_ideal w h_diff_ne h_span_ne
      (Ideal.dvd_span_singleton.2 D.deltaE_mem_different)
  have hv_delta : Valued.v (algebraMap D.E (LocField w) D.deltaE.val) =
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {D.deltaE}) : ℤ)) := by
    rw [v_algebraMap_eq_intValuation, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h_delta_ne]
  have hv_x : Valued.v (x.val w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) :=
    v_weilData_j_mul_alpha_mul_star w
  rw [hu_w, map_mul, hv_delta, hv_x, ← WithZero.exp_add]
  change WithZero.exp _ ≤ WithZero.exp 0
  rw [WithZero.exp_le_exp]
  omega

lemma genIndex_deltaFin : genIndex D.deltaFin.val = (NumberField.discr D.E).natAbs := by
  have hgen : genIndex D.deltaFin.val = finIdeleAbs D.deltaFin⁻¹ := by
    rw [genIndex_eq_inv_finIdeleAbs, ← map_inv]
  let jU : D.Eˣ := Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero
  have hjU : (jU : D.E) = WeilData.j := rfl
  have hstar : finIdeleAbs (star (WeilData.α (E := D.E))) = finIdeleAbs (WeilData.α (E := D.E)) := by
    change ideleAbs (finIdeleIncl (star (WeilData.α (E := D.E)))) = _
    have hfin : finIdeleIncl (star (WeilData.α (E := D.E))) =
        star (finIdeleIncl (WeilData.α (E := D.E))) := by
      ext1
      exact Prod.ext (by ext v; simp [finIdeleIncl]) rfl
    rw [hfin, ideleAbs_star]
    rfl
  have hinv : D.deltaFin⁻¹ = principalIdele jU * WeilData.α * star WeilData.α := inv_inv _
  have habs : ((|(Algebra.norm ℚ (WeilData.j (E := D.E)))|⁻¹ : ℚ) : ℝ) =
      |(Algebra.norm ℚ (WeilData.j (E := D.E)) : ℝ)|⁻¹ := by
    rw [Rat.cast_inv, Rat.cast_abs]
  have hj_norm_ne : |(Algebra.norm ℚ (WeilData.j (E := D.E)) : ℝ)| ≠ 0 := by
    rw [abs_ne_zero, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff (R := ℚ)).2 WeilData.j_ne_zero
  have hd : ((NumberField.discr D.E).natAbs : ℝ) = |(NumberField.discr D.E : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hgen, hinv, map_mul, map_mul, finIdeleAbs_principalIdele, hjU, hstar, mul_assoc, ← sq,
    finIdeleAbs_alpha_sq, habs, inv_mul_cancel_left₀ hj_norm_ne, hd]

lemma selfDual_deltaFin :
    ∀ a : 𝔸f D.E, (∀ r : Ô D.E, ψf D.E ((r : 𝔸f D.E) * (-(D.deltaFin⁻¹).val * a)) = 1) ↔
      a ∈ Ô D.E := by
  intro a
  have h_iff : (∀ r : Ô D.E, ψf D.E ((r : 𝔸f D.E) * (-(D.deltaFin⁻¹).val * a)) = 1) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 D.E),
        algebraMap D.E (𝔸f D.E) d * (-(D.deltaFin⁻¹).val * a) ∈ Ô D.E := by
    simpa [Subtype.forall] using forall_ψf_mul_eq_one_iff (x := -(D.deltaFin⁻¹).val * a)
  rw [h_iff]
  have hv_inv (w : FinPlace D.E) :
      Valued.v ((D.deltaFin⁻¹).val w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) :=
    v_weilData_j_mul_alpha_mul_star w
  have h_diff_ne : differentIdeal ℤ (𝓞 D.E) ≠ ⊥ := differentIdeal_ne_bot
  constructor
  · intro h
    rw [mem_Ô]
    intro w
    obtain ⟨d, hd_mem, hd_notMem⟩ :
        ∃ d ∈ differentIdeal ℤ (𝓞 D.E), d ∉ w.asIdeal * differentIdeal ℤ (𝓞 D.E) := by
      by_contra! hle
      have heq : w.asIdeal * differentIdeal ℤ (𝓞 D.E) = differentIdeal ℤ (𝓞 D.E) :=
        le_antisymm Ideal.mul_le_right hle
      have h1 : w.asIdeal = 1 := (mul_eq_right₀ h_diff_ne).1 heq
      exact w.isPrime.ne_top (h1 ▸ Ideal.one_eq_top)
    have hd_ne : d ≠ 0 := fun h0 ↦ hd_notMem (by simp [h0])
    have h_span_ne : Ideal.span {d} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hd_ne
    have hdvd : differentIdeal ℤ (𝓞 D.E) ∣ Ideal.span {d} := Ideal.dvd_span_singleton.2 hd_mem
    obtain ⟨K, hK⟩ := hdvd
    have hK_not_dvd : ¬ w.asIdeal ∣ K := by
      intro ⟨L, hL⟩
      apply hd_notMem
      have h_le : Ideal.span {d} ≤ w.asIdeal * differentIdeal ℤ (𝓞 D.E) := by
        rw [hK, hL, mul_left_comm]
        exact Ideal.mul_mono_right Ideal.mul_le_left
      exact h_le (Ideal.subset_span (Set.mem_singleton d))
    have hfin : FiniteMultiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E) * K) :=
      FiniteMultiplicity.of_prime_left w.prime (hK ▸ h_span_ne)
    have hmult : multiplicity w.asIdeal (Ideal.span {d}) =
        multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) := by
      have h_eq0 : multiplicity w.asIdeal K = 0 := multiplicity_eq_zero_of_not_dvd hK_not_dvd
      rw [hK, multiplicity_mul w.prime hfin, h_eq0, add_zero]
    have hmem_w := (mem_Ô.1 (h d hd_mem)) w
    change Valued.v (algebraMap D.E (LocField w) d.val *
        (-((D.deltaFin⁻¹).val w) * a w)) ≤ 1 at hmem_w
    have hv_d : Valued.v (algebraMap D.E (LocField w) d.val) =
        WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ)) := by
      rw [v_algebraMap_eq_intValuation, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hd_ne,
        hmult]
    rw [map_mul, map_mul, Valuation.map_neg, hv_d, hv_inv w, ← mul_assoc, ← WithZero.exp_add,
      neg_add_cancel, WithZero.exp_zero, one_mul] at hmem_w
    exact hmem_w
  · intro ha d hd_mem
    rw [mem_Ô] at ha ⊢
    intro w
    change Valued.v (algebraMap D.E (LocField w) d.val *
        (-((D.deltaFin⁻¹).val w) * a w)) ≤ 1
    rcases eq_or_ne d 0 with rfl | hd_ne
    · simp
    have h_span_ne : Ideal.span {d} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hd_ne
    have h_le : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) ≤
        multiplicity w.asIdeal (Ideal.span {d}) :=
      multiplicity_le_of_dvd_ideal w h_diff_ne h_span_ne (Ideal.dvd_span_singleton.2 hd_mem)
    have hv_d : Valued.v (algebraMap D.E (LocField w) d.val) =
        WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {d}) : ℤ)) := by
      rw [v_algebraMap_eq_intValuation, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hd_ne]
    rw [map_mul, map_mul, Valuation.map_neg, ← mul_assoc, hv_d, hv_inv w, ← WithZero.exp_add]
    have hprod_le : WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {d}) : ℤ) +
        (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ)) ≤ 1 := by
      change WithZero.exp _ ≤ WithZero.exp 0
      rw [WithZero.exp_le_exp]
      omega
    exact (mul_le_mul_of_nonneg_left (ha w) zero_le).trans (by simpa using hprod_le)

/-- Global denominator bound `c_W` for `D.uFin`. -/
noncomputable def cW : ℕ :=
  (toTowerDatum P D.towerExp).cFM * Ideal.absNorm (Ideal.span {baseJInvInt P})

lemma cW_pos : 0 < D.cW := by
  let W := toTowerDatum P D.towerExp
  have hj_ne : baseJInvInt P ≠ 0 := by
    intro h0
    apply W.jLInvInt_ne_zero
    change algebraMap (𝓞 P.L) (𝓞 D.E) (baseJInvInt P) = 0
    rw [h0, map_zero]
  have hnorm_pos : 0 < Ideal.absNorm (Ideal.span {baseJInvInt P}) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (Ideal.span_singleton_eq_bot.not.2 hj_ne))
  exact Nat.mul_pos W.cFM_pos hnorm_pos

lemma uFin_dvd_cW : (D.cW : 𝔸f D.E) * D.uFin⁻¹.val ∈ Ô D.E := by
  let W := toTowerDatum P D.towerExp
  have h_rel_dvd : Ideal.span {W.relDifferentGen} ∣ differentIdeal ℤ (𝓞 D.E) := by
    have h1 := W.map_differentIdeal_adjoin_eq_span W.isPrimitiveRoot_zetaInt
    let K := IntermediateField.adjoin ℚ {(W.zetaInt : D.E)}
    have _ : IsScalarTower (𝓞 K) (𝓞 D.E) D.E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
    have _ : IsScalarTower ℤ (𝓞 K) (𝓞 D.E) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
    have htower := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 D.E)
    have h1' : (differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 D.E)) =
        Ideal.span {W.relDifferentGen} := h1
    rw [show differentIdeal ℤ (𝓞 D.E) =
        differentIdeal (𝓞 K) (𝓞 D.E) * (differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 D.E))
        from htower, h1']
    exact dvd_mul_left _ _
  obtain ⟨J, hJ⟩ := h_rel_dvd
  have h_delta_fac : W.deltaE = W.differentGenPhase * (W.relDifferentGen * ((W.cFM : 𝓞 D.E) * W.jLInvInt)) := by
    rw [W.deltaE_def]; ring
  have h_span_delta : Ideal.span {W.deltaE} =
      Ideal.span {W.relDifferentGen} * Ideal.span {(W.cFM : 𝓞 D.E) * W.jLInvInt} := by
    rw [h_delta_fac, Ideal.span_singleton_mul_left_unit W.isUnit_differentGenPhase,
      Ideal.span_singleton_mul_span_singleton]
  have h_rel_ne : Ideal.span {W.relDifferentGen} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (RingOfIntegers.coe_ne_zero_iff.1 W.relDifferentGen_ne_zero)
  have h_exc_eq : Ideal.span {(W.cFM : 𝓞 D.E) * W.jLInvInt} = J * W.excessIdeal := by
    apply mul_left_cancel₀ h_rel_ne
    rw [← h_span_delta, W.span_deltaE_eq_different_mul_excessIdeal, hJ, mul_assoc]
  have h_cFM_j_mem : (W.cFM : 𝓞 D.E) * W.jLInvInt ∈ W.excessIdeal := by
    have hmem : (W.cFM : 𝓞 D.E) * W.jLInvInt ∈ Ideal.span {(W.cFM : 𝓞 D.E) * W.jLInvInt} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [h_exc_eq] at hmem
    exact Ideal.mul_le_right hmem
  have h_norm_mem : ((Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℕ) : 𝓞 P.L) ∈
      Ideal.span {baseJInvInt P} := Ideal.absNorm_mem _
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 h_norm_mem
  have hcW_eq : (D.cW : 𝓞 D.E) =
      ((W.cFM : 𝓞 D.E) * W.jLInvInt) * algebraMap (𝓞 P.L) (𝓞 D.E) q := by
    have hmap := congrArg (algebraMap (𝓞 P.L) (𝓞 D.E)) hq
    simp only [map_natCast, map_mul] at hmap
    change ((Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℕ) : 𝓞 D.E) =
      W.jLInvInt * algebraMap (𝓞 P.L) (𝓞 D.E) q at hmap
    calc (D.cW : 𝓞 D.E)
        = (W.cFM : 𝓞 D.E) * ((Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℕ) : 𝓞 D.E) := by
            simp [cW, W]
      _ = ((W.cFM : 𝓞 D.E) * W.jLInvInt) * algebraMap (𝓞 P.L) (𝓞 D.E) q := by
            rw [hmap]; ring
  have hcW_mem : (D.cW : 𝓞 D.E) ∈ W.excessIdeal := by
    rw [hcW_eq]
    exact W.excessIdeal.mul_mem_right _ h_cFM_j_mem
  rw [mem_Ô]
  intro w
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have h_delta_ne : W.deltaE ≠ 0 := W.deltaE_ne_zero
  have h_span_ne : Ideal.span {W.deltaE} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 h_delta_ne
  have h_exc_ne : W.excessIdeal ≠ ⊥ := W.excessIdeal_ne_bot
  have hfin : FiniteMultiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E) * W.excessIdeal) :=
    FiniteMultiplicity.of_prime_left w.prime (W.span_deltaE_eq_different_mul_excessIdeal ▸ h_span_ne)
  have hmult_delta : multiplicity w.asIdeal (Ideal.span {W.deltaE}) =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) + multiplicity w.asIdeal W.excessIdeal := by
    rw [W.span_deltaE_eq_different_mul_excessIdeal, multiplicity_mul w.prime hfin]
  have hu_w : D.uFin.val w = algebraMap D.E (LocField w) W.deltaE.val * x.val w := rfl
  have hv_x : Valued.v (x.val w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) :=
    v_weilData_j_mul_alpha_mul_star w
  have hv_u : Valued.v (D.uFin.val w) =
      WithZero.exp (-(multiplicity w.asIdeal W.excessIdeal : ℤ)) := by
    rw [hu_w, map_mul, v_algebraMap_eq_intValuation,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h_delta_ne, hmult_delta,
      hv_x, ← WithZero.exp_add]
    congr 1
    omega
  have hv_u_inv : Valued.v (D.uFin⁻¹.val w) =
      WithZero.exp (multiplicity w.asIdeal W.excessIdeal : ℤ) := by
    have hmul : D.uFin⁻¹.val w * D.uFin.val w = 1 := by
      rw [← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl
    have hvmul := congrArg Valued.v hmul
    rw [map_mul, map_one, hv_u] at hvmul
    exact (eq_inv_of_mul_eq_one_left hvmul).trans (by rw [← WithZero.exp_neg, neg_neg])
  have hcW_ne : (D.cW : 𝓞 D.E) ≠ 0 := Nat.cast_ne_zero.2 D.cW_pos.ne'
  have hcW_span_ne : Ideal.span {(D.cW : 𝓞 D.E)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hcW_ne
  have hcW_le : multiplicity w.asIdeal W.excessIdeal ≤
      multiplicity w.asIdeal (Ideal.span {(D.cW : 𝓞 D.E)}) :=
    multiplicity_le_of_dvd_ideal w h_exc_ne hcW_span_ne (Ideal.dvd_span_singleton.2 hcW_mem)
  have hv_cW : Valued.v ((D.cW : 𝔸f D.E) w) =
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {(D.cW : 𝓞 D.E)}) : ℤ)) := by
    change Valued.v (D.cW : LocField w) = _
    have hcW_coe : ((D.cW : 𝓞 D.E) : D.E) = (D.cW : D.E) := rfl
    rw [← map_natCast (algebraMap D.E (LocField w)), ← hcW_coe, v_algebraMap_eq_intValuation,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hcW_ne]
  rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, hv_cW, hv_u_inv, ← WithZero.exp_add]
  change WithZero.exp _ ≤ WithZero.exp 0
  rw [WithZero.exp_le_exp]
  omega

private lemma baseCL₀_le_absDiscBase (P : Parameters) : baseCL₀ P ≤ P.absDiscBase := by
  let _ : Algebra P.L P.L₀ := (LToL₀ P).toRingHom.toAlgebra
  have _ : IsScalarTower ℤ (𝓞 P.L) (𝓞 P.L₀) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have _ : IsScalarTower (𝓞 P.L) P.L P.L₀ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  have _ : IsScalarTower (𝓞 P.L) (𝓞 P.L₀) P.L₀ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  have _ : IsScalarTower ℤ P.L P.L₀ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hle : differentIdeal ℤ (𝓞 P.L₀) ≤ differentIdeal (𝓞 P.L) (𝓞 P.L₀) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.L) (𝓞 P.L₀)]
    exact Ideal.mul_le_left
  have hdvd : baseCL₀ P ∣ Ideal.absNorm (differentIdeal ℤ (𝓞 P.L₀)) :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [NumberField.absNorm_differentIdeal P.L₀ (𝓞 P.L₀)] at hdvd
  exact Nat.le_of_dvd P.absDiscBase_pos hdvd

private lemma basePol_bounds (P : Parameters) :
    (baseDenom P : ℝ) ≤ P.C_Omega ∧
    (Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℝ) ≤ P.C_Omega ∧
    (∀ w : InfinitePlace P.L, w (baseJInvInt P : P.L) ≤ P.C_Omega) ∧
    (∀ w : InfinitePlace P.L, P.C_Omega⁻¹ ≤ w (baseJInvInt P : P.L)) := by
  classical
  have hpol : RawBasePolProp P.δ P.delta_isTotallyPositive := exists_base_polarization P
  have hpol_eq : basePolBound P.F P.δ =
      (baseDenom P : ℝ) +
        (Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℝ) +
        ∑ w : InfinitePlace P.L, (w (baseJInvInt P : P.L) + (w (baseJInvInt P : P.L))⁻¹) := by
    unfold basePolBound
    rw [dite_eq_left P.delta_isTotallyPositive, dite_eq_left hpol]
    rfl
  have hle : (baseDenom P : ℝ) + (Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℝ) +
      ∑ w : InfinitePlace P.L, (w (baseJInvInt P : P.L) + (w (baseJInvInt P : P.L))⁻¹) ≤ P.C_Omega :=
    hpol_eq ▸ P.C_Omega_basePol_ge
  have hdn : (0 : ℝ) ≤ baseDenom P := Nat.cast_nonneg _
  have han : (0 : ℝ) ≤ Ideal.absNorm (Ideal.span {baseJInvInt P}) := Nat.cast_nonneg _
  have hsum_nonneg : 0 ≤ ∑ w : InfinitePlace P.L,
      (w (baseJInvInt P : P.L) + (w (baseJInvInt P : P.L))⁻¹) :=
    Finset.sum_nonneg fun w _ ↦ add_nonneg (w.1.nonneg _) (inv_nonneg.2 (w.1.nonneg _))
  have hterm_le (w : InfinitePlace P.L) :
      w (baseJInvInt P : P.L) + (w (baseJInvInt P : P.L))⁻¹ ≤ P.C_Omega := by
    have hsingle : w (baseJInvInt P : P.L) + (w (baseJInvInt P : P.L))⁻¹ ≤
        ∑ u : InfinitePlace P.L, (u (baseJInvInt P : P.L) + (u (baseJInvInt P : P.L))⁻¹) :=
      Finset.single_le_sum (fun u _ ↦ add_nonneg (u.1.nonneg _) (inv_nonneg.2 (u.1.nonneg _)))
        (Finset.mem_univ w)
    linarith
  have hj_pos (w : InfinitePlace P.L) : 0 < w (baseJInvInt P : P.L) := by
    change 0 < w.1 (baseJ P)⁻¹
    rw [AbsoluteValue.pos_iff]
    exact inv_ne_zero (base_spec P).1.ξ_ne_zero
  refine ⟨by linarith, by linarith, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hnn : 0 ≤ (w (baseJInvInt P : P.L))⁻¹ := inv_nonneg.2 (w.1.nonneg _)
    linarith [hterm_le w]
  · have hnn : 0 ≤ w (baseJInvInt P : P.L) := w.1.nonneg _
    exact inv_le_of_inv_le₀ (hj_pos w) (by linarith [hterm_le w])

private lemma expand_cyclotomic_towerDeg (P : Parameters) (s : ℕ) :
    Polynomial.expand ℂ (towerDeg s) (Polynomial.cyclotomic P.q₀ ℂ) =
      Polynomial.cyclotomic (P.q₁ s) ℂ := by
  rw [Parameters.q₁, towerDeg, mul_comm (3 ^ (Nat.log 3 s + 5)) (2 ^ s), Polynomial.expand_mul,
    expand_pow_cyclotomic Nat.prime_three P.three_dvd_q₀ (Nat.log 3 s + 5) ℂ,
    expand_pow_cyclotomic Nat.prime_two (P.two_dvd_q₀.mul_right _) s ℂ,
    mul_assoc, mul_comm (3 ^ (Nat.log 3 s + 5)) (2 ^ s)]

/-- Unconditional upper bound `c_W ≤ b`. -/
lemma cW_le_b : (D.cW : ℝ) ≤ D.b := by
  obtain ⟨hden, habs, _, _⟩ := basePol_bounds P
  have hcl₀ : (baseCL₀ P : ℝ) ≤ P.absDiscBase := Nat.cast_le.2 (baseCL₀_le_absDiscBase P)
  have hcb64 : (64 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).1
  have had : (P.absDiscBase : ℝ) ≤ P.constantBound :=
    (le_constantBound (P := P)).2.2.2.2.2.2.1
  have hco : P.C_Omega ≤ P.constantBound :=
    (le_constantBound (P := P)).2.2.2.2.2.2.2.2.2.1
  have h1 : 1e12 * P.constantBound ≤ log D.logB := D.scale_inequalities.1
  have one_le_logB : (1 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hlogB_ge : 1e12 * P.constantBound ≤ D.logB :=
    h1.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hcW_le : (D.cW : ℝ) ≤ P.constantBound ^ 4 := by
    have hcW_def : (D.cW : ℝ) =
        (baseCL₀ P : ℝ) * (baseDenom P : ℝ) ^ 2 *
          (Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℝ) := by
      unfold cW TowerDatum.cFM
      change (((baseCL₀ P * baseDenom P ^ 2) *
        Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℕ) : ℝ) = _
      push_cast
      rfl
    rw [hcW_def]
    have h_a : (baseCL₀ P : ℝ) ≤ P.constantBound := hcl₀.trans had
    have h_b : (baseDenom P : ℝ) ≤ P.constantBound := hden.trans hco
    have h_c : (Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℝ) ≤ P.constantBound := habs.trans hco
    calc (baseCL₀ P : ℝ) * (baseDenom P : ℝ) ^ 2 *
          (Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℝ)
        ≤ P.constantBound * P.constantBound ^ 2 * P.constantBound := by gcongr
      _ = P.constantBound ^ 4 := by ring
  have h_cb_exp : P.constantBound ^ 4 ≤ exp (4 * P.constantBound) := by
    calc P.constantBound ^ 4 ≤ (exp P.constantBound) ^ 4 := by
          gcongr; linarith [add_one_le_exp P.constantBound]
      _ = exp (4 * P.constantBound) := by rw [← exp_natCast_mul]; norm_num
  exact hcW_le.trans (h_cb_exp.trans (exp_le_exp.2 (by linarith)))

/-- Unconditional archimedean range `v (deltaE) ∈ [2, b]` at every infinite place. -/
lemma apply_deltaE_mem_Icc (v : D.Φ) : v D.deltaE.val ∈ Set.Icc 2 D.b := by
  let W := toTowerDatum P D.towerExp
  let w₀ : ℂ := New.Φ v W.ζ ^ towerDeg D.towerExp
  have hz : IsPrimitiveRoot (New.Φ v W.ζ) (P.q₁ D.towerExp) :=
    (P.isPrimitiveRoot_zeta D.towerExp).map_of_injective (New.Φ v).injective
  have hz_norm : ‖New.Φ v W.ζ‖ = 1 := hz.norm'_eq_one (NeZero.ne _)
  have hw₀ : w₀ ∈ primitiveRoots P.q₀ ℂ := by
    rw [mem_primitiveRoots P.q₀_pos]
    exact hz.pow (NeZero.pos _) (mul_comm _ _)
  let f : 𝓞 D.E →+* ℂ := (New.Φ v).comp (algebraMap (𝓞 D.E) D.E)
  have hf_zeta : f W.zetaInt = New.Φ v W.ζ := rfl
  have hv_norm : ‖f W.relDifferentGen‖ = v (W.relDifferentGen : D.E) := by
    change ‖New.Φ v (W.relDifferentGen : D.E)‖ = v (W.relDifferentGen : D.E)
    rw [← InfinitePlace.apply, New.PlaceEmbedding.mk_Φ]
  have hf_rel : f W.relDifferentGen =
      (Polynomial.cyclotomic (P.q₁ D.towerExp) ℂ).derivative.eval (New.Φ v W.ζ) := by
    change f (Polynomial.eval₂ (RingHom.id _) W.zetaInt
      (Polynomial.cyclotomic (P.q₁ D.towerExp) (𝓞 D.E)).derivative) = _
    rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map,
      ← Polynomial.derivative_map, Polynomial.map_cyclotomic, hf_zeta]
  have hrel_eq : v (W.relDifferentGen : D.E) =
      (towerDeg D.towerExp : ℝ) *
        ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖ := by
    rw [← hv_norm, hf_rel, ← expand_cyclotomic_towerDeg, Polynomial.derivative_expand,
      Polynomial.eval_mul, Polynomial.expand_eval, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_mul, Complex.norm_natCast,
      norm_pow, hz_norm, one_pow, mul_one, mul_comm]
  have hderiv_pos : 0 < ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖ := by
    have hpos : 0 < v (W.relDifferentGen : D.E) := by
      change 0 < v.1 (W.relDifferentGen : D.E)
      rw [AbsoluteValue.pos_iff]
      exact W.relDifferentGen_ne_zero
    rw [hrel_eq] at hpos
    exact pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  have hderiv_log :
      |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖| ≤ P.constantBound := by
    have hsingle : |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖| ≤
        ∑ w ∈ primitiveRoots P.q₀ ℂ,
          |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
      Finset.single_le_sum (f := fun w ↦
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|)
        (fun _ _ ↦ abs_nonneg _) hw₀
    have hv_nn := P.vacuumBoundConst_nonneg
    have ho_nn := P.omegaVacConst_nonneg
    have hd2_nn := P.D₂_nonneg
    have hdp_nn := P.D_proj_nonneg
    have hcb_nn := P.C_BPhi_nonneg
    have hco_nn := P.C_Omega_nonneg
    have hld_nn := abs_nonneg P.logDerivConst
    have hsum_le : ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| ≤ P.constantBound := by
      unfold Parameters.constantBound
      linarith [show (0 : ℝ) ≤ P.g from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ P.degM'' from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ (P.degM'' : ℝ) ^ 2 from sq_nonneg _,
        show (0 : ℝ) ≤ P.ramifiedRad from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ P.absDiscBase from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ P.q₀ from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ P.ellDelta from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ P.mStar from Nat.cast_nonneg _]
    exact hsingle.trans hsum_le
  rw [abs_le] at hderiv_log
  have hderiv_lo : exp (-P.constantBound) ≤ ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖ :=
    (Real.le_log_iff_exp_le hderiv_pos).1 hderiv_log.1
  have hderiv_hi : ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖ ≤ exp P.constantBound :=
    (Real.log_le_iff_le_exp hderiv_pos).1 hderiv_log.2
  let wL : InfinitePlace P.L := v.comap (algebraMap P.L D.E)
  obtain ⟨hden, _, hw_le, hw_inv⟩ := basePol_bounds P
  have hcb64 : (64 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).1
  have had : (P.absDiscBase : ℝ) ≤ P.constantBound :=
    (le_constantBound (P := P)).2.2.2.2.2.2.1
  have hco : P.C_Omega ≤ P.constantBound :=
    (le_constantBound (P := P)).2.2.2.2.2.2.2.2.2.1
  have h1 : 1e12 * P.constantBound ≤ log D.logB := D.scale_inequalities.1
  have h2 : 100 * log D.logB ≤ D.logX := D.scale_inequalities.2.1
  have h3 : 1e6 * D.logX ≤ D.logX₁ := D.scale_inequalities.2.2.1
  have hC_pos : 0 < P.C_Omega := by
    have := P.C_Omega_ge
    have := abs_nonneg (-(1 + crossConst P.F P.δ))
    have := abs_nonneg (Real.log (2 * Real.pi))
    linarith
  have hC_exp : P.C_Omega ≤ exp P.constantBound :=
    hco.trans (by linarith [add_one_le_exp P.constantBound])
  have hw_lo : exp (-P.constantBound) ≤ wL (baseJInvInt P : P.L) := by
    rw [exp_neg]
    exact (inv_anti₀ hC_pos hC_exp).trans (hw_inv wL)
  have hw_hi : wL (baseJInvInt P : P.L) ≤ exp P.constantBound := (hw_le wL).trans hC_exp
  have hcFM_lo : (1 : ℝ) ≤ (W.cFM : ℝ) := by
    exact_mod_cast W.cFM_pos
  have hcFM_hi : (W.cFM : ℝ) ≤ exp (3 * P.constantBound) := by
    have hcFM_eq : (W.cFM : ℝ) = (baseCL₀ P : ℝ) * (baseDenom P : ℝ) ^ 2 := by
      change ((baseCL₀ P * baseDenom P ^ 2 : ℕ) : ℝ) = _
      push_cast
      rfl
    rw [hcFM_eq]
    have h_a : (baseCL₀ P : ℝ) ≤ exp P.constantBound :=
      (Nat.cast_le.2 (baseCL₀_le_absDiscBase P)).trans
        (had.trans (by linarith [add_one_le_exp P.constantBound]))
    have h_b : (baseDenom P : ℝ) ≤ exp P.constantBound := hden.trans hC_exp
    calc (baseCL₀ P : ℝ) * (baseDenom P : ℝ) ^ 2
        ≤ exp P.constantBound * (exp P.constantBound) ^ 2 := by gcongr
      _ = exp P.constantBound * exp (2 * P.constantBound) := by
          rw [← exp_natCast_mul]; norm_num
      _ = exp (3 * P.constantBound) := by rw [← exp_add]; ring_nf
  have hdelta_eq : v D.deltaE.val =
      (W.cFM : ℝ) * ((towerDeg D.towerExp : ℝ) *
          ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖) *
        wL (baseJInvInt P : P.L) := by
    change v W.deltaE.val = _
    rw [W.infinitePlace_apply_deltaE v, hrel_eq]
    rfl
  rw [hdelta_eq]
  have htd_lo : D.x ^ 10 ≤ (towerDeg D.towerExp : ℝ) := by
    have hpow : D.x ^ 10 ≤ (2 : ℝ) ^ D.towerExp := D.le_of_hasLogBound
    have htd : (2 : ℝ) ^ D.towerExp ≤ (towerDeg D.towerExp : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (2 ^ D.towerExp) (by positivity)
    exact hpow.trans htd
  have htd_hi : (towerDeg D.towerExp : ℝ) ≤ D.b / D.x₁ := by
    have hb_pos : 0 < D.natB := by
      rw [← Nat.cast_pos (α := ℝ), ← D.exp_logB]
      exact exp_pos D.logB
    have hdvd : D.q₁ * D.natX₁ ≤ D.natB := Nat.le_of_dvd hb_pos D.dvd_natB
    have hmul : (towerDeg D.towerExp : ℝ) * D.x₁ ≤ D.b := by
      have htd_q1 : towerDeg D.towerExp ≤ D.q₁ := Nat.le_mul_of_pos_left _ P.q₀_pos
      calc (towerDeg D.towerExp : ℝ) * D.x₁ ≤ (D.q₁ : ℝ) * D.x₁ := by gcongr
        _ = ((D.q₁ * D.natX₁ : ℕ) : ℝ) := by push_cast; rw [← D.exp_logX₁]
        _ ≤ (D.natB : ℝ) := by exact_mod_cast hdvd
        _ = D.b := D.exp_logB.symm
    exact (le_div_iff₀ (exp_pos D.logX₁)).2 hmul
  constructor
  · have h_log2 : (2 : ℝ) ≤ exp (10 * D.logX - 2 * P.constantBound) := by
      have h2e : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_two]
      exact h2e.trans (exp_le_exp.2 (by linarith))
    calc (2 : ℝ) ≤ exp (10 * D.logX - 2 * P.constantBound) := h_log2
      _ = 1 * (D.x ^ 10 * exp (-P.constantBound)) * exp (-P.constantBound) := by
          rw [Data.x, ← exp_natCast_mul, one_mul, ← exp_add, ← exp_add]
          ring_nf
      _ ≤ (W.cFM : ℝ) * ((towerDeg D.towerExp : ℝ) *
            ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖) * wL (baseJInvInt P : P.L) := by
          gcongr
  · calc (W.cFM : ℝ) * ((towerDeg D.towerExp : ℝ) *
            ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w₀‖) * wL (baseJInvInt P : P.L)
        ≤ exp (3 * P.constantBound) * ((D.b / D.x₁) * exp P.constantBound) * exp P.constantBound := by
          gcongr
      _ = (exp (3 * P.constantBound) * exp P.constantBound * exp P.constantBound) * D.b / D.x₁ := by
          ring
      _ = exp (5 * P.constantBound) * D.b / D.x₁ := by
          rw [← exp_add, ← exp_add]
          ring_nf
      _ ≤ D.x₁ * D.b / D.x₁ := by
          gcongr
          rw [Data.x₁, exp_le_exp]
          linarith
      _ = D.b := mul_div_cancel_left₀ _ (exp_ne_zero D.logX₁)

/-- Unconditional inequality `c_W ≤ M * ‖Φ_v(ϖ)‖ / (2 π)` at every infinite place. -/
lemma cW_le_abs_realM (v : D.Φ) :
    (D.cW : ℝ) ≤ D.M * ‖New.Φ v D.deltaE.val‖ / (2 * Real.pi) := by
  have hv_norm : ‖New.Φ v D.deltaE.val‖ = v D.deltaE.val := by
    rw [← InfinitePlace.apply, New.PlaceEmbedding.mk_Φ]
  rw [hv_norm]
  have h2 : (2 : ℝ) ≤ v D.deltaE.val := (D.apply_deltaE_mem_Icc v).1
  have hcW : (D.cW : ℝ) ≤ D.b := D.cW_le_b
  have hM : D.b ^ 20 ≤ D.M := D.M_mem_Icc.1
  have hb4 : (4 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb_step : D.b ≤ D.b ^ 20 * 2 / (2 * Real.pi) := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    have hpow : D.b * 4 ≤ D.b ^ 20 := by
      have h4_le : (4 : ℝ) ≤ D.b ^ 19 :=
        hb4.trans (le_self_pow₀ (by linarith) (by norm_num))
      calc D.b * 4 ≤ D.b * D.b ^ 19 := by gcongr
        _ = D.b ^ 20 := by ring
    calc D.b = (D.b * 4) * 2 / 8 := by ring
      _ ≤ (D.b ^ 20) * 2 / (2 * Real.pi) := by gcongr
  calc (D.cW : ℝ) ≤ D.b := hcW
    _ ≤ D.b ^ 20 * 2 / (2 * Real.pi) := hb_step
    _ ≤ D.M * v D.deltaE.val / (2 * Real.pi) := by gcongr

end DifferentData

section FillingConstruction

open MeasureTheory Matrix Finset Fintype Real _root_.New.Tower.Parameters _root_.New.Tower.Seesaw

variable {P : Parameters} (D : Data P)

/-- An orthonormal frame with the signs of `Y₀`. -/
noncomputable instance unitarySignFrameY : UnitarySignFrame D.shape (D.signsY 0 ·) :=
  Nonempty.some <|
  have ⟨p, hp_form, hp_unitary⟩ := exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix
    D.shape.towerBesselIndexEquiv (.id ℂ)
    one_pos ((D.negCount_gridSigns false 0 0).trans (by
      have := D.m_even
      have : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
      change (D.m - 0 + 0) / 2 = (2 * (D.m / 2 - 1) + 1 + 1) / 2
      omega))
  ⟨{ matrix := (.mkOfMulEqOne _ _ (hp_unitary rfl))⁻¹
     gram_eq := by
       convert! hp_form
       simp [← ext_iff, gradedGram, Shape.towerBesselIndexEquiv, splitGram, middleGram, Fin.rev,
         Matrix.one_apply]
       lia
     mem_unitary := ⟨hp_unitary rfl, Units.inv_mul _⟩ }⟩

private lemma abs_targetParameter_sub_lowestKType_le_and_eq
    {z : Bool} {τ : D.Φ} {ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat)}
    (h_entry : ∀ x : D.GridIndex z 0 0,
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat)
    (y : D.GridIndex z 0 0) :
    let L : ℤ := 2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
    let N : ℕ := D.r + z.toNat
    |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) := by
  intro L N
  let count (a i : ℕ) : ℤ :=
    (if D.targetParameter τ i < D.targetParameter τ a then 1
      else if D.targetParameter τ a < D.targetParameter τ i then -1 else 0) *
    (if (i + 1 - D.k) % 2 = (a + 1 - D.k) % 2 then 1 else -1)
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_count (M a : ℕ) : |∑ i ∈ Finset.range M, count a i| ≤ M ∧ (a + 1 < D.k →
      ∑ i ∈ Finset.range M, count a i + M = ↑(M + M ⊓ D.k - 1 - 2 * a - (M - D.k) % 2)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      grind [targetParameter_eq]
  have h_sign (i i' : ℕ) : entrySign 0 0 i = entrySign 0 0 i' ↔ i % 2 = i' % 2 := by
    have h_ne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [entrySign_eq_ite, entrySign_eq_ite]
    grind
  have h_L : L = ∑ i ∈ Finset.range N, count (ν y) i := by
    simp only [L, two_mul_lowestKType (hasGap_gridParam ..), twoRho, Finset.card_filter,
      reindex_equiv ν.symm, h_entry, ν.apply_symm_apply, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp only [ne_eq, h_sign]
    rw [← Fin.sum_univ_eq_sum_range, sub_sub_eq_add_sub, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by grind
  rw [h_L]
  exact h_count N (ν y)

private lemma exists_isSteep_filling (z : Bool) :
    ∃ e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0,
      ∀ τ : D.Φ, _root_.New.DiscreteSeries.IsSteep (D.gridParam z 0 0 0 τ) (D.liftWeight 0 τ) e := by
  let ν : D.GridIndex z 0 0 ≃ Fin (D.r + z.toNat) := D.gridNumber z
  let e : D.InitIndex 0 ⊕ Fin (2 * D.ϱ + 2 + z.toNat) ≃ D.GridIndex z 0 0 :=
    finSumFinEquiv.trans ((finCongr (by grind [n])).trans ν.symm)
  have he_inl (x : D.InitIndex 0) : (ν (e (.inl x)) : ℕ) = x := by simp [e]
  have he_inr (i : Fin (2 * D.ϱ + 2 + z.toNat)) : (ν (e (.inr i)) : ℕ) = D.n 0 - 1 + i := by
    simp [e]
  refine ⟨e, fun τ ↦ ?_⟩
  have h_entry (x : D.GridIndex z 0 0) :
      D.gridSigns z 0 0 0 x = entrySign 0 0 (ν x + 1 - D.k) ∧
      D.gridParam z 0 0 0 τ x = 2 * D.targetParameter τ (ν x) + z.toNat := by
    cases z <;> aesop (add simp [gridSigns, gridNumber])
  have h_sq_le : D.gap ^ 2 ≤ D.liftWeight 0 τ := D.nat_le_of_hasLogBound
  have h_far : D.liftWeight D.gap τ ≤ 2 * D.liftWeight 0 τ := by grind
  have h_count (y : D.GridIndex z 0 0) :
      let L : ℤ :=
        2 * D.targetParameter τ (ν y) + z.toNat - 2 * (D.gridParam z 0 0 0 τ).lowestKType y
      let N : ℕ := D.r + z.toNat
      |L| ≤ N ∧ (ν y + 1 < D.k → L + N = ↑(N + N ⊓ D.k - 1 - 2 * ν y - (N - D.k) % 2)) :=
    D.abs_targetParameter_sub_lowestKType_le_and_eq h_entry y
  refine ⟨fun x ↦ ?_, fun i ↦ ?_, fun x ↦ ?_, fun i i' h_lt ↦ ?_, fun i ↦ ?_⟩
  · grind [entrySign_eq_ite]
  · rw [neg_one_pow_eq_ite]
    grind [entrySign_eq_ite]
  · grind [targetParameter_eq, Bool]
  · grind [targetParameter_eq, Bool]
  · have h_mem : -(3 * D.liftWeight 0 τ : ℤ) ≤ (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ∧
        (D.gridParam z 0 0 0 τ).lowestKType (e (.inr i)) ≤ -(D.liftWeight 0 τ : ℤ) := by
      grind [targetParameter_eq, Bool]
    rw [Set.mem_Icc, neg_mul]
    exact_mod_cast h_mem

lemma abs_paramW_le (v : D.Φ) (i : D.RowIndex) : |D.paramW v i| ≤ ↑(3 * D.a) :=
  (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast D.nat_le_of_hasLogBound)

/-- If Weyl's dimension polynomial at `D.paramW v` has entries bounded by `3 * D.a`, it is at most
`b ^ (2 r ^ 2)`. -/
lemma weylDimensionPoly_paramW_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) ≤ D.b ^ (2 * D.r ^ 2) := by
  have hb : 1 ≤ D.b ^ 2 := one_le_pow₀ D.le_of_hasLogBound
  have h_factor (i j : D.RowIndex) : |(D.paramW v i - D.paramW v j : ℝ) / 2| ≤ D.b ^ 2 := by
    rify at h_abs
    grw [abs_div, abs_sub, h_abs, h_abs, abs_two, add_self_div_two]
    exact D.le_of_hasLogBound
  have h_denom : (1 : ℝ) ≤ ∏ i ∈ Finset.range (Fintype.card D.RowIndex), ↑i.factorial :=
    Finset.one_le_prod₀ fun i _ ↦ mod_cast i.factorial_pos
  have h_num : |∏ i, ∏ j with D.paramW v j < D.paramW v i, ((D.paramW v i - D.paramW v j : ℝ) / 2)| =
      ∏ i, ∏ j with D.paramW v j < D.paramW v i, |(D.paramW v i - D.paramW v j : ℝ) / 2| := by
    simp only [abs_prod]
  calc weylDimensionPoly (D.paramW v)
      ≤ |∏ i, ∏ j with D.paramW v j < D.paramW v i, ((D.paramW v i - D.paramW v j : ℝ) / 2)| /
          ∏ i ∈ Finset.range (Fintype.card D.RowIndex), ↑i.factorial := by
        rw [weylDimensionPoly]
        exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |∏ i, ∏ j with D.paramW v j < D.paramW v i, ((D.paramW v i - D.paramW v j : ℝ) / 2)| := by
        simpa only [div_one] using div_le_self (abs_nonneg _) h_denom
    _ = ∏ i, ∏ j with D.paramW v j < D.paramW v i, |(D.paramW v i - D.paramW v j : ℝ) / 2| := h_num
    _ ≤ ∏ _ : D.RowIndex, (D.b ^ 2) ^ D.r := by
        gcongr with i
        calc ∏ j with D.paramW v j < D.paramW v i, |(D.paramW v i - D.paramW v j : ℝ) / 2|
            ≤ ∏ _j ∈ Finset.univ.filter (fun j ↦ D.paramW v j < D.paramW v i), (D.b ^ 2) := by
              gcongr with j
              exact h_factor i j
          _ ≤ (D.b ^ 2) ^ D.r := by
              rw [prod_const]
              exact pow_le_pow_right₀ hb ((card_filter_le _ _).trans_eq
                (by rw [Finset.card_univ, D.card_rowIndex]))
    _ = D.b ^ (2 * D.r ^ 2) := by
        rw [prod_const, Finset.card_univ, D.card_rowIndex, ← pow_mul, ← pow_mul, ← sq]

/-- `D.shape.towerScaledVolumeRatio ≤ D.b ^ (2 * D.r ^ 2)`. -/
lemma scaledVolumeRatio_le : D.shape.towerScaledVolumeRatio ≤ D.b ^ (2 * D.r ^ 2) := by
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have h_pi : Real.pi ≤ D.b := D.le_of_hasLogBound
  have h_mul : (2 * D.shape.ϱ + 1) * D.k ≤ D.r ^ 2 := D.nat_le_of_hasLogBound
  grw [Shape.towerScaledVolumeRatio, show D.shape.k = D.k from D.card_X₀,
    show D.shape.r = D.r from D.card_rowIndex, D.volU_div_volU_le, h_pi, h_mul]
  exact le_of_eq (by ring)

lemma weylDimensionPoly_mul_scaledVolumeRatio_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) * D.shape.towerScaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
  have h_nonneg : 0 ≤ D.shape.towerScaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  grw [D.weylDimensionPoly_paramW_le v h_abs, D.scaledVolumeRatio_le,
    show D.shape.r = D.r from D.card_rowIndex, ← pow_add]
  exact le_of_eq (by ring)

/-- `D.shape.κ` weight `u ()` attached to `D.columnCount v` has a unique maximum entry and entries
bounded by `3 * D.a`. -/
lemma exists_lowestKType_eq_ite (v : D.Φ) {u : Unit → D.shape.κ → ℤ}
    (hu : IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u) :
    ∃ i : D.shape.κ,
      (∀ j : D.shape.κ, (toHCParam 1 (u ())).lowestKType j =
        ↑(if j = i then D.columnCount v 1 else 0 : ℕ)) ∧
      ∀ j : D.shape.κ, |u () j| ≤ ↑(3 * D.a) := by
  have h_card : card D.shape.κ = D.k := D.card_X₀
  have h_κ_pos : 0 < Fintype.card D.shape.κ := h_card.symm ▸ D.k_pos
  obtain ⟨i, hi⟩ := hu.exists_decreasingPosition_eq () h_κ_pos
  have hk : D.k ≤ D.a := D.nat_le_of_hasLogBound
  have h_column (p : ℕ) :
      ∑ q ∈ Ioo p (card D.shape.κ), D.columnCount v q = if p = 0 then D.columnCount v 1 else 0 := by
    rw [sum_eq_ite 1] <;> grind [columnCount]
  refine ⟨i, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h_position : decreasingPosition (u ()) j = 0 ↔ j = i := by
      grind [(hu ()).1, hu.eq_hcParameter () j]
    rw [hu.lowestKType_eq, diagramWeight_apply, rankAt, h_column]
    simp [h_position]
  · rw [hu.eq_hcParameter () j, hcParameter, diagramWeight_apply, h_column, Pi.zero_apply]
    grind [columnCount, decreasingPosition]

lemma realPlaceSizes : Floors.RealPlaceSizes D.shape (D.b ^ (6 * D.shape.n + 2))
    (D.shape.k - (3 * D.shape.n + 6)) D.b := by
  have h_card : D.shape.k = D.k := D.card_X₀
  have h_room : 10 ^ 9 * D.shape.n ^ 3 + (3 * D.shape.n + 6) < D.shape.k :=
    h_card.ge.trans_lt' D.nat_lt_of_hasLogBound
  exact {
    rho_eq := rfl, k_eq := by omega, mul_cube_lt_s := by omega
    eight_mul_r_le_rho := D.le_of_hasLogBound.trans (le_self_pow₀ D.le_of_hasLogBound nofun)
    pow_seven_le_k := h_card.ge.trans' D.nat_le_of_hasLogBound
    ten_pow_le_varrho := D.nat_le_of_hasLogBound
    two_le_b := D.le_of_hasLogBound }

lemma exponent_add_le_mul_sq_r :
    3 * (20 * (D.shape.r + D.shape.k) ^ 2) + 99 * D.shape.r ^ 2 ≤ 400 * D.shape.r ^ 2 := by
  have hk : D.shape.k ≤ D.shape.r := D.card_X₀.trans_le (D.k_le_r.trans D.card_rowIndex.ge)
  nlinarith

lemma liftWeight_add_columnCount_le (v : D.Φ) :
    3 * (D.liftWeight 0 v : ℝ) + D.columnCount v 1 ≤ D.b ^ 2 := by
  have h_count : D.columnCount v 1 ≤ D.a := by grind [columnCount]
  grw [h_count]
  exact D.le_of_hasLogBound

lemma rank_add_le_cube : D.shape.r + D.shape.k + (3 * D.a : ℕ) ≤ D.b ^ 3 := by
  rw [show D.shape.r = D.r from D.card_rowIndex, show D.shape.k = D.k from D.card_X₀]
  exact D.le_of_hasLogBound

lemma rank_sq_mul_log_le :
    10 ^ 30 * ((D.shape.r + D.shape.k) ^ 2 * (D.b ^ 3).log) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
  rw [show D.shape.r = D.r from D.card_rowIndex, show D.shape.k = D.k from D.card_X₀]
  exact D.le_of_hasLogBound

/-- **Bessel functions at a real place**: for each infinite place `v : D.Φ` there is a
`BesselSystem D.shape D.b D.f` of type `(D.paramW v, D.columnCount v)`. -/
lemma exists_besselSystem (v : D.Φ) :
    ∃ B : BesselSystem D.shape D.b D.f, IsDiscreteSeriesBessel B (D.paramW v)
      (D.columnCount v) := by
  have : IsHermitianInvolution D.shape.J₁ := _root_.New.RealPlace.isHermitianInvolution_J₁
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : _root_.New.DiscreteSeries.SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a) := D.abs_paramW_le v
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  have h_deg : l.formalDegree = weylDimensionPoly (D.paramW v) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap.mono D.nat_le_of_hasLogBound)).1
  obtain ⟨u, hu⟩ : ∃ u : Unit → D.shape.κ → ℤ, IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u :=
    ⟨_, isHCParam_hcParameter D.shape.κ _ 0⟩
  obtain ⟨rep, ⟨C, hC⟩, h_irred, h_cont, e, h_coef⟩ := exists_unitary_schur_rep hu
  have he : ‖e‖ = 1 := by
    have h_sq : ‖e‖ ^ 2 = 1 := by simpa using congrArg norm (h_coef 1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 h_sq
  obtain ⟨x, hx, h_volume⟩ : ∃ x : D.shape.G₁, besselLength x ≤ D.b ^ (5 * D.shape.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (D.b ^ (3 * (20 * (D.shape.r + D.shape.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : D.shape.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    obtain ⟨i, h_weight, h_abs_u⟩ := D.exists_lowestKType_eq_ite v hu
    obtain ⟨e_steep, h_steep⟩ := D.exists_isSteep_filling false
    have hu_gap : (toHCParam 1 (u ())).HasLargeGap (D.r ^ 7) := hu.hasGap () _
    let τ : D.InitIndex 0 ⊕ Unit ≃ D.shape.κ := Equiv.swap (.inr ()) i
    have hτ_eq (j : D.shape.κ) : (toHCParam 1 (u ())).lowestKType j =
        if j = τ (.inr ()) then (D.columnCount v 1 : ℤ) else 0 := by
      have hτ_val : τ (.inr ()) = i := by simp [τ]
      rw [hτ_val]
      simpa [apply_ite Nat.cast] using h_weight j
    obtain ⟨x, hx, h_period⟩ := (h_steep v).exists_stationary_point τ
      (ha := hτ_eq) (hB := D.le_of_hasLogBound)
      (hb := D.liftWeight_add_columnCount_le v) (hb_rank := D.le_of_hasLogBound) (hl := h_gap)
      (hu := hu_gap) (hL := h_abs) (hK := h_abs_u) (hβ := D.le_of_hasLogBound)
      (h_rank := D.rank_add_le_cube) (h_excess := D.rank_sq_mul_log_le)
    refine ⟨x, hx, ?_⟩
    rw [pow_mul]
    exact besselBallVolume_le_of_period x h_cont h_gap (by positivity) h_coef h_period
  let I : Type := WeylIndex D.shape.κ fun _ : Unit ↦ D.columnCount v
  obtain ⟨c, F, hF_eq, hF_fix, h_tail⟩ : ∃ (c : ℝ) (F : C(D.shape.G₁, EuclideanSpace ℂ I)),
      (∀ y : D.shape.G₁, F y = c • besselAverage l rep x e y) ∧
      convolve F (fun g : D.shape.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair D.b D.f rep (FullOrCut.select F (besselCut D.b F)) :=
    exists_isCutPair_besselAverage h_gap h_abs D.f h_cont he h_volume hx
      (hb_large := D.le_of_hasLogBound) (hr := D.nat_le_of_hasLogBound)
      (hm := D.exponent_add_le_mul_sq_r) (hL_le := D.le_of_hasLogBound)
      (hf := D.nat_le_of_hasLogBound)
  have hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : D.shape.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P : ℝ) (hP : D.b ^ 5 ≤ P) :
      HasSchurBound F rep P (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P hF_fix
      (D.le_of_hasLogBound.trans hP)
  have h_const : l.formalDegree * D.shape.towerScaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
    grw [h_deg, D.weylDimensionPoly_mul_scaledVolumeRatio_le v h_abs]
  obtain ⟨J, h_band⟩ : ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ,
      HasLocalBounds D.b (besselCut D.b F) l.formalDegree J := by
    have h_coeff : ∫⁻ g : D.shape.G₁, ‖quotientPairing F F g‖ₑ ^ 2 =
        .ofReal l.formalDegree⁻¹ * card I ^ 2 := by
      rw [← hF_norm]
      exact hF.lintegral_enorm_sq_integral_inner_translate h_gap h_tail.integrable hF_fix
    exact Floors.exists_hasLocalBounds_of_isCutBessel ⟨h_tail, D.realPlaceSizes, h_irred⟩ h_deg_pos
      h_coeff.le h_const (fun _ ↦ formalDegree_mul_volume_ball_le h_gap h_abs D.le_of_hasLogBound
        D.le_of_hasLogBound) D.nat_le_of_hasLogBound
  refine ⟨{
      Index := I, besselFn := FullOrCut.select F (besselCut D.b F),
      deg := l.formalDegree, deg_pos := h_deg_pos, rep := rep, isCutPair := h_tail,
      irreducible := h_irred, hasSchurBound := h_schur, eight_mul_rank_le := D.le_of_hasLogBound,
      bandLimit := J, hasLocalBounds := h_band }, {
      deg_eq := h_deg, exists_conj_rep_eq_schur := ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩,
      exists_eq_besselAverage :=
        ⟨c, x, e, fun y ↦ ⟨integrable_besselIntegrand x h_cont he h_gap y, hF_eq y⟩⟩,
      integral_dsKernel_mul := hF.tower_integral_dsKernel_mul_eq_of_convolve_eq h_gap hF_fix }⟩

/-- The prime `D.levelPrime i` divides an integral finite adele `r : Ô D.E` iff `r` and `star r`
vanish modulo each chosen place above `D.levelPrime i`. -/
lemma natCast_levelPrime_dvd_iff (i : Fin 2) (r : Ô D.E) :
    ↑(D.levelPrime i) ∣ r ↔
      ∀ w : D.ChosenPlace i, Valued.v (r.val w) < 1 ∧ Valued.v (r.val (star w.val)) < 1 := by
  have h_red : ↑(D.levelPrime i) ∣ r ↔ ∀ w : FinPlace D.E,
    ↑(D.levelPrime i) ∈ w.asIdeal → Valued.v (r.val w) < 1 := by
    have : Fact (D.levelPrime i).Prime := ⟨D.levelPrime_prime i⟩
    simpa using dvd_iff_reduceAt_eq_zero
      (fun {w} hw ↦ intValuation_natCast_of_isSplitCompletelyAt (D.levelPrime_isSplitCompletelyAt i) hw) r
  refine h_red.trans ⟨fun h_vanish ⟨w, _, hw⟩ ↦ ⟨h_vanish w hw, h_vanish (star w) (by simpa)⟩,
    fun h_pairs w hw ↦ ?_⟩
  by_cases h_chosen : D.IsChosen w
  · exact (h_pairs ⟨w, h_chosen, hw⟩).1
  · have h_conj := (h_pairs ⟨star w, (D.isChosen_star_iff hw).2 h_chosen, by simpa⟩).2
    rwa [star_star] at h_conj

/-- The assembled filling data `Filling D.E D.shape`, constructed unconditionally from `D`. -/
noncomputable def filling : Filling D.E D.shape where
  N := D.N
  levelPrime := D.levelPrime
  piN := D.piNIdele
  deltaE := D.deltaE
  b := D.b
  chosenPlaces i := {w | D.IsChosen w ∧ ↑(D.levelPrime i) ∈ w.asIdeal}
  fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
  sourceLevel := D.levelX 0
  classAut_eq_bot := D.classAut_levelX_zero_eq_bot
  besselSystem v := (D.exists_besselSystem v).choose
  piN_mul_star := mod_cast D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star.symm
  N_prime := D.N_prime
  N_split w := by
    by_cases hw : w ∈ D.piNPlaces
    · refine .inr ⟨D.isSplitLevel_piNPlaces.q_eq w hw, ?_⟩
      rw [D.isSplitSquarefree_piNIdele.v_apply,
        ite_eq_right (D.isSplitSquarefree_piNIdele.star_notMem w hw)]
    · exact .inl (by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right hw])
  piN_mem := coe_mem_Ô D.piN
  levelPrime_prime_and_ne i := ⟨D.levelPrime_prime i, D.nat_lt_of_hasLogBound.ne⟩
  le_levelPrime i := (D.levelPrime_mem i).1
  levelPrime_le i := (D.levelPrime_mem i).2
  chosenPlaces_q i w hw := D.q_eq_levelPrime hw.2
  chosenPlaces_injective := D.isConjApart_chosenPlace.injective
  star_notMem_chosenPlaces {i j w} hw hw' := (D.isChosen_star_iff hw.2).1 hw'.1 hw.1
  M_dvd_iff r := by
    have h_prod : ↑(D.levelPrime 0 * D.levelPrime 1) ∣ r ↔ ∀ i : Fin 2, ↑(D.levelPrime i) ∣ r := by
      have h_cop : (D.levelPrime 0).Coprime (D.levelPrime 1) := by
        exact (Nat.coprime_primes (D.levelPrime_prime 0) (D.levelPrime_prime 1)).2
          (D.levelPrime_injective.ne (by decide))
      simpa using ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨h₀, h₁⟩ ↦ h_cop.cast.mul_dvd h₀ h₁⟩
    rw [h_prod, Sigma.forall]
    exact forall_congr' fun i ↦ (D.natCast_levelPrime_dvd_iff i r).trans
      (forall_congr' fun w ↦ by simp)
  card_chosenPlaces := D.card_chosenPlace
  star_deltaE := D.star_deltaE
  deltaE_ne_zero' := D.deltaE_ne_zero
  deltaE_mem_different := D.deltaE_mem_different
  deltaFin := D.deltaFin
  star_deltaFin := D.star_deltaFin
  genIndex_deltaFin := D.genIndex_deltaFin
  selfDual_deltaFin := D.selfDual_deltaFin
  uFin := D.uFin
  uFin_mul_deltaFin := D.uFin_mul_deltaFin
  uFin_mem := D.uFin_mem
  cW := D.cW
  cW_pos := D.cW_pos
  uFin_dvd_cW := D.uFin_dvd_cW
  ten_pow_five_le_varrho := D.nat_le_of_hasLogBound
  half_pow_le_inv_pow_six := by
    have : D.HasLogLower ((2 : ℝ) ^ D.ϱ) (20 * D.logB) := D.hasLogLower_two_pow_half_m
    rify [inv_pow]
    exact inv_anti₀ (by positivity) (D.le_of_hasLogBound : D.b ^ 6 ≤ (2 : ℝ) ^ D.ϱ)
  mul_finrank_le_pow := by
    have : D.HasLogLower ((2 : ℝ) ^ D.ϱ) (20 * D.logB) := D.hasLogLower_two_pow_half_m
    have h1 : ((D.shape.ϱ + 1) * Module.finrank ℚ D.E : ℝ) ≤ D.m * (2 * D.f) := by
      rw [finrank_eq_two_mul_card_infinitePlace]
      have h_le : (D.shape.ϱ + 1 : ℝ) ≤ D.m := by
        have hm2 : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
        exact_mod_cast (show D.ϱ + 1 ≤ D.m by change D.m / 2 - 1 + 1 ≤ D.m; omega)
      have hf_eq : (numInfPlaces D.E : ℝ) = D.f := rfl
      push_cast
      rw [hf_eq]
      gcongr
    have h2 : (D.m : ℝ) * (2 * D.f) ≤ D.b ^ 10 := D.le_of_hasLogBound
    have h3 : D.b ^ 10 ≤ (2 : ℝ) ^ D.ϱ := D.le_of_hasLogBound
    have h4 : (2 : ℝ) ^ D.ϱ ≤ (2 : ℝ) ^ (2 * D.ϱ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast (h1.trans (h2.trans (h3.trans h4)))
  pow_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  k_le_f := D.card_X₀.trans_le D.nat_le_of_hasLogBound
  mul_rootDiscr_pow_le := by
    rify [Shape.k, card_X₀]
    exact D.le_of_hasLogBound
  numInfPlaces_le_div := D.le_of_hasLogBound
  k_le_b := (Nat.cast_le.2 D.card_X₀.le).trans D.le_of_hasLogBound
  rootDiscr_le_b := D.le_of_hasLogBound
  succ_le_b := by
    have hm2 : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
    have h_le : ((D.shape.ϱ + 1 : ℕ) : ℝ) ≤ D.m := by
      exact_mod_cast (show D.ϱ + 1 ≤ D.m by change D.m / 2 - 1 + 1 ≤ D.m; omega)
    exact h_le.trans (D.le_of_hasLogBound : (D.m : ℝ) ≤ D.b)
  thousand_le_b := D.le_of_hasLogBound
  one_le_b := show (1 : ℝ) ≤ D.b from D.le_of_hasLogBound
  M_le_b_pow := by
    have hb1 : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
    change ↑(D.levelPrime 0 * D.levelPrime 1) ≤ D.b ^ 23
    exact D.M_mem_Icc.2.trans (pow_le_pow_right₀ hb1 (by norm_num))
  le_M := by
    have hb1 : (1 : ℝ) ≤ D.b := D.le_of_hasLogBound
    change D.b ^ 19 ≤ ↑(D.levelPrime 0 * D.levelPrime 1)
    exact (pow_le_pow_right₀ hb1 (by norm_num)).trans D.M_mem_Icc.1
  five_le_N := show (5 : ℝ) ≤ D.N from D.le_of_hasLogBound

lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v) (D.columnCount v) :=
  (D.exists_besselSystem v).choose_spec

/-- The level `D.levelX 0` on `U(X₀)` is the preimage under `inclHFin` of `D.filling.principalLevel`. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  ext k
  simp [levelX, Filling.principalLevel, levelOf, Subgroup.mem_comap, funext_iff, Sigma.forall,
    D.filling.reduction_inclHFin_eq_one_iff, D.filling.inclHFin_mem_latticeStabilizer_iff,
    -Subtype.forall]
  exact ⟨fun ⟨⟨_, h_red⟩, h_cong⟩ ↦ ⟨h_cong, h_red⟩,
    fun ⟨h_cong, h_red⟩ ↦ ⟨⟨h_cong.1, h_red⟩, h_cong⟩⟩

end FillingConstruction

end New.Tower.Data
