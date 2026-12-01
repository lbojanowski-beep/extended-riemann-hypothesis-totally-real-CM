module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.NumberTheory.Padics.Complex.Basic
public import New.Reduction.AvgComparison
public import New.Reduction.IntegralTargetForms
public import New.Spanning.SecondMoment.SpanningTheorem
public import New.Reduction.PrimeSums
public import New.UpperBound.Divisibility.MarkedPrimes
public import New.UpperBound.Size.Estimates
import New.UpperBound.Divisibility.LocalDivisibility
import New.Spanning.SecondMoment.FewTranslates
public import New.UpperBound.Seesaw.SeesawIdentity -- shake: keep (needed public by an exposed definition)
import New.UpperBound.Size.ArchimedeanSize

/-!
# Theorem A (short forms) and Theorem B (enough forms)

The source is the space `ramifiedSourceForms` of ramified source forms. It lies in the space
`SourceForm` of all source forms, whose dimension is written `D_X`. The target is the space
`targetForms`, whose dimension `D.targetDim` is written `d_T`. We define the translates `s 𝔭` of the
map `𝔭` from the source to the target and prove Theorems A and B: the source is spanned by integral
forms `φ` whose images `s 𝔭 φ` have short lifts `Θ₁ s 𝔭 φ`, these images have small index, and the
images of few translates span almost all of the target.

For A, `New.UpperBound.Seesaw.SeesawIdentity` identifies the lift of a Poincaré image with the
composite lift on the source; `New.UpperBound.Divisibility.LocalDivisibility` and
`New.UpperBound.Size.ArchimedeanSize` supply its finite and infinite place bounds. The rational
factor `invGainFactor` trades divisibility for archimedean size. For B, the near-isometry and
second moment in `New.Spanning.SecondMoment.SpanningTheorem` give the translates; here we pass
from all source forms to ramified source forms.

Notions from other files:
* `D.poincare` is the Poincaré map `𝒫` from source forms to the forms on `Y₀`, without the factor
  `poincareScale`, which the number `c_ss` (`D.seesawConst`, entering as its inverse in
  `D.scaledInclusion`) absorbs. `D.chosenGL` is the finite group `Ḡ` acting on the forms on `Y₀`,
  with the central projection `e₀` to the good part.
* `D.Θ ϑ` is the chain of lifts `Θ_ϑ` of target forms for the twist `ϑ`.
* `D.targetLattice` records which target forms are integral at each `ι`, and its `IndexLe y δ` says
  that at every `ι ∣ l` the family `y` becomes integral with loss `δ_l`, where `∑ δ_l log l ≤ δ`.
* `D.gain l` is the divisibility asked of the chain at `l`; `D.errorUnit` is `f a log³ b`, with
  `D.logB` standing for `log b`.
-/

@[expose] public section

noncomputable section

namespace New.General.Data
open New

open Submodule Module Real Finset _root_.New.LevelPlaces.LevelForm _root_.New.Parameters _root_.New.General.Parameters

variable {P : Parameters} (D : Data P)

/-! ### The map from source forms to target forms -/

/-- A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with
the linear form `D.besselForm` and the archimedean point `D.besselPoint`. -/
def seesawConst : ℂˣ := (D.seesaw_identity D.besselForm D.besselPoint).choose

/-- The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw
identity. -/
def scaledInclusion : D.ramifiedSourceForms →ₗ[ℂ] D.SourceForm :=
  (D.seesawConst⁻¹ : ℂˣ).val • D.ramifiedSourceForms.subtype

/-- The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. Here
`𝒫` is the Poincaré map, `Ḡ` the finite group `D.chosenGL` and `e₀` the projection to the good
part. -/
abbrev projectedPoincare (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.goodPoincare s ∘ₗ D.scaledInclusion

/-- The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a
prime `l` and an `l`-adic place of `ℂ` (`PrimePadicIso`). -/
def integralRamified : Set D.ramifiedSourceForms :=
  {φ : D.ramifiedSourceForms |
    ∀ ι : PrimePadicIso, let _ : PadicPlace ι.prime := ι.place;
      (φ : D.SourceForm) ∈ D.integralSourceForms}

/-- The seesaw identity for `z = c_ss⁻¹ 𝒫 φ = D.poincare (D.scaledInclusion φ)`. Each twist `ϑ` has
a chain datum `Ψ` (the data of the upper chain of lifts `B_ϑ = compositeLift ϑ Ψ`) with
`ι_ϑ z = B_ϑ φ` for all ramified `φ`. -/
lemma exists_lowerChain_poincare_eq (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ := by
  obtain ⟨Ψ, hΨ, h_eq⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare φ) =
        (D.seesawConst : ℂ) • compositeLift ϑ.toTameChar Ψ φ :=
    (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  exact ⟨Ψ, hΨ, fun φ ↦ by simp [scaledInclusion, h_eq]⟩

/-! ### Theorem A (averaged, gain-divisor route) -/

/-- The uniform archimedean log squared-norm bound on `Θ₁ (projectedPoincare s φ)` before
subtracting `2 * D.gainDivisor.degree`. -/
def shortLogBound : ℝ :=
  D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ p ∈ D.smallNonsplitPrimes',
      New.avgOver (P.N_gal D.towerExp) (D.gainOfEmb p) * log (p : ℕ) +
    D.x ^ 99 + 2 * D.errorUnit

/-- `(★U)`: subtracting `2 * D.gainDivisor.degree` from `D.shortLogBound` cancels the finite-place
averaged gains up to the error budget `f a log⁴ b`. -/
lemma shortLogBound_sub_two_mul_gainDivisor_degree_le :
    D.shortLogBound - 2 * D.gainDivisor.degree ≤
      D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 := by
  have h_error_budget : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 :=
    D.le_of_hasLogBound
  have h_deg := D.sum_avgOver_gainOfEmb_mul_log_sub_le_gainDivisor_degree
  unfold shortLogBound
  linarith

/-- **Theorem A (a) (averaged).** The source is spanned by integral forms `φ` whose images
`projectedPoincare s φ` satisfy `‖Θ₁ (projectedPoincare s φ)‖_σ² ≤ exp D.shortLogBound` for all
`s ∈ D.chosenGL` and `σ ∈ Aut ℂ`. -/
theorem span_short_integralRamified_projectedPoincare_eq_top :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤ exp D.shortLogBound} = ⊤ := by
  refine eq_top_mono (span_mono ?_) D.span_isShort_ramifiedSourceForms_eq_top
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · let : PadicPlace ι.prime := ι.place
    exact ⟨φ.val.prop, h_integral ι.prime⟩
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum (1 : D.MFoldTwist).toTwist Ψ ∧ ∀ φ : D.ramifiedSourceForms,
        D.lowerChain .one (D.poincare (D.scaledInclusion φ)) = compositeLift .one Ψ φ :=
    D.exists_lowerChain_poincare_eq 1
  set chainLogBound : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ p ∈ D.smallNonsplitPrimes',
      New.avgOver (P.N_gal D.towerExp) (D.gainOfEmb p) * log (p : ℕ) + D.errorUnit
  have h_composite_size (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (D.scaledInclusion φ))).val g) ≤
        exp (D.errorUnit + chainLogBound) := by
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_le hΨ (h_size σ) g
  have h_projected_size :
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
        exp (D.x ^ 99 + (D.errorUnit + chainLogBound)) :=
    normSqAt_goodProjTranslate_le h_composite_size
  exact h_projected_size.trans (exp_le_exp.2 (le_of_eq (by unfold shortLogBound; ring)))

/-- The ramified source forms `D.ramifiedSourceForms` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
    grw [← h_small, D.le_finrank_ramifiedSourceForms]
  rify
  linarith

/-- If `(D.gainDivisor.scale ι)⁻¹ • compositeLift ϑ Ψ φ` has gauge at most `1` at `ι` for every
twist `ϑ` prime to `ι.prime` and every chain datum `Ψ`, then
`(D.gainDivisor.scale ι)⁻¹ • D.projectedPoincare s φ` is integral in `D.targetLattice` at `ι`. -/
lemma projectedPoincare_smul_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.ramifiedSourceForms}
    (hφ : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.prime ϑ.normQ →
      let _ : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩
      GaugeLe 1 1 ((D.gainDivisor.scale ι)⁻¹ • compositeLift ϑ Ψ φ)) :
    (D.gainDivisor.scale ι)⁻¹ • D.projectedPoincare s φ ∈ D.targetLattice.integralVectors ι := by
  let _ : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTwist Ψ ∧
      ∀ φ : D.ramifiedSourceForms, D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ
  have h_gauge := hφ ϑ Ψ hΨ hϑ
  have h_lift_mem :
      (D.gainDivisor.scale ι)⁻¹ •
        D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈
          integralForms ι.place := fun g ↦ by
    change weylGauge D.columnsY (D.lastEntry D.m) g ((D.gainDivisor.scale ι)⁻¹ •
      (D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ))).val g) ≤ 1
    rw [h_seesaw φ]
    simpa using h_gauge g
  rw [(D.Θ ϑ).map_smul]
  exact goodProjTranslate_mem_integralForms ι.place h_lift_mem s

/-- **Theorem A (b) (averaged, gain-divisor route).** For a fixed translate `s ∈ D.chosenGL`, any
`n`-element family in `D.projectedPoincare s '' D.integralRamified` has averaged index at most
`dim src · (2 · D.errorUnit) - n · D.gainDivisor.degree` in `D.targetLattice`. -/
lemma avgIndexLe_of_mem_image_projectedPoincare (s : D.chosenGL) {n : ℕ}
    {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.projectedPoincare s '' D.integralRamified) :
    D.targetLattice.AvgIndexLe y
      (finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit) - n * D.gainDivisor.degree) := by
  refine avgIndexLe_of_colengthDvd_gainDivisor (L := D.targetLattice) (k := ⊥)
    (e := fun l _ ↦ finrank ℂ D.SourceForm * D.allowedLoss l) (T₀ := ∅)
    D.gainDivisor (fun T _ ↦ ?_) fun ι ↦ ?_
  · have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    simp only [avgOver_const, mul_assoc _ (D.allowedLoss _), ← mul_sum]
    have h_sum_le : ∑ l ∈ T, D.allowedLoss l * log (l : ℕ) ≤ D.errorUnit := by
      rw [← Finset.sum_image (f := fun p : ℕ ↦ D.allowedLoss p * log (p : ℝ))
        (g := fun l : Nat.Primes ↦ (l : ℕ)) (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact D.sum_allowedLoss_mul_log_le _
    grw [h_sum_le, finrank_sourceForm_le_two_mul]
    push_cast
    exact le_of_eq (by ring)
  · let _ : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩
    obtain ⟨j, S, hj, h_index, h_gauge⟩ :=
      exists_colengthDvd_gaugeLe_compositeLift_gainDivisor (D := D) ι
    let e : embValRing ≃+* ι.integers :=
      { toFun x := ⟨x.1, TauCeti.PrimePadicIso.mem_integers.2 (by rw [← ι.norm_place]; exact x.2)⟩
        invFun x := ⟨x.1, by
          change ‖ι.place.ιₚ (x : ℂ)‖ ≤ 1
          rw [ι.norm_place]
          exact TauCeti.PrimePadicIso.mem_integers.1 x.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        map_mul' _ _ := rfl
        map_add' _ _ := rfl }
    let A : D.ramifiedSourceForms →ₗ[ι.integers] D.targetForms :=
      ((D.gainDivisor.scale ι)⁻¹ • D.projectedPoincare s).restrictScalars _
    let M : Submodule ι.integers D.ramifiedSourceForms :=
      { carrier := {φ | (φ : D.SourceForm) ∈ D.integralSourceForms}
        add_mem' h₁ h₂ := D.integralSourceForms.add_mem h₁ h₂
        zero_mem' := D.integralSourceForms.zero_mem
        smul_mem' c φ hφ := D.integralSourceForms.smul_mem (e.symm c) hφ }
    have h_source : Submodule.ColengthDvd M ((D.targetLattice.integralVectors ι).comap A)
        (ι.prime ^ j) := by
      refine Submodule.colengthDvd_iff.2 fun k Φ hΦ ↦ ?_
      obtain ⟨m, hm_det, hm_mem⟩ :=
        Submodule.colengthDvd_iff.1 h_index k (fun i ↦ (Φ i : D.SourceForm)) hΦ
      refine ⟨m.map e.toRingHom, ?_, fun i ↦ ?_⟩
      · have hdet : (m.map e.toRingHom).det = e m.det := (e.toRingHom.map_det m).symm
        rw [hdet]
        simpa using map_dvd e.toRingHom hm_det
      · have h_mem :
            ((∑ l, m.map e.toRingHom i l • Φ l : D.ramifiedSourceForms) : D.SourceForm) ∈ S := by
          convert hm_mem i using 1
          rw [Submodule.coe_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ rfl
        exact D.projectedPoincare_smul_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦
          h_gauge ϑ Ψ hΨ hϑ _ h_mem (∑ l, m.map e.toRingHom i l • Φ l).prop
    have h_subset : D.integralRamified ⊆ M := fun φ hφ ↦ hφ ι
    refine ⟨j, M.map A, hj.trans_eq (mul_comm _ _), fun i ↦ ?_,
      h_source.map A le_sup_left (map_comap_le A _)⟩
    obtain ⟨φ, hφ_int, hφ_eq⟩ := hy i
    refine ⟨φ, h_subset hφ_int, ?_⟩
    change (D.gainDivisor.scale ι)⁻¹ • D.projectedPoincare s φ = (D.gainDivisor.scale ι)⁻¹ • y i
    rw [hφ_eq]

/-! ### Theorem B -/

/-- The range of `D.projectedPoincare s` is the image of `D.ramifiedSourceForms` under
`D.goodPoincare s`. -/
lemma range_projectedPoincare (s : D.chosenGL) :
    (D.projectedPoincare s).range = D.ramifiedSourceForms.map (D.goodPoincare s) := by
  simp [projectedPoincare, scaledInclusion, LinearMap.range_smul, LinearMap.range_comp]

/-- The factor `(5/2) (1 + log (1 / (16 ε)))` in the number of translates is at most
`5 log (1 + 2 b²)` for `ε = b⁻² / 8`. -/
lemma five_halves_mul_one_add_log_le :
    5 / 2 * (1 + log (16 * (8 * D.b ^ 2)⁻¹)⁻¹) ≤ 5 * log (1 + 2 * D.b ^ 2) := by
  have hb : 2 ≤ D.b ^ 2 := D.le_of_hasLogBound
  have h_one : 1 ≤ log (1 + 2 * D.b ^ 2) :=
    (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_three])
  have h_le : (16 * (8 * D.b ^ 2)⁻¹)⁻¹ ≤ 1 + 2 * D.b ^ 2 := by
    rw [mul_inv, inv_inv]
    linarith
  linarith [log_le_log (by positivity) h_le]

lemma targetDim_pos : 0 < D.targetDim := D.finrank_targetForms_ne_zero.pos

/-- Few translates of `D.projectedPoincare` span at least `(1 - 4 / b²) d_T` dimensions. -/
theorem exists_le_finrank_iSup_range_projectedPoincare :
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  obtain ⟨t, h_count, h_span⟩ : ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.SourceForm ≤ 5 / 2 * (1 + log (16 * (8 * D.b ^ 2)⁻¹)⁻¹) * D.targetDim ∧
      (1 - 16 * (8 * D.b ^ 2)⁻¹ : ℝ) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) :=
    D.isSpread_goodPoincare.exists_few_le_finrank_iSup_range D.targetDim_pos (HasLogBound.pos D)
      D.lt_of_hasLogBound
  have h_few : #t * finrank ℂ D.SourceForm ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) := by
    grw [h_count, D.five_halves_mul_one_add_log_le, mul_right_comm]
  refine ⟨t, by grw [D.ramifiedSourceForms.finrank_le, h_few], ?_⟩
  have h_codim : (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      D.f / (D.N - 1) * finrank ℂ D.SourceForm := by linarith [D.le_finrank_ramifiedSourceForms]
  have h_small : (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) ≤ 2 / D.b ^ 2 := D.le_of_hasLogBound
  have h_loss : #t * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      2 / D.b ^ 2 * D.targetDim :=
    calc #t * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ)
        ≤ #t * ((D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm) := by grw [h_codim, D.f_div_N_sub_one_le]
      _ ≤ (D.b ^ 8)⁻¹ * (5 * D.targetDim * log (1 + 2 * D.b ^ 2)) := by grw [mul_left_comm, h_few]
      _ = (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) * D.targetDim := by ring
      _ ≤ 2 / D.b ^ 2 * D.targetDim := by grw [h_small]
  rw [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_projectedPoincare s]
  calc (1 - 4 / D.b ^ 2) * D.targetDim
      = (1 - 16 * (8 * D.b ^ 2)⁻¹) * D.targetDim - 2 / D.b ^ 2 * D.targetDim := by ring
    _ ≤ (finrank ℂ ↥(⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodPoincare s)) : ℝ) := by
        linarith [_root_.New.Tower.finrank_biSup_range_le D.goodPoincare t D.ramifiedSourceForms,
          h_span, h_loss]

/-- **Theorem B**, the bound on the dimension spanned by few translates of `D.projectedPoincare`. -/
theorem enough_forms :
    0 < D.targetDim ∧
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) :=
  ⟨D.targetDim_pos, D.exists_le_finrank_iSup_range_projectedPoincare⟩

end New.General.Data

end
