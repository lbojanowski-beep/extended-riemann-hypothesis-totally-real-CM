module

public import Lib.CM.TightFrames
public import New.Derivatives.Field.TowerWeilData
public import New.Derivatives.Vacuum.TowerScale
public import New.Derivatives.Vacuum.TightFrames
public import Lib.Weil.Construction.ThetaDictionary
public import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.Weil.Construction.FourierInversion

/-!
# `𝓞 L`-tight-frame resolution products, diagonal shift map, and per-place Taylor products

This module extends `New.Derivatives.Vacuum.TightFrames` to CM towers
`E / L` (`[L : ℚ] = 2g`) with:
1. `CommGroup`-free fiberwise trace (`coe_trace_eq_sum_fiber`, wrapping `Lib.CM.TightFrames`).
2. Per-place `jetScaleVec` and exact period cancellation (`resolution_mul_jetScaleVec_eq`).
3. Per-place line-Taylor and multivariate product theorems (`taylor_line_eq_subst_jetSeriesVec`,
   `eq_zero_of_jetSeriesVec_eq_zero`, `jetSeriesVec_eq_prod_of_entireTheta_smul`).
4. **Diagonal shift map:** `traceOneDiagMap` (`u (τ, k) ↦ conj (Φ τ traceOne) * u (τ, k)`) matching
   `Lib.Weil.Construction.ThetaDictionary.normalizedShift_realImage` directly (zero `Lib/` edits)
   and intertwining `resolutionLinearFormOL` with `cmAction T_L (star c₀)`.
5. **Tower resolution products (`IsResolutionProductOL`):**
   products over `I × n` of `g`-variable entire theta sections `f i : (InfinitePlace L → ℂ) → ℂ`
   on `CMTorus T_L 𝔟` with `δ : 𝓞 L`, `δ * star δ = N`, and `exists_isResolutionProductOL_of_isOLTightFrame`
   (zero `Φ 1` references!).

## Relation to the literature

Extends `New.Derivatives.Vacuum.TightFrames` to arbitrary-degree CM base fields `L`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open NumberField Complex Finset Matrix Submodule MvPowerSeries Fintype ThetaTori
open scoped ComplexConjugate nonZeroDivisors Pointwise

/-! ## Section 1: Fiberwise trace and per-place `jetScaleVec` cancellation -/

section FiberTraceAndScale

variable {L E : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E] [Algebra L E]

/-- `CommGroup`-free fiberwise trace formula: at each infinite place `φ` of `L`,
`T_L.Φ φ (Tr_{E/L}(x)) = ∑_{τ ∣ φ} T_E.Φ τ x`. -/
lemma coe_trace_eq_sum_fiber {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) (φ : InfinitePlace L) (x : E) :
    T_L.Φ φ (Algebra.trace L E x) =
      ∑ τ ∈ IsInducedCMType.fiber L E φ, T_E.Φ τ x :=
  hind.phi_trace_eq_sum_fiber φ x

/-- Fiberwise Hermitian inner product equals `T_L.Φ φ (traceHerm L E y w)`. -/
lemma sum_fiber_mul_conj_eq_traceHerm {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) (φ : InfinitePlace L) (y w : E) :
    ∑ τ ∈ IsInducedCMType.fiber L E φ, T_E.Φ τ y * conj (T_E.Φ τ w) =
      T_L.Φ φ (traceHerm L E y w) := by
  rw [traceHerm, hind.phi_trace_eq_sum_fiber φ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul, map_star_complex, Complex.star_def]

/-- Per-place jet scale `a_{Φ, τ} = ρ_τ · √(2π Im φ(j_L)) / Ω^{proj}_φ`. -/
def jetScaleVec (T_L : CMTypeDatum L) (T_E : CMTypeDatum E) (j_L : L)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (Ω_proj : InfinitePlace L → ℂ)
    (τ : InfinitePlace E) : ℂ :=
  let φ := τ.comap (algebraMap L E)
  perPlaceScale T_E Λ τ * (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ) / Ω_proj φ

omit [NumberField L] [IsCMField L] [IsCMField E] in
/-- **Exact period & `barπ_M` cancellation:**
multiplying the resolution factor `Ω^{proj}_φ / (conj (φ(barπ_M)) · √(2π Im φ(j_L)))` by the
Taylor scale `conj (Φ_τ(barπ_M)) · jetScaleVec ... τ` cancels `conj (φ(barπ_M))`,
`√(2π Im φ(j_L))`, and `Ω^{proj}_φ` identically, yielding `perPlaceScale T_E Λ τ`. -/
lemma resolution_mul_jetScaleVec_eq {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) {j_L : L}
    (hj_pos : ∀ φ : InfinitePlace L, 0 < (T_L.Φ φ j_L).im)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {Ω_proj : InfinitePlace L → ℂ}
    (hΩ : ∀ φ : InfinitePlace L, Ω_proj φ ≠ 0)
    {piMBar : L} (hpi : piMBar ≠ 0) (τ : InfinitePlace E) :
    let φ := τ.comap (algebraMap L E)
    (Ω_proj φ / (conj (T_L.Φ φ piMBar) * (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ))) *
      (conj (T_E.Φ τ (algebraMap L E piMBar)) * jetScaleVec T_L T_E j_L Λ Ω_proj τ) =
      perPlaceScale T_E Λ τ := by
  dsimp only [jetScaleVec]
  set φ : InfinitePlace L := τ.comap (algebraMap L E)
  have hpi_ne : conj (T_L.Φ φ piMBar) ≠ 0 := by
    rw [map_ne_zero]
    exact (map_ne_zero (T_L.Φ φ)).2 hpi
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) :=
    Real.sqrt_pos.2 (by positivity [hj_pos φ])
  have hsq_ne : (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hsq_pos.ne'
  have hΩ_ne : Ω_proj φ ≠ 0 := hΩ φ
  rw [hind.apply τ piMBar]
  field_simp [hpi_ne, hsq_ne, hΩ_ne]
  rfl

end FiberTraceAndScale

/-! ## Section 2: Per-place `jetSeriesVec` line-Taylor and multivariate product theorems -/

section JetSeriesVecTaylor

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {ε : n → ℤˣ} {V : Space E n ε}

/-- Substitution of `p ↦ z p • PowerSeries.X` into a rescaled `MvPowerSeries` equals substituting
`p ↦ (a p * z p) • PowerSeries.X` into the unrescaled series. -/
lemma subst_rescale_smul_X {σ : Type*} [Fintype σ]
    (a z : σ → ℂ) (F : MvPowerSeries σ ℂ) :
    (MvPowerSeries.rescale a F).subst (fun p ↦ z p • (PowerSeries.X : PowerSeries ℂ)) =
      F.subst (fun p ↦ (a p * z p) • (PowerSeries.X : PowerSeries ℂ)) := by
  have ha : MvPowerSeries.HasSubst (a • (MvPowerSeries.X : σ → MvPowerSeries σ ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p ↦ by
      rw [Pi.smul_apply', MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]
  have hz : MvPowerSeries.HasSubst (fun p : σ ↦ z p • (PowerSeries.X : PowerSeries ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p ↦ by
      rw [MvPowerSeries.constantCoeff_smul, PowerSeries.X, MvPowerSeries.constantCoeff_X, smul_zero]
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_comp_subst_apply ha hz]
  congr 1
  ext p
  rw [Pi.smul_apply', MvPowerSeries.subst_smul hz, MvPowerSeries.subst_X hz, smul_smul]

/-- **Per-place line-Taylor theorem:**
For a standard space `V` and `f ∈ V.finitePart`, restricting `V.entireTheta f` to the rescaled line
`t ↦ (fun p ↦ t * (a p.1 * z p))` yields the line substitution of `jetSeriesVec V a f`. -/
lemma taylor_line_eq_subst_jetSeriesVec [hV : V.IsStd] {f : 𝒮 V} (hf : f ∈ V.finitePart)
    (a : InfinitePlace E → ℂ) (z : InfinitePlace E × n → ℂ) :
    taylorAtZero (fun t : ℂ ↦ Space.entireTheta f (fun p ↦ t * (a p.1 * z p))) =
      (jetSeriesVec V a f).subst (fun p ↦ z p • (PowerSeries.X : PowerSeries ℂ)) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h1 := Space.taylor_line_eq_subst_jetSeries (V := V) hf 1 (fun p ↦ a p.1 * z p)
  have hfun : (fun t : ℂ ↦ Space.entireTheta f ((1 : ℂ) • t • (fun p ↦ a p.1 * z p))) =
      (fun t : ℂ ↦ Space.entireTheta f (fun p ↦ t * (a p.1 * z p))) := by
    ext t
    congr 1
    ext p
    simp [Pi.smul_apply, smul_eq_mul]
  have hlin (c : ℂ) : (linearSeries fun _ : Unit ↦ c) = c • (PowerSeries.X : PowerSeries ℂ) := by
    simp [linearSeries, PowerSeries.X, MvPowerSeries.smul_eq_C_mul]
  rw [hfun] at h1
  simp_rw [hlin] at h1
  rw [h1, jetSeriesVec_apply, subst_rescale_smul_X]

/-- If `∀ τ, a τ ≠ 0`, `f ∈ V.finitePart`, and `jetSeriesVec V a f = 0`, then `f = 0`. -/
lemma eq_zero_of_jetSeriesVec_eq_zero [hV : V.IsStd] {f : 𝒮 V} (hf : f ∈ V.finitePart)
    {a : InfinitePlace E → ℂ} (ha : ∀ τ, a τ ≠ 0) (h0 : jetSeriesVec V a f = 0) :
    f = 0 := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  refine Space.eq_zero_of_jetSeries_eq_zero hf one_ne_zero ?_
  ext α
  have hcoeff : MvPowerSeries.coeff α (jetSeriesVec V a f) = 0 := by rw [h0]; simp
  rw [jetSeriesVec_apply, MvPowerSeries.coeff_rescale] at hcoeff
  have hprod_ne : α.prod (fun (p : InfinitePlace E × n) k ↦ a p.1 ^ k) ≠ 0 := by
    rw [Finsupp.prod]
    exact Finset.prod_ne_zero_iff.2 fun p _ ↦ pow_ne_zero _ (ha p.1)
  exact (mul_eq_zero.1 hcoeff).resolve_left hprod_ne

/-- **Multivariate per-place product theorem:**
If `V.entireTheta f (fun p ↦ a p.1 * z p) = ∏ i : I, g i (fun φ ↦ ∑ p, c i φ p * z p)` where each
`g i : (Φ_L → ℂ) → ℂ` has multivariate Taylor series `T i : MvPowerSeries Φ_L ℂ` along every line
through `0`, then `jetSeriesVec V a f = ∏ i : I, (T i).subst (fun φ ↦ linearSeries (c i φ))`. -/
lemma jetSeriesVec_eq_prod_of_entireTheta_smul [hV : V.IsStd] {f : 𝒮 V} (hf : f ∈ V.finitePart)
    {I Φ_L : Type} [Fintype I] [Fintype Φ_L]
    {a : InfinitePlace E → ℂ} {g : I → (Φ_L → ℂ) → ℂ}
    {T : I → MvPowerSeries Φ_L ℂ} {c : I → Φ_L → InfinitePlace E × n → ℂ}
    (hg_diff : ∀ (i : I) (w : Φ_L → ℂ), Differentiable ℂ (fun t : ℂ ↦ g i (t • w)))
    (hT_line : ∀ (i : I) (w : Φ_L → ℂ),
      taylorAtZero (fun t : ℂ ↦ g i (t • w)) =
        (T i).subst (fun φ ↦ w φ • (PowerSeries.X : PowerSeries ℂ)))
    (h_prod : ∀ z : InfinitePlace E × n → ℂ,
      Space.entireTheta f (fun p ↦ a p.1 * z p) =
        ∏ i : I, g i (fun φ ↦ ∑ p, c i φ p * z p)) :
    jetSeriesVec V a f =
      ∏ i : I, (T i).subst (fun φ ↦ linearSeries (c i φ)) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  refine mvPowerSeries_eq_of_forall_line fun z ↦ ?_
  have hz : MvPowerSeries.HasSubst (z • (MvPowerSeries.X : InfinitePlace E × n → MvPowerSeries _ ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p ↦ by
      rw [Pi.smul_apply', MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]
  have hX : MvPowerSeries.HasSubst
      ((MvPowerSeries.X : Unit → PowerSeries ℂ) ∘ fun _ : InfinitePlace E × n ↦ ()) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X _
  have hs_z : MvPowerSeries.HasSubst
      (fun p : InfinitePlace E × n ↦ z p • (PowerSeries.X : PowerSeries ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p ↦ by
      rw [MvPowerSeries.constantCoeff_smul, PowerSeries.X, MvPowerSeries.constantCoeff_X, smul_zero]
  have hs_lin (i : I) : MvPowerSeries.HasSubst (fun φ : Φ_L ↦ linearSeries (c i φ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _
  have h_line (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      MvPowerSeries.rename (fun _ : InfinitePlace E × n ↦ ()) (MvPowerSeries.rescale z U) =
        U.subst (fun p ↦ z p • (PowerSeries.X : PowerSeries ℂ)) := by
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rescale_eq_subst,
      MvPowerSeries.subst_comp_subst_apply hz hX]
    congr 1; ext p
    rw [Pi.smul_apply', MvPowerSeries.subst_smul hX, MvPowerSeries.subst_X hX]
    rfl
  rw [h_line, h_line]
  have hline_prod :
      (fun t : ℂ ↦ Space.entireTheta f (fun p ↦ t * (a p.1 * z p))) =
        fun t : ℂ ↦ ∏ i : I, g i (t • (fun φ ↦ ∑ p, c i φ p * z p)) := by
    ext t
    have h1 : (fun p : InfinitePlace E × n ↦ t * (a p.1 * z p)) =
        (fun p ↦ a p.1 * (t * z p)) := by ext p; ring
    rw [h1, h_prod]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg (g i) (funext fun φ ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [← taylor_line_eq_subst_jetSeriesVec hf a z, hline_prod]
  have htaylor_prod :
      taylorAtZero (fun t : ℂ ↦ ∏ i : I, g i (t • (fun φ ↦ ∑ p, c i φ p * z p))) =
        ∏ i : I, taylorAtZero (fun t : ℂ ↦ g i (t • (fun φ ↦ ∑ p, c i φ p * z p))) := by
    have h_p := taylorAtZero_prod_comp_mul
      (G := fun i t ↦ g i (t • (fun φ ↦ ∑ p, c i φ p * z p)))
      (c := fun _ ↦ 1) (fun i ↦ hg_diff i _) Finset.univ
    simpa only [one_mul, ← PowerSeries.rescale_eq_subst, PowerSeries.rescale_one,
      RingHom.id_apply] using h_p
  rw [htaylor_prod]
  have hrhs_prod :
      (∏ i : I, (T i).subst (fun φ ↦ linearSeries (c i φ))).subst
          (fun p ↦ z p • (PowerSeries.X : PowerSeries ℂ)) =
        ∏ i : I, ((T i).subst (fun φ ↦ linearSeries (c i φ))).subst
          (fun p ↦ z p • (PowerSeries.X : PowerSeries ℂ)) := by
    simp_rw [← MvPowerSeries.coe_substAlgHom hs_z]
    exact map_prod (MvPowerSeries.substAlgHom hs_z) _ _
  rw [hrhs_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hT_line i _, MvPowerSeries.subst_comp_subst_apply (hs_lin i) hs_z]
  congr 1
  funext φ
  have hlin : (linearSeries (c i φ)).subst (fun p ↦ z p • (PowerSeries.X : PowerSeries ℂ)) =
      (∑ p, c i φ p * z p) • (PowerSeries.X : PowerSeries ℂ) := by
    rw [← MvPowerSeries.coe_substAlgHom hs_z, linearSeries, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X hs_z, smul_smul]
  exact hlin.symm

end JetSeriesVecTaylor

/-! ## Section 3: Diagonal `traceOneDiagMap` and `IsResolutionProductOL` -/

section ResolutionLinearForms

variable {L E : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E] [Algebra L E]
  {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]

/-- The resolution linear form `A_{j, k} : ℂ^(Φ_E × n) → ℂ^(Φ_L)` scaled by `b : Φ_L → ℂ`:
`(A_{j, k} z)_φ = b φ * (√(2π Im φ(j_L)))⁻¹ * ∑_{τ ∣ φ} conj (Φ_τ(w_j)) * z_{τ, k}`. -/
def resolutionLinearFormOL (T_L : CMTypeDatum L) (T_E : CMTypeDatum E) (j_L : L)
    (b : InfinitePlace L → ℂ) (w : I → E) (i : I × n) :
    (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace L → ℂ) :=
  ContinuousLinearMap.pi fun φ ↦
    (b φ / (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ)) •
      ∑ τ ∈ IsInducedCMType.fiber L E φ,
        (conj (T_E.Φ τ (w i.1))) • ContinuousLinearMap.proj (τ, i.2)

omit [NumberField L] [IsCMField L] [IsCMField E] [Fintype I] [Fintype n] [DecidableEq n] in
@[simp]
lemma resolutionLinearFormOL_apply (T_L : CMTypeDatum L) (T_E : CMTypeDatum E) (j_L : L)
    (b : InfinitePlace L → ℂ) (w : I → E) (i : I × n)
    (z : InfinitePlace E × n → ℂ) (φ : InfinitePlace L) :
    resolutionLinearFormOL T_L T_E j_L b w i z φ =
      b φ / (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ) *
        ∑ τ ∈ IsInducedCMType.fiber L E φ, conj (T_E.Φ τ (w i.1)) * z (τ, i.2) := by
  simp [resolutionLinearFormOL, smul_eq_mul]

/-- The resolution shift `t_{j, k}(γ) ∈ ℂ^{Φ_L}`:
`t_{j, k}(γ)_φ = -b φ * ∑_{τ ∣ φ} Φ_τ(γ_k) * conj (Φ_τ(w_j))`. -/
def resolutionShiftOL (T_E : CMTypeDatum E) (b : InfinitePlace L → ℂ) (w : I → E)
    (γ : n → E) (i : I × n) (φ : InfinitePlace L) : ℂ :=
  -b φ * ∑ τ ∈ IsInducedCMType.fiber L E φ, T_E.Φ τ (γ i.2) * conj (T_E.Φ τ (w i.1))

omit [IsCMField L] [IsCMField E] [DecidableEq n] in
/-- Pullback of `m i.1 • cmHermitianForm T_L j_L` along `resolutionLinearFormOL` with
`b φ * conj (b φ) = M⁻¹` reproduces `fockForm (InfinitePlace E × n)`. -/
lemma sum_pullForm_resolutionLinearFormOL_apply {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    {Λ : Submodule (𝓞 L) E} {j_L : L} (hj_pos : ∀ φ : InfinitePlace L, 0 < (T_L.Φ φ j_L).im)
    {w : I → E} {m : I → ℕ} {M : ℕ} (hM : 0 < M) (hw : IsOLTightFrame T_E Λ w m M)
    {b : InfinitePlace L → ℂ} (hb : ∀ φ : InfinitePlace L, b φ * conj (b φ) = (M : ℂ)⁻¹)
    (u v : InfinitePlace E × n → ℂ) :
    (∑ i : I × n,
        pullForm (resolutionLinearFormOL T_L T_E j_L b w i)
          (m i.1 • cmHermitianForm T_L j_L)) u v =
      fockForm (InfinitePlace E × n) u v := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hterm (i : I) (k : n) :
      pullForm (resolutionLinearFormOL T_L T_E j_L b w (i, k))
          (m i • cmHermitianForm T_L j_L) u v =
        (m i : ℂ) * cmHermitianForm T_L j_L (framePullback T_L T_E j_L w M (i, k) u)
          (framePullback T_L T_E j_L w M (i, k) v) := by
    simp only [pullForm_apply_apply, _root_.smul_apply, nsmul_eq_mul, cmHermitianForm_apply,
      resolutionLinearFormOL_apply, framePullback_apply]
    congr 1
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hb_norm : conj (b φ) * b φ = (M : ℂ)⁻¹ := by rw [mul_comm]; exact hb φ
    have hinv_M : ((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹ = (M : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← sq, Real.sq_sqrt hM_pos.le,
        Complex.ofReal_inv, Complex.ofReal_natCast]
    have hb_eq : conj (b φ) * b φ = ((Real.sqrt M : ℝ) : ℂ)⁻¹ * ((Real.sqrt M : ℝ) : ℂ)⁻¹ :=
      hb_norm.trans hinv_M.symm
    simp only [Complex.star_def, map_mul, map_inv₀, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_inv, Complex.conj_ofReal, div_eq_mul_inv]
    linear_combination
      (((2 : ℂ) * (Real.pi : ℂ) * ((T_L.Φ φ j_L).im : ℂ)) *
        ((Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ)⁻¹ *
          (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ)⁻¹) *
        conj (∑ τ ∈ IsInducedCMType.fiber L E φ, conj (T_E.Φ τ (w i)) * u (τ, k)) *
        (∑ τ ∈ IsInducedCMType.fiber L E φ, conj (T_E.Φ τ (w i)) * v (τ, k))) * hb_eq
  calc (∑ i : I × n,
        pullForm (resolutionLinearFormOL T_L T_E j_L b w i)
          (m i.1 • cmHermitianForm T_L j_L)) u v
      = ∑ i : I, ∑ k : n,
          pullForm (resolutionLinearFormOL T_L T_E j_L b w (i, k))
            (m i • cmHermitianForm T_L j_L) u v := by
        simp only [_root_.sum_apply, Fintype.sum_prod_type]
    _ = ∑ i : I, ∑ k : n, (m i : ℂ) *
          cmHermitianForm T_L j_L (framePullback T_L T_E j_L w M (i, k) u)
            (framePullback T_L T_E j_L w M (i, k) v) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm i k
    _ = fockForm (InfinitePlace E × n) u v :=
        sum_pullForm_cmHermitianForm_eq_fockForm hj_pos hM hw u v

omit [IsCMField E] [Algebra L E] [DecidableEq n] in
/-- Normalized translation along `u` fixes a product `∏ i, f i ∘ A i` when each `f i` transforms
under `Λ_L` by the canonical multiplier `canonicalMultiplier (cmHermitianForm T_L j_L) (cmAction T_L (star c₀)) ^ m i.1`
and `A i` intertwines `b_map` with `cmAction T_L (star c₀)`. -/
lemma normalizedShift_prod_comp_of_mem_cmLattice
    {T_L : CMTypeDatum L} {j_L : L} {c₀ : 𝓞 L}
    {m : I → ℕ} {f : I × n → (InfinitePlace L → ℂ) → ℂ}
    {Λ_L : Submodule ℤ (InfinitePlace L → ℂ)}
    (hf : ∀ (i : I × n), ∀ l ∈ Λ_L,
      (m i.1 • cmHermitianForm T_L j_L).thetaShift l (f i) =
        (ThetaTori.canonicalMultiplier (cmHermitianForm T_L j_L)
          (cmAction T_L (star c₀)) l ^ m i.1) • f i)
    (A : I × n → (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace L → ℂ))
    (b_map : (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace E × n → ℂ))
    (hAb : ∀ (i : I × n) (u : InfinitePlace E × n → ℂ),
      A i (b_map u) = cmAction T_L (star c₀) (A i u))
    {u : InfinitePlace E × n → ℂ} (hu : ∀ i : I × n, A i u ∈ Λ_L) :
    ThetaTori.normalizedShift
      (∑ i : I × n, pullForm (A i) (m i.1 • cmHermitianForm T_L j_L))
      b_map u (∏ i : I × n, f i ∘ A i) =
      ∏ i : I × n, f i ∘ A i := by
  let B : RealComplexForm (InfinitePlace E × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • cmHermitianForm T_L j_L)
  let χ : ℂ := ThetaTori.canonicalMultiplier B b_map u
  have hχ : ∏ i : I × n,
      (ThetaTori.canonicalMultiplier (cmHermitianForm T_L j_L)
        (cmAction T_L (star c₀)) (A i u) ^ m i.1) = χ := by
    have h_term (i : I × n) :
        ThetaTori.canonicalMultiplier (cmHermitianForm T_L j_L)
          (cmAction T_L (star c₀)) (A i u) ^ m i.1 =
          Complex.exp ((m i.1 : ℂ) * (Real.pi * Complex.I *
            (cmHermitianForm T_L j_L).riemannForm (cmAction T_L (star c₀) (A i u)) (A i u))) := by
      rw [ThetaTori.canonicalMultiplier, ← Complex.exp_natCast_mul]
    have h_riem : B.riemannForm (b_map u) u =
        ∑ i : I × n, (m i.1 : ℝ) *
          (cmHermitianForm T_L j_L).riemannForm (cmAction T_L (star c₀) (A i u)) (A i u) := by
      dsimp only [B]
      rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [riemannForm_pullForm, RealComplexForm.riemannForm.map_nsmul,
        LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul, hAb i u]
    rw [Finset.prod_congr rfl fun i _ ↦ h_term i, ← Complex.exp_sum]
    dsimp only [χ, ThetaTori.canonicalMultiplier]
    rw [h_riem]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h_shift : B.thetaShift u (∏ i, f i ∘ A i) = χ • ∏ i, f i ∘ A i := by
    ext z
    rw [thetaShift_prod, Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, ← hχ,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, Function.comp_apply]
    exact congrFun (hf i (A i u) (hu i)) (A i z)
  change χ⁻¹ • B.thetaShift u (∏ i, f i ∘ A i) = _
  rw [h_shift, inv_smul_smul₀ (show χ ≠ 0 from Complex.exp_ne_zero _)]

end ResolutionLinearForms

section ResolutionProductOL

variable {L E : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [CMType E] [WeilData E] [Algebra L E]
  {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]

/-- **Diagonal shift map:** multiplies coordinate `(τ, k)` by `conj (Φ τ traceOne)`.
Satisfies `ThetaDictionary.normalizedShift_realImage` directly with zero `Lib/` edits! -/
def traceOneDiagMap (E n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] :
    (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace E × n → ℂ) :=
  ContinuousLinearMap.pi fun x ↦
    (conj (Φ x.1 (WeilData.traceOne : E))) • ContinuousLinearMap.proj x

omit [DecidableEq n] in
@[simp]
lemma traceOneDiagMap_apply (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n) :
    traceOneDiagMap E n u x = conj (Φ x.1 (WeilData.traceOne : E)) * u x := by
  simp [traceOneDiagMap, smul_eq_mul]

/-- `normalizedShift` with `traceOneDiagMap` equals `signedShift` on `realImage γ`
(`Lib.Weil.Construction.ThetaDictionary.normalizedShift_realImage`). -/
lemma normalizedShift_traceOneDiagMap_realImage (γ : n → E) :
    normalizedShift (fockForm (InfinitePlace E × n)) (traceOneDiagMap E n) (realImage γ) =
      signedShift γ :=
  normalizedShift_realImage (traceOneDiagMap_apply (E := E) (n := n)) γ

omit [NumberField L] [IsCMField L] [Fintype I] [Fintype n] [DecidableEq n] in
/-- On `realImage γ` (when `WeilData.j = algebraMap L E j_L`), `resolutionLinearFormOL` cancels
`√(2π Im φ(j_L))` and evaluates to `-resolutionShiftOL`. -/
lemma resolutionLinearFormOL_realImage
    {T_L : CMTypeDatum L} (hind : IsInducedCMType T_L (CMTypeDatum.ofClass E))
    {j_L : L} (hj_eq : (WeilData.j : E) = algebraMap L E j_L)
    (hj_pos : ∀ φ : InfinitePlace L, 0 < (T_L.Φ φ j_L).im)
    (b : InfinitePlace L → ℂ) (w : I → E) (γ : n → E) (i : I × n) :
    resolutionLinearFormOL T_L (CMTypeDatum.ofClass E) j_L b w i (realImage γ) =
      -resolutionShiftOL (CMTypeDatum.ofClass E) b w γ i := by
  ext φ
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) :=
    Real.sqrt_pos.2 (by positivity [hj_pos φ])
  have hsq_ne : (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hsq_pos.ne'
  rw [resolutionLinearFormOL_apply, Pi.neg_apply, resolutionShiftOL, neg_mul, neg_neg]
  simp only [CMTypeDatum.ofClass_Φ]
  have hterm (τ : InfinitePlace E) (hτ : τ ∈ IsInducedCMType.fiber L E φ) :
      conj (Φ τ (w i.1)) * realImage γ (τ, i.2) =
        (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ) *
          (Φ τ (γ i.2) * conj (Φ τ (w i.1))) := by
    have him : (Φ τ (WeilData.j : E)).im = (T_L.Φ φ j_L).im := by
      have h1 : Φ τ (WeilData.j : E) = T_L.Φ φ j_L := by
        rw [hj_eq, show Φ τ = (CMTypeDatum.ofClass E).Φ τ from rfl, hind.apply,
          IsInducedCMType.mem_fiber.1 hτ]
      rw [h1]
    have hcoord : realImage γ (τ, i.2) =
        (Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℂ) * Φ τ (γ i.2) := by
      rw [realImage_apply, WeilData.val_scaleIdele_fst, him, div_inv_eq_mul, mul_comm]
    rw [hcoord]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  field_simp [hsq_ne]

omit [Fintype I] [DecidableEq n] in
/-- `resolutionLinearFormOL` intertwines `traceOneDiagMap` with `cmAction T_L (star c₀)` when
`WeilData.traceOne = algebraMap L E (c₀ : L)`. -/
lemma resolutionLinearFormOL_traceOneDiagMap
    {T_L : CMTypeDatum L} (hind : IsInducedCMType T_L (CMTypeDatum.ofClass E))
    {c₀ : 𝓞 L} (hc₀_eq : (WeilData.traceOne : E) = algebraMap L E (c₀ : L))
    (j_L : L) (b : InfinitePlace L → ℂ) (w : I → E) (i : I × n)
    (u : InfinitePlace E × n → ℂ) :
    resolutionLinearFormOL T_L (CMTypeDatum.ofClass E) j_L b w i (traceOneDiagMap E n u) =
      cmAction T_L (star c₀)
        (resolutionLinearFormOL T_L (CMTypeDatum.ofClass E) j_L b w i u) := by
  ext φ
  rw [resolutionLinearFormOL_apply, cmAction_apply, resolutionLinearFormOL_apply]
  simp only [CMTypeDatum.ofClass_Φ]
  have hc₀_val (τ : InfinitePlace E) (hτ : τ ∈ IsInducedCMType.fiber L E φ) :
      conj (Φ τ (WeilData.traceOne : E)) = T_L.Φ φ ((star c₀ : 𝓞 L) : L) := by
    rw [hc₀_eq, show Φ τ = (CMTypeDatum.ofClass E).Φ τ from rfl, hind.apply,
      IsInducedCMType.mem_fiber.1 hτ, coe_star_ringOfIntegers, map_star_complex, Complex.star_def]
  have hsum : ∑ τ ∈ IsInducedCMType.fiber L E φ,
        conj (Φ τ (w i.1)) * traceOneDiagMap E n u (τ, i.2) =
      T_L.Φ φ ((star c₀ : 𝓞 L) : L) *
        ∑ τ ∈ IsInducedCMType.fiber L E φ, conj (Φ τ (w i.1)) * u (τ, i.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [traceOneDiagMap_apply, hc₀_val τ hτ]
    ring
  rw [hsum]
  ring

/-- **Tower resolution product (`IsResolutionProductOL`):**
`F : 𝒮 V` is the resolution product along `w : I → E` (with multiplicities `m : I → ℕ` and
scale `b : Φ_L → ℂ`) of `g`-variable entire theta sections `f : I × n → (Φ_L → ℂ) → ℂ` on
`CMTorus T_L 𝔟` with Hermitian form `cmHermitianForm T_L j_L`. -/
structure IsResolutionProductOL {ε : n → ℤˣ} (V : Space E n ε)
    (T_L : CMTypeDatum L) (j_L : L) (b : InfinitePlace L → ℂ) (w : I → E) (m : I → ℕ)
    (f : I × n → (InfinitePlace L → ℂ) → ℂ) (F : 𝒮 V) : Prop where
  /-- `F` lies in the finite part of `𝒮 V`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- Each factor `f i` is an entire function on `ℂ^{Φ_L}`. -/
  differentiable : ∀ i : I × n, Differentiable ℂ (f i)
  /-- Rational translate identity: `entireTheta (ϱ (finiteImage γ) F) z` is the product of
  `thetaShift`s of `f i` by `resolutionShiftOL`, evaluated at `resolutionLinearFormOL z`. -/
  entireTheta_translate : ∀ (γ : n → E) (z : InfinitePlace E × n → ℂ),
    Space.entireTheta (V.ϱ (finVec (finiteImage γ)) F) z =
      ∏ i : I × n,
        (m i.1 • cmHermitianForm T_L j_L).thetaShift
          (resolutionShiftOL (CMTypeDatum.ofClass E) b w γ i) (f i)
          (resolutionLinearFormOL T_L (CMTypeDatum.ofClass E) j_L b w i z)

omit [IsCMField L] in
lemma IsResolutionProductOL.theta_translate {ε : n → ℤˣ}
    {V : Space E n ε} {T_L : CMTypeDatum L} {j_L : L} {b : InfinitePlace L → ℂ}
    {w : I → E} {m : I → ℕ} {f : I × n → (InfinitePlace L → ℂ) → ℂ} {F : 𝒮 V}
    (hF : IsResolutionProductOL V T_L j_L b w m f F) (γ : n → E) :
    V.θ (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n,
        (m i.1 • cmHermitianForm T_L j_L).thetaShift
          (resolutionShiftOL (CMTypeDatum.ofClass E) b w γ i) (f i) 0 := by
  simpa [Space.entireTheta_zero] using hF.entireTheta_translate γ 0

/-- **Existence of resolution products (`exists_isResolutionProductOL_of_isOLTightFrame`):**
Given a standard space `V` on `E` (with `WeilData.j = algebraMap L E j_L` and
`WeilData.traceOne = algebraMap L E c₀`), an `𝓞 L`-tight frame `(w, m)` of bound `M > 0`,
`δ : 𝓞 L` with `δ * star δ = N` (`N ≠ 0`), scale `b : Φ_L → ℂ` with `b φ * conj (b φ) = M⁻¹`,
and entire theta sections `f : I × n → (Φ_L → ℂ) → ℂ` transforming by `canonicalMultiplier ^ m i.1`
along `Λ_L` such that `b φ * conj (φ(δ)) * ∑_{τ∣φ} Φ_τ(γ_k) conj(Φ_τ(w_j)) ∈ Λ_L` for all
`γ ∈ idealLattice E n`:
there exists `F : 𝒮 V` that is `IsResolutionProductOL V T_L j_L b w m f F` and whose `entireTheta F`
is a theta function for `star (algebraMap L E δ) • idealLattice E n`. -/
theorem exists_isResolutionProductOL_of_isOLTightFrame
    {ε : n → ℤˣ} (V : Space E n ε) [hV : V.IsStd]
    {T_L : CMTypeDatum L} (hind : IsInducedCMType T_L (CMTypeDatum.ofClass E))
    {j_L : L} (hj_eq : (WeilData.j : E) = algebraMap L E j_L)
    (hj_pos : ∀ φ : InfinitePlace L, 0 < (T_L.Φ φ j_L).im)
    {c₀ : 𝓞 L} (hc₀_eq : (WeilData.traceOne : E) = algebraMap L E (c₀ : L))
    {Λ : Submodule (𝓞 L) E} {M N : ℕ} {w : I → E} {m : I → ℕ}
    (hM : 0 < M) (hN_ne : N ≠ 0)
    (δ : 𝓞 L) (hN : δ * star δ = (N : 𝓞 L))
    (hw : IsOLTightFrame (CMTypeDatum.ofClass E) Λ w m M)
    {b : InfinitePlace L → ℂ} (hb : ∀ φ : InfinitePlace L, b φ * conj (b φ) = (M : ℂ)⁻¹)
    {Λ_L : Submodule ℤ (InfinitePlace L → ℂ)}
    {f : I × n → (InfinitePlace L → ℂ) → ℂ}
    (hf_diff : ∀ i : I × n, Differentiable ℂ (f i))
    (hf_theta : ∀ (i : I × n), ∀ l ∈ Λ_L,
      (m i.1 • cmHermitianForm T_L j_L).thetaShift l (f i) =
        (ThetaTori.canonicalMultiplier (cmHermitianForm T_L j_L)
          (cmAction T_L (star c₀)) l ^ m i.1) • f i)
    (h_period : ∀ (γ : n → E), γ ∈ idealLattice E n → ∀ i : I × n,
      (fun φ : InfinitePlace L ↦
        b φ * conj (T_L.Φ φ (δ : L)) *
          ∑ τ ∈ IsInducedCMType.fiber L E φ, Φ τ (γ i.2) * conj (Φ τ (w i.1))) ∈ Λ_L) :
    ∃ F : 𝒮 V,
      IsResolutionProductOL V T_L j_L b w m f F ∧
      IsThetaFunction (star (algebraMap L E (δ : L)) • idealLattice E n) (Space.entireTheta F) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  let A (i : I × n) : (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace L → ℂ) :=
    resolutionLinearFormOL T_L (CMTypeDatum.ofClass E) j_L b w i
  let B : RealComplexForm (InfinitePlace E × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • cmHermitianForm T_L j_L)
  have hB (u v : InfinitePlace E × n → ℂ) : B u v = star u ⬝ᵥ v :=
    (sum_pullForm_resolutionLinearFormOL_apply hj_pos hM hw hb u v).trans (fockForm_apply u v)
  let S : (InfinitePlace E × n → ℂ) → ℂ := ∏ i, f i ∘ A i
  have hS_diff : Differentiable ℂ S := by
    have hS : S = fun z ↦ ∏ i, f i (A i z) := by
      ext z; simp [S]
    rw [hS]
    fun_prop
  have h_per (γ : n → E) (hγ : γ ∈ idealLattice E n) (i : I × n) :
      A i (realImage (star (algebraMap L E (δ : L)) • γ)) ∈ Λ_L := by
    have h_eq : A i (realImage (star (algebraMap L E (δ : L)) • γ)) =
        fun φ : InfinitePlace L ↦
          b φ * conj (T_L.Φ φ (δ : L)) *
            ∑ τ ∈ IsInducedCMType.fiber L E φ, Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
      rw [resolutionLinearFormOL_realImage hind hj_eq hj_pos]
      ext φ
      simp only [Pi.neg_apply, resolutionShiftOL, neg_mul, neg_neg, Pi.smul_apply, smul_eq_mul,
        map_mul, map_star_complex, Complex.star_def, CMTypeDatum.ofClass_Φ]
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [show Φ τ = (CMTypeDatum.ofClass E).Φ τ from rfl, hind.apply τ (δ : L),
        IsInducedCMType.mem_fiber.1 hτ]
      ring
    rw [h_eq]
    exact h_period γ hγ i
  have hS_theta :
      IsThetaFunction (star (algebraMap L E (δ : L)) • idealLattice E n) S := by
    have h_form : fockForm (InfinitePlace E × n) = B :=
      ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        rw [fockForm_apply, hB u v]
    refine ⟨hS_diff, ?_⟩
    rintro - ⟨γ, hγ, rfl⟩
    rw [← normalizedShift_traceOneDiagMap_realImage, h_form]
    exact normalizedShift_prod_comp_of_mem_cmLattice hf_theta A (traceOneDiagMap E n)
      (fun i u ↦ resolutionLinearFormOL_traceOneDiagMap hind hc₀_eq j_L b w i u) (h_per γ hγ)
  -- Zero `Φ 1`: `algebraMap L E δ * star (algebraMap L E δ) = N` directly from `hN` in `𝓞 L`!
  have hN_E : algebraMap L E (δ : L) * star (algebraMap L E (δ : L)) = (N : E) := by
    have hL : (δ : L) * star (δ : L) = (N : L) := by
      have := congrArg (algebraMap (𝓞 L) L) hN
      simpa only [map_mul, map_natCast, ← coe_star_ringOfIntegers] using this
    rw [← map_star_CM, ← map_mul, hL, map_natCast]
  have hδ_int : algebraMap E (𝔸f E) (algebraMap L E (δ : L)) ∈ Ô E :=
    algebraMap_mem_Ô.2 (δ.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ L E))
  obtain ⟨F, hF, hΘ⟩ : ∃ F ∈ V.finitePart, Space.entireTheta F = S :=
    V.exists_entireTheta_eq_of_isThetaFunction hδ_int hN_ne hN_E hS_theta
  have h_prod : IsResolutionProductOL V T_L j_L b w m f F := by
    refine ⟨hF, hf_diff, fun γ z ↦ ?_⟩
    rw [entireTheta_translate_finiteImage γ V hB, hΘ, thetaShift_prod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, map_neg, resolutionLinearFormOL_realImage hind hj_eq hj_pos, neg_neg]
  exact ⟨F, h_prod, hΘ ▸ hS_theta⟩

end ResolutionProductOL

end New.Tower

end
