module

public import TauCeti.RingTheory.MvPolynomial.JetPairing
import Mathlib.Algebra.Ring.IsFormallyReal
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import Lib.Weil.DualPair.GaloisLaw
public import New.UpperBound.Seesaw.TowerAdmissibleCombinations
public import New.UpperBound.Objects.TowerColumns
public import Lib.GLn.SchurModule.GramMatrix
public import New.Reduction.Data.TowerAdmissibleData
public import New.Derivatives.Vacuum.TowerIntegralVacuum
public import New.Reduction.Lattices.AvgHeights
import Lib.Adelic.Unitary.RationalPoints
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Lib.GLn.SchurModule.SchurNorm
import Lib.General.Analysis.PackingAndSobolev
import Lib.General.LinearAlgebra.MatrixNormBounds
import Lib.General.NumberTheory.ImaginaryQuadraticField
import New.Derivatives.Vacuum.TowerShortVectors

/-!
# Galois conjugates of jets of theta functions and archimedean bounds for tower jets

Any ring automorphism `σ : ℂ ≃+* ℂ` conjugates `jetSeriesVec` between two `(CMType, WeilData)`
structures via `New.Tower.IsJetConjugateVec` (bundled in `New.Tower.JetVacuumSetup` with
the `(S∞)` period bounds `Ω_fin`). Using per-place `HasConjugateGrowthVec` and
`schurGrowthExponentVec`, we derive full-`Aut(ℂ)` Cauchy bounds for jets and Schur jet matrices
of vacuum combinations and admissible combinations.

## Main definitions and results

* `New.Tower.Parameters.norm_multiplierRatio`: `‖σ (Δ g) / Δ g‖ = 1` for every `σ : ℂ ≃+* ℂ`.
* `New.Tower.JetVacuumSetup`: hypothesis-injected vacuum and `(S∞)` archimedean setup for a tower level
  `(P, s, vs)`.
* `New.Tower.HasConjugateGrowthVec`, `New.Tower.schurGrowthExponentVec`: per-place conjugate polynomial
  growth and Schur growth exponent.
* `New.Tower.Parameters.norm_jet_le_of_isVacuumCombination` and
  `New.Tower.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`: archimedean bounds for
  all conjugates `σ : ℂ ≃+* ℂ` of per-place scaled jets and Schur jets.

## Relation to the literature

Extends `New.UpperBound.Kernels.JetConjugatesAndBounds` to non-Galois CM towers without
`Gal(ℂ/K)`, `exists_algEquiv_norm_eq`, `P.d`, `P.jetScale`, or `P.vacuumScale`.
-/

@[expose] public section

open MvPolynomial (jetPairing jetPairing_eq_sum jetPairing_monomial jetPairing_mul_X
  map_jetPairing)
open New.Space

section ConjugatesOfJets

open Real Fintype MvPowerSeries New New.Tower New.Space New.stdLattice LinearMap Function Subtype
  NeZero New.WeilData

/-- For any ring automorphism `σ : ℂ ≃+* ℂ` and finite unitary matrix `g`, the multiplier ratio
`multiplierRatio σ g = σ (Δ g) / Δ g` has modulus `1`. -/
lemma _root_.New.Tower.Parameters.norm_multiplierRatio {P : New.Tower.Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (σ : ℂ ≃+* ℂ) (g : Gf (New.Tower.Parameters.E P s) n) :
    ‖multiplierRatio σ g‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, multiplierRatio_sq]
  simp [upsilonU1_hasWeight.norm_map_eq_one, funext_iff, Circle.norm_coe]

end ConjugatesOfJets

/-!
## Hypothesis-injected vacuum / `(S∞)` setup and archimedean bounds for per-place jets
-/

namespace New.Tower

open Matrix Fintype Finset Real MvPolynomial MeasureTheory Space Fock NumberField InfinitePlace
  _root_.New.Tower.Seesaw

noncomputable section

/-- Non-typeclass bundle of a `(CMType E, WeilData E)` pair so target structures never introduce
competing `CMType` / `WeilData` instances into tactic contexts. -/
structure CMWeilPair (E : Type) [Field E] where
  cm : CMType E
  wd : @WeilData E _ cm

/-- Canonical global `WeilData` instance for `(P.E s, P.instCMTypeE s)`. -/
noncomputable abbrev w1WeilData (P : Parameters) (s : ℕ) :
    @WeilData (P.E s) _ (P.instCMTypeE s) :=
  inferInstance

/-- Canonical translated integral vacuum vector on `V` without passing `@`-arguments positionally. -/
noncomputable def w1TranslatedVac (P : Parameters) (s : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (vs : ThetaScale (P.E s)) (V : Space (P.E s) ι ε)
    (x : ι → 𝔸f (P.E s)) (g : Gf (P.E s) ι) : 𝒮 V :=
  V.ϱ (finVec x) (V.ω (1, g) (vs.intVacuum V))

/-- Witness packaging the cross-space conjugate `(pair₂, e, a₂, V₂, F')` cleanly without putting
a competing `CMType` / `WeilData` instance into tactic local contexts. -/
structure JetConjTarget (P : Parameters) (s : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (vs : ThetaScale (P.E s)) (V : Space (P.E s) ι ε)
    (σ : ℂ ≃+* ℂ) (x : ι → 𝔸f (P.E s)) (g : Gf (P.E s) ι) (Ω_τ : P.Φ s → ℝ) where
  pair₂ : CMWeilPair (P.E s)
  e : Equiv.Perm (P.Φ s)
  a₂ : P.Φ s → ℂ
  V₂ : @Space (P.E s) _ pair₂.cm ι _ _ ε
  F' : @𝒮 (P.E s) _ pair₂.cm pair₂.wd ι _ _ ε V₂
  is_conj : @IsJetConjugateVec (P.E s) ι _ _ _ (P.instCMTypeE s) (w1WeilData P s)
    pair₂.cm pair₂.wd ε V V₂ (σ : ℂ →+* ℂ) e vs.jetScale a₂
    (w1TranslatedVac P s vs V x g) F'
  norm_a2_sq_le : ∀ τ : P.Φ s, ‖a₂ (e τ)‖ ^ 2 ≤ (Ω_τ τ)⁻¹
  norm_F'_le : ∀ y : P.Φ s × ι → ℂ,
    ‖F' (@New.realVec (P.E s) _ pair₂.cm pair₂.wd ι y)‖ ≤
      exp (P.constantBound * (P.q₁ s * card ι + 1) ^ 2)

/-- Decoupled-`traceOne` conjugate target (`Risk R3`): captures only the Gaussian integral identity
`map_jet_eq`, `norm_a2_sq_le`, and `norm_f_real_le` needed by `norm_jet_translate_le`, avoiding
the `WeilData.isIntegral_traceOne` constraint on `(1 - j₂⁻¹) / 2` on conjugate spaces. -/
structure JetConjTargetDecoupled (P : Parameters) (s : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (vs : ThetaScale (P.E s)) (V : Space (P.E s) ι ε)
    (σ : ℂ ≃+* ℂ) (x : ι → 𝔸f (P.E s)) (g : Gf (P.E s) ι) (Ω_τ : P.Φ s → ℝ) where
  e : Equiv.Perm (P.Φ s)
  a₂ : P.Φ s → ℂ
  f_real : (P.Φ s × ι → ℂ) → ℂ
  map_jet_eq : ε = 1 → ∀ Q : MvPolynomial (P.Φ s × ι) ℂ,
    σ (jetPairing Q (jetSeriesVec V vs.jetScale (w1TranslatedVac P s vs V x g))) =
      ∫ y : P.Φ s × ι → ℂ,
        eval (fun p : P.Φ s × ι ↦ a₂ p.1 * star (y p))
          (rename (Prod.map e id) (Q.map (σ : ℂ →+* ℂ))) *
          realVac y * f_real y
        ∂normalizedVolume (P.Φ s × ι)
  norm_a2_sq_le : ∀ τ : P.Φ s, ‖a₂ (e τ)‖ ^ 2 ≤ (Ω_τ τ)⁻¹
  norm_f_real_le : ∀ y : P.Φ s × ι → ℂ,
    ‖f_real y‖ ≤ exp (P.constantBound * (P.q₁ s * card ι + 1) ^ 2)

end

/-- Hypothesis-injected cross-space jet conjugation and `(S∞)` period setup at tower level
`(P, s)` for scaling `vs : ThetaScale (P.E s)` (accepting decoupled-`traceOne` conjugate targets). -/
structure JetVacuumSetup (P : Parameters) (s : ℕ) (vs : ThetaScale (P.E s)) where
  /-- Base finite Galois subfield over `ℚ` supporting `Ω_fin`. -/
  k_Ω : IntermediateField ℚ ℂ
  [finiteDimensional_k_Ω : FiniteDimensional ℚ k_Ω]
  /-- Pointwise positive archimedean period factor `Ω_fin j τ > 0` (`S∞`). -/
  Ω_fin : (k_Ω →ₐ[ℚ] ℂ) → P.Φ s → ℝ
  Ω_pos : ∀ j τ, 0 < Ω_fin j τ
  /-- Pointwise `(S∞)` bound `|log (Ω_fin j τ * rd_E)| ≤ P.C_Omega`. -/
  S_inf : ∀ j τ, |Real.log (Ω_fin j τ * NumberField.rootDiscr (P.E s))| ≤ P.C_Omega
  /-- Averaged lower period bound `log (P.bigOmega s) ≤ 𝔼_j [log (Ω_fin j τ)]`. -/
  log_bigOmega_le_avg : ∀ τ : P.Φ s,
    Real.log (P.bigOmega s) ≤ New.avgOver k_Ω (fun j ↦ Real.log (Ω_fin j τ))
  /-- Cross-space jet conjugation and archimedean bound for `ϱ(finVec x) ω(1, g) (vs.intVacuum V)`. -/
  exists_conj : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    (V : Space (P.E s) ι ε) [V.IsStd]
    (σ : ℂ ≃+* ℂ) (x : ι → 𝔸f (P.E s)) (g : Gf (P.E s) ι),
    Nonempty (JetConjTargetDecoupled P s vs V σ x g
      (fun τ ↦ Ω_fin (New.restrictTo k_Ω σ) τ))

attribute [instance] JetVacuumSetup.finiteDimensional_k_Ω

/-- Let `κ τ h` count the columns of height `h` at the place `τ`. If `κ` fits the ranks `card n` and
`card n'` (`New.FitsRanks`: no column has height strictly between them), then the row lengths
`diagramWeight` of the diagram formed by the columns of height below `card n'`, summed over all
places and the first `card n` rows, add up to the number of boxes of that diagram. -/
lemma _root_.New.FitsRanks.tower_sum_diagramWeight_eq_boxes {n n' Φ : Type} [Fintype n] [Fintype n']
    [Fintype Φ] {κ : Φ → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) :
    ∑ x : Φ × Fin (Fintype.card n), diagramWeight (rankAt fun _ : Φ ↦ n') κ (x.1, x.2) =
      boxes κ (Fintype.card n') := by
  simp only [sum_prod_type, diagramWeight_apply]
  refine sum_congr rfl fun τ _ ↦ ?_
  calc ∑ i : Fin (card n), ∑ k ∈ Ioo (i : ℕ) (card n'), κ τ k
    _ = ∑ k ∈ range (card n'), ∑ _i ∈ {i : Fin (card n) | i < k}, κ τ k := sum_comm' (by grind)
    _ = ∑ k ∈ range (card n'), k * κ τ k := by
        refine sum_congr rfl fun k hk ↦ ?_
        have h_height : k ≤ card n ∨ κ τ k = 0 := by grind [FitsRanks]
        simpa [Fin.card_filter_val_lt] using h_height

variable (P : Parameters) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

/-- Per-place conjugate polynomial growth: `‖σ (Q.eval z)‖ ≤ A * exp (w + L * ∑ τ, R τ)`
whenever `0 ≤ R τ` and `∑ i, ‖σ (z (τ, i))‖ ^ 2 ≤ T τ * (2 * L + 2) * R τ` for every `τ`. -/
def HasConjugateGrowthVec {Φ ι : Type*} [Fintype Φ] [Fintype ι]
    (σ : ℂ → ℂ) (Q : MvPolynomial (Φ × ι) ℂ) (T : Φ → ℝ) (L : ℕ) (w A : ℝ) : Prop :=
  ∀ (z : Φ × ι → ℂ) (R : Φ → ℝ),
    (∀ τ : Φ, 0 ≤ R τ) →
    (∀ τ : Φ, ∑ i : ι, ‖σ (z (τ, i))‖ ^ 2 ≤ T τ * (2 * L + 2) * R τ) →
    ‖σ (eval z Q)‖ ≤ A * exp (w + L * ∑ τ : Φ, R τ)

/-- Against `normalizedVolume ι`, which is Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`, the
Gaussian `exp (-|y|² / a)` has integral `a ^ card ι`. -/
lemma integral_exp_neg_inv_mul_normalizedVolume {ι : Type} [Fintype ι] {a : ℝ}
    (ha : 0 < a) :
    ∫ y : ι → ℂ, exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2) ∂normalizedVolume ι = a ^ card ι := by
  rw [normalizedVolume, integral_smul_nnreal_measure,
    HasGaussianIntegral.integral_exp_eq (by positivity)]
  simp [NNReal.smul_def, mul_pow, pi_ne_zero]

/-- A function on `ι → ℂ` bounded by `C * exp (-|y|² / a)` has integral of norm at most
`C * a ^ card ι` against `normalizedVolume ι`, for `a > 0`. -/
lemma norm_integral_normalizedVolume_le {ι : Type} [Fintype ι] {a C : ℝ}
    (ha : 0 < a) {f : (ι → ℂ) → ℂ} (hf : ∀ y : ι → ℂ, ‖f y‖ ≤ C * exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2)) :
    ‖∫ y : ι → ℂ, f y ∂normalizedVolume ι‖ ≤ C * a ^ card ι := by
  rw [← integral_exp_neg_inv_mul_normalizedVolume ha, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (.const_mul ?_ C) (.of_forall hf)
  exact .of_integral_ne_zero ((integral_exp_neg_inv_mul_normalizedVolume ha).trans_ne
    (by positivity))

/-- The vacuum `realVac y` has modulus `exp (-|y|² / 2)`. -/
lemma norm_realVac {ι : Type} [Fintype ι] (y : ι → ℂ) :
    ‖realVac y‖ = exp (-(∑ i : ι, ‖y i‖ ^ 2) / 2) := by
  rw [realVac, star_dotProduct_self_eq_sum, Complex.norm_exp]
  norm_cast

/-- Moving a per-place factor `c : P.Φ s → ℂ` in `jetSeriesVec` into the differential polynomial
`aeval (fun p ↦ c p.1 • X p) Q`. -/
lemma Parameters.jet_jetSeriesVec_mul {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε)
    (c a : P.Φ s → ℂ) (Q : MvPolynomial (P.Φ s × n' × n) ℂ) (F : 𝒮 V) :
    jetPairing Q (jetSeriesVec V (fun τ ↦ c τ * a τ) F) =
      jetPairing (aeval (fun p : P.Φ s × n' × n ↦ c p.1 • X p) Q) (jetSeriesVec V a F) := by
  have h_scale :
      aeval (fun p : P.Φ s × n' × n ↦ (c p.1 * a p.1) • X (R := ℂ) p) Q =
        aeval (fun p : P.Φ s × n' × n ↦ a p.1 • X (R := ℂ) p)
          (aeval (fun p : P.Φ s × n' × n ↦ c p.1 • X (R := ℂ) p) Q) := by
    rw [Q.as_sum]
    simp [monomial_eq, ← C_mul', mul_assoc]
  rw [jet_jetSeriesVec_eq_theta, jet_jetSeriesVec_eq_theta, h_scale]

/-- Cross-space conjugates of per-place jets as Gaussian integrals against `realVec` on the target
`(pair₂.cm, pair₂.wd)` space for any finite index `ι` when all signs `ε` are `+1`. -/
lemma Parameters.map_jet_vec_eq_integral_ι {ι : Type} [Fintype ι] [DecidableEq ι]
    {pair₂ : CMWeilPair (P.E s)}
    {ε : ι → ℤˣ} (hε : ε = 1)
    {V₁ : @Space (P.E s) _ (P.instCMTypeE s) ι _ _ ε}
    {V₂ : @Space (P.E s) _ pair₂.cm ι _ _ ε}
    {σ : ℂ ≃+* ℂ} {e : Equiv.Perm (P.Φ s)} {a₁ a₂ : P.Φ s → ℂ}
    {F : @𝒮 (P.E s) _ (P.instCMTypeE s) (w1WeilData P s) ι _ _ ε V₁}
    {F' : @𝒮 (P.E s) _ pair₂.cm pair₂.wd ι _ _ ε V₂}
    (h_conj : @IsJetConjugateVec (P.E s) ι _ _ _ (P.instCMTypeE s)
      (w1WeilData P s) pair₂.cm pair₂.wd ε V₁ V₂ (σ : ℂ →+* ℂ) e a₁ a₂ F F')
    (Q : MvPolynomial (P.Φ s × ι) ℂ) :
    σ (jetPairing Q (@jetSeriesVec (P.E s) ι _ (P.instCMTypeE s) (w1WeilData P s)
        _ _ ε V₁ a₁ F)) =
      ∫ y : P.Φ s × ι → ℂ,
        eval (fun p : P.Φ s × ι ↦ a₂ p.1 * star (y p))
          (rename (Prod.map e id) (Q.map (σ : ℂ →+* ℂ))) *
          realVac y * F' (@New.realVec (P.E s) _ pair₂.cm pair₂.wd ι y)
          ∂normalizedVolume (P.Φ s × ι) := by
  set Q' : MvPolynomial (P.Φ s × ι) ℂ := rename (Prod.map e id) (Q.map (σ : ℂ →+* ℂ))
  have h_rename : rename (Prod.map e.symm id) Q' = Q.map (σ : ℂ →+* ℂ) := by
    simp [Q', Prod.map_comp_map]
  have h_jet : σ (jetPairing Q (@jetSeriesVec (P.E s) ι _ (P.instCMTypeE s) (w1WeilData P s)
        _ _ ε V₁ a₁ F)) =
      jetPairing Q' (@jetSeriesVec (P.E s) ι _ pair₂.cm pair₂.wd _ _ ε V₂ a₂ F') :=
    calc _ = jetPairing (Q.map (σ : ℂ →+* ℂ))
            ((@jetSeriesVec (P.E s) ι _ pair₂.cm pair₂.wd _ _ ε V₂ a₂ F').rename
              (Prod.map e.symm id)) := by
          rw [← h_conj]
          exact map_jetPairing (σ : ℂ →+* ℂ) _ _
      _ = jetPairing Q' (@jetSeriesVec (P.E s) ι _ pair₂.cm pair₂.wd _ _ ε V₂ a₂ F') :=
          jet_rename (e.symm.prodCongr 1).toEmbedding h_rename _
  rw [h_jet, @jet_jetSeriesVec_eq_theta (P.E s) ι _ pair₂.cm pair₂.wd _ _ ε V₂ a₂ F' Q',
    @Space.theta_integrated (P.E s) ι ε _ pair₂.cm pair₂.wd _ _ V₂]
  congr! 2 with y
  rw [polyVector_apply, Q'.as_sum]
  simp [monomial_eq, ← C_mul', holomorphicCoord_eq, realSigns, hε, mul_comm (a₂ _)]

/-- Cross-space conjugates of per-place jets as Gaussian integrals against `realVec` on the target
`(pair₂.cm, pair₂.wd)` space when all signs `ε` are `+1`. -/
lemma Parameters.map_jet_vec_eq_integral
    {pair₂ : CMWeilPair (P.E s)}
    {ε : n' × n → ℤˣ} (hε : ε = 1)
    {V₁ : @Space (P.E s) _ (P.instCMTypeE s) (n' × n) _ _ ε}
    {V₂ : @Space (P.E s) _ pair₂.cm (n' × n) _ _ ε}
    {σ : ℂ ≃+* ℂ} {e : Equiv.Perm (P.Φ s)} {a₁ a₂ : P.Φ s → ℂ}
    {F : @𝒮 (P.E s) _ (P.instCMTypeE s) (w1WeilData P s) (n' × n) _ _ ε V₁}
    {F' : @𝒮 (P.E s) _ pair₂.cm pair₂.wd (n' × n) _ _ ε V₂}
    (h_conj : @IsJetConjugateVec (P.E s) (n' × n) _ _ _ (P.instCMTypeE s)
      (w1WeilData P s) pair₂.cm pair₂.wd ε V₁ V₂ (σ : ℂ →+* ℂ) e a₁ a₂ F F')
    (Q : MvPolynomial (P.Φ s × n' × n) ℂ) :
    σ (jetPairing Q (@jetSeriesVec (P.E s) (n' × n) _ (P.instCMTypeE s) (w1WeilData P s)
        _ _ ε V₁ a₁ F)) =
      ∫ y : P.Φ s × n' × n → ℂ,
        eval (fun p : P.Φ s × n' × n ↦ a₂ p.1 * star (y p))
          (rename (Prod.map e id) (Q.map (σ : ℂ →+* ℂ))) *
          realVac y * F' (@New.realVec (P.E s) _ pair₂.cm pair₂.wd (n' × n) y)
          ∂normalizedVolume (P.Φ s × n' × n) :=
  P.map_jet_vec_eq_integral_ι hε h_conj Q

omit [DecidableEq n] [DecidableEq n'] in
/-- Convert any coupled `JetConjTarget` into a decoupled `JetConjTargetDecoupled`. -/
noncomputable def JetConjTarget.toDecoupled {P : Parameters} {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} {vs : ThetaScale (P.E s)} {V : Space (P.E s) ι ε}
    {σ : ℂ ≃+* ℂ} {x : ι → 𝔸f (P.E s)} {g : Gf (P.E s) ι} {Ω_τ : P.Φ s → ℝ}
    (tgt : JetConjTarget P s vs V σ x g Ω_τ) :
    JetConjTargetDecoupled P s vs V σ x g Ω_τ where
  e := tgt.e
  a₂ := tgt.a₂
  f_real := fun y ↦ tgt.F' (@New.realVec (P.E s) _ tgt.pair₂.cm tgt.pair₂.wd ι y)
  map_jet_eq hε Q := P.map_jet_vec_eq_integral_ι hε tgt.is_conj Q
  norm_a2_sq_le := tgt.norm_a2_sq_le
  norm_f_real_le := tgt.norm_F'_le

/-- Cauchy's estimate for the per-place jets of `ϱ(finVec x) ω(1, g) (vs.intVacuum V)` at scale
`fun τ ↦ c τ * vs.jetScale τ`, valid for EVERY `σ : ℂ ≃+* ℂ` via `JetVacuumSetup`. -/
lemma Parameters.norm_jet_translate_le (vs : ThetaScale (P.E s))
    (setup : JetVacuumSetup P s vs) {ε : n' × n → ℤˣ} (V : Space (P.E s) (n' × n) ε)
    [hV : V.IsStd] (σ : ℂ ≃+* ℂ) {c : P.Φ s → ℂ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ}
    {L : ℕ} {w A : ℝ} {T : P.Φ s → ℝ}
    (hT : ∀ τ : P.Φ s, ‖σ (c τ)‖ ^ 2 / setup.Ω_fin (New.restrictTo setup.k_Ω σ) τ ≤ T τ)
    (hQ : HasConjugateGrowthVec σ Q T L w A)
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) (n' × n)) :
    ‖σ (jetPairing Q (jetSeriesVec V (fun τ ↦ c τ * vs.jetScale τ)
        (V.ϱ (finVec x) (V.ω (1, g) (vs.intVacuum V)))))‖ ≤
      exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n) * A := by
  set F : 𝒮 V := w1TranslatedVac P s vs V x g
  set M : ℝ := P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2
  have h_mul_eq := P.jet_jetSeriesVec_mul V c vs.jetScale Q F
  obtain ⟨tgt⟩ := setup.exists_conj V σ x g
  let Qc : MvPolynomial (P.Φ s × n' × n) ℂ := aeval (fun p : P.Φ s × n' × n ↦ c p.1 • X p) Q
  let Q' : MvPolynomial (P.Φ s × n' × n) ℂ :=
    rename (Prod.map tgt.e id) (Qc.map (σ : ℂ →+* ℂ))
  have h_integrand (y : P.Φ s × n' × n → ℂ) :
      ‖eval (fun p : P.Φ s × n' × n ↦ tgt.a₂ p.1 * star (y p)) Q' *
          realVac y * tgt.f_real y‖ ≤
        A * exp (M + w) * exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2) := by
    let z : P.Φ s × n' × n → ℂ :=
      fun p ↦ c p.1 * σ.symm (tgt.a₂ (tgt.e p.1) * star (y (tgt.e p.1, p.2)))
    let R : P.Φ s → ℝ := fun τ ↦ (∑ i : n' × n, ‖y (tgt.e τ, i)‖ ^ 2) / (2 * L + 2)
    set N : ℝ := ∑ i, ‖y i‖ ^ 2
    have h_eval : eval (fun p : P.Φ s × n' × n ↦ tgt.a₂ p.1 * star (y p)) Q' = σ (eval z Q) := by
      unfold Q' Qc
      rw [Q.as_sum]
      simp [z, monomial_eq, ← C_mul', Prod.map]
    have hR_nonneg : ∀ τ : P.Φ s, 0 ≤ R τ := fun τ ↦ by positivity
    have hz : ∀ τ : P.Φ s, ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2 ≤ T τ * (2 * L + 2) * R τ := by
      intro τ
      have hΩ := setup.Ω_pos (New.restrictTo setup.k_Ω σ) τ
      have hTτ : ‖σ (c τ)‖ ^ 2 * ‖tgt.a₂ (tgt.e τ)‖ ^ 2 ≤ T τ := by
        calc ‖σ (c τ)‖ ^ 2 * ‖tgt.a₂ (tgt.e τ)‖ ^ 2
            ≤ ‖σ (c τ)‖ ^ 2 * (setup.Ω_fin (New.restrictTo setup.k_Ω σ) τ)⁻¹ := by
              gcongr
              exact tgt.norm_a2_sq_le τ
          _ = ‖σ (c τ)‖ ^ 2 / setup.Ω_fin (New.restrictTo setup.k_Ω σ) τ :=
              (div_eq_mul_inv _ _).symm
          _ ≤ T τ := hT τ
      calc ∑ i : n' × n, ‖σ (z (τ, i))‖ ^ 2
          = ‖σ (c τ)‖ ^ 2 * ‖tgt.a₂ (tgt.e τ)‖ ^ 2 * ∑ i : n' × n, ‖y (tgt.e τ, i)‖ ^ 2 := by
              simp [z, mul_sum, mul_pow, mul_assoc]
        _ ≤ T τ * ∑ i : n' × n, ‖y (tgt.e τ, i)‖ ^ 2 := by gcongr
        _ = T τ * (2 * L + 2) * R τ := by dsimp [R]; field
    have hR_sum : ∑ τ : P.Φ s, R τ = N / (2 * L + 2) := by
      dsimp only [R]
      rw [← sum_div, Fintype.sum_equiv tgt.e _ (fun τ ↦ ∑ i : n' × n, ‖y (τ, i)‖ ^ 2) fun _ ↦ rfl]
      simp [N, Fintype.sum_prod_type]
    calc ‖eval (fun p : P.Φ s × n' × n ↦ tgt.a₂ p.1 * star (y p)) Q' *
            realVac y * tgt.f_real y‖
      _ ≤ A * exp (w + L * ∑ τ : P.Φ s, R τ) * exp (-N / 2) * exp M := by
          grw [norm_mul₃_le, tgt.norm_f_real_le y, h_eval, hQ z R hR_nonneg hz, norm_realVac]
      _ = A * exp (M + w) * exp (-(2 * L + 2 : ℝ)⁻¹ * N) := by
          rw [hR_sum]
          simp only [mul_assoc, ← exp_add]
          congr 2
          field
  calc ‖σ (jetPairing Q (jetSeriesVec V (fun τ ↦ c τ * vs.jetScale τ) F))‖
    _ = ‖∫ y : P.Φ s × n' × n → ℂ,
          eval (fun p : P.Φ s × n' × n ↦ tgt.a₂ p.1 * star (y p)) Q' *
            realVac y * tgt.f_real y
          ∂normalizedVolume (P.Φ s × n' × n)‖ := by
        rw [h_mul_eq, tgt.map_jet_eq hV.signs_eq_one Qc]
    _ ≤ A * exp (M + w) * (2 * L + 2) ^ card (P.Φ s × n' × n) :=
        norm_integral_normalizedVolume_le (by positivity) h_integrand
    _ = exp (M + w) * (2 * L + 2) ^ card (P.Φ s × n' × n) * A := by ring

/-- `P.IsVacuumCombinationOf vs V B f` says that `f = ∑ r x • V.finHeisenbergOp x (vs.intVacuum V)`
is a finite combination of Heisenberg translates of the integral vacuum `vs.intVacuum V`, with
`∑ ‖σ (r x)‖ ≤ B` for every field automorphism `σ` of `ℂ`. -/
def Parameters.IsVacuumCombinationOf {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (vs : ThetaScale (P.E s)) (V : Space (P.E s) n ε) (B : ℝ) (f : 𝒮 V) : Prop :=
  ∃ r : (n → 𝔸f (P.E s)) →₀ ℂ, (∀ σ : ℂ ≃+* ℂ, ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B) ∧
    f = ∑ x ∈ r.support, r x • V.finHeisenbergOp x (vs.intVacuum V)

/-- Unit-scale `IsVacuumCombination`. -/
abbrev Parameters.IsVacuumCombination {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) (B : ℝ) (f : 𝒮 V) : Prop :=
  P.IsVacuumCombinationOf (1 : ThetaScale (P.E s)) V B f

/-- An admissible combination of translates of `vs.intVacuum V` of size `B` is a vacuum combination
of size `B`. -/
lemma Parameters.isVacuumCombinationOf_of_isAdmissibleCombination {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {vs : ThetaScale (P.E s)} {V : Space (P.E s) n ε}
    {A : Set (n → 𝔸f (P.E s))} {q d : ℕ} {B : ℝ} {f : 𝒮 V}
    (hf : IsAdmissibleCombination
      (fun x : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp x (vs.intVacuum V)) A q d True B f) :
    P.IsVacuumCombinationOf vs V B f :=
  let ⟨r, hr, h_expand⟩ := hf
  ⟨r, hr.sum_norm_le trivial, h_expand⟩

/-- Unit-scale version of `isVacuumCombinationOf_of_isAdmissibleCombination`. -/
lemma Parameters.isVacuumCombination_of_isAdmissibleCombination {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {A : Set (n → 𝔸f (P.E s))}
    {q d : ℕ} {B : ℝ} {f : 𝒮 V}
    (hf : IsAdmissibleCombination
      (fun x : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp x ((1 : ThetaScale (P.E s)).intVacuum V))
      A q d True B f) :
    P.IsVacuumCombination V B f :=
  P.isVacuumCombinationOf_of_isAdmissibleCombination hf

/-- A single Heisenberg translate `V.finHeisenbergOp x (vs.intVacuum V)` of the integral vacuum is a
vacuum combination with coefficient bound `1`. -/
lemma Parameters.isVacuumCombinationOf_finHeisenbergOp {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (vs : ThetaScale (P.E s)) (V : Space (P.E s) n ε) (x : n → 𝔸f (P.E s)) :
    P.IsVacuumCombinationOf vs V 1 (V.finHeisenbergOp x (vs.intVacuum V)) :=
  ⟨.single x 1, by simp, by simp⟩

/-- Unit-scale single translate `isVacuumCombination_finHeisenbergOp`. -/
lemma Parameters.isVacuumCombination_finHeisenbergOp {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) (x : n → 𝔸f (P.E s)) :
    P.IsVacuumCombination V 1 (V.finHeisenbergOp x ((1 : ThetaScale (P.E s)).intVacuum V)) :=
  P.isVacuumCombinationOf_finHeisenbergOp 1 V x

/-- The factor in the size bounds for the jets of a combination of translates of the integral vacuum
whose coefficients have total size `B`, for a growth rate `L` and an extra exponent `w`. -/
noncomputable def Parameters.jetSizeBound (s : ℕ) (n n' : Type*) [Fintype n] [Fintype n'] (B : ℝ)
    (L : ℕ) (w : ℝ) : ℝ :=
  B * exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)

omit [DecidableEq n] [DecidableEq n'] in
/-- Closed form of `P.jetSizeBound s n n' B L w`. -/
lemma Parameters.jetSizeBound_eq (B : ℝ) (L : ℕ) (w : ℝ) :
    P.jetSizeBound s n n' B L w =
      B * (exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n)) := by
  simp only [jetSizeBound, exp_add, exp_natCast_mul,
    exp_log (show 0 < (2 * L + 2 : ℝ) by positivity)]
  ring

/-- For every ring automorphism `σ : ℂ ≃+* ℂ`, `‖σ (pairChar a b ((1, g), (1, h)))‖ = 1`. -/
lemma Parameters.norm_map_pairChar {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    (σ : ℂ ≃+* ℂ) (g : Gf (P.E s) n) (h : Gf (P.E s) n') :
    ‖σ (pairChar a b (((1, g), (1, h)) : G (P.E s) 1 × G (P.E s) 1))‖ = 1 := by
  simp [pairChar_apply, AutChar.HasWeight.norm_map_eq_one, funext_iff]

/-- Full-`Aut(ℂ)` Cauchy bound for per-place jets of a `pairWeil`-translated vacuum combination
at scale `fun τ ↦ c τ * vs.jetScale τ`, for ANY `σ : ℂ ≃+* ℂ`. -/
lemma Parameters.norm_jet_le_of_isVacuumCombination
    (vs : ThetaScale (P.E s)) (setup : JetVacuumSetup P s vs)
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombinationOf vs ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : P.Φ s → ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A : ℝ} {T : P.Φ s → ℝ}
    (hA : 0 ≤ A)
    (hT : ∀ τ : P.Φ s, ‖σ (c τ)‖ ^ 2 / setup.Ω_fin (New.restrictTo setup.k_Ω σ) τ ≤ T τ)
    (hQ : HasConjugateGrowthVec σ Q T L w A) :
    ‖σ (jetPairing Q (jetSeriesVec ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
        (fun τ ↦ c τ * vs.jetScale τ)
        (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)))‖ ≤
      P.jetSizeBound s n n' B L w * A := by
  obtain ⟨r, h_size, rfl⟩ := hf
  set V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  set p : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ) := ((1, g), 1, h) with hp
  set W : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b p with hW
  let C : ℝ := exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
    (2 * L + 2) ^ card (P.Φ s × n' × n)
  let J (x : n' × n → 𝔸f (P.E s)) : ℂ :=
    jetPairing Q (jetSeriesVec V (fun τ ↦ c τ * vs.jetScale τ)
      (W (V.finHeisenbergOp x (vs.intVacuum V))))
  have h_term (x : n' × n → 𝔸f (P.E s)) : ‖σ (J x)‖ ≤ C * A := by
    let k : Gf (P.E s) (n' × n) := (G.onHom p).2
    obtain ⟨ζ, hζ, h_fin⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (k.val.val *ᵥ x)
    have h_move : W (V.finHeisenbergOp x (vs.intVacuum V)) =
        (pairChar a b p * ζ) • V.ϱ (finVec (k.val.val *ᵥ x)) (V.ω (1, k) (vs.intVacuum V)) := by
      rw [hW, pairWeil_apply, hp, G.onHom_fin, omega_finHeisenbergOp, h_fin, mul_smul]
      rfl
    have h_unit : ‖σ (pairChar a b p * ζ)‖ = 1 := by
      rw [map_mul, norm_mul, P.norm_map_pairChar σ g h, one_mul]
      exact (MonoidHom.isOfFinOrder (σ : ℂ →* ℂ) hζ).norm_eq_one
    dsimp only [J]
    rw [h_move, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, h_unit, one_mul]
    exact P.norm_jet_translate_le vs setup V σ hT hQ _ k
  calc _ = ‖∑ x ∈ r.support, σ (r x) * σ (J x)‖ := by
        simp only [J, map_sum, map_smul, smul_eq_mul, map_mul]
    _ ≤ ∑ x ∈ r.support, ‖σ (r x)‖ * (C * A) :=
        norm_sum_le_of_le _ fun x _ ↦ by grw [norm_mul, h_term]
    _ ≤ B * (C * A) := by grw [← sum_mul, h_size σ]
    _ = P.jetSizeBound s n n' B L w * A := by rw [jetSizeBound_eq, mul_assoc B]

/-- Per-place version of `sqrt_prod_pow_le_exp` with per-place parameters `u : Φ → ℝ` and
`R : Φ → ℝ`. -/
lemma sqrt_prod_pow_le_exp {Φ : Type*} [Fintype Φ] (I : Finset ℕ) (ρ : Φ → ℕ → NNReal)
    (l : Φ × ℕ → ℕ) {L : ℕ+} {u R : Φ → ℝ} (hR : ∀ τ : Φ, 0 ≤ R τ)
    (h_sum : ∀ τ : Φ, ∑ i ∈ I, (ρ τ i : ℝ) ≤ exp (u τ) * (2 * (L : ℝ) + 2) * R τ) :
    √(∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i)) ≤
      exp ((∑ τ : Φ, ∑ i ∈ I,
          (l (τ, i) / (L : ℝ) + log (l (τ, i)).factorial + l (τ, i) * u τ)) / 2 +
        (L : ℝ) * ∑ τ : Φ, R τ) := by
  let S : Φ → ℝ := fun τ ↦ ∑ i ∈ I, (ρ τ i : ℝ)
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 L.pos
  have h_tail (τ : Φ) : S τ / exp (u τ + (L : ℝ)⁻¹) ≤ 2 * ((L : ℝ) * R τ) :=
    calc S τ / exp (u τ + (L : ℝ)⁻¹)
        ≤ exp (u τ) * (2 * (L : ℝ) + 2) * R τ / (exp (u τ) * ((L : ℝ)⁻¹ + 1)) := by
          have := hR τ
          rw [exp_add]
          grw [← add_one_le_exp (L : ℝ)⁻¹]
          gcongr
          exact h_sum τ
      _ = 2 * ((L : ℝ) * R τ) := by field
  have h_tail_sum : (∑ τ : Φ, S τ / exp (u τ + (L : ℝ)⁻¹)) ≤ 2 * ((L : ℝ) * ∑ τ : Φ, R τ) := by
    calc (∑ τ : Φ, S τ / exp (u τ + (L : ℝ)⁻¹))
        ≤ ∑ τ : Φ, 2 * ((L : ℝ) * R τ) := Finset.sum_le_sum fun τ _ ↦ h_tail τ
      _ = 2 * ((L : ℝ) * ∑ τ : Φ, R τ) := by simp [← Finset.mul_sum]
  set w : ℝ := ∑ τ : Φ, ∑ i ∈ I,
    (l (τ, i) / (L : ℝ) + log (l (τ, i)).factorial + l (τ, i) * u τ) with hw
  have h_prod : ∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i) ≤
      exp (w + ∑ τ : Φ, S τ / exp (u τ + (L : ℝ)⁻¹)) :=
    calc _ ≤ ∏ τ : Φ, ∏ i ∈ I,
            exp (log (l (τ, i)).factorial + l (τ, i) * (u τ + (L : ℝ)⁻¹) +
              ρ τ i / exp (u τ + (L : ℝ)⁻¹)) := by
          gcongr with τ _ i _
          exact pow_le_exp_log_factorial_add _ _ _
      _ = exp (w + ∑ τ : Φ, S τ / exp (u τ + (L : ℝ)⁻¹)) := by
          simp only [hw, S, ← exp_sum, sum_div, ← sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  grw [h_prod, h_tail_sum, ← exp_half, add_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- Per-place Schur growth exponent `∑ (l / L + log l! + l * u τ) / 2` in the growth bound for
Schur matrices with per-place parameter `u : Φ → ℝ`. -/
noncomputable def schurGrowthExponentVec (n n' : Type) [Fintype n] [Fintype n'] {Φ : Type}
    [Fintype Φ] (κ : Φ → ℕ → ℕ) (L : ℕ) (u : Φ → ℝ) : ℝ :=
  (∑ τ : Φ, ∑ i ∈ range (card n),
    (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) / L +
      log (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i)).factorial +
      diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) * u τ)) / 2

/-- Constant-parameter Schur growth exponent specialization of `schurGrowthExponentVec`. -/
noncomputable abbrev schurGrowthExponent (n n' : Type) [Fintype n] [Fintype n'] {Φ : Type}
    [Fintype Φ] (κ : Φ → ℕ → ℕ) (L : ℕ) (u : ℝ) : ℝ :=
  schurGrowthExponentVec n n' κ L (fun _ ↦ u)

/-- Per-place growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a
lift weight `κ`. -/
lemma Parameters.hasConjugateGrowth_schurCoeffPoly {κ : P.Φ s → ℕ → ℕ} {eb e : P.Φ s → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) {σ : ℂ ≃+* ℂ} {y : WeylIndex n' κ → ℂ}
    (hy : ∀ η : WeylIndex n' κ → ℂ, ‖σ (y ⬝ᵥ η)‖ ≤ √(weylNormSq (σ ∘ η)))
    (ξ : WeylIndex n κ → ℂ) (L : ℕ+) (u : P.Φ s → ℝ) :
    HasConjugateGrowthVec σ (schurCoeffPoly y ξ) (fun τ ↦ exp (u τ)) L
      (schurGrowthExponentVec n n' κ L u) √(weylNormSq (σ ∘ ξ)) := by
  intro z R hR hz
  have h_fits : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ := hκ.1
  set l : P.Φ s × ℕ →₀ ℕ := diagramWeight (rankAt fun _ : P.Φ s ↦ n') κ
  let Z : P.Φ s → Matrix n' n ℂ := fun τ ↦ of fun j i ↦ z (τ, j, i)
  obtain ⟨ρ, h_row, h_op⟩ : ∃ ρ : P.Φ s → ℕ → NNReal,
      (∀ τ : P.Φ s, ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ ∑ j : n', ∑ i : n, ‖σ (z (τ, j, i))‖ ^ 2) ∧
      ∀ η : WeylIndex n κ → ℂ, weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ η) ≤
        (∏ τ : P.Φ s, ∏ i ∈ range (card n), (ρ τ i : ℝ) ^ l (τ, i)) * weylNormSq η := by
    simpa [Z] using weylNormSq_schur_le h_fits fun τ ↦ (Z τ).map σ
  have h_sum (τ : P.Φ s) :
      ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ exp (u τ) * (2 * (L : ℝ) + 2) * R τ :=
    (h_row τ).trans (by simpa [sum_prod_type] using hz τ)
  have h_map : σ ∘ (schur κ Z *ᵥ ξ) = schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ) := by
    rw [schur_map h_fits]
    exact funext ((σ : ℂ →+* ℂ).map_mulVec _ ξ)
  calc ‖σ (eval z (schurCoeffPoly y ξ))‖
    _ ≤ √(weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ))) := by
        grw [eval_schurCoeffPoly hκ, hy, h_map]
    _ ≤ √(weylNormSq (σ ∘ ξ)) *
          exp (schurGrowthExponentVec n n' κ L u + L * ∑ τ : P.Φ s, R τ) := by
        grw [h_op, sqrt_mul (by positivity),
          sqrt_prod_pow_le_exp _ ρ l hR h_sum, mul_comm, schurGrowthExponentVec]

/-- Full-`Aut(ℂ)` size bound for per-place Schur jets of a `pairWeil`-translated vacuum
combination at scale `fun τ ↦ c τ * vs.jetScale τ`, for ANY `σ : ℂ ≃+* ℂ`. -/
lemma Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    (vs : ThetaScale (P.E s)) (setup : JetVacuumSetup P s vs)
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombinationOf vs ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : P.Φ s → ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n') (L : ℕ+)
    {κ : P.Φ s → ℕ → ℕ} {e : P.Φ s → ℤ} (hκ : IsLiftWeight n n' κ eb e) (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (jetSeriesVec ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))
          (fun τ ↦ c τ * vs.jetScale τ)
          (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)) *ᵥ ξ))) ≤
      P.jetSizeBound s n n' B L (schurGrowthExponentVec n n' κ L
          (fun τ ↦ log (‖σ (c τ)‖ ^ 2 / setup.Ω_fin (New.restrictTo setup.k_Ω σ) τ))) *
        √(weylNormSq (σ ∘ ξ)) := by
  refine sqrt_weylNormSq_le_of_dual σ fun y hy ↦ ?_
  rw [dotProduct_schurJet_mulVec]
  exact P.norm_jet_le_of_isVacuumCombination vs setup hf g h (sqrt_nonneg _)
    (fun _ ↦ le_exp_log _) (P.hasConjugateGrowth_schurCoeffPoly hκ hy ξ L _)

end New.Tower
