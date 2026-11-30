module

public import New.Derivatives.Vacuum.TowerTightFrames
public import New.Derivatives.Vacuum.TowerShortVectors
public import New.Derivatives.Vacuum.IntegralVacuum
import Lib.Weil.Construction.FourierInversion

/-!
# Tower integral vacuum, nonvanishing `V.θ F ≠ 0`, `[M'':ℚ]` degree bound, and `IsJetConjugateVec`

This module extends `New.Derivatives.Vacuum.IntegralVacuum` to CM towers `E / L` (`[L : ℚ] = 2g`),
generalizing the construction over `ℚ` as follows:

1. **Nonvanishing normalization (`exists_smul_vacElem_eq_sum_of_theta_ne_zero`):** relaxes `V.θ F = 1` to
   `V.θ F ≠ 0` so no global division by `s₀(0)` is required (avoiding Goren–Lauter vanishing).
2. **Tower degree bound (`sq_eTF_pow_card_infinitePlace_le`):** replaces `f ≤ q₁` by
   `f ≤ degM'' * q₁`, giving `(e_TF ^ 2) ^ f ≤ exp (2 * degM'' * c₁ * q₁ ^ 2)`.
3. **Over `𝓞 L` (`integralAfterOL`, `standardDataOL`):** replaces `𝓞 P.K` by `𝓞 L`.
4. **Full `Aut(ℂ)` archimedean vacuum bound (`exists_mul_vacElem_integral_bounded_autC`):**
   proves `‖σ ((c • V.vacElem) (finVec y))‖ ≤ N ^ (f * |n|) * M_θ` for **EVERY `σ : ℂ ≃+* ℂ`**
   (dropping `Gal(ℂ/K)` and `exists_algEquiv_norm_eq` completely!).
5. **Two-space per-place jet conjugation (`IsJetConjugateVec`, `IsJetConjugateVec.map_constantCoeff`,
   `IsJetConjugateVec.of_prod_subst`, `isJetConjugateVec_of_dense_rational`):**
   explicitly supports two distinct `(CMType E, WeilData E)` instances `(cm₁, wd₁)` and
   `(cm₂, wd₂)` on the same field `E` with per-place scales `a₁, a₂ : InfinitePlace E → ℂ`,
   for `CharacterLift.lean`.

## Relation to the literature

Extends `New.Derivatives.Vacuum.IntegralVacuum` to arbitrary-degree CM towers `E / L`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open NumberField Complex Finset Submodule MvPowerSeries Fintype Real
open scoped ComplexConjugate Pointwise

/-! ## Section 1: Nonvanishing `V.θ F ≠ 0`, polymorphic span, and `f ≤ degM'' * q₁` -/

section CatchC2AndC3

/-- **Generalized Fourier-inversion vacuum extraction:**
Generalized Fourier-inversion vacuum extraction requiring ONLY `V.θ F ≠ 0` (NOT `V.θ F = 1`!).
If `δ ∈ Ô E`, `δ * star δ = N ≠ 0`, `entireTheta F` is a theta function for
`star δ • idealLattice E n`, and `V.θ F ≠ 0`, then some nonzero multiple `c • V.vacElem` is a sum
of `N ^ card (InfinitePlace E × n)` translates `V.finHeisenbergOp (a j) (V.ϱ (finVec b) F)`. -/
lemma exists_smul_vacElem_eq_sum_of_theta_ne_zero {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd] {δ : E} {N : ℕ}
    (hδ : algebraMap E (𝔸f E) δ ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {F : 𝒮 V}
    (hF : IsThetaFunction (star δ • idealLattice E n) (Space.entireTheta F)) (hθ : V.θ F ≠ 0) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f E) (b : n → 𝔸f E),
      card Γ = N ^ card (InfinitePlace E × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by
  obtain ⟨Y, Γ, _, _, y, γ, c, -, -, h_card, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients hδ hN_ne hN hF
  obtain ⟨i, hi⟩ : ∃ i : Y, c i ≠ 0 := by
    by_contra! h_zero
    have h0 := (congrArg V.θ h_inversion).symm
    simp only [h_zero, zero_smul, Finset.sum_const_zero, map_zero, map_smul, smul_eq_mul,
      mul_eq_zero] at h0
    rcases h0 with hpow | hF0
    · exact pow_ne_zero _ (Nat.cast_ne_zero.2 hN_ne) hpow
    · exact hθ hF0
  exact ⟨c i, hi, Γ, inferInstance, _, _, h_card, h_average i⟩

/-- Polymorphic version of `finitePart_le_span_translates` for any CM field `E`:
if `c • V.vacElem` (`c ≠ 0`) is a finite sum of translates of `F`, then `V.finitePart` is contained
in the span of the finite translates `V.ϱ (finVec x) F`. -/
lemma finitePart_le_span_translates {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} {F : 𝒮 V} {c : ℂ}
    (hc_ne : c ≠ 0) {Γ : Type} [Fintype Γ] {a : Γ → n → 𝔸f E} {b : n → 𝔸f E}
    (hc : c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F)) :
    V.finitePart ≤ Submodule.span ℂ (Set.range fun x : n → 𝔸f E ↦ V.ϱ (finVec x) F) := by
  rw [Space.finitePart, Submodule.span_le, Set.range_subset_iff]
  intro z
  rw [(eq_inv_smul_iff₀ hc_ne).2 hc, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  simp only [Space.finHeisenbergOp, _root_.smul_apply, map_smul, Space.rho_finVec_rho_finVec,
    smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

/-- **Tower degree vacuum bound:**
When `card (InfinitePlace E) ≤ degM'' * q₁` (generalizing `f ≤ q₁` to `[M'':ℚ] > 1`)
and `(eTF : ℝ) ≤ Real.exp (c₁ * q₁)`, we have
`((eTF : ℝ) ^ 2) ^ card (InfinitePlace E) ≤ Real.exp (2 * degM'' * c₁ * q₁ ^ 2)`. -/
lemma sq_eTF_pow_card_infinitePlace_le {E : Type} [Field E] [NumberField E]
    {eTF degM'' q₁ : ℕ} {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hf : Fintype.card (InfinitePlace E) ≤ degM'' * q₁)
    (heTF : (eTF : ℝ) ≤ Real.exp (c₁ * (q₁ : ℝ))) :
    ((eTF : ℝ) ^ 2) ^ Fintype.card (InfinitePlace E) ≤
      Real.exp (2 * (degM'' : ℝ) * c₁ * (q₁ : ℝ) ^ 2) := by
  have h1 : ((eTF : ℝ) ^ 2) ^ Fintype.card (InfinitePlace E) ≤
      (Real.exp (c₁ * (q₁ : ℝ)) ^ 2) ^ Fintype.card (InfinitePlace E) :=
    pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) heTF 2) _
  have h2 : (Real.exp (c₁ * (q₁ : ℝ)) ^ 2) ^ Fintype.card (InfinitePlace E) =
      Real.exp ((2 * (Fintype.card (InfinitePlace E) : ℝ)) * (c₁ * (q₁ : ℝ))) := by
    rw [← pow_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hf_real : (Fintype.card (InfinitePlace E) : ℝ) ≤ (degM'' : ℝ) * (q₁ : ℝ) := by
    exact_mod_cast hf
  have h_exp : (2 * (Fintype.card (InfinitePlace E) : ℝ)) * (c₁ * (q₁ : ℝ)) ≤
      2 * (degM'' : ℝ) * c₁ * (q₁ : ℝ) ^ 2 := by
    have hnn : 0 ≤ 2 * (c₁ * (q₁ : ℝ)) := by positivity
    calc (2 * (Fintype.card (InfinitePlace E) : ℝ)) * (c₁ * (q₁ : ℝ))
        = (Fintype.card (InfinitePlace E) : ℝ) * (2 * (c₁ * (q₁ : ℝ))) := by ring
      _ ≤ ((degM'' : ℝ) * (q₁ : ℝ)) * (2 * (c₁ * (q₁ : ℝ))) :=
          mul_le_mul_of_nonneg_right hf_real hnn
      _ = 2 * (degM'' : ℝ) * c₁ * (q₁ : ℝ) ^ 2 := by ring
  exact h1.trans (h2.le.trans (Real.exp_le_exp.2 h_exp))

/-- Specialization of `sq_eTF_pow_card_infinitePlace_le` for `eTF = q₁` (`c₁ = 1`, since `q₁ ≤ exp q₁`). -/
lemma sq_q₁_pow_card_infinitePlace_le {E : Type} [Field E] [NumberField E]
    {degM'' q₁ : ℕ} (hf : Fintype.card (InfinitePlace E) ≤ degM'' * q₁) :
    ((q₁ : ℝ) ^ 2) ^ Fintype.card (InfinitePlace E) ≤
      Real.exp (2 * (degM'' : ℝ) * (q₁ : ℝ) ^ 2) := by
  have hle : (q₁ : ℝ) ≤ Real.exp (1 * (q₁ : ℝ)) := by
    rw [one_mul]
    linarith [Real.add_one_le_exp (q₁ : ℝ)]
  simpa using sq_eTF_pow_card_infinitePlace_le (E := E) (c₁ := 1) zero_le_one hf hle

end CatchC2AndC3

/-! ## Section 2: `integralAfterOL`, `standardDataOL`, and full-`Aut(ℂ)` bounded integral vacuum -/

section IntegralVacuumOL

variable {L E n : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [CMType E] [WeilData E] [Algebra L E]
  [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- Finite adelic vectors `y : n → 𝔸f E` such that `(δ : 𝓞 L) * y i` is integral at every finite
place `w ∈ S` (generalizing `integralAfter` from `𝓞 P.K` to `𝓞 L`). -/
def integralAfterOL (δ : 𝓞 L) (S : Set (FinPlace E)) : Set (n → 𝔸f E) :=
  {y : n → 𝔸f E | ∀ (i : n) (w : FinPlace E), w ∈ S →
    Valued.v ((algebraMap E (𝔸f E) (algebraMap L E (δ : L)) * y i) w) ≤ 1}

/-- The subspace of `𝒮 V` spanned by finite Heisenberg translates `V.finHeisenbergOp y V.vacElem`
with `y ∈ integralAfterOL δ S`. -/
def standardDataOL (V : Space E n ε) (δ : 𝓞 L) (S : Set (FinPlace E)) : Submodule ℂ (𝒮 V) :=
  Submodule.span ℂ ((fun y ↦ V.finHeisenbergOp y V.vacElem) '' integralAfterOL δ S)

omit [NumberField L] [IsCMField L] in
/-- Every `f ∈ standardDataOL V δ S` lies in `V.finitePart`. -/
lemma standardDataOL_le_finitePart (V : Space E n ε) (δ : 𝓞 L) (S : Set (FinPlace E)) :
    standardDataOL V δ S ≤ V.finitePart := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, -, rfl⟩
  exact Space.finHeisenbergOp_mem_finitePart y Space.vacElem_mem_finitePart

/-- **Full-`Aut(ℂ)` bounded integral vacuum extraction:**
Given a standard space `V` and a vector `F` with:
- `V.θ F ≠ 0` (no `V.θ F = 1` assumption),
- `IsThetaFunction (star (algebraMap L E δ) • idealLattice E n) (Space.entireTheta F)` with
  `δ : 𝓞 L` and `δ * star δ = N ≠ 0`,
- `p`-adic integrality `∀ p [Fact p.Prime] [PadicPlace p] y, ‖ιₚ (F (finVec y))‖ ≤ 1`,
- full-`Aut(ℂ)` archimedean bound `∀ σ : ℂ ≃+* ℂ, ∀ y, ‖σ (F (finVec y))‖ ≤ M_θ`
  (NO `Gal(ℂ/K)`, NO `exists_algEquiv_norm_eq`!),

there exists `c ≠ 0` such that `c • V.vacElem` satisfies:
1. `∀ p [Fact p.Prime] [PadicPlace p] y, ‖ιₚ ((c • V.vacElem) (finVec y))‖ ≤ 1`,
2. `∀ σ : ℂ ≃+* ℂ, ∀ y, ‖σ ((c • V.vacElem) (finVec y))‖ ≤ (N : ℝ) ^ card (InfinitePlace E × n) * M_θ`,
3. `V.finitePart ≤ Submodule.span ℂ (Set.range fun y ↦ V.ϱ (finVec y) F)`. -/
theorem exists_mul_vacElem_integral_bounded_autC {V : Space E n ε} [V.IsStd]
    {δ : 𝓞 L} {N : ℕ} (hN_ne : N ≠ 0) (hN : δ * star δ = (N : 𝓞 L))
    {F : 𝒮 V} (hF_theta : V.θ F ≠ 0)
    (hF_isTheta : IsThetaFunction (star (algebraMap L E (δ : L)) • idealLattice E n)
      (Space.entireTheta F))
    (hF_padic : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f E), ‖ιₚ (F (finVec y))‖ ≤ 1)
    {M_θ : ℝ}
    (hF_arch : ∀ (σ : ℂ ≃+* ℂ) (y : n → 𝔸f E), ‖σ (F (finVec y))‖ ≤ M_θ) :
    ∃ c ≠ (0 : ℂ),
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f E),
        ‖ιₚ ((c • V.vacElem) (finVec y))‖ ≤ 1) ∧
      (∀ (σ : ℂ ≃+* ℂ) (y : n → 𝔸f E),
        ‖σ ((c • V.vacElem) (finVec y))‖ ≤ (N : ℝ) ^ card (InfinitePlace E × n) * M_θ) ∧
      V.finitePart ≤ Submodule.span ℂ (Set.range fun y : n → 𝔸f E ↦ V.ϱ (finVec y) F) := by
  have hδ_int : algebraMap E (𝔸f E) (algebraMap L E (δ : L)) ∈ Ô E :=
    algebraMap_mem_Ô.2 (δ.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ L E))
  have hN_E : algebraMap L E (δ : L) * star (algebraMap L E (δ : L)) = (N : E) := by
    have hL : (δ : L) * star (δ : L) = (N : L) := by
      have := congrArg (algebraMap (𝓞 L) L) hN
      simpa only [map_mul, map_natCast, ← coe_star_ringOfIntegers] using this
    rw [← map_star_CM, ← map_mul, hL, map_natCast]
  obtain ⟨c, hc_ne, Γ, _, a, b, h_card, hc_sum⟩ :=
    exists_smul_vacElem_eq_sum_of_theta_ne_zero hδ_int hN_ne hN_E hF_isTheta hF_theta
  refine ⟨c, hc_ne, ?_, ?_, finitePart_le_span_translates hc_ne hc_sum⟩
  · intro p _ _ y
    rw [V.smul_apply]
    exact V.norm_mul_vacElem_le_one_of_eq_sum (hF_padic p) hc_sum y
  · intro σ x
    calc ‖σ ((c • V.vacElem) (finVec x))‖
        ≤ ∑ k : Γ, ‖σ (F (finVec (x + (a k + b))))‖ := by
          rw [hc_sum, ← Space.theta_rho]
          simp only [map_sum, Space.theta_rho]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦
            V.norm_map_finHeisenbergOp_rho_finVec_apply σ (a k) b x F)
      _ ≤ ∑ _k : Γ, M_θ := Finset.sum_le_sum fun k _ ↦ hF_arch σ _
      _ = (card Γ : ℝ) * M_θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (N : ℝ) ^ card (InfinitePlace E × n) * M_θ := by rw [h_card, Nat.cast_pow]

end IntegralVacuumOL

/-! ## Section 3: Cross-space per-place jet conjugation (`IsJetConjugateVec`) -/

section CrossSpaceJetConjugate

variable {E n : Type} [Field E] [Fintype n] [DecidableEq n]

/-- **Two-space per-place jet conjugation:**
Given TWO possibly distinct CM-type / Weil-data instances `(cm₁, wd₁)` and `(cm₂, wd₂)` on the same
CM field `E`, and corresponding spaces `V₁` and `V₂`, the per-place scaled Taylor series
`jetSeriesVec V₁ a₁ f₁` maps under `σ : ℂ →+* ℂ` to `jetSeriesVec V₂ a₂ f₂` with infinite places
permuted by `e`. -/
def IsJetConjugateVec {cm₁ : CMType E} (wd₁ : @WeilData E _ cm₁)
    {cm₂ : CMType E} (wd₂ : @WeilData E _ cm₂) {ε : n → ℤˣ}
    {V₁ : @Space E _ cm₁ n _ _ ε} {V₂ : @Space E _ cm₂ n _ _ ε}
    (σ : ℂ →+* ℂ) (e : Equiv.Perm (InfinitePlace E))
    (a₁ a₂ : InfinitePlace E → ℂ)
    (f₁ : @𝒮 E _ cm₁ wd₁ n _ _ ε V₁) (f₂ : @𝒮 E _ cm₂ wd₂ n _ _ ε V₂) : Prop :=
  (@jetSeriesVec E n _ cm₁ wd₁ _ _ _ V₁ a₁ f₁).map σ =
    (@jetSeriesVec E n _ cm₂ wd₂ _ _ _ V₂ a₂ f₂).rename (Prod.map e.symm id)

/-- Constant-term corollary of `IsJetConjugateVec`:
`σ (V₁.θ (V₁.projReal f₁)) = V₂.θ (V₂.projReal f₂)`. -/
lemma IsJetConjugateVec.map_constantCoeff {cm₁ : CMType E} {wd₁ : @WeilData E _ cm₁}
    {cm₂ : CMType E} {wd₂ : @WeilData E _ cm₂} {ε : n → ℤˣ}
    {V₁ : @Space E _ cm₁ n _ _ ε} {V₂ : @Space E _ cm₂ n _ _ ε}
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (InfinitePlace E)}
    {a₁ a₂ : InfinitePlace E → ℂ}
    {f₁ : @𝒮 E _ cm₁ wd₁ n _ _ ε V₁} {f₂ : @𝒮 E _ cm₂ wd₂ n _ _ ε V₂}
    (h : IsJetConjugateVec wd₁ wd₂ σ e a₁ a₂ f₁ f₂) :
    σ (@Space.θ E _ cm₁ wd₁ n _ _ ε V₁ (@Space.projReal E _ cm₁ wd₁ n _ _ ε V₁ f₁)) =
      @Space.θ E _ cm₂ wd₂ n _ _ ε V₂ (@Space.projReal E _ cm₂ wd₂ n _ _ ε V₂ f₂) := by
  have hc := congrArg MvPowerSeries.constantCoeff h
  rw [MvPowerSeries.constantCoeff_map, @constantCoeff_jetSeriesVec E n _ cm₁ wd₁ _ _ _ V₁,
    MvPowerSeries.constantCoeff_rename, @constantCoeff_jetSeriesVec E n _ cm₂ wd₂ _ _ _ V₂] at hc
  exact hc

/-- **Factor-by-factor cross-space jet conjugation:**
If `jetSeriesVec V₁ a₁ f₁ = ∏ i, (T₁ i).subst (fun φ ↦ linearSeries (c₁ i φ))` and
`jetSeriesVec V₂ a₂ f₂ = ∏ i, (T₂ i).subst (fun φ ↦ linearSeries (c₂ i φ))`, where `σ` maps each
`T₁ i` to `T₂ i` and maps `c₁ i φ (τ, k)` to `c₂ i φ (e τ, k)`, then
`IsJetConjugateVec wd₁ wd₂ σ e a₁ a₂ f₁ f₂`. -/
lemma IsJetConjugateVec.of_prod_subst {cm₁ : CMType E} {wd₁ : @WeilData E _ cm₁}
    {cm₂ : CMType E} {wd₂ : @WeilData E _ cm₂} {ε : n → ℤˣ}
    {V₁ : @Space E _ cm₁ n _ _ ε} {V₂ : @Space E _ cm₂ n _ _ ε}
    {I Φ_L : Type} [Fintype I] [Fintype Φ_L]
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (InfinitePlace E)}
    {a₁ a₂ : InfinitePlace E → ℂ}
    {f₁ : @𝒮 E _ cm₁ wd₁ n _ _ ε V₁} {f₂ : @𝒮 E _ cm₂ wd₂ n _ _ ε V₂}
    {T₁ T₂ : I → MvPowerSeries Φ_L ℂ}
    {c₁ c₂ : I → Φ_L → InfinitePlace E × n → ℂ}
    (hf₁ : @jetSeriesVec E n _ cm₁ wd₁ _ _ _ V₁ a₁ f₁ =
      ∏ i : I, (T₁ i).subst (fun φ ↦ linearSeries (c₁ i φ)))
    (hf₂ : @jetSeriesVec E n _ cm₂ wd₂ _ _ _ V₂ a₂ f₂ =
      ∏ i : I, (T₂ i).subst (fun φ ↦ linearSeries (c₂ i φ)))
    (hT : ∀ i : I, (T₁ i).map σ = T₂ i)
    (hc : ∀ (i : I) (φ : Φ_L) (p : InfinitePlace E × n),
      σ (c₁ i φ p) = c₂ i φ (e p.1, p.2)) :
    IsJetConjugateVec wd₁ wd₂ σ e a₁ a₂ f₁ f₂ := by
  rw [IsJetConjugateVec, hf₁, hf₂, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs₁ : MvPowerSeries.HasSubst (fun φ : Φ_L ↦ linearSeries (c₁ i φ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _
  have hs₂ : MvPowerSeries.HasSubst (fun φ : Φ_L ↦ linearSeries (c₂ i φ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _
  have hs_ren : MvPowerSeries.HasSubst
      ((MvPowerSeries.X : InfinitePlace E × n → MvPowerSeries (InfinitePlace E × n) ℂ) ∘
        Prod.map e.symm id) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X _
  rw [MvPowerSeries.map_subst hs₁, hT i, MvPowerSeries.rename_eq_subst,
    MvPowerSeries.subst_comp_subst_apply hs₂ hs_ren]
  congr 1
  funext φ
  have hlin_map : (linearSeries (c₁ i φ)).map σ =
      (linearSeries (c₂ i φ)).rename (Prod.map e.symm id) := by
    simp only [linearSeries, map_sum, MvPowerSeries.smul_eq_C_mul, map_mul,
      MvPowerSeries.map_C, MvPowerSeries.map_X, MvPowerSeries.rename_C, MvPowerSeries.rename_X]
    refine Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl n)) _ _ fun ⟨τ, k⟩ ↦ ?_
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply, id_eq, hc i φ (τ, k)]
  rw [← MvPowerSeries.rename_eq_subst]
  exact hlin_map

/-- **Density lifting of `IsJetConjugateVec` from rational translates to all `y : n → 𝔸f E`:**
Because `ϱ (finVec y) F` and `ϱ (finVec (B • y)) F'` are locally constant in `y` and rational
points `finiteImage γ` are dense, `IsJetConjugateVec` on rational translates lifts immediately
to EVERY `y : n → 𝔸f E`. -/
lemma isJetConjugateVec_of_dense_rational {cm₁ : CMType E} {wd₁ : @WeilData E _ cm₁}
    {cm₂ : CMType E} {wd₂ : @WeilData E _ cm₂} {ε : n → ℤˣ}
    {V₁ : @Space E _ cm₁ n _ _ ε} {V₂ : @Space E _ cm₂ n _ _ ε}
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (InfinitePlace E)}
    {a₁ a₂ : InfinitePlace E → ℂ} {B : 𝔸f E}
    {F₁ : @𝒮 E _ cm₁ wd₁ n _ _ ε V₁} (hF₁ : F₁ ∈ @Space.finitePart E _ cm₁ wd₁ n _ _ ε V₁)
    {F₂ : @𝒮 E _ cm₂ wd₂ n _ _ ε V₂} (hF₂ : F₂ ∈ @Space.finitePart E _ cm₂ wd₂ n _ _ ε V₂)
    (h_rat : ∀ γ : n → E,
      IsJetConjugateVec wd₁ wd₂ σ e a₁ a₂
        (@Space.ϱ E _ cm₁ wd₁ n _ _ ε V₁ (@finVec E _ cm₁ wd₁ n (@finiteImage E n _ cm₁ wd₁ γ)) F₁)
        (@Space.ϱ E _ cm₂ wd₂ n _ _ ε V₂ (@finVec E _ cm₂ wd₂ n (B • @finiteImage E n _ cm₁ wd₁ γ)) F₂))
    (y : n → 𝔸f E) :
    IsJetConjugateVec wd₁ wd₂ σ e a₁ a₂
      (@Space.ϱ E _ cm₁ wd₁ n _ _ ε V₁ (@finVec E _ cm₁ wd₁ n y) F₁)
      (@Space.ϱ E _ cm₂ wd₂ n _ _ ε V₂ (@finVec E _ cm₂ wd₂ n (B • y)) F₂) := by
  have h_lc : IsLocallyConstant (fun z : n → 𝔸f E ↦
      (@Space.ϱ E _ cm₁ wd₁ n _ _ ε V₁ (@finVec E _ cm₁ wd₁ n z) F₁,
       @Space.ϱ E _ cm₂ wd₂ n _ _ ε V₂ (@finVec E _ cm₂ wd₂ n (B • z)) F₂)) :=
    (@Space.isLocallyConstant_rho_finVec E _ cm₁ wd₁ n _ _ ε V₁ F₁ hF₁).prodMk
      ((@Space.isLocallyConstant_rho_finVec E _ cm₂ wd₂ n _ _ ε V₂ F₂ hF₂).comp_continuous
        (continuous_const_smul B))
  exact (@denseRange_finiteImage E n _ cm₁ wd₁).induction_on y
    ⟨h_lc {f | ¬IsJetConjugateVec wd₁ wd₂ σ e a₁ a₂ f.1 f.2}⟩ h_rat

end CrossSpaceJetConjugate

end New.Tower

end
