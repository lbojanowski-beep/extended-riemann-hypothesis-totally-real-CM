module

public import Lib.BrumerStark.Annihilator
public import New.Analytic.Defs

/-!
# Analytic–Geometric Interfaces for the CM Tower

Decoupling interfaces between the analytic reduction, the geometric upper bound, and the
2-adic Brumer–Stark inputs.

## Main definitions

* `New.Tower.ScaleDatum`: numeric shadow of tower admissible data at integer scale `x`.
* `New.Tower.MainInequalityAnalytic`: analytic form of the main inequality packaged with scale
  existence.
* `New.Tower.OSB`: one-sided bound `R(x) ≤ A x ^ (β₀ - 1 + ε)` for every `ε > 0`.
* `New.Tower.MainInequalityFamily`: family-level main inequality interface.
* `New.Tower.BS2Family`: 2-adic Brumer–Stark annihilation hypothesis on cyclotomic CM 2-towers.
* `New.Tower.ContinuationPackage`: analytic-continuation and constant-identification inputs.
* `New.Tower.TwistFEPackage`: functional-equation and vertical-strip inputs.

-/

@[expose] public section

open NumberField Filter Complex

namespace New.Tower

/-! ### Core numeric interface (`ScaleDatum`, `MainInequalityAnalytic`, `OSB`, `MainInequalityFamily`) -/

/-- An admissible scale datum at `x` (the numeric shadow of tower admissible data):
scales `x, x₁, b`, rank `m`, fibre sizes `nA = #Φ_a`, `nB = #Φ_b`, CM half-degree `f`. -/
structure ScaleDatum (degM'' : ℕ) (constantBound : ℝ) where
  x : ℕ
  x₁ : ℕ
  b : ℕ
  m : ℕ
  nA : ℕ
  nB : ℕ
  f : ℕ
  loglog_b : 10 ^ 12 * constantBound ≤ Real.log (Real.log b)
  logb_pow_le : Real.log b ^ 100 ≤ x
  x_pow_le : (x : ℝ) ^ (10 ^ 6 : ℕ) ≤ x₁
  x₁_pow_le : (x₁ : ℝ) ^ (10 ^ 6 : ℕ) ≤ b
  m_mem : (m : ℝ) ∈ Set.Icc (Real.sqrt x) (2 * Real.sqrt x)
  nB_pos : 0 < nB
  nA_le : (nA : ℝ) ≤ nB * Real.log b
  f_eq : f = degM'' * nA

/-- The main inequality (`New.Tower.MainInequalityAnalytic`) in analytic form for remainder
functions `R` (= `R_{M'',δ}`) and `Roff`, packaged with the existence of admissible scales at
every large `x`. -/
def MainInequalityAnalytic (degM'' : ℕ) (constantBound : ℝ) (R Roff : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∀ᶠ x : ℕ in Filter.atTop,
    ∃ D : ScaleDatum degM'' constantBound, D.x = x ∧
      Real.log D.b ≤ 2 * (x : ℝ) ^ ε ∧ (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧
      (x : ℝ) ^ (ε / 12) ≤ Real.log D.x₁ ∧
      (D.m : ℝ) * (x * D.b) *
          ((D.nB : ℝ) * (R D.x - R D.x₁) / degM'' + D.nA * Roff D.x₁) ≤
        D.f * (x * D.b) * Real.log D.b ^ 5

/-- One-sided bound `OSB(R, β₀)`: for every `ε > 0`, eventually `R(x) ≤ A x ^ (β₀ - 1 + ε)`. -/
def OSB (R : ℝ → ℝ) (β₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ x : ℝ in Filter.atTop, R x ≤ A * x ^ (β₀ - 1 + ε)

/-- Family-level main-inequality interface (`New.Tower.MainInequalityAnalytic`) connecting the
geometric upper bound to the analytic reduction. -/
def MainInequalityFamily : Prop :=
  ∀ (F M' : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field M'] [NumberField M'] [Algebra F M'] [IsAbelianGalois F M'],
    (NumberField.IsTotallyReal M' ∨ NumberField.IsCMField M') →
    ∃ q₀ : ℕ, ∃ hq₀ : WACond F q₀,
      haveI : NeZero q₀ := ⟨hq₀.1.ne'⟩
      haveI : NumberField (CyclotomicField q₀ M') := numberField_cyclotomic M' q₀
      ∀ δ ∈ FamilyD F M' q₀, ∃ C : ℝ,
        MainInequalityAnalytic (degM'' F M' q₀) C (Rhit F (CyclotomicField q₀ M') δ) (Roff F δ)

/-! ### 2-adic Brumer–Stark hypothesis (`BS2Family`) -/

/-- Named hypothesis `BS2Family`: for every CM field `E` containing `μ₁₆` with
`E / E⁺` unramified at all finite places and all primes above `2` splitting in `E / E⁺`, and every
pair of distinct odd primes `p₁ ≠ p₂`, there exist `r₁ A : ℕ` independent of `k` satisfying
`2 ^ (m + r₁) ≤ 2 * [E⁺ : ℚ]` whenever `μ_{2^m} ⊂ E` and `A ≤ [E⁺ : ℚ]`, such that along the
cyclotomic 2-tower `H_k = E(μ_{2^k})` (`k ≥ 4`), the `(S₂, T)`-Stickelberger element
`Θ_k ∈ ℤ[Gal(H_k / E⁺)]` satisfies that `(τ ^ (2 ^ r₁) - 1) · (2 ^ A • Θ_k)` annihilates the
`2`-primary minus class group `Cl(H_k)⁻[2^∞]` modulo classes of primes above `2` for every
`τ ∈ Gal(H_k / E)`.

This is an explicit `Prop` hypothesis for 2-adic Brumer–Stark annihilation along cyclotomic
CM 2-towers. -/
def BS2Family : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E],
    (∃ ζ : E, IsPrimitiveRoot ζ 16) →
    (∀ Q : Ideal (𝓞 E), Q.IsMaximal →
      Q.ramificationIdx (𝓞 (NumberField.maximalRealSubfield E)) = 1) →
    (∀ P : Ideal (𝓞 (NumberField.maximalRealSubfield E)), P.IsMaximal → (2 : _) ∈ P →
      ∀ Q ∈ P.primesOver (𝓞 E),
        Q.inertiaDeg (𝓞 (NumberField.maximalRealSubfield E)) = 1) →
    ∀ (p₁ p₂ : ℕ), p₁.Prime → p₂.Prime → p₁ ≠ 2 → p₂ ≠ 2 → p₁ ≠ p₂ →
      ∃ r₁ A : ℕ,
        (∀ m : ℕ, (∃ ζ : E, IsPrimitiveRoot ζ (2 ^ m)) →
          2 ^ (m + r₁) ≤ 2 * Module.finrank ℚ (NumberField.maximalRealSubfield E)) ∧
        A ≤ Module.finrank ℚ (NumberField.maximalRealSubfield E) ∧
        ∀ k : ℕ, 4 ≤ k →
          haveI : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
          haveI : NumberField (CyclotomicField (2 ^ k) E) := numberField_cyclotomic E (2 ^ k)
          ∃ Θ : MonoidAlgebra ℤ (CyclotomicField (2 ^ k) E ≃ₐ[NumberField.maximalRealSubfield E]
              CyclotomicField (2 ^ k) E),
            IsStickelbergerAnnihilator p₁ p₂ Θ ∧
            ∀ (conjH : CyclotomicField (2 ^ k) E ≃ₐ[NumberField.maximalRealSubfield E]
                CyclotomicField (2 ^ k) E),
              conjH.toRingEquiv.trans conjH.toRingEquiv = RingEquiv.refl _ →
              conjH ≠ AlgEquiv.refl →
              ∀ c : ClassGroup (𝓞 (CyclotomicField (2 ^ k) E)),
                (∃ r : ℕ, c ^ (2 ^ r) = 1) →
                galoisActClassGroup conjH.toRingEquiv c = c⁻¹ →
                let d : ClassGroup (𝓞 (CyclotomicField (2 ^ k) E)) :=
                  (∏ σ : CyclotomicField (2 ^ k) E ≃ₐ[NumberField.maximalRealSubfield E]
                      CyclotomicField (2 ^ k) E,
                    (galoisActClassGroup σ.toRingEquiv c) ^ (Θ.coeff σ)) ^ (2 ^ A)
                ∀ τ : CyclotomicField (2 ^ k) E ≃ₐ[E] CyclotomicField (2 ^ k) E,
                  galoisActClassGroup (τ ^ (2 ^ r₁)).toRingEquiv d * d⁻¹ ∈
                    Subgroup.closure
                      {ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hPne⟩ |
                        (P : Ideal (𝓞 (CyclotomicField (2 ^ k) E))) (hPne : P ≠ ⊥)
                        (_ : P.IsMaximal) (_ : (2 : 𝓞 (CyclotomicField (2 ^ k) E)) ∈ P)}

/-! ### Analytic continuation and functional-equation packages -/

/-- Analytic continuation and constant identification package, supplied by `Lib.LFunctions.*`
and `New.Analytic.FarCutoff`. -/
structure ContinuationPackage (F M'' : Type) [Field F] [NumberField F] [Field M'']
    [NumberField M''] [Algebra F M''] (δ : 𝓞 F) where
  /-- Entire completion `(s - 1) * ζ_{M''}(s)`. -/
  Z : ℂ → ℂ
  /-- Entire twisted L-function `L_{M'',δ}(s)`. -/
  L : ℂ → ℂ
  Z_entire : Differentiable ℂ Z
  L_entire : Differentiable ℂ L
  Z_eq : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta M'' s
  L_eq : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (hitTwistCoeff F M'' δ) s (L s)
  Z_ne_zero_of_one_le_re : ∀ s : ℂ, 1 ≤ s.re → Z s ≠ 0
  L_ne_zero_of_one_le_re : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0
  /-- Identification of `hitConst F M'' δ` with `re (L'/L(1) - Z'/Z(1) - 1)` (WA Prop. 4.1(1)). -/
  hitConst_eq : hitConst F M'' δ = (logDeriv L 1 - logDeriv Z 1 - 1).re

/-- Order of vanishing of `(s - 1) ζ_{M''}(s)` at `ρ` from a `ContinuationPackage`. -/
noncomputable def ContinuationPackage.nZ {F M'' : Type} [Field F] [NumberField F] [Field M'']
    [NumberField M''] [Algebra F M''] {δ : 𝓞 F} (h : ContinuationPackage F M'' δ) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt h.Z ρ

/-- Order of vanishing of `L_{M'',δ}(s)` at `ρ` from a `ContinuationPackage`. -/
noncomputable def ContinuationPackage.nL {F M'' : Type} [Field F] [NumberField F] [Field M'']
    [NumberField M''] [Algebra F M''] {δ : 𝓞 F} (h : ContinuationPackage F M'' δ) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt h.L ρ

/-- Functional-equation and growth package for the family of quadratic twists `θ i · η_δ`
(`i : Fin n`), supplied by `Lib.LFunctions.Hecke`. -/
structure TwistFEPackage {F : Type} [Field F] [NumberField F] {n : ℕ}
    (θ : Fin n → NumberField.HeckeCharacter (𝓞 F) F) where
  /-- Conductor ideal `𝔣_i` of `θ i`. -/
  condIdeal : Fin n → Ideal (𝓞 F)
  condIdeal_ne_bot : ∀ i, condIdeal i ≠ ⊥
  /-- Archimedean parity shifts `κ_{i,v} ∈ {0, 1}` of `θ i · η_δ` (independent of `δ ≫ 0`). -/
  kappa : Fin n → (F →+* ℝ) → ℕ
  kappa_le_one : ∀ i v, kappa i v ≤ 1
  /-- Root number `W(θ i · η_δ)` of unit modulus. -/
  rootNumber : Fin n → 𝓞 F → ℂ
  entire : ∀ (i : Fin n) (δ : 𝓞 F),
    IsTotallyPositive δ → (8 : 𝓞 F) ∣ δ + 1 → (Ideal.span {δ}).IsMaximal →
    ¬ (Ideal.span {δ} ∣ condIdeal i) →
    Differentiable ℂ (continuedLSeries (twistLFunction (θ i) δ))
  hasSum : ∀ (i : Fin n) (δ : 𝓞 F),
    IsTotallyPositive δ → (8 : 𝓞 F) ∣ δ + 1 → (Ideal.span {δ}).IsMaximal →
    ¬ (Ideal.span {δ} ∣ condIdeal i) →
    ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (twistLFunction (θ i) δ) s (continuedLSeries (twistLFunction (θ i) δ) s)
  conj_entire : ∀ (i : Fin n) (δ : 𝓞 F),
    IsTotallyPositive δ → (8 : 𝓞 F) ∣ δ + 1 → (Ideal.span {δ}).IsMaximal →
    ¬ (Ideal.span {δ} ∣ condIdeal i) →
    Differentiable ℂ (continuedLSeries (fun m ↦ star (twistLFunction (θ i) δ m)))
  conj_hasSum : ∀ (i : Fin n) (δ : 𝓞 F),
    IsTotallyPositive δ → (8 : 𝓞 F) ∣ δ + 1 → (Ideal.span {δ}).IsMaximal →
    ¬ (Ideal.span {δ} ∣ condIdeal i) →
    ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun m ↦ star (twistLFunction (θ i) δ m)) s
        (continuedLSeries (fun m ↦ star (twistLFunction (θ i) δ m)) s)
  norm_rootNumber : ∀ (i : Fin n) (δ : 𝓞 F),
    IsTotallyPositive δ → (8 : 𝓞 F) ∣ δ + 1 → (Ideal.span {δ}).IsMaximal →
    ¬ (Ideal.span {δ} ∣ condIdeal i) →
    ‖rootNumber i δ‖ = 1
  functional_eq : ∀ (i : Fin n) (δ : 𝓞 F),
    IsTotallyPositive δ → (8 : 𝓞 F) ∣ δ + 1 → (Ideal.span {δ}).IsMaximal →
    ¬ (Ideal.span {δ} ∣ condIdeal i) →
    ∀ s : ℂ,
      let Q : ℕ := (NumberField.discr F).natAbs * Ideal.absNorm (condIdeal i) *
        Ideal.absNorm (Ideal.span {δ})
      let γ : ℂ → ℂ := fun z ↦ ∏ v : F →+* ℝ, Complex.Gammaℝ (z + (kappa i v : ℂ))
      γ s ≠ 0 → γ (1 - s) ≠ 0 →
        (Q : ℂ) ^ (s / 2) * γ s * continuedLSeries (twistLFunction (θ i) δ) s =
          rootNumber i δ * ((Q : ℂ) ^ ((1 - s) / 2) * γ (1 - s) *
            continuedLSeries (fun m ↦ star (twistLFunction (θ i) δ m)) (1 - s))
  vertical_strip_bound : ∀ (i : Fin n) (δ : 𝓞 F),
    IsTotallyPositive δ → (8 : 𝓞 F) ∣ δ + 1 → (Ideal.span {δ}).IsMaximal →
    ¬ (Ideal.span {δ} ∣ condIdeal i) →
    ∀ σ₁ σ₂ : ℝ, ∃ C M : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖continuedLSeries (twistLFunction (θ i) δ) s‖ ≤ C * (1 + |s.im|) ^ M

/-- The archimedean gamma factor `∏_v Γ_ℝ(s + κ_{i,v})` extracted from a `TwistFEPackage`. -/
noncomputable def TwistFEPackage.gammaFactor {F : Type} [Field F] [NumberField F] {n : ℕ}
    {θ : Fin n → NumberField.HeckeCharacter (𝓞 F) F} (h : TwistFEPackage θ) (i : Fin n)
    (s : ℂ) : ℂ :=
  ∏ v : F →+* ℝ, Complex.Gammaℝ (s + (h.kappa i v : ℂ))

/-- The arithmetic conductor `Q_{i,δ} = |Δ_F| · N(𝔣_i) · N(δ)` extracted from a
`TwistFEPackage`. -/
noncomputable def TwistFEPackage.conductor {F : Type} [Field F] [NumberField F] {n : ℕ}
    {θ : Fin n → NumberField.HeckeCharacter (𝓞 F) F} (h : TwistFEPackage θ) (i : Fin n)
    (δ : 𝓞 F) : ℕ :=
  (NumberField.discr F).natAbs * Ideal.absNorm (h.condIdeal i) * Ideal.absNorm (Ideal.span {δ})

end New.Tower
