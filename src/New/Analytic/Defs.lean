module

public import Mathlib

/-!
# Analytic Definitions for the Tower

Core analytic objects over a totally real base field `F`: ideal von Mangoldt
weights `idealVonMangoldt`, quadratic characters `quadCharPrime` / `quadChar`, the hit and cross
remainders `Rhit` and `Roff`, total positivity `IsTotallyPositive`, `degM''`, `ScaleDatum`, and
one-sided bounds `OSB`.

## Main definitions

* `New.Tower.idealVonMangoldt`: von Mangoldt function `Λ_K` on ideals of `𝓞 K`.
* `New.Tower.quadCharPrime`, `New.Tower.quadChar`: quadratic character `η_δ` of `F(√-δ)/F` on ideals.
* `New.Tower.idealsNormLe`, `New.Tower.hitSum`, `New.Tower.hitConst`, `New.Tower.Rhit`: hit prime sum and
  remainder `R_{M,δ}(z)`.
* `New.Tower.crossWeight`, `New.Tower.crossSum`, `New.Tower.crossConst`, `New.Tower.Roff`: off-`a`-place
  crossing weight and remainder `R_off(z)`.
* `New.Tower.IsTotallyPositive`, `New.Tower.degM''`: total positivity and absolute degree
  `[M'(ζ_{q₀}) : ℚ]`.
* `New.Tower.ScaleDatum`: numeric shadow of admissible data at integer scale `x`.
* `New.Tower.OSB`: one-sided bound `R(x) ≤ A x ^ (β₀ - 1 + ε)` for every `ε > 0`.

## Relation to the literature

Extends the rational prime-sum remainders of `New.Reduction.Zeros.PrimeError` to a totally real
base field `F` and finite extension `M'' / F`.
-/

@[expose] public section

open NumberField Filter Complex

namespace New.Tower

/-! ### Ideal von Mangoldt function and quadratic character -/

variable (K : Type) [Field K] [NumberField K]

/-- Every maximal ideal of `𝓞 K` is nonzero (since `𝓞 K` is not a field). -/
lemma isMaximal_ne_bot {P : Ideal (𝓞 K)} (hP : P.IsMaximal) : P ≠ ⊥ := by
  intro hb
  subst hb
  refine NumberField.RingOfIntegers.not_isField K ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {x} hx ↦ ?_⟩
  have hlt : (⊥ : Ideal (𝓞 K)) < Ideal.span {x} :=
    bot_lt_iff_ne_bot.2 (Ideal.span_singleton_eq_bot.not.2 hx)
  have htop : Ideal.span {x} = ⊤ := hP.1.2 (Ideal.span {x}) hlt
  exact (Ideal.span_singleton_eq_top.1 htop).exists_right_inv

/-- von Mangoldt function on ideals of `𝓞 K`: `log N𝔭` if `I = 𝔭 ^ k` (`k ≥ 1`, `𝔭` maximal),
and `0` otherwise. -/
noncomputable def idealVonMangoldt (I : Ideal (𝓞 K)) : ℝ :=
  open Classical in
  if h : ∃ (P : Ideal (𝓞 K)) (k : ℕ), P.IsMaximal ∧ 0 < k ∧ I = P ^ k then
    Real.log (Ideal.absNorm h.choose : ℝ) else 0

lemma idealVonMangoldt_nonneg (I : Ideal (𝓞 K)) : 0 ≤ idealVonMangoldt K I := by
  classical
  unfold idealVonMangoldt
  split_ifs with h
  · obtain ⟨_, hP, _, _⟩ := h.choose_spec
    have hne : Ideal.absNorm h.choose ≠ 0 :=
      (Ideal.absNorm_eq_zero_iff).not.2 (isMaximal_ne_bot K hP)
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne)
  · exact le_rfl

lemma idealVonMangoldt_prime_pow {P : Ideal (𝓞 K)} (hP : P.IsMaximal) {k : ℕ} (hk : 0 < k) :
    idealVonMangoldt K (P ^ k) = Real.log (Ideal.absNorm P : ℝ) := by
  classical
  have hex : ∃ (Q : Ideal (𝓞 K)) (m : ℕ), Q.IsMaximal ∧ 0 < m ∧ P ^ k = Q ^ m :=
    ⟨P, k, hP, hk, rfl⟩
  unfold idealVonMangoldt
  rw [dite_eq_left hex]
  obtain ⟨m, hQ, _, heq⟩ := hex.choose_spec
  have hQ_eq : hex.choose = P := by
    have h1 : hex.choose ^ m ≤ P := heq ▸ Ideal.pow_le_self hk.ne'
    have h2 : hex.choose ≤ P := hP.isPrime.le_of_pow_le h1
    exact hQ.eq_of_le hP.ne_top h2
  rw [hQ_eq]

variable {K}

/-- The local value at a prime `P` of the quadratic character `η_δ` of `K(√-δ)/K`: `0` at
primes dividing `δ`, `1` at primes above `2` (valid on `𝒟_F(q₀)`), and the Legendre symbol
of `-δ` in the residue field otherwise. -/
noncomputable def quadCharPrime (δ : 𝓞 K) (P : Ideal (𝓞 K)) : ℤ :=
  open Classical in
  if hP : P.IsMaximal then
    if (δ : 𝓞 K) ∈ P then 0 else if (2 : 𝓞 K) ∈ P then 1 else
      haveI : P.IsMaximal := hP
      letI : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
      letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
      quadraticChar (𝓞 K ⧸ P) (Ideal.Quotient.mk P (-δ))
  else 0

/-- Completely multiplicative extension of `quadCharPrime` to all ideals (value `0` at `⊥`). -/
noncomputable def quadChar (δ : 𝓞 K) (I : Ideal (𝓞 K)) : ℤ :=
  open Classical in
  if I = ⊥ then 0 else ((UniqueFactorizationMonoid.normalizedFactors I).map (quadCharPrime δ)).prod

lemma quadChar_bot (δ : 𝓞 K) : quadChar δ ⊥ = 0 := by
  classical
  simp [quadChar]

lemma quadChar_top (δ : 𝓞 K) : quadChar δ ⊤ = 1 := by
  classical
  rw [quadChar, ite_eq_right (fun h ↦ absurd h top_ne_bot)]
  have h1 : (⊤ : Ideal (𝓞 K)) = 1 := Ideal.one_eq_top.symm
  rw [h1, UniqueFactorizationMonoid.normalizedFactors_one]
  simp

/-! ### Bounded-norm ideals, hit sum, and cross sum -/

/-- The set of nonzero ideals of `𝓞 M` of absolute norm at most `z`. -/
noncomputable def idealsNormLe (M : Type) [Field M] [NumberField M] (z : ℝ) : Set (Ideal (𝓞 M)) :=
  {I | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ z}

lemma finite_idealsNormLe (M : Type) [Field M] [NumberField M] (z : ℝ) :
    (idealsNormLe M z).Finite := by
  refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 M) ⌊max z 0⌋₊).subset ?_
  rintro I ⟨_, hI⟩
  exact Nat.le_floor (hI.trans (le_max_left z 0))

variable (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]

/-- Unnormalized hit sum `Σ_{N𝔞 ≤ z} Λ_M(𝔞) (1 - η(N_{M/F} 𝔞)) (1/N𝔞 - 1/z)`. -/
noncomputable def hitSum (δ : 𝓞 F) (z : ℝ) : ℝ :=
  ∑ᶠ I ∈ idealsNormLe M z, idealVonMangoldt M I *
    (1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) * (1 / (Ideal.absNorm I : ℝ) - 1 / z)

/-- The asymptotic constant `c_{M,δ} = lim_{z → ∞} (hitSum z - log z)` (WA Prop. 4.1(1)). -/
noncomputable def hitConst (δ : 𝓞 F) : ℝ :=
  Filter.limUnder Filter.atTop fun z : ℝ ↦ hitSum F M δ z - Real.log z

/-- The hit remainder `R_{M,δ}(z) = hitSum z - log z - c_{M,δ}`. -/
noncomputable def Rhit (δ : 𝓞 F) (z : ℝ) : ℝ :=
  hitSum F M δ z - Real.log z - hitConst F M δ

/-- Off-`a`-place crossing weight `w_cross(n) = Λ(n) - (1/[F:ℚ]) Σ_{N𝔟 = n} Λ_F(𝔟) η_δ(𝔟)`. -/
noncomputable def crossWeight (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n -
    (Module.finrank ℚ F : ℝ)⁻¹ *
      ∑ᶠ (I : Ideal (𝓞 F)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
        idealVonMangoldt F I * (quadChar δ I : ℝ)

/-- Unnormalized off-`a`-place crossing sum `Σ_{1 ≤ n ≤ z} w_cross(n) (1/n - 1/z)`. -/
noncomputable def crossSum (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, crossWeight F δ n * (1 / (n : ℝ) - 1 / z)

/-- The asymptotic constant `c_off = lim_{z → ∞} (crossSum z - log z)` (WA Prop. 4.1(2)). -/
noncomputable def crossConst (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) : ℝ :=
  Filter.limUnder Filter.atTop fun z : ℝ ↦ crossSum F δ z - Real.log z

/-- The off-`a`-place remainder `R_off(z) = crossSum z - log z - c_off`. -/
noncomputable def Roff (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) (z : ℝ) : ℝ :=
  crossSum F δ z - Real.log z - crossConst F δ

/-! ### Positivity, degree, scale data, and one-sided bounds -/

/-- Totally positive elements of `𝓞 F`. -/
def IsTotallyPositive {F : Type} [Field F] [NumberField F] (δ : 𝓞 F) : Prop :=
  ∀ φ : F →+* ℝ, 0 < φ (δ : F)

/-- Absolute degree `[M'(ζ_{q₀}) : ℚ]` (replacing `φ(q₀)` in the reduction over a totally real
field). -/
noncomputable def degM'' (F M' : Type) [Field F] [NumberField F] [Field M'] [NumberField M']
    [Algebra F M'] (q₀ : ℕ) : ℕ :=
  Module.finrank ℚ (CyclotomicField q₀ M')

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

/-- One-sided bound `OSB(R, β₀)`: for every `ε > 0`, eventually `R(x) ≤ A x ^ (β₀ - 1 + ε)`. -/
def OSB (R : ℝ → ℝ) (β₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ x : ℝ in Filter.atTop, R x ≤ A * x ^ (β₀ - 1 + ε)

end New.Tower
