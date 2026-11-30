module

public import Lib.LFunctions.Continuation
public import Mathlib

/-!
# Analytic Definitions for the Tower

Core analytic objects over a totally real base field `F`: ideal von Mangoldt
weights `idealVonMangoldt`, quadratic characters `quadCharPrime` / `quadChar`, the hit and cross
remainders `Rhit` and `Roff`, the twist families `FamilyDmax` and `FamilyD`, thickness `IsThick`,
admissible modulus condition `WACond`, and the `twistProduct` hook for zero-density estimates.

## Main definitions

* `New.Tower.idealVonMangoldt`: von Mangoldt function `Λ_K` on ideals of `𝓞 K`.
* `New.Tower.quadCharPrime`, `New.Tower.quadChar`: quadratic character `η_δ` of `F(√-δ)/F` on ideals.
* `New.Tower.idealsNormLe`, `New.Tower.hitSum`, `New.Tower.hitConst`, `New.Tower.Rhit`: hit prime sum and
  remainder `R_{M,δ}(z)`.
* `New.Tower.crossWeight`, `New.Tower.crossSum`, `New.Tower.crossConst`, `New.Tower.Roff`: off-`a`-place
  crossing weight and remainder `R_off(z)`.
* `New.Tower.IsTotallyPositive`, `New.Tower.IsThick`: total positivity and ideal-set thickness.
* `New.Tower.FamilyDmax`, `New.Tower.FamilyD`, `New.Tower.familyIdeals`, `New.Tower.WACond`, `New.Tower.degM''`:
  maximal analytic family `𝒟_F^max(M'')`, geometric family `𝒟_F(q₀)`, and modulus condition.
* `New.Tower.twistLFunction`, `New.Tower.continuedLSeries`, `New.Tower.twistProduct`: twisted Hecke
  L-series and canonical holomorphic continuation hook.

## Relation to the literature

Extends the rational prime-sum remainders of `New.Reduction.Zeros.PrimeError` to a totally real
base field `F` and finite extension `M'' / F`.
-/

@[expose] public section

open NumberField Filter Complex

namespace New.Tower

/-! ### Cyclotomic field number-field helper -/

/-- `CyclotomicField q₀ M'` is a number field whenever `M'` is a number field and `q₀ ≠ 0`. -/
lemma numberField_cyclotomic (M' : Type) [Field M'] [NumberField M'] (q₀ : ℕ) [NeZero q₀] :
    NumberField (CyclotomicField q₀ M') := by
  have : Module.Finite M' (CyclotomicField q₀ M') :=
    IsCyclotomicExtension.finite {q₀} M' (CyclotomicField q₀ M')
  exact NumberField.of_module_finite M' (CyclotomicField q₀ M')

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

lemma idealVonMangoldt_bot : idealVonMangoldt K ⊥ = 0 := by
  classical
  unfold idealVonMangoldt
  refine dite_eq_right fun ⟨P, k, hP, _, hbot⟩ ↦ ?_
  exact pow_ne_zero k (isMaximal_ne_bot K hP) hbot.symm

lemma idealVonMangoldt_top : idealVonMangoldt K ⊤ = 0 := by
  classical
  unfold idealVonMangoldt
  refine dite_eq_right fun ⟨P, k, hP, hk, htop⟩ ↦ ?_
  have hle : (⊤ : Ideal (𝓞 K)) ≤ P := by
    rw [htop]
    exact Ideal.pow_le_self hk.ne'
  exact hP.ne_top (top_unique hle)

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

lemma quadCharPrime_mem (δ : 𝓞 K) (P : Ideal (𝓞 K)) :
    quadCharPrime δ P = 0 ∨ quadCharPrime δ P = 1 ∨ quadCharPrime δ P = -1 := by
  classical
  unfold quadCharPrime
  split_ifs with hP hδ h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · have : P.IsMaximal := hP
    let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    exact quadraticChar_isQuadratic (𝓞 K ⧸ P) (Ideal.Quotient.mk P (-δ))
  · exact Or.inl rfl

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

lemma quadChar_mem (δ : 𝓞 K) (I : Ideal (𝓞 K)) :
    quadChar δ I = 0 ∨ quadChar δ I = 1 ∨ quadChar δ I = -1 := by
  classical
  unfold quadChar
  split_ifs with hI
  · exact Or.inl rfl
  · have hmul : ∀ s : Multiset (Ideal (𝓞 K)),
        (s.map (quadCharPrime δ)).prod = 0 ∨
        (s.map (quadCharPrime δ)).prod = 1 ∨
        (s.map (quadCharPrime δ)).prod = -1 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => exact Or.inr (Or.inl rfl)
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        rcases quadCharPrime_mem δ a with ha | ha | ha <;>
        rcases ih with hs | hs | hs <;> simp [ha, hs]
    exact hmul _

lemma one_sub_quadChar_mem_Icc (δ : 𝓞 K) (I : Ideal (𝓞 K)) :
    1 - (quadChar δ I : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  rcases quadChar_mem δ I with h | h | h <;> norm_num [h]

/-! ### Bounded-norm ideals, hit sum, and cross sum -/

/-- The set of nonzero ideals of `𝓞 M` of absolute norm at most `z`. -/
noncomputable def idealsNormLe (M : Type) [Field M] [NumberField M] (z : ℝ) : Set (Ideal (𝓞 M)) :=
  {I | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ z}

lemma finite_idealsNormLe (M : Type) [Field M] [NumberField M] (z : ℝ) :
    (idealsNormLe M z).Finite := by
  refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 M) ⌊max z 0⌋₊).subset ?_
  rintro I ⟨_, hI⟩
  exact Nat.le_floor (hI.trans (le_max_left z 0))

lemma idealsNormLe_eq_floor (M : Type) [Field M] [NumberField M] {z : ℝ} (hz : 0 ≤ z) :
    idealsNormLe M z = idealsNormLe M (⌊z⌋₊ : ℝ) := by
  ext I
  simp only [idealsNormLe, Set.mem_ofPred_eq, Nat.cast_le, and_congr_right_iff]
  intro _
  exact (Nat.le_floor_iff hz).symm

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

/-! ### Positivity, thickness, twist families, and modulus condition -/

/-- Totally positive elements of `𝓞 F`. -/
def IsTotallyPositive {F : Type} [Field F] [NumberField F] (δ : 𝓞 F) : Prop :=
  ∀ φ : F →+* ℝ, 0 < φ (δ : F)

/-- Thickness of a set of ideals: `#{I ∈ S : N I ≤ X} / X^(1-η)` is unbounded for every `η > 0`. -/
def IsThick {F : Type} [Field F] [NumberField F] (S : Set (Ideal (𝓞 F))) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ C : ℝ, ∃ X : ℝ, 1 ≤ X ∧
    C * X ^ (1 - η) < ({I ∈ S | (Ideal.absNorm I : ℝ) ≤ X} : Set _).ncard

/-- Maximal analytic twist family `𝒟_F^max(M'')`: totally positive `δ ∈ 𝓞 F`
with `δ ≡ -1 (mod 8 𝓞 F)` such that `(δ)` is a prime ideal of `𝓞 F` unramified in `M'' / F`. -/
def FamilyDmax (F M'' : Type) [Field F] [NumberField F] [Field M''] [NumberField M'']
    [Algebra F M''] : Set (𝓞 F) :=
  {δ : 𝓞 F | IsTotallyPositive δ ∧ (8 : 𝓞 F) ∣ δ + 1 ∧ (Ideal.span {δ}).IsMaximal ∧
    ∀ Q ∈ Ideal.primesOver (Ideal.span {δ}) (𝓞 M''), Ideal.ramificationIdx Q (𝓞 F) = 1}

/-- Congruence shift `u_g` for the geometric family `𝒟_F(q₀)`: `u_g = 1` when
`g = [F : ℚ]` is even and `u_g = 1 + q₀ / 4` when `g` is odd. -/
noncomputable def familyUnitShift (F : Type) [Field F] [NumberField F] (q₀ : ℕ) : ℕ :=
  if Even (Module.finrank ℚ F) then 1 else 1 + q₀ / 4

/-- Geometric twist family `𝒟_F(q₀)`: totally positive
`δ ∈ 𝓞 F` such that `(δ)` is a degree-1 prime ideal above a rational prime `ℓ = N(δ)` with
`ℓ ∤ q₀ · disc M'`, `ℓ` splitting completely in `F` (equivalently in `F^gal`), and
`δ ≡ -u_g^2 (mod 4 q₀ 𝓞 F)`. -/
def FamilyD (F M' : Type) [Field F] [NumberField F] [Field M'] [NumberField M'] [Algebra F M']
    (q₀ : ℕ) : Set (𝓞 F) :=
  {δ : 𝓞 F | IsTotallyPositive δ ∧
    (Ideal.span {δ}).IsMaximal ∧
    Nat.Prime (Ideal.absNorm (Ideal.span {δ})) ∧
    ¬ (Ideal.absNorm (Ideal.span {δ}) ∣ q₀) ∧
    ¬ ((Ideal.absNorm (Ideal.span {δ}) : ℤ) ∣ NumberField.discr M') ∧
    (∀ P ∈ Ideal.primesOver (Ideal.span {(Ideal.absNorm (Ideal.span {δ}) : ℤ)}) (𝓞 F),
      Ideal.ramificationIdx P ℤ = 1 ∧ Ideal.inertiaDeg P ℤ = 1) ∧
    ((4 * q₀ : ℕ) : 𝓞 F) ∣ δ + ((familyUnitShift F q₀ ^ 2 : ℕ) : 𝓞 F)}

/-- Principal ideals `(δ)` generated by elements `δ` of a twist subset `D ⊆ 𝓞 F`. -/
def familyIdeals {F : Type} [Field F] [NumberField F] (D : Set (𝓞 F)) : Set (Ideal (𝓞 F)) :=
  (fun δ : 𝓞 F ↦ Ideal.span {δ}) '' D

/-- Admissible modulus condition: `q₀ > 0`,
`16 ∣ q₀`, `rad(disc F) ∣ q₀`, and every abelian subfield of `F^gal` embeds in `ℚ(ζ_{q₀/2})`. -/
def WACond (F : Type) [Field F] [NumberField F] (q₀ : ℕ) : Prop :=
  0 < q₀ ∧
  16 ∣ q₀ ∧
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr F → p ∣ q₀) ∧
  (∀ (K : IntermediateField ℚ (IntermediateField.normalClosure ℚ F (AlgebraicClosure ℚ))),
    IsAbelianGalois ℚ K → Nonempty (K →ₐ[ℚ] CyclotomicField (q₀ / 2) ℚ))

/-- Absolute degree `[M'(ζ_{q₀}) : ℚ]` (replacing `φ(q₀)` in the reduction over a totally real
field). -/
noncomputable def degM'' (F M' : Type) [Field F] [NumberField F] [Field M'] [NumberField M']
    [Algebra F M'] (q₀ : ℕ) : ℕ :=
  Module.finrank ℚ (CyclotomicField q₀ M')

/-! ### Twisted L-series and `twistProduct` -/

/-- Norm-pushed coefficients of the twisted L-function `L_{M'',δ}(s) = Σ_{𝔞} η_δ(N_{M''/F} 𝔞) (N𝔞)^{-s}`
over `M''`. -/
noncomputable def hitTwistCoeff (F M'' : Type) [Field F] [NumberField F] [Field M'']
    [NumberField M''] [Algebra F M''] (δ : 𝓞 F) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 M'')) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
    (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℂ)

/-- The Euler-product arithmetic function of a Hecke character `χ` twisted by `quadChar δ`
(`L(s, χ · η_δ)` for `(δ)` coprime to the conductor of `χ`). -/
noncomputable def twistLFunction {F : Type} [Field F] [NumberField F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (δ : 𝓞 F) : ArithmeticFunction ℂ :=
  open Classical Polynomial in
  ArithmeticFunction.eulerProduct fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
    let localPoly : ℂ[X] :=
      if χ.IsUnramifiedAt v then
        1 - C (χ.localValue v * (quadCharPrime δ v.asIdeal : ℂ)) * X
      else 1
    ArithmeticFunction.ofPowerSeries
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))
      (PowerSeries.invOfUnit localPoly 1)

/-- Product of the continued twisted Hecke L-functions `∏ i, L(s, θ i · η_δ)` for a tuple of
Hecke characters `θ` and twist parameter `δ : 𝓞 F`. -/
noncomputable def twistProduct {F : Type} [Field F] [NumberField F] {n : ℕ}
    (θ : Fin n → NumberField.HeckeCharacter (𝓞 F) F) (δ : 𝓞 F) (s : ℂ) : ℂ :=
  ∏ i : Fin n, continuedLSeries (twistLFunction (θ i) δ) s

end New.Tower
