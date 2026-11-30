module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Rat.Cast.OfScientific
public import New.Derivatives.Field.TowerWeilData
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import New.Reduction.Data.Magnitudes

/-!
# Chosen places, characters of prescribed weight, finiteness of critical pairs, and `rootDisc`

This module extends `New.Derivatives.Field.ChosenPlaces` to CM towers `E / L / F` (for totally
real `F` and CM `L`) with `piMBar : 𝓞 L`, complete-splitting level primes (`IsSplitCompletelyAt`),
fiberwise norm `prod_phi_eq_prod_phi_norm_L`, and the `deltaE` excess factor `μ ∈ [1, c_W]`.

## Main definitions and results

* `New.Tower.ChosenDatum`: hypothesis-injected level-prime and scale datum extending `TowerDatum`.
* `ChosenDatum.piM`, `ChosenDatum.piM_mul_star`: `π_M = star (algebraMap (𝓞 L) (𝓞 E) barπ_M)`
  with `π_M · π̄_M = M = p₀ · p₁`.
* `ChosenDatum.IsChosen`, `ChosenDatum.ChosenPlace`,
  `ChosenDatum.exists_levelPrime_mem_of_isChosen`, `ChosenDatum.isChosen_iff`,
  `ChosenDatum.q_eq_levelPrime`, `ChosenDatum.finite_isChosen`,
  `ChosenDatum.nonempty_infinitePlace_equiv_chosenPlace`,
  `ChosenDatum.exists_mulChar_orderOf_eq_sq_of_isChosen`, `ChosenDatum.chiMLocalRoot`,
  `ChosenDatum.chiMLocal`, `ChosenDatum.chiMLocal_apply_eq_one_of_pow_q₁_eq_one`.
* `ChosenDatum.exists_zeta_pow_eq_of_isIntegral`, `ChosenDatum.prod_phi_zeta_pow_zpow_eq_one`,
  `ChosenDatum.exists_char_hasWeight_const`, `ChosenDatum.CriticalPair`,
  `ChosenDatum.finite_criticalPair`.
* `ChosenDatum.log_apply_deltaE_eq`, `ChosenDatum.rootDisc_mem_Icc_of_deltaE_bounds`:
  archimedean bounds on `deltaE` and `rootDiscr E`.

## Relation to the literature

Extends `New.Derivatives.Field.ChosenPlaces` to arbitrary-degree CM towers `E / L`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open Ideal NumberField Finset MulChar AutChar

open scoped ComplexConjugate

attribute [local instance low] Fintype.ofFinite

/-! ## Section 1: Chosen-place datum (`ChosenDatum`) -/

/-- Hypothesis-injected level-prime and root-of-unity datum extending `TowerDatum F L E`.
Decoupled so that downstream `Data` packages can supply `levelPrime`, `piMBar`, and `q₂` directly. -/
structure ChosenDatum (F L E : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Field L] [NumberField L] [IsCMField L]
    [Field E] [NumberField E] [IsCMField E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    extends TowerDatum F L E where
  /-- Two distinct rational primes `p₀, p₁` splitting completely in `E`. -/
  levelPrime : Fin 2 → ℕ
  /-- Both `levelPrime 0` and `levelPrime 1` are prime. -/
  levelPrime_prime : ∀ i : Fin 2, (levelPrime i).Prime
  /-- The two level primes are distinct. -/
  levelPrime_ne : levelPrime 0 ≠ levelPrime 1
  /-- Both `levelPrime i` split completely in `E`. -/
  levelPrime_splits : ∀ i : Fin 2, @IsSplitCompletelyAt E _ _ (levelPrime i) ⟨levelPrime_prime i⟩
  /-- Element `barπ_M ∈ 𝓞 L` with `barπ_M · star barπ_M = p₀ · p₁`. -/
  piMBar : 𝓞 L
  /-- Norm identity `barπ_M · star barπ_M = p₀ · p₁` in `𝓞 L`. -/
  piMBar_mul_star : piMBar * star piMBar = ((levelPrime 0 * levelPrime 1 : ℕ) : 𝓞 L)
  /-- Tame character order parameter `q₂` (`q₁ ∣ q₂`, `q₂ ^ 2 ∣ p_i - 1`). -/
  q₂ : ℕ
  /-- `0 < q₂`. -/
  q₂_pos : 0 < q₂
  /-- `q₁ ∣ q₂`. -/
  q₁_dvd_q₂ : q₁ ∣ q₂
  /-- `q₂ ^ 2 ∣ levelPrime i - 1`. -/
  q₂_sq_dvd_levelPrime_sub_one : ∀ i : Fin 2, q₂ ^ 2 ∣ levelPrime i - 1
  /-- Every root of unity in `E` is a power of `ζ` (true because `E = L(ζ_{q₁})` with `μ(E) = ⟨ζ⟩`). -/
  rootsOfUnity_eq_powers_ζ : ∀ u : E, IsOfFinOrder u → ∃ k : ℕ, ζ ^ k = u
  /-- Relative norm `N_{E/L}(ζ) = 1`. -/
  norm_L_ζ : Algebra.norm L ζ = 1

namespace ChosenDatum

section Basic

variable {F L E : Type} [Field F] [NumberField F] [IsTotallyReal F]
  [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E]
  [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
  (D : ChosenDatum F L E)

/-- The level product `M = p₀ * p₁`. -/
def M : ℕ := D.levelPrime 0 * D.levelPrime 1

lemma M_pos : 0 < D.M :=
  Nat.mul_pos (D.levelPrime_prime 0).pos (D.levelPrime_prime 1).pos

/-- The element `π_M = star (algebraMap (𝓞 L) (𝓞 E) barπ_M) ∈ 𝓞 E`. -/
def piM : 𝓞 E := star (algebraMap (𝓞 L) (𝓞 E) D.piMBar)

/-- `π_M * star π_M = M` in `𝓞 E`. -/
lemma piM_mul_star : D.piM * star D.piM = (D.M : 𝓞 E) := by
  have h_conj : algebraMap (𝓞 L) (𝓞 E) (star D.piMBar) = D.piM :=
    RingOfIntegers.ext (map_star_CM (algebraMap L E) (D.piMBar : L))
  rw [piM, star_star, ← piM, ← h_conj, ← map_mul, mul_comm, D.piMBar_mul_star, map_natCast]
  rfl

lemma piM_ne_zero : D.piM ≠ 0 := by
  intro h0
  have h1 := D.piM_mul_star
  rw [h0, zero_mul] at h1
  exact Nat.cast_ne_zero.2 D.M_pos.ne' h1.symm

/-- A finite place `w` of `E` is **chosen** if `π_M ∈ w.asIdeal`. -/
def IsChosen (w : FinPlace E) : Prop := D.piM ∈ w.asIdeal

/-- The finite places above `p_i` dividing `π_M`. -/
def ChosenPlace (i : Fin 2) : Type :=
  {w : FinPlace E // (D.levelPrime i : 𝓞 E) ∈ w.asIdeal ∧ D.IsChosen w}

/-- Every chosen place lies above either `p₀` or `p₁`. -/
lemma exists_levelPrime_mem_of_isChosen {w : FinPlace E} (hw : D.IsChosen w) :
    ∃ i : Fin 2, (D.levelPrime i : 𝓞 E) ∈ w.asIdeal := by
  have hM : (D.M : 𝓞 E) ∈ w.asIdeal := by
    rw [← D.piM_mul_star]
    exact w.asIdeal.mul_mem_right _ hw
  rw [M, Nat.cast_mul] at hM
  rcases w.isPrime.mem_or_mem hM with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

lemma isChosen_iff {w : FinPlace E} :
    D.IsChosen w ↔ ∃ i : Fin 2, (D.levelPrime i : 𝓞 E) ∈ w.asIdeal ∧ D.IsChosen w :=
  ⟨fun hw ↦ let ⟨i, hi⟩ := D.exists_levelPrime_mem_of_isChosen hw; ⟨i, hi, hw⟩,
   fun ⟨_, _, hw⟩ ↦ hw⟩

/-- Every place `w` above `p_i` has residue norm `w.q = p_i` (from `IsSplitCompletelyAt`). -/
lemma q_eq_levelPrime {i : Fin 2} {w : FinPlace E} (hw : (D.levelPrime i : 𝓞 E) ∈ w.asIdeal) :
    w.q = D.levelPrime i := by
  have : Fact (D.levelPrime i).Prime := ⟨D.levelPrime_prime i⟩
  exact q_eq_of_isSplitCompletelyAt (D.levelPrime_splits i) hw

/-- There are only finitely many chosen places of `E`. -/
lemma finite_isChosen : {w : FinPlace E | D.IsChosen w}.Finite := by
  have hne : D.piM ≠ 0 := D.piM_ne_zero
  simp [IsChosen, ← Ideal.dvd_span_singleton, finite_factors, hne]

/-- The chosen places above `p_i` are in bijection with `InfinitePlace E`. -/
lemma nonempty_infinitePlace_equiv_chosenPlace (i : Fin 2) :
    Nonempty (InfinitePlace E ≃ D.ChosenPlace i) := by
  have : Fact (D.levelPrime i).Prime := ⟨D.levelPrime_prime i⟩
  have hother : ¬ D.levelPrime i ∣ D.levelPrime (1 - i) := by
    intro hdvd
    have heq := (Nat.prime_dvd_prime_iff_eq (D.levelPrime_prime i)
      (D.levelPrime_prime (1 - i))).1 hdvd
    fin_cases i
    · exact D.levelPrime_ne heq
    · exact D.levelPrime_ne heq.symm
  have hmul : D.piM * star D.piM = (D.levelPrime i : 𝓞 E) * (D.levelPrime (1 - i) : ℕ) := by
    rw [D.piM_mul_star, M]
    fin_cases i <;> simp [Nat.cast_mul, mul_comm]
  exact nonempty_infinitePlace_equiv_finPlace_of_isSplitCompletelyAt
    (D.levelPrime_splits i) hmul hother

/-- At every chosen place `w`, there exists a multiplicative character of `ResField w` of exact
order `q₂ ^ 2`. -/
lemma exists_mulChar_orderOf_eq_sq_of_isChosen {w : FinPlace E} (hw : D.IsChosen w) :
    ∃ χ : MulChar (ResField w) ℂ, orderOf χ = D.q₂ ^ 2 := by
  obtain ⟨i, hi⟩ := D.exists_levelPrime_mem_of_isChosen hw
  have h_dvd : D.q₂ ^ 2 ∣ Fintype.card (ResField w) - 1 := by
    simpa [← Nat.card_eq_fintype_card, card_ResField, D.q_eq_levelPrime hi] using
      D.q₂_sq_dvd_levelPrime_sub_one i
  exact exists_mulChar_orderOf _ h_dvd
    (Complex.isPrimitiveRoot_exp _ (pow_ne_zero 2 D.q₂_pos.ne'))

open scoped Classical in
/-- Chosen residue character of order `q₂ ^ 2` at a chosen place `w`, and `1` off chosen places. -/
def chiMLocalRoot (w : FinPlace E) : MulChar (ResField w) ℂ :=
  if hw : D.IsChosen w then (D.exists_mulChar_orderOf_eq_sq_of_isChosen hw).choose else 1

/-- Tame residue character `χ_{M,w} = (chiMLocalRoot w) ^ q₂` of order `q₂` at chosen places, and
`1` elsewhere. -/
def chiMLocal (w : FinPlace E) : MulChar (ResField w) ℂ :=
  D.chiMLocalRoot w ^ D.q₂

lemma orderOf_chiMLocalRoot_of_isChosen {w : FinPlace E} (hw : D.IsChosen w) :
    orderOf (D.chiMLocalRoot w) = D.q₂ ^ 2 := by
  simp [chiMLocalRoot, hw, (D.exists_mulChar_orderOf_eq_sq_of_isChosen hw).choose_spec]

lemma chiMLocal_eq_one_of_not_isChosen {w : FinPlace E} (hw : ¬ D.IsChosen w) :
    D.chiMLocal w = 1 := by
  simp [chiMLocal, chiMLocalRoot, hw]

lemma orderOf_chiMLocal_of_isChosen {w : FinPlace E} (hw : D.IsChosen w) :
    orderOf (D.chiMLocal w) = D.q₂ := by
  rw [chiMLocal, orderOf_pow' _ D.q₂_pos.ne', D.orderOf_chiMLocalRoot_of_isChosen hw, sq,
    Nat.gcd_mul_left_left, Nat.mul_div_cancel _ D.q₂_pos]

/-- Since `q₁ ∣ q₂` and `(chiMLocal w) ^ q₂ = 1`, `chiMLocal w` is trivial on every `q₁`-th root of
unity in `ResField w`. -/
lemma chiMLocal_apply_eq_one_of_pow_q₁_eq_one (w : FinPlace E) {x : ResField w}
    (hx : x ^ D.q₁ = 1) : D.chiMLocal w x = 1 := by
  by_cases hw : D.IsChosen w
  · have hq2 : x ^ D.q₂ = 1 := by
      obtain ⟨k, hk⟩ := D.q₁_dvd_q₂
      rw [hk, pow_mul, hx, one_pow]
    rw [chiMLocal, MulChar.pow_apply' _ D.q₂_pos.ne', ← map_pow, hq2, map_one]
  · have hx_unit : IsUnit x := .of_pow_eq_one hx D.q₁_ne_zero
    rw [D.chiMLocal_eq_one_of_not_isChosen hw, MulChar.one_apply hx_unit]

/-- Every integral element `y ∈ 𝓞 E` with `y * star y = 1` is a power of `ζ`. -/
lemma exists_zeta_pow_eq_of_isIntegral {y : E} (hy_int : IsIntegral ℤ y)
    (hy_unit : y * star y = 1) : ∃ k : ℕ, D.ζ ^ k = y := by
  let γ : unitary E := ⟨y, by
    rw [Unitary.mem_iff]
    exact ⟨by rw [mul_comm]; exact hy_unit, hy_unit⟩⟩
  have hy_fin : IsOfFinOrder y :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, pow_torsionOrder_eq_one γ hy_int⟩
  exact D.rootsOfUnity_eq_powers_ζ y hy_fin

/-- For any integer `r : ℤ`, `∏_{v ∈ Φ_E} (T_E.Φ v (ζ ^ k)) ^ r = 1` (by fiberwise norm
`prod_phi_eq_prod_phi_norm_L` and `N_{E/L}(ζ) = 1`). -/
lemma prod_phi_zeta_pow_zpow_eq_one (k : ℕ) (r : ℤ) :
    ∏ v : InfinitePlace E, (D.T_E.Φ v (D.ζ ^ k)) ^ r = 1 := by
  have h1 : ∏ v : InfinitePlace E, (D.T_E.Φ v (D.ζ ^ k)) ^ r =
      (∏ v : InfinitePlace E, D.T_E.Φ v (D.ζ ^ k)) ^ r := by
    rw [Finset.prod_zpow]
  rw [h1, D.toTowerDatum.prod_phi_eq_prod_phi_norm_L, map_pow, D.norm_L_ζ, one_pow]
  simp

/-! ### Section 2: Archimedean bounds on `deltaE` and `rootDiscr E` -/

/-- Exact archimedean size of `deltaE` at an infinite place `v` in terms of `relDifferentGen` and
`(v|_L)(j_L⁻¹)`. -/
lemma log_apply_deltaE_eq (v : InfinitePlace E) :
    Real.log (v (D.deltaE : E)) =
      Real.log (D.cFM : ℝ) + Real.log (v (D.relDifferentGen : E)) +
        Real.log ((v.comap (algebraMap L E)) D.j_L⁻¹) := by
  have h1 : (0 : ℝ) < D.cFM := Nat.cast_pos.2 D.cFM_pos
  have h2 : 0 < v (D.relDifferentGen : E) := v.pos_iff.2 D.relDifferentGen_ne_zero
  have h3 : 0 < (v.comap (algebraMap L E)) D.j_L⁻¹ :=
    (v.comap (algebraMap L E)).pos_iff.2 (inv_ne_zero D.j_L_ne_zero)
  rw [D.toTowerDatum.infinitePlace_apply_deltaE v, Real.log_mul (mul_pos h1 h2).ne' h3.ne',
    Real.log_mul h1.ne' h2.ne']

/-- **Root-discriminant bounds (`rootDisc_mem_Icc`):**
If `exp L_lo ≤ v(deltaE) ≤ exp L_hi` at every infinite place `v` of `E`, and the excess factor
satisfies `1 ≤ excessFactor ≤ exp ε`, then
`exp (L_lo - ε) ≤ rootDiscr E ≤ exp L_hi`.
In particular, with `L_lo = 10 * log x + ε` and `L_hi = 12 * log x` (where `ε = log c_W ≪ 1`),
`rootDiscr E ∈ Set.Icc (x ^ 10) (x ^ 12)` unconditionally without principal different! -/
lemma rootDisc_mem_Icc_of_deltaE_bounds {L_lo L_hi ε : ℝ}
    (h_lo : ∀ v : InfinitePlace E, Real.exp L_lo ≤ v (D.deltaE : E))
    (h_hi : ∀ v : InfinitePlace E, v (D.deltaE : E) ≤ Real.exp L_hi)
    (h_exc : D.excessFactor ≤ Real.exp ε) :
    rootDiscr E ∈ Set.Icc (Real.exp (L_lo - ε)) (Real.exp L_hi) := by
  have hf_pos : 0 < Core.numInfPlaces E := by
    have : Nonempty (InfinitePlace E) := inferInstance
    exact Fintype.card_pos
  have hprod_lo : Real.exp L_lo ^ Core.numInfPlaces E ≤
      (D.excessFactor * rootDiscr E) ^ Core.numInfPlaces E := by
    rw [← D.toTowerDatum.prod_deltaE_eq_excess_mul_rootDiscr_pow]
    calc Real.exp L_lo ^ Core.numInfPlaces E
        = ∏ _v : InfinitePlace E, Real.exp L_lo := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ v : InfinitePlace E, v (D.deltaE : E) := by
          gcongr with v
          exact h_lo v
  have hprod_hi : (D.excessFactor * rootDiscr E) ^ Core.numInfPlaces E ≤
      Real.exp L_hi ^ Core.numInfPlaces E := by
    rw [← D.toTowerDatum.prod_deltaE_eq_excess_mul_rootDiscr_pow]
    calc ∏ v : InfinitePlace E, v (D.deltaE : E)
        ≤ ∏ _v : InfinitePlace E, Real.exp L_hi := by
          gcongr with v
          exact h_hi v
      _ = Real.exp L_hi ^ Core.numInfPlaces E := by rw [Finset.prod_const, Finset.card_univ]
  have hmul_lo : Real.exp L_lo ≤ D.excessFactor * rootDiscr E :=
    le_of_pow_le_pow_left₀ hf_pos.ne' (mul_nonneg D.excessFactor_pos.le (rootDiscr_pos E).le) hprod_lo
  have hmul_hi : D.excessFactor * rootDiscr E ≤ Real.exp L_hi :=
    le_of_pow_le_pow_left₀ hf_pos.ne' (Real.exp_pos _).le hprod_hi
  constructor
  · rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos ε), mul_comm (rootDiscr E)]
    exact hmul_lo.trans (mul_le_mul_of_nonneg_right h_exc (rootDiscr_pos E).le)
  · calc rootDiscr E = 1 * rootDiscr E := (one_mul _).symm
      _ ≤ D.excessFactor * rootDiscr E :=
          mul_le_mul_of_nonneg_right D.one_le_excessFactor (rootDiscr_pos E).le
      _ ≤ Real.exp L_hi := hmul_hi

end Basic

/-! ### Section 3: Characters of prescribed weight and finiteness of critical pairs -/

section CharactersAndPairs

variable {F L E : Type} [Field F] [NumberField F] [IsTotallyReal F]
  [Field L] [NumberField L] [IsCMField L]
  [Field E] [CMType E]
  [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
  (D : ChosenDatum F L E)

/-- Existence of an automorphic character of `U(1)(𝔸_E)` of constant weight `r` and tame part `ψ`
trivial on `q₁`-th roots of unity (generalizing the `ℚ` case in `ChosenPlaces.lean`). -/
lemma exists_char_hasWeight_const (hCM : CMTypeDatum.ofClass E = D.T_E)
    (r : ℤ) {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hψ_fin : {w : FinPlace E | ψ w ≠ 1}.Finite)
    (hψ_q₁ : ∀ w : FinPlace E, ∀ x : ResField w, x ^ D.q₁ = 1 → ψ w x = 1) :
    ∃ χ : AutChar E, χ.HasWeight (fun _ ↦ r) ψ := by
  refine AutChar.exists_hasWeight_of_prod_eq_one (S := hψ_fin.toFinset)
    (fun w hw ↦ by
      by_contra hne
      exact hw (hψ_fin.mem_toFinset.2 hne))
    fun γ hγ ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D.ζ ^ k = (γ : E) :=
    D.exists_zeta_pow_eq_of_isIntegral (algebraMap_mem_Ô.1 hγ) (Unitary.coe_mul_star_self γ)
  have hγ_pow : (γ : E) ^ D.q₁ = 1 := by
    rw [← hk, pow_right_comm, D.isPrimitiveRoot_ζ.pow_eq_one, one_pow]
  have hinf : ∏ v : InfinitePlace E, (Φ v (γ : E)) ^ r = 1 := by
    have hΦ (v : InfinitePlace E) : Φ v = D.T_E.Φ v := by
      rw [← hCM]; rfl
    simp_rw [hΦ, ← hk]
    exact D.prod_phi_zeta_pow_zpow_eq_one k r
  rw [hinf, one_mul]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  set x : ResField w := reduceAt w ⟨algebraMap E (𝔸f E) (γ : E), hγ⟩ with x_def
  have hx : x ^ D.q₁ = 1 := by
    simp [x_def, ← map_pow, hγ_pow, ← OneMemClass.one_def]
  exact hψ_q₁ w x hx

/-- A critical pair `(character, negWeight, tamePart, z)` on `D` with `1 ≤ z ≤ t` and
`z ≤ negWeight τ ≤ 4 * b` for every infinite place `τ` (tame part supported on chosen places). -/
structure CriticalPair (t b : ℕ) where
  /-- The automorphic character of `U(1)(𝔸_E)`. -/
  character : AutChar E
  /-- Negated weight at each infinite place. -/
  negWeight : InfinitePlace E → ℕ
  /-- Tame part at each finite place. -/
  tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ
  /-- Lower bound integer `z ∈ [1, t]`. -/
  z : ℕ
  /-- `character` has weight `-negWeight` and tame part `tamePart`. -/
  hasWeight : character.HasWeight (fun τ ↦ -(negWeight τ : ℤ)) tamePart
  /-- `tamePart` is trivial off chosen places. -/
  tamePart_eq_one : ∀ w : FinPlace E, ¬ D.IsChosen w → tamePart w = 1
  /-- `1 ≤ z ≤ t`. -/
  z_mem : z ∈ Set.Icc 1 t
  /-- `z ≤ negWeight τ` for every infinite place `τ`. -/
  le_negWeight : ∀ τ : InfinitePlace E, z ≤ negWeight τ
  /-- `negWeight τ ≤ 4 * b` for every infinite place `τ`. -/
  negWeight_le : ∀ τ : InfinitePlace E, negWeight τ ≤ 4 * b

/-- There are finitely many critical pairs for any bounds `t, b : ℕ`. -/
lemma finite_criticalPair (t b : ℕ) :
    Finite (D.CriticalPair t b) := by
  classical
  let S : Finset (FinPlace E) := D.finite_isChosen.toFinset
  let data (p : D.CriticalPair t b) :
      Set.Iic (fun _ : InfinitePlace E ↦ 4 * b) × Set.Icc 1 t ×
        ∀ w : S, MulChar (ResField w.val) ℂ :=
    (⟨p.negWeight, fun v ↦ p.negWeight_le v⟩, ⟨p.z, p.z_mem⟩, S.restrict p.tamePart)
  have h_data {p q : D.CriticalPair t b} (h_eq : data p = data q) :
      p.negWeight = q.negWeight ∧ p.z = q.z ∧ p.tamePart = q.tamePart := by
    obtain ⟨hc, hz, hψ⟩ :
        p.negWeight = q.negWeight ∧ p.z = q.z ∧ S.restrict p.tamePart = S.restrict q.tamePart := by
      simpa [data, Subtype.ext_iff] using h_eq
    refine ⟨hc, hz, funext fun w ↦ ?_⟩
    by_cases hw : D.IsChosen w
    · exact congrFun hψ ⟨w, by simpa [S] using hw⟩
    · rw [p.tamePart_eq_one w hw, q.tamePart_eq_one w hw]
  rw [← Set.finite_univ_iff]
  refine Set.Finite.of_finite_fibers data (Set.toFinite _) ?_
  rintro _ ⟨p, -, rfl⟩
  refine Set.Finite.of_finite_image (f := CriticalPair.character)
    ((AutChar.finite_setOf_hasWeight (fun v : InfinitePlace E ↦ -(p.negWeight v : ℤ))
      p.tamePart).subset ?_) ?_
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    obtain ⟨hc, -, hψ⟩ := h_data hq
    rw [← hc, ← hψ]
    exact q.hasWeight
  · rintro q ⟨-, hq⟩ q' ⟨-, hq'⟩ hν
    obtain ⟨hc, hz, hψ⟩ := h_data (hq.trans hq'.symm)
    cases q
    cases q'
    congr

end CharactersAndPairs

end ChosenDatum

end New.Tower

end
