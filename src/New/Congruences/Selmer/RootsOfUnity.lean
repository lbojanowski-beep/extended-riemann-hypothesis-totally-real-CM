module

import TauCeti.NumberTheory.Padics.AlgebraicClosure.PolynomialApproximation
import TauCeti.RingTheory.Valuation.ValuationSubring
public import Lib.General.NumberTheory.GaussValuation

/-!
# Roots of unity `ζ` with polynomials hardly more divisible at `ζ - 1` than at given points

For `ρ > 0`, `ε > 0`, finitely many integral polynomials `P_i` in at most `s₀` variables and points
`x_i` whose coordinates have valuation at least `ρ`, with a bound on `∑ v(P_i(x_i))`, we find roots
of unity `ζ_j` of `ℓ`-power order with `v(ζ_j - 1) ≤ ρ` such that `v(P_i((ζ_j - 1)_j))` exceeds
`v(P_i(x_i))` by at most `ε`. The orders of the `ζ_j` are bounded before the polynomials are given.

* `New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add`: simultaneous specialization in several
  variables, deduced from `TauCeti.exists_rootsOfUnity_ofNorm_eval_le_add`.

Notions from other files:
* `New.ThePrime ℓ`: the class saying that `ℓ` is prime and is the prime in scope.
* `New.ellVal`: the valuation `v(x) = max (-log_ℓ |x|) 0` on `ℚ̄_ℓ`, with `v ℓ = 1` and `v 0 = ∞`;
  `New.intQpBar ℓ` is the ring `ℤ̄_ℓ` of integral elements.

## Relation to the literature

Finitely many integral polynomials of any degree that are little divisible at given points of
positive valuation remain so at a single tuple of `ζ - 1`, with `ζ` roots of unity of `ℓ`-power
order. A degree-free bound at some `ℓ`-power root of unity for one element is known in the
literature. Related work: Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Serban, An
infinitesimal p-adic multiplicative Manin–Mumford conjecture, 2018; Kurihara, The structure of
Selmer groups of elliptic curves and modular symbols, 2014.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open Finset MvPolynomial

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

private abbrev ofNormℓ : AddValuation (PadicAlgCl ℓ) (WithTop ℝ) :=
  AddValuation.ofNorm (ℓ : ℝ) (Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt)

private def toWithTopReal : ℝ≥0∞ →+ WithTop ℝ where
  toFun a := if a = ⊤ then ⊤ else (a.toReal : ℝ)
  map_zero' := by simp
  map_add' a b := by
    induction a <;> induction b <;> simp [← ENNReal.coe_add, ← WithTop.coe_add]

private lemma toWithTopReal_le_iff {a b : ℝ≥0∞} :
    toWithTopReal a ≤ toWithTopReal b ↔ a ≤ b := by
  induction a <;> induction b <;> simp [toWithTopReal]

private lemma ofNormℓ_eq_toWithTopReal_ellVal
    (x : (ofNormℓ (ℓ := ℓ)).toValuation.valuationSubring) :
    ofNormℓ (x : PadicAlgCl ℓ) = toWithTopReal (ellVal (x : PadicAlgCl ℓ)) := by
  classical
  have hle : ‖(x : PadicAlgCl ℓ)‖ ≤ 1 := by
    have h := (AddValuation.coe_le_ofNorm_iff (t := 0) _).1
      (((ofNormℓ (ℓ := ℓ)).mem_toValuation_valuationSubring_iff _).1 x.2)
    rwa [neg_zero, Real.rpow_zero] at h
  rw [AddValuation.ofNorm_apply, ellVal, toWithTopReal]
  split_ifs with h
  · simp
  · have hℓ : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt
    simp [ENNReal.toReal_ofReal (neg_nonneg.2 (Real.logb_nonpos hℓ (norm_nonneg _) hle))]

/-- Let a natural number `s₀`, a rational `ρ > 0`, `β ≥ 0` and `ε > 0` be given. There is an `h₀`
with the following property. Let `P i` be finitely many polynomials over `ℤ̄_ℓ = intQpBar ℓ` in one
set of at most `s₀` variables, and `x i` points whose coordinates have valuation at least `ρ`, with
`∑ i, v(P i (x i)) ≤ β`. Then there are roots of unity `ζ j` of orders dividing `ℓ ^ h₀` with
`v(ζ j - 1) ≤ ρ` for all `j` and `v(P i ((ζ j - 1)_j)) ≤ v(P i (x i)) + ε` for all `i`. -/
theorem exists_rootsOfUnity_ellVal_eval_le_add (s₀ : ℕ) {ρ : ℚ≥0} (hρ : 0 < ρ) (β : ℝ≥0) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ (σ ι : Type) [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ (intQpBar ℓ))
      (x : ι → σ → intQpBar ℓ),
      Fintype.card σ ≤ s₀ →
      (∀ (i : ι) (j : σ), (ρ : ℝ≥0) ≤ ellVal (x i j).val) →
      ∑ i : ι, ellVal (MvPolynomial.eval (x i) (P i)).val ≤ β →
      ∃ ζ : σ → intQpBar ℓ,
        (∀ j : σ, ζ j ^ ℓ ^ h₀ = 1) ∧
        (∀ j : σ, ellVal (ζ j - 1).val ≤ (ρ : ℝ≥0)) ∧
        ∀ i : ι, ellVal (MvPolynomial.eval (fun j : σ ↦ ζ j - 1) (P i)).val ≤
          ellVal (MvPolynomial.eval (x i) (P i)).val + ε := by
  have hO : intQpBar ℓ = (ofNormℓ (ℓ := ℓ)).toValuation.valuationSubring := by
    ext z
    rw [AddValuation.mem_toValuation_valuationSubring_iff, ← WithTop.coe_zero,
      AddValuation.coe_le_ofNorm_iff, neg_zero, Real.rpow_zero]
    rfl
  rw [hO]
  obtain ⟨h₀, h_roots⟩ := TauCeti.exists_rootsOfUnity_ofNorm_eval_le_add (p := ℓ) s₀ hρ β hε
  refine ⟨h₀, fun σ ι _ _ P x hσ hx hP ↦ ?_⟩
  have hcoe (r : ℝ≥0) : toWithTopReal (r : ℝ≥0∞) = ((r : ℝ) : WithTop ℝ) := by simp [toWithTopReal]
  have hρ_coe : toWithTopReal ((ρ : ℝ≥0) : ℝ≥0∞) = ((ρ : ℝ) : WithTop ℝ) := by
    rw [hcoe]; norm_cast
  obtain ⟨ζ, hζ_pow, hζ_val, hζ_eval⟩ := h_roots σ ι P x hσ
    (fun i j ↦ by
      simpa only [hρ_coe, ← ofNormℓ_eq_toWithTopReal_ellVal] using toWithTopReal_le_iff.2 (hx i j))
    (by
      simpa only [hcoe, map_sum, ← ofNormℓ_eq_toWithTopReal_ellVal] using
        toWithTopReal_le_iff.2 hP)
  exact ⟨ζ, hζ_pow,
    fun j ↦ toWithTopReal_le_iff.1 (by
      simpa only [hρ_coe, ← ofNormℓ_eq_toWithTopReal_ellVal] using hζ_val j),
    fun i ↦ toWithTopReal_le_iff.1 (by
      simpa only [map_add, hcoe, ← ofNormℓ_eq_toWithTopReal_ellVal] using hζ_eval i)⟩

end New.Selmer

end
