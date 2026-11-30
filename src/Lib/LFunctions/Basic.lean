module

public import Mathlib

/-!
# Properties of Dedekind zeta functions and Hecke characters

Predicates on Dedekind zeta functions and Hecke L-functions used throughout the proof, stated with
Mathlib's `NumberField.dedekindZeta` and `NumberField.HeckeCharacter`.

## Main definitions

* `DedekindZetaNonvanishingRightOfHalf K`: the continuation of `ζ_K` has no zero `s ≠ 1` with
  `re s > 1/2`.
* `HeckeCharacterIsFiniteOrder χ`, `HeckeCharacterIsTotallyEvenOrOdd χ`: finite order and parity
  of a Hecke character.
* `HeckeLZerosOnLine χ`, `HeckeLNonvanishingRightOfHalf χ`: the Riemann Hypothesis for the Hecke
  L-function of `χ`, and its half-plane form.
-/

@[expose] public section

open NumberField

/-- Half-plane form: the continuation of `ζ_K` has no zero in `re s > 1/2` other than possibly `1`. -/
def DedekindZetaNonvanishingRightOfHalf (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → f s ≠ 0

/-- `χ` has finite order. -/
def HeckeCharacterIsFiniteOrder {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1

/-- `χ` is totally even (`χ_v(-1) = 1` at every infinite place) or totally odd (`χ_v(-1) = -1` at
every infinite place). For totally real `K` every infinite place is real. -/
def HeckeCharacterIsTotallyEvenOrOdd {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) : Prop :=
  (∀ v : InfinitePlace K, χ (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v (-1)) = 1) ∨
  (∀ v : InfinitePlace K, χ (NumberField.IdeleClassGroup.ofCompletion (𝓞 K) K v (-1)) = -1)

/-- RH for the Hecke L-function of `χ`: its Euler product (Mathlib's `HeckeCharacter.LFunction`)
converges to `f s` for `re s > 1`, `f` is holomorphic on `ℂ ∖ {1}`, and its zeros in the open
critical strip lie on `re s = 1/2`. -/
def HeckeLZerosOnLine {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.LFunction s (f s)) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 → f s = 0 → s.re = 1 / 2

/-- Half-plane form: the continuation of the Hecke L-function of `χ` has no zero in `re s > 1/2`
other than possibly `1`. -/
def HeckeLNonvanishingRightOfHalf {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.LFunction s (f s)) ∧
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → f s ≠ 0
