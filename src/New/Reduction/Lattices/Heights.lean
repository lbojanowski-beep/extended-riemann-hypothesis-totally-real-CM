module

public import Aesop.BuiltinRules
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula
public import Lib.General.NumberTheory.ImaginaryQuadraticField
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Height bounds for families over pairs

Heights of families of complex numbers indexed by the pairs `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l`. The pairs (`TauCeti.PrimePadicIso`), the bound `TauCeti.PrimePadicIso.HeightLe y c`,
its calculus (`HeightLe.of_mul_le`, `mono`, `rpow_mul`, `inv_const`, `mul`, `prod`, `pow`), and
the product formula (`HeightLe.nonneg_of_one`) are all provided by Tau Ceti
(`TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula`).

This file adds two project helpers:
* `TauCeti.PrimePadicIso.HeightLe.of_le`: a height bound from `l`-adic bounds alone.
* `New.isAlgebraic_of_bounded_real_orbits`: algebraicity from bounded real parts of automorphism
  orbits (used by `New.Reduction.Lattices.AvgHeights`).
-/

@[expose] public section

open Real

namespace New

export TauCeti (PrimePadicIso)
export TauCeti.PrimePadicIso (HeightLe)

variable {c : ℝ} {y : PrimePadicIso → ℂ}

/-- If reals `e l` have sum at most `c` over every finite set of primes, and `y ι` has `l`-adic norm
at most `exp (e l)` under `ι.iso` for every pair `ι` of a prime `l = ι.prime` and an isomorphism
`ι.iso : ℂ ≃+* ℚ̄_l`, then the family `y` has height at most `c`. The `e l` may have any sign. -/
lemma _root_.TauCeti.PrimePadicIso.HeightLe.of_le {e : ℕ → ℝ}
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe y c :=
  .of_mul_le (α := 0) one_ne_zero (by simp) e (by simpa using h_norm) (by simpa using h_sum)

/-- If the real parts of the iterates of `x` under each automorphism of `ℂ` over `K` are bounded
above, then `x` is algebraic over `K`. A transcendental `x` has an automorphism taking it to
`x + 1`, whose iterates take it to `x + n`. -/
lemma isAlgebraic_of_bounded_real_orbits {K : Type*} [Field K] [Algebra K ℂ] {x : ℂ}
    (h : ∀ σ : ℂ ≃ₐ[K] ℂ, ∃ b : ℝ, ∀ n : ℕ, ((σ ^ n) x).re ≤ b) : IsAlgebraic K x := by
  by_contra hx
  obtain ⟨σ, hσ⟩ := (show Transcendental K x from hx).exists_algEquiv_apply_eq_add_one
  obtain ⟨b, hb⟩ := h σ
  have shift (n : ℕ) : (σ ^ n) x = x + n := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', AlgEquiv.mul_apply, ih, hσ, add_comm, add_left_comm]
  obtain ⟨n, hn⟩ := exists_nat_gt (b - x.re)
  have hle : x.re + n ≤ b := by simpa only [shift, Complex.add_re, Complex.natCast_re] using hb n
  linarith

end New
