module

public import Mathlib

@[expose] public section

/-- The Riemann Hypothesis for the Dedekind zeta function `ζ_K` of a number field `K`: `ζ_K`
continues holomorphically to `ℂ ∖ {1}`, and every zero `s ≠ 1` of the continuation with `re s > 0`
lies on the line `re s = 1/2`. The continuation is unique (identity theorem on the connected open
set `{1}ᶜ`), so `∃ f` is not a loophole. -/
def DedekindZetaZerosOnLine (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → f s = 0 → s.re = 1 / 2

/-- The Riemann Hypothesis for the Dedekind zeta function of every totally real number field. -/
def TotallyRealDedekindZetaZerosOnLine : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], DedekindZetaZerosOnLine F

/-- The Riemann Hypothesis for the Dedekind zeta function of every CM number field. -/
def CMDedekindZetaZerosOnLine : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], DedekindZetaZerosOnLine E
