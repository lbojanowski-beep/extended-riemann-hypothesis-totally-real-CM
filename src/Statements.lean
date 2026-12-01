module

public import Mathlib

@[expose] public section

/-- Extended Riemann Hypothesis for a number field `K`: its Dedekind zeta function `ζ_K`
continues holomorphically to `ℂ ∖ {1}`, and every zero `s ≠ 1` of the continuation with `re s > 0`
lies on the line `re s = 1/2`. The continuation is unique (identity theorem on the connected open
set `{1}ᶜ`), so `∃ f` is not a loophole. -/
def DedekindZetaZerosOnLine (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ ∧
    (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → s ≠ 1 → f s = 0 → s.re = 1 / 2

/-- Extended Riemann Hypothesis for every totally real number field. -/
def TotallyRealDedekindZetaZerosOnLine : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F], DedekindZetaZerosOnLine F

/-- Extended Riemann Hypothesis for every CM number field. -/
def CMDedekindZetaZerosOnLine : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E], DedekindZetaZerosOnLine E
