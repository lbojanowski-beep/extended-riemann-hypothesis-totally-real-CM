module

public import Mathlib

/-!
# Canonical holomorphic continuation of Dirichlet series

`New.Tower.continuedLSeries a` is the canonical holomorphic continuation of the Dirichlet series
`∑ a n n^{-s}`: the unique entire continuation when one exists, otherwise the unique holomorphic
continuation to `ℂ ∖ {1}`, and `0` if there is none.

## Main definitions and results

* `New.Tower.continuedLSeries`: the canonical continuation.
* `New.Tower.continuedLSeries_eq_of_entire`, `New.Tower.continuedLSeries_eq_of_differentiableOn`:
  `continuedLSeries a` agrees with any entire (resp. holomorphic on `ℂ ∖ {1}`) continuation.
-/

@[expose] public section

namespace New.Tower

/-- Canonical holomorphic continuation of a Dirichlet series `a : ℕ → ℂ`: selects the unique entire
continuation when one exists (preserving the exact value at `s = 1`), otherwise the unique
holomorphic continuation on `ℂ \ {1}`, and `0` if none exists. -/
noncomputable def continuedLSeries (a : ℕ → ℂ) : ℂ → ℂ :=
  open Classical in
  if hE : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (f s) then
    hE.choose
  else if hO : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (f s) then
    hO.choose
  else 0

/-- Uniqueness of entire continuation for `continuedLSeries` (everywhere on `ℂ`, including `1`). -/
lemma continuedLSeries_eq_of_entire {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hsum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (f s)) :
    continuedLSeries a = f := by
  classical
  have hE : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s) :=
    ⟨f, hf, hsum⟩
  unfold continuedLSeries
  rw [dite_eq_left hE]
  obtain ⟨hg_diff, hg_sum⟩ := hE.choose_spec
  have heq : hE.choose =ᶠ[nhds (2 : ℂ)] f := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact (hg_sum z hz).unique (hsum z hz)
  have hon : Set.EqOn hE.choose f Set.univ :=
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hf.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 2) heq
  exact funext fun z ↦ hon (Set.mem_univ z)

/-- Uniqueness of holomorphic continuation on `ℂ \ {1}` for `continuedLSeries`. -/
lemma continuedLSeries_eq_of_differentiableOn {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (f s)) {s : ℂ} (hs : s ≠ 1) :
    continuedLSeries a s = f s := by
  classical
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hagree : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g ({1}ᶜ : Set ℂ) →
      (∀ z : ℂ, 1 < z.re → LSeriesHasSum a z (g z)) → g s = f s := by
    intro g hg_diff hg_sum
    have heq : g =ᶠ[nhds (2 : ℂ)] f := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      exact (hg_sum z hz).unique (hsum z hz)
    exact (hg_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
      (hf.analyticOnNhd hopen) hconn h2mem heq hs
  unfold continuedLSeries
  split_ifs with hE hO
  · exact hagree hE.choose hE.choose_spec.1.differentiableOn hE.choose_spec.2
  · exact hagree hO.choose hO.choose_spec.1 hO.choose_spec.2
  · exact absurd ⟨f, hf, hsum⟩ hO

end New.Tower
