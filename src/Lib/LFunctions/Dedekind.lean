module

public import Lib.LFunctions.Basic
public import Statements
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed

@[expose] public section

noncomputable section

open Complex NumberField Set
open scoped NumberField Topology

namespace New.Tower

/-- The continued Dedekind zeta function `TauCeti.LFunctions.dedekindZetaC K` is holomorphic on
`ℂ \ {1}` and agrees with Mathlib's `NumberField.dedekindZeta K` on `Re s > 1`. -/
theorem dedekindZeta_hasContinuation (K : Type) [Field K] [NumberField K] :
    DifferentiableOn ℂ (TauCeti.LFunctions.dedekindZetaC K) ({1}ᶜ : Set ℂ) ∧
    ∀ s : ℂ, 1 < s.re → TauCeti.LFunctions.dedekindZetaC K s = NumberField.dedekindZeta K s := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta K hs⟩
  exact (TauCeti.LFunctions.analyticAt_dedekindZetaC K (mem_compl_singleton_iff.mp hs)).differentiableAt.differentiableWithinAt

/-- Zeros of `TauCeti.LFunctions.dedekindZetaC K` in the open critical strip `0 < Re s < 1`
reflect across `s ↦ 1 - s`. -/
theorem dedekindZetaC_zero_reflect (K : Type) [Field K] [NumberField K] {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1)
    (hs : TauCeti.LFunctions.dedekindZetaC K s = 0) :
    TauCeti.LFunctions.dedekindZetaC K (1 - s) = 0 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at h0
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at h1
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have h1s1 : 1 - s ≠ 1 := fun h ↦ hs0 (sub_eq_self.mp h)
  rw [TauCeti.LFunctions.dedekindZetaC_eq_mul_completedDedekindZeta K hs0 hs1] at hs
  have hdiscr : (((|NumberField.discr K| : ℤ) : ℂ)) ^ (-s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    left
    exact_mod_cast (abs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hΓℝ : (Gammaℝ s)⁻¹ ^ InfinitePlace.nrRealPlaces K ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0))
  have hΓℂ : (Gammaℂ s)⁻¹ ^ InfinitePlace.nrComplexPlaces K ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (Gammaℂ_ne_zero_of_re_pos h0))
  have hcomp : TauCeti.LFunctions.completedDedekindZeta K s = 0 := by
    rcases mul_eq_zero.mp hs with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hdiscr hΓℝ) hΓℂ)
    · exact h
  rw [TauCeti.LFunctions.dedekindZetaC_eq_mul_completedDedekindZeta K h1s0 h1s1,
    TauCeti.LFunctions.completedDedekindZeta_one_sub K s, hcomp, mul_zero]

/-- Any two holomorphic continuations of `ζ_K` to `ℂ \ {1}` agree everywhere on `ℂ \ {1}`. -/
theorem dedekindZeta_continuation_eq_dedekindZetaC (K : Type) [Field K] [NumberField K]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (heq : ∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) :
    EqOn f (TauCeti.LFunctions.dedekindZetaC K) ({1}ᶜ : Set ℂ) := by
  have hcont := dedekindZeta_hasContinuation K
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hz : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hgerm : f =ᶠ[𝓝 (2 : ℂ)] TauCeti.LFunctions.dedekindZetaC K := by
    have hhp : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hhp.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with s hs
    rw [heq s hs, hcont.2 s hs]
  exact hf.analyticOnNhd hopen |>.eqOn_of_preconnected_of_eventuallyEq
    (hcont.1.analyticOnNhd hopen) hconn hz hgerm

/-- Half-plane nonvanishing (`Re s > 1/2`, `s ≠ 1`) implies full critical-line RH for `ζ_K`. -/
theorem dedekindZetaZerosOnLine_of_nonvanishingRightOfHalf (K : Type) [Field K] [NumberField K]
    (h : DedekindZetaNonvanishingRightOfHalf K) : DedekindZetaZerosOnLine K := by
  rcases h with ⟨f, hf, heq, hne⟩
  have hfg := dedekindZeta_continuation_eq_dedekindZetaC K hf heq
  have hcont := dedekindZeta_hasContinuation K
  refine ⟨TauCeti.LFunctions.dedekindZetaC K, hcont.1, hcont.2, fun s h0 hs1 hs ↦ ?_⟩
  have hneC : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → TauCeti.LFunctions.dedekindZetaC K z ≠ 0 := by
    intro z hz hz1
    rw [← hfg (mem_compl_singleton_iff.mpr hz1)]
    exact hne z hz hz1
  by_contra hne_half
  rcases lt_or_gt_of_ne hne_half with hlt | hgt
  · have h1 : s.re < 1 := by linarith
    have hre : 1 / 2 < (1 - s).re := by simp; linarith
    have h1s1 : 1 - s ≠ 1 := fun h' ↦ by
      have : s = 0 := sub_eq_self.mp h'
      simp [this] at h0
    exact hneC (1 - s) hre h1s1 (dedekindZetaC_zero_reflect K h0 h1 hs)
  · exact hneC s hgt hs1 hs

end New.Tower
