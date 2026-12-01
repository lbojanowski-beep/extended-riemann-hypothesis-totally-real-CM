module

public import Lib.GLn.SchurModule.SchurOrthogonality
public import Lib.Weil.Construction.ThetaJets
import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic

/-!
# Weights of regular parameters and bounds on boxes

Thin wrappers over `TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter`.
-/

@[expose] public section

noncomputable section

open Finset Fintype

namespace New.General.Exchange
open New New.Exchange

variable {Φ n : Type} [Fintype Φ] [Fintype n]

private lemma isHCParam_iff_isDoubledHCParameter {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ} :
    IsHCParam κ e l ↔ ∀ w : Φ, TauCeti.IsDoubledHCParameter (κ w) (e w) (l w) := by
  have h_eq (w : Φ) (p : ℕ) :
      hcParameter κ e (Fintype.card n) w p = TauCeti.doubledHCParameter (Fintype.card n) (κ w) (e w) p := by
    simp [hcParameter, diagramWeight_apply, TauCeti.doubledHCParameter_eq]
  simp [IsHCParam, TauCeti.isDoubledHCParameter_iff, h_eq]

/-- If `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)` (`IsHCParam`), where
`κ w h` is the number of columns of height `h` at the place `w : Φ`, and `|l w i| ≤ β` for all `w`
and `i`, then `κ` has at most `card Φ * card n * β` boxes in columns of height below `card n`. -/
lemma boxes_le_card_mul_of_isHCParam {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} (hβ : ∀ (w : Φ) (i : n), |l w i| ≤ β) :
    boxes κ (Fintype.card n) ≤ Fintype.card Φ * Fintype.card n * β := by
  simpa only [boxes, TauCeti.boxesBelow_def] using
    TauCeti.sum_boxesBelow_le (isHCParam_iff_isDoubledHCParameter.1 hl) hβ

/-- Let `n` be nonempty. If `l` is twice the Harish-Chandra parameter of the weight `(κ, e)` and
`|l w i| ≤ β` for all `i`, then the power of the determinant at `w` satisfies `|e w| ≤ β`. -/
lemma natAbs_le_of_isHCParam [Nonempty n] {κ : Φ → ℕ → ℕ} {e : Φ → ℤ} {l : Φ → n → ℤ}
    (hl : IsHCParam κ e l) {β : ℕ} {w : Φ} (hβ : ∀ i : n, |l w i| ≤ β) : (e w).natAbs ≤ β := by
  have h := (isHCParam_iff_isDoubledHCParameter.1 hl w).abs_le hβ
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- Let each `l w` be a parameter of gap `c` for the signs `s`, and let
`e w ≤ l w i / 2 + card n / 2` for all `i` (integer divisions). Then `l` is twice the Harish-Chandra
parameter of a weight with column multiplicities `f` and determinant power `e w + f w (card n)`. -/
lemma exists_isHCParam_of_le {s : n → ℤˣ} (κ : Φ → ℕ → ℕ) {e : Φ → ℤ} {c : ℕ} {l : Φ → n → ℤ}
    (hc : ∀ w : Φ, (toHCParam s (l w)).HasGap c)
    (he_le : ∀ (w : Φ) (i : n), e w ≤ l w i / 2 + Fintype.card n / 2) :
    ∃ f : Φ → ℕ → ℕ,
      IsHCParam f (fun w : Φ ↦ e w + f w (Fintype.card n)) l ∧
      ∀ w : Φ, ∀ k > Fintype.card n, f w k = κ w k := by
  have h_exists (w : Φ) :=
    TauCeti.exists_isDoubledHCParameter_of_le (l := l w) (hc w).injective (hc w).parity (e₀ := e w)
      (fun i ↦ by
        have hpar : (l w i + Fintype.card n - 1) % 2 = 0 := Int.even_iff.1 ((hc w).parity i)
        have hle := he_le w i
        omega)
      (κ w)
  choose f h_high h_param using h_exists
  exact ⟨f, isHCParam_iff_isDoubledHCParameter.2 h_param, h_high⟩

/-- If every `l w` is a parameter of gap `c` for the signs `s` (in particular, its entries are
distinct and have the parity of `card n - 1`), then `l` is twice the Harish-Chandra parameter of
some weight `(κ, e)`. -/
lemma exists_isHCParam_of_hasGap {s : n → ℤˣ} {c : ℕ} {l : Φ → n → ℤ}
    (hc : ∀ w : Φ, (toHCParam s (l w)).HasGap c) :
    ∃ (κ : Φ → ℕ → ℕ) (e : Φ → ℤ), IsHCParam κ e l := by
  choose κ e h_param using fun w : Φ ↦
    TauCeti.exists_isDoubledHCParameter (hc w).injective (hc w).parity
  exact ⟨κ, e, isHCParam_iff_isDoubledHCParameter.2 h_param⟩

end New.General.Exchange

end
