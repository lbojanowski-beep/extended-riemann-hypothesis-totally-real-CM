module

import Mathlib.Algebra.Order.Star.Int
import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import Lib.DiscreteSeries.Theta.FockDualPair

/-!
# The block rule for corresponding parameters

The block rule compares two discrete series parameters at one place through their shifted entries.
This file proves that it is equivalent to matching for the oscillator pair, that it is kept by a
swap, a negation and a shift, and gives its form for a pair with one character. In the code all
entries are doubled, so that they are integers.

Notions from other files:
* `HCParam s`: an integer vector l = 2λ indexed by the domain of the signs s; `toHCParam s l` is l
  read as such a vector.
* `HasGap h`: the entries of l are distinct, of the parity of n − 1 for n entries, and those of
  opposite signs differ by at least 2h.
* `FockDualPair.std t s γ δ`: the oscillator pair with rows for the signs t, columns for the signs
  s, row shift γ and column shift δ + n' for n' rows (the constants added on the diagonal).
* `IsMatch`: both parameters have gap 500(n+n')³ and each row and each column is either matched,
  with a sign condition, or lies in the central range left by the difference of the ranks.
* `centeredParam`: the entry of a row less twice the row shift, plus the number of columns; `swap`
  exchanges rows and columns.
* `IsMatchedPair`: the centred entries of a row and a column are opposite, and their signs times the
  centred row entry exceed the absolute difference of the ranks.

## Relation to the literature

Known result: the shape of the theta correspondence of discrete series parameters. Only statements
about the parameters, as integer vectors, are proved here. Sources: J.-S. Li, Theta lifting for
unitary representations with nonzero cohomology, Duke Math. J. 61 (1990); A. Paul, First occurrence
for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999), 636–657.
-/

@[expose] public section

noncomputable section

namespace New

open Fintype Finset

/-- The block [d] = ((d−1)/2, (d−3)/2, …, (1−d)/2), with its entries doubled. -/
def doubledBlock (d : ℕ) : Finset ℤ :=
  (range d).image fun b : ℕ ↦ (d : ℤ) - 1 - 2 * b

/-- The block e + [d] of length d and centre e, with its entries doubled. -/
def centeredBlock (e : ℤ) (d : ℕ) : Finset ℤ :=
  (doubledBlock d).image fun x : ℤ ↦ 2 * e + x

/-- Twice the entries of a parameter λ, l = 2λ, shifted by minus the weight of the other space's
character: for m the rank of the other space and γ = wt χ + m/2 this is l − 2γ + m. -/
def shiftedEntry {ι : Type} (γ : ℤ) (m : ℕ) (l : ι → ℤ) (i : ι) : ℤ :=
  l i - 2 * γ + m

/-- The block rule at one place, for spaces S, T of ranks n, n' with signs s, t, parameters
l = 2λ, l' = 2λ', and γ = wt χ_S + n/2, γ' = wt χ_T + n'/2. It compares the entries of λ shifted
by −wt χ_T with those of λ' shifted by −wt χ_S. -/
structure IsBlockRule {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
    (γ γ' : ℤ) (l : HCParam s) (l' : HCParam t) : Prop where
  /-- λ has distinct entries in (n−1)/2 + ℤ, and those of opposite signs differ by at least
  500(n+n')³. -/
  hasGap_left : l.HasGap (500 * (card n + card n') ^ 3)
  /-- λ' has distinct entries in (n'−1)/2 + ℤ, and those of opposite signs differ by at least
  500(n+n')³. -/
  hasGap_right : l'.HasGap (500 * (card n + card n') ^ 3)
  /-- If n ≤ n', the shifted entries for T are those for S together with the block [n'−n]. -/
  entries_of_le : card n ≤ card n' →
    univ.image (shiftedEntry γ (card n) l') =
      univ.image (shiftedEntry γ' (card n') l) ∪ doubledBlock (card n' - card n)
  /-- If n' ≤ n, the shifted entries for S are those for T together with the block [n−n']. -/
  entries_of_ge : card n' ≤ card n →
    univ.image (shiftedEntry γ' (card n') l) =
      univ.image (shiftedEntry γ (card n) l') ∪ doubledBlock (card n - card n')
  /-- A positive shifted entry that occurs on both spaces has the same sign on S and T. -/
  sign_of_pos : ∀ (c : n) (r : n'), shiftedEntry γ' (card n') l c = shiftedEntry γ (card n) l' r →
    0 < shiftedEntry γ' (card n') l c → s c = t r
  /-- A negative shifted entry that occurs on both spaces has opposite signs on S and T. -/
  sign_of_neg : ∀ (c : n) (r : n'), shiftedEntry γ' (card n') l c = shiftedEntry γ (card n) l' r →
    shiftedEntry γ' (card n') l c < 0 → s c = -t r

private lemma doubledBlock_eq_tauCeti (d : ℕ) :
    doubledBlock d = TauCeti.DiscreteSeries.doubledBlock d := by
  rw [doubledBlock, TauCeti.DiscreteSeries.doubledBlock_def]

private lemma centeredBlock_eq_tauCeti (e : ℤ) (d : ℕ) :
    centeredBlock e d = TauCeti.DiscreteSeries.centeredBlock e d := by
  rw [centeredBlock, TauCeti.DiscreteSeries.centeredBlock_def, doubledBlock_eq_tauCeti]

private lemma shiftedEntry_eq_tauCeti {ι : Type} (γ : ℤ) (m : ℕ) (l : ι → ℤ) :
    shiftedEntry γ m l = TauCeti.DiscreteSeries.shiftedEntry γ m l :=
  funext fun i ↦ by rw [shiftedEntry, TauCeti.DiscreteSeries.shiftedEntry_def]

private lemma hasGap_iff_tauCeti {ι : Type} [Fintype ι] {s : ι → ℤˣ} {l : HCParam s} {g : ℕ} :
    l.HasGap g ↔ TauCeti.DiscreteSeries.HasGap g s l :=
  ⟨fun h ↦ ⟨h.injective, h.parity, h.gap⟩, fun h ↦ ⟨h.injective, h.parity, h.gap_le⟩⟩

/-- The points of (d−1)/2 + ℤ of modulus below d/2 form [d]; here all is doubled. -/
lemma mem_doubledBlock {d : ℕ} {x : ℤ} :
    x ∈ doubledBlock d ↔ |x| < d ∧ Even (x + d - 1) := by
  rw [doubledBlock_eq_tauCeti, TauCeti.DiscreteSeries.mem_doubledBlock]

lemma mem_centeredBlock {e y : ℤ} {d : ℕ} :
    y ∈ centeredBlock e d ↔ ∃ b : ℕ, b < d ∧ y = 2 * e + d - 1 - 2 * b := by
  simp only [centeredBlock, doubledBlock, Finset.image_image, Finset.mem_image, Finset.mem_range,
    Function.comp_apply]
  exact exists_congr fun b ↦ and_congr_right fun _ ↦ by omega

/-- A doubled entry of the block has distance less than its length from the doubled centre,
and parity opposite to its length. -/
lemma mem_centeredBlock_iff_abs_lt_and_odd {e y : ℤ} {d : ℕ} :
    y ∈ centeredBlock e d ↔ |y - 2 * e| < d ∧ Odd (y + d) := by
  rw [centeredBlock_eq_tauCeti, TauCeti.DiscreteSeries.mem_centeredBlock,
    TauCeti.DiscreteSeries.mem_doubledBlock, Int.even_iff, Int.odd_iff]
  exact and_congr_right fun _ ↦ by omega

lemma card_centeredBlock (e : ℤ) (d : ℕ) : (centeredBlock e d).card = d := by
  rw [centeredBlock_eq_tauCeti, TauCeti.DiscreteSeries.card_centeredBlock]

/-- Negation sends the block e + [d] to the block −e + [d]. -/
lemma image_neg_centeredBlock (e : ℤ) (d : ℕ) :
    (centeredBlock e d).image Neg.neg = centeredBlock (-e) d := by
  simp only [centeredBlock_eq_tauCeti, TauCeti.DiscreteSeries.image_neg_centeredBlock]

section BlockRule
variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {γ γ' : ℤ} {l : HCParam s} {l' : HCParam t}

private lemma isBlockRule_iff_tauCeti :
    IsBlockRule γ γ' l l' ↔
      TauCeti.DiscreteSeries.IsBlockRule (500 * (card n + card n') ^ 3) s t γ γ' l l' := by
  constructor
  · intro h
    refine ⟨⟨hasGap_iff_tauCeti.1 h.hasGap_left, hasGap_iff_tauCeti.1 h.hasGap_right⟩,
      fun hle ↦ by simpa only [← shiftedEntry_eq_tauCeti, ← doubledBlock_eq_tauCeti]
        using h.entries_of_le hle,
      fun hge ↦ by simpa only [← shiftedEntry_eq_tauCeti, ← doubledBlock_eq_tauCeti]
        using h.entries_of_ge hge,
      fun c r heq hpos ↦ h.sign_of_pos c r
        (by simpa only [shiftedEntry_eq_tauCeti] using heq)
        (by simpa only [shiftedEntry_eq_tauCeti] using hpos),
      fun c r heq hneg ↦ h.sign_of_neg c r
        (by simpa only [shiftedEntry_eq_tauCeti] using heq)
        (by simpa only [shiftedEntry_eq_tauCeti] using hneg)⟩
  · intro h
    refine ⟨hasGap_iff_tauCeti.2 h.left, hasGap_iff_tauCeti.2 h.right,
      fun hle ↦ by simpa only [shiftedEntry_eq_tauCeti, doubledBlock_eq_tauCeti]
        using h.entries_of_le hle,
      fun hge ↦ by simpa only [shiftedEntry_eq_tauCeti, doubledBlock_eq_tauCeti]
        using h.entries_of_ge hge,
      fun c r heq hpos ↦ h.sign_of_pos c r
        (by simpa only [← shiftedEntry_eq_tauCeti] using heq)
        (by simpa only [← shiftedEntry_eq_tauCeti] using hpos),
      fun c r heq hneg ↦ h.sign_of_neg c r
        (by simpa only [← shiftedEntry_eq_tauCeti] using heq)
        (by simpa only [← shiftedEntry_eq_tauCeti] using hneg)⟩

private lemma isMatch_iff_tauCeti :
    IsMatch (.std t s γ (-γ')) l' (-l) ↔
      TauCeti.DiscreteSeries.IsMatching (500 * (card n + card n') ^ 3) s t γ γ' l l' := by
  have hrow (r : n') : FockDualPair.centeredParam (.std t s γ (-γ')) l' r =
      TauCeti.DiscreteSeries.shiftedEntry γ (card n) l' r := by
    rw [← shiftedEntry_eq_tauCeti]; rfl
  have hcol (c : n) : (FockDualPair.std t s γ (-γ')).swap.centeredParam (-l) c =
      -TauCeti.DiscreteSeries.shiftedEntry γ' (card n') l c := by
    rw [← shiftedEntry_eq_tauCeti]; simp only [shiftedEntry, FockDualPair.centeredParam, Pi.neg_apply]
    ring
  have hpair (r : n') (c : n) :
      IsMatchedPair (.std t s γ (-γ')) l' (-l) r c ↔
        TauCeti.DiscreteSeries.shiftedEntry γ (card n) l' r =
          TauCeti.DiscreteSeries.shiftedEntry γ' (card n') l c ∧
          |(card n' : ℤ) - card n| <
            (t r * s c : ℤˣ) * TauCeti.DiscreteSeries.shiftedEntry γ (card n) l' r := by
    rw [IsMatchedPair, hcol, hrow, neg_neg]
    simp [pairSign]
  constructor
  · intro h
    refine ⟨⟨hasGap_iff_tauCeti.1 (by simpa [neg_neg, add_comm] using h.hasGap_column.neg),
        hasGap_iff_tauCeti.1 (by simpa [add_comm] using h.hasGap_row)⟩,
      fun r ↦ by simpa only [hpair, hrow] using h.left r,
      fun c ↦ by simpa only [hpair, hcol, abs_neg] using h.right c⟩
  · intro h
    refine ⟨by simpa [add_comm] using hasGap_iff_tauCeti.2 h.right,
      by simpa [add_comm] using (hasGap_iff_tauCeti.2 h.left).neg,
      fun r ↦ by simpa only [hpair, hrow] using h.right_matched_or_central r,
      fun c ↦ by simpa only [hpair, hcol, abs_neg] using h.left_matched_or_central c⟩

/-- The block rule is symmetric: for spaces S, T of ranks n, n' with signs s, t, parameters l = 2λ,
l' = 2λ', and γ = wt χ_S + n/2, γ' = wt χ_T + n'/2, if `IsBlockRule γ γ' l l'` holds then so does
`IsBlockRule γ' γ l' l`, with the roles of the two spaces exchanged. -/
theorem IsBlockRule.symm (h : IsBlockRule γ γ' l l') : IsBlockRule γ' γ l' l := by
  rw [isBlockRule_iff_tauCeti, add_comm]
  exact (isBlockRule_iff_tauCeti.1 h).symm

/-- If n ≤ n' and λ', −λ match for the oscillator pair, then each column c is matched with a row r:
the doubled shifted entries agree, and t_r s_c times them exceeds n'−n. -/
lemma IsMatch.exists_row_of_le (h : IsMatch (.std t s γ (-γ')) l' (-l)) (hle : card n ≤ card n')
    (c : n) :
    ∃ r : n', shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
      |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r := by
  simpa only [shiftedEntry_eq_tauCeti] using (isMatch_iff_tauCeti.1 h).exists_right_of_le hle c

/-- Parameters λ, λ' on (S, T) satisfy the block rule for γ, γ' if and only if λ', −λ match for the
oscillator pair with rows for T and columns for S. -/
theorem isBlockRule_iff_isMatch :
    IsBlockRule γ γ' l l' ↔ IsMatch (.std t s γ (-γ')) l' (-l) := by
  rw [isBlockRule_iff_tauCeti, isMatch_iff_tauCeti, TauCeti.DiscreteSeries.isBlockRule_iff_isMatching]

/-- The block rule `IsBlockRule γ γ' l l'` is stated for spaces S, T of ranks n, n' with signs s, t,
doubled parameters l = 2λ, l' = 2λ', and γ = wt χ_S + n/2, γ' = wt χ_T + n'/2. It compares the
entries of λ shifted by −wt χ_T with those of λ' shifted by −wt χ_S. If it holds, then −λ, −λ'
satisfy it on (S⁻, T) for n − γ, n' − γ', that is, for the inverse characters: shifted entries and
the signs of S are negated. Here S⁻ is S with all signs negated, and `toHCParam s l` is l read as a
parameter for the signs s. -/
theorem IsBlockRule.neg (h : IsBlockRule γ γ' l l') :
    IsBlockRule (card n - γ) (card n' - γ') (toHCParam (-s) (-l)) (toHCParam t (-l')) :=
  isBlockRule_iff_tauCeti.2 (isBlockRule_iff_tauCeti.1 h).neg

/-- If γ and γ' are raised by integers u and u', then λ + u' and λ' + u still satisfy the block
rule: the shifted entries do not change. -/
theorem IsBlockRule.shift (h : IsBlockRule γ γ' l l') (u u' : ℤ) :
    IsBlockRule (γ + u) (γ' + u') (toHCParam s fun c : n ↦ l c + 2 * u')
      (toHCParam t fun r : n' ↦ l' r + 2 * u) :=
  isBlockRule_iff_tauCeti.2 ((isBlockRule_iff_tauCeti.1 h).shift u u')

/-- The block rule for n ≤ n', recentred at an integer e, with offsets p = n − 2γ + 2e and
p' = n' − 2γ' + 2e: both parameters have gap 500(n+n')³, the entries l' + p are the l + p'
together with the doubled entries of the block e + [n'−n], and where an l c + p' equals an
l' r + p, the signs of c and r differ exactly if this number is below 2e. -/
theorem isBlockRule_iff_of_offsets {e p p' : ℤ} (hle : card n ≤ card n')
    (hp : (card n : ℤ) - 2 * γ = p - 2 * e) (hp' : (card n' : ℤ) - 2 * γ' = p' - 2 * e) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r + p) =
        univ.image (fun c : n ↦ l c + p') ∪
          centeredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c + p' = l' r + p → (s c ≠ t r ↔ l c + p' < 2 * e) := by
  rw [isBlockRule_iff_tauCeti, TauCeti.DiscreteSeries.isBlockRule_iff_of_offsets hle hp hp',
    centeredBlock_eq_tauCeti]
  exact ⟨fun ⟨hval, hent, hsign⟩ ↦ ⟨hasGap_iff_tauCeti.2 hval.left, hasGap_iff_tauCeti.2 hval.right,
      hent, hsign⟩,
    fun ⟨hl, hl', hent, hsign⟩ ↦ ⟨⟨hasGap_iff_tauCeti.1 hl, hasGap_iff_tauCeti.1 hl'⟩, hent, hsign⟩⟩

/-- The block rule (`IsBlockRule`) for n ≤ n' when γ = e + ⌊n/2⌋ and γ' = e + ⌊n'/2⌋, as for
characters whose weights for spaces of ranks n, n' are e less the fractional parts of n/2, n'/2. It
holds iff four conditions hold. The doubled parameters l = 2λ, l' = 2λ' have gap 500(n+n')³
(distinct entries ≡ card − 1 mod 2, |λ i − λ j| ≥ gap when signs differ). The entries l' + (n mod 2)
are the l + (n' mod 2) together with `centeredBlock e (n'−n)`, the doubled entries of the block of
length n'−n centred at e. A column c and a row r with a common entry have s c ≠ t r exactly if it is
below 2e. -/
theorem isBlockRule_iff_of_character {e : ℤ} (hle : card n ≤ card n')
    (hγ : γ = e + (card n : ℤ) / 2) (hγ' : γ' = e + (card n' : ℤ) / 2) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r + (card n : ℤ) % 2) =
        univ.image (fun c : n ↦ l c + (card n' : ℤ) % 2) ∪
          centeredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c + (card n' : ℤ) % 2 = l' r + (card n : ℤ) % 2 →
        (s c ≠ t r ↔ l c + (card n' : ℤ) % 2 < 2 * e) :=
  isBlockRule_iff_of_offsets hle (by omega) (by omega)

/-- The block rule for n ≤ n' when γ = e + ⌈n/2⌉ and γ' = e + ⌈n'/2⌉, as for characters whose
weights for spaces of ranks n, n' are e plus the fractional parts of n/2, n'/2. It holds iff three
conditions hold. First, both parameters have gap 500(n+n')³. Second, the entries of l' − (n mod 2)
are those of l − (n' mod 2) together with those of `centeredBlock e (n'−n)` = {2e + d−1, 2e + d−3,
…, 2e + 1−d} for d = n'−n (the block e + [d], doubled). Third, whenever l_c − (n' mod 2) = l'_r − (n
mod 2), s_c ≠ t_r exactly if this common entry is below 2e. -/
theorem isBlockRule_iff_of_character_conj {e : ℤ} (hle : card n ≤ card n')
    (hγ : γ = e + ((card n : ℤ) + 1) / 2) (hγ' : γ' = e + ((card n' : ℤ) + 1) / 2) :
    IsBlockRule γ γ' l l' ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      univ.image (fun r : n' ↦ l' r - (card n : ℤ) % 2) =
        univ.image (fun c : n ↦ l c - (card n' : ℤ) % 2) ∪
          centeredBlock e (card n' - card n) ∧
      ∀ (c : n) (r : n'), l c - (card n' : ℤ) % 2 = l' r - (card n : ℤ) % 2 →
        (s c ≠ t r ↔ l c - (card n' : ℤ) % 2 < 2 * e) := by
  have hp : (card n : ℤ) - 2 * γ = -((card n : ℤ) % 2) - 2 * e := by omega
  have hp' : (card n' : ℤ) - 2 * γ' = -((card n' : ℤ) % 2) - 2 * e := by omega
  simpa only [sub_eq_add_neg] using isBlockRule_iff_of_offsets (l := l) (l' := l') hle hp hp'

end BlockRule

end New

end
