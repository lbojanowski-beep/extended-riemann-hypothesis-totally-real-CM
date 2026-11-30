module

import Mathlib.Data.Rat.Cast.OfScientific
public import New.UpperBound.Divisibility.JetExponent
import New.Reduction.Data.Sizes
import New.Reduction.MarkedPrimes

/-!
# Marked primes above `p`, full marks and the scaled Hecke operator

Fix a prime `p` and an embedding `ι : ℂ → ℂ_[p]`. Each infinite place of `E` then induces a prime
above `p`. A finite set `Λ` of such primes is marked if it is disjoint from its conjugate and each
member is induced by an a-place; the definition also asks that `p` be exceptional and below `x₁`.
A *full mark* is a marked set that contains, for each a-place, the prime it induces or the
conjugate of that prime.
This file shows that a full mark exists and defines, with `A_𝔩` the number
`New.Data.heckeScalingExponent` of a prime `𝔩`, a scaled Hecke operator on the space
`D.SourceForm` of source forms.

## Main definitions and results

* `New.Data.IsFullMark`: a marked set that meets each pair of a prime induced by an a-place and its
  conjugate.
* `New.Data.exists_isFullMark`: a full mark exists for every exceptional `p < x₁`.
* `New.Data.IsMarked.scaledHeckeOperator`: the operator `p ^ A_𝔩 • T_{𝔩,𝔯}` at a marked prime, on
  the space of source forms.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` whose class in `(ℤ/q₁)ˣ` is `1`
  modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` alone: `(p/d) = -1`,
  `p ≢ ±1` modulo `m`, and the order `o₀` of `-p` modulo `q₀` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
* `New.placeOfEmb`: The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric
  normed field over `ℚ_p`: the centre on the integers of `E` of the valuation ring
  `{x : E | ‖σ x‖ ≤ 1}`.
* `New.Data.placeOfInt`: The infinite place of E named by the class of the integer ν modulo q₁ if ν
  is prime to q₁, and the identity place otherwise.
* `New.Data.lowColumns`: the number of columns at `τ` of height below `n_{j+1}` and different
  from `1`.
-/

@[expose] public section

noncomputable section

namespace New.General.Data
open New

/-! ## Induced primes and marked sets -/

section MarkedDefs

open Finset

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  (Λ : Finset (FinPlace D.E))

/-- The prime of `E` above `p` induced by the embedding `ι ∘ σ` of `E` into `ℂ_p`, where the
infinite place `σ` is read as the embedding of `E` into `ℂ` that the CM type selects. -/
def inducedPlace (σ : D.Φ) : FinPlace D.E := placeOfEmb (ιₚ.comp (Φ σ))

/-- A marked set of primes of `E` at `ι`: `Λ` is disjoint from its complex conjugate, and each prime
of `Λ` is induced by an a-place. Moreover `p` is exceptional and below `x₁`. -/
structure IsMarked where
  /-- `Λ` is disjoint from its complex conjugate. -/
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  /-- `p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- Each prime of `Λ` is induced by an a-place. -/
  induced_by_aPlace : ∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, inducedPlace τ = l
  /-- `p` is below `x₁` and `χ_K(p) ≠ 1`. -/
  isSmallNonsplit : D.IsSmallNonsplit p

/-- A full mark: a marked set that contains, for each a-place `τ`, the prime induced by `τ` or its
conjugate. -/
structure IsFullMark extends D.IsMarked Λ where
  /-- For each a-place, `Λ` contains its induced prime or the conjugate of that prime. -/
  mem_or_star_mem : ∀ τ ∈ D.aPlaces, inducedPlace τ ∈ Λ ∨ star (inducedPlace τ) ∈ Λ

/-- The module of integral source forms: the elements of `D.SourceForm` of gauge at most `1`. -/
abbrev integralSourceForms : Submodule embValRing D.SourceForm :=
  (integralFormsAt D.SourceForm 1).comap (D.SourceForm.subtype.restrictScalars embValRing)

open scoped Classical in
/-- The places inducing a prime of `Λ`: the infinite places of `E` whose induced prime above `p`
lies in `Λ`. -/
abbrev placesInducing : Finset D.Φ := {σ : D.Φ | inducedPlace σ ∈ Λ}

open scoped Classical in
/-- The places inducing the conjugate of a prime of `Λ`: the infinite places of `E` whose induced
prime above `p` is conjugate to a prime of `Λ`. -/
abbrev placesInducingConj : Finset D.Φ := {σ : D.Φ | star (inducedPlace σ) ∈ Λ}

open scoped Classical in
/-- The number `A_𝔩`: the integer `D.a` times the number of a-places (places of class `1` modulo
`q₀`) that induce the prime `𝔩` at `ι`. -/
def heckeScalingExponent (l : FinPlace D.E) : ℕ := D.a * #{τ ∈ D.aPlaces | inducedPlace τ = l}

/-- The numbers `A_𝔩` for `𝔩 ∈ Λ` add up to `a` times the number of a-places whose induced prime
lies in `Λ`. -/
lemma sum_heckeScalingExponent : ∑ l ∈ Λ,
  heckeScalingExponent l = D.a * #(D.aPlaces ∩ placesInducing Λ) := by
  classical
  simp only [heckeScalingExponent, ← mul_sum, inter_filter, inter_univ]
  -- The `convert` only matches the decidability instances of the two filters.
  convert congrArg (D.a * ·) (sum_card_fiberwise_eq_card_filter D.aPlaces Λ inducedPlace) using 4

end MarkedDefs

/-! ## Existence and properties of marked sets above a non-split prime -/

section MarkedPrimes

open Finset _root_.New.Parameters _root_.New.General.Parameters Real Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [hq : Fact p.Prime]

/-- An exceptional prime is inert in `K`: its Legendre symbol `(p/d)` is `-1`. -/
lemma IsExceptional.chiK_eq_neg_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : chiK P.d p = -1 := h.1

/-- For an exceptional prime `p` the base orbit length `o₀` is odd. -/
lemma IsExceptional.odd_o₀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h : D.IsExceptional p) : Odd (D.o₀ p) :=
  h.2.2.1

/-- `D.ceilLogLifts p`, the least natural number `k` with `m ≤ p ^ k`, is at most `D.towerExp`, the
exponent `s` with `2 ^ s = m ^ 22`. -/
lemma ceilLogLifts_le_towerExp : D.ceilLogLifts p ≤ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  refine clog_le_of_le_pow (hm.trans_le ?_)
  exact (Nat.pow_le_pow_right two_pos (by lia)).trans (Nat.pow_le_pow_left hq.out.two_le D.towerExp)

/-- The least `r` with `m ≤ p ^ r` is at most `l₀`, the least power of `3` above `27 s`, because
`m ≤ 2 ^ l₀`. -/
lemma ceilLogLifts_le_l₀ : D.ceilLogLifts p ≤ l₀ D.towerExp := by
  refine clog_le_of_le_pow ?_
  calc D.m ≤ D.m ^ 594 := Nat.le_self_pow (by norm_num) _
    _ ≤ 2 ^ l₀ D.towerExp := D.m_pow_le_two_pow_l₀
    _ ≤ p ^ l₀ D.towerExp := Nat.pow_le_pow_left hq.out.two_le _

/-- The number `ceilLogLifts p`, the least `𝔯` with `m ≤ p ^ 𝔯`, is bounded in order of magnitude by
`log (log x₁)`: it is at most `s` (`ceilLogLifts_le_towerExp`). -/
instance : D.HasLogUpper (D.ceilLogLifts p) (Real.log D.logX₁) :=
  D.hasLogUpper_of_le (A := D.towerExp) ceilLogLifts_le_towerExp

/-- A non-split prime `p < x₁` divides neither `D.M` (the product of the two level primes
`D.levelPrime i`) nor `D.M * D.N`, and differs from `N`: the prime factors of `D.M * D.N` are at
least `x₁`. -/
lemma IsSmallNonsplit.not_dvd_M_mul_N (h : D.IsSmallNonsplit p) :
    ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N := by
  have hN : D.x₁ ≤ D.N := D.le_of_hasLogBound
  have hg (i : Fin 2) : D.x₁ ≤ D.levelPrime i := D.le_of_hasLogBound
  have h_ne : p ≠ D.levelPrime 0 ∧ p ≠ D.levelPrime 1 ∧ p ≠ D.N := by grind [h.1]
  grind [M, hq.out, levelPrime_prime, N_prime, Nat.Prime.dvd_mul, Nat.prime_dvd_prime_iff_eq]

variable (D) [PadicPlace p]

/-! ### Induced primes, `MarkedPlaceContext`, and the existence of a marked set -/

/-- The prime induced by an infinite place lies above `p`. -/
lemma p_mem_inducedPlace (σ : D.Φ) : ↑p ∈ (D.inducedPlace σ).asIdeal := natCast_mem_placeOfEmb _

section MarkedContext

open scoped Classical

/-- Instantiation of the `CommGroup`-free `New.Tower.MarkedPlaceContext` for an inert prime `p`
and a fixed `p`-adic place `[PadicPlace p]`. -/
private def markedPlaceContext (h_inert : chiK P.d p = -1) :
    New.Tower.MarkedPlaceContext D.Φ (P.M'' →ₐ[ℚ] ℂ) (FinPlace D.E) := by
  have hq₁_ndvd : ¬p ∣ P.q₁ D.towerExp := fun h ↦
    (not_dvd_q₁_mul_d_of_inert h_inert) (h.mul_right P.d)
  have h_conj_ne : P.conjM'' P.ν₀'' ≠ P.ν₀'' := by
    intro h_eq
    have hcard : 0 < (P.aPlaces D.towerExp).card := by
      rw [P.card_aPlaces]
      exact NeZero.pos _
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hcard
    have hv_c : v ∈ P.cPlaces D.towerExp := by
      rw [P.mem_cPlaces, h_eq]
      exact (P.mem_aPlaces D.towerExp).1 hv
    have h1 := (P.resCycloMod_q₀_of_mem_aPlaces D.towerExp hv).symm.trans
      (P.resCycloMod_q₀_of_mem_cPlaces D.towerExp hv_c)
    exact P.d_pow_ne_neg_one 0 (by simpa [Units.ext_iff] using h1)
  exact
    { p := p
      hp := hq.out
      liftExp := D.exists_m_eq_two_pow.choose
      towerExp := D.towerExp
      two_mul_liftExp_lt_towerExp := by
        have hs := D.exists_m_eq_two_pow.choose_spec.2
        omega
      resM := P.resM'' D.towerExp
      conjM := P.conjM''
      conjM_involutive := P.conjM''_involutive
      ν₀ := P.ν₀''
      conjM_ν₀_ne := h_conj_ne
      bPlaces := D.bPlaces
      resM_of_mem_bPlaces := fun σ hσ ↦ (P.mem_cPlaces D.towerExp).1 (D.bPlaces_subset_cPlaces hσ)
      cF := P.cF D.towerExp p
      cFM := P.cFM D.towerExp p
      resM_cF := P.resM''_cF
      conjM_cFM := P.conjM''_cFM
      inducedPlace := D.inducedPlace
      inducedPlace_eq_iff := P.inducedPlace_eq_iff h_inert
      inducedPlace_eq_star_iff := P.inducedPlace_eq_star_iff h_inert
      resTwoPow := P.resTwoPow D.towerExp
      resTwoPow_cF := P.resTwoPow_cF hq₁_ndvd }

private lemma markedPlaceContext_m (h_inert : chiK P.d p = -1) :
    (D.markedPlaceContext h_inert).m = D.m :=
  D.exists_m_eq_two_pow.choose_spec.1.symm

private lemma markedPlaceContext_aPlaces (h_inert : chiK P.d p = -1) :
    (D.markedPlaceContext h_inert).aPlaces = D.aPlaces := by
  ext σ
  simp [markedPlaceContext, aPlaces, P.mem_aPlaces]

private lemma markedPlaceContext_o₀' (h_inert : chiK P.d p = -1) :
    (D.markedPlaceContext h_inert).o₀' = D.o₀ p := rfl

private lemma IsExceptional.toMarkedPlaceContext {D : Data P} (h : D.IsExceptional p) :
    (D.markedPlaceContext h.1).IsExceptionalIota (D.ceilLogLifts p) := by
  refine ⟨?_, h.2.2.1, h.2.2.2⟩
  rw [New.Tower.MarkedPlaceContext.IsPlusMinusOneModLifts, D.markedPlaceContext_m h.1]
  exact h.2.1

private lemma IsMarked.toMarkedPlaceContext {D : Data P} {Λ : Finset (FinPlace D.E)}
    (h : D.IsMarked Λ) :
    (D.markedPlaceContext h.isExceptional.1).IsMarked (D.ceilLogLifts p) Λ :=
  ⟨h.star_notMem, h.isExceptional.toMarkedPlaceContext, fun l hl ↦ by
    obtain ⟨τ, hτ, rfl⟩ := h.induced_by_aPlace l hl
    exact ⟨τ, by rwa [D.markedPlaceContext_aPlaces], rfl⟩⟩

private lemma IsFullMark.toMarkedPlaceContext {D : Data P} {Λ : Finset (FinPlace D.E)}
    (h : D.IsFullMark Λ) :
    (D.markedPlaceContext h.isExceptional.1).IsFullMark (D.ceilLogLifts p) Λ :=
  ⟨h.toIsMarked.toMarkedPlaceContext, fun τ hτ ↦
    h.mem_or_star_mem τ (by rwa [D.markedPlaceContext_aPlaces] at hτ)⟩

end MarkedContext

/-- For an exceptional prime `p`, `D.m` divides every `cF`-orbit length `minimalPeriod (cF s p) σ`. -/
lemma IsExceptional.m_dvd_minimalPeriod {D : Data P} (h : D.IsExceptional p) (σ : D.Φ) :
    D.m ∣ Function.minimalPeriod (P.cF D.towerExp p) σ := by
  classical
  have h1 := h.toMarkedPlaceContext.m_dvd_minimalPeriod σ
  rwa [D.markedPlaceContext_m h.1] at h1

/-- For an exceptional prime `p`, `D.m` divides `orderOf (P.cF D.towerExp p)`. -/
lemma IsExceptional.m_dvd_orderOf {D : Data P} (h : D.IsExceptional p) :
    D.m ∣ orderOf (P.cF D.towerExp p) := by
  classical
  have : Nonempty D.Φ := ⟨P.tautPlace D.towerExp⟩
  have h1 := h.toMarkedPlaceContext.m_dvd_orderOf
  rwa [D.markedPlaceContext_m h.1] at h1

/-- For an exceptional prime `p`, no induced prime equals its complex conjugate. -/
lemma IsExceptional.star_ne_inducedPlace {D : Data P} (h : D.IsExceptional p) (σ : D.Φ) :
    star (D.inducedPlace σ) ≠ D.inducedPlace σ := by
  classical
  exact h.toMarkedPlaceContext.star_ne σ

/-- For `p` inert in `K` and `e` odd, the prime induced by `P.partner D.towerExp p e σ` is the
conjugate of the prime induced by `σ`. -/
lemma inducedPlace_partner_of_odd (h_inert : chiK P.d p = -1) {e : ℕ} (he : Odd e) (σ : D.Φ) :
    D.inducedPlace (P.partner D.towerExp p e σ) = star (D.inducedPlace σ) := by
  classical
  rw [P.partner_eq_cF_pow_of_odd he]
  exact (D.markedPlaceContext h_inert).inducedPlace_cF_pow_of_odd he σ

/-- For every exceptional `p < x₁`, there is a full mark `Λ`. -/
lemma exists_isFullMark (hp_lt : p < D.x₁) (h_exceptional : D.IsExceptional p) :
    ∃ Λ : Finset (FinPlace D.E), D.IsFullMark Λ := by
  classical
  obtain ⟨Λ, hΛ⟩ := (D.markedPlaceContext h_exceptional.1).exists_isFullMark
    h_exceptional.toMarkedPlaceContext
  refine ⟨Λ, ⟨hΛ.star_notMem, h_exceptional, fun l hl ↦ ?_,
      ⟨hp_lt, by simp [h_exceptional.chiK_eq_neg_one]⟩⟩, fun τ hτ ↦ ?_⟩
  · obtain ⟨τ, hτ, rfl⟩ := hΛ.induced_by_aPlace l hl
    exact ⟨τ, by rwa [D.markedPlaceContext_aPlaces] at hτ, rfl⟩
  · exact hΛ.mem_or_star_mem τ (by rwa [D.markedPlaceContext_aPlaces])

variable {D} {Λ : Finset (FinPlace D.E)} {l : FinPlace D.E}

/-- For inert `p`, two places induce the same prime or conjugate primes exactly when they lie on
the same `cF`-orbit. -/
lemma inducedPlace_eq_or_star_iff (h_inert : chiK P.d p = -1) (σ τ : D.Φ) :
    D.inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) ↔
      ∃ i : ℕ, σ = (P.cF D.towerExp p ^ i) τ := by
  classical
  exact (D.markedPlaceContext h_inert).inducedPlace_eq_or_star_iff σ τ

/-- The properties of the `cF`-orbits that hold at an exceptional prime `p`. -/
structure HasExceptionalOrbits (D : Data P) (p : ℕ) [Fact p.Prime] [PadicPlace p] : Prop where
  /-- `o₀` is odd. -/
  odd_o₀ : Odd (D.o₀ p)
  /-- `o₀ ≤ r`. -/
  o₀_le_ceilLogLifts : D.o₀ p ≤ D.ceilLogLifts p
  /-- `m` divides every `cF`-orbit length. -/
  m_dvd_minimalPeriod : ∀ σ : D.Φ, D.m ∣ Function.minimalPeriod (P.cF D.towerExp p) σ
  /-- `m` divides `orderOf (P.cF D.towerExp p)`. -/
  m_dvd_orderOf : D.m ∣ orderOf (P.cF D.towerExp p)

/-- An exceptional prime has exceptional orbits. -/
theorem IsExceptional.hasExceptionalOrbits (h : D.IsExceptional p) :
    D.HasExceptionalOrbits p where
  odd_o₀ := h.odd_o₀
  o₀_le_ceilLogLifts := h.2.2.2
  m_dvd_minimalPeriod := h.m_dvd_minimalPeriod
  m_dvd_orderOf := h.m_dvd_orderOf

/-! ### Properties of marked sets -/

/-- A marked set has at most `f` primes, `f` being the number of infinite places of `E`: each of its
primes is induced by one of them. -/
lemma IsMarked.card_le (h : D.IsMarked Λ) : #Λ ≤ D.f :=
  card_le_card_of_surjOn inducedPlace fun l hl ↦
    (h.induced_by_aPlace l hl).imp fun τ hτ ↦ ⟨mem_univ τ, hτ.2⟩

/-- For a marked set `Λ`, the prime `p` divides neither `D.M` nor `D.M * D.N`, and differs
from `N`. -/
lemma IsMarked.not_dvd_M_mul_N (h : D.IsMarked Λ) : ¬p ∣ D.M ∧ p ≠ D.N ∧ ¬p ∣ D.M * D.N :=
  h.isSmallNonsplit.not_dvd_M_mul_N

/-- If `Λ` is a marked set above `p`, `cF` conjugates the induced prime. -/
lemma IsMarked.inducedPlace_cF (h : D.IsMarked Λ) (σ : D.Φ) :
    inducedPlace (P.cF D.towerExp p σ) = star (inducedPlace σ) := by
  classical
  exact (D.markedPlaceContext h.isExceptional.1).inducedPlace_cF σ

/-- For a marked set `Λ` and odd `e`, `P.partner D.towerExp p e` carries `placesInducingConj Λ`
onto `placesInducing Λ`. -/
lemma IsMarked.partner_mem_placesInducing_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    P.partner D.towerExp p e σ ∈ placesInducing Λ ↔ σ ∈ placesInducingConj Λ := by
  simp [D.inducedPlace_partner_of_odd h.isExceptional.chiK_eq_neg_one he]

/-- For a marked set `Λ` and odd `e`, `P.partner D.towerExp p e` carries `placesInducing Λ` onto
`placesInducingConj Λ`. -/
lemma IsMarked.partner_mem_placesInducingConj_iff (h : D.IsMarked Λ) {e : ℕ} (he : Odd e)
    (σ : D.Φ) :
    P.partner D.towerExp p e σ ∈ placesInducingConj Λ ↔ σ ∈ placesInducing Λ := by
  simp [D.inducedPlace_partner_of_odd h.isExceptional.chiK_eq_neg_one he]

/-- If `inducedPlace σ` or its conjugate lies in a marked set `Λ`, then `σ` is not a `b`-place. -/
lemma IsMarked.notMem_bPlaces (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) : σ ∉ D.bPlaces := by
  classical
  exact h.toMarkedPlaceContext.notMem_bPlaces σ hσ

/-- At a place whose induced prime, or its conjugate, lies in a marked set, the weight is `a / x₁`,
because such a place is not a b-place. -/
lemma IsMarked.cast_weight_eq (h : D.IsMarked Λ) (σ : D.Φ)
    (hσ : inducedPlace σ ∈ Λ ∨ star (inducedPlace σ) ∈ Λ) :
    (D.weight σ : ℝ) = D.a / D.x₁ := by
  rw [cast_weight, ite_eq_right (h.notMem_bPlaces σ hσ)]

open scoped Classical in
/-- Balance at one marked prime `l ∈ Λ`. -/
lemma IsMarked.sum_inducedPlace_eq_sum_star (h : D.IsMarked Λ) (hl : l ∈ Λ) (j : ℕ) (G : ℕ → ℝ) :
    ∑ τ : D.Φ with inducedPlace τ = l, G (D.liftWeight j τ) =
      ∑ τ : D.Φ with inducedPlace τ = star l, G (D.liftWeight j τ) := by
  refine h.toMarkedPlaceContext.sum_inducedPlace_eq_sum_star hl
    (G := fun τ ↦ G (D.liftWeight j τ)) fun σ τ hσ hτ ↦ ?_
  change σ ∉ D.bPlaces at hσ
  change τ ∉ D.bPlaces at hτ
  have hw : D.weight σ = D.weight τ := by
    exact_mod_cast (by rw [cast_weight, cast_weight, ite_eq_right hσ, ite_eq_right hτ] :
      (D.weight σ : ℝ) = D.weight τ)
  simp [liftWeight_eq, hw]

open scoped Classical in
/-- Balance over a marked set `Λ`. -/
lemma IsMarked.sum_placesInducing_eq_sum_placesInducingConj (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ ∈ placesInducing Λ, G (D.liftWeight j τ) (inducedPlace τ) =
      ∑ τ ∈ placesInducingConj Λ, G (D.liftWeight j τ) (star (inducedPlace τ)) := by
  refine h.toMarkedPlaceContext.sum_placesInducing_eq_sum_placesInducingConj
    (G := fun τ l ↦ G (D.liftWeight j τ) l) fun l σ τ hσ hτ ↦ ?_
  change σ ∉ D.bPlaces at hσ
  change τ ∉ D.bPlaces at hτ
  have hw : D.weight σ = D.weight τ := by
    exact_mod_cast (by rw [cast_weight, cast_weight, ite_eq_right hσ, ite_eq_right hτ] :
      (D.weight σ : ℝ) = D.weight τ)
  simp [liftWeight_eq, hw]

open scoped Classical in
/-- Signed-difference form of balance over a marked set `Λ`. -/
lemma IsMarked.sum_inducedPlace_sub_star_eq_zero (h : D.IsMarked Λ) (j : ℕ)
    (G : ℕ → FinPlace D.E → ℝ) :
    ∑ τ : D.Φ, ((if inducedPlace τ ∈ Λ then G (D.liftWeight j τ) (inducedPlace τ) else 0) -
      (if star (inducedPlace τ) ∈ Λ then G (D.liftWeight j τ) (star (inducedPlace τ)) else 0)) =
        0 := by
  simp [sum_sub_distrib, ← sum_filter, h.sum_placesInducing_eq_sum_placesInducingConj j G]

/-- A prime of a marked set lies above `p`. -/
lemma IsMarked.natCast_mem_asIdeal (h : D.IsMarked Λ) (hl : l ∈ Λ) : ↑p ∈ l.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := h.induced_by_aPlace l hl
  exact D.p_mem_inducedPlace τ

/-- For a marked set `Λ` (`D.IsMarked Λ`) and `l ∈ Λ`, `p` is a uniformiser at `l`: its `l`-adic
valuation is `exp (-1)`. The reason is that the prime `p` of a marked set divides neither `q₁` nor
`d`. -/
lemma IsMarked.valuation_natCast_eq_exp_neg_one (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    l.valuation D.E p = WithZero.exp (-1) := by
  -- `l` lies above `p`, which is inert in `K` and so does not divide `q₁ * d`: it is unramified.
  rw [← map_natCast (algebraMap (NumberField.RingOfIntegers D.E) D.E), l.valuation_of_algebraMap]
  exact intValuation_natCast_eq_exp_neg_one (h.natCast_mem_asIdeal hl)
    (not_dvd_q₁_mul_d_of_inert h.isExceptional.chiK_eq_neg_one)

/-- Every prime `l` of a marked set `Λ` (disjoint from its complex conjugate, each prime induced by
an a-place) is split (`l.IsSplit`): `l` differs from its complex conjugate. -/
lemma IsMarked.isSplit (h : D.IsMarked Λ) (hl : l ∈ Λ) : l.IsSplit :=
  fun h_eq : star l = l ↦ h.star_notMem l hl (by rwa [h_eq])

/-- Let `Λ` be a marked set of primes of `E` above `p` and `l ∈ Λ`. In the finite adelic unitary
group with basis indexed by `D.X 0`, the group `maxCompactAt (D.X 0) l` of elements of the standard
maximal compact subgroup that are trivial away from `l` and `star l` lies in `D.levelX 0`, the level
that fixes the forms of `D.SourceForm`. -/
lemma IsMarked.maxCompactAt_le_levelX (h : D.IsMarked Λ) (hl : l ∈ Λ) :
    maxCompactAt (D.X 0) l ≤ D.levelX 0 := by
  -- Neither `l` nor its conjugate contains `piM * piN`, whose norm `M * N` is prime to `p`.
  have h_notMem (v : FinPlace D.E) (hv : ↑p ∈ v.asIdeal) : D.piM * D.piN ∉ v.asIdeal := by
    intro h_mem
    have h_norm : ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) ∈ v.asIdeal := by
      rw [Nat.cast_mul, ← piM_mul_star, ← piN_mul_star, mul_mul_mul_comm]
      exact v.asIdeal.mul_mem_right _ h_mem
    obtain ⟨-, -, h_ndvd⟩ := h.not_dvd_M_mul_N
    exact h_ndvd ((v.natCast_mem_iff_dvd hv).1 h_norm)
  have h_le : maxCompactAt (D.X 0) l ≤ principalLevel (D.X 0) (D.piM * D.piN) := by
    refine inf_supportedOn_le_principalLevel fun w hw ↦ ?_
    obtain rfl : w = l := hw
    exact ⟨h_notMem w (h.natCast_mem_asIdeal hl),
      h_notMem (star w) (by simpa [mem_star_place] using h.natCast_mem_asIdeal hl)⟩
  exact h_le.trans (D.principalLevel_le_levelX 0)

/-- The operator `p ^ A_𝔩 • T_{𝔩,𝔯}` on `D.SourceForm`, as an endomorphism over `embValRing`; here
`T_{𝔩,𝔯}` is the Hecke operator at the marked prime `𝔩` of index `𝔯 = D.ceilLogLifts p`, which
preserves `D.SourceForm`. -/
noncomputable def IsMarked.scaledHeckeOperator (h : D.IsMarked Λ) (l : Λ) :
    Module.End embValRing D.SourceForm :=
  LinearMap.restrictScalars embValRing <|
    (p : ℂ) ^ heckeScalingExponent l.val •
      (heckeSplit (algFormRep D.columnCount (D.lastEntry 0)) (h.isSplit l.property)
        (D.ceilLogLifts p)).restrict
        fun _ hv ↦
          -- a vector of level `D.levelX 0` is spherical at `l`, by
          -- `maxCompactAt_le_levelX`
          heckeSplit_mem_levelSpace _ (D.ceilLogLifts p)
            (levelSpace_anti (h.maxCompactAt_le_levelX l.property) hv) IsLevel.le hv

/-! ### Collisions and full marks -/

/-- Let `Λ` be a full mark: a marked set that contains, for each a-place, the induced prime or its
conjugate. A collision outside `placesInducing Λ` is a pair `(τ, e)` with `e` odd such that `τ` and
its product with the place `D.placeOfInt (-p ^ e)` are a-places that induce no prime of `Λ`. Then
`collisionSum`, the sum of `D.a / p ^ e` over these collisions, is zero. -/
lemma IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark Λ) :
    D.collisionSum p (placesInducing Λ) = 0 := by
  classical
  have h_none (τ : D.Φ) (e : ℕ) : ¬D.IsCollision p (placesInducing Λ) τ e := by
    intro hc
    obtain ⟨-, h_odd, -⟩ := hc.ne_and_odd_and_dvd
    obtain ⟨-, hτ, h_partner⟩ := hc
    rw [P.partner_eq_cF_pow_of_odd h_odd] at h_partner
    have hτ' : τ ∈ (D.markedPlaceContext h.isExceptional.1).aPlaces \
        (D.markedPlaceContext h.isExceptional.1).placesInducing Λ := by
      rwa [D.markedPlaceContext_aPlaces]
    exact h.toMarkedPlaceContext.no_collision h_odd hτ' (by rwa [D.markedPlaceContext_aPlaces])
  simp [collisionSum, h_none]

end MarkedPrimes

/-! ## The cost of the low columns at the places inducing `Λ` -/

section LowColumns

open Finset Real Nat

variable {P : Parameters} {D : Data P} {p : ℕ} [q : Fact p.Prime] {j : ℕ}

/-- Let `j < m`, the number of lifts, and let the set `Λ` of primes of `E` be marked: it is disjoint
from its conjugate, its primes are induced by a-places, and `p < x₁` is exceptional. Let `L` be the
number of low columns, those of height below the rank `n_{j+1}` and other than `1`, in the diagrams
`D.columnCount` at the places that induce a prime of `Λ`. Let `r = ceilLogLifts p` be least with
`m ≤ p ^ r`, and `ν_p = transferExponent p = r f (n_m + r)`, where `f` is the number of infinite
places and `n_i = D.n i`. Then `#Λ ν_p + r L` is at most `loss p / m`, plus `a / x₁` for each
a-place inducing a prime of `Λ`. Here `a = x b` is the product of two scales of the data, and
`loss p` is `f a (log b)² / p`, times `m` if `p ≡ ±1` modulo `m`. -/
lemma IsMarked.card_mul_transferExponent_add_sum_lowColumns_le (hj : j < D.m) [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ, D.lowColumns j σ ≤
      D.loss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
  -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
  have hp_size : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
  have hp : 0 < p := q.out.pos
  have h_place (σ : D.Φ) (hσ : σ ∈ placesInducing Λ) :
      D.ceilLogLifts p * (D.lowColumns j σ : ℝ) ≤ D.a / p / D.m + ite (σ ∈ D.aPlaces) (D.a / D.x₁)
        0 := by
    obtain ⟨h_inert, -, h_odd, h_order⟩ := hΛ.isExceptional
    -- A place inducing a prime of `Λ` is not a b-place, so it has about `a / x₁` low columns.
    grw [lowColumns_le hj σ, hΛ.cast_weight_eq σ (.inl (by simpa using hσ))]
    obtain hpm | hmp := le_total p D.m
    · grw [hpm]
      split <;> simpa using D.le_of_hasLogBound
    · -- Here `ceilLogLifts p = 1`, so the odd number `o₀ p ≤ ceilLogLifts p` is `1`: the orbit of
      -- the a-place that induces `inducedPlace σ` under `-p` consists of a-places, and `σ` lies on
      -- it.
      have h_one : D.ceilLogLifts p = 1 := clog_eq_one D.nat_le_of_hasLogBound hmp
      have ho₀_one : D.o₀ p = 1 := by
        have hpos : 0 < D.o₀ p := h_odd.pos
        omega
      have h_aPlace : σ ∈ D.aPlaces := by
        classical
        have hmem := hΛ.toMarkedPlaceContext.mem_aPlaces_of_o₀'_eq_one ho₀_one
          (.inl (by simpa [markedPlaceContext] using hσ))
        rwa [D.markedPlaceContext_aPlaces] at hmem
      grw [h_one, ite_eq_left h_aPlace, add_comm]
      simpa using D.le_of_hasLogBound
  grw [cast_sum, mul_sum, sum_le_sum h_place, ← le_loss, hΛ.card_le, transferExponent]
  -- What remains once the sums over the a-places cancel holds by orders of magnitude.
  suffices (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
      #(placesInducing Λ) * D.a / D.m : ℝ) ≤ D.f * D.a * D.logB ^ 2 / D.m by
    simpa [inter_comm, ← add_assoc, sum_add_distrib, field]
  exact D.le_of_hasLogBound

end LowColumns

end New.General.Data

end
