module

public import Mathlib
public import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# `CommGroup`-free Marked Primes with `ι`-dependent Base Orbit `o₀'(ι)`

This file generalizes the structural marked-prime theory of
`New.UpperBound.Divisibility.MarkedPrimes` to the totally real and CM tower setting where `Φ`
places of `E = M'' · K · ℚ(ζ_{2^{s+1}})` (or `M'(ζ_{q₁})`) is NOT a group (the base CM field `M''`
need not be Galois over `ℚ`, and `E/K` need not be abelian).

Instead of multiplying places by `D.placeOfInt (-p)` inside a `CommGroup D.Φ`, we work directly
with the `ι`-dependent permutation `cF : Equiv.Perm Φ` (modeling `c ∘ F_ι` on `Hom_K(E, ℂ)`), its
restriction `cFM : Equiv.Perm M` to the base CM embeddings `M = Hom(M'', ℂ)`, and the `ι`-dependent
orbit length
$$o_0'(\iota) := \operatorname{minimalPeriod}(c \circ F_\iota, \nu_0'')$$
of the distinguished embedding `ν₀'' : M'' ↪ ℂ`.

## Main definitions and results

* `New.Tower.MarkedPlaceContext`: `CommGroup`-free context for a fixed inert prime `p` and
  `p`-adic embedding `ι`, recording `cF`, `cFM`, restriction `resM`, conjugation `conjM`, the
  induced-prime map `inducedPlace`, and the cyclotomic `2^(s+1)`-coordinate `resTwoPow`.
* `New.Tower.MarkedPlaceContext.o₀'`: the `ι`-dependent base orbit length
  `Function.minimalPeriod cFM ν₀`.
* `New.Tower.MarkedPlaceContext.IsExceptionalIota`: `ι`-dependent exceptionality (`p ≢ ±1`
  mod `m`, `Odd o₀'`, and `o₀' ≤ r`).
* `New.Tower.MarkedPlaceContext.IsMarked`, `New.Tower.MarkedPlaceContext.IsFullMark`:
  marked sets and full marks at `(p, ι)`.
* `New.Tower.MarkedPlaceContext.m_dvd_minimalPeriod`,
  `New.Tower.MarkedPlaceContext.m_dvd_orderOf`: `m = 2^(e+1)` divides every `cF`-orbit length
  and `orderOf cF` when `p ≢ ±1 (mod m)`.
* `New.Tower.MarkedPlaceContext.star_ne`: no induced prime equals its complex conjugate.
* `New.Tower.MarkedPlaceContext.inducedPlace_eq_or_star_iff`: two places induce equal or
  conjugate primes iff they lie on the same `cF`-orbit.
* `New.Tower.MarkedPlaceContext.exists_isFullMark`: existence of a full mark whenever `p` is
  `ι`-exceptional.
* `New.Tower.MarkedPlaceContext.IsMarked.notMem_bPlaces`: no place inducing a marked prime or
  its conjugate can be a `b`-place (the `CommGroup`-free referee proof via `o₀' ∣ 2 * i`).
* Balance and collision-freeness lemmas (`sum_inducedPlace_eq_sum_star`,
  `sum_placesInducing_eq_sum_placesInducingConj`, `sum_inducedPlace_sub_star_eq_zero`,
  `IsFullMark.no_collision`, `IsMarked.mem_aPlaces_of_o₀'_eq_one`).

## Relation to the literature

Removes the `CommGroup (P.Φ s)` assumption from `New.UpperBound.Divisibility.MarkedPrimes` as
required for non-abelian / non-Galois base CM fields `M''`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open Finset

/-- If `2 ^ s` divides `q * o` with `2 * e < s` and `2 ^ (e + 1) ∤ q`, then `2 ^ (e + 1) ∣ o`. -/
lemma two_pow_dvd_right_of_dvd_mul {e s q o : ℕ} (hs : 2 * e < s) (h_dvd : 2 ^ s ∣ q * o)
    (hq : ¬ 2 ^ (e + 1) ∣ q) : 2 ^ (e + 1) ∣ o := by
  have hq0 : q ≠ 0 := by
    intro h0
    exact hq (h0 ▸ dvd_zero _)
  by_cases ho0 : o = 0
  · exact ho0 ▸ dvd_zero _
  have h2 : Prime (2 : ℕ) := Nat.prime_two.prime
  have hfin_q : FiniteMultiplicity 2 q := Nat.finiteMultiplicity_iff.2 ⟨by omega, Nat.pos_of_ne_zero hq0⟩
  have hfin_o : FiniteMultiplicity 2 o := Nat.finiteMultiplicity_iff.2 ⟨by omega, Nat.pos_of_ne_zero ho0⟩
  have hfin_qo : FiniteMultiplicity 2 (q * o) :=
    Nat.finiteMultiplicity_iff.2 ⟨by omega, Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.pos_of_ne_zero ho0)⟩
  have h_le_qo : s ≤ multiplicity 2 (q * o) := (hfin_qo.pow_dvd_iff_le_multiplicity).1 h_dvd
  have h_lt_q : multiplicity 2 q < e + 1 := by
    by_contra hge
    exact hq ((hfin_q.pow_dvd_iff_le_multiplicity).2 (not_lt.1 hge))
  have h_mul : multiplicity 2 (q * o) = multiplicity 2 q + multiplicity 2 o :=
    multiplicity_mul h2 hfin_qo
  exact (hfin_o.pow_dvd_iff_le_multiplicity).2 (by omega)

/-- Abstract `CommGroup`-free context for marked primes at a fixed rational prime `p` (inert in
the imaginary quadratic subfield `K`) and a fixed `p`-adic isomorphism `ι : ℂ ≃+* ℚ̄_p`.

Here `Φ` models the finite set of infinite places `Hom_K(E, ℂ)`, `M` models the base embeddings
`Hom(M'', ℂ)` of the CM subfield `M''`, `cF` and `cFM` model the `ι`-dependent permutation
`c ∘ F_ι`, and `resTwoPow` records the action on `ζ_{2^(s+1)}` (where `c ∘ F_ι` acts by `-p`). -/
structure MarkedPlaceContext (Φ M FinP : Type*) [Fintype Φ] [DecidableEq Φ]
    [Fintype M] [DecidableEq M] [InvolutiveStar FinP] where
  /-- The rational prime `p`. -/
  p : ℕ
  /-- `p` is prime. -/
  hp : p.Prime
  /-- The lift exponent `e` with `m = 2 ^ (e + 1)`. -/
  liftExp : ℕ
  /-- The cyclotomic tower exponent `s` with `2 * e < s`. -/
  towerExp : ℕ
  /-- Inequality `2 * e < s` guaranteeing `2 ^ (e + 1)` divides every `cF`-orbit length. -/
  two_mul_liftExp_lt_towerExp : 2 * liftExp < towerExp
  /-- Restriction of a place of `E` to a base embedding of `M''`. -/
  resM : Φ → M
  /-- Complex conjugation on base embeddings of `M''`. -/
  conjM : M → M
  /-- Complex conjugation on `M` is an involution. -/
  conjM_involutive : Function.Involutive conjM
  /-- Distinguished base embedding `ν₀'' : M'' ↪ ℂ`. -/
  ν₀ : M
  /-- `M''` is CM: `conjM ν₀ ≠ ν₀`. -/
  conjM_ν₀_ne : conjM ν₀ ≠ ν₀
  /-- The `b`-places, a subset of the conjugate fibre `resM⁻¹({conjM ν₀})`. -/
  bPlaces : Finset Φ
  /-- Every `b`-place restricts to `conjM ν₀`. -/
  resM_of_mem_bPlaces : ∀ σ ∈ bPlaces, resM σ = conjM ν₀
  /-- The `ι`-dependent permutation `c ∘ F_ι` on `Φ`. -/
  cF : Equiv.Perm Φ
  /-- The induced permutation `c ∘ F_ι` on `M`. -/
  cFM : Equiv.Perm M
  /-- `resM` intertwines `cF` and `cFM`. -/
  resM_cF : ∀ σ : Φ, resM (cF σ) = cFM (resM σ)
  /-- Complex conjugation commutes with `cFM` on the CM field `M''`. -/
  conjM_cFM : ∀ ν : M, conjM (cFM ν) = cFM (conjM ν)
  /-- The prime of `E` above `p` induced by `ι ∘ σ`. -/
  inducedPlace : Φ → FinP
  /-- Two places induce the same prime iff they differ by an even power of `cF` (inert `p` in `K`). -/
  inducedPlace_eq_iff : ∀ σ τ : Φ,
    inducedPlace σ = inducedPlace τ ↔ ∃ i : ℕ, σ = (cF ^ i) τ ∧ Even i
  /-- Two places induce conjugate primes iff they differ by an odd power of `cF` (inert `p` in `K`). -/
  inducedPlace_eq_star_iff : ∀ σ τ : Φ,
    inducedPlace σ = star (inducedPlace τ) ↔ ∃ i : ℕ, σ = (cF ^ i) τ ∧ Odd i
  /-- Restriction to `ζ_{2^(s+1)}` as a unit modulo `2^(s+1)`. -/
  resTwoPow : Φ → (ZMod (2 ^ (towerExp + 1)))ˣ
  /-- `cF` multiplies the `2^(s+1)`-cyclotomic coordinate by `-p`. -/
  resTwoPow_cF : ∀ σ : Φ,
    (resTwoPow (cF σ) : ZMod (2 ^ (towerExp + 1))) = (-p : ℤ) * resTwoPow σ

namespace MarkedPlaceContext

variable {Φ M FinP : Type*} [Fintype Φ] [DecidableEq Φ]
  [Fintype M] [DecidableEq M] [InvolutiveStar FinP]
  (C : MarkedPlaceContext Φ M FinP)

/-! ### Basic derived objects and orbit identities -/

/-- The number of lifts `m = 2 ^ (e + 1)`. -/
def m : ℕ := 2 ^ (C.liftExp + 1)

lemma m_even : Even C.m := by
  refine ⟨2 ^ C.liftExp, ?_⟩
  simp [m, pow_succ, mul_two]

lemma m_pos : 0 < C.m := by
  exact pow_pos two_pos _

/-- The `a`-places: infinite places of `E` restricting to `ν₀`. -/
def aPlaces : Finset Φ := univ.filter fun σ ↦ C.resM σ = C.ν₀

/-- The `c`-places: infinite places of `E` restricting to `conjM ν₀`. -/
def cPlaces : Finset Φ := univ.filter fun σ ↦ C.resM σ = C.conjM C.ν₀

@[simp]
lemma mem_aPlaces {σ : Φ} : σ ∈ C.aPlaces ↔ C.resM σ = C.ν₀ := by
  simp [aPlaces]

@[simp]
lemma mem_cPlaces {σ : Φ} : σ ∈ C.cPlaces ↔ C.resM σ = C.conjM C.ν₀ := by
  simp [cPlaces]

lemma bPlaces_subset_cPlaces : C.bPlaces ⊆ C.cPlaces := fun σ hσ ↦
  C.mem_cPlaces.2 (C.resM_of_mem_bPlaces σ hσ)

lemma aPlaces_disjoint_bPlaces : Disjoint C.aPlaces C.bPlaces := by
  rw [Finset.disjoint_left]
  intro σ hσa hσb
  exact C.conjM_ν₀_ne ((C.resM_of_mem_bPlaces σ hσb).symm.trans (C.mem_aPlaces.1 hσa))

lemma cF_pow_apply (i : ℕ) (σ : Φ) : (C.cF ^ i) σ = C.cF^[i] σ := by
  rw [Equiv.Perm.coe_pow]

lemma cFM_pow_apply (i : ℕ) (ν : M) : (C.cFM ^ i) ν = C.cFM^[i] ν := by
  rw [Equiv.Perm.coe_pow]

lemma resM_cF_pow (i : ℕ) (σ : Φ) : C.resM ((C.cF ^ i) σ) = (C.cFM ^ i) (C.resM σ) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' C.cF k, pow_succ' C.cFM k, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      C.resM_cF, ih]

lemma conjM_cFM_pow (i : ℕ) (ν : M) : C.conjM ((C.cFM ^ i) ν) = (C.cFM ^ i) (C.conjM ν) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' C.cFM k, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, C.conjM_cFM, ih]

lemma resTwoPow_cF_pow (i : ℕ) (σ : Φ) :
    (C.resTwoPow ((C.cF ^ i) σ) : ZMod (2 ^ (C.towerExp + 1))) =
      ((-C.p : ℤ) : ZMod (2 ^ (C.towerExp + 1))) ^ i * C.resTwoPow σ := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' C.cF k, Equiv.Perm.mul_apply, C.resTwoPow_cF, ih,
      pow_succ' ((-C.p : ℤ) : ZMod (2 ^ (C.towerExp + 1))) k, mul_assoc]

/-- The `ι`-dependent base orbit length `o₀'(ι) = minimalPeriod (c ∘ F_ι) ν₀` in `M = Hom(M'', ℂ)`. -/
def o₀' : ℕ := Function.minimalPeriod C.cFM C.ν₀

lemma isPeriodicPt_cFM_orderOf (ν : M) :
    Function.IsPeriodicPt C.cFM (orderOf C.cFM) ν := by
  change C.cFM^[orderOf C.cFM] ν = ν
  rw [← C.cFM_pow_apply, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

lemma isPeriodicPt_cF_orderOf (σ : Φ) :
    Function.IsPeriodicPt C.cF (orderOf C.cF) σ := by
  change C.cF^[orderOf C.cF] σ = σ
  rw [← C.cF_pow_apply, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]

lemma o₀'_pos : 0 < C.o₀' :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf C.cFM, orderOf_pos C.cFM, C.isPeriodicPt_cFM_orderOf C.ν₀⟩

lemma minimalPeriod_cF_pos (σ : Φ) : 0 < Function.minimalPeriod C.cF σ :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨orderOf C.cF, orderOf_pos C.cF, C.isPeriodicPt_cF_orderOf σ⟩

lemma cFM_pow_o₀'_ν₀ : (C.cFM ^ C.o₀') C.ν₀ = C.ν₀ := by
  rw [C.cFM_pow_apply]
  exact Function.iterate_minimalPeriod

lemma cFM_pow_ν₀_eq_iff (i : ℕ) : (C.cFM ^ i) C.ν₀ = C.ν₀ ↔ C.o₀' ∣ i := by
  rw [C.cFM_pow_apply]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

lemma cF_pow_mem_aPlaces_iff {σ : Φ} (hσ : σ ∈ C.aPlaces) (i : ℕ) :
    (C.cF ^ i) σ ∈ C.aPlaces ↔ C.o₀' ∣ i := by
  rw [C.mem_aPlaces, C.resM_cF_pow, C.mem_aPlaces.1 hσ, C.cFM_pow_ν₀_eq_iff]

lemma cF_pow_o₀'_mem_aPlaces {σ : Φ} (hσ : σ ∈ C.aPlaces) :
    (C.cF ^ C.o₀') σ ∈ C.aPlaces :=
  (C.cF_pow_mem_aPlaces_iff hσ C.o₀').2 dvd_rfl

/-! ### Exceptionality and the 2-adic orbit-length divisibility (`m ∣ minimalPeriod`, `m ∣ orderOf`) -/

/-- The congruence condition `p ≡ ±1 (mod m)`. -/
def IsPlusMinusOneModLifts : Prop := C.m ∣ C.p - 1 ∨ C.m ∣ C.p + 1

/-- `ι`-dependent exceptionality at cutoff `r` (`ceilLogLifts p`): `p ≢ ±1 (mod m)`, `o₀'(ι)` is
odd, and `o₀'(ι) ≤ r`. (Inertness of `p` in `K` is encoded in the context's `inducedPlace` axioms.) -/
def IsExceptionalIota (r : ℕ) : Prop :=
  ¬ C.IsPlusMinusOneModLifts ∧ Odd C.o₀' ∧ C.o₀' ≤ r

/-- **Orbit-length divisibility (pointwise)**: if `p ≢ ±1 (mod m)`, then `m = 2 ^ (e + 1)` divides
the `cF`-orbit length `minimalPeriod cF σ` of every place `σ : Φ`. -/
lemma m_dvd_minimalPeriod (h_not_pm_one : ¬ C.IsPlusMinusOneModLifts) (σ : Φ) :
    C.m ∣ Function.minimalPeriod C.cF σ := by
  set o : ℕ := Function.minimalPeriod C.cF σ
  have ho_pos : 0 < o := C.minimalPeriod_cF_pos σ
  have hfix : (C.cF ^ o) σ = σ := by
    rw [C.cF_pow_apply]
    exact Function.iterate_minimalPeriod
  have h_res := C.resTwoPow_cF_pow o σ
  rw [hfix] at h_res
  have h_pow : ((-C.p : ℤ) : ZMod (2 ^ (C.towerExp + 1))) ^ o = 1 := by
    have hmul := congrArg (· * ((C.resTwoPow σ)⁻¹ : ZMod (2 ^ (C.towerExp + 1)))) h_res.symm
    simpa [mul_assoc] using hmul
  obtain ⟨h_sub, h_add⟩ : ¬ 2 ^ (C.liftExp + 1) ∣ C.p - 1 ∧ ¬ 2 ^ (C.liftExp + 1) ∣ C.p + 1 := by
    simpa [IsPlusMinusOneModLifts, m, not_or] using h_not_pm_one
  have hp_one : 1 ≤ C.p := C.hp.one_le
  rw [m]
  rcases New.two_pow_dvd_or_of_pow_eq_one ho_pos h_pow with h_dvd | h_dvd
  · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h_dvd
    have habs : ((-C.p : ℤ) - 1).natAbs = C.p + 1 := by omega
    have h2abs : ((2 : ℤ).natAbs : ℕ) = 2 := rfl
    rw [habs, h2abs] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul C.two_mul_liftExp_lt_towerExp h_dvd h_add
  · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h_dvd
    have habs : ((-C.p : ℤ) + 1).natAbs = C.p - 1 := by omega
    have h2abs : ((2 : ℤ).natAbs : ℕ) = 2 := rfl
    rw [habs, h2abs] at h_dvd
    exact two_pow_dvd_right_of_dvd_mul C.two_mul_liftExp_lt_towerExp h_dvd h_sub

/-- **Order divisibility (`m_dvd_orderOf`)**: if `Φ` is nonempty and `p ≢ ±1 (mod m)`, then
`m ∣ orderOf cF`. -/
lemma m_dvd_orderOf [Nonempty Φ] (h_not_pm_one : ¬ C.IsPlusMinusOneModLifts) :
    C.m ∣ orderOf C.cF := by
  obtain ⟨σ⟩ := ‹Nonempty Φ›
  have hdvd_ord : Function.minimalPeriod C.cF σ ∣ orderOf C.cF :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.1 (C.isPeriodicPt_cF_orderOf σ)
  exact (C.m_dvd_minimalPeriod h_not_pm_one σ).trans hdvd_ord

lemma IsExceptionalIota.m_dvd_minimalPeriod {C : MarkedPlaceContext Φ M FinP} {r : ℕ}
    (h : C.IsExceptionalIota r) (σ : Φ) :
    C.m ∣ Function.minimalPeriod C.cF σ :=
  C.m_dvd_minimalPeriod h.1 σ

lemma IsExceptionalIota.m_dvd_orderOf {C : MarkedPlaceContext Φ M FinP} [Nonempty Φ] {r : ℕ}
    (h : C.IsExceptionalIota r) :
    C.m ∣ orderOf C.cF :=
  C.m_dvd_orderOf h.1

lemma IsExceptionalIota.odd_o₀' {C : MarkedPlaceContext Φ M FinP} {r : ℕ}
    (h : C.IsExceptionalIota r) : Odd C.o₀' := h.2.1

/-! ### Induced prime relations (`star_ne`, `inducedPlace_eq_or_star_iff`) -/

/-- **`star_ne`**: when `p ≢ ±1 (mod m)`, no induced prime equals its complex conjugate. -/
lemma star_ne (h_not_pm_one : ¬ C.IsPlusMinusOneModLifts) (σ : Φ) :
    star (C.inducedPlace σ) ≠ C.inducedPlace σ := by
  intro h_eq
  obtain ⟨i, hi_eq, hi_odd⟩ : ∃ i : ℕ, σ = (C.cF ^ i) σ ∧ Odd i :=
    (C.inducedPlace_eq_star_iff σ σ).1 h_eq.symm
  have hper : Function.IsPeriodicPt C.cF i σ := by
    change C.cF^[i] σ = σ
    rw [← C.cF_pow_apply]
    exact hi_eq.symm
  have hdvd : 2 ∣ i :=
    (C.m_even.two_dvd.trans (C.m_dvd_minimalPeriod h_not_pm_one σ)).trans
      (Function.isPeriodicPt_iff_minimalPeriod_dvd.1 hper)
  exact hi_odd.not_two_dvd_nat hdvd

lemma IsExceptionalIota.star_ne {C : MarkedPlaceContext Φ M FinP} {r : ℕ}
    (h : C.IsExceptionalIota r) (σ : Φ) :
    star (C.inducedPlace σ) ≠ C.inducedPlace σ :=
  C.star_ne h.1 σ

/-- **`inducedPlace_eq_or_star_iff`**: two places induce equal or conjugate primes iff they lie
on the same `cF`-orbit. -/
lemma inducedPlace_eq_or_star_iff (σ τ : Φ) :
    C.inducedPlace σ = C.inducedPlace τ ∨ C.inducedPlace σ = star (C.inducedPlace τ) ↔
      ∃ i : ℕ, σ = (C.cF ^ i) τ := by
  rw [C.inducedPlace_eq_iff, C.inducedPlace_eq_star_iff]
  constructor
  · rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩) <;> exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    rcases Nat.even_or_odd i with hev | hodd
    · exact Or.inl ⟨i, hi, hev⟩
    · exact Or.inr ⟨i, hi, hodd⟩

lemma inducedPlace_cF_pow_of_even {i : ℕ} (hi : Even i) (σ : Φ) :
    C.inducedPlace ((C.cF ^ i) σ) = C.inducedPlace σ :=
  (C.inducedPlace_eq_iff ((C.cF ^ i) σ) σ).2 ⟨i, rfl, hi⟩

lemma inducedPlace_cF_pow_of_odd {i : ℕ} (hi : Odd i) (σ : Φ) :
    C.inducedPlace ((C.cF ^ i) σ) = star (C.inducedPlace σ) :=
  (C.inducedPlace_eq_star_iff ((C.cF ^ i) σ) σ).2 ⟨i, rfl, hi⟩

lemma inducedPlace_cF (σ : Φ) : C.inducedPlace (C.cF σ) = star (C.inducedPlace σ) := by
  simpa using C.inducedPlace_cF_pow_of_odd odd_one σ

/-! ### Marked sets, full marks, existence, and `b`-place exclusion -/

/-- A marked set of primes at `(p, ι)`: disjoint from its conjugate, every element is induced by
an `a`-place, and `p` is `ι`-exceptional at cutoff `r`. -/
structure IsMarked (r : ℕ) (Λ : Finset FinP) : Prop where
  /-- `Λ` is disjoint from its complex conjugate. -/
  star_notMem : ∀ l ∈ Λ, star l ∉ Λ
  /-- `p` is `ι`-exceptional at cutoff `r`. -/
  isExceptional : C.IsExceptionalIota r
  /-- Every prime in `Λ` is induced by an `a`-place. -/
  induced_by_aPlace : ∀ l ∈ Λ, ∃ τ ∈ C.aPlaces, C.inducedPlace τ = l

/-- A full mark at `(p, ι)`: a marked set meeting `{inducedPlace τ, star (inducedPlace τ)}` for
every `a`-place `τ`. -/
structure IsFullMark (r : ℕ) (Λ : Finset FinP) : Prop extends C.IsMarked r Λ where
  /-- Every `a`-place induces a prime in `Λ` or the conjugate of one. -/
  mem_or_star_mem : ∀ τ ∈ C.aPlaces, C.inducedPlace τ ∈ Λ ∨ star (C.inducedPlace τ) ∈ Λ

open scoped Classical in
/-- The places of `Φ` whose induced prime lies in `Λ`. -/
abbrev placesInducing (Λ : Finset FinP) : Finset Φ :=
  univ.filter fun σ ↦ C.inducedPlace σ ∈ Λ

open scoped Classical in
/-- The places of `Φ` whose conjugate induced prime lies in `Λ`. -/
abbrev placesInducingConj (Λ : Finset FinP) : Finset Φ :=
  univ.filter fun σ ↦ star (C.inducedPlace σ) ∈ Λ

open scoped Classical in
/-- Hecke scaling exponent `A_𝔩 = a * #{τ ∈ aPlaces | inducedPlace τ = l}`. -/
def heckeScalingExponent (a : ℕ) (l : FinP) : ℕ :=
  a * (C.aPlaces.filter fun τ ↦ C.inducedPlace τ = l).card

lemma sum_heckeScalingExponent (a : ℕ) (Λ : Finset FinP) :
    ∑ l ∈ Λ, C.heckeScalingExponent a l = a * (C.aPlaces ∩ C.placesInducing Λ).card := by
  classical
  simp only [heckeScalingExponent, ← mul_sum, inter_filter, inter_univ]
  convert congrArg (a * ·) (sum_card_fiberwise_eq_card_filter C.aPlaces Λ C.inducedPlace) using 4

/-- **`exists_isFullMark`**: whenever `p` is `ι`-exceptional at cutoff `r`, a full mark exists. -/
lemma exists_isFullMark {r : ℕ} (h_exc : C.IsExceptionalIota r) :
    ∃ Λ : Finset FinP, C.IsFullMark r Λ := by
  classical
  obtain ⟨(_ : LinearOrder FinP), -⟩ := exists_wellFoundedLT FinP
  let Λ : Finset FinP := (C.aPlaces.image C.inducedPlace).filter fun l ↦ l < star l
  refine ⟨Λ, ⟨?_, h_exc, ?_⟩, ?_⟩
  · intro l hl hstar
    have h1 : l < star l := (mem_filter.1 hl).2
    have h2 : star l < star (star l) := (mem_filter.1 hstar).2
    rw [star_star] at h2
    exact lt_asymm h1 h2
  · intro l hl
    obtain ⟨τ, hτ, rfl⟩ := mem_image.1 (mem_filter.1 hl).1
    exact ⟨τ, hτ, rfl⟩
  · intro τ hτ
    have hne : star (C.inducedPlace τ) ≠ C.inducedPlace τ := h_exc.star_ne τ
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · exact Or.inl (mem_filter.2 ⟨mem_image.2 ⟨τ, hτ, rfl⟩, hlt⟩)
    · refine Or.inr (mem_filter.2 ⟨mem_image.2 ⟨(C.cF ^ C.o₀') τ,
        C.cF_pow_o₀'_mem_aPlaces hτ, C.inducedPlace_cF_pow_of_odd h_exc.odd_o₀' τ⟩, ?_⟩)
      simpa [star_star] using hgt

/-! ### Properties of marked sets (`notMem_bPlaces`, balance, and collision-freeness) -/

variable {C} {r : ℕ} {Λ : Finset FinP}

/-- **`IsMarked.notMem_bPlaces`** (`CommGroup`-free proof): if `inducedPlace σ ∈ Λ` or
`star (inducedPlace σ) ∈ Λ`, then `σ ∉ bPlaces`.

Proof: some `a`-place `τ` lies on the `cF`-orbit of `σ`, so `σ = (cF ^ i) τ`. Restricting to `M`
gives `(cFM ^ i) ν₀ = conjM ν₀`; applying `cFM ^ i` again and using `conjM ∘ cFM = cFM ∘ conjM`
gives `(cFM ^ (2 * i)) ν₀ = ν₀`, hence `o₀' ∣ 2 * i`. Since `o₀'` is odd, `o₀' ∣ i`, yielding the
contradiction `conjM ν₀ = (cFM ^ i) ν₀ = ν₀`. -/
lemma IsMarked.notMem_bPlaces (h : C.IsMarked r Λ) (σ : Φ)
    (hσ : C.inducedPlace σ ∈ Λ ∨ star (C.inducedPlace σ) ∈ Λ) : σ ∉ C.bPlaces := by
  intro h_bPlace
  obtain ⟨τ, hτ, h_ind⟩ : ∃ τ ∈ C.aPlaces,
      C.inducedPlace σ = C.inducedPlace τ ∨ C.inducedPlace σ = star (C.inducedPlace τ) := by
    rcases hσ with hmem | hmem
    · obtain ⟨τ, hτ, hτ_eq⟩ := h.induced_by_aPlace _ hmem
      exact ⟨τ, hτ, Or.inl hτ_eq.symm⟩
    · obtain ⟨τ, hτ, hτ_eq⟩ := h.induced_by_aPlace _ hmem
      exact ⟨τ, hτ, Or.inr (by rw [hτ_eq, star_star])⟩
  obtain ⟨i, rfl⟩ := (C.inducedPlace_eq_or_star_iff σ τ).1 h_ind
  have h_step : (C.cFM ^ i) C.ν₀ = C.conjM C.ν₀ := by
    calc (C.cFM ^ i) C.ν₀
        = (C.cFM ^ i) (C.resM τ) := by rw [C.mem_aPlaces.1 hτ]
      _ = C.resM ((C.cF ^ i) τ) := (C.resM_cF_pow i τ).symm
      _ = C.conjM C.ν₀ := C.resM_of_mem_bPlaces _ h_bPlace
  have h_two : (C.cFM ^ (2 * i)) C.ν₀ = C.ν₀ := by
    calc (C.cFM ^ (2 * i)) C.ν₀
        = (C.cFM ^ i) ((C.cFM ^ i) C.ν₀) := by rw [two_mul, pow_add, Equiv.Perm.mul_apply]
      _ = (C.cFM ^ i) (C.conjM C.ν₀) := by rw [h_step]
      _ = C.conjM ((C.cFM ^ i) C.ν₀) := (C.conjM_cFM_pow i C.ν₀).symm
      _ = C.conjM (C.conjM C.ν₀) := by rw [h_step]
      _ = C.ν₀ := C.conjM_involutive C.ν₀
  have hdvd_two : C.o₀' ∣ 2 * i := (C.cFM_pow_ν₀_eq_iff (2 * i)).1 h_two
  have hcop : Nat.Coprime C.o₀' 2 := Nat.coprime_two_right.2 h.isExceptional.odd_o₀'
  have hdvd : C.o₀' ∣ i := hcop.dvd_of_dvd_mul_left hdvd_two
  exact C.conjM_ν₀_ne (h_step.symm.trans ((C.cFM_pow_ν₀_eq_iff i).2 hdvd))

/-- Every prime in a marked set differs from its complex conjugate (it is split over the maximal
real subfield). -/
lemma IsMarked.star_ne_of_mem (h : C.IsMarked r Λ) {l : FinP} (hl : l ∈ Λ) : star l ≠ l :=
  fun h_eq ↦ h.star_notMem l hl (by rwa [h_eq])

/-- A marked set has cardinality at most `#aPlaces`. -/
lemma IsMarked.card_le_card_aPlaces (h : C.IsMarked r Λ) : Λ.card ≤ C.aPlaces.card :=
  card_le_card_of_surjOn C.inducedPlace fun l hl ↦
    let ⟨τ, hτ, hτ_eq⟩ := h.induced_by_aPlace l hl
    ⟨τ, hτ, hτ_eq⟩

/-- A marked set has cardinality at most `Fintype.card Φ`. -/
lemma IsMarked.card_le (h : C.IsMarked r Λ) : Λ.card ≤ Fintype.card Φ :=
  h.card_le_card_aPlaces.trans (card_le_univ C.aPlaces)

/-- For odd `e`, `cF ^ e` carries `placesInducingConj Λ` onto `placesInducing Λ`. -/
lemma IsMarked.cF_pow_mem_placesInducing_iff (_h : C.IsMarked r Λ) {e : ℕ} (he : Odd e) (σ : Φ) :
    (C.cF ^ e) σ ∈ C.placesInducing Λ ↔ σ ∈ C.placesInducingConj Λ := by
  simp [placesInducing, placesInducingConj, C.inducedPlace_cF_pow_of_odd he]

/-- For odd `e`, `cF ^ e` carries `placesInducing Λ` onto `placesInducingConj Λ`. -/
lemma IsMarked.cF_pow_mem_placesInducingConj_iff (_h : C.IsMarked r Λ) {e : ℕ} (he : Odd e)
    (σ : Φ) :
    (C.cF ^ e) σ ∈ C.placesInducingConj Λ ↔ σ ∈ C.placesInducing Λ := by
  simp [placesInducing, placesInducingConj, C.inducedPlace_cF_pow_of_odd he]

open scoped Classical in
/-- **Prime-by-prime balance**: for any marked prime `l ∈ Λ` and any weight function `G : Φ → ℝ`
that is constant outside `bPlaces`, the sum of `G` over places inducing `l` equals the sum over
places inducing `star l`. (Replaces `Equiv.mulLeft (placeOfInt (-p))` by `C.cF`.) -/
lemma IsMarked.sum_inducedPlace_eq_sum_star (h : C.IsMarked r Λ) {l : FinP} (hl : l ∈ Λ)
    {G : Φ → ℝ} (hG : ∀ σ τ : Φ, σ ∉ C.bPlaces → τ ∉ C.bPlaces → G σ = G τ) :
    ∑ τ : Φ with C.inducedPlace τ = l, G τ =
      ∑ τ : Φ with C.inducedPlace τ = star l, G τ := by
  refine Finset.sum_equiv C.cF ?_ ?_
  · intro τ
    simp [C.inducedPlace_cF, star_inj]
  · intro τ hτ
    have hτ_mem : C.inducedPlace τ ∈ Λ := (mem_filter.1 hτ).2 ▸ hl
    have hτ_notB : τ ∉ C.bPlaces := h.notMem_bPlaces τ (Or.inl hτ_mem)
    have hcFτ_notB : C.cF τ ∉ C.bPlaces :=
      h.notMem_bPlaces (C.cF τ) (Or.inr (by simpa [C.inducedPlace_cF] using hτ_mem))
    exact hG τ (C.cF τ) hτ_notB hcFτ_notB

open scoped Classical in
/-- **Total marked-set balance**: for any `G : Φ → FinP → ℝ` whose `Φ`-dependence is constant
outside `bPlaces`, summing `G τ (inducedPlace τ)` over `placesInducing Λ` equals summing
`G τ (star (inducedPlace τ))` over `placesInducingConj Λ`. -/
lemma IsMarked.sum_placesInducing_eq_sum_placesInducingConj (h : C.IsMarked r Λ)
    {G : Φ → FinP → ℝ}
    (hG : ∀ (l : FinP) (σ τ : Φ), σ ∉ C.bPlaces → τ ∉ C.bPlaces → G σ l = G τ l) :
    ∑ τ ∈ C.placesInducing Λ, G τ (C.inducedPlace τ) =
      ∑ τ ∈ C.placesInducingConj Λ, G τ (star (C.inducedPlace τ)) := by
  have h_group (f : Φ → FinP) :
      ∑ τ : Φ with f τ ∈ Λ, G τ (f τ) =
        ∑ l ∈ Λ, ∑ τ : Φ with f τ = l, G τ l := by
    simp_rw [sum_filter]
    rw [sum_comm]
    simp
  rw [h_group C.inducedPlace, h_group fun τ ↦ star (C.inducedPlace τ)]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [h.sum_inducedPlace_eq_sum_star hl (hG l)]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext τ
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hτ ↦ by rw [hτ, star_star], fun hτ ↦ by rw [← hτ, star_star]⟩

open scoped Classical in
/-- Signed-difference form of `sum_placesInducing_eq_sum_placesInducingConj`. -/
lemma IsMarked.sum_inducedPlace_sub_star_eq_zero (h : C.IsMarked r Λ)
    {G : Φ → FinP → ℝ}
    (hG : ∀ (l : FinP) (σ τ : Φ), σ ∉ C.bPlaces → τ ∉ C.bPlaces → G σ l = G τ l) :
    ∑ τ : Φ, ((if C.inducedPlace τ ∈ Λ then G τ (C.inducedPlace τ) else 0) -
      (if star (C.inducedPlace τ) ∈ Λ then G τ (star (C.inducedPlace τ)) else 0)) = 0 := by
  simp [sum_sub_distrib, ← sum_filter, h.sum_placesInducing_eq_sum_placesInducingConj hG]

open scoped Classical in
/-- **Collision-freeness of a full mark**: for any odd `e` and any `a`-place `τ` outside
`placesInducing Λ`, its partner `(cF ^ e) τ` lies in `placesInducing Λ` (so no collision pair
`(τ, (cF ^ e) τ)` can remain in `aPlaces \ placesInducing Λ`). -/
lemma IsFullMark.no_collision (h : C.IsFullMark r Λ) {e : ℕ} (he : Odd e) {τ : Φ}
    (hτ : τ ∈ C.aPlaces \ C.placesInducing Λ) :
    (C.cF ^ e) τ ∉ C.aPlaces \ C.placesInducing Λ := by
  obtain ⟨h_aPlace, h_notMem⟩ := mem_sdiff.1 hτ
  have h_conj : τ ∈ C.placesInducingConj Λ := by
    have h_or := h.mem_or_star_mem τ h_aPlace
    exact mem_filter.2 ⟨mem_univ τ, h_or.resolve_left (by simpa [placesInducing] using h_notMem)⟩
  have h_partner : (C.cF ^ e) τ ∈ C.placesInducing Λ :=
    (h.toIsMarked.cF_pow_mem_placesInducing_iff he τ).2 h_conj
  exact notMem_sdiff_of_mem_right h_partner

/-- **Large-prime specialization (`o₀'(ι) = 1`, e.g. `p ≥ m` so `r = 1`)**: when `o₀'(ι) = 1`,
every place inducing a prime in `Λ` (or its conjugate) is an `a`-place. -/
lemma IsMarked.mem_aPlaces_of_o₀'_eq_one (h : C.IsMarked r Λ) (ho : C.o₀' = 1) {σ : Φ}
    (hσ : C.inducedPlace σ ∈ Λ ∨ star (C.inducedPlace σ) ∈ Λ) : σ ∈ C.aPlaces := by
  obtain ⟨τ, hτ, h_ind⟩ : ∃ τ ∈ C.aPlaces,
      C.inducedPlace σ = C.inducedPlace τ ∨ C.inducedPlace σ = star (C.inducedPlace τ) := by
    rcases hσ with hmem | hmem
    · obtain ⟨τ, hτ, hτ_eq⟩ := h.induced_by_aPlace _ hmem
      exact ⟨τ, hτ, Or.inl hτ_eq.symm⟩
    · obtain ⟨τ, hτ, hτ_eq⟩ := h.induced_by_aPlace _ hmem
      exact ⟨τ, hτ, Or.inr (by rw [hτ_eq, star_star])⟩
  obtain ⟨i, rfl⟩ := (C.inducedPlace_eq_or_star_iff σ τ).1 h_ind
  exact (C.cF_pow_mem_aPlaces_iff hτ i).2 (ho ▸ one_dvd i)

end MarkedPlaceContext

end New.Tower

end
