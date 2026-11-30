module

public import Lib.Analytic.EffectivePIT.Lemma51Tails
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Quadratic splitting bridge for `Lib.Analytic.EffectivePIT` and `Lib.Analytic.PrimeSelection`

For any number field `H` and any prime `d ≡ 3 (mod 4)` unramified in `H`, let
`L = quadField H 1 d = H(√(-d))`. This module proves:
1. **`primeVonMangoldtCoeff_quadField_sub`**: for every `n : ℕ`,
   `primeVonMangoldtCoeff (quadField H 1 d) Set.univ n - primeVonMangoldtCoeff H Set.univ n =`
   `  primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)`
   (note that for prime `d ≡ 3 (mod 4)`, `jacobiSym (n : ℤ) d` agrees with the Kronecker symbol
   `χ_{-d}(n)` for every `n : ℕ`, including `n = 2` and `d ∣ n`).
2. **`psiDiff_quadField_eq_sum_jacobiSym`**:
   `psiDiff H (quadField H 1 d) t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)`.
3. **`limUnder_partialSum_jacobiSym`**:
   `limUnder atTop (fun z : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)) * ((n : ℝ)⁻¹ - z⁻¹)) = -(logDeriv (quadLOf H _) 1).re`.
4. **`lemma51_jacobiSym_PNT_input`**: packages the exact PNT hypothesis required by
   `Lib.Analytic.PrimeSelection`: for all `Q ≥ Q₀`, at most one prime `d ≤ Q`
   (`d ≡ 3 (mod 4)`, unramified in `H`) is exceptional, and every non-exceptional prime
   `d ∈ [Q / 2, Q]` satisfies `|∑_{n ≤ t} a_H(n) * J(n | d)| ≤ C * t * exp (-c₀ * √(log t))`
   for all `t ≥ exp (C₀ * (log Q) ^ 2)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric NumberField IsDedekindDomain IntermediateField
  Polynomial Set TauCeti TauCeti.LFunctions
open scoped NumberField Topology Real nonZeroDivisors

namespace Lib.EffectivePIT

/-! ### Part 1: Jacobi/Legendre identities and finite-field root criterion for `X² - X + (d+1)/4` -/

section FiniteFieldRoot

theorem jacobiSym_two_of_mod_four_eq_three {d : ℕ} (hd3 : d % 4 = 3) :
    jacobiSym 2 d = if d % 8 = 7 then 1 else -1 := by
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have hd8 : d % 8 = 3 ∨ d % 8 = 7 := by omega
  rcases hd8 with h3 | h7
  · simp [h3]; omega
  · simp [h7]; omega

theorem legendreSym_neg_prime_eq_jacobiSym {p d : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hd : d.Prime) (hd3 : d % 4 = 3) :
    legendreSym p (-(d : ℤ)) = jacobiSym (p : ℤ) d := by
  have : Fact d.Prime := ⟨hd⟩
  have hp_odd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
  have hd_odd : d % 2 = 1 := by omega
  have hneg : legendreSym p (-(d : ℤ)) = legendreSym p (-1) * legendreSym p d := by
    rw [show (-(d : ℤ)) = (-1) * (d : ℤ) by ring, legendreSym.mul]
  rw [hneg, legendreSym.at_neg_one hp2, jacobiSym.legendreSym.to_jacobiSym]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp1 | hp3
  · have hχ : ZMod.χ₄ p = 1 := by rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp1, hp_odd]
    have hqr := jacobiSym.quadratic_reciprocity_one_mod_four hp1 (Nat.odd_iff.mpr hd_odd)
    rw [hχ, one_mul, hqr]
  · have hχ : ZMod.χ₄ p = -1 := by rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hp3, hp_odd]
    have hqr := jacobiSym.quadratic_reciprocity_three_mod_four hp3 hd3
    rw [hχ, hqr]
    ring

private lemma geom_sum_mod_two_eq_of_odd {p : ℕ} (hp : p % 2 = 1) (f : ℕ) :
    (∑ i ∈ Finset.range f, p ^ i) % 2 = f % 2 := by
  induction f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ n % 2 = 1 := by
      rw [Nat.pow_mod, hp, one_pow]; norm_num
    rw [hpow]
    omega

private lemma int_pow_eq_of_sq_eq_one {z : ℤ} (hz : z ^ 2 = 1) {a b : ℕ} (hab : a % 2 = b % 2) :
    z ^ a = z ^ b := by
  have ha : z ^ a = z ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hz, one_pow, one_mul]
  have hb : z ^ b = z ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [ha, hb, hab]

/-- In any finite field `F` of prime-power cardinality `p ^ f` (`f ≥ 1`, `CharP F p`, `p ≠ d`),
the polynomial `X² - X + (d + 1) / 4` has a root in `F` iff `jacobiSym (p ^ f) d = 1`. -/
theorem exists_root_quadPoly_iff_jacobiSym_eq_one {F : Type*} [Field F] [Fintype F]
    {p f d : ℕ} (hp : p.Prime) [CharP F p] (hcard : Fintype.card F = p ^ f) (hf : 1 ≤ f)
    (hd : d.Prime) (hd3 : d % 4 = 3) (hpd : p ≠ d) :
    (∃ x : F, x ^ 2 - x + (((d + 1) / 4 : ℕ) : F) = 0) ↔ jacobiSym ((p ^ f : ℕ) : ℤ) d = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h4d : 4 * ((d + 1) / 4) = d + 1 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    have hchar2 : ∀ a : F, a + a = 0 := fun a ↦ by
      have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination a * h2
    have hneg : ∀ a : F, -a = a := fun a ↦ by
      have := hchar2 a
      exact eq_of_sub_eq_zero (by linear_combination -this)
    have hj2 : jacobiSym (2 : ℤ) d = if d % 8 = 7 then 1 else -1 :=
      jacobiSym_two_of_mod_four_eq_three hd3
    have hjpow : jacobiSym ((2 ^ f : ℕ) : ℤ) d = (if d % 8 = 7 then (1 : ℤ) else -1) ^ f := by
      rw [Nat.cast_pow, Nat.cast_ofNat, jacobiSym.pow_left, hj2]
    have hd8 : d % 8 = 7 ∨ d % 8 = 3 := by omega
    rcases hd8 with h7 | h3
    · have heven : Even ((d + 1) / 4) := ⟨(d + 1) / 8, by omega⟩
      obtain ⟨m, hm⟩ := heven
      have hc0 : (((d + 1) / 4 : ℕ) : F) = 0 := by
        rw [hm, Nat.cast_add]; exact hchar2 _
      rw [hc0, hjpow]
      simp only [h7, ↓reduceIte, one_pow]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, by simp⟩⟩
    · have hc1 : (((d + 1) / 4 : ℕ) : F) = 1 := by
        have hdecomp : (d + 1) / 4 = 2 * ((d + 1) / 4 / 2) + 1 := by omega
        rw [hdecomp, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2,
          zero_mul, zero_add, Nat.cast_one]
      have hne7 : d % 8 ≠ 7 := by omega
      rw [hc1, hjpow]
      simp only [hne7, ↓reduceIte]
      have hcardU : Fintype.card Fˣ = 2 ^ f - 1 := by
        rw [Fintype.card_units, hcard]
      constructor
      · rintro ⟨x, hx⟩
        have hx0 : x ≠ 0 := by rintro rfl; simp at hx
        have hx1 : x ≠ 1 := by rintro rfl; simp at hx
        have hx3 : x ^ 3 = 1 := by
          have hadd : x ^ 2 + x + 1 = 0 := by simpa [sub_eq_add_neg, hneg] using hx
          linear_combination (x - 1) * hadd
        let u : Fˣ := Units.mk0 x hx0
        have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hx3)
        have hu1 : u ≠ 1 := fun h ↦ hx1 (congrArg Units.val h)
        have hord : orderOf u = 3 :=
          (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hu3)
            |>.resolve_left (fun h1 ↦ hu1 (orderOf_eq_one_iff.mp h1))
        have h3dvd : 3 ∣ 2 ^ f - 1 := by
          rw [← hcardU, ← hord]; exact orderOf_dvd_card
        have hf_even : Even f := by
          by_contra hnot
          have hf_odd : f % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot)
          have hpow1 : (2 ^ f : ℕ) % 3 = 1 := by
            have hge : 1 ≤ 2 ^ f := Nat.one_le_pow f 2 two_pos
            obtain ⟨k, hk⟩ := h3dvd
            omega
          have hpow2 : (2 ^ f : ℕ) % 3 = 2 := by
            have : ∀ n : ℕ, (2 ^ (2 * n + 1) : ℕ) % 3 = 2 := fun n ↦ by
              induction n with
              | zero => norm_num
              | succ m ihm =>
                rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ihm]
                norm_num
            have hfeq : f = 2 * (f / 2) + 1 := by omega
            rw [hfeq]; exact this (f / 2)
          omega
        exact hf_even.neg_one_pow
      · intro hneg1
        have hf_even : Even f := by
          by_contra hnot
          have hodd_f : Odd f := Nat.not_even_iff_odd.mp hnot
          rw [hodd_f.neg_one_pow] at hneg1
          omega
        obtain ⟨k, rfl⟩ := hf_even
        have h3dvd : 3 ∣ Fintype.card Fˣ := by
          rw [hcardU]
          have hmod_all : ∀ n : ℕ, (2 ^ (n + n) : ℕ) % 3 = 1 := fun n ↦ by
            induction n with
            | zero => norm_num
            | succ m ihm =>
              rw [show (m + 1) + (m + 1) = (m + m) + 2 by omega, pow_add, Nat.mul_mod, ihm]
              norm_num
          have hmod := hmod_all k
          have hge : 1 ≤ 2 ^ (k + k) := Nat.one_le_pow _ 2 two_pos
          omega
        have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := Fˣ) 3 h3dvd
        let x : F := u
        have hx1 : x ≠ 1 := by
          intro h
          have : u = 1 := Units.ext h
          rw [this, orderOf_one] at hu
          omega
        have hx3 : x ^ 3 = 1 := by
          have := pow_orderOf_eq_one u
          rw [hu] at this
          exact congrArg Units.val this
        have hfac : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx3
        have hadd : x ^ 2 + x + 1 = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx1)
        refine ⟨x, ?_⟩
        simpa [sub_eq_add_neg, hneg] using hadd
  · -- Odd prime `p ≠ 2`, `p ≠ d`.
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have h2ne : (2 : F) ≠ 0 := by
      intro h0
      have h2dvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h0)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd)
    have h4ne : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
    have hringChar : ringChar F ≠ 2 := by
      rw [ringChar.eq F p]; exact hp2
    have h4cast : (4 : F) * (((d + 1) / 4 : ℕ) : F) = (d : F) + 1 := by
      rw [← Nat.cast_ofNat (n := 4), ← Nat.cast_mul, h4d, Nat.cast_add, Nat.cast_one]
    have hiff_sq : (∃ x : F, x ^ 2 - x + (((d + 1) / 4 : ℕ) : F) = 0) ↔ IsSquare (-(d : F)) := by
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨2 * x - 1, ?_⟩
        linear_combination -(4 : F) * hx + h4cast
      · rintro ⟨y, hy⟩
        refine ⟨(y + 1) / 2, ?_⟩
        apply mul_left_cancel₀ h4ne
        rw [mul_zero]
        have h2y : (2 : F) * ((y + 1) / 2) = y + 1 := mul_div_cancel₀ _ h2ne
        linear_combination -hy + h4cast + (2 * ((y + 1) / 2) + y - 1) * h2y
    rw [hiff_sq]
    have hnd_ne : (-(d : F)) ≠ 0 := by
      rw [neg_ne_zero]
      intro h0
      have hdvd : p ∣ d := (CharP.cast_eq_zero_iff F p d).mp h0
      exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd).mp hdvd)
    rw [← quadraticChar_one_iff_isSquare hnd_ne, quadraticChar_eq_pow_of_char_ne_two hringChar hnd_ne]
    -- Compute `(-(d : F)) ^ (Fintype.card F / 2)` via `ZMod p →+* F` and `legendreSym_neg_prime_eq_jacobiSym`.
    let S : ℕ := ∑ i ∈ Finset.range f, p ^ i
    have hdiv2 : Fintype.card F / 2 = (p / 2) * S := by
      rw [hcard]
      have hgeom : (p - 1) * S = p ^ f - 1 := by
        have haux : ∀ n : ℕ, (p - 1) * (∑ i ∈ Finset.range n, p ^ i) = p ^ n - 1 := fun n ↦ by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih]
            have hm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
            have hle : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ m)
            have hpm : (p - 1) * p ^ m = p ^ (m + 1) - p ^ m := by
              rw [pow_succ', Nat.sub_mul, one_mul]
            rw [hpm]
            omega
        exact haux f
      have h2p : 2 * (p / 2) = p - 1 := by omega
      have h2pf : 2 * (p ^ f / 2) = p ^ f - 1 := by
        have : p ^ f % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; norm_num
        omega
      have : 2 * ((p / 2) * S) = 2 * (p ^ f / 2) := by
        calc 2 * ((p / 2) * S) = (2 * (p / 2)) * S := by ring
          _ = (p - 1) * S := by rw [h2p]
          _ = p ^ f - 1 := hgeom
          _ = 2 * (p ^ f / 2) := h2pf.symm
      omega
    have hstep : (-(d : F)) ^ (p / 2) = ((jacobiSym (p : ℤ) d : ℤ) : F) := by
      let φ : ZMod p →+* F := ZMod.castHom dvd_rfl F
      have hφ_neg : φ (-(d : ZMod p)) = -(d : F) := by simp [φ]
      have hringCharZ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
      have hcardZ : Fintype.card (ZMod p) = p := ZMod.card p
      have hqZ : (quadraticChar (ZMod p) (-(d : ZMod p)) : ZMod p) = (-(d : ZMod p)) ^ (p / 2) := by
        have h := quadraticChar_eq_pow_of_char_ne_two' hringCharZ (-(d : ZMod p))
        rwa [hcardZ] at h
      have hmap := congrArg φ hqZ
      rw [map_pow, hφ_neg, map_intCast] at hmap
      rw [← hmap]
      have hleg : quadraticChar (ZMod p) (-(d : ZMod p)) = legendreSym p (-(d : ℤ)) := by
        simp [legendreSym]
      rw [hleg, legendreSym_neg_prime_eq_jacobiSym hp2 hd hd3]
    have hpow_eq : (-(d : F)) ^ (Fintype.card F / 2) = ((jacobiSym ((p ^ f : ℕ) : ℤ) d : ℤ) : F) := by
      rw [hdiv2, pow_mul, hstep, ← Int.cast_pow, Nat.cast_pow, jacobiSym.pow_left]
      congr 1
      have hjp_ne : jacobiSym (p : ℤ) d ≠ 0 := by
        intro h0
        rw [jacobiSym.eq_zero_iff] at h0
        rcases h0 with ⟨_, hgcd⟩
        rw [Int.gcd_natCast_natCast] at hgcd
        have hdvd : d ∣ p := by
          have h2 : Nat.gcd p d ∣ d := Nat.gcd_dvd_right p d
          rcases (Nat.dvd_prime hd).mp h2 with h0 | heq
          · exact (hgcd h0).elim
          · rw [← heq]; exact Nat.gcd_dvd_left p d
        exact hpd ((Nat.prime_dvd_prime_iff_eq hd hp).mp hdvd).symm
      have hjp_sq : jacobiSym (p : ℤ) d ^ 2 = 1 := by
        rcases jacobiSym.trichotomy (p : ℤ) d with h0 | h1 | hm1
        · exact (hjp_ne h0).elim
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
      exact int_pow_eq_of_sq_eq_one hjp_sq (geom_sum_mod_two_eq_of_odd hp_odd f)
    have hjp_tri : jacobiSym ((p ^ f : ℕ) : ℤ) d = 1 ∨ jacobiSym ((p ^ f : ℕ) : ℤ) d = -1 := by
      rcases jacobiSym.trichotomy ((p ^ f : ℕ) : ℤ) d with h0 | h1 | hm1
      · exfalso
        rw [jacobiSym.eq_zero_iff, Int.gcd_natCast_natCast] at h0
        have h2 : Nat.gcd (p ^ f) d ∣ d := Nat.gcd_dvd_right _ _
        rcases (Nat.dvd_prime hd).mp h2 with h1' | heq
        · exact h0.2 h1'
        · have hd_dvd : d ∣ p ^ f := heq ▸ Nat.gcd_dvd_left _ _
          exact hpd ((Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow hd_dvd)).symm
      · exact Or.inl h1
      · exact Or.inr hm1
    rw [hpow_eq]
    rcases hjp_tri with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]
      have hneg1_ne : (-1 : F) ≠ 1 := by
        intro heq
        have : (2 : F) = 0 := by linear_combination -heq
        exact h2ne this
      simp [hneg1_ne]

end FiniteFieldRoot

/-! ### Part 2: Prime-power von Mangoldt formula over rational primes -/

section VonMangoldtPrimeSum

theorem primeVonMangoldtCoeff_prime_pow_eq_sum (K : Type*) [Field K] [NumberField K]
    {p k : ℕ} (hp : p.Prime) [(Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal] (hk : 1 ≤ k) :
    primeVonMangoldtCoeff K Set.univ (p ^ k) =
      ∑ P : (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K),
        if P.val.inertiaDeg ℤ ∣ k then (P.val.inertiaDeg ℤ : ℝ) * Real.log p else 0 := by
  classical
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let F : Finset ((Ideal (𝓞 K))⁰) :=
    (normFiber K (p ^ k)).filter (fun I ↦ IsPrimePow (I : Ideal (𝓞 K)))
  have hsum_F : primeVonMangoldtCoeff K Set.univ (p ^ k) =
      ∑ I ∈ F, primeVonMangoldtWeight K Set.univ I := by
    rw [primeVonMangoldtCoeff_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    split_ifs with hI
    · rfl
    · exact primeVonMangoldtWeight_eq_zero_of_not_isPrimePow hI
  let G : Finset ((Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K)) :=
    Finset.univ.filter (fun P ↦ P.val.inertiaDeg ℤ ∣ k)
  rw [hsum_F, ← Finset.sum_filter]
  -- Bijection `G → F` sending `P ↦ P ^ (k / P.inertiaDeg ℤ)`.
  refine (Finset.sum_nbij'
    (s := G) (t := F)
    (fun P ↦ (⟨P.val ^ (k / P.val.inertiaDeg ℤ),
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (by
        have := P.2.1; have := P.2.2
        exact Ideal.ne_bot_of_liesOver_of_ne_bot
          (Ideal.span_singleton_eq_bot (x := (p : ℤ)).not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) P.val))⟩ :
      (Ideal (𝓞 K))⁰))
    (fun I ↦ if hI : IsPrimePow (I : Ideal (𝓞 K)) then
      let A : IdealPrimePower K := ⟨I, hI⟩
      if hmem : (primePowerBase A).asIdeal ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K)
      then ⟨(primePowerBase A).asIdeal, hmem⟩
      else Classical.choice (by
        have hne : (Ideal.span ({(p : ℤ)} : Set ℤ)) ≠ ⊤ :=
          Ideal.span_singleton_eq_top.not.mpr (by simp [Int.isUnit_iff, hp.ne_one])
        obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.map (algebraMap ℤ (𝓞 K))
          (Ideal.span ({(p : ℤ)} : Set ℤ))) (by
            intro htop
            have : IsUnit (p : 𝓞 K) := by
              rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at htop
              simpa using htop
            have hnorm := this.map (Algebra.norm ℤ)
            have hnd : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ Module.finrank ℚ K := by
              have : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
              rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
            rw [hnd, isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff] at hnorm
            have := hp.two_le; omega)
        have hlo : M.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
          (Ideal.liesOver_span_iff hM.ne_top hp_int).mpr
            (by simpa using hle (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))
        exact ⟨⟨M, hM.isPrime, hlo⟩⟩)
    else Classical.choice (by
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))) (by
        intro htop
        have hnorm := (Ideal.span_singleton_eq_top.mp htop).map (Algebra.norm ℤ)
        have hnd : Algebra.norm ℤ (p : 𝓞 K) = (p : ℤ) ^ Module.finrank ℚ K := by
          have : (p : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
          rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
        rw [hnd, isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff] at hnorm
        have := hp.two_le; omega)
      have hlo : M.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
        (Ideal.liesOver_span_iff hM.ne_top hp_int).mpr (by simpa using hle (Ideal.mem_span_singleton_self _))
      exact ⟨⟨M, hM.isPrime, hlo⟩⟩))
    ?_ ?_ ?_ ?_ ?_).symm
  · -- `G → F`
    intro P hP
    have hdvd : P.val.inertiaDeg ℤ ∣ k := (Finset.mem_filter.mp hP).2
    have := P.2.1; have := P.2.2
    have hf_pos : 0 < P.val.inertiaDeg ℤ := P.val.inertiaDeg_pos ℤ
    have he_pos : 0 < k / P.val.inertiaDeg ℤ := Nat.div_pos (Nat.le_of_dvd hk hdvd) hf_pos
    have hP_ne_bot : P.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
      (Ideal.span_singleton_eq_bot (x := (p : ℤ)).not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) P.val
    have hnormP : Ideal.absNorm P.val = p ^ P.val.inertiaDeg ℤ := by
      have := Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val
      simpa using this.symm
    rw [Finset.mem_filter, mem_normFiber]
    refine ⟨?_, ?_⟩
    · rw [map_pow, hnormP, ← pow_mul, Nat.mul_div_cancel' hdvd]
    · exact ⟨P.val, k / P.val.inertiaDeg ℤ, Ideal.prime_of_isPrime hP_ne_bot P.2.1, he_pos, rfl⟩
  · -- `F → G`
    intro I hI
    have hnormI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ k :=
      (mem_normFiber K).mp (Finset.mem_filter.mp hI).1
    have hpp : IsPrimePow (I : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI).2
    let A : IdealPrimePower K := ⟨I, hpp⟩
    have hN : (Ideal.absNorm (primePowerBase A).asIdeal) ^ primePowerExponent A = p ^ k := by
      rw [← map_pow, primePowerBase_pow_primePowerExponent A]; exact hnormI
    have hrat : rationalPrimeBelow (primePowerBase A) = p := by
      have hP_dvd : Ideal.absNorm (primePowerBase A).asIdeal ∣ p ^ k :=
        hN ▸ dvd_pow_self _ (primePowerExponent_pos A).ne'
      have hq_dvd : rationalPrimeBelow (primePowerBase A) ∣ p ^ k := by
        have h1 : rationalPrimeBelow (primePowerBase A) ∣ Ideal.absNorm (primePowerBase A).asIdeal := by
          rw [absNorm_eq_rationalPrimeBelow_pow]
          exact dvd_pow_self _ ((primePowerBase A).asIdeal.inertiaDeg_pos ℤ).ne'
        exact h1.trans hP_dvd
      exact (Nat.prime_dvd_prime_iff_eq (prime_rationalPrimeBelow _) hp).mp
        ((prime_rationalPrimeBelow _).dvd_of_dvd_pow hq_dvd)
    have hmem : (primePowerBase A).asIdeal ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) := by
      refine ⟨(primePowerBase A).isPrime, (Ideal.liesOver_iff _ _).mpr ?_⟩
      exact ((under_eq_span_rationalPrimeBelow (primePowerBase A)).trans (by rw [hrat])).symm
    have hmem' : (primePowerBase ⟨I, hpp⟩).asIdeal ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) :=
      hmem
    simp only [hpp, hmem', ↓reduceDIte, G, Finset.mem_filter, Finset.mem_univ, true_and]
    have : (primePowerBase A).asIdeal.IsPrime := (primePowerBase A).isPrime
    have : (primePowerBase A).asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := hmem.2
    have hnormP : Ideal.absNorm (primePowerBase A).asIdeal = p ^ (primePowerBase A).asIdeal.inertiaDeg ℤ := by
      simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) (primePowerBase A).asIdeal).symm
    rw [hnormP, ← pow_mul] at hN
    have hmul : (primePowerBase A).asIdeal.inertiaDeg ℤ * primePowerExponent A = k :=
      Nat.pow_right_injective hp.one_lt hN
    exact ⟨primePowerExponent A, hmul.symm⟩
  · -- Left inverse on `G`
    intro P hP
    have hdvd : P.val.inertiaDeg ℤ ∣ k := (Finset.mem_filter.mp hP).2
    have := P.2.1; have := P.2.2
    have hf_pos : 0 < P.val.inertiaDeg ℤ := P.val.inertiaDeg_pos ℤ
    have he_pos : 0 < k / P.val.inertiaDeg ℤ := Nat.div_pos (Nat.le_of_dvd hk hdvd) hf_pos
    have hP_ne_bot : P.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
      (Ideal.span_singleton_eq_bot (x := (p : ℤ)).not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) P.val
    let P_h : HeightOneSpectrum (𝓞 K) := ⟨P.val, P.2.1, hP_ne_bot⟩
    have hpp : IsPrimePow (P.val ^ (k / P.val.inertiaDeg ℤ)) :=
      ⟨P.val, k / P.val.inertiaDeg ℤ, Ideal.prime_of_isPrime hP_ne_bot P.2.1, he_pos, rfl⟩
    let I0 : (Ideal (𝓞 K))⁰ := ⟨P.val ^ (k / P.val.inertiaDeg ℤ),
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hP_ne_bot)⟩
    let A : IdealPrimePower K := ⟨I0, hpp⟩
    have hbase : primePowerBase A = P_h := by
      have h1 : (primePowerBase A).asIdeal ^ primePowerExponent A = P_h.asIdeal ^ (k / P.val.inertiaDeg ℤ) :=
        primePowerBase_pow_primePowerExponent A
      have hdvdP : P_h.asIdeal ∣ (primePowerBase A).asIdeal ^ primePowerExponent A :=
        h1 ▸ dvd_pow_self _ he_pos.ne'
      have hdvdP' : P_h.asIdeal ∣ (primePowerBase A).asIdeal :=
        (Ideal.prime_of_isPrime hP_ne_bot P.2.1).dvd_of_dvd_pow hdvdP
      have hle : (primePowerBase A).asIdeal ≤ P_h.asIdeal := Ideal.dvd_iff_le.mp hdvdP'
      have hmax : (primePowerBase A).asIdeal.IsMaximal :=
        (primePowerBase A).isPrime.isMaximal (primePowerBase A).ne_bot
      exact HeightOneSpectrum.ext (hmax.eq_of_le P.2.1.ne_top hle)
    have hmem : (primePowerBase ⟨⟨P.val ^ (k / P.val.inertiaDeg ℤ),
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hP_ne_bot)⟩, hpp⟩).asIdeal ∈
        (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) := by
      change (primePowerBase A).asIdeal ∈ _
      rw [hbase]; exact P.2
    simp only [hpp, hmem, ↓reduceDIte]
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal hbase)
  · -- Right inverse on `F`
    intro I hI
    have hnormI : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ k :=
      (mem_normFiber K).mp (Finset.mem_filter.mp hI).1
    have hpp : IsPrimePow (I : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI).2
    let A : IdealPrimePower K := ⟨I, hpp⟩
    have hN : (Ideal.absNorm (primePowerBase A).asIdeal) ^ primePowerExponent A = p ^ k := by
      rw [← map_pow, primePowerBase_pow_primePowerExponent A]; exact hnormI
    have hrat : rationalPrimeBelow (primePowerBase A) = p := by
      have hP_dvd : Ideal.absNorm (primePowerBase A).asIdeal ∣ p ^ k :=
        hN ▸ dvd_pow_self _ (primePowerExponent_pos A).ne'
      have hq_dvd : rationalPrimeBelow (primePowerBase A) ∣ p ^ k := by
        have h1 : rationalPrimeBelow (primePowerBase A) ∣ Ideal.absNorm (primePowerBase A).asIdeal := by
          rw [absNorm_eq_rationalPrimeBelow_pow]
          exact dvd_pow_self _ ((primePowerBase A).asIdeal.inertiaDeg_pos ℤ).ne'
        exact h1.trans hP_dvd
      exact (Nat.prime_dvd_prime_iff_eq (prime_rationalPrimeBelow _) hp).mp
        ((prime_rationalPrimeBelow _).dvd_of_dvd_pow hq_dvd)
    have hmem : (primePowerBase A).asIdeal ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) := by
      refine ⟨(primePowerBase A).isPrime, (Ideal.liesOver_iff _ _).mpr ?_⟩
      exact ((under_eq_span_rationalPrimeBelow (primePowerBase A)).trans (by rw [hrat])).symm
    have hmem' : (primePowerBase ⟨I, hpp⟩).asIdeal ∈ (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 K) :=
      hmem
    simp only [hpp, hmem', ↓reduceDIte]
    apply Subtype.ext
    have : (primePowerBase A).asIdeal.IsPrime := (primePowerBase A).isPrime
    have : (primePowerBase A).asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := hmem.2
    have hnormP : Ideal.absNorm (primePowerBase A).asIdeal = p ^ (primePowerBase A).asIdeal.inertiaDeg ℤ := by
      simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) (primePowerBase A).asIdeal).symm
    rw [hnormP, ← pow_mul] at hN
    have hmul : (primePowerBase A).asIdeal.inertiaDeg ℤ * primePowerExponent A = k :=
      Nat.pow_right_injective hp.one_lt hN
    have hexp : k / (primePowerBase A).asIdeal.inertiaDeg ℤ = primePowerExponent A := by
      rw [← hmul, Nat.mul_div_cancel_left _ ((primePowerBase A).asIdeal.inertiaDeg_pos ℤ)]
    change (primePowerBase A).asIdeal ^ (k / (primePowerBase A).asIdeal.inertiaDeg ℤ) = (I : Ideal (𝓞 K))
    rw [hexp]
    exact primePowerBase_pow_primePowerExponent A
  · -- Value equality on `G`
    intro P hP
    have hdvd : P.val.inertiaDeg ℤ ∣ k := (Finset.mem_filter.mp hP).2
    have := P.2.1; have := P.2.2
    have hf_pos : 0 < P.val.inertiaDeg ℤ := P.val.inertiaDeg_pos ℤ
    have he_pos : 0 < k / P.val.inertiaDeg ℤ := Nat.div_pos (Nat.le_of_dvd hk hdvd) hf_pos
    have hP_ne_bot : P.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
      (Ideal.span_singleton_eq_bot (x := (p : ℤ)).not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) P.val
    have hnormP : Ideal.absNorm P.val = p ^ P.val.inertiaDeg ℤ := by
      simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val).symm
    rw [primeVonMangoldtWeight_univ]
    let I0 : (Ideal (𝓞 K))⁰ := ⟨P.val ^ (k / P.val.inertiaDeg ℤ),
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hP_ne_bot)⟩
    have hvm := IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow (A := I0)
      (Ideal.prime_of_isPrime hP_ne_bot P.2.1) he_pos rfl
    change _ = ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I0).re
    rw [hvm, Complex.ofReal_re, hnormP, Nat.cast_pow, Real.log_pow]

end VonMangoldtPrimeSum

/-! ### Part 3: Prime splitting in `quadField H 1 d = H(√(-d))` for prime `d ≡ 3 (mod 4)` -/

section QuadSplitting

variable (H : Type) [Field H] [NumberField H]

theorem not_isSquare_neg_prime_one {d : ℕ} (hd : d.Prime) (hunram : ¬ (d : ℤ) ∣ discr H) :
    ¬ IsSquare (-(d : H) * ((1 : 𝓞 H) : H)) :=
  not_isSquare_neg_prime_mul (β := (1 : 𝓞 H)) hd hunram (by simp [hd.ne_one])

/-- Algebraic integer `ω = (1 + √(-d)) / 2 ∈ 𝓞 (quadField H 1 d)` for `d ≡ 3 (mod 4)`. -/
private def halfGenO {d : ℕ} (hd3 : d % 4 = 3) : 𝓞 (quadField H 1 d) :=
  let α : quadField H 1 d := ⟨algSqrt H (-(d : H) * ((1 : 𝓞 H) : H)), algSqrt_mem_quadFieldOf H _⟩
  let ω : quadField H 1 d := (1 + α) / 2
  ⟨ω, by
    refine ⟨X ^ 2 - X + C (((d + 1) / 4 : ℕ) : ℤ), by monicity!, ?_⟩
    have hα2 : α ^ 2 = -(d : quadField H 1 d) := by
      apply Subtype.ext
      have hsq := algSqrt_sq H (-(d : H) * ((1 : 𝓞 H) : H))
      simpa [α, mul_one, map_neg, map_natCast] using hsq
    have h4cast : (4 : quadField H 1 d) * (((d + 1) / 4 : ℕ) : quadField H 1 d) =
        (d : quadField H 1 d) + 1 := by
      rw [show (4 : quadField H 1 d) = ((4 : ℕ) : quadField H 1 d) by norm_num,
        ← Nat.cast_mul, show 4 * ((d + 1) / 4) = d + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [eq_intCast, Int.cast_natCast]
    have h4 : (4 : quadField H 1 d) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    rw [mul_zero]
    have h2ω : (2 : quadField H 1 d) * ω = 1 + α := mul_div_cancel₀ _ two_ne_zero
    linear_combination hα2 + h4cast + (2 * ω - 1 + α) * h2ω⟩

private lemma halfGenO_eq {d : ℕ} (hd3 : d % 4 = 3) :
    (halfGenO H hd3) ^ 2 - halfGenO H hd3 + (((d + 1) / 4 : ℕ) : 𝓞 (quadField H 1 d)) = 0 := by
  apply Subtype.ext
  have hα2 : (⟨algSqrt H (-(d : H) * ((1 : 𝓞 H) : H)), algSqrt_mem_quadFieldOf H _⟩ :
      quadField H 1 d) ^ 2 = -(d : quadField H 1 d) := by
    apply Subtype.ext
    simpa [mul_one, map_neg, map_natCast] using algSqrt_sq H (-(d : H) * ((1 : 𝓞 H) : H))
  have h4cast : (4 : quadField H 1 d) * (((d + 1) / 4 : ℕ) : quadField H 1 d) =
      (d : quadField H 1 d) + 1 := by
    rw [show (4 : quadField H 1 d) = ((4 : ℕ) : quadField H 1 d) by norm_num,
      ← Nat.cast_mul, show 4 * ((d + 1) / 4) = d + 1 by omega, Nat.cast_add, Nat.cast_one]
  set α : quadField H 1 d := ⟨algSqrt H (-(d : H) * ((1 : 𝓞 H) : H)), algSqrt_mem_quadFieldOf H _⟩
  set ω : quadField H 1 d := (1 + α) / 2
  change ω ^ 2 - ω + (((d + 1) / 4 : ℕ) : quadField H 1 d) = 0
  have h4 : (4 : quadField H 1 d) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  rw [mul_zero]
  have h2ω : (2 : quadField H 1 d) * ω = 1 + α := mul_div_cancel₀ _ two_ne_zero
  linear_combination hα2 + h4cast + (2 * ω - 1 + α) * h2ω

private lemma exists_nontrivial_aut_quadField {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ discr H) :
    ∃ σ : Gal(quadField H 1 d / H),
      σ ≠ 1 ∧
      (∀ x : quadField H 1 d, σ (σ x) = x) ∧
      σ (halfGenO H hd3 : quadField H 1 d) = 1 - (halfGenO H hd3 : quadField H 1 d) := by
  have hna := not_isSquare_neg_prime_one H hd hunram
  have : IsAbelianGalois H (quadField H 1 d) := isAbelianGalois_quadFieldOf H hna
  let L := quadField H 1 d
  have hcard : Nat.card Gal(L / H) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_quadFieldOf H hna]
  have hnt : Nontrivial Gal(L / H) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Gal(L / H))
  have hσ2 : σ * σ = 1 := by
    have hpow := pow_card_eq_one (x := σ)
    rw [← Nat.card_eq_fintype_card, hcard, sq] at hpow
    exact hpow
  have hσ_inv : ∀ x : L, σ (σ x) = x := fun x ↦ by
    have := congrArg (fun g : Gal(L / H) ↦ g x) hσ2
    simpa [AlgEquiv.mul_apply] using this
  let α : L := ⟨algSqrt H (-(d : H) * ((1 : 𝓞 H) : H)), algSqrt_mem_quadFieldOf H _⟩
  have hα2 : α ^ 2 = algebraMap H L (-(d : H) * ((1 : 𝓞 H) : H)) :=
    Subtype.ext (algSqrt_sq H _)
  have hσα_sq : (σ α) ^ 2 = α ^ 2 := by
    rw [← map_pow, hα2, AlgEquiv.commutes]
  have hσα_cases : σ α = α ∨ σ α = -α := sq_eq_sq_iff_eq_or_eq_neg.mp hσα_sq
  have hσα : σ α = -α := by
    refine hσα_cases.resolve_left fun hfix ↦ hσ ?_
    -- If `σ α = α`, then `σ` fixes all of `H[α] = ⊤`, so `σ = 1`.
    refine AlgEquiv.ext fun x ↦ ?_
    have hgen : Algebra.adjoin H ({α} : Set L) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨y, hy⟩ _
      have hInt : IsIntegral H (algSqrt H (-(d : H) * ((1 : 𝓞 H) : H))) :=
        ⟨X ^ 2 - C (-(d : H) * ((1 : 𝓞 H) : H)),
          monic_X_pow_sub_C (-(d : H) * ((1 : 𝓞 H) : H)) two_ne_zero, by simp [algSqrt_sq]⟩
      have hy' : y ∈ Algebra.adjoin H ({algSqrt H (-(d : H) * ((1 : 𝓞 H) : H))} :
          Set (AlgebraicClosure H)) := by
        have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic
        rw [← this]; exact hy
      have himg : Algebra.adjoin H ({algSqrt H (-(d : H) * ((1 : 𝓞 H) : H))} :
          Set (AlgebraicClosure H)) = (Algebra.adjoin H ({α} : Set L)).map L.val := by
        rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
      rw [himg] at hy'
      obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.mp hy'
      have : z = ⟨y, hy⟩ := Subtype.ext hzy
      rwa [← this]
    have hx_mem : x ∈ Algebra.adjoin H ({α} : Set L) := by rw [hgen]; trivial
    exact Algebra.adjoin_induction
      (p := fun z _ ↦ σ z = z)
      (fun z hz ↦ by rcases Set.mem_singleton_iff.mp hz with rfl; exact hfix)
      (fun r ↦ σ.commutes r)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb])
      (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb])
      hx_mem
  refine ⟨σ, hσ, hσ_inv, ?_⟩
  change σ ((1 + α) / 2) = 1 - (1 + α) / 2
  rw [map_div₀, map_add, map_one, map_ofNat, hσα]
  ring

/-- For every `x : 𝓞 (quadField H 1 d)`, `d * x ∈ 𝓞 H + 𝓞 H * ω`. -/
private lemma exists_mul_d_eq_add_mul_halfGen {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ discr H) (x : 𝓞 (quadField H 1 d)) :
    ∃ u v : 𝓞 H,
      (d : 𝓞 (quadField H 1 d)) * x =
        algebraMap (𝓞 H) (𝓞 (quadField H 1 d)) u +
          algebraMap (𝓞 H) (𝓞 (quadField H 1 d)) v * halfGenO H hd3 := by
  classical
  have hna := not_isSquare_neg_prime_one H hd hunram
  have : IsAbelianGalois H (quadField H 1 d) := isAbelianGalois_quadFieldOf H hna
  obtain ⟨σ, hσ, hσ_inv, hσω⟩ := exists_nontrivial_aut_quadField H hd hd3 hunram
  let L := quadField H 1 d
  let ω : L := (halfGenO H hd3 : L)
  let α : L := 2 * ω - 1
  have hα_sq : α ^ 2 = -(d : L) := by
    have h : ω ^ 2 - ω + (((d + 1) / 4 : ℕ) : L) = 0 := by
      have h0 := congrArg (fun z : 𝓞 L ↦ (z : L)) (halfGenO_eq H hd3)
      push_cast at h0
      exact h0
    have h4cast : (4 : L) * (((d + 1) / 4 : ℕ) : L) = (d : L) + 1 := by
      rw [show (4 : L) = ((4 : ℕ) : L) by norm_num,
        ← Nat.cast_mul, show 4 * ((d + 1) / 4) = d + 1 by omega, Nat.cast_add, Nat.cast_one]
    dsimp only [α]
    linear_combination 4 * h - h4cast
  have hσα : σ α = -α := by
    dsimp only [α, ω]
    rw [map_sub, map_mul, map_ofNat, map_one, hσω]
    ring
  have hd_ne : (d : L) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  -- `vL = -α * (x - σ x)` and `uL = d * x - vL * ω` are fixed by `Gal(L/H)` and integral over `ℤ`.
  let vL : L := -α * ((x : L) - σ (x : L))
  let uL : L := (d : L) * (x : L) - vL * ω
  have hσv : σ vL = vL := by
    dsimp only [vL]
    rw [map_mul, map_neg, hσα, map_sub, hσ_inv]
    ring
  have hσu : σ uL = uL := by
    dsimp only [uL, vL]
    rw [map_sub, map_mul, map_natCast, map_mul, map_mul, map_neg, hσα, map_sub, hσ_inv, hσω]
    have h1 : (2 * ω - 1) ^ 2 = -(d : L) := hα_sq
    dsimp only [α]
    linear_combination (σ (x : L) - (x : L)) * h1
  have hfix_mem : ∀ z : L, σ z = z → ∃ r : H, algebraMap H L r = z := fun z hz ↦ by
    have hmem : z ∈ (⊥ : IntermediateField H L) := by
      rw [← IsGalois.fixedField_top (F := H) (E := L), IntermediateField.mem_fixedField_iff]
      intro τ _
      have hcard : Nat.card Gal(L / H) = 2 := by
        rw [IsGalois.card_aut_eq_finrank, finrank_quadFieldOf H hna]
      let σL : Gal(L / H) := σ
      have hσL : σL ≠ 1 := hσ
      have hτ : τ = 1 ∨ τ = σL := by
        by_contra hneither
        push Not at hneither
        have h3 : 3 ≤ Fintype.card Gal(L / H) := by
          have hsub : ({1, σL, τ} : Finset Gal(L / H)) ⊆ Finset.univ := Finset.subset_univ _
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hσL.symm, hneither.1.symm]),
            Finset.card_pair (Ne.symm hneither.2)] at hc
          simpa using hc
        rw [← Nat.card_eq_fintype_card, hcard] at h3
        omega
      rcases hτ with rfl | rfl
      · rfl
      · exact hz
    exact IntermediateField.mem_bot.mp hmem
  obtain ⟨vH, hvH⟩ := hfix_mem vL hσv
  obtain ⟨uH, huH⟩ := hfix_mem uL hσu
  have hα_int : IsIntegral ℤ α :=
    ((isIntegral_natCast (R := ℤ) 2).mul (halfGenO H hd3).2).sub isIntegral_one
  have hσx_int : IsIntegral ℤ (σ (x : L)) :=
    x.2.map ((σ : L ≃ₐ[H] L).restrictScalars ℤ).toAlgHom
  have hvL_int : IsIntegral ℤ vL := hα_int.neg.mul (x.2.sub hσx_int)
  have huL_int : IsIntegral ℤ uL :=
    ((isIntegral_natCast (R := ℤ) d).mul x.2).sub (hvL_int.mul (halfGenO H hd3).2)
  have hvH_int : IsIntegral ℤ vH := by
    rw [← hvH] at hvL_int
    exact isIntegral_algebraMap_iff.mp hvL_int
  have huH_int : IsIntegral ℤ uH := by
    rw [← huH] at huL_int
    exact isIntegral_algebraMap_iff.mp huL_int
  refine ⟨⟨uH, huH_int⟩, ⟨vH, hvH_int⟩, ?_⟩
  apply Subtype.ext
  change (d : L) * (x : L) = algebraMap H L uH + algebraMap H L vH * ω
  rw [huH, hvH]
  dsimp only [uL]
  ring

/-- Local splitting classification for every prime `P` of `𝓞 H` lying over a rational prime `p`
in `L = quadField H 1 d` (`d ≡ 3 mod 4` prime unramified in `H`). -/
private theorem primesOver_quadField_classification {d p : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ discr H) (hp : p.Prime)
    (P : (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 H)) [P.val.IsMaximal] :
    let L := quadField H 1 d
    (p = d →
      Fintype.card (P.val.primesOver (𝓞 L)) = 1 ∧
        ∀ Q : P.val.primesOver (𝓞 L), Q.val.inertiaDeg (𝓞 H) = 1) ∧
    (p ≠ d → jacobiSym (P.val.absNorm : ℤ) d = 1 →
      Fintype.card (P.val.primesOver (𝓞 L)) = 2 ∧
        ∀ Q : P.val.primesOver (𝓞 L), Q.val.inertiaDeg (𝓞 H) = 1) ∧
    (p ≠ d → jacobiSym (P.val.absNorm : ℤ) d ≠ 1 →
      Fintype.card (P.val.primesOver (𝓞 L)) = 1 ∧
        ∀ Q : P.val.primesOver (𝓞 L), Q.val.inertiaDeg (𝓞 H) = 2) := by
  classical
  intro L
  have hna := not_isSquare_neg_prime_one H hd hunram
  have : IsAbelianGalois H L := isAbelianGalois_quadFieldOf H hna
  have : P.val.IsPrime := P.2.1
  have : P.val.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := P.2.2
  have hP_ne_bot : P.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.span_singleton_eq_bot (x := (p : ℤ)).not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) P.val
  have hmapP_ne_bot : Ideal.map (algebraMap (𝓞 H) (𝓞 L)) P.val ≠ ⊥ := by
    obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
    intro hbot
    have hmem : algebraMap (𝓞 H) (𝓞 L) x = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hxP)
    have hmemL : algebraMap H L (x : H) = 0 := congrArg (fun z : 𝓞 L ↦ (z : L)) hmem
    exact hx0 (by simpa using hmemL)
  have hfin : Module.finrank (𝓞 H) (𝓞 L) = 2 := by
    dsimp only [L]
    rw [← IsFractionRing.finrank_eq (𝓞 H) H (𝓞 (quadField H 1 d)) (quadField H 1 d),
      finrank_quadFieldOf H hna]
  have hsum_ef : ∑ Q : P.val.primesOver (𝓞 L),
      Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H) = 2 := by
    have h := Ideal.sum_ramification_inertia_eq_finrank (R := 𝓞 H) (S := 𝓞 L) (p := P.val)
    rwa [hfin] at h
  have hef_pos : ∀ Q : P.val.primesOver (𝓞 L),
      1 ≤ Q.val.ramificationIdx (𝓞 H) ∧ 1 ≤ Q.val.inertiaDeg (𝓞 H) := fun Q ↦ by
    have := Q.2.1; have := Q.2.2
    have hQ_ne_bot : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot Q.val
    exact ⟨Q.val.ramificationIdx_pos_of_isDedekindDomain (R := 𝓞 H) (p := P.val) hmapP_ne_bot,
      Q.val.inertiaDeg_pos (𝓞 H)⟩
  -- Helper: if every `Q` has `e = 2`, then card = 1 and every `Q` has `f = 1`.
  have hcase_ram : (∀ Q : P.val.primesOver (𝓞 L), 2 ≤ Q.val.ramificationIdx (𝓞 H)) →
      Fintype.card (P.val.primesOver (𝓞 L)) = 1 ∧
        ∀ Q : P.val.primesOver (𝓞 L), Q.val.inertiaDeg (𝓞 H) = 1 := fun he2 ↦ by
    have hge : 2 * Fintype.card (P.val.primesOver (𝓞 L)) ≤
        ∑ Q : P.val.primesOver (𝓞 L), Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun Q _ ↦ ?_
      have h1 := he2 Q
      have h2 := (hef_pos Q).2
      nlinarith
    have hcard1 : Fintype.card (P.val.primesOver (𝓞 L)) = 1 := by
      have hne : 0 < Fintype.card (P.val.primesOver (𝓞 L)) := by
        by_contra h0
        have : Fintype.card (P.val.primesOver (𝓞 L)) = 0 := by omega
        have : IsEmpty (P.val.primesOver (𝓞 L)) := Fintype.card_eq_zero_iff.mp this
        simp at hsum_ef
      omega
    refine ⟨hcard1, fun Q ↦ ?_⟩
    have : Subsingleton (P.val.primesOver (𝓞 L)) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hterm : Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H) = 2 := by
      rw [← hsum_ef, Finset.sum_eq_single Q (fun Q' _ hne ↦ (hne (Subsingleton.elim Q' Q)).elim)
        (fun h ↦ (h (Finset.mem_univ Q)).elim)]
    have h1 := he2 Q
    have h2 := (hef_pos Q).2
    nlinarith
  -- Helper: if every `Q` has `e = 1` and `f = 1`, then card = 2.
  have hcase_split : (∀ Q : P.val.primesOver (𝓞 L),
      Q.val.ramificationIdx (𝓞 H) = 1 ∧ Q.val.inertiaDeg (𝓞 H) = 1) →
      Fintype.card (P.val.primesOver (𝓞 L)) = 2 ∧
        ∀ Q : P.val.primesOver (𝓞 L), Q.val.inertiaDeg (𝓞 H) = 1 := fun hef ↦ by
    have hcard2 : Fintype.card (P.val.primesOver (𝓞 L)) = 2 := by
      have h1 : ∑ Q : P.val.primesOver (𝓞 L),
          Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H) =
          Fintype.card (P.val.primesOver (𝓞 L)) := by
        calc ∑ Q : P.val.primesOver (𝓞 L), Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H)
            = ∑ _Q : P.val.primesOver (𝓞 L), 1 :=
              Finset.sum_congr rfl fun Q _ ↦ by rw [(hef Q).1, (hef Q).2, mul_one]
          _ = Fintype.card (P.val.primesOver (𝓞 L)) := by simp
      omega
    exact ⟨hcard2, fun Q ↦ (hef Q).2⟩
  -- Helper: if every `Q` has `f = 2`, then card = 1 and every `Q` has `f = 2`.
  have hcase_inert : (∀ Q : P.val.primesOver (𝓞 L), 2 ≤ Q.val.inertiaDeg (𝓞 H)) →
      Fintype.card (P.val.primesOver (𝓞 L)) = 1 ∧
        ∀ Q : P.val.primesOver (𝓞 L), Q.val.inertiaDeg (𝓞 H) = 2 := fun hf2 ↦ by
    have hge : 2 * Fintype.card (P.val.primesOver (𝓞 L)) ≤
        ∑ Q : P.val.primesOver (𝓞 L), Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun Q _ ↦ ?_
      have h1 := (hef_pos Q).1
      have h2 := hf2 Q
      nlinarith
    have hcard1 : Fintype.card (P.val.primesOver (𝓞 L)) = 1 := by
      have hne : 0 < Fintype.card (P.val.primesOver (𝓞 L)) := by
        by_contra h0
        have : Fintype.card (P.val.primesOver (𝓞 L)) = 0 := by omega
        have : IsEmpty (P.val.primesOver (𝓞 L)) := Fintype.card_eq_zero_iff.mp this
        simp at hsum_ef
      omega
    refine ⟨hcard1, fun Q ↦ ?_⟩
    have : Subsingleton (P.val.primesOver (𝓞 L)) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hterm : Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H) = 2 := by
      rw [← hsum_ef, Finset.sum_eq_single Q (fun Q' _ hne ↦ (hne (Subsingleton.elim Q' Q)).elim)
        (fun h ↦ (h (Finset.mem_univ Q)).elim)]
    have h1 := (hef_pos Q).1
    have h2 := hf2 Q
    nlinarith
  -- Key lemma for `p ≠ d`: every `Q | P` has `e(Q/P) = 1`.
  have hunram_of_ne : p ≠ d → ∀ Q : P.val.primesOver (𝓞 L), Q.val.ramificationIdx (𝓞 H) = 1 := by
    intro hpd Q
    by_contra he_ne1
    have he2 : 2 ≤ Q.val.ramificationIdx (𝓞 H) := by have := (hef_pos Q).1; omega
    have hterm_le : Q.val.ramificationIdx (𝓞 H) * Q.val.inertiaDeg (𝓞 H) ≤ 2 := by
      rw [← hsum_ef]
      exact Finset.single_le_sum
        (f := fun R : P.val.primesOver (𝓞 L) ↦ R.val.ramificationIdx (𝓞 H) * R.val.inertiaDeg (𝓞 H))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Q)
    have hf1 : Q.val.inertiaDeg (𝓞 H) = 1 := by have := (hef_pos Q).2; nlinarith
    have huniq : ∀ Q' : P.val.primesOver (𝓞 L), Q' = Q := fun Q' ↦ by
      by_contra hne
      have hpair := Finset.sum_le_sum_of_subset (s := ({Q, Q'} : Finset _)) (Finset.subset_univ _)
        (f := fun R : P.val.primesOver (𝓞 L) ↦ R.val.ramificationIdx (𝓞 H) * R.val.inertiaDeg (𝓞 H))
      rw [Finset.sum_pair (Ne.symm hne), hsum_ef] at hpair
      have := (hef_pos Q').1
      have := (hef_pos Q').2
      nlinarith
    obtain ⟨σ, -, hσ_inv, hσω⟩ := exists_nontrivial_aut_quadField H hd hd3 hunram
    -- Ring automorphism of `𝓞 L` induced by `σ`.
    have hσ_int : ∀ z : 𝓞 L, IsIntegral ℤ (σ (z : L)) := fun z ↦
      z.2.map ((σ : L ≃ₐ[H] L).restrictScalars ℤ).toAlgHom
    let σO : 𝓞 L ≃+* 𝓞 L :=
      { toFun := fun z ↦ ⟨σ (z : L), hσ_int z⟩
        invFun := fun z ↦ ⟨σ (z : L), hσ_int z⟩
        left_inv := fun z ↦ Subtype.ext (hσ_inv (z : L))
        right_inv := fun z ↦ Subtype.ext (hσ_inv (z : L))
        map_mul' := fun a b ↦ Subtype.ext (map_mul σ (a : L) (b : L))
        map_add' := fun a b ↦ Subtype.ext (map_add σ (a : L) (b : L)) }
    have hσO_comm : ∀ r : 𝓞 H, σO (algebraMap (𝓞 H) (𝓞 L) r) = algebraMap (𝓞 H) (𝓞 L) r := fun r ↦ by
      apply Subtype.ext
      exact σ.commutes (r : H)
    have hσQ_prime : (Ideal.map σO.toRingHom Q.val).IsPrime :=
      Ideal.map_isPrime_of_equiv σO
    have hσQ_over : (Ideal.map σO.toRingHom Q.val).LiesOver P.val := by
      have := Q.2.1; have := Q.2.2
      rw [Ideal.liesOver_iff, Ideal.under_def]
      ext r
      simp only [Ideal.mem_comap]
      constructor
      · intro hr
        have hq : algebraMap (𝓞 H) (𝓞 L) r ∈ Q.val := by
          have : r ∈ Q.val.under (𝓞 H) := ((Ideal.liesOver_iff _ _).mp Q.2.2) ▸ hr
          exact Ideal.mem_comap.mp this
        rw [← hσO_comm r]
        exact Ideal.mem_map_of_mem _ hq
      · intro hmem
        rw [Ideal.mem_map_iff_of_surjective σO.toRingHom σO.surjective] at hmem
        obtain ⟨y, hy, hyr⟩ := hmem
        have hy_eq : y = algebraMap (𝓞 H) (𝓞 L) r := by
          apply σO.injective
          change σO y = _ at hyr
          rw [hyr, hσO_comm]
        rw [hy_eq] at hy
        exact ((Ideal.liesOver_iff _ _).mp Q.2.2).symm ▸ (Ideal.mem_comap.mpr hy : r ∈ Q.val.under (𝓞 H))
    have hσQ_eq : Ideal.map σO.toRingHom Q.val = Q.val :=
      congrArg Subtype.val (huniq ⟨Ideal.map σO.toRingHom Q.val, hσQ_prime, hσQ_over⟩)
    -- Since `f(Q/P) = 1`, `𝓞 H / P → 𝓞 L / Q` is surjective, so `ωO - r ∈ Q` for some `r : 𝓞 H`.
    have := Q.2.1; have := Q.2.2
    have hQ_ne_bot : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot Q.val
    have : Q.val.IsMaximal := Q.2.1.isMaximal hQ_ne_bot
    let : Field (𝓞 H ⧸ P.val) := Ideal.Quotient.field P.val
    let : Field (𝓞 L ⧸ Q.val) := Ideal.Quotient.field Q.val
    have hfr1 : Module.finrank (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal P.val Q.val, hf1]
    have hsurj : Function.Surjective (algebraMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)) := by
      have hinj := (algebraMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)).injective
      have htop : LinearMap.range (Algebra.linearMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, hfr1]
      intro y
      have : y ∈ LinearMap.range (Algebra.linearMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)) := by
        rw [htop]; trivial
      exact this
    obtain ⟨rbar, hrbar⟩ := hsurj (Ideal.Quotient.mk Q.val (halfGenO H hd3))
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
    have hdiff_mem : halfGenO H hd3 - algebraMap (𝓞 H) (𝓞 L) r ∈ Q.val := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hrbar.symm
    have hσ_diff_mem : (1 - halfGenO H hd3) - algebraMap (𝓞 H) (𝓞 L) r ∈ Q.val := by
      have h1 : σO (halfGenO H hd3 - algebraMap (𝓞 H) (𝓞 L) r) ∈ Q.val := by
        rw [← hσQ_eq]
        exact Ideal.mem_map_of_mem _ hdiff_mem
      have h2 : σO (halfGenO H hd3 - algebraMap (𝓞 H) (𝓞 L) r) =
          (1 - halfGenO H hd3) - algebraMap (𝓞 H) (𝓞 L) r := by
        apply Subtype.ext
        change σ ((halfGenO H hd3 : L) - algebraMap H L (r : H)) =
          (1 - (halfGenO H hd3 : L)) - algebraMap H L (r : H)
        rw [map_sub, hσω, σ.commutes]
      rwa [h2] at h1
    have h2ω1_mem : 2 * halfGenO H hd3 - 1 ∈ Q.val := by
      have := Q.val.sub_mem hdiff_mem hσ_diff_mem
      convert this using 1
      ring
    have hd_mem : (d : 𝓞 L) ∈ Q.val := by
      have hsq_mem := Q.val.mul_mem_left (2 * halfGenO H hd3 - 1) h2ω1_mem
      have hsq_eq : (2 * halfGenO H hd3 - 1) * (2 * halfGenO H hd3 - 1) = -(d : 𝓞 L) := by
        have h := halfGenO_eq H hd3
        have h4cast : (4 : 𝓞 L) * (((d + 1) / 4 : ℕ) : 𝓞 L) = (d : 𝓞 L) + 1 := by
          rw [show (4 : 𝓞 L) = ((4 : ℕ) : 𝓞 L) by norm_num,
            ← Nat.cast_mul, show 4 * ((d + 1) / 4) = d + 1 by omega, Nat.cast_add, Nat.cast_one]
        linear_combination 4 * h - h4cast
      rw [hsq_eq] at hsq_mem
      exact Q.val.neg_mem_iff.mp hsq_mem
    have hd_mem_P : (d : 𝓞 H) ∈ P.val := by
      have : (d : 𝓞 H) ∈ Q.val.under (𝓞 H) := by
        rw [Ideal.mem_comap]; simpa using hd_mem
      rwa [(Ideal.liesOver_iff Q.val P.val).mp Q.2.2]
    have hd_mem_p : (d : ℤ) ∈ Ideal.span ({(p : ℤ)} : Set ℤ) := by
      have : (d : ℤ) ∈ P.val.under ℤ := by
        rw [Ideal.mem_comap]; simpa using hd_mem_P
      rwa [(Ideal.liesOver_iff P.val (Ideal.span ({(p : ℤ)} : Set ℤ))).mp P.2.2]
    rw [Ideal.mem_span_singleton] at hd_mem_p
    have hp_dvd : p ∣ d := by exact_mod_cast hd_mem_p
    exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd).mp hp_dvd)
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: `p = d` (ramified)
    intro hpd
    subst hpd
    refine hcase_ram fun Q ↦ ?_
    have := Q.2.1; have := Q.2.2
    have hQ_ne_bot : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot Q.val
    have hQ_over_d : Q.val.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
      Ideal.LiesOver.trans Q.val P.val (Ideal.span ({(p : ℤ)} : Set ℤ))
    have hd_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hunramP : Algebra.IsUnramifiedAt ℤ P.val :=
      (NumberField.not_dvd_discr_iff_forall_mem H (𝓞 H) hd_prime_int).mp hunram P.val P.2.1
        (by
          have hunder : Ideal.span ({(p : ℤ)} : Set ℤ) = P.val.under ℤ :=
            (Ideal.liesOver_iff P.val _).mp P.2.2
          have : (p : ℤ) ∈ P.val.under ℤ := hunder ▸ Ideal.mem_span_singleton_self _
          simpa using Ideal.mem_comap.mp this)
    have hramP : P.val.ramificationIdx ℤ = 1 :=
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
    have hram_tower : Q.val.ramificationIdx ℤ =
        P.val.ramificationIdx ℤ * Q.val.ramificationIdx (𝓞 H) :=
      Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 H) (T := 𝓞 L) (q := P.val) (r := Q.val)
    let Qh : HeightOneSpectrum (𝓞 L) := ⟨Q.val, Q.2.1, hQ_ne_bot⟩
    have hv_p : Qh.intValuation (p : 𝓞 L) = WithZero.exp (-(Q.val.ramificationIdx ℤ : ℤ)) := by
      have := Qh.intValuation_natCast_eq_exp_neg_ramificationIdx (p := p)
      simpa [Qh] using this
    let αO : 𝓞 L := 2 * halfGenO H hd3 - 1
    have hα_sq : αO ^ 2 = -(p : 𝓞 L) := by
      have h := halfGenO_eq H hd3
      have h4cast : (4 : 𝓞 L) * (((p + 1) / 4 : ℕ) : 𝓞 L) = (p : 𝓞 L) + 1 := by
        rw [show (4 : 𝓞 L) = ((4 : ℕ) : 𝓞 L) by norm_num,
          ← Nat.cast_mul, show 4 * ((p + 1) / 4) = p + 1 by omega, Nat.cast_add, Nat.cast_one]
      dsimp only [αO]
      linear_combination 4 * h - h4cast
    have hv_sq : Qh.intValuation (αO ^ 2) = WithZero.exp (-(Q.val.ramificationIdx ℤ : ℤ)) := by
      rw [hα_sq, Valuation.map_neg, hv_p]
    rw [map_pow] at hv_sq
    have hα_nz : Qh.intValuation αO ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hv_sq
      exact WithZero.exp_ne_zero hv_sq.symm
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hα_nz
    let m : ℤ := Multiplicative.toAdd k
    have hk' : WithZero.exp m = Qh.intValuation αO := hk
    rw [← hk', ← WithZero.exp_nsmul] at hv_sq
    have h2m : (2 : ℕ) • m = -(Q.val.ramificationIdx ℤ : ℤ) := WithZero.exp_injective hv_sq
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h2m
    have he_pos := (hef_pos Q).1
    rw [hramP, one_mul] at hram_tower
    omega
  · -- Case 2: `p ≠ d` and `jacobiSym (N P) d = 1` (split)
    intro hpd hj1
    refine hcase_split fun Q ↦ ⟨hunram_of_ne hpd Q, ?_⟩
    have := Q.2.1; have := Q.2.2
    have hQ_ne_bot : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot Q.val
    have : Q.val.IsMaximal := Q.2.1.isMaximal hQ_ne_bot
    let : Field (𝓞 H ⧸ P.val) := Ideal.Quotient.field P.val
    let : Field (𝓞 L ⧸ Q.val) := Ideal.Quotient.field Q.val
    have : Fintype (𝓞 H ⧸ P.val) := Fintype.ofFinite _
    have hcharP : CharP (𝓞 H ⧸ P.val) p := by
      rw [CharP.charP_iff_prime_eq_zero hp]
      have hp_mem : (p : 𝓞 H) ∈ P.val := by
        have hunder : Ideal.span ({(p : ℤ)} : Set ℤ) = P.val.under ℤ :=
          (Ideal.liesOver_iff P.val _).mp P.2.2
        have : (p : ℤ) ∈ P.val.under ℤ := hunder ▸ Ideal.mem_span_singleton_self _
        simpa using Ideal.mem_comap.mp this
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
    have hnormP : P.val.absNorm = p ^ P.val.inertiaDeg ℤ := by
      simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val).symm
    have hcardP : Fintype.card (𝓞 H ⧸ P.val) = p ^ P.val.inertiaDeg ℤ := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnormP]
    rw [hnormP] at hj1
    obtain ⟨r₀, hr₀⟩ := (exists_root_quadPoly_iff_jacobiSym_eq_one hp hcardP
      (P.val.inertiaDeg_pos ℤ) hd hd3 hpd).mpr hj1
    -- In `𝓞 L / Q`, `ω̄` is a root of `X² - X + (d+1)/4 = (X - r₀)(X - (1 - r₀))`, so `ω̄ ∈ im(𝓞 H / P)`.
    let φ : (𝓞 H ⧸ P.val) →+* (𝓞 L ⧸ Q.val) := algebraMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)
    let ωbar : 𝓞 L ⧸ Q.val := Ideal.Quotient.mk Q.val (halfGenO H hd3)
    have hωbar_eq : ωbar ^ 2 - ωbar + (((d + 1) / 4 : ℕ) : 𝓞 L ⧸ Q.val) = 0 := by
      have h := congrArg (Ideal.Quotient.mk Q.val) (halfGenO_eq H hd3)
      simpa [ωbar] using h
    have hr₀_map : (φ r₀) ^ 2 - φ r₀ + (((d + 1) / 4 : ℕ) : 𝓞 L ⧸ Q.val) = 0 := by
      have h := congrArg φ hr₀
      simpa using h
    have hfac : (ωbar - φ r₀) * (ωbar - (1 - φ r₀)) = 0 := by
      linear_combination hωbar_eq - hr₀_map
    have hω_in_im : ∃ c : 𝓞 H ⧸ P.val, φ c = ωbar := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ⟨r₀, (sub_eq_zero.mp h1).symm⟩
      · exact ⟨1 - r₀, by rw [map_sub, map_one]; exact (sub_eq_zero.mp h2).symm⟩
    obtain ⟨cω, hcω⟩ := hω_in_im
    -- Since `(d : 𝓞 H / P) ≠ 0`, `exists_mul_d_eq_add_mul_halfGen` makes `φ` surjective!
    have hd_neP : (d : 𝓞 H ⧸ P.val) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d := (CharP.cast_eq_zero_iff (𝓞 H ⧸ P.val) p d).mp h0
      exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd).mp hdvd)
    have hsurj : Function.Surjective φ := fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨u, v, huv⟩ := exists_mul_d_eq_add_mul_halfGen H hd hd3 hunram x
      have huv_bar := congrArg (Ideal.Quotient.mk Q.val) huv
      simp only [map_mul, map_add, map_natCast] at huv_bar
      have hu_bar : Ideal.Quotient.mk Q.val (algebraMap (𝓞 H) (𝓞 L) u) =
          φ (Ideal.Quotient.mk P.val u) := rfl
      have hv_bar : Ideal.Quotient.mk Q.val (algebraMap (𝓞 H) (𝓞 L) v) =
          φ (Ideal.Quotient.mk P.val v) := rfl
      refine ⟨(Ideal.Quotient.mk P.val u + Ideal.Quotient.mk P.val v * cω) / (d : 𝓞 H ⧸ P.val), ?_⟩
      apply mul_left_cancel₀ (show (d : 𝓞 L ⧸ Q.val) ≠ 0 from by
        have := (map_ne_zero_iff φ φ.injective).mpr hd_neP; simpa using this)
      calc (d : 𝓞 L ⧸ Q.val) *
              φ ((Ideal.Quotient.mk P.val u + Ideal.Quotient.mk P.val v * cω) / (d : 𝓞 H ⧸ P.val))
          = φ ((d : 𝓞 H ⧸ P.val) *
              ((Ideal.Quotient.mk P.val u + Ideal.Quotient.mk P.val v * cω) / (d : 𝓞 H ⧸ P.val))) := by
            rw [map_mul, map_natCast]
        _ = φ (Ideal.Quotient.mk P.val u + Ideal.Quotient.mk P.val v * cω) := by
            rw [mul_div_cancel₀ _ hd_neP]
        _ = Ideal.Quotient.mk Q.val (algebraMap (𝓞 H) (𝓞 L) u) +
              Ideal.Quotient.mk Q.val (algebraMap (𝓞 H) (𝓞 L) v) * ωbar := by
            rw [map_add, map_mul, hcω, hu_bar, hv_bar]
        _ = (d : 𝓞 L ⧸ Q.val) * Ideal.Quotient.mk Q.val x := huv_bar.symm
    have e : (𝓞 H ⧸ P.val) ≃ₗ[𝓞 H ⧸ P.val] (𝓞 L ⧸ Q.val) :=
      LinearEquiv.ofBijective (Algebra.linearMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val))
        ⟨φ.injective, hsurj⟩
    rw [Ideal.inertiaDeg_eq_of_isMaximal P.val Q.val, ← LinearEquiv.finrank_eq e, Module.finrank_self]
  · -- Case 3: `p ≠ d` and `jacobiSym (N P) d ≠ 1` (inert)
    intro hpd hj_ne1
    refine hcase_inert fun Q ↦ ?_
    by_contra hf_lt2
    have hf1 : Q.val.inertiaDeg (𝓞 H) = 1 := by have := (hef_pos Q).2; omega
    have := Q.2.1; have := Q.2.2
    have hQ_ne_bot : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot Q.val
    have : Q.val.IsMaximal := Q.2.1.isMaximal hQ_ne_bot
    let : Field (𝓞 H ⧸ P.val) := Ideal.Quotient.field P.val
    let : Field (𝓞 L ⧸ Q.val) := Ideal.Quotient.field Q.val
    have : Fintype (𝓞 H ⧸ P.val) := Fintype.ofFinite _
    have hcharP : CharP (𝓞 H ⧸ P.val) p := by
      rw [CharP.charP_iff_prime_eq_zero hp]
      have hp_mem : (p : 𝓞 H) ∈ P.val := by
        have hunder : Ideal.span ({(p : ℤ)} : Set ℤ) = P.val.under ℤ :=
          (Ideal.liesOver_iff P.val _).mp P.2.2
        have : (p : ℤ) ∈ P.val.under ℤ := hunder ▸ Ideal.mem_span_singleton_self _
        simpa using Ideal.mem_comap.mp this
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
    have hnormP : P.val.absNorm = p ^ P.val.inertiaDeg ℤ := by
      simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val).symm
    have hcardP : Fintype.card (𝓞 H ⧸ P.val) = p ^ P.val.inertiaDeg ℤ := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnormP]
    have hfr1 : Module.finrank (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal P.val Q.val, hf1]
    have hsurj : Function.Surjective (algebraMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)) := by
      have hinj := (algebraMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)).injective
      have htop : LinearMap.range (Algebra.linearMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, hfr1]
      intro y
      have : y ∈ LinearMap.range (Algebra.linearMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)) := by
        rw [htop]; trivial
      exact this
    obtain ⟨r₀, hr₀⟩ := hsurj (Ideal.Quotient.mk Q.val (halfGenO H hd3))
    let φ : (𝓞 H ⧸ P.val) →+* (𝓞 L ⧸ Q.val) := algebraMap (𝓞 H ⧸ P.val) (𝓞 L ⧸ Q.val)
    have hroot : r₀ ^ 2 - r₀ + (((d + 1) / 4 : ℕ) : 𝓞 H ⧸ P.val) = 0 := by
      apply φ.injective
      rw [map_zero, map_add, map_sub, map_pow, map_natCast, hr₀]
      have h := congrArg (Ideal.Quotient.mk Q.val) (halfGenO_eq H hd3)
      simpa using h
    have hj1 : jacobiSym ((p ^ P.val.inertiaDeg ℤ : ℕ) : ℤ) d = 1 :=
      (exists_root_quadPoly_iff_jacobiSym_eq_one hp hcardP
        (P.val.inertiaDeg_pos ℤ) hd hd3 hpd).mp ⟨r₀, hroot⟩
    rw [← hnormP] at hj1
    exact hj_ne1 hj1

/-- **Main coefficient bridge**:
For any number field `H` and any prime `d ≡ 3 (mod 4)` unramified in `H`, for every `n : ℕ`:
`primeVonMangoldtCoeff (quadField H 1 d) Set.univ n - primeVonMangoldtCoeff H Set.univ n =`
`  primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)`. -/
theorem primeVonMangoldtCoeff_quadField_sub {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ discr H) (n : ℕ) :
    primeVonMangoldtCoeff (quadField H 1 d) Set.univ n - primeVonMangoldtCoeff H Set.univ n =
      primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ) := by
  classical
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp_nat, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp : p.Prime := hp_nat
    have : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    let L := quadField H 1 d
    rw [primeVonMangoldtCoeff_prime_pow_eq_sum L hp hk,
      primeVonMangoldtCoeff_prime_pow_eq_sum H hp hk]
    -- Map each `Q` over `span {p}` in `𝓞 L` to its contraction `Q.under (𝓞 H)` over `span {p}` in `𝓞 H`.
    let down : (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 L) →
        (Ideal.span ({(p : ℤ)} : Set ℤ)).primesOver (𝓞 H) := fun Q ↦
      ⟨Q.val.under (𝓞 H),
        by have := Q.2.1; exact Ideal.IsPrime.under (𝓞 H) Q.val,
        by
          have := Q.2.1; have := Q.2.2
          rw [Ideal.liesOver_iff, Ideal.under_under]
          exact (Ideal.liesOver_iff Q.val _).mp Q.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := down) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have : P.val.IsPrime := P.2.1
    have : P.val.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := P.2.2
    have hP_ne_bot : P.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
      (Ideal.span_singleton_eq_bot (x := (p : ℤ)).not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) P.val
    have : P.val.IsMaximal := P.2.1.isMaximal hP_ne_bot
    -- Reindex the fiber `{Q | down Q = P}` to `P.val.primesOver (𝓞 L)`.
    have hfiber :
        (∑ Q ∈ Finset.univ.filter (fun Q ↦ down Q = P),
          if Q.val.inertiaDeg ℤ ∣ k then (Q.val.inertiaDeg ℤ : ℝ) * Real.log p else 0) =
        ∑ Q : P.val.primesOver (𝓞 L),
          if P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) ∣ k then
            ((P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) : ℕ) : ℝ) * Real.log p
          else 0 := by
      refine Finset.sum_bij
        (fun Q hQ ↦ (⟨Q.val, Q.2.1, (Ideal.liesOver_iff Q.val P.val).mpr
          (congrArg Subtype.val (Finset.mem_filter.mp hQ).2).symm⟩ : P.val.primesOver (𝓞 L)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun Q₁ _ Q₂ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))
        (fun Q _ ↦ by
          have := P.2.1; have := P.2.2; have := Q.2.1; have := Q.2.2
          refine ⟨⟨Q.val, Q.2.1, Ideal.LiesOver.trans Q.val P.val _⟩, ?_, Subtype.ext rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Subtype.ext ((Ideal.liesOver_iff Q.val P.val).mp Q.2.2).symm⟩)
        (fun Q hQ ↦ by
          have hQ_over_P : Q.val.LiesOver P.val :=
            (Ideal.liesOver_iff Q.val P.val).mpr
              (congrArg Subtype.val (Finset.mem_filter.mp hQ).2).symm
          have := P.2.1; have := P.2.2; have := Q.2.1; have := Q.2.2
          have hdeg_eq : Q.val.inertiaDeg ℤ = P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) := by
            have h1 : p ^ Q.val.inertiaDeg ℤ = Q.val.absNorm := by
              simpa using Ideal.natAbs_pow_inertiaDeg (p : ℤ) Q.val
            have h2 : P.val.absNorm ^ Q.val.inertiaDeg (𝓞 H) = Q.val.absNorm :=
              Ideal.absNorm_pow_inertiaDeg P.val Q.val
            have h3 : p ^ P.val.inertiaDeg ℤ = P.val.absNorm := by
              simpa using Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val
            rw [← h3, ← pow_mul] at h2
            exact Nat.pow_right_injective hp.one_lt (h1.trans h2.symm)
          rw [hdeg_eq])
    have hclass := primesOver_quadField_classification H hd hd3 hunram hp P
    have := P.2.1; have := P.2.2
    have hnormP : P.val.absNorm = p ^ P.val.inertiaDeg ℤ := by
      simpa using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val).symm
    rw [hfiber]
    by_cases hpd : p = d
    · obtain ⟨hcard1, hf1⟩ := hclass.1 hpd
      have hsum1 :
          (∑ Q : P.val.primesOver (𝓞 L),
            if P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) ∣ k then
              ((P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) : ℕ) : ℝ) * Real.log p
            else 0) =
          if P.val.inertiaDeg ℤ ∣ k then (P.val.inertiaDeg ℤ : ℝ) * Real.log p else 0 := by
        have hcongr : ∀ Q : P.val.primesOver (𝓞 L),
            (if P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) ∣ k then
              ((P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) : ℕ) : ℝ) * Real.log p else 0) =
            if P.val.inertiaDeg ℤ ∣ k then (P.val.inertiaDeg ℤ : ℝ) * Real.log p else 0 :=
          fun Q ↦ by rw [hf1 Q, mul_one]
        simp_rw [hcongr]
        rw [Finset.sum_const, Finset.card_univ, hcard1, one_nsmul]
      have hj0 : jacobiSym ((p ^ k : ℕ) : ℤ) d = 0 := by
        subst hpd
        rw [Nat.cast_pow, jacobiSym.pow_left, jacobiSym.mod_left, Int.emod_self,
          jacobiSym.zero_left (by have := hd.two_le; omega), zero_pow hk.ne']
      rw [hsum1, sub_self, hj0, Int.cast_zero, mul_zero]
    · by_cases hj1 : jacobiSym (P.val.absNorm : ℤ) d = 1
      · obtain ⟨hcard2, hf1⟩ := hclass.2.1 hpd hj1
        have hsum2 :
            (∑ Q : P.val.primesOver (𝓞 L),
              if P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) ∣ k then
                ((P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) : ℕ) : ℝ) * Real.log p
              else 0) =
            2 * (if P.val.inertiaDeg ℤ ∣ k then (P.val.inertiaDeg ℤ : ℝ) * Real.log p else 0) := by
          have hcongr : ∀ Q : P.val.primesOver (𝓞 L),
              (if P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) ∣ k then
                ((P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) : ℕ) : ℝ) * Real.log p else 0) =
              if P.val.inertiaDeg ℤ ∣ k then (P.val.inertiaDeg ℤ : ℝ) * Real.log p else 0 :=
            fun Q ↦ by rw [hf1 Q, mul_one]
          simp_rw [hcongr]
          rw [Finset.sum_const, Finset.card_univ, hcard2, nsmul_eq_mul, Nat.cast_ofNat]
        rw [hsum2]
        split_ifs with hdvd
        · obtain ⟨m, rfl⟩ := hdvd
          have hjk : jacobiSym ((p ^ (P.val.inertiaDeg ℤ * m) : ℕ) : ℤ) d = 1 := by
            rw [pow_mul, ← hnormP, Nat.cast_pow, jacobiSym.pow_left, hj1, one_pow]
          rw [hjk, Int.cast_one]
          ring
        · ring
      · obtain ⟨hcard1, hf2⟩ := hclass.2.2 hpd hj1
        have hjm1 : jacobiSym (P.val.absNorm : ℤ) d = -1 := by
          rcases jacobiSym.trichotomy (P.val.absNorm : ℤ) d with h0 | h1 | hm1
          · exfalso
            rw [hnormP, jacobiSym.eq_zero_iff, Int.gcd_natCast_natCast] at h0
            have h2 : Nat.gcd (p ^ P.val.inertiaDeg ℤ) d ∣ d := Nat.gcd_dvd_right _ _
            rcases (Nat.dvd_prime hd).mp h2 with h1' | heq
            · exact h0.2 h1'
            · have hd_dvd : d ∣ p ^ P.val.inertiaDeg ℤ := heq ▸ Nat.gcd_dvd_left _ _
              exact hpd ((Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow hd_dvd)).symm
          · exact (hj1 h1).elim
          · exact hm1
        have hsum1 :
            (∑ Q : P.val.primesOver (𝓞 L),
              if P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) ∣ k then
                ((P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) : ℕ) : ℝ) * Real.log p
              else 0) =
            if P.val.inertiaDeg ℤ * 2 ∣ k then
              ((P.val.inertiaDeg ℤ * 2 : ℕ) : ℝ) * Real.log p
            else 0 := by
          have hcongr : ∀ Q : P.val.primesOver (𝓞 L),
              (if P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) ∣ k then
                ((P.val.inertiaDeg ℤ * Q.val.inertiaDeg (𝓞 H) : ℕ) : ℝ) * Real.log p else 0) =
              if P.val.inertiaDeg ℤ * 2 ∣ k then
                ((P.val.inertiaDeg ℤ * 2 : ℕ) : ℝ) * Real.log p else 0 :=
            fun Q ↦ by rw [hf2 Q]
          simp_rw [hcongr]
          rw [Finset.sum_const, Finset.card_univ, hcard1, one_nsmul]
        rw [hsum1]
        by_cases hdvd : P.val.inertiaDeg ℤ ∣ k
        · obtain ⟨m, rfl⟩ := hdvd
          have hjk : jacobiSym ((p ^ (P.val.inertiaDeg ℤ * m) : ℕ) : ℤ) d = (-1) ^ m := by
            rw [pow_mul, ← hnormP, Nat.cast_pow, jacobiSym.pow_left, hjm1]
          have h2dvd_iff : P.val.inertiaDeg ℤ * 2 ∣ P.val.inertiaDeg ℤ * m ↔ Even m := by
            rw [mul_dvd_mul_iff_left (P.val.inertiaDeg_pos ℤ).ne', even_iff_two_dvd]
          have hself : P.val.inertiaDeg ℤ ∣ P.val.inertiaDeg ℤ * m := dvd_mul_right _ _
          simp only [hself, ↓reduceIte, hjk]
          by_cases hm : Even m
          · have h2 : P.val.inertiaDeg ℤ * 2 ∣ P.val.inertiaDeg ℤ * m := h2dvd_iff.mpr hm
            simp only [h2, ↓reduceIte, hm.neg_one_pow, Int.cast_one, Nat.cast_mul, Nat.cast_ofNat]
            ring
          · have h2 : ¬ P.val.inertiaDeg ℤ * 2 ∣ P.val.inertiaDeg ℤ * m :=
              fun h ↦ hm (h2dvd_iff.mp h)
            simp only [h2, ↓reduceIte, (Nat.not_even_iff_odd.mp hm).neg_one_pow,
              Int.cast_neg, Int.cast_one]
            ring
        · have hnot2 : ¬ P.val.inertiaDeg ℤ * 2 ∣ k := fun h ↦ hdvd ((dvd_mul_right _ 2).trans h)
          simp only [hnot2, hdvd, ↓reduceIte]
          ring
  · rw [primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hpp,
      primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hpp]
    ring

/-- Summatory bridge:
`psiDiff H (quadField H 1 d) t = ∑ n ∈ Icc 1 ⌊t⌋₊, a_H(n) * J(n | d)`. -/
theorem psiDiff_quadField_eq_sum_jacobiSym {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ discr H) (t : ℝ) :
    psiDiff H (quadField H 1 d) t =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
        primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ) := by
  rw [psiDiff_eq_sum_Icc]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact primeVonMangoldtCoeff_quadField_sub H hd hd3 hunram n

/-- `limUnder` bridge:
`limUnder atTop (fun z ↦ ∑_{1 ≤ n ≤ z} (a_H(n) * J(n | d)) * (n⁻¹ - z⁻¹)) = -(logDeriv (quadLOf H _) 1).re`. -/
theorem limUnder_partialSum_jacobiSym {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ discr H) :
    limUnder atTop
      (fun z : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊z⌋₊,
        (primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)) *
          ((n : ℝ)⁻¹ - z⁻¹)) =
      -(logDeriv (quadLOf H (not_isSquare_neg_prime_one H hd hunram)) 1).re := by
  have hna := not_isSquare_neg_prime_one H hd hunram
  have h := limUnder_partialSum_sub (H := H) (L := quadField H 1 d)
    (differentiable_quadLOf H hna) (fun _ hs ↦ dedekindZetaC_quadFieldOf_eq_mul H hna hs)
  convert h using 2
  ext z
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [primeVonMangoldtCoeff_quadField_sub H hd hd3 hunram n]

/-- Tail-sum bridge: identifies `tailSum` with `∑ a_H(n) J(n | d) (n⁻¹ - y⁻¹) + Re(L'/L(1))`. -/
theorem tailSum_quadField_eq_jacobiSym {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ discr H) (y : ℝ) :
    tailSum H (quadField H 1 d) (quadLOf H (not_isSquare_neg_prime_one H hd hunram)) y =
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)) * ((n : ℝ)⁻¹ - y⁻¹) +
        (logDeriv (quadLOf H (not_isSquare_neg_prime_one H hd hunram)) 1).re := by
  unfold tailSum
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [primeVonMangoldtCoeff_quadField_sub H hd hd3 hunram n]

/-- **Exact PNT input for `Lib.Analytic.PrimeSelection`**:
For any fixed number field `H`, there exist `c_H, C, c₀, C₀ > 0` and `Q₀ ≥ 3` such that for every
`Q ≥ Q₀`:
1. At most one prime `d ≤ Q` with `d % 4 = 3` and `¬ (d : ℤ) ∣ discr H` has a real zero of
   `quadLOf H _` in `[1 - c_H / Real.log Q, 1)`.
2. For every non-exceptional such prime `d` with `Q / 2 ≤ d ≤ Q`, and every
   `t ≥ Real.exp (C₀ * (Real.log Q) ^ 2)`:
   `|∑ n ∈ Finset.Icc 1 ⌊t⌋₊, primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)| ≤ C * t * Real.exp (-c₀ * Real.sqrt (Real.log t))`. -/
theorem lemma51_jacobiSym_PNT_input :
    ∃ c_H > 0, ∃ C > 0, ∃ c₀ > 0, ∃ C₀ > 0, ∃ Q₀ ≥ (3 : ℝ),
      ∀ (Q : ℝ), Q₀ ≤ Q →
        (∀ {d₁ d₂ : ℕ}
          (hd₁ : d₁.Prime) (_ : d₁ % 4 = 3) (_ : (d₁ : ℝ) ≤ Q) (hunram₁ : ¬ (d₁ : ℤ) ∣ discr H)
          (hd₂ : d₂.Prime) (_ : d₂ % 4 = 3) (_ : (d₂ : ℝ) ≤ Q) (hunram₂ : ¬ (d₂ : ℤ) ∣ discr H)
          {r₁ r₂ : ℝ},
          (1 - c_H / Real.log Q ≤ r₁ ∧ r₁ < 1) →
          (1 - c_H / Real.log Q ≤ r₂ ∧ r₂ < 1) →
          quadLOf H (not_isSquare_neg_prime_one H hd₁ hunram₁) (r₁ : ℂ) = 0 →
          quadLOf H (not_isSquare_neg_prime_one H hd₂ hunram₂) (r₂ : ℂ) = 0 →
          d₁ = d₂) ∧
        (∀ {d : ℕ} (hd : d.Prime) (_ : d % 4 = 3) (_ : Q / 2 ≤ (d : ℝ)) (_ : (d : ℝ) ≤ Q)
          (hunram : ¬ (d : ℤ) ∣ discr H),
          (∀ r : ℝ, 1 - c_H / Real.log Q ≤ r → r < 1 →
            quadLOf H (not_isSquare_neg_prime_one H hd hunram) (r : ℂ) ≠ 0) →
          ∀ t : ℝ, Real.exp (C₀ * (Real.log Q) ^ 2) ≤ t →
            |∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
                primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ)| ≤
              C * t * Real.exp (-c₀ * Real.sqrt (Real.log t))) := by
  let nH : ℕ := Module.finrank ℚ H
  let c_H : ℝ := twistExclusionConst H 1
  have hc_H_pos : 0 < c_H := twistExclusionConst_pos H one_ne_zero
  have hc_H_le : c_H ≤ zfrConstant (2 * nH) := twistExclusionConst_le_zfrConstant H one_ne_zero
  obtain ⟨c_base, hc_base_pos, -, hno_H⟩ := exists_noRealZeroIn H nH
  obtain ⟨C_Hpnt, hC_Hpnt, c'_Hpnt, hc'_Hpnt, X_H, hX_H3, hpsiH⟩ := exists_effective_PNT_fixed H
  let C_pre : ℝ := 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH)
  have hD_ge : (1 : ℝ) ≤ |(discr H : ℝ)| := one_le_abs_discr H
  have hCpre_ge : (3 : ℝ) ≤ C_pre := by
    dsimp only [C_pre]
    have h12 : (1 : ℝ) ≤ |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD_ge) (one_le_pow₀ (by norm_num))
    linarith
  let K_log : ℝ := Real.log C_pre + 4 * (nH : ℝ)
  have hKlog_pos : 0 < K_log := by
    have : 0 < Real.log C_pre := Real.log_pos (by linarith)
    positivity
  let L_H : ℝ := Real.log (3 * |(discr H : ℝ)|)
  have hLH_ge1 : 1 ≤ L_H := by simpa [logScale_zero] using one_le_logScale H 0
  let C : ℝ := pntCOf (2 * nH) c_H + C_Hpnt
  let c₀ : ℝ := min (pntExpOf c_H) c'_Hpnt
  let C₀ : ℝ := max (pntThresholdOf c_H * K_log ^ 2) (Real.log X_H)
  let Q₀ : ℝ := max 3 (Real.exp (max 1 ((c_H / c_base) * L_H)))
  refine ⟨c_H, hc_H_pos, C, add_pos (pntCOf_pos _ hc_H_pos) hC_Hpnt,
    c₀, lt_min (pntExpOf_pos hc_H_pos) hc'_Hpnt,
    C₀, lt_of_lt_of_le (mul_pos (pntThresholdOf_pos hc_H_pos) (sq_pos_of_pos hKlog_pos)) (le_max_left _ _),
    Q₀, le_max_left _ _, fun Q hQ ↦ ?_⟩
  have hQ3 : 3 ≤ Q := (le_max_left _ _).trans hQ
  have hQ_pos : 0 < Q := by linarith
  have hlogQ_ge : max 1 ((c_H / c_base) * L_H) ≤ Real.log Q :=
    (Real.le_log_iff_exp_le hQ_pos).mpr ((le_max_right _ _).trans hQ)
  have hlogQ_ge1 : 1 ≤ Real.log Q := (le_max_left _ _).trans hlogQ_ge
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ hd₁ hd₁3 hd₁_Q hunram₁ hd₂ hd₂3 hd₂_Q hunram₂ r₁ r₂ hr₁ hr₂ hz₁ hz₂
    exact atMostOne_exceptional_prime_twist_explicit H one_ne_zero hQ3
      hd₁ (by omega) hd₁_Q hunram₁ (by simp [hd₁.ne_one])
      hd₂ (by omega) hd₂_Q hunram₂ (by simp [hd₂.ne_one])
      hr₁ hr₂ hz₁ hz₂
  · intro d hd hd3 hd_lo hd_Q hunram hno_real t ht
    rw [← psiDiff_quadField_eq_sum_jacobiSym H hd hd3 hunram t]
    let hna := not_isSquare_neg_prime_one H hd hunram
    let L := quadField H 1 d
    have hdegL : Module.finrank ℚ L ≤ 2 * nH := by
      have h1 : Module.finrank ℚ L = Module.finrank ℚ H * Module.finrank H L :=
        (Module.finrank_mul_finrank ℚ H L).symm
      rw [h1, show L = quadFieldOf H (-(d : H) * ((1 : 𝓞 H) : H)) from rfl, finrank_quadFieldOf H hna]
      dsimp only [nH]; omega
    have hlogL_ge : Real.log Q ≤ Real.log (3 * |(discr L : ℝ)|) := by
      have hd_le := prime_le_abs_discr_quadField H hd hunram (β := (1 : 𝓞 H)) (by simp [hd.ne_one])
      exact Real.log_le_log hQ_pos (by linarith)
    have hlogL_le : Real.log (3 * |(discr L : ℝ)|) ≤ K_log * Real.log Q := by
      have hnH1 : 1 ≤ nH := Module.finrank_pos
      have hd_le0 := abs_discr_quadField_le H one_ne_zero hd hunram (by simp [hd.ne_one])
      have hN1 : |(Algebra.norm ℤ (1 : 𝓞 H) : ℝ)| = 1 := by
        rw [map_one, Int.cast_one, abs_one]
      rw [hN1, mul_one] at hd_le0
      have h4_pow : (4 : ℝ) ^ nH ≤ (4 : ℝ) ^ (4 * nH) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hD4 : |(discr H : ℝ)| ^ 2 ≤ |(discr H : ℝ)| ^ 4 :=
        pow_le_pow_right₀ hD_ge (by norm_num)
      have hQ4 : Q ^ nH ≤ Q ^ (4 * nH) := pow_le_pow_right₀ (by linarith) (by omega)
      have h3D : 3 * |(discr L : ℝ)| ≤ C_pre * Q ^ (4 * nH) := by
        calc 3 * |(discr L : ℝ)|
            ≤ 3 * (|(discr H : ℝ)| ^ 2 * (4 * (d : ℝ)) ^ nH) := by gcongr
          _ ≤ 3 * (|(discr H : ℝ)| ^ 2 * (4 * Q) ^ nH) := by gcongr
          _ = 3 * |(discr H : ℝ)| ^ 2 * (4 : ℝ) ^ nH * Q ^ nH := by rw [mul_pow]; ring
          _ ≤ 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * Q ^ (4 * nH) := by gcongr
          _ = C_pre * Q ^ (4 * nH) := rfl
      calc Real.log (3 * |(discr L : ℝ)|)
          ≤ Real.log (C_pre * Q ^ (4 * nH)) :=
            Real.log_le_log (by linarith [one_le_abs_discr L]) h3D
        _ = Real.log C_pre + (4 * nH : ℕ) * Real.log Q := by
            rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
        _ ≤ K_log * Real.log Q := by
            dsimp only [K_log]
            push_cast
            have hCpre1 : (1 : ℝ) ≤ C_pre := by linarith
            have := le_mul_of_one_le_right (Real.log_nonneg hCpre1) hlogQ_ge1
            linarith
    have hno_L : NoRealZeroIn L c_H := by
      intro r hr_lo hr_lt
      have hr_Q : 1 - c_H / Real.log Q ≤ r := by
        have : c_H / Real.log (3 * |(discr L : ℝ)|) ≤ c_H / Real.log Q :=
          div_le_div_of_nonneg_left hc_H_pos.le (by linarith) hlogL_ge
        linarith
      have hLq_nz := hno_real r hr_Q hr_lt
      have hr_H : 1 - c_base / L_H ≤ r := by
        have h1 : (c_H / c_base) * L_H ≤ Real.log Q := (le_max_right _ _).trans hlogQ_ge
        have h2 : c_H / Real.log Q ≤ c_base / L_H := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have h3 := mul_le_mul_of_nonneg_left h1 hc_base_pos.le
          have hcancel : c_base * ((c_H / c_base) * L_H) = c_H * L_H := by
            field_simp [hc_base_pos.ne']
          linarith
        linarith
      have hH_nz := hno_H r hr_H hr_lt
      have hr1 : (r : ℂ) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      rw [dedekindZetaC_quadFieldOf_eq_mul H hna hr1]
      exact mul_ne_zero hH_nz hLq_nz
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
    have hlogt_ge : C₀ * (Real.log Q) ^ 2 ≤ Real.log t :=
      (Real.le_log_iff_exp_le ht_pos).mpr ht
    have h1_le_logQ2 : (1 : ℝ) ≤ (Real.log Q) ^ 2 := one_le_pow₀ hlogQ_ge1
    have ht_geXH : X_H ≤ t := by
      have h1 : Real.log X_H ≤ C₀ := le_max_right _ _
      have h2 : Real.log X_H ≤ C₀ * (Real.log Q) ^ 2 :=
        h1.trans (le_mul_of_one_le_right (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ X_H)])
          h1_le_logQ2)
      exact (Real.log_le_log_iff (by linarith) ht_pos).mp (h2.trans hlogt_ge)
    have ht3 : 3 ≤ t := hX_H3.trans ht_geXH
    have hthresh : pntThresholdOf c_H * (Real.log (3 * |(discr L : ℝ)|)) ^ 2 ≤ Real.log t := by
      have hlogL_sq : (Real.log (3 * |(discr L : ℝ)|)) ^ 2 ≤ K_log ^ 2 * (Real.log Q) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith [one_le_logScale L 0, logScale_zero L]) hlogL_le 2
      calc pntThresholdOf c_H * (Real.log (3 * |(discr L : ℝ)|)) ^ 2
          ≤ pntThresholdOf c_H * (K_log ^ 2 * (Real.log Q) ^ 2) :=
            mul_le_mul_of_nonneg_left hlogL_sq (pntThresholdOf_pos hc_H_pos).le
        _ = (pntThresholdOf c_H * K_log ^ 2) * (Real.log Q) ^ 2 := by ring
        _ ≤ C₀ * (Real.log Q) ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ Real.log t := hlogt_ge
    have hL_pnt := abs_primePsi_sub_le_of_noRealZeroIn hc_H_pos hc_H_le hdegL hno_L ht3 hthresh
    have hH_pnt := hpsiH t ht_geXH
    have heL : Real.exp (-pntExpOf c_H * Real.sqrt (Real.log t)) ≤
        Real.exp (-c₀ * Real.sqrt (Real.log t)) := by
      apply Real.exp_le_exp.mpr
      have : c₀ ≤ pntExpOf c_H := min_le_left _ _
      nlinarith [Real.sqrt_nonneg (Real.log t)]
    have heH : Real.exp (-c'_Hpnt * Real.sqrt (Real.log t)) ≤
        Real.exp (-c₀ * Real.sqrt (Real.log t)) := by
      apply Real.exp_le_exp.mpr
      have : c₀ ≤ c'_Hpnt := min_le_right _ _
      nlinarith [Real.sqrt_nonneg (Real.log t)]
    have heq : psiDiff H L t = (primePsi L Set.univ t - t) - (primePsi H Set.univ t - t) := by
      unfold psiDiff; ring
    rw [heq]
    calc |(primePsi L Set.univ t - t) - (primePsi H Set.univ t - t)|
        ≤ |primePsi L Set.univ t - t| + |primePsi H Set.univ t - t| := abs_sub _ _
      _ ≤ pntCOf (2 * nH) c_H * t * Real.exp (-pntExpOf c_H * Real.sqrt (Real.log t)) +
            C_Hpnt * t * Real.exp (-c'_Hpnt * Real.sqrt (Real.log t)) := add_le_add hL_pnt hH_pnt
      _ ≤ pntCOf (2 * nH) c_H * t * Real.exp (-c₀ * Real.sqrt (Real.log t)) +
            C_Hpnt * t * Real.exp (-c₀ * Real.sqrt (Real.log t)) := by
          have hA := mul_le_mul_of_nonneg_left heL
            (mul_nonneg (pntCOf_pos (2 * nH) hc_H_pos).le ht_pos.le)
          have hB := mul_le_mul_of_nonneg_left heH (mul_nonneg hC_Hpnt.le ht_pos.le)
          linarith
      _ = C * t * Real.exp (-c₀ * Real.sqrt (Real.log t)) := by dsimp only [C]; ring

end QuadSplitting

end Lib.EffectivePIT
