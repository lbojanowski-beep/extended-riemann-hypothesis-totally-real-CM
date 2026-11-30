module

import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import New.Reduction.Data.GeneralAdmissibleData
public import New.Reduction.KeyIdentity
import New.Reduction.Zeros.PrimeNumberTheorem
import New.Reduction.Data.LevelAndTwists
import New.Reduction.Data.Sizes

/-!
# Prime sums: main amount, expected value and total remainder (non-Galois case over `ℚ`)

For admissible data `D` over a possibly non-Galois totally real or CM field `M' / ℚ`
(`M'' = M'(ζ_{q₀})`, `E = K · M'(ζ_{q₁})`), this file defines `D.mainAmount`, `D.mainPrimeSum`,
and `D.totalRemainder`, constructs the `CommGroup`-free fibre structure `D.placeFibres`, bridges
the rational `F = ℚ` tower weights/remainders to `lambdaKResidueClass` / `primeRemainder`, proves
the key identity `totalRemainder_eq` via `New.Tower.key_identity_tower_of_sum`, and bounds
`D.primeSum`, `D.jetSize`, `D.directionAmount`, and `D.mainAmount`.
-/

@[expose] public section

noncomputable section

open Real Finset Filter NumberField
open scoped Topology

namespace New.General
open New

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

/-- The function `lambdaKResidueClass d q` is the restriction of `Λ_K = lambdaKResidueClass d 1` to
the integers `n ≡ 1` modulo `q`. -/
lemma lambdaKResidueClass_eq_ite (n : ℕ) :
    lambdaKResidueClass d q n = if (n : ZMod q) = 1 then lambdaKResidueClass d 1 n else 0 := by
  simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
    Subsingleton.elim (n : ZMod 1) 1]

/-- For `0 < z ≤ A` with `A` an integer, the sum of `Λ_K(n) (A / n - A / z)₊` over the `n ≤ A` with
`n ≡ 1` modulo `q` equals `A (R_q(z) + log z / φ(q) + c_q)`. -/
lemma sum_lambdaKResidueClass_mul_posPart [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * (A / n - A / z : ℝ)⁺ =
      A * (primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re) := by
  have hA : (A : ℝ) ≠ 0 := (hz.trans_le hzA).ne'
  rw [primeRemainder_eq_sum A hz hzA, ← sum_div]
  field

/-! ### Rational (`F = ℚ`) identification between tower and rational weights/remainders -/

private lemma ideal_rat_eq_span_absNorm (J : Ideal (𝓞 ℚ)) :
    J = Ideal.span {(Ideal.absNorm J : 𝓞 ℚ)} := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hnorm : Ideal.absNorm (J.map e.toRingHom) = Ideal.absNorm J := by
    rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
    exact (Nat.card_congr (Ideal.quotientEquiv J (J.map e.toRingHom) e rfl).toEquiv).symm
  have hmap : J.map e.toRingHom = Ideal.span {(Ideal.absNorm J : ℤ)} := by
    rw [← hnorm, Int.ideal_span_absNorm_eq_self]
  have hback := congrArg (Ideal.map e.symm.toRingHom) hmap
  rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id, Ideal.map_span,
    Set.image_singleton, map_natCast] at hback
  exact hback

private lemma isMaximal_span_prime_rat {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hZ : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  have hmap : (Ideal.span {(p : ℤ)}).map e.symm.toRingHom = Ideal.span {(p : 𝓞 ℚ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hmap]
  exact Ideal.map_isMaximal_of_equiv e.symm

private lemma quadraticChar_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] (e : F₁ ≃+* F₂) (x : F₁) :
    quadraticChar F₁ x = quadraticChar F₂ (e x) := by
  have hsq : IsSquare (e x) ↔ IsSquare x := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, e.injective ?_⟩
      simpa using hy
    · rintro ⟨y, rfl⟩
      exact ⟨e y, map_mul e y y⟩
  have h0 : e x = 0 ↔ x = 0 := map_eq_zero_iff e e.injective
  by_cases hx : x = 0
  · simp [hx]
  · simp only [quadraticChar_apply, quadraticCharFun, hx, h0.not.2 hx, hsq, ↓reduceIte]

/-- For `d` prime with `d ≡ 7 (mod 8)` and any prime `p`, `quadCharPrime (d : 𝓞 ℚ) (p) = chiK d p`. -/
lemma quadCharPrime_rat_eq_chiK {d : ℕ} [hd : Fact d.Prime] (hd7 : d % 8 = 7)
    {p : ℕ} (hp : p.Prime) :
    New.Tower.quadCharPrime (d : 𝓞 ℚ) (Ideal.span {(p : 𝓞 ℚ)}) = chiK d p := by
  classical
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let P : Ideal (𝓞 ℚ) := Ideal.span {(p : 𝓞 ℚ)}
  have hP_max : P.IsMaximal := isMaximal_span_prime_rat hp
  have hmem_iff (n : ℕ) : (n : 𝓞 ℚ) ∈ P ↔ p ∣ n := by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨k, hk⟩
      have hZ := congrArg e hk
      rw [map_natCast, map_mul, map_natCast] at hZ
      exact Int.natCast_dvd_natCast.1 ⟨e k, hZ⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; rfl⟩
  have h2_mem : (2 : 𝓞 ℚ) ∈ P ↔ p ∣ 2 := by simpa using hmem_iff 2
  unfold New.Tower.quadCharPrime
  rw [dite_eq_left hP_max]
  by_cases hpd : p = d
  · subst hpd
    rw [ite_eq_left ((hmem_iff p).2 dvd_rfl), chiK_eq_legendreSym]
    exact ((legendreSym.eq_zero_iff p (p : ℤ)).2 (by simp [ZMod.natCast_self])).symm
  · have hndvd_d : ¬p ∣ d := fun h ↦ hpd ((Nat.prime_dvd_prime_iff_eq hp hd.out).1 h)
    rw [ite_eq_right (fun h ↦ hndvd_d ((hmem_iff d).1 h))]
    by_cases hp2 : p = 2
    · subst hp2
      rw [ite_eq_left (h2_mem.2 dvd_rfl)]
      have hd2 : d ≠ 2 := by omega
      have hd_odd : d % 2 = 1 := by omega
      have hleg2 : legendreSym d 2 = 1 := by
        rw [legendreSym.at_two hd2, ZMod.χ₈_nat_eq_if_mod_eight, hd_odd, hd7]
        norm_num
      have hchi2 : chiK d (2 : ℕ) = legendreSym d (2 : ℕ) := chiK_eq_legendreSym d 2
      simpa using (hchi2.trans hleg2).symm
    · have hndvd_2 : ¬p ∣ 2 := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      rw [ite_eq_right (fun h ↦ hndvd_2 (h2_mem.1 h))]
      have : P.IsMaximal := hP_max
      let _ : Field (𝓞 ℚ ⧸ P) := Ideal.Quotient.field P
      let _ : Fintype (𝓞 ℚ ⧸ P) := Fintype.ofFinite _
      have _ : Fact p.Prime := ⟨hp⟩
      have hmap : P.map e.toRingHom = Ideal.span {(p : ℤ)} := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      let eQ : (𝓞 ℚ ⧸ P) ≃+* ZMod p :=
        (Ideal.quotientEquiv P (Ideal.span {(p : ℤ)}) e hmap.symm).trans (Int.quotientSpanNatEquivZMod p)
      have heQ_apply : eQ (Ideal.Quotient.mk P (-(d : 𝓞 ℚ))) = ((-d : ℤ) : ZMod p) := by
        change Int.quotientSpanNatEquivZMod p (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) (e (-(d : 𝓞 ℚ)))) = _
        rw [map_neg, map_natCast]
        simp [Int.quotientSpanNatEquivZMod]
      rw [quadraticChar_map_ringEquiv eQ, heQ_apply]
      change legendreSym p (-d : ℤ) = chiK d p
      rw [chiK_eq_legendreSym, neg_eq_neg_one_mul, legendreSym.mul, legendreSym.at_neg_one hp2]
      have hqr := legendreSym.quadratic_reciprocity hp2 (by omega : d ≠ 2) hpd
      have hp_ne_d : ((p : ℤ) : ZMod d) ≠ 0 := by
        intro h0
        have hdvd : d ∣ p := by
          rw [← Int.natCast_dvd_natCast]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) d).1 h0
        exact hpd ((Nat.prime_dvd_prime_iff_eq hd.out hp).1 hdvd).symm
      have hsq : legendreSym d p ^ 2 = 1 := by
        change quadraticChar (ZMod d) ((p : ℤ) : ZMod d) ^ 2 = 1
        exact quadraticChar_sq_one hp_ne_d
      have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · have hχ₄ : ZMod.χ₄ (p : ZMod 4) = 1 := by
          rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hodd, h1]
        have hneg1 : ((-1 : ℤ) ^ (p / 2 * (d / 2))) = 1 :=
          (Even.mul_right ⟨p / 4, by omega⟩ (d / 2)).neg_one_pow
        rw [hneg1] at hqr
        rw [hχ₄]
        linear_combination legendreSym d p * hqr - legendreSym p d * hsq
      · have hχ₄ : ZMod.χ₄ (p : ZMod 4) = -1 := by
          rw [ZMod.χ₄_nat_eq_if_mod_four]; simp [hodd, h3]
        have hodd_prod : Odd (p / 2 * (d / 2)) :=
          Odd.mul ⟨p / 4, by omega⟩ ⟨d / 4, by omega⟩
        rw [hodd_prod.neg_one_pow] at hqr
        rw [hχ₄]
        linear_combination legendreSym p d * hsq - legendreSym d p * hqr

private lemma quadChar_mul {K : Type} [Field K] [NumberField K] (δ : 𝓞 K) (I J : Ideal (𝓞 K)) :
    New.Tower.quadChar δ (I * J) = New.Tower.quadChar δ I * New.Tower.quadChar δ J := by
  classical
  by_cases hI : I = ⊥
  · subst hI; simp [New.Tower.quadChar_bot]
  by_cases hJ : J = ⊥
  · subst hJ; simp [New.Tower.quadChar_bot]
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  simp only [New.Tower.quadChar, ite_eq_right hI, ite_eq_right hJ, ite_eq_right hIJ]
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

/-- For `d` prime with `d ≡ 7 (mod 8)` and any nonzero `n : ℕ`,
`quadChar (d : 𝓞 ℚ) (Ideal.span {(n : 𝓞 ℚ)}) = chiK d n`. -/
lemma quadChar_span_nat_rat_eq_chiK {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7)
    {n : ℕ} (hn : n ≠ 0) :
    New.Tower.quadChar (d : 𝓞 ℚ) (Ideal.span {(n : 𝓞 ℚ)}) = chiK d n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn
  | one =>
    rw [Nat.cast_one, Ideal.span_singleton_one, New.Tower.quadChar_top, Nat.cast_one, map_one]
  | prime_pow p k hp hk =>
    have hP_max : (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal := isMaximal_span_prime_rat hp
    have hP_prime : Prime (Ideal.span {(p : 𝓞 ℚ)}) :=
      Ideal.prime_of_isPrime (New.Tower.isMaximal_ne_bot ℚ hP_max) hP_max.isPrime
    have hP_single : New.Tower.quadChar (d : 𝓞 ℚ) (Ideal.span {(p : 𝓞 ℚ)}) = chiK d p := by
      classical
      unfold New.Tower.quadChar
      rw [ite_eq_right (New.Tower.isMaximal_ne_bot ℚ hP_max)]
      have hfac := UniqueFactorizationMonoid.normalizedFactors_irreducible hP_prime.irreducible
      have hnorm : normalize (Ideal.span {(p : 𝓞 ℚ)}) = Ideal.span {(p : 𝓞 ℚ)} := by
        simp [normalize]
      rw [hfac, hnorm, Multiset.map_singleton, Multiset.prod_singleton]
      exact quadCharPrime_rat_eq_chiK hd7 hp
    have hpow : ∀ m : ℕ, New.Tower.quadChar (d : 𝓞 ℚ) (Ideal.span {(p : 𝓞 ℚ)} ^ m) = chiK d p ^ m := by
      intro m
      induction m with
      | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, New.Tower.quadChar_top]
      | succ m ih => rw [pow_succ, pow_succ, quadChar_mul, ih, hP_single]
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow, hpow k, Nat.cast_pow, map_pow]
  | coprime a b ha hb _ iha ihb =>
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, quadChar_mul,
      iha (by omega), ihb (by omega), Nat.cast_mul, map_mul]

/-- For `d` prime with `d ≡ 7 (mod 8)` and any nonzero ideal `J : Ideal (𝓞 ℚ)`,
`quadChar (d : 𝓞 ℚ) J = chiK d (Ideal.absNorm J)`. -/
lemma quadChar_rat_eq_chiK {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7)
    {J : Ideal (𝓞 ℚ)} (hJ : J ≠ ⊥) :
    New.Tower.quadChar (d : 𝓞 ℚ) J = chiK d (Ideal.absNorm J) := by
  have hne : Ideal.absNorm J ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.2 hJ
  conv_lhs => rw [ideal_rat_eq_span_absNorm J]
  exact quadChar_span_nat_rat_eq_chiK hd7 hne

/-- For `d` prime with `d ≡ 7 (mod 8)` and any nonzero ideal `I : Ideal (𝓞 M)`,
`quadChar (d : 𝓞 ℚ) (Ideal.relNorm (𝓞 ℚ) I) = chiK d (Ideal.absNorm I)`. -/
lemma quadChar_relNorm_rat_eq_chiK {M : Type} [Field M] [NumberField M]
    {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) {I : Ideal (𝓞 M)} (hI : I ≠ ⊥) :
    New.Tower.quadChar (d : 𝓞 ℚ) (Ideal.relNorm (𝓞 ℚ) I) = chiK d (Ideal.absNorm I) := by
  rw [quadChar_rat_eq_chiK hd7 (Ideal.relNorm_eq_bot_iff.not.2 hI), Ideal.absNorm_relNorm]

/-- At non-prime-powers `n`, `idealVonMangoldt K I = 0` for every ideal `I` of norm `n`. -/
private lemma idealVonMangoldt_eq_zero_of_not_isPrimePow {K : Type} [Field K] [NumberField K]
    {n : ℕ} (hn : ¬IsPrimePow n) {I : Ideal (𝓞 K)} (hN : Ideal.absNorm I = n) :
    New.Tower.idealVonMangoldt K I = 0 := by
  classical
  unfold New.Tower.idealVonMangoldt
  refine dite_eq_right fun ⟨P, k, hP, hk, hI⟩ ↦ hn ?_
  have hPne : P ≠ ⊥ := New.Tower.isMaximal_ne_bot K hP
  have hP_under_prime : (Ideal.under ℤ P).IsPrime := Ideal.IsPrime.under ℤ P
  have hP_under_ne : Ideal.under ℤ P ≠ ⊥ := by
    intro hbot
    have hnorm_ne : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.2 hPne
    have hmem_int : (Ideal.absNorm P : ℤ) ∈ Ideal.under ℤ P := by
      change algebraMap ℤ (𝓞 K) (Ideal.absNorm P : ℤ) ∈ P
      simpa using Ideal.absNorm_mem P
    rw [hbot, Ideal.mem_bot] at hmem_int
    exact hnorm_ne (Int.natCast_eq_zero.1 hmem_int)
  obtain ⟨p_int, hp_span⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ P)
  change Ideal.under ℤ P = Ideal.span {p_int} at hp_span
  have hp_int_prime : Prime p_int := by
    have hne : p_int ≠ 0 := fun h0 ↦ hP_under_ne (by rw [hp_span, h0, Ideal.span_singleton_zero])
    exact (Ideal.span_singleton_prime hne).1 (hp_span ▸ hP_under_prime)
  let p : ℕ := p_int.natAbs
  have hp : p.Prime := Int.prime_iff_natAbs_prime.1 hp_int_prime
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
    rw [hp_span]
    exact (Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs p_int)).symm⟩
  have hpow : n = p ^ (P.inertiaDeg ℤ * k) := by
    rw [← hN, hI, map_pow, ← Ideal.pow_inertiaDeg p P, ← pow_mul]
  rw [hpow]
  exact hp.isPrimePow.pow (Nat.mul_pos (Ideal.inertiaDeg_pos P ℤ) hk).ne'

/-- For `d` prime with `d ≡ 7 (mod 8)`, the tower crossing weight over `ℚ` equals
`lambdaKResidueClass d 1`. -/
lemma crossWeight_rat_eq_lambdaKResidueClass {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) (n : ℕ) :
    New.Tower.crossWeight ℚ (d : 𝓞 ℚ) n = lambdaKResidueClass d 1 n := by
  classical
  by_cases hn : IsPrimePow n
  · obtain ⟨p, e, hp_nat, he, rfl⟩ := hn
    have hp : p.Prime := Nat.prime_iff.2 hp_nat
    let _ : Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 ℚ)) :=
      (New.Tower.finite_primesOver_span_prime ℚ hp).fintype
    rw [New.Tower.crossWeight_prime_pow ℚ (d : 𝓞 ℚ) hp he]
    let P₀ : Ideal (𝓞 ℚ) := Ideal.span {(p : 𝓞 ℚ)}
    have hP₀_max : P₀.IsMaximal := isMaximal_span_prime_rat hp
    have hP₀_over : P₀.LiesOver (Ideal.span {(p : ℤ)}) := by
      refine ⟨(PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.1 hp).irreducible).eq_of_le (Ideal.IsPrime.under ℤ P₀).ne_top ?_⟩
      rw [Ideal.span_singleton_le_iff_mem]
      exact (Ideal.mem_under ℤ P₀).2 (Ideal.subset_span rfl)
    have hP₀_mem : P₀ ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 ℚ) := ⟨hP₀_max.isPrime, hP₀_over⟩
    have hP₀_uniq : ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 ℚ), Q = ⟨P₀, hP₀_mem⟩ := by
      rintro ⟨Q, hQ_prime, hQ_over⟩
      apply Subtype.ext
      have hle : P₀ ≤ Q := by
        rw [Ideal.span_singleton_le_iff_mem]
        have hpZ : (p : ℤ) ∈ Q.under ℤ := hQ_over.over.symm ▸ Ideal.subset_span rfl
        simpa using (Ideal.mem_under ℤ Q).1 hpZ
      exact (hP₀_max.eq_of_le hQ_prime.ne_top hle).symm
    have hP₀_f : P₀.inertiaDeg ℤ = 1 := by
      have hnorm : Ideal.absNorm P₀ = p := by
        rw [Ideal.absNorm_eq_natCard]
        let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
        have hmap : P₀.map e.toRingHom = Ideal.span {(p : ℤ)} := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
        let eQ : (𝓞 ℚ ⧸ P₀) ≃+* ZMod p :=
          (Ideal.quotientEquiv P₀ (Ideal.span {(p : ℤ)}) e hmap.symm).trans (Int.quotientSpanNatEquivZMod p)
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [Nat.card_congr eQ.toEquiv, Nat.card_zmod]
      have hpow : p ^ P₀.inertiaDeg ℤ = p ^ 1 := by
        rw [Ideal.pow_inertiaDeg p P₀, hnorm, pow_one]
      exact Nat.pow_right_injective hp.one_lt hpow
    have hsum : (∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 ℚ),
        if Q.1.inertiaDeg ℤ ∣ e then
          (Q.1.inertiaDeg ℤ : ℝ) * Real.log p *
            (New.Tower.quadChar (d : 𝓞 ℚ) (Q.1 ^ (e / Q.1.inertiaDeg ℤ)) : ℝ)
        else 0) = Real.log p * (chiK d (p ^ e) : ℝ) := by
      rw [Finset.sum_eq_single ⟨P₀, hP₀_mem⟩ (fun Q _ hQ ↦ absurd (hP₀_uniq Q) hQ)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [hP₀_f, one_dvd, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one]
      have hpow_ne : P₀ ^ e ≠ ⊥ := pow_ne_zero e (New.Tower.isMaximal_ne_bot ℚ hP₀_max)
      rw [quadChar_rat_eq_chiK hd7 hpow_ne, map_pow]
      have hnorm : Ideal.absNorm P₀ = p := by
        rw [← Ideal.pow_inertiaDeg p P₀, hP₀_f, pow_one]
      rw [hnorm, Nat.cast_pow]
    rw [hsum, Module.finrank_self]
    simp only [Nat.cast_one, inv_one, one_mul]
    simp only [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
      Subsingleton.elim _ (1 : ZMod 1), Set.mem_ofPred_eq, ite_true, Nat.cast_pow,
      ArithmeticFunction.vonMangoldt_apply_pow he.ne', ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hlam : lambdaKResidueClass d 1 n = 0 := by
      simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, hΛ]
    rw [hlam, New.Tower.crossWeight, hΛ, zero_sub]
    have hf0 : (∑ᶠ (I : Ideal (𝓞 ℚ)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
        New.Tower.idealVonMangoldt ℚ I * (New.Tower.quadChar (d : 𝓞 ℚ) I : ℝ)) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun I ↦ ?_
      by_cases hI : I ≠ ⊥ ∧ Ideal.absNorm I = n
      · rw [idealVonMangoldt_eq_zero_of_not_isPrimePow hn hI.2, zero_mul, finsum_zero]
      · simp only [hI, finsum_false]
    rw [hf0, mul_zero, neg_zero]

/-- For `d` prime with `d ≡ 7 (mod 8)` and `0 < z`,
`crossSum ℚ (d : 𝓞 ℚ) z - log z = primeRemainder d 1 z + (logDerivMean d 1 1).re`. -/
lemma crossSum_rat_sub_log_eq {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) {z : ℝ} (hz : 0 < z) :
    New.Tower.crossSum ℚ (d : 𝓞 ℚ) z - log z = primeRemainder d 1 z + (logDerivMean d 1 1).re := by
  have hz0 : z ≠ 0 := hz.ne'
  have hsum : New.Tower.crossSum ℚ (d : 𝓞 ℚ) z = lambdaKSum d 1 0 z - lambdaKSum d 1 1 z := by
    rw [New.Tower.crossSum, lambdaKSum, lambdaKSum, pow_zero, div_one, pow_one, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_ne_zero (by
      have := (Finset.mem_Icc.1 hn).1; omega)).ne'
    rw [crossWeight_rat_eq_lambdaKResidueClass hd7 n]
    simp only [pow_zero, mul_one, pow_one]
    field_simp [hn0, hz0]
  rw [hsum, primeRemainder, Nat.totient_one, Nat.cast_one, div_one]
  ring

/-- For `d` prime with `d ≡ 7 (mod 8)`, `crossConst ℚ (d : 𝓞 ℚ) = (logDerivMean d 1 1).re`. -/
lemma crossConst_rat_eq_re_logDerivMean {d : ℕ} [hd : Fact d.Prime] (hd7 : d % 8 = 7) :
    New.Tower.crossConst ℚ (d : 𝓞 ℚ) = (logDerivMean d 1 1).re := by
  have hd2 : d ≠ 2 := by omega
  have hR_tend : Tendsto (primeRemainder d 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ 1 / log y) ?_ ?_
    · filter_upwards [tendsto_log_atTop.eventually
          (eventually_abs_primeRemainder_exp_le_inv_pow hd2 (Nat.coprime_one_left d) 1),
        eventually_gt_atTop 0] with y hy hy_pos
      rw [Real.exp_log hy_pos] at hy
      simpa [Real.norm_eq_abs, pow_one] using hy
    · exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h_tend : Tendsto (fun z : ℝ ↦ New.Tower.crossSum ℚ (d : 𝓞 ℚ) z - log z)
      atTop (𝓝 (logDerivMean d 1 1).re) := by
    have h1 := hR_tend.add_const (logDerivMean d 1 1).re
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (crossSum_rat_sub_log_eq hd7 hz).symm
  exact h_tend.limUnder_eq

/-- For `d` prime with `d ≡ 7 (mod 8)` and `0 < z`,
`New.Tower.Roff ℚ (d : 𝓞 ℚ) z = primeRemainder d 1 z`. -/
lemma Roff_rat_eq_primeRemainder {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) {z : ℝ} (hz : 0 < z) :
    New.Tower.Roff ℚ (d : 𝓞 ℚ) z = primeRemainder d 1 z := by
  rw [New.Tower.Roff, crossSum_rat_sub_log_eq hd7 hz, crossConst_rat_eq_re_logDerivMean hd7,
    add_sub_cancel_right]

/-- `hitWeight` vanishes at non-prime-powers `n`. -/
lemma hitWeight_eq_zero_of_not_isPrimePow (F M : Type) [Field F] [NumberField F]
    [Field M] [NumberField M] [Algebra F M] (δ : 𝓞 F) {n : ℕ} (hn : ¬IsPrimePow n) :
    New.Tower.hitWeight F M δ n = 0 := by
  unfold New.Tower.hitWeight
  have hf0 : (∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
      New.Tower.idealVonMangoldt M I *
        (1 - (New.Tower.quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun I ↦ ?_
    by_cases hI : I ≠ ⊥ ∧ Ideal.absNorm I = n
    · rw [idealVonMangoldt_eq_zero_of_not_isPrimePow hn hI.2, zero_mul, finsum_zero]
    · simp only [hI, finsum_false]
  rw [hf0, mul_zero]

/-- If `chiK d p = 1` (with `d ≡ 7 mod 8`), then `hitWeight ℚ M (d : 𝓞 ℚ) (p ^ e) = 0`. -/
lemma hitWeight_rat_eq_zero_of_chiK_eq_one (M : Type) [Field M] [NumberField M]
    {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) {p e : ℕ} (hchi : chiK d p = 1) :
    New.Tower.hitWeight ℚ M (d : 𝓞 ℚ) (p ^ e) = 0 := by
  unfold New.Tower.hitWeight
  have hf0 : (∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e),
      New.Tower.idealVonMangoldt M I *
        (1 - (New.Tower.quadChar (d : 𝓞 ℚ) (Ideal.relNorm (𝓞 ℚ) I) : ℝ))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun I ↦ ?_
    by_cases hI : I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e
    · simp only [quadChar_relNorm_rat_eq_chiK hd7 hI.1, hI.2, Nat.cast_pow, map_pow, hchi, one_pow,
        Int.cast_one, sub_self, mul_zero, finsum_zero]
    · simp only [hI, finsum_false]
  rw [hf0, mul_zero]

/-- `avgOver` commutes with finite sums. -/
private lemma avgOver_finset_sum {k : IntermediateField ℚ ℂ} [NumberField k] {p : ℕ} [Fact p.Prime]
    {ι : Type*} (s : Finset ι) (f : ι → (k →ₐ[ℚ] PadicAlgCl p) → ℝ) :
    New.avgOver k (fun j ↦ ∑ i ∈ s, f i j) = ∑ i ∈ s, New.avgOver k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [New.avgOver_add, ih]

lemma Parameters.d_mod_eight (P : Parameters) : P.d % 8 = 7 := by
  have h16 : 16 ∣ P.q₀ := Nat.dvd_trans (by norm_num) P.dvd_q₀
  have h2d : 16 ∣ 2 * (P.d + 1) := h16.trans P.q₀_dvd_and_not_dvd.1
  omega

namespace Data

open Parameters
open scoped Classical

variable {P : Parameters} (D : Data P)

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, that is, `m k` times the direction
amount. Here `m = D.m` is the number of theta lifts in each chain; the source has rank
`k = D.k = r + 1 - m` and the target has rank `r = D.r`. -/
def mainAmount : ℝ := D.m * D.k * D.directionAmount

/-- The expected value `s_main = a (log (a / κ̄) + c₁)` of the mean of the prime sums `s_fin(a, τ)`
over the `a`-places `τ`, that is, the main term of this mean. Here `log κ̄` is the mean of
`log κ(τ)` over all `f` places, `κ` is the weight, and `c₁ = (logDerivMean P.d 1 1).re`. -/
def mainPrimeSum : ℝ :=
  D.a * (log D.a - (∑ τ : D.Φ, log (D.weight τ)) / D.f + (logDerivMean P.d 1 1).re)

/-- The total remainder `rem = ∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`; `s_fin` is
`D.primeSum` and `s_main` is `D.mainPrimeSum`. -/
def totalRemainder : ℝ := ∑ τ ∈ D.aPlaces, (D.primeSum D.a τ - D.mainPrimeSum)

/-- The `CommGroup`-free fibre structure on `D.Φ` over `Hom(P.M'', ℂ)`. -/
def placeFibres : New.Tower.PlaceFibres D.Φ (P.M'' →ₐ[ℚ] ℂ) where
  res := P.resM'' D.towerExp
  conjM := P.conjM''
  conjM_involutive := P.conjM''_involutive
  ν₀ := P.ν₀''
  conjM_ν₀_ne := P.conjM''_ν₀''_ne
  bPlaces := D.bPlaces
  res_of_mem_bPlaces := fun v hv ↦ (P.mem_cPlaces D.towerExp).1 (D.bPlaces_subset_cPlaces hv)
  card_fiber_eq := fun m ↦ by
    rw [P.card_fiber_resM'', P.card_fiber_resM'']

@[simp]
lemma placeFibres_aPlaces : D.placeFibres.aPlaces = D.aPlaces := rfl

@[simp]
lemma placeFibres_bPlaces : D.placeFibres.bPlaces = D.bPlaces := rfl

@[simp]
lemma placeFibres_ν₀ : D.placeFibres.ν₀ = P.ν₀'' := rfl

/-- The set `D.aPlaces` of places restricting to `P.ν₀''` has `towerDeg towerExp = q₁ / q₀` elements. -/
lemma card_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
  P.card_aPlaces D.towerExp

/-- The number `f` of all places is the number of `a`-places times `[M'' : ℚ]`. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.degM'' := by
  rw [card_aPlaces]
  exact P.numInfPlaces_E D.towerExp

/-- `D.mainPrimeSum` coincides with `New.Tower.towerMainPrimeSum` for `F = ℚ`, `δ = P.d`. -/
lemma mainPrimeSum_eq_towerMainPrimeSum :
    D.mainPrimeSum =
      New.Tower.towerMainPrimeSum D.placeFibres ℚ (P.d : 𝓞 ℚ) D.a D.x D.x₁ := by
  unfold mainPrimeSum New.Tower.towerMainPrimeSum
  rw [crossConst_rat_eq_re_logDerivMean P.d_mod_eight]
  congr 2
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [D.cast_weight τ, placeFibres_bPlaces]
  split_ifs <;> rfl

/-- For every `ν : ℕ`, the sum over `a`-places of `D.primePowPartnerTerm D.a τ ν` equals the
averaged prime-sum term `New.Tower.averagedPrimeSumTerm`. -/
lemma sum_aPlaces_primePowPartnerTerm (ν : ℕ) :
    ∑ τ ∈ D.aPlaces, D.primePowPartnerTerm D.a τ ν =
      New.Tower.averagedPrimeSumTerm D.placeFibres ℚ P.M'' (P.d : 𝓞 ℚ) D.a D.x D.x₁ ν := by
  by_cases hν : IsPrimePow ν
  · set p := ν.minFac
    have hp : p.Prime := Nat.minFac_prime hν.ne_one
    have _ : Fact p.Prime := ⟨hp⟩
    set e := ν.factorization p
    have he : 0 < e := by
      have hp_dvd : p ∣ ν := Nat.minFac_dvd ν
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
        (Nat.mem_primeFactors.2 ⟨hp, hp_dvd, hν.ne_zero⟩))
    have hpe : p ^ e = ν := by
      obtain ⟨q, k, hq_nat, hk, rfl⟩ := hν
      have hq : q.Prime := Nat.prime_iff.2 hq_nat
      have hpq : p = q :=
        (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ k)))
      dsimp [e]
      rw [hpq, hq.factorization_pow, Finsupp.single_eq_same]
    have hterm_eq : ∀ τ ∈ D.aPlaces, D.primePowPartnerTerm D.a τ ν =
        lambdaKResidueClass P.d 1 ν *
          New.avgOver (P.N_gal D.towerExp) (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
            max ((D.a : ℝ) / ν -
              if P.partnerOfEmb D.towerExp p e j τ ∈ D.bPlaces then (D.a : ℝ) / D.x
              else (D.a : ℝ) / D.x₁) 0) := by
      intro τ _
      rw [primePowPartnerTerm, dite_eq_left hν]
      dsimp only
      congr 1
      refine congrArg (New.avgOver (P.N_gal D.towerExp)) (funext fun j ↦ ?_)
      rw [D.cast_weight]
      change max _ 0 = max _ 0
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← avgOver_finset_sum]
    have h_inner (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p) :
        ∑ τ ∈ D.aPlaces, max ((D.a : ℝ) / ν -
            if P.partnerOfEmb D.towerExp p e j τ ∈ D.bPlaces then (D.a : ℝ) / D.x
            else (D.a : ℝ) / D.x₁) 0 =
          (#D.aPlaces : ℝ) * max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x₁) 0 +
            if (P.F_M_ofEmb D.towerExp p j ^ e) P.ν₀'' = P.ν₀'' then
              (#D.bPlaces : ℝ) * (max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x) 0 -
                max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x₁) 0)
            else 0 := by
      have hpf := D.placeFibres.sum_aPlaces_posPart_eq (P.partnerOfEmb D.towerExp p e j)
        (P.F_M_ofEmb D.towerExp p j ^ e) (P.resM''_partnerOfEmb e j) True D.a D.x D.x₁ ν
      simp only [placeFibres_aPlaces, placeFibres_bPlaces, placeFibres_ν₀, and_true,
        ite_true] at hpf
      rw [← hpf]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      by_cases hmem : P.partnerOfEmb D.towerExp p e j τ ∈ D.bPlaces <;> simp [hmem]
    simp_rw [h_inner]
    rw [New.avgOver_add, New.avgOver_const, mul_add]
    unfold New.Tower.averagedPrimeSumTerm
    rw [crossWeight_rat_eq_lambdaKResidueClass P.d_mod_eight ν]
    congr 1
    · simp only [placeFibres_aPlaces]; ring
    · simp only [placeFibres_bPlaces]
      have hpull : New.avgOver (P.N_gal D.towerExp)
          (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
            if (P.F_M_ofEmb D.towerExp p j ^ e) P.ν₀'' = P.ν₀'' then
              (#D.bPlaces : ℝ) * (max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x) 0 -
                max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x₁) 0)
            else 0) =
          (#D.bPlaces : ℝ) * (max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x) 0 -
            max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x₁) 0) *
          New.avgOver (P.N_gal D.towerExp)
            (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
              if (P.F_M_ofEmb D.towerExp p j ^ e) P.ν₀'' = P.ν₀'' then (1 : ℝ) else 0) := by
        rw [mul_comm, ← New.avgOver_smul]
        congr 1
        funext j
        split_ifs <;> simp
      rw [hpull]
      suffices h_hit : lambdaKResidueClass P.d 1 ν *
          New.avgOver (P.N_gal D.towerExp)
            (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
              if (P.F_M_ofEmb D.towerExp p j ^ e) P.ν₀'' = P.ν₀'' then (1 : ℝ) else 0) =
          New.Tower.hitWeight ℚ P.M'' (P.d : 𝓞 ℚ) ν by
        calc lambdaKResidueClass P.d 1 ν *
              ((#D.bPlaces : ℝ) * (max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x) 0 -
                  max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x₁) 0) *
                New.avgOver (P.N_gal D.towerExp)
                  (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
                    if (P.F_M_ofEmb D.towerExp p j ^ e) P.ν₀'' = P.ν₀'' then (1 : ℝ) else 0))
            = (#D.bPlaces : ℝ) *
                ((lambdaKResidueClass P.d 1 ν *
                  New.avgOver (P.N_gal D.towerExp)
                    (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
                      if (P.F_M_ofEmb D.towerExp p j ^ e) P.ν₀'' = P.ν₀'' then (1 : ℝ) else 0)) *
                  (max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x) 0 -
                    max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x₁) 0)) := by ring
          _ = (#D.bPlaces : ℝ) *
                (New.Tower.hitWeight ℚ P.M'' (P.d : 𝓞 ℚ) ν *
                  max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x) 0 -
                New.Tower.hitWeight ℚ P.M'' (P.d : 𝓞 ℚ) ν *
                  max ((D.a : ℝ) / ν - (D.a : ℝ) / D.x₁) 0) := by rw [h_hit]; ring
      rw [← hpe]
      by_cases hp_dvd : p ∣ P.q₁ D.towerExp
      · have hchi1 : chiK P.d p = 1 := P.chiK_eq_one_of_dvd hp hp_dvd
        have hlam0 : lambdaKResidueClass P.d 1 (p ^ e) = 0 := by
          simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
            Subsingleton.elim _ (1 : ZMod 1), Nat.cast_pow, map_pow, hchi1]
        rw [hlam0, zero_mul, hitWeight_rat_eq_zero_of_chiK_eq_one P.M'' P.d_mod_eight hchi1]
      · -- `p ∤ q₁`, hence `p` is unramified in `M''`.
        have hunr : ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 P.M''), Q.ramificationIdx ℤ = 1 := by
          intro Q hQ
          have : Q.IsPrime := hQ.1
          have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
          have hp_not_q₀ : ¬p ∣ P.q₀ := fun h ↦ hp_dvd (h.mul_right (towerDeg D.towerExp))
          -- `p` is unramified in `N_gal` and `M'' ≤ N_gal`, so `ramificationIdx Q ℤ = 1`.
          let _ : Algebra P.M'' (P.N_gal D.towerExp) :=
            (IntermediateField.inclusion (P.M''_le_N_gal D.towerExp)).toAlgebra
          have : IsScalarTower ℚ P.M'' (P.N_gal D.towerExp) := IsScalarTower.of_algebraMap_eq' rfl
          have : FiniteDimensional P.M'' (P.N_gal D.towerExp) :=
            FiniteDimensional.right ℚ P.M'' (P.N_gal D.towerExp)
          have : Module.Finite (𝓞 P.M'') (𝓞 (P.N_gal D.towerExp)) :=
            Module.Finite.of_restrictScalars_finite ℤ (𝓞 P.M'') (𝓞 (P.N_gal D.towerExp))
          have hunder_bot : Ideal.under (𝓞 P.M'') (⊥ : Ideal (𝓞 (P.N_gal D.towerExp))) ≤ Q := by
            intro x hx
            rw [Ideal.mem_under, Ideal.mem_bot] at hx
            have hx0 : x = 0 := RingOfIntegers.coe_injective
              ((algebraMap P.M'' (P.N_gal D.towerExp)).injective
                (show algebraMap P.M'' (P.N_gal D.towerExp) (x : P.M'') = algebraMap P.M'' _ 0 by
                  rw [map_zero]
                  exact congrArg Subtype.val hx))
            rw [hx0]
            exact Q.zero_mem
          obtain ⟨𝔓, -, h𝔓_prime, h𝔓_over⟩ :=
            Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal (𝓞 (P.N_gal D.towerExp)))
              hunder_bot
          have : 𝔓.IsPrime := h𝔓_prime
          have : 𝔓.LiesOver Q := ⟨h𝔓_over.symm⟩
          have : 𝔓.LiesOver (Ideal.span {(p : ℤ)}) := Ideal.LiesOver.trans 𝔓 Q _
          have hp𝔓 : (p : 𝓞 (P.N_gal D.towerExp)) ∈ 𝔓 := by
            have hpZ : (p : ℤ) ∈ 𝔓.under ℤ :=
              (‹𝔓.LiesOver (Ideal.span {(p : ℤ)})›.over).symm ▸ Ideal.subset_span rfl
            simpa using (Ideal.mem_under ℤ 𝔓).1 hpZ
          have : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 (P.N_gal D.towerExp))
              (Ideal.span {(p : ℤ)}) := by
            have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
              Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
            exact ⟨fun _ _ _ ↦ inferInstance⟩
          have heN : 𝔓.ramificationIdx ℤ = 1 := by
            have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(P.N_gal D.towerExp / ℚ))
              (Ideal.span {(p : ℤ)}) 𝔓
            rw [P.inertia_N_gal_eq_bot hp_dvd hp𝔓, Nat.card_unique,
              Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) 𝔓
                Gal(P.N_gal D.towerExp / ℚ)] at hc
            exact hc.symm
          have htw := Ideal.ramificationIdx_tower (R := ℤ) Q 𝔓
          rw [heN] at htw
          exact Nat.eq_one_of_mul_eq_one_right htw.symm
        rw [← New.avgOver_smul]
        let uM : (P.M'' →ₐ[ℚ] PadicAlgCl p) → ℝ := fun jM ↦
          let Q := (New.placeOfEmb jM.toRingHom).asIdeal
          if Q.inertiaDeg ℤ ∣ e then
            Real.log p *
              (1 - (New.Tower.quadChar (P.d : 𝓞 ℚ)
                (Ideal.relNorm (𝓞 ℚ) (Q ^ (e / Q.inertiaDeg ℤ))) : ℝ))
          else 0
        have hcomp : (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
            lambdaKResidueClass P.d 1 (p ^ e) *
              if (P.F_M_ofEmb D.towerExp p j ^ e) P.ν₀'' = P.ν₀'' then (1 : ℝ) else 0) =
            (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
              uM (j.comp (IntermediateField.inclusion (P.M''_le_N_gal D.towerExp)))) := by
          funext j
          dsimp only [uM]
          rw [P.F_M_ofEmb_pow_fix_iff_inertiaDeg_dvd hp_dvd j e]
          set jM := j.comp (IntermediateField.inclusion (P.M''_le_N_gal D.towerExp))
          set Q := (New.placeOfEmb jM.toRingHom).asIdeal
          by_cases hdvd : Q.inertiaDeg ℤ ∣ e
          · rw [ite_eq_left hdvd, ite_eq_left hdvd, mul_one]
            have hQ_mem := New.Tower.placeOfEmb_mem_primesOver p jM
            have : Q.IsPrime := hQ_mem.1
            have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ_mem.2
            have hQ_ne : Q ≠ ⊥ := (New.placeOfEmb jM.toRingHom).ne_bot
            have hpow_ne : Q ^ (e / Q.inertiaDeg ℤ) ≠ ⊥ := pow_ne_zero _ hQ_ne
            rw [quadChar_relNorm_rat_eq_chiK P.d_mod_eight hpow_ne, map_pow,
              ← Ideal.pow_inertiaDeg p Q, ← pow_mul, Nat.mul_div_cancel' hdvd]
            simp only [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
              Subsingleton.elim _ (1 : ZMod 1), Set.mem_ofPred_eq, ite_true,
              ArithmeticFunction.vonMangoldt_apply_pow he.ne',
              ArithmeticFunction.vonMangoldt_apply_prime hp]
          · rw [ite_eq_right hdvd, ite_eq_right hdvd, mul_zero]
        rw [hcomp, New.avgOver_comp_restrict (P.M''_le_N_gal D.towerExp) uM,
          New.Tower.avgOver_hit_eq_hitWeight ℚ P.M'' (P.d : 𝓞 ℚ) p he hunr]
  · have h_lhs : ∑ τ ∈ D.aPlaces, D.primePowPartnerTerm D.a τ ν = 0 :=
      Finset.sum_eq_zero fun τ _ ↦ by unfold primePowPartnerTerm; rw [dite_eq_right hν]
    have hΛ : ArithmeticFunction.vonMangoldt ν = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hν
    have hcross : New.Tower.crossWeight ℚ (P.d : 𝓞 ℚ) ν = 0 := by
      rw [crossWeight_rat_eq_lambdaKResidueClass P.d_mod_eight ν]
      simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, hΛ]
    have hhit : New.Tower.hitWeight ℚ P.M'' (P.d : 𝓞 ℚ) ν = 0 :=
      hitWeight_eq_zero_of_not_isPrimePow ℚ P.M'' (P.d : 𝓞 ℚ) hν
    rw [h_lhs, New.Tower.averagedPrimeSumTerm, hcross, hhit]
    simp

/-- The key identity for `D.totalRemainder`:
`∑_{τ ∈ Φ_a} (D.primeSum a τ - D.mainPrimeSum) =
  a * (#Φ_b * ((Rhit x - Rhit x₁) / [M'' : ℚ]) + #Φ_a * Roff x₁)`. -/
lemma totalRemainder_eq :
    D.totalRemainder =
      D.a * (#D.bPlaces *
          ((New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x - New.Tower.Rhit ℚ P.M'' (P.d : 𝓞 ℚ) D.x₁) /
            P.degM'') +
        #D.aPlaces * New.Tower.Roff ℚ (P.d : 𝓞 ℚ) D.x₁) := by
  have hA : (0 : ℝ) < D.a := HasLogBound.pos D
  have hx : 0 < D.x := exp_pos D.logX
  have hx₁ : 0 < D.x₁ := exp_pos D.logX₁
  have hNx : ⌊D.x⌋₊ ≤ D.a := Nat.floor_le_of_le D.le_of_hasLogBound
  have hNx₁ : ⌊D.x₁⌋₊ ≤ D.a := Nat.floor_le_of_le D.le_of_hasLogBound
  have ha : 0 < D.placeFibres.aPlaces.card := by
    rw [placeFibres_aPlaces, D.card_aPlaces]
    exact NeZero.pos _
  have hdeg : Fintype.card (P.M'' →ₐ[ℚ] ℂ) = Module.finrank ℚ P.M'' := by
    simp
  have hsum : ∑ τ ∈ D.placeFibres.aPlaces, D.primeSum D.a τ =
      ∑ ν ∈ Finset.Icc 1 D.a,
        New.Tower.averagedPrimeSumTerm D.placeFibres ℚ P.M'' (P.d : 𝓞 ℚ) D.a D.x D.x₁ ν := by
    rw [placeFibres_aPlaces]
    simp only [primeSum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ ↦ D.sum_aPlaces_primePowPartnerTerm ν
  have hkey := New.Tower.key_identity_tower_of_sum D.placeFibres ℚ P.M'' (P.d : 𝓞 ℚ)
    hA hx hx₁ hNx hNx₁ ha hdeg (D.primeSum D.a) hsum
  simpa only [totalRemainder, placeFibres_aPlaces, placeFibres_bPlaces, mainPrimeSum_eq_towerMainPrimeSum,
    Parameters.degM''] using hkey

/-- For `0 ≤ y ≤ a = D.a`, `n ≥ 1` and a place `σ` (an element of `D.Φ`) of weight
`κ(σ) = D.weight σ`, the term `Λ_K(n) (y / n - κ(σ))₊` is at most `2 y Λ(n) / n` for `n` up to the
cut-off `x₁ = D.x₁`, and at most `0` for `n > x₁` because `κ(σ) ≥ a / x₁`. -/
lemma lambdaKResidueClass_mul_posPart_le_ite {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (σ : D.Φ) {n : ℕ}
    (hn : 0 < n) :
    lambdaKResidueClass P.d 1 n * (y / n - D.weight σ : ℝ)⁺ ≤
      if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  split_ifs with h_mem
  · have h_part : (y / n - D.weight σ : ℝ)⁺ ≤ y / n :=
      sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    calc _ ≤ 2 * ArithmeticFunction.vonMangoldt n * (y / n) :=
          mul_le_mul (lambdaKResidueClass_le_two_mul_vonMangoldt n) h_part (posPart_nonneg _)
            (by positivity)
      _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by ring
  · have hxn : D.x₁ ≤ n := (Nat.lt_of_floor_lt (by simpa [hn] using h_mem)).le
    have h_le : y / n ≤ D.weight σ :=
      calc y / n ≤ D.a / D.x₁ := by gcongr
        _ ≤ D.weight σ := (D.weight_mem_Icc σ).1
    rw [posPart_eq_zero.2 (sub_nonpos.2 h_le), mul_zero]

/-- For `0 ≤ y ≤ a = D.a` and every place `τ`, each averaged prime-power term is bounded by
`2 y Λ(n) / n` for `n ≤ x₁` and `0` otherwise. -/
lemma primePowPartnerTerm_le_ite {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) {n : ℕ}
    (hn : 0 < n) :
    D.primePowPartnerTerm y τ n ≤
      if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  unfold primePowPartnerTerm
  split_ifs with hpp hmem
  · set p := n.minFac
    have _ : Fact p.Prime := ⟨Nat.minFac_prime hpp.ne_one⟩
    set e := n.factorization p
    rw [← New.avgOver_smul]
    calc New.avgOver (P.N_gal D.towerExp) (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
            lambdaKResidueClass P.d 1 n *
              (y / n - D.weight (P.partnerOfEmb D.towerExp p e j τ) : ℝ)⁺)
        ≤ New.avgOver (P.N_gal D.towerExp)
            (fun _ : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
              2 * y * (ArithmeticFunction.vonMangoldt n / n)) := by
          refine New.avgOver_mono fun j ↦ ?_
          simpa [hmem] using
            D.lambdaKResidueClass_mul_posPart_le_ite hy hya (P.partnerOfEmb D.towerExp p e j τ) hn
      _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := New.avgOver_const _ _
  · set p := n.minFac
    have _ : Fact p.Prime := ⟨Nat.minFac_prime hpp.ne_one⟩
    set e := n.factorization p
    rw [← New.avgOver_smul]
    calc New.avgOver (P.N_gal D.towerExp) (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
            lambdaKResidueClass P.d 1 n *
              (y / n - D.weight (P.partnerOfEmb D.towerExp p e j τ) : ℝ)⁺)
        ≤ New.avgOver (P.N_gal D.towerExp)
            (fun _ : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦ (0 : ℝ)) := by
          refine New.avgOver_mono fun j ↦ ?_
          simpa [hmem] using
            D.lambdaKResidueClass_mul_posPart_le_ite hy hya (P.partnerOfEmb D.towerExp p e j τ) hn
      _ = 0 := New.avgOver_const _ _
  · exact mul_nonneg (mul_nonneg zero_le_two hy)
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
  · exact le_rfl

/-- For `0 ≤ y ≤ a = D.a` and every place `τ` the averaged prime sum `D.primeSum y τ` is at most
`4 y log x₁`, as only `n ≤ x₁` count. -/
lemma primeSum_le {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ≤ 4 * y * D.logX₁ := by
  have h_log : log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (log_le_iff_le_exp (mod_cast Nat.floor_pos.2 (D.le_of_hasLogBound : 1 ≤ D.x₁))).2
      (Nat.floor_le (exp_nonneg _))
  calc D.primeSum y τ
      ≤ ∑ n ∈ Icc 1 D.a,
          if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 :=
        sum_le_sum fun n hn ↦ D.primePowPartnerTerm_le_ite hy hya τ (mem_Icc.1 hn).1
    _ ≤ ∑ n ∈ Ioc 0 ⌊D.x₁⌋₊, 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by
        rw [sum_ite_mem]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ ↦ by positivity
    _ ≤ 2 * y * (2 * D.logX₁) := by grw [← mul_sum, sum_vonMangoldt_div_le, h_log]
    _ = 4 * y * D.logX₁ := by ring

/-- For `0 ≤ y ≤ a` and every place `τ` the averaged prime sum `D.primeSum y τ` lies between `0`
and `y log b`. -/
lemma primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ∈ Set.Icc 0 (y * D.logB) := by
  have h_scale : 4 * D.logX₁ ≤ D.logB := D.le_of_hasLogBound
  refine ⟨sum_nonneg fun n _ ↦ ?_, ?_⟩
  · unfold primePowPartnerTerm
    split_ifs with hpp
    · set p := n.minFac
      have _ : Fact p.Prime := ⟨Nat.minFac_prime hpp.ne_one⟩
      refine mul_nonneg (lambdaKResidueClass_nonneg P.d 1 n) ?_
      calc (0 : ℝ) = New.avgOver (P.N_gal D.towerExp)
            (fun _ : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦ (0 : ℝ)) :=
            (New.avgOver_const (P.N_gal D.towerExp) (0 : ℝ)).symm
        _ ≤ _ := New.avgOver_mono fun _ ↦ posPart_nonneg _
    · exact le_rfl
  · grw [D.primeSum_le hy hya, ← h_scale]
    linarith

/-- For an integer `y ≤ a` the quantity `s_∞(y) = D.jetSize y = log y! + y log (M / Ω)` satisfies
`20 y log b ≤ s_∞(y) ≤ 25 y log b`. -/
lemma jetSize_mem_Icc {y : ℕ} (hya : y ≤ D.a) :
    D.jetSize y ∈ Set.Icc (20 * y * D.logB) (25 * y * D.logB) := by
  have h_fact : log y.factorial ≤ y * (2 * D.logB) := by
    have ha : (D.a : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
    calc log y.factorial ≤ log ((D.b ^ 2) ^ y) := by
          gcongr
          grw [Nat.factorial_le_pow, Nat.cast_pow, hya, ha]
      _ = y * (2 * D.logB) := by simp
  obtain ⟨h_log_lower, h_log_upper⟩ :
      log (D.M / P.bigOmega D.towerExp) ∈ Set.Icc (20 * D.logB) (23 * D.logB) :=
    D.log_M_div_bigOmega_mem_Icc
  have h_lower : y * (20 * D.logB) ≤ y * log (D.M / P.bigOmega D.towerExp) := by gcongr
  have h_upper : y * log (D.M / P.bigOmega D.towerExp) ≤ y * (23 * D.logB) := by gcongr
  rw [jetSize]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

/-- For a place `τ` of weight `y = D.weight τ`, the difference `s_∞(y) - s_fin(y, τ)` lies between
`y log b` and `25 y log b`. -/
lemma jetSize_sub_primeSum_mem_Icc (τ : D.Φ) :
    D.jetSize (D.weight τ) - D.primeSum (D.weight τ) τ ∈
      Set.Icc (D.weight τ * D.logB) (25 * D.weight τ * D.logB) := by
  have hκa : (D.weight τ : ℝ) ≤ D.a := D.le_of_hasLogBound
  obtain ⟨h_jet_lower, h_jet_upper⟩ : D.jetSize (D.weight τ) ∈
      Set.Icc (20 * D.weight τ * D.logB) (25 * D.weight τ * D.logB) :=
    D.jetSize_mem_Icc (mod_cast hκa)
  obtain ⟨h_prime_lower, h_prime_upper⟩ :
      D.primeSum (D.weight τ) τ ∈ Set.Icc 0 (D.weight τ * D.logB) :=
    D.primeSum_mem_Icc (Nat.cast_nonneg _) hκa τ
  constructor <;> linarith

/-- The direction amount `D.directionAmount = ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all `f`
places with weights `κ`, lies between `b #Φ_a` and `25 f b log b`. -/
lemma directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc (D.b * #D.aPlaces) (25 * D.f * D.b * D.logB) := by
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  constructor
  · calc D.b * #D.aPlaces ≤ D.b * (#D.bPlaces * D.logB) := by
          grw [card_aPlaces, D.towerDeg_le_card_bPlaces_mul]
      _ = ∑ τ ∈ D.bPlaces, D.weight τ * D.logB := by
        simp +contextual [D.weight_eq, ← D.exp_logB, mul_left_comm]
      _ ≤ ∑ τ : D.Φ, D.weight τ * D.logB := sum_le_univ_sum_of_nonneg fun τ ↦ by positivity
      _ ≤ D.directionAmount := sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).1
  · calc D.directionAmount ≤ ∑ τ : D.Φ, 25 * D.weight τ * D.logB :=
          sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).2
      _ ≤ ∑ _τ : D.Φ, 25 * D.b * D.logB := by
          gcongr with τ
          exact D.weight_le_b τ
      _ = 25 * D.f * D.b * D.logB := by simp [mul_assoc, mul_left_comm]

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` is at least `x⁴ f a`. -/
lemma le_mainAmount : D.x ^ 4 * D.f * D.a ≤ D.mainAmount := by
  calc D.x ^ 4 * D.f * D.a ≤ D.m * D.k * (D.b * towerDeg D.towerExp) := D.le_of_hasLogBound
    _ ≤ D.mainAmount := by grw [mainAmount, ← D.card_aPlaces, D.directionAmount_mem_Icc.1]

/-- The main amount `D.mainAmount` is nonnegative. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := le_trans (by positivity) D.le_mainAmount

end Data

end New.General

end
