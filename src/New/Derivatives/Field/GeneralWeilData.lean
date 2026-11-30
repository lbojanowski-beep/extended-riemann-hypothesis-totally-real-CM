module

import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.RamificationInertia.Basic
public import New.Derivatives.Field.GeneralPrimeDecomposition
public import Lib.Adelic.Adeles.LocalFactors
public import Lib.Weil.Construction.FiniteMultiplier
public import Lib.ClassField.Global.CMSplittingCharacters -- shake: keep (needed public by an exposed definition)
import Lib.ClassField.Grunwald
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.General.NumberTheory.FrobeniusOrbits

/-!
# Weil data of the CM field `E = K · M'(ζ_{q₁})` and the number `s₀`

Let `K = ℚ(√-d) ⊆ ℂ` and `E = P.E s = K · M'(ζ_{q₁})`, with `ζ` a primitive root of unity of order
`q₁`; `star` is complex conjugation on `E`. This file describes the places of `E` above a completely
split prime `p` and builds the unconditional Weil data of `E` from the local idele generator
`P.diffKIdele s` of `𝔇(E/K)`. From the idele `α = P.α s` it
defines `s₀ = P.vacuumRoot s`, a root of `(chiFin α)⁻¹`, and proves `‖σ s₀‖ ^ 2 = rd_E / √d`.
-/

@[expose] public section

noncomputable section

namespace New.General.Parameters
open New

/-!
## Places above a completely split prime
-/

section SplitPrimes

open NumberField IsDedekindDomain HeightOneSpectrum Ideal

variable {P : Parameters} {s p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- If `p` splits completely in `E`, every finite place `w` of `E` above `p` has absolute norm
`w.q = p`. -/
lemma q_eq_of_isSplitCompletely {w : FinPlace (P.E s)}
    (hp_split : IsSplitCompletely (P.E s) p) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    w.q = p :=
  (hp_split w hp_mem).1

omit hp in
/-- If `p` splits completely in `E`, `w` lies above `p`, and `a * star a = p * c` with `p.Coprime c`,
then `w` contains exactly one of `a` and `star a`. -/
lemma star_mem_iff_notMem {w : FinPlace (P.E s)} (hp_split : IsSplitCompletely (P.E s) p)
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    star a ∈ w.asIdeal ↔ a ∉ w.asIdeal := by
  have norm_mem : a * star a ∈ w.asIdeal := by simpa [h_norm] using mul_mem_right _ _ hp_mem
  refine ⟨fun h_star h_mem ↦ ?_, (w.isPrime.mem_or_mem norm_mem).resolve_left⟩
  have h_sq : (p * c : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2 := by
    simpa [← h_norm, sq] using mul_mem_mul h_mem h_star
  rcases w.isPrime.mem_pow_mul _ h_sq with hp_sq | hc_mem
  · exact (hp_split w hp_mem).2 hp_sq
  · exact w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem hc_mem

/-- If `p` splits completely in `E`, `w ∣ p`, and `a * star a = p * c` with `p.Coprime c`, then
any `w` dividing `a` has `w.intValuation a = exp (-1)`. -/
lemma intValuation_eq_of_mul_star {w : FinPlace (P.E s)} (hp_split : IsSplitCompletely (P.E s) p)
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) (ha_mem : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by
  have val_star : w.intValuation (star a) = 1 := by
    rwa [intValuation_eq_one_iff, star_mem_iff_notMem hp_split hp_mem h_norm h_coprime, not_not]
  have val_c : w.intValuation c = 1 :=
    intValuation_eq_one_iff.2 (w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem)
  have hmult : multiplicity w.asIdeal (span {(p : 𝓞 (P.E s))}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using hp_mem) (by simpa using (hp_split w hp_mem).2)
  calc w.intValuation a = w.intValuation (a * star a) := by simp [val_star]
    _ = w.intValuation p := by simp [h_norm, val_c]
    _ = WithZero.exp (-1) := by simp [intValuation_eq_exp_neg_multiplicity, hp.out.ne_zero, hmult]

/-- If `p` splits completely in `E` and `a * star a = p * c` with `p.Coprime c`, then the infinite
places `P.Φ s` are in bijection with the finite places above `p` that contain `a`. -/
lemma nonempty_infinitePlace_equiv_finPlace (hp_split : IsSplitCompletely (P.E s) p) {a : 𝓞 (P.E s)}
    {c : ℕ} (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    Nonempty
      (P.Φ s ≃ {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal}) := by
  classical
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_prime : pZ.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)
  have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal (by simp [pZ, hp.out.ne_zero])
  have hpZ_ne : pZ ≠ ⊥ := by simp [pZ, hp.out.ne_zero]
  have hmap_ne : pZ.map (algebraMap ℤ (𝓞 (P.E s))) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hpZ_ne
  let _ : Fintype (pZ.primesOver (𝓞 (P.E s))) := Fintype.ofFinite _
  have h_sum := Ideal.sum_ramification_inertia_eq_finrank pZ (𝓞 (P.E s))
  have h_each (q : pZ.primesOver (𝓞 (P.E s))) :
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = 1 := by
    have hq_prime : q.1.IsPrime := q.2.1
    have hq_over : q.1.LiesOver pZ := q.2.2
    have hq_mem : (p : 𝓞 (P.E s)) ∈ q.1 := by
      have : (p : ℤ) ∈ pZ := Ideal.mem_span_singleton_self _
      simpa [hq_over.over] using this
    have hq_ne : q.1 ≠ ⊥ := fun hb ↦ by
      rw [hb, Ideal.mem_bot] at hq_mem
      exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hq_mem
    let w : FinPlace (P.E s) := ⟨q.1, hq_prime, hq_ne⟩
    have hq_w : w.q = p := (hp_split w hq_mem).1
    have hf1 : q.1.inertiaDeg ℤ = 1 := by
      have hpow : w.q = p ^ q.1.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hq_mem
      rw [hq_w] at hpow
      exact (Nat.pow_right_injective hp.out.one_lt (by simpa using hpow)).symm
    have he1 : q.1.ramificationIdx ℤ = 1 := by
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pZ q.1 hmap_ne]
      refine multiplicity_eq_of_dvd_of_not_dvd ?_ ?_
      · rw [pow_one, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
        exact hq_over.over.le
      · rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
        simpa [pZ] using (hp_split w hq_mem).2
    rw [he1, hf1, mul_one]
  have h_card_primes : Fintype.card (pZ.primesOver (𝓞 (P.E s))) = 2 * Fintype.card (P.Φ s) := by
    have h1 : Fintype.card (pZ.primesOver (𝓞 (P.E s))) = Module.finrank ℤ (𝓞 (P.E s)) := by
      simpa [h_each] using h_sum
    rw [h1, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace]
  let ePrimes : pZ.primesOver (𝓞 (P.E s)) ≃ {w : FinPlace (P.E s) // (p : 𝓞 (P.E s)) ∈ w.asIdeal} :=
    { toFun := fun ⟨Q, hQp, hQover⟩ ↦
        have hpQ : (p : 𝓞 (P.E s)) ∈ Q := by
          have : (p : ℤ) ∈ pZ := Ideal.mem_span_singleton_self _
          simpa [hQover.over] using this
        have hQne : Q ≠ ⊥ := fun hb ↦ by
          rw [hb, Ideal.mem_bot] at hpQ
          exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hpQ
        ⟨⟨Q, hQp, hQne⟩, hpQ⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w.asIdeal, w.isPrime, ⟨hpZ_max.eq_of_le
        (Ideal.IsPrime.under ℤ w.asIdeal).ne_top (by rw [Ideal.span_singleton_le_iff_mem]; exact hw)⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (HeightOneSpectrum.ext rfl) }
  let _ : Fintype {w : FinPlace (P.E s) // (p : 𝓞 (P.E s)) ∈ w.asIdeal} :=
    Fintype.ofEquiv _ ePrimes
  let _ : Fintype {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal} :=
    Fintype.ofEquiv
      {x : {w : FinPlace (P.E s) // (p : 𝓞 (P.E s)) ∈ w.asIdeal} // a ∈ x.1.asIdeal}
      { toFun := fun ⟨⟨w, hw⟩, ha⟩ ↦ ⟨w, ha, hw⟩
        invFun := fun ⟨w, ha, hw⟩ ↦ ⟨⟨w, hw⟩, ha⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let eSplit :
      {w : FinPlace (P.E s) // (p : 𝓞 (P.E s)) ∈ w.asIdeal} ≃
        {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal} ⊕
        {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal} :=
    { toFun := fun ⟨w, hw⟩ ↦
        if ha : a ∈ w.asIdeal then Sum.inl ⟨w, ha, hw⟩
        else Sum.inr ⟨star w, by
          rw [mem_star_place]
          exact (star_mem_iff_notMem hp_split hw h_norm h_coprime).2 ha,
          by simpa [mem_star_place] using hw⟩
      invFun := Sum.elim (fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩)
        (fun ⟨w, _, hw⟩ ↦ ⟨star w, by simpa [mem_star_place] using hw⟩)
      left_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only
        split_ifs with ha
        · rfl
        · simp
      right_inv := by
        rintro (⟨w, ha, hw⟩ | ⟨w, ha, hw⟩)
        · simp [ha]
        · have hnot : a ∉ (star w).asIdeal := by
            rw [mem_star_place, star_mem_iff_notMem hp_split hw h_norm h_coprime, not_not]
            exact ha
          simp [hnot] }
  have hcard_eq : Fintype.card (P.Φ s) =
      Fintype.card {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal} := by
    have h1 := Fintype.card_congr (ePrimes.trans eSplit)
    rw [h_card_primes, Fintype.card_sum, ← two_mul] at h1
    omega
  exact ⟨Fintype.equivOfCardEq hcard_eq⟩

end SplitPrimes

end New.General.Parameters

/-!
## The idele `α` and the unconditional Weil data of `E`
-/

section WeilDataOfE

open Ideal NumberField RingOfIntegers Polynomial IsDedekindDomain.HeightOneSpectrum NeZero Nat

namespace New.General
open New

/-- The multiplicative map `E → 𝔸f E` that puts `x` at the places of `S` and `1` at the other
places. With `e` the idempotent of `S` it is `x ↦ e x + (1 - e)`. -/
noncomputable def diagonalAtPlaces {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) :
    E →* 𝔸f E where
  toFun x := idem S * algebraMap E (𝔸f E) x + (1 - idem S)
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul]
    linear_combination
      -(algebraMap E (𝔸f E) x - 1) * (algebraMap E (𝔸f E) y - 1) * idem_mul_self S

@[simp]
lemma diagonalAtPlaces_eq {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x : E) :
    diagonalAtPlaces S x = idem S * algebraMap E (𝔸f E) x + (1 - idem S) := rfl

open scoped Classical in
/-- The component of `diagonalAtPlaces S x` at `w` is `x` if `w ∈ S` and `1` otherwise. -/
lemma diagonalAtPlaces_apply {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x : E)
    (w : FinPlace E) :
    diagonalAtPlaces S x w = if w ∈ S then algebraMap E (𝔸f E) x w else 1 := by
  by_cases hw : w ∈ S <;> simp [hw]

end New.General

namespace New.General.Parameters
open New

variable {P : Parameters} {s : ℕ}

/-- For every injective ring endomorphism `f` of `𝓞 (P.E s)` and every finite place `w` of
`E = P.E s`, the elements `f (P.relDifferentGen s)` and `P.relDifferentGen s` have the same `w`-adic
valuation. -/
lemma valuation_map_relDifferentGen (f : 𝓞 (P.E s) →+* 𝓞 (P.E s)) (hf : Function.Injective f)
    (w : FinPlace (P.E s)) :
    w.valuation (P.E s) (f (P.relDifferentGen s)).val =
      w.valuation (P.E s) (P.relDifferentGen s).val := by
  have h_map : f (P.relDifferentGen s) =
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (f (P.zetaInt s)) := by
    simp [← eval_map_apply, ← derivative_map]
  have h_span : span {f (P.relDifferentGen s)} = span {P.relDifferentGen s} := by
    rw [h_map, span_eval_derivative_cyclotomic_eq (isPrimitiveRoot_zetaInt.map_of_injective hf)]
  simp only [coe_eq_algebraMap, valuation_of_algebraMap, intValuation_def, ← span_singleton_eq_bot,
    h_span]

/-- `relDifferentGen` has the same valuation at a finite place `w` and at its conjugate `w̄`. -/
lemma valuation_star_relDifferentGen (w : FinPlace (P.E s)) :
    (star w).valuation (P.E s) (P.relDifferentGen s).val =
      w.valuation (P.E s) (P.relDifferentGen s).val := by
  rw [← valuation_map_relDifferentGen (starRingEnd _) star_injective (star w)]
  exact valuation_star w _

/-- A finite place that divides `relDifferentGen` divides `betaKInE = (1 + √-d) / 2` or its
conjugate. -/
lemma betaKInE_mem_or_star_mem {w : FinPlace (P.E s)} (h_mem : P.relDifferentGen s ∈ w.asIdeal) :
    P.betaKInE s ∈ w.asIdeal ∨ star (P.betaKInE s) ∈ w.asIdeal := by
  have h_q₁_dvd : P.q₁ s ∣ ((P.d + 1) / 4) ^ P.q₁ s := by
    have h_ne : (P.d + 1) / 4 ≠ 0 := by grind [P.sixty_four_lt_d]
    refine (Nat.dvd_pow_self_iff (NeZero.ne _) h_ne).2 fun q hq ↦ ?_
    obtain ⟨hq_prime, hq_dvd, -⟩ := mem_primeFactors.1 hq
    exact hq_prime.mem_primeFactors (P.dvd_d_add_one_div_four_of_dvd_q₁ hq_prime hq_dvd) h_ne
  have h_dvd : P.relDifferentGen s ∣ (P.betaKInE s * star (P.betaKInE s)) ^ P.q₁ s := by
    rw [star_betaKInE, betaKInE_mul_one_sub, ← cast_pow]
    exact relDifferentGen_dvd_q₁.trans (cast_dvd_cast h_q₁_dvd)
  exact w.isPrime.mem_or_mem (w.isPrime.mem_of_pow_mem _ (mem_of_dvd _ h_dvd h_mem))

/-- Every finite place `w` of `E` dividing `𝔇(E/K)` contains either `β_K` or `β̄_K`
(unconditional). -/
lemma betaKInE_mem_or_star_mem_of_dvd_differentIdeal_K_E {w : FinPlace (P.E s)}
    (hw : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ w.asIdeal) :
    P.betaKInE s ∈ w.asIdeal ∨ star (P.betaKInE s) ∈ w.asIdeal := by
  have h_mem : ((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ w.asIdeal :=
    hw P.n₀_mul_q₁_mem_differentIdeal_K_E
  have h_dvd_pow : P.n₀ * P.q₁ s ∣ ((P.d + 1) / 4) ^ (P.n₀ * P.q₁ s) := by
    have h_ne : (P.d + 1) / 4 ≠ 0 := by grind [P.sixty_four_lt_d]
    have h_nq_ne : P.n₀ * P.q₁ s ≠ 0 := mul_ne_zero (NeZero.ne P.n₀) (NeZero.ne (P.q₁ s))
    refine (Nat.dvd_pow_self_iff h_nq_ne h_ne).2 fun q hq ↦ ?_
    obtain ⟨hq_prime, hq_dvd, -⟩ := mem_primeFactors.1 hq
    have hq_q₁ : q ∣ P.q₁ s := by
      rcases hq_prime.dvd_mul.1 hq_dvd with h_n₀ | h_q₁
      · exact (P.toFieldData.dvd_q₀_of_dvd_n₀ hq_prime h_n₀).mul_right (towerDeg s)
      · exact h_q₁
    exact hq_prime.mem_primeFactors (P.dvd_d_add_one_div_four_of_dvd_q₁ hq_prime hq_q₁) h_ne
  have h_dvd : ((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∣
      (P.betaKInE s * star (P.betaKInE s)) ^ (P.n₀ * P.q₁ s) := by
    rw [star_betaKInE, betaKInE_mul_one_sub, ← cast_pow]
    exact cast_dvd_cast h_dvd_pow
  exact w.isPrime.mem_or_mem (w.isPrime.mem_of_pow_mem _ (mem_of_dvd _ h_dvd h_mem))

/-- The relative different `𝔇(E/K)` has equal multiplicities at `w` and `star w`
(unconditional). -/
lemma multiplicity_star_differentIdeal_K_E (w : FinPlace (P.E s)) :
    multiplicity (star w).asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) =
      multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) := by
  have htower : differentIdeal ℤ (𝓞 (P.E s)) =
      differentIdeal (𝓞 P.K) (𝓞 (P.E s)) * span {P.sqrtNegDInE s} := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.K),
      map_differentIdeal_eq_span_sqrtNegDInE]
  have h_sq_ne : P.sqrtNegDInE s ≠ 0 := by
    intro h0
    have := P.sqrtNegDInE_sq (s := s)
    rw [h0, zero_pow two_ne_zero] at this
    exact (Nat.cast_ne_zero.2 P.d_prime.ne_zero) (neg_eq_zero.1 this.symm)
  have h_sq_mult : multiplicity (star w).asIdeal (span {P.sqrtNegDInE s}) =
      multiplicity w.asIdeal (span {P.sqrtNegDInE s}) := by
    have hval : (star w).intValuation (P.sqrtNegDInE s) = w.intValuation (P.sqrtNegDInE s) := by
      have h1 : (star w).valuation (P.E s) (P.sqrtNegDInE s).val =
          w.valuation (P.E s) (P.sqrtNegDInE s).val := by
        have h2 := valuation_star w (P.sqrtNegDInE s).val
        rw [← coe_star_ringOfIntegers, star_sqrtNegDInE] at h2
        change (star w).valuation (P.E s) (-(P.sqrtNegDInE s).val) = _ at h2
        rw [Valuation.map_neg] at h2
        exact h2
      simpa only [coe_eq_algebraMap, valuation_of_algebraMap] using h1
    rw [intValuation_eq_exp_neg_multiplicity _ h_sq_ne,
      intValuation_eq_exp_neg_multiplicity _ h_sq_ne] at hval
    have h_eq := WithZero.exp_injective hval
    omega
  have h_tot := New.multiplicity_star_differentIdeal w
  have hfin_w : FiniteMultiplicity w.asIdeal
      (differentIdeal (𝓞 P.K) (𝓞 (P.E s)) * span {P.sqrtNegDInE s}) :=
    Ideal.finiteMultiplicity w.isPrime.ne_top (htower ▸ differentIdeal_ne_bot)
  have hfin_sw : FiniteMultiplicity (star w).asIdeal
      (differentIdeal (𝓞 P.K) (𝓞 (P.E s)) * span {P.sqrtNegDInE s}) :=
    Ideal.finiteMultiplicity (star w).isPrime.ne_top (htower ▸ differentIdeal_ne_bot)
  rw [htower, multiplicity_mul (star w).prime hfin_sw, multiplicity_mul w.prime hfin_w,
    h_sq_mult] at h_tot
  exact add_right_cancel h_tot

/-- Chosen finite idele generator `t` of `𝔇(E/K)` with `v_w(t) = exp (-mult_w(𝔇(E/K)))`. -/
def diffKIdele (P : Parameters) (s : ℕ) : (𝔸f (P.E s))ˣ :=
  (exists_idele_v_eq_exp_neg_multiplicity
    (differentIdeal_ne_bot (A := 𝓞 P.K) (B := 𝓞 (P.E s)))).choose

/-- At every finite place `w`, `v_w(diffKIdele) = exp (-mult_w(𝔇(E/K)))`. -/
lemma v_diffKIdele_apply (w : FinPlace (P.E s)) :
    Valued.v ((P.diffKIdele s).val w) =
      WithZero.exp (-(multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ)) :=
  (exists_idele_v_eq_exp_neg_multiplicity
    (differentIdeal_ne_bot (A := 𝓞 P.K) (B := 𝓞 (P.E s)))).choose_spec.1 w

/-- At every finite place `w`, `v_w(diffKIdele⁻¹) = exp (+mult_w(𝔇(E/K)))`. -/
lemma v_inv_diffKIdele_apply (w : FinPlace (P.E s)) :
    Valued.v ((P.diffKIdele s)⁻¹.val w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ) := by
  have hmul : Valued.v ((P.diffKIdele s).val w) * Valued.v ((P.diffKIdele s)⁻¹.val w) = 1 := by
    rw [← map_mul, ← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel]
    exact map_one _
  rw [v_diffKIdele_apply] at hmul
  have hinv : WithZero.exp (-(multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ)) *
      WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ) = 1 := by
    rw [← WithZero.exp_add]; simp
  exact mul_left_cancel₀ WithZero.exp_ne_zero (hmul.trans hinv.symm)

open scoped Classical in
/-- Unconditional Weil idele `alphaLocal`:
its component is `(diffKIdele)⁻¹` (local valuation `exp (+mult_w(𝔇(E/K)))`) at places dividing
`betaKInE`, and `1` elsewhere. -/
noncomputable def alphaLocal (P : Parameters) (s : ℕ) : (𝔸f (P.E s))ˣ :=
  let S : Set (FinPlace (P.E s)) := {w | P.betaKInE s ∈ w.asIdeal}
  Units.mk
    (idem S * (P.diffKIdele s)⁻¹.val + (1 - idem S))
    (idem S * (P.diffKIdele s).val + (1 - idem S))
    (by
      have hmul : (P.diffKIdele s)⁻¹.val * (P.diffKIdele s).val = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc (idem S * (P.diffKIdele s)⁻¹.val + (1 - idem S)) *
            (idem S * (P.diffKIdele s).val + (1 - idem S))
          = (idem S * idem S) * ((P.diffKIdele s)⁻¹.val * (P.diffKIdele s).val) +
            (idem S - idem S * idem S) * ((P.diffKIdele s)⁻¹.val + (P.diffKIdele s).val) +
            (1 - 2 * idem S + idem S * idem S) := by ring
        _ = 1 := by rw [idem_mul_self, hmul]; ring)
    (by
      have hmul : (P.diffKIdele s).val * (P.diffKIdele s)⁻¹.val = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (idem S * (P.diffKIdele s).val + (1 - idem S)) *
            (idem S * (P.diffKIdele s)⁻¹.val + (1 - idem S))
          = (idem S * idem S) * ((P.diffKIdele s).val * (P.diffKIdele s)⁻¹.val) +
            (idem S - idem S * idem S) * ((P.diffKIdele s).val + (P.diffKIdele s)⁻¹.val) +
            (1 - 2 * idem S + idem S * idem S) := by ring
        _ = 1 := by rw [idem_mul_self, hmul]; ring)

/-- The finite idele `α` of the Weil data of `E`: `P.alphaLocal s`. -/
abbrev α (P : Parameters) (s : ℕ) : (𝔸f (P.E s))ˣ := P.alphaLocal s

open scoped Classical in
lemma alphaLocal_apply (w : FinPlace (P.E s)) :
    (P.alphaLocal s).val w =
      if P.betaKInE s ∈ w.asIdeal then (P.diffKIdele s)⁻¹.val w else 1 := by
  by_cases hw : P.betaKInE s ∈ w.asIdeal <;> simp [alphaLocal, hw]

open scoped Classical in
/-- At each finite place `w` of `E`, the component of `α` is `(diffKIdele)⁻¹` if `betaKInE ∈ w`,
and `1` otherwise. -/
lemma alpha_apply (w : FinPlace (P.E s)) :
    (P.α s).val w =
      if P.betaKInE s ∈ w.asIdeal then (P.diffKIdele s)⁻¹.val w else 1 :=
  alphaLocal_apply w

open scoped Classical in
lemma inv_alphaLocal_apply (w : FinPlace (P.E s)) :
    (P.alphaLocal s)⁻¹.val w =
      if P.betaKInE s ∈ w.asIdeal then (P.diffKIdele s).val w else 1 := by
  by_cases hw : P.betaKInE s ∈ w.asIdeal <;> simp [alphaLocal, hw]

open scoped Classical in
/-- At each finite place `w` of `E`, the component of `α⁻¹` is `diffKIdele` if `betaKInE ∈ w`,
and `1` otherwise. -/
lemma inv_alpha_apply (w : FinPlace (P.E s)) :
    (P.α s)⁻¹.val w =
      if P.betaKInE s ∈ w.asIdeal then (P.diffKIdele s).val w else 1 :=
  inv_alphaLocal_apply w

open scoped Classical in
lemma v_alphaLocal_apply (w : FinPlace (P.E s)) :
    Valued.v ((P.alphaLocal s).val w) =
      if P.betaKInE s ∈ w.asIdeal then
        WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ)
      else 1 := by
  rw [alphaLocal_apply]
  split_ifs
  · exact v_inv_diffKIdele_apply w
  · exact map_one _

open scoped Classical in
/-- The valuation of `α` at `w` is `exp (+mult_w(𝔇(E/K)))` if `w` divides `betaKInE`, and `1`
otherwise. -/
lemma v_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v ((P.α s).val w) =
      if P.betaKInE s ∈ w.asIdeal then
        WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ)
      else 1 :=
  v_alphaLocal_apply w

open scoped Classical in
lemma v_star_alphaLocal_apply (w : FinPlace (P.E s)) :
    Valued.v (star (P.alphaLocal s).val w) =
      if star (P.betaKInE s) ∈ w.asIdeal then
        WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ)
      else 1 := by
  rw [finAdele_star_apply, v_conjLoc, v_alphaLocal_apply, multiplicity_star_differentIdeal_K_E]
  simp only [mem_star_place]

open scoped Classical in
/-- The valuation of `star α` at `w` is `exp (+mult_w(𝔇(E/K)))` if `w` divides `star betaKInE`,
and `1` otherwise. -/
lemma v_star_alpha_apply (w : FinPlace (P.E s)) :
    Valued.v (star (P.α s).val w) =
      if star (P.betaKInE s) ∈ w.asIdeal then
        WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ)
      else 1 :=
  v_star_alphaLocal_apply w

/-- `(P.alphaLocal s)⁻¹` is integral at every finite place. -/
lemma inv_alphaLocal_mem : (P.alphaLocal s)⁻¹.val ∈ Ô (P.E s) := by
  classical
  refine mem_Ô.2 fun w ↦ ?_
  rw [inv_alphaLocal_apply]
  split_ifs
  · rw [v_diffKIdele_apply]
    exact WithZero.exp_le_exp.2 (by omega)
  · simp

/-- The idele `α⁻¹` is integral: it lies in `Ô`, the finite adeles integral at every place. -/
lemma inv_alpha_mem : (P.α s)⁻¹.val ∈ Ô (P.E s) := inv_alphaLocal_mem

/-- `n₀ · q₁` is an unconditional denominator of `P.alphaLocal s`. -/
lemma n₀_mul_q₁_mul_alphaLocal_mem :
    ((P.n₀ * P.q₁ s : ℕ) : 𝔸f (P.E s)) * (P.alphaLocal s).val ∈ Ô (P.E s) := by
  classical
  have h_ne : ((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s)) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero (NeZero.ne P.n₀) (NeZero.ne (P.q₁ s)))
  have h_span_ne : span {((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s))} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 h_ne
  refine mem_Ô.2 fun w ↦ ?_
  have h_val_nq : Valued.v (((P.n₀ * P.q₁ s : ℕ) : 𝔸f (P.E s)) w) =
      WithZero.exp (-(multiplicity w.asIdeal (span {((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s))}) : ℤ)) := by
    have h1 : Valued.v (((P.n₀ * P.q₁ s : ℕ) : 𝔸f (P.E s)) w) =
        w.valuation (P.E s) (((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s)).val) := by
      have hv (y : P.E s) : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) y w) =
          w.valuation (P.E s) y := by simp
      have hcast : ((P.n₀ * P.q₁ s : ℕ) : 𝔸f (P.E s)) =
          algebraMap (P.E s) (𝔸f (P.E s)) (((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s)).val) := by
        simp
      rw [hcast, hv]
    rw [h1, coe_eq_algebraMap, valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity h_ne]
  rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, h_val_nq, v_alphaLocal_apply]
  split_ifs
  · rw [← WithZero.exp_add]
    have h_dvd : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ∣
        span {((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s))} :=
      Ideal.dvd_span_singleton.2 P.n₀_mul_q₁_mem_differentIdeal_K_E
    have h_le : multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) ≤
        multiplicity w.asIdeal (span {((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s))}) :=
      (Ideal.finiteMultiplicity w.isPrime.ne_top h_span_ne).pow_dvd_iff_le_multiplicity.1
        ((pow_multiplicity_dvd _ _).trans h_dvd)
    exact WithZero.exp_le_exp.2 (by omega)
  · rw [mul_one]
    exact WithZero.exp_le_exp.2 (by omega)

/-- `n₀ · q₁` is a denominator of `α = P.α s`: `(n₀ * q₁) * α ∈ Ô E`. -/
lemma n₀_mul_q₁_mul_alpha_mem :
    ((P.n₀ * P.q₁ s : ℕ) : 𝔸f (P.E s)) * (P.α s).val ∈ Ô (P.E s) :=
  n₀_mul_q₁_mul_alphaLocal_mem

/-- At every finite place `w`, `α * star α * diffKIdele` is a local unit (valuation `1`). -/
lemma v_alpha_mul_star_mul_diffKIdele (w : FinPlace (P.E s)) :
    Valued.v (((P.α s).val * star (P.α s).val * (P.diffKIdele s).val) w) = 1 := by
  classical
  have h_prod : Valued.v ((P.α s).val w) * Valued.v (star (P.α s).val w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ) := by
    rw [v_alpha_apply, v_star_alpha_apply]
    split_ifs with h_mem h_star h_star
    · rw [star_betaKInE, w.asIdeal.sub_mem_iff_left h_mem] at h_star
      exact absurd h_star w.isPrime.one_notMem
    · rw [mul_one]
    · rw [one_mul]
    · rw [one_mul]
      have h_not_le : ¬ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ w.asIdeal :=
        fun h ↦ (betaKInE_mem_or_star_mem_of_dvd_differentIdeal_K_E h).elim h_mem h_star
      have h0 : multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) = 0 :=
        multiplicity_eq_zero_of_not_dvd (by rwa [Ideal.dvd_iff_le])
      simp [h0]
  rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, map_mul, h_prod, v_diffKIdele_apply,
    ← WithZero.exp_add]
  simp

/-- For finite adeles `x, y ∈ α Ô`, their hermitian product times `diffKIdele` lies in `Ô`. -/
lemma mul_star_mul_diffKIdele_mem {x y : 𝔸f (P.E s)}
    (hx : (P.α s)⁻¹.val * x ∈ Ô (P.E s)) (hy : (P.α s)⁻¹.val * y ∈ Ô (P.E s)) :
    x * star y * (P.diffKIdele s).val ∈ Ô (P.E s) := by
  have h_gen : (P.α s).val * star (P.α s).val * (P.diffKIdele s).val ∈ Ô (P.E s) :=
    mem_Ô.2 fun w ↦ (v_alpha_mul_star_mul_diffKIdele w).le
  have h_star : star (P.α s).val * star (P.α s)⁻¹.val = 1 := by simp [← star_mul']
  convert mul_mem h_gen (mul_mem hx (star_mem_Ô hy)) using 1
  grind [star_mul', Units.mul_inv]

/-- If `z * diffKIdele ∈ Ô E` (i.e. `z ∈ 𝔇(E/K)⁻¹`), then `Tr_{E/K}(z) ∈ 𝓞 K`
(unconditional replacement for `exists_coe_eq_trace_of_isIntegral`). -/
lemma exists_coe_eq_trace_of_mul_diffKIdele_mem {z : P.E s}
    (hz : algebraMap (P.E s) (𝔸f (P.E s)) z * (P.diffKIdele s).val ∈ Ô (P.E s)) :
    ∃ c : 𝓞 P.K, (c : P.K) = Algebra.trace P.K (P.E s) z := by
  have hD_bot : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≠ ⊥ := differentIdeal_ne_bot
  have hD_frac_ne : (differentIdeal (𝓞 P.K) (𝓞 (P.E s)) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 hD_bot
  have h_mem : z ∈ ((differentIdeal (𝓞 P.K) (𝓞 (P.E s)) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s)))⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hD_frac_ne]
    intro x hx
    rw [FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨a, ha_mem, rfl⟩ := hx
    rw [FractionalIdeal.mem_one_iff]
    rcases eq_or_ne a 0 with rfl | ha_ne
    · exact ⟨0, by simp⟩
    have h_a_inv : algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) * (P.diffKIdele s)⁻¹.val ∈
        Ô (P.E s) := by
      have h_span_ne : span {a} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 ha_ne
      have h_dvd : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ∣ span {a} :=
        Ideal.dvd_span_singleton.2 ha_mem
      refine mem_Ô.2 fun w ↦ ?_
      have hv_a : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) w) =
          WithZero.exp (-(multiplicity w.asIdeal (span {a}) : ℤ)) := by
        have hv1 : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) w) =
            w.valuation (P.E s) (a : P.E s) := by simp
        rw [hv1, coe_eq_algebraMap, valuation_of_algebraMap,
          w.intValuation_eq_exp_neg_multiplicity ha_ne]
      have h_le : multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) ≤
          multiplicity w.asIdeal (span {a}) :=
        (Ideal.finiteMultiplicity w.isPrime.ne_top h_span_ne).pow_dvd_iff_le_multiplicity.1
          ((pow_multiplicity_dvd _ _).trans h_dvd)
      rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, hv_a, v_inv_diffKIdele_apply, ← WithZero.exp_add]
      exact WithZero.exp_le_exp.2 (by omega)
    have h_az_Ô : algebraMap (P.E s) (𝔸f (P.E s)) ((a : P.E s) * z) ∈ Ô (P.E s) := by
      have hmul := mul_mem h_a_inv hz
      have hcancel : (algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) * (P.diffKIdele s)⁻¹.val) *
          (algebraMap (P.E s) (𝔸f (P.E s)) z * (P.diffKIdele s).val) =
          algebraMap (P.E s) (𝔸f (P.E s)) ((a : P.E s) * z) := by
        rw [map_mul]
        calc (algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) * (P.diffKIdele s)⁻¹.val) *
              (algebraMap (P.E s) (𝔸f (P.E s)) z * (P.diffKIdele s).val)
            = algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) * algebraMap (P.E s) (𝔸f (P.E s)) z *
                ((P.diffKIdele s)⁻¹.val * (P.diffKIdele s).val) := by ring
          _ = algebraMap (P.E s) (𝔸f (P.E s)) (a : P.E s) * algebraMap (P.E s) (𝔸f (P.E s)) z := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      rwa [hcancel] at hmul
    exact ⟨⟨(a : P.E s) * z, algebraMap_mem_Ô.1 h_az_Ô⟩, mul_comm _ _⟩
  exact Submodule.mem_one.1
    ((differentialIdeal_le_iff (K := P.K) (L := P.E s) hD_bot).1 le_rfl ⟨z, h_mem, rfl⟩)

/-- The order `q₁` of `ζ` is a multiple of `12`. -/
lemma twelve_dvd_q₁ : 12 ∣ P.q₁ s :=
  (show 12 ∣ 18480 by norm_num).trans (P.dvd_q₀.mul_right (towerDeg s))

/-- The powers of `ζ` have norm `1` over `K`. -/
lemma norm_zeta_pow_eq_one (k : ℕ) : Algebra.norm P.K (P.ζ s ^ k) = 1 := by
  rw [map_pow, P.norm_zeta_eq_one, one_pow]

/-- Every root of unity of `E = P.E s` is `δ / δ̄` for a unit `δ` of norm `1` over `K`. -/
lemma exists_unit_prod_phi_eq_one_and_mul_star_eq (y : P.E s) (hy : IsOfFinOrder y) :
    ∃ δ : (𝓞 (P.E s))ˣ, ∏ w : InfinitePlace (P.E s), Φ w (δ : P.E s) = 1 ∧
      y * star (δ : P.E s) = δ := by
  obtain ⟨k, -, rfl⟩ := exists_zeta_pow_eq hy
  obtain ⟨m, hm⟩ : 4 ∣ P.q₁ s := (show 4 ∣ 12 by norm_num).trans twelve_dvd_q₁
  let η : 𝓞 (P.E s) := P.zetaInt s ^ m * (P.zetaInt s - 1)
  have hη_val : η.val = P.ζ s ^ m * (P.ζ s - 1) := rfl
  have hη_norm : Algebra.norm P.K η.val = 1 := by
    rw [hη_val, map_mul, norm_zeta_pow_eq_one, norm_zeta_sub_one_eq_one, one_mul]
  have hη_norm_int : NumberField.RingOfIntegers.norm P.K η = 1 := ext hη_norm
  have hη_unit : IsUnit η := (NumberField.RingOfIntegers.isUnit_norm P.K).1 (by simp [hη_norm_int])
  have hi_sq : P.ζ s ^ m * P.ζ s ^ m = -1 := by
    rw [← pow_add]
    exact (isPrimitiveRoot_zeta.pow (NeZero.pos _) (by omega)).eq_neg_one_of_two_right
  have hi_star : star (P.ζ s ^ m) = -P.ζ s ^ m := by
    rw [star_pow, star_zeta, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hi_sq)
  have hη_star : P.ζ s * star η.val = η.val := by
    rw [hη_val, star_mul', hi_star, star_sub, star_one, star_zeta]
    linear_combination -P.ζ s ^ m * mul_inv_cancel₀ (isPrimitiveRoot_zeta.ne_zero (ne (P.q₁ s)))
  have hδ_val : ((hη_unit.unit ^ k : (𝓞 (P.E s))ˣ) : P.E s) = η.val ^ k := by simp
  refine ⟨hη_unit.unit ^ k, ?_, by rw [hδ_val, star_pow, ← mul_pow, hη_star]⟩
  rw [prod_phi_eq_norm, hδ_val, map_pow, hη_norm, one_pow, OneMemClass.coe_one]

/-- Unconditional self-duality of `P.alphaLocal s`: at every finite place `w`,
`v_w((-1/√-d) * alphaLocal * star alphaLocal) = exp (mult_w(𝔇(E/ℚ)))`. -/
lemma v_neg_inv_sqrtNegDInE_mul_alphaLocal_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (-(P.sqrtNegDInE s).val⁻¹) *
        (P.alphaLocal s).val * star (P.alphaLocal s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by
  classical
  have h_sq_ne : P.sqrtNegDInE s ≠ 0 := by
    intro h0
    have := P.sqrtNegDInE_sq (s := s)
    rw [h0, zero_pow two_ne_zero] at this
    exact (Nat.cast_ne_zero.2 P.d_prime.ne_zero) (neg_eq_zero.1 this.symm)
  have htower : differentIdeal ℤ (𝓞 (P.E s)) =
      differentIdeal (𝓞 P.K) (𝓞 (P.E s)) * span {P.sqrtNegDInE s} := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.K),
      map_differentIdeal_eq_span_sqrtNegDInE]
  have hfin : FiniteMultiplicity w.asIdeal
      (differentIdeal (𝓞 P.K) (𝓞 (P.E s)) * span {P.sqrtNegDInE s}) :=
    Ideal.finiteMultiplicity w.isPrime.ne_top (htower ▸ differentIdeal_ne_bot)
  have hmult_tot : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
      multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) +
        multiplicity w.asIdeal (span {P.sqrtNegDInE s}) := by
    rw [htower, multiplicity_mul w.prime hfin]
  have h_sqrt : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (-(P.sqrtNegDInE s).val⁻¹) w) =
      WithZero.exp (multiplicity w.asIdeal (span {P.sqrtNegDInE s}) : ℤ) := by
    have h1 : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (-(P.sqrtNegDInE s).val⁻¹) w) =
        (w.valuation (P.E s) (P.sqrtNegDInE s).val)⁻¹ := by simp
    rw [h1, coe_eq_algebraMap, valuation_of_algebraMap,
      w.intValuation_eq_exp_neg_multiplicity h_sq_ne, WithZero.exp_neg, inv_inv]
  have h_prod : Valued.v ((P.alphaLocal s).val w) * Valued.v (star (P.alphaLocal s).val w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ) := by
    rw [v_alphaLocal_apply, v_star_alphaLocal_apply]
    split_ifs with h_mem h_star h_star
    · rw [star_betaKInE, w.asIdeal.sub_mem_iff_left h_mem] at h_star
      exact absurd h_star w.isPrime.one_notMem
    · rw [mul_one]
    · rw [one_mul]
    · rw [one_mul]
      have h_not_le : ¬ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ w.asIdeal :=
        fun h ↦ (betaKInE_mem_or_star_mem_of_dvd_differentIdeal_K_E h).elim h_mem h_star
      have h0 : multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) = 0 :=
        multiplicity_eq_zero_of_not_dvd (by rwa [Ideal.dvd_iff_le])
      simp [h0]
  rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, map_mul, mul_assoc, h_sqrt, h_prod,
    ← WithZero.exp_add, hmult_tot, Nat.cast_add, add_comm]

/-- At every finite place `w` of `E`, the order of `(-1/√-d) α ᾱ` is minus the order of the
different of `E/ℚ`: its multiplicative valuation is `exp (mult_w(𝔇(E/ℚ)))`. -/
lemma v_neg_inv_sqrtNegDInE_mul_alpha_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (-(P.sqrtNegDInE s).val⁻¹) * (P.α s).val *
        star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) :=
  v_neg_inv_sqrtNegDInE_mul_alphaLocal_mul_star w

/-- Unconditional `WeilData (P.E s)` built from `alphaLocal`. -/
@[instance_reducible]
noncomputable def weilDataE (P : Parameters) (s : ℕ) : WeilData (P.E s) :=
  let _ : SplittingChar (P.E s) :=
    (nonempty_splittingChar exists_unit_prod_phi_eq_one_and_mul_star_eq).some
  { j := -(P.sqrtNegDInE s).val⁻¹
    star_j := by simp [← map_star_CM]
    im_pos := by simp [pos]
    α := P.alphaLocal s
    self_dual := v_neg_inv_sqrtNegDInE_mul_alphaLocal_mul_star
    isIntegral_traceOne := by simp [sqrtNegDInE, map_ofNat, isIntegral_coe]
    υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }

/-- `-1/√(-d)`, the unconditional local idele `α = P.alphaLocal s`, and a splitting character `υ`
form Weil data for `E`. -/
noncomputable instance instWeilDataE : WeilData (P.E s) := P.weilDataE s

/-- The purely imaginary element `ȷ` of the Weil data of `E` is `-1/√(-d)`. -/
lemma weilData_j_eq : (WeilData.j : P.E s) = -(P.sqrtNegDInE s : P.E s)⁻¹ := rfl

/-- Every embedding of the CM type sends `ȷ` to `i / √d`. -/
lemma phi_weilData_j (τ : P.Φ s) : Φ τ (WeilData.j : P.E s) = Complex.I / √P.d := by
  have h_sqrt : Φ τ (P.sqrtNegDInE s : P.E s) = Complex.I * √P.d := by
    simp
  rw [weilData_j_eq, map_neg, map_inv₀, h_sqrt, mul_inv, Complex.inv_I, neg_mul, neg_neg,
    div_eq_mul_inv]

/-- The number `(1 - ȷ⁻¹) / 2` is the generator `(1 + √(-d)) / 2` of the integers of `K`. -/
lemma traceOne_eq_betaKInE : (WeilData.traceOne : P.E s) = P.betaKInE s := by
  simp [WeilData.traceOne, weilData_j_eq, sqrtNegDInE, map_ofNat]

/-- Let `𝔞₀` be the ideal of the idele `α`. Then `ȷ 𝔞₀ 𝔞̄₀` is the inverse different of `E`: at
every finite place `w` the order of `ȷ α ᾱ` is minus the order of the different. -/
lemma v_weilData_j_mul_alpha_mul_star (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j * (P.α s).val * star (P.α s).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) :=
  WeilData.self_dual w

/-- Exact finite-idele norm squared of `WeilData.α` for ANY `WeilData (P.E s)`:
`finIdeleAbs α ^ 2 = |N_{E/ℚ}(j)| * |discr E|`. -/
lemma finIdeleAbs_alpha_sq_of_weilData (W : WeilData (P.E s)) :
    let _ : WeilData (P.E s) := W
    finIdeleAbs (WeilData.α (E := P.E s)) ^ 2 =
      |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)| * |(NumberField.discr (P.E s) : ℝ)| := by
  classical
  let _ : WeilData (P.E s) := W
  let jU : (P.E s)ˣ := Units.mk0 (WeilData.j (E := P.E s)) WeilData.j_ne_zero
  let x : (𝔸f (P.E s))ˣ := principalIdele jU * WeilData.α * star WeilData.α
  have hx_lhs : finIdeleAbs x =
      |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)|⁻¹ *
        finIdeleAbs (WeilData.α (E := P.E s)) ^ 2 := by
    have hstar : finIdeleAbs (star (WeilData.α (E := P.E s))) =
        finIdeleAbs (WeilData.α (E := P.E s)) := by
      change ideleAbs (finIdeleIncl (star (WeilData.α (E := P.E s)))) = _
      have hfin : finIdeleIncl (star (WeilData.α (E := P.E s))) =
          star (finIdeleIncl (WeilData.α (E := P.E s))) := by
        ext1
        exact Prod.ext (by ext v; simp [finIdeleIncl]) (by rfl)
      rw [hfin, ideleAbs_star]
      rfl
    have habs : ((|(Algebra.norm ℚ (WeilData.j (E := P.E s)))|⁻¹ : ℚ) : ℝ) =
        |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)|⁻¹ := by
      rw [Rat.cast_inv, Rat.cast_abs]
    simp only [x, map_mul, finIdeleAbs_principalIdele, jU, Units.val_mk0, hstar, sq, mul_assoc, habs]
  have hx_rhs : finIdeleAbs x = |(NumberField.discr (P.E s) : ℝ)| := by
    rw [finIdeleAbs_apply]
    have hnorm_w (w : FinPlace (P.E s)) :
        ‖x.val w‖ = (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by
      have hx_ne : x.val w ≠ 0 := by
        intro h0
        have h1 : x.val w * x⁻¹.val w = 1 := by
          rw [← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel]; rfl
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      rw [norm_locField_eq_q_zpow hx_ne,
        show Valued.v (x.val w) =
          WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) from
          WeilData.self_dual w,
        WithZero.log_exp]
    simp_rw [hnorm_w]
    have hD_ne : differentIdeal ℤ (𝓞 (P.E s)) ≠ ⊥ := differentIdeal_ne_bot
    let S : Finset (FinPlace (P.E s)) := (finite_factors hD_ne).toFinset
    have hsupp : Function.mulSupport
        (fun w : FinPlace (P.E s) ↦
          (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ)) ⊆
        (S : Set (FinPlace (P.E s))) := by
      intro w hw
      simp only [Function.mem_mulSupport] at hw
      simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset]
      by_contra hnot
      have h0 : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) = 0 :=
        multiplicity_eq_zero_of_not_dvd hnot
      simp [h0] at hw
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    have hprod_nat : ∏ w ∈ S, w.q ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) =
        Ideal.absNorm (differentIdeal ℤ (𝓞 (P.E s))) := by
      have hfac : differentIdeal ℤ (𝓞 (P.E s)) =
          ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) := by
        have hnf := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hD_ne)
        have hmprod : ∀ m : Multiset (Ideal (𝓞 (P.E s))),
            m.prod = ∏ a ∈ m.toFinset, a ^ Multiset.count a m := by
          intro m
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            by_cases ha : a ∈ t
            · have hto : (a ::ₘ t).toFinset = t.toFinset := by ext u; simp [ha]
              rw [Multiset.prod_cons, ih, hto, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.2 ha),
                ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.2 ha), ← mul_assoc,
                Multiset.count_cons_self, _root_.pow_succ']
              congr 1
              refine Finset.prod_congr rfl fun u hu ↦ ?_
              rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hu)]
            · have hto : (a ::ₘ t).toFinset = insert a t.toFinset := by ext u; simp
              rw [Multiset.prod_cons, ih, hto, Finset.prod_insert (by simpa using ha),
                Multiset.count_cons_self, Multiset.count_eq_zero.2 ha, pow_one]
              congr 1
              refine Finset.prod_congr rfl fun u hu ↦ ?_
              have hne : u ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.1 hu)
              rw [Multiset.count_cons_of_ne hne]
        conv_lhs => rw [← hnf, hmprod]
        let f : {I // I ∈ (UniqueFactorizationMonoid.normalizedFactors
              (differentIdeal ℤ (𝓞 (P.E s)))).toFinset} → FinPlace (P.E s) := fun ⟨I, hI⟩ ↦
          ⟨I, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor I
            (Multiset.mem_toFinset.1 hI)),
            (UniqueFactorizationMonoid.prime_of_normalized_factor I
              (Multiset.mem_toFinset.1 hI)).ne_zero⟩
        have hS_eq : S = (UniqueFactorizationMonoid.normalizedFactors
              (differentIdeal ℤ (𝓞 (P.E s)))).toFinset.attach.map
            ⟨f, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg asIdeal h)⟩ := by
          ext w
          simp only [S, Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists, f]
          constructor
          · intro hdvd
            obtain ⟨I, hI, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
              hD_ne (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible hdvd
            exact ⟨I, Multiset.mem_toFinset.2 hI, by ext1; exact associated_iff_eq.mp hassoc.symm⟩
          · rintro ⟨I, hI, rfl⟩
            exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hI)
        rw [hS_eq, Finset.prod_map, ← Finset.prod_attach]
        refine Finset.prod_congr rfl fun ⟨I, hI⟩ _ ↦ ?_
        have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor I
          (Multiset.mem_toFinset.1 hI)
        have hmc : multiplicity I (differentIdeal ℤ (𝓞 (P.E s))) =
            Multiset.count (normalize I)
              (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 (P.E s)))) :=
          UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible
        rw [normalize_eq] at hmc
        exact congrArg (I ^ ·) hmc.symm
      conv_rhs => rw [hfac, map_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [map_pow]
    have hcast : (∏ w ∈ S,
        (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ)) =
        ((∏ w ∈ S, w.q ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℕ) : ℝ) := by
      simp [zpow_natCast]
    have hd : ((NumberField.discr (P.E s)).natAbs : ℝ) = |(NumberField.discr (P.E s) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hcast, hprod_nat, NumberField.absNorm_differentIdeal (P.E s), hd]
  have hj_norm_ne : |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)| ≠ 0 := by
    rw [abs_ne_zero, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff (R := ℚ)).2 WeilData.j_ne_zero
  have hcomb : |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)|⁻¹ *
      finIdeleAbs (WeilData.α (E := P.E s)) ^ 2 = |(NumberField.discr (P.E s) : ℝ)| :=
    hx_lhs.symm.trans hx_rhs
  have hmul := congrArg (|(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)| * ·) hcomb
  simpa [mul_assoc, mul_inv_cancel_left₀ hj_norm_ne] using hmul

/-- Specialization of `finIdeleAbs_alpha_sq_of_weilData` to `instWeilDataE`. -/
lemma finIdeleAbs_alpha_sq :
    finIdeleAbs (WeilData.α (E := P.E s)) ^ 2 =
      |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)| * |(NumberField.discr (P.E s) : ℝ)| :=
  finIdeleAbs_alpha_sq_of_weilData inferInstance

/-- Specialization of `finIdeleAbs_alpha_sq_of_weilData` to `weilDataE`. -/
lemma finIdeleAbs_alphaLocal_sq :
    finIdeleAbs (P.alphaLocal s) ^ 2 =
      |(Algebra.norm ℚ (-(P.sqrtNegDInE s).val⁻¹ : P.E s) : ℝ)| *
        |(NumberField.discr (P.E s) : ℝ)| :=
  finIdeleAbs_alpha_sq_of_weilData (P.weilDataE s)

end New.General.Parameters

end WeilDataOfE

/-!
## The number `s₀` and the absolute values of its conjugates
-/

namespace New.General.Parameters
open New

open NumberField Finset Circle InfinitePlace

/-- The principal `f`-th root of `(chiFin α)⁻¹ = υ(α)⁻¹ |α|^(1/2)`, where `α = P.α s`. -/
noncomputable def vacuumRoot (P : Parameters) (s : ℕ) : ℂ :=
  (chiFin (α P s))⁻¹ ^ (Core.numInfPlaces (P.E s) : ℂ)⁻¹

/-- `vacuumRoot P s ^ f = (chiFin α)⁻¹`. -/
lemma vacuumRoot_pow_numInfPlaces (P : Parameters) (s : ℕ) :
    vacuumRoot P s ^ Core.numInfPlaces (P.E s) = (chiFin (P.α s))⁻¹ := by
  rw [vacuumRoot, Complex.cpow_nat_inv_pow _ Fintype.card_ne_zero]

/-- A positive power of `chiFin α` lies in `K`: it is the norm to `K` of an element of `E`. -/
lemma exists_chiFin_alpha_pow_mem (P : Parameters) (s : ℕ) :
    ∃ k : ℕ, 0 < k ∧ chiFin (P.α s) ^ k ∈ K P := by
  obtain ⟨k, hk, y, -, hy⟩ := WeilData.exists_chiFin_pow_eq_prod (P.α s)
  have h_norm : chiFin (P.α s) ^ k = Algebra.norm P.K (starRingEnd (P.E s) y) := by
    rw [hy, prod_phi_eq_norm]
  exact ⟨k, hk, by simp [h_norm]⟩

/-- A positive power of `s₀ = vacuumRoot P s` lies in `K = ℚ(√-d)`. -/
lemma exists_vacuumRoot_pow_mem (P : Parameters) (s : ℕ) :
    ∃ n : ℕ, 0 < n ∧ vacuumRoot P s ^ n ∈ K P := by
  obtain ⟨k, hk, h_mem⟩ : ∃ k : ℕ, 0 < k ∧ chiFin (P.α s) ^ k ∈ K P :=
    exists_chiFin_alpha_pow_mem P s
  refine ⟨Core.numInfPlaces (P.E s) * k, Nat.mul_pos Fintype.card_pos hk, ?_⟩
  simpa [pow_mul, vacuumRoot_pow_numInfPlaces] using h_mem

/-- Unconditional finite-idele norm of `P.α s`: `|α| = (rd_E / √d) ^ f`
(replaces legacy `ideleAbs_alpha_eq_prod`). -/
lemma ideleAbs_alpha_eq_rootDiscr_div_sqrt_pow (P : Parameters) (s : ℕ) :
    ideleAbs (finIdeleIncl (P.α s)) = (rootDiscr (P.E s) / √P.d) ^ Core.numInfPlaces (P.E s) := by
  set f : ℕ := Core.numInfPlaces (P.E s) with hf
  have h_norm_j : |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)| = ((√(P.d : ℝ))⁻¹ ^ f) ^ 2 := by
    have h_each (v : P.Φ s) : v (WeilData.j : P.E s) = (√(P.d : ℝ))⁻¹ := by
      rw [← mk_Φ v, InfinitePlace.apply, phi_weilData_j, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
    have h_prod : |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)| = ((P.d : ℝ) ^ f)⁻¹ := by
      simpa [prod_pow, h_each, Finset.prod_const, Finset.card_univ, hf] using
        (prod_eq_abs_norm (WeilData.j (E := P.E s))).symm
    rw [h_prod, inv_pow, inv_pow, ← pow_mul, mul_comm f 2, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have h_rhs_nonneg : 0 ≤ (rootDiscr (P.E s) / √(P.d : ℝ)) ^ f :=
    pow_nonneg (div_nonneg (rootDiscr_pos _).le (Real.sqrt_nonneg _)) f
  refine (pow_left_inj₀ (by simp [ideleAbs_nonneg_and_ne_zero]) h_rhs_nonneg two_ne_zero).1 ?_
  calc ideleAbs (finIdeleIncl (P.α s)) ^ 2
      = finIdeleAbs (WeilData.α (E := P.E s)) ^ 2 := rfl
    _ = |(Algebra.norm ℚ (WeilData.j (E := P.E s)) : ℝ)| * |(NumberField.discr (P.E s) : ℝ)| :=
          finIdeleAbs_alpha_sq
    _ = ((√(P.d : ℝ))⁻¹ ^ f) ^ 2 * (rootDiscr (P.E s) ^ f) ^ 2 := by
          rw [h_norm_j, abs_discr_eq_rootDiscr_pow]
    _ = ((rootDiscr (P.E s) / √(P.d : ℝ)) ^ f) ^ 2 := by
          rw [div_eq_mul_inv, mul_pow, mul_pow, mul_comm]

/-- For every automorphism `σ` of `ℂ` over `K`, `‖σ (vacuumRoot P s)‖ ^ 2 = rd_E / √d`
(unconditional). -/
lemma norm_gal_vacuumRoot (P : Parameters) (s : ℕ) (σ : Gal(ℂ/K P)) :
    ‖σ (vacuumRoot P s)‖ ^ 2 = rootDiscr (P.E s) / √P.d := by
  have h_norm : ‖σ (vacuumRoot P s)‖ = ‖vacuumRoot P s‖ := by
    obtain ⟨n, hn_pos, h_mem⟩ : ∃ n : ℕ, 0 < n ∧ vacuumRoot P s ^ n ∈ K P :=
      exists_vacuumRoot_pow_mem P s
    have h_fixed : σ (vacuumRoot P s ^ n) = vacuumRoot P s ^ n := σ.commutes ⟨_, h_mem⟩
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hn_pos.ne', ← norm_pow, ← map_pow, h_fixed,
      norm_pow]
  set f : ℕ := Core.numInfPlaces (P.E s)
  have h_disc_pos : 0 < rootDiscr (P.E s) := rootDiscr_pos _
  rw [h_norm, ← pow_left_inj₀ (n := f) (by positivity) (by positivity) Fintype.card_ne_zero]
  calc (‖vacuumRoot P s‖ ^ 2) ^ f = (‖chiFin (P.α s)‖ ^ 2)⁻¹ := by
        rw [pow_right_comm, ← norm_pow, vacuumRoot_pow_numInfPlaces, norm_inv, inv_pow]
    _ = ideleAbs (finIdeleIncl (P.α s)) := by
        simp [chiFin, chiAdelic, norm_coe, ideleAbs_nonneg_and_ne_zero]
    _ = (rootDiscr (P.E s) / √P.d) ^ f := ideleAbs_alpha_eq_rootDiscr_div_sqrt_pow P s

end New.General.Parameters

end
