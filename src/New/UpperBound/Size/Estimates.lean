module

import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.NumberTheory.Harmonic.Bounds
public import New.Reduction.AvgComparison
public import New.UpperBound.Size.ShortColumns
import New.UpperBound.Size.ClassCount

/-!
# Numerical inequalities between the parameters of the data

This file proves explicit identities and inequalities between the parameters of the data `D`,
which are used to bound heights and indices. It groups the von Mangoldt sum prime by prime,
bounds the rows of the diagrams and the size of jets, computes the norm of `D.piMBar`, bounds the
number of classes at levels that contain a principal level, and bounds the sum of the allowed
losses. Here `s_p(y, σ)` is `New.Data.localPrimeSum p y σ`, and `κ(τ)` is the weight `D.weight τ`
of an infinite place `τ` (not the column count `D.columnCount τ h`).

## Main definitions and results

* `New.Data.localPrimeSum_eq_tsum`, `New.Data.primeSum_eq_sum_localPrimeSum`: the local sum at `p`
  as a sum over the powers of `p`, and the von Mangoldt sum `New.Data.primeSum` grouped prime by
  prime.
* `New.Data.card_stdClasses_le_exp_mul_log`, `New.Data.card_stdClasses_le_exp`: bounds for the
  number of classes of the definite unitary group at a level `K` that contains a given principal
  level.
* `New.Data.sum_allowedLoss_mul_log_le`: the losses `New.Data.allowedLoss p`, weighted by `log p`,
  add up to at most `New.Data.errorUnit`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.Data`: the parameters `x`, `x₁`, `a`, `b`, `m`, `N`, … of the construction; `D.E` is its CM
  field, which contains `P.K = ℚ(√-d)` and has `D.f` infinite places.
* `New.Data.loss`: `f a (log b)² / p`, times `m` if `p ≡ ±1` mod `m`.

## Relation to the literature

See `Lib.Adelic.Reduction.FiniteVolume` for sources. See
`New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

@[expose] public section

noncomputable section

section SizeEstimates

namespace New.General.Data
open New

open Nat ArithmeticFunction Finset Real NumberField _root_.New.Space _root_.New.General.Space NeZero Subgroup

variable {P : Parameters} (D : Data P)

/-! ### The von Mangoldt sum, prime by prime -/

/-- The set of primes `p < x₁` with Legendre symbol `(p / d) ≠ 1`, that is the primes below `x₁`
that do not split in `K = ℚ(√-d)`. -/
abbrev smallNonsplitPrimes : Finset ℕ := {p ∈ range ⌈D.x₁⌉₊ | Nat.Prime p ∧ chiK P.d p ≠ 1}

/-- The local term `s_p(y, σ) = D.localPrimeSum p y σ` equals
`∑_{e ≥ 1} (1 - χ_K(p ^ e)) / 2 · (y / p ^ e - κ(partner_e σ))₊`. -/
lemma localPrimeSum_eq_tsum {p : ℕ} [Fact p.Prime] [PadicPlace p] (y : ℝ) (σ : D.Φ) :
    D.localPrimeSum p y σ = ∑' e : ℕ, (1 - chiK P.d (p ^ (e + 1))) / 2 *
      (y / p ^ (e + 1) - D.weight (P.partner D.towerExp p (e + 1) σ))⁺ := by
  -- The term `e = 0` vanishes, so the sum can be shifted by one.
  have h_shift (g : ℕ → ℝ) (hg : g 0 = 0) : ∑' e, g e = ∑' e, g (e + 1) :=
    (succ_injective.tsum_eq fun e he ↦ by cases e <;> simp_all).symm
  rw [localPrimeSum, ← tsum_mul_left, h_shift _ (by simp [mem_positivePartnerExponents])]
  refine tsum_congr fun e ↦ ?_
  rw [map_pow, Int.cast_pow, one_sub_chiK_pow_div_two]
  split_ifs <;> simp

/-- Explicit-embedding variant of `localPrimeSum_eq_tsum`. -/
lemma localPrimeSumOfEmb_eq_tsum {p : ℕ} [Fact p.Prime]
    (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p) (y : ℝ) (σ : D.Φ) :
    D.localPrimeSumOfEmb p j y σ = ∑' e : ℕ, (1 - chiK P.d (p ^ (e + 1))) / 2 *
      (y / p ^ (e + 1) - D.weight (P.partnerOfEmb D.towerExp p (e + 1) j σ))⁺ := by
  have h_shift (g : ℕ → ℝ) (hg : g 0 = 0) : ∑' e, g e = ∑' e, g (e + 1) :=
    (succ_injective.tsum_eq fun e he ↦ by cases e <;> simp_all).symm
  rw [localPrimeSumOfEmb, ← tsum_mul_left, h_shift _ (by simp [mem_positivePartnerExponents])]
  refine tsum_congr fun e ↦ ?_
  rw [map_pow, Int.cast_pow, one_sub_chiK_pow_div_two]
  split_ifs <;> simp

/-- For `y ≤ a` and `x₁ ≤ t` we have `(y / t - κ(τ))₊ = 0`, since the weight `κ(τ)` of every
infinite place `τ` is at least `a / x₁`. -/
lemma posPart_div_sub_weight_eq_zero {y t : ℝ} (hy : y ≤ D.a) (ht : D.x₁ ≤ t) (τ : D.Φ) :
    (y / t - D.weight τ)⁺ = 0 := by
  have ht_pos : 0 < t := (exp_pos _).trans_le ht
  refine posPart_eq_zero.2 (sub_nonpos.2 ?_)
  calc y / t ≤ D.a / t := by gcongr
    _ ≤ D.a / D.x₁ := by gcongr
    _ ≤ D.weight τ := (D.weight_mem_Icc τ).1

/-- For a prime `p ≥ x₁` and `y ≤ a` the local term `D.localPrimeSum p y σ` vanishes,
since every weight is at least `a / x₁`. -/
lemma localPrimeSum_eq_zero {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : D.x₁ ≤ p) {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) :
    D.localPrimeSum p y σ = 0 := by
  simp +contextual [localPrimeSum, mem_positivePartnerExponents, fun (e : ℕ) (he : 0 < e) ↦
    D.posPart_div_sub_weight_eq_zero hy
      (hp.trans (le_self_pow₀ (le_trans D.le_of_hasLogBound hp) he.ne'))]

/-- Explicit-embedding variant of `localPrimeSum_eq_zero`. -/
lemma localPrimeSumOfEmb_eq_zero {p : ℕ} [Fact p.Prime]
    (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p)
    (hp : D.x₁ ≤ p) {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) :
    D.localPrimeSumOfEmb p j y σ = 0 := by
  simp +contextual [localPrimeSumOfEmb, mem_positivePartnerExponents, fun (e : ℕ) (he : 0 < e) ↦
    D.posPart_div_sub_weight_eq_zero hy
      (hp.trans (le_self_pow₀ (le_trans D.le_of_hasLogBound hp) he.ne'))]

/-- The gain `D.gain p`, which is `m` times a sum of local terms `s_p`, is zero if `p` splits in
`K`, that is `χ_K(p) = 1`, or if `p ≥ x₁`. -/
lemma gain_eq_zero {p : ℕ} [Fact p.Prime] [PadicPlace p] (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) :
    D.gain p = 0 := by
  have h_local_zero {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) : D.localPrimeSum p y σ = 0 := by
    rcases hp with h_split | h_large
    · simp [localPrimeSum, positivePartnerExponents_of_split h_split]
    · exact D.localPrimeSum_eq_zero h_large hy σ
  simp [gain, localPrimeSumTotal, h_local_zero le_rfl,
    fun σ : D.Φ ↦ h_local_zero (y := D.weight σ) D.le_of_hasLogBound σ]

/-- Explicit-embedding variant of `gain_eq_zero`. -/
lemma gainOfEmb_eq_zero {p : ℕ} [Fact p.Prime] (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p)
    (hp : chiK P.d p = 1 ∨ D.x₁ ≤ p) :
    D.gainOfEmb p j = 0 := by
  have h_local_zero {y : ℝ} (hy : y ≤ D.a) (σ : D.Φ) : D.localPrimeSumOfEmb p j y σ = 0 := by
    rcases hp with h_split | h_large
    · simp [localPrimeSumOfEmb, positivePartnerExponents_of_split h_split]
    · exact D.localPrimeSumOfEmb_eq_zero j h_large hy σ
  simp [gainOfEmb, localPrimeSumTotalOfEmb, h_local_zero le_rfl,
    fun σ : D.Φ ↦ h_local_zero (y := D.weight σ) D.le_of_hasLogBound σ]

private lemma avgOver_finset_sum {ι : Type*} {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {Ω : Type*} [Field Ω] [CharZero Ω] (s : Finset ι) (u : ι → (k →ₐ[ℚ] Ω) → ℝ) :
    New.avgOver k (fun j ↦ ∑ i ∈ s, u i j) = ∑ i ∈ s, New.avgOver k (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha, ← ih]
    exact New.avgOver_add (u a) (fun j ↦ ∑ i ∈ s, u i j)

/-- The primes in a finite set `s : Finset ℕ`, viewed as a `Finset Nat.Primes`. -/
def finsetPrimes (s : Finset ℕ) : Finset Primes :=
  (s.filter Nat.Prime).attach.image fun x ↦ @id Primes ⟨x.1, (mem_filter.1 x.2).2⟩

lemma mem_finsetPrimes {s : Finset ℕ} {p : Primes} :
    p ∈ finsetPrimes s ↔ (p : ℕ) ∈ s := by
  simp only [finsetPrimes, mem_image, mem_attach, true_and, Subtype.exists, mem_filter]
  refine ⟨fun ⟨a, ⟨ha, _⟩, h⟩ ↦ ?_, fun hp ↦ ⟨p.1, ⟨hp, p.prop⟩, Subtype.ext rfl⟩⟩
  have hval : a = (p : ℕ) := congrArg (fun q : Primes ↦ (q : ℕ)) h
  exact hval ▸ ha

lemma sum_finsetPrimes {s : Finset ℕ} (f : ℕ → ℝ) :
    ∑ p ∈ finsetPrimes s, f (p : ℕ) = ∑ n ∈ s with n.Prime, f n := by
  rw [finsetPrimes, sum_image]
  · exact sum_attach (s.filter Nat.Prime) f
  · intro x _ y _ h
    exact Subtype.ext (congrArg (fun q : Primes ↦ (q : ℕ)) h)

/-- The averaged prime sum `D.primeSum y σ` grouped by primes: for `y ≤ a` and `U ≥ ⌈x₁⌉₊`,
`D.primeSum y σ = ∑_{p < U prime} 2 * avgOver (P.N_gal D.towerExp) (D.localPrimeSumOfEmb p · y σ) * log p`. -/
lemma primeSum_eq_sum_avgOver_localPrimeSumOfEmb {U : ℕ} (hU : ⌈D.x₁⌉₊ ≤ U) {y : ℝ} (σ : D.Φ)
    (hy : y ≤ D.a) :
    D.primeSum y σ = ∑ p ∈ finsetPrimes (range U),
      2 * New.avgOver (P.N_gal D.towerExp) (fun j ↦ D.localPrimeSumOfEmb p j y σ) *
        Real.log (p : ℕ) := by
  let G (ν : ℕ) : ℝ := D.primePowPartnerTerm y σ ν
  have h_large (ν : ℕ) (hν : ⌈D.x₁⌉₊ ≤ ν) : G ν = 0 := by
    dsimp only [G, primePowPartnerTerm]
    split_ifs with h_pp
    · let _ : Fact ν.minFac.Prime := ⟨Nat.minFac_prime h_pp.ne_one⟩
      have hzero : (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl ν.minFac ↦
          (y / ν - D.weight (P.partnerOfEmb D.towerExp ν.minFac (ν.factorization ν.minFac) j σ) : ℝ)⁺) =
          fun _ ↦ 0 :=
        funext fun j ↦ D.posPart_div_sub_weight_eq_zero hy (ceil_le.1 hν) _
      rw [hzero, New.avgOver_zero', mul_zero]
    · rfl
  have h_summable : Summable G :=
    summable_of_ne_finset_zero (s := range ⌈D.x₁⌉₊) fun ν hν ↦ h_large ν (by simpa using hν)
  have h_outside (ν : ℕ) (hν : ν ∉ Finset.Icc 1 D.a) : G ν = 0 := by
    obtain rfl | h_pos := ν.eq_zero_or_pos
    · dsimp only [G, primePowPartnerTerm]
      exact dite_eq_right not_isPrimePow_zero
    · exact h_large ν (by grind [(D.nat_le_of_hasLogBound : ⌈D.x₁⌉₊ ≤ D.a)])
  have h_support : Function.support G ⊆ {ν | IsPrimePow ν} := by
    intro ν hν
    by_contra h_not
    exact hν (dite_eq_right h_not)
  have h_pow_large (p : Primes) (e : ℕ) (he : e ∉ range ⌈D.x₁⌉₊) :
      D.x₁ ≤ ((p : ℕ) ^ (e + 1) : ℝ) := by
    have hge : ⌈D.x₁⌉₊ ≤ e := by simpa using he
    have hlt : e < (p : ℕ) ^ (e + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self e)
        ((Nat.lt_two_pow_self (n := e + 1)).le.trans (Nat.pow_le_pow_left p.prop.two_le _))
    exact (Nat.le_ceil D.x₁).trans (mod_cast hge.trans hlt.le)
  have h_avg_congr {a b : ℕ} [Fact a.Prime] [Fact b.Prime] (hab : a = b) {k ν : ℕ} :
      New.avgOver (P.N_gal D.towerExp) (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl a ↦
          (y / ν - D.weight (P.partnerOfEmb D.towerExp a k j σ) : ℝ)⁺) =
        New.avgOver (P.N_gal D.towerExp) (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl b ↦
          (y / ν - D.weight (P.partnerOfEmb D.towerExp b k j σ) : ℝ)⁺) := by
    subst hab; rfl
  have h_prime (p : Primes) :
      2 * New.avgOver (P.N_gal D.towerExp) (fun j ↦ D.localPrimeSumOfEmb p j y σ) *
          Real.log (p : ℕ) = ∑' e : ℕ, G ((p : ℕ) ^ (e + 1)) := by
    have h_G_pow (e : ℕ) :
        G ((p : ℕ) ^ (e + 1)) =
          2 * ((1 - chiK P.d ((p : ℕ) ^ (e + 1))) / 2 *
            New.avgOver (P.N_gal D.towerExp) (fun j ↦
              (y / (p : ℕ) ^ (e + 1) - D.weight (P.partnerOfEmb D.towerExp p (e + 1) j σ) : ℝ)⁺)) *
            Real.log (p : ℕ) := by
      have hpp : IsPrimePow ((p : ℕ) ^ (e + 1)) := p.prop.isPrimePow.pow e.succ_ne_zero
      have hmin : ((p : ℕ) ^ (e + 1)).minFac = p := by
        have hprime_mf := Nat.minFac_prime hpp.ne_one
        exact (Nat.prime_dvd_prime_iff_eq hprime_mf p.prop).1
          (hprime_mf.dvd_of_dvd_pow (Nat.minFac_dvd _))
      have hfac : ((p : ℕ) ^ (e + 1)).factorization p = e + 1 := by
        rw [p.prop.factorization_pow, Finsupp.single_eq_same]
      have hterm : G ((p : ℕ) ^ (e + 1)) =
          lambdaKResidueClass P.d 1 ((p : ℕ) ^ (e + 1)) *
            New.avgOver (P.N_gal D.towerExp) (fun j ↦
              (y / ((p : ℕ) ^ (e + 1) : ℕ) -
                D.weight (P.partnerOfEmb D.towerExp p (e + 1) j σ) : ℝ)⁺) := by
        dsimp only [G, primePowPartnerTerm]
        rw [dite_eq_left hpp]
        let _ : Fact ((p : ℕ) ^ (e + 1)).minFac.Prime := ⟨Nat.minFac_prime hpp.ne_one⟩
        congr 1
        rw [h_avg_congr hmin, hmin, hfac]
      have hlam : lambdaKResidueClass P.d 1 ((p : ℕ) ^ (e + 1)) =
          Real.log (p : ℕ) * (1 - chiK P.d ((p : ℕ) ^ (e + 1))) := by
        simp [lambdaKResidueClass, Unique.eq_default, vonMangoldt_apply_pow e.succ_ne_zero,
          vonMangoldt_apply_prime p.prop]
      rw [hterm, hlam, cast_pow]
      ring
    have h_tsum_emb (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p) :
        D.localPrimeSumOfEmb p j y σ =
          ∑ e ∈ range ⌈D.x₁⌉₊, (1 - chiK P.d ((p : ℕ) ^ (e + 1))) / 2 *
            (y / (p : ℕ) ^ (e + 1) - D.weight (P.partnerOfEmb D.towerExp p (e + 1) j σ))⁺ := by
      rw [D.localPrimeSumOfEmb_eq_tsum j y σ]
      refine tsum_eq_sum fun e he ↦ ?_
      rw [D.posPart_div_sub_weight_eq_zero hy (h_pow_large p e he), mul_zero]
    have h_tsum_G :
        ∑' e : ℕ, G ((p : ℕ) ^ (e + 1)) = ∑ e ∈ range ⌈D.x₁⌉₊, G ((p : ℕ) ^ (e + 1)) := by
      refine tsum_eq_sum fun e he ↦ ?_
      rw [h_G_pow e]
      have hzero : (fun j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p ↦
          (y / (p : ℕ) ^ (e + 1) - D.weight (P.partnerOfEmb D.towerExp p (e + 1) j σ) : ℝ)⁺) =
          fun _ ↦ 0 :=
        funext fun j ↦ D.posPart_div_sub_weight_eq_zero hy (h_pow_large p e he) _
      rw [hzero, New.avgOver_zero', mul_zero, mul_zero, zero_mul]
    rw [h_tsum_G, funext h_tsum_emb, avgOver_finset_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [h_G_pow e, New.avgOver_smul]
  calc
    D.primeSum y σ = ∑ ν ∈ .Icc 1 D.a, G ν := rfl
    _ = ∑' ν, G ν := (tsum_eq_sum h_outside).symm
    _ = ∑' (p : Primes) (e : ℕ), G ((p : ℕ) ^ (e + 1)) :=
      tsum_eq_tsum_primes_of_support_subset_prime_powers h_summable h_support
    _ = ∑ p ∈ finsetPrimes (range U), ∑' e, G ((p : ℕ) ^ (e + 1)) := by
      refine tsum_eq_sum fun p hp ↦ (tsum_congr fun e ↦ h_large _ ?_).trans tsum_zero
      exact (hU.trans (not_lt.1 fun h ↦ hp (mem_finsetPrimes.2 (mem_range.2 h)))).trans
        (Nat.le_self_pow e.succ_ne_zero _)
    _ = ∑ p ∈ finsetPrimes (range U),
          2 * New.avgOver (P.N_gal D.towerExp) (fun j ↦ D.localPrimeSumOfEmb p j y σ) *
            Real.log (p : ℕ) :=
      sum_congr rfl fun p _ ↦ (h_prime p).symm

/-- The number `D.localPrimeSumTotal p` is nonnegative. -/
lemma localPrimeSumTotal_nonneg (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    0 ≤ D.localPrimeSumTotal p := by
  refine sum_nonneg fun σ _ ↦ mul_nonneg (piPrimeValuation_pos P.d p).le (tsum_nonneg fun e ↦ ?_)
  positivity

/-- Explicit-embedding variant of `localPrimeSumTotal_nonneg`. -/
lemma localPrimeSumTotalOfEmb_nonneg (p : ℕ) [Fact p.Prime]
    (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl p) :
    0 ≤ D.localPrimeSumTotalOfEmb p j := by
  refine sum_nonneg fun σ _ ↦ mul_nonneg (piPrimeValuation_pos P.d p).le (tsum_nonneg fun e ↦ ?_)
  positivity

/-- For every finite set `T` of primes,
`∑_{p ∈ T} 2 • (avgOver (P.N_gal D.towerExp) (D.localPrimeSumTotalOfEmb p) * log p) ≤ ∑_τ D.primeSum κ(τ) τ`. -/
lemma sum_avgOver_localPrimeSumTotalOfEmb_mul_log_le (T : Finset Primes) :
    ∑ p ∈ T, 2 • (New.avgOver (P.N_gal D.towerExp) (D.localPrimeSumTotalOfEmb p) *
        Real.log (p : ℕ)) ≤
      ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  obtain ⟨U, hU⟩ : ∃ U : ℕ, (T.image Subtype.val).sup id ⊔ ⌈D.x₁⌉₊ < U := exists_gt _
  have h_subset : T ⊆ finsetPrimes (range U) := fun p hp ↦ by
    rw [mem_finsetPrimes, mem_range]
    exact (le_sup (f := id) (mem_image_of_mem Subtype.val hp)).trans_lt (le_sup_left.trans_lt hU)
  have h_prime_sum (τ : D.Φ) : D.primeSum (D.weight τ) τ =
      ∑ p ∈ finsetPrimes (range U),
        2 * New.avgOver (P.N_gal D.towerExp) (fun j ↦ D.localPrimeSumOfEmb p j (D.weight τ) τ) *
          Real.log (p : ℕ) :=
    D.primeSum_eq_sum_avgOver_localPrimeSumOfEmb (le_sup_right.trans hU.le) τ D.le_of_hasLogBound
  have h_avg_nonneg (p : Primes) :
      0 ≤ New.avgOver (P.N_gal D.towerExp) (D.localPrimeSumTotalOfEmb p) := by
    rw [← New.avgOver_zero' (Ω := PadicAlgCl p) (P.N_gal D.towerExp)]
    exact New.avgOver_mono fun j ↦ D.localPrimeSumTotalOfEmb_nonneg p j
  have h_tot (p : Primes) :
      New.avgOver (P.N_gal D.towerExp) (D.localPrimeSumTotalOfEmb p) =
        ∑ τ : D.Φ, New.avgOver (P.N_gal D.towerExp)
          (fun j ↦ D.localPrimeSumOfEmb p j (D.weight τ) τ) :=
    avgOver_finset_sum univ (fun τ j ↦ D.localPrimeSumOfEmb p j (D.weight τ) τ)
  calc ∑ p ∈ T, 2 • (New.avgOver (P.N_gal D.towerExp) (D.localPrimeSumTotalOfEmb p) *
          Real.log (p : ℕ))
      ≤ ∑ p ∈ finsetPrimes (range U),
          2 • (New.avgOver (P.N_gal D.towerExp) (D.localPrimeSumTotalOfEmb p) *
            Real.log (p : ℕ)) :=
        sum_le_sum_of_subset_of_nonneg h_subset fun p _ _ ↦
          nsmul_nonneg (mul_nonneg (h_avg_nonneg p) (Real.log_natCast_nonneg (p : ℕ))) 2
    _ = ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
        simp only [h_prime_sum, h_tot, sum_mul, mul_sum, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
        exact sum_comm

/-- The `Finset Nat.Primes` version of `D.smallNonsplitPrimes`. -/
def smallNonsplitPrimes' : Finset Primes := finsetPrimes D.smallNonsplitPrimes

lemma mem_smallNonsplitPrimes' {l : Primes} :
    l ∈ D.smallNonsplitPrimes' ↔ (l : ℕ) ∈ D.smallNonsplitPrimes :=
  mem_finsetPrimes

/-! ### Rows of the diagrams, the norm of `piMBar` and the size of jets -/

/-- The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of
columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next
`k - 1` rows, and `0` for the others. -/
def rowMainLength (τ : D.Φ) (i : ℕ) : ℕ :=
  if i = 0 then D.columnCount τ 1 else if i < D.k then D.weight τ else 0

/-- The number of boxes by which row `i` of a lift diagram may exceed its main length:
`b + offWeight + halfGap ^ 2` for the first row (`i = 0`) and `halfGap ^ 2` for the others. Here
`b = D.natB`, `offWeight = ⌊a / ⌊x₁⌋⌋` and `halfGap = D.r ^ 8` is half the gap `D.gap`. -/
def rowSlack (i : ℕ) : ℕ :=
  (if i = 0 then D.natB + D.offWeight else 0) + D.halfGap ^ 2

/-- The admissible data `D` give the number `m` of lifts, the rank `k` of the first space, index
sets `D.X j` of sizes `n_j = k + j (t + 1)`, and a weight `κ = D.weight` on the set `D.Φ` of
infinite places of the field `D.E`, with values at least `a / x₁`. For a place `τ` the number
`D.columnCount τ h` is the number of columns of height `h` in the highest weight at `τ` of the forms
on the definite space of rank `n_j`. Let `j < m`, and take the Young diagram at `τ` with these
columns for all `h < n_{j+1}`. Then row `i`, counted from `0`, has length at most
`D.rowMainLength τ i + D.rowSlack i`. -/
lemma diagramWeight_le_rowMainLength_add_rowSlack {j : ℕ} (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
    diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) ≤
      D.rowMainLength τ i + D.rowSlack i := by
  have h_rows : (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) ≤
      if i = 0 then (D.columnCount τ 1 + D.liftWeight (j + 1) τ : ℤ)
      else if i < D.k then (D.liftWeight (j + 1) τ : ℤ) else (D.m * D.gap : ℕ) := by
    rw [cast_diagramWeight_columnCount, columnCount_one, Nat.cast_mul]
    exact D.liftDiagram_le τ hj i
  have h_weight : D.liftWeight (j + 1) τ ≤ D.weight τ + D.m * D.gap + D.halfGap := by
    grw [liftWeight_eq, show j + 1 ≤ D.m from hj]
  have h_weight_le_natB : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  have h_gap_le : D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  rw [rowMainLength, rowSlack]
  -- In each of the three ranges of `i` the bound is linear in the four facts above.
  split_ifs at h_rows ⊢ <;> omega

/-- The integer `D.piMBar` of `K ⊆ ℂ` has norm `M = D.M`, so the image of its conjugate under any
automorphism `σ` of `ℂ` has squared absolute value `M`. -/
lemma norm_map_star_piMBar_sq (σ : ℂ ≃+* ℂ) : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M := by
  let ι : P.K →+* ℂ := σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)
  have hι (z : P.K) : ι z = σ (star z.val) := rfl
  have h_norm : (D.piMBar : P.K) * star (D.piMBar : P.K) = D.M := by
    simpa [M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star
  have h_conj : ‖ι (star (D.piMBar : P.K))‖ = ‖ι D.piMBar‖ := by simp
  calc ‖σ (star (D.piMBar : P.K).val)‖ ^ 2
    _ = ‖ι D.piMBar‖ * ‖ι (star (D.piMBar : P.K))‖ := by rw [h_conj, hι, sq]
    _ = D.M := by rw [← norm_mul, ← map_mul, h_norm, map_natCast, Complex.norm_natCast]

/-- Let `M = D.M = p₀ p₁` be the product of the two level primes of the data, let `E = D.E` and let
`Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`, with `γ` Euler's constant and
`rd_E` the root discriminant of `E`. For `l ≤ r + e` the jet size
`D.jetSize l = log l! + l log (M / Ω)`, which measures a derivative of order `l`, is at most
`D.jetSize r + e (log (r + e + 1) + log (M / Ω))`. -/
lemma jetSize_le_add {l r e : ℕ} (hl : l ≤ r + e) :
    D.jetSize l ≤
      D.jetSize r + (Real.log (↑(r + e) + 1) + Real.log (D.M / P.bigOmega D.towerExp)) * e := by
  -- `(r + e)!` is `r!` times `e` factors, each at most `r + e + 1`.
  have h_fact : l ! ≤ r ! * (r + e + 1) ^ e := calc
    l ! ≤ (r + e)! := factorial_le hl
    _ = r ! * (r + 1).ascFactorial e := (factorial_mul_ascFactorial r e).symm
    _ ≤ _ := by grw [ascFactorial_le_pow_add, (r + e).le_succ]
  have h_log_fact : Real.log l ! ≤ Real.log r ! + e * Real.log (↑(r + e) + 1) := by
    simpa (disch := positivity) [log_mul] using log_le_log (by positivity) (cast_le.2 h_fact)
  have h_linear : l * Real.log (D.M / P.bigOmega D.towerExp) ≤
      (r + e) * Real.log (D.M / P.bigOmega D.towerExp) :=
    mul_le_mul_of_nonneg_right (mod_cast hl) (log_nonneg D.le_of_hasLogBound)
  rw [jetSize, jetSize]
  linarith

/-! ### Class counts -/

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
number `m = D.m` of lifts and the rank `n_m = D.n D.m` of the last lift. Let `G ≥ 1` be an integer,
`n` an index set of size at most `2 n_m`, and `G_f` the finite adelic unitary group over `E` of the
form `∑_{i ∈ n} z_i \bar z_i`. If a subgroup `K` of `G_f` contains the principal congruence subgroup
of level `G`, then there are at most `exp (x ^ 29 (1 + log G))` double cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp_mul_log {n : Type} [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf D.E n)} (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : principalLevel n (G : 𝓞 D.E) ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + Real.log G)) := by
  have : Fact ((G : 𝓞 D.E) ≠ 0) := ⟨NeZero.out⟩
  have h_index_ne : (principalLevel n (G : 𝓞 D.E)).relIndex (stdLevel D.E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel D.E n)).FiniteIndex :=
    ⟨fun h_zero ↦ h_index_ne (relIndex_eq_zero_of_le_left hK h_zero)⟩
  -- Bound the classes by the standard-level class number times the relative index,
  -- then insert the principal-level index and class-number bounds and take logarithms.
  grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (stdLevel D.E n) K),
    card_prod, ← index, ← relIndex, relIndex_le_of_le_left hK h_index_ne,
    relIndex_principalLevel_le NeZero.out, Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    finrank_eq_two_mul_card_infinitePlace, card_stdClasses_le P.conductor_mem_differentIdeal,
    shortBasisConst, hn, hn, ← le_exp_of_log_le] <;>
    simp only [← mul_assoc, cast_mul, cast_pow, ne_eq, ne, not_false_eq_true, log_mul,
      Real.log_pow, mul_add, mul_one, NeZero.pos]
  -- The remaining logarithmic terms are controlled by the admissible data.
  gcongr <;> exact D.le_of_hasLogBound

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
level primes with product `M = D.M`, a further prime level `N = D.N`, and integers `D.piM`, `D.piN`
of `E` whose products with their conjugates are `M` and `N`. Let `n` be an index set with at most
`n_m = D.n D.m` elements and `G_f` the finite adelic unitary group over `E` of the form
`∑_{i ∈ n} z_i \bar z_i`, with group `Γ` of rational points. If a subgroup `K` of `G_f` contains the
principal congruence subgroup of level `D.piM * D.piN`, then there are at most `exp (x ^ 30)` double
cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM * D.piN) ≤ K) (hn : Fintype.card n ≤ D.n D.m) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 30) := by
  -- `K` contains the principal level of `M * N`, which is `piM * piN` times its conjugate.
  have h_dvd : D.piM * D.piN ∣ ↑(D.M * D.N) := by
    simp [← piM_mul_star, ← piN_mul_star, mul_dvd_mul]
  calc (Nat.card (StdClasses K) : ℝ)
    _ ≤ exp (D.x ^ 29 * (1 + .log ↑(D.M * D.N))) := D.card_stdClasses_le_exp_mul_log _
      (by lia) ((principalLevel_le_of_dvd h_dvd).trans hK)
    _ ≤ exp (D.x ^ 30) := by simpa using D.le_of_hasLogBound

/-! ### The sum of the allowed losses -/

/-- The allowed loss at `p` without the ramified prime: it is `2 · D.loss p` for a non-split prime
`p < x₁`, else `2 m f b` if `p` is the level `N`, and `0` otherwise. -/
def baseAllowedLoss (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.loss p else if p = D.N then (2 * D.m * D.f * D.b : ℝ) else
    0

/-- The allowed loss at `p`: `D.baseAllowedLoss p`, plus `D.lossAtD p` at a non-split prime
`p < x₁` (nonzero only at the ramified prime `p = d`). -/
def allowedLoss (p : ℕ) : ℝ :=
  D.baseAllowedLoss p + if p ∈ D.smallNonsplitPrimes then D.lossAtD p else 0

lemma allowedLoss_of_mem {p : ℕ} (h : p ∈ D.smallNonsplitPrimes) :
    D.allowedLoss p = 2 * D.loss p + D.lossAtD p := by
  simp [allowedLoss, baseAllowedLoss, h]

lemma allowedLoss_of_notMem {p : ℕ} (h : p ∉ D.smallNonsplitPrimes) :
    D.allowedLoss p = if p = D.N then (2 * D.m * D.f * D.b : ℝ) else 0 := by
  simp [allowedLoss, baseAllowedLoss, h]

lemma allowedLoss_nonneg (p : ℕ) : 0 ≤ D.allowedLoss p := by
  have h1 : 0 ≤ D.baseAllowedLoss p := by
    unfold baseAllowedLoss loss
    positivity
  have h2 := D.lossAtD_nonneg p
  unfold allowedLoss
  split_ifs <;> linarith

/-- If `p ≥ 2` satisfies `D.IsPlusMinusOneModLifts p`, that is `p ≡ ±1` modulo the number `m = D.m`
of lifts, then `p = m c ± 1` for some `c` with `1 ≤ c ≤ p` and `m ≤ 2 p / c`. -/
lemma exists_mul_sub_one_eq_or_mul_add_one_eq {p : ℕ} (hp : 2 ≤ p)
    (hp_mod : D.IsPlusMinusOneModLifts p) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ p ∧ D.m ≤ 2 * p / c ∧ (D.m * c - 1 = p ∨ D.m * c + 1 = p) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, D.m * c = p + 1 ∨ D.m * c + 1 = p := by
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := hp_mod <;> exact ⟨c, by omega⟩
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h_two : 2 * c ≤ D.m * c := Nat.mul_le_mul_right c
    (le_trans (by norm_num) D.ten_thousand_le_m)
  exact ⟨c, hc_pos, by omega, (Nat.le_div_iff_mul_le hc_pos).2 (by omega), by omega⟩

/-- The admissible data `D` give a real number `x₁`, integers `x`, `b`, `a = x b`, `m`, a prime `N`
and a field `D.E` with `f` infinite places that contains `K = ℚ(√-d)`, for the prime `d = P.d`. For
every finite set `U` of natural numbers, the sum over `p ∈ U` of the allowed loss at `p` times
`log p`, without the ramified prime, is at most `D.errorUnit / 2`. -/
lemma sum_baseAllowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.baseAllowedLoss p * Real.log p ≤ D.errorUnit / 2 := by
  classical
  -- Each term is at most `T / c` for some `1 ≤ c ≤ x₁`, and each `c` serves at most the four
  -- numbers `N`, `m c - 1`, `c`, `m c + 1`. So the sum is at most `4 T` times a harmonic sum.
  -- The last factor `2` of `T` comes from `m ≤ 2 p / c` for `p = m c ± 1`.
  let T : ℝ := 2 * D.f * D.a * D.logB ^ 2 * D.logX₁ * 2
  let J : Finset (ℕ × ℕ) := Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4
  -- `served (c, r)` is the `r`-th of the four numbers served by `c`.
  let served : ℕ × ℕ → ℕ := fun (c, r) ↦ [D.N, D.m * c - 1, c, D.m * c + 1][r]!
  have h_logX₁_nonneg : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have h_single {p c r : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ ⌊D.x₁⌋₊) (hr : r < 4)
      (h_served : served (c, r) = p) : T / c ≤ ∑ u ∈ J with served u = p, T / u.1 :=
    single_le_sum (f := fun u : ℕ × ℕ ↦ T / u.1) (a := (c, r)) (fun u _ ↦ by positivity)
      (by simp [J, hc_pos, hc_le, hr, h_served])
  have h_term (p : ℕ) : D.baseAllowedLoss p * .log p ≤ ∑ u ∈ J with served u = p, T / u.1 := by
    rw [baseAllowedLoss]
    split_ifs with hp hN
    · -- A non-split prime `p < x₁`: take `c = p`, or `c` with `p = m c ± 1` if `p ≡ ±1` mod `m`.
      obtain ⟨hp_lt, hp_prime, -⟩ : p < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1 := by
        simpa [lt_ceil] using hp
      obtain ⟨c, r, hc_pos, hc_le, hr, h_served, h_factor⟩ : ∃ c r : ℕ, 1 ≤ c ∧ c ≤ p ∧ r < 4 ∧
          served (c, r) = p ∧ (if D.IsPlusMinusOneModLifts p then D.m else 1) ≤ 2 * p / c := by
        split_ifs with hp_mod
        · obtain ⟨c, hc_pos, hc_le, h_factor, h_eq | h_eq⟩ :=
            D.exists_mul_sub_one_eq_or_mul_add_one_eq hp_prime.two_le hp_mod
          exacts [⟨c, 1, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩,
            ⟨c, 3, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩]
        · exact ⟨p, 2, hp_prime.pos, le_rfl, by norm_num, rfl, by simp [hp_prime.pos]⟩
      have hp_pos : (0 : ℝ) < p := cast_pos.2 hp_prime.pos
      have h_log_p : Real.log p ≤ D.logX₁ := by grw [hp_lt, log_exp]
      calc 2 * D.loss p * Real.log p
        _ ≤ 2 * (D.f * D.logB ^ 2 * (D.a / p * (↑(2 * p) / c))) * D.logX₁ := by
          grw [loss, h_factor, h_log_p, cast_div_le]
        _ = T / c := by simp [field]
        _ ≤ _ := h_single hc_pos (hc_le.trans (le_floor hp_lt.le)) hr h_served
    · -- The level `N` takes `c = 1`.
      calc 2 * D.m * D.f * D.b * Real.log p
        _ ≤ T / (1 : ℕ) := by
          rw [hN]
          exact D.le_of_hasLogBound (by grind [log_nonneg, scale_inequalities])
        _ ≤ _ := h_single (r := 0) le_rfl (le_floor (by simpa)) (by norm_num) hN.symm
    · exact (zero_mul _).trans_le (by positivity)
  have h_harmonic : ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  calc ∑ p ∈ U, D.baseAllowedLoss p * .log p
    _ ≤ ∑ u ∈ J, T / u.1 := by grw [sum_le_sum fun p _ ↦ h_term p,
      sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (4 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (4 * (1 + D.logX₁)) := by gcongr
    _ ≤ D.errorUnit / 2 := D.le_of_hasLogBound

/-- The admissible data `D` give a real number `x₁`, integers `x`, `b`, `a = x b`, `m`, a prime `N`
and a field `D.E` with `f` infinite places that contains `K = ℚ(√-d)`, for the prime `d = P.d`. For
every finite set `U` of natural numbers, the sum over `p ∈ U` of the allowed loss at `p` times
`log p` is at most `D.errorUnit = f a (log b)³`. The ramified prime `d ≤ x⁴` adds at most
`f m (b + x⁶⁰) log d ≤ 4 f m (b + x⁶⁰) log x`, far below `D.errorUnit / 2`. -/
lemma sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ D.errorUnit := by
  classical
  set G : ℝ := D.f * D.m * (D.b + D.x ^ 60) * (4 * D.logX₁) with hG
  obtain ⟨hsc1, hsc2, hsc3, -, -⟩ := D.scale_inequalities
  have hcB : 0 ≤ P.constantBound := by unfold Parameters.constantBound; positivity
  have hlogB : 0 ≤ Real.log D.logB := by linarith
  have hlogX : 0 ≤ D.logX := by linarith
  have hd_log : Real.log P.d ≤ 4 * D.logX₁ := by
    have h1 : (1 : ℝ) ≤ P.d := by exact_mod_cast P.d_prime.one_lt.le
    calc Real.log P.d ≤ Real.log (Real.exp (4 * D.logX)) := Real.log_le_log (by linarith) D.d_le
      _ = 4 * D.logX := Real.log_exp _
      _ ≤ 4 * D.logX₁ := by linarith
  have hd_log0 : 0 ≤ Real.log P.d := Real.log_nonneg (by exact_mod_cast P.d_prime.one_lt.le)
  have h_extra (p : ℕ) : (if p ∈ D.smallNonsplitPrimes then D.lossAtD p else 0) * Real.log p ≤
      if p = P.d then G else 0 := by
    by_cases hp : p = P.d
    · subst hp
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      have h0 := D.lossAtD_nonneg P.d
      have hle : (if P.d ∈ D.smallNonsplitPrimes then D.lossAtD P.d else 0) ≤ D.lossAtD P.d := by
        split_ifs <;> linarith
      have hval : D.lossAtD P.d = D.f * D.m * (D.b + D.x ^ 60) := by simp [lossAtD]
      calc (if P.d ∈ D.smallNonsplitPrimes then D.lossAtD P.d else 0) * Real.log P.d
          ≤ D.lossAtD P.d * Real.log P.d := mul_le_mul_of_nonneg_right hle hd_log0
        _ ≤ D.lossAtD P.d * (4 * D.logX₁) := mul_le_mul_of_nonneg_left hd_log h0
        _ = G := by rw [hval]
    · simp [D.lossAtD_of_ne hp, hp]
  have hG0 : 0 ≤ G := by
    have : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
    positivity
  have h_sum_extra : ∑ p ∈ U, (if p ∈ D.smallNonsplitPrimes then D.lossAtD p else 0) * Real.log p ≤
      G := by
    calc _ ≤ ∑ p ∈ U, (if p = P.d then G else 0) := sum_le_sum fun p _ ↦ h_extra p
      _ ≤ G := by rw [sum_ite_eq']; split_ifs <;> linarith
  have hG_le : G ≤ D.errorUnit / 2 := by
    have h : D.f * D.m * (D.b + D.x ^ 60) * (4 * D.logX₁) ≤ D.errorUnit / 2 := D.le_of_hasLogBound
    exact h
  have h_base := D.sum_baseAllowedLoss_mul_log_le U
  calc ∑ p ∈ U, D.allowedLoss p * Real.log p
      = ∑ p ∈ U, D.baseAllowedLoss p * Real.log p +
          ∑ p ∈ U, (if p ∈ D.smallNonsplitPrimes then D.lossAtD p else 0) * Real.log p := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun p _ ↦ by rw [allowedLoss, add_mul]
    _ ≤ D.errorUnit / 2 + D.errorUnit / 2 := add_le_add h_base (h_sum_extra.trans hG_le)
    _ = D.errorUnit := by ring

/-! ### The finite-level rational gain divisor -/

open scoped Classical in
/-- The finite-level rational gain divisor `𝔤` (H1 §4.2) of level `P.N_gal D.towerExp`, supported
on `D.smallNonsplitPrimes ∪ {D.N}`, with exponent `⌊D.gainOfEmb l j - D.allowedLoss l⌋`. -/
def gainDivisor : New.GainDivisor where
  level := P.N_gal D.towerExp
  support := finsetPrimes (D.smallNonsplitPrimes ∪ {D.N})
  val l j :=
    if l ∈ finsetPrimes (D.smallNonsplitPrimes ∪ {D.N}) then
      (⌊D.gainOfEmb l j - D.allowedLoss l⌋ : ℚ)
    else 0
  val_eq_zero _ hl _ := ite_eq_right hl

lemma mem_gainDivisor_support {l : Primes} :
    l ∈ D.gainDivisor.support ↔ (l : ℕ) ∈ D.smallNonsplitPrimes ∪ {D.N} :=
  mem_finsetPrimes

lemma gainDivisor_val_eq_floor {l : Primes} (hl : l ∈ D.gainDivisor.support)
    (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl l) :
    D.gainDivisor.val l j = (⌊D.gainOfEmb l j - D.allowedLoss l⌋ : ℚ) := by
  classical
  exact ite_eq_left hl

/-- Lower bound for `D.gainDivisor.degree`: subtracting `D.errorUnit + D.b` from the averaged
gains over `D.smallNonsplitPrimes'` is at most `D.gainDivisor.degree`. -/
lemma sum_avgOver_gainOfEmb_mul_log_sub_le_gainDivisor_degree :
    ∑ l ∈ D.smallNonsplitPrimes',
        New.avgOver (P.N_gal D.towerExp) (D.gainOfEmb l) * Real.log (l : ℕ) -
        D.errorUnit - D.b ≤
      D.gainDivisor.degree := by
  have h_sub : D.smallNonsplitPrimes' ⊆ D.gainDivisor.support := fun l hl ↦
    D.mem_gainDivisor_support.2 (mem_union_left _ (D.mem_smallNonsplitPrimes'.1 hl))
  have h_gain_eq :
      ∑ l ∈ D.smallNonsplitPrimes',
          New.avgOver (P.N_gal D.towerExp) (D.gainOfEmb l) * Real.log (l : ℕ) =
        ∑ l ∈ D.gainDivisor.support,
          New.avgOver (P.N_gal D.towerExp) (D.gainOfEmb l) * Real.log (l : ℕ) := by
    refine sum_subset h_sub fun l hl hnot ↦ ?_
    have hlN : (l : ℕ) = D.N := by
      have hu := D.mem_gainDivisor_support.1 hl
      rw [mem_union, mem_singleton] at hu
      exact hu.resolve_left (mt D.mem_smallNonsplitPrimes'.2 hnot)
    have hzero : D.gainOfEmb l = fun _ ↦ 0 :=
      funext fun j ↦ D.gainOfEmb_eq_zero j (.inr (hlN ▸ D.le_of_hasLogBound))
    rw [hzero, New.avgOver_zero', zero_mul]
  have h_term (l : Primes) (hl : l ∈ D.gainDivisor.support) :
      (New.avgOver (P.N_gal D.towerExp) (D.gainOfEmb l) - D.allowedLoss l - 1) * Real.log (l : ℕ) ≤
        New.avgOver (P.N_gal D.towerExp) (fun j ↦ (D.gainDivisor.val l j : ℝ)) * Real.log (l : ℕ) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg (l : ℕ))
    have h_pt (j : P.N_gal D.towerExp →ₐ[ℚ] PadicAlgCl l) :
        D.gainOfEmb l j - D.allowedLoss l - 1 ≤ (D.gainDivisor.val l j : ℝ) := by
      rw [D.gainDivisor_val_eq_floor hl j, Rat.cast_intCast]
      exact (Int.sub_one_lt_floor _).le
    have h_avg := New.avgOver_mono h_pt
    have h_lhs : New.avgOver (P.N_gal D.towerExp) (fun j ↦ D.gainOfEmb l j - D.allowedLoss l - 1) =
        New.avgOver (P.N_gal D.towerExp) (D.gainOfEmb l) - D.allowedLoss l - 1 := by
      simp only [sub_eq_add_neg, New.avgOver_add, New.avgOver_const]
    linarith
  have h_all_prime : ∀ l ∈ D.smallNonsplitPrimes ∪ {D.N}, l.Prime := fun l hl ↦ by
    rcases mem_union.1 hl with h | h
    · exact (mem_filter.1 h).2.1
    · exact (mem_singleton.1 h) ▸ D.N_prime
  have h_sum_log_le : ∑ l ∈ D.gainDivisor.support, Real.log (l : ℕ) ≤ D.b := by
    have h_eq : ∑ l ∈ D.gainDivisor.support, Real.log (l : ℕ) =
        ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, Real.log l := by
      change ∑ l ∈ finsetPrimes (D.smallNonsplitPrimes ∪ {D.N}), Real.log (l : ℕ) = _
      rw [sum_finsetPrimes (fun n : ℕ ↦ Real.log n), filter_true_of_mem h_all_prime]
    rw [h_eq]
    have h_N_notMem : D.N ∉ D.smallNonsplitPrimes := fun hN ↦
      (not_lt_of_ge (D.le_of_hasLogBound : D.x₁ ≤ D.N))
        (Nat.lt_ceil.1 (mem_range.1 (mem_filter.1 hN).1))
    have h_term_log : ∀ l ∈ D.smallNonsplitPrimes, Real.log l ≤ D.x₁ := fun l hl ↦
      (Real.log_le_sub_one_of_pos (Nat.cast_pos.2 (mem_filter.1 hl).2.1.pos)).trans <|
        (sub_le_self _ zero_le_one).trans (Nat.lt_ceil.1 (mem_range.1 (mem_filter.1 hl).1)).le
    have h_card : #D.smallNonsplitPrimes ≤ ⌈D.x₁⌉₊ :=
      (card_filter_le _ _).trans_eq (card_range _)
    calc ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, Real.log l
        = ∑ l ∈ D.smallNonsplitPrimes, Real.log l + Real.log D.N := by
          rw [sum_union (Finset.disjoint_singleton_right.2 h_N_notMem), sum_singleton]
      _ ≤ ⌈D.x₁⌉₊ * D.x₁ + Real.log D.N := by
          grw [sum_le_card_nsmul _ _ _ h_term_log, nsmul_eq_mul, h_card]
      _ ≤ D.b := D.le_of_hasLogBound
  have h_sum_loss_le : ∑ l ∈ D.gainDivisor.support, D.allowedLoss l * Real.log (l : ℕ) ≤
      D.errorUnit := by
    have h_eq : ∑ l ∈ D.gainDivisor.support, D.allowedLoss l * Real.log (l : ℕ) =
        ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.allowedLoss l * Real.log l := by
      change ∑ l ∈ finsetPrimes (D.smallNonsplitPrimes ∪ {D.N}),
        D.allowedLoss (l : ℕ) * Real.log (l : ℕ) = _
      rw [sum_finsetPrimes (fun n : ℕ ↦ D.allowedLoss n * Real.log n), filter_true_of_mem h_all_prime]
    rw [h_eq]
    exact D.sum_allowedLoss_mul_log_le _
  have h_total := sum_le_sum h_term
  simp only [sub_mul, one_mul, sum_sub_distrib] at h_total
  rw [h_gain_eq]
  change _ ≤ ∑ l ∈ D.gainDivisor.support,
    New.avgOver (P.N_gal D.towerExp) (fun j ↦ (D.gainDivisor.val l j : ℝ)) * Real.log (l : ℕ)
  linarith

end New.General.Data

end SizeEstimates

end
