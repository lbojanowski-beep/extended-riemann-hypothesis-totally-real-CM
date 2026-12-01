module

public import Lib.Analytic.PrimeSelection.Main
public import Lib.Analytic.EffectivePIT.QuadraticSplittingBridge
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
public import TauCeti.NumberTheory.NumberField.ResidueDegree
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# The twist family of a number field

For a number field `H` let `a_H(n) = primeVonMangoldtCoeff H univ n` be the `n`-th Dirichlet
coefficient of `-ζ'_H/ζ_H` (TauCeti; its partial sums are TauCeti's `primePsi H univ`). We prove

* `New.General.primeCoeff_le`: `0 ≤ a_H(n) ≤ [H:ℚ]² Λ(n)` (since only `a_H(n) ≪_H Λ(n)` is
  used, the quadratic factor in `[H:ℚ]` is harmless; compare the sharper `[H:ℚ] log p`). The
  contribution of the higher prime powers is `New.General.sum_filter_not_prime_vonMangoldt_mul_min_le`.
* `New.General.kroneckerSym_neg_eq_jacobiSym_all`: for `d ≡ 3 (mod 4)` and all `n : ℕ`, `(-d/n) = (n/d)`.
* `New.General.numberFieldTwistFamily H`: the twist family `c d n = a_H(n) (-d/n)` (the coefficients of
  `-L'_{H,d}/L_{H,d}`, `L_{H,d} = L_H(s, χ_{-d} ∘ N_{H/ℚ})`), with `β = a_H` and `g = [H:ℚ]²`,
  which plugs into `New.General.exists_good_prime`.
* `New.General.pntHyp_numberFieldTwistFamily`: discharges `PNTHyp (numberFieldTwistFamily H) q₀ a`
  from `Lib.EffectivePIT.lemma51_jacobiSym_PNT_input`, folding `{p ∣ discr H}` into `E`.
-/

@[expose] public section

open Finset ArithmeticFunction NumberField IsDedekindDomain TauCeti
open scoped nonZeroDivisors

noncomputable section

namespace New.General

variable (H : Type*) [Field H] [NumberField H]

/-- The Dirichlet coefficient `a_H(n)` of `-ζ'_H/ζ_H`. -/
def primeCoeff (n : ℕ) : ℝ := primeVonMangoldtCoeff H Set.univ n

lemma primeCoeff_nonneg (n : ℕ) : 0 ≤ primeCoeff H n := primeVonMangoldtCoeff_nonneg (K := H) _ n

lemma primeCoeff_zero : primeCoeff H 0 = 0 := by
  unfold primeCoeff; exact ArithmeticFunction.map_zero

/-- `a_H(n) ≤ [H:ℚ]² Λ(n)`: `a_H` vanishes off prime powers, and on `p^k` it is a
sum of at most `[H:ℚ]` terms `log N𝔭 ≤ [H:ℚ] log p` over primes `𝔭 ∣ p`. -/
theorem primeCoeff_le (n : ℕ) :
    primeCoeff H n ≤ (Module.finrank ℚ H : ℝ) ^ 2 * Λ n := by
  classical
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp_nat, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hp : p.Prime := hp_nat
    have hΛ : Λ (p ^ k) = Real.log p := by
      rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    let F : Finset ((Ideal (𝓞 H))⁰) :=
      (Ideal.absNormFiber (𝓞 H) (p ^ k)).filter (fun I ↦ IsPrimePow (I : Ideal (𝓞 H)))
    have hsum_eq : primeCoeff H (p ^ k) = ∑ I ∈ F, primeVonMangoldtWeight H Set.univ I := by
      rw [primeCoeff, primeVonMangoldtCoeff_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      split_ifs with hI
      · rfl
      · exact primeVonMangoldtWeight_eq_zero_of_not_isPrimePow hI
    let base : {I // I ∈ F} → HeightOneSpectrum (𝓞 H) :=
      fun I ↦ primePowerBase ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
    have hbase_p : ∀ I : {I // I ∈ F}, rationalPrimeBelow (base I) = p := fun I ↦ by
      let A : IdealPrimePower H := ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
      have hP_dvd_pk : Ideal.absNorm (primePowerBase A).asIdeal ∣ p ^ k := by
        have hN : (Ideal.absNorm (primePowerBase A).asIdeal) ^ primePowerExponent A = p ^ k := by
          rw [← map_pow, primePowerBase_pow_primePowerExponent A]
          exact Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp I.2).1
        rw [← hN]
        exact dvd_pow_self _ (primePowerExponent_pos A).ne'
      have hq_dvd_P : rationalPrimeBelow (primePowerBase A) ∣
          Ideal.absNorm (primePowerBase A).asIdeal := by
        rw [absNorm_eq_rationalPrimeBelow_pow]
        exact dvd_pow_self _ ((primePowerBase A).asIdeal.inertiaDeg_pos ℤ).ne'
      have hq_prime : (rationalPrimeBelow (primePowerBase A)).Prime :=
        prime_rationalPrimeBelow (primePowerBase A)
      exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp
        (hq_prime.dvd_of_dvd_pow (hq_dvd_P.trans hP_dvd_pk))
    -- Each term is `log N𝔭 ≤ [H:ℚ] log p`.
    have hterm_le : ∀ I ∈ F, primeVonMangoldtWeight H Set.univ I ≤
        (Module.finrank ℚ H : ℝ) * Real.log p := fun I hI ↦ by
      let A : IdealPrimePower H := ⟨I, (Finset.mem_filter.mp hI).2⟩
      have hb : rationalPrimeBelow (primePowerBase A) = p := hbase_p ⟨I, hI⟩
      rw [primeVonMangoldtWeight_univ,
        IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow (prime_primePowerBase A)
          (primePowerExponent_pos A) (primePowerBase_pow_primePowerExponent A), Complex.ofReal_re]
      have hdvd := (primePowerBase A).absNorm_dvd_rationalPrimeBelow_pow_finrank
      rw [hb] at hdvd
      have hle : Ideal.absNorm (primePowerBase A).asIdeal ≤ p ^ Module.finrank ℚ H :=
        Nat.le_of_dvd (pow_pos hp.pos _) hdvd
      have hpos : 0 < Ideal.absNorm (primePowerBase A).asIdeal :=
        Nat.pos_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos hdvd (pow_pos hp.pos _)))
      calc Real.log (Ideal.absNorm (primePowerBase A).asIdeal)
          ≤ Real.log ((p : ℝ) ^ Module.finrank ℚ H) :=
            Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
        _ = (Module.finrank ℚ H : ℝ) * Real.log p := Real.log_pow _ _
    -- There are at most `[H:ℚ]` terms.
    have hbase_inj : Function.Injective base := by
      intro I₁ I₂ heq
      let A₁ : IdealPrimePower H := ⟨I₁.1, (Finset.mem_filter.mp I₁.2).2⟩
      let A₂ : IdealPrimePower H := ⟨I₂.1, (Finset.mem_filter.mp I₂.2).2⟩
      have hB : primePowerBase A₁ = primePowerBase A₂ := heq
      have hN₁ : (Ideal.absNorm (primePowerBase A₁).asIdeal) ^ primePowerExponent A₁ = p ^ k := by
        rw [← map_pow, primePowerBase_pow_primePowerExponent A₁]
        exact Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp I₁.2).1
      have hN₂ : (Ideal.absNorm (primePowerBase A₂).asIdeal) ^ primePowerExponent A₂ = p ^ k := by
        rw [← map_pow, primePowerBase_pow_primePowerExponent A₂]
        exact Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp I₂.2).1
      rw [hB] at hN₁
      have hE : primePowerExponent A₁ = primePowerExponent A₂ :=
        Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm (primePowerBase A₂))
          (hN₁.trans hN₂.symm)
      have hA : A₁ = A₂ := idealPrimePower_eq_of_base_eq_of_exponent_eq hB hE
      exact Subtype.ext (congrArg (fun A : IdealPrimePower H ↦ A.val) hA)
    have hcard_le : F.card ≤ Module.finrank ℚ H := by
      let S : Finset (HeightOneSpectrum (𝓞 H)) := F.attach.image base
      have h1 : F.card = S.card := by
        rw [Finset.card_image_of_injective _ hbase_inj, Finset.card_attach]
      have h2 : S.filter (fun P ↦ rationalPrimeBelow P = p) = S := by
        rw [Finset.filter_eq_self]
        intro P hP
        obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
        exact hbase_p I
      rw [h1, ← h2]
      exact card_filter_rationalPrimeBelow_le_finrank S p
    rw [hsum_eq, hΛ]
    calc ∑ I ∈ F, primeVonMangoldtWeight H Set.univ I
        ≤ ∑ _I ∈ F, (Module.finrank ℚ H : ℝ) * Real.log p := Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ) * ((Module.finrank ℚ H : ℝ) * Real.log p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ H : ℝ) * ((Module.finrank ℚ H : ℝ) * Real.log p) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
      _ = (Module.finrank ℚ H : ℝ) ^ 2 * Real.log p := by ring
  · rw [primeCoeff, primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hpp]
    exact mul_nonneg (by positivity) vonMangoldt_nonneg

/-- For `d ≡ 3 (mod 4)` and every `n : ℕ` (odd or even), `(-d/n) = (n/d)`. -/
theorem kroneckerSym_neg_eq_jacobiSym_all {d : ℕ} (hd : d % 4 = 3) (n : ℕ) :
    kroneckerSym (-(d : ℤ)) n = jacobiSym (n : ℤ) d := by
  simpa [Int.natAbs_neg] using
    TauCeti.kroneckerSym_eq_jacobiSym_natAbs (D := -(d : ℤ))
      (Int.modEq_iff_dvd.mpr ⟨((d + 1) / 4 : ℕ), by omega⟩) (n : ℤ)

/-- For `d ≡ 3 (mod 4)` and odd `n`, `(-d/n) = (n/d)`. -/
theorem kroneckerSym_neg_eq_jacobiSym {d n : ℕ} (hd : d % 4 = 3) (_hn : Odd n) :
    kroneckerSym (-(d : ℤ)) n = jacobiSym n d :=
  kroneckerSym_neg_eq_jacobiSym_all hd n

/-- The twist coefficients `c d n = a_H(n) (-d/n)`. -/
def twistCoeff (d n : ℕ) : ℝ := primeCoeff H n * (kroneckerSym (-(d : ℤ)) n : ℝ)

/-- **The twist family of a number field `H`**: `c d n = a_H(n) (-d/n)`, `β = a_H`,
`g = [H:ℚ]²`. -/
def numberFieldTwistFamily : TwistFamily where
  c := twistCoeff H
  β := primeCoeff H
  g := (Module.finrank ℚ H : ℝ) ^ 2
  c_zero d := by simp [twistCoeff, primeCoeff_zero]
  abs_c_le d n := by
    rw [twistCoeff, abs_mul, abs_of_nonneg (primeCoeff_nonneg H n)]
    have hk : |(kroneckerSym (-(d : ℤ)) n : ℝ)| ≤ 1 := by
      rcases kroneckerSym_trichotomy (-(d : ℤ)) n with h | h | h <;> simp [h]
    calc primeCoeff H n * |(kroneckerSym (-(d : ℤ)) n : ℝ)| ≤ primeCoeff H n * 1 :=
          mul_le_mul_of_nonneg_left hk (primeCoeff_nonneg H n)
      _ ≤ (Module.finrank ℚ H : ℝ) ^ 2 * Λ n := by rw [mul_one]; exact primeCoeff_le H n
  c_prime d p _ hd4 hp hp2 := by
    rw [twistCoeff, kroneckerSym_neg_eq_jacobiSym hd4 (hp.odd_of_ne_two hp2)]
  abs_β_le p hp := by
    rw [abs_of_nonneg (primeCoeff_nonneg H p)]
    have := primeCoeff_le H p
    rwa [vonMangoldt_apply_prime hp] at this

/-- **B7 Bridge (`EffectivePIT` → `PrimeSelection`):** `numberFieldTwistFamily H` satisfies
`PNTHyp` for every arithmetic progression `a (mod q₀)` with `4 ∣ q₀` and `a % 4 = 3`, folding the
primes dividing `NumberField.discr H` together with the at-most-one real-zero exceptional prime
from `Lib.EffectivePIT.lemma51_jacobiSym_PNT_input` into the constant-size exceptional set
`E`. -/
theorem pntHyp_numberFieldTwistFamily (H : Type) [Field H] [NumberField H]
    {q₀ a : ℕ} [NeZero q₀] (h4 : 4 ∣ q₀) (ha4 : a % 4 = 3) :
    PNTHyp (numberFieldTwistFamily H) q₀ a := by
  classical
  obtain ⟨c_H, hc_H, C, hC, c₀, hc₀, C₀, hC₀, Q₀, hQ₀, hmain⟩ :=
    Lib.EffectivePIT.lemma51_jacobiSym_PNT_input H
  refine ⟨C, c₀, C₀, hc₀, hC₀, 1 + (NumberField.discr H).natAbs.primeFactors.card, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 3 ⌈Q₀⌉₊, fun Q hQ ↦ ?_⟩
  have hQ_ge : Q₀ ≤ (Q : ℝ) :=
    (Nat.le_ceil Q₀).trans (by exact_mod_cast (le_trans (le_max_right _ _) hQ))
  obtain ⟨huniq, hbound⟩ := hmain (Q : ℝ) hQ_ge
  let P_exc : Prop := ∃ d₀ ∈ candidates q₀ a Q,
    ∃ (hd₀ : d₀.Prime) (hunram₀ : ¬ (d₀ : ℤ) ∣ NumberField.discr H) (r : ℝ),
      (1 - c_H / Real.log Q ≤ r ∧ r < 1) ∧
        Lib.EffectivePIT.quadLOf H
          (Lib.EffectivePIT.not_isSquare_neg_prime_one H hd₀ hunram₀) (r : ℂ) = 0
  let E_exc : Finset ℕ := if h : P_exc then {h.choose} else ∅
  refine ⟨E_exc ∪ (NumberField.discr H).natAbs.primeFactors, ?_, fun d hd_cand hd_notE t ht ↦ ?_⟩
  · have hE_exc : E_exc.card ≤ 1 := by dsimp only [E_exc]; split_ifs <;> simp
    calc (E_exc ∪ (NumberField.discr H).natAbs.primeFactors).card
        ≤ E_exc.card + (NumberField.discr H).natAbs.primeFactors.card := Finset.card_union_le _ _
      _ ≤ 1 + (NumberField.discr H).natAbs.primeFactors.card := Nat.add_le_add_right hE_exc _
  · have hd_not_exc : d ∉ E_exc := fun h ↦ hd_notE (Finset.mem_union_left _ h)
    have hd_not_pf : d ∉ (NumberField.discr H).natAbs.primeFactors :=
      fun h ↦ hd_notE (Finset.mem_union_right _ h)
    obtain ⟨hd_prime, hd4, hd_le_Q⟩ := mod_four_of_mem_candidates h4 ha4 hd_cand
    obtain ⟨hd_lo, hd_hi⟩ := half_le_of_mem_candidates hd_cand
    have hunram : ¬ (d : ℤ) ∣ NumberField.discr H := fun hdvd ↦ hd_not_pf <|
      Nat.mem_primeFactors.mpr ⟨hd_prime, Int.natCast_dvd.mp hdvd,
        Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero H)⟩
    have hno_zero : ∀ r : ℝ, 1 - c_H / Real.log Q ≤ r → r < 1 →
        Lib.EffectivePIT.quadLOf H
          (Lib.EffectivePIT.not_isSquare_neg_prime_one H hd_prime hunram) (r : ℂ) ≠ 0 := by
      intro r hr_lo hr_hi hz
      by_cases hex : P_exc
      · obtain ⟨hd₀_cand, hd₀_p, hunram₀, r₀, hr₀, hz₀⟩ := hex.choose_spec
        obtain ⟨hd₀_4, hd₀_le⟩ := (mod_four_of_mem_candidates h4 ha4 hd₀_cand).2
        have heq : d = hex.choose := huniq hd_prime hd4 (by exact_mod_cast hd_le_Q) hunram
          hd₀_p hd₀_4 (by exact_mod_cast hd₀_le) hunram₀ ⟨hr_lo, hr_hi⟩ hr₀ hz hz₀
        apply hd_not_exc
        dsimp only [E_exc]
        rw [dite_eq_left hex]
        exact Finset.mem_singleton.mpr heq
      · exact hex ⟨d, hd_cand, hd_prime, hunram, r, ⟨hr_lo, hr_hi⟩, hz⟩
    have hpsi_eq : twistPsi ((numberFieldTwistFamily H).c d) t =
        ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
          primeVonMangoldtCoeff H Set.univ n * (jacobiSym (n : ℤ) d : ℝ) := by
      unfold twistPsi
      rw [sum_Icc_zero_eq_sum_Icc_one ((numberFieldTwistFamily H).c_zero d)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change twistCoeff H d n = _
      rw [twistCoeff, primeCoeff, kroneckerSym_neg_eq_jacobiSym_all hd4 n]
    rw [hpsi_eq]
    exact hbound hd_prime hd4 hd_lo hd_hi hunram hno_zero t ht

/-- For `8 ∣ q₀` (`q₀ ≠ 0`), `a := q₀ / 2 - 1` is coprime to `q₀`. -/
lemma coprime_half_sub_one_of_eight_dvd {q₀ : ℕ} [NeZero q₀] (hq8 : 8 ∣ q₀) :
    (q₀ / 2 - 1).Coprime q₀ := by
  obtain ⟨k, rfl⟩ := hq8
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at *)
  rw [show 8 * k / 2 - 1 = 4 * k - 1 by omega, Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
  by_contra h1
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd h1
  have hp_8k : p ∣ 8 * k := hp_dvd.trans (Nat.gcd_dvd_left _ _)
  have hp_sub : p ∣ 4 * k - 1 := hp_dvd.trans (Nat.gcd_dvd_right _ _)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hp_sub
    omega
  have hp_k : p ∣ k := (hp.dvd_mul.mp hp_8k).resolve_left fun h ↦ by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num] at h
    exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hp_4k : p ∣ 4 * k := hp_k.mul_left 4
  have hp_1 : p ∣ 1 := by
    have h4k : 4 * k = (4 * k - 1) + 1 := by omega
    exact (Nat.dvd_add_right hp_sub).mp (h4k ▸ hp_4k)
  exact hp.not_dvd_one hp_1

/-- For `8 ∣ q₀` (`q₀ ≠ 0`), `(q₀ / 2 - 1) % 4 = 3`. -/
lemma half_sub_one_mod_four_of_eight_dvd {q₀ : ℕ} [NeZero q₀] (hq8 : 8 ∣ q₀) :
    (q₀ / 2 - 1) % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hq8
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at *)
  omega

/-- Congruence characterization of `ParametersCore.q₀_dvd_and_not_dvd`:
for `4 ∣ q₀` (`q₀ ≠ 0`), `d ≡ q₀ / 2 - 1 [MOD q₀] ↔ q₀ ∣ 2 * (d + 1) ∧ ¬ q₀ ∣ d + 1`. -/
lemma modEq_half_sub_one_iff {q₀ : ℕ} [NeZero q₀] (hq4 : 4 ∣ q₀) (d : ℕ) :
    d ≡ q₀ / 2 - 1 [MOD q₀] ↔ q₀ ∣ 2 * (d + 1) ∧ ¬ q₀ ∣ d + 1 := by
  obtain ⟨m, rfl⟩ := hq4
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at *)
  rw [show 4 * m / 2 - 1 = 2 * m - 1 by omega]
  constructor
  · intro hmod
    have hmod' : (d + 1) % (4 * m) = (2 * m) % (4 * m) := by
      have hadd := hmod.add_right 1
      rw [Nat.sub_add_cancel (by omega)] at hadd
      exact hadd
    have h2m_mod : (2 * m) % (4 * m) = 2 * m := Nat.mod_eq_of_lt (by omega)
    rw [h2m_mod] at hmod'
    set j := (d + 1) / (4 * m)
    have hdm := Nat.div_add_mod (d + 1) (4 * m)
    have hj : d + 1 = (4 * m) * j + 2 * m := by
      dsimp only [j] at hdm ⊢
      linarith
    refine ⟨⟨2 * j + 1, by linarith⟩, ?_⟩
    rintro ⟨t, ht⟩
    have : 2 * m * (2 * t) = 2 * m * (2 * j + 1) := by linarith
    have : 2 * t = 2 * j + 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
    omega
  · rintro ⟨⟨k, hk⟩, hnot⟩
    have hk_odd : k % 2 = 1 := by
      by_contra h0
      obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      exact hnot ⟨r, by linarith⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have hd1_eq : d + 1 = (4 * m) * j + 2 * m := by linarith
    have hd_eq : d = (4 * m) * j + (2 * m - 1) := by omega
    rw [Nat.ModEq, hd_eq, Nat.mul_add_mod_self_left]

end New.General
