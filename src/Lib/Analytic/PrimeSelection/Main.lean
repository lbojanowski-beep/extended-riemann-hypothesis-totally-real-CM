module

public import Lib.Analytic.PrimeSelection.Sieve
public import Lib.Analytic.PrimeSelection.Count

/-!
# Selection of the quadratic prime

For finitely many twist families (`New.General.TwistFamily`, e.g. `H = ℚ` and `H = K`), each with a
de la Vallée Poussin bound for `Ψ_{H,d}(t) = ∑_{n ≤ t} c d n` beyond `exp(C₀ (log Q)²)` outside an
exceptional set of bounded size (`New.General.PNTHyp`, supplied by the effective prime ideal theorem),
we prove: for all large `x` and all `Q` with `x⁴ ≤ Q ≤ x^K`, and any set `bad` of size
`O(log Q)`, there is a prime `d ∈ (Q/2, Q]`, `d ≡ a (mod q₀)`, `d ∉ bad`, with

* (5) `|S_{H,d}(x)| ≤ x^{-1/2+η}`,
* (6) `|S_{H,d}(y)| ≤ C e^{-c √(log y)}` for `y ≥ exp((log Q)³)`,
* (7) `|L'/L(1)| = |twistConst| ≤ C (log Q)²`,

for every family (`New.General.exists_good_prime`). Here `S_{H,d} = twistRem (c d)`.

With Heath-Brown's large sieve replaced by `New.General.exists_card_filter_le` (valid for `Q ≥ x⁴`):
(6) and (7) hold for every non-exceptional candidate (`abs_twistRem_le`, `abs_twistConst_le`),
and (5) holds outside the bad sets of the block sieve (`exists_bad_subset`), which together
have size `o(Q / log Q)`, while there are `≫ Q / log Q` candidates
(`eventually_card_candidates_ge`).
-/

@[expose] public section

open Finset Filter Real ArithmeticFunction Asymptotics
open scoped Topology

noncomputable section

namespace New.General

/-- **The effective prime ideal theorem input** for a twist family: constants `C`, `c₀ > 0`,
`C₀ > 0`, `e₀` such that for all large `Q` there is an exceptional set `E` with `#E ≤ e₀` and
`|∑_{n ≤ t} c d n| ≤ C t exp(-c₀ √(log t))` for every candidate `d ∉ E` and every
`t ≥ exp(C₀ (log Q)²)`. For `c d n = a_H(n) χ_{-d}(n)` this provides the long-tail bound. -/
def PNTHyp (F : TwistFamily) (q₀ a : ℕ) : Prop :=
  ∃ C c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ e₀ : ℕ, ∀ᶠ Q : ℕ in atTop, ∃ E : Finset ℕ, #E ≤ e₀ ∧
    ∀ d ∈ candidates q₀ a Q, d ∉ E → ∀ t : ℝ, exp (C₀ * Real.log Q ^ 2) ≤ t →
      |twistPsi (F.c d) t| ≤ C * t * exp (-c₀ * √(Real.log t))

/-- `A (log x)^m ≤ x^s` for all large natural `x`. -/
lemma eventually_mul_log_pow_le (A : ℝ) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℕ in atTop, A * Real.log x ^ m ≤ (x : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) hs).def (c := 1 / (|A| + 1)) (by positivity)
  have h' : ∀ᶠ y : ℝ in atTop, A * Real.log y ^ m ≤ y ^ s := by
    filter_upwards [h, eventually_ge_atTop 1] with y hy hy1
    have hl : 0 ≤ Real.log y := Real.log_nonneg hy1
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl m),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) s)] at hy
    have hA : A ≤ |A| + 1 := by linarith [le_abs_self A]
    have hlm : 0 ≤ Real.log y ^ m := by positivity
    calc A * Real.log y ^ m ≤ (|A| + 1) * Real.log y ^ m := mul_le_mul_of_nonneg_right hA hlm
      _ ≤ (|A| + 1) * (1 / (|A| + 1) * y ^ s) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = y ^ s := by field_simp
  exact tendsto_natCast_atTop_atTop.eventually h'

/-- A candidate `d` with `4 ∣ q₀` and `a ≡ 3 (mod 4)` is a prime `≡ 3 (mod 4)`. -/
lemma mod_four_of_mem_candidates {q₀ a Q d : ℕ} (h4 : 4 ∣ q₀) (ha4 : a % 4 = 3)
    (hd : d ∈ candidates q₀ a Q) : d.Prime ∧ d % 4 = 3 ∧ d ≤ Q := by
  obtain ⟨⟨-, hdQ⟩, hdp, hda⟩ := mem_candidates.mp hd
  refine ⟨hdp, ?_, hdQ⟩
  have := (Nat.ModEq.of_dvd h4 hda)
  rw [Nat.ModEq] at this
  omega

/-- Candidates are odd, squarefree and `≤ Q`. -/
lemma odd_squarefree_of_mem_candidates {q₀ a Q d : ℕ} (h4 : 4 ∣ q₀) (ha4 : a % 4 = 3)
    (hd : d ∈ candidates q₀ a Q) : Odd d ∧ Squarefree d ∧ d ≤ Q := by
  obtain ⟨hdp, hd4, hdQ⟩ := mod_four_of_mem_candidates h4 ha4 hd
  exact ⟨hdp.odd_of_ne_two (by omega), hdp.squarefree, hdQ⟩

/-- **Selection of the quadratic prime.** Let `F i` (`i : ι`, finite) be twist
families with the effective prime ideal theorem input (`PNTHyp`) for the progression
`a (mod q₀)`, `4 ∣ q₀`, `a ≡ 3 (mod 4)`. Let `0 < η ≤ 1`, `K : ℕ` and `B : ℝ`. Then there are
constants `C i`, `c i > 0` and `X₀` such that for all `x ≥ X₀`, all `Q` with `x⁴ ≤ Q ≤ x^K` and
every `bad` with `#bad ≤ B log Q` there is a candidate `d ∈ (Q/2, Q]`, `d ≡ a (mod q₀)` prime,
`d ∉ bad`, such that for every `i`:
(5) `|S_i(d, x)| ≤ x^{-1/2+η}`; (6) `|S_i(d, y)| ≤ C i · exp(-c i √(log y))` for
`y ≥ exp((log Q)³)`; (7) `|twistConst| ≤ C i (log Q)²`. -/
theorem exists_good_prime {ι : Type*} [Fintype ι] (F : ι → TwistFamily) {q₀ a : ℕ} [NeZero q₀]
    (ha : a.Coprime q₀) (h4 : 4 ∣ q₀) (ha4 : a % 4 = 3) (hF : ∀ i, PNTHyp (F i) q₀ a)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (K : ℕ) (B : ℝ) :
    ∃ (C c : ι → ℝ), (∀ i, 0 < c i) ∧ ∃ X₀ : ℕ, ∀ x Q : ℕ, X₀ ≤ x → x ^ 4 ≤ Q → Q ≤ x ^ K →
      ∀ bad : Finset ℕ, (#bad : ℝ) ≤ B * Real.log Q →
      ∃ d ∈ candidates q₀ a Q, d ∉ bad ∧ ∀ i,
        |twistRem ((F i).c d) x| ≤ (x : ℝ) ^ (-(1 / 2 : ℝ) + η) ∧
        (∀ y : ℝ, exp (Real.log Q ^ 3) ≤ y →
          |twistRem ((F i).c d) y| ≤ C i * exp (-c i * √(Real.log y))) ∧
        |twistConst ((F i).c d)| ≤ C i * Real.log Q ^ 2 := by
  classical
  simp only [PNTHyp] at hF
  choose CP c₀ C₀ hc₀ hC₀ e₀ hev using hF
  choose Q₀ hQ₀ using fun i ↦ eventually_atTop.mp (hev i)
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp (eventually_card_candidates_ge (q := q₀) ha)
  -- Constants.
  set Kx : ℝ := (K : ℝ) + 1 with hKx
  have hKx1 : 1 ≤ Kx := by simp only [hKx]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  set ε : ℝ := η / (6 * Kx) with hε
  have hε0 : 0 < ε := by positivity
  set δ : ℝ := η / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by simp only [hδ]; linarith
  obtain ⟨Cls, hCls, hLS⟩ := exists_card_filter_le hε0
  set L₀ : ℝ := (Nat.totient q₀ : ℝ)⁻¹ / 4 with hL₀
  have hL₀ : 0 < L₀ := by
    have : (0 : ℝ) < Nat.totient q₀ := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q₀)
    positivity
  set g : ι → ℝ := fun i ↦ (F i).g with hg
  have hg0 : ∀ i, 0 ≤ g i := fun i ↦ (F i).g_nonneg
  set tc : ι → ℝ := fun i ↦ tailConst (CP i) (c₀ i) with htc
  set Gs : ℝ := ∑ i, g i ^ 2 with hGs
  set G1 : ℝ := ∑ i, g i with hG1
  set Es : ℝ := ∑ i, (e₀ i : ℝ) with hEs
  set Ts : ℝ := ∑ i, |tc i| with hTs
  set Λ0 : ℝ := 1 + ∑ i, (C₀ i + 4 / c₀ i ^ 2 + 1 / C₀ i) with hΛ0
  have hGs0 : 0 ≤ Gs := sum_nonneg fun i _ ↦ sq_nonneg _
  have hG10 : 0 ≤ G1 := sum_nonneg fun i _ ↦ hg0 i
  have hEs0 : 0 ≤ Es := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hTs0 : 0 ≤ Ts := sum_nonneg fun i _ ↦ abs_nonneg _
  have hΛ0_ge : ∀ i, C₀ i + 4 / c₀ i ^ 2 + 1 / C₀ i ≤ Λ0 - 1 := by
    intro i
    simp only [hΛ0, add_sub_cancel_left]
    exact single_le_sum (f := fun i ↦ C₀ i + 4 / c₀ i ^ 2 + 1 / C₀ i)
      (fun j _ ↦ by have := hc₀ j; have := hC₀ j; positivity) (mem_univ i)
  -- The conditions on `x`.
  have hall : ∀ᶠ x : ℕ in atTop,
      (Q₁ + ∑ i, Q₀ i ≤ x) ∧ Λ0 ≤ Real.log x ∧
      432 * Gs * Cls * Kx ^ 10 / L₀ * Real.log x ^ 10 ≤ (x : ℝ) ^ (η / 2) ∧
      3024 * Gs * Kx ^ 11 / L₀ * Real.log x ^ 11 ≤ (x : ℝ) ^ η ∧
      4 * (Es + |B|) * Kx ^ 2 / L₀ * Real.log x ^ 2 ≤ (x : ℝ) ^ (1 : ℝ) ∧
      12 * Kx ^ 3 * Real.log x ^ 3 ≤ (x : ℝ) ^ (η / 2) ∧
      4 * G1 * Real.log x ^ 0 ≤ (x : ℝ) ^ (1 / 2 : ℝ) ∧
      4 * G1 * ppConst δ * Real.log x ^ 0 ≤ (x : ℝ) ^ (3 * η / 4) ∧
      4 * Ts * Real.log x ^ 0 ≤ (x : ℝ) ^ (1 : ℝ) := by
    have hlog : ∀ᶠ x : ℕ in atTop, Λ0 ≤ Real.log x :=
      tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop Λ0)
    filter_upwards [eventually_ge_atTop (Q₁ + ∑ i, Q₀ i), hlog,
      eventually_mul_log_pow_le _ 10 (by positivity : 0 < η / 2),
      eventually_mul_log_pow_le _ 11 hη,
      eventually_mul_log_pow_le _ 2 (by norm_num : (0 : ℝ) < 1),
      eventually_mul_log_pow_le _ 3 (by positivity : 0 < η / 2),
      eventually_mul_log_pow_le _ 0 (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_mul_log_pow_le _ 0 (by positivity : 0 < 3 * η / 4),
      eventually_mul_log_pow_le _ 0 (by norm_num : (0 : ℝ) < 1)] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hall
  refine ⟨fun i ↦ 7 * g i * C₀ i + tc i, fun i ↦ c₀ i / 2, fun i ↦ by have := hc₀ i; positivity,
    X₀, ?_⟩
  intro x Q hxX hxQ hQK bad hbad
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hX₀ x hxX
  simp only [pow_zero, mul_one, Real.rpow_one] at c7 c8 c9 c5
  -- Basic sizes.
  set lx := Real.log x with hlx
  set L := Real.log Q with hL
  have hΛ01 : 1 ≤ Λ0 := by
    have : 0 ≤ ∑ i, (C₀ i + 4 / c₀ i ^ 2 + 1 / C₀ i) :=
      sum_nonneg fun j _ ↦ by have := hc₀ j; have := hC₀ j; positivity
    simp only [hΛ0]; linarith
  have hlx1 : 1 ≤ lx := hΛ01.trans c2
  have hx1 : (1 : ℝ) ≤ x := by
    by_contra h
    have h' : (x : ℝ) < 1 := not_le.mp h
    have : Real.log x ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) h'.le
    linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hxn : 1 ≤ x := by exact_mod_cast hx1
  have hxQr : (x : ℝ) ^ 4 ≤ Q := by exact_mod_cast hxQ
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hxQr
  have hxQ1 : (x : ℝ) ≤ Q := le_trans (le_self_pow₀ hx1 (by norm_num)) hxQr
  have hL4 : 4 * lx ≤ L := by
    have h := Real.log_le_log (by positivity) hxQr
    rw [Real.log_pow] at h; push_cast at h
    rw [hL, hlx]; exact h
  have hLK : L ≤ Kx * lx := by
    have h1 : L ≤ K * lx := by
      rw [hL, hlx, ← Real.log_pow]
      exact Real.log_le_log hQ0 (by exact_mod_cast hQK)
    have : (K : ℝ) * lx ≤ Kx * lx := mul_le_mul_of_nonneg_right (by simp [hKx]) (by linarith)
    linarith
  have hL1 : 1 ≤ L := by linarith
  have hLΛ : Λ0 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  -- The exceptional sets.
  have hQQ₀ : ∀ i, Q₀ i ≤ Q := by
    intro i
    have : Q₀ i ≤ ∑ j, Q₀ j := single_le_sum (f := Q₀) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have hxx : x ≤ x ^ 4 := Nat.le_self_pow (by norm_num) x
    omega
  have hQQ₁ : Q₁ ≤ Q := by
    have hxx : x ≤ x ^ 4 := Nat.le_self_pow (by norm_num) x
    omega
  choose E hEcard hE using fun i ↦ hQ₀ i Q (hQQ₀ i)
  have hcand := hQ₁ Q hQQ₁
  -- The sieve parameters.
  set Y : ℝ := exp (L ^ 3) with hY
  set N := ⌊Y⌋₊ with hN
  set J := Nat.log 2 N with hJ
  set T : ℝ := (x : ℝ) ^ ((η - 1) / 2) with hT
  have hT0 : 0 < T := by positivity
  have hT2 : T ^ 2 = (x : ℝ) ^ (η - 1) := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hxY : (x : ℝ) ≤ Y := by
    have : lx ≤ L ^ 3 := by linarith [le_self_pow₀ hL1 (by norm_num : (3 : ℕ) ≠ 0)]
    calc (x : ℝ) = exp lx := (Real.exp_log hx0).symm
      _ ≤ Y := Real.exp_le_exp.mpr this
  have hY0 : 0 < Y := Real.exp_pos _
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hlogN : Real.log N ≤ L ^ 3 := by
    calc Real.log N ≤ Real.log Y := Real.log_le_log (by exact_mod_cast hN1) hNY
      _ = L ^ 3 := Real.log_exp _
  have hJ3 : (J : ℝ) + 1 ≤ 3 * L ^ 3 := by
    have h2J : (2 : ℝ) ^ J ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hJlog : (J : ℝ) * Real.log 2 ≤ L ^ 3 := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) h2J).trans hlogN
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    linarith [mul_le_mul_of_nonneg_left hlog2.le hJ0]
  have hΛm : Real.log (2 * N * x) ≤ 3 * L ^ 3 := by
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    rw [Real.log_mul (by positivity) hx0.ne', Real.log_mul (by norm_num) (by positivity)]
    have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
    have hl : lx ≤ L := by linarith
    have hL3' : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    linarith
  have hΛm0 : 0 ≤ Real.log (2 * N * x) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith only [this, hx1])
  -- The candidate set and the bad sets.
  set D := candidates q₀ a Q with hD
  have hDodd : ∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q := fun d hd ↦
    odd_squarefree_of_mem_candidates h4 ha4 hd
  have hBad : ∀ i, ∃ Bad ⊆ D, (#Bad : ℝ) * T ^ 2 ≤ (J + 1) *
        blockConst (F i).g Cls ε Q x (Real.log (2 * N * x)) ∧
      ∀ d ∈ D, d ∉ Bad →
        |∑ p ∈ oddPrimesLE N, (F i).β p * sieveWeight x Y p * jacobiSym p d| ≤ (J + 1) * T :=
    fun i ↦ exists_bad_subset (F i) hCls.le hε0.le hLS hxn hxQr hxY hDodd hT0
  choose Bad hBadD hBadcard hBadgood using hBad
  -- Bound on each bad set.
  have hQε : ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε ≤ (x : ℝ) ^ (η / 2) := by
    have hQ3 : (Q : ℝ) * (Q : ℝ) ^ 2 ≤ (x : ℝ) ^ (3 * K) := by
      have : (Q : ℝ) ≤ (x : ℝ) ^ K := by exact_mod_cast hQK
      calc (Q : ℝ) * (Q : ℝ) ^ 2 = (Q : ℝ) ^ 3 := by ring
        _ ≤ ((x : ℝ) ^ K) ^ 3 := pow_le_pow_left₀ hQ0.le this 3
        _ = (x : ℝ) ^ (3 * K) := by ring
    calc ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε ≤ ((x : ℝ) ^ (3 * K)) ^ ε :=
          Real.rpow_le_rpow (by positivity) hQ3 hε0.le
      _ = (x : ℝ) ^ ((3 * K : ℕ) * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ (x : ℝ) ^ (η / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le hx1
          simp only [hε]
          push_cast
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (K : ℝ) ≤ Kx := by simp [hKx]
          linarith [mul_le_mul_of_nonneg_left this hη.le]
  have hbc : ∀ i, (#(Bad i) : ℝ) ≤
      108 * g i ^ 2 * L ^ 9 * (Cls * Q * (x : ℝ) ^ (-(η / 2)) + 7 * L * (x : ℝ) ^ (1 - η)) := by
    intro i
    have h := hBadcard i
    have hbcst : blockConst (F i).g Cls ε Q x (Real.log (2 * N * x)) ≤
        4 * g i ^ 2 * (9 * L ^ 6) * (Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L) := by
      unfold blockConst
      have hsq : Real.log (2 * N * x) ^ 2 ≤ 9 * L ^ 6 := by
        have := pow_le_pow_left₀ hΛm0 hΛm 2
        linarith [show (3 * L ^ 3) ^ 2 = 9 * L ^ 6 by ring]
      have hin : Cls * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x + 3 + 4 * Real.log Q ≤
          Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L := by
        have : Cls * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x ≤ Cls * (x : ℝ) ^ (η / 2) * Q / x := by
          gcongr
        rw [← hL]; linarith
      have hin0 : 0 ≤ Cls * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x + 3 + 4 * Real.log Q := by
        have : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
        positivity
      calc 4 * (F i).g ^ 2 * Real.log (2 * N * x) ^ 2 *
            (Cls * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x + 3 + 4 * Real.log Q)
          ≤ 4 * (F i).g ^ 2 * (9 * L ^ 6) *
              (Cls * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x + 3 + 4 * Real.log Q) := by gcongr
        _ ≤ 4 * g i ^ 2 * (9 * L ^ 6) * (Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L) := by
            gcongr
    have hstep : (#(Bad i) : ℝ) * T ^ 2 ≤
        108 * g i ^ 2 * L ^ 9 * (Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L) := by
      have hb0 : 0 ≤ blockConst (F i).g Cls ε Q x (Real.log (2 * N * x)) := by
        unfold blockConst
        have : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
        positivity
      have hin0 : 0 ≤ Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L := by positivity
      calc (#(Bad i) : ℝ) * T ^ 2 ≤ (J + 1) * blockConst (F i).g Cls ε Q x
            (Real.log (2 * N * x)) := h
        _ ≤ (3 * L ^ 3) * (4 * g i ^ 2 * (9 * L ^ 6) *
              (Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L)) := mul_le_mul hJ3 hbcst hb0 (by positivity)
        _ = 108 * g i ^ 2 * L ^ 9 * (Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L) := by ring
    rw [hT2] at hstep
    have hxpos : (0 : ℝ) < (x : ℝ) ^ (η - 1) := by positivity
    have h1 : (#(Bad i) : ℝ) ≤
        108 * g i ^ 2 * L ^ 9 * (Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L) / (x : ℝ) ^ (η - 1) :=
      (le_div_iff₀ hxpos).mpr hstep
    refine h1.trans (le_of_eq ?_)
    have e1 : (x : ℝ) ^ (η / 2) / x / (x : ℝ) ^ (η - 1) = (x : ℝ) ^ (-(η / 2)) := by
      rw [div_div, ← Real.rpow_one_add' hx0.le (by linarith), ← Real.rpow_sub hx0]
      congr 1; ring
    have e2 : 1 / (x : ℝ) ^ (η - 1) = (x : ℝ) ^ (1 - η) := by
      rw [one_div, ← Real.rpow_neg hx0.le]; congr 1; ring
    calc 108 * g i ^ 2 * L ^ 9 * (Cls * (x : ℝ) ^ (η / 2) * Q / x + 7 * L) / (x : ℝ) ^ (η - 1)
        = 108 * g i ^ 2 * L ^ 9 * (Cls * Q * ((x : ℝ) ^ (η / 2) / x / (x : ℝ) ^ (η - 1)) +
            7 * L * (1 / (x : ℝ) ^ (η - 1))) := by field_simp
      _ = _ := by rw [e1, e2]
  -- The total bad count is smaller than the number of candidates.
  set Bads := (univ : Finset ι).biUnion (fun i ↦ Bad i ∪ E i) ∪ bad with hBads
  have hcount : (#Bads : ℝ) < #D := by
    have hBads_le : (#Bads : ℝ) ≤ ∑ i, ((#(Bad i) : ℝ) + e₀ i) + #bad := by
      have h1 : #Bads ≤ #((univ : Finset ι).biUnion (fun i ↦ Bad i ∪ E i)) + #bad :=
        card_union_le _ _
      have h2 : #((univ : Finset ι).biUnion (fun i ↦ Bad i ∪ E i)) ≤
          ∑ i, #(Bad i ∪ E i) := card_biUnion_le
      have h3 : ∀ i, #(Bad i ∪ E i) ≤ #(Bad i) + e₀ i := fun i ↦
        (card_union_le _ _).trans (Nat.add_le_add_left (hEcard i) _)
      have h4 : (∑ i, #(Bad i ∪ E i) : ℕ) ≤ ∑ i, (#(Bad i) + e₀ i) := sum_le_sum fun i _ ↦ h3 i
      have : #Bads ≤ ∑ i, (#(Bad i) + e₀ i) + #bad := by omega
      exact_mod_cast this
    have hsumBad : ∑ i, (#(Bad i) : ℝ) ≤
        108 * Gs * L ^ 9 * (Cls * Q * (x : ℝ) ^ (-(η / 2)) + 7 * L * (x : ℝ) ^ (1 - η)) := by
      calc ∑ i, (#(Bad i) : ℝ) ≤ ∑ i, 108 * g i ^ 2 * L ^ 9 *
            (Cls * Q * (x : ℝ) ^ (-(η / 2)) + 7 * L * (x : ℝ) ^ (1 - η)) :=
            sum_le_sum fun i _ ↦ hbc i
        _ = _ := by rw [hGs, ← sum_mul, ← sum_mul, mul_sum]
    -- The three pieces, each at most `L₀ Q / (4 L)`.
    have hQL : 0 < (Q : ℝ) / L := by positivity
    have hLlx : L ^ 10 ≤ Kx ^ 10 * lx ^ 10 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hLK 10
    have hLlx11 : L ^ 11 ≤ Kx ^ 11 * lx ^ 11 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hLK 11
    have hLlx2 : L ^ 2 ≤ Kx ^ 2 * lx ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hLK 2
    have hxe : (x : ℝ) ^ (-(η / 2)) * (x : ℝ) ^ (η / 2) = 1 := by
      rw [← Real.rpow_add hx0]; simp
    have hxe' : (x : ℝ) ^ (1 - η) * (x : ℝ) ^ η = x := by
      rw [← Real.rpow_add hx0]; simp
    have p1 : 108 * Gs * L ^ 9 * (Cls * Q * (x : ℝ) ^ (-(η / 2))) ≤ L₀ / 4 * ((Q : ℝ) / L) := by
      have hc3' : 432 * Gs * Cls * L ^ 10 ≤ L₀ * (x : ℝ) ^ (η / 2) := by
        have := mul_le_mul_of_nonneg_left hLlx (by positivity : (0 : ℝ) ≤ 432 * Gs * Cls)
        have h3' : 432 * Gs * Cls * Kx ^ 10 * lx ^ 10 ≤ L₀ * (x : ℝ) ^ (η / 2) := by
          have : 432 * Gs * Cls * Kx ^ 10 / L₀ * lx ^ 10 = (432 * Gs * Cls * Kx ^ 10 * lx ^ 10) / L₀ :=
            by ring
          rw [this, div_le_iff₀' hL₀] at c3; linarith
        linarith
      have hxpos : 0 < (x : ℝ) ^ (η / 2) := by positivity
      rw [← mul_div_assoc, le_div_iff₀ hL0]
      have : 108 * Gs * L ^ 9 * (Cls * Q * (x : ℝ) ^ (-(η / 2))) * L * (x : ℝ) ^ (η / 2) =
          432 * Gs * Cls * L ^ 10 * Q / 4 := by
        have := hxe
        calc 108 * Gs * L ^ 9 * (Cls * Q * (x : ℝ) ^ (-(η / 2))) * L * (x : ℝ) ^ (η / 2)
            = 108 * Gs * L ^ 10 * Cls * Q * ((x : ℝ) ^ (-(η / 2)) * (x : ℝ) ^ (η / 2)) := by ring
          _ = 432 * Gs * Cls * L ^ 10 * Q / 4 := by rw [this]; ring
      have hmul : 108 * Gs * L ^ 9 * (Cls * Q * (x : ℝ) ^ (-(η / 2))) * L * (x : ℝ) ^ (η / 2) ≤
          L₀ / 4 * Q * (x : ℝ) ^ (η / 2) := by
        rw [this]; linarith [mul_le_mul_of_nonneg_right hc3' hQ0.le]
      exact le_of_mul_le_mul_right (by linarith) hxpos
    have p2 : 108 * Gs * L ^ 9 * (7 * L * (x : ℝ) ^ (1 - η)) ≤ L₀ / 4 * ((Q : ℝ) / L) := by
      have hc4' : 3024 * Gs * L ^ 11 ≤ L₀ * (x : ℝ) ^ η := by
        have := mul_le_mul_of_nonneg_left hLlx11 (by positivity : (0 : ℝ) ≤ 3024 * Gs)
        have h4' : 3024 * Gs * Kx ^ 11 * lx ^ 11 ≤ L₀ * (x : ℝ) ^ η := by
          have : 3024 * Gs * Kx ^ 11 / L₀ * lx ^ 11 = (3024 * Gs * Kx ^ 11 * lx ^ 11) / L₀ := by
            ring
          rw [this, div_le_iff₀' hL₀] at c4; linarith
        linarith
      rw [← mul_div_assoc, le_div_iff₀ hL0]
      have hxpos : 0 < (x : ℝ) ^ η := by positivity
      have : 108 * Gs * L ^ 9 * (7 * L * (x : ℝ) ^ (1 - η)) * L * (x : ℝ) ^ η =
          3024 * Gs * L ^ 11 * x / 4 := by
        calc 108 * Gs * L ^ 9 * (7 * L * (x : ℝ) ^ (1 - η)) * L * (x : ℝ) ^ η
            = 756 * Gs * L ^ 11 * ((x : ℝ) ^ (1 - η) * (x : ℝ) ^ η) := by ring
          _ = 3024 * Gs * L ^ 11 * x / 4 := by rw [hxe']; ring
      have hmul : 108 * Gs * L ^ 9 * (7 * L * (x : ℝ) ^ (1 - η)) * L * (x : ℝ) ^ η ≤
          L₀ / 4 * Q * (x : ℝ) ^ η := by
        rw [this]
        have : 3024 * Gs * L ^ 11 * x ≤ L₀ * (x : ℝ) ^ η * Q :=
          calc 3024 * Gs * L ^ 11 * x ≤ L₀ * (x : ℝ) ^ η * x :=
                mul_le_mul_of_nonneg_right hc4' hx0.le
            _ ≤ L₀ * (x : ℝ) ^ η * Q := mul_le_mul_of_nonneg_left hxQ1 (by positivity)
        linarith
      exact le_of_mul_le_mul_right (by linarith) hxpos
    have p3 : Es + #bad ≤ L₀ / 4 * ((Q : ℝ) / L) := by
      have hb' : (#bad : ℝ) ≤ |B| * L :=
        hbad.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hL0.le)
      have hc5' : 4 * (Es + |B|) * L ^ 2 ≤ L₀ * x := by
        have := mul_le_mul_of_nonneg_left hLlx2
          (by positivity : (0 : ℝ) ≤ 4 * (Es + |B|))
        have h5' : 4 * (Es + |B|) * Kx ^ 2 * lx ^ 2 ≤ L₀ * x := by
          have : 4 * (Es + |B|) * Kx ^ 2 / L₀ * lx ^ 2 = (4 * (Es + |B|) * Kx ^ 2 * lx ^ 2) / L₀ := by
            ring
          rw [this, div_le_iff₀' hL₀] at c5; linarith
        linarith
      rw [← mul_div_assoc, le_div_iff₀ hL0]
      have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
      have : (Es + #bad) * L ≤ (Es + |B|) * L ^ 2 := by
        have h1 : Es * L ≤ Es * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hEs0
        have h2 : (#bad : ℝ) * L ≤ |B| * L ^ 2 := by
          calc (#bad : ℝ) * L ≤ |B| * L * L := mul_le_mul_of_nonneg_right hb' hL0.le
            _ = |B| * L ^ 2 := by ring
        linarith
      linarith [mul_le_mul_of_nonneg_left hxQ1 hL₀.le]
    have hcand' : L₀ * ((Q : ℝ) / L) ≤ #D := by
      have := hcand
      simp only [hD]
      rw [← hL] at this
      linarith
    have hpos : 0 < L₀ / 4 * ((Q : ℝ) / L) := by positivity
    calc (#Bads : ℝ) ≤ ∑ i, ((#(Bad i) : ℝ) + e₀ i) + #bad := hBads_le
      _ = ∑ i, (#(Bad i) : ℝ) + (Es + #bad) := by rw [sum_add_distrib, hEs]; ring
      _ ≤ 108 * Gs * L ^ 9 * (Cls * Q * (x : ℝ) ^ (-(η / 2)) + 7 * L * (x : ℝ) ^ (1 - η)) +
            (Es + #bad) := by linarith
      _ ≤ 3 * (L₀ / 4 * ((Q : ℝ) / L)) := by linarith [p1, p2, p3]
      _ < L₀ * ((Q : ℝ) / L) := by linarith
      _ ≤ #D := hcand'
  -- Choose a good candidate.
  obtain ⟨d, hdD, hdBads⟩ : ∃ d ∈ D, d ∉ Bads := by
    by_contra h
    push Not at h
    have : D ⊆ Bads := fun d hd ↦ h d hd
    have := card_le_card this
    have : (#D : ℝ) ≤ #Bads := by exact_mod_cast this
    linarith
  have hdbad : d ∉ bad := fun h ↦ hdBads (mem_union_right _ h)
  have hdBadi : ∀ i, d ∉ Bad i := fun i h ↦
    hdBads (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_union_left _ h⟩))
  have hdEi : ∀ i, d ∉ E i := fun i h ↦
    hdBads (mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, mem_union_right _ h⟩))
  obtain ⟨hdp, hd4, hdQ⟩ := mod_four_of_mem_candidates h4 ha4 hdD
  refine ⟨d, hdD, hdbad, fun i ↦ ?_⟩
  -- The per-family estimates.
  set c := (F i).c d with hc
  set Y0 : ℝ := exp (C₀ i * L ^ 2) with hY0
  have hΨ : ∀ t, Y0 ≤ t → |twistPsi c t| ≤ CP i * t * exp (-c₀ i * √(Real.log t)) :=
    fun t ht ↦ hE i d hdD (hdEi i) t ht
  have hΛi := hΛ0_ge i
  have hc₀i := hc₀ i
  have hC₀i := hC₀ i
  have hY0e : exp 1 ≤ Y0 := by
    rw [hY0, Real.exp_le_exp]
    have h1 : 1 / C₀ i ≤ L := by
      have : 0 ≤ C₀ i + 4 / c₀ i ^ 2 := by positivity
      linarith
    have h2 : 1 ≤ C₀ i * L := by rwa [div_le_iff₀' hC₀i] at h1
    linarith [mul_le_mul h2 hL1 zero_le_one (by linarith : (0 : ℝ) ≤ C₀ i * L)]
  have hYY0 : Y0 ≤ Y := by
    rw [hY0, hY, Real.exp_le_exp]
    have : C₀ i ≤ L := by
      have : 0 ≤ 4 / c₀ i ^ 2 + 1 / C₀ i := by positivity
      linarith
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    linarith [mul_le_mul_of_nonneg_right this hL2]
  have hCP : 0 ≤ CP i := by
    have h := (abs_nonneg _).trans (hΨ Y0 le_rfl)
    have hpos : 0 < Y0 * exp (-c₀ i * √(Real.log Y0)) := by positivity
    nlinarith only [h, hpos]
  have htc0 : 0 ≤ tc i := by simp only [htc, tailConst]; positivity
  have hc0 : c 0 = 0 := (F i).c_zero d
  refine ⟨?_, ?_, ?_⟩
  · -- (5)
    have hdecomp := partialSum_sub_partialSum_eq c hx0 hxY
    rw [sum_eq_sum_oddPrimes_add (F i) hdp hd4] at hdecomp
    have hodd := hBadgood i d hdD (hdBadi i)
    have hrest := abs_sum_rest_le (F i) d hδ0 hδ1 hx1 hxY
    have htail := abs_twistRem_le hc0 hc₀i hY0e hΨ hYY0
    -- the tail at `Y`
    have hsqrtL : 2 / c₀ i ≤ √L := by
      rw [Real.le_sqrt (by positivity) hL0.le]
      have : 4 / c₀ i ^ 2 ≤ L := by
        have : 0 ≤ C₀ i + 1 / C₀ i := by positivity
        linarith
      calc (2 / c₀ i) ^ 2 = 4 / c₀ i ^ 2 := by ring
        _ ≤ L := this
    have hexpY : exp (-(c₀ i / 2) * √(Real.log Y)) ≤ (x : ℝ) ^ (-(4 : ℝ)) := by
      rw [hY, Real.log_exp]
      have hs : √(L ^ 3) = L * √L := by
        rw [show L ^ 3 = L ^ 2 * L by ring, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL0.le]
      rw [hs, Real.rpow_def_of_pos hx0]
      apply Real.exp_le_exp.mpr
      have : L ≤ c₀ i / 2 * (L * √L) := by
        have := mul_le_mul_of_nonneg_left hsqrtL (by positivity : (0 : ℝ) ≤ c₀ i / 2 * L)
        have e : c₀ i / 2 * L * (2 / c₀ i) = L := by field_simp
        linarith
      rw [← hlx]; linarith
    have hT_bound : ((J : ℝ) + 1) * T ≤ 1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
      have h12 : 12 * L ^ 3 ≤ (x : ℝ) ^ (η / 2) := by
        have : L ^ 3 ≤ Kx ^ 3 * lx ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ hL0.le hLK 3
        linarith
      have he : (x : ℝ) ^ (-(1 / 2 : ℝ) + η) = T * (x : ℝ) ^ (η / 2) := by
        rw [hT, ← Real.rpow_add hx0]; congr 1; ring
      rw [he]
      calc ((J : ℝ) + 1) * T ≤ 3 * L ^ 3 * T := mul_le_mul_of_nonneg_right hJ3 hT0.le
        _ ≤ 1 / 4 * (T * (x : ℝ) ^ (η / 2)) := by linarith [mul_le_mul_of_nonneg_left h12 hT0.le]
    have hrest_bound : (F i).g * (Real.log 2 / x + ppConst δ * (x : ℝ) ^ (-(1 / 2 - δ))) ≤
        2 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
      have hgi : (F i).g ≤ G1 := single_le_sum (f := g) (fun j _ ↦ hg0 j) (mem_univ i)
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hpp0 := ppConst_nonneg hδ0
      have hxa : (x : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (x : ℝ) ^ (-(1 / 2 : ℝ) + η) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hA : (F i).g * (Real.log 2 / x) ≤ 1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
        have hxs : (1 : ℝ) / x = (x : ℝ) ^ (-(1 / 2 : ℝ)) * (x : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx0]; norm_num; rw [Real.rpow_neg_one]
        have hxh : (x : ℝ) ^ (-(1 / 2 : ℝ)) * (x : ℝ) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hx0]; norm_num
        have hx12 : 0 < (x : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        have h1 : (F i).g * (Real.log 2 / x) ≤ G1 * (1 / x) := by
          rw [div_eq_mul_one_div]
          have : 0 ≤ 1 / (x : ℝ) := by positivity
          have := mul_le_mul hgi (mul_le_of_le_one_left this hlog2) (by positivity) hG10
          linarith [this]
        have h2 : G1 * (1 / x) ≤ 1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hxs]
          have h4G : 4 * G1 * (x : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right c7 hx12.le
            rw [mul_comm ((x : ℝ) ^ (1 / 2 : ℝ)), hxh] at this
            linarith
          linarith [mul_le_mul_of_nonneg_right h4G hx12.le]
        linarith
      have hB' : (F i).g * (ppConst δ * (x : ℝ) ^ (-(1 / 2 - δ))) ≤
          1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
        have he : (x : ℝ) ^ (-(1 / 2 : ℝ) + η) =
            (x : ℝ) ^ (-(1 / 2 - δ)) * (x : ℝ) ^ (3 * η / 4) := by
          rw [← Real.rpow_add hx0]; congr 1; simp only [hδ]; ring
        rw [he]
        have hx0' : 0 ≤ (x : ℝ) ^ (-(1 / 2 - δ)) := by positivity
        have : (F i).g * ppConst δ ≤ G1 * ppConst δ := mul_le_mul_of_nonneg_right hgi hpp0
        linarith [mul_le_mul_of_nonneg_right (show (F i).g * ppConst δ ≤ (x : ℝ) ^ (3 * η / 4) / 4 by linarith) hx0']
      have : (F i).g * (Real.log 2 / x + ppConst δ * (x : ℝ) ^ (-(1 / 2 - δ))) =
          (F i).g * (Real.log 2 / x) + (F i).g * (ppConst δ * (x : ℝ) ^ (-(1 / 2 - δ))) := by ring
      linarith
    have htail_bound : tc i * exp (-(c₀ i / 2) * √(Real.log Y)) ≤
        1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) := by
      have hti : tc i ≤ Ts := by
        have := single_le_sum (f := fun j ↦ |tc j|) (fun j _ ↦ abs_nonneg _) (mem_univ i)
        simp only [hTs]
        exact (le_abs_self _).trans this
      have hx4 : (x : ℝ) ^ (-(4 : ℝ)) ≤ (x : ℝ) ^ (-(1 / 2 : ℝ) + η) / x :=
        calc (x : ℝ) ^ (-(4 : ℝ)) ≤ (x : ℝ) ^ (-(1 / 2 : ℝ) + η - 1) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = (x : ℝ) ^ (-(1 / 2 : ℝ) + η) / x := by
              rw [Real.rpow_sub hx0, Real.rpow_one]
      calc tc i * exp (-(c₀ i / 2) * √(Real.log Y)) ≤ tc i * (x : ℝ) ^ (-(4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexpY htc0
        _ ≤ tc i * ((x : ℝ) ^ (-(1 / 2 : ℝ) + η) / x) := mul_le_mul_of_nonneg_left hx4 htc0
        _ ≤ (x / 4) * ((x : ℝ) ^ (-(1 / 2 : ℝ) + η) / x) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
        _ = 1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) := by field_simp
    -- Assemble.
    have hrem : twistRem c x = twistRem c Y - (partialSum c Y - partialSum c x) := by
      simp only [twistRem]; ring
    rw [hrem, hdecomp]
    calc |twistRem c Y - (∑ p ∈ oddPrimesLE ⌊Y⌋₊, (F i).β p * sieveWeight x Y p * jacobiSym p d +
          ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n ↦ ¬(n.Prime ∧ n ≠ 2)), (F i).c d n * sieveWeight x Y n)|
        ≤ |twistRem c Y| + (|∑ p ∈ oddPrimesLE ⌊Y⌋₊, (F i).β p * sieveWeight x Y p * jacobiSym p d|
          + |∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n ↦ ¬(n.Prime ∧ n ≠ 2)),
              (F i).c d n * sieveWeight x Y n|) := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_add_le _ _
      _ ≤ 1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) + (1 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η) +
            2 / 4 * (x : ℝ) ^ (-(1 / 2 : ℝ) + η)) := by
          gcongr
          · exact htail.trans htail_bound
          · exact hodd.trans hT_bound
          · exact hrest.trans hrest_bound
      _ = (x : ℝ) ^ (-(1 / 2 : ℝ) + η) := by ring
  · -- (6)
    intro y hy
    have hYy : Y0 ≤ y := hYY0.trans hy
    have h := abs_twistRem_le hc0 hc₀i hY0e hΨ hYy
    refine h.trans ?_
    have hgC : 0 ≤ 7 * g i * C₀ i := by have := hg0 i; positivity
    have : tailConst (CP i) (c₀ i) ≤ 7 * g i * C₀ i + tc i := by simp only [htc]; linarith
    exact mul_le_mul this le_rfl (Real.exp_pos _).le (by linarith)
  · -- (7)
    have h := abs_twistConst_le hc0 ((F i).abs_c_le d) hc₀i hY0e hΨ
    rw [hY0, Real.log_exp] at h
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have : tc i ≤ tc i * L ^ 2 := le_mul_of_one_le_right htc0 hL2
    calc |twistConst c| ≤ 7 * (F i).g * (C₀ i * L ^ 2) + tailConst (CP i) (c₀ i) := h
      _ = 7 * g i * C₀ i * L ^ 2 + tc i := by simp only [hg, htc]; ring
      _ ≤ (7 * g i * C₀ i + tc i) * L ^ 2 := by linarith

end New.General
