module

public import Lib.Analytic.PrimeSelection.Remainder
public import Lib.Analytic.PrimeSelection.PrimePowers
public import Lib.Analytic.QuadraticLargeSieve.Elementary

/-!
# The block sieve for twisted prime sums

A **twist family** (`New.General.TwistFamily`) is a family `c d n` of real coefficients (in the
application `c d n = a_H(n) χ_{-d}(n)`) with `|c d n| ≤ g Λ(n)` and, at odd primes `p` and primes
`d ≡ 3 (mod 4)`, `c d p = β(p) (p/d)` with `β` independent of `d` and `|β(p)| ≤ g log p`.

For `1 ≤ x ≤ Y` the difference of the partial sums is the finite sum
`partialSum (c d) Y - partialSum (c d) x = ∑_{n ≤ Y} c d n w(n)`,
`w(n) = min(1/x, 1/n) - 1/Y` (`partialSum_sub_partialSum_eq`). We split it into

* the odd primes, `∑_p β(p) w(p) (p/d)`, cut into dyadic blocks `p ∈ [2^j x, 2^{j+1} x)` (and
  `p < 2x` for `j = 0`), each controlled for most `d` by the quadratic large sieve
  (`exists_bad_subset`);
* the rest (the prime `2` and the higher prime powers), which is `O_δ(x^{-1/2+δ})`
  (`abs_sum_rest_le`).
-/

@[expose] public section

open Finset Real ArithmeticFunction

noncomputable section

namespace New.General

/-- A family of twisted prime coefficients, see the module docstring. -/
structure TwistFamily where
  /-- The coefficients `c d n`, e.g. `a_H(n) χ_{-d}(n)`. -/
  c : ℕ → ℕ → ℝ
  /-- The `d`-independent prime coefficients, e.g. `a_H(p)`. -/
  β : ℕ → ℝ
  /-- The degree bound, e.g. `[H : ℚ]`. -/
  g : ℝ
  c_zero : ∀ d, c d 0 = 0
  abs_c_le : ∀ d n, |c d n| ≤ g * Λ n
  c_prime : ∀ d p, d.Prime → d % 4 = 3 → p.Prime → p ≠ 2 → c d p = β p * jacobiSym p d
  abs_β_le : ∀ p, p.Prime → |β p| ≤ g * Real.log p

namespace TwistFamily

variable (F : TwistFamily)

lemma g_nonneg : 0 ≤ F.g := by
  have h := (abs_nonneg _).trans (F.abs_c_le 0 2)
  have hΛ : 0 < Λ 2 := by
    rw [vonMangoldt_apply_prime Nat.prime_two]; exact Real.log_pos (by norm_num)
  nlinarith

end TwistFamily

/-- The weight `w(n) = min(1/x, 1/n) - 1/Y`. -/
def sieveWeight (x Y : ℝ) (n : ℕ) : ℝ := min (1 / x) (1 / (n : ℝ)) - 1 / Y

lemma sieveWeight_nonneg {x Y : ℝ} (hx : 0 < x) (hxY : x ≤ Y) {n : ℕ} (hn1 : 1 ≤ n)
    (hnY : (n : ℝ) ≤ Y) : 0 ≤ sieveWeight x Y n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  unfold sieveWeight
  rw [sub_nonneg, le_min_iff]
  exact ⟨one_div_le_one_div_of_le hx hxY, one_div_le_one_div_of_le hn hnY⟩

lemma sieveWeight_le {x Y : ℝ} (hY : 0 < Y) (n : ℕ) :
    sieveWeight x Y n ≤ min (1 / x) (1 / (n : ℝ)) := by
  unfold sieveWeight
  have : 0 ≤ 1 / Y := by positivity
  linarith

/-- **The estimate at `x`, exact form.** For `0 < x ≤ Y`,
`partialSum c Y - partialSum c x = ∑_{1 ≤ n ≤ Y} c n (min(1/x, 1/n) - 1/Y)`. -/
theorem partialSum_sub_partialSum_eq (c : ℕ → ℝ) {x Y : ℝ} (hx : 0 < x) (hxY : x ≤ Y) :
    partialSum c Y - partialSum c x = ∑ n ∈ Icc 1 ⌊Y⌋₊, c n * sieveWeight x Y n := by
  set f : ℕ → ℝ := fun n ↦ c n * (1 / (n : ℝ) - min (1 / x) (1 / (n : ℝ))) with hf
  have h1 : partialSum c x = ∑ n ∈ Icc 1 ⌊Y⌋₊, f n := by
    have hsub : Icc 1 ⌊x⌋₊ ⊆ Icc 1 ⌊Y⌋₊ := Icc_subset_Icc_right (Nat.floor_le_floor hxY)
    rw [partialSum]
    rw [← sum_subset hsub ?_]
    · refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn1, hnx⟩ := mem_Icc.mp hn
      have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnx
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      simp only [hf]
      rw [min_eq_left (one_div_le_one_div_of_le hn0 hnx')]
    · intro n hn hn'
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hxn : x < n := by
        have : ⌊x⌋₊ < n := by
          by_contra h; exact hn' (mem_Icc.mpr ⟨hn1, not_lt.mp h⟩)
        exact Nat.lt_of_floor_lt this
      simp only [hf]
      rw [min_eq_right (one_div_le_one_div_of_le hx hxn.le), sub_self, mul_zero]
  rw [h1, partialSum, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [hf, sieveWeight]
  ring

/-- The odd primes `≤ N`. -/
def oddPrimesLE (N : ℕ) : Finset ℕ := (Icc 1 N).filter fun p ↦ p.Prime ∧ p ≠ 2

/-- **Splitting off the odd primes.** For `d` prime, `d ≡ 3 (mod 4)`,
`∑_{n ≤ N} c d n w(n) = ∑_{p ≤ N odd prime} β(p) w(p) (p/d) + ∑_{rest} c d n w(n)`. -/
lemma sum_eq_sum_oddPrimes_add (F : TwistFamily) {d : ℕ} (hd : d.Prime) (hd4 : d % 4 = 3)
    (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, F.c d n * w n =
      ∑ p ∈ oddPrimesLE N, F.β p * w p * jacobiSym p d +
        ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬(n.Prime ∧ n ≠ 2)), F.c d n * w n := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun n ↦ n.Prime ∧ n ≠ 2)]
  congr 1
  refine sum_congr rfl fun p hp ↦ ?_
  obtain ⟨-, hpp, hp2⟩ := mem_filter.mp hp
  rw [F.c_prime d p hd hd4 hpp hp2]
  ring

/-- **The rest.** For `0 < δ ≤ 1/2`, `1 ≤ x ≤ Y`, the terms other than odd primes contribute
`|∑_{rest} c d n w(n)| ≤ g (log 2 / x + K_δ x^{-(1/2-δ)})`. -/
theorem abs_sum_rest_le (F : TwistFamily) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {x Y : ℝ} (hx : 1 ≤ x) (hxY : x ≤ Y) :
    |∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n ↦ ¬(n.Prime ∧ n ≠ 2)), F.c d n * sieveWeight x Y n| ≤
      F.g * (Real.log 2 / x + ppConst δ * x ^ (-(1 / 2 - δ))) := by
  classical
  set R := (Icc 1 ⌊Y⌋₊).filter (fun n ↦ ¬(n.Prime ∧ n ≠ 2)) with hR
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := by linarith
  set m : ℕ → ℝ := fun n ↦ Λ n * min (1 / x) (1 / (n : ℝ)) with hm
  have hm0 : ∀ n, 0 ≤ m n := fun n ↦ mul_nonneg vonMangoldt_nonneg (by positivity)
  have hterm : ∀ n ∈ R, |F.c d n * sieveWeight x Y n| ≤ F.g * m n := by
    intro n hn
    obtain ⟨hnI, -⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnY⟩ := mem_Icc.mp hnI
    have hnY' : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY0.le).mp hnY
    have hw0 := sieveWeight_nonneg hx0 hxY hn1 hnY'
    rw [abs_mul, abs_of_nonneg hw0]
    calc |F.c d n| * sieveWeight x Y n ≤ (F.g * Λ n) * min (1 / x) (1 / (n : ℝ)) :=
          mul_le_mul (F.abs_c_le d n) (sieveWeight_le hY0 n) hw0
            (mul_nonneg F.g_nonneg vonMangoldt_nonneg)
      _ = F.g * m n := by simp only [hm]; ring
  have hsplit : ∑ n ∈ R, m n ≤ m 2 + ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (fun n ↦ ¬n.Prime), m n := by
    rw [← sum_filter_add_sum_filter_not R Nat.Prime]
    gcongr
    · -- the primes in `R` are at most `{2}`
      calc ∑ n ∈ R.filter Nat.Prime, m n ≤ ∑ n ∈ ({2} : Finset ℕ), m n := by
            refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ hm0 n
            obtain ⟨hnR, hnp⟩ := mem_filter.mp hn
            have := (mem_filter.mp hnR).2
            simp only [mem_singleton]
            by_contra h; exact this ⟨hnp, h⟩
        _ = m 2 := sum_singleton _ _
    · exact filter_subset _ _
  have hm2 : m 2 ≤ Real.log 2 / x := by
    simp only [hm, vonMangoldt_apply_prime Nat.prime_two]
    calc Real.log 2 * min (1 / x) (1 / ((2 : ℕ) : ℝ)) ≤ Real.log 2 * (1 / x) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.log_nonneg (by norm_num))
      _ = Real.log 2 / x := by ring
  have hpp := sum_filter_not_prime_vonMangoldt_mul_min_le hδ hδ' hx ⌊Y⌋₊
  calc |∑ n ∈ R, F.c d n * sieveWeight x Y n| ≤ ∑ n ∈ R, |F.c d n * sieveWeight x Y n| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ R, F.g * m n := sum_le_sum hterm
    _ = F.g * ∑ n ∈ R, m n := (mul_sum _ _ _).symm
    _ ≤ F.g * (Real.log 2 / x + ppConst δ * x ^ (-(1 / 2 - δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ F.g_nonneg
        simp only [hm] at hsplit hm2 hpp ⊢
        linarith

/-- The form of the quadratic large sieve used here (`exists_card_filter_le`). -/
def LargeSieveBound (C ε : ℝ) : Prop :=
  ∀ {D s : Finset ℕ} {Q Z : ℕ} {x : ℝ}, 1 ≤ x → x ^ 4 ≤ Q → x ≤ Z →
    (∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q) → (∀ n ∈ s, Odd n ∧ Squarefree n ∧ n ≤ Z) →
    ∀ (a : ℕ → ℂ) (T : ℝ),
      (#(D.filter fun d ↦ T ^ 2 ≤ ‖∑ n ∈ s, a n * (jacobiSym n d : ℂ)‖ ^ 2) : ℝ) * T ^ 2 ≤
        C * ((Q : ℝ) * Z) ^ ε * ((Q : ℝ) * Z / x) * ∑ n ∈ s, ‖a n‖ ^ 2

/-- The per-block bound `4 g² L² (C (Q·Q²)^ε Q / x + 3 + 4 log Q)` on `#{bad d} · T²`. -/
def blockConst (g C ε : ℝ) (Q x : ℕ) (L : ℝ) : ℝ :=
  4 * g ^ 2 * L ^ 2 * (C * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x + 3 + 4 * Real.log Q)

/-- The dyadic block index of `p`: `j` with `2^j ≤ p / x < 2^{j+1}` (and `0` for `p < 2x`). -/
def blockIdx (x p : ℕ) : ℕ := Nat.log 2 (p / x)

lemma lt_of_blockIdx {x p : ℕ} (hx : 0 < x) : p < 2 ^ (blockIdx x p + 1) * x := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p / x)
  exact (Nat.div_lt_iff_lt_mul hx).mp h

lemma le_of_blockIdx {x p : ℕ} (hx : 0 < x) (hj : blockIdx x p ≠ 0) :
    2 ^ blockIdx x p * x ≤ p := by
  have hpx : p / x ≠ 0 := by
    intro h; apply hj; simp [blockIdx, h]
  have h := Nat.pow_log_le_self 2 hpx
  exact (Nat.le_div_iff_mul_le hx).mp h

/-- The coefficient bound in a block: for an odd prime `p` in block `j`, with `Z = 2^{j+1} x`,
`|β(p) w(p)| ≤ 2 g log Z / Z`. -/
lemma abs_β_mul_sieveWeight_le (F : TwistFamily) {x : ℕ} (hx : 1 ≤ x) {Y : ℝ}
    (hxY : (x : ℝ) ≤ Y) {p : ℕ} (hp : p.Prime) (hpY : (p : ℝ) ≤ Y) :
    |F.β p * sieveWeight x Y p| ≤
      2 * F.g * Real.log (2 ^ (blockIdx x p + 1) * x : ℕ) / (2 ^ (blockIdx x p + 1) * x : ℕ) := by
  set j := blockIdx x p
  set Z : ℕ := 2 ^ (j + 1) * x with hZ
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hY0 : 0 < Y := hx0.trans_le hxY
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hZpos : (0 : ℝ) < Z := by positivity
  have hpZ : p < Z := lt_of_blockIdx hx
  have hw0 := sieveWeight_nonneg hx0 hxY hp1 hpY
  -- `w(p) ≤ 2 / Z`.
  have hw : sieveWeight x Y p ≤ 2 / Z := by
    refine (sieveWeight_le hY0 p).trans ?_
    rcases eq_or_ne j 0 with hj | hj
    · refine (min_le_left _ _).trans (le_of_eq ?_)
      rw [hZ, hj]; push_cast; field_simp
    · refine (min_le_right _ _).trans ?_
      have h1 : (2 ^ j * x : ℕ) ≤ p := le_of_blockIdx (by omega) hj
      have h2 : ((2 ^ j * x : ℕ) : ℝ) ≤ p := by exact_mod_cast h1
      have h3 : (Z : ℝ) = 2 * ((2 ^ j * x : ℕ) : ℝ) := by rw [hZ]; push_cast; ring
      rw [h3, div_le_div_iff₀ hp0 (by positivity)]
      nlinarith [h2]
  have hlog : Real.log p ≤ Real.log Z :=
    Real.log_le_log hp0 (by exact_mod_cast hpZ.le)
  have hβ := F.abs_β_le p hp
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp1)
  rw [abs_mul, abs_of_nonneg hw0]
  calc |F.β p| * sieveWeight x Y p ≤ (F.g * Real.log Z) * (2 / Z) :=
        mul_le_mul (hβ.trans (mul_le_mul_of_nonneg_left hlog F.g_nonneg)) hw hw0
          (mul_nonneg F.g_nonneg (hlog0.trans hlog))
    _ = 2 * F.g * Real.log Z / Z := by ring

/-- **The block sieve.** Let `1 ≤ x`, `x⁴ ≤ Q`, `x ≤ Y`, `N = ⌊Y⌋`, `J = log₂ N`, and let `D` be a
finite set of odd squarefree `d ≤ Q`. Given the large sieve with constants `C ≥ 0`, `ε ≥ 0` and a
threshold `T > 0`, there is `Bad ⊆ D` with `#Bad · T² ≤ (J + 1) · blockConst` such that for
`d ∈ D \ Bad`, `|∑_{p ≤ N odd prime} β(p) w(p) (p/d)| ≤ (J + 1) T`. -/
theorem exists_bad_subset (F : TwistFamily) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hLS : LargeSieveBound C ε) {x Q : ℕ} (hx : 1 ≤ x) (hxQ : (x : ℝ) ^ 4 ≤ Q) {Y : ℝ}
    (hxY : (x : ℝ) ≤ Y) {D : Finset ℕ} (hD : ∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q) {T : ℝ}
    (hT : 0 < T) :
    ∃ Bad ⊆ D, (#Bad : ℝ) * T ^ 2 ≤ (Nat.log 2 ⌊Y⌋₊ + 1) *
        blockConst F.g C ε Q x (Real.log (2 * ⌊Y⌋₊ * x)) ∧
      ∀ d ∈ D, d ∉ Bad →
        |∑ p ∈ oddPrimesLE ⌊Y⌋₊, F.β p * sieveWeight x Y p * jacobiSym p d| ≤
          (Nat.log 2 ⌊Y⌋₊ + 1) * T := by
  classical
  set N := ⌊Y⌋₊ with hN
  set J := Nat.log 2 N with hJ
  set P := oddPrimesLE N with hP
  set Λm := Real.log (2 * N * x) with hΛm
  set b : ℕ → ℝ := fun p ↦ F.β p * sieveWeight x Y p with hb
  set s : ℕ → Finset ℕ := fun j ↦ P.filter fun p ↦ blockIdx x p = j with hs
  set Zb : ℕ → ℕ := fun j ↦ 2 ^ (j + 1) * x with hZb
  set S : ℕ → ℕ → ℂ := fun j d ↦ ∑ p ∈ s j, (b p : ℂ) * (jacobiSym p d : ℂ) with hS
  set Bad : ℕ → Finset ℕ := fun j ↦ D.filter fun d ↦ T ^ 2 ≤ ‖S j d‖ ^ 2 with hBad
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hY0 : 0 < Y := hx0.trans_le hxY
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ x by exact_mod_cast hx).trans hxY)
  have hQ1 : (1 : ℝ) ≤ Q := by
    have : (1 : ℝ) ≤ (x : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hx)
    linarith
  have hg := F.g_nonneg
  -- Facts about the blocks.
  have hmemP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ p ∧ p ≤ N := by
    intro p hp
    obtain ⟨hpI, hpp, hp2⟩ := mem_filter.mp hp
    exact ⟨hpp, hp2, (mem_Icc.mp hpI).1, (mem_Icc.mp hpI).2⟩
  have hpY : ∀ p ∈ P, (p : ℝ) ≤ Y := fun p hp ↦
    (Nat.le_floor_iff hY0.le).mp (hmemP p hp).2.2.2
  have hblk_le : ∀ p ∈ P, blockIdx x p ≤ J := by
    intro p hp
    exact Nat.log_mono_right ((Nat.div_le_self _ _).trans (hmemP p hp).2.2.2)
  have hZ_le : ∀ j ≤ J, Real.log (Zb j) ≤ Λm := by
    intro j hj
    have h1 : 2 ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : Zb j ≤ 2 * N * x := by
      simp only [hZb]
      calc 2 ^ (j + 1) * x ≤ 2 ^ (J + 1) * x :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 * 2 ^ J * x := by ring
        _ ≤ 2 * N * x := by gcongr
    exact Real.log_le_log (by simp only [hZb]; positivity) (by exact_mod_cast h2)
  have hs_sub : ∀ j, ∀ p ∈ s j, p ∈ P ∧ blockIdx x p = j := fun j p hp ↦ mem_filter.mp hp
  -- The sum of squares in each block.
  have hblock_sq : ∀ j, ∑ p ∈ s j, ‖(b p : ℂ)‖ ^ 2 ≤
      4 * F.g ^ 2 * Real.log (Zb j) ^ 2 / Zb j := by
    intro j
    have hZpos : (0 : ℝ) < Zb j := by simp only [hZb]; positivity
    have hterm : ∀ p ∈ s j, ‖(b p : ℂ)‖ ^ 2 ≤ (2 * F.g * Real.log (Zb j) / Zb j) ^ 2 := by
      intro p hp
      obtain ⟨hpP, hpj⟩ := hs_sub j p hp
      have h := abs_β_mul_sieveWeight_le F hx hxY (hmemP p hpP).1 (hpY p hpP)
      rw [hpj] at h
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hcard : (#(s j) : ℝ) ≤ Zb j := by
      have hsub : s j ⊆ Icc 1 (Zb j) := by
        intro p hp
        obtain ⟨hpP, hpj⟩ := hs_sub j p hp
        have := lt_of_blockIdx (p := p) (x := x) (by omega)
        rw [hpj] at this
        exact mem_Icc.mpr ⟨(hmemP p hpP).2.2.1, this.le⟩
      have := card_le_card hsub
      simp only [Nat.card_Icc, add_tsub_cancel_right] at this
      exact_mod_cast this
    calc ∑ p ∈ s j, ‖(b p : ℂ)‖ ^ 2 ≤ ∑ _p ∈ s j, (2 * F.g * Real.log (Zb j) / Zb j) ^ 2 :=
          sum_le_sum hterm
      _ = #(s j) * (2 * F.g * Real.log (Zb j) / Zb j) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Zb j * (2 * F.g * Real.log (Zb j) / Zb j) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = 4 * F.g ^ 2 * Real.log (Zb j) ^ 2 / Zb j := by field_simp; ring
  -- Blocks are odd squarefree and `≤ Zb j`.
  have hs_odd : ∀ j, ∀ p ∈ s j, Odd p ∧ Squarefree p ∧ p ≤ Zb j := by
    intro j p hp
    obtain ⟨hpP, hpj⟩ := hs_sub j p hp
    obtain ⟨hpp, hp2, -, -⟩ := hmemP p hpP
    have := lt_of_blockIdx (p := p) (x := x) (by omega)
    rw [hpj] at this
    exact ⟨hpp.odd_of_ne_two hp2, hpp.squarefree, this.le⟩
  -- The bad count in each block.
  have hbad_block : ∀ j ≤ J, (#(Bad j) : ℝ) * T ^ 2 ≤ blockConst F.g C ε Q x Λm := by
    intro j hj
    have hZpos : (0 : ℝ) < Zb j := by simp only [hZb]; positivity
    have hlogZ0 : 0 ≤ Real.log (Zb j) := Real.log_nonneg (by
      have : 1 ≤ Zb j := by simp only [hZb]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this)
    have hlogZ := hZ_le j hj
    have hlogZsq : Real.log (Zb j) ^ 2 ≤ Λm ^ 2 := pow_le_pow_left₀ hlogZ0 hlogZ 2
    have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    have hxZ : (x : ℝ) ≤ Zb j := by
      simp only [hZb]; push_cast
      have : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hA := hblock_sq j
    have hAnn : 0 ≤ 4 * F.g ^ 2 * Real.log (Zb j) ^ 2 / Zb j := by positivity
    rcases le_or_gt (Zb j : ℝ) ((Q : ℝ) ^ 2) with hZQ | hZQ
    · -- `Zb j ≤ Q²`: the region theorem.
      have h := hLS (D := D) (s := s j) (Q := Q) (Z := Zb j) (x := x)
        (by exact_mod_cast hx) hxQ hxZ hD (hs_odd j) (fun n ↦ (b n : ℂ)) T
      refine h.trans ?_
      have hQZ : ((Q : ℝ) * Zb j) ^ ε ≤ ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hZQ (by positivity)) hε
      calc C * ((Q : ℝ) * Zb j) ^ ε * ((Q : ℝ) * Zb j / x) * ∑ n ∈ s j, ‖(b n : ℂ)‖ ^ 2
          ≤ C * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * ((Q : ℝ) * Zb j / x) *
              (4 * F.g ^ 2 * Real.log (Zb j) ^ 2 / Zb j) := by
            gcongr
        _ = 4 * F.g ^ 2 * Real.log (Zb j) ^ 2 * (C * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x) := by
            field_simp
        _ ≤ 4 * F.g ^ 2 * Λm ^ 2 * (C * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x) := by
            gcongr
        _ ≤ blockConst F.g C ε Q x Λm := by
            unfold blockConst
            have : 0 ≤ 4 * F.g ^ 2 * Λm ^ 2 := by positivity
            nlinarith
    · -- `Zb j > Q²`: the classical large sieve.
      set a : ℕ → ℂ := fun n ↦ if n ∈ s j then (b n : ℂ) else 0 with ha
      have hsum_eq : ∀ d, ∑ n ∈ Icc 1 (Zb j), a n * (jacobiSym n d : ℂ) = S j d := by
        intro d
        have hsub : s j ⊆ Icc 1 (Zb j) := fun p hp ↦
          mem_Icc.mpr ⟨(hmemP p (hs_sub j p hp).1).2.2.1, (hs_odd j p hp).2.2⟩
        rw [hS, ← sum_subset hsub (fun n _ hn ↦ by simp [ha, hn])]
        exact sum_congr rfl fun n hn ↦ by simp [ha, hn]
      have hsq_eq : ∑ n ∈ Icc 1 (Zb j), ‖a n‖ ^ 2 = ∑ p ∈ s j, ‖(b p : ℂ)‖ ^ 2 := by
        have hsub : s j ⊆ Icc 1 (Zb j) := fun p hp ↦
          mem_Icc.mpr ⟨(hmemP p (hs_sub j p hp).1).2.2.1, (hs_odd j p hp).2.2⟩
        rw [← sum_subset hsub (fun n _ hn ↦ by simp [ha, hn])]
        exact sum_congr rfl fun n hn ↦ by simp [ha, hn]
      have hLS2 := largeSieve_jacobiSym hD (Zb j) a
      simp only [hsum_eq, hsq_eq] at hLS2
      have hMarkov := card_filter_le_sum_norm_sq_div D (S j) T
      refine hMarkov.trans (hLS2.trans ?_)
      have hlogQ' : 0 ≤ 1 + 2 * Real.log Q := by linarith
      calc ((Zb j : ℝ) + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) * ∑ p ∈ s j, ‖(b p : ℂ)‖ ^ 2
          ≤ ((Zb j : ℝ) + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) *
              (4 * F.g ^ 2 * Real.log (Zb j) ^ 2 / Zb j) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
        _ = 4 * F.g ^ 2 * Real.log (Zb j) ^ 2 *
              (1 + 2 * ((Q : ℝ) ^ 2 / Zb j) * (1 + 2 * Real.log Q)) := by
            field_simp
        _ ≤ 4 * F.g ^ 2 * Λm ^ 2 * (1 + 2 * 1 * (1 + 2 * Real.log Q)) := by
            have hQZ : (Q : ℝ) ^ 2 / Zb j ≤ 1 := by
              rw [div_le_one hZpos]; exact hZQ.le
            have hQZ0 : 0 ≤ (Q : ℝ) ^ 2 / Zb j := by positivity
            gcongr
        _ ≤ blockConst F.g C ε Q x Λm := by
            unfold blockConst
            have h1 : 0 ≤ C * ((Q : ℝ) * (Q : ℝ) ^ 2) ^ ε * Q / x := by positivity
            have h2 : 0 ≤ 4 * F.g ^ 2 * Λm ^ 2 := by positivity
            nlinarith
  refine ⟨(range (J + 1)).biUnion Bad, fun d hd ↦ ?_, ?_, ?_⟩
  · obtain ⟨j, -, hdj⟩ := mem_biUnion.mp hd
    exact (mem_filter.mp hdj).1
  · calc (#((range (J + 1)).biUnion Bad) : ℝ) * T ^ 2 ≤ (∑ j ∈ range (J + 1), #(Bad j)) * T ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_biUnion_le) (sq_nonneg _)
      _ = ∑ j ∈ range (J + 1), (#(Bad j) : ℝ) * T ^ 2 := by push_cast; rw [sum_mul]
      _ ≤ ∑ _j ∈ range (J + 1), blockConst F.g C ε Q x Λm :=
          sum_le_sum fun j hj ↦ hbad_block j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = (J + 1) * blockConst F.g C ε Q x Λm := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · intro d hd hdBad
    have hgood : ∀ j ∈ range (J + 1), ‖S j d‖ ≤ T := by
      intro j hj
      have hnot : d ∉ Bad j := fun h ↦ hdBad (mem_biUnion.mpr ⟨j, hj, h⟩)
      have : ¬T ^ 2 ≤ ‖S j d‖ ^ 2 := fun h ↦ hnot (mem_filter.mpr ⟨hd, h⟩)
      replace this := not_le.mp this
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hT.le (by norm_num)).mp this |>.le
    have hmaps : ∀ p ∈ P, blockIdx x p ∈ range (J + 1) := fun p hp ↦
      mem_range.mpr (Nat.lt_succ_of_le (hblk_le p hp))
    have hdecomp : ((∑ p ∈ P, b p * jacobiSym p d : ℝ) : ℂ) = ∑ j ∈ range (J + 1), S j d := by
      push_cast
      rw [← sum_fiberwise_of_maps_to hmaps]
    have hnorm : |∑ p ∈ P, b p * jacobiSym p d| ≤ ∑ j ∈ range (J + 1), ‖S j d‖ := by
      have h := norm_sum_le (range (J + 1)) (fun j ↦ S j d)
      rw [← hdecomp, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
    calc |∑ p ∈ P, F.β p * sieveWeight x Y p * jacobiSym p d|
        = |∑ p ∈ P, b p * jacobiSym p d| := rfl
      _ ≤ ∑ j ∈ range (J + 1), ‖S j d‖ := hnorm
      _ ≤ ∑ _j ∈ range (J + 1), T := sum_le_sum hgood
      _ = (J + 1) * T := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end New.General
