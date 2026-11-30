module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The contribution of higher prime powers

The prime powers `p^k` with `k ≥ 2` contribute `O_δ(x^{-1/2+δ})` to sums weighted by
`min(1/x, 1/n)`:

* `New.General.sum_filter_not_prime_vonMangoldt_rpow_le`:
  `∑_{n ≤ N, n not prime} Λ(n) n^{-(1/2+δ)} ≤ K_δ`, uniformly in `N`;
* `New.General.sum_filter_not_prime_vonMangoldt_mul_min_le`:
  `∑_{n ≤ N, n not prime} Λ(n) min(1/x, 1/n) ≤ K_δ x^{-(1/2-δ)}`.

Here `K_δ = (4/δ) ∑_m m^{-(1+δ)}` (`New.General.ppConst`).
-/

@[expose] public section

open Finset Real ArithmeticFunction

noncomputable section

namespace New.General

/-- The constant `K_δ = (4/δ) ∑_m m^{-(1+δ)}`. -/
def ppConst (δ : ℝ) : ℝ := 4 / δ * ∑' m : ℕ, ((m : ℝ) ^ (1 + δ))⁻¹

lemma ppConst_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ ppConst δ :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

/-- `log m · (m^{-σ})^k` summed over `2 ≤ k ≤ N` is at most `m^{-(1+δ)} · 4/δ`, for
`σ = 1/2 + δ`, `0 < δ ≤ 1/2`, `m ≥ 2`. -/
lemma log_mul_sum_rpow_pow_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {m : ℕ} (hm : 2 ≤ m) (N : ℕ) :
    Real.log m * ∑ k ∈ Ico 2 (N + 1), ((m : ℝ) ^ (-(1 / 2 + δ))) ^ k ≤
      4 / δ * ((m : ℝ) ^ (1 + δ))⁻¹ := by
  set r := (m : ℝ) ^ (-(1 / 2 + δ)) with hr
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hr0 : 0 ≤ r := by positivity
  have hr34 : r ≤ 3 / 4 := by
    have h1 : r ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith)
    have h2 : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hm) (by norm_num)
    have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hgeom : ∑ k ∈ Ico 2 (N + 1), r ^ k ≤ r ^ 2 / (1 - r) :=
    geom_sum_Ico_le_of_lt_one hr0 (by linarith)
  have hgeom' : ∑ k ∈ Ico 2 (N + 1), r ^ k ≤ 4 * r ^ 2 := by
    refine hgeom.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg r]
  have hr2 : r ^ 2 = (m : ℝ) ^ (-(1 + 2 * δ)) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
    congr 1; push_cast; ring
  have hlog : Real.log m ≤ (m : ℝ) ^ δ / δ := Real.log_le_rpow_div hm0.le hδ
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg hm1.le
  calc Real.log m * ∑ k ∈ Ico 2 (N + 1), r ^ k ≤ Real.log m * (4 * r ^ 2) :=
        mul_le_mul_of_nonneg_left hgeom' hlog0
    _ ≤ (m : ℝ) ^ δ / δ * (4 * (m : ℝ) ^ (-(1 + 2 * δ))) := by
        rw [hr2]; exact mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = 4 / δ * ((m : ℝ) ^ δ * (m : ℝ) ^ (-(1 + 2 * δ))) := by ring
    _ = 4 / δ * ((m : ℝ) ^ (1 + δ))⁻¹ := by
        rw [← Real.rpow_add hm0, ← Real.rpow_neg hm0.le]
        congr 2; ring

/-- **Higher prime powers, unweighted.** For `0 < δ ≤ 1/2` and every `N`,
`∑_{n ≤ N, n not prime} Λ(n) n^{-(1/2+δ)} ≤ K_δ`. -/
theorem sum_filter_not_prime_vonMangoldt_rpow_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬n.Prime), Λ n * (n : ℝ) ^ (-(1 / 2 + δ)) ≤ ppConst δ := by
  classical
  set S := (Icc 1 N).filter (fun n ↦ ¬n.Prime) with hS
  set S' := S.filter IsPrimePow with hS'
  set T := Icc 2 N ×ˢ Ico 2 (N + 1) with hT
  set g : ℕ × ℕ → ℝ := fun mk ↦ Real.log mk.1 * ((mk.1 : ℝ) ^ (-(1 / 2 + δ))) ^ mk.2 with hg
  set i : ℕ → ℕ × ℕ := fun n ↦ (n.minFac, n.factorization n.minFac) with hi
  -- Only prime powers contribute.
  have h1 : ∑ n ∈ S, Λ n * (n : ℝ) ^ (-(1 / 2 + δ)) = ∑ n ∈ S', Λ n * (n : ℝ) ^ (-(1 / 2 + δ)) := by
    refine (sum_subset (filter_subset _ _) fun n hn hn' ↦ ?_).symm
    have h : ¬IsPrimePow n := fun h ↦ hn' (mem_filter.mpr ⟨hn, h⟩)
    simp [vonMangoldt_apply, h]
  -- Each term equals `g (i n)`.
  have h2 : ∀ n ∈ S', Λ n * (n : ℝ) ^ (-(1 / 2 + δ)) = g (i n) := by
    intro n hn
    have hpp : IsPrimePow n := (mem_filter.mp hn).2
    have hn_eq := hpp.minFac_pow_factorization_eq
    have hm0 : (0 : ℝ) ≤ n.minFac := Nat.cast_nonneg _
    simp only [hg, hi, vonMangoldt_apply, hpp, ↓reduceIte]
    congr 1
    conv_lhs => rw [← hn_eq]
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hm0,
      ← Real.rpow_mul hm0]
    congr 1; ring
  have hinj : Set.InjOn i S' := by
    intro n hn n' hn' h
    have hpp := (mem_filter.mp (mem_coe.mp hn)).2
    have hpp' := (mem_filter.mp (mem_coe.mp hn')).2
    rw [← hpp.minFac_pow_factorization_eq, ← hpp'.minFac_pow_factorization_eq]
    simp only [hi, Prod.mk.injEq] at h
    rw [h.2, h.1]
  have hmaps : ∀ n ∈ S', i n ∈ T := by
    intro n hn
    obtain ⟨hnS, hpp⟩ := mem_filter.mp hn
    obtain ⟨hnI, hnp⟩ := mem_filter.mp hnS
    obtain ⟨hn1, hnN⟩ := mem_Icc.mp hnI
    have hn_eq := hpp.minFac_pow_factorization_eq
    have hprime : n.minFac.Prime := Nat.minFac_prime (by
      rintro rfl; exact (not_isPrimePow_one) hpp)
    have hm2 : 2 ≤ n.minFac := hprime.two_le
    have hmN : n.minFac ≤ N := (Nat.minFac_le (by omega)).trans hnN
    set k := n.factorization n.minFac
    have hk2 : 2 ≤ k := by
      by_contra hk
      rcases (by omega : k = 0 ∨ k = 1) with h0 | h0
      · rw [h0, pow_zero] at hn_eq; rw [← hn_eq] at hpp; exact not_isPrimePow_one hpp
      · rw [h0, pow_one] at hn_eq; rw [← hn_eq] at hnp; exact hnp hprime
    have hkN : k ≤ N := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have h2k : 2 ^ k ≤ n.minFac ^ k := Nat.pow_le_pow_left hm2 k
      omega
    simp only [hT, hi, mem_product, mem_Icc, mem_Ico]
    exact ⟨⟨hm2, hmN⟩, hk2, by omega⟩
  have hg0 : ∀ mk ∈ T, 0 ≤ g mk := by
    intro mk hmk
    have hm2 : 2 ≤ mk.1 := (mem_Icc.mp (mem_product.mp hmk).1).1
    have : (1 : ℝ) ≤ mk.1 := by exact_mod_cast (by omega : 1 ≤ mk.1)
    exact mul_nonneg (Real.log_nonneg this) (by positivity)
  have hsumm : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  calc ∑ n ∈ S, Λ n * (n : ℝ) ^ (-(1 / 2 + δ))
      = ∑ n ∈ S', g (i n) := by rw [h1]; exact sum_congr rfl h2
    _ = ∑ mk ∈ S'.image i, g mk := (sum_image hinj).symm
    _ ≤ ∑ mk ∈ T, g mk :=
        sum_le_sum_of_subset_of_nonneg (fun mk hmk ↦ by
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hmk; exact hmaps n hn)
          (fun mk hmk _ ↦ hg0 mk hmk)
    _ = ∑ m ∈ Icc 2 N, Real.log m * ∑ k ∈ Ico 2 (N + 1), ((m : ℝ) ^ (-(1 / 2 + δ))) ^ k := by
        rw [hT, sum_product]
        exact sum_congr rfl fun m _ ↦ by rw [mul_sum]
    _ ≤ ∑ m ∈ Icc 2 N, 4 / δ * ((m : ℝ) ^ (1 + δ))⁻¹ :=
        sum_le_sum fun m hm ↦ log_mul_sum_rpow_pow_le hδ hδ' (mem_Icc.mp hm).1 N
    _ = 4 / δ * ∑ m ∈ Icc 2 N, ((m : ℝ) ^ (1 + δ))⁻¹ := (mul_sum _ _ _).symm
    _ ≤ ppConst δ :=
        mul_le_mul_of_nonneg_left (hsumm.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)

/-- `min(1/x, 1/n) ≤ x^{-α} n^{-(1-α)}` for `0 ≤ α ≤ 1`, `x ≥ 1`, `n ≥ 1`. -/
lemma min_inv_le_rpow_mul_rpow {x n α : ℝ} (hx : 1 ≤ x) (hn : 1 ≤ n) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    min (1 / x) (1 / n) ≤ x ^ (-α) * n ^ (-(1 - α)) := by
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < n := by linarith
  rcases le_total n x with h | h
  · refine (min_le_left _ _).trans ?_
    have : x ^ (-(1 - α)) ≤ n ^ (-(1 - α)) :=
      Real.rpow_le_rpow_of_nonpos hn0 h (by linarith)
    calc 1 / x = x ^ (-α) * x ^ (-(1 - α)) := by
          rw [← Real.rpow_add hx0, show -α + -(1 - α) = -1 by ring, Real.rpow_neg_one, one_div]
      _ ≤ x ^ (-α) * n ^ (-(1 - α)) := mul_le_mul_of_nonneg_left this (by positivity)
  · refine (min_le_right _ _).trans ?_
    have : n ^ (-α) ≤ x ^ (-α) := Real.rpow_le_rpow_of_nonpos hx0 h (by linarith)
    calc 1 / n = n ^ (-α) * n ^ (-(1 - α)) := by
          rw [← Real.rpow_add hn0, show -α + -(1 - α) = -1 by ring, Real.rpow_neg_one, one_div]
      _ ≤ x ^ (-α) * n ^ (-(1 - α)) := mul_le_mul_of_nonneg_right this (by positivity)

/-- **Higher prime powers, weighted.** For `0 < δ ≤ 1/2`, `x ≥ 1` and every `N`,
`∑_{n ≤ N, n not prime} Λ(n) min(1/x, 1/n) ≤ K_δ x^{-(1/2-δ)}`. -/
theorem sum_filter_not_prime_vonMangoldt_mul_min_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬n.Prime), Λ n * min (1 / x) (1 / (n : ℝ)) ≤
      ppConst δ * x ^ (-(1 / 2 - δ)) := by
  calc ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬n.Prime), Λ n * min (1 / x) (1 / (n : ℝ))
      ≤ ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬n.Prime),
          Λ n * (x ^ (-(1 / 2 - δ)) * (n : ℝ) ^ (-(1 / 2 + δ))) := by
        refine sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
        have hn1 : (1 : ℝ) ≤ n := by
          exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).1
        have := min_inv_le_rpow_mul_rpow hx hn1 (α := 1 / 2 - δ) (by linarith) (by linarith)
        rwa [show -(1 - (1 / 2 - δ)) = -(1 / 2 + δ) by ring] at this
    _ = x ^ (-(1 / 2 - δ)) *
          ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬n.Prime), Λ n * (n : ℝ) ^ (-(1 / 2 + δ)) := by
        rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
    _ ≤ x ^ (-(1 / 2 - δ)) * ppConst δ :=
        mul_le_mul_of_nonneg_left (sum_filter_not_prime_vonMangoldt_rpow_le hδ hδ' N)
          (by positivity)
    _ = ppConst δ * x ^ (-(1 / 2 - δ)) := mul_comm _ _

end New.General
