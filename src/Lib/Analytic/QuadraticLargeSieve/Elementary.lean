module

public import Lib.Analytic.QuadraticLargeSieve.DenominatorPV
public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Elementary quadratic large sieve and the region theorem

We prove an elementary mean-value bound for real character sums and combine it with the classical
Pólya–Vinogradov large sieve (`New.General.sum_norm_sq_sum_jacobiSym_le`) into a single bound valid in
the whole range `Q ≥ x⁴`, `Z ≥ x` (including `Q = x⁶`).

## Main results

* `New.General.sum_sq_sum_jacobiSym_le`: the moduli-side bound
  `∑_{w ≤ V odd} (∑_{m ∈ D} (m/w))² ≤ M V + M² Λ(M)` for odd squarefree `m ≤ M`, where
  `Λ(M) = 4M(1 + log 4M²)` (`New.General.pvConst`) comes from Pólya–Vinogradov in the denominator.
* `New.General.sum_norm_sq_sum_jacobiSym_le_sqrt`: the **elementary bound**
  `∑_{m ∈ D} |∑_{n ∈ s} a_n (m/n)|² ≤ √(Δ (M N² + M² Λ(M))) ∑ |a_n|²`, where `Δ` bounds the
  divisor function on `[1, N²]`. The proof expands the square, writes
  `(m/n₁)(m/n₂) = (m/n₁n₂)`, groups the pairs `(n₁, n₂)` by `w = n₁n₂` (at most `τ(w)` pairs
  each) and applies Cauchy–Schwarz. For `N ≥ M^{1/2}` this is at least as strong as the bound
  `(MN)^ε (M + M^{1/2} N + M^{5/4} N^{1/2})`, and it covers the whole range in which
  that bound is used.
* `New.General.sum_norm_sq_sum_jacobiSym_le_two_mul_of_reciprocal`: quadratic reciprocity transfers a
  bound for `∑_d |∑_n a_n (d/n)|²` to `∑_d |∑_n a_n (n/d)|²` at the cost of a factor `2`.
* `New.General.sum_norm_sq_sum_jacobiSym_le_region`: for `x ≥ 1`, `Q ≥ x⁴`, `Z ≥ x`,
  `∑_{d ∈ D} |∑_{n ∈ s} a_n (d/n)|² ≤ R · (QZ/x) ∑ |a_n|²` with an explicit logarithmic and
  divisor factor `R` (`New.General.regionConst`). Pólya–Vinogradov handles `Z ≤ Q/x` and the
  elementary bound handles `Z > Q/x`.
* `New.General.sum_norm_sq_sum_jacobiSym_le_lemma51`: the same bound for the sums `∑_n a_n (n/d)`, with
  `d` the modulus, at the cost of a factor `2`.
* `New.General.exists_sum_norm_sq_sum_jacobiSym_le`: the `ε`-form
  `∑_{d ∈ D} |∑_{n ∈ s} a_n (n/d)|² ≤ C_ε (QZ)^ε (QZ/x) ∑ |a_n|²`.
* `New.General.exists_card_filter_le`: the corresponding Markov exclusion count.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

noncomputable section

namespace New.General

/-! ### The moduli side -/

/-- The Pólya–Vinogradov constant `Λ(M) = 4M (1 + log 4M²)` that bounds the denominator sums
`∑_{w ≤ V odd} (m₁m₂/w)` for distinct odd squarefree `m₁, m₂ ≤ M`. -/
def pvConst (M : ℕ) : ℝ := 4 * (M : ℝ) * (1 + Real.log (4 * (M : ℝ) ^ 2))

lemma pvConst_nonneg (M : ℕ) : 0 ≤ pvConst M := by
  unfold pvConst
  rcases Nat.eq_zero_or_pos M with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ M := by exact_mod_cast h
    have : 0 ≤ Real.log (4 * (M : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    positivity

/-- The number of elements of a finite set `D` of odd moduli `≤ M` is at most `M`. -/
lemma card_le_of_forall_odd_le {D : Finset ℕ} {M : ℕ} (hD : ∀ m ∈ D, Odd m ∧ m ≤ M) :
    (#D : ℝ) ≤ M := by
  have hsub : D ⊆ Icc 1 M := fun m hm ↦ mem_Icc.mpr ⟨(hD m hm).1.pos, (hD m hm).2⟩
  have := card_le_card hsub
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  exact_mod_cast this

/-- For distinct odd squarefree `m₁, m₂ ≤ M`, `|∑_{w ≤ V odd} (m₁m₂/w)| ≤ Λ(M)`. -/
theorem abs_sum_filter_odd_jacobiSym_mul_le {m₁ m₂ M : ℕ} (h₁ : Odd m₁ ∧ Squarefree m₁ ∧ m₁ ≤ M)
    (h₂ : Odd m₂ ∧ Squarefree m₂ ∧ m₂ ≤ M) (hne : m₁ ≠ m₂) (V : ℕ) :
    |∑ w ∈ (Icc 1 V).filter Odd, (jacobiSym ((m₁ : ℤ) * m₂) w : ℝ)| ≤ pvConst M := by
  have hodd : Odd (m₁ * m₂) := h₁.1.mul h₂.1
  have h := abs_sum_filter_odd_jacobiSym_le hodd
    (not_isSquare_mul_of_squarefree_of_ne h₁.2.1 h₂.2.1 hne) V
  push_cast at h
  refine h.trans ?_
  have hk1 : (1 : ℝ) ≤ (m₁ : ℝ) * m₂ := by exact_mod_cast hodd.pos
  have hkM : (m₁ : ℝ) * m₂ ≤ (M : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast h₁.2.2) (by exact_mod_cast h₂.2.2) (by positivity)
      (by positivity)
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hs : Real.sqrt (4 * ((m₁ : ℝ) * m₂)) ≤ 2 * M := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hl : Real.log (4 * ((m₁ : ℝ) * m₂)) ≤ Real.log (4 * (M : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl0 : 0 ≤ 1 + Real.log (4 * ((m₁ : ℝ) * m₂)) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * ((m₁ : ℝ) * m₂))]
  calc 2 * Real.sqrt (4 * ((m₁ : ℝ) * m₂)) * (1 + Real.log (4 * ((m₁ : ℝ) * m₂)))
      ≤ 2 * (2 * M) * (1 + Real.log (4 * (M : ℝ) ^ 2)) :=
        mul_le_mul (by linarith) (by linarith) hl0 (by positivity)
    _ = pvConst M := by unfold pvConst; ring

/-- **The moduli-side bound.** For a finite set `D` of odd squarefree `m ≤ M` and every `V`,
`∑_{w ≤ V odd} (∑_{m ∈ D} (m/w))² ≤ M V + M² Λ(M)`. -/
theorem sum_sq_sum_jacobiSym_le {D : Finset ℕ} {M : ℕ}
    (hD : ∀ m ∈ D, Odd m ∧ Squarefree m ∧ m ≤ M) (V : ℕ) :
    ∑ w ∈ (Icc 1 V).filter Odd, (∑ m ∈ D, (jacobiSym m w : ℝ)) ^ 2 ≤
      M * V + M ^ 2 * pvConst M := by
  classical
  set W := (Icc 1 V).filter Odd with hW
  have hP0 := pvConst_nonneg M
  have hcard : (#D : ℝ) ≤ M := card_le_of_forall_odd_le fun m hm ↦ ⟨(hD m hm).1, (hD m hm).2.2⟩
  have hWV : (#W : ℝ) ≤ V := by
    have := card_filter_le (Icc 1 V) Odd
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  -- Expand the square and interchange.
  have hexp : ∑ w ∈ W, (∑ m ∈ D, (jacobiSym m w : ℝ)) ^ 2 =
      ∑ m₁ ∈ D, ∑ m₂ ∈ D, ∑ w ∈ W, (jacobiSym ((m₁ : ℤ) * m₂) w : ℝ) := by
    have h1 : ∀ w ∈ W, (∑ m ∈ D, (jacobiSym m w : ℝ)) ^ 2 =
        ∑ m₁ ∈ D, ∑ m₂ ∈ D, (jacobiSym ((m₁ : ℤ) * m₂) w : ℝ) := by
      intro w _
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun m₁ _ ↦ sum_congr rfl fun m₂ _ ↦ ?_
      rw [jacobiSym.mul_left, Int.cast_mul]
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun m₁ _ ↦ sum_comm
  rw [hexp]
  -- Bound the inner sums over `w`.
  have hinner : ∀ m₁ ∈ D, ∀ m₂ ∈ D, ∑ w ∈ W, (jacobiSym ((m₁ : ℤ) * m₂) w : ℝ) ≤
      (if m₂ = m₁ then (V : ℝ) else 0) + pvConst M := by
    intro m₁ hm₁ m₂ hm₂
    split_ifs with h
    · subst h
      have : ∑ w ∈ W, (jacobiSym ((m₂ : ℤ) * m₂) w : ℝ) ≤ ∑ _w ∈ W, (1 : ℝ) := by
        refine sum_le_sum fun w _ ↦ ?_
        rcases jacobiSym.trichotomy ((m₂ : ℤ) * m₂) w with h | h | h <;> simp [h]
      rw [sum_const, nsmul_eq_mul, mul_one] at this
      linarith
    · exact (le_abs_self _).trans
        ((abs_sum_filter_odd_jacobiSym_mul_le (hD m₁ hm₁) (hD m₂ hm₂) (Ne.symm h) V).trans
          (by linarith))
  calc ∑ m₁ ∈ D, ∑ m₂ ∈ D, ∑ w ∈ W, (jacobiSym ((m₁ : ℤ) * m₂) w : ℝ)
      ≤ ∑ m₁ ∈ D, ∑ m₂ ∈ D, ((if m₂ = m₁ then (V : ℝ) else 0) + pvConst M) :=
        sum_le_sum fun m₁ hm₁ ↦ sum_le_sum fun m₂ hm₂ ↦ hinner m₁ hm₁ m₂ hm₂
    _ = ∑ m₁ ∈ D, ((V : ℝ) + #D * pvConst M) := by
        refine sum_congr rfl fun m₁ hm₁ ↦ ?_
        rw [sum_add_distrib, sum_ite_eq' D m₁]
        simp only [hm₁, ↓reduceIte, sum_const, nsmul_eq_mul]
    _ = #D * V + (#D : ℝ) ^ 2 * pvConst M := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ M * V + M ^ 2 * pvConst M := by
        have h2 : (#D : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hcard 2
        have := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg V)
        have := mul_le_mul_of_nonneg_right h2 hP0
        linarith

/-! ### The elementary bound -/

/-- **Grouping pairs by their product.** If every `n ∈ s` is odd and `≤ N`, and `Δ` bounds the
number of divisors on `[1, N²]`, then for nonnegative `f`,
`∑_{(n₁, n₂) ∈ s × s} f(n₁n₂) ≤ Δ ∑_{w ≤ N² odd} f(w)`. -/
theorem sum_product_mul_le {s : Finset ℕ} {N : ℕ} (hs : ∀ n ∈ s, Odd n ∧ n ≤ N) {Δ : ℝ}
    (hΔ : ∀ w ∈ Icc 1 (N ^ 2), (#w.divisors : ℝ) ≤ Δ) {f : ℕ → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ p ∈ s ×ˢ s, f (p.1 * p.2) ≤ Δ * ∑ w ∈ (Icc 1 (N ^ 2)).filter Odd, f w := by
  classical
  set W := (Icc 1 (N ^ 2)).filter Odd with hW
  have hmaps : ∀ p ∈ s ×ˢ s, p.1 * p.2 ∈ W := by
    intro p hp
    rw [mem_product] at hp
    obtain ⟨h1o, h1N⟩ := hs _ hp.1
    obtain ⟨h2o, h2N⟩ := hs _ hp.2
    simp only [hW, mem_filter, mem_Icc]
    exact ⟨⟨(h1o.mul h2o).pos, by rw [sq]; exact Nat.mul_le_mul h1N h2N⟩, h1o.mul h2o⟩
  calc ∑ p ∈ s ×ˢ s, f (p.1 * p.2)
      = ∑ w ∈ W, ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 * p.2 = w), f w :=
        (sum_fiberwise_of_maps_to' hmaps f).symm
    _ ≤ ∑ w ∈ W, Δ * f w := by
        refine sum_le_sum fun w hw ↦ ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hf w)
        have hwI : w ∈ Icc 1 (N ^ 2) := (mem_filter.mp hw).1
        have hw0 : w ≠ 0 := by have := (mem_Icc.mp hwI).1; omega
        refine le_trans ?_ (hΔ w hwI)
        exact_mod_cast card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.1)
          (fun p hp ↦ by
            have hp' := mem_filter.mp (mem_coe.mp hp)
            exact mem_coe.mpr (Nat.mem_divisors.mpr ⟨Dvd.intro p.2 hp'.2, hw0⟩))
          (fun p hp q hq hpq ↦ by
            have hp' := mem_filter.mp (mem_coe.mp hp)
            have hq' := mem_filter.mp (mem_coe.mp hq)
            have hpq' : p.1 = q.1 := hpq
            have hp1 : 0 < p.1 := (hs _ (mem_product.mp hp'.1).1).1.pos
            have h2 : p.1 * p.2 = p.1 * q.2 := by rw [hp'.2, ← hq'.2, hpq']
            exact Prod.ext hpq' (Nat.eq_of_mul_eq_mul_left hp1 h2))
    _ = Δ * ∑ w ∈ W, f w := (mul_sum _ _ _).symm

/-- **Elementary quadratic large sieve.** Let `D` be a finite set of odd squarefree `m ≤ M`, let
`s` be a finite set of odd `n ≤ N`, and let `Δ ≥ 0` bound the number of divisors on `[1, N²]`.
Then `∑_{m ∈ D} |∑_{n ∈ s} a_n (m/n)|² ≤ √(Δ (M N² + M² Λ(M))) ∑_{n ∈ s} |a_n|²`. -/
theorem sum_norm_sq_sum_jacobiSym_le_sqrt {D s : Finset ℕ} {M N : ℕ}
    (hD : ∀ m ∈ D, Odd m ∧ Squarefree m ∧ m ≤ M) (hs : ∀ n ∈ s, Odd n ∧ n ≤ N) {Δ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ : ∀ w ∈ Icc 1 (N ^ 2), (#w.divisors : ℝ) ≤ Δ) (a : ℕ → ℂ) :
    ∑ m ∈ D, ‖∑ n ∈ s, a n * (jacobiSym m n : ℂ)‖ ^ 2 ≤
      Real.sqrt (Δ * (M * N ^ 2 + M ^ 2 * pvConst M)) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  set A := ∑ n ∈ s, ‖a n‖ ^ 2 with hA
  set c : ℕ → ℝ := fun w ↦ ∑ m ∈ D, (jacobiSym m w : ℝ) with hc
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ ↦ by positivity
  -- Expand each square as a sum over pairs.
  have hexp : ∀ m ∈ D, ‖∑ n ∈ s, a n * (jacobiSym m n : ℂ)‖ ^ 2 =
      (∑ p ∈ s ×ˢ s, a p.2 * conj (a p.1) * (jacobiSym m (p.1 * p.2) : ℂ)).re := by
    intro m _
    have h := Complex.conj_mul' (∑ n ∈ s, a n * (jacobiSym m n : ℂ))
    have hre := congrArg Complex.re h
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre, map_sum, sum_mul_sum, sum_product]
    congr 1
    refine sum_congr rfl fun n₁ hn₁ ↦ sum_congr rfl fun n₂ hn₂ ↦ ?_
    have : NeZero n₁ := ⟨(hs n₁ hn₁).1.pos.ne'⟩
    have : NeZero n₂ := ⟨(hs n₂ hn₂).1.pos.ne'⟩
    dsimp only
    rw [jacobiSym.mul_right]
    simp only [map_mul, map_intCast, Int.cast_mul]
    ring
  -- Interchange with the sum over `m`.
  have hS : ∑ m ∈ D, ‖∑ n ∈ s, a n * (jacobiSym m n : ℂ)‖ ^ 2 =
      (∑ p ∈ s ×ˢ s, a p.2 * conj (a p.1) * (c (p.1 * p.2) : ℂ)).re := by
    rw [sum_congr rfl hexp, ← Complex.re_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [hc]
    push_cast
    rw [mul_sum]
  set X := ∑ p ∈ s ×ˢ s, (‖a p.2‖ * ‖a p.1‖) * |c (p.1 * p.2)| with hX
  have hSX : (∑ p ∈ s ×ˢ s, a p.2 * conj (a p.1) * (c (p.1 * p.2) : ℂ)).re ≤ X := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  -- Cauchy–Schwarz over pairs.
  have hCS : X ^ 2 ≤ (A * A) * ∑ p ∈ s ×ˢ s, c (p.1 * p.2) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (s ×ˢ s) (fun p ↦ ‖a p.2‖ * ‖a p.1‖)
      (fun p ↦ |c (p.1 * p.2)|)
    have hAA : ∑ p ∈ s ×ˢ s, (‖a p.2‖ * ‖a p.1‖) ^ 2 = A * A := by
      rw [sum_product, hA, sum_mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      dsimp only
      ring
    simp only [sq_abs] at h
    rw [hAA] at h
    exact h
  -- Group the pairs by their product, then use the moduli-side bound.
  have hfib := sum_product_mul_le hs hΔ (f := fun w ↦ c w ^ 2) fun w ↦ sq_nonneg _
  have hmod := sum_sq_sum_jacobiSym_le hD (N ^ 2)
  push_cast at hmod
  have hT : ∑ p ∈ s ×ˢ s, c (p.1 * p.2) ^ 2 ≤ Δ * (M * N ^ 2 + M ^ 2 * pvConst M) :=
    hfib.trans (mul_le_mul_of_nonneg_left hmod hΔ0)
  rw [hS]
  calc (∑ p ∈ s ×ˢ s, a p.2 * conj (a p.1) * (c (p.1 * p.2) : ℂ)).re
      ≤ X := hSX
    _ ≤ |X| := le_abs_self X
    _ ≤ Real.sqrt ((A * A) * ∑ p ∈ s ×ˢ s, c (p.1 * p.2) ^ 2) := Real.abs_le_sqrt hCS
    _ ≤ Real.sqrt ((A * A) * (Δ * (M * N ^ 2 + M ^ 2 * pvConst M))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hT (mul_self_nonneg A))
    _ = Real.sqrt (Δ * (M * N ^ 2 + M ^ 2 * pvConst M)) * A := by
        rw [Real.sqrt_mul (mul_self_nonneg A), Real.sqrt_mul_self hA0, mul_comm]

/-! ### Reciprocity -/

/-- For odd `n ≡ 3 (mod 4)` and odd `d`, `(n/d) = σ_d (d/n)` with a sign `σ_d` depending only
on `d`. -/
lemma jacobiSym_eq_sign_mul_of_three_mod_four {n d : ℕ} (hn : n % 4 = 3) (hd : Odd d) :
    jacobiSym n d = (if d % 4 = 1 then 1 else -1) * jacobiSym d n := by
  have hd' : d % 4 = 1 ∨ d % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hd; omega
  rcases hd' with h | h
  · simp only [h, ↓reduceIte, one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h
  · have h' : ¬d % 4 = 1 := by omega
    simp only [h', ↓reduceIte, neg_one_mul]
    exact jacobiSym.quadratic_reciprocity_three_mod_four hn h

/-- **Reciprocity transfer.** Let `D` and `s` consist of odd numbers. If
`∑_{d ∈ D} |∑_{n ∈ t} b_n (d/n)|² ≤ K ∑_{n ∈ t} |b_n|²` for every `t ⊆ s` and every `b`, then
`∑_{d ∈ D} |∑_{n ∈ s} a_n (n/d)|² ≤ 2K ∑_{n ∈ s} |a_n|²`. The sum is split according to
`n mod 4`; on each part `(n/d) = ± (d/n)` with a sign depending only on `d`. -/
theorem sum_norm_sq_sum_jacobiSym_le_two_mul_of_reciprocal {D s : Finset ℕ}
    (hD : ∀ d ∈ D, Odd d) (hs : ∀ n ∈ s, Odd n) {K : ℝ}
    (hK : ∀ t ⊆ s, ∀ b : ℕ → ℂ,
      ∑ d ∈ D, ‖∑ n ∈ t, b n * (jacobiSym d n : ℂ)‖ ^ 2 ≤ K * ∑ n ∈ t, ‖b n‖ ^ 2)
    (a : ℕ → ℂ) :
    ∑ d ∈ D, ‖∑ n ∈ s, a n * (jacobiSym n d : ℂ)‖ ^ 2 ≤ 2 * K * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  classical
  set s₁ := s.filter fun n ↦ n % 4 = 1 with hs₁
  set s₃ := s.filter fun n ↦ ¬n % 4 = 1 with hs₃
  set x : ℕ → ℂ := fun d ↦ ∑ n ∈ s₁, a n * (jacobiSym d n : ℂ) with hx
  set y : ℕ → ℂ := fun d ↦ ∑ n ∈ s₃, a n * (jacobiSym d n : ℂ) with hy
  have hsplit : ∀ d ∈ D, ∑ n ∈ s, a n * (jacobiSym n d : ℂ) =
      x d + ((if d % 4 = 1 then 1 else -1 : ℤ) : ℂ) * y d := by
    intro d hd
    rw [← sum_filter_add_sum_filter_not s fun n ↦ n % 4 = 1, hx, hy, mul_sum]
    dsimp only
    congr 1
    · refine sum_congr rfl fun n hn ↦ ?_
      rw [jacobiSym.quadratic_reciprocity_one_mod_four (mem_filter.mp hn).2 (hD d hd)]
    · refine sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hns, hn1⟩ := mem_filter.mp hn
      have hn3 : n % 4 = 3 := by obtain ⟨k, rfl⟩ := hs n hns; omega
      rw [jacobiSym_eq_sign_mul_of_three_mod_four hn3 (hD d hd), Int.cast_mul]
      ring
  have hpt : ∀ d ∈ D, ‖∑ n ∈ s, a n * (jacobiSym n d : ℂ)‖ ^ 2 ≤
      2 * ‖x d‖ ^ 2 + 2 * ‖y d‖ ^ 2 := by
    intro d hd
    rw [hsplit d hd]
    have hσ : ‖((if d % 4 = 1 then 1 else -1 : ℤ) : ℂ) * y d‖ = ‖y d‖ := by
      rw [norm_mul]; split_ifs <;> simp
    have h1 := norm_add_le (x d) (((if d % 4 = 1 then 1 else -1 : ℤ) : ℂ) * y d)
    rw [hσ] at h1
    have h2 : 0 ≤ ‖x d + ((if d % 4 = 1 then 1 else -1 : ℤ) : ℂ) * y d‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖x d‖ - ‖y d‖), norm_nonneg (x d), norm_nonneg (y d)]
  have h₁ := hK s₁ (filter_subset _ _) a
  have h₃ := hK s₃ (filter_subset _ _) a
  calc ∑ d ∈ D, ‖∑ n ∈ s, a n * (jacobiSym n d : ℂ)‖ ^ 2
      ≤ ∑ d ∈ D, (2 * ‖x d‖ ^ 2 + 2 * ‖y d‖ ^ 2) := sum_le_sum hpt
    _ = 2 * ∑ d ∈ D, ‖x d‖ ^ 2 + 2 * ∑ d ∈ D, ‖y d‖ ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 * (K * ∑ n ∈ s₁, ‖a n‖ ^ 2) + 2 * (K * ∑ n ∈ s₃, ‖a n‖ ^ 2) := by
        gcongr
    _ = 2 * K * ∑ n ∈ s, ‖a n‖ ^ 2 := by
        rw [← sum_filter_add_sum_filter_not s fun n ↦ n % 4 = 1]
        ring

/-! ### The region theorem -/

/-- The logarithmic and divisor factor `Δ (5 + 4 log 4Q² + 4 log Z)` in the region theorem. -/
def regionConst (Q Z : ℕ) (Δ : ℝ) : ℝ :=
  Δ * (5 + 4 * Real.log (4 * (Q : ℝ) ^ 2) + 4 * Real.log Z)

/-- **Region theorem.** Let `x ≥ 1`, `Q ≥ x⁴` and `Z ≥ x`. Let `D` be a finite set of odd
squarefree `d ≤ Q`, `s` a finite set of odd squarefree `n ≤ Z`, and `Δ ≥ 1` a bound for the number
of divisors on `[1, Z²]`. Then
`∑_{d ∈ D} |∑_{n ∈ s} a_n (d/n)|² ≤ R · (QZ/x) ∑_{n ∈ s} |a_n|²` with `R = regionConst Q Z Δ`.

For `Z ≤ Q/x` this is the Pólya–Vinogradov large sieve `(Q + 2Z²(1 + 2 log Z)) ∑ |a_n|²`; for
`Z > Q/x` it is the elementary bound `sum_norm_sq_sum_jacobiSym_le_sqrt`. -/
theorem sum_norm_sq_sum_jacobiSym_le_region {D s : Finset ℕ} {Q Z : ℕ} {x Δ : ℝ} (hx : 1 ≤ x)
    (hQ : x ^ 4 ≤ Q) (hZ : x ≤ Z) (hD : ∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q)
    (hs : ∀ n ∈ s, Odd n ∧ Squarefree n ∧ n ≤ Z) (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ w ∈ Icc 1 (Z ^ 2), (#w.divisors : ℝ) ≤ Δ) (a : ℕ → ℂ) :
    ∑ d ∈ D, ‖∑ n ∈ s, a n * (jacobiSym d n : ℂ)‖ ^ 2 ≤
      regionConst Q Z Δ * (Q * Z / x) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := (one_le_pow₀ hx).trans hQ
  have hZ1 : (1 : ℝ) ≤ Z := hx.trans hZ
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ1
  have hlogQ : 0 ≤ Real.log (4 * (Q : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  have hA0 : 0 ≤ ∑ n ∈ s, ‖a n‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  set Y : ℝ := Q * Z / x with hY
  have hY0 : 0 ≤ Y := by positivity
  rcases le_or_gt ((Z : ℝ) * x) Q with hR1 | hR2
  · -- Region 1: `Z ≤ Q/x`, Pólya–Vinogradov.
    have hsub : D ⊆ Icc 1 Q := fun d hd ↦ mem_Icc.mpr ⟨(hD d hd).1.pos, (hD d hd).2.2⟩
    have h1 : ∑ d ∈ D, ‖∑ n ∈ s, a n * (jacobiSym d n : ℂ)‖ ^ 2 ≤
        ∑ d ∈ Icc 1 Q, ‖∑ n ∈ s, a n * (jacobiSym d n : ℂ)‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have h2 := sum_norm_sq_sum_jacobiSym_le (D := s) (Q := Z) hs Q a
    have hQY : (Q : ℝ) ≤ Y := by rw [hY, le_div_iff₀ hx0]; nlinarith
    have hZY : (Z : ℝ) ^ 2 ≤ Y := by rw [hY, le_div_iff₀ hx0]; nlinarith
    have hrc : 3 + 4 * Real.log Z ≤ regionConst Q Z Δ := by
      unfold regionConst; nlinarith
    have h3 : (Q : ℝ) + 2 * (Z : ℝ) ^ 2 * (1 + 2 * Real.log Z) ≤ regionConst Q Z Δ * Y :=
      calc (Q : ℝ) + 2 * (Z : ℝ) ^ 2 * (1 + 2 * Real.log Z)
          ≤ Y + 2 * Y * (1 + 2 * Real.log Z) := by nlinarith
        _ = (3 + 4 * Real.log Z) * Y := by ring
        _ ≤ regionConst Q Z Δ * Y := mul_le_mul_of_nonneg_right hrc hY0
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hA0))
  · -- Region 2: `Z > Q/x`, the elementary bound.
    have hB := sum_norm_sq_sum_jacobiSym_le_sqrt hD (fun n hn ↦ ⟨(hs n hn).1, (hs n hn).2.2⟩)
      (by linarith) hΔ a
    refine hB.trans (mul_le_mul_of_nonneg_right ?_ hA0)
    set L : ℝ := 1 + Real.log (4 * (Q : ℝ) ^ 2) with hL
    have hL0 : 0 ≤ L := by linarith
    have hpv : pvConst Q = 4 * Q * L := rfl
    have hx2Q : x ^ 2 ≤ Q := (pow_le_pow_right₀ hx (by norm_num : 2 ≤ 4)).trans hQ
    have hQx2 : (Q : ℝ) * x ^ 2 ≤ (Z : ℝ) ^ 2 := by
      have h1 : (Q : ℝ) ^ 2 ≤ ((Z : ℝ) * x) ^ 2 := pow_le_pow_left₀ (by positivity) hR2.le 2
      have h2 : (Q : ℝ) * x ^ 4 ≤ (Q : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hQ (by positivity)
      have h3 : x ^ 2 * ((Q : ℝ) * x ^ 2) ≤ x ^ 2 * (Z : ℝ) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hY2 : Y ^ 2 * x ^ 2 = (Q : ℝ) ^ 2 * (Z : ℝ) ^ 2 := by
      rw [hY, div_pow]; field_simp
    have hT1 : (Q : ℝ) * (Z : ℝ) ^ 2 ≤ Y ^ 2 := by
      have : ((Q : ℝ) * (Z : ℝ) ^ 2) * x ^ 2 ≤ Y ^ 2 * x ^ 2 := by
        rw [hY2]
        have := mul_le_mul_of_nonneg_left hx2Q (by positivity : (0 : ℝ) ≤ Q * (Z : ℝ) ^ 2)
        nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hT2 : (Q : ℝ) ^ 3 ≤ Y ^ 2 := by
      have : (Q : ℝ) ^ 3 * x ^ 2 ≤ Y ^ 2 * x ^ 2 := by
        rw [hY2]
        have := mul_le_mul_of_nonneg_left hQx2 (by positivity : (0 : ℝ) ≤ (Q : ℝ) ^ 2)
        nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hT : (Q : ℝ) * (Z : ℝ) ^ 2 + (Q : ℝ) ^ 2 * pvConst Q ≤ (1 + 4 * L) * Y ^ 2 := by
      rw [hpv]
      have := mul_le_mul_of_nonneg_left hT2 (by positivity : (0 : ℝ) ≤ 4 * L)
      nlinarith
    have hrc : Δ * (1 + 4 * L) ≤ regionConst Q Z Δ := by
      unfold regionConst
      rw [hL]
      nlinarith
    have hrc1 : 1 ≤ regionConst Q Z Δ := le_trans (by nlinarith) hrc
    rw [Real.sqrt_le_left (mul_nonneg (by linarith) hY0)]
    calc Δ * ((Q : ℝ) * (Z : ℝ) ^ 2 + (Q : ℝ) ^ 2 * pvConst Q)
        ≤ Δ * ((1 + 4 * L) * Y ^ 2) := mul_le_mul_of_nonneg_left hT (by linarith)
      _ = (Δ * (1 + 4 * L)) * Y ^ 2 := by ring
      _ ≤ regionConst Q Z Δ * Y ^ 2 := mul_le_mul_of_nonneg_right hrc (sq_nonneg _)
      _ ≤ regionConst Q Z Δ ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (regionConst Q Z Δ * Y) ^ 2 := by ring

/-- **Large-sieve bound (explicit form).** Under the hypotheses of
`sum_norm_sq_sum_jacobiSym_le_region`, for the sums `∑_n a_n (n/d)` with `d` the modulus,
`∑_{d ∈ D} |∑_{n ∈ s} a_n (n/d)|² ≤ 2 R · (QZ/x) ∑_{n ∈ s} |a_n|²`. -/
theorem sum_norm_sq_sum_jacobiSym_le_lemma51 {D s : Finset ℕ} {Q Z : ℕ} {x Δ : ℝ} (hx : 1 ≤ x)
    (hQ : x ^ 4 ≤ Q) (hZ : x ≤ Z) (hD : ∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q)
    (hs : ∀ n ∈ s, Odd n ∧ Squarefree n ∧ n ≤ Z) (hΔ1 : 1 ≤ Δ)
    (hΔ : ∀ w ∈ Icc 1 (Z ^ 2), (#w.divisors : ℝ) ≤ Δ) (a : ℕ → ℂ) :
    ∑ d ∈ D, ‖∑ n ∈ s, a n * (jacobiSym n d : ℂ)‖ ^ 2 ≤
      2 * regionConst Q Z Δ * (Q * Z / x) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have h := sum_norm_sq_sum_jacobiSym_le_two_mul_of_reciprocal (fun d hd ↦ (hD d hd).1)
    (fun n hn ↦ (hs n hn).1) (K := regionConst Q Z Δ * (Q * Z / x))
    (fun t ht b ↦ sum_norm_sq_sum_jacobiSym_le_region hx hQ hZ hD (fun n hn ↦ hs n (ht hn))
      hΔ1 hΔ b) a
  exact h.trans_eq (by ring)

/-- **Large-sieve bound (`ε`-form).** For every `ε > 0` there is `C > 0` such
that for all `x ≥ 1`, `Q ≥ x⁴`, `Z ≥ x`, every finite set `D` of odd squarefree `d ≤ Q`, every
finite set `s` of odd squarefree `n ≤ Z` and all coefficients `a`,
`∑_{d ∈ D} |∑_{n ∈ s} a_n (n/d)|² ≤ C (QZ)^ε (QZ/x) ∑_{n ∈ s} |a_n|²`. -/
theorem exists_sum_norm_sq_sum_jacobiSym_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D s : Finset ℕ} {Q Z : ℕ} {x : ℝ}, 1 ≤ x → x ^ 4 ≤ Q → x ≤ Z →
      (∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q) → (∀ n ∈ s, Odd n ∧ Squarefree n ∧ n ≤ Z) →
      ∀ a : ℕ → ℂ, ∑ d ∈ D, ‖∑ n ∈ s, a n * (jacobiSym n d : ℂ)‖ ^ 2 ≤
        C * ((Q : ℝ) * Z) ^ ε * ((Q : ℝ) * Z / x) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε4 : 0 < ε / 4 := by linarith
  have h24 : 0 < 24 / ε := div_pos (by norm_num) hε
  obtain ⟨C₀, hC₀, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε4
  refine ⟨2 * (1 + C₀) * (17 + 24 / ε), mul_pos (mul_pos two_pos (by linarith)) (by linarith),
    ?_⟩
  intro D s Q Z x hx hQ hZ hD hs a
  have hQ1 : (1 : ℝ) ≤ Q := (one_le_pow₀ hx).trans hQ
  have hZ1 : (1 : ℝ) ≤ Z := hx.trans hZ
  set P : ℝ := (Q : ℝ) * Z with hP
  have hQP : (Q : ℝ) ≤ P := by rw [hP]; nlinarith
  have hZP : (Z : ℝ) ≤ P := by rw [hP]; nlinarith
  have hP1 : 1 ≤ P := hQ1.trans hQP
  have hP0 : 0 < P := by linarith
  have hPe : 1 ≤ P ^ (ε / 2) := Real.one_le_rpow hP1 hε2.le
  have hA0 : 0 ≤ ∑ n ∈ s, ‖a n‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  set Δ : ℝ := max 1 (C₀ * ((Z : ℝ) ^ 2) ^ (ε / 4)) with hΔdef
  have hΔ : ∀ w ∈ Icc 1 (Z ^ 2), (#w.divisors : ℝ) ≤ Δ := by
    intro w hw
    have hwZ : (w : ℝ) ≤ (Z : ℝ) ^ 2 := by exact_mod_cast (mem_Icc.mp hw).2
    exact (hdiv w).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hwZ hε4.le) hC₀.le).trans (le_max_right _ _))
  have hmain := sum_norm_sq_sum_jacobiSym_le_lemma51 hx hQ hZ hD hs (le_max_left _ _) hΔ a
  refine hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) hA0)
  -- `2 R ≤ C P^ε`.
  have hZe : ((Z : ℝ) ^ 2) ^ (ε / 4) ≤ P ^ (ε / 2) := by
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg Z)]
    have h1 : (Z : ℝ) ^ (ε / 4) ≤ P ^ (ε / 4) :=
      Real.rpow_le_rpow (Nat.cast_nonneg Z) hZP hε4.le
    calc ((Z : ℝ) ^ (ε / 4)) ^ 2 ≤ (P ^ (ε / 4)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = P ^ (ε / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
          congr 1; push_cast; ring
  have hΔle : Δ ≤ (1 + C₀) * P ^ (ε / 2) := by
    refine max_le (by nlinarith) ?_
    have := mul_le_mul_of_nonneg_left hZe hC₀.le
    nlinarith
  have hlogP : 12 * Real.log P ≤ (24 / ε) * P ^ (ε / 2) := by
    have h := Real.log_le_rpow_div hP0.le hε2
    have heq : (24 / ε) * P ^ (ε / 2) = 12 * (P ^ (ε / 2) / (ε / 2)) := by
      field_simp; ring
    rw [heq]; linarith
  have hlogQ : Real.log (4 * (Q : ℝ) ^ 2) ≤ 3 + 2 * Real.log P := by
    rw [Real.log_mul (by norm_num) (pow_pos (by linarith) 2).ne', Real.log_pow]
    have h4 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hQl : Real.log Q ≤ Real.log P := Real.log_le_log (by linarith) hQP
    push_cast
    linarith
  have hlogZ : Real.log Z ≤ Real.log P := Real.log_le_log (by linarith) hZP
  have hinner : 5 + 4 * Real.log (4 * (Q : ℝ) ^ 2) + 4 * Real.log Z ≤
      (17 + 24 / ε) * P ^ (ε / 2) := by
    rw [add_mul]; linarith
  have hPP : P ^ (ε / 2) * P ^ (ε / 2) = P ^ ε := by
    rw [← Real.rpow_add hP0]; congr 1; ring
  have hΔ0 : 0 ≤ Δ := le_trans zero_le_one (le_max_left _ _)
  calc 2 * regionConst Q Z Δ
      = 2 * (Δ * (5 + 4 * Real.log (4 * (Q : ℝ) ^ 2) + 4 * Real.log Z)) := rfl
    _ ≤ 2 * (Δ * ((17 + 24 / ε) * P ^ (ε / 2))) := by
        gcongr
    _ ≤ 2 * ((1 + C₀) * P ^ (ε / 2) * ((17 + 24 / ε) * P ^ (ε / 2))) := by
        gcongr
    _ = 2 * (1 + C₀) * (17 + 24 / ε) * P ^ ε := by rw [← hPP]; ring

/-- **Markov exclusion.** For every `ε > 0` there is `C > 0` such that, under
the hypotheses of `exists_sum_norm_sq_sum_jacobiSym_le`, for every threshold `T`,
`#{d ∈ D : T² ≤ |∑_{n ∈ s} a_n (n/d)|²} · T² ≤ C (QZ)^ε (QZ/x) ∑_{n ∈ s} |a_n|²`. -/
theorem exists_card_filter_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D s : Finset ℕ} {Q Z : ℕ} {x : ℝ}, 1 ≤ x → x ^ 4 ≤ Q → x ≤ Z →
      (∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q) → (∀ n ∈ s, Odd n ∧ Squarefree n ∧ n ≤ Z) →
      ∀ (a : ℕ → ℂ) (T : ℝ),
        (#(D.filter fun d ↦ T ^ 2 ≤ ‖∑ n ∈ s, a n * (jacobiSym n d : ℂ)‖ ^ 2) : ℝ) * T ^ 2 ≤
          C * ((Q : ℝ) * Z) ^ ε * ((Q : ℝ) * Z / x) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_sq_sum_jacobiSym_le hε
  exact ⟨C, hC, fun hx hQ hZ hD hs a T ↦
    (card_filter_le_sum_norm_sq_div _ _ T).trans (h hx hQ hZ hD hs a)⟩

end New.General
