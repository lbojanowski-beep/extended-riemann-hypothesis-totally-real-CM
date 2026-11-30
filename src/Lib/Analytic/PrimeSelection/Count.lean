module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Primes in a progression in a dyadic window

For `a` coprime to `q`, the number of primes `p ∈ (Q/2, Q]` with `p ≡ a (mod q)` is at least
`Q / (4 φ(q) log Q)` for all large `Q` (`New.General.eventually_card_candidates_ge`). This gives
the `≍_{q₀} Q / log Q` lower bound on candidate moduli; it follows from Mathlib's prime number
theorem in arithmetic
progressions `tendsto_card_prime_modEq_mul_log_div_atTop`.
-/

@[expose] public section

open Finset Filter Nat
open scoped Topology

noncomputable section

namespace New.General

/-- The candidate moduli: the primes `p ∈ (Q/2, Q]` with `p ≡ a (mod q)`. -/
def candidates (q a Q : ℕ) : Finset ℕ :=
  (Ioc (Q / 2) Q).filter fun p ↦ p.Prime ∧ p ≡ a [MOD q]

lemma mem_candidates {q a Q p : ℕ} :
    p ∈ candidates q a Q ↔ (Q / 2 < p ∧ p ≤ Q) ∧ p.Prime ∧ p ≡ a [MOD q] := by
  simp [candidates]

/-- Candidates lie in `[Q/2, Q]` as real numbers. -/
lemma half_le_of_mem_candidates {q a Q p : ℕ} (hp : p ∈ candidates q a Q) :
    (Q : ℝ) / 2 ≤ p ∧ (p : ℝ) ≤ Q := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_candidates.mp hp
  refine ⟨?_, by exact_mod_cast h2⟩
  have : Q ≤ 2 * p := by omega
  have : (Q : ℝ) ≤ 2 * p := by exact_mod_cast this
  linarith

/-- The counting function `π(x; q, a) = #{p ≤ x prime, p ≡ a (mod q)}`. -/
def primeCountMod (q a : ℕ) (x : ℝ) : ℕ :=
  #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]}

lemma card_candidates_eq (q a Q : ℕ) :
    (#(candidates q a Q) : ℝ) = primeCountMod q a Q - primeCountMod q a ((Q : ℝ) / 2) := by
  have hsplit : Ioc 0 Q = Ioc 0 (Q / 2) ∪ Ioc (Q / 2) Q :=
    (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self _ _)).symm
  have hdisj : Disjoint (Ioc 0 (Q / 2)) (Ioc (Q / 2) Q) := Ioc_disjoint_Ioc_of_le le_rfl
  have hfl : ⌊((Q : ℝ) / 2)⌋₊ = Q / 2 := by
    have := Nat.floor_div_natCast (Q : ℝ) 2
    simpa using this
  unfold primeCountMod candidates
  rw [Nat.floor_natCast, hfl, hsplit, filter_union, card_union_of_disjoint
    (disjoint_filter_filter hdisj)]
  push_cast
  ring

/-- **Candidate count.** For `a` coprime to `q`, eventually
`#{p ∈ (Q/2, Q] prime, p ≡ a (mod q)} ≥ Q / (4 φ(q) log Q)`. -/
theorem eventually_card_candidates_ge {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ∀ᶠ Q : ℕ in atTop, (φ q : ℝ)⁻¹ / 4 * (Q / Real.log Q) ≤ #(candidates q a Q) := by
  set L : ℝ := (φ q : ℝ)⁻¹ with hL
  have hL0 : 0 < L := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  have hT := tendsto_card_prime_modEq_mul_log_div_atTop ha
  have e1 : ∀ᶠ x : ℝ in atTop, 9 / 10 * L < primeCountMod q a x * Real.log x / x :=
    hT.eventually (Ioi_mem_nhds (by linarith))
  have e2 : ∀ᶠ x : ℝ in atTop, primeCountMod q a x * Real.log x / x < 11 / 10 * L :=
    hT.eventually (Iio_mem_nhds (by linarith))
  have hQ : Tendsto (fun Q : ℕ ↦ (Q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hQ2 : Tendsto (fun Q : ℕ ↦ (Q : ℝ) / 2) atTop atTop := hQ.atTop_div_const (by norm_num)
  filter_upwards [hQ.eventually e1, hQ2.eventually e2, eventually_ge_atTop 1024] with Q h1 h2 h3
  have hQr : (1024 : ℝ) ≤ Q := by exact_mod_cast h3
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogQ : 10 * Real.log 2 ≤ Real.log Q := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num at hQr ⊢; linarith)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlQ : 0 < Real.log Q := by linarith
  have hlQ2 : Real.log ((Q : ℝ) / 2) = Real.log Q - Real.log 2 :=
    Real.log_div hQ0.ne' (by norm_num)
  have hlQ2' : 9 / 10 * Real.log Q ≤ Real.log ((Q : ℝ) / 2) := by rw [hlQ2]; linarith
  have hlQ2pos : 0 < Real.log ((Q : ℝ) / 2) := by linarith
  set u : ℝ := Q / Real.log Q with hu
  have hu0 : 0 < u := div_pos hQ0 hlQ
  -- Lower bound for `π(Q)`.
  have hπQ : 9 / 10 * L * u < primeCountMod q a Q := by
    rw [lt_div_iff₀ hQ0] at h1
    rw [hu, ← mul_div_assoc, div_lt_iff₀ hlQ]
    linarith
  -- Upper bound for `π(Q/2)`.
  have hπQ2 : (primeCountMod q a ((Q : ℝ) / 2) : ℝ) < 11 / 18 * L * u := by
    rw [div_lt_iff₀ (by positivity)] at h2
    have h2' : (primeCountMod q a ((Q : ℝ) / 2) : ℝ) * Real.log ((Q : ℝ) / 2) <
        11 / 10 * L * ((Q : ℝ) / 2) := h2
    have hπ0 : (0 : ℝ) ≤ primeCountMod q a ((Q : ℝ) / 2) := Nat.cast_nonneg _
    have h3' : (primeCountMod q a ((Q : ℝ) / 2) : ℝ) * (9 / 10 * Real.log Q) <
        11 / 10 * L * ((Q : ℝ) / 2) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlQ2' hπ0) h2'
    rw [hu, ← mul_div_assoc, lt_div_iff₀ hlQ]
    nlinarith
  rw [card_candidates_eq]
  have : L / 4 * u ≤ 9 / 10 * L * u - 11 / 18 * L * u := by nlinarith
  linarith

end New.General
