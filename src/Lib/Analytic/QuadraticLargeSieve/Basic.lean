module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import TauCeti.NumberTheory.DirichletCharacter.PolyaVinogradov
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Conductor
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.LargeSieve
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.SeriesMeanSquare

/-!
# Quadratic large sieve: basic tools

This file collects the elementary tools used throughout the quadratic large sieve
(Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. 72 (1995)):

* `New.General.not_isSquare_mul_of_squarefree_of_ne`: the product of two distinct squarefree integers is
  never a square.
* `New.General.sum_norm_sq_sum_jacobiSym_le` / `New.General.largeSieve_jacobiSym`: the classical quadratic
  large sieve `∑_{d ∈ D} |∑_{n ≤ Z} a_n (n/d)|² ≤ (Z + 2 Q² (1 + 2 log Q)) ∑ |a_n|²` for any set `D`
  of odd squarefree moduli `d ≤ Q`, proved via Tau Ceti's numerator second-moment bound
  (`Finset.sum_norm_sq_jacobiSym_neg_le`) and large-sieve duality
  (`Finset.jacobiSymL2OpNormSq_le_iff_dual`).
* `New.General.card_filter_le_sum_norm_sq_div`: the Markov (Chebyshev) exclusion count
  `#{d ∈ D : T² ≤ |x_d|²} · T² ≤ ∑_{d ∈ D} |x_d|²`, used to discard the moduli with large
  twisted prime sums.
-/

@[expose] public section

open Finset

noncomputable section

namespace New.General

/-! ### Classical quadratic large sieve -/

/-- The product of two distinct squarefree natural numbers is not a square. -/
theorem not_isSquare_mul_of_squarefree_of_ne {d d' : ℕ} (hd : Squarefree d)
    (hd' : Squarefree d') (hne : d ≠ d') : ¬IsSquare (d * d') := by
  intro h
  have h1 : d ∣ d' := Squarefree.dvd_of_isSquare_mul hd h
  have h2 : d' ∣ d := Squarefree.dvd_of_isSquare_mul hd' (by rwa [mul_comm] at h)
  exact hne (Nat.dvd_antisymm h1 h2)

/-- **Dual classical quadratic large sieve.** For a finite set `D` of odd squarefree moduli
`1 ≤ d ≤ Q` and any `b`,
`∑_{n ≤ Z} |∑_{d ∈ D} b_d (n/d)|² ≤ (Z + 2 Q² (1 + 2 log Q)) ∑_{d ∈ D} |b_d|²`. -/
theorem sum_norm_sq_sum_jacobiSym_le {D : Finset ℕ} {Q : ℕ}
    (hD : ∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q) (Z : ℕ) (b : ℕ → ℂ) :
    ∑ n ∈ Icc 1 Z, ‖∑ d ∈ D, b d * (jacobiSym n d : ℂ)‖ ^ 2 ≤
      (Z + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) * ∑ d ∈ D, ‖b d‖ ^ 2 := by
  classical
  set K : ℝ := 2 * Q * (1 + 2 * Real.log Q) with hK
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hlogQ : 0 ≤ Real.log Q := by
    rcases Nat.eq_zero_or_pos Q with rfl | h
    · simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hK0 : 0 ≤ K := by positivity
  -- Absorb `(-1 / d) ∈ {±1}` into `b` to invoke `Finset.sum_norm_sq_jacobiSym_neg_le`.
  let c : ℕ → ℂ := fun d ↦ b d * (jacobiSym (-1) d : ℂ)
  have hnorm_c (d : ℕ) : ‖c d‖ = ‖b d‖ := by
    have hsq : ‖(jacobiSym (-1) d : ℂ)‖ ^ 2 = 1 := by
      rw [sq, ← norm_mul, ← Int.cast_mul, ← jacobiSym.mul_left]; simp
    have h1 : ‖(jacobiSym (-1) d : ℂ)‖ = 1 := by nlinarith [norm_nonneg (jacobiSym (-1) d : ℂ)]
    rw [norm_mul, h1, mul_one]
  have hlhs : ∑ n ∈ Icc 1 Z, ‖∑ d ∈ D, b d * (jacobiSym n d : ℂ)‖ ^ 2 =
      ∑ n ∈ Icc 1 Z, ‖∑ d ∈ D, c d * (jacobiSym (-(n : ℤ)) d : ℂ)‖ ^ 2 := by
    refine sum_congr rfl fun n _ ↦ congrArg (‖·‖ ^ 2) (sum_congr rfl fun d _ ↦ ?_)
    simp only [c, mul_assoc, ← Int.cast_mul, ← jacobiSym.mul_left, neg_one_mul, neg_neg]
  rw [hlhs]
  refine (D.sum_norm_sq_jacobiSym_neg_le id c (fun d hd ↦ (hD d hd).1) Z).trans ?_
  -- Bound diagonal pairs by `Z` and off-diagonal pairs by `K`.
  have hpair : ∀ d ∈ D, ∀ d' ∈ D,
      ‖c d‖ * ‖c d'‖ * (if IsSquare (d * d') then (Z : ℝ)
        else min (Z : ℝ) (2 * Real.sqrt (d * d' : ℕ) * (1 + Real.log (d * d' : ℕ)))) ≤
        (if d' = d then (Z : ℝ) * ‖b d‖ ^ 2 else 0) + K * (‖b d‖ * ‖b d'‖) := by
    intro d hd d' hd'
    rw [hnorm_c d, hnorm_c d']
    split_ifs with hsq heq heq
    · rw [heq]; nlinarith [norm_nonneg (b d), hK0]
    · exact absurd hsq
        (not_isSquare_mul_of_squarefree_of_ne (hD d hd).2.1 (hD d' hd').2.1 (Ne.symm heq))
    · rw [heq] at hsq; exact absurd ⟨d, rfl⟩ hsq
    · rw [zero_add, mul_comm K]
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by positivity)
      have hle : ((d * d' : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 := by
        push_cast; rw [sq]
        exact mul_le_mul (by exact_mod_cast (hD d hd).2.2) (by exact_mod_cast (hD d' hd').2.2)
          (by positivity) hQ0
      have hpos : (0 : ℝ) < ((d * d' : ℕ) : ℝ) := by
        exact_mod_cast ((hD d hd).1.mul (hD d' hd').1).pos
      have hs : Real.sqrt ((d * d' : ℕ) : ℝ) ≤ Q := (Real.sqrt_le_left hQ0).2 hle
      have hl : Real.log ((d * d' : ℕ) : ℝ) ≤ 2 * Real.log Q := by
        simpa [Real.log_pow] using Real.log_le_log hpos hle
      have hlog0 : 0 ≤ 1 + Real.log ((d * d' : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((d * d' : ℕ) : ℝ) by
          exact_mod_cast ((hD d hd).1.mul (hD d' hd').1).pos)]
      calc 2 * Real.sqrt ((d * d' : ℕ) : ℝ) * (1 + Real.log ((d * d' : ℕ) : ℝ))
          ≤ 2 * Q * (1 + Real.log ((d * d' : ℕ) : ℝ)) := by gcongr
        _ ≤ 2 * Q * (1 + 2 * Real.log Q) := by gcongr
  refine (sum_le_sum fun d hd ↦ sum_le_sum fun d' hd' ↦ hpair d hd d' hd').trans ?_
  have hdiag : ∀ d ∈ D,
      ∑ d' ∈ D, ((if d' = d then (Z : ℝ) * ‖b d‖ ^ 2 else 0) + K * (‖b d‖ * ‖b d'‖)) =
        (Z : ℝ) * ‖b d‖ ^ 2 + K * (‖b d‖ * ∑ d' ∈ D, ‖b d'‖) := fun d hd ↦ by
    rw [sum_add_distrib, sum_ite_eq' D d, ite_eq_left_of_eq_true _ _ (eq_true hd),
      ← mul_sum, ← mul_sum]
  rw [sum_congr rfl hdiag, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  have hcard : (#D : ℝ) ≤ Q := by
    have hsub : D ⊆ Icc 1 Q := fun d hd ↦ mem_Icc.mpr ⟨(hD d hd).1.pos, (hD d hd).2.2⟩
    simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ).mpr (card_le_card hsub))
  have hsq : (∑ d ∈ D, ‖b d‖) * (∑ d ∈ D, ‖b d‖) ≤ (Q : ℝ) * ∑ d ∈ D, ‖b d‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := D) (f := fun d ↦ ‖b d‖)
    rw [sq] at this
    exact this.trans (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ ↦ by positivity))
  calc (Z : ℝ) * ∑ d ∈ D, ‖b d‖ ^ 2 + K * ((∑ d ∈ D, ‖b d‖) * ∑ d ∈ D, ‖b d‖)
      ≤ Z * ∑ d ∈ D, ‖b d‖ ^ 2 + K * (Q * ∑ d ∈ D, ‖b d‖ ^ 2) := by gcongr
    _ = (Z + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) * ∑ d ∈ D, ‖b d‖ ^ 2 := by rw [hK]; ring

/-- **Classical quadratic large sieve.** For a finite set `D` of odd squarefree moduli
`1 ≤ d ≤ Q` and any coefficients `a`,
`∑_{d ∈ D} |∑_{n ≤ Z} a_n (n/d)|² ≤ (Z + 2 Q² (1 + 2 log Q)) ∑_{n ≤ Z} |a_n|²`. -/
theorem largeSieve_jacobiSym {D : Finset ℕ} {Q : ℕ}
    (hD : ∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q) (Z : ℕ) (a : ℕ → ℂ) :
    ∑ d ∈ D, ‖∑ n ∈ Icc 1 Z, a n * (jacobiSym n d : ℂ)‖ ^ 2 ≤
      (Z + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) * ∑ n ∈ Icc 1 Z, ‖a n‖ ^ 2 := by
  have hlogQ : 0 ≤ Real.log Q := by
    rcases Nat.eq_zero_or_pos Q with rfl | h
    · simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hC : 0 ≤ (Z : ℝ) + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q) := by positivity
  exact (D.jacobiSymL2OpNormSq_le_iff hC).1
    ((D.jacobiSymL2OpNormSq_le_iff_dual hC).2 (sum_norm_sq_sum_jacobiSym_le hD Z)) a

/-! ### Markov exclusion -/

/-- **Markov exclusion.** For any family `x` and threshold `T`,
`#{d ∈ D : T² ≤ |x_d|²} · T² ≤ ∑_{d ∈ D} |x_d|²`. -/
theorem card_filter_le_sum_norm_sq_div {ι : Type*} (D : Finset ι) (x : ι → ℂ) (T : ℝ) :
    (#(D.filter fun d ↦ T ^ 2 ≤ ‖x d‖ ^ 2) : ℝ) * T ^ 2 ≤ ∑ d ∈ D, ‖x d‖ ^ 2 := by
  classical
  calc (#(D.filter fun d ↦ T ^ 2 ≤ ‖x d‖ ^ 2) : ℝ) * T ^ 2
      = ∑ _d ∈ D.filter fun d ↦ T ^ 2 ≤ ‖x d‖ ^ 2, T ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D.filter fun d ↦ T ^ 2 ≤ ‖x d‖ ^ 2, ‖x d‖ ^ 2 :=
        sum_le_sum fun d hd ↦ (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ D, ‖x d‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity

end New.General
