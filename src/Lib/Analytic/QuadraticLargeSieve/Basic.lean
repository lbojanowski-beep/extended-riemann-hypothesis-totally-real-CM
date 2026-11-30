module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import TauCeti.NumberTheory.DirichletCharacter.PolyaVinogradov
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Conductor
public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.Char

/-!
# Quadratic large sieve: basic tools

This file collects the elementary tools used throughout the quadratic large sieve
(Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. 72 (1995)):

* `New.General.oddSquarefree N`: the odd squarefree integers in `[1, N]` (the range of `∑*` in
  Heath-Brown's Theorem 1).
* `New.General.sum_norm_sq_le_of_dual`: the **duality principle** (Montgomery, *Topics in
  multiplicative number theory*, Chapter 9): a mean-square bound for the transposed bilinear form
  implies the same bound for the form itself.
* `New.General.sum_norm_sq_le_card_mul`: the trivial bound `∑_m |∑_n a_n c_{mn}|² ≤ #M · #N · ∑ |a_n|²`
  for `|c_{mn}| ≤ 1` (Heath-Brown, (9)).
* `New.General.norm_sum_Icc_jacobiSym_le`: Pólya–Vinogradov for `∑_{n ≤ X} (n/m)`, `m` odd and not a
  square.
* `New.General.not_isSquare_mul_of_squarefree_of_ne`: the product of two distinct squarefree integers is
  never a square.
* `New.General.sum_norm_sq_sum_jacobiSym_le` / `New.General.largeSieve_jacobiSym`: the classical quadratic
  large sieve `∑_{d ∈ D} |∑_{n ≤ Z} a_n (n/d)|² ≤ (Z + 2 Q² (1 + 2 log Q)) ∑ |a_n|²` for any set `D`
  of odd squarefree moduli `d ≤ Q`, proved by duality and Pólya–Vinogradov. This is the bound
  used for the upper blocks `Z > Q²`.
* `New.General.card_filter_le_sum_norm_sq_div`: the Markov (Chebyshev) exclusion count
  `#{d ∈ D : T² ≤ |x_d|²} · T² ≤ ∑_{d ∈ D} |x_d|²`, used to discard the moduli with large
  twisted prime sums.
-/

@[expose] public section

open Finset
open scoped ComplexConjugate

noncomputable section

namespace New.General

/-- The odd squarefree integers in `[1, N]`. -/
def oddSquarefree (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n ↦ Odd n ∧ Squarefree n

lemma mem_oddSquarefree {N n : ℕ} :
    n ∈ oddSquarefree N ↔ (1 ≤ n ∧ n ≤ N) ∧ Odd n ∧ Squarefree n := by
  simp [oddSquarefree]

lemma card_oddSquarefree_le (N : ℕ) : #(oddSquarefree N) ≤ N := by
  calc #(oddSquarefree N) ≤ #(Icc 1 N) := card_filter_le _ _
    _ = N := by simp

/-! ### Duality and the trivial bound -/

/-- **Duality principle.** If the transposed form satisfies
`∑_{n ∈ t} |∑_{m ∈ s} b_m c_{mn}|² ≤ Λ ∑_{m ∈ s} |b_m|²` for every `b`, then
`∑_{m ∈ s} |∑_{n ∈ t} a_n c_{mn}|² ≤ Λ ∑_{n ∈ t} |a_n|²` for every `a`. -/
theorem sum_norm_sq_le_of_dual {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℂ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hdual : ∀ b : ι → ℂ, ∑ n ∈ t, ‖∑ m ∈ s, b m * c m n‖ ^ 2 ≤ Λ * ∑ m ∈ s, ‖b m‖ ^ 2)
    (a : κ → ℂ) :
    ∑ m ∈ s, ‖∑ n ∈ t, a n * c m n‖ ^ 2 ≤ Λ * ∑ n ∈ t, ‖a n‖ ^ 2 := by
  set T : ι → ℂ := fun m ↦ ∑ n ∈ t, a n * c m n with hT
  set S : ℝ := ∑ m ∈ s, ‖T m‖ ^ 2 with hS
  set A : ℝ := ∑ n ∈ t, ‖a n‖ ^ 2 with hA
  set b : ι → ℂ := fun m ↦ conj (T m) with hb
  set U : κ → ℂ := fun n ↦ ∑ m ∈ s, b m * c m n with hU
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ ↦ by positivity
  have hbS : ∑ m ∈ s, ‖b m‖ ^ 2 = S := by simp [hb, hS]
  -- `S = ∑_n a_n U_n`.
  have hid : (S : ℂ) = ∑ n ∈ t, a n * U n := by
    have h1 : ∑ n ∈ t, a n * U n = ∑ m ∈ s, conj (T m) * T m := by
      simp only [hU, hb, hT, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
      ring
    rw [h1, hS]
    push_cast
    exact sum_congr rfl fun m _ ↦ (Complex.conj_mul' (T m)).symm
  have hle1 : S ≤ ∑ n ∈ t, ‖a n‖ * ‖U n‖ := by
    have h := norm_sum_le t fun n ↦ a n * U n
    rw [← hid, Complex.norm_real, Real.norm_of_nonneg hS0] at h
    simpa only [norm_mul] using h
  have hCS : (∑ n ∈ t, ‖a n‖ * ‖U n‖) ^ 2 ≤ A * ∑ n ∈ t, ‖U n‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq t (fun n ↦ ‖a n‖) fun n ↦ ‖U n‖
  have hUd : ∑ n ∈ t, ‖U n‖ ^ 2 ≤ Λ * S := by
    have := hdual b
    rwa [hbS] at this
  have hsq : S * S ≤ (Λ * A) * S := by
    have h2 : S ^ 2 ≤ (∑ n ∈ t, ‖a n‖ * ‖U n‖) ^ 2 := pow_le_pow_left₀ hS0 hle1 2
    nlinarith [mul_le_mul_of_nonneg_left hUd hA0]
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hΛ hA0
  · exact le_of_mul_le_mul_right hsq hpos

/-- **Trivial bound** (Heath-Brown, (9)): if `|c_{mn}| ≤ 1` then
`∑_{m ∈ s} |∑_{n ∈ t} a_n c_{mn}|² ≤ #s · #t · ∑_{n ∈ t} |a_n|²`. -/
theorem sum_norm_sq_le_card_mul {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℂ)
    (hc : ∀ m ∈ s, ∀ n ∈ t, ‖c m n‖ ≤ 1) (a : κ → ℂ) :
    ∑ m ∈ s, ‖∑ n ∈ t, a n * c m n‖ ^ 2 ≤ (#s * #t : ℝ) * ∑ n ∈ t, ‖a n‖ ^ 2 := by
  have hone : ∀ m ∈ s, ‖∑ n ∈ t, a n * c m n‖ ^ 2 ≤ #t * ∑ n ∈ t, ‖a n‖ ^ 2 := by
    intro m hm
    have h1 : ‖∑ n ∈ t, a n * c m n‖ ≤ ∑ n ∈ t, ‖a n‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hc m hm n hn)
    calc ‖∑ n ∈ t, a n * c m n‖ ^ 2 ≤ (∑ n ∈ t, ‖a n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ #t * ∑ n ∈ t, ‖a n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  calc ∑ m ∈ s, ‖∑ n ∈ t, a n * c m n‖ ^ 2 ≤ ∑ _m ∈ s, (#t * ∑ n ∈ t, ‖a n‖ ^ 2 : ℝ) :=
        sum_le_sum hone
    _ = (#s * #t : ℝ) * ∑ n ∈ t, ‖a n‖ ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring

/-! ### Pólya–Vinogradov and the classical quadratic large sieve -/

/-- **Pólya–Vinogradov** for Jacobi symbols: for `m` odd and not a square,
`|∑_{n ≤ X} (n/m)| ≤ 2 √m (1 + log m)`. -/
theorem norm_sum_Icc_jacobiSym_le {m : ℕ} (hm : Odd m) (hns : ¬IsSquare m) (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, (jacobiSym n m : ℂ)‖ ≤ 2 * Real.sqrt m * (1 + Real.log m) := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  let χ := TauCeti.jacobiChar ℂ m
  have hχ : χ ≠ 1 := fun h ↦
    hns ((TauCeti.jacobiChar_eq_one_iff_isSquare (by norm_num) hm).mp h)
  have hval : ∀ n : ℕ, (jacobiSym n m : ℂ) = χ n := fun n ↦
    (TauCeti.jacobiChar_natCast (R := ℂ) (b := m) n).symm
  simp_rw [hval]
  exact χ.norm_sum_Icc_le_of_ne_one hχ X

/-- The product of two distinct squarefree natural numbers is not a square. -/
theorem not_isSquare_mul_of_squarefree_of_ne {d d' : ℕ} (hd : Squarefree d)
    (hd' : Squarefree d') (hne : d ≠ d') : ¬IsSquare (d * d') := by
  intro h
  have h1 : d ∣ d' := Squarefree.dvd_of_isSquare_mul hd h
  have h2 : d' ∣ d := Squarefree.dvd_of_isSquare_mul hd' (by rwa [mul_comm] at h)
  exact hne (Nat.dvd_antisymm h1 h2)

/-- The real number `|(n/m)|` is at most `1`. -/
lemma norm_jacobiSym_le_one (n : ℤ) (m : ℕ) : ‖(jacobiSym n m : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy n m with h | h | h <;> simp [h]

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
    rcases Nat.eq_zero_or_pos Q with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hK0 : 0 ≤ K := by positivity
  -- Expand each square.
  have hexp : ∀ n ∈ Icc 1 Z, ‖∑ d ∈ D, b d * (jacobiSym n d : ℂ)‖ ^ 2 =
      (∑ d' ∈ D, ∑ d ∈ D, b d * conj (b d') * (jacobiSym n (d * d') : ℂ)).re := by
    intro n _
    have h := Complex.conj_mul' (∑ d ∈ D, b d * (jacobiSym n d : ℂ))
    have hre := congrArg Complex.re h
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre, map_sum, sum_mul_sum]
    congr 1
    refine sum_congr rfl fun d' hd' ↦ sum_congr rfl fun d hd ↦ ?_
    have : NeZero d := ⟨(hD d hd).1.pos.ne'⟩
    have : NeZero d' := ⟨(hD d' hd').1.pos.ne'⟩
    rw [jacobiSym.mul_right]
    simp only [map_mul, map_intCast, Int.cast_mul]
    ring
  rw [sum_congr rfl hexp, ← Complex.re_sum]
  -- Interchange and bound the inner sums over `n`.
  have hinner : ∀ d ∈ D, ∀ d' ∈ D,
      ‖∑ n ∈ Icc 1 Z, (jacobiSym n (d * d') : ℂ)‖ ≤ if d = d' then (Z : ℝ) else K := by
    intro d hd d' hd'
    split_ifs with h
    · subst h
      calc ‖∑ n ∈ Icc 1 Z, (jacobiSym n (d * d) : ℂ)‖ ≤ ∑ n ∈ Icc 1 Z, (1 : ℝ) :=
            (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ norm_jacobiSym_le_one _ _)
        _ = Z := by simp
    · obtain ⟨hdo, hds, hdQ⟩ := hD d hd
      obtain ⟨hdo', hds', hdQ'⟩ := hD d' hd'
      have hodd : Odd (d * d') := hdo.mul hdo'
      have hns := not_isSquare_mul_of_squarefree_of_ne hds hds' h
      have hle : ((d * d' : ℕ) : ℝ) ≤ (Q : ℝ) ^ 2 := by
        push_cast; rw [sq]
        exact mul_le_mul (by exact_mod_cast hdQ) (by exact_mod_cast hdQ') (by positivity) hQ0
      have hpos : (0 : ℝ) < ((d * d' : ℕ) : ℝ) := by exact_mod_cast hodd.pos
      have hs : Real.sqrt ((d * d' : ℕ) : ℝ) ≤ Q := by
        rw [Real.sqrt_le_left hQ0]; exact hle
      have hl : Real.log ((d * d' : ℕ) : ℝ) ≤ 2 * Real.log Q := by
        have h1 := Real.log_le_log hpos hle
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hlog0 : 0 ≤ 1 + Real.log ((d * d' : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((d * d' : ℕ) : ℝ) := by exact_mod_cast hodd.pos
        linarith [Real.log_nonneg this]
      calc ‖∑ n ∈ Icc 1 Z, (jacobiSym n (d * d') : ℂ)‖
          ≤ 2 * Real.sqrt ((d * d' : ℕ) : ℝ) * (1 + Real.log ((d * d' : ℕ) : ℝ)) :=
            norm_sum_Icc_jacobiSym_le hodd hns Z
        _ ≤ 2 * Q * (1 + Real.log ((d * d' : ℕ) : ℝ)) := by gcongr
        _ ≤ 2 * Q * (1 + 2 * Real.log Q) := by gcongr
        _ = K := rfl
  have hswap : (∑ n ∈ Icc 1 Z, ∑ d' ∈ D, ∑ d ∈ D,
      b d * conj (b d') * (jacobiSym n (d * d') : ℂ)) =
      ∑ d' ∈ D, ∑ d ∈ D, ∑ n ∈ Icc 1 Z, b d * conj (b d') * (jacobiSym n (d * d') : ℂ) := by
    rw [sum_comm]
    exact sum_congr rfl fun d' _ ↦ sum_comm
  rw [hswap]
  have hre_le : (∑ d' ∈ D, ∑ d ∈ D, ∑ n ∈ Icc 1 Z,
      b d * conj (b d') * (jacobiSym n (d * d') : ℂ)).re ≤
      ∑ d' ∈ D, ∑ d ∈ D, ‖b d'‖ * ‖b d‖ * (if d = d' then (Z : ℝ) else K) := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun d' hd' ↦ ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd ↦ ?_)
    rw [← mul_sum, norm_mul, norm_mul, Complex.norm_conj, mul_comm ‖b d‖]
    exact mul_le_mul_of_nonneg_left (hinner d hd d' hd') (by positivity)
  refine hre_le.trans ?_
  -- Diagonal plus off-diagonal.
  have hsplit : ∀ d' ∈ D, ∑ d ∈ D, ‖b d'‖ * ‖b d‖ * (if d = d' then (Z : ℝ) else K) ≤
      Z * ‖b d'‖ ^ 2 + K * (‖b d'‖ * ∑ d ∈ D, ‖b d‖) := by
    intro d' hd'
    have hterm : ∀ d ∈ D, ‖b d'‖ * ‖b d‖ * (if d = d' then (Z : ℝ) else K) ≤
        (if d = d' then Z * ‖b d'‖ ^ 2 else 0) + K * (‖b d'‖ * ‖b d‖) := by
      intro d _
      split_ifs with h
      · subst h; nlinarith [norm_nonneg (b d), hK0]
      · simp only [zero_add]; rw [mul_comm]
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_ite_eq' D d', ite_eq_left_of_eq_true _ _ (eq_true hd'), ← mul_sum, ← mul_sum]
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  -- `(∑ |b|)² ≤ #D ∑ |b|² ≤ Q ∑ |b|²`.
  have hcard : (#D : ℝ) ≤ Q := by
    have hsub : D ⊆ Icc 1 Q := fun d hd ↦ by
      obtain ⟨hdo, -, hdQ⟩ := hD d hd
      exact mem_Icc.mpr ⟨hdo.pos, hdQ⟩
    have := card_le_card hsub
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  have hsq : (∑ d ∈ D, ‖b d‖) * (∑ d ∈ D, ‖b d‖) ≤ (Q : ℝ) * ∑ d ∈ D, ‖b d‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := D) (f := fun d ↦ ‖b d‖)
    rw [sq] at this
    exact this.trans (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ ↦ by positivity))
  have hB0 : 0 ≤ ∑ d ∈ D, ‖b d‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  calc (Z : ℝ) * ∑ d ∈ D, ‖b d‖ ^ 2 + K * ((∑ d ∈ D, ‖b d‖) * ∑ d ∈ D, ‖b d‖)
      ≤ Z * ∑ d ∈ D, ‖b d‖ ^ 2 + K * (Q * ∑ d ∈ D, ‖b d‖ ^ 2) := by gcongr
    _ = (Z + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) * ∑ d ∈ D, ‖b d‖ ^ 2 := by
        rw [hK]; ring

/-- **Classical quadratic large sieve.** For a finite set `D` of odd squarefree moduli
`1 ≤ d ≤ Q` and any coefficients `a`,
`∑_{d ∈ D} |∑_{n ≤ Z} a_n (n/d)|² ≤ (Z + 2 Q² (1 + 2 log Q)) ∑_{n ≤ Z} |a_n|²`. -/
theorem largeSieve_jacobiSym {D : Finset ℕ} {Q : ℕ}
    (hD : ∀ d ∈ D, Odd d ∧ Squarefree d ∧ d ≤ Q) (Z : ℕ) (a : ℕ → ℂ) :
    ∑ d ∈ D, ‖∑ n ∈ Icc 1 Z, a n * (jacobiSym n d : ℂ)‖ ^ 2 ≤
      (Z + 2 * (Q : ℝ) ^ 2 * (1 + 2 * Real.log Q)) * ∑ n ∈ Icc 1 Z, ‖a n‖ ^ 2 := by
  have hlogQ : 0 ≤ Real.log Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  exact sum_norm_sq_le_of_dual D (Icc 1 Z) (fun d n ↦ (jacobiSym n d : ℂ)) (by positivity)
    (fun b ↦ sum_norm_sq_sum_jacobiSym_le hD Z b) a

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
