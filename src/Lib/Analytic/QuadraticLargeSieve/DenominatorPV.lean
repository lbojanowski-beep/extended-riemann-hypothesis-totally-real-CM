module

public import Lib.Analytic.QuadraticLargeSieve.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

/-!
# Pólya–Vinogradov in the denominator of the Jacobi symbol

For `k` odd and not a square, the map `v ↦ (k/v)` on odd `v` (extended by `0` on even `v`) is the
Kronecker character `(4k/·)` modulo `4k`, which is non-principal. Pólya–Vinogradov therefore gives
`|∑_{v ≤ V, v odd} (k/v)| ≤ 2 √(4k) (1 + log 4k)` uniformly in `V`.

This is the input for the moduli-side (denominator) sums in the elementary quadratic large sieve
`New.General.sum_norm_sq_sum_jacobiSym_le_sqrt`.
-/

@[expose] public section

open Finset

noncomputable section

namespace New.General

/-- If `k` is not a square then neither is `4k`. -/
theorem not_isSquare_four_mul {k : ℕ} (hk : ¬IsSquare k) : ¬IsSquare (4 * k) := by
  rintro ⟨s, hs⟩
  have h2 : 2 ∣ s := by
    have : 2 ∣ s * s := ⟨2 * k, by rw [← hs]; ring⟩
    rcases (Nat.prime_two.dvd_mul).mp this with h | h <;> exact h
  obtain ⟨t, rfl⟩ := h2
  exact hk ⟨t, by linarith⟩

/-- On natural numbers, the Kronecker symbol `(4k / v)` is the Jacobi symbol `(k / v)` for odd `v`
and vanishes for even `v`. -/
theorem kroneckerSym_four_mul_natCast (k v : ℕ) :
    TauCeti.kroneckerSym ((4 * k : ℕ) : ℤ) v = if Odd v then jacobiSym k v else 0 := by
  split_ifs with hv
  · have h2 : Int.gcd (2 : ℤ) v = 1 := by
      have : Int.gcd ((2 : ℕ) : ℤ) v = 1 := by
        rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_left.mpr hv
      simpa using this
    rw [TauCeti.kroneckerSym_eq_jacobiSym _ hv, Nat.cast_mul, jacobiSym.mul_left,
      show ((4 : ℕ) : ℤ) = 2 ^ 2 by norm_num, jacobiSym.sq_one' h2, one_mul]
  · refine TauCeti.kroneckerSym_eq_zero_iff.mpr fun h ↦ ?_
    rw [Int.gcd_natCast_natCast] at h
    have hev : 2 ∣ v := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hv)
    have : 2 ∣ Nat.gcd (4 * k) v := Nat.dvd_gcd ⟨2 * k, by ring⟩ hev
    rw [h] at this
    omega

/-- **Pólya–Vinogradov in the denominator.** For `k` odd and not a square and every `V`,
`|∑_{v ≤ V, v odd} (k/v)| ≤ 2 √(4k) (1 + log 4k)`. -/
theorem abs_sum_filter_odd_jacobiSym_le {k : ℕ} (hk : Odd k) (hns : ¬IsSquare k) (V : ℕ) :
    |∑ v ∈ (Icc 1 V).filter Odd, (jacobiSym k v : ℝ)| ≤
      2 * Real.sqrt (4 * k) * (1 + Real.log (4 * k)) := by
  set D : ℤ := ((4 * k : ℕ) : ℤ) with hDdef
  have hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] :=
    Or.inl (Int.modEq_zero_iff_dvd.mpr ⟨k, by rw [hDdef]; push_cast; ring⟩)
  have hD₀ : D ≠ 0 := by
    have := hk.pos
    rw [hDdef]; omega
  set χ := TauCeti.kroneckerChar ℂ D hD hD₀
  have hχ : χ ≠ 1 := by
    rw [Ne, TauCeti.kroneckerChar_eq_one_iff_isSquare, hDdef, Int.isSquare_natCast_iff]
    exact not_isSquare_four_mul hns
  have hN : ((D.natAbs : ℕ) : ℝ) = 4 * k := by rw [hDdef, Int.natAbs_natCast]; push_cast; ring
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD₀⟩
  have hpv := χ.norm_sum_Icc_le_of_ne_one hχ V
  rw [hN] at hpv
  have hval : ∑ n ∈ Icc 1 V, χ n = ((∑ v ∈ (Icc 1 V).filter Odd, (jacobiSym k v : ℝ) : ℝ) : ℂ) := by
    rw [sum_filter]
    push_cast
    refine sum_congr rfl fun v _ ↦ ?_
    rw [TauCeti.kroneckerChar_natCast, hDdef, kroneckerSym_four_mul_natCast]
    split_ifs <;> simp
  rw [hval, Complex.norm_real, Real.norm_eq_abs] at hpv
  exact_mod_cast hpv

end New.General
