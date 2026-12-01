module

import Lib.BrumerStark.DeligneRibetPrime
public import Lib.BrumerStark.DetectingPoints
import Lib.BrumerStark.DyadicBound
import Lib.BrumerStark.OddFittingBound
public import Lib.Cyclotomic.OddSha
import Lib.General.NumberTheory.SUnitsAndClassNumber
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Odd-Class-Group Bounds (`Lib.BrumerStark.OddClasses`)

Assembles:
- `e = 0`: `New.length_shaOdd_zero_le_addVal_classNumber` (`Lib.Cyclotomic.OddSha`),
- `1 ≤ e < t`, `ℓ = 2`: `Lib.BrumerStark.length_shaOdd_dyadic_le` (via
  `Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary`, the Brumer–Stark
  conjecture over `ℤ` on the `2`-primary part of the class group),
- `1 ≤ e < t`, odd `ℓ`: `Lib.BrumerStark.length_shaOdd_odd_le` (via
  `Lib.Unformalized.stickelberger_mem_fittingIdeal`, the strong Brumer–Stark conjecture away
  from `2`),

into the general, `d`-uniform, `HasEnoughRootsOfUnity`-free CM-field theorems:
1. **`New.General.exists_length_shaOdd_le`**: explicit universal integer `X > 0` with
   `Real.log (X : ℝ) ≤ Real.log (NumberField.classNumber E : ℝ) + 8 * S ^ 6`
   (`S = [E : ℚ] + t + log |disc E| + 2`) bounding `Module.length O (shaOdd ℓ E O e ν)` for
   **every** prime `ℓ`, **every** `[New.PadicIntegerRing O ℓ]`, **every** `e < t`, and **every** `ν`.
2. **`New.General.exists_detecting_points_cocycles_general`** (re-exported from
   `Lib.BrumerStark.DetectingPoints`).
3. **`New.General.exists_length_shaOdd_le_of_base_le`**: direct `(B + t + 3)^27` corollary (the bound
   `(H-S)` formerly assumed as `New.OddClassHyp`)
   whenever `[E : ℚ] + Real.log |disc E| ≤ B ^ 4`.

**Exact non-Lean axiom footprint:** strictly
`{Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary,
Lib.Unformalized.stickelberger_mem_fittingIdeal}`.
-/

@[expose] public section

noncomputable section

open NumberField IsDiscreteValuationRing New New.Selmer Lib.BrumerStark Lib.Unformalized Lib.Iwasawa
open scoped NumberField

namespace New.General

/-- Elementary bound `Real.log x ≤ x / 2` for all `x > 0`. -/
private lemma log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h2 : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log x = Real.log 2 + Real.log (x / 2) := by
    rw [Real.log_div hx.ne' two_ne_zero]; ring
  linarith

/-- For any positive integer `n`, `(Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ)`. -/
private lemma log2_mul_log_two_le_log {n : ℕ} (hn : 0 < n) :
    (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le hn.ne'
  calc (Nat.log2 n : ℝ) * Real.log 2
      = Real.log ((2 : ℝ) ^ Nat.log2 n) := (Real.log_pow 2 (Nat.log2 n)).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow

/-- For any positive integer `n`, `(padicValNat 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ)`. -/
private lemma padicValNat_two_mul_log_two_le_log {n : ℕ} (hn : 0 < n) :
    (padicValNat 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hdvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 n
  have hpow : (2 : ℝ) ^ padicValNat 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn hdvd
  calc (padicValNat 2 n : ℝ) * Real.log 2
      = Real.log ((2 : ℝ) ^ padicValNat 2 n) := (Real.log_pow 2 (padicValNat 2 n)).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow

/-- **Main General Odd-Class-Group Bound (`New.General.exists_length_shaOdd_le`)**:
for any CM number field `E` with `[New.CMFieldWithRoot5040 E]` and any `t : ℕ`, there exists a
positive integer `X` with explicit `d`-uniform logarithmic bound
```
Real.log (X : ℝ) ≤ Real.log (classNumber E : ℝ) +
  8 * ([E : ℚ] + t + Real.log |disc E| + 2) ^ 6
```
such that for EVERY prime `ℓ`, EVERY `[PadicIntegerRing O ℓ]` (no `HasEnoughRootsOfUnity O`
needed!), EVERY `e < t`, and EVERY `ν : ℕ`,
```
Module.length O (shaOdd ℓ E O e ν) ≤ addVal O (X : O).
``` -/
theorem exists_length_shaOdd_le
    (E : Type) [Field E] [New.CMFieldWithRoot5040 E] (t : ℕ) :
    ∃ X : ℕ, 0 < X ∧
      Real.log (X : ℝ) ≤ Real.log (NumberField.classNumber E : ℝ) +
        8 * ((Module.finrank ℚ E : ℝ) + (t : ℝ) +
          Real.log ((NumberField.discr E).natAbs : ℝ) + 2) ^ 6 ∧
      ∀ (ℓ : ℕ) [New.ThePrime ℓ] (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ]
        (e : ℕ), e < t → ∀ ν : ℕ,
          Module.length O (New.Selmer.shaOdd ℓ E O e ν) ≤
            IsDiscreteValuationRing.addVal O (X : O) := by
  classical
  let F := maximalRealSubfield E
  let dE : ℕ := Module.finrank ℚ E
  let gF : ℕ := Module.finrank ℚ F
  let D : ℕ := (NumberField.discr E).natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD_ge1
  have hDF_le : (NumberField.discr F).natAbs ≤ D :=
    Nat.le_of_dvd hD_pos (Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr F E))
  have hDF_pos : 0 < (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hlogDF_le : Real.log ((NumberField.discr F).natAbs : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (by exact_mod_cast hDF_pos) (by exact_mod_cast hDF_le)
  have hdE_eq : 2 * gF = dE := by
    have hmul := Module.finrank_mul_finrank ℚ F E
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F E, mul_comm] at hmul
    exact hmul
  -- Choose universal `Y_e` for each `e ≥ 1` via `exists_universal_critVal_bound`
  have hY_all : ∀ e : ℕ, 1 ≤ e →
      ∃ Y_e : ℕ, 0 < Y_e ∧
        Real.log (Y_e : ℝ) ≤
          Real.log 4 + ((dE * (e + 1) + 1 : ℕ) : ℝ) * Real.log (dE * (e + 1) + 1 : ℝ) +
            Real.log (dE * (e + 1) : ℝ) +
            2 * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * (Real.log 3 + Real.log 5) +
            ((e + 1 : ℕ) : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
            (gF : ℝ) * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * Real.log (e + 1 : ℝ) ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (b : ℕ) (g₀ : Gal(New.Ω/E)),
          (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀ →
          let H := layerField ℓ E b
          let S := primesDividing F ℓ
          ∃ (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (p_q : ℕ)
            (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (P_e : ℚ),
            p_q.Prime ∧ (p_q : 𝓞 F) ∈ q.asIdeal ∧ Ideal.absNorm q.asIdeal = p_q ∧
            max ℓ (Module.finrank ℚ H + 1) < p_q ∧ q ∉ S ∧
            (∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
              (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedHeckeLZero F H S q χ) ∧
            P_e ≠ 0 ∧ ‖(P_e : ℚ_[ℓ])‖ ≤ 1 ∧
            padicValRat ℓ P_e ≤ (padicValNat ℓ Y_e : ℤ) ∧
            ‖(∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[ℓ]) *
                ((layerEpsChar ℓ b σ : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
                (((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e) - (P_e : ℚ_[ℓ])‖ ≤
              (ℓ : ℝ) ^ (-(b : ℤ)) :=
    fun e he ↦ exists_universal_critVal_bound E e he
  let Y : ℕ → ℕ := fun e ↦ if h : 1 ≤ e then (hY_all e h).choose else 1
  have hY_pos : ∀ e : ℕ, 0 < Y e := fun e ↦ by
    dsimp only [Y]; split_ifs with h
    · exact (hY_all e h).choose_spec.1
    · exact one_pos
  have hY_log : ∀ e : ℕ, 1 ≤ e →
      Real.log (Y e : ℝ) ≤
        Real.log 4 + ((dE * (e + 1) + 1 : ℕ) : ℝ) * Real.log (dE * (e + 1) + 1 : ℝ) +
          Real.log (dE * (e + 1) : ℝ) +
          2 * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * (Real.log 3 + Real.log 5) +
          ((e + 1 : ℕ) : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
          (gF : ℝ) * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * Real.log (e + 1 : ℝ) := fun e he ↦ by
    dsimp only [Y]; simp only [he, ↓reduceDIte]; exact (hY_all e he).choose_spec.2.1
  have hY_crit : ∀ e : ℕ, 1 ≤ e →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (b : ℕ) (g₀ : Gal(New.Ω/E)),
        (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀ →
        let H := layerField ℓ E b
        let S := primesDividing F ℓ
        ∃ (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (p_q : ℕ)
          (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (P_e : ℚ),
          p_q.Prime ∧ (p_q : 𝓞 F) ∈ q.asIdeal ∧ Ideal.absNorm q.asIdeal = p_q ∧
          max ℓ (Module.finrank ℚ H + 1) < p_q ∧ q ∉ S ∧
          (∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
            (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedHeckeLZero F H S q χ) ∧
          P_e ≠ 0 ∧ ‖(P_e : ℚ_[ℓ])‖ ≤ 1 ∧
          padicValRat ℓ P_e ≤ (padicValNat ℓ (Y e) : ℤ) ∧
          ‖(∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[ℓ]) *
              ((layerEpsChar ℓ b σ : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
              (((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e) - (P_e : ℚ_[ℓ])‖ ≤
            (ℓ : ℝ) ^ (-(b : ℤ)) := fun e he ↦ by
    dsimp only [Y]; simp only [he, ↓reduceDIte]; exact (hY_all e he).choose_spec.2.2
  -- Define universal integer `X`
  let r₂ : ℕ := Nat.log2 (NumberField.classNumber E) + 3 * dE
  let P_Y : ℕ := ∏ e ∈ Finset.Ico 1 t, Y e
  let E_2 : ℕ := r₂ * ∑ e ∈ Finset.Ico 1 t, (1 + padicValNat 2 (Y e))
  let X : ℕ := NumberField.classNumber E * P_Y * 2 ^ E_2
  have hPY_pos : 0 < P_Y := Finset.prod_pos fun e _ ↦ hY_pos e
  have hX_pos : 0 < X :=
    Nat.mul_pos (Nat.mul_pos (NumberField.classNumber_pos E) hPY_pos) (pow_pos (by decide) _)
  refine ⟨X, hX_pos, ?_, ?_⟩
  · -- Part 1: Explicit logarithmic bound `log X ≤ log h_E + 8 * S ^ 6`
    let S : ℝ := (dE : ℝ) + (t : ℝ) + Real.log (D : ℝ) + 2
    have hdE_pos : (1 : ℝ) ≤ (dE : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := E))
    have hS_ge3 : (3 : ℝ) ≤ S := by dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hS_pos : (0 : ℝ) < S := by linarith
    have hlog2_lt : Real.log 2 < 0.7 := Real.log_two_lt_d9.trans (by norm_num)
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlog4_le : Real.log 4 ≤ 1.4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have hlog35_le : Real.log 3 + Real.log 5 ≤ 3.5 := by
      have h3 : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
      have h5 : Real.log 5 ≤ Real.log (2 ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h3 h5; push_cast at h3 h5; linarith
    have hgF_le : (gF : ℝ) ≤ S / 2 := by
      have : (2 : ℝ) * (gF : ℝ) = (dE : ℝ) := by exact_mod_cast hdE_eq
      dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t]
    -- Bound `1 + Real.log (Y e) ≤ 3 * S ^ 3` for every `e ∈ Finset.Ico 1 t`
    have h1_logY_le : ∀ e ∈ Finset.Ico 1 t, 1 + Real.log (Y e : ℝ) ≤ 3 * S ^ 3 := by
      intro e he
      rw [Finset.mem_Ico] at he
      have he1 : ((e + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast he.2
      have hdE_le : (dE : ℝ) ≤ S - 2 := by
        dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t]
      have ht_le : (t : ℝ) ≤ S - 2 := by dsimp only [S]; linarith
      have hprod_le : ((dE * (e + 1) + 1 : ℕ) : ℝ) ≤ S ^ 2 := by
        have h1 : (dE : ℝ) * ((e + 1 : ℕ) : ℝ) ≤ (S - 2) * (S - 2) :=
          mul_le_mul hdE_le (he1.trans ht_le) (by positivity) (by linarith)
        have h2 : (S - 2) * (S - 2) + 1 ≤ S ^ 2 := by
          have : S ^ 2 - ((S - 2) * (S - 2) + 1) = 4 * S - 5 := by ring
          linarith
        push_cast at h1 ⊢; linarith
      have hprod0_le : (dE : ℝ) * ((e + 1 : ℕ) : ℝ) ≤ S ^ 2 := by
        push_cast at hprod_le ⊢; linarith
      have hlog_prod : Real.log ((dE * (e + 1) + 1 : ℕ) : ℝ) ≤ S := by
        calc Real.log ((dE * (e + 1) + 1 : ℕ) : ℝ)
            ≤ Real.log (S ^ 2) := Real.log_le_log (by positivity) hprod_le
          _ = 2 * Real.log S := by rw [Real.log_pow]; push_cast; rfl
          _ ≤ 2 * (S / 2) := by linarith [log_le_half hS_pos]
          _ = S := by ring
      have hlog_prod0 : Real.log ((dE : ℝ) * (e + 1 : ℝ)) ≤ S := by
        have hpos : (0 : ℝ) < (dE : ℝ) * ((e : ℝ) + 1) := by positivity
        calc Real.log ((dE : ℝ) * ((e : ℝ) + 1))
            ≤ Real.log (S ^ 2) := Real.log_le_log hpos (by push_cast at hprod0_le; exact hprod0_le)
          _ = 2 * Real.log S := by rw [Real.log_pow]; push_cast; rfl
          _ ≤ S := by linarith [log_le_half hS_pos]
      have hlog_e1 : Real.log ((e : ℝ) + 1) ≤ S / 2 := by
        have hleS : (e : ℝ) + 1 ≤ S := by push_cast at he1; linarith
        exact (Real.log_le_log (by positivity) hleS).trans (log_le_half hS_pos)
      have hmain := hY_log e he.1
      have hterm1 : ((dE * (e + 1) + 1 : ℕ) : ℝ) * Real.log ((dE : ℝ) * ((e : ℝ) + 1) + 1) ≤ S ^ 3 := by
        have hcast : ((dE : ℝ) * ((e : ℝ) + 1) + 1) = ((dE * (e + 1) + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        have hlog_nn : 0 ≤ Real.log ((dE * (e + 1) + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
        calc ((dE * (e + 1) + 1 : ℕ) : ℝ) * Real.log ((dE * (e + 1) + 1 : ℕ) : ℝ)
            ≤ S ^ 2 * S := mul_le_mul hprod_le hlog_prod hlog_nn (by positivity)
          _ = S ^ 3 := by ring
      have hgFe1 : ((gF * (e + 1) : ℕ) : ℝ) ≤ S ^ 2 / 2 := by
        have hleS : ((e + 1 : ℕ) : ℝ) ≤ S := by linarith
        calc ((gF * (e + 1) : ℕ) : ℝ)
            = (gF : ℝ) * ((e + 1 : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (S / 2) * S := mul_le_mul hgF_le hleS (by positivity) (by positivity)
          _ = S ^ 2 / 2 := by ring
      have hterm2 : ((gF * (e + 1) : ℕ) : ℝ) * (Real.log 3 + Real.log 5) ≤ 1.75 * S ^ 2 := by
        have hnn : 0 ≤ Real.log 3 + Real.log 5 := add_nonneg (Real.log_nonneg (by norm_num))
          (Real.log_nonneg (by norm_num))
        calc ((gF * (e + 1) : ℕ) : ℝ) * (Real.log 3 + Real.log 5)
            ≤ (S ^ 2 / 2) * 3.5 := mul_le_mul hgFe1 hlog35_le hnn (by positivity)
          _ = 1.75 * S ^ 2 := by ring
      have hterm3 : ((e + 1 : ℕ) : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) ≤ S ^ 2 := by
        have hleS : ((e + 1 : ℕ) : ℝ) ≤ S := by linarith
        have hlogDF_nn : 0 ≤ Real.log ((NumberField.discr F).natAbs : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hDF_pos)
        have hlogDF_leS : Real.log ((NumberField.discr F).natAbs : ℝ) ≤ S := by
          dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t]
        calc ((e + 1 : ℕ) : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ)
            ≤ S * S := mul_le_mul hleS hlogDF_leS hlogDF_nn (by positivity)
          _ = S ^ 2 := by ring
      have hterm4 : (gF : ℝ) * Real.log 2 ≤ 0.35 * S := by
        calc (gF : ℝ) * Real.log 2
            ≤ (S / 2) * 0.7 := mul_le_mul hgF_le hlog2_lt.le (by positivity) (by positivity)
          _ = 0.35 * S := by ring
      have hterm5 : ((gF * (e + 1) : ℕ) : ℝ) * Real.log ((e : ℝ) + 1) ≤ 0.25 * S ^ 3 := by
        have hnn : 0 ≤ Real.log ((e : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) e])
        calc ((gF * (e + 1) : ℕ) : ℝ) * Real.log ((e : ℝ) + 1)
            ≤ (S ^ 2 / 2) * (S / 2) := mul_le_mul hgFe1 hlog_e1 hnn (by positivity)
          _ = 0.25 * S ^ 3 := by ring
      have hS2_le : S ^ 2 ≤ S ^ 3 / 3 := by
        have : 3 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS_ge3 (sq_nonneg S)
        have h3 : S * S ^ 2 = S ^ 3 := by ring
        linarith
      have hS_le : S ≤ S ^ 3 / 9 := by
        have hS2_ge9 : (9 : ℝ) ≤ S ^ 2 := by
          calc (9 : ℝ) = 3 ^ 2 := by norm_num
            _ ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS_ge3 2
        have : 9 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right hS2_ge9 hS_pos.le
        have h3 : S ^ 2 * S = S ^ 3 := by ring
        linarith
      have h1_le : (1 : ℝ) ≤ S ^ 3 / 27 := by
        have hS3_ge27 : (27 : ℝ) ≤ S ^ 3 := by
          calc (27 : ℝ) = 3 ^ 3 := by norm_num
            _ ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS_ge3 3
        linarith
      have hmain' : Real.log (Y e : ℝ) ≤
          Real.log 4 + ((dE * (e + 1) + 1 : ℕ) : ℝ) * Real.log ((dE : ℝ) * ((e : ℝ) + 1) + 1) +
            Real.log ((dE : ℝ) * ((e : ℝ) + 1)) +
            2 * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * (Real.log 3 + Real.log 5) +
            ((e + 1 : ℕ) : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
            (gF : ℝ) * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * Real.log ((e : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hmain
      linarith
    -- Bound `(r₂ : ℝ) + 1 ≤ 2.5 * S ^ 2` via `New.classNumber_le`
    have hr2_le : (r₂ : ℝ) + 1 ≤ 2.5 * S ^ 2 := by
      have hcl_nat := New.classNumber_le E
      have hcl_real : (NumberField.classNumber E : ℝ) ≤ ((2 : ℝ) ^ dE * (D : ℝ)) ^ (dE + 1) := by
        exact_mod_cast hcl_nat
      have hlog_cl : Real.log (NumberField.classNumber E : ℝ) ≤ S ^ 2 := by
        have h1 := Real.log_le_log (by exact_mod_cast NumberField.classNumber_pos E) hcl_real
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
        have hd1 : ((dE + 1 : ℕ) : ℝ) ≤ S := by
          dsimp only [S]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
        have hinner : (dE : ℝ) * Real.log 2 + Real.log (D : ℝ) ≤ S := by
          have hd_log2 : (dE : ℝ) * Real.log 2 ≤ (dE : ℝ) :=
            mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
          dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t]
        have hinner_nn : 0 ≤ (dE : ℝ) * Real.log 2 + Real.log (D : ℝ) := by positivity
        have h2 : ((dE + 1 : ℕ) : ℝ) * ((dE : ℝ) * Real.log 2 + Real.log (D : ℝ)) ≤ S * S :=
          mul_le_mul hd1 hinner hinner_nn (by positivity)
        have hSsq : S * S = S ^ 2 := by ring
        linarith
      have hlog2_cl : (Nat.log2 (NumberField.classNumber E) : ℝ) ≤ 1.5 * S ^ 2 := by
        have hmul := log2_mul_log_two_le_log (NumberField.classNumber_pos E)
        have h069 : (Nat.log2 (NumberField.classNumber E) : ℝ) * 0.69 ≤
            (Nat.log2 (NumberField.classNumber E) : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2_gt.le (Nat.cast_nonneg _)
        linarith
      have h3dE : (3 * dE : ℝ) + 1 ≤ S ^ 2 := by
        have hd_le : (dE : ℝ) ≤ S - 2 := by
          dsimp only [S]; linarith [Nat.cast_nonneg (α := ℝ) t]
        have hSsq : 3 * S ≤ S ^ 2 := by
          have := mul_le_mul_of_nonneg_right hS_ge3 hS_pos.le
          have hsq : S * S = S ^ 2 := by ring
          linarith
        linarith
      dsimp only [r₂]; push_cast; linarith
    -- Expand `Real.log X` and assemble
    have hlogX : Real.log (X : ℝ) =
        Real.log (NumberField.classNumber E : ℝ) +
          (∑ e ∈ Finset.Ico 1 t, Real.log (Y e : ℝ)) +
          (r₂ : ℝ) * (∑ e ∈ Finset.Ico 1 t, (1 + (padicValNat 2 (Y e) : ℝ)) * Real.log 2) := by
      dsimp only [X, P_Y, E_2]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (by exact_mod_cast (Nat.mul_pos (NumberField.classNumber_pos E) hPY_pos).ne')
          (by positivity),
        Real.log_mul (by exact_mod_cast (NumberField.classNumber_pos E).ne')
          (by exact_mod_cast hPY_pos.ne'),
        Nat.cast_prod, Real.log_prod (fun e _ ↦ by exact_mod_cast (hY_pos e).ne'),
        Real.log_pow, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, mul_assoc, Finset.sum_mul]
      congr 2
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      push_cast; ring
    have hsum_le : (∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ))) ≤ 3 * S ^ 4 := by
      calc ∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ))
          ≤ ∑ _e ∈ Finset.Ico 1 t, (3 * S ^ 3) := Finset.sum_le_sum h1_logY_le
        _ = ((Finset.Ico 1 t).card : ℝ) * (3 * S ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S * (3 * S ^ 3) := by
            gcongr
            have hcard : (Finset.Ico 1 t).card ≤ t := by simp
            have htS : (t : ℝ) ≤ S := by dsimp only [S]; linarith
            exact (by exact_mod_cast hcard : ((Finset.Ico 1 t).card : ℝ) ≤ (t : ℝ)).trans htS
        _ = 3 * S ^ 4 := by ring
    have hpart1 : (∑ e ∈ Finset.Ico 1 t, Real.log (Y e : ℝ)) ≤
        ∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ)) :=
      Finset.sum_le_sum fun e _ ↦ by linarith
    have hpart2 : (∑ e ∈ Finset.Ico 1 t, (1 + (padicValNat 2 (Y e) : ℝ)) * Real.log 2) ≤
        ∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ)) :=
      Finset.sum_le_sum fun e _ ↦ by
        rw [add_mul, one_mul]
        linarith [padicValNat_two_mul_log_two_le_log (hY_pos e)]
    rw [hlogX]
    have hr2_nn : (0 : ℝ) ≤ (r₂ : ℝ) := Nat.cast_nonneg _
    have hsum_nn : 0 ≤ ∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ)) :=
      Finset.sum_nonneg fun e _ ↦ by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (Y e : ℝ) by exact_mod_cast hY_pos e)
        linarith
    have hcomb : (∑ e ∈ Finset.Ico 1 t, Real.log (Y e : ℝ)) +
        (r₂ : ℝ) * (∑ e ∈ Finset.Ico 1 t, (1 + (padicValNat 2 (Y e) : ℝ)) * Real.log 2) ≤
        ((r₂ : ℝ) + 1) * (∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hpart2 hr2_nn
      linarith
    have hfin_bound : ((r₂ : ℝ) + 1) * (∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ))) ≤
        8 * S ^ 6 := by
      have hS6_nn : 0 ≤ S ^ 6 := pow_nonneg hS_pos.le 6
      calc ((r₂ : ℝ) + 1) * (∑ e ∈ Finset.Ico 1 t, (1 + Real.log (Y e : ℝ)))
          ≤ (2.5 * S ^ 2) * (3 * S ^ 4) := by gcongr
        _ = 7.5 * S ^ 6 := by ring
        _ ≤ 8 * S ^ 6 := by linarith
    linarith
  · -- Part 2: Length bound for EVERY prime `ℓ`, EVERY `O`, EVERY `e < t`, EVERY `ν`
    intro ℓ hℓ_inst O _ _ e he_lt ν
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · -- Case `e = 0`: `length ≤ addVal O (classNumber E) ≤ addVal O X`
      have h0 := New.length_shaOdd_zero_le_addVal_classNumber E ℓ O ν
      refine h0.trans (addVal_le_iff_dvd.mpr (Nat.cast_dvd_cast ?_))
      dsimp only [X]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · -- Case `1 ≤ e < t`
      have he_mem : e ∈ Finset.Ico 1 t := Finset.mem_Ico.mpr ⟨he_pos, he_lt⟩
      by_cases h2 : ℓ = 2
      · -- Subcase `ℓ = 2` (Brumer–Stark over `ℤ`)
        subst h2
        have hdy := length_shaOdd_dyadic_le E e he_pos (Y_e := Y e)
          (hY_crit e he_pos 2) O ν
        refine hdy.trans (addVal_le_iff_dvd.mpr (Nat.cast_dvd_cast ?_))
        have hexp_le : (1 + padicValNat 2 (Y e)) * r₂ ≤ E_2 := by
          dsimp only [E_2]
          rw [mul_comm]
          exact Nat.mul_le_mul_left r₂
            (Finset.single_le_sum (f := fun i ↦ 1 + padicValNat 2 (Y i)) (fun _ _ ↦ Nat.zero_le _)
              he_mem)
        exact (Nat.pow_dvd_pow 2 hexp_le).trans (dvd_mul_left _ _)
      · -- Subcase odd `ℓ` (strong Brumer–Stark away from `2`)
        have hodd := length_shaOdd_odd_le ℓ h2 E e he_pos (Y_e := Y e) (hY_pos e)
          (hY_crit e he_pos ℓ) O ν
        refine hodd.trans (addVal_le_iff_dvd.mpr (Nat.cast_dvd_cast ?_))
        have hY_dvd : Y e ∣ P_Y := Finset.dvd_prod_of_mem Y he_mem
        exact hY_dvd.trans (dvd_mul_of_dvd_left (dvd_mul_left P_Y _) _)

/-- **Explicit odd-class bound `(H-S)`** (formerly assumed as `New.OddClassHyp`):
for any CM number field `E` with `[New.CMFieldWithRoot5040 E]` and any `B t : ℕ` satisfying
`[E : ℚ] + Real.log |disc E| ≤ B ^ 4`, there exists a nonzero integer
`X ≤ 2 ^ (4 * (B + t + 3) ^ 27) * classNumber E` bounding `Module.length O (shaOdd ℓ E O e ν)` for
every prime `ℓ`, every `[PadicIntegerRing O ℓ]` (zero `HasEnoughRootsOfUnity` required), every
`e < t`, and every `ν`. -/
theorem exists_length_shaOdd_le_of_base_le
    (E : Type) [Field E] [New.CMFieldWithRoot5040 E] (B t : ℕ)
    (hB : (Module.finrank ℚ E : ℝ) + Real.log ((NumberField.discr E).natAbs : ℝ) ≤ (B : ℝ) ^ 4) :
    ∃ X : ℕ, X ≠ 0 ∧
      X ≤ 2 ^ (4 * (B + t + 3) ^ 27) * NumberField.classNumber E ∧
      ∀ (ℓ : ℕ) [New.ThePrime ℓ] (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ]
        (e : ℕ), e < t → ∀ ν : ℕ,
          Module.length O (New.Selmer.shaOdd ℓ E O e ν) ≤
            IsDiscreteValuationRing.addVal O (X : O) := by
  obtain ⟨X, hX_pos, hlogX, hlen⟩ := exists_length_shaOdd_le E t
  refine ⟨X, hX_pos.ne', ?_, hlen⟩
  let S : ℝ := (Module.finrank ℚ E : ℝ) + (t : ℝ) +
    Real.log ((NumberField.discr E).natAbs : ℝ) + 2
  let T : ℝ := (B : ℝ) + (t : ℝ) + 3
  have hT_ge3 : (3 : ℝ) ≤ T := by
    dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) t]
  have hS_le_T4 : S ≤ T ^ 4 := by
    have hB_le : (B : ℝ) ≤ T - 3 := by dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have ht_le : (t : ℝ) ≤ T - 3 := by dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) B]
    have hB4 : (B : ℝ) ^ 4 ≤ (T - 1) ^ 4 := by
      gcongr; linarith
    have hS_le1 : S ≤ (B : ℝ) ^ 4 + (t : ℝ) + 2 := by dsimp only [S]; linarith
    have hT_exp : (T - 1) ^ 4 + T ≤ T ^ 4 := by
      have h1 : T ^ 4 - ((T - 1) ^ 4 + T) = (4 * T - 6) * T ^ 2 + (3 * T - 1) := by ring
      have h2 : 0 ≤ (4 * T - 6) * T ^ 2 := mul_nonneg (by linarith) (sq_nonneg T)
      linarith
    linarith
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    have hD_pos : 0 < (NumberField.discr E).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
    have hlogD : 0 ≤ Real.log ((NumberField.discr E).natAbs : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hD_pos)
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ E), Nat.cast_nonneg (α := ℝ) t]
  have h8S6_le : 8 * S ^ 6 ≤ (4 * T ^ 27) * Real.log 2 := by
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hS6 : S ^ 6 ≤ T ^ 24 := by
      calc S ^ 6 ≤ (T ^ 4) ^ 6 := pow_le_pow_left₀ hS_nn hS_le_T4 6
        _ = T ^ 24 := by rw [← pow_mul]
    have hT3 : (27 : ℝ) ≤ T ^ 3 := by
      calc (27 : ℝ) = 3 ^ 3 := by norm_num
        _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT_ge3 3
    have hT24_nn : 0 ≤ T ^ 24 := pow_nonneg (by linarith) 24
    have h24_27 : 27 * T ^ 24 ≤ T ^ 27 := by
      calc 27 * T ^ 24 ≤ T ^ 3 * T ^ 24 := mul_le_mul_of_nonneg_right hT3 hT24_nn
        _ = T ^ 27 := by rw [← pow_add]
    calc 8 * S ^ 6
        ≤ 8 * T ^ 24 := by linarith
      _ ≤ (4 * 0.69) * (27 * T ^ 24) := by linarith
      _ ≤ (4 * Real.log 2) * T ^ 27 := by gcongr
      _ = (4 * T ^ 27) * Real.log 2 := by rw [mul_right_comm]
  have hlog_rhs : Real.log (X : ℝ) ≤
      Real.log ((2 ^ (4 * (B + t + 3) ^ 27) * NumberField.classNumber E : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by exact_mod_cast (NumberField.classNumber_pos E).ne'),
      Real.log_pow]
    have hT_cast : ((4 * (B + t + 3) ^ 27 : ℕ) : ℝ) = 4 * T ^ 27 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      congr 2
      dsimp only [T]; push_cast; rfl
    rw [hT_cast]
    linarith
  have hreal_le : (X : ℝ) ≤ ((2 ^ (4 * (B + t + 3) ^ 27) * NumberField.classNumber E : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by exact_mod_cast hX_pos)
      (by exact_mod_cast Nat.mul_pos (pow_pos (by decide) _) (NumberField.classNumber_pos E))).mp hlog_rhs
  exact_mod_cast hreal_le

end New.General
