module

public import Lib.Analytic.EffectivePIT.Lemma51Tails
public import Lib.Analytic.EffectivePIT.QuadraticSplittingBridge
public import Lib.Analytic.PrimeSelection.Main
public import Lib.Analytic.PrimeSelection.NumberField
public import New.Reduction.SplitPrimeCount.Classification
public import New.Reduction.SplitPrimeCount.LFunctionBridge
public import New.Analytic.Endgame
public import New.Reduction.Data.GeneralFieldsAndPlaces
public import New.Reduction.PrimeSums
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.SummatoryTail
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Prime Selection, Remainder Decomposition, and Chowla–Selberg Bridge

This module proves the uniform good-prime selection and remainder decomposition:

1. **Fixed-field Riesz remainder decay & limit:**
   * `New.General.dedekindVonMangoldtCoeff_eq_primeCoeff` and `New.General.primeCoeff_rat_eq_vonMangoldt`;
   * `New.General.dedekindZetaRieszRemainder_eq_neg_integral`;
   * `New.General.exists_abs_dedekindZetaRieszRemainder_le_exp_neg_sqrt_log`: unconditional `d`-independent
     exponential-root decay `|R_{ζ_H}(y)| ≤ C exp(-c √(log y))` for any fixed number field `H`;
   * `New.General.tendsto_rieszWeightedSum_dedekindVonMangoldtCoeff_sub_log`.

2. **Exact remainder decomposition:**
   * `New.General.Rhit_rat_eq_dedekindZetaRieszRemainder_sub_twistRem`:
     `New.Tower.Rhit ℚ H (d : 𝓞 ℚ) y = R_{ζ_H}(y) - S_{H,d}(y)` for `d` prime, `d ≡ 7 (mod 8)`,
     `d ∤ disc H`;
   * `New.General.Roff_rat_eq_dedekindZetaRieszRemainder_sub_twistRem`:
     `New.Tower.Roff ℚ (d : 𝓞 ℚ) y = R_{ζ_ℚ}(y) - S_{ℚ,d}(y)`.

3. **Chowla–Selberg constant bridge:**
   * `New.General.chowlaSelbergConst_eq_eulerMascheroni_add_twistConst`:
     `New.chowlaSelbergConst d = γ + twistConst ((numberFieldTwistFamily ℚ).c d)`;
   * `New.General.abs_chowlaSelbergConst_le_eight_mul_log`:
     `|New.chowlaSelbergConst d| ≤ 8 * log x` from `|S_{ℚ,d}(x)| ≤ 1` and `8 ≤ x`.

4. **Uniform good-prime selection for `P₀ : New.General.FieldData`:**
   * `New.General.FieldData.M''`, `New.General.FieldData.M''_inf_cycloField_ℂ_le`,
     `New.General.FieldData.zeroFreeConst`;
   * `New.General.GoodPrime` and `New.General.exists_good_prime_for_fieldData`: selects a prime
     `d ∈ [x⁴ / 2, x⁴]` with `d ≡ q₀ / 2 - 1 (mod q₀)` avoiding `discr M''` and both real-zero
     exceptional primes (`β = 1` and `β₂ = ζ_{2^v}`), delivering `(5)`, `(6)`,
     `|chowlaSelbergConst d| ≤ 8 log x`, and `c_zf / log Q_lev` zero-free discs for both
     `chiKHecke M'' d` and `fixedQuadraticHecke M'' q₀ * chiKHecke M'' d` ready for
     `New.General.SplitPrimeCount.eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev_log`.
-/

@[expose] public section

noncomputable section

open ArithmeticFunction Complex Filter MeasureTheory NumberField Real Set Topology
open scoped NumberField nonZeroDivisors

namespace New.General

/-! ## Section 1: Fixed-field Dedekind zeta Riesz remainder decay and limit -/

section FixedFieldRiesz

/-- `New.General.Analytic.dedekindVonMangoldtCoeff H` agrees pointwise with `New.General.primeCoeff H`. -/
lemma dedekindVonMangoldtCoeff_eq_primeCoeff (H : Type) [Field H] [NumberField H] (n : ℕ) :
    New.General.Analytic.dedekindVonMangoldtCoeff H n = New.General.primeCoeff H n := by
  unfold New.General.Analytic.dedekindVonMangoldtCoeff New.General.primeCoeff
  rw [TauCeti.normCoeff_vonMangoldt, Complex.ofReal_re]

/-- Over `ℚ`, `New.General.primeCoeff ℚ n` equals the classical von Mangoldt function `Λ n`. -/
lemma primeCoeff_rat_eq_vonMangoldt (n : ℕ) :
    New.General.primeCoeff ℚ n = ArithmeticFunction.vonMangoldt n := by
  classical
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp_nat, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hp : p.Prime := hp_nat
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    have hv_span : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
      have h := Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal
      rw [hv] at h
      exact h.symm
    let A₀ : (Ideal (𝓞 ℚ))⁰ := ⟨v.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩
    have hA₀_norm : Ideal.absNorm (A₀ : Ideal (𝓞 ℚ)) = p ^ k := by
      simp [A₀, map_pow, hv]
    have hfiber : TauCeti.normFiber ℚ (p ^ k) = {A₀} := by
      ext A
      rw [TauCeti.mem_normFiber, Finset.mem_singleton]
      constructor
      · intro hN
        apply Subtype.ext
        have hA_span : (A : Ideal (𝓞 ℚ)) = Ideal.span {((p ^ k : ℕ) : 𝓞 ℚ)} := by
          have h := Rat.RingOfIntegers.ideal_span_absNorm_eq_self (A : Ideal (𝓞 ℚ))
          simpa [hN] using h.symm
        have hA₀_span : (A₀ : Ideal (𝓞 ℚ)) = Ideal.span {((p ^ k : ℕ) : 𝓞 ℚ)} := by
          change v.asIdeal ^ k = _
          rw [hv_span, Ideal.span_singleton_pow, Nat.cast_pow]
        exact hA_span.trans hA₀_span.symm
      · rintro rfl
        exact hA₀_norm
    rw [← dedekindVonMangoldtCoeff_eq_primeCoeff, New.General.Analytic.dedekindVonMangoldtCoeff,
      TauCeti.normCoeff_eq_sum_normFiber, hfiber, Finset.sum_singleton]
    have hvm : TauCeti.IdealArithmeticFunction.vonMangoldt A₀ =
        (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) :=
      TauCeti.IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
        (Ideal.prime_of_isPrime v.ne_bot v.isPrime) hk (rfl : v.asIdeal ^ k = (A₀ : Ideal (𝓞 ℚ)))
    rw [hvm, Complex.ofReal_re, hv, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [New.General.primeCoeff, TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hpp,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

/-- Over `ℚ`, `New.General.Analytic.dedekindVonMangoldtCoeff ℚ n = Λ n`. -/
lemma dedekindVonMangoldtCoeff_rat_eq_vonMangoldt (n : ℕ) :
    New.General.Analytic.dedekindVonMangoldtCoeff ℚ n = ArithmeticFunction.vonMangoldt n := by
  rw [dedekindVonMangoldtCoeff_eq_primeCoeff, primeCoeff_rat_eq_vonMangoldt]

/-- Summatory function of `dedekindVonMangoldtCoeff H` equals `TauCeti.primePsi H Set.univ`. -/
private lemma sum_dedekindVonMangoldtCoeff_eq_primePsi (H : Type) [Field H] [NumberField H]
    (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, New.General.Analytic.dedekindVonMangoldtCoeff H n =
      TauCeti.primePsi H Set.univ t := by
  rw [TauCeti.primePsi_eq_sum_Icc]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dedekindVonMangoldtCoeff_eq_primeCoeff, New.General.primeCoeff]

/-- Unconditional integrability of `(ψ_H(t) - t) / t²` on `(1, ∞)` for any fixed number field `H`. -/
theorem integrableOn_primePsi_sub_div_sq (H : Type) [Field H] [NumberField H] :
    IntegrableOn (fun t : ℝ ↦ (TauCeti.primePsi H Set.univ t - t) / t ^ 2) (Set.Ioi 1) := by
  obtain ⟨C_H, hC_H, c_H, hc_H, X_H, hX_H3, hpsiH⟩ :=
    Lib.EffectivePIT.exists_effective_PNT_fixed H
  have hX_gt1 : 1 < X_H := by linarith
  have hIoc : IntegrableOn (fun t : ℝ ↦ (TauCeti.primePsi H Set.univ t - t) / t ^ 2)
      (Set.Ioc 1 X_H) := by
    have hII := New.Tower.intervalIntegrable_summatory_sub_div_sq
      (New.General.Analytic.dedekindVonMangoldtCoeff H) 1 le_rfl hX_gt1.le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX_gt1.le] at hII
    refine hII.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [sum_dedekindVonMangoldtCoeff_eq_primePsi, one_mul]
  have hmeas : Measurable (fun t : ℝ ↦ (TauCeti.primePsi H Set.univ t - t) / t ^ 2) := by
    have hfun : (fun t : ℝ ↦ (TauCeti.primePsi H Set.univ t - t) / t ^ 2) =
        fun t : ℝ ↦ ((fun k : ℕ ↦ ∑ n ∈ Finset.Icc 1 k,
          New.General.Analytic.dedekindVonMangoldtCoeff H n) (⌊t⌋₊) - t) / t ^ 2 := by
      ext t
      dsimp only
      rw [sum_dedekindVonMangoldtCoeff_eq_primePsi]
    rw [hfun]
    exact (((measurable_of_countable (fun k : ℕ ↦ ∑ n ∈ Finset.Icc 1 k,
      New.General.Analytic.dedekindVonMangoldtCoeff H n)).comp Nat.measurable_floor).sub
        measurable_id).div (measurable_id.pow_const 2)
  have hIoi : IntegrableOn (fun t : ℝ ↦ (TauCeti.primePsi H Set.univ t - t) / t ^ 2)
      (Set.Ioi X_H) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ C_H * (Real.exp (-c_H * Real.sqrt (Real.log t)) / t))
        (Set.Ioi X_H) :=
      (Lib.EffectivePIT.integrableOn_expNegSqrtLog_div hc_H hX_gt1).const_mul C_H
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := by linarith [ht.out]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
    calc |TauCeti.primePsi H Set.univ t - t| / t ^ 2
        ≤ (C_H * t * Real.exp (-c_H * Real.sqrt (Real.log t))) / t ^ 2 :=
          div_le_div_of_nonneg_right (hpsiH t ht.out.le) (by positivity)
      _ = C_H * (Real.exp (-c_H * Real.sqrt (Real.log t)) / t) := by
          field_simp [ht_pos.ne']
  rw [← Set.Ioc_union_Ioi_eq_Ioi hX_gt1.le]
  exact hIoc.union hIoi

/-- Exact negative tail integral representation for `dedekindZetaRieszRemainder H y` (`1 ≤ y`). -/
theorem dedekindZetaRieszRemainder_eq_neg_integral (H : Type) [Field H] [NumberField H]
    {y : ℝ} (hy : 1 ≤ y) :
    New.General.Analytic.dedekindZetaRieszRemainder H y =
      - ∫ t in Set.Ioi y, (TauCeti.primePsi H Set.univ t - t) / t ^ 2 := by
  let a : ℕ → ℝ := New.General.Analytic.dedekindVonMangoldtCoeff H
  have ha_eq : (fun n ↦ (a n : ℂ)) = fun n ↦ (TauCeti.primeVonMangoldtCoeff H Set.univ n : ℂ) := by
    ext n
    simp [a, dedekindVonMangoldtCoeff_eq_primeCoeff, New.General.primeCoeff]
  have ha_sum : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), LSeriesSummable (fun n ↦ (a n : ℂ)) (σ : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    rw [ha_eq]
    exact (TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (by simpa using hσ)).LSeriesSummable
  have hE_cast (t : ℝ) :
      ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (a n : ℂ)) - (1 : ℂ) * (t : ℂ)) / (t : ℂ) ^ 2 =
        (((TauCeti.primePsi H Set.univ t - t) / t ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, sum_dedekindVonMangoldtCoeff_eq_primePsi H t]
    push_cast
    ring
  have hE_int : IntegrableOn
      (fun t : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (a n : ℂ)) - (1 : ℂ) * (t : ℂ)) / (t : ℂ) ^ 2)
      (Set.Ioi 1) := by
    have hcomp : IntegrableOn
        (fun t : ℝ ↦ (((TauCeti.primePsi H Set.univ t - t) / t ^ 2 : ℝ) : ℂ)) (Set.Ioi 1) :=
      Complex.ofRealCLM.integrable_comp (integrableOn_primePsi_sub_div_sq H)
    exact hcomp.congr_fun (fun t _ ↦ (hE_cast t).symm) measurableSet_Ioi
  have hc_tend : Tendsto
      (fun σ : ℝ ↦ LSeries (fun n ↦ (a n : ℂ)) (σ : ℂ) - (1 : ℂ) * (σ : ℂ) / ((σ : ℂ) - 1))
      (𝓝[>] (1 : ℝ)) (𝓝 ((-(1 + NumberField.eulerKroneckerConstant H) : ℝ) : ℂ)) := by
    have hcont : ContinuousAt
        (fun σ : ℝ ↦ -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved H) (σ : ℂ) - 1) 1 := by
      have h1 : ContinuousAt (logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved H)) ((1 : ℝ) : ℂ) := by
        simpa using (TauCeti.LFunctions.analyticAt_logDeriv_dedekindZetaPoleRemoved_one H).continuousAt
      have h2 : ContinuousAt
          (fun σ : ℝ ↦ logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved H) (σ : ℂ)) 1 :=
        h1.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
      exact (ContinuousAt.neg h2).sub continuousAt_const
    have hlim : Tendsto
        (fun σ : ℝ ↦ -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved H) (σ : ℂ) - 1)
        (𝓝[>] (1 : ℝ)) (𝓝 ((-(1 + NumberField.eulerKroneckerConstant H) : ℝ) : ℂ)) := by
      have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      have hval : -logDeriv (TauCeti.LFunctions.dedekindZetaPoleRemoved H) ((1 : ℝ) : ℂ) - 1 =
          ((-(1 + NumberField.eulerKroneckerConstant H) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_one, NumberField.logDeriv_dedekindZetaPoleRemoved_one H]
        push_cast
        ring
      rwa [hval] at h1
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hσ_re : 1 < (σ : ℂ).re := by simpa using hσ
    have hσ_sub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ.ne')
    rw [ha_eq, TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hσ_re,
      neg_div, ← logDeriv_apply, New.Tower.neg_logDeriv_dedekindZeta_eq_inv_sub_poleRemoved H hσ_re]
    field_simp [hσ_sub]
    ring
  have htail := TauCeti.rieszSum_div_sub_log_sub_eq_neg_integral_of_tendsto ha_sum hE_int hc_tend hy
  have hLHS : TauCeti.rieszSum (fun n ↦ (a n : ℂ)) y / (y : ℂ) - (1 : ℂ) * (Real.log y : ℂ) -
      ((-(1 + NumberField.eulerKroneckerConstant H) : ℝ) : ℂ) =
      (New.General.Analytic.dedekindZetaRieszRemainder H y : ℂ) := by
    rw [← New.Tower.rieszWeightedSum_eq_rieszSum_div a y, New.General.Analytic.dedekindZetaRieszRemainder,
      New.Tower.rieszRemainder]
    push_cast
    ring
  have hRHS : -(∫ t in Set.Ioi y,
      ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (a n : ℂ)) - (1 : ℂ) * (t : ℂ)) / (t : ℂ) ^ 2) =
      ((- ∫ t in Set.Ioi y, (TauCeti.primePsi H Set.univ t - t) / t ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg, ← integral_complex_ofReal]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hE_cast t
  rw [hLHS, hRHS] at htail
  exact Complex.ofReal_injective htail

/-- **Fixed-field far-cutoff decay:**
For any fixed number field `H`, there exist `C > 0` and `c > 0` (depending only on `H`) such that
eventually `|R_{ζ_H}(y)| ≤ C * exp (-c * √(log y))`. -/
theorem exists_abs_dedekindZetaRieszRemainder_le_exp_neg_sqrt_log
    (H : Type) [Field H] [NumberField H] :
    ∃ C > 0, ∃ c > 0, ∀ᶠ y : ℝ in Filter.atTop,
      |New.General.Analytic.dedekindZetaRieszRemainder H y| ≤
        C * Real.exp (-c * Real.sqrt (Real.log y)) := by
  obtain ⟨C_H, hC_H, c_H, hc_H, X_H, hX_H3, hpsiH⟩ :=
    Lib.EffectivePIT.exists_effective_PNT_fixed H
  refine ⟨C_H * (4 / c_H ^ 2), by positivity, c_H / 2, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop X_H] with y hy
  have hy_gt1 : 1 < y := by linarith
  rw [dedekindZetaRieszRemainder_eq_neg_integral H hy_gt1.le, abs_neg]
  have hint_psi : IntegrableOn (fun t : ℝ ↦ (TauCeti.primePsi H Set.univ t - t) / t ^ 2)
      (Set.Ioi y) :=
    (integrableOn_primePsi_sub_div_sq H).mono_set (Set.Ioi_subset_Ioi hy_gt1.le)
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C_H * (Real.exp (-c_H * Real.sqrt (Real.log t)) / t))
      (Set.Ioi y) :=
    (Lib.EffectivePIT.integrableOn_expNegSqrtLog_div hc_H hy_gt1).const_mul C_H
  have hnorm_le : |∫ t in Set.Ioi y, (TauCeti.primePsi H Set.univ t - t) / t ^ 2| ≤
      C_H * ∫ t in Set.Ioi y, Real.exp (-c_H * Real.sqrt (Real.log t)) / t := by
    rw [← integral_const_mul]
    calc |∫ t in Set.Ioi y, (TauCeti.primePsi H Set.univ t - t) / t ^ 2|
        = ‖∫ t in Set.Ioi y, (TauCeti.primePsi H Set.univ t - t) / t ^ 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioi y, ‖(TauCeti.primePsi H Set.univ t - t) / t ^ 2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi y, C_H * (Real.exp (-c_H * Real.sqrt (Real.log t)) / t) := by
          refine setIntegral_mono_on hint_psi.norm hint_dom measurableSet_Ioi fun t ht ↦ ?_
          have ht_pos : 0 < t := zero_lt_one.trans (hy_gt1.trans ht)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
          calc |TauCeti.primePsi H Set.univ t - t| / t ^ 2
              ≤ (C_H * t * Real.exp (-c_H * Real.sqrt (Real.log t))) / t ^ 2 :=
                div_le_div_of_nonneg_right (hpsiH t (hy.trans ht.out.le)) (by positivity)
            _ = C_H * (Real.exp (-c_H * Real.sqrt (Real.log t)) / t) := by
                field_simp [ht_pos.ne']
  calc |∫ t in Set.Ioi y, (TauCeti.primePsi H Set.univ t - t) / t ^ 2|
      ≤ C_H * ∫ t in Set.Ioi y, Real.exp (-c_H * Real.sqrt (Real.log t)) / t := hnorm_le
    _ ≤ C_H * ((4 / c_H ^ 2) * Real.exp (-(c_H / 2) * Real.sqrt (Real.log y))) :=
        mul_le_mul_of_nonneg_left
          (Lib.EffectivePIT.integral_Ioi_expNegSqrtLog_div_le hc_H hy_gt1) hC_H.le
    _ = C_H * (4 / c_H ^ 2) * Real.exp (-(c_H / 2) * Real.sqrt (Real.log y)) := by ring

/-- `dedekindZetaRieszRemainder H y → 0` as `y → ∞`. -/
theorem tendsto_dedekindZetaRieszRemainder_zero (H : Type) [Field H] [NumberField H] :
    Tendsto (New.General.Analytic.dedekindZetaRieszRemainder H) atTop (𝓝 0) := by
  obtain ⟨C, -, c, hc, hev⟩ := exists_abs_dedekindZetaRieszRemainder_le_exp_neg_sqrt_log H
  have hdecay : Tendsto (fun y : ℝ ↦ C * Real.exp (-c * Real.sqrt (Real.log y))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ Real.sqrt (Real.log y)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun y : ℝ ↦ -c * Real.sqrt (Real.log y)) atTop atBot :=
      h1.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
  refine squeeze_zero_norm' ?_ hdecay
  filter_upwards [hev] with y hy
  simpa [Real.norm_eq_abs] using hy

/-- The untwisted weighted Riesz sum minus `log y` tends to `-(1 + γ_H)` as `y → ∞`. -/
theorem tendsto_rieszWeightedSum_dedekindVonMangoldtCoeff_sub_log
    (H : Type) [Field H] [NumberField H] :
    Tendsto
      (fun y : ℝ ↦ New.Tower.rieszWeightedSum (New.General.Analytic.dedekindVonMangoldtCoeff H) y -
        Real.log y)
      atTop (𝓝 (-(1 + NumberField.eulerKroneckerConstant H))) := by
  have h := (tendsto_dedekindZetaRieszRemainder_zero H).add_const
    (-(1 + NumberField.eulerKroneckerConstant H))
  rw [zero_add] at h
  refine h.congr fun y ↦ ?_
  unfold New.General.Analytic.dedekindZetaRieszRemainder New.Tower.rieszRemainder
  ring

end FixedFieldRiesz

/-! ## Section 2: `Rhit` / `Roff` ↔ `dedekindZetaRieszRemainder` / `twistRem` bridge -/

section RemainderBridge

/-- For any number field `H` and prime `d ≡ 3 (mod 4)` unramified in `H`, the twisted partial sum
`partialSum ((numberFieldTwistFamily H).c d)` tends to `-(logDeriv (quadLOf H _) 1).re`. -/
lemma tendsto_partialSum_numberFieldTwistFamily_neg_re_logDeriv
    (H : Type) [Field H] [NumberField H] {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ NumberField.discr H) :
    Tendsto (New.General.partialSum ((New.General.numberFieldTwistFamily H).c d)) atTop
      (𝓝 (-(logDeriv (Lib.EffectivePIT.quadLOf H
        (Lib.EffectivePIT.not_isSquare_neg_prime_one H hd hunram)) 1).re)) := by
  have hna := Lib.EffectivePIT.not_isSquare_neg_prime_one H hd hunram
  have h := Lib.EffectivePIT.tendsto_partialSum_sub (H := H)
    (L := Lib.EffectivePIT.quadField H 1 d)
    (Lib.EffectivePIT.differentiable_quadLOf H hna)
    (fun _ hs ↦ Lib.EffectivePIT.dedekindZetaC_quadFieldOf_eq_mul H hna hs)
  refine h.congr fun z ↦ ?_
  unfold New.General.partialSum
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Lib.EffectivePIT.primeVonMangoldtCoeff_quadField_sub H hd hd3 hunram n]
  change (New.General.primeCoeff H n * (jacobiSym (n : ℤ) d : ℝ)) * ((n : ℝ)⁻¹ - z⁻¹) =
    (New.General.primeCoeff H n * (TauCeti.kroneckerSym (-(d : ℤ)) n : ℝ)) * (1 / (n : ℝ) - 1 / z)
  rw [New.General.kroneckerSym_neg_eq_jacobiSym_all hd3 n, one_div, one_div]

/-- `twistConst ((numberFieldTwistFamily H).c d) = -(logDeriv (quadLOf H _) 1).re`. -/
lemma twistConst_numberFieldTwistFamily_eq_neg_re_logDeriv
    (H : Type) [Field H] [NumberField H] {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ NumberField.discr H) :
    New.General.twistConst ((New.General.numberFieldTwistFamily H).c d) =
      -(logDeriv (Lib.EffectivePIT.quadLOf H
        (Lib.EffectivePIT.not_isSquare_neg_prime_one H hd hunram)) 1).re :=
  (tendsto_partialSum_numberFieldTwistFamily_neg_re_logDeriv H hd hd3 hunram).limUnder_eq

/-- `partialSum ((numberFieldTwistFamily H).c d)` tends to its `twistConst`. -/
lemma tendsto_partialSum_numberFieldTwistFamily
    (H : Type) [Field H] [NumberField H] {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    (hunram : ¬ (d : ℤ) ∣ NumberField.discr H) :
    Tendsto (New.General.partialSum ((New.General.numberFieldTwistFamily H).c d)) atTop
      (𝓝 (New.General.twistConst ((New.General.numberFieldTwistFamily H).c d))) := by
  rw [twistConst_numberFieldTwistFamily_eq_neg_re_logDeriv H hd hd3 hunram]
  exact tendsto_partialSum_numberFieldTwistFamily_neg_re_logDeriv H hd hd3 hunram

/-- For `d` prime with `d ≡ 7 (mod 8)`, `chiK d n = kroneckerSym (-d) n` for every `n : ℕ`. -/
lemma chiK_eq_kroneckerSym_neg {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) (n : ℕ) :
    New.chiK d n = TauCeti.kroneckerSym (-(d : ℤ)) n := by
  rw [New.chiK_eq_legendreSym, jacobiSym.legendreSym.to_jacobiSym,
    New.General.kroneckerSym_neg_eq_jacobiSym_all (by omega) n]

/-- Exact split of `New.Tower.hitSum ℚ H (d : 𝓞 ℚ) y` into untwisted Riesz sum minus twisted partial sum. -/
theorem hitSum_rat_eq_rieszWeightedSum_sub_partialSum
    (H : Type) [Field H] [NumberField H] {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) (y : ℝ) :
    New.Tower.hitSum ℚ H (d : 𝓞 ℚ) y =
      New.Tower.rieszWeightedSum (New.General.Analytic.dedekindVonMangoldtCoeff H) y -
        New.General.partialSum ((New.General.numberFieldTwistFamily H).c d) y := by
  rw [New.Tower.hitSum_eq_idealHitSum, New.Tower.idealHitSum_eq_rieszWeightedSum,
    New.Tower.rieszWeightedSum, New.Tower.rieszWeightedSum, New.General.partialSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← sub_mul]
  congr 1
  unfold New.Tower.idealHitCoeff New.General.Analytic.dedekindVonMangoldtCoeff
  congr 1
  change (TauCeti.normCoeff H
      (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦
        ((New.Tower.quadChar (d : 𝓞 ℚ) (Ideal.relNorm (𝓞 ℚ) (A : Ideal (𝓞 H))) : ℝ) : ℂ)) n).re =
    New.General.primeCoeff H n * (TauCeti.kroneckerSym (-(d : ℤ)) n : ℝ)
  rw [TauCeti.normCoeff_eq_sum_normFiber]
  have hsum :
      ∑ A ∈ TauCeti.normFiber H n,
        TauCeti.IdealArithmeticFunction.vonMangoldtTransform
          (fun A : (Ideal (𝓞 H))⁰ ↦
            ((New.Tower.quadChar (d : 𝓞 ℚ) (Ideal.relNorm (𝓞 ℚ) (A : Ideal (𝓞 H))) : ℝ) : ℂ)) A =
        ((TauCeti.kroneckerSym (-(d : ℤ)) n : ℝ) : ℂ) *
          TauCeti.normCoeff H TauCeti.IdealArithmeticFunction.vonMangoldt n := by
    rw [TauCeti.normCoeff_eq_sum_normFiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hA_ne : (A : Ideal (𝓞 H)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp A.2
    have hA_norm : Ideal.absNorm (A : Ideal (𝓞 H)) = n := (TauCeti.mem_normFiber H).mp hA
    rw [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply,
      New.General.quadChar_relNorm_rat_eq_chiK hd7 hA_ne, hA_norm, chiK_eq_kroneckerSym_neg hd7 n]
  rw [hsum, TauCeti.normCoeff_vonMangoldt, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm,
    New.General.primeCoeff]

/-- Exact evaluation of `New.Tower.hitConst ℚ H (d : 𝓞 ℚ)` in terms of `γ_H` and `twistConst`. -/
theorem hitConst_rat_eq_sub_twistConst
    (H : Type) [Field H] [NumberField H] {d : ℕ} [hd : Fact d.Prime] (hd7 : d % 8 = 7)
    (hunram : ¬ (d : ℤ) ∣ NumberField.discr H) :
    New.Tower.hitConst ℚ H (d : 𝓞 ℚ) =
      -(1 + NumberField.eulerKroneckerConstant H) -
        New.General.twistConst ((New.General.numberFieldTwistFamily H).c d) := by
  have ht := (tendsto_rieszWeightedSum_dedekindVonMangoldtCoeff_sub_log H).sub
    (tendsto_partialSum_numberFieldTwistFamily H hd.out (by omega) hunram)
  have ht' : Tendsto (fun z : ℝ ↦ New.Tower.hitSum ℚ H (d : 𝓞 ℚ) z - Real.log z) atTop
      (𝓝 (-(1 + NumberField.eulerKroneckerConstant H) -
        New.General.twistConst ((New.General.numberFieldTwistFamily H).c d))) := by
    refine ht.congr fun z ↦ ?_
    rw [hitSum_rat_eq_rieszWeightedSum_sub_partialSum H hd7 z]
    ring
  exact ht'.limUnder_eq

/-- **Hit-remainder decomposition:**
`New.Tower.Rhit ℚ H (d : 𝓞 ℚ) y = R_{ζ_H}(y) - S_{H,d}(y)` for every prime `d ≡ 7 (mod 8)` unramified
in `H` and every `y : ℝ`. -/
theorem Rhit_rat_eq_dedekindZetaRieszRemainder_sub_twistRem
    (H : Type) [Field H] [NumberField H] {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7)
    (hunram : ¬ (d : ℤ) ∣ NumberField.discr H) (y : ℝ) :
    New.Tower.Rhit ℚ H (d : 𝓞 ℚ) y =
      New.General.Analytic.dedekindZetaRieszRemainder H y -
        New.General.twistRem ((New.General.numberFieldTwistFamily H).c d) y := by
  unfold New.Tower.Rhit New.General.Analytic.dedekindZetaRieszRemainder New.Tower.rieszRemainder New.General.twistRem
  rw [hitSum_rat_eq_rieszWeightedSum_sub_partialSum H hd7 y,
    hitConst_rat_eq_sub_twistConst H hd7 hunram]
  ring

/-- Exact split of `New.Tower.crossSum ℚ (d : 𝓞 ℚ) y` into untwisted `ℚ` Riesz sum minus twisted
partial sum. -/
theorem crossSum_rat_eq_rieszWeightedSum_sub_partialSum
    {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) (y : ℝ) :
    New.Tower.crossSum ℚ (d : 𝓞 ℚ) y =
      New.Tower.rieszWeightedSum (New.General.Analytic.dedekindVonMangoldtCoeff ℚ) y -
        New.General.partialSum ((New.General.numberFieldTwistFamily ℚ).c d) y := by
  rw [New.Tower.crossSum, New.Tower.rieszWeightedSum, New.General.partialSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← sub_mul]
  congr 1
  rw [New.General.crossWeight_rat_eq_lambdaKResidueClass hd7 n, New.General.lambdaKResidueClass_eq_ite,
    Subsingleton.elim (n : ZMod 1) 1, ite_eq_left rfl, New.lambdaKResidueClass,
    ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem (by
      simp [Subsingleton.elim (n : ZMod 1) 1]),
    dedekindVonMangoldtCoeff_rat_eq_vonMangoldt n]
  change ArithmeticFunction.vonMangoldt n * (1 - (New.chiK d n : ℝ)) =
    ArithmeticFunction.vonMangoldt n -
      New.General.primeCoeff ℚ n * (TauCeti.kroneckerSym (-(d : ℤ)) n : ℝ)
  rw [primeCoeff_rat_eq_vonMangoldt n, chiK_eq_kroneckerSym_neg hd7 n]
  ring

/-- Every prime is unramified in `ℚ` (`NumberField.discr ℚ = 1`). -/
private lemma not_dvd_discr_rat {d : ℕ} (hd : d.Prime) : ¬ (d : ℤ) ∣ NumberField.discr ℚ := by
  rw [Rat.numberField_discr]
  intro hdvd
  exact hd.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

/-- Exact evaluation of `New.Tower.crossConst ℚ (d : 𝓞 ℚ)` in terms of `γ` and `twistConst`. -/
theorem crossConst_rat_eq_sub_twistConst
    {d : ℕ} [hd : Fact d.Prime] (hd7 : d % 8 = 7) :
    New.Tower.crossConst ℚ (d : 𝓞 ℚ) =
      -(1 + Real.eulerMascheroniConstant) -
        New.General.twistConst ((New.General.numberFieldTwistFamily ℚ).c d) := by
  have ht := (tendsto_rieszWeightedSum_dedekindVonMangoldtCoeff_sub_log ℚ).sub
    (tendsto_partialSum_numberFieldTwistFamily ℚ hd.out (by omega) (not_dvd_discr_rat hd.out))
  rw [NumberField.eulerKroneckerConstant_rat] at ht
  have ht' : Tendsto (fun z : ℝ ↦ New.Tower.crossSum ℚ (d : 𝓞 ℚ) z - Real.log z) atTop
      (𝓝 (-(1 + Real.eulerMascheroniConstant) -
        New.General.twistConst ((New.General.numberFieldTwistFamily ℚ).c d))) := by
    refine ht.congr fun z ↦ ?_
    rw [crossSum_rat_eq_rieszWeightedSum_sub_partialSum hd7 z]
    ring
  exact ht'.limUnder_eq

/-- **Crossing-remainder decomposition:**
`New.Tower.Roff ℚ (d : 𝓞 ℚ) y = R_{ζ_ℚ}(y) - S_{ℚ,d}(y)` for every prime `d ≡ 7 (mod 8)` and every
`y : ℝ`. -/
theorem Roff_rat_eq_dedekindZetaRieszRemainder_sub_twistRem
    {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) (y : ℝ) :
    New.Tower.Roff ℚ (d : 𝓞 ℚ) y =
      New.General.Analytic.dedekindZetaRieszRemainder ℚ y -
        New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) y := by
  unfold New.Tower.Roff New.General.Analytic.dedekindZetaRieszRemainder New.Tower.rieszRemainder New.General.twistRem
  rw [crossSum_rat_eq_rieszWeightedSum_sub_partialSum hd7 y, crossConst_rat_eq_sub_twistConst hd7,
    NumberField.eulerKroneckerConstant_rat]
  ring

end RemainderBridge

/-! ## Section 3: Chowla–Selberg constant bridge -/

section ChowlaSelbergBridge

/-- **Chowla–Selberg / twist constant identity:**
`New.chowlaSelbergConst d = γ + twistConst ((numberFieldTwistFamily ℚ).c d)` for every prime
`d ≡ 7 (mod 8)`. -/
theorem chowlaSelbergConst_eq_eulerMascheroni_add_twistConst
    {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) :
    New.chowlaSelbergConst d =
      Real.eulerMascheroniConstant +
        New.General.twistConst ((New.General.numberFieldTwistFamily ℚ).c d) := by
  have h1 := New.General.crossConst_rat_eq_re_logDerivMean hd7
  have h2 := New.re_logDerivMean_one_eq_add_re_logDeriv d
  have h3 := crossConst_rat_eq_sub_twistConst hd7
  unfold New.chowlaSelbergConst
  linarith

/-- **Chowla–Selberg bound:**
For every prime `d ≡ 7 (mod 8)` and `x ≥ 8`, if `|S_{ℚ,d}(x)| ≤ 1`, then
`|New.chowlaSelbergConst d| ≤ 8 * Real.log x`. -/
theorem abs_chowlaSelbergConst_le_eight_mul_log
    {d : ℕ} [Fact d.Prime] (hd7 : d % 8 = 7) {x : ℝ} (hx : 8 ≤ x)
    (hrem : |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) x| ≤ 1) :
    |New.chowlaSelbergConst d| ≤ 8 * Real.log x := by
  have hx1 : 1 ≤ x := by linarith
  have hps : |New.General.partialSum ((New.General.numberFieldTwistFamily ℚ).c d) x| ≤ 7 * Real.log x := by
    have h := New.General.abs_partialSum_le ((New.General.numberFieldTwistFamily ℚ).c_zero d)
      ((New.General.numberFieldTwistFamily ℚ).abs_c_le d) hx1
    have hg : (New.General.numberFieldTwistFamily ℚ).g = 1 := by
      simp [New.General.numberFieldTwistFamily]
    simpa [hg] using h
  have hγ : |Real.eulerMascheroniConstant| ≤ 1 := by
    have hpos : 0 < Real.eulerMascheroniConstant :=
      lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
    rw [abs_of_pos hpos]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlog2 : 2 ≤ Real.log x := by
    have hexp2 : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (hexp2.le.trans hx)
  have hsplit : New.chowlaSelbergConst d =
      Real.eulerMascheroniConstant +
        New.General.partialSum ((New.General.numberFieldTwistFamily ℚ).c d) x -
        New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) x := by
    rw [chowlaSelbergConst_eq_eulerMascheroni_add_twistConst hd7, New.General.twistRem]
    ring
  rw [hsplit]
  calc |Real.eulerMascheroniConstant +
          New.General.partialSum ((New.General.numberFieldTwistFamily ℚ).c d) x -
          New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) x|
      ≤ |Real.eulerMascheroniConstant +
          New.General.partialSum ((New.General.numberFieldTwistFamily ℚ).c d) x| +
          |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) x| := abs_sub _ _
    _ ≤ |Real.eulerMascheroniConstant| +
          |New.General.partialSum ((New.General.numberFieldTwistFamily ℚ).c d) x| +
          |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) x| := by
        linarith [abs_add_le Real.eulerMascheroniConstant
          (New.General.partialSum ((New.General.numberFieldTwistFamily ℚ).c d) x)]
    _ ≤ 1 + 7 * Real.log x + 1 := by linarith
    _ ≤ 8 * Real.log x := by linarith

end ChowlaSelbergBridge

/-! ## Section 4: `FieldData` Galois/disjointness helpers and uniform prime selection -/

namespace FieldData

variable (P₀ : FieldData)

/-- Cyclotomic linear disjointness for `P₀.M''`: for every nonzero multiple `m` of `q₀`,
`P₀.M'' ∩ ℚ(ζ_m) ≤ ℚ(ζ_{q₀})`. -/
theorem M''_inf_cycloField_ℂ_le {m : ℕ} (hm : m ≠ 0) (_hqm : P₀.q₀ ∣ m) :
    P₀.M'' ⊓ New.General.cycloField_ℂ m ≤ P₀.F₀ := by
  have : NeZero m := ⟨hm⟩
  have hq₀_half : New.General.cycloField_ℂ (P₀.q₀ / 2) ≤ P₀.F₀ := by
    have : NeZero (P₀.q₀ / 2) := ⟨by
      have h16 : 16 ≤ P₀.q₀ := Nat.le_of_dvd (NeZero.pos _) P₀.sixteen_dvd_q₀
      omega⟩
    exact New.General.cycloField_ℂ_le_of_dvd (Nat.div_dvd_of_dvd P₀.two_dvd_q₀)
  have hM_gal_fin : FiniteDimensional ℚ ↥(IntermediateField.normalClosure ℚ P₀.M' ℂ) :=
    normalClosure.is_finiteDimensional ℚ P₀.M' ℂ
  have hM_gal_norm : Normal ℚ ↥(IntermediateField.normalClosure ℚ P₀.M' ℂ) :=
    New.General.normal_normalClosure_complex P₀.M'
  have : IsGalois ℚ ↥(IntermediateField.normalClosure ℚ P₀.M' ℂ) := { }
  have hB_le : P₀.M'' ⊓ New.General.cycloField_ℂ m ≤
      IntermediateField.normalClosure ℚ P₀.M' ℂ ⊔ P₀.F₀ :=
    le_trans inf_le_left (sup_le_sup_right (IntermediateField.le_normalClosure P₀.M') P₀.F₀)
  have : FiniteDimensional ℚ ↥(P₀.M'' ⊓ New.General.cycloField_ℂ m) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_right).toLinearMap
      (IntermediateField.inclusion inf_le_right).injective
  have : IsAbelianGalois ℚ ↥(P₀.M'' ⊓ New.General.cycloField_ℂ m) :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion inf_le_right)
  exact New.General.abelianSubfield_sup_le (fun K₀ hfin hab hle ↦
    (P₀.abelianSubfield_le_cyclo K₀ hfin hab hle).trans hq₀_half) hB_le

/-- The fixed `P₀`-only algebraic integer `β₂ = ζ_{2^v} ∈ 𝓞(P₀.M'')` (`v = v₂(q₀)`) used to
identify `fixedQuadraticHecke M'' q₀ * chiKHecke M'' d` with `quadLOf M'' (β₂, d)`. -/
def fixedRootO : 𝓞 P₀.M'' :=
  New.General.SplitPrimeCount.fixedRootO P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M''

/-- Explicit `P₀`-only zero-free disc constant `c_zf > 0` for the two `d`-dependent quadratic
Hecke characters `chiKHecke M'' d` and `fixedQuadraticHecke M'' q₀ * chiKHecke M'' d`. -/
def zeroFreeConst : ℝ :=
  min (Lib.EffectivePIT.twistExclusionConst (↥P₀.M'') (1 : 𝓞 (↥P₀.M'')))
      (Lib.EffectivePIT.twistExclusionConst (↥P₀.M'') P₀.fixedRootO)

lemma zeroFreeConst_pos : 0 < P₀.zeroFreeConst :=
  lt_min (Lib.EffectivePIT.twistExclusionConst_pos (↥P₀.M'') one_ne_zero)
    (Lib.EffectivePIT.twistExclusionConst_pos (↥P₀.M'')
      (New.General.SplitPrimeCount.fixedRootO_ne_zero P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M''))

end FieldData

/-- Bundled good-prime selection output at a length `x : ℕ`: a prime
`d ∈ [x⁴ / 2, x⁴]` with `d ≡ q₀ / 2 - 1 (mod q₀)` satisfying the twisted remainder bounds `(5)`,
`(6)`, the Chowla–Selberg bound `|chowlaSelbergConst d| ≤ 8 log x`, and zero-free discs for both
`chiKHecke M'' d` and `fixedQuadraticHecke M'' q₀ * chiKHecke M'' d`. -/
structure GoodPrime (P₀ : FieldData) (η C_Q c_Q C_M c_M : ℝ) (x : ℕ) where
  /-- The chosen prime `d`. -/
  d : ℕ
  /-- `d` is prime. -/
  d_prime : d.Prime
  /-- `d ≡ 7 (mod 8)`. -/
  d_mod_eight : d % 8 = 7
  /-- `x⁴ / 2 ≤ d`. -/
  d_ge : (x : ℝ) ^ 4 / 2 ≤ d
  /-- `d ≤ x⁴`. -/
  d_le : (d : ℝ) ≤ (x : ℝ) ^ 4
  /-- `d ≡ q₀ / 2 - 1 (mod q₀)`, stated as `q₀ ∣ 2 (d + 1) ∧ ¬ q₀ ∣ d + 1`. -/
  q₀_dvd_and_not_dvd : P₀.q₀ ∣ 2 * (d + 1) ∧ ¬ P₀.q₀ ∣ d + 1
  /-- `d` is unramified in `P₀.M''`. -/
  unram_M'' : ¬ (d : ℤ) ∣ NumberField.discr P₀.M''
  /-- `d` does not divide `P₀.q₀`. -/
  not_dvd_q₀ : ¬ d ∣ P₀.q₀
  /-- `|New.chowlaSelbergConst d| ≤ 8 * Real.log x`. -/
  abs_chowlaSelbergConst_le :
    let _ : Fact d.Prime := ⟨d_prime⟩
    |New.chowlaSelbergConst d| ≤ 8 * Real.log x
  /-- Short-range bound for `ℚ`: `|S_{ℚ, d}(x)| ≤ x ^ (-1/2 + η)`. -/
  twistRem_rat_x_le :
    |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) x| ≤ (x : ℝ) ^ (-(1 / 2 : ℝ) + η)
  /-- Short-range bound for `P₀.M''`: `|S_{M'', d}(x)| ≤ x ^ (-1/2 + η)`. -/
  twistRem_M''_x_le :
    |New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c d) x| ≤
      (x : ℝ) ^ (-(1 / 2 : ℝ) + η)
  /-- Far-cutoff exponential-root decay for `ℚ` when `y ≥ exp ((4 log x)³)`. -/
  twistRem_rat_far_le :
    ∀ y : ℝ, Real.exp ((4 * Real.log x) ^ 3) ≤ y →
      |New.General.twistRem ((New.General.numberFieldTwistFamily ℚ).c d) y| ≤
        C_Q * Real.exp (-c_Q * Real.sqrt (Real.log y))
  /-- Far-cutoff exponential-root decay for `P₀.M''` when `y ≥ exp ((4 log x)³)`. -/
  twistRem_M''_far_le :
    ∀ y : ℝ, Real.exp ((4 * Real.log x) ^ 3) ≤ y →
      |New.General.twistRem ((New.General.numberFieldTwistFamily P₀.M'').c d) y| ≤
        C_M * Real.exp (-c_M * Real.sqrt (Real.log y))
  /-- Non-exceptionality on `‖z - 1‖ ≤ c_zf / (4 * log x)` for both `d`-dependent quadratic twists
  on `P₀.M''`. -/
  regularLHecke_ne_zero_logX :
    let _ : Fact d.Prime := ⟨d_prime⟩
    ∀ z : ℂ, ‖z - 1‖ ≤ P₀.zeroFreeConst / (4 * Real.log x) →
      New.General.regularLHecke (New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0 ∧
      New.General.regularLHecke
        (New.General.SplitPrimeCount.fixedQuadraticHecke (↥P₀.M'') P₀.q₀ *
          New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0
  /-- Direct input for `New.General.SplitPrimeCount.eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev_log`:
  non-exceptionality on `‖z - 1‖ ≤ c_zf / log ((d * q₀ ^ (s + 6)) ^ 2)` for every `s : ℕ`. -/
  regularLHecke_ne_zero_Q_lev :
    let _ : Fact d.Prime := ⟨d_prime⟩
    ∀ (s : ℕ) (z : ℂ),
      ‖z - 1‖ ≤ P₀.zeroFreeConst / Real.log (((d * P₀.q₀ ^ (s + 6)) ^ 2 : ℕ) : ℝ) →
      New.General.regularLHecke (New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0 ∧
      New.General.regularLHecke
        (New.General.SplitPrimeCount.fixedQuadraticHecke (↥P₀.M'') P₀.q₀ *
          New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0

namespace GoodPrime

/-- Build a `New.General.ParametersCore` directly from a `GoodPrime`. -/
def toParametersCore {P₀ : FieldData} {η C_Q c_Q C_M c_M : ℝ} {x : ℕ}
    (gp : GoodPrime P₀ η C_Q c_Q C_M c_M x) : New.General.ParametersCore where
  toFieldData := P₀
  d := gp.d
  d_prime := gp.d_prime
  q₀_dvd_and_not_dvd := gp.q₀_dvd_and_not_dvd

lemma odd_d {P₀ : FieldData} {η C_Q c_Q C_M c_M : ℝ} {x : ℕ}
    (gp : GoodPrime P₀ η C_Q c_Q C_M c_M x) : Odd gp.d :=
  gp.d_prime.odd_of_ne_two (by have := gp.d_mod_eight; omega)

end GoodPrime

/-- **Good-prime selection for fixed `FieldData`:**
For any fixed `P₀ : FieldData` and any `0 < η`, there exist `P₀, η`-only constants
`C_Q, c_Q, C_M, c_M > 0` and a threshold `X₀ : ℕ` such that for every `x ≥ X₀`, there exists a
`GoodPrime P₀ η C_Q c_Q C_M c_M x` (with `d ∈ [x⁴ / 2, x⁴]`, `d ≡ q₀ / 2 - 1 [MOD q₀]`,
`|chowlaSelbergConst d| ≤ 8 * log x`, `(5)`, `(6)`, and non-exceptionality for both
`chiKHecke P₀.M'' d` and `fixedQuadraticHecke P₀.M'' P₀.q₀ * chiKHecke P₀.M'' d`). -/
theorem exists_good_prime_for_fieldData (P₀ : FieldData) {η : ℝ} (hη : 0 < η) :
    ∃ (C_Q c_Q C_M c_M : ℝ), 0 < c_Q ∧ 0 < c_M ∧ ∃ X₀ : ℕ,
      ∀ x : ℕ, X₀ ≤ x → Nonempty (GoodPrime P₀ η C_Q c_Q C_M c_M x) := by
  classical
  let a : ℕ := P₀.q₀ / 2 - 1
  have ha_cop : a.Coprime P₀.q₀ := New.General.coprime_half_sub_one_of_eight_dvd P₀.eight_dvd_q₀
  have ha4 : a % 4 = 3 := New.General.half_sub_one_mod_four_of_eight_dvd P₀.eight_dvd_q₀
  let F : Fin 2 → New.General.TwistFamily := ![New.General.numberFieldTwistFamily ℚ,
    New.General.numberFieldTwistFamily P₀.M'']
  have hF : ∀ i : Fin 2, New.General.PNTHyp (F i) P₀.q₀ a := by
    intro i
    fin_cases i
    · exact New.General.pntHyp_numberFieldTwistFamily ℚ P₀.four_dvd_q₀ ha4
    · exact New.General.pntHyp_numberFieldTwistFamily P₀.M'' P₀.four_dvd_q₀ ha4
  let η' : ℝ := min η (1 / 2)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  have hη'_le1 : η' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let B : ℝ := (2 + (NumberField.discr P₀.M'').natAbs.primeFactors.card : ℕ)
  obtain ⟨C, c, hc_pos, X₁, hgood⟩ := New.General.exists_good_prime F ha_cop P₀.four_dvd_q₀ ha4 hF
    hη'_pos hη'_le1 4 B
  let c₁ : ℝ := Lib.EffectivePIT.twistExclusionConst (↥P₀.M'') (1 : 𝓞 (↥P₀.M''))
  let β₂ : 𝓞 (↥P₀.M'') := P₀.fixedRootO
  have hβ₂_ne : β₂ ≠ 0 :=
    New.General.SplitPrimeCount.fixedRootO_ne_zero P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M''
  let c₂ : ℝ := Lib.EffectivePIT.twistExclusionConst (↥P₀.M'') β₂
  refine ⟨C 0, c 0, C 1, c 1, hc_pos 0, hc_pos 1, max X₁ 8, fun x hx ↦ ?_⟩
  have hx_X₁ : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx8_nat : 8 ≤ x := (le_max_right _ _).trans hx
  have hx8 : (8 : ℝ) ≤ x := by exact_mod_cast hx8_nat
  have hx_pos : (0 : ℝ) < x := by linarith
  let Q : ℕ := x ^ 4
  have hQ_eq : (Q : ℝ) = (x : ℝ) ^ 4 := by simp [Q]
  have hQ_ge3 : (3 : ℝ) ≤ Q := by
    rw [hQ_eq]
    have h84 : (8 : ℝ) ^ 4 ≤ (x : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hx8 4
    linarith [show (3 : ℝ) ≤ (8 : ℝ) ^ 4 by norm_num]
  have hlogQ_eq : Real.log (Q : ℝ) = 4 * Real.log (x : ℝ) := by
    rw [hQ_eq, Real.log_pow]
    norm_num
  have hlogQ_ge1 : 1 ≤ Real.log (Q : ℝ) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (he3.le.trans hQ_ge3)
  -- Build the `O(1)`-size bad set: the primes dividing `discr M''` plus the at-most-one real-zero
  -- exceptional prime for `β = 1` and for `β₂ = ζ_{2^v}`.
  let P_exc₁ : Prop := ∃ d₀ ∈ New.General.candidates P₀.q₀ a Q,
    ∃ (hd₀ : d₀.Prime) (hunram₀ : ¬ (d₀ : ℤ) ∣ NumberField.discr P₀.M'') (r : ℝ),
      (1 - c₁ / Real.log (Q : ℝ) ≤ r ∧ r < 1) ∧
        Lib.EffectivePIT.quadLOf (↥P₀.M'')
          (Lib.EffectivePIT.not_isSquare_neg_prime_one (↥P₀.M'') hd₀ hunram₀) (r : ℂ) = 0
  have hβ₂_norm : (Algebra.norm ℤ β₂).natAbs = 1 :=
    New.General.SplitPrimeCount.natAbs_norm_fixedRootO P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M''
  have hβ₂_ndvd : ∀ {p : ℕ}, p.Prime → ¬ p ∣ (Algebra.norm ℤ β₂).natAbs := fun hp ↦ by
    rw [hβ₂_norm]
    exact hp.not_dvd_one
  let P_exc₂ : Prop := ∃ d₀ ∈ New.General.candidates P₀.q₀ a Q,
    ∃ (hd₀ : d₀.Prime) (hunram₀ : ¬ (d₀ : ℤ) ∣ NumberField.discr P₀.M'') (r : ℝ),
      (1 - c₂ / Real.log (Q : ℝ) ≤ r ∧ r < 1) ∧
        Lib.EffectivePIT.quadLOf (↥P₀.M'')
          (Lib.EffectivePIT.not_isSquare_neg_prime_mul (β := β₂) hd₀ hunram₀ (hβ₂_ndvd hd₀))
          (r : ℂ) = 0
  let E₁ : Finset ℕ := if h : P_exc₁ then {h.choose} else ∅
  let E₂ : Finset ℕ := if h : P_exc₂ then {h.choose} else ∅
  let bad : Finset ℕ := E₁ ∪ E₂ ∪ (NumberField.discr P₀.M'').natAbs.primeFactors
  have hbad_card : (bad.card : ℝ) ≤ B * Real.log (Q : ℝ) := by
    have hE₁ : E₁.card ≤ 1 := by dsimp only [E₁]; split_ifs <;> simp
    have hE₂ : E₂.card ≤ 1 := by dsimp only [E₂]; split_ifs <;> simp
    have hcard_nat : bad.card ≤ 2 + (NumberField.discr P₀.M'').natAbs.primeFactors.card := by
      calc bad.card
          ≤ (E₁ ∪ E₂).card + (NumberField.discr P₀.M'').natAbs.primeFactors.card :=
            Finset.card_union_le _ _
        _ ≤ E₁.card + E₂.card + (NumberField.discr P₀.M'').natAbs.primeFactors.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 2 + (NumberField.discr P₀.M'').natAbs.primeFactors.card := by omega
    have hcard_real : (bad.card : ℝ) ≤ B := by
      dsimp only [B]
      exact_mod_cast hcard_nat
    exact hcard_real.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlogQ_ge1)
  obtain ⟨d, hd_cand, hd_not_bad, hfam⟩ := hgood x Q hx_X₁ le_rfl le_rfl bad hbad_card
  obtain ⟨hd_prime, hd4, hd_le_Q⟩ := New.General.mod_four_of_mem_candidates P₀.four_dvd_q₀ ha4 hd_cand
  obtain ⟨hd_lo, hd_hi⟩ := New.General.half_le_of_mem_candidates hd_cand
  have hd_mod : d ≡ a [MOD P₀.q₀] := (New.General.mem_candidates.mp hd_cand).2.2
  have hq₀_dvd : P₀.q₀ ∣ 2 * (d + 1) ∧ ¬ P₀.q₀ ∣ d + 1 :=
    (New.General.modEq_half_sub_one_iff P₀.four_dvd_q₀ d).mp hd_mod
  have hd_mod8 : d % 8 = 7 := by
    have h2d : 16 ∣ 2 * (d + 1) := P₀.sixteen_dvd_q₀.trans hq₀_dvd.1
    omega
  have hd_odd : Odd d := hd_prime.odd_of_ne_two (by omega)
  have hd_not_dvd_q₀ : ¬ d ∣ P₀.q₀ := by
    intro hdvd
    have hcop : d.Coprime P₀.q₀ := by
      rw [Nat.Coprime, Nat.ModEq.gcd_eq hd_mod]
      exact ha_cop
    have h1 : d ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hdvd
    exact hd_prime.not_dvd_one h1
  have hd_not_E₁ : d ∉ E₁ := fun h ↦ hd_not_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hd_not_E₂ : d ∉ E₂ := fun h ↦ hd_not_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hd_not_pf : d ∉ (NumberField.discr P₀.M'').natAbs.primeFactors :=
    fun h ↦ hd_not_bad (Finset.mem_union_right _ h)
  have hunram : ¬ (d : ℤ) ∣ NumberField.discr P₀.M'' := fun hdvd ↦ hd_not_pf <|
    Nat.mem_primeFactors.mpr ⟨hd_prime, Int.natCast_dvd.mp hdvd,
      Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero P₀.M'')⟩
  have hQ_info := hfam 0
  have hM_info := hfam 1
  simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one] at hQ_info hM_info
  have hrpow_mono : (x : ℝ) ^ (-(1 / 2 : ℝ) + η') ≤ (x : ℝ) ^ (-(1 / 2 : ℝ) + η) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left η (1 / 2)])
  have hrpow_le1 : (x : ℝ) ^ (-(1 / 2 : ℝ) + η') ≤ 1 := by
    calc (x : ℝ) ^ (-(1 / 2 : ℝ) + η')
        ≤ (x : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_right η (1 / 2)])
      _ = 1 := Real.rpow_zero _
  let _ : Fact d.Prime := ⟨hd_prime⟩
  have hcs_le : |New.chowlaSelbergConst d| ≤ 8 * Real.log x :=
    abs_chowlaSelbergConst_le_eight_mul_log hd_mod8 hx8 (hQ_info.1.trans hrpow_le1)
  -- Discharge real-zero exclusion for `β = 1` and `β₂ = fixedRootO` via `atMostOne_exceptional_prime_twist_explicit`.
  have hno_real₁ : ∀ r : ℝ, 1 - c₁ / Real.log (Q : ℝ) ≤ r → r < 1 →
      Lib.EffectivePIT.quadLOf (↥P₀.M'')
        (Lib.EffectivePIT.not_isSquare_neg_prime_one (↥P₀.M'') hd_prime hunram) (r : ℂ) ≠ 0 := by
    intro r hr_lo hr_hi hz
    by_cases hex : P_exc₁
    · obtain ⟨hd₀_cand, hd₀_p, hunram₀, r₀, hr₀, hz₀⟩ := hex.choose_spec
      obtain ⟨-, hd₀_4, hd₀_le⟩ := New.General.mod_four_of_mem_candidates P₀.four_dvd_q₀ ha4 hd₀_cand
      have heq : d = hex.choose :=
        Lib.EffectivePIT.atMostOne_exceptional_prime_twist_explicit (↥P₀.M'') one_ne_zero hQ_ge3
          hd_prime (by omega) (by exact_mod_cast hd_le_Q) hunram
          (by simp only [map_one, Int.natAbs_one]; exact hd_prime.not_dvd_one)
          hd₀_p (by omega) (by exact_mod_cast hd₀_le) hunram₀
          (by simp only [map_one, Int.natAbs_one]; exact hd₀_p.not_dvd_one)
          ⟨hr_lo, hr_hi⟩ hr₀ hz hz₀
      apply hd_not_E₁
      dsimp only [E₁]
      rw [dite_eq_left hex]
      exact Finset.mem_singleton.mpr heq
    · exact hex ⟨d, hd_cand, hd_prime, hunram, r, ⟨hr_lo, hr_hi⟩, hz⟩
  have hno_real₂ : ∀ r : ℝ, 1 - c₂ / Real.log (Q : ℝ) ≤ r → r < 1 →
      Lib.EffectivePIT.quadLOf (↥P₀.M'')
        (Lib.EffectivePIT.not_isSquare_neg_prime_mul (β := β₂) hd_prime hunram
          (hβ₂_ndvd hd_prime))
        (r : ℂ) ≠ 0 := by
    intro r hr_lo hr_hi hz
    by_cases hex : P_exc₂
    · obtain ⟨hd₀_cand, hd₀_p, hunram₀, r₀, hr₀, hz₀⟩ := hex.choose_spec
      obtain ⟨-, hd₀_4, hd₀_le⟩ := New.General.mod_four_of_mem_candidates P₀.four_dvd_q₀ ha4 hd₀_cand
      have heq : d = hex.choose :=
        Lib.EffectivePIT.atMostOne_exceptional_prime_twist_explicit (↥P₀.M'') hβ₂_ne hQ_ge3
          hd_prime (by omega) (by exact_mod_cast hd_le_Q) hunram (hβ₂_ndvd hd_prime)
          hd₀_p (by omega) (by exact_mod_cast hd₀_le) hunram₀ (hβ₂_ndvd hd₀_p)
          ⟨hr_lo, hr_hi⟩ hr₀ hz hz₀
      apply hd_not_E₂
      dsimp only [E₂]
      rw [dite_eq_left hex]
      exact Finset.mem_singleton.mpr heq
    · exact hex ⟨d, hd_cand, hd_prime, hunram, r, ⟨hr_lo, hr_hi⟩, hz⟩
  have hdisj : P₀.M'' ⊓ New.General.cycloField_ℂ (2 * P₀.q₀ * d) ≤ P₀.F₀ :=
    P₀.M''_inf_cycloField_ℂ_le
      (mul_ne_zero (mul_ne_zero two_ne_zero P₀.q₀_ne_zero) hd_prime.ne_zero)
      ((dvd_mul_left P₀.q₀ 2).trans (dvd_mul_right (2 * P₀.q₀) d))
  have hzf_logX :
      ∀ z : ℂ, ‖z - 1‖ ≤ P₀.zeroFreeConst / (4 * Real.log x) →
        New.General.regularLHecke (New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0 ∧
        New.General.regularLHecke
          (New.General.SplitPrimeCount.fixedQuadraticHecke (↥P₀.M'') P₀.q₀ *
            New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0 := by
    intro z hz
    rw [← hlogQ_eq] at hz
    have hlogQ_pos : 0 < Real.log (Q : ℝ) := by linarith
    have hz₁ : ‖z - 1‖ ≤ c₁ / Real.log (Q : ℝ) :=
      hz.trans (div_le_div_of_nonneg_right (min_le_left c₁ c₂) hlogQ_pos.le)
    have hz₂ : ‖z - 1‖ ≤ c₂ / Real.log (Q : ℝ) :=
      hz.trans (div_le_div_of_nonneg_right (min_le_right c₁ c₂) hlogQ_pos.le)
    exact ⟨New.General.SplitPrimeCount.regularLHecke_chiKHecke_ne_zero_of_noRealZero P₀.M''
        P₀.two_dvd_q₀ P₀.F₀_le_M'' hQ_ge3 hd4 hd_hi hd_not_dvd_q₀ hunram hdisj hno_real₁ z hz₁,
      New.General.SplitPrimeCount.regularLHecke_fixedQuadratic_mul_chiKHecke_ne_zero_of_noRealZero P₀.M''
        P₀.two_dvd_q₀ P₀.F₀_le_M'' hQ_ge3 hd4 hd_hi hd_not_dvd_q₀ hunram hdisj hno_real₂ z hz₂⟩
  have hzf_Q_lev :
      ∀ (s : ℕ) (z : ℂ),
        ‖z - 1‖ ≤ P₀.zeroFreeConst / Real.log (((d * P₀.q₀ ^ (s + 6)) ^ 2 : ℕ) : ℝ) →
        New.General.regularLHecke (New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0 ∧
        New.General.regularLHecke
          (New.General.SplitPrimeCount.fixedQuadraticHecke (↥P₀.M'') P₀.q₀ *
            New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0 := by
    intro s z hz
    have hQ_le_Qlev : (Q : ℝ) ≤ (((d * P₀.q₀ ^ (s + 6)) ^ 2 : ℕ) : ℝ) := by
      have h4_le_Q : (4 : ℝ) ≤ Q := by
        rw [hQ_eq]
        have h84 : (8 : ℝ) ^ 4 ≤ (x : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hx8 4
        linarith [show (4 : ℝ) ≤ (8 : ℝ) ^ 4 by norm_num]
      have hQ_le_d2 : (Q : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hsq : ((Q : ℝ) / 2) ^ 2 ≤ (d : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hd_lo 2
        nlinarith
      have hq₀_pow : (1 : ℝ) ≤ (P₀.q₀ : ℝ) ^ (s + 6) :=
        one_le_pow₀ (by exact_mod_cast NeZero.one_le (n := P₀.q₀))
      have hd_le_prod : (d : ℝ) ≤ (d : ℝ) * (P₀.q₀ : ℝ) ^ (s + 6) :=
        le_mul_of_one_le_right (Nat.cast_nonneg d) hq₀_pow
      calc (Q : ℝ) ≤ (d : ℝ) ^ 2 := hQ_le_d2
        _ ≤ ((d : ℝ) * (P₀.q₀ : ℝ) ^ (s + 6)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_prod 2
        _ = (((d * P₀.q₀ ^ (s + 6)) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    have hlog_le : 4 * Real.log (x : ℝ) ≤ Real.log (((d * P₀.q₀ ^ (s + 6)) ^ 2 : ℕ) : ℝ) := by
      rw [← hlogQ_eq]
      exact Real.log_le_log (by linarith) hQ_le_Qlev
    have h4log_pos : 0 < 4 * Real.log (x : ℝ) := by linarith
    exact hzf_logX z (hz.trans
      (div_le_div_of_nonneg_left P₀.zeroFreeConst_pos.le h4log_pos hlog_le))
  refine ⟨{
    d := d
    d_prime := hd_prime
    d_mod_eight := hd_mod8
    d_ge := by rwa [← hQ_eq]
    d_le := by rwa [← hQ_eq]
    q₀_dvd_and_not_dvd := hq₀_dvd
    unram_M'' := hunram
    not_dvd_q₀ := hd_not_dvd_q₀
    abs_chowlaSelbergConst_le := hcs_le
    twistRem_rat_x_le := hQ_info.1.trans hrpow_mono
    twistRem_M''_x_le := hM_info.1.trans hrpow_mono
    twistRem_rat_far_le := fun y hy ↦ hQ_info.2.1 y (by rwa [hlogQ_eq])
    twistRem_M''_far_le := fun y hy ↦ hM_info.2.1 y (by rwa [hlogQ_eq])
    regularLHecke_ne_zero_logX := hzf_logX
    regularLHecke_ne_zero_Q_lev := hzf_Q_lev
  }⟩

end New.General
