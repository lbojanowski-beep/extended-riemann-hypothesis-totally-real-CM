module

public import New.Reduction.Data.SplitPrimes
public import New.Reduction.SplitPrimeCount.Classification
public import New.Reduction.SplitPrimeCount.LowerBound
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import Lib.Analytic.Primes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Inversion
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.NumberField.Ideal.LogNorm

/-!
# Dyadic split-prime count `L-a3` via Perron–Riesz contour integration

This file proves the effective dyadic-window count `(12)` (`L-a3`) of primes `p ∈ (Y, 2Y]` that
split completely in `K / ℚ` and satisfy `p ≡ 1 [MOD Q]`, without using fixed-field
Siegel–Walfisz:

* `New.General.SplitPrimeCount.kerBaseChangeCard`: the cardinality of `ξ mod Q` whose base-change to
  `K` is trivial (`≥ 1`).
* `New.General.SplitPrimeCount.rieszSum_splitResidueClass_dyadic_lower`: deterministic discrete
  difference lower bound on `∑_{Y < n ≤ 2Y} splitResidueClass K Q n` from four first Riesz sums
  at `2Y`, `7Y/4`, `5Y/4`, `Y` (canceling both `H(1)` and non-logarithmic `κ * x` terms).
* `New.General.SplitPrimeCount.rieszSum_splitResidueClass_approx`: Perron–Riesz U-shaped contour shift
  from `σ₂ = 1 + 1 / log Y` to `σ₁ = 1 - 1 / l^25` at height `T = exp(l / 2)`.
* `New.General.SplitPrimeCount.card_splitCompletely_modEq_one_dyadic_ge_of_logDeriv_bound`: explicit
  (non-asymptotic) prime count lower bound under the `logDeriv` region bound.
* `New.General.SplitPrimeCount.eventually_card_splitCompletely_modEq_one_dyadic_ge_of_zeroFree`:
  uniform `Q ≤ (Real.log Y) ^ A₀` dyadic prime count using `L-a2`
  (`exists_norm_logDeriv_entireLHecke_le_of_zeroFree`).
-/

@[expose] public section

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric NumberField IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum GroundTheory.Global ArithmeticFunction DirichletCharacter
  LSeries TauCeti
open scoped NumberField Topology BigOperators Real Classical

namespace New.General.SplitPrimeCount

/-! ### Section 1: Dirichlet series & Euler correction for `splitResidueClass` -/

/-- Number of Dirichlet characters mod `Q` whose base-change to `K` is trivial. -/
def kerBaseChangeCard (K : Type) [Field K] [NumberField K] (Q : ℕ) [NeZero Q] : ℕ :=
  (Finset.univ.filter fun χ : DirichletCharacter ℂ Q ↦
    New.General.alpogeDirichletBaseChange K χ = 1).card

lemma one_le_kerBaseChangeCard (K : Type) [Field K] [NumberField K] (Q : ℕ) [NeZero Q] :
    1 ≤ kerBaseChangeCard K Q := by
  have h1 : (1 : DirichletCharacter ℂ Q) ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ Q ↦ New.General.alpogeDirichletBaseChange K χ = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, New.General.alpogeDirichletBaseChange_one K⟩
  exact Finset.one_le_card.mpr ⟨1, h1⟩

lemma kerBaseChangeCard_le_totient (K : Type) [Field K] [NumberField K] (Q : ℕ) [NeZero Q] :
    kerBaseChangeCard K Q ≤ Q.totient := by
  calc kerBaseChangeCard K Q ≤ (Finset.univ : Finset (DirichletCharacter ℂ Q)).card :=
        Finset.card_filter_le _ _
    _ = Fintype.card (DirichletCharacter ℂ Q) := rfl
    _ = Nat.card (DirichletCharacter ℂ Q) := (Nat.card_eq_fintype_card).symm
    _ = Q.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q

/-- Finite set of height-one primes of `𝓞 K` dividing `Q`. -/
def primesDividingNat (K : Type) [Field K] [NumberField K] (Q : ℕ) [NeZero Q] :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  have hQ_ne : Ideal.span {(Q : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast NeZero.ne Q
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K)
    (Ideal.absNorm (Ideal.span {(Q : 𝓞 K)}))).preimage
      HeightOneSpectrum.asIdeal_injective.injOn |>.subset
      (t := {v : HeightOneSpectrum (𝓞 K) | (Q : 𝓞 K) ∈ v.asIdeal}) fun v hv ↦
        Nat.le_of_dvd (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hQ_ne))
          (map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hv))).toFinset

lemma mem_primesDividingNat {K : Type} [Field K] [NumberField K] {Q : ℕ} [NeZero Q]
    {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesDividingNat K Q ↔ (Q : 𝓞 K) ∈ v.asIdeal := by
  simp [primesDividingNat]

private lemma one_lt_absNorm_asIdeal {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := (Ideal.absNorm_eq_one_iff).not.mpr v.isPrime.ne_top
  omega

/-- Local Euler correction term at a prime `v ∣ Q`:
`E(ψ, v, s) = log (N v) * (ψ(v) * (N v)^(-s)) / (1 - ψ(v) * (N v)^(-s))`. -/
def eulerCorrectionTerm {K : Type} [Field K] [NumberField K]
    (ψ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) *
    (ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) /
    (1 - ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

lemma norm_eulerCorrectionTerm_le {K : Type} [Field K] [NumberField K]
    (ψ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖eulerCorrectionTerm ψ v s‖ ≤ 4 * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hv2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast one_lt_absNorm_asIdeal v
  have hv_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_nonneg (by linarith)
  set w : ℂ := ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have hw_le : ‖w‖ ≤ (3 / 4 : ℝ) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, neg_re]
    have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos two_pos hv2 (by norm_num)
    have h2sq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      norm_num
    have h2le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 :=
      (sq_le_sq₀ (Real.rpow_nonneg two_pos.le _) (by norm_num)).mp h2sq
    calc ‖ψ.coeff v.asIdeal‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
        ≤ 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul (ψ.norm_coeff_le _) hpow
          (Real.rpow_nonneg hv_pos.le _) zero_le_one
      _ ≤ 3 / 4 := by linarith
  have hden_ge : (1 / 4 : ℝ) ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  rw [eulerCorrectionTerm, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog_nn]
  calc Real.log (Ideal.absNorm v.asIdeal : ℝ) * ‖w‖ / ‖1 - w‖
      ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) * 1 / (1 / 4) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hw_le.trans (by norm_num)) hlog_nn)
          (by norm_num) hden_ge
    _ = 4 * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by ring

/-- Sum of `‖eulerCorrectionTerm ψ v s‖` over `v ∣ Q` is at most `4 * [K : ℚ] * Real.log Q`. -/
lemma sum_norm_eulerCorrectionTerm_le {K : Type} [Field K] [NumberField K] (Q : ℕ) [NeZero Q]
    (ψ : HeckeCharacter K) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ∑ v ∈ primesDividingNat K Q, ‖eulerCorrectionTerm ψ v s‖ ≤
      4 * (Module.finrank ℚ K : ℝ) * Real.log Q := by
  have hQ_ne : Ideal.span {(Q : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast NeZero.ne Q
  have hlog : ∑ v ∈ primesDividingNat K Q, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * Real.log Q := by
    have h1 := TauCeti.sum_log_absNorm_le_log_absNorm hQ_ne (primesDividingNat K Q) fun v hv ↦
      Ideal.dvd_span_singleton.mpr (mem_primesDividingNat.mp hv)
    have hnorm : Ideal.absNorm (Ideal.span {(Q : 𝓞 K)}) = Q ^ Module.finrank ℚ K := by
      rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast,
        NumberField.RingOfIntegers.rank K]
    rw [hnorm, Nat.cast_pow, Real.log_pow] at h1
    exact h1
  calc ∑ v ∈ primesDividingNat K Q, ‖eulerCorrectionTerm ψ v s‖
      ≤ ∑ v ∈ primesDividingNat K Q, 4 * Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ norm_eulerCorrectionTerm_le ψ v hs
    _ = 4 * ∑ v ∈ primesDividingNat K Q, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * ((Module.finrank ℚ K : ℝ) * Real.log Q) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = 4 * (Module.finrank ℚ K : ℝ) * Real.log Q := by ring

lemma analyticAt_eulerCorrectionTerm {K : Type} [Field K] [NumberField K]
    (ψ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (eulerCorrectionTerm ψ v) s := by
  have hv2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast one_lt_absNorm_asIdeal v
  have hv_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith
  have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) s := by
    have heq : (fun z : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) =
        fun z ↦ Complex.exp (Complex.log (Ideal.absNorm v.asIdeal : ℂ) * (-z)) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv_pos.ne')]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id.neg).cexp
  have hden_ne : 1 - ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    have hlt : ‖ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, neg_re]
      calc ‖ψ.coeff v.asIdeal‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (ψ.norm_coeff_le _) (Real.rpow_nonneg hv_pos.le _)
        _ < 1 := by
            rw [one_mul]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact (IsUnit.one_sub_of_norm_lt_one hlt).ne_zero
  exact (analyticAt_const.mul (analyticAt_const.mul hcpow_an)).div
    (analyticAt_const.sub (analyticAt_const.mul hcpow_an)) hden_ne

private lemma LSeriesHasSum_dirichlet_mul_idealVonMangoldt {K : Type} [Field K] [NumberField K]
    {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (fun n : ℕ ↦ χ n *
        ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
          New.Tower.idealVonMangoldt K I : ℝ) : ℂ))
      s
      ((if New.General.alpogeDirichletBaseChange K χ = 1 then (1 : ℂ) else 0) / (s - 1) -
        logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s -
        ∑ v ∈ primesDividingNat K Q,
          eulerCorrectionTerm (New.General.alpogeDirichletBaseChange K χ) v s) := by
  set ψ := New.General.alpogeDirichletBaseChange K χ
  have hψ : New.General.IsFiniteOrderHecke ψ := New.General.isFiniteOrderHecke_alpogeDirichletBaseChange K χ
  have hmain := New.General.LSeriesHasSum_hecke_mul_idealVonMangoldt hψ hs
  let g_v (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
    if h : ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n then
      ψ.coeff (v.asIdeal ^ h.choose) * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)
    else 0
  have hgv_hasSum (v : HeightOneSpectrum (𝓞 K)) :
      LSeriesHasSum (g_v v) s (eulerCorrectionTerm ψ v s) := by
    have hv_gt : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_asIdeal v
    have hv_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast (zero_lt_one.trans hv_gt)
    have hcoeff_pow (r : ℕ) : ψ.coeff (v.asIdeal ^ r) = ψ.coeff v.asIdeal ^ r := by
      induction r with
      | zero => simp [Ideal.one_eq_top]
      | succ r ih => rw [pow_succ, pow_succ, ψ.coeff_mul, ih]
    set w : ℂ := ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, neg_re]
      calc ‖ψ.coeff v.asIdeal‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (ψ.norm_coeff_le _) (Real.rpow_nonneg hv_pos.le _)
        _ < 1 := by
            rw [one_mul]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hv_gt) (by linarith)
    have hgeom : HasSum (fun r : ℕ ↦ (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * w ^ (r + 1))
        (eulerCorrectionTerm ψ v s) := by
      have h1 : HasSum (fun r : ℕ ↦ w ^ r) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw_lt
      have h2 := (h1.mul_left w).mul_left (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)
      rw [show (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * (w * (1 - w)⁻¹) =
          eulerCorrectionTerm ψ v s by rw [eulerCorrectionTerm, div_eq_mul_inv]; ring] at h2
      exact h2.congr_fun fun r ↦ by rw [pow_succ']
    let emb : ℕ → ℕ := fun r ↦ Ideal.absNorm v.asIdeal ^ (r + 1)
    have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦
      Nat.succ.inj (Nat.pow_right_injective hv_gt h)
    refine (Function.Injective.hasSum_iff hemb_inj ?_).mp (hgeom.congr_fun fun r ↦ ?_)
    · intro n hn
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [LSeries.term_of_ne_zero h0]
        have hnot : ¬ ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n := by
          rintro ⟨r, hr, rfl⟩
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
          exact hn ⟨r', rfl⟩
        simp [g_v, hnot]
    · have hex : ∃ r' : ℕ, 0 < r' ∧ Ideal.absNorm v.asIdeal ^ r' = emb r :=
        ⟨r + 1, Nat.succ_pos r, rfl⟩
      have hch : hex.choose = r + 1 := Nat.pow_right_injective hv_gt hex.choose_spec.2
      have hemb_ne : emb r ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hv_gt).ne'
      change LSeries.term (g_v v) s (emb r) = _
      rw [LSeries.term_of_ne_zero hemb_ne]
      simp only [g_v, dite_eq_left hex]
      rw [hch, hcoeff_pow]
      simp only [emb, Nat.cast_pow, div_eq_mul_inv, ← Complex.cpow_neg, w, mul_pow]
      have hpow_cpow (m : ℕ) : ((Ideal.absNorm v.asIdeal : ℂ) ^ m) ^ (-s) =
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ m := by
        induction m with
        | zero => simp
        | succ m' ih =>
          rw [pow_succ, pow_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
            Complex.ofReal_mul_cpow (pow_nonneg hv_pos.le m'), Complex.ofReal_pow,
            Complex.ofReal_natCast, ih]
      rw [hpow_cpow (r + 1)]; ring
  have hsum_corr := LSeriesHasSum.sum fun v (_ : v ∈ primesDividingNat K Q) ↦ hgv_hasSum v
  have hdiff := hmain.sub hsum_corr
  refine hdiff.congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    congr 1
    symm
    simp only [Pi.sub_apply, Finset.sum_apply]
    change New.General.heckeVonMangoldtCoeff ψ n - ∑ v ∈ primesDividingNat K Q, g_v v n =
      χ n * ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
        New.Tower.idealVonMangoldt K I : ℝ) : ℂ)
    have hfinN : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Fintype.ofFinite _
    have hfinN' : {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).subset fun _ h ↦ h.2
    have hsum_eq_finset :
        ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
          New.Tower.idealVonMangoldt K I : ℝ) : ℂ) =
        ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (New.Tower.idealVonMangoldt K I.1 : ℂ) := by
      rw [show (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), New.Tower.idealVonMangoldt K I) =
          ∑ᶠ I ∈ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}, New.Tower.idealVonMangoldt K I from rfl,
        finsum_mem_eq_finite_toFinset_sum _ hfinN', Complex.ofReal_sum]
      let e : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ≃ hfinN'.toFinset :=
        { toFun := fun I ↦ ⟨I.1, hfinN'.mem_toFinset.mpr
            ⟨fun h0 ↦ hn (by rw [← I.2, h0, Ideal.absNorm_bot]), I.2⟩⟩
          invFun := fun I ↦ ⟨I.1, (hfinN'.mem_toFinset.mp I.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact ((Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).trans (Finset.sum_coe_sort _ _)).symm
    rw [New.General.heckeVonMangoldtCoeff, tsum_fintype, hsum_eq_finset, Finset.mul_sum]
    by_cases hcop : Nat.Coprime n Q
    · have hgv0 : ∀ v ∈ primesDividingNat K Q, g_v v n = 0 := by
        intro v hv
        refine dite_eq_right ?_
        rintro ⟨r, hr, hrn⟩
        have hQ_mem : (Q : 𝓞 K) ∈ v.asIdeal := mem_primesDividingNat.mp hv
        have hdvd_Q : Ideal.absNorm v.asIdeal ∣ Q ^ Module.finrank ℚ K := by
          have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hQ_mem)
          rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow,
            Int.natAbs_natCast, NumberField.RingOfIntegers.rank K] at h1
          exact h1
        have hdvd_n : Ideal.absNorm v.asIdeal ∣ n := hrn ▸ dvd_pow_self _ hr.ne'
        have hgcd : Ideal.absNorm v.asIdeal ∣ Nat.gcd n (Q ^ Module.finrank ℚ K) :=
          Nat.dvd_gcd hdvd_n hdvd_Q
        rw [hcop.pow_right (Module.finrank ℚ K), Nat.dvd_one] at hgcd
        exact (one_lt_absNorm_asIdeal v).ne' hgcd
      rw [Finset.sum_eq_zero hgv0, sub_zero]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hΛ : New.Tower.idealVonMangoldt K I.1 = 0
      · simp [hΛ]
      · have hIpow : ∃ (P : Ideal (𝓞 K)) (r : ℕ), P.IsMaximal ∧ 0 < r ∧ I.1 = P ^ r := by
          by_contra hnot
          exact hΛ (by unfold New.Tower.idealVonMangoldt; exact dite_eq_right hnot)
        obtain ⟨P, r, hP, hr, hIeq⟩ := hIpow
        let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, New.Tower.isMaximal_ne_bot K hP⟩
        have hv_not : (Q : 𝓞 K) ∉ v.asIdeal := by
          intro hmem
          have hdvd_Q : Ideal.absNorm v.asIdeal ∣ Q ^ Module.finrank ℚ K := by
            have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hmem)
            rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow,
              Int.natAbs_natCast, NumberField.RingOfIntegers.rank K] at h1
            exact h1
          have hdvd_n : Ideal.absNorm v.asIdeal ∣ n := by
            rw [← I.2, hIeq, map_pow]
            exact dvd_pow_self _ hr.ne'
          have hgcd : Ideal.absNorm v.asIdeal ∣ Nat.gcd n (Q ^ Module.finrank ℚ K) :=
            Nat.dvd_gcd hdvd_n hdvd_Q
          rw [hcop.pow_right (Module.finrank ℚ K), Nat.dvd_one] at hgcd
          exact (one_lt_absNorm_asIdeal v).ne' hgcd
        have hcoeff_pow (m : ℕ) : ψ.coeff (v.asIdeal ^ m) = ψ.coeff v.asIdeal ^ m := by
          induction m with
          | zero => simp [Ideal.one_eq_top]
          | succ m ih => rw [pow_succ, pow_succ, ψ.coeff_mul, ih]
        have hψI : ψ.coeff I.1 = χ n := by
          rw [hIeq, show P = v.asIdeal from rfl, hcoeff_pow r,
            New.General.coeff_alpogeDirichletBaseChange_of_not_dvd K χ hv_not, ← map_pow,
            ← Nat.cast_pow, ← map_pow Ideal.absNorm, show v.asIdeal ^ r = I.1 from hIeq.symm, I.2]
        rw [hψI]
    · have hχ0 : χ n = 0 := by
        rw [MulChar.map_nonunit]
        rwa [ZMod.isUnit_iff_coprime]
      rw [hχ0]
      simp only [zero_mul, Finset.sum_const_zero, sub_eq_zero]
      let S := (primesDividingNat K Q).filter fun v ↦ ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n
      have hRHS_eq : ∑ v ∈ primesDividingNat K Q, g_v v n = ∑ v ∈ S, g_v v n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n <;> simp [g_v, h]
      rw [hRHS_eq]
      let toI : S → {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := fun v ↦
        let h := (Finset.mem_filter.mp v.2).2
        ⟨v.1.asIdeal ^ h.choose, by rw [map_pow]; exact h.choose_spec.2⟩
      have htoI_inj : Function.Injective toI := by
        rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have heqI : v₁.asIdeal ^ h1.choose = v₂.asIdeal ^ h2.choose := congrArg Subtype.val hEq
        have hdvd : v₁.asIdeal ∣ v₂.asIdeal ^ h2.choose :=
          heqI ▸ dvd_pow_self _ h1.choose_spec.1.ne'
        exact Subtype.ext (GroundTheory.Global.heightOneSpectrum_eq_of_dvd_pow hdvd)
      rw [← Finset.sum_coe_sort S (fun v ↦ g_v v n)]
      have hterm_eq : ∀ v : S,
          ψ.coeff (toI v).1 * (New.Tower.idealVonMangoldt K (toI v).1 : ℂ) = g_v v.1 n := by
        rintro ⟨v, hv⟩
        have h := (Finset.mem_filter.mp hv).2
        simp only [toI, g_v, dite_eq_left h]
        rw [New.Tower.idealVonMangoldt_prime_pow K v.isMaximal h.choose_spec.1]
      have hsub_eq : ∑ I ∈ (Finset.univ : Finset S).image toI,
          ψ.coeff I.1 * (New.Tower.idealVonMangoldt K I.1 : ℂ) =
          ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          ψ.coeff I.1 * (New.Tower.idealVonMangoldt K I.1 : ℂ) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun I _ hnot ↦ ?_
        by_cases hΛ : New.Tower.idealVonMangoldt K I.1 = 0
        · simp [hΛ]
        · exfalso
          have hIpow : ∃ (P : Ideal (𝓞 K)) (r : ℕ), P.IsMaximal ∧ 0 < r ∧ I.1 = P ^ r := by
            by_contra hnotp
            exact hΛ (by unfold New.Tower.idealVonMangoldt; exact dite_eq_right hnotp)
          obtain ⟨P, r, hP, hr, hIeq⟩ := hIpow
          let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, New.Tower.isMaximal_ne_bot K hP⟩
          have hv_memQ : (Q : 𝓞 K) ∈ v.asIdeal := by
            have hunder_prime : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
            have hunder_ne : v.asIdeal.under ℤ ≠ ⊥ := by
              intro hbot
              have hne : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
              have hmem : (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal.under ℤ := by
                change algebraMap ℤ (𝓞 K) (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal
                simpa using Ideal.absNorm_mem v.asIdeal
              rw [hbot, Ideal.mem_bot] at hmem
              exact hne (Int.natCast_eq_zero.mp hmem)
            obtain ⟨p_int, hp_span⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
            change v.asIdeal.under ℤ = Ideal.span {p_int} at hp_span
            have hp_int_prime : Prime p_int := by
              have hne : p_int ≠ 0 := fun h0 ↦ hunder_ne (by rw [hp_span, h0, Ideal.span_singleton_zero])
              exact (Ideal.span_singleton_prime hne).mp (hp_span ▸ hunder_prime)
            let p := p_int.natAbs
            have hp_prime : p.Prime := Int.prime_iff_natAbs_prime.mp hp_int_prime
            have hlo : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
              rw [hp_span]
              exact (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs p_int)).symm⟩
            have hNv : Ideal.absNorm v.asIdeal = p ^ v.asIdeal.inertiaDeg ℤ :=
              (Ideal.pow_inertiaDeg p v.asIdeal).symm
            have hn_pow : n = p ^ (v.asIdeal.inertiaDeg ℤ * r) := by
              rw [← I.2, hIeq, map_pow, show P = v.asIdeal from rfl, hNv, ← pow_mul]
            have hp_dvd_Q : p ∣ Q := by
              by_contra hndvd
              have hcop_p : Nat.Coprime p Q := (hp_prime.coprime_iff_not_dvd).mpr hndvd
              exact hcop (hn_pow ▸ hcop_p.pow_left _)
            obtain ⟨m', hm'⟩ := hp_dvd_Q
            have hp_in_v : (p : 𝓞 K) ∈ v.asIdeal := by
              have h1 : (p : ℤ) ∈ v.asIdeal.under ℤ := by
                rw [← hlo.over]; exact Ideal.subset_span rfl
              change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ v.asIdeal at h1
              simpa using h1
            rw [hm', Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ hp_in_v
          have hv_ex : ∃ r' : ℕ, 0 < r' ∧ Ideal.absNorm v.asIdeal ^ r' = n :=
            ⟨r, hr, by rw [← map_pow, show v.asIdeal ^ r = I.1 from hIeq.symm, I.2]⟩
          have hv_S : v ∈ S := Finset.mem_filter.mpr ⟨mem_primesDividingNat.mpr hv_memQ, hv_ex⟩
          have hch_eq : hv_ex.choose = r :=
            Nat.pow_right_injective (one_lt_absNorm_asIdeal v)
              (hv_ex.choose_spec.2.trans (by rw [← I.2, hIeq, map_pow]))
          have htoI_eq : toI ⟨v, hv_S⟩ = I := by
            apply Subtype.ext
            change v.asIdeal ^ hv_ex.choose = I.1
            rw [hch_eq]; exact hIeq.symm
          exact hnot (Finset.mem_image.mpr ⟨⟨v, hv_S⟩, Finset.mem_univ _, htoI_eq⟩)
      rw [← hsub_eq, Finset.sum_image (fun a _ b _ h ↦ htoI_inj h)]
      exact Finset.sum_congr rfl fun v _ ↦ hterm_eq v

/-- The holomorphic part of `splitDirichletCont K Q s` after subtracting the simple pole at `1`. -/
def splitHolomorphicPart (K : Type) [Field K] [NumberField K] (Q : ℕ) [NeZero Q] (s : ℂ) : ℂ :=
  -(∑ χ : DirichletCharacter ℂ Q,
      (logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s +
        ∑ v ∈ primesDividingNat K Q,
          eulerCorrectionTerm (New.General.alpogeDirichletBaseChange K χ) v s)) /
    ((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))

/-- Meromorphic continuation of `LSeries (fun n ↦ (splitResidueClass K Q n : ℂ)) s`. -/
def splitDirichletCont (K : Type) [Field K] [NumberField K] (Q : ℕ) [NeZero Q] (s : ℂ) : ℂ :=
  ((kerBaseChangeCard K Q : ℂ) / ((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))) / (s - 1) +
    splitHolomorphicPart K Q s

lemma hasSum_splitResidueClass {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ)) s
      (splitDirichletCont K Q s) := by
  have hcoeff : (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ)) =
      (((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))⁻¹) •
        ∑ χ : DirichletCharacter ℂ Q, fun n : ℕ ↦
          χ n * ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
            New.Tower.idealVonMangoldt K I : ℝ) : ℂ) := by
    ext n
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.sum_mul]
    have horth : ∑ χ : DirichletCharacter ℂ Q, χ n =
        if (n : ZMod Q) = 1 then (Q.totient : ℂ) else 0 :=
      DirichletCharacter.sum_characters_eq ℂ (n : ZMod Q)
    rw [horth, New.General.splitResidueClass]
    split_ifs with h
    · push_cast
      have hq_ne : (Q.totient : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
      have hd_ne : (Module.finrank ℚ K : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      field_simp [hq_ne, hd_ne]
    · simp
  have hval : splitDirichletCont K Q s =
      (((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))⁻¹) *
        ∑ χ : DirichletCharacter ℂ Q,
          ((if New.General.alpogeDirichletBaseChange K χ = 1 then (1 : ℂ) else 0) / (s - 1) -
            logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s -
            ∑ v ∈ primesDividingNat K Q,
              eulerCorrectionTerm (New.General.alpogeDirichletBaseChange K χ) v s) := by
    have hs_ne : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h0 ↦ by simp [h0] at hs)
    have hq_ne : (Q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
    have hd_ne : (Module.finrank ℚ K : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hsum_ite : (∑ χ : DirichletCharacter ℂ Q,
        (if New.General.alpogeDirichletBaseChange K χ = 1 then (1 : ℂ) else 0)) =
        (kerBaseChangeCard K Q : ℂ) := by
      rw [kerBaseChangeCard, Finset.sum_boole]
    simp only [splitDirichletCont, splitHolomorphicPart, Finset.sum_sub_distrib, ← Finset.sum_div,
      hsum_ite, Finset.sum_add_distrib]
    field_simp [hs_ne, hq_ne, hd_ne]
    ring
  rw [hcoeff, hval]
  exact (LSeriesHasSum.sum fun χ _ ↦ LSeriesHasSum_dirichlet_mul_idealVonMangoldt χ hs).smul _

lemma norm_splitHolomorphicPart_le {K : Type} [Field K] [NumberField K] (Q : ℕ) [NeZero Q]
    {s : ℂ} {L_bound : ℝ} (hs_re : 1 / 2 ≤ s.re)
    (hL : ∀ χ : DirichletCharacter ℂ Q,
      ‖logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s‖ ≤ L_bound) :
    ‖splitHolomorphicPart K Q s‖ ≤ L_bound + 4 * Real.log Q := by
  have hq_pos : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q))
  have hd_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hd_ge1 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hL_nn : 0 ≤ L_bound := (norm_nonneg _).trans (hL 1)
  unfold splitHolomorphicPart
  rw [norm_div, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    div_le_iff₀ (mul_pos hq_pos hd_pos)]
  calc ‖∑ χ : DirichletCharacter ℂ Q,
          (logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s +
            ∑ v ∈ primesDividingNat K Q,
              eulerCorrectionTerm (New.General.alpogeDirichletBaseChange K χ) v s)‖
      ≤ ∑ χ : DirichletCharacter ℂ Q,
          ‖logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s +
            ∑ v ∈ primesDividingNat K Q,
              eulerCorrectionTerm (New.General.alpogeDirichletBaseChange K χ) v s‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : DirichletCharacter ℂ Q,
          (L_bound + 4 * (Module.finrank ℚ K : ℝ) * Real.log Q) := by
        refine Finset.sum_le_sum fun χ _ ↦ ?_
        exact (norm_add_le _ _).trans (add_le_add (hL χ)
          ((norm_sum_le _ _).trans (sum_norm_eulerCorrectionTerm_le Q _ hs_re)))
    _ = Q.totient * (L_bound + 4 * (Module.finrank ℚ K : ℝ) * Real.log Q) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q, nsmul_eq_mul]
    _ ≤ Q.totient * (Module.finrank ℚ K * (L_bound + 4 * Real.log Q)) := by
        have hmul : L_bound + 4 * (Module.finrank ℚ K : ℝ) * Real.log Q ≤
            Module.finrank ℚ K * (L_bound + 4 * Real.log Q) := by
          nlinarith
        exact mul_le_mul_of_nonneg_left hmul hq_pos.le
    _ = (L_bound + 4 * Real.log Q) * (Q.totient * Module.finrank ℚ K) := by ring

lemma norm_splitDirichletCont_on_vertical_le {K : Type} [Field K] [NumberField K] (Q : ℕ) [NeZero Q]
    {σ y : ℝ} (hσ : 1 < σ) :
    ‖splitDirichletCont K Q ((σ : ℂ) + y * I)‖ ≤ (splitDirichletCont K Q (σ : ℂ)).re := by
  have h1 : LSeriesHasSum (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ)) ((σ : ℂ) + y * I)
      (splitDirichletCont K Q ((σ : ℂ) + y * I)) :=
    hasSum_splitResidueClass Q (by simpa using hσ)
  have h2 : LSeriesHasSum (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ)) (σ : ℂ)
      (splitDirichletCont K Q (σ : ℂ)) :=
    hasSum_splitResidueClass Q (by simpa using hσ)
  have h2_re : HasSum (fun n : ℕ ↦ (LSeries.term
      (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ)) (σ : ℂ) n).re)
      (splitDirichletCont K Q (σ : ℂ)).re := Complex.hasSum_re h2
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖LSeries.term
      (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ)) ((σ : ℂ) + y * I) n‖) :=
    h1.summable.norm
  calc ‖splitDirichletCont K Q ((σ : ℂ) + y * I)‖
      = ‖∑' n : ℕ, LSeries.term (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ))
          ((σ : ℂ) + y * I) n‖ := by rw [h1.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ))
          ((σ : ℂ) + y * I) n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' n : ℕ, (LSeries.term (fun n : ℕ ↦ (New.General.splitResidueClass K Q n : ℂ))
          (σ : ℂ) n).re := by
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n = 0
        · simp [hn]
        · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (New.General.splitResidueClass_nonneg K Q n),
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr
              (Nat.pos_of_ne_zero hn)), add_re, ofReal_re, mul_re, I_re, I_im, mul_zero,
            ofReal_im, mul_one, sub_zero, add_zero,
            show ((((n : ℕ) : ℝ) : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) by
              exact (Complex.ofReal_cpow (Nat.cast_nonneg n) σ).symm,
            Complex.div_ofReal_re, Complex.ofReal_re]
    _ = (splitDirichletCont K Q (σ : ℂ)).re := h2_re.tsum_eq

lemma analyticAt_splitHolomorphicPart {K : Type} [Field K] [NumberField K] (Q : ℕ) [NeZero Q]
    {s : ℂ} (hs : 1 / 2 < s.re)
    (hne : ∀ χ : DirichletCharacter ℂ Q,
      New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) s ≠ 0) :
    AnalyticAt ℂ (splitHolomorphicPart K Q) s := by
  unfold splitHolomorphicPart
  refine (Finset.analyticAt_fun_sum (f := fun (χ : DirichletCharacter ℂ Q) (z : ℂ) ↦
      logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) z +
        ∑ v ∈ primesDividingNat K Q,
          eulerCorrectionTerm (New.General.alpogeDirichletBaseChange K χ) v z)
    Finset.univ fun χ _ ↦ ?_).neg.div analyticAt_const
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos Q)).ne')
        (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'))
  have hψ := New.General.isFiniteOrderHecke_alpogeDirichletBaseChange K χ
  have hL_an := New.General.analyticAt_entireLHecke hψ s
  have hld : AnalyticAt ℂ
      (logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ))) s :=
    hL_an.deriv.div hL_an (hne χ)
  exact hld.add (Finset.analyticAt_fun_sum (f := fun v (z : ℂ) ↦
      eulerCorrectionTerm (New.General.alpogeDirichletBaseChange K χ) v z)
    (primesDividingNat K Q) fun v _ ↦ analyticAt_eulerCorrectionTerm _ v hs)

/-! ### Section 2: Discrete dyadic monotonicity difference for `rieszSum` -/

/-- Monotonicity discrete difference: for nonnegative `a = splitResidueClass K Q`,
`∑_{Y < n ≤ 2Y} a(n) ≥ 4 * ((R₁(2Y) - R₁(7Y/4)) - (R₁(5Y/4) - R₁(Y)))`. -/
lemma rieszSum_splitResidueClass_dyadic_lower {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {Y : ℝ} (hY : 0 < Y) :
    4 * ((TauCeti.rieszSum (fun n ↦ (New.General.splitResidueClass K Q n : ℂ)) (2 * Y)).re -
        (TauCeti.rieszSum (fun n ↦ (New.General.splitResidueClass K Q n : ℂ)) (7 / 4 * Y)).re -
        ((TauCeti.rieszSum (fun n ↦ (New.General.splitResidueClass K Q n : ℂ)) (5 / 4 * Y)).re -
        (TauCeti.rieszSum (fun n ↦ (New.General.splitResidueClass K Q n : ℂ)) Y).re)) ≤
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, New.General.splitResidueClass K Q n := by
  let aC : ℕ → ℂ := fun n ↦ (New.General.splitResidueClass K Q n : ℂ)
  let N := ⌊2 * Y⌋₊
  have hf1 : ⌊2 * Y⌋₊ ≤ N := le_rfl
  have hf2 : ⌊7 / 4 * Y⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have hf3 : ⌊5 / 4 * Y⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have hf4 : ⌊Y⌋₊ ≤ N := Nat.floor_mono (by linarith)
  have hsum_re (y : ℝ) (hy : ⌊y⌋₊ ≤ N) :
      (TauCeti.rieszSum aC y).re =
        ∑ n ∈ Finset.Icc 1 N, New.General.splitResidueClass K Q n * max (y / n - 1) 0 := by
    rw [TauCeti.rieszSum_eq_sum_max_of_floor_le aC hy, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [aC, Complex.ofReal_re]
  rw [hsum_re _ hf1, hsum_re _ hf2, hsum_re _ hf3, hsum_re _ hf4]
  have hcomb :
      (∑ n ∈ Finset.Icc 1 N, New.General.splitResidueClass K Q n * max (2 * Y / n - 1) 0 -
        ∑ n ∈ Finset.Icc 1 N, New.General.splitResidueClass K Q n * max (7 / 4 * Y / n - 1) 0) -
      (∑ n ∈ Finset.Icc 1 N, New.General.splitResidueClass K Q n * max (5 / 4 * Y / n - 1) 0 -
        ∑ n ∈ Finset.Icc 1 N, New.General.splitResidueClass K Q n * max (Y / n - 1) 0) =
      ∑ n ∈ Finset.Icc 1 N, New.General.splitResidueClass K Q n *
        ((max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
          (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
  rw [hcomb]
  have hsplit : Finset.Ioc ⌊Y⌋₊ N ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    exact ⟨by omega, hn.2⟩
  have hterm_le (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      New.General.splitResidueClass K Q n *
          ((max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
            (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0)) ≤
        if n ∈ Finset.Ioc ⌊Y⌋₊ N then (1 / 4 : ℝ) * New.General.splitResidueClass K Q n else 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have ha_nn : 0 ≤ New.General.splitResidueClass K Q n := New.General.splitResidueClass_nonneg K Q n
    by_cases hmem : n ∈ Finset.Ioc ⌊Y⌋₊ N
    · simp only [hmem, ↓reduceIte]
      have hmem1 : ⌊Y⌋₊ < n := (Finset.mem_Ioc.mp hmem).1
      have hYn : (Y : ℝ) < n := (Nat.floor_lt' (by omega)).mp hmem1
      have h_yn1 : max (Y / n - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr ((div_le_one hn_pos).mpr hYn.le))
      have h_diff27 : max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0 ≤ Y / (4 * n) := by
        by_cases h2 : 0 ≤ 2 * Y / n - 1
        · rw [max_eq_left h2]
          have hle := le_max_left (7 / 4 * Y / n - 1) 0
          calc 2 * Y / n - 1 - max (7 / 4 * Y / n - 1) 0
              ≤ 2 * Y / n - 1 - (7 / 4 * Y / n - 1) := by linarith
            _ = Y / (4 * n) := by field_simp; ring
        · push Not at h2
          rw [max_eq_right h2.le]
          have hpos : 0 ≤ max (7 / 4 * Y / n - 1) 0 := le_max_right _ _
          have hY4 : 0 ≤ Y / (4 * n) := by positivity
          linarith
      have h_w : (max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
          (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0) ≤ 1 / 4 := by
        rw [h_yn1, sub_zero]
        have h5 : 0 ≤ max (5 / 4 * Y / n - 1) 0 := le_max_right _ _
        have hYn_le : Y / (4 * n) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      calc New.General.splitResidueClass K Q n * _ ≤ New.General.splitResidueClass K Q n * (1 / 4) :=
            mul_le_mul_of_nonneg_left h_w ha_nn
        _ = (1 / 4) * New.General.splitResidueClass K Q n := by ring
    · simp only [hmem, ↓reduceIte]
      have hn_le : n ≤ ⌊Y⌋₊ := by
        have hn_N := (Finset.mem_Icc.mp hn).2
        simp only [Finset.mem_Ioc, not_and] at hmem
        exact le_of_not_gt fun hgt ↦ absurd hn_N (hmem hgt)
      have hn_le_Y : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp hn_le
      have h1 : 1 ≤ Y / n := (one_le_div hn_pos).mpr hn_le_Y
      have h2 : 1 ≤ 2 * Y / n := by linarith [show 2 * Y / n = 2 * (Y / n) by ring]
      have h7 : 1 ≤ 7 / 4 * Y / n := by linarith [show 7 / 4 * Y / n = 7 / 4 * (Y / n) by ring]
      have h5 : 1 ≤ 5 / 4 * Y / n := by linarith [show 5 / 4 * Y / n = 5 / 4 * (Y / n) by ring]
      rw [max_eq_left (sub_nonneg.mpr h2), max_eq_left (sub_nonneg.mpr h7),
        max_eq_left (sub_nonneg.mpr h5), max_eq_left (sub_nonneg.mpr h1)]
      have heq0 : (2 * Y / n - 1 - (7 / 4 * Y / n - 1)) - (5 / 4 * Y / n - 1 - (Y / n - 1)) = 0 := by
        field_simp; ring
      rw [heq0, mul_zero]
  have hsum_le :
      ∑ n ∈ Finset.Icc 1 N, New.General.splitResidueClass K Q n *
          ((max (2 * Y / n - 1) 0 - max (7 / 4 * Y / n - 1) 0) -
            (max (5 / 4 * Y / n - 1) 0 - max (Y / n - 1) 0)) ≤
        (1 / 4 : ℝ) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, New.General.splitResidueClass K Q n := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N,
            (if n ∈ Finset.Ioc ⌊Y⌋₊ N then (1 / 4 : ℝ) * New.General.splitResidueClass K Q n else 0) :=
          Finset.sum_le_sum hterm_le
      _ = ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, (1 / 4 : ℝ) * New.General.splitResidueClass K Q n := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsplit]
      _ = (1 / 4 : ℝ) * ∑ n ∈ Finset.Ioc ⌊Y⌋₊ N, New.General.splitResidueClass K Q n := by
          rw [Finset.mul_sum]
  linarith

/-- Numerical lower bound for the dyadic logarithmic difference:
`1 / 4 ≤ 4 * (2 * log 2 - (7/4) * log(7/4) - (5/4) * log(5/4)) = log(2^32 / (7^7 * 5^5))`. -/
lemma log_dyadic_diff_ge :
    (1 / 4 : ℝ) ≤ 4 * (2 * Real.log 2 - 7 / 4 * Real.log (7 / 4) - 5 / 4 * Real.log (5 / 4)) := by
  have hlog74 : Real.log (7 / 4) = Real.log 7 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog54 : Real.log (5 / 4) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hid : 4 * (2 * Real.log 2 - 7 / 4 * Real.log (7 / 4) - 5 / 4 * Real.log (5 / 4)) =
      Real.log ((2 : ℝ) ^ 32 / ((7 : ℝ) ^ 7 * (5 : ℝ) ^ 5)) := by
    rw [hlog74, hlog54, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num; ring
  rw [hid]
  have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ 32 / ((7 : ℝ) ^ 7 * (5 : ℝ) ^ 5) := by norm_num
  calc (1 / 4 : ℝ) = 1 - (4 / 3 : ℝ)⁻¹ := by norm_num
    _ ≤ Real.log (4 / 3) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ Real.log ((2 : ℝ) ^ 32 / ((7 : ℝ) ^ 7 * (5 : ℝ) ^ 5)) :=
        Real.log_le_log (by norm_num) h43

/-! ### Section 3: Perron–Riesz contour shift and explicit remainder bound -/

/-- Exact residue at `s = 1` of `splitDirichletCont K Q s * (x ^ s / (s * (s - 1)))`. -/
lemma residue_splitDirichletCont_mul_perron {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {x : ℝ} (hx : 0 < x)
    (hne : ∀ χ : DirichletCharacter ℂ Q,
      New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) 1 ≠ 0) :
    TauCeti.Contour.residue
        (fun s ↦ splitDirichletCont K Q s * ((x : ℂ) ^ s / (s * (s - 1)))) 1 =
      ((kerBaseChangeCard K Q : ℂ) / ((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))) *
        (x : ℂ) * ((Real.log x : ℂ) - 1) + splitHolomorphicPart K Q 1 * (x : ℂ) := by
  let κC : ℂ := (kerBaseChangeCard K Q : ℂ) / ((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))
  let h_x (s : ℂ) : ℂ := (x : ℂ) ^ s / s
  let g₁ (s : ℂ) : ℂ := κC * h_x s
  let g₂ (s : ℂ) : ℂ := splitHolomorphicPart K Q s * h_x s
  have hxC_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hcpow_an : AnalyticAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ s) 1 := by
    have heq : (fun s : ℂ ↦ (x : ℂ) ^ s) = fun s ↦ Complex.exp (Complex.log (x : ℂ) * s) := by
      ext s; rw [Complex.cpow_def_of_ne_zero hxC_ne]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have hhx_an : AnalyticAt ℂ h_x 1 := hcpow_an.div analyticAt_id one_ne_zero
  have hg₁_an : AnalyticAt ℂ g₁ 1 := analyticAt_const.mul hhx_an
  have hg₂_an : AnalyticAt ℂ g₂ 1 :=
    (analyticAt_splitHolomorphicPart Q (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re) hne).mul hhx_an
  have hnhds : (fun s ↦ splitDirichletCont K Q s * ((x : ℂ) ^ s / (s * (s - 1)))) =ᶠ[𝓝[≠] 1]
      fun s ↦ g₁ s / (s - 1) ^ (1 + 1) + g₂ s / (s - 1) ^ (0 + 1) := by
    have hs0 : {s : ℂ | s ≠ 0} ∈ 𝓝 (1 : ℂ) := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nhdsWithin_le_nhds hs0, self_mem_nhdsWithin] with s hs0 (hs1 : s ≠ 1)
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    dsimp only [splitDirichletCont, g₁, g₂, h_x, κC]
    rw [show 1 + 1 = 2 by rfl, pow_two, pow_one]
    field_simp [hs0, hs1_ne]
  have hmer₁ : MeromorphicAt (fun s ↦ g₁ s / (s - 1) ^ (1 + 1)) 1 :=
    hg₁_an.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow 2).meromorphicAt
  have hmer₂ : MeromorphicAt (fun s ↦ g₂ s / (s - 1) ^ (0 + 1)) 1 :=
    hg₂_an.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow 1).meromorphicAt
  rw [TauCeti.Contour.residue_congr_nhdsNE hnhds]
  change TauCeti.Contour.residue
    ((fun s ↦ g₁ s / (s - 1) ^ (1 + 1)) + fun s ↦ g₂ s / (s - 1) ^ (0 + 1)) 1 = _
  rw [TauCeti.Contour.residue_add hmer₁ hmer₂,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg₁_an 1,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg₂_an 0]
  have hd_x : HasDerivAt (fun s : ℂ ↦ (x : ℂ) ^ s) ((x : ℂ) * (Real.log x : ℂ)) 1 := by
    have hd := (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl hxC_ne)
    simpa [Complex.ofReal_log hx.le] using hd
  have hd_hx : HasDerivAt h_x ((x : ℂ) * ((Real.log x : ℂ) - 1)) 1 := by
    have hd := hd_x.fun_div (hasDerivAt_id (1 : ℂ)) one_ne_zero
    dsimp only [h_x]
    convert hd using 1
    · rfl
    · rw [Complex.cpow_one, id_eq]
      ring
  have hd_g₁ : HasDerivAt g₁ (κC * (x : ℂ) * ((Real.log x : ℂ) - 1)) 1 := by
    simpa [mul_assoc] using hd_hx.const_mul κC
  have hg₁_deriv : iteratedDeriv 1 g₁ 1 / (Nat.factorial 1 : ℂ) =
      κC * (x : ℂ) * ((Real.log x : ℂ) - 1) := by
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, hd_g₁.deriv]
  have hg₂_val : iteratedDeriv 0 g₂ 1 / (Nat.factorial 0 : ℂ) =
      splitHolomorphicPart K Q 1 * (x : ℂ) := by
    simp [g₂, h_x]
  rw [hg₁_deriv, hg₂_val]

/-- Integrand `splitDirichletCont K Q s * (x ^ s / (s * (s - 1)))` used in the Perron–Riesz
contour integral. -/
private noncomputable def perronSplitIntegrand (K : Type) [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] (x : ℝ) (s : ℂ) : ℂ :=
  splitDirichletCont K Q s * ((x : ℂ) ^ s / (s * (s - 1)))

private lemma analyticAt_perronSplitIntegrand {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {x σ₁ σ₂ T l : ℝ} (hx_pos : 0 < x) (hσ₁_ge : 3 / 4 ≤ σ₁)
    (hZFR : ∀ χ : DirichletCharacter ℂ Q, ∀ s : ℂ,
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) s ≠ 0 ∧
        ‖logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s‖ ≤ 2 * l ^ 25)
    (hrect : ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T, 1 - 1 / l ^ 25 ≤ s.re ∧ ‖s‖ ≤ Real.exp l) :
    ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T \ ({1} : Finset ℂ),
      AnalyticAt ℂ (perronSplitIntegrand K Q x) s := by
  intro s ⟨hs_rect, hs_ne1⟩
  obtain ⟨hs_re, hs_norm⟩ := hrect s hs_rect
  have hs_re2 : 1 / 2 < s.re := by linarith only [hσ₁_ge, hs_rect.1.1]
  have hne_s : ∀ χ : DirichletCharacter ℂ Q,
      New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) s ≠ 0 :=
    fun χ ↦ (hZFR χ s hs_re hs_norm).1
  have hs_ne1' : s ≠ 1 := by simpa using hs_ne1
  have hs_ne0 : s ≠ 0 := by rintro rfl; norm_num at hs_re2
  have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
  have hsplit_an : AnalyticAt ℂ (splitDirichletCont K Q) s := by
    have hpole : AnalyticAt ℂ
        (fun z ↦ ((kerBaseChangeCard K Q : ℂ) /
          ((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))) / (z - 1)) s :=
      analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs_ne1')
    exact hpole.add (analyticAt_splitHolomorphicPart Q hs_re2 hne_s)
  have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s := by
    have heq : (fun z : ℂ ↦ (x : ℂ) ^ z) = fun z ↦ Complex.exp (Complex.log (x : ℂ) * z) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hx_ne]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have hker_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z / (z * (z - 1))) s :=
    hcpow_an.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero hs_ne0 (sub_ne_zero.mpr hs_ne1'))
  exact hsplit_an.fun_mul hker_an

private lemma meromorphicAt_perronSplitIntegrand_one {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {x : ℝ} (hx_pos : 0 < x)
    (hne1 : ∀ χ : DirichletCharacter ℂ Q,
      New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) 1 ≠ 0) :
    MeromorphicAt (perronSplitIntegrand K Q x) 1 := by
  have hx_ne : (x : ℂ) ≠ 0 := by exact_mod_cast hx_pos.ne'
  have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) 1 := by
    have heq : (fun z : ℂ ↦ (x : ℂ) ^ z) = fun z ↦ Complex.exp (Complex.log (x : ℂ) * z) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hx_ne]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id).cexp
  have hsplit_mer : MeromorphicAt (splitDirichletCont K Q) 1 :=
    (analyticAt_const.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt).add
      (analyticAt_splitHolomorphicPart Q (by norm_num) hne1).meromorphicAt
  have hker_mer : MeromorphicAt (fun z : ℂ ↦ (x : ℂ) ^ z / (z * (z - 1))) 1 :=
    hcpow_an.meromorphicAt.div
      (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).meromorphicAt
  exact hsplit_mer.fun_mul hker_mer

private lemma rieszSum_rightTail_bound {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {Y l x σ₂ B : ℝ}
    (hx_pos : 0 < x) (hlogY_pos : 0 < Real.log Y) (h1_lt_σ₂ : 1 < σ₂)
    (hσ₂_def : σ₂ = 1 + 1 / Real.log Y)
    (hκ_le1 : (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ)) ≤ 1)
    (hB_nn : 0 ≤ B) (hholo_σ₂ : ‖splitHolomorphicPart K Q (σ₂ : ℂ)‖ ≤ B)
    (hx_σ₂ : x ^ σ₂ ≤ 9 * x)
    (hint : Integrable (fun y : ℝ ↦ perronSplitIntegrand K Q x (σ₂ + y * I))) :
    ‖∫ y in {y : ℝ | Real.exp (l / 2) < |y|}, perronSplitIntegrand K Q x (σ₂ + y * I)‖ ≤
      2 * (Real.log Y + B) * (9 * x) * Real.exp (-l / 2) := by
  let T : ℝ := Real.exp (l / 2)
  have hT_pos : 0 < T := Real.exp_pos (l / 2)
  let κ : ℝ := (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))
  have hdir_σ₂ : ∀ y : ℝ, ‖splitDirichletCont K Q (σ₂ + y * I)‖ ≤ Real.log Y + B := by
    intro y
    have h1 := norm_splitDirichletCont_on_vertical_le (K := K) Q h1_lt_σ₂ (y := y)
    have hhol : (splitHolomorphicPart K Q (σ₂ : ℂ)).re ≤ B :=
      (Complex.re_le_norm _).trans hholo_σ₂
    have hpole : ((κ : ℂ) / ((σ₂ : ℂ) - 1)).re ≤ Real.log Y := by
      have hid : (σ₂ : ℂ) - 1 = ((1 / Real.log Y : ℝ) : ℂ) := by
        rw [hσ₂_def]; push_cast; ring
      rw [hid, Complex.div_ofReal_re, Complex.ofReal_re, div_div_eq_mul_div, div_one]
      exact mul_le_of_le_one_left hlogY_pos.le hκ_le1
    have hre_split : (splitDirichletCont K Q (σ₂ : ℂ)).re =
        ((κ : ℂ) / ((σ₂ : ℂ) - 1)).re + (splitHolomorphicPart K Q (σ₂ : ℂ)).re := by
      simp [splitDirichletCont, κ]
    linarith only [h1, hhol, hpole, hre_split]
  have hset_eq : {y : ℝ | T < |y|} = Iio (-T) ∪ Ioi T := by
    ext y; simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]; tauto
  have hker_tail : ∀ y ∈ Iio (-T) ∪ Ioi T,
      ‖perronSplitIntegrand K Q x (σ₂ + y * I)‖ ≤ ((Real.log Y + B) * x ^ σ₂) * (y ^ 2)⁻¹ := by
    intro y hy
    have hy_abs : T < |y| := by
      rcases hy with h | h
      · rw [mem_Iio] at h; exact lt_abs.mpr (Or.inr (by linarith only [h]))
      · exact lt_abs.mpr (Or.inl h)
    have hy_ne : y ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hy_abs
      linarith only [hT_pos, hy_abs]
    have hker := TauCeti.norm_perronRieszKernel_le hx_pos.le σ₂ y
    have hker2 : ‖TauCeti.perronRieszKernel x σ₂ y‖ ≤ x ^ σ₂ * (y ^ 2)⁻¹ := by
      have hy2_le : y ^ 2 ≤ (min |σ₂| |σ₂ - 1|) ^ 2 + y ^ 2 := by
        linarith only [sq_nonneg (min |σ₂| |σ₂ - 1|)]
      calc ‖TauCeti.perronRieszKernel x σ₂ y‖
          ≤ x ^ σ₂ / ((min |σ₂| |σ₂ - 1|) ^ 2 + y ^ 2) := hker
        _ ≤ x ^ σ₂ / y ^ 2 := div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _)
              (sq_pos_of_ne_zero hy_ne) hy2_le
        _ = x ^ σ₂ * (y ^ 2)⁻¹ := div_eq_mul_inv _ _
    rw [show perronSplitIntegrand K Q x (σ₂ + y * I) = splitDirichletCont K Q (σ₂ + y * I) *
        TauCeti.perronRieszKernel x σ₂ y by
          unfold perronSplitIntegrand; rw [TauCeti.perronRieszKernel_def],
      norm_mul]
    calc ‖splitDirichletCont K Q (σ₂ + y * I)‖ * ‖TauCeti.perronRieszKernel x σ₂ y‖
        ≤ (Real.log Y + B) * (x ^ σ₂ * (y ^ 2)⁻¹) :=
          mul_le_mul (hdir_σ₂ y) hker2 (norm_nonneg _) (by positivity)
      _ = ((Real.log Y + B) * x ^ σ₂) * (y ^ 2)⁻¹ := by ring
  have hi1 : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT_pos).congr_fun
      (fun y hy ↦ by dsimp only; rw [Real.rpow_neg (hT_pos.trans hy).le, Real.rpow_two])
      measurableSet_Ioi
  have hi2 : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹) (Iio (-T)) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def, neg_sq, neg_preimage, neg_Iio] using hi1
  have hint_tail_dom : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹) (Iio (-T) ∪ Ioi T) := hi2.union hi1
  have hIoi_val : ∫ y in Ioi T, (y ^ 2)⁻¹ = Real.exp (-l / 2) := by
    have h1 : ∫ y in Ioi T, (y ^ 2)⁻¹ = ∫ y in Ioi T, y ^ (-2 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [Real.rpow_neg (hT_pos.trans hy).le, Real.rpow_two]
    rw [h1, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT_pos]
    norm_num [Real.rpow_neg_one]
    rw [← Real.exp_neg]
    congr 1; ring
  have hIio_val : ∫ y in Iio (-T), (y ^ 2)⁻¹ = Real.exp (-l / 2) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ ↦ (y ^ 2)⁻¹) (Ioi T)
    simpa [neg_preimage, neg_Ioi, neg_sq] using h.trans hIoi_val
  have h_union_val : ∫ y in Iio (-T) ∪ Ioi T, (y ^ 2)⁻¹ = 2 * Real.exp (-l / 2) := by
    have hdisj : Disjoint (Iio (-T)) (Ioi T) := Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ ↦ by
      rw [mem_Iio] at h1; rw [mem_Ioi] at h2; linarith only [h1, h2, hT_pos]
    rw [setIntegral_union hdisj measurableSet_Ioi hi2 hi1, hIio_val, hIoi_val]
    ring
  rw [hset_eq]
  calc ‖∫ y in Iio (-T) ∪ Ioi T, perronSplitIntegrand K Q x (σ₂ + y * I)‖
      ≤ ∫ y in Iio (-T) ∪ Ioi T, ‖perronSplitIntegrand K Q x (σ₂ + y * I)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ y in Iio (-T) ∪ Ioi T, ((Real.log Y + B) * x ^ σ₂) * (y ^ 2)⁻¹ :=
          setIntegral_mono_on hint.integrableOn.norm (hint_tail_dom.const_mul _)
            (measurableSet_Iio.union measurableSet_Ioi) hker_tail
    _ = ((Real.log Y + B) * x ^ σ₂) * ∫ y in Iio (-T) ∪ Ioi T, (y ^ 2)⁻¹ :=
          integral_const_mul _ _
    _ = ((Real.log Y + B) * x ^ σ₂) * (2 * Real.exp (-l / 2)) := by rw [h_union_val]
    _ ≤ ((Real.log Y + B) * (9 * x)) * (2 * Real.exp (-l / 2)) := by gcongr
    _ = 2 * (Real.log Y + B) * (9 * x) * Real.exp (-l / 2) := by ring

private lemma rieszSum_horizEdges_bound {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {x σ₁ σ₂ l B : ℝ}
    (hx_ge1 : 1 ≤ x) (hσ₁_le_σ₂ : σ₁ ≤ σ₂) (hlen : σ₂ - σ₁ ≤ 1)
    (hx_σ₂ : x ^ σ₂ ≤ 9 * x) (hT_ge2 : 2 ≤ Real.exp (l / 2))
    (hκ_ge0 : 0 ≤ (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ)))
    (hκ_le1 : (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ)) ≤ 1)
    (hB_nn : 0 ≤ B)
    (hholo_rect : ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-Real.exp (l / 2)) (Real.exp (l / 2)),
      ‖splitHolomorphicPart K Q s‖ ≤ B) :
    let T : ℝ := Real.exp (l / 2)
    ‖((∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r + T * I)) -
        (∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r - T * I))) / I‖ ≤
      2 * (1 + B) * (9 * x) * Real.exp (-l) := by
  intro T
  have hx_pos : 0 < x := by linarith only [hx_ge1]
  have hT_pos : 0 < T := Real.exp_pos (l / 2)
  let κ : ℝ := (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))
  have h_edge (t_sgn : ℝ) (ht : |t_sgn| = T) :
      ‖∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r + t_sgn * I)‖ ≤
        (1 + B) * (9 * x) * Real.exp (-l) := by
    have h_pt : ∀ r ∈ Icc σ₁ σ₂,
        ‖perronSplitIntegrand K Q x (r + t_sgn * I)‖ ≤ (1 + B) * (9 * x) * Real.exp (-l) := by
      intro r hr
      let s : ℂ := r + t_sgn * I
      have hs_rect : s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T :=
        Complex.mem_reProdIm.mpr ⟨by simpa [s] using hr,
          abs_le.mp (le_of_eq (by simpa [s] using ht))⟩
      have hs_norm_T : T ≤ ‖s‖ := by
        have := Complex.abs_im_le_norm s
        simpa [s, ht] using this
      have hs1_norm_T : T ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        simpa [s, ht] using this
      have hdir_le : ‖splitDirichletCont K Q s‖ ≤ 1 + B := by
        have hpole : ‖((κ : ℂ) / (s - 1))‖ ≤ 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ_ge0]
          calc κ / ‖s - 1‖ ≤ 1 / T := div_le_div₀ zero_le_one hκ_le1 hT_pos hs1_norm_T
            _ ≤ 1 := div_le_one_of_le₀ (by linarith only [hT_ge2]) hT_pos.le
        have hsplit_eq : splitDirichletCont K Q s =
            (κ : ℂ) / (s - 1) + splitHolomorphicPart K Q s := by
          simp [splitDirichletCont, κ]
        rw [hsplit_eq]
        exact (norm_add_le _ _).trans (add_le_add hpole (hholo_rect s hs_rect))
      have hcpow_le : ‖(x : ℂ) ^ s‖ ≤ 9 * x := by
        have hre_s : s.re = r := by simp [s]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hre_s]
        exact (Real.rpow_le_rpow_of_exponent_le hx_ge1 hr.2).trans hx_σ₂
      have hden_ge : T ^ 2 ≤ ‖s * (s - 1)‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul hs_norm_T hs1_norm_T hT_pos.le (norm_nonneg _)
      have hker_le : ‖(x : ℂ) ^ s / (s * (s - 1))‖ ≤ (9 * x) * Real.exp (-l) := by
        rw [norm_div]
        calc ‖(x : ℂ) ^ s‖ / ‖s * (s - 1)‖
            ≤ (9 * x) / T ^ 2 := div_le_div₀ (by positivity) hcpow_le (sq_pos_of_pos hT_pos) hden_ge
          _ = (9 * x) * Real.exp (-l) := by
              have hT2 : T ^ 2 = Real.exp l := by
                dsimp only [T]; rw [sq, ← Real.exp_add]; congr 1; ring
              rw [hT2, div_eq_mul_inv, Real.exp_neg]
      rw [show perronSplitIntegrand K Q x (r + t_sgn * I) =
          splitDirichletCont K Q s * ((x : ℂ) ^ s / (s * (s - 1))) by
            simp [perronSplitIntegrand, s],
        norm_mul]
      exact (mul_le_mul hdir_le hker_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    calc ‖∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r + t_sgn * I)‖
        ≤ ((1 + B) * (9 * x) * Real.exp (-l)) * |σ₂ - σ₁| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
            rw [Set.uIoc_of_le hσ₁_le_σ₂] at hr
            exact h_pt r (Ioc_subset_Icc_self hr)
      _ ≤ (1 + B) * (9 * x) * Real.exp (-l) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hσ₁_le_σ₂)]
          exact mul_le_of_le_one_right (by positivity) hlen
  rw [norm_div, Complex.norm_I, div_one]
  calc ‖(∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r + T * I)) -
          (∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r - T * I))‖
      ≤ ‖∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r + T * I)‖ +
          ‖∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r - T * I)‖ := norm_sub_le _ _
    _ = ‖∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r + T * I)‖ +
          ‖∫ r in σ₁..σ₂, perronSplitIntegrand K Q x (r + ((-T : ℝ) : ℂ) * I)‖ := by
        simp [sub_eq_add_neg, neg_mul]
    _ ≤ (1 + B) * (9 * x) * Real.exp (-l) + (1 + B) * (9 * x) * Real.exp (-l) :=
        add_le_add (h_edge T (abs_of_pos hT_pos)) (h_edge (-T) (by simp [abs_of_pos hT_pos]))
    _ = 2 * (1 + B) * (9 * x) * Real.exp (-l) := by ring

private lemma rieszSum_leftEdge_bound {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {Y l x σ₁ σ₂ B : ℝ}
    (hl_ge1 : 1 ≤ l) (hY_pos : 0 < Y) (hx_lo : Y ≤ x)
    (hσ₁_def : σ₁ = 1 - 1 / l ^ 25) (hσ₁_ge : 3 / 4 ≤ σ₁) (hσ₁_le_σ₂ : σ₁ ≤ σ₂)
    (hκ_ge0 : 0 ≤ (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ)))
    (hκ_le1 : (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ)) ≤ 1)
    (hB_nn : 0 ≤ B)
    (hholo_rect : ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-Real.exp (l / 2)) (Real.exp (l / 2)),
      ‖splitHolomorphicPart K Q s‖ ≤ B)
    (h_an_s : ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-Real.exp (l / 2)) (Real.exp (l / 2)) \ ({1} : Finset ℂ),
      AnalyticAt ℂ (perronSplitIntegrand K Q x) s) :
    let T : ℝ := Real.exp (l / 2)
    ‖∫ y in (-T)..T, perronSplitIntegrand K Q x (σ₁ + y * I)‖ ≤
      (8 / 3 : ℝ) * Real.pi * l ^ 25 * (l ^ 25 + B) * x * Real.exp (-Real.log Y / l ^ 25) := by
  intro T
  have hx_pos : 0 < x := hY_pos.trans_le hx_lo
  have hT_pos : 0 < T := Real.exp_pos (l / 2)
  have hl_pos : 0 < l := by linarith only [hl_ge1]
  have hl25_ge1 : 1 ≤ l ^ 25 := one_le_pow₀ hl_ge1
  let κ : ℝ := (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))
  let C₁ : ℝ := (8 / 3 : ℝ) * l ^ 25 * (l ^ 25 + B) * x * Real.exp (-Real.log Y / l ^ 25)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have h_pt : ∀ y ∈ Icc (-T) T, ‖perronSplitIntegrand K Q x (σ₁ + y * I)‖ ≤ C₁ * (1 + y ^ 2)⁻¹ := by
    intro y hy
    let s : ℂ := σ₁ + y * I
    have hs_rect : s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T :=
      Complex.mem_reProdIm.mpr ⟨⟨by simp [s], by simp [s, hσ₁_le_σ₂]⟩, by simpa [s] using hy⟩
    have hs_re : s.re = σ₁ := by simp [s]
    have hs1_re : (s - 1).re = -(1 / l ^ 25) := by
      dsimp only [s]
      rw [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, ofReal_im, mul_one,
        sub_zero, add_zero, one_re, hσ₁_def]
      ring
    have hs_ge_34 : 3 / 4 ≤ ‖s‖ :=
      (hσ₁_ge.trans (hs_re ▸ le_abs_self s.re)).trans (Complex.abs_re_le_norm s)
    have hs1_ge_l25 : 1 / l ^ 25 ≤ ‖s - 1‖ := by
      calc 1 / l ^ 25 = |(s - 1).re| := by rw [hs1_re, abs_neg, abs_of_pos (by positivity)]
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
    have hdir_le : ‖splitDirichletCont K Q s‖ ≤ l ^ 25 + B := by
      have hpole : ‖(κ : ℂ) / (s - 1)‖ ≤ l ^ 25 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ_ge0]
        calc κ / ‖s - 1‖ ≤ 1 / (1 / l ^ 25) :=
              div_le_div₀ zero_le_one hκ_le1 (by positivity) hs1_ge_l25
          _ = l ^ 25 := one_div_one_div _
      have hsplit_eq : splitDirichletCont K Q s =
          (κ : ℂ) / (s - 1) + splitHolomorphicPart K Q s := by
        simp [splitDirichletCont, κ]
      rw [hsplit_eq]
      exact (norm_add_le _ _).trans (add_le_add hpole (hholo_rect s hs_rect))
    have hx_σ₁ : ‖(x : ℂ) ^ s‖ ≤ x * Real.exp (-Real.log Y / l ^ 25) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re]
      have hpow : x ^ σ₁ = x * Real.exp (-Real.log x / l ^ 25) := by
        rw [hσ₁_def, sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos]
        congr 2; ring
      have hlog_le : -Real.log x / l ^ 25 ≤ -Real.log Y / l ^ 25 := by
        have hlog : Real.log Y ≤ Real.log x := Real.log_le_log hY_pos hx_lo
        exact div_le_div_of_nonneg_right (by linarith only [hlog]) (by positivity)
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_le) hx_pos.le
    have hden_le : (‖s‖ * ‖s - 1‖)⁻¹ ≤ (8 / 3 : ℝ) * l ^ 25 * (1 + y ^ 2)⁻¹ := by
      by_cases hy1 : |y| ≤ 1
      · have hy2 : y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one y).mpr hy1
        have h1y : 1 + y ^ 2 ≤ 2 := by linarith only [hy2]
        have hprod_ge : 3 / (4 * l ^ 25) ≤ ‖s‖ * ‖s - 1‖ := by
          calc 3 / (4 * l ^ 25) = (3 / 4) * (1 / l ^ 25) := by ring
            _ ≤ ‖s‖ * ‖s - 1‖ := mul_le_mul hs_ge_34 hs1_ge_l25 (by positivity) (norm_nonneg _)
        have hprod_pos : 0 < ‖s‖ * ‖s - 1‖ := lt_of_lt_of_le (by positivity) hprod_ge
        rw [← one_div, div_le_iff₀ hprod_pos]
        have h2inv : (1 / 2 : ℝ) ≤ (1 + y ^ 2)⁻¹ := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (by positivity) h1y
        have hprod_mul : (8 / 3 * l ^ 25 * (1 / 2)) * (3 / (4 * l ^ 25)) ≤
            (8 / 3 * l ^ 25 * (1 + y ^ 2)⁻¹) * (‖s‖ * ‖s - 1‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2inv (by positivity)) hprod_ge
            (by positivity) (by positivity)
        have hid1 : 8 / 3 * l ^ 25 * (1 / 2) * (3 / (4 * l ^ 25)) = 1 := by
          field_simp [hl_pos.ne']; norm_num
        linarith only [hprod_mul, hid1]
      · push Not at hy1
        have hy2_gt1 : 1 ≤ y ^ 2 := by nlinarith only [sq_abs y, hy1]
        have h1y : 1 + y ^ 2 ≤ 2 * y ^ 2 := by linarith only [hy2_gt1]
        have hy_im1 : |y| ≤ ‖s‖ := by
          have := Complex.abs_im_le_norm s
          simpa [s] using this
        have hy_im2 : |y| ≤ ‖s - 1‖ := by
          have := Complex.abs_im_le_norm (s - 1)
          simpa [s] using this
        have hy2_ge : y ^ 2 ≤ ‖s‖ * ‖s - 1‖ := by
          calc y ^ 2 = |y| * |y| := (sq_abs y).symm.trans (sq |y|)
            _ ≤ ‖s‖ * ‖s - 1‖ := mul_le_mul hy_im1 hy_im2 (abs_nonneg _) (norm_nonneg _)
        have hinv1 : (‖s‖ * ‖s - 1‖)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := by
          rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hy2_gt1, hy2_ge])]
          calc 1 = 2 * (1 + y ^ 2)⁻¹ * ((1 + y ^ 2) / 2) := by
                have : (1 + y ^ 2) ≠ 0 := by positivity
                field_simp [this]
            _ ≤ 2 * (1 + y ^ 2)⁻¹ * y ^ 2 :=
                mul_le_mul_of_nonneg_left (by linarith only [h1y]) (by positivity)
            _ ≤ 2 * (1 + y ^ 2)⁻¹ * (‖s‖ * ‖s - 1‖) :=
                mul_le_mul_of_nonneg_left hy2_ge (by positivity)
        refine hinv1.trans ?_
        have h83 : 2 ≤ (8 / 3 : ℝ) * l ^ 25 := by linarith only [hl25_ge1]
        exact mul_le_mul_of_nonneg_right h83 (by positivity)
    rw [show perronSplitIntegrand K Q x (σ₁ + y * I) =
        splitDirichletCont K Q s * ((x : ℂ) ^ s / (s * (s - 1))) by
          simp [perronSplitIntegrand, s],
      norm_mul, norm_div, norm_mul, div_eq_mul_inv]
    calc ‖splitDirichletCont K Q s‖ * (‖(x : ℂ) ^ s‖ * (‖s‖ * ‖s - 1‖)⁻¹)
        ≤ (l ^ 25 + B) * (x * Real.exp (-Real.log Y / l ^ 25) * ((8 / 3 : ℝ) * l ^ 25 * (1 + y ^ 2)⁻¹)) :=
          mul_le_mul hdir_le (mul_le_mul hx_σ₁ hden_le (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C₁ * (1 + y ^ 2)⁻¹ := by dsimp only [C₁]; ring
  have hcont : ContinuousOn (fun y : ℝ ↦ perronSplitIntegrand K Q x (σ₁ + y * I)) (Icc (-T) T) := by
    intro y hy
    have hmem : (σ₁ : ℂ) + y * I ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T \ ({1} : Finset ℂ) := by
      refine ⟨Complex.mem_reProdIm.mpr ⟨⟨by simp, by simp [hσ₁_le_σ₂]⟩, by simpa using hy⟩, ?_⟩
      intro h1
      simp only [Finset.mem_coe, Finset.mem_singleton] at h1
      have hre := congrArg Complex.re h1
      simp only [add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, ofReal_im, mul_one,
        sub_zero, add_zero, one_re] at hre
      have : σ₁ < 1 := by rw [hσ₁_def]; linarith only [show (0 : ℝ) < 1 / l ^ 25 by positivity]
      linarith only [hre, this]
    have hc_at := (h_an_s _ hmem).continuousAt
    have hcomp : ContinuousAt (fun y : ℝ ↦ (σ₁ : ℂ) + y * I) y :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    exact (ContinuousAt.comp (f := fun y : ℝ ↦ (σ₁ : ℂ) + y * I)
      (g := perronSplitIntegrand K Q x) hc_at hcomp).continuousWithinAt
  have hnegT_le : -T ≤ T := by linarith only [hT_pos]
  have hint_dom : IntervalIntegrable (fun y : ℝ ↦ C₁ * (1 + y ^ 2)⁻¹) volume (-T) T :=
    (integrable_inv_one_add_sq.const_mul C₁).intervalIntegrable
  have hint_f : IntervalIntegrable (fun y : ℝ ↦ ‖perronSplitIntegrand K Q x (σ₁ + y * I)‖) volume (-T) T :=
    (hcont.intervalIntegrable_of_Icc hnegT_le).norm
  calc ‖∫ y in (-T)..T, perronSplitIntegrand K Q x (σ₁ + y * I)‖
      ≤ ∫ y in (-T)..T, ‖perronSplitIntegrand K Q x (σ₁ + y * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hnegT_le
    _ ≤ ∫ y in (-T)..T, C₁ * (1 + y ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hnegT_le hint_f hint_dom fun y hy ↦ h_pt y hy
    _ = C₁ * ∫ y in (-T)..T, (1 + y ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
    _ ≤ C₁ * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hC₁_nn
        rw [intervalIntegral.integral_of_le hnegT_le]
        exact setIntegral_le_integral integrable_inv_one_add_sq (.of_forall fun y ↦ by positivity)
    _ = (8 / 3 : ℝ) * Real.pi * l ^ 25 * (l ^ 25 + B) * x * Real.exp (-Real.log Y / l ^ 25) := by
        rw [integral_univ_inv_one_add_sq]; dsimp only [C₁]; ring

/-- **Perron–Riesz contour approximation** for `rieszSum` of `splitResidueClass K Q` at `x ∈ [Y, 2Y]`. -/
theorem rieszSum_splitResidueClass_approx {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {Y l x : ℝ} (hl10 : 10 ^ 10 ≤ l) (hY100 : 100 ≤ Y)
    (hx_lo : Y ≤ x) (hx_hi : x ≤ 2 * Y)
    (hZFR : ∀ χ : DirichletCharacter ℂ Q, ∀ s : ℂ,
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) s ≠ 0 ∧
        ‖logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s‖ ≤ 2 * l ^ 25) :
    let κ : ℝ := (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))
    let B : ℝ := 2 * l ^ 25 + 4 * Real.log Q
    ‖TauCeti.rieszSum (fun n ↦ (New.General.splitResidueClass K Q n : ℂ)) x -
        (((κ : ℂ) * (x : ℂ) * ((Real.log x : ℂ) - 1)) +
          splitHolomorphicPart K Q 1 * (x : ℂ))‖ ≤
      (3 * (Real.log Y + B) * Real.exp (-l / 2) +
        (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + B) * Real.exp (-Real.log Y / l ^ 25) +
        3 * (1 + B) * Real.exp (-l)) * x := by
  intro κ B
  let aC : ℕ → ℂ := fun n ↦ (New.General.splitResidueClass K Q n : ℂ)
  have hl_ge1 : 1 ≤ l := by linarith only [hl10]
  have hl25_ge : (4 : ℝ) ≤ l ^ 25 := by
    have h1 : (4 : ℝ) ≤ l := by linarith only [hl10]
    exact h1.trans (le_self_pow₀ hl_ge1 (by norm_num : 25 ≠ 0))
  have hY_pos : 0 < Y := by linarith only [hY100]
  have hx_pos : 0 < x := by linarith only [hY_pos, hx_lo]
  have hlogY_4 : 4 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY_pos]
    have hexp4 : Real.exp 4 ≤ 3 ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 4
    linarith only [hexp4, hY100, show (3 : ℝ) ^ 4 = 81 by norm_num]
  have hlogY_pos : 0 < Real.log Y := by linarith only [hlogY_4]
  let σ₁ : ℝ := 1 - 1 / l ^ 25
  let σ₂ : ℝ := 1 + 1 / Real.log Y
  let T : ℝ := Real.exp (l / 2)
  have hσ₁_ge : (3 / 4 : ℝ) ≤ σ₁ := by
    have hinv : 1 / l ^ 25 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hl25_ge
    dsimp only [σ₁]; linarith only [hinv]
  have hσ₁_lt1 : σ₁ < 1 := by
    dsimp only [σ₁]; linarith only [show (0 : ℝ) < 1 / l ^ 25 by positivity]
  have h1_lt_σ₂ : 1 < σ₂ := by
    dsimp only [σ₂]; linarith only [one_div_pos.mpr hlogY_pos]
  have hσ₂_le2 : σ₂ ≤ 2 := by
    have hinv : 1 / Real.log Y ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hlogY_4
    dsimp only [σ₂]; linarith only [hinv]
  have hσ₁_le_σ₂ : σ₁ ≤ σ₂ := hσ₁_lt1.le.trans h1_lt_σ₂.le
  have hT_ge2 : 2 ≤ T := by
    have h_exp : l / 2 + 1 ≤ Real.exp (l / 2) := Real.add_one_le_exp (l / 2)
    dsimp only [T]; linarith only [h_exp, hl10]
  have hT_pos : 0 < T := Real.exp_pos (l / 2)
  have h2_T_le_exp : 2 + T ≤ Real.exp l := by
    calc 2 + T ≤ T + T := by linarith only [hT_ge2]
      _ = 2 * T := by ring
      _ ≤ T * T := mul_le_mul_of_nonneg_right hT_ge2 hT_pos.le
      _ = Real.exp l := by dsimp only [T]; rw [← Real.exp_add]; congr 1; ring
  have hnorm_rect : ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T,
      1 - 1 / l ^ 25 ≤ s.re ∧ ‖s‖ ≤ Real.exp l := fun s hs ↦ by
    obtain ⟨hs_re, hs_im⟩ := hs
    refine ⟨hs_re.1, ?_⟩
    have habs_re : |s.re| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [hσ₁_ge, hs_re.1], by linarith only [hσ₂_le2, hs_re.2]⟩
    have habs_im : |s.im| ≤ T := abs_le.mpr hs_im
    exact (Complex.norm_le_abs_re_add_abs_im s).trans (by linarith only [habs_re, habs_im, h2_T_le_exp])
  let f : ℂ → ℂ := perronSplitIntegrand K Q x
  have hf_eq_R (y : ℝ) :
      f (σ₂ + y * I) = LSeries aC ((σ₂ : ℂ) + y * I) * TauCeti.perronRieszKernel x σ₂ y := by
    have hls : LSeries aC ((σ₂ : ℂ) + y * I) = splitDirichletCont K Q ((σ₂ : ℂ) + y * I) :=
      (hasSum_splitResidueClass Q (by simpa using h1_lt_σ₂)).LSeries_eq
    unfold f perronSplitIntegrand
    rw [TauCeti.perronRieszKernel_def, hls]
  have hriesz : TauCeti.rieszSum aC x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, f (σ₂ + y * I) := by
    have hinv := TauCeti.inv_mul_integral_LSeries_mul_perronRieszKernel_eq_rieszSum
      (a := aC) hx_pos.le h1_lt_σ₂ (hasSum_splitResidueClass Q (by simpa using h1_lt_σ₂)).LSeriesSummable
    rw [← hinv]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hf_eq_R y).symm)
  have hint : Integrable (fun y : ℝ ↦ f (σ₂ + y * I)) := by
    have h0 := TauCeti.integrable_LSeries_mul_perronRieszKernel aC hx_pos.le
      (by linarith only [h1_lt_σ₂]) h1_lt_σ₂.ne'
    exact h0.congr (Filter.Eventually.of_forall fun y ↦ (hf_eq_R y).symm)
  have hP : ∀ p ∈ ({1} : Finset ℂ), p ∈ Ioo σ₁ σ₂ ×ℂ Ioo (-T) T := by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    simp only [Complex.mem_reProdIm, Set.mem_Ioo, Complex.one_re, Complex.one_im]
    exact ⟨⟨hσ₁_lt1, h1_lt_σ₂⟩, ⟨by linarith only [hT_pos], hT_pos⟩⟩
  have h_an_s := analyticAt_perronSplitIntegrand Q hx_pos hσ₁_ge hZFR hnorm_rect
  have hc : ContinuousOn f (Icc σ₁ σ₂ ×ℂ Icc (-T) T \ ({1} : Finset ℂ)) :=
    fun s hs ↦ (h_an_s s hs).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℂ f (Ioo σ₁ σ₂ ×ℂ Ioo (-T) T \ ({1} : Finset ℂ)) :=
    fun s hs ↦ (h_an_s s ⟨⟨Ioo_subset_Icc_self hs.1.1, Ioo_subset_Icc_self hs.1.2⟩,
      hs.2⟩).differentiableAt.differentiableWithinAt
  have hne1 : ∀ χ : DirichletCharacter ℂ Q,
      New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) 1 ≠ 0 :=
    fun χ ↦ (hZFR χ 1
      (by simp only [Complex.one_re]; linarith only [show (0 : ℝ) < 1 / l ^ 25 by positivity])
      (by rw [norm_one]; exact (Real.add_one_le_exp l).trans' (by linarith only [hl10]))).1
  have hmer : ∀ p ∈ ({1} : Finset ℂ), MeromorphicAt f p := by
    intro p hp
    rw [Finset.mem_singleton] at hp; subst hp
    exact meromorphicAt_perronSplitIntegrand_one Q hx_pos hne1
  have hshift := TauCeti.Contour.integral_vertical_eq_uShaped_symm_add_two_pi_mul_sum_residue
    hσ₁_le_σ₂ hT_pos.le hP hc hd hmer hint
  have hres := residue_splitDirichletCont_mul_perron Q hx_pos hne1
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi_pos.ne'
  have hres_eq : TauCeti.rieszSum aC x -
      (((κ : ℂ) * (x : ℂ) * ((Real.log x : ℂ) - 1)) + splitHolomorphicPart K Q 1 * (x : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ y in {y : ℝ | T < |y|}, f (σ₂ + y * I)) +
          (∫ y in (-T)..T, f (σ₁ + y * I)) +
          ((∫ r in σ₁..σ₂, f (r + T * I)) - (∫ r in σ₁..σ₂, f (r - T * I))) / I) := by
    rw [hriesz, hshift, Finset.sum_singleton,
      show TauCeti.Contour.residue f 1 = TauCeti.Contour.residue
        (fun s ↦ splitDirichletCont K Q s * ((x : ℂ) ^ s / (s * (s - 1)))) 1 from rfl,
      hres]
    dsimp only [κ]
    have hmul_sum : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (2 * (Real.pi : ℂ) * (((kerBaseChangeCard K Q : ℂ) /
          ((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))) * (x : ℂ) * ((Real.log x : ℂ) - 1) +
          splitHolomorphicPart K Q 1 * (x : ℂ))) =
        (((kerBaseChangeCard K Q : ℂ) / ((Q.totient : ℂ) * (Module.finrank ℚ K : ℂ))) *
          (x : ℂ) * ((Real.log x : ℂ) - 1) + splitHolomorphicPart K Q 1 * (x : ℂ)) := by
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
      rw [hcast, ← mul_assoc, inv_mul_cancel₀ (hcast ▸ hpi_ne), one_mul]
    rw [mul_add, hmul_sum]
    push_cast
    ring
  rw [hres_eq]
  have hκ_ge0 : 0 ≤ κ := by dsimp only [κ]; positivity
  have hκ_le1 : κ ≤ 1 := by
    dsimp only [κ]
    have hq_pos : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q))
    have hd_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    have hd_ge1 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have hk_le : (kerBaseChangeCard K Q : ℝ) ≤ Q.totient := by exact_mod_cast kerBaseChangeCard_le_totient K Q
    rw [div_le_one (mul_pos hq_pos hd_pos)]
    nlinarith only [hk_le, hd_ge1, hq_pos]
  have hx_ge1 : 1 ≤ x := by linarith only [hY100, hx_lo]
  have hB_nn : 0 ≤ B := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
    have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    dsimp only [B]; positivity
  have hholo_rect : ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T, ‖splitHolomorphicPart K Q s‖ ≤ B := fun s hs ↦ by
    obtain ⟨hs_re, hs_norm⟩ := hnorm_rect s hs
    exact norm_splitHolomorphicPart_le Q (by linarith only [hσ₁_ge, hs.1.1])
      fun χ ↦ (hZFR χ s hs_re hs_norm).2
  have hx_σ₂ : x ^ σ₂ ≤ 9 * x := by
    have hpow : x ^ σ₂ = x * Real.exp (Real.log x / Real.log Y) := by
      have hid : σ₂ = 1 + 1 / Real.log Y := rfl
      rw [hid, Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos, mul_one_div]
    have hlog_le : Real.log x / Real.log Y ≤ 2 := by
      rw [div_le_iff₀ hlogY_pos]
      have h2Y_le : x ≤ Y ^ 2 := by nlinarith only [hY100, hx_hi]
      calc Real.log x ≤ Real.log (Y ^ 2) := Real.log_le_log hx_pos h2Y_le
        _ = 2 * Real.log Y := by rw [Real.log_pow]; norm_num
    have hexp2 : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      linarith only [pow_le_pow_left₀ (Real.exp_pos 1).le h3 2, show (3 : ℝ) ^ 2 = 9 by norm_num]
    calc x ^ σ₂ = x * Real.exp (Real.log x / Real.log Y) := hpow
      _ ≤ x * Real.exp 2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_le) hx_pos.le
      _ ≤ x * 9 := mul_le_mul_of_nonneg_left hexp2 hx_pos.le
      _ = 9 * x := by ring
  have hσ₂_mem : (σ₂ : ℂ) ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T :=
    Complex.mem_reProdIm.mpr
      ⟨by simp only [Complex.ofReal_re, mem_Icc]; exact ⟨hσ₁_le_σ₂, le_rfl⟩,
       by simp only [Complex.ofReal_im, mem_Icc]; exact ⟨by linarith only [hT_pos], hT_pos.le⟩⟩
  have h_right_tail := rieszSum_rightTail_bound (l := l) Q hx_pos hlogY_pos h1_lt_σ₂ rfl hκ_le1 hB_nn
    (hholo_rect (σ₂ : ℂ) hσ₂_mem) hx_σ₂ hint
  have h_horiz := rieszSum_horizEdges_bound Q hx_ge1 hσ₁_le_σ₂
    (by dsimp only [σ₁, σ₂]; linarith only [hl25_ge, hlogY_4,
      one_div_le_one_div_of_le (by norm_num) hl25_ge,
      one_div_le_one_div_of_le (by norm_num) hlogY_4])
    hx_σ₂ hT_ge2 hκ_ge0 hκ_le1 hB_nn hholo_rect
  have h_left := rieszSum_leftEdge_bound Q hl_ge1 hY_pos hx_lo rfl hσ₁_ge hσ₁_le_σ₂
    hκ_ge0 hκ_le1 hB_nn hholo_rect h_an_s
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi_pos]
  have hinv_pi : Real.pi⁻¹ ≤ 1 / 3 :=
    (inv_anti₀ (by norm_num) Real.pi_gt_three.le).trans_eq (one_div _).symm
  have hterm1 : (2 * Real.pi)⁻¹ * (2 * (Real.log Y + B) * (9 * x) * Real.exp (-l / 2)) ≤
      3 * (Real.log Y + B) * Real.exp (-l / 2) * x := by
    calc (2 * Real.pi)⁻¹ * (2 * (Real.log Y + B) * (9 * x) * Real.exp (-l / 2))
        = Real.pi⁻¹ * ((Real.log Y + B) * (9 * x) * Real.exp (-l / 2)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (1 / 3) * ((Real.log Y + B) * (9 * x) * Real.exp (-l / 2)) := by gcongr
      _ = 3 * (Real.log Y + B) * Real.exp (-l / 2) * x := by ring
  have hterm2 : (2 * Real.pi)⁻¹ *
      ((8 / 3 : ℝ) * Real.pi * l ^ 25 * (l ^ 25 + B) * x * Real.exp (-Real.log Y / l ^ 25)) =
      (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + B) * Real.exp (-Real.log Y / l ^ 25) * x := by
    field_simp [Real.pi_ne_zero]; ring
  have hterm3 : (2 * Real.pi)⁻¹ * (2 * (1 + B) * (9 * x) * Real.exp (-l)) ≤
      3 * (1 + B) * Real.exp (-l) * x := by
    calc (2 * Real.pi)⁻¹ * (2 * (1 + B) * (9 * x) * Real.exp (-l))
        = Real.pi⁻¹ * ((1 + B) * (9 * x) * Real.exp (-l)) := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (1 / 3) * ((1 + B) * (9 * x) * Real.exp (-l)) := by gcongr
      _ = 3 * (1 + B) * Real.exp (-l) * x := by ring
  calc (2 * Real.pi)⁻¹ * ‖(∫ y in {y : ℝ | T < |y|}, f (σ₂ + y * I)) +
          (∫ y in (-T)..T, f (σ₁ + y * I)) +
          ((∫ r in σ₁..σ₂, f (r + T * I)) - (∫ r in σ₁..σ₂, f (r - T * I))) / I‖
      ≤ (2 * Real.pi)⁻¹ * (‖∫ y in {y : ℝ | T < |y|}, f (σ₂ + y * I)‖ +
          ‖∫ y in (-T)..T, f (σ₁ + y * I)‖ +
          ‖((∫ r in σ₁..σ₂, f (r + T * I)) - (∫ r in σ₁..σ₂, f (r - T * I))) / I‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * Real.pi)⁻¹ * (2 * (Real.log Y + B) * (9 * x) * Real.exp (-l / 2) +
          (8 / 3 : ℝ) * Real.pi * l ^ 25 * (l ^ 25 + B) * x * Real.exp (-Real.log Y / l ^ 25) +
          2 * (1 + B) * (9 * x) * Real.exp (-l)) := by
        gcongr
    _ = (2 * Real.pi)⁻¹ * (2 * (Real.log Y + B) * (9 * x) * Real.exp (-l / 2)) +
        (2 * Real.pi)⁻¹ * ((8 / 3 : ℝ) * Real.pi * l ^ 25 * (l ^ 25 + B) * x * Real.exp (-Real.log Y / l ^ 25)) +
        (2 * Real.pi)⁻¹ * (2 * (1 + B) * (9 * x) * Real.exp (-l)) := by ring
    _ ≤ 3 * (Real.log Y + B) * Real.exp (-l / 2) * x +
        (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + B) * Real.exp (-Real.log Y / l ^ 25) * x +
        3 * (1 + B) * Real.exp (-l) * x := by linarith only [hterm1, hterm2, hterm3]
    _ = _ := by ring

/-! ### Section 4: Explicit dyadic-window sums and prime counts -/

/-- Explicit dyadic-window lower bound on `∑_{Y < n ≤ 2Y} splitResidueClass K Q n` from a
`logDeriv` region bound at level `l`. -/
theorem sum_splitResidueClass_Ioc_dyadic_ge_of_logDeriv_bound {K : Type} [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {Y l : ℝ} (hl10 : 10 ^ 10 ≤ l) (hY100 : 100 ≤ Y)
    (hZFR : ∀ χ : DirichletCharacter ℂ Q, ∀ s : ℂ,
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) s ≠ 0 ∧
        ‖logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s‖ ≤ 2 * l ^ 25)
    (herr : 24 * (3 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) +
        (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q)) *
          Real.exp (-Real.log Y / l ^ 25) +
        3 * (1 + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l)) ≤
      ((kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))) / 8) :
    ((kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))) * Y / 8 ≤
      ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, New.General.splitResidueClass K Q n := by
  let aC : ℕ → ℂ := fun n ↦ (New.General.splitResidueClass K Q n : ℂ)
  let κ : ℝ := (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))
  let B : ℝ := 2 * l ^ 25 + 4 * Real.log Q
  let E : ℝ := 3 * (Real.log Y + B) * Real.exp (-l / 2) +
    (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + B) * Real.exp (-Real.log Y / l ^ 25) +
    3 * (1 + B) * Real.exp (-l)
  have hY_pos : 0 < Y := by linarith
  let H₁ : ℝ := (splitHolomorphicPart K Q 1).re
  have h_re_err {x : ℝ} (hx_lo : Y ≤ x) (hx_hi : x ≤ 2 * Y) :
      |(TauCeti.rieszSum aC x).re - (κ * x * (Real.log x - 1) + H₁ * x)| ≤ E * x := by
    have h1 := rieszSum_splitResidueClass_approx Q hl10 hY100 hx_lo hx_hi hZFR
    have hre : (TauCeti.rieszSum aC x - (((κ : ℂ) * (x : ℂ) * ((Real.log x : ℂ) - 1)) +
        splitHolomorphicPart K Q 1 * (x : ℂ))).re =
        (TauCeti.rieszSum aC x).re - (κ * x * (Real.log x - 1) + H₁ * x) := by
      simp [H₁, sub_re, add_re, mul_re, Complex.ofReal_re, Complex.ofReal_im]
    exact hre ▸ (Complex.abs_re_le_norm _).trans h1
  have h2 := abs_le.mp (h_re_err (x := 2 * Y) (by linarith) le_rfl)
  have h7 := abs_le.mp (h_re_err (x := 7 / 4 * Y) (by linarith) (by linarith))
  have h5 := abs_le.mp (h_re_err (x := 5 / 4 * Y) (by linarith) (by linarith))
  have h1 := abs_le.mp (h_re_err (x := Y) le_rfl (by linarith))
  have hmain_eq :
      4 * ((κ * (2 * Y) * (Real.log (2 * Y) - 1) + H₁ * (2 * Y)) -
        (κ * (7 / 4 * Y) * (Real.log (7 / 4 * Y) - 1) + H₁ * (7 / 4 * Y)) -
        ((κ * (5 / 4 * Y) * (Real.log (5 / 4 * Y) - 1) + H₁ * (5 / 4 * Y)) -
          (κ * Y * (Real.log Y - 1) + H₁ * Y))) =
      4 * (2 * Real.log 2 - 7 / 4 * Real.log (7 / 4) - 5 / 4 * Real.log (5 / 4)) * (κ * Y) := by
    rw [Real.log_mul (by norm_num) hY_pos.ne',
      Real.log_mul (by norm_num) hY_pos.ne',
      Real.log_mul (by norm_num) hY_pos.ne']
    ring
  have hE_nn : 0 ≤ E := by
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
    have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have hl_nn : 0 ≤ l := by linarith
    dsimp only [E, B]; positivity
  have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
  have hmain_ge : κ * Y / 4 ≤ 4 * (2 * Real.log 2 - 7 / 4 * Real.log (7 / 4) - 5 / 4 * Real.log (5 / 4)) * (κ * Y) := by
    calc κ * Y / 4 = (1 / 4) * (κ * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right log_dyadic_diff_ge (mul_nonneg hκ_nn hY_pos.le)
  have hdiff_ge : κ * Y / 8 ≤
      4 * ((TauCeti.rieszSum aC (2 * Y)).re - (TauCeti.rieszSum aC (7 / 4 * Y)).re -
        ((TauCeti.rieszSum aC (5 / 4 * Y)).re - (TauCeti.rieszSum aC Y).re)) := by
    have h1' : κ * Y / 4 - 24 * E * Y ≤
        4 * ((TauCeti.rieszSum aC (2 * Y)).re - (TauCeti.rieszSum aC (7 / 4 * Y)).re -
          ((TauCeti.rieszSum aC (5 / 4 * Y)).re - (TauCeti.rieszSum aC Y).re)) := by
      linarith [h2.1, h7.2, h5.2, h1.1, hmain_eq, hmain_ge]
    have h2' : 24 * E * Y ≤ κ * Y / 8 := by
      calc 24 * E * Y ≤ (κ / 8) * Y := mul_le_mul_of_nonneg_right herr hY_pos.le
        _ = κ * Y / 8 := by ring
    linarith only [h1', h2']
  calc κ * Y / 8 ≤ _ := hdiff_ge
    _ ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, New.General.splitResidueClass K Q n :=
        rieszSum_splitResidueClass_dyadic_lower Q hY_pos

/-- Explicit (non-asymptotic) dyadic-window count of split rational primes `p ≡ 1 [MOD Q]` in
`(Y, 2Y]`. -/
theorem card_splitCompletely_modEq_one_dyadic_ge_of_logDeriv_bound {K : Type} [Field K]
    [NumberField K] [IsGalois ℚ K] (Q : ℕ) [NeZero Q] {Y l : ℝ}
    (hl10 : 10 ^ 10 ≤ l) (hY100 : 100 ≤ Y)
    (hY_discr : ((NumberField.discr K).natAbs + 1 : ℝ) ≤ Y)
    (hZFR : ∀ χ : DirichletCharacter ℂ Q, ∀ s : ℂ,
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) s ≠ 0 ∧
        ‖logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s‖ ≤ 2 * l ^ 25)
    (herr : 24 * (3 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) +
        (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q)) *
          Real.exp (-Real.log Y / l ^ 25) +
        3 * (1 + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l)) ≤
      ((kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))) / 8)
    (h_nonprime : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (if n.Prime then 0 else New.General.splitResidueClass K Q n) ≤
      ((kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))) * Y / 16) :
    (kerBaseChangeCard K Q : ℝ) / (32 * (Module.finrank ℚ K : ℝ) * (Q.totient : ℝ)) *
        (Y / Real.log Y) ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) ∧
      1 / (32 * (Module.finrank ℚ K : ℝ)) * (Y / (Q * Real.log Y)) ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) := by
  let κ : ℝ := (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))
  have hsum_all := sum_splitResidueClass_Ioc_dyadic_ge_of_logDeriv_bound Q hl10 hY100 hZFR herr
  have hsplit : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, New.General.splitResidueClass K Q n =
      (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        if n.Prime then New.General.splitResidueClass K Q n else 0) +
      (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        if n.Prime then 0 else New.General.splitResidueClass K Q n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hp : n.Prime <;> simp [hp]
  have hprime_sum_ge : κ * Y / 16 ≤
      ∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q]),
        New.General.splitResidueClass K Q n := by
    have hprime_raw : κ * Y / 16 ≤
        ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
          if n.Prime then New.General.splitResidueClass K Q n else 0 := by
      linarith only [hsum_all, hsplit, h_nonprime]
    refine hprime_raw.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    by_cases hp_pr : p.Prime
    · simp only [hp_pr, true_and, ↓reduceIte]
      by_cases ha0 : New.General.splitResidueClass K Q p = 0
      · simp [ha0]
      · have hmod1 : (p : ZMod Q) = 1 := by
          by_contra hne
          exact ha0 (by simp [New.General.splitResidueClass, hne])
        have hmod : p ≡ 1 [MOD Q] :=
          (ZMod.natCast_eq_natCast_iff p 1 Q).mp (by simpa using hmod1)
        have hI_ex : ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ Ideal.absNorm I = p := by
          by_contra hno
          push Not at hno
          apply ha0
          unfold New.General.splitResidueClass
          simp only [hmod1, ↓reduceIte, div_eq_zero_iff]
          left
          refine finsum_eq_zero_of_forall_eq_zero fun I ↦ ?_
          by_cases hI : I ≠ ⊥ ∧ Ideal.absNorm I = p
          · exact absurd hI.2 (hno I hI.1)
          · simp [hI]
        obtain ⟨I, hI_ne, hI_norm⟩ := hI_ex
        have hp1 : ⌊Y⌋₊ < p := (Finset.mem_Ioc.mp hp).1
        have hp_gt_Y : Y < p := (Nat.floor_lt' (by omega)).mp hp1
        have hp_ndvd : ¬ (p : ℤ) ∣ NumberField.discr K := by
          have hp_gt_discr : (NumberField.discr K).natAbs + 1 < p := by
            have : ((NumberField.discr K).natAbs + 1 : ℝ) < p := hY_discr.trans_lt hp_gt_Y
            exact_mod_cast this
          intro hdvd
          have hdvd_nat : p ∣ (NumberField.discr K).natAbs := Int.natCast_dvd.mp hdvd
          have hpos_d : 0 < (NumberField.discr K).natAbs :=
            Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
          exact absurd (Nat.le_of_dvd hpos_d hdvd_nat) (by omega)
        have hsplit_p := New.General.isSplitCompletely_of_absNorm_eq_prime_of_not_dvd_discr
          hp_pr hp_ndvd hI_ne hI_norm
        simp [hsplit_p, hmod]
    · simp [hp_pr]
  have hY_pos : 0 < Y := by linarith only [hY100]
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith only [hY100])
  have hterm_le : ∀ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q]),
      New.General.splitResidueClass K Q p ≤ 2 * Real.log Y := fun p hp ↦ by
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp_le : (p : ℝ) ≤ 2 * Y :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hlog_le : Real.log p ≤ Real.log (2 * Y) :=
      Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) hp_le
    have hlog2Y : Real.log (2 * Y) ≤ 2 * Real.log Y := by
      rw [Real.log_mul (by norm_num) hY_pos.ne']
      have hlog2_le : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) (by linarith only [hY100])
      linarith only [hlog2_le]
    calc New.General.splitResidueClass K Q p
        ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod Q) p :=
          New.General.splitResidueClass_le_residueClass K Q p
      _ ≤ ArithmeticFunction.vonMangoldt p :=
          ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod Q) p
      _ = Real.log p := ArithmeticFunction.vonMangoldt_apply_prime hp_pr
      _ ≤ Real.log (2 * Y) := hlog_le
      _ ≤ 2 * Real.log Y := hlog2Y
  have hsum_ub : ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q]),
        New.General.splitResidueClass K Q p ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) *
        (2 * Real.log Y) := by
    calc _ ≤ ∑ _p ∈ _, (2 * Real.log Y) := Finset.sum_le_sum hterm_le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_ge1 : (kerBaseChangeCard K Q : ℝ) / (32 * (Module.finrank ℚ K : ℝ) * (Q.totient : ℝ)) *
      (Y / Real.log Y) ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) := by
    have h1 : κ * Y / 16 ≤ _ := hprime_sum_ge.trans hsum_ub
    rw [← div_le_iff₀ (by positivity)] at h1
    refine h1.trans_eq' ?_
    dsimp only [κ]
    ring
  refine ⟨hcard_ge1, le_trans ?_ hcard_ge1⟩
  have hk_ge1 : (1 : ℝ) ≤ kerBaseChangeCard K Q := by exact_mod_cast one_le_kerBaseChangeCard K Q
  have hq_pos : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q))
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hq_le_Q : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
  have hd_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  calc 1 / (32 * (Module.finrank ℚ K : ℝ)) * (Y / (Q * Real.log Y))
      = 1 / (32 * (Module.finrank ℚ K : ℝ) * Q) * (Y / Real.log Y) := by ring
    _ ≤ (kerBaseChangeCard K Q : ℝ) / (32 * (Module.finrank ℚ K : ℝ) * Q.totient) *
          (Y / Real.log Y) := by
        gcongr

/-! ### Section 5: Asymptotic uniform dyadic count for `Q ≤ (log Y) ^ A₀` -/

private lemma eventually_loglog_poly_le_exp_half (C_u : ℝ) (D : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      1 ≤ Real.log (Real.log Y) ∧
      C_u ^ 25 * (Real.log (Real.log Y)) ^ (25 * D) ≤ Real.exp (Real.log (Real.log Y) / 2) ∧
      Real.log (Real.log Y) ≤ Real.exp (Real.log (Real.log Y) / 2) := by
  have htend_u : Tendsto (fun Y : ℝ ↦ Real.log (Real.log Y)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h_ev1 : ∀ᶠ u : ℝ in atTop, 1 ≤ u ∧
      C_u ^ 25 * u ^ (25 * D) ≤ Real.exp (u / 2) ∧ u ≤ Real.exp (u / 2) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_exp_mul_div_rpow_atTop ((25 * D : ℕ) : ℝ) (1 / 2) (by norm_num)).eventually_gt_atTop
        (C_u ^ 25),
      (tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2) (by norm_num)).eventually_gt_atTop 1]
      with u hu1 hgt1 hgt2
    have hpow1 : (0 : ℝ) < u ^ ((25 * D : ℕ) : ℝ) := Real.rpow_pos_of_pos (by linarith only [hu1]) _
    have hu_pos : 0 < u := by linarith only [hu1]
    rw [lt_div_iff₀ hpow1, Real.rpow_natCast, show (1 / 2 : ℝ) * u = u / 2 by ring] at hgt1
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < u ^ (1 : ℝ)), Real.rpow_one,
      show (1 / 2 : ℝ) * u = u / 2 by ring, one_mul] at hgt2
    exact ⟨hu1, hgt1.le, hgt2.le⟩
  exact htend_u.eventually h_ev1

private lemma eventually_exp_half_decay (d_K : ℕ) (hd_pos : 0 < (d_K : ℝ))
    (A_pos : ℝ) (K_w : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      2 ≤ Real.exp (Real.log (Real.log Y) / 2) ∧
      (4 / 3 : ℝ) * (3 + 4 * A_pos) * (Real.exp (Real.log (Real.log Y) / 2)) ^ K_w *
        Real.exp (-(Real.exp (Real.log (Real.log Y) / 2))) ≤ 1 / (24 * 24 * d_K) ∧
      6 * (3 + 4 * A_pos) / (Real.exp (Real.log (Real.log Y) / 2)) ^ 6 ≤ 1 / (24 * 24 * d_K) := by
  have htend_w : Tendsto (fun Y : ℝ ↦ Real.exp (Real.log (Real.log Y) / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_div_const (by norm_num))
  let C_target : ℝ := (24 * 24 * d_K)⁻¹
  let M_exp : ℝ := 24 * 24 * d_K * ((4 / 3 : ℝ) * (3 + 4 * A_pos))
  have ht_pow6 : Tendsto (fun w : ℝ ↦ w ^ 6) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 6 ≠ 0)
  have h_ev : ∀ᶠ w : ℝ in atTop, 2 ≤ w ∧
      (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) ≤ C_target ∧
      6 * (3 + 4 * A_pos) / w ^ 6 ≤ C_target := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_exp_mul_div_rpow_atTop (K_w : ℝ) 1 one_pos).eventually_gt_atTop M_exp,
      ht_pow6.eventually_ge_atTop (24 * 24 * d_K * (6 * (3 + 4 * A_pos)))]
      with w hw2 hgt_w hpow6
    have hw_pos : 0 < w := by linarith only [hw2]
    have h1 : (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) ≤ C_target := by
      have hpow_pos : (0 : ℝ) < w ^ (K_w : ℝ) := Real.rpow_pos_of_pos hw_pos _
      rw [lt_div_iff₀ hpow_pos, Real.rpow_natCast, one_mul] at hgt_w
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos w)]
      dsimp only [C_target]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith only [hgt_w, show ((4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w) * (24 * 24 * d_K) =
        M_exp * w ^ K_w by dsimp only [M_exp]; ring]
    have h2 : 6 * (3 + 4 * A_pos) / w ^ 6 ≤ C_target := by
      dsimp only [C_target]
      rw [div_le_iff₀ (pow_pos hw_pos 6), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith only [hpow6, show (6 * (3 + 4 * A_pos)) * (24 * 24 * d_K) =
        24 * 24 * d_K * (6 * (3 + 4 * A_pos)) by ring]
    exact ⟨hw2, h1, h2⟩
  dsimp only [C_target] at h_ev
  simpa only [one_div] using htend_w.eventually h_ev

private lemma eventually_nonprime_rpow_le (K : Type) [Field K] [NumberField K]
    (d_K : ℕ) (C_np A_pos : ℝ) :
    ∀ᶠ Y : ℝ in atTop,
      100 ≤ Y ∧ ((NumberField.discr K).natAbs + 1 : ℝ) ≤ Y ∧
      16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ Nat.ceil A_pos ≤
        Y ^ (1 / 4 : ℝ) := by
  have h_t : ∀ᶠ Y : ℝ in atTop,
      16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ Nat.ceil A_pos ≤
        Real.exp (Real.log Y / 4) := by
    have h_ev : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧
        (16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ)) * t ^ Nat.ceil A_pos ≤
          Real.exp (1 / 4 * t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        (tendsto_exp_mul_div_rpow_atTop ((Nat.ceil A_pos : ℕ) : ℝ) (1 / 4) (by norm_num)).eventually_gt_atTop
          (16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ))] with t ht1 hgt
      have hp : (0 : ℝ) < t ^ ((Nat.ceil A_pos : ℕ) : ℝ) := Real.rpow_pos_of_pos (by linarith only [ht1]) _
      rw [lt_div_iff₀ hp, Real.rpow_natCast] at hgt
      exact ⟨ht1, hgt.le⟩
    filter_upwards [Real.tendsto_log_atTop.eventually h_ev] with Y hY
    simpa only [show (1 / 4 : ℝ) * Real.log Y = Real.log Y / 4 by ring] using hY.2
  filter_upwards [eventually_ge_atTop (100 : ℝ),
    eventually_ge_atTop ((NumberField.discr K).natAbs + 1 : ℝ), h_t]
    with Y hY100 hYdiscr ht
  refine ⟨hY100, hYdiscr, ?_⟩
  have hY_pos : 0 < Y := by linarith only [hY100]
  have hpow_eq : Y ^ (1 / 4 : ℝ) = Real.exp (Real.log Y / 4) := by
    rw [Real.rpow_def_of_pos hY_pos]; congr 1; ring
  rwa [hpow_eq]

private lemma asymptotic_herr_total_le {Y l Q w A_pos κ : ℝ} {d_K K_w : ℕ}
    (hd_pos : 0 < (d_K : ℝ)) (hA_pos : 0 < A_pos) (hl_pos : 0 < l)
    (hQ_ge1 : 1 ≤ Q) (hlogY_ge1 : 1 ≤ Real.log Y)
    (hw2 : 2 ≤ w) (hl25_le_w : l ^ 25 ≤ w) (hu_w : Real.log (Real.log Y) ≤ w)
    (hlogQ_le : Real.log Q ≤ A_pos * Real.log (Real.log Y))
    (hl_ge_u : 2 * (A_pos + 4) * Real.log (Real.log Y) ≤ l)
    (hlogY_eq : Real.log Y = w ^ 2) (hKw_def : K_w = 2 + 2 * Nat.ceil A_pos)
    (hw_left : (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) ≤ 1 / (24 * 24 * d_K))
    (hw_right : 6 * (3 + 4 * A_pos) / w ^ 6 ≤ 1 / (24 * 24 * d_K))
    (hκ_ge : 1 / ((d_K : ℝ) * (Real.log Y) ^ A_pos) ≤ κ) :
    24 * (3 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) +
      (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q)) *
        Real.exp (-Real.log Y / l ^ 25) +
      3 * (1 + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l)) ≤ κ / 8 := by
  let u : ℝ := Real.log (Real.log Y)
  have hlogY_gt0 : 0 < Real.log Y := by linarith only [hlogY_ge1]
  have hw_pos : 0 < w := by linarith only [hw2]
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
  have hexp_l2 : Real.exp (-l / 2) ≤ (Real.log Y) ^ (-(A_pos + 4)) := by
    have hle : -l / 2 ≤ -(A_pos + 4) * u := by linarith only [hl_ge_u]
    calc Real.exp (-l / 2) ≤ Real.exp (-(A_pos + 4) * u) := Real.exp_le_exp.mpr hle
      _ = (Real.log Y) ^ (-(A_pos + 4)) := by
          rw [Real.rpow_def_of_pos hlogY_gt0, mul_comm]
  have hexp_l : Real.exp (-l) ≤ Real.exp (-l / 2) :=
    Real.exp_le_exp.mpr (by linarith only [hl_pos])
  have hB_le : Real.log Y + (2 * l ^ 25 + 4 * Real.log Q) ≤ (3 + 4 * A_pos) * w ^ 2 := by
    have h1 : l ^ 25 ≤ w ^ 2 := hl25_le_w.trans (le_self_pow₀ (by linarith only [hw2]) (by norm_num))
    have h2 : Real.log Q ≤ A_pos * w ^ 2 :=
      hlogQ_le.trans (mul_le_mul_of_nonneg_left
        (hu_w.trans (le_self_pow₀ (by linarith only [hw2]) (by norm_num))) hA_pos.le)
    nlinarith only [h1, h2, hlogY_eq]
  have herr_rhs : 3 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) +
      3 * (1 + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l) ≤
      6 * (3 + 4 * A_pos) / w ^ 6 * (Real.log Y) ^ (-A_pos) := by
    have h3 : 3 * (1 + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l) ≤
        3 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) :=
      mul_le_mul (by linarith only [hlogY_ge1]) hexp_l (Real.exp_pos _).le (by positivity)
    have hrpow_id : (Real.log Y) ^ (-(A_pos + 4)) = (Real.log Y) ^ (-A_pos) / w ^ 8 := by
      rw [show -(A_pos + 4) = -A_pos + (-4 : ℝ) by ring,
        Real.rpow_add hlogY_gt0, Real.rpow_neg hlogY_gt0.le A_pos, Real.rpow_neg hlogY_gt0.le 4,
        show (Real.log Y) ^ (4 : ℝ) = ((w ^ 2) ^ (4 : ℕ)) by
          rw [hlogY_eq, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← pow_mul, div_eq_mul_inv]
    calc 3 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) +
          3 * (1 + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l)
        ≤ 6 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) := by
          linarith only [h3]
      _ ≤ 6 * ((3 + 4 * A_pos) * w ^ 2) * ((Real.log Y) ^ (-A_pos) / w ^ 8) := by
          gcongr; exact hexp_l2.trans_eq hrpow_id
      _ = 6 * (3 + 4 * A_pos) / w ^ 6 * (Real.log Y) ^ (-A_pos) := by
          field_simp [hw_pos.ne']
  have herr_left : (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q)) *
      Real.exp (-Real.log Y / l ^ 25) ≤
      (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) * (Real.log Y) ^ (-A_pos) := by
    have hl25_pos : 0 < l ^ 25 := pow_pos hl_pos 25
    have h_ratio : w ≤ Real.log Y / l ^ 25 := by
      rw [hlogY_eq, le_div_iff₀ hl25_pos, sq]
      exact mul_le_mul_of_nonneg_left hl25_le_w hw_pos.le
    have hexp_w : Real.exp (-Real.log Y / l ^ 25) ≤ Real.exp (-w) := by
      rw [neg_div]
      exact Real.exp_le_exp.mpr (neg_le_neg h_ratio)
    have hpoly : l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q)) ≤ (3 + 4 * A_pos) * w ^ 2 := by
      have hq_w : Real.log Q ≤ A_pos * w :=
        hlogQ_le.trans (mul_le_mul_of_nonneg_left hu_w hA_pos.le)
      have hB2 : l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q) ≤ (3 + 4 * A_pos) * w := by
        linarith only [hl25_le_w, hq_w]
      calc l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q))
          ≤ w * ((3 + 4 * A_pos) * w) := mul_le_mul hl25_le_w hB2 (by positivity) hw_pos.le
        _ = (3 + 4 * A_pos) * w ^ 2 := by ring
    have hlogY_Ap_le : (Real.log Y) ^ A_pos ≤ w ^ (2 * Nat.ceil A_pos) := by
      rw [hlogY_eq]
      calc (w ^ 2) ^ A_pos ≤ (w ^ 2) ^ (Nat.ceil A_pos : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith only [hw2])) (Nat.le_ceil A_pos)
        _ = w ^ (2 * Nat.ceil A_pos) := by rw [Real.rpow_natCast, ← pow_mul]
    have hKw_split : w ^ K_w = w ^ 2 * w ^ (2 * Nat.ceil A_pos) := by
      rw [hKw_def, pow_add]
    calc (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q)) *
          Real.exp (-Real.log Y / l ^ 25)
        = (4 / 3 : ℝ) * (l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q))) *
            Real.exp (-Real.log Y / l ^ 25) := by ring
      _ ≤ (4 / 3 : ℝ) * ((3 + 4 * A_pos) * w ^ 2) * Real.exp (-w) := by gcongr
      _ = (4 / 3 : ℝ) * (3 + 4 * A_pos) * (w ^ 2 * (Real.log Y) ^ A_pos) * Real.exp (-w) *
            (Real.log Y) ^ (-A_pos) := by
          have hrpos : 0 < (Real.log Y) ^ A_pos := by positivity
          rw [Real.rpow_neg hlogY_gt0.le]
          field_simp [hrpos.ne']
      _ ≤ (4 / 3 : ℝ) * (3 + 4 * A_pos) * (w ^ 2 * w ^ (2 * Nat.ceil A_pos)) * Real.exp (-w) *
            (Real.log Y) ^ (-A_pos) := by gcongr
      _ = (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) * (Real.log Y) ^ (-A_pos) := by
          rw [← hKw_split]
  have hsum_coef :
      (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) + 6 * (3 + 4 * A_pos) / w ^ 6 ≤
        2 / (24 * 24 * d_K) := by
    calc (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) + 6 * (3 + 4 * A_pos) / w ^ 6
        ≤ 1 / (24 * 24 * d_K) + 1 / (24 * 24 * d_K) := add_le_add hw_left hw_right
      _ = 2 / (24 * 24 * d_K) := by ring
  have hneg_rpow : (Real.log Y) ^ (-A_pos) = ((Real.log Y) ^ A_pos)⁻¹ :=
    Real.rpow_neg hlogY_gt0.le A_pos
  calc 24 * (3 * (Real.log Y + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l / 2) +
        (4 / 3 : ℝ) * l ^ 25 * (l ^ 25 + (2 * l ^ 25 + 4 * Real.log Q)) *
          Real.exp (-Real.log Y / l ^ 25) +
        3 * (1 + (2 * l ^ 25 + 4 * Real.log Q)) * Real.exp (-l))
      ≤ 24 * ((4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) * (Real.log Y) ^ (-A_pos) +
          6 * (3 + 4 * A_pos) / w ^ 6 * (Real.log Y) ^ (-A_pos)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        linarith only [herr_rhs, herr_left]
    _ = 24 * (((4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) +
          6 * (3 + 4 * A_pos) / w ^ 6) * (Real.log Y) ^ (-A_pos)) := by ring
    _ ≤ 24 * ((2 / (24 * 24 * d_K)) * (Real.log Y) ^ (-A_pos)) := by gcongr
    _ = (1 / (12 * d_K * (Real.log Y) ^ A_pos)) := by
        rw [hneg_rpow]; field_simp [hd_pos.ne']; ring
    _ ≤ (1 / (8 * d_K * (Real.log Y) ^ A_pos)) := by
        gcongr; norm_num
    _ = (1 / (d_K * (Real.log Y) ^ A_pos)) / 8 := by ring
    _ ≤ κ / 8 := div_le_div_of_nonneg_right hκ_ge (by norm_num)

private lemma nonprime_splitResidueClass_dyadic_le (K : Type) [Field K] [NumberField K]
    (Q : ℕ) [NeZero Q] {Y C_np A_pos : ℝ} {d_K : ℕ}
    (hd_pos : 0 < (d_K : ℝ)) (hY100 : 100 ≤ Y) (hlogY_ge1 : 1 ≤ Real.log Y)
    (hC_np : HasSum (fun n : ℕ ↦ ‖(if n.Prime then 0 else vonMangoldt n) / (n : ℝ) ^ (3 / 4 : ℝ)‖) C_np)
    (hnp_ev : 16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ Nat.ceil A_pos ≤
      Y ^ (1 / 4 : ℝ))
    (hκ_ge : 1 / ((d_K : ℝ) * (Real.log Y) ^ A_pos) ≤
      (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))) :
    ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (if n.Prime then 0 else New.General.splitResidueClass K Q n) ≤
      ((kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (Module.finrank ℚ K : ℝ))) * Y / 16 := by
  let b (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n
  have hY_pos : 0 < Y := by linarith only [hY100]
  have hC_np_nn : 0 ≤ C_np := by
    rw [← hC_np.tsum_eq]
    exact tsum_nonneg fun _ ↦ norm_nonneg _
  have hsum_le : ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      (if n.Prime then 0 else New.General.splitResidueClass K Q n) ≤ C_np * (2 * Y) ^ (3 / 4 : ℝ) := by
    have hpt : ∀ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (if n.Prime then 0 else New.General.splitResidueClass K Q n) ≤
          ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖ * (2 * Y) ^ (3 / 4 : ℝ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by
        have hn1 : ⌊Y⌋₊ < n := (Finset.mem_Ioc.mp hn).1
        have hYn : Y < n := (Nat.floor_lt' (by omega)).mp hn1
        linarith only [hY_pos, hYn]
      have hn_le : (n : ℝ) ≤ 2 * Y :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Ioc.mp hn).2
      by_cases hpr : n.Prime
      · simp only [hpr, ↓reduceIte]; positivity
      · simp only [hpr, ↓reduceIte, b, Real.norm_eq_abs, abs_div]
        have h_le_Λ : New.General.splitResidueClass K Q n ≤ vonMangoldt n :=
          (New.General.splitResidueClass_le_residueClass K Q n).trans
            (ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod Q) n)
        have hnr : (n : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * Y) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hn_pos.le hn_le (by norm_num)
        calc New.General.splitResidueClass K Q n ≤ vonMangoldt n := h_le_Λ
          _ = (vonMangoldt n / (n : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) := by
              have : (n : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
              field_simp [this]
          _ = (|vonMangoldt n| / |(n : ℝ) ^ (3 / 4 : ℝ)|) * (n : ℝ) ^ (3 / 4 : ℝ) := by
              rw [abs_of_nonneg vonMangoldt_nonneg,
                abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
          _ ≤ (|vonMangoldt n| / |(n : ℝ) ^ (3 / 4 : ℝ)|) * (2 * Y) ^ (3 / 4 : ℝ) := by gcongr
    calc ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
            (if n.Prime then 0 else New.General.splitResidueClass K Q n)
        ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
            ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖ * (2 * Y) ^ (3 / 4 : ℝ) := Finset.sum_le_sum hpt
      _ = (∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖) *
            (2 * Y) ^ (3 / 4 : ℝ) := by rw [Finset.sum_mul]
      _ ≤ (∑' n : ℕ, ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖) * (2 * Y) ^ (3 / 4 : ℝ) := by
          gcongr
          exact hC_np.summable.sum_le_tsum (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊) fun _ _ ↦ norm_nonneg _
      _ = C_np * (2 * Y) ^ (3 / 4 : ℝ) := by rw [hC_np.tsum_eq]
  have hY_rpow : (2 * Y) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) :=
    Real.mul_rpow (by norm_num) hY_pos.le
  have hY_split : Y = Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hY_pos]; norm_num
  have hlogY_Ap_ceil : (Real.log Y) ^ A_pos ≤ (Real.log Y) ^ Nat.ceil A_pos := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlogY_ge1 (Nat.le_ceil A_pos)
  have hmain_16 : 16 * (d_K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ A_pos ≤ Y ^ (1 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_left hlogY_Ap_ceil (by positivity)).trans hnp_ev
  have hnp_16 : C_np * (2 * Y) ^ (3 / 4 : ℝ) ≤ (1 / ((d_K : ℝ) * (Real.log Y) ^ A_pos)) * Y / 16 := by
    rw [le_div_iff₀ (by norm_num), hY_rpow]
    calc (C_np * ((2 : ℝ) ^ (3 / 4 : ℝ) * Y ^ (3 / 4 : ℝ))) * 16
        = (16 * C_np * (2 : ℝ) ^ (3 / 4 : ℝ)) * Y ^ (3 / 4 : ℝ) := by ring
      _ ≤ (Y ^ (1 / 4 : ℝ) / ((d_K : ℝ) * (Real.log Y) ^ A_pos)) * Y ^ (3 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by positivity)]
          linarith only [hmain_16]
      _ = (Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ)) / ((d_K : ℝ) * (Real.log Y) ^ A_pos) := by ring
      _ = 1 / ((d_K : ℝ) * (Real.log Y) ^ A_pos) * Y := by rw [← hY_split]; ring
  exact hsum_le.trans (hnp_16.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hκ_ge hY_pos.le) (by norm_num)))

private lemma dyadic_count_from_opaque_bounds (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (Q : ℕ) [NeZero Q] {Y w l M_K C_zf A_pos C_np : ℝ} {α K_w : ℕ}
    (hMK_10 : 10 ^ 10 ≤ M_K) (hC_zf : 0 < C_zf) (hA_pos : 0 < A_pos)
    (hY100 : 100 ≤ Y) (hYdiscr : ((NumberField.discr K).natAbs + 1 : ℝ) ≤ Y)
    (hlogY_ge1 : 1 ≤ Real.log Y) (hw2 : 2 ≤ w) (hl10 : 10 ^ 10 ≤ l)
    (hl25_le_w : l ^ 25 ≤ w) (hu_w : Real.log (Real.log Y) ≤ w)
    (hlogQ_le : Real.log Q ≤ A_pos * Real.log (Real.log Y))
    (hl_ge_u : 2 * (A_pos + 4) * Real.log (Real.log Y) ≤ l)
    (hlogY_eq : Real.log Y = w ^ 2) (hKw_def : K_w = 2 + 2 * Nat.ceil A_pos)
    (hw_left : (4 / 3 : ℝ) * (3 + 4 * A_pos) * w ^ K_w * Real.exp (-w) ≤
      1 / (24 * 24 * (Module.finrank ℚ K : ℝ)))
    (hw_right : 6 * (3 + 4 * A_pos) / w ^ 6 ≤ 1 / (24 * 24 * (Module.finrank ℚ K : ℝ)))
    (hC_np : HasSum (fun n : ℕ ↦ ‖(if n.Prime then 0 else vonMangoldt n) / (n : ℝ) ^ (3 / 4 : ℝ)‖) C_np)
    (hnp_ev : 16 * (Module.finrank ℚ K : ℝ) * C_np * (2 : ℝ) ^ (3 / 4 : ℝ) * (Real.log Y) ^ Nat.ceil A_pos ≤
      Y ^ (1 / 4 : ℝ))
    (hQ_rpow : (Q : ℝ) ≤ (Real.log Y) ^ A_pos)
    (hl_above_m : (max M_K (max (C_zf * (1 + Real.log Q) ^ α)
      ((Module.finrank ℚ K : ℝ) * Real.log Q))) ^ 26 ≤ l)
    (h_zf : ∀ χ : DirichletCharacter ℂ Q, New.General.alpogeDirichletBaseChange K χ ^ 2 = 1 →
      ∀ z : ℂ, ‖z - 1‖ ≤ (C_zf * (1 + Real.log Q) ^ α)⁻¹ →
        New.General.regularLHecke (New.General.alpogeDirichletBaseChange K χ) z ≠ 0)
    (hL_a2 : ∀ (χ : GroundTheory.Global.HeckeCharacter K), New.General.IsFiniteOrderHecke χ →
      ∀ {r_zf B_cond l₀ : ℝ}, 0 < r_zf → r_zf ≤ 1 →
        (χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ r_zf → New.General.regularLHecke χ z ≠ 0) →
        (Ideal.absNorm χ.conductor : ℝ) ≤ Real.exp B_cond →
        max M_K (max (1 / r_zf) B_cond) ≤ l₀ → ∀ {l' : ℝ}, l₀ ^ 26 ≤ l' →
        (χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l' → 1 / l' ≤ ‖New.General.regularLHecke χ z‖) ∧
        ∀ s : ℂ, 1 - 1 / l' ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l' →
          New.General.entireLHecke χ s ≠ 0 ∧ ‖logDeriv (New.General.entireLHecke χ) s‖ ≤ 2 * l' ^ 25) :
    (kerBaseChangeCard K Q : ℝ) / (32 * (Module.finrank ℚ K : ℝ) * (Q.totient : ℝ)) *
        (Y / Real.log Y) ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) ∧
      1 / (32 * (Module.finrank ℚ K : ℝ)) * (Y / (Q * Real.log Y)) ≤
      (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) := by
  let d_K : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < d_K := Nat.cast_pos.mpr Module.finrank_pos
  have hQ_ge1 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
  have hl_pos : 0 < l := by linarith only [hl10, show (0 : ℝ) < 10 ^ 10 by norm_num]
  have hZFR_Q : ∀ χ : DirichletCharacter ℂ Q, ∀ s : ℂ,
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ Real.exp l →
        New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ) s ≠ 0 ∧
        ‖logDeriv (New.General.entireLHecke (New.General.alpogeDirichletBaseChange K χ)) s‖ ≤ 2 * l ^ 25 := by
    intro χ s hre hnorm
    let ψ := New.General.alpogeDirichletBaseChange K χ
    have hψ : New.General.IsFiniteOrderHecke ψ := New.General.isFiniteOrderHecke_alpogeDirichletBaseChange K χ
    let r_zf : ℝ := (C_zf * (1 + Real.log Q) ^ α)⁻¹
    have hr_pos : 0 < r_zf := by positivity
    let r_eff : ℝ := min r_zf 1
    have hreff_pos : 0 < r_eff := lt_min hr_pos one_pos
    have hreff_le1 : r_eff ≤ 1 := min_le_right _ _
    have hinv_reff : 1 / r_eff ≤ max M_K (C_zf * (1 + Real.log Q) ^ α) := by
      by_cases h1 : r_zf ≤ 1
      · dsimp only [r_eff]
        rw [min_eq_left h1, one_div, inv_inv]
        exact le_max_right _ _
      · push Not at h1
        dsimp only [r_eff]
        rw [min_eq_right h1.le, div_one]
        exact le_trans (by linarith only [hMK_10, show (1 : ℝ) ≤ 10 ^ 10 by norm_num])
          (le_max_left M_K _)
    have hcond : (Ideal.absNorm ψ.conductor : ℝ) ≤ Real.exp (d_K * Real.log Q) := by
      have h1 : (Ideal.absNorm ψ.conductor : ℝ) ≤ (Q : ℝ) ^ d_K := by
        exact_mod_cast New.General.absNorm_conductor_alpogeDirichletBaseChange_le K χ
      refine h1.trans_eq ?_
      have hQ_pos : (0 : ℝ) < Q := by linarith only [hQ_ge1]
      rw [← Real.rpow_natCast (Q : ℝ) d_K, Real.rpow_def_of_pos hQ_pos, mul_comm]
    let l₀ : ℝ := max M_K (max (C_zf * (1 + Real.log Q) ^ α) (d_K * Real.log Q))
    have hl₀_eff : max M_K (max (1 / r_eff) (d_K * Real.log Q)) ≤ l₀ := by
      refine max_le (le_max_left M_K _)
        (max_le ?_ (le_trans (le_max_right _ _) (le_max_right M_K _)))
      exact hinv_reff.trans (max_le (le_max_left M_K _)
        (le_trans (le_max_left _ _) (le_max_right M_K _)))
    have h_res := hL_a2 ψ hψ hreff_pos hreff_le1 (fun hsq z hz ↦
      h_zf χ hsq z (hz.trans (min_le_left _ _))) hcond hl₀_eff hl_above_m
    exact h_res.2 s hre hnorm
  have hκ_ge : 1 / (d_K * (Real.log Y) ^ A_pos) ≤
      (kerBaseChangeCard K Q : ℝ) / ((Q.totient : ℝ) * (d_K : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ kerBaseChangeCard K Q := by exact_mod_cast one_le_kerBaseChangeCard K Q
    have hq_pos : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q))
    have hq_le_Q : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
    have hden_le : (Q.totient : ℝ) * d_K ≤ d_K * (Real.log Y) ^ A_pos := by
      calc (Q.totient : ℝ) * d_K ≤ Q * d_K := by gcongr
        _ = d_K * Q := by ring
        _ ≤ d_K * (Real.log Y) ^ A_pos := by gcongr
    exact div_le_div₀ (Nat.cast_nonneg _) hk1 (mul_pos hq_pos hd_pos) hden_le
  have herr_total := asymptotic_herr_total_le hd_pos hA_pos hl_pos hQ_ge1 hlogY_ge1 hw2 hl25_le_w
    hu_w hlogQ_le hl_ge_u hlogY_eq hKw_def hw_left hw_right hκ_ge
  have hnonprime := nonprime_splitResidueClass_dyadic_le K Q hd_pos hY100 hlogY_ge1 hC_np hnp_ev hκ_ge
  exact card_splitCompletely_modEq_one_dyadic_ge_of_logDeriv_bound Q hl10 hY100 hYdiscr
    hZFR_Q herr_total hnonprime

private noncomputable def dyadicLOfU (M_K C_zf A_pos d_K u : ℝ) (α : ℕ) : ℝ :=
  (max M_K (max (C_zf * (1 + A_pos * u) ^ α) (d_K * A_pos * u))) ^ 26 + 2 * (A_pos + 4) * u

private lemma dyadicLOfU_le_poly {M_K C_zf A_pos d_K u : ℝ} {α : ℕ}
    (hMK_nn : 0 ≤ M_K) (hC_zf : 0 < C_zf) (hA_pos : 0 < A_pos) (hd_pos : 0 < d_K)
    (hu1 : 1 ≤ u) :
    dyadicLOfU M_K C_zf A_pos d_K u α ≤
      ((M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 + 2 * (A_pos + 4)) *
        u ^ (26 * max α 1) := by
  have hC_eff_nn : 0 ≤ max C_zf 1 := le_trans zero_le_one (le_max_right C_zf 1)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hu_pow_alpha : (1 + A_pos * u) ^ α ≤ ((1 + A_pos) * u) ^ α :=
    pow_le_pow_left₀ (by positivity) (by nlinarith only [hu1, hA_pos]) α
  have h_u0 : 1 ≤ u ^ max α 1 := one_le_pow₀ hu1
  have hterm1 : 0 ≤ max C_zf 1 * (1 + A_pos) ^ α := by positivity
  have hterm2 : 0 ≤ d_K * A_pos := mul_nonneg hd_pos.le hA_pos.le
  have hu_le_max : max M_K (max (C_zf * (1 + A_pos * u) ^ α) (d_K * A_pos * u)) ≤
      (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1 := by
    have hA : M_K ≤ (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1 :=
      calc M_K = M_K * 1 := (mul_one M_K).symm
        _ ≤ M_K * u ^ max α 1 := mul_le_mul_of_nonneg_left h_u0 hMK_nn
        _ ≤ (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1 :=
            mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hterm1) hterm2)
              (by positivity)
    have hB : C_zf * (1 + A_pos * u) ^ α ≤
        (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1 :=
      calc C_zf * (1 + A_pos * u) ^ α
          ≤ max C_zf 1 * ((1 + A_pos) * u) ^ α :=
            mul_le_mul (le_max_left C_zf 1) hu_pow_alpha (by positivity) hC_eff_nn
        _ = max C_zf 1 * (1 + A_pos) ^ α * u ^ α := by rw [mul_pow]; ring
        _ ≤ max C_zf 1 * (1 + A_pos) ^ α * u ^ max α 1 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (le_max_left α 1)) hterm1
        _ ≤ (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1 :=
            mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hMK_nn le_rfl) hterm2)
              (by positivity)
    have hC : d_K * A_pos * u ≤
        (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1 :=
      calc d_K * A_pos * u
          ≤ d_K * A_pos * u ^ max α 1 :=
            mul_le_mul_of_nonneg_left ((pow_one u).symm.trans_le (pow_le_pow_right₀ hu1 (le_max_right α 1)))
              hterm2
        _ ≤ (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1 :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (add_nonneg hMK_nn hterm1) le_rfl)
              (by positivity)
    exact max_le hA (max_le hB hC)
  have h_uD : u ≤ u ^ (26 * max α 1) := le_self_pow₀ hu1 (by omega)
  have hnn : 0 ≤ max M_K (max (C_zf * (1 + A_pos * u) ^ α) (d_K * A_pos * u)) :=
    le_trans hMK_nn (le_max_left M_K _)
  calc dyadicLOfU M_K C_zf A_pos d_K u α
      ≤ ((M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) * u ^ max α 1) ^ 26 +
          2 * (A_pos + 4) * u :=
        add_le_add (pow_le_pow_left₀ hnn hu_le_max 26) le_rfl
    _ = (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 * u ^ (26 * max α 1) +
          2 * (A_pos + 4) * u := by
        rw [mul_pow, ← pow_mul, mul_comm (max α 1) 26]
    _ ≤ (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 * u ^ (26 * max α 1) +
          2 * (A_pos + 4) * u ^ (26 * max α 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h_uD (by positivity))
    _ = ((M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 + 2 * (A_pos + 4)) *
          u ^ (26 * max α 1) := by ring

private lemma dyadic_L_bounds {M_K C_zf A_pos d_K u w logQ : ℝ} {α : ℕ}
    (hMK_10 : 10 ^ 10 ≤ M_K) (hC_zf : 0 < C_zf) (hA_pos : 0 < A_pos) (hd_pos : 0 < d_K)
    (hu1 : 1 ≤ u) (hlogQ_nn : 0 ≤ logQ) (hlogQ_le : logQ ≤ A_pos * u)
    (hl_w : ((M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 + 2 * (A_pos + 4)) ^ 25 *
        u ^ (25 * (26 * max α 1)) ≤ w) :
    dyadicLOfU M_K C_zf A_pos d_K u α ^ 25 ≤ w ∧
      10 ^ 10 ≤ dyadicLOfU M_K C_zf A_pos d_K u α ∧
      (max M_K (max (C_zf * (1 + logQ) ^ α) (d_K * logQ))) ^ 26 ≤
        dyadicLOfU M_K C_zf A_pos d_K u α ∧
      2 * (A_pos + 4) * u ≤ dyadicLOfU M_K C_zf A_pos d_K u α := by
  have hMK_nn : 0 ≤ M_K := le_trans (by norm_num) hMK_10
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hl_nn : 0 ≤ dyadicLOfU M_K C_zf A_pos d_K u α := by
    unfold dyadicLOfU; positivity
  have hl25_le_w : dyadicLOfU M_K C_zf A_pos d_K u α ^ 25 ≤ w := by
    calc dyadicLOfU M_K C_zf A_pos d_K u α ^ 25
        ≤ (((M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 + 2 * (A_pos + 4)) *
            u ^ (26 * max α 1)) ^ 25 :=
          pow_le_pow_left₀ hl_nn (dyadicLOfU_le_poly hMK_nn hC_zf hA_pos hd_pos hu1) 25
      _ = ((M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 + 2 * (A_pos + 4)) ^ 25 *
            u ^ (25 * (26 * max α 1)) := by
          rw [mul_pow, ← pow_mul, mul_comm (26 * max α 1) 25]
      _ ≤ w := hl_w
  have hl10 : 10 ^ 10 ≤ dyadicLOfU M_K C_zf A_pos d_K u α := by
    have h10_26 : (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 26 :=
      pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 26)
    have hMK_10_real : (10 : ℝ) ≤ M_K := le_trans (by norm_num) hMK_10
    have h10_MK : (10 : ℝ) ^ 26 ≤ M_K ^ 26 := pow_le_pow_left₀ (by norm_num) hMK_10_real 26
    have hl_ge_MK : M_K ^ 26 ≤ dyadicLOfU M_K C_zf A_pos d_K u α := by
      unfold dyadicLOfU
      exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hMK_nn (le_max_left M_K _) 26) (by positivity)
    exact h10_26.trans (h10_MK.trans hl_ge_MK)
  have hl₀_le_u : (max M_K (max (C_zf * (1 + logQ) ^ α) (d_K * logQ))) ^ 26 ≤
      dyadicLOfU M_K C_zf A_pos d_K u α := by
    have hle1 : C_zf * (1 + logQ) ^ α ≤ C_zf * (1 + A_pos * u) ^ α :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hlogQ_le) α)
        hC_zf.le
    have hle2 : d_K * logQ ≤ d_K * A_pos * u := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlogQ_le hd_pos.le
    have hl₀_le_m : max M_K (max (C_zf * (1 + logQ) ^ α) (d_K * logQ)) ≤
        max M_K (max (C_zf * (1 + A_pos * u) ^ α) (d_K * A_pos * u)) :=
      max_le (le_max_left M_K _) (max_le (hle1.trans (le_trans (le_max_left _ _) (le_max_right M_K _)))
        (hle2.trans (le_trans (le_max_right _ _) (le_max_right M_K _))))
    have hl₀_nn : 0 ≤ max M_K (max (C_zf * (1 + logQ) ^ α) (d_K * logQ)) :=
      le_trans hMK_nn (le_max_left M_K _)
    unfold dyadicLOfU
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hl₀_nn hl₀_le_m 26) (by positivity)
  have hl_ge_u : 2 * (A_pos + 4) * u ≤ dyadicLOfU M_K C_zf A_pos d_K u α := by
    unfold dyadicLOfU
    exact le_add_of_nonneg_of_le (pow_nonneg (le_trans hMK_nn (le_max_left M_K _)) 26) le_rfl
  exact ⟨hl25_le_w, hl10, hl₀_le_u, hl_ge_u⟩

/-- **Theorem `L-a3` (Uniform dyadic-window prime count `(12)` for `Q ≤ (log Y) ^ A₀`):**
Fix a finite Galois field `K / ℚ`, exponent `A₀ : ℝ`, and zero-free radius parameters
`C_zf > 0`, `α : ℕ`. For all sufficiently large `Y`, for EVERY modulus `Q ≥ 1` with
`Q ≤ (Real.log Y) ^ A₀`, if every quadratic `χ = alpogeDirichletBaseChange K ξ` (`ξ mod Q`)
satisfies `regularLHecke χ z ≠ 0` on `‖z - 1‖ ≤ (C_zf * (1 + Real.log Q) ^ α)⁻¹`, then:
`#{p ∈ (Y, 2Y] : p.Prime ∧ IsSplitCompletely K p ∧ p ≡ 1 [MOD Q]} ≥ (1 / (32 [K:ℚ])) * Y / (Q log Y)`. -/
theorem eventually_card_splitCompletely_modEq_one_dyadic_ge_of_zeroFree
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (A₀ C_zf : ℝ) (hC_zf : 0 < C_zf) (α : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (Q : ℕ) [NeZero Q],
      (Q : ℝ) ≤ (Real.log Y) ^ A₀ →
      (∀ χ : DirichletCharacter ℂ Q,
        New.General.alpogeDirichletBaseChange K χ ^ 2 = 1 →
        ∀ z : ℂ, ‖z - 1‖ ≤ (C_zf * (1 + Real.log Q) ^ α)⁻¹ →
          New.General.regularLHecke (New.General.alpogeDirichletBaseChange K χ) z ≠ 0) →
      (kerBaseChangeCard K Q : ℝ) / (32 * (Module.finrank ℚ K : ℝ) * (Q.totient : ℝ)) *
          (Y / Real.log Y) ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) ∧
        1 / (32 * (Module.finrank ℚ K : ℝ)) * (Y / (Q * Real.log Y)) ≤
        (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
          (fun p ↦ p.Prime ∧ New.General.IsSplitCompletely K p ∧ p ≡ 1 [MOD Q])).card : ℝ) := by
  obtain ⟨M_K, hMK_10, hL_a2⟩ := exists_norm_logDeriv_entireLHecke_le_of_zeroFree K
  let b (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n
  have hb_sum : Summable fun n : ℕ ↦ ‖b n / (n : ℝ) ^ (3 / 4 : ℝ)‖ := by
    refine (ArithmeticFunction.vonMangoldt.summable_nonprime_div_rpow
      (σ := (3 / 4 : ℝ)) (by norm_num)).congr fun n ↦ ?_
    by_cases hp : n.Prime <;>
      simp [b, hp, abs_of_nonneg vonMangoldt_nonneg, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  obtain ⟨C_np, hC_np⟩ := hb_sum
  let d_K : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < d_K := Nat.cast_pos.mpr Module.finrank_pos
  let A_pos : ℝ := max A₀ 1
  have hA_pos : 0 < A_pos := by positivity
  let C_u : ℝ := (M_K + max C_zf 1 * (1 + A_pos) ^ α + d_K * A_pos) ^ 26 + 2 * (A_pos + 4)
  let D : ℕ := 26 * max α 1
  let K_w : ℕ := 2 + 2 * Nat.ceil A_pos
  filter_upwards [eventually_loglog_poly_le_exp_half C_u D,
    eventually_exp_half_decay d_K hd_pos A_pos K_w,
    eventually_nonprime_rpow_le K d_K C_np A_pos]
    with Y ⟨hu1, hl_w, hu_w⟩ ⟨hw2, hw_left, hw_right⟩ ⟨hY100, hYdiscr, hnp_ev⟩
      Q instQ hQ_bound h_zf
  let u : ℝ := Real.log (Real.log Y)
  let w : ℝ := Real.exp (u / 2)
  have hu_pos : 0 < u := by linarith only [hu1]
  have hlogY_gt0 : 0 < Real.log Y := Real.log_pos (by linarith only [hY100])
  have hlogY_eq : Real.log Y = w ^ 2 := by
    rw [← Real.exp_log hlogY_gt0]
    dsimp only [w, u]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hlogY_ge1 : 1 ≤ Real.log Y := by
    rw [hlogY_eq]
    exact one_le_pow₀ (by linarith only [hw2])
  have hQ_ge1 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ_ge1
  have hlogQ_le : Real.log Q ≤ A_pos * u := by
    calc Real.log Q ≤ Real.log ((Real.log Y) ^ A₀) := Real.log_le_log (by linarith only [hQ_ge1]) hQ_bound
      _ = A₀ * Real.log (Real.log Y) := Real.log_rpow hlogY_gt0 A₀
      _ ≤ A_pos * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le
  obtain ⟨hl25_le_w, hl10, hl₀_le_u, hl_ge_u⟩ :=
    dyadic_L_bounds hMK_10 hC_zf hA_pos hd_pos hu1 hlogQ_nn hlogQ_le hl_w
  have hQ_rpow : (Q : ℝ) ≤ (Real.log Y) ^ A_pos :=
    hQ_bound.trans (Real.rpow_le_rpow_of_exponent_le hlogY_ge1 (le_max_left _ _))
  exact dyadic_count_from_opaque_bounds K Q (Y := Y) (w := w)
    (l := dyadicLOfU M_K C_zf A_pos d_K u α) (M_K := M_K) (C_zf := C_zf)
    (A_pos := A_pos) (C_np := C_np) (α := α) (K_w := K_w)
    hMK_10 hC_zf hA_pos hY100 hYdiscr hlogY_ge1 hw2 hl10 hl25_le_w hu_w
    hlogQ_le hl_ge_u hlogY_eq rfl hw_left hw_right hC_np hnp_ev hQ_rpow
    hl₀_le_u h_zf hL_a2

end New.General.SplitPrimeCount

