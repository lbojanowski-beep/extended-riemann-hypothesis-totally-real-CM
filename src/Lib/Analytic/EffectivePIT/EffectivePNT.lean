module

public import Lib.Analytic.EffectivePIT.LogDerivBound
public import TauCeti.Analysis.MellinTransform.SmoothCutoff
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.BumpFunction.Multiplicative
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.LSeries.LogBoundedCoeff
import TauCeti.NumberTheory.LSeries.SmoothedSum.ContourEstimate
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Effective Prime Ideal Theorem without exceptional zero (Lagarias–Odlyzko Thm 9.2)

For every degree bound `n : ℕ` and width `0 < c ≤ zfrConstant n`, we construct explicit
positive constants `pntThresholdOf c`, `pntExpOf c`, and `pntCOf n c` (completely uniform in
`|discr K|`) such that for every number field `K` of degree `[K : ℚ] ≤ n` satisfying
`NoRealZeroIn K c`, and every `x ≥ 3` with
`pntThresholdOf c * (log (3 * |discr K|)) ^ 2 ≤ log x`:

`|primePsi K Set.univ x - x| ≤ pntCOf n c * x * exp (-pntExpOf c * √(log x))`.

Specializing to `c = zfrConstant n` yields Lagarias–Odlyzko (1977) Theorem 9.2 without
exceptional zero; specializing via `exists_noRealZeroIn` yields an unconditional effective
PNT for any fixed number field `H`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField IsDedekindDomain Set
  TauCeti TauCeti.LFunctions TauCeti.LSeries
open scoped NumberField Topology Real nonZeroDivisors

namespace Lib.EffectivePIT

/-! ### Degree-only von Mangoldt coefficient bound and Dirichlet series identity -/

section VonMangoldt

variable {K : Type*} [Field K] [NumberField K]

/-- For every `m ≥ 1`, `primeVonMangoldtCoeff K Set.univ m ≤ [K : ℚ] * Real.log (m + 1)`. -/
theorem primeVonMangoldtCoeff_le_finrank_mul_log (m : ℕ) (hm : 1 ≤ m) :
    primeVonMangoldtCoeff K Set.univ m ≤ (Module.finrank ℚ K : ℝ) * Real.log (m + 1) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog_pos : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
  by_cases hpp : IsPrimePow m
  · obtain ⟨p, k, hp_nat, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
    have hp : p.Prime := hp_nat
    let F : Finset ((Ideal (𝓞 K))⁰) :=
      (normFiber K (p ^ k)).filter (fun I ↦ IsPrimePow (I : Ideal (𝓞 K)))
    have hsum_eq : primeVonMangoldtCoeff K Set.univ (p ^ k) =
        ∑ I ∈ F, primeVonMangoldtWeight K Set.univ I := by
      rw [primeVonMangoldtCoeff_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      split_ifs with hI
      · rfl
      · exact primeVonMangoldtWeight_eq_zero_of_not_isPrimePow hI
    have hterm_le : ∀ I ∈ F,
        primeVonMangoldtWeight K Set.univ I ≤ Real.log ((p ^ k : ℕ) + 1 : ℝ) := fun I hI ↦ by
      have hnorm : Ideal.absNorm (I : Ideal (𝓞 K)) = p ^ k :=
        (mem_normFiber K).mp (Finset.mem_filter.mp hI).1
      rw [primeVonMangoldtWeight_univ]
      calc ((IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I).re
          ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖ :=
            Complex.re_le_norm _
        _ ≤ Real.log (Ideal.absNorm (I : Ideal (𝓞 K))) :=
            IdealArithmeticFunction.norm_vonMangoldt_le_log I
        _ = Real.log (p ^ k : ℕ) := by rw [hnorm]
        _ ≤ Real.log ((p ^ k : ℕ) + 1 : ℝ) :=
            Real.log_le_log (by exact_mod_cast pow_pos hp.pos k) (by linarith)
    let base : {I // I ∈ F} → HeightOneSpectrum (𝓞 K) :=
      fun I ↦ primePowerBase ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
    have hbase_inj : Function.Injective base := by
      intro I₁ I₂ heq
      let A₁ : IdealPrimePower K := ⟨I₁.1, (Finset.mem_filter.mp I₁.2).2⟩
      let A₂ : IdealPrimePower K := ⟨I₂.1, (Finset.mem_filter.mp I₂.2).2⟩
      have hB : primePowerBase A₁ = primePowerBase A₂ := heq
      have hN₁ : (Ideal.absNorm (primePowerBase A₁).asIdeal) ^ primePowerExponent A₁ = p ^ k := by
        rw [← map_pow, primePowerBase_pow_primePowerExponent A₁]
        exact (mem_normFiber K).mp (Finset.mem_filter.mp I₁.2).1
      have hN₂ : (Ideal.absNorm (primePowerBase A₂).asIdeal) ^ primePowerExponent A₂ = p ^ k := by
        rw [← map_pow, primePowerBase_pow_primePowerExponent A₂]
        exact (mem_normFiber K).mp (Finset.mem_filter.mp I₂.2).1
      rw [hB] at hN₁
      have hE : primePowerExponent A₁ = primePowerExponent A₂ :=
        Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm (primePowerBase A₂))
          (hN₁.trans hN₂.symm)
      have hA : A₁ = A₂ := idealPrimePower_eq_of_base_eq_of_exponent_eq hB hE
      exact Subtype.ext (congrArg (fun A : IdealPrimePower K ↦ A.val) hA)
    have hbase_p : ∀ I : {I // I ∈ F}, rationalPrimeBelow (base I) = p := fun I ↦ by
      let A : IdealPrimePower K := ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
      have hP_dvd_pk : Ideal.absNorm (primePowerBase A).asIdeal ∣ p ^ k := by
        have hN : (Ideal.absNorm (primePowerBase A).asIdeal) ^ primePowerExponent A = p ^ k := by
          rw [← map_pow, primePowerBase_pow_primePowerExponent A]
          exact (mem_normFiber K).mp (Finset.mem_filter.mp I.2).1
        rw [← hN]
        exact dvd_pow_self _ (primePowerExponent_pos A).ne'
      have hq_dvd_P : rationalPrimeBelow (primePowerBase A) ∣
          Ideal.absNorm (primePowerBase A).asIdeal := by
        rw [absNorm_eq_rationalPrimeBelow_pow]
        exact dvd_pow_self _ ((primePowerBase A).asIdeal.inertiaDeg_pos ℤ).ne'
      have hq_dvd_pk : rationalPrimeBelow (primePowerBase A) ∣ p ^ k := hq_dvd_P.trans hP_dvd_pk
      have hq_prime : (rationalPrimeBelow (primePowerBase A)).Prime :=
        prime_rationalPrimeBelow (primePowerBase A)
      exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hq_dvd_pk)
    let S : Finset (HeightOneSpectrum (𝓞 K)) := F.attach.image base
    have hcard_le : F.card ≤ Module.finrank ℚ K := by
      have h1 : F.card = S.card := by
        rw [Finset.card_image_of_injective _ hbase_inj, Finset.card_attach]
      have h2 : S.filter (fun P ↦ rationalPrimeBelow P = p) = S := by
        rw [Finset.filter_eq_self]
        intro P hP
        obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
        exact hbase_p I
      rw [h1, ← h2]
      exact card_filter_rationalPrimeBelow_le_finrank S p
    rw [hsum_eq]
    calc ∑ I ∈ F, primeVonMangoldtWeight K Set.univ I
        ≤ ∑ _I ∈ F, Real.log ((p ^ k : ℕ) + 1 : ℝ) := Finset.sum_le_sum hterm_le
      _ = (F.card : ℝ) * Real.log ((p ^ k : ℕ) + 1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log ((p ^ k : ℕ) + 1 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hlog_pos
  · rw [primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hpp]
    exact mul_nonneg (Nat.cast_nonneg _) hlog_pos

/-- Complex norm form of `primeVonMangoldtCoeff_le_finrank_mul_log` for `normCoeff K vonMangoldt`. -/
theorem norm_normCoeff_vonMangoldt_le {n : ℕ} (hn : Module.finrank ℚ K ≤ n) (m : ℕ) (hm : 1 ≤ m) :
    ‖normCoeff K IdealArithmeticFunction.vonMangoldt m‖ ≤ (n : ℝ) * Real.log (m + 1) := by
  rw [normCoeff_vonMangoldt, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (primeVonMangoldtCoeff_nonneg Set.univ m)]
  have hlog : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
  calc primeVonMangoldtCoeff K Set.univ m
      ≤ (Module.finrank ℚ K : ℝ) * Real.log ((m : ℝ) + 1) :=
        primeVonMangoldtCoeff_le_finrank_mul_log m hm
    _ ≤ (n : ℝ) * Real.log ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hlog

/-- On `Re s > 1`, `LSeries (normCoeff K vonMangoldt) s = -logDeriv (entireDedekindZeta K) s + 1 / (s - 1)`. -/
theorem LSeries_normCoeff_vonMangoldt_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s =
      -logDeriv (entireDedekindZeta K) s + 1 / (s - 1) := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hζ : dedekindZetaC K s ≠ 0 := dedekindZetaC_ne_zero_of_one_le_re K hs.le hs1
  have habs : idealAbscissaOfAbsConv K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction <
      s.re := by
    refine idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun A ↦ ?_) hs
    rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_one, Pi.one_apply, norm_one]
  have hhas := (1 : MultiplicativeIdealWeight K).LSeriesHasSum_normCoeff_vonMangoldtTransform habs
  have hL : LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s =
      -logDeriv (LSeries (normCoeff K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction)) s := by
    have := hhas.LSeries_eq
    simpa only [MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      IdealArithmeticFunction.vonMangoldtTransform_one] using this
  have heq : dedekindZetaC K =ᶠ[𝓝 s]
      LSeries (normCoeff K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    rw [dedekindZetaC_eq_dedekindZeta K hz, MultiplicativeIdealWeight.toIdealArithmeticFunction_one,
      dedekindZeta_eq_LSeries_normCoeff_one]
  have hld : logDeriv (dedekindZetaC K) s =
      logDeriv (LSeries (normCoeff K (1 : MultiplicativeIdealWeight K).toIdealArithmeticFunction)) s := by
    rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply]
  rw [hL, ← hld, logDeriv_entireDedekindZeta_eq hs1 hζ, one_div]
  ring

end VonMangoldt

/-! ### Explicit constants for Effective PNT -/

/-- Auxiliary height parameter `κ(c) = √(c / 16)`. -/
def pntKappaOf (c : ℝ) : ℝ :=
  Real.sqrt (c / 16)

/-- Explicit exponent constant `c'(c) = κ(c) / 4 > 0` in `exp (-c' * √(log x))`. -/
def pntExpOf (c : ℝ) : ℝ :=
  pntKappaOf c / 4

/-- Explicit threshold constant `C₀(c) = 256 / c > 0` for `C₀ * (log (3 * |discr K|)) ^ 2 ≤ log x`. -/
def pntThresholdOf (c : ℝ) : ℝ :=
  256 / c

def pntKappa (n : ℕ) : ℝ := pntKappaOf (zfrConstant n)
def pntExp (n : ℕ) : ℝ := pntExpOf (zfrConstant n)
def pntThreshold (n : ℕ) : ℝ := pntThresholdOf (zfrConstant n)

theorem pntKappaOf_pos {c : ℝ} (hc : 0 < c) : 0 < pntKappaOf c :=
  Real.sqrt_pos.mpr (div_pos hc (by norm_num))

theorem pntKappaOf_sq {c : ℝ} (hc : 0 ≤ c) : (pntKappaOf c) ^ 2 = c / 16 :=
  Real.sq_sqrt (div_nonneg hc (by norm_num))

theorem pntKappaOf_le {c : ℝ} (hc : c ≤ 1 / 2000) : pntKappaOf c ≤ 1 / 2 := by
  unfold pntKappaOf
  have h1 : c / 16 ≤ (1 / 2) ^ 2 := by linarith
  calc Real.sqrt (c / 16) ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

theorem pntExpOf_pos {c : ℝ} (hc : 0 < c) : 0 < pntExpOf c :=
  div_pos (pntKappaOf_pos hc) (by norm_num)

theorem pntThresholdOf_pos {c : ℝ} (hc : 0 < c) : 0 < pntThresholdOf c :=
  div_pos (by norm_num) hc

theorem pntExp_pos (n : ℕ) : 0 < pntExp n := pntExpOf_pos (zfrConstant_pos n)
theorem pntThreshold_pos (n : ℕ) : 0 < pntThreshold n := pntThresholdOf_pos (zfrConstant_pos n)

/-! ### Smoothed contour estimate at an explicit height `T` with `T ≤ x ^ η` -/

private lemma contour_terms_le_of_le_rpow {B C K W P L u s x v l y : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK0 : 0 ≤ K) (hK : K ≤ W * P) (hP : 1 ≤ P) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : 0 ≤ u)
    (hv : v ≤ 3 / 2) (hl0 : 0 ≤ l) (hl : l ≤ L) (hxu : x = u * s) (hy : y ≤ u / s) :
    1 / (2 * π) * (2 * (8 * B * L ^ 2 * C * (Real.exp 1 * x)) / (s⁻¹ * s ^ 2) +
        4 * (K * C * y) * l + 2 * (v * (K * C) * (Real.exp 1 * x) / (s⁻¹ * (s ^ 2) ^ 2))) ≤
    (16 * Real.exp 1 * B * C + 4 * W * C + 3 * Real.exp 1 * W * C) * u * (L ^ 2 * P) := by
  subst hxu
  have hW : 0 ≤ W := by nlinarith [hK0.trans hK]
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  generalize Real.exp 1 = e at *
  have t1 : 2 * (8 * B * L ^ 2 * C * (e * (u * s))) / (s⁻¹ * s ^ 2) ≤
      16 * e * B * C * (u * (L ^ 2 * P)) := by
    rw [show 2 * (8 * B * L ^ 2 * C * (e * (u * s))) / (s⁻¹ * s ^ 2) =
      16 * e * B * C * (u * L ^ 2) by field_simp; ring]
    gcongr
    exact le_mul_of_one_le_right (by positivity) hP
  have t2 : 4 * (K * C * y) * l ≤ 4 * W * C * (u * (L ^ 2 * P)) := by
    have h0 : K * C * y * l ≤ K * C * (u / s) * l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) hl0
    have h1 : K * C * (u / s) * l ≤ K * C * (u / s) * L :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have h2 : K * C * (u / s) * L ≤ W * P * C * u * L := by
      gcongr
      exact div_le_self hu hs
    have h3 : W * C * u * (L * P) ≤ W * C * u * (L ^ 2 * P) :=
      mul_le_mul_of_nonneg_left (by gcongr; nlinarith) (by positivity)
    linarith
  have t3 : 2 * (v * (K * C) * (e * (u * s)) / (s⁻¹ * (s ^ 2) ^ 2)) ≤
      3 * e * W * C * (u * (L ^ 2 * P)) := by
    rw [show 2 * (v * (K * C) * (e * (u * s)) / (s⁻¹ * (s ^ 2) ^ 2)) =
      2 * (v * (K * C * e * (u / s ^ 2))) by field_simp]
    have hKCu : K * C * e * (u / s ^ 2) ≤ W * P * C * e * u := by
      gcongr
      exact div_le_self hu (one_le_pow₀ hs)
    have h0 : 0 ≤ 3 * e * W * C * u * P := by positivity
    calc 2 * (v * (K * C * e * (u / s ^ 2))) ≤ 2 * (3 / 2 * (W * P * C * e * u)) := by
          gcongr 2 * ?_
          exact (mul_le_mul_of_nonneg_right hv (by positivity)).trans
            (mul_le_mul_of_nonneg_left hKCu (by norm_num))
      _ = 3 * e * W * C * u * P := by ring
      _ ≤ 3 * e * W * C * (u * (L ^ 2 * P)) := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hL2)]
  have hπ : 1 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
  have hQ : 0 ≤ (16 * e * B * C + 4 * W * C + 3 * e * W * C) * u * (L ^ 2 * P) := by positivity
  calc _ ≤ 1 / (2 * π) * ((16 * e * B * C + 4 * W * C + 3 * e * W * C) * u * (L ^ 2 * P)) := by
        gcongr
        linarith
    _ ≤ _ := mul_le_of_le_one_left hQ hπ

private lemma sharp_and_main_terms_le' {B R P L u s x : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hP : 1 ≤ P)
    (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : 1 ≤ u) (hxu : x = u * s) :
    3 * B * (2 * s⁻¹ * x + 1) * L + R * (2 * Real.log 2 * s⁻¹) * x ≤
      (9 * B + 2 * R) * u * (L ^ 2 * P) := by
  subst hxu
  have hLP : 1 ≤ L ^ 2 * P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) hP
  have hLLP : L ≤ L ^ 2 * P := by nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [show 3 * B * (2 * s⁻¹ * (u * s) + 1) * L + R * (2 * Real.log 2 * s⁻¹) * (u * s) =
    3 * B * ((2 * u + 1) * L) + 2 * Real.log 2 * (R * u) by field_simp]
  nlinarith [mul_nonneg (mul_nonneg hB (zero_le_one.trans hL)) (sub_nonneg.2 hu),
    mul_nonneg (mul_nonneg hB (by linarith : (0 : ℝ) ≤ u)) (sub_nonneg.2 hLLP),
    mul_nonneg (mul_nonneg hR (by linarith : (0 : ℝ) ≤ u)) (sub_nonneg.2 hLP),
    mul_nonneg (mul_nonneg hR (by linarith : (0 : ℝ) ≤ u)) (sub_nonneg.2 hlog2)]

/-- Smoothed Perron estimate at an explicit height `T` satisfying `T ≤ x ^ η` and `T ^ 2 ≤ x`. -/
private lemma norm_sum_sub_mul_le_of_height_le {ν : ℝ → ℝ} (hν : ContDiffOn ℝ 1 ν (Ioi 0))
    (hν0 : ∀ x > 0, 0 ≤ ν x) (hνs : Function.support ν ∩ Ioi 0 ⊆ Icc (1 / 2) 2)
    (hνm : ∫ x in Ioi 0, ν x / x = 1) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (smoothCutoff ν ε x : ℂ)) s‖ ≤ C / (‖s‖ * (1 + ε * ‖s‖)))
    {a : ℕ → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ B * Real.log (n + 1)) {G : ℂ → ℂ}
    {r : ℂ} {x η T M W P : ℝ} (hT : 3 ≤ T) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hxT : T ≤ x ^ η)
    (hTx : T ^ 2 ≤ x) (hG : DifferentiableOn ℂ G (Icc (1 - η) (1 + (Real.log x)⁻¹) ×ℂ Icc (-T) T))
    (hGb : ∀ s ∈ Icc (1 - η) (1 + (Real.log x)⁻¹) ×ℂ Icc (-T) T, ‖G s‖ ≤ M)
    (hL : ∀ s : ℂ, s.re = 1 + (Real.log x)⁻¹ → LSeries a s = G s + r / (s - 1))
    (hK : M + ‖r‖ / η ≤ W * P) (hP : 1 ≤ P) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n - r * x‖ ≤
      (16 * Real.exp 1 * B * C + 4 * W * C + 3 * Real.exp 1 * W * C + 9 * B + 2 * ‖r‖) *
        (x / √T) * (Real.log x ^ 2 * P) := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ T = s ^ 2 :=
    ⟨√T, Real.sqrt_nonneg T, by rw [Real.sq_sqrt (by linarith)]⟩
  rw [Real.sqrt_sq hs0]
  have hs : 1 ≤ s := by nlinarith
  have hx0 : 0 < x := by nlinarith
  have hL1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).2 (by nlinarith [Real.exp_one_lt_d9])
  have hlog : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hε : 0 < s⁻¹ := by positivity
  have hε1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have h1mem : (1 : ℂ) ∈ Icc (1 - η) (1 + (Real.log x)⁻¹) ×ℂ Icc (-s ^ 2) (s ^ 2) := by
    refine mem_reProdIm.2 ⟨?_, ?_⟩ <;> simp only [one_re, one_im, mem_Icc]
    · constructor <;> linarith [inv_pos.2 (zero_lt_one.trans_le hL1)]
    · constructor <;> nlinarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hGb 1 h1mem)
  have h1 := norm_tsum_mul_smoothCutoff_sub_residue_le_of_norm_le_mul_log ha hν hνs hε
    (by nlinarith) hη (by linarith) (by nlinarith) hG.continuousOn
    (hG.mono fun z hz ↦ ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩) hGb hL
    fun z hz1 hz2 ↦ hC s⁻¹ hε hε1 z (by linarith) (by linarith)
  have h2 := TauCeti.norm_sum_sub_tsum_mul_smoothCutoff_le ha hν0 hνs hνm hε hε1 (X := x)
    (by nlinarith)
  have h3 := TauCeti.norm_mellin_smoothCutoff_one_sub_one_le hν0 hνs hνm hε hε1
  have hu : 1 ≤ x / s := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have hy : x ^ (1 - η) ≤ x / s / s := by
    rw [Real.rpow_sub hx0, Real.rpow_one, div_div, ← sq]
    exact div_le_div_of_nonneg_left hx0.le (by positivity) hxT
  have hl0 : 0 ≤ Real.log (1 + s ^ 2 / (1 - η)) :=
    Real.log_nonneg (by have : 0 ≤ s ^ 2 / (1 - η) := div_nonneg (by positivity) (by linarith); linarith)
  have hl : Real.log (1 + s ^ 2 / (1 - η)) ≤ Real.log x := by
    have h1η : 0 < 1 - η := by linarith
    refine Real.log_le_log (by positivity) ?_
    have : s ^ 2 / (1 - η) ≤ 2 * s ^ 2 := by rw [div_le_iff₀ h1η]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ s ^ 2)]
  have h4 := contour_terms_le_of_le_rpow hB0 hC0 (by positivity) hK hP hL1 hs (u := x / s)
    (by positivity) (v := (Real.log x)⁻¹ + η) (by linarith) hl0 hl (by field_simp) hy
  have h5 := sharp_and_main_terms_le' hB0 (norm_nonneg r) hP hL1 hs hu (x := x) (by field_simp)
  have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := Finset.Icc_add_one_left_eq_Ioc 0 _
  set m := mellin (fun y ↦ (smoothCutoff ν s⁻¹ y : ℂ)) 1
  have hdec : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n - r * x =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n - ∑' n : ℕ, a n * smoothCutoff ν s⁻¹ (n / x)) +
      (∑' n : ℕ, a n * smoothCutoff ν s⁻¹ (n / x) - r * m * x) + r * (m - 1) * x := by
    rw [hIcc]; ring
  have h6 : ‖r * (m - 1) * x‖ ≤ ‖r‖ * (2 * Real.log 2 * s⁻¹) * x := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hx0.le]
    gcongr
  rw [hdec]
  exact norm_add₃_le.trans (by linarith)

/-- Elementary absorption of `(log x) ^ 4` into `exp (-u)` where `u = c' * √(log x)`. -/
private lemma log_pow_four_mul_exp_neg_le {c' L : ℝ} (hc' : 0 < c') (hL : 0 ≤ L) :
    L ^ 4 * Real.exp (-(c' * Real.sqrt L)) ≤ (Nat.factorial 8 : ℝ) / c' ^ 8 := by
  set u : ℝ := c' * Real.sqrt L
  have hu : 0 ≤ u := mul_nonneg hc'.le (Real.sqrt_nonneg L)
  have hfac : u ^ 8 / (Nat.factorial 8 : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu 8
  have hu8 : u ^ 8 = c' ^ 8 * L ^ 4 := by
    dsimp only [u]
    rw [mul_pow, show (Real.sqrt L) ^ 8 = ((Real.sqrt L) ^ 2) ^ 4 by ring, Real.sq_sqrt hL]
  rw [hu8, div_le_iff₀ (by positivity)] at hfac
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
  nlinarith

/-! ### Fixed universal smooth bump and main Effective PNT theorem -/

/-- Universal smooth bump function data `(ν, C)` independent of both `K` and the degree bound `n`. -/
theorem exists_universal_bump_data :
    ∃ (ν : ℝ → ℝ) (C : ℝ),
      ContDiffOn ℝ 1 ν (Ioi 0) ∧
      (∀ x > 0, 0 ≤ ν x) ∧
      Function.support ν ∩ Ioi 0 ⊆ Icc (1 / 2) 2 ∧
      (∫ x in Ioi 0, ν x / x = 1) ∧
      0 ≤ C ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
        ‖mellin (fun x ↦ (smoothCutoff ν ε x : ℂ)) s‖ ≤ C / (‖s‖ * (1 + ε * ‖s‖))) := by
  obtain ⟨ν, hνd, hν0, hνs, hνm, -⟩ := exists_smooth_symmetric_bump one_lt_two
  have hνs' : Function.support ν ∩ Ioi 0 ⊆ Icc (1 / 2) 2 := fun y hy ↦ by
    simpa only [one_div] using hνs hy.1
  have hν1 : ContDiffOn ℝ 1 ν (Ioi 0) := (hνd.of_le (by exact_mod_cast le_top)).contDiffOn
  obtain ⟨C, hC⟩ := exists_norm_mellin_smoothCutoff_le (k := 1) hν1 hνs' (σ₁ := 1 / 2) (σ₂ := 2)
    (by norm_num)
  simp only [pow_one] at hC
  have hC0 : 0 ≤ C := by
    have h := hC 1 one_pos le_rfl 1 (by norm_num) (by norm_num)
    rw [norm_one, one_mul, mul_one] at h
    have hpos : (0 : ℝ) < 1 + 1 := by norm_num
    exact (div_nonneg_iff.mp ((norm_nonneg _).trans h)).elim (·.1) fun h' ↦ absurd h'.2 (by linarith)
  exact ⟨ν, C, hν1, fun y _ ↦ hν0 y, hνs', hνm, hC0, hC⟩

/-- Universal Mellin constant `C_bump ≥ 0` of the fixed smooth bump (independent of `K` and `n`). -/
def bumpMellinConst : ℝ :=
  (exists_universal_bump_data.choose_spec).choose

/-- Explicit prefactor `C(n, c) > 0` for the uniform Effective Prime Ideal Theorem at zero-free
width `c ≤ zfrConstant n`. -/
def pntCOf (n : ℕ) (c : ℝ) : ℝ :=
  let W : ℝ := logDerivConstantOf n c + 8 / c
  let C : ℝ := bumpMellinConst
  (16 * Real.exp 1 * (n : ℝ) * C + 4 * W * C + 3 * Real.exp 1 * W * C + 9 * (n : ℝ) + 2) *
    ((Nat.factorial 8 : ℝ) / (pntExpOf c) ^ 8)

/-- Explicit degree-only prefactor `C(n) > 0` at `c = zfrConstant n`. -/
def pntC (n : ℕ) : ℝ := pntCOf n (zfrConstant n)

theorem pntCOf_pos (n : ℕ) {c : ℝ} (hc : 0 < c) : 0 < pntCOf n c := by
  unfold pntCOf
  have hC0 : 0 ≤ bumpMellinConst := exists_universal_bump_data.choose_spec.choose_spec.2.2.2.2.1
  have hW : 0 < logDerivConstantOf n c + 8 / c :=
    add_pos (logDerivConstantOf_pos n hc) (div_pos (by norm_num) hc)
  have hE : 0 < pntExpOf c := pntExpOf_pos hc
  have hfac : 0 < (Nat.factorial 8 : ℝ) / (pntExpOf c) ^ 8 := by positivity
  have hD : 0 < 16 * Real.exp 1 * (n : ℝ) * bumpMellinConst +
      4 * (logDerivConstantOf n c + 8 / c) * bumpMellinConst +
      3 * Real.exp 1 * (logDerivConstantOf n c + 8 / c) * bumpMellinConst +
      9 * (n : ℝ) + 2 := by
    have : 0 ≤ 16 * Real.exp 1 * (n : ℝ) * bumpMellinConst := by positivity
    have : 0 ≤ 4 * (logDerivConstantOf n c + 8 / c) * bumpMellinConst := by positivity
    have : 0 ≤ 3 * Real.exp 1 * (logDerivConstantOf n c + 8 / c) * bumpMellinConst := by
      positivity
    linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  exact mul_pos hD hfac

theorem pntC_pos (n : ℕ) : 0 < pntC n := pntCOf_pos n (zfrConstant_pos n)

/-- **Uniform Effective Prime Ideal Theorem at arbitrary zero-free width `0 < c ≤ zfrConstant n`**. -/
theorem abs_primePsi_sub_le_of_noRealZeroIn {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ zfrConstant n)
    (hn : Module.finrank ℚ K ≤ n) (hno : NoRealZeroIn K c) {x : ℝ} (hx : 3 ≤ x)
    (hlog : pntThresholdOf c * (Real.log (3 * |(discr K : ℝ)|)) ^ 2 ≤ Real.log x) :
    |primePsi K Set.univ x - x| ≤
      pntCOf n c * x * Real.exp (-pntExpOf c * Real.sqrt (Real.log x)) := by
  have hspec := exists_universal_bump_data.choose_spec.choose_spec
  set ν := exists_universal_bump_data.choose
  obtain ⟨hν1, hν0, hνs', hνm, hC0, hC⟩ := hspec
  change 0 ≤ bumpMellinConst at hC0
  change ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
    ‖mellin (fun x ↦ (smoothCutoff ν ε x : ℂ)) s‖ ≤ bumpMellinConst / (‖s‖ * (1 + ε * ‖s‖)) at hC
  set κ := pntKappaOf c
  set L₀ := Real.log (3 * |(discr K : ℝ)|)
  have hc_small : c ≤ 1 / 2000 := hc_le.trans (zfrConstant_le n)
  have hκ_pos : 0 < κ := pntKappaOf_pos hc_pos
  have hκ_sq : κ ^ 2 = c / 16 := pntKappaOf_sq hc_pos.le
  have hκ_le : κ ≤ 1 / 2 := pntKappaOf_le hc_small
  have hL₀_ge : 1 ≤ L₀ := by simpa [logScale_zero] using one_le_logScale K 0
  have hx0 : 0 < x := by linarith
  have hlogx_ge : 1 ≤ Real.log x := by
    have : 1 ≤ pntThresholdOf c := by
      unfold pntThresholdOf
      rw [le_div_iff₀ hc_pos]
      linarith
    nlinarith [one_le_pow₀ hL₀_ge (n := 2)]
  have hsqrt_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith)
  have h4L0 : 4 * L₀ ≤ κ * Real.sqrt (Real.log x) := by
    have hsq : (4 * L₀) ^ 2 ≤ (κ * Real.sqrt (Real.log x)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), hκ_sq]
      unfold pntThresholdOf at hlog
      have := mul_le_mul_of_nonneg_left hlog (div_nonneg hc_pos.le (by norm_num : (0 : ℝ) ≤ 16))
      have hcancel : c / 16 * (256 / c * L₀ ^ 2) = 16 * L₀ ^ 2 := by
        field_simp [hc_pos.ne']
        ring
      nlinarith
    exact (sq_le_sq₀ (by linarith) (by positivity)).mp hsq
  set T : ℝ := Real.exp (κ * Real.sqrt (Real.log x))
  have hlogT : Real.log T = κ * Real.sqrt (Real.log x) := Real.log_exp _
  have hT_ge3 : 3 ≤ T := by
    have h4 : 4 ≤ κ * Real.sqrt (Real.log x) := by linarith
    have hexp := Real.add_one_le_exp (κ * Real.sqrt (Real.log x))
    linarith
  have hT_pos : 0 < T := by linarith
  have hTx : T ^ 2 ≤ x := by
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
      calc Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log x ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log x := Real.sqrt_sq (by linarith)
    have h2logT : 2 * Real.log T ≤ Real.log x := by rw [hlogT]; nlinarith
    have hsq : Real.log (T ^ 2) ≤ Real.log x := by rw [Real.log_pow]; push_cast; linarith
    exact (Real.log_le_log_iff (by positivity) hx0).mp hsq
  have hLT_le : logScale K T ≤ 2 * Real.log T := by
    unfold logScale
    have hDpos : (0 : ℝ) < |(discr K : ℝ)| := lt_of_lt_of_le zero_lt_one (one_le_abs_discr K)
    have habsT : |T| = T := abs_of_pos hT_pos
    have hmul : |(discr K : ℝ)| * (|T| + 3) ≤ (3 * |(discr K : ℝ)|) * T := by
      rw [habsT]
      nlinarith
    calc Real.log (|(discr K : ℝ)| * (|T| + 3))
        ≤ Real.log ((3 * |(discr K : ℝ)|) * T) := Real.log_le_log (by positivity) hmul
      _ = L₀ + Real.log T := Real.log_mul (by positivity) hT_pos.ne'
      _ ≤ 2 * Real.log T := by linarith
  have hLT_le_logx : logScale K T ≤ Real.log x := by
    have hsqrt_le : Real.sqrt (Real.log x) ≤ Real.log x := by
      calc Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log x ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = Real.log x := Real.sqrt_sq (by linarith)
    rw [hlogT] at hLT_le
    nlinarith
  set η : ℝ := c / (8 * logScale K T)
  have hLT1 : 1 ≤ logScale K T := one_le_logScale K T
  have hη_pos : 0 < η := div_pos hc_pos (by linarith)
  have hη_le : η ≤ 1 / 2 := by
    dsimp only [η]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hxT : T ≤ x ^ η := by
    have hη_ge : κ / Real.sqrt (Real.log x) ≤ η := by
      dsimp only [η]
      rw [div_le_div_iff₀ hsqrt_pos (by linarith)]
      have h1 : κ * (8 * logScale K T) ≤ κ * (16 * Real.log T) := by nlinarith
      have h3 : 16 * κ ^ 2 = c := by rw [hκ_sq]; ring
      have h2 : κ * (16 * Real.log T) = c * Real.sqrt (Real.log x) := by
        rw [hlogT, ← h3]; ring
      linarith
    have hlog_le : Real.log T ≤ η * Real.log x := by
      have h1 : κ / Real.sqrt (Real.log x) * Real.log x = κ * Real.sqrt (Real.log x) := by
        have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
          Real.mul_self_sqrt (by linarith)
        calc κ / Real.sqrt (Real.log x) * Real.log x
            = κ / Real.sqrt (Real.log x) * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by
              rw [hsq]
          _ = κ * Real.sqrt (Real.log x) := by field_simp [hsqrt_pos.ne']
      rw [hlogT, ← h1]
      exact mul_le_mul_of_nonneg_right hη_ge (by linarith)
    rw [← Real.exp_log hT_pos, Real.rpow_def_of_pos hx0, mul_comm (Real.log x) η]
    exact Real.exp_le_exp.mpr hlog_le
  let G : ℂ → ℂ := fun s ↦ -logDeriv (entireDedekindZeta K) s
  let Rset : Set ℂ := Icc (1 - η) (1 + (Real.log x)⁻¹) ×ℂ Icc (-T) T
  have hR_in : ∀ s ∈ Rset, 1 - c / (8 * logScale K s.im) ≤ s.re ∧ s.re ≤ 2 := fun s hs ↦ by
    obtain ⟨⟨hre_lo, hre_hi⟩, him⟩ := mem_reProdIm.mp hs
    have him_le : |s.im| ≤ |T| := by
      rw [abs_of_pos hT_pos]
      exact abs_le.mpr him
    have hLs : logScale K s.im ≤ logScale K T := logScale_mono_abs K him_le
    have hη_le_s : η ≤ c / (8 * logScale K s.im) :=
      div_le_div_of_nonneg_left hc_pos.le (by linarith [one_le_logScale K s.im]) (by linarith)
    have hinv_le : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogx_ge
    exact ⟨by linarith, by linarith⟩
  have hG_diff : DifferentiableOn ℂ G Rset := fun s hs ↦ by
    obtain ⟨hlo, _⟩ := hR_in s hs
    have hnz : entireDedekindZeta K s ≠ 0 := by
      refine entireDedekindZeta_ne_zero_of_noRealZeroIn hc_le hn hno ?_
      have : c / (8 * logScale K s.im) ≤ c / logScale K s.im :=
        div_le_div_of_nonneg_left hc_pos.le (logScale_pos K s.im) (by linarith [one_le_logScale K s.im])
      linarith
    have hd : DifferentiableAt ℂ (fun w ↦ -(deriv (entireDedekindZeta K) w / entireDedekindZeta K w)) s :=
      (((analyticAt_entireDedekindZeta s).deriv.differentiableAt).div
        (analyticAt_entireDedekindZeta s).differentiableAt hnz).neg
    have hGeq : G = fun w ↦ -(deriv (entireDedekindZeta K) w / entireDedekindZeta K w) := by
      ext w; simp [G, logDeriv_apply]
    rw [hGeq]
    exact hd.differentiableWithinAt
  set M : ℝ := logDerivConstantOf n c * (Real.log x) ^ 2
  set W : ℝ := logDerivConstantOf n c + 8 / c
  set P : ℝ := (Real.log x) ^ 2
  have hGb : ∀ s ∈ Rset, ‖G s‖ ≤ M := fun s hs ↦ by
    obtain ⟨hlo, hhi⟩ := hR_in s hs
    have him_le : |s.im| ≤ |T| := by
      rw [abs_of_pos hT_pos]
      exact abs_le.mpr (mem_reProdIm.mp hs).2
    have hLs : logScale K s.im ≤ Real.log x :=
      (logScale_mono_abs K him_le).trans hLT_le_logx
    have h1 := norm_logDeriv_entireDedekindZeta_le_of_noRealZeroIn (K := K) hc_pos hc_le hn hno hlo hhi
    simp only [G, norm_neg]
    calc ‖logDeriv (entireDedekindZeta K) s‖
        ≤ logDerivConstantOf n c * (logScale K s.im) ^ 2 := h1
      _ ≤ logDerivConstantOf n c * (Real.log x) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (logScale_pos K s.im).le hLs 2) (logDerivConstantOf_pos n hc_pos).le
  have hK : M + ‖(1 : ℂ)‖ / η ≤ W * P := by
    rw [norm_one]
    have hinv_η : 1 / η ≤ (8 / c) * Real.log x := by
      dsimp only [η]
      rw [one_div_div]
      calc 8 * logScale K T / c ≤ 8 * Real.log x / c := by gcongr
        _ = 8 / c * Real.log x := by ring
    have hlog_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
    have hinv_η2 : 1 / η ≤ (8 / c) * (Real.log x) ^ 2 :=
      hinv_η.trans (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
    dsimp only [M, W, P]
    linarith
  have hP1 : 1 ≤ P := one_le_pow₀ hlogx_ge
  have hL_eq : ∀ s : ℂ, s.re = 1 + (Real.log x)⁻¹ →
      LSeries (normCoeff K IdealArithmeticFunction.vonMangoldt) s = G s + (1 : ℂ) / (s - 1) :=
    fun s hs ↦ LSeries_normCoeff_vonMangoldt_eq
      (by rw [hs]; linarith [inv_pos.mpr (by linarith : 0 < Real.log x)])
  have hheight := norm_sum_sub_mul_le_of_height_le hν1 hν0 hνs' hνm hC0 hC
    (B := (n : ℝ)) (Nat.cast_nonneg n) (norm_normCoeff_vonMangoldt_le hn)
    (G := G) (r := 1) hT_ge3 hη_pos hη_le hxT hTx hG_diff hGb hL_eq hK hP1
  have hsum_eq : ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, normCoeff K IdealArithmeticFunction.vonMangoldt m -
      (1 : ℂ) * (x : ℂ) = ((primePsi K Set.univ x - x : ℝ) : ℂ) := by
    simp_rw [normCoeff_vonMangoldt]
    rw [← Complex.ofReal_sum, ← primePsi_eq_sum_Icc, one_mul, Complex.ofReal_sub]
  rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, norm_one] at hheight
  have hsqrtT : (√T)⁻¹ =
      Real.exp (-pntExpOf c * Real.sqrt (Real.log x)) *
        Real.exp (-(pntExpOf c * Real.sqrt (Real.log x))) := by
    have h1 : √T = Real.exp (κ / 2 * Real.sqrt (Real.log x)) := by
      dsimp only [T]
      rw [← Real.exp_half]
      congr 1
      ring
    rw [h1, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    unfold pntExpOf
    dsimp only [κ]
    ring
  have habs4 := log_pow_four_mul_exp_neg_le (pntExpOf_pos hc_pos) (by linarith : 0 ≤ Real.log x)
  set D : ℝ := 16 * Real.exp 1 * (n : ℝ) * bumpMellinConst +
      4 * W * bumpMellinConst + 3 * Real.exp 1 * W * bumpMellinConst + 9 * (n : ℝ) + 2
  have hD_nonneg : 0 ≤ D := by
    have hW : 0 ≤ W :=
      add_nonneg (logDerivConstantOf_pos n hc_pos).le (div_nonneg (by norm_num) hc_pos.le)
    have : 0 ≤ 16 * Real.exp 1 * (n : ℝ) * bumpMellinConst := by positivity
    have : 0 ≤ 4 * W * bumpMellinConst := by positivity
    have : 0 ≤ 3 * Real.exp 1 * W * bumpMellinConst := by positivity
    dsimp only [D]
    linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hpow4 : Real.log x ^ 2 * P = Real.log x ^ 4 := by dsimp only [P]; ring
  have hmul1 : D * (x / √T) * (Real.log x ^ 2 * P) =
      D * x * Real.exp (-pntExpOf c * Real.sqrt (Real.log x)) *
        (Real.log x ^ 4 * Real.exp (-(pntExpOf c * Real.sqrt (Real.log x)))) := by
    rw [hpow4, div_eq_mul_inv, hsqrtT]
    ring
  have hmul2 : pntCOf n c * x * Real.exp (-pntExpOf c * Real.sqrt (Real.log x)) =
      D * x * Real.exp (-pntExpOf c * Real.sqrt (Real.log x)) *
        ((Nat.factorial 8 : ℝ) / (pntExpOf c) ^ 8) := by
    unfold pntCOf
    dsimp only [D, W]
    ring
  have hbound : D * (x / √T) * (Real.log x ^ 2 * P) ≤
      pntCOf n c * x * Real.exp (-pntExpOf c * Real.sqrt (Real.log x)) := by
    rw [hmul1, hmul2]
    exact mul_le_mul_of_nonneg_left habs4 (by positivity)
  have hD_eq : 16 * Real.exp 1 * (n : ℝ) * bumpMellinConst + 4 * W * bumpMellinConst +
      3 * Real.exp 1 * W * bumpMellinConst + 9 * (n : ℝ) + 2 * 1 = D := by dsimp only [D]; ring
  rw [hD_eq] at hheight
  exact hheight.trans hbound

/-- **Lagarias–Odlyzko (1977) Theorem 9.2 (bounded-degree Effective Prime Ideal Theorem without
exceptional zero, uniform in `|discr K|`)**:
For every number field `K` with `[K : ℚ] ≤ n` and `NoExceptionalZero K n`, and every `x ≥ 3`
with `pntThreshold n * (log (3 * |discr K|)) ^ 2 ≤ log x`:
`|primePsi K Set.univ x - x| ≤ pntC n * x * exp (-pntExp n * √(log x))`. -/
theorem abs_primePsi_sub_le {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (hn : Module.finrank ℚ K ≤ n) (hno : NoExceptionalZero K n) {x : ℝ} (hx : 3 ≤ x)
    (hlog : pntThreshold n * (Real.log (3 * |(discr K : ℝ)|)) ^ 2 ≤ Real.log x) :
    |primePsi K Set.univ x - x| ≤ pntC n * x * Real.exp (-pntExp n * Real.sqrt (Real.log x)) :=
  abs_primePsi_sub_le_of_noRealZeroIn (zfrConstant_pos n) le_rfl hn hno hx hlog

/-- Existential packaging of Lagarias–Odlyzko Theorem 9.2 (bounded degree, uniform in `|discr K|`,
no exceptional zero). -/
theorem effective_PNT_without_exceptional_zero (n : ℕ) :
    ∃ C > 0, ∃ c' > 0, ∃ C₀ > 0,
      ∀ (K : Type*) [Field K] [NumberField K], Module.finrank ℚ K ≤ n →
        NoExceptionalZero K n →
        ∀ x : ℝ, 3 ≤ x → C₀ * (Real.log (3 * |(discr K : ℝ)|)) ^ 2 ≤ Real.log x →
          |primePsi K Set.univ x - x| ≤ C * x * Real.exp (-c' * Real.sqrt (Real.log x)) :=
  ⟨pntC n, pntC_pos n, pntExp n, pntExp_pos n, pntThreshold n, pntThreshold_pos n,
    fun _ _ _ hn hno _ hx hlog ↦ abs_primePsi_sub_le hn hno hx hlog⟩

/-- **Unconditional Effective Prime Ideal Theorem for any fixed number field `H`** (works even if
`ζ_H` has a real zero close to `1`, by choosing a smaller `H`-dependent zero-free width `c_H`). -/
theorem exists_effective_PNT_fixed (H : Type*) [Field H] [NumberField H] :
    ∃ C > 0, ∃ c' > 0, ∃ X₀ ≥ (3 : ℝ),
      ∀ x : ℝ, X₀ ≤ x →
        |primePsi H Set.univ x - x| ≤ C * x * Real.exp (-c' * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc_pos, hc_le, hno⟩ := exists_noRealZeroIn H (Module.finrank ℚ H)
  let X₀ : ℝ := max 3 (Real.exp (pntThresholdOf c * (Real.log (3 * |(discr H : ℝ)|)) ^ 2))
  refine ⟨pntCOf (Module.finrank ℚ H) c, pntCOf_pos _ hc_pos,
    pntExpOf c, pntExpOf_pos hc_pos, X₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hlog : pntThresholdOf c * (Real.log (3 * |(discr H : ℝ)|)) ^ 2 ≤ Real.log x := by
    have hexp : Real.exp (pntThresholdOf c * (Real.log (3 * |(discr H : ℝ)|)) ^ 2) ≤ x :=
      (le_max_right _ _).trans hx
    exact (Real.le_log_iff_exp_le (by linarith)).mpr hexp
  exact abs_primePsi_sub_le_of_noRealZeroIn hc_pos hc_le le_rfl hno hx3 hlog

end Lib.EffectivePIT
