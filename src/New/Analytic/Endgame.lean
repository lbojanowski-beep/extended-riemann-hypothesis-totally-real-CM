module

public import Mathlib
public import Lib.LFunctions.Basic
public import Statements
public import New.Reduction.NonAbelianFrobenius
public import Lib.LFunctions.Dedekind
public import New.Analytic.Defs
public import New.Analytic.FarCutoff
public import New.Analytic.Interfaces
public import TauCeti.Analysis.LaplaceTransform.Meromorphic
public import TauCeti.Analysis.Meromorphic.ZeroFree
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Riesz.Poles
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.RieszMellin
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealOrCMSubfield

/-!
# Analytic Endgame: One-Sided Mellin Criterion, Galois-CM Closure, and Descent

Connects a one-sided bound on the untwisted Dedekind zeta Riesz remainder `R_{ζ_K}(x)` over `ℕ`
(for Galois CM working fields `K`) directly to the totally real and CM statements
`TotallyRealDedekindZetaZerosOnLine` and `CMDedekindZetaZerosOnLine` in `src/Statements.lean`:

1. **Riesz remainder and integer-to-real extension**:
   * `New.General.Analytic.dedekindZetaRieszRemainder`:
     `R_{ζ_K}(x) = ∑_{1 ≤ n ≤ x} a_K(n) (1/n - 1/x) - log x + 1 + γ_K`,
     matching `TauCeti.LFunctions.RieszMellin` (and `New.Tower.Rhit ℚ K 0`).
   * `New.General.Analytic.abs_dedekindZetaRieszRemainder_sub_le`:
     `|R_{ζ_K}(z) - R_{ζ_K}(y)| ≤ (6 [K : ℚ] + 1) (z - y) / y` for `1 ≤ y ≤ z`.
   * `New.General.Analytic.osb_dedekindZetaRieszRemainder_of_natOSB`: extends an `ℕ`-only one-sided
     bound `NatOSB` to real `New.Tower.OSB`.
   * `New.General.Analytic.lemma_25_1_subtraction`: subtraction inequality (`n m R^χ ≤ D (4 L + 2 I₀)`).

2. **One-sided Mellin criterion**:
   * `New.General.Analytic.zeroFreeRightOf_dedekindZetaC_of_eventually_le`: combines
     `TauCeti.LFunctions.integrableOn_and_integral_rieszSum_normCoeff_vonMangoldt_add_mul_cpow`,
     `TauCeti.LFunctions.exists_pos_meromorphicTrailingCoeffAt_rieszRemainderMellin_dedekindZetaC`,
     and `TauCeti.hasLaplace_toMeromorphicNFOn_of_ae_le_exp` to exclude zeros in `Re s > θ`.
   * `New.General.Analytic.dedekindZetaZerosOnLine_of_osb`,
     `New.General.Analytic.dedekindZetaZerosOnLine_of_natOSB`: deduce `DedekindZetaZerosOnLine K`
     via the functional equation (`New.Tower.dedekindZetaZerosOnLine_of_nonvanishingRightOfHalf`).

3. **Aramata–Brauer Galois descent**:
   * `New.General.Analytic.AramataBrauerHyp`: explicit hypothesis matching
     `Lib.AramataBrauer.aramataBrauer_entire` verbatim.
   * `New.General.Analytic.dedekindZetaZerosOnLine_of_isGalois`: descends `DedekindZetaZerosOnLine`
     along any finite Galois extension `L / K`.

4. **Galois-closure and cyclotomic CM enlargements**:
   * `New.General.Analytic.exists_galois_totallyReal_closure`: every totally real field embeds in a
     Galois totally real number field.
   * `New.General.Analytic.exists_galois_cm_closure`: every CM field embeds in a Galois CM number field.
   * `New.General.Analytic.isGalois_cyclotomic_of_isGalois`,
     `New.General.Analytic.isCMField_cyclotomic_of_isTotallyReal_or_isCMField`: adjoining `ζ_{q₀}`
     (`3 ≤ q₀`) to a Galois totally real or CM field yields a Galois CM field.

5. **Top-level endgame theorems for totally real and CM fields**:
   * `New.General.Analytic.totallyRealDedekindZetaZerosOnLine_of_galoisCM_natOSB`,
     `New.General.Analytic.cmDedekindZetaZerosOnLine_of_galoisCM_natOSB`,
     and enlargement-tolerant variants `*_of_enlargement_natOSB`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory NumberField Real Set Topology
open scoped nonZeroDivisors

namespace New.General.Analytic

/-! ## Section 1: The Dedekind zeta Riesz remainder and integer-to-real extension -/

/-- One-sided bound on `ℕ`: for every `ε > 0`, there is `C : ℝ` such that
`R x ≤ C * x ^ (β₀ - 1 + ε)` for all sufficiently large `x : ℕ`. -/
def NatOSB (R : ℝ → ℝ) (β₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ x : ℕ in Filter.atTop, R (x : ℝ) ≤ C * (x : ℝ) ^ (β₀ - 1 + ε)

/-- The real norm-regrouped ideal von Mangoldt coefficients `a_K(n) = ∑_{N(I) = n} Λ_K(I)` of a
number field `K`. -/
def dedekindVonMangoldtCoeff (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  (TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n).re

/-- The untwisted Dedekind zeta Riesz remainder:
`R_{ζ_K}(x) = ∑_{1 ≤ n ≤ x} a_K(n) (1 / n - 1 / x) - log x + 1 + γ_K`,
where `γ_K = NumberField.eulerKroneckerConstant K`. -/
def dedekindZetaRieszRemainder (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  New.Tower.rieszRemainder (dedekindVonMangoldtCoeff K) 1 (-(1 + NumberField.eulerKroneckerConstant K)) x

/-- The norm-regrouped ideal von Mangoldt coefficients are real-valued. -/
lemma im_normCoeff_vonMangoldt (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n).im = 0 := by
  rw [TauCeti.normCoeff_eq_sum_normFiber]
  simp [TauCeti.IdealArithmeticFunction.vonMangoldt_im]

lemma ofReal_dedekindVonMangoldtCoeff (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (dedekindVonMangoldtCoeff K n : ℂ) =
      TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n :=
  Complex.ext rfl (by simp [im_normCoeff_vonMangoldt])

/-- Pointwise coefficient bound `|a_K(n)| ≤ [K : ℚ] · Λ(n)`. -/
lemma abs_dedekindVonMangoldtCoeff_le (K : Type) [Field K] [NumberField K] (n : ℕ) :
    |dedekindVonMangoldtCoeff K n| ≤
      (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  have h1 : ‖TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n‖ ≤
      (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
    simpa [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_one] using
      TauCeti.IdealArithmeticFunction.norm_normCoeff_vonMangoldtTransform_le
        (K := K) 1 (fun _ _ ↦ by simp) n
  exact (Complex.abs_re_le_norm _).trans h1

/-- Relation to `New.Tower.hitSum ℚ K 0`:
`dedekindZetaRieszRemainder K x = hitSum ℚ K 0 x - log x + 1 + γ_K`. -/
lemma dedekindZetaRieszRemainder_eq_hitSum_sub (K : Type) [Field K] [NumberField K] (x : ℝ) :
    dedekindZetaRieszRemainder K x =
      New.Tower.hitSum ℚ K (0 : 𝓞 ℚ) x - Real.log x + 1 + NumberField.eulerKroneckerConstant K := by
  have hcoeff : New.Tower.idealHitCoeff K (fun I ↦ (New.Tower.quadChar (0 : 𝓞 ℚ)
      (Ideal.relNorm (𝓞 ℚ) I) : ℝ)) = dedekindVonMangoldtCoeff K := by
    ext n
    unfold New.Tower.idealHitCoeff dedekindVonMangoldtCoeff
    have hzero : TauCeti.normCoeff K (TauCeti.IdealArithmeticFunction.vonMangoldtTransform fun A ↦
        ((New.Tower.quadChar (0 : 𝓞 ℚ) (Ideal.relNorm (𝓞 ℚ) (A : Ideal (𝓞 K))) : ℝ) : ℂ)) n = 0 := by
      rw [TauCeti.normCoeff_eq_sum_normFiber]
      refine Finset.sum_eq_zero fun A _ ↦ ?_
      rw [TauCeti.IdealArithmeticFunction.vonMangoldtTransform_apply]
      by_cases htop : (A : Ideal (𝓞 K)) = ⊤
      · have hvm : TauCeti.IdealArithmeticFunction.vonMangoldt A = 0 := by
          apply TauCeti.IdealArithmeticFunction.vonMangoldt_eq_zero_of_not_isPrimePow
          rw [htop]
          rintro ⟨P, k, hP, hk, hpow⟩
          have hle : P ≤ ⊤ := le_top
          have htop_le : (⊤ : Ideal (𝓞 K)) ≤ P := by
            calc (⊤ : Ideal (𝓞 K)) = P ^ k := hpow.symm
              _ ≤ P := Ideal.pow_le_self hk.ne'
          exact hP.not_isUnit (Ideal.isUnit_iff.mpr (le_antisymm hle htop_le))
        simp [hvm]
      · have hrel_ne : Ideal.relNorm (𝓞 ℚ) (A : Ideal (𝓞 K)) ≠ ⊤ := by
          intro hrel_top
          have h1 : Ideal.absNorm (A : Ideal (𝓞 K)) = 1 := by
            rw [← Ideal.absNorm_relNorm (𝓞 ℚ), hrel_top, Ideal.absNorm_top]
          exact htop (Ideal.absNorm_eq_one_iff.mp h1)
        have hq0 : New.Tower.quadChar (0 : 𝓞 ℚ) (Ideal.relNorm (𝓞 ℚ) (A : Ideal (𝓞 K))) = 0 := by
          classical
          set J : Ideal (𝓞 ℚ) := Ideal.relNorm (𝓞 ℚ) (A : Ideal (𝓞 K))
          have hne_bot : J ≠ ⊥ :=
            Ideal.relNorm_eq_bot_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp A.2)
          unfold New.Tower.quadChar
          rw [ite_eq_right (fun h ↦ hne_bot h)]
          have hnf_ne : UniqueFactorizationMonoid.normalizedFactors J ≠ 0 := by
            intro h0
            have hassoc : Associated (1 : Ideal (𝓞 ℚ)) J := by
              have hp := UniqueFactorizationMonoid.prod_normalizedFactors hne_bot
              rwa [h0, Multiset.prod_zero] at hp
            exact hrel_ne (Ideal.isUnit_iff.mp (hassoc.isUnit_iff.mp isUnit_one))
          obtain ⟨Q, hQ_mem⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
          have hQ_prime : Prime Q :=
            UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ_mem
          have hQ_max : Q.IsMaximal := (Ideal.isPrime_of_prime hQ_prime).isMaximal hQ_prime.ne_zero
          have hQ0 : New.Tower.quadCharPrime (0 : 𝓞 ℚ) Q = 0 := by
            unfold New.Tower.quadCharPrime
            rw [dite_eq_left hQ_max, ite_eq_left Q.zero_mem]
          exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨Q, hQ_mem, hQ0⟩)
        simp [hq0]
    rw [hzero, Complex.zero_re, sub_zero]
  rw [dedekindZetaRieszRemainder, New.Tower.rieszRemainder, New.Tower.hitSum_eq_idealHitSum,
    New.Tower.idealHitSum_eq_rieszWeightedSum, hcoeff]
  ring

/-- Relation to `New.Tower.Rhit ℚ K 0` when `hitConst ℚ K 0 = -(1 + γ_K)`. -/
lemma dedekindZetaRieszRemainder_eq_Rhit_zero_of_hitConst_eq (K : Type) [Field K] [NumberField K]
    (hc : New.Tower.hitConst ℚ K (0 : 𝓞 ℚ) = -(1 + NumberField.eulerKroneckerConstant K)) (x : ℝ) :
    dedekindZetaRieszRemainder K x = New.Tower.Rhit ℚ K (0 : 𝓞 ℚ) x := by
  rw [dedekindZetaRieszRemainder_eq_hitSum_sub, New.Tower.Rhit, hc]
  ring

/-- Exact identification of `y * R_{ζ_K}(y)` with the integrand of
`TauCeti.LFunctions.integrableOn_and_integral_rieszSum_normCoeff_vonMangoldt_add_mul_cpow`. -/
lemma ofReal_mul_dedekindZetaRieszRemainder_eq (K : Type) [Field K] [NumberField K]
    {y : ℝ} (hy : 0 < y) :
    ((y * dedekindZetaRieszRemainder K y : ℝ) : ℂ) =
      TauCeti.rieszSum (TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt) y +
        ((1 + (NumberField.eulerKroneckerConstant K : ℂ)) * (y : ℂ) - (y : ℂ) * Real.log y) := by
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hfun : (fun n ↦ (dedekindVonMangoldtCoeff K n : ℂ)) =
      TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt :=
    funext (ofReal_dedekindVonMangoldtCoeff K)
  have hws := New.Tower.rieszWeightedSum_eq_rieszSum_div (dedekindVonMangoldtCoeff K) y
  rw [hfun] at hws
  unfold dedekindZetaRieszRemainder New.Tower.rieszRemainder
  push_cast
  rw [hws]
  field_simp [hy_ne]
  ring

/-- Slow variation (`R'_{ζ_K}(x) = O_K(x⁻¹)`): for `1 ≤ y ≤ z`,
`|R_{ζ_K}(z) - R_{ζ_K}(y)| ≤ (6 [K : ℚ] + 1) * ((z - y) / y)`. -/
theorem abs_dedekindZetaRieszRemainder_sub_le (K : Type) [Field K] [NumberField K]
    {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |dedekindZetaRieszRemainder K z - dedekindZetaRieszRemainder K y| ≤
      (6 * (Module.finrank ℚ K : ℝ) + 1) * ((z - y) / y) := by
  have h := New.Tower.abs_rieszRemainder_sub_le (C₀ := (Module.finrank ℚ K : ℝ))
    (by positivity) (abs_dedekindVonMangoldtCoeff_le K) 1
    (-(1 + NumberField.eulerKroneckerConstant K)) hy hyz
  simpa only [dedekindZetaRieszRemainder, abs_one] using h

/-- **Integer-to-real extension**: an eventual one-sided bound on `R_{ζ_K}(n)` over
`n : ℕ` at exponent `β₀ ≥ 0` implies the real one-sided bound `New.Tower.OSB` at `β₀`. -/
theorem osb_dedekindZetaRieszRemainder_of_natOSB (K : Type) [Field K] [NumberField K]
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (hnat : NatOSB (dedekindZetaRieszRemainder K) β₀) :
    New.Tower.OSB (dedekindZetaRieszRemainder K) β₀ := by
  intro ε hε
  obtain ⟨C, hC⟩ := hnat ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC
  let C' : ℝ := max C 0
  let L : ℝ := 6 * (Module.finrank ℚ K : ℝ) + 1
  let K_scale : ℝ := max ((2 : ℝ) ^ (1 - β₀)) 1
  refine ⟨C' * K_scale + 2 * L, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (N₀ : ℝ) 2)] with x hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  set n : ℕ := ⌊x⌋₊
  have hn_ge_N₀ : N₀ ≤ n := Nat.le_floor (le_trans (le_max_left _ _) hx)
  have hn_ge_2 : (2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.le_floor hx2 : 2 ≤ n)
  have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_n1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hhalf : x / 2 ≤ (n : ℝ) := by linarith
  -- Bound `R(x) - R(n)` via slow variation: `≤ L * (1 / n) ≤ 2 L / x ≤ 2 L * x ^ (β₀ - 1 + ε)`.
  have hdiff_le : dedekindZetaRieszRemainder K x - dedekindZetaRieszRemainder K (n : ℝ) ≤
      2 * L * x ^ (β₀ - 1 + ε) := by
    have h1 := (le_abs_self _).trans (abs_dedekindZetaRieszRemainder_sub_le K hn_ge_1 hn_le_x)
    have h2 : (x - (n : ℝ)) / (n : ℝ) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h3 : 1 / (n : ℝ) ≤ 2 / x := by
      rw [div_le_div_iff₀ hn_pos hx_pos]
      linarith
    have h4 : (2 : ℝ) / x = 2 * x ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have h5 : x ^ (-1 : ℝ) ≤ x ^ (β₀ - 1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc dedekindZetaRieszRemainder K x - dedekindZetaRieszRemainder K (n : ℝ)
        ≤ L * ((x - (n : ℝ)) / (n : ℝ)) := h1
      _ ≤ L * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ L * (2 / x) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * L * x ^ (-1 : ℝ) := by rw [h4]; ring
      _ ≤ 2 * L * x ^ (β₀ - 1 + ε) := mul_le_mul_of_nonneg_left h5 (by positivity)
  -- Bound `R(n) ≤ C' * n ^ (β₀ - 1 + ε) ≤ C' * K_scale * x ^ (β₀ - 1 + ε)`.
  have hrpow_cmp : (n : ℝ) ^ (β₀ - 1 + ε) ≤ K_scale * x ^ (β₀ - 1 + ε) := by
    rcases le_or_gt (β₀ - 1 + ε) 0 with hexp | hexp
    · have h_mon : (n : ℝ) ^ (β₀ - 1 + ε) ≤ (x / 2) ^ (β₀ - 1 + ε) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf hexp
      have h_div : (x / 2) ^ (β₀ - 1 + ε) = (2 : ℝ) ^ (1 - β₀ - ε) * x ^ (β₀ - 1 + ε) := by
        rw [Real.div_rpow hx_pos.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity), mul_comm]
        congr 2
        ring
      have h_pow : (2 : ℝ) ^ (1 - β₀ - ε) ≤ (2 : ℝ) ^ (1 - β₀) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (n : ℝ) ^ (β₀ - 1 + ε)
          ≤ (2 : ℝ) ^ (1 - β₀ - ε) * x ^ (β₀ - 1 + ε) := h_div ▸ h_mon
        _ ≤ (2 : ℝ) ^ (1 - β₀) * x ^ (β₀ - 1 + ε) :=
            mul_le_mul_of_nonneg_right h_pow (Real.rpow_nonneg hx_pos.le _)
        _ ≤ K_scale * x ^ (β₀ - 1 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _)
    · have h_mon : (n : ℝ) ^ (β₀ - 1 + ε) ≤ x ^ (β₀ - 1 + ε) :=
        Real.rpow_le_rpow hn_pos.le hn_le_x hexp.le
      calc (n : ℝ) ^ (β₀ - 1 + ε)
          ≤ 1 * x ^ (β₀ - 1 + ε) := by simpa using h_mon
        _ ≤ K_scale * x ^ (β₀ - 1 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
  have hRn_le : dedekindZetaRieszRemainder K (n : ℝ) ≤ C' * K_scale * x ^ (β₀ - 1 + ε) := by
    calc dedekindZetaRieszRemainder K (n : ℝ)
        ≤ C * (n : ℝ) ^ (β₀ - 1 + ε) := hN₀ n hn_ge_N₀
      _ ≤ C' * (n : ℝ) ^ (β₀ - 1 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ C' * (K_scale * x ^ (β₀ - 1 + ε)) :=
          mul_le_mul_of_nonneg_left hrpow_cmp (le_max_right C 0)
      _ = C' * K_scale * x ^ (β₀ - 1 + ε) := by ring
  linarith

/-- **Subtraction on one tuple**:
if `A, L ≥ 0`, `n ≤ D`, `D (A - 3 L) ≤ Cov + 2 Ind`, `Cov ≤ n (A - m R + L)`, and
`Ind ≤ D I₀`, then `n m R ≤ D (4 L + 2 I₀)`. -/
theorem lemma_25_1_subtraction {A L I₀ m R Cov Ind n D : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hnD : n ≤ D)
    (hlower : D * (A - 3 * L) ≤ Cov + 2 * Ind)
    (hCov : Cov ≤ n * (A - m * R + L))
    (hInd : Ind ≤ D * I₀) :
    n * m * R ≤ D * (4 * L + 2 * I₀) := by
  have h1 : D * (A - 3 * L) ≤ n * (A - m * R + L) + 2 * (D * I₀) := by linarith
  have h2 : (n - D) * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hnD) hA
  have h3 : (n + 3 * D) * L ≤ 4 * D * L := mul_le_mul_of_nonneg_right (by linarith) hL
  nlinarith

/-! ## Section 2: One-sided Mellin criterion -/

/-- Laplace transform of `u ↦ exp u · R_{ζ_K}(exp u)` on `(0, ∞)` equals
`TauCeti.rieszRemainderMellin (dedekindZetaC K) s` for `1 < Re s`. -/
theorem hasLaplace_exp_mul_dedekindZetaRieszRemainder (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    TauCeti.HasLaplace
      (fun u : ℝ ↦ ((Real.exp u * dedekindZetaRieszRemainder K (Real.exp u) : ℝ) : ℂ))
      s (TauCeti.rieszRemainderMellin (TauCeti.LFunctions.dedekindZetaC K) s) := by
  obtain ⟨hM_int, hM_eq⟩ :=
    TauCeti.LFunctions.integrableOn_and_integral_rieszSum_normCoeff_vonMangoldt_add_mul_cpow K hs
  let g : ℝ → ℂ := fun y ↦
    (TauCeti.rieszSum (TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt) y +
      ((1 + (NumberField.eulerKroneckerConstant K : ℂ)) * (y : ℂ) - (y : ℂ) * Real.log y)) *
      (y : ℂ) ^ (-s - 1)
  have h_sub (u : ℝ) :
      Real.exp u • g (Real.exp u) =
        Complex.exp (-s * (u : ℂ)) •
          ((Real.exp u * dedekindZetaRieszRemainder K (Real.exp u) : ℝ) : ℂ) := by
    dsimp only [g]
    rw [← ofReal_mul_dedekindZetaRieszRemainder_eq K (Real.exp_pos u), Complex.real_smul,
      smul_eq_mul]
    have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
    have hcpow : ((Real.exp u : ℂ)) ^ (-s - 1) =
        ((Real.exp u : ℂ))⁻¹ * Complex.exp (-s * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log (Real.exp_pos u).le,
        Real.log_exp, show (-s - 1 : ℂ) = (-1 : ℂ) + (-s) by ring, mul_add, Complex.exp_add]
      have h1 : Complex.exp ((u : ℂ) * (-1)) = ((Real.exp u : ℂ))⁻¹ := by
        rw [mul_neg_one, Complex.exp_neg, Complex.ofReal_exp]
      rw [h1]
      ring_nf
    rw [hcpow]
    field_simp [hexp_ne]
  have h_int_exp : IntegrableOn (fun u : ℝ ↦ Real.exp u • g (Real.exp u)) (Set.Ioi 0) := by
    rwa [← Real.exp_zero, ← MeasureTheory.integrableOn_comp_exp_Ioi] at hM_int
  have h_eq_exp : ∫ u in Set.Ioi (0 : ℝ), Real.exp u • g (Real.exp u) =
      TauCeti.rieszRemainderMellin (TauCeti.LFunctions.dedekindZetaC K) s := by
    rw [MeasureTheory.integral_comp_exp_Ioi, Real.exp_zero]
    exact hM_eq
  refine TauCeti.HasLaplace.intro ?_ ?_
  · exact h_int_exp.congr (.of_forall h_sub)
  · rw [← h_eq_exp]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (h_sub u).symm

/-- **One-sided Mellin criterion for `ζ_K`**:
for any `0 ≤ θ` and `C : ℝ`, if `R_{ζ_K}(x) ≤ C * x ^ (θ - 1)` for all sufficiently large real
`x`, then `dedekindZetaC K` is zero-free on `Re s > θ`. -/
theorem zeroFreeRightOf_dedekindZetaC_of_eventually_le (K : Type) [Field K] [NumberField K]
    {θ C : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ᶠ x : ℝ in Filter.atTop, dedekindZetaRieszRemainder K x ≤ C * x ^ (θ - 1)) :
    TauCeti.ZeroFreeRightOf θ (TauCeti.LFunctions.dedekindZetaC K) := by
  have hmul : ∀ᶠ x : ℝ in Filter.atTop,
      x * dedekindZetaRieszRemainder K x ≤ C * x ^ θ := by
    filter_upwards [h, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hxpos
    have hpow : x * x ^ (θ - 1) = x ^ θ := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      ring_nf
    calc x * dedekindZetaRieszRemainder K x
        ≤ x * (C * x ^ (θ - 1)) := mul_le_mul_of_nonneg_left hx hxpos.le
      _ = C * (x * x ^ (θ - 1)) := by ring
      _ = C * x ^ θ := by rw [hpow]
  obtain ⟨u₀, hg⟩ := TauCeti.exists_ae_le_exp_of_eventually_le_rpow hmul
  have hF : MeromorphicOn
      (TauCeti.rieszRemainderMellin (TauCeti.LFunctions.dedekindZetaC K))
      {s : ℂ | θ < s.re} :=
    (TauCeti.meromorphicNFOn_rieszRemainderMellin _).meromorphicOn.mono_set (Set.subset_univ _)
  have hsign : ∀ β ∈ Set.Ioc θ (1 : ℝ),
      meromorphicOrderAt
        (TauCeti.rieszRemainderMellin (TauCeti.LFunctions.dedekindZetaC K)) (β : ℂ) < 0 →
      0 ≤ (meromorphicTrailingCoeffAt
        (TauCeti.rieszRemainderMellin (TauCeti.LFunctions.dedekindZetaC K)) (β : ℂ)).re := by
    intro β hβ hpole
    obtain ⟨c, hc_pos, hc_eq⟩ :=
      TauCeti.LFunctions.exists_pos_meromorphicTrailingCoeffAt_rieszRemainderMellin_dedekindZetaC
        K (hθ.trans_lt hβ.1) hpole
    rw [hc_eq, Complex.ofReal_re]
    exact hc_pos.le
  have hnopole := (TauCeti.hasLaplace_toMeromorphicNFOn_of_ae_le_exp hg hF
    (fun _ hs ↦ hasLaplace_exp_mul_dedekindZetaRieszRemainder K hs) hsign).1
  rw [TauCeti.zeroFreeRightOf_iff]
  intro s hs
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (hθ.trans_lt hs)
  rw [← not_lt, ← TauCeti.LFunctions.meromorphicOrderAt_rieszRemainderMellin_dedekindZetaC_neg_iff
    K hs0, not_lt]
  exact hnopole s hs

/-- From real `OSB (dedekindZetaRieszRemainder K) (1 / 2)` deduce
`DedekindZetaNonvanishingRightOfHalf K`. -/
theorem dedekindZetaNonvanishingRightOfHalf_of_osb (K : Type) [Field K] [NumberField K]
    (hosb : New.Tower.OSB (dedekindZetaRieszRemainder K) (1 / 2)) :
    DedekindZetaNonvanishingRightOfHalf K := by
  refine ⟨TauCeti.LFunctions.dedekindZetaC K, (New.Tower.dedekindZeta_hasContinuation K).1,
    (New.Tower.dedekindZeta_hasContinuation K).2, fun s hs hs1 ↦ ?_⟩
  set θ : ℝ := (1 / 2 + s.re) / 2
  have hε : 0 < θ - 1 / 2 := by dsimp [θ]; linarith
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ_lt : θ < s.re := by dsimp [θ]; linarith
  obtain ⟨C, hC⟩ := hosb (θ - 1 / 2) hε
  have hbound : ∀ᶠ x : ℝ in Filter.atTop, dedekindZetaRieszRemainder K x ≤ C * x ^ (θ - 1) := by
    filter_upwards [hC] with x hx
    rwa [show (1 / 2 : ℝ) - 1 + (θ - 1 / 2) = θ - 1 by ring] at hx
  have hzf := zeroFreeRightOf_dedekindZetaC_of_eventually_le K hθ_nonneg hbound
  have hle : meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC K) s ≤ 0 :=
    (TauCeti.zeroFreeRightOf_iff.mp hzf) s hθ_lt
  exact (TauCeti.LFunctions.analyticAt_dedekindZetaC K hs1).meromorphicOrderAt_nonpos_iff.mp hle

/-- From real `OSB (dedekindZetaRieszRemainder K) (1 / 2)` deduce `DedekindZetaZerosOnLine K`. -/
theorem dedekindZetaZerosOnLine_of_osb (K : Type) [Field K] [NumberField K]
    (hosb : New.Tower.OSB (dedekindZetaRieszRemainder K) (1 / 2)) :
    DedekindZetaZerosOnLine K :=
  New.Tower.dedekindZetaZerosOnLine_of_nonvanishingRightOfHalf K
    (dedekindZetaNonvanishingRightOfHalf_of_osb K hosb)

/-- From `ℕ`-only `NatOSB (dedekindZetaRieszRemainder K) (1 / 2)` deduce
`DedekindZetaZerosOnLine K` (via the Mellin criterion and integer-to-real extension). -/
theorem dedekindZetaZerosOnLine_of_natOSB (K : Type) [Field K] [NumberField K]
    (hnat : NatOSB (dedekindZetaRieszRemainder K) (1 / 2)) :
    DedekindZetaZerosOnLine K :=
  dedekindZetaZerosOnLine_of_osb K
    (osb_dedekindZetaRieszRemainder_of_natOSB K (by norm_num) hnat)

/-! ## Section 3: Aramata–Brauer Galois descent -/

/-- Explicit Aramata–Brauer theorem hypothesis, matching `Lib.AramataBrauer.aramataBrauer_entire`
verbatim: for every finite Galois extension `L / K` of number fields, `ζ_L / ζ_K` is entire. -/
def AramataBrauerHyp : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, s ≠ 1 →
        TauCeti.LFunctions.dedekindZetaC L s = TauCeti.LFunctions.dedekindZetaC K s * g s) ∧
      (∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * g s)

/-- **Half-plane descent**: under `AramataBrauerHyp`,
`DedekindZetaNonvanishingRightOfHalf L → DedekindZetaNonvanishingRightOfHalf K` for finite
Galois `L / K`. -/
theorem dedekindZetaNonvanishingRightOfHalf_of_isGalois (hAB : AramataBrauerHyp)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (hL : DedekindZetaNonvanishingRightOfHalf L) :
    DedekindZetaNonvanishingRightOfHalf K := by
  rcases hL with ⟨fL, hfL_diff, hfL_eq, hfL_ne⟩
  have hEq := New.Tower.dedekindZeta_continuation_eq_dedekindZetaC L hfL_diff hfL_eq
  obtain ⟨g, _, hmul, _⟩ := hAB K L
  refine ⟨TauCeti.LFunctions.dedekindZetaC K, (New.Tower.dedekindZeta_hasContinuation K).1,
    (New.Tower.dedekindZeta_hasContinuation K).2, fun s hs hs1 ↦ ?_⟩
  have hL_ne : TauCeti.LFunctions.dedekindZetaC L s ≠ 0 := by
    rw [← hEq (Set.mem_compl_singleton_iff.mpr hs1)]
    exact hfL_ne s hs hs1
  rw [hmul s hs1] at hL_ne
  exact left_ne_zero_of_mul hL_ne

/-- **Critical-line descent**: under `AramataBrauerHyp`,
`DedekindZetaZerosOnLine L → DedekindZetaZerosOnLine K` for finite Galois `L / K`. -/
theorem dedekindZetaZerosOnLine_of_isGalois (hAB : AramataBrauerHyp)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (hL : DedekindZetaZerosOnLine L) :
    DedekindZetaZerosOnLine K := by
  rcases hL with ⟨fL, hfL_diff, hfL_eq, hfL_line⟩
  have hEq := New.Tower.dedekindZeta_continuation_eq_dedekindZetaC L hfL_diff hfL_eq
  obtain ⟨g, _, hmul, _⟩ := hAB K L
  refine ⟨TauCeti.LFunctions.dedekindZetaC K, (New.Tower.dedekindZeta_hasContinuation K).1,
    (New.Tower.dedekindZeta_hasContinuation K).2, fun s hs0 hs1 hzero ↦ ?_⟩
  have hL_zero : fL s = 0 := by
    rw [hEq (Set.mem_compl_singleton_iff.mpr hs1), hmul s hs1, hzero, zero_mul]
  exact hfL_line s hs0 hs1 hL_zero

/-! ## Section 4: Galois-closure and cyclotomic CM enlargements -/

section GaloisClosures

open IntermediateField TauCeti.NumberField

/-- Helper: transport `IsTotallyReal` along a `ℚ`-algebra isomorphism. -/
private lemma isTotallyReal_of_algEquiv {A B : Type*} [Field A] [Field B] [Algebra ℚ A]
    [Algebra ℚ B] [IsTotallyReal A] (e : A ≃ₐ[ℚ] B) : IsTotallyReal B :=
  IsTotallyReal.ofRingEquiv e.toRingEquiv

/-- Helper: transport `IsCMField` along a `ℚ`-algebra isomorphism. -/
private lemma isCMField_of_algEquiv {A B : Type*} [Field A] [NumberField A] [Field B]
    [NumberField B] [IsCMField A] (e : A ≃ₐ[ℚ] B) : IsCMField B := by
  let σ : Gal(B/ℚ) := e.symm.trans ((New.General.cmComplexConjRat A).trans e)
  have hσ1 : σ ≠ 1 := by
    intro h1
    apply IsCMField.complexConj_ne_one A
    ext x
    have hval := congrArg (fun f : Gal(B/ℚ) ↦ e.symm (f (e x))) h1
    simpa [σ] using hval
  refine TauCeti.NumberField.isCMField_of_forall_isConj hσ1 fun φ ↦ ?_
  ext x
  change star (φ x) = φ (e (IsCMField.complexConj A (e.symm x)))
  have h := IsCMField.complexEmbedding_complexConj A (φ.comp e.toRingHom) (e.symm x)
  change φ (e (IsCMField.complexConj A (e.symm x))) = star (φ (e (e.symm x))) at h
  rw [e.apply_symm_apply] at h
  exact h.symm

/-- **Galois closure of a totally real field**: every totally real number field `F`
embeds in a Galois totally real number field `K` (`[IsGalois ℚ K]` and `[IsGalois F K]`). -/
theorem exists_galois_totallyReal_closure (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
      (_ : Algebra F K) (_ : IsGalois ℚ K), IsGalois F K := by
  let Ω := AlgebraicClosure ℚ
  let ι : F →ₐ[ℚ] Ω := IsAlgClosed.lift
  let E : IntermediateField ℚ Ω := ι.fieldRange
  have : FiniteDimensional ℚ E :=
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ E Ω
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := ⟨⟩
  let f₀ : F →ₐ[ℚ] M := ι.codRestrict M.toSubalgebra fun x ↦
    (IntermediateField.le_normalClosure E) ⟨x, rfl⟩
  let _ : Algebra F M := f₀.toRingHom.toAlgebra
  have : IsScalarTower ℚ F M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (f₀.commutes x).symm
  have : IsGalois F M := IsGalois.tower_top_of_isGalois ℚ F M
  -- Every conjugate `σ(E)` is totally real, so `M = normalClosure ℚ E Ω` is totally real.
  have : IsTotallyReal M := by
    have hconj : ∀ c ∈ complexConjugations Ω, ∀ x : M, c (x : Ω) = (x : Ω) := by
      intro c hc x
      have hM_le : M ≤ IntermediateField.fixedField (Subgroup.zpowers c) := by
        rw [normalClosure_le_iff]
        intro σ
        rintro _ ⟨⟨y, ⟨z, rfl⟩⟩, rfl⟩
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        rw [Subgroup.mem_zpowers_iff] at hg
        obtain ⟨k, rfl⟩ := hg
        have hfix : c (σ ⟨ι z, ⟨z, rfl⟩⟩) = σ ⟨ι z, ⟨z, rfl⟩⟩ :=
          apply_eq_of_isTotallyReal hc (σ.toRingHom.comp ι.rangeRestrict.toRingHom) z
        have hfix_zpow : ∀ n : ℤ, (c ^ n) (σ ⟨ι z, ⟨z, rfl⟩⟩) = σ ⟨ι z, ⟨z, rfl⟩⟩ := by
          intro n
          have hsq : c * c = 1 := mul_self_eq_one_of_mem_complexConjugations hc
          obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
          · induction m with
            | zero => simp
            | succ m ih =>
              rw [Int.natCast_succ, zpow_add, zpow_one, AlgEquiv.mul_apply, hfix, ih]
          · have hinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hsq
            rw [zpow_neg, ← inv_zpow, hinv]
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Int.natCast_succ, zpow_add, zpow_one, AlgEquiv.mul_apply, hfix, ih]
        exact hfix_zpow k
      exact (IntermediateField.mem_fixedField_iff _ _).mp (hM_le x.2) c (Subgroup.mem_zpowers c)
    refine ⟨fun w ↦ ?_⟩
    obtain ⟨ιΩ, hιΩ⟩ : ∃ ιΩ : Ω →+* ℂ, ιΩ.comp M.val.toRingHom = w.embedding := by
      have : Algebra.IsAlgebraic M Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) M
      exact ⟨ComplexEmbedding.lift Ω w.embedding, ComplexEmbedding.lift_comp_algebraMap Ω w.embedding⟩
    obtain ⟨c, hc⟩ := exists_isConj ιΩ
    rw [InfinitePlace.isReal_iff]
    ext x
    rw [← hιΩ, RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq]
    have h1 : ιΩ (c (x : Ω)) = star (ιΩ (x : Ω)) := hc.eq (x : Ω)
    rw [hconj c (mem_complexConjugations_iff.mpr ⟨ιΩ, hc⟩) x] at h1
    simpa [Complex.star_def] using h1.symm
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Galois closure of a CM field**: every CM field `E` embeds in a Galois CM number
field `K` (`[IsGalois ℚ K]` and `[IsGalois E K]`). -/
theorem exists_galois_cm_closure (E : Type) [Field E] [NumberField E] [IsCMField E] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K)
      (_ : Algebra E K) (_ : IsGalois ℚ K), IsGalois E K := by
  let Ω := AlgebraicClosure ℚ
  let ι : E →ₐ[ℚ] Ω := IsAlgClosed.lift
  let E' : IntermediateField ℚ Ω := ι.fieldRange
  have : FiniteDimensional ℚ E' :=
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ E' Ω
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := ⟨⟩
  let f₀ : E →ₐ[ℚ] M := ι.codRestrict M.toSubalgebra fun x ↦
    (IntermediateField.le_normalClosure E') ⟨x, rfl⟩
  let _ : Algebra E M := f₀.toRingHom.toAlgebra
  have : IsScalarTower ℚ E M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (f₀.commutes x).symm
  have : IsGalois E M := IsGalois.tower_top_of_isGalois ℚ E M
  have hM_le : M ≤ IntermediateField.fixedField (cmSubgroup Ω) := by
    rw [normalClosure_le_iff]
    intro σ
    rintro _ ⟨⟨y, ⟨z, rfl⟩⟩, rfl⟩
    rw [mem_fixedField_cmSubgroup_iff]
    intro c₁ hc₁ c₂ hc₂
    exact (isTotallyReal_or_isCMField_iff (σ.toRingHom.comp ι.rangeRestrict.toRingHom)).mp
      (.inr inferInstance) c₁ hc₁ c₂ hc₂ z
  have hM_or : IsTotallyReal M ∨ IsCMField M :=
    (isTotallyReal_or_isCMField_iff M.val.toRingHom).mpr fun c₁ hc₁ c₂ hc₂ x ↦
      mem_fixedField_cmSubgroup_iff.mp (hM_le x.2) c₁ hc₁ c₂ hc₂
  have : IsTotallyComplex M := isTotallyComplex_of_algebra E M
  have : IsCMField M := hM_or.resolve_left IsTotallyComplex.not_isTotallyReal
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Every cyclotomic field over `ℚ` of level `q₀ ≥ 3` is a CM field. -/
theorem isCMField_of_isCyclotomicExtension_rat (K : Type*) [Field K] [NumberField K]
    (q₀ : ℕ) (hq₀ : 3 ≤ q₀) [IsCyclotomicExtension {q₀} ℚ K] : IsCMField K := by
  have : NeZero q₀ := ⟨by omega⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q₀} ℚ K
  have hζ_ex := IsCyclotomicExtension.zeta_spec q₀ ℚ K
  set ζ : K := IsCyclotomicExtension.zeta q₀ ℚ K
  -- First show `K` is totally complex (since `ζ` is a primitive `q₀`-th root of unity, `q₀ ≥ 3`).
  have : IsTotallyComplex K := by
    refine ⟨fun w ↦ ?_⟩
    rw [InfinitePlace.isComplex_iff]
    intro hreal
    have hconj : star (w.embedding ζ) = w.embedding ζ := by
      have h1 := congrArg (fun f : K →+* ℂ ↦ f ζ) hreal
      simpa [ComplexEmbedding.conjugate_coe_eq] using h1
    have hprim : IsPrimitiveRoot (w.embedding ζ) q₀ := hζ_ex.map_of_injective w.embedding.injective
    have hnorm1 : ‖w.embedding ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by omega)
    have hsq1 : (w.embedding ζ) ^ 2 = 1 := by
      have hmul : w.embedding ζ * star (w.embedding ζ) = 1 := by
        simp [Complex.star_def, Complex.mul_conj', hnorm1]
      rw [hconj, ← sq] at hmul
      exact hmul
    have hdvd : q₀ ∣ 2 := hprim.dvd_of_pow_eq_one 2 hsq1
    have hle : q₀ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- Next show `cmSubgroup Ω` fixes `ι(K)` using `c (ι ζ) = (ι ζ)⁻¹` for every `c ∈ complexConjugations Ω`.
  let Ω := AlgebraicClosure ℚ
  let ι : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  have h_or : IsTotallyReal K ∨ IsCMField K := by
    rw [isTotallyReal_or_isCMField_iff ι.toRingHom]
    intro c₁ hc₁ c₂ hc₂ x
    have h_root : ∀ r : K, r ^ q₀ = 1 → c₁ (c₂ (ι r)) = ι r := by
      intro r hr
      have hact : ∀ c ∈ complexConjugations Ω, c (ι r) = (ι r)⁻¹ := by
        intro c hc
        rw [mem_complexConjugations_iff] at hc
        rcases hc with ⟨φ, hφ⟩
        apply φ.injective
        rw [hφ.eq, Complex.star_def, map_inv₀]
        have hpow : (φ (ι r)) ^ q₀ = 1 := by rw [← map_pow, ← map_pow, hr, map_one, map_one]
        exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hpow (by omega))).symm
      rw [hact c₂ hc₂, map_inv₀, hact c₁ hc₁, inv_inv]
    let S : Set K := {r : K | ∃ n ∈ ({q₀} : Set ℕ), n ≠ 0 ∧ r ^ n = 1}
    have hx : x ∈ Algebra.adjoin ℚ S :=
      ((IsCyclotomicExtension.iff_adjoin_eq_top {q₀} ℚ K).mp inferInstance).2 ▸ trivial
    refine Algebra.adjoin_induction
      (p := fun y _ ↦ c₁ (c₂ (ι y)) = ι y)
      (fun r hr ↦ ?_)
      (fun q ↦ by simp)
      (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) hx
    rcases hr with ⟨n, hn, _, hpow⟩
    rw [Set.mem_singleton_iff.mp hn] at hpow
    exact h_root r hpow
  exact h_or.resolve_left IsTotallyComplex.not_isTotallyReal

/-- If `K / ℚ` is finite Galois and `q₀ ≠ 0`, then `CyclotomicField q₀ K / ℚ` is Galois. -/
theorem isGalois_cyclotomic_of_isGalois (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (q₀ : ℕ) [NeZero q₀] :
    IsGalois ℚ (CyclotomicField q₀ K) := by
  let L := CyclotomicField q₀ K
  have : NumberField L := New.Tower.numberField_cyclotomic K q₀
  let K₁ : IntermediateField ℚ L := (IsScalarTower.toAlgHom ℚ K L).fieldRange
  let eK : K ≃ₐ[ℚ] K₁ := AlgEquiv.ofBijective (IsScalarTower.toAlgHom ℚ K L).rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective _⟩
  have : IsGalois ℚ K₁ := (eK.transfer_galois).1 inferInstance
  let S : Set L := {x : L | ∃ n ∈ ({q₀} : Set ℕ), n ≠ 0 ∧ x ^ n = 1}
  let K₂ : IntermediateField ℚ L := IntermediateField.adjoin ℚ S
  have hprim : ∀ n ∈ ({q₀} : Set ℕ), n ≠ 0 → ∃ r : L, IsPrimitiveRoot r n := by
    rintro n hn _
    rw [Set.mem_singleton_iff.mp hn]
    exact ⟨IsCyclotomicExtension.zeta q₀ K L, IsCyclotomicExtension.zeta_spec q₀ K L⟩
  have : IsCyclotomicExtension {q₀} ℚ K₂ :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot {q₀} ℚ L hprim
  have : IsGalois ℚ K₂ := IsCyclotomicExtension.isGalois {q₀} ℚ K₂
  have hsup_top : K₁ ⊔ K₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K S :=
      ((IsCyclotomicExtension.iff_adjoin_eq_top {q₀} K L).1 inferInstance).2 ▸ trivial
    refine Algebra.adjoin_induction
      (p := fun y _ ↦ y ∈ (K₁ ⊔ K₂ : IntermediateField ℚ L))
      (fun y hy ↦ (le_sup_right : K₂ ≤ K₁ ⊔ K₂) (IntermediateField.subset_adjoin ℚ S hy))
      (fun c ↦ (le_sup_left : K₁ ≤ K₁ ⊔ K₂) ⟨c, rfl⟩)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hx
  have : IsGalois ℚ ↥(K₁ ⊔ K₂) := ⟨⟩
  let eTop : ↥(K₁ ⊔ K₂) ≃ₐ[ℚ] L :=
    (IntermediateField.equivOfEq hsup_top).trans IntermediateField.topEquiv
  exact (eTop.transfer_galois).1 inferInstance

/-- Adjoining `ζ_{q₀}` (`3 ≤ q₀`) to a totally real or CM number field `K` yields a CM field. -/
theorem isCMField_cyclotomic_of_isTotallyReal_or_isCMField (K : Type) [Field K] [NumberField K]
    (hK : IsTotallyReal K ∨ IsCMField K) (q₀ : ℕ) (hq₀ : 3 ≤ q₀) :
    haveI : NeZero q₀ := ⟨by omega⟩
    haveI : NumberField (CyclotomicField q₀ K) := New.Tower.numberField_cyclotomic K q₀
    IsCMField (CyclotomicField q₀ K) := by
  have : NeZero q₀ := ⟨by omega⟩
  let L := CyclotomicField q₀ K
  have : NumberField L := New.Tower.numberField_cyclotomic K q₀
  let K₁ : IntermediateField ℚ L := (IsScalarTower.toAlgHom ℚ K L).fieldRange
  let eK : K ≃ₐ[ℚ] K₁ := AlgEquiv.ofBijective (IsScalarTower.toAlgHom ℚ K L).rangeRestrict
    ⟨RingHom.injective _, AlgHom.rangeRestrict_surjective _⟩
  have : NumberField K₁ := NumberField.of_module_finite ℚ K₁
  have hK₁ : IsTotallyReal K₁ ∨ IsCMField K₁ :=
    hK.imp (fun h ↦ @isTotallyReal_of_algEquiv K K₁ _ _ _ _ h eK)
      (fun h ↦ @isCMField_of_algEquiv K K₁ _ _ _ _ h eK)
  let S : Set L := {x : L | ∃ n ∈ ({q₀} : Set ℕ), n ≠ 0 ∧ x ^ n = 1}
  let K₂ : IntermediateField ℚ L := IntermediateField.adjoin ℚ S
  have : NumberField K₂ := NumberField.of_module_finite ℚ K₂
  have hprim : ∀ n ∈ ({q₀} : Set ℕ), n ≠ 0 → ∃ r : L, IsPrimitiveRoot r n := by
    rintro n hn _
    rw [Set.mem_singleton_iff.mp hn]
    exact ⟨IsCyclotomicExtension.zeta q₀ K L, IsCyclotomicExtension.zeta_spec q₀ K L⟩
  have : IsCyclotomicExtension {q₀} ℚ K₂ :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot {q₀} ℚ L hprim
  have : IsCMField K₂ := isCMField_of_isCyclotomicExtension_rat K₂ q₀ hq₀
  have hsup_top : K₁ ⊔ K₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K S :=
      ((IsCyclotomicExtension.iff_adjoin_eq_top {q₀} K L).1 inferInstance).2 ▸ trivial
    refine Algebra.adjoin_induction
      (p := fun y _ ↦ y ∈ (K₁ ⊔ K₂ : IntermediateField ℚ L))
      (fun y hy ↦ (le_sup_right : K₂ ≤ K₁ ⊔ K₂) (IntermediateField.subset_adjoin ℚ S hy))
      (fun c ↦ (le_sup_left : K₁ ≤ K₁ ⊔ K₂) ⟨c, rfl⟩)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hx
  exact New.General.isCMField_of_sup_eq_top K₁ K₂ hK₁ hsup_top

/-- **Galois CM extension of a totally real field**: every totally real field `F` embeds into a
Galois CM number field `L` (`[IsGalois ℚ L]` and `[IsGalois F L]`), obtained by taking the Galois
closure of `F` and adjoining `ζ_{q₀}` (`3 ≤ q₀`, e.g. `q₀ = 4` i.e. `i`). -/
theorem exists_galois_cm_extension_of_totallyReal (F : Type) [Field F] [NumberField F]
    [IsTotallyReal F] (q₀ : ℕ) (hq₀ : 3 ≤ q₀) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsCMField L)
      (_ : Algebra F L) (_ : IsGalois ℚ L), IsGalois F L := by
  have : NeZero q₀ := ⟨by omega⟩
  obtain ⟨K, _, _, _, _, _, _⟩ := exists_galois_totallyReal_closure F
  let L := CyclotomicField q₀ K
  have : NumberField L := New.Tower.numberField_cyclotomic K q₀
  have : IsGalois ℚ L := isGalois_cyclotomic_of_isGalois K q₀
  have : IsCMField L := isCMField_cyclotomic_of_isTotallyReal_or_isCMField K (.inl inferInstance) q₀ hq₀
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end GaloisClosures

/-! ## Section 5: Endgame Assembly for `Statements.lean` -/

/-- Under `AramataBrauerHyp`, RH for all Galois CM number fields implies
`TotallyRealDedekindZetaZerosOnLine`. -/
theorem totallyRealDedekindZetaZerosOnLine_of_galoisCM (hAB : AramataBrauerHyp)
    (hCM : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K],
      DedekindZetaZerosOnLine K) :
    TotallyRealDedekindZetaZerosOnLine := by
  intro F _ _ _
  obtain ⟨L, _, _, _, _, _, _⟩ := exists_galois_cm_extension_of_totallyReal F 4 (by norm_num)
  exact dedekindZetaZerosOnLine_of_isGalois hAB F L (hCM L)

/-- Under `AramataBrauerHyp`, RH for all Galois CM number fields implies
`CMDedekindZetaZerosOnLine`. -/
theorem cmDedekindZetaZerosOnLine_of_galoisCM (hAB : AramataBrauerHyp)
    (hCM : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K],
      DedekindZetaZerosOnLine K) :
    CMDedekindZetaZerosOnLine := by
  intro E _ _ _
  obtain ⟨K, _, _, _, _, _, _⟩ := exists_galois_cm_closure E
  exact dedekindZetaZerosOnLine_of_isGalois hAB E K (hCM K)

/-- **Dedekind zeta RH (Totally Real)**: under `AramataBrauerHyp` and the `ℕ`-only one-sided
bound `NatOSB (dedekindZetaRieszRemainder K) (1 / 2)` for every Galois CM field `K`,
`TotallyRealDedekindZetaZerosOnLine` holds verbatim. -/
theorem totallyRealDedekindZetaZerosOnLine_of_galoisCM_natOSB (hAB : AramataBrauerHyp)
    (hOSB : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K],
      NatOSB (dedekindZetaRieszRemainder K) (1 / 2)) :
    TotallyRealDedekindZetaZerosOnLine :=
  totallyRealDedekindZetaZerosOnLine_of_galoisCM hAB fun K _ _ _ _ ↦
    dedekindZetaZerosOnLine_of_natOSB K (hOSB K)

/-- **Dedekind zeta RH (CM)**: under `AramataBrauerHyp` and the `ℕ`-only one-sided bound
`NatOSB (dedekindZetaRieszRemainder K) (1 / 2)` for every Galois CM field `K`,
`CMDedekindZetaZerosOnLine` holds verbatim. -/
theorem cmDedekindZetaZerosOnLine_of_galoisCM_natOSB (hAB : AramataBrauerHyp)
    (hOSB : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K],
      NatOSB (dedekindZetaRieszRemainder K) (1 / 2)) :
    CMDedekindZetaZerosOnLine :=
  cmDedekindZetaZerosOnLine_of_galoisCM hAB fun K _ _ _ _ ↦
    dedekindZetaZerosOnLine_of_natOSB K (hOSB K)

/-- **Enlargement-tolerant Dedekind zeta RH (Totally Real)**: if for every Galois CM field `K`
there exists a finite Galois CM enlargement `L / K` (e.g. `K(ζ_{q₀})`)
satisfying `NatOSB (dedekindZetaRieszRemainder L) (1 / 2)`, then
`TotallyRealDedekindZetaZerosOnLine` holds verbatim. -/
theorem totallyRealDedekindZetaZerosOnLine_of_enlargement_natOSB (hAB : AramataBrauerHyp)
    (hEnl : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsCMField L)
        (_ : Algebra K L) (_ : IsGalois ℚ L) (_ : IsGalois K L),
        NatOSB (dedekindZetaRieszRemainder L) (1 / 2)) :
    TotallyRealDedekindZetaZerosOnLine :=
  totallyRealDedekindZetaZerosOnLine_of_galoisCM hAB fun K _ _ _ _ ↦ by
    obtain ⟨L, _, _, _, _, _, _, hL⟩ := hEnl K
    exact dedekindZetaZerosOnLine_of_isGalois hAB K L (dedekindZetaZerosOnLine_of_natOSB L hL)

/-- **Enlargement-tolerant Dedekind zeta RH (CM)**: if for every Galois CM field `K` there exists
a finite Galois CM enlargement `L / K` satisfying `NatOSB (dedekindZetaRieszRemainder L) (1 / 2)`,
then `CMDedekindZetaZerosOnLine` holds verbatim. -/
theorem cmDedekindZetaZerosOnLine_of_enlargement_natOSB (hAB : AramataBrauerHyp)
    (hEnl : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsCMField K],
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsCMField L)
        (_ : Algebra K L) (_ : IsGalois ℚ L) (_ : IsGalois K L),
        NatOSB (dedekindZetaRieszRemainder L) (1 / 2)) :
    CMDedekindZetaZerosOnLine :=
  cmDedekindZetaZerosOnLine_of_galoisCM hAB fun K _ _ _ _ ↦ by
    obtain ⟨L, _, _, _, _, _, _, hL⟩ := hEnl K
    exact dedekindZetaZerosOnLine_of_isGalois hAB K L (dedekindZetaZerosOnLine_of_natOSB L hL)

end New.General.Analytic

end
