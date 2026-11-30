module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import New.Reduction.Data.GeneralAdmissibleData
public import New.Reduction.SplitPrimeCount
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Effective level-prime selection via dyadic split-prime counts

Replaces the fixed-`M` Siegel–Walfisz window iteration with the `d`-uniform effective dyadic
split-prime count (`New.General.SplitPrimeCount`) over the fixed Galois CM field `P₀.M'' = M'(ζ_{q₀})`
combined with class-group pigeonhole in `K = ℚ(√-d)` (`h_K ≤ 16 d²`).

## Main definitions and results

* `New.General.FieldData.M''`, `New.General.FieldData.M''_inf_cycloField_le`: the fixed base Galois CM
  field `M'' = M' ⊔ ℚ(ζ_{q₀})` and its cyclotomic intersection bound `M'' ∩ ℚ(ζ_m) ≤ ℚ(ζ_{q₀})`.
* `New.General.FieldData.LevelPrimeZeroFree` and `New.General.FieldData.levelPrimeZeroFree_of_noRealZero`:
  the non-exceptionality predicate for `χ_d` and `ψ₂ * χ_d` on `P₀.M''`, discharged from
  `Lib.EffectivePIT` via `New.Reduction.SplitPrimeCount.LFunctionBridge`.
* `New.General.Parameters.isSplitCompletely_E_of_isSplitCompletely_M''_modEq_one`: complete splitting in
  the fixed field `P.M''` plus `p ≡ 1 [MOD P.q₂ s ^ 2]` lifts to `P.E s`.
* `New.General.Parameters.classNumber_K_le`: explicit polynomial bound `classNumber P.K ≤ 16 * P.d ^ 2`.
* `New.General.Parameters.exists_prime_pair_norm_of_dyadic`: extracts distinct `p₀, p₁ ∈ [b¹⁰, b¹¹]`
  splitting completely in `P.E s` with `p₀, p₁ ≡ 1 [MOD P.q₂ s ^ 2]` and `α * star α = p₀ * p₁`
  from a dyadic split-prime count `≥ classNumber P.K + 1`.
* `New.General.Parameters.exists_levelPrime_of_dyadic`: extracts `N` with `log N ∈ [V_N, V_N + √L]` and
  `β * star β = N` from a nonempty dyadic split-prime set at `Y = exp V_N`.
-/

@[expose] public section

noncomputable section

namespace New.General
open New

open Finset Real Filter NumberField ClassGroup NeZero _root_.New.QuadField Polynomial
open scoped Pointwise

/-! ### Fixed-field `M''` invariants on `FieldData` -/

namespace FieldData

variable (P₀ : FieldData)

/-- Absolute degree `[M'' : ℚ]` attached to `FieldData`. -/
def degM'' : ℕ := Module.finrank ℚ P₀.M''

instance : NeZero P₀.degM'' := ⟨Module.finrank_pos.ne'⟩

/-- Cyclotomic intersection condition `M'' ∩ ℚ(ζ_m) ≤ ℚ(ζ_{q₀})` for every multiple `m ≠ 0` of
`q₀`, required by `New.General.SplitPrimeCount`. -/
lemma M''_inf_cycloField_le {m : ℕ} (hm : m ≠ 0) (_hq : P₀.q₀ ∣ m) :
    P₀.M'' ⊓ cycloField_ℂ m ≤ cycloField_ℂ P₀.q₀ := by
  have : NeZero m := ⟨hm⟩
  have : FiniteDimensional ℚ ↥(IntermediateField.normalClosure ℚ P₀.M' ℂ) :=
    normalClosure.is_finiteDimensional ℚ P₀.M' ℂ
  have : Normal ℚ ↥(IntermediateField.normalClosure ℚ P₀.M' ℂ) :=
    normal_normalClosure_complex P₀.M'
  have : IsGalois ℚ ↥(IntermediateField.normalClosure ℚ P₀.M' ℂ) := {}
  have hq₀_half : cycloField_ℂ (P₀.q₀ / 2) ≤ P₀.F₀ := by
    have : NeZero (P₀.q₀ / 2) := ⟨by
      have h16 : 16 ≤ P₀.q₀ := Nat.le_of_dvd (NeZero.pos _) P₀.sixteen_dvd_q₀
      omega⟩
    exact cycloField_ℂ_le_of_dvd (Nat.div_dvd_of_dvd P₀.two_dvd_q₀)
  have hB_le : P₀.M'' ⊓ cycloField_ℂ m ≤ IntermediateField.normalClosure ℚ P₀.M' ℂ ⊔ P₀.F₀ :=
    le_trans inf_le_left (sup_le_sup_right (IntermediateField.le_normalClosure P₀.M') P₀.F₀)
  have : FiniteDimensional ℚ ↥(P₀.M'' ⊓ cycloField_ℂ m) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_right).toLinearMap
      (IntermediateField.inclusion inf_le_right).injective
  have : IsAbelianGalois ℚ ↥(P₀.M'' ⊓ cycloField_ℂ m) :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion inf_le_right)
  exact abelianSubfield_sup_le (fun K₀ hfin hab hle ↦
    (P₀.abelianSubfield_le_cyclo K₀ hfin hab hle).trans hq₀_half) hB_le

/-- Non-exceptionality of the two `d`-dependent quadratic Hecke characters `χ_d` and `ψ₂ * χ_d`
on the fixed field `P₀.M''` at all level moduli `Q_lev = (d * q₀ ^ (s + 6)) ^ 2`. -/
def LevelPrimeZeroFree (d : ℕ) [Fact d.Prime] (c_zf : ℝ) : Prop :=
  ∀ s : ℕ,
    let Q_lev := (d * P₀.q₀ ^ (s + 6)) ^ 2
    ∀ z : ℂ, ‖z - 1‖ ≤ c_zf / Real.log Q_lev →
      New.General.regularLHecke (New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0 ∧
      New.General.regularLHecke
        (New.General.SplitPrimeCount.fixedQuadraticHecke (↥P₀.M'') P₀.q₀ *
          New.General.SplitPrimeCount.chiKHecke (↥P₀.M'') d) z ≠ 0

open scoped Classical in
/-- The dyadic set of primes `p ∈ (Y, 2Y]` splitting completely in `P₀.M''` with `p ≡ 1 [MOD Q]`. -/
def dyadicSplitPrimes (Q : ℕ) (Y : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
    (fun p ↦ p.Prime ∧ IsSplitCompletely (↥P₀.M'') p ∧ p ≡ 1 [MOD Q])

lemma mem_dyadicSplitPrimes {P₀ : FieldData} {Q : ℕ} {Y : ℝ} {p : ℕ} :
    p ∈ P₀.dyadicSplitPrimes Q Y ↔
      p ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ ∧ p.Prime ∧ IsSplitCompletely (↥P₀.M'') p ∧ p ≡ 1 [MOD Q] := by
  classical
  simp [dyadicSplitPrimes]

/-- Combined zero-free constant `min c₁ c₂ > 0` for the two quadratic twists `1` and `fixedRootO`
over the fixed field `P₀.M''`. -/
def levelZeroFreeConst : ℝ :=
  min
    (Lib.EffectivePIT.twistExclusionConst (↥P₀.M'') (1 : 𝓞 (↥P₀.M'')))
    (Lib.EffectivePIT.twistExclusionConst (↥P₀.M'')
      (New.General.SplitPrimeCount.fixedRootO P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M''))

lemma levelZeroFreeConst_pos : 0 < P₀.levelZeroFreeConst :=
  lt_min
    (Lib.EffectivePIT.twistExclusionConst_pos (↥P₀.M'')
      (one_ne_zero : (1 : 𝓞 (↥P₀.M'')) ≠ 0))
    (Lib.EffectivePIT.twistExclusionConst_pos (↥P₀.M'')
      (New.General.SplitPrimeCount.fixedRootO_ne_zero P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M''))

/-- Bridge from `Lib.EffectivePIT` real-zero exclusion (for `1` and `fixedRootO`) at scale `Q`
to `P₀.LevelPrimeZeroFree d P₀.levelZeroFreeConst`, using `Q ≤ d² ≤ Q_lev` for `d ≥ Q / 2` and
`Q ≥ 4`. -/
lemma levelPrimeZeroFree_of_noRealZero {Q : ℝ} (hQ4 : 4 ≤ Q) {d : ℕ} [hd : Fact d.Prime]
    (hd3 : d % 4 = 3) (hd_ge : Q / 2 ≤ (d : ℝ)) (hd_le : (d : ℝ) ≤ Q)
    (hd_ndvd : ¬ d ∣ P₀.q₀) (hunram : ¬ (d : ℤ) ∣ NumberField.discr (↥P₀.M''))
    (hno₁ : ∀ r : ℝ,
      1 - Lib.EffectivePIT.twistExclusionConst (↥P₀.M'') (1 : 𝓞 (↥P₀.M'')) / Real.log Q ≤ r →
      r < 1 →
      Lib.EffectivePIT.quadLOf (↥P₀.M'')
        (Lib.EffectivePIT.not_isSquare_neg_prime_one (↥P₀.M'') hd.out hunram) (r : ℂ) ≠ 0)
    (hno₂ : ∀ r : ℝ,
      1 - Lib.EffectivePIT.twistExclusionConst (↥P₀.M'')
          (New.General.SplitPrimeCount.fixedRootO P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M'') / Real.log Q ≤ r →
      r < 1 →
      Lib.EffectivePIT.quadLOf (↥P₀.M'')
        (Lib.EffectivePIT.not_isSquare_neg_prime_mul
          (β := New.General.SplitPrimeCount.fixedRootO P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M'')
          hd.out hunram
          (by
            rw [New.General.SplitPrimeCount.natAbs_norm_fixedRootO P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M'']
            exact hd.out.not_dvd_one)) (r : ℂ) ≠ 0) :
    P₀.LevelPrimeZeroFree d P₀.levelZeroFreeConst := by
  have hQ3 : (3 : ℝ) ≤ Q := by linarith
  have hdisj : P₀.M'' ⊓ cycloField_ℂ (2 * P₀.q₀ * d) ≤ cycloField_ℂ P₀.q₀ :=
    P₀.M''_inf_cycloField_le
      (mul_ne_zero (mul_ne_zero two_ne_zero P₀.q₀_ne_zero) hd.out.ne_zero)
      (dvd_mul_of_dvd_left (dvd_mul_left P₀.q₀ 2) d)
  have hne₁ := New.General.SplitPrimeCount.regularLHecke_chiKHecke_ne_zero_of_noRealZero
    P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M'' hQ3 hd3 hd_le hd_ndvd hunram hdisj hno₁
  have hne₂ :=
    New.General.SplitPrimeCount.regularLHecke_fixedQuadratic_mul_chiKHecke_ne_zero_of_noRealZero
      P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M'' hQ3 hd3 hd_le hd_ndvd hunram hdisj hno₂
  intro s Q_lev z hz
  have hQ_le_Qlev : Q ≤ (Q_lev : ℝ) := by
    have hq_ge1 : (1 : ℝ) ≤ (P₀.q₀ : ℝ) ^ (s + 6) :=
      one_le_pow₀ (by exact_mod_cast NeZero.one_le (n := P₀.q₀))
    have hd_le_prod : (d : ℝ) ≤ (d : ℝ) * (P₀.q₀ : ℝ) ^ (s + 6) :=
      le_mul_of_one_le_right (Nat.cast_nonneg d) hq_ge1
    have hQ_le_dsq : Q ≤ (d : ℝ) ^ 2 := by nlinarith
    calc Q ≤ (d : ℝ) ^ 2 := hQ_le_dsq
      _ ≤ ((d : ℝ) * (P₀.q₀ : ℝ) ^ (s + 6)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le_prod 2
      _ = (Q_lev : ℝ) := by dsimp only [Q_lev]; push_cast; rfl
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlog_le : Real.log Q ≤ Real.log (Q_lev : ℝ) :=
    Real.log_le_log (by linarith) hQ_le_Qlev
  have hrad_le : P₀.levelZeroFreeConst / Real.log (Q_lev : ℝ) ≤
      P₀.levelZeroFreeConst / Real.log Q :=
    div_le_div_of_nonneg_left P₀.levelZeroFreeConst_pos.le hlogQ_pos hlog_le
  have hz₁ : ‖z - 1‖ ≤
      Lib.EffectivePIT.twistExclusionConst (↥P₀.M'') (1 : 𝓞 (↥P₀.M'')) / Real.log Q :=
    (hz.trans hrad_le).trans (div_le_div_of_nonneg_right (min_le_left _ _) hlogQ_pos.le)
  have hz₂ : ‖z - 1‖ ≤
      Lib.EffectivePIT.twistExclusionConst (↥P₀.M'')
        (New.General.SplitPrimeCount.fixedRootO P₀.M'' P₀.two_dvd_q₀ P₀.F₀_le_M'') / Real.log Q :=
    (hz.trans hrad_le).trans (div_le_div_of_nonneg_right (min_le_right _ _) hlogQ_pos.le)
  exact ⟨hne₁ z hz₁, hne₂ z hz₂⟩

/-- Uniform dyadic split-prime lower bound over the fixed field `P₀.M''` (`New.General.SplitPrimeCount`):
there exists a threshold `Y₀` depending only on `(P₀, A₀, c_zf)` such that for every `Y ≥ Y₀`,
every `P : Parameters` extending `P₀` with `P₀.LevelPrimeZeroFree P.d c_zf`, and every `s` with
`P.q₂ s ^ 2 ≤ (log Y) ^ A₀`, at least `(1 / (32 [M'':ℚ])) * Y / (q₂² * log Y)` primes in
`(Y, 2Y]` split completely in `P₀.M''` and satisfy `p ≡ 1 [MOD P.q₂ s ^ 2]`. -/
lemma eventually_card_dyadicSplitPrimes_ge (A₀ c_zf : ℝ) (hc_zf : 0 < c_zf) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (P : Parameters), P.toFieldData = P₀ → P₀.LevelPrimeZeroFree P.d c_zf → ∀ s : ℕ,
        ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ (Real.log Y) ^ A₀ →
        1 / (32 * (P₀.degM'' : ℝ)) * (Y / (((P.q₂ s ^ 2 : ℕ) : ℝ) * Real.log Y)) ≤
          ((P₀.dyadicSplitPrimes (P.q₂ s ^ 2) Y).card : ℝ) := by
  have hmain := New.General.SplitPrimeCount.eventually_card_splitCompletely_modEq_one_dyadic_level_Q_lev_log
    P₀.M'' P₀.q₀ P₀.sixteen_dvd_q₀ P₀.F₀_le_M'' (fun m hm hq ↦ P₀.M''_inf_cycloField_le hm hq)
    A₀ c_zf hc_zf
  filter_upwards [hmain] with Y hY P hP hzf s hQ_bound
  have hd_odd : Odd P.d := P.d_prime.odd_of_ne_two (by have := P.sixty_four_lt_d; omega)
  have hd_ndvd : ¬ P.d ∣ P₀.q₀ := by
    intro h_dvd
    have hq₁ : P.d ∣ P.q₁ 0 := by
      have h_dvd' : P.d ∣ P.q₀ := by rwa [← hP] at h_dvd
      exact h_dvd'.trans (Nat.dvd_mul_right _ _)
    exact P.d_prime.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (P.coprime_q₁_d 0).symm hq₁)
  have hQ_eq : (P.d * P₀.q₀ ^ (s + 6)) ^ 2 = P.q₂ s ^ 2 := by
    rw [Parameters.q₂, ← hP]
  have hQ_bound' : (((P.d * P₀.q₀ ^ (s + 6)) ^ 2 : ℕ) : ℝ) ≤ (Real.log Y) ^ A₀ := by
    rwa [hQ_eq]
  have hres := (hY P.d hd_odd hd_ndvd s hQ_bound' (hzf s)).2
  classical
  have hset :
      (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun p ↦ p.Prime ∧ IsSplitCompletely (↥P₀.M'') p ∧
          p ≡ 1 [MOD (P.d * P₀.q₀ ^ (s + 6)) ^ 2]) =
      P₀.dyadicSplitPrimes (P.q₂ s ^ 2) Y := by
    ext p
    simp [FieldData.mem_dyadicSplitPrimes, hQ_eq]
  rw [hset] at hres
  simpa only [hQ_eq, FieldData.degM''] using hres

end FieldData

/-! ### Explicit class number bound for `K = ℚ(√-d)` and pigeonhole helper -/

/-- Explicit polynomial bound `classNumber P.K ≤ 64 * P.d ^ 6` for `K = ℚ(√-d)`. -/
lemma Parameters.classNumber_K_le (P : Parameters) :
    NumberField.classNumber P.K ≤ 64 * P.d ^ 6 := by
  have hd_mem : (P.d : 𝓞 P.K) ∈ differentIdeal ℤ (𝓞 P.K) := by
    rw [(different_eq_span_and_adjoin_betaK P.d).1, Ideal.mem_span_singleton]
    refine ⟨-sqrtNegDInt P.d, ?_⟩
    rw [mul_neg, ← sq, sqrtNegDInt_sq, neg_neg]
  have h_discr_dvd : (NumberField.discr P.K).natAbs ∣ P.d ^ Module.finrank ℚ P.K := by
    rw [← NumberField.absNorm_differentIdeal P.K (𝓞 P.K), ← RingOfIntegers.rank,
      ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hd_mem)
  have hK2 : Module.finrank ℚ P.K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ P.K
  have h_discr_le : (NumberField.discr P.K).natAbs ≤ P.d ^ 2 := by
    rw [hK2] at h_discr_dvd
    exact Nat.le_of_dvd (pow_pos P.d_prime.pos 2) h_discr_dvd
  have h_bound := New.classNumber_le P.K
  rw [hK2] at h_bound
  calc NumberField.classNumber P.K
      ≤ (2 ^ 2 * (NumberField.discr P.K).natAbs) ^ (2 + 1) := h_bound
    _ ≤ (4 * P.d ^ 2) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 h_discr_le) 3
    _ = 64 * P.d ^ 6 := by ring

/-- Pigeonhole in the class group of a number field `K`. If `h + 1` pairs of primes `(I i, J i)`
all have principal products `I i * J i`, where `h = classNumber K`, then `I i * J j` is principal
for some `i ≠ j`. -/
lemma exists_ne_isPrincipal_mul {K : Type*} [Field K] [NumberField K]
    {I J : Fin (classNumber K + 1) → FinPlace K}
    (h_principal : ∀ i : Fin (classNumber K + 1), ((I i).asIdeal * (J i).asIdeal).IsPrincipal) :
    ∃ i j : Fin (classNumber K + 1), i ≠ j ∧ ((I i).asIdeal * (J j).asIdeal).IsPrincipal := by
  let c (P : FinPlace K) : ClassGroup (𝓞 K) := mk0 ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩
  have h_iff (i j : Fin (classNumber K + 1)) :
      ((I i).asIdeal * (J j).asIdeal).IsPrincipal ↔ c (I i) * c (J j) = 1 := by
    simp only [c, ← map_mul, MulMemClass.mk_mul_mk, mk0_eq_one_iff]
  obtain ⟨i, j, hij, h_same : c (I i) = c (I j)⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (c ∘ I) (by simp [← classNumber.eq_1])
  exact ⟨i, j, hij, by simpa only [h_iff, h_same] using h_principal j⟩

/-! ### Complete splitting in `P.E s` from splitting in fixed `P.M''` and `p ≡ 1 [MOD P.q₂ s ^ 2]` -/

section CompleteSplitting

/-- Galois compositum `K ⊔ M_gal` inside `ℂ`. -/
noncomputable abbrev Parameters.KM_gal (P : Parameters) : IntermediateField ℚ ℂ := P.K ⊔ P.M_gal

instance (P : Parameters) : FiniteDimensional ℚ P.KM_gal := finiteDimensional_sup P.K P.M_gal
instance (P : Parameters) : Normal ℚ P.KM_gal :=
  IntermediateField.normal_sup (F := ℚ) (K := ℂ) P.K P.M_gal
instance (P : Parameters) : IsGalois ℚ P.KM_gal := {}
instance (P : Parameters) : NumberField P.KM_gal := ⟨⟩

/-- In a field of prime characteristic `p`, every solution to `y ^ p = y` lies in the prime
subfield `ZMod p`. -/
private lemma exists_zmod_cast_eq_of_pow_eq_self {k : Type*} [Field k] {p : ℕ} (hp : p.Prime)
    [CharP k p] {y : k} (hy : y ^ p = y) : ∃ c : ZMod p, (c.val : k) = y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod p →+* k := ZMod.castHom dvd_rfl k
  let poly : k[X] := X ^ p - X
  have hdeg_lt : (X : k[X]).natDegree < (X ^ p : k[X]).natDegree := by
    rw [natDegree_X, natDegree_X_pow]; exact hp.one_lt
  have hdeg : poly.natDegree = p := by
    simpa [poly, natDegree_X_pow] using natDegree_sub_eq_left_of_natDegree_lt hdeg_lt
  have hpoly_ne : poly ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; exact hp.ne_zero hdeg.symm
  have hsub : Finset.univ.image f ⊆ poly.roots.toFinset := by
    intro z hz
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne]
    simp only [poly, IsRoot.def, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hcard_le : poly.roots.toFinset.card ≤ (Finset.univ.image f).card := by
    calc poly.roots.toFinset.card ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := card_roots' poly
      _ = p := hdeg
      _ = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ f.injective).symm
  have heq : Finset.univ.image f = poly.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hy_mem : y ∈ Finset.univ.image f := by
    rw [heq, Multiset.mem_toFinset, mem_roots hpoly_ne]
    simp [poly, IsRoot.def, hy]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hy_mem
  refine ⟨c, ?_⟩
  rw [← hc]
  change ((c.val : ℕ) : k) = ZMod.castHom dvd_rfl k c
  rw [← map_natCast (ZMod.castHom dvd_rfl k), ZMod.natCast_zmod_val]

/-- For a finite Galois number field `F / ℚ` and a finite place `W` above a rational prime `p`,
the decomposition group `stabilizer Gal(F/ℚ) W.asIdeal` has cardinality `e * f`. -/
private lemma card_stabilizer_eq_mul_of_isGalois (F : Type*) [Field F] [NumberField F]
    [IsGalois ℚ F] {p : ℕ} (hp : p.Prime) (W : FinPlace F) (hW : (p : 𝓞 F) ∈ W.asIdeal) :
    Nat.card (MulAction.stabilizer (F ≃ₐ[ℚ] F) W.asIdeal) =
      W.asIdeal.ramificationIdx ℤ * W.asIdeal.inertiaDeg ℤ := by
  have : IsGaloisGroup (F ≃ₐ[ℚ] F) ℤ (𝓞 F) := inferInstance
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr hp_int
  have : W.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff W.isPrime.ne_top hp_int).mpr (by simpa using hW)
  have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 F) (F ≃ₐ[ℚ] F)
  have horb : MulAction.orbit (F ≃ₐ[ℚ] F) W.asIdeal = (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) :=
    Algebra.IsInvariant.orbit_eq_primesOver ℤ (𝓞 F) (F ≃ₐ[ℚ] F) (Ideal.span {(p : ℤ)}) W.asIdeal
  have h2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard *
      Nat.card (MulAction.stabilizer (F ≃ₐ[ℚ] F) W.asIdeal) = Nat.card (F ≃ₐ[ℚ] F) := by
    have hcongr := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (F ≃ₐ[ℚ] F) W.asIdeal)
    rw [Nat.card_prod, horb] at hcongr
    simpa [Set.ncard_def, Nat.card_coe_set_eq] using hcongr
  have hpos : 0 < ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).ncard := by
    have hfin : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).Finite := by
      refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F)
        (Ideal.absNorm (Ideal.span {(p : 𝓞 F)}))).subset fun Q hQ ↦ ?_
      have hpQ : (p : 𝓞 F) ∈ Q := by
        have hpZ : (p : ℤ) ∈ Q.under ℤ := hQ.2.over.symm ▸ Ideal.subset_span rfl
        simpa using (Ideal.mem_under ℤ Q).1 hpZ
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.2 (by
          simp [hp.ne_zero])))
        (map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 hpQ))
    rw [Set.ncard_pos hfin]
    exact ⟨W.asIdeal, W.isPrime, inferInstance⟩
  have hmul : Nat.card (MulAction.stabilizer (F ≃ₐ[ℚ] F) W.asIdeal) =
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 F) *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 F) :=
    Nat.eq_of_mul_eq_mul_left hpos (h2.trans h1.symm)
  rw [hmul, Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) W.asIdeal (F ≃ₐ[ℚ] F),
    Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) W.asIdeal (F ≃ₐ[ℚ] F)]

/-- If `F / ℚ` is finite Galois and `p` splits completely in `F`, then every finite place above
`p` has trivial decomposition group. -/
private lemma eq_one_of_mem_stabilizer_of_isSplitCompletely (F : Type*) [Field F] [NumberField F]
    [IsGalois ℚ F] {p : ℕ} (hp : p.Prime) (hsplit : IsSplitCompletely F p) (W : FinPlace F)
    (hW : (p : 𝓞 F) ∈ W.asIdeal) :
    ∀ τ ∈ MulAction.stabilizer (F ≃ₐ[ℚ] F) W.asIdeal, τ = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hWq, hWp2⟩ := hsplit W hW
  have hf1 : W.asIdeal.inertiaDeg ℤ = 1 := by
    have hpow : p ^ W.asIdeal.inertiaDeg ℤ = p ^ 1 := by
      rw [pow_one, ← W.q_eq_pow_inertiaDeg hW, hWq]
    exact Nat.pow_right_injective hp.one_lt hpow
  have he1 : W.asIdeal.ramificationIdx ℤ = 1 := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : W.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff W.isPrime.ne_top hp_int).mpr (by simpa using hW)
    have hsp_ne : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
    have hnotle : ¬Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) ≤ W.asIdeal ^ 2 := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
      exact hWp2
    have hlt : W.asIdeal.ramificationIdx ℤ < 2 := by
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) W.asIdeal hsp_ne]
      exact Ideal.ramificationIdx'_lt hnotle
    have hpos : 0 < W.asIdeal.ramificationIdx ℤ := by
      have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast hp.ne_zero
      have hle : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) ≤ W.asIdeal := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
        exact hW
      rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) W.asIdeal hsp_ne]
      exact Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero hmap_ne W.isPrime hle)
    omega
  have hcard : Nat.card (MulAction.stabilizer (F ≃ₐ[ℚ] F) W.asIdeal) = 1 := by
    rw [card_stabilizer_eq_mul_of_isGalois F hp W hW, he1, hf1, mul_one]
  intro τ hτ
  have : Subsingleton (MulAction.stabilizer (F ≃ₐ[ℚ] F) W.asIdeal) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨τ, hτ⟩ : MulAction.stabilizer _ W.asIdeal) 1)

/-- For a cyclotomic field `cycloField_ℂ q` with `2 ≤ q` and a prime `p ≡ 1 [MOD q]`, every
finite place above `p` has trivial decomposition group. -/
private lemma eq_one_of_mem_stabilizer_cycloField_ℂ {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hp : p.Prime) (hpq : p ≡ 1 [MOD q]) (W : FinPlace (cycloField_ℂ q))
    (hW : (p : 𝓞 (cycloField_ℂ q)) ∈ W.asIdeal) :
    ∀ τ ∈ MulAction.stabilizer ((cycloField_ℂ q) ≃ₐ[ℚ] (cycloField_ℂ q)) W.asIdeal, τ = 1 := by
  let F := cycloField_ℂ q
  have : Fact p.Prime := ⟨hp⟩
  intro τ hτ
  let ζ_F : F := ⟨zetaℂ q, zetaℂ_mem_cycloField_ℂ q⟩
  have hζ_prim : IsPrimitiveRoot ζ_F q := by
    have h := isPrimitiveRoot_zetaℂ q
    exact (IsPrimitiveRoot.map_iff_of_injective (cycloField_ℂ q).val.injective).mp h
  let ζ_O : 𝓞 F := ⟨ζ_F, hζ_prim.isIntegral (NeZero.pos q)⟩
  have hζ_O_prim : IsPrimitiveRoot ζ_O q :=
    (IsPrimitiveRoot.map_iff_of_injective (f := (algebraMap (𝓞 F) F).toMonoidHom)
      RingOfIntegers.coe_injective).mp hζ_prim
  let τ_O : 𝓞 F ≃+* 𝓞 F := MulSemiringAction.toRingEquiv (F ≃ₐ[ℚ] F) (𝓞 F) τ
  have hτ_O_coe (x : 𝓞 F) : ((τ_O x : 𝓞 F) : F) = τ (x : F) :=
    integralClosure.coe_smul τ x
  have hτ_W : Ideal.map τ_O.toRingHom W.asIdeal = W.asIdeal := hτ
  let τbar : (𝓞 F ⧸ W.asIdeal) →+* (𝓞 F ⧸ W.asIdeal) :=
    Ideal.Quotient.lift W.asIdeal ((Ideal.Quotient.mk W.asIdeal).comp τ_O.toRingHom) fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← hτ_W]
      exact Ideal.mem_map_of_mem _ ha
  have hζ_pow_p : ζ_O ^ p = ζ_O := by
    have h1 : p % q = 1 := by
      have h := hpq
      change p % q = 1 % q at h
      rwa [Nat.mod_eq_of_lt (by omega : 1 < q)] at h
    have hp_eq : p = q * (p / q) + 1 := by
      have hdm := Nat.div_add_mod p q
      omega
    rw [hp_eq, pow_succ, pow_mul, hζ_O_prim.pow_eq_one, one_pow, one_mul]
  have : W.asIdeal.IsMaximal := W.isMaximal
  let _ : Field (𝓞 F ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
  have : CharP (𝓞 F ⧸ W.asIdeal) p := W.charP_quotient hW
  have hmk_pow : (Ideal.Quotient.mk W.asIdeal ζ_O) ^ p = Ideal.Quotient.mk W.asIdeal ζ_O := by
    rw [← map_pow, hζ_pow_p]
  obtain ⟨c, hc⟩ := exists_zmod_cast_eq_of_pow_eq_self (k := 𝓞 F ⧸ W.asIdeal) hp hmk_pow
  have hmk_fix : Ideal.Quotient.mk W.asIdeal (τ_O ζ_O) = Ideal.Quotient.mk W.asIdeal ζ_O := by
    have h1 : τbar (Ideal.Quotient.mk W.asIdeal ζ_O) = Ideal.Quotient.mk W.asIdeal (τ_O ζ_O) := rfl
    rw [← h1, ← hc, map_natCast]
  have hsub_mem : τ_O ζ_O - ζ_O ∈ W.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_fix, sub_self]
  have hτ_pow : (τ_O ζ_O) ^ q = 1 := by
    rw [← map_pow, hζ_O_prim.pow_eq_one, map_one]
  obtain ⟨j, hj_lt, hj_eq⟩ : ∃ j < q, ζ_O ^ j = τ_O ζ_O := by
    have hℂ : ((τ_O ζ_O : 𝓞 F) : F).val ^ q = 1 := by
      have := congrArg (fun x : 𝓞 F ↦ (x : F).val) hτ_pow
      simpa using this
    obtain ⟨j, hj_lt, hj_ℂ⟩ := (isPrimitiveRoot_zetaℂ q).eq_pow_of_pow_eq_one hℂ
    refine ⟨j, hj_lt, RingOfIntegers.coe_injective (Subtype.ext ?_)⟩
    rw [show (((ζ_O ^ j : 𝓞 F) : F) : ℂ) = zetaℂ q ^ j by push_cast; rfl]
    exact hj_ℂ
  have hj1 : j = 1 := by
    by_contra hj_ne
    have hex_r : ∃ r, r ∈ Finset.range (q - 1) ∧ 1 - ζ_O ^ (r + 1) ∈ W.asIdeal := by
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        simpa [← hj_eq] using hsub_mem
      · refine ⟨j - 2, Finset.mem_range.mpr (by omega), ?_⟩
        have hfac : -(ζ_O ^ (q - 1)) * (τ_O ζ_O - ζ_O) = 1 - ζ_O ^ (j - 2 + 1) := by
          rw [← hj_eq, neg_mul, mul_sub, ← pow_add, ← pow_succ,
            show q - 1 + 1 = q by omega, hζ_O_prim.pow_eq_one,
            show q - 1 + j = q + (j - 2 + 1) by omega, pow_add, hζ_O_prim.pow_eq_one, one_mul]
          ring
        rw [← hfac]
        exact W.asIdeal.mul_mem_left _ hsub_mem
    obtain ⟨r, hr_mem, hr_W⟩ := hex_r
    have hprod_eq : ∏ k ∈ Finset.range (q - 1), (1 - ζ_O ^ (k + 1)) = (q : 𝓞 F) := by
      have hq_succ : q - 1 + 1 = q := by omega
      have hprim' : IsPrimitiveRoot ζ_O (q - 1 + 1) := hq_succ ▸ hζ_O_prim
      have hq_cast : ((q - 1 : ℕ) : 𝓞 F) + 1 = (q : 𝓞 F) := by exact_mod_cast hq_succ
      rw [← hq_cast]
      exact hprim'.prod_one_sub_pow_eq_order
    have hq_mem : (q : 𝓞 F) ∈ W.asIdeal := by
      rw [← hprod_eq, ← Finset.mul_prod_erase _ _ hr_mem]
      exact W.asIdeal.mul_mem_right _ hr_W
    have hp_dvd_q : p ∣ q := (W.natCast_mem_iff_dvd hW).mp hq_mem
    have hp_dvd_1 : p ∣ 1 := by
      have hmod_p : p ≡ 1 [MOD p] := hpq.of_dvd hp_dvd_q
      have h0 : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
      exact Nat.modEq_zero_iff_dvd.mp (hmod_p.symm.trans h0)
    exact hp.not_dvd_one hp_dvd_1
  have hτ_ζ : τ ζ_F = ζ_F := by
    have h1 := congrArg (algebraMap (𝓞 F) F) hj_eq
    rw [hj1, pow_one] at h1
    exact (hτ_O_coe ζ_O).symm.trans h1.symm
  ext ⟨x, hx⟩
  change (τ ⟨x, hx⟩ : ℂ) = x
  let S : IntermediateField ℚ ℂ := (IntermediateField.fixedField (Subgroup.zpowers τ)).map F.val
  have hle : F ≤ S := by
    change IntermediateField.adjoin ℚ {zetaℂ q} ≤ S
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    refine ⟨ζ_F, fun ⟨g, hg⟩ ↦ ?_, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change (τ ^ k) ζ_F = ζ_F
    clear hg
    have hτ_inv : τ⁻¹ ζ_F = ζ_F := by
      apply τ.injective
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hτ_ζ]
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hτ_ζ, ih]
    | pred n ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hτ_inv, ih]
  obtain ⟨y, hy, hyx⟩ := hle hx
  have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
  have hfix := hy ⟨τ, Subgroup.mem_zpowers τ⟩
  rw [hyeq] at hfix
  exact congrArg Subtype.val hfix

/-- Subfield descent of complete splitting: if `L₁ ≤ L₂` and `p` splits completely in `L₂`, then
`p` splits completely in `L₁`. -/
lemma isSplitCompletely_of_le {L₁ L₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ L₁] [NumberField L₁] [FiniteDimensional ℚ L₂] [NumberField L₂]
    (hle : L₁ ≤ L₂) {p : ℕ} (hp : p.Prime) (h2 : IsSplitCompletely L₂ p) :
    IsSplitCompletely L₁ p := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ L₁ L₂ := IsScalarTower.of_algebraMap_eq' rfl
  let f : 𝓞 L₁ →+* 𝓞 L₂ := RingOfIntegers.mapRingHom (IntermediateField.inclusion hle)
  let _ : Algebra (𝓞 L₁) (𝓞 L₂) := f.toAlgebra
  have : IsScalarTower ℤ (𝓞 L₁) (𝓞 L₂) := IsScalarTower.of_algebraMap_eq fun z ↦ by
    apply Subtype.ext; apply Subtype.ext
    change ((algebraMap ℤ (𝓞 L₂) z : 𝓞 L₂) : ℂ) = ((f (algebraMap ℤ (𝓞 L₁) z) : 𝓞 L₂) : ℂ)
    simp [f]
  have hf_inj : Function.Injective (algebraMap (𝓞 L₁) (𝓞 L₂)) := by
    intro a b hab
    apply Subtype.ext
    have := congrArg (fun x : 𝓞 L₂ ↦ (x : L₂).val) hab
    exact Subtype.ext this
  have : Algebra.IsIntegral (𝓞 L₁) (𝓞 L₂) :=
    Algebra.IsIntegral.tower_top (R := ℤ) (S := 𝓞 L₁) (T := 𝓞 L₂)
  intro w hw
  obtain ⟨W_id, -, hW_prime, hW_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := 𝓞 L₁) (S := 𝓞 L₂) w.asIdeal ⊥
      (by rw [Ideal.under_def, Ideal.comap_bot_of_injective _ hf_inj]; exact bot_le)
  have hp_in_W : (p : 𝓞 L₂) ∈ W_id := by
    have : algebraMap (𝓞 L₁) (𝓞 L₂) (p : 𝓞 L₁) ∈ W_id := by
      rw [← Ideal.mem_comap, ← Ideal.under_def, hW_over]; exact hw
    simpa [map_natCast] using this
  have hW_ne : W_id ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mem_bot] at hp_in_W
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp_in_W
  let W : FinPlace L₂ := ⟨W_id, hW_prime, hW_ne⟩
  obtain ⟨hWq, hWp2⟩ := h2 W hp_in_W
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
  have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff w.isPrime.ne_top hp_int).mpr (by simpa using hw)
  have : W.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff W.isPrime.ne_top hp_int).mpr (by simpa using hp_in_W)
  have : W.asIdeal.LiesOver w.asIdeal := ⟨hW_over.symm⟩
  have hWf : W.asIdeal.inertiaDeg ℤ = 1 := by
    have hpow : p ^ W.asIdeal.inertiaDeg ℤ = p ^ 1 := by
      rw [pow_one, ← W.q_eq_pow_inertiaDeg hp_in_W, hWq]
    exact Nat.pow_right_injective hp.one_lt hpow
  have hwf : w.asIdeal.inertiaDeg ℤ = 1 := by
    have htow := Ideal.inertiaDeg_tower (R := ℤ) w.asIdeal W.asIdeal
    rw [hWf] at htow
    exact (mul_eq_one.mp htow.symm).1
  refine ⟨by rw [w.q_eq_pow_inertiaDeg hw, hwf, pow_one], ?_⟩
  intro hwp2
  apply hWp2
  have hmap : algebraMap (𝓞 L₁) (𝓞 L₂) (p : 𝓞 L₁) ∈
      Ideal.map (algebraMap (𝓞 L₁) (𝓞 L₂)) (w.asIdeal ^ 2) :=
    Ideal.mem_map_of_mem _ hwp2
  rw [map_natCast, Ideal.map_pow] at hmap
  have hle_W : Ideal.map (algebraMap (𝓞 L₁) (𝓞 L₂)) w.asIdeal ≤ W.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, hW_over]
  exact (Ideal.pow_right_mono hle_W 2) hmap

/-- Restricting a stabilizer element of a finite place `W` of a Galois number field `L / ℚ` to a
normal intermediate field `B ≤ L` stabilizes the contracted prime ideal `W ∩ 𝓞 B`. -/
private lemma exists_comap_mem_stabilizer {B L : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ B] [NumberField B] [Normal ℚ B]
    [FiniteDimensional ℚ L] [NumberField L] [IsGalois ℚ L]
    [Algebra B L] [IsScalarTower ℚ B L]
    (hB : B ≤ L) (halg : ∀ a : B, algebraMap B L a = IntermediateField.inclusion hB a)
    {p : ℕ} (hp : p.Prime) (W : FinPlace L) (hW : (p : 𝓞 L) ∈ W.asIdeal)
    (σ : L ≃ₐ[ℚ] L) (hσ : σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) W.asIdeal) :
    let fB : 𝓞 B →+* 𝓞 L := RingOfIntegers.mapRingHom (IntermediateField.inclusion hB)
    ∃ (WB : FinPlace B), WB.asIdeal = W.asIdeal.comap fB ∧ (p : 𝓞 B) ∈ WB.asIdeal ∧
      AlgEquiv.restrictNormalHom B σ ∈ MulAction.stabilizer (B ≃ₐ[ℚ] B) WB.asIdeal := by
  let fB : 𝓞 B →+* 𝓞 L := RingOfIntegers.mapRingHom (IntermediateField.inclusion hB)
  let WB_id : Ideal (𝓞 B) := W.asIdeal.comap fB
  have hpB : (p : 𝓞 B) ∈ WB_id := by
    change fB (p : 𝓞 B) ∈ W.asIdeal
    simpa [map_natCast] using hW
  have hWB_ne : WB_id ≠ ⊥ := by
    intro hbot; rw [hbot, Ideal.mem_bot] at hpB
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hpB
  have hWB_prime : WB_id.IsPrime := W.isPrime.comap fB
  refine ⟨⟨WB_id, hWB_prime, hWB_ne⟩, rfl, hpB, ?_⟩
  change (AlgEquiv.restrictNormalHom B σ) • WB_id = WB_id
  have hcoe_smul {F : Type} [Field F] [NumberField F] (g : F ≃ₐ[ℚ] F) (a : 𝓞 F) :
      ((g • a : 𝓞 F) : F) = g (a : F) :=
    integralClosure.coe_smul g a
  have hcomm (τ : L ≃ₐ[ℚ] L) (x : 𝓞 B) :
      fB ((AlgEquiv.restrictNormalHom B τ) • x) = τ • fB x := by
    apply Subtype.ext
    change IntermediateField.inclusion hB ((AlgEquiv.restrictNormalHom B τ • x : 𝓞 B) : B) =
      ((τ • fB x : 𝓞 L) : L)
    rw [← halg, hcoe_smul, hcoe_smul]
    have hfB_coe : ((fB x : 𝓞 L) : L) = algebraMap B L (x : B) := (halg (x : B)).symm
    rw [hfB_coe]
    exact AlgEquiv.restrictNormal_commutes τ B (x : B)
  have hmem_smul {F : Type} [Field F] [NumberField F] (g : F ≃ₐ[ℚ] F) (J : Ideal (𝓞 F))
      (a : 𝓞 F) : a ∈ g • J ↔ g⁻¹ • a ∈ J := by
    constructor
    · intro ha
      have h : g⁻¹ • a ∈ g⁻¹ • (g • J) :=
        Ideal.mem_map_of_mem (MulSemiringAction.toRingHom (F ≃ₐ[ℚ] F) (𝓞 F) g⁻¹) ha
      rwa [inv_smul_smul] at h
    · intro ha
      have h : g • (g⁻¹ • a) ∈ g • J :=
        Ideal.mem_map_of_mem (MulSemiringAction.toRingHom (F ≃ₐ[ℚ] F) (𝓞 F) g) ha
      rwa [smul_inv_smul] at h
  have hσ_mem : ∀ y : 𝓞 L, σ⁻¹ • y ∈ W.asIdeal ↔ y ∈ W.asIdeal := fun y ↦ by
    have h := hmem_smul (F := L) σ W.asIdeal y
    rw [show σ • W.asIdeal = W.asIdeal from hσ] at h
    exact h.symm
  ext x
  rw [hmem_smul (F := B) (AlgEquiv.restrictNormalHom B σ) WB_id x]
  change fB ((AlgEquiv.restrictNormalHom B σ)⁻¹ • x) ∈ W.asIdeal ↔ fB x ∈ W.asIdeal
  rw [← map_inv, hcomm σ⁻¹ x, hσ_mem]

/-- Compositum ascent of complete splitting for two finite Galois subfields of `ℂ`. -/
lemma isSplitCompletely_sup (A B : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ A] [NumberField A] [IsGalois ℚ A]
    [FiniteDimensional ℚ B] [NumberField B] [IsGalois ℚ B]
    [FiniteDimensional ℚ ↥(A ⊔ B)] [NumberField ↥(A ⊔ B)]
    {p : ℕ} (hp : p.Prime) (hA : IsSplitCompletely A p) (hB : IsSplitCompletely B p) :
    IsSplitCompletely ↥(A ⊔ B) p := by
  set L : IntermediateField ℚ ℂ := A ⊔ B
  have : Normal ℚ L := IntermediateField.normal_sup (F := ℚ) (K := ℂ) A B
  have : IsGalois ℚ L := {}
  let _ : Algebra A L := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower ℚ A L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra B L := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
  have : Fact p.Prime := ⟨hp⟩
  intro W hW
  have hstab_triv : ∀ σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) W.asIdeal, σ = 1 := by
    intro σ hσ
    obtain ⟨WA, -, hpA, hσA⟩ :=
      exists_comap_mem_stabilizer (B := A) (L := L) le_sup_left (fun _ ↦ rfl) hp W hW σ hσ
    obtain ⟨WB, -, hpB, hσB⟩ :=
      exists_comap_mem_stabilizer (B := B) (L := L) le_sup_right (fun _ ↦ rfl) hp W hW σ hσ
    have hA1 : AlgEquiv.restrictNormalHom A σ = 1 :=
      eq_one_of_mem_stabilizer_of_isSplitCompletely A hp hA WA hpA _ hσA
    have hB1 : AlgEquiv.restrictNormalHom B σ = 1 :=
      eq_one_of_mem_stabilizer_of_isSplitCompletely B hp hB WB hpB _ hσB
    exact IntermediateField.restrictNormalHomSupProd_injective A B
      (Prod.ext (hA1.trans (map_one _).symm) (hB1.trans (map_one _).symm))
  have hcard1 : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) W.asIdeal) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hstab_triv a ha).trans (hstab_triv b hb).symm)⟩,
      ⟨1⟩⟩
  have hef : W.asIdeal.ramificationIdx ℤ * W.asIdeal.inertiaDeg ℤ = 1 := by
    rw [← card_stabilizer_eq_mul_of_isGalois L hp W hW, hcard1]
  obtain ⟨he1, hf1⟩ := mul_eq_one.mp hef
  refine ⟨by rw [W.q_eq_pow_inertiaDeg hW, hf1, pow_one], ?_⟩
  intro hp2
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : W.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff W.isPrime.ne_top hp_int).mpr (by simpa using hW)
  have hsp_ne : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hdvd2 : W.asIdeal ^ 2 ∣ Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.dvd_span_singleton]
    exact hp2
  have hle : 2 ≤ W.asIdeal.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) W.asIdeal hsp_ne,
      Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap_ne W.isPrime]
    have hfin :
        FiniteMultiplicity W.asIdeal (Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)})) :=
      FiniteMultiplicity.of_not_isUnit (fun h ↦ W.isPrime.ne_top (Ideal.isUnit_iff.mp h)) hmap_ne
    exact hfin.le_multiplicity_of_pow_dvd hdvd2
  omega

/-- If `p` splits completely in `P.KM_gal = P.K ⊔ P.M_gal` and `p ≡ 1 [MOD P.q₂ s ^ 2]`, then `p`
splits completely in `P.E s`. -/
lemma Parameters.isSplitCompletely_E_of_modEq_one (P : Parameters) (s : ℕ) {p : ℕ}
    (hp : p.Prime) (hmod : p ≡ 1 [MOD P.q₂ s ^ 2])
    (hsplit : IsSplitCompletely P.KM_gal p) :
    IsSplitCompletely (P.E s) p := by
  set A : IntermediateField ℚ ℂ := P.KM_gal
  set F₁ : IntermediateField ℚ ℂ := P.F₁ s
  set L : IntermediateField ℚ ℂ := A ⊔ F₁
  have : FiniteDimensional ℚ L := finiteDimensional_sup A F₁
  have : Normal ℚ L := IntermediateField.normal_sup (F := ℚ) (K := ℂ) A F₁
  have : IsGalois ℚ L := {}
  have : NumberField L := ⟨⟩
  have hE_le_L : P.E_field s ≤ L := by
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le ?_ le_sup_right)
    exact (IntermediateField.le_normalClosure P.M').trans (le_sup_right.trans le_sup_left)
  suffices hL : IsSplitCompletely L p from isSplitCompletely_of_le hE_le_L hp hL
  let _ : Algebra A L := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower ℚ A L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra F₁ L := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower ℚ F₁ L := IsScalarTower.of_algebraMap_eq' rfl
  have : Fact p.Prime := ⟨hp⟩
  intro W hW
  have hstab_triv : ∀ σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) W.asIdeal, σ = 1 := by
    intro σ hσ
    obtain ⟨WA, -, hpA, hσA⟩ :=
      exists_comap_mem_stabilizer (B := A) (L := L) le_sup_left (fun _ ↦ rfl) hp W hW σ hσ
    obtain ⟨WF, -, hpF, hσF⟩ :=
      exists_comap_mem_stabilizer (B := F₁) (L := L) le_sup_right (fun _ ↦ rfl) hp W hW σ hσ
    have hA1 : AlgEquiv.restrictNormalHom A σ = 1 :=
      eq_one_of_mem_stabilizer_of_isSplitCompletely A hp hsplit WA hpA _ hσA
    have hq₁_ge2 : 2 ≤ P.q₁ s := by
      have h16 : 16 ≤ P.q₀ :=
        Nat.le_of_dvd (NeZero.pos _) ((by norm_num : 16 ∣ 18480).trans P.dvd_q₀)
      have hq₀_le : P.q₀ ≤ P.q₁ s := Nat.le_mul_of_pos_right P.q₀ (NeZero.pos _)
      omega
    have hpq₁ : p ≡ 1 [MOD P.q₁ s] :=
      hmod.of_dvd (((dvd_mul_right (P.q₁ s) P.d).trans P.q₁_mul_d_dvd_q₂).trans
        (dvd_pow_self _ two_ne_zero))
    have hF1 : AlgEquiv.restrictNormalHom F₁ σ = 1 :=
      eq_one_of_mem_stabilizer_cycloField_ℂ hq₁_ge2 hp hpq₁ WF hpF _ hσF
    exact IntermediateField.restrictNormalHomSupProd_injective A F₁
      (Prod.ext (hA1.trans (map_one _).symm) (hF1.trans (map_one _).symm))
  have hcard1 : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) W.asIdeal) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hstab_triv a ha).trans (hstab_triv b hb).symm)⟩,
      ⟨1⟩⟩
  have hef : W.asIdeal.ramificationIdx ℤ * W.asIdeal.inertiaDeg ℤ = 1 := by
    rw [← card_stabilizer_eq_mul_of_isGalois L hp W hW, hcard1]
  obtain ⟨he1, hf1⟩ := mul_eq_one.mp hef
  refine ⟨by rw [W.q_eq_pow_inertiaDeg hW, hf1, pow_one], ?_⟩
  intro hp2
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : W.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff W.isPrime.ne_top hp_int).mpr (by simpa using hW)
  have hsp_ne : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hdvd2 : W.asIdeal ^ 2 ∣ Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.dvd_span_singleton]
    exact hp2
  have hle : 2 ≤ W.asIdeal.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) W.asIdeal hsp_ne,
      Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap_ne W.isPrime]
    have hfin :
        FiniteMultiplicity W.asIdeal (Ideal.map (algebraMap ℤ (𝓞 L)) (Ideal.span {(p : ℤ)})) :=
      FiniteMultiplicity.of_not_isUnit (fun h ↦ W.isPrime.ne_top (Ideal.isUnit_iff.mp h)) hmap_ne
    exact hfin.le_multiplicity_of_pow_dvd hdvd2
  omega

/-- Complete splitting in `P.K = ℚ(√-d)` for any prime `p ≡ 1 [MOD P.d]`. -/
lemma Parameters.isSplitCompletely_K_of_modEq_one (P : Parameters) {p : ℕ}
    (hp : p.Prime) (hmod : p ≡ 1 [MOD P.d]) : IsSplitCompletely P.K p := by
  have : Fact p.Prime := ⟨hp⟩
  have hchi : chiK P.d p = 1 := by
    simp [(ZMod.natCast_eq_natCast_iff p 1 P.d).2 hmod]
  have hp_ndvd_d : ¬ p ∣ P.d := by
    intro h_dvd
    have h1 : p ≡ 1 [MOD p] := hmod.of_dvd h_dvd
    have h0 : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0))
  intro w hw
  refine ⟨by simp [q_eq_iff_chiK_ne_neg_one w hw, hchi], fun hsq ↦ hp_ndvd_d ?_⟩
  have h_dvd : w.asIdeal ∣ differentIdeal ℤ (𝓞 P.K) := dvd_differentIdeal_of_mem_sq hsq
  have hd_mem : (P.d : 𝓞 P.K) ∈ differentIdeal ℤ (𝓞 P.K) := by
    rw [(different_eq_span_and_adjoin_betaK P.d).1, Ideal.mem_span_singleton]
    refine ⟨-sqrtNegDInt P.d, ?_⟩
    rw [mul_neg, ← sq, sqrtNegDInt_sq, neg_neg]
  exact (w.natCast_mem_iff_dvd hw).1 (Ideal.le_of_dvd h_dvd hd_mem)

/-- Complete splitting in a cyclotomic field `cycloField_ℂ q` (`2 ≤ q`) for any prime
`p ≡ 1 [MOD q]`. -/
lemma isSplitCompletely_cycloField_ℂ_of_modEq_one {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hp : p.Prime) (hpq : p ≡ 1 [MOD q]) : IsSplitCompletely (cycloField_ℂ q) p := by
  have : Fact p.Prime := ⟨hp⟩
  intro W hW
  have hstab := eq_one_of_mem_stabilizer_cycloField_ℂ hq2 hp hpq W hW
  have hcard1 :
      Nat.card (MulAction.stabilizer ((cycloField_ℂ q) ≃ₐ[ℚ] (cycloField_ℂ q)) W.asIdeal) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((hstab a ha).trans (hstab b hb).symm)⟩, ⟨1⟩⟩
  have hef : W.asIdeal.ramificationIdx ℤ * W.asIdeal.inertiaDeg ℤ = 1 := by
    rw [← card_stabilizer_eq_mul_of_isGalois (cycloField_ℂ q) hp W hW, hcard1]
  obtain ⟨he1, hf1⟩ := mul_eq_one.mp hef
  refine ⟨by rw [W.q_eq_pow_inertiaDeg hW, hf1, pow_one], ?_⟩
  intro hp2
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : W.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff W.isPrime.ne_top hp_int).mpr (by simpa using hW)
  have hsp_ne : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 (cycloField_ℂ q))) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hdvd2 : W.asIdeal ^ 2 ∣
      Ideal.map (algebraMap ℤ (𝓞 (cycloField_ℂ q))) (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.dvd_span_singleton]
    exact hp2
  have hle : 2 ≤ W.asIdeal.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) W.asIdeal hsp_ne,
      Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap_ne W.isPrime]
    have hfin : FiniteMultiplicity W.asIdeal
        (Ideal.map (algebraMap ℤ (𝓞 (cycloField_ℂ q))) (Ideal.span {(p : ℤ)})) :=
      FiniteMultiplicity.of_not_isUnit (fun h ↦ W.isPrime.ne_top (Ideal.isUnit_iff.mp h)) hmap_ne
    exact hfin.le_multiplicity_of_pow_dvd hdvd2
  omega

/-- Complete splitting in the fixed field `P.M''` plus `p ≡ 1 [MOD P.q₂ s ^ 2]` lifts to complete
splitting in `P.E s`, since `P.M'` is Galois over `ℚ` and `P.q₁ s * P.d ∣ P.q₂ s ^ 2`. -/
lemma Parameters.isSplitCompletely_E_of_isSplitCompletely_M''_modEq_one (P : Parameters) (s : ℕ)
    {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD P.q₂ s ^ 2])
    (hsplit : IsSplitCompletely P.M'' p) :
    IsSplitCompletely (P.E s) p := by
  have hmod_d : p ≡ 1 [MOD P.d] :=
    hmod.of_dvd ((dvd_mul_right P.d (P.q₀ ^ (s + 6))).trans (dvd_pow_self _ two_ne_zero))
  have hK_split : IsSplitCompletely P.K p := P.isSplitCompletely_K_of_modEq_one hp hmod_d
  have hq₁_ge2 : 2 ≤ P.q₁ s := by
    have h16 : 16 ≤ P.q₀ :=
      Nat.le_of_dvd (NeZero.pos _) ((by norm_num : 16 ∣ 18480).trans P.dvd_q₀)
    have hq₀_le : P.q₀ ≤ P.q₁ s := Nat.le_mul_of_pos_right P.q₀ (NeZero.pos _)
    omega
  have hpq₁ : p ≡ 1 [MOD P.q₁ s] :=
    hmod.of_dvd (((dvd_mul_right (P.q₁ s) P.d).trans P.q₁_mul_d_dvd_q₂).trans
      (dvd_pow_self _ two_ne_zero))
  have hF₁_split : IsSplitCompletely (P.F₁ s) p :=
    isSplitCompletely_cycloField_ℂ_of_modEq_one hq₁_ge2 hp hpq₁
  have : IsGalois ℚ P.M'' := P.toFieldData.instIsGaloisM''
  have : FiniteDimensional ℚ ↥(P.K ⊔ P.M'') := finiteDimensional_sup P.K P.M''
  have : NumberField ↥(P.K ⊔ P.M'') := ⟨⟩
  have : Normal ℚ ↥(P.K ⊔ P.M'') := IntermediateField.normal_sup (F := ℚ) (K := ℂ) P.K P.M''
  have : IsGalois ℚ ↥(P.K ⊔ P.M'') := {}
  have hKM''_split : IsSplitCompletely ↥(P.K ⊔ P.M'') p :=
    isSplitCompletely_sup P.K P.M'' hp hK_split hsplit
  have : FiniteDimensional ℚ ↥((P.K ⊔ P.M'') ⊔ P.F₁ s) :=
    finiteDimensional_sup (P.K ⊔ P.M'') (P.F₁ s)
  have : NumberField ↥((P.K ⊔ P.M'') ⊔ P.F₁ s) := ⟨⟩
  have hL_split : IsSplitCompletely ↥((P.K ⊔ P.M'') ⊔ P.F₁ s) p :=
    isSplitCompletely_sup (P.K ⊔ P.M'') (P.F₁ s) hp hKM''_split hF₁_split
  have hE_le : P.E_field s ≤ (P.K ⊔ P.M'') ⊔ P.F₁ s :=
    sup_le (le_sup_left.trans le_sup_left)
      (sup_le ((le_sup_left : P.M' ≤ P.M'').trans (le_sup_right.trans le_sup_left)) le_sup_right)
  exact isSplitCompletely_of_le hE_le hp hL_split

end CompleteSplitting

/-! ### Principal level primes `p₀, p₁` and level prime `N` from dyadic counts -/

/-- The conditions on each of the two primes `p₀`, `p₁` of admissible data, whose product
`M = p₀ p₁` is called the principal level: `p` is a prime `≡ 1` modulo `q₂² = P.q₂ s ^ 2` splitting
completely in `P.E s` in `[b ^ 10, b ^ 11]`, where `b = exp L`. -/
structure Parameters.IsPrincipalLevelPrime (P : Parameters) (s : ℕ) (L : ℝ) (p : ℕ) : Prop where
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `p ≡ 1` modulo `q₂²`. -/
  modEq_one : p ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p` splits completely in `P.E s`. -/
  splits : IsSplitCompletely (P.E s) p
  /-- `p` lies in `[b ^ 10, b ^ 11]`. -/
  mem_Icc : (p : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)

/-- The product `M = p₀ p₁` of the two primes of the principal level lies in `[b ^ 20, b ^ 22]`,
where `b = exp L`. -/
lemma Parameters.IsPrincipalLevelPrime.mul_mem_Icc {P : Parameters} {s p₀ p₁ : ℕ} {L : ℝ}
    (hp₀ : P.IsPrincipalLevelPrime s L p₀) (hp₁ : P.IsPrincipalLevelPrime s L p₁) :
    ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22) :=
  ⟨by grw [Nat.cast_mul, ← hp₀.mem_Icc.1, ← hp₁.mem_Icc.1, ← pow_add],
    by grw [Nat.cast_mul, hp₀.mem_Icc.2, hp₁.mem_Icc.2, ← pow_add]⟩

/-- A prime `N ≡ 1` modulo `4` is a sum `a ^ 2 + b ^ 2` of two squares (Fermat), hence the norm
`y ȳ` of `y = a + b i` in the CM field `E = P.E s`, which contains `i`. -/
lemma Parameters.exists_mul_star_eq_prime (P : Parameters) (s : ℕ) {N : ℕ} (hN : N.Prime)
    (h_mod : N ≡ 1 [MOD 4]) : ∃ y : 𝓞 (P.E s), y * star y = N := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨a, b, hab : a ^ 2 + b ^ 2 = N⟩ := Nat.Prime.sq_add_sq (h_mod.trans_ne (by norm_num))
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 (P.E s), i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  refine ⟨a + b * i, ?_⟩
  simp only [← hab, star_add, star_mul, hi_star, star_natCast, Nat.cast_add, Nat.cast_pow]
  linear_combination -(b : 𝓞 (P.E s)) ^ 2 * hi_sq

/-- **Dyadic principal-level prime pair (`p₀ ≠ p₁`, `α * star α = p₀ * p₁`):**
If the dyadic set `(b¹⁰, 2 b¹⁰]` contains at least `classNumber P.K + 1` primes splitting
completely in `P.M''` with `p ≡ 1 [MOD P.q₂ s ^ 2]`, and `1 ≤ L = log b`, then there exist two
distinct `IsPrincipalLevelPrime`s `p₀, p₁ ∈ [b¹⁰, b¹¹]` and `α : 𝓞 P.K` with
`α * star α = p₀ * p₁`. -/
lemma Parameters.exists_prime_pair_norm_of_dyadic (P : Parameters) (s : ℕ) {L : ℝ}
    (hL : 1 ≤ L)
    (hcount : (NumberField.classNumber P.K + 1 : ℝ) ≤
      ((P.toFieldData.dyadicSplitPrimes (P.q₂ s ^ 2) (exp (10 * L))).card : ℝ)) :
    ∃ (p₀ p₁ : ℕ) (α : 𝓞 P.K),
      p₀ ≠ p₁ ∧
      P.IsPrincipalLevelPrime s L p₀ ∧
      P.IsPrincipalLevelPrime s L p₁ ∧
      α * star α = p₀ * p₁ := by
  set S : Finset ℕ := P.toFieldData.dyadicSplitPrimes (P.q₂ s ^ 2) (exp (10 * L))
  have hcard : NumberField.classNumber P.K + 1 ≤ S.card := by exact_mod_cast hcount
  let emb : Fin (NumberField.classNumber P.K + 1) ↪ S :=
    (Fin.castLEOrderEmb hcard).toEmbedding.trans (S.equivFin.symm.toEmbedding)
  let p : Fin (NumberField.classNumber P.K + 1) → ℕ := fun i ↦ (emb i).1
  have h_inj : p.Injective := Subtype.val_injective.comp emb.injective
  have h_mem (i : Fin (NumberField.classNumber P.K + 1)) : p i ∈ S := (emb i).2
  have hp (i) : (p i).Prime := (FieldData.mem_dyadicSplitPrimes.mp (h_mem i)).2.1
  have hspM (i) : IsSplitCompletely P.M'' (p i) := (FieldData.mem_dyadicSplitPrimes.mp (h_mem i)).2.2.1
  have hmod (i) : p i ≡ 1 [MOD P.q₂ s ^ 2] := (FieldData.mem_dyadicSplitPrimes.mp (h_mem i)).2.2.2
  have h_level (i) : P.IsPrincipalLevelPrime s L (p i) := by
    have hIoc := Finset.mem_Ioc.mp (FieldData.mem_dyadicSplitPrimes.mp (h_mem i)).1
    have hlow : exp L ^ 10 ≤ (p i : ℝ) := by
      have h1 : exp (10 * L) < (p i : ℝ) := (Nat.floor_lt (exp_pos _).le).mp hIoc.1
      rw [← exp_natCast_mul]
      simpa using h1.le
    have hhigh : (p i : ℝ) ≤ exp L ^ 11 := by
      have h1 : (p i : ℝ) ≤ 2 * exp (10 * L) :=
        (Nat.le_floor_iff (by positivity)).mp hIoc.2
      have h2 : (2 : ℝ) ≤ exp L := by linarith [add_one_le_exp L]
      calc (p i : ℝ) ≤ 2 * exp (10 * L) := h1
        _ ≤ exp L * exp (10 * L) := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
        _ = exp (11 * L) := by rw [← exp_add]; ring_nf
        _ = exp L ^ 11 := by rw [← exp_natCast_mul]; norm_num
    exact ⟨hp i, hmod i,
      P.isSplitCompletely_E_of_isSplitCompletely_M''_modEq_one s (hp i) (hmod i) (hspM i),
      ⟨hlow, hhigh⟩⟩
  have h_split (i : Fin (classNumber P.K + 1)) : ∃ I J : FinPlace P.K,
      I.q = p i ∧ J.q = p i ∧ Ideal.span {↑(p i)} = I.asIdeal * J.asIdeal := by
    have : Fact (p i).Prime := ⟨hp i⟩
    obtain ⟨I, hI⟩ := FinPlace.exists_natCast_mem P.K (p i)
    have hI_norm : I.q = p i := by
      simp [q_eq_iff_chiK_ne_neg_one I hI,
        P.chiK_eq_one_of_modEq_one ((hmod i).of_dvd (P.q₁_mul_d_dvd_q₂.pow two_ne_zero))]
    obtain ⟨J, -, ⟨-, h_inert : I.q = p i ^ 2⟩ | h_two⟩ := prime_inert_or_eq_mul I hI
    exacts [by nlinarith only [hI_norm, h_inert, (hp i).one_lt], ⟨I, J, h_two⟩]
  choose I J hI hJ hIJ using h_split
  obtain ⟨i, j, hij : i ≠ j, α, hα : (I i).asIdeal * (J j).asIdeal = .span {α}⟩ :=
    exists_ne_isPrincipal_mul (I := I) (J := J) fun i ↦ ⟨p i, (hIJ i).symm⟩
  exact ⟨p i, p j, α, h_inj.ne hij, h_level i, h_level j,
    by simp [← absNorm_span_eq_mul_star, ← hα, hI, hJ]⟩

/-- **Dyadic level prime (`N`, `β * star β = N`):**
If the dyadic set `(e^{V_N}, 2 e^{V_N}]` at `V_N = P.logLevelMin s m κ M L` contains at least one
prime splitting completely in `P.M''` with `p ≡ 1 [MOD P.q₂ s ^ 2]`, and `7 ≤ L`, then there exist
`N` and `β : 𝓞 (P.E s)` satisfying all level-prime conditions with `log N ∈ [V_N, V_N + √L]`. -/
lemma Parameters.exists_levelPrime_of_dyadic (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hL_seven : 7 ≤ L)
    (hcount : (1 : ℝ) ≤
      ((P.toFieldData.dyadicSplitPrimes (P.q₂ s ^ 2)
        (exp (P.logLevelMin s m κ M L))).card : ℝ)) :
    ∃ (N : ℕ) (y : 𝓞 (P.E s)),
      N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧ IsSplitCompletely (P.E s) N ∧
      log N ∈ Set.Icc (P.logLevelMin s m κ M L) (P.logLevelMin s m κ M L + √L) ∧
      y * star y = N := by
  set V : ℝ := P.logLevelMin s m κ M L
  set S : Finset ℕ := P.toFieldData.dyadicSplitPrimes (P.q₂ s ^ 2) (exp V)
  have hcard_pos : 0 < S.card := by
    have h1 : 1 ≤ S.card := by exact_mod_cast hcount
    omega
  obtain ⟨N, hN_mem⟩ := Finset.card_pos.mp hcard_pos
  have hIoc := Finset.mem_Ioc.mp (FieldData.mem_dyadicSplitPrimes.mp hN_mem).1
  have hN : N.Prime := (FieldData.mem_dyadicSplitPrimes.mp hN_mem).2.1
  have hspM : IsSplitCompletely P.M'' N := (FieldData.mem_dyadicSplitPrimes.mp hN_mem).2.2.1
  have hmod : N ≡ 1 [MOD P.q₂ s ^ 2] := (FieldData.mem_dyadicSplitPrimes.mp hN_mem).2.2.2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hlow : V ≤ log N := by
    have h1 : exp V < (N : ℝ) := (Nat.floor_lt (exp_pos V).le).mp hIoc.1
    exact (le_log_iff_exp_le hN_pos).2 h1.le
  have hhigh : log N ≤ V + √L := by
    have h1 : (N : ℝ) ≤ 2 * exp V := (Nat.le_floor_iff (by positivity)).mp hIoc.2
    have hlog2 : log 2 ≤ 1 := by
      rw [log_le_iff_le_exp two_pos]
      linarith [add_one_le_exp (1 : ℝ)]
    have h1_le_sqrt : (1 : ℝ) ≤ √L := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    calc log N ≤ log (2 * exp V) := Real.log_le_log hN_pos h1
      _ = log 2 + V := by rw [Real.log_mul two_ne_zero (exp_pos V).ne', Real.log_exp]
      _ ≤ V + √L := by linarith
  have h_four : 4 ∣ P.q₂ s ^ 2 :=
    calc 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_q₀
      _ ∣ P.q₁ s * P.d := (dvd_mul_right P.q₀ (towerDeg s)).mul_right P.d
      _ ∣ P.q₂ s ^ 2 := P.q₁_mul_d_dvd_q₂.pow two_ne_zero
  obtain ⟨y, hy⟩ := P.exists_mul_star_eq_prime s hN (hmod.of_dvd h_four)
  exact ⟨N, y, hN, hmod,
    P.isSplitCompletely_E_of_isSplitCompletely_M''_modEq_one s hN hmod hspM,
    ⟨hlow, hhigh⟩, hy⟩

end New.General
