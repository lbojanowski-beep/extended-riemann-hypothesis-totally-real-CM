module

public import New.Reduction.SplitPrimeCount.Classification
public import New.Reduction.SplitPrimeCount.LowerBound
public import Lib.Analytic.EffectivePIT.QuadraticSplittingBridge
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# B1 L-Function Bridge (`New.General.regularLHecke` = `Lib.EffectivePIT.quadLOf`)

Connects the Hecke `L`-functions entering `New.General.SplitPrimeCount` (`L-a1` / `L-a2` / `L-a3`) to
the quadratic `L`-functions `Lib.EffectivePIT.quadLOf` whose zero-free exclusion is proved by
`Lib.EffectivePIT.lemma51_standard` and `Lib.EffectivePIT.lemma51_exclusion_and_tails`:

* **`χ_d = chiKHecke K d`** matches `quadLOf K (not_isSquare_neg_prime_one K hd hunram)`.
* **`ψ₂ * χ_d = fixedQuadraticHecke K q₀ * chiKHecke K d`** matches
  `quadLOf K (not_isSquare_neg_prime_mul (β := fixedRootO K hq2 hC_le_K) hd hunram _)`, where
  `fixedRootO K hq2 hC_le_K : 𝓞 K` is `ζ_{2^v} ∈ 𝓞 K` (`v = q₀.factorization 2`, a unit of norm
  `±1`, so `¬ d ∣ |N(β₂)|` holds automatically for every prime `d`).
-/

@[expose] public section

noncomputable section

open Complex Real Filter Topology Metric NumberField IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum GroundTheory.Global TauCeti TauCeti.ClassFieldTheory
open scoped NumberField Topology BigOperators ComplexConjugate Classical AdicCompletionExtension

namespace New.General.SplitPrimeCount

/-! ### Section 1: Finite-place rigidity for finite-order Hecke characters -/

section FinitePlaceRigidity

private lemma coe_mul_inv_circle (a b : Circle) :
    ((a * b⁻¹ : Circle) : ℂ) = (a : ℂ) * (b : ℂ)⁻¹ := by
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.inv_eq_conj (Circle.norm_coe b)]

private lemma heckeChar_mul_inv_local_trivial {K : Type} [Field K] [NumberField K]
    {ψ₁ ψ₂ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)}
    (h1 : ¬ v.asIdeal ∣ ψ₁.conductor) (h2 : ¬ v.asIdeal ∣ ψ₂.conductor) :
    ¬ v.asIdeal ∣ (ψ₁ * ψ₂⁻¹).conductor := by
  rw [HeckeCharacter.not_dvd_conductor_iff]
  intro a ha
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  have hu1 : ψ₁.localComponent v a = 1 :=
    (HeckeCharacter.not_dvd_conductor_iff ψ₁ v).mp h1 ha
  have hu2 : ψ₂.localComponent v a = 1 :=
    (HeckeCharacter.not_dvd_conductor_iff ψ₂ v).mp h2 ha
  change ((ψ₁ * ψ₂⁻¹).localComponent v a : ℂ) = 1
  have hval : ((ψ₁ * ψ₂⁻¹).localComponent v a : ℂ) =
      (ψ₁.localComponent v a : ℂ) * (ψ₂.localComponent v a : ℂ)⁻¹ := by
    rw [HeckeCharacter.localComponent_apply, HeckeCharacter.localComponent_apply,
      HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply,
      HeckeCharacter.toIdele_apply, HeckeCharacter.toIdele_apply]
    exact coe_mul_inv_circle _ _
  rw [hval, hu1, hu2, Circle.coe_one, inv_one, mul_one]

private lemma heckeChar_mul_inv_coeff_eq_one {K : Type} [Field K] [NumberField K]
    {ψ₁ ψ₂ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)}
    (h1 : ¬ v.asIdeal ∣ ψ₁.conductor) (h2 : ¬ v.asIdeal ∣ ψ₂.conductor)
    (heq : ψ₁.coeff v.asIdeal = ψ₂.coeff v.asIdeal) :
    (ψ₁ * ψ₂⁻¹).coeff v.asIdeal = 1 := by
  have h12 : ¬ v.asIdeal ∣ (ψ₁ * ψ₂⁻¹).conductor :=
    heckeChar_mul_inv_local_trivial h1 h2
  obtain ⟨ϖ, hϖ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
  have hc1 := ψ₁.coeff_asIdeal_of_not_dvd h1
  have hc2 := ψ₂.coeff_asIdeal_of_not_dvd h2
  have hc12 := (ψ₁ * ψ₂⁻¹).coeff_asIdeal_of_not_dvd h12
  rw [ψ₁.idealCharacter_primeIdealUnit h1 hϖ] at hc1
  rw [ψ₂.idealCharacter_primeIdealUnit h2 hϖ] at hc2
  rw [(ψ₁ * ψ₂⁻¹).idealCharacter_primeIdealUnit h12 hϖ] at hc12
  rw [hc12]
  have hval : ((ψ₁ * ψ₂⁻¹).localComponent v ϖ : ℂ) =
      (ψ₁.localComponent v ϖ : ℂ) * (ψ₂.localComponent v ϖ : ℂ)⁻¹ := by
    rw [HeckeCharacter.localComponent_apply, HeckeCharacter.localComponent_apply,
      HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply,
      HeckeCharacter.toIdele_apply, HeckeCharacter.toIdele_apply]
    exact coe_mul_inv_circle _ _
  rw [hval, ← hc1, ← hc2, heq]
  have hnorm : ‖ψ₂.coeff v.asIdeal‖ = 1 := by rw [hc2]; exact Circle.norm_coe _
  exact mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero))

private lemma heckeChar_mul_not_dvd_conductor {K : Type} [Field K] [NumberField K]
    {ψ₁ ψ₂ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)}
    (h1 : ¬ v.asIdeal ∣ ψ₁.conductor) (h2 : ¬ v.asIdeal ∣ ψ₂.conductor) :
    ¬ v.asIdeal ∣ (ψ₁ * ψ₂).conductor := by
  rw [HeckeCharacter.not_dvd_conductor_iff]
  intro a ha
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  have hu1 : ψ₁.localComponent v a = 1 :=
    (HeckeCharacter.not_dvd_conductor_iff ψ₁ v).mp h1 ha
  have hu2 : ψ₂.localComponent v a = 1 :=
    (HeckeCharacter.not_dvd_conductor_iff ψ₂ v).mp h2 ha
  change ((ψ₁ * ψ₂).localComponent v a : ℂ) = 1
  have hval : ((ψ₁ * ψ₂).localComponent v a : ℂ) =
      (ψ₁.localComponent v a : ℂ) * (ψ₂.localComponent v a : ℂ) := by
    rw [HeckeCharacter.localComponent_apply, HeckeCharacter.localComponent_apply,
      HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply,
      HeckeCharacter.toIdele_apply, HeckeCharacter.toIdele_apply]
    change (((ψ₁ _ * ψ₂ _ : Circle) : ℂ)) = _
    rw [Circle.coe_mul]
  rw [hval, hu1, hu2, Circle.coe_one, mul_one]

private lemma heckeChar_mul_coeff_eq {K : Type} [Field K] [NumberField K]
    {ψ₁ ψ₂ : HeckeCharacter K} {v : HeightOneSpectrum (𝓞 K)}
    (h1 : ¬ v.asIdeal ∣ ψ₁.conductor) (h2 : ¬ v.asIdeal ∣ ψ₂.conductor) :
    (ψ₁ * ψ₂).coeff v.asIdeal = ψ₁.coeff v.asIdeal * ψ₂.coeff v.asIdeal := by
  have h12 : ¬ v.asIdeal ∣ (ψ₁ * ψ₂).conductor := heckeChar_mul_not_dvd_conductor h1 h2
  obtain ⟨ϖ, hϖ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
  rw [ψ₁.coeff_asIdeal_of_not_dvd h1, ψ₂.coeff_asIdeal_of_not_dvd h2,
    (ψ₁ * ψ₂).coeff_asIdeal_of_not_dvd h12,
    ψ₁.idealCharacter_primeIdealUnit h1 hϖ,
    ψ₂.idealCharacter_primeIdealUnit h2 hϖ,
    (ψ₁ * ψ₂).idealCharacter_primeIdealUnit h12 hϖ,
    HeckeCharacter.localComponent_apply, HeckeCharacter.localComponent_apply,
    HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply,
    HeckeCharacter.toIdele_apply, HeckeCharacter.toIdele_apply]
  change (((ψ₁ _ * ψ₂ _ : Circle) : ℂ)) = _
  rw [Circle.coe_mul]

private lemma notMem_of_absNorm_gt {K : Type} [Field K] [NumberField K]
    {M : ℕ} (hM : M ≠ 0) {v : HeightOneSpectrum (𝓞 K)}
    (hgt : M ^ Module.finrank ℚ K < Ideal.absNorm v.asIdeal) :
    (M : 𝓞 K) ∉ v.asIdeal := by
  intro hmem
  have hdvd : v.asIdeal ∣ Ideal.span {(M : 𝓞 K)} := Ideal.dvd_span_singleton.mpr hmem
  have hndvd := map_dvd Ideal.absNorm hdvd
  have hnorm : Ideal.absNorm (Ideal.span {(M : 𝓞 K)}) = M ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast,
      NumberField.RingOfIntegers.rank K]
  rw [hnorm] at hndvd
  have hle : Ideal.absNorm v.asIdeal ≤ M ^ Module.finrank ℚ K :=
    Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hM) _) hndvd
  omega

private lemma tendsto_prod_div_of_eq_on_compl {ι : Type*} [DecidableEq ι]
    (g1 g2 : ι → ℂ) (S : Finset ι)
    (hcompl : ∀ v ∉ S, g1 v = g2 v) (hne : ∀ v, g1 v ≠ 0) :
    Tendsto (fun T : Finset ι ↦ (∏ v ∈ T, g1 v) / ∏ v ∈ T, g2 v) atTop
      (𝓝 (∏ v ∈ S, (g1 v / g2 v))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop S] with T hST
  have hP1 : ∏ v ∈ T, g1 v = (∏ v ∈ T \ S, g1 v) * ∏ v ∈ S, g1 v := (Finset.prod_sdiff hST).symm
  have hP2 : ∏ v ∈ T, g2 v = (∏ v ∈ T \ S, g2 v) * ∏ v ∈ S, g2 v := (Finset.prod_sdiff hST).symm
  have hdiff_eq : ∏ v ∈ T \ S, g2 v = ∏ v ∈ T \ S, g1 v :=
    Finset.prod_congr rfl fun v hv ↦ (hcompl v (Finset.mem_sdiff.mp hv).2).symm
  have hdiff_ne : (∏ v ∈ T \ S, g1 v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ hne v
  rw [hP1, hP2, hdiff_eq, div_eq_mul_inv, mul_inv, mul_mul_mul_comm,
    mul_inv_cancel₀ hdiff_ne, one_mul, ← div_eq_mul_inv, Finset.prod_div_distrib]

private lemma ratio_LFunction_eq_finset_prod {K : Type} [Field K] [NumberField K]
    (η : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → η.coeff v.asIdeal = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    (1 : HeckeCharacter K).LFunction (σ : ℂ) / η.LFunction (σ : ℂ) =
      ∏ v ∈ S,
        ((1 - η.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))) /
         (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)))) := by
  classical
  have hs : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  let g1 : HeightOneSpectrum (𝓞 K) → ℂ := fun v ↦
    (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹
  let g2 : HeightOneSpectrum (𝓞 K) → ℂ := fun v ↦
    (1 - η.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)))⁻¹
  have hp1 : Tendsto (fun T : Finset (HeightOneSpectrum (𝓞 K)) ↦ ∏ v ∈ T, g1 v) atTop
      (𝓝 ((1 : HeckeCharacter K).LFunction (σ : ℂ))) := by
    refine ((1 : HeckeCharacter K).LFunction_hasProd_all hs).congr fun T ↦ Finset.prod_congr rfl ?_
    intro v _
    simp only [g1, HeckeCharacter.coeff_one v.ne_bot, one_mul]
  have hp2 : Tendsto (fun T : Finset (HeightOneSpectrum (𝓞 K)) ↦ ∏ v ∈ T, g2 v) atTop
      (𝓝 (η.LFunction (σ : ℂ))) :=
    η.LFunction_hasProd_all hs
  have hp_div : Tendsto (fun T : Finset (HeightOneSpectrum (𝓞 K)) ↦
        (∏ v ∈ T, g1 v) / ∏ v ∈ T, g2 v) atTop
      (𝓝 ((1 : HeckeCharacter K).LFunction (σ : ℂ) / η.LFunction (σ : ℂ))) :=
    hp1.div hp2 (η.LFunction_ne_zero hs)
  have hcompl : ∀ v ∉ S, g1 v = g2 v := fun v hv ↦ by
    simp only [g1, g2, hS v hv, one_mul]
  have hg1_ne : ∀ v : HeightOneSpectrum (𝓞 K), g1 v ≠ 0 := fun v ↦ by
    refine inv_ne_zero (sub_ne_zero.mpr fun h1 ↦ ?_)
    have hv1 : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
      by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hnorm : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [neg_re, Complex.ofReal_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hv1 (by linarith)
    rw [← h1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have h_lim := tendsto_prod_div_of_eq_on_compl g1 g2 S hcompl hg1_ne
  rw [tendsto_nhds_unique hp_div h_lim]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp only [g1, g2, div_eq_mul_inv, inv_inv, mul_comm]

private lemma norm_ratio_finset_prod_le {K : Type} [Field K] [NumberField K]
    (η : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) {σ : ℝ} (hσ : 1 < σ) :
    ‖∏ v ∈ S,
        ((1 - η.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))) /
         (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ))))‖ ≤
      ∏ v ∈ S, (2 / (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)) := by
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_
  have hv1 : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
    by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hr_pos : 0 < (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hr_le : (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
  have hr_lt1 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hv1 (by linarith)
  have hcp : (Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ : ℂ)) =
      (((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (by linarith)]
  rw [norm_div, hcp]
  have hnum : ‖1 - η.coeff v.asIdeal * (((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ)‖ ≤ 2 := by
    calc ‖1 - η.coeff v.asIdeal * (((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ)‖
        ≤ ‖(1 : ℂ)‖ + ‖η.coeff v.asIdeal * (((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + 1 * ((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)) := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
          gcongr
          exact η.norm_coeff_le v.asIdeal
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hden_ge : 1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ≤
      ‖(1 : ℂ) - (((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := by
    rw [show (1 : ℂ) - (((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) =
        ((1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_lt1)]
    linarith
  have hden_pos : 0 < 1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hv1)
  exact div_le_div₀ zero_le_two hnum hden_pos hden_ge

/-- If two finite-order Hecke characters agree at all finite primes `v` with `(M : 𝓞 K) ∉ v.asIdeal`
(`M ≠ 0`), then they are equal as Hecke characters. -/
theorem heckeCharacter_eq_of_coeff_eventually_eq {K : Type} [Field K] [NumberField K]
    {ψ₁ ψ₂ : HeckeCharacter K}
    (hψ₁ : New.General.IsFiniteOrderHecke ψ₁) (hψ₂ : New.General.IsFiniteOrderHecke ψ₂)
    {M : ℕ} (hM : M ≠ 0)
    (hcoeff : ∀ v : HeightOneSpectrum (𝓞 K), (M : 𝓞 K) ∉ v.asIdeal →
      ¬ v.asIdeal ∣ ψ₁.conductor ∧ ¬ v.asIdeal ∣ ψ₂.conductor ∧
        ψ₁.coeff v.asIdeal = ψ₂.coeff v.asIdeal) :
    ψ₁ = ψ₂ := by
  classical
  let η : HeckeCharacter K := ψ₁ * ψ₂⁻¹
  have hη : New.General.IsFiniteOrderHecke η := hψ₁.mul hψ₂.inv
  have hη_eq : ∀ v : HeightOneSpectrum (𝓞 K), (M : 𝓞 K) ∉ v.asIdeal →
      η.coeff v.asIdeal = 1 := fun v hv ↦ by
    obtain ⟨h1, h2, heq⟩ := hcoeff v hv
    exact heckeChar_mul_inv_coeff_eq_one h1 h2 heq
  suffices hη1 : η = 1 by
    ext c
    have hc : ((ψ₁ c : Circle) : ℂ) * ((ψ₂ c : Circle) : ℂ)⁻¹ = 1 := by
      have hmul := congrArg (fun z : Circle ↦ (z : ℂ)) (DFunLike.congr_fun hη1 c)
      simpa [η, coe_mul_inv_circle] using hmul
    exact eq_of_mul_inv_eq_one hc
  by_contra hη_ne1
  let B : ℕ := M ^ Module.finrank ℚ K
  have hfin : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ B}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) B
  let S : Finset (HeightOneSpectrum (𝓞 K)) := hfin.toFinset
  have hS : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → η.coeff v.asIdeal = 1 := fun v hvS ↦ by
    have hv_gtB : B < Ideal.absNorm v.asIdeal := by
      have : ¬ Ideal.absNorm v.asIdeal ≤ B := fun hle ↦ hvS (hfin.mem_toFinset.mpr hle)
      omega
    exact hη_eq v (notMem_of_absNorm_gt hM hv_gtB)
  let C_S : ℝ := ∏ v ∈ S, (2 / (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹))
  have hratio_le : ∀ σ : ℝ, 1 < σ →
      ‖(1 : HeckeCharacter K).LFunction (σ : ℂ)‖ ≤ C_S * ‖η.continuedLFunction (σ : ℂ)‖ := by
    intro σ hσ
    have hs : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
    have hnorm := norm_ratio_finset_prod_le η S hσ
    rw [← ratio_LFunction_eq_finset_prod η S hS hσ, norm_div] at hnorm
    have hη_ne0 : η.LFunction (σ : ℂ) ≠ 0 := η.LFunction_ne_zero hs
    rw [div_le_iff₀ (norm_pos_iff.mpr hη_ne0)] at hnorm
    rwa [η.continuedLFunction_eq hs]
  obtain ⟨r, hr_ne, hr_lim⟩ := New.General.exists_residue_continuedLFunction_one (K := K)
  have hofReal_tendsto : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
          exact fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
  have hL1_tendsto : Tendsto (fun σ : ℝ ↦
      ‖((σ : ℂ) - 1) * (1 : HeckeCharacter K).LFunction (σ : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 ‖r‖) := by
    refine ((hr_lim.comp hofReal_tendsto).norm).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hs : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
    rw [Function.comp_apply, (1 : HeckeCharacter K).continuedLFunction_eq hs]
  have hη_cont : ContinuousAt (fun σ : ℝ ↦ C_S * ((σ - 1) * ‖η.continuedLFunction (σ : ℂ)‖)) 1 := by
    have hdiff := η.differentiable_continuedLFunction (hη.not_exists_eq_ideleModule_cpow hη_ne1)
    exact ContinuousAt.mul continuousAt_const <|
      (continuousAt_id.sub continuousAt_const).mul
        (hdiff.continuous.comp Complex.continuous_ofReal).norm.continuousAt
  have hzero_tendsto : Tendsto (fun σ : ℝ ↦ C_S * ((σ - 1) * ‖η.continuedLFunction (σ : ℂ)‖))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    simpa using hη_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have h_le_ev : (fun σ : ℝ ↦ ‖((σ : ℂ) - 1) * (1 : HeckeCharacter K).LFunction (σ : ℂ)‖)
      ≤ᶠ[𝓝[>] (1 : ℝ)]
      (fun σ : ℝ ↦ C_S * ((σ - 1) * ‖η.continuedLFunction (σ : ℂ)‖)) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have hσ1 : ‖(σ : ℂ) - 1‖ = σ - 1 := by
      rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [norm_mul, hσ1]
    calc (σ - 1) * ‖(1 : HeckeCharacter K).LFunction (σ : ℂ)‖
        ≤ (σ - 1) * (C_S * ‖η.continuedLFunction (σ : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (hratio_le σ hσ) (by linarith)
      _ = C_S * ((σ - 1) * ‖η.continuedLFunction (σ : ℂ)‖) := by ring
  exact hr_ne (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hL1_tendsto hzero_tendsto h_le_ev))

end FinitePlaceRigidity

/-! ### Section 2: Frobenius Euler coefficient for quadratic extensions `quadFieldOf K a` -/

section QuadraticCoeff

private lemma charP_quotient_of_liesOver {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.IsMaximal] :
    CharP (𝓞 K ⧸ v.asIdeal) (rationalPrimeBelow v) := by
  have hp := prime_rationalPrimeBelow v
  rw [CharP.charP_iff_prime_eq_zero hp]
  have hp_mem : (rationalPrimeBelow v : 𝓞 K) ∈ v.asIdeal := by
    have hunder := under_eq_span_rationalPrimeBelow v
    have hmem : (rationalPrimeBelow v : ℤ) ∈ v.asIdeal.under ℤ :=
      hunder ▸ Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem

private lemma isUnramifiedAt_quadFieldOf_of_not_dvd {K : Type} [Field K] [NumberField K]
    {a : 𝓞 K}
    {v : HeightOneSpectrum (𝓞 K)}
    (hdiscr : ((NumberField.discr (Lib.EffectivePIT.quadFieldOf K (a : K))).natAbs : 𝓞 K) ∉
      v.asIdeal)
    (Q : Ideal (𝓞 (Lib.EffectivePIT.quadFieldOf K (a : K))))
    [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q := by
  let L := Lib.EffectivePIT.quadFieldOf K (a : K)
  let p := rationalPrimeBelow v
  have hp : p.Prime := prime_rationalPrimeBelow v
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_mem_v : (p : 𝓞 K) ∈ v.asIdeal := by
    have hunder := under_eq_span_rationalPrimeBelow v
    have hmem : (p : ℤ) ∈ v.asIdeal.under ℤ := hunder ▸ Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  have hp_not_discr : ¬ (p : ℤ) ∣ NumberField.discr L := by
    intro hdvd
    obtain ⟨m, hm⟩ := Int.natCast_dvd.mp hdvd
    apply hdiscr
    have hcast : ((NumberField.discr L).natAbs : 𝓞 K) = (p : 𝓞 K) * (m : 𝓞 K) := by
      exact_mod_cast hm
    rw [hcast]
    exact v.asIdeal.mul_mem_right _ hp_mem_v
  have hp_mem_Q : (p : 𝓞 L) ∈ Q := by
    have h_over : v.asIdeal = Ideal.under (𝓞 K) Q := Ideal.LiesOver.over
    have hp_under : (p : 𝓞 K) ∈ Ideal.under (𝓞 K) Q := h_over ▸ hp_mem_v
    simpa using Ideal.mem_comap.mp hp_under
  have hQ_unram_Z : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hp_int).mp hp_not_discr Q ‹Q.IsPrime›
      (by simpa using hp_mem_Q)
  have hQ_ram_Z : Q.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have htower : Q.ramificationIdx ℤ = v.asIdeal.ramificationIdx ℤ * Q.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower (R := ℤ) v.asIdeal Q
  rw [hQ_ram_Z] at htower
  have hQ_ram_K : Q.ramificationIdx (𝓞 K) = 1 :=
    Nat.eq_one_of_dvd_one ⟨v.asIdeal.ramificationIdx ℤ, by rw [mul_comm, ← htower]⟩
  have hunder : Q.under (𝓞 K) = v.asIdeal := (Ideal.over_def Q v.asIdeal).symm
  have h_ne_bot : Q.under (𝓞 K) ≠ ⊥ := hunder ▸ v.ne_bot
  have h_prime : (Q.under (𝓞 K)).IsPrime := Ideal.IsPrime.under (𝓞 K) Q
  have : (Q.under (𝓞 K)).IsMaximal := h_prime.isMaximal h_ne_bot
  have : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := Ring.HasFiniteQuotients.finiteQuotient h_ne_bot
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) (Q.under (𝓞 K)) := inferInstance
  exact Ideal.ramificationIdx_eq_one_iff.mp hQ_ram_K

private lemma coeff_galCharToHecke_quadFieldOf {K : Type} [Field K] [NumberField K]
    {a : 𝓞 K} (hna : ¬ IsSquare (a : K))
    {v : HeightOneSpectrum (𝓞 K)}
    (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) (hva : a ∉ v.asIdeal)
    (hdiscr : ((NumberField.discr (Lib.EffectivePIT.quadFieldOf K (a : K))).natAbs : 𝓞 K) ∉
      v.asIdeal) :
    let _ : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    let L := Lib.EffectivePIT.quadFieldOf K (a : K)
    let _ : IsAbelianGalois K L := Lib.EffectivePIT.isAbelianGalois_quadFieldOf K hna
    let χ : HeckeCharacter K := New.Tower.toAlpogeHecke
      (New.Tower.galCharToHecke K L (Lib.EffectivePIT.quadNontrivialChar K hna))
      (New.Tower.galCharToHecke_isFiniteOrder K L (Lib.EffectivePIT.quadNontrivialChar K hna))
    ¬ v.asIdeal ∣ χ.conductor ∧
    χ.coeff v.asIdeal =
      ((quadraticChar (𝓞 K ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal a) : ℤ) : ℂ) := by
  intro _ _ _ _ L hAb χ
  let ρ := Lib.EffectivePIT.quadNontrivialChar K hna
  have hρ_ne : ρ ≠ 1 := Lib.EffectivePIT.quadNontrivialChar_ne_one K hna
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQlo
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
  have hQ_unram : Algebra.IsUnramifiedAt (𝓞 K) Q :=
    isUnramifiedAt_quadFieldOf_of_not_dvd hdiscr Q
  have hcond_zero : (abelianConductor K L).exponent v = 0 := by
    rw [exponent_abelianConductor v w, TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff,
      TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]
    exact hQ_unram
  have hunr : (New.Tower.galCharToHecke K L ρ).IsUnramifiedAt v := by
    rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]
    intro u0
    have hu_unit : IsUnit ((u0 : v.adicCompletionIntegers K) : v.adicCompletion K) :=
      IsUnit.map (v.adicCompletionIntegers K).subtype u0.isUnit
    let u : (v.adicCompletion K)ˣ := hu_unit.unit
    have hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 := by
      rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
      have hle1 : Valued.v (u : v.adicCompletion K) ≤ 1 := u0.1.2
      have hle2 : Valued.v ((u : v.adicCompletion K)⁻¹) ≤ 1 := by
        have hinv : (u : v.adicCompletion K)⁻¹ =
            ((u0.2 : v.adicCompletionIntegers K) : v.adicCompletion K) := by
          apply mul_left_cancel₀ u.ne_zero
          rw [mul_inv_cancel₀ u.ne_zero]
          have hval_inv : ((u0.1 : v.adicCompletionIntegers K) : v.adicCompletion K) *
              ((u0.2 : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
            rw [← Subring.coe_mul, u0.val_inv, Subring.coe_one]
          exact hval_inv.symm
        rw [hinv]
        exact u0.2.2
      rw [map_inv₀] at hle2
      have hge1 : 1 ≤ Valued.v (u : v.adicCompletion K) := by
        have hpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (u : v.adicCompletion K) :=
          pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr u.ne_zero)
        rwa [inv_le_one₀ hpos] at hle2
      exact le_antisymm hle1 hge1
    have hmem : (NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v u :
          NumberField.IdeleClassGroup (𝓞 K) K) ∈
        (TauCeti.GlobalNumberFields.ideleClassNormMap K L :
          NumberField.IdeleClassGroup (𝓞 L) L →* NumberField.IdeleClassGroup (𝓞 K) K).range :=
      (exponent_abelianConductor_le_iff v).mp hcond_zero.le u hu
    rw [← ker_ideleClassArtinMap, MonoidHom.mem_ker] at hmem
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
      MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [dite_eq_left hu_unit]
    change (ρ (ideleClassArtinMap K L
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u)) : ℂ) = 1
    rw [NumberField.IdeleClassGroup.ofAdicCompletion_apply, hmem, map_one, Units.val_one]
  have hndvd : ¬ v.asIdeal ∣ χ.conductor := by
    rw [χ.not_dvd_conductor_iff v]
    intro a_u ha_u
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change (χ.localComponent v a_u : ℂ) = 1
    rw [HeckeCharacter.localComponent_apply, New.Tower.coe_toAlpogeHecke_toIdele]
    let u0 : (v.adicCompletionIntegers K)ˣ :=
      ⟨⟨a_u.1, ha_u.1⟩, ⟨a_u.2, ha_u.2⟩, Subtype.ext a_u.3, Subtype.ext a_u.4⟩
    have hu0 := (NumberField.HeckeCharacter.isUnramifiedAt_iff.mp hunr) u0
    have hfin_eq : GroundTheory.Global.IdeleGroup.finiteEmbedding v a_u =
        NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v a_u := by
      apply Units.ext; apply Prod.ext <;> [rfl; (apply Subtype.ext; funext w'; rfl)]
    rw [hfin_eq]
    simpa [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, u0] using hu0
  refine ⟨hndvd, ?_⟩
  let σ : Gal(L/K) := ideleClassArtinMap K L (primeIdeleClass K v)
  have hσ : IsArithFrobAt (𝓞 K) σ Q := ideleClassArtinMap_isArithFrobAt L v Q
  have hcoeff_σ : χ.coeff v.asIdeal = (ρ σ : ℂ) := by
    rw [New.Tower.alpogeCoeff_asIdeal_eq _ _ v, ite_eq_left hunr]
    obtain ⟨u_uni, hu_tc, hprime⟩ := exists_isUniformizer_primeIdeleClass_eq K v
    have hu_val : Valued.v (u_uni : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
      have h1 := TauCeti.normalizedValuationWithZero_coe (K := v.adicCompletion K) u_uni
      rw [(TauCeti.isUniformizer_def u_uni).mp hu_tc] at h1
      rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at h1
      have h2 := congrArg Inv.inv h1
      simpa [inv_inv, WithZero.exp_eq_coe_ofAdd] using h2
    have hu_uni :
        (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).IsUniformizer
          (u_uni : v.adicCompletion K) :=
      TauCeti.isUniformizer_adicCompletion_iff.mpr hu_val
    rw [hunr.localValue_eq (u_uni : v.adicCompletion K) hu_uni]
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      MonoidHom.comp_apply, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [dite_eq_left u_uni.isUnit]
    have hu_eq : u_uni.isUnit.unit = u_uni := Units.ext rfl
    rw [hu_eq]
    change (ρ (ideleClassArtinMap K L
      (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u_uni)) : ℂ) = (ρ σ : ℂ)
    rw [← hprime]
  rw [hcoeff_σ]
  have hfinL : Module.finrank K L = 2 := Lib.EffectivePIT.finrank_quadFieldOf K hna
  have hcardG : Nat.card Gal(L/K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hfinL]
  let αK : L := ⟨Lib.EffectivePIT.algSqrt K (a : K),
    Lib.EffectivePIT.algSqrt_mem_quadFieldOf K (a : K)⟩
  have hαK_sq : αK ^ 2 = algebraMap K L (a : K) :=
    Subtype.ext (Lib.EffectivePIT.algSqrt_sq K (a : K))
  have hα_int : IsIntegral ℤ αK := by
    have ha_int : IsIntegral ℤ (algebraMap K L (a : K)) :=
      (NumberField.RingOfIntegers.isIntegral_coe a).map (IsScalarTower.toAlgHom ℤ K L)
    exact IsIntegral.of_pow two_pos (hαK_sq ▸ ha_int)
  let α : 𝓞 L := ⟨αK, hα_int⟩
  have hα_sq : α ^ 2 = algebraMap (𝓞 K) (𝓞 L) a := Subtype.ext hαK_sq
  have hσα_sq : (σ αK) ^ 2 = αK ^ 2 := by rw [← map_pow, hαK_sq, AlgEquiv.commutes]
  have hgen : Algebra.adjoin K ({αK} : Set L) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hInt : IsIntegral K (Lib.EffectivePIT.algSqrt K (a : K)) :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (a : K),
        Polynomial.monic_X_pow_sub_C (a : K) two_ne_zero,
        by simp [Lib.EffectivePIT.algSqrt_sq]⟩
    have hy' : y ∈ Algebra.adjoin K ({Lib.EffectivePIT.algSqrt K (a : K)} : Set (AlgebraicClosure K)) := by
      have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic
      rw [← this]; exact hy
    have himg : Algebra.adjoin K ({Lib.EffectivePIT.algSqrt K (a : K)} : Set (AlgebraicClosure K)) =
        (Algebra.adjoin K ({αK} : Set L)).map L.val := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [himg] at hy'
    obtain ⟨z, _, hzy⟩ := Subalgebra.mem_map.mp hy'
    have : z = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← this]
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcharP : CharP (𝓞 K ⧸ v.asIdeal) (rationalPrimeBelow v) := charP_quotient_of_liesOver v
  have hp2 : rationalPrimeBelow v ≠ 2 := by
    intro hp_eq
    apply hv2
    have hunder := under_eq_span_rationalPrimeBelow v
    have hmem : (2 : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [hunder, hp_eq]; exact Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  have hringChar : ringChar (𝓞 K ⧸ v.asIdeal) ≠ 2 := by
    rwa [ringChar.eq (𝓞 K ⧸ v.asIdeal) (rationalPrimeBelow v)]
  have h2F : (2 : 𝓞 K ⧸ v.asIdeal) ≠ 0 := fun h0 ↦ hv2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hneg1_ne1 : (-1 : 𝓞 K ⧸ v.asIdeal) ≠ 1 := fun h0 ↦ h2F (by linear_combination -h0)
  let abar : 𝓞 K ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal a
  have habar_ne : abar ≠ 0 := fun h0 ↦ hva (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hq_card : Fintype.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have hq_odd : Ideal.absNorm v.asIdeal % 2 = 1 := by
    rw [absNorm_eq_rationalPrimeBelow_pow v, Nat.pow_mod]
    have hp_odd : rationalPrimeBelow v % 2 = 1 :=
      (prime_rationalPrimeBelow v).eq_two_or_odd.resolve_left hp2
    rw [hp_odd, one_pow]; norm_num
  have hq_sub : 2 * (Ideal.absNorm v.asIdeal / 2) + 1 = Ideal.absNorm v.asIdeal := by omega
  have hqpow_eq : ((quadraticChar (𝓞 K ⧸ v.asIdeal) abar : ℤ) : 𝓞 K ⧸ v.asIdeal) =
      abar ^ (Ideal.absNorm v.asIdeal / 2) := by
    have h := quadraticChar_eq_pow_of_char_ne_two' hringChar abar
    rw [hq_card] at h
    exact h
  have hq_tri : quadraticChar (𝓞 K ⧸ v.asIdeal) abar = 1 ∨
      quadraticChar (𝓞 K ⧸ v.asIdeal) abar = -1 :=
    sq_eq_one_iff.mp (quadraticChar_sq_one habar_ne)
  have hα_notMem : α ∉ Q := fun hmem ↦ by
    have hα_mul : α * α = algebraMap (𝓞 K) (𝓞 L) a := by rw [← pow_two, hα_sq]
    have hsq_mem : algebraMap (𝓞 K) (𝓞 L) a ∈ Q := hα_mul ▸ Q.mul_mem_left α hmem
    have h_over : v.asIdeal = Ideal.under (𝓞 K) Q := Ideal.LiesOver.over
    have ha_under : a ∈ Ideal.under (𝓞 K) Q := Ideal.mem_comap.mp hsq_mem
    exact hva (h_over ▸ ha_under)
  have hfrob_rel : σ • α - α * algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2)) ∈ Q := by
    have hfrob_raw := hσ α
    have hcard_eq : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm v.asIdeal := by
      rw [(Ideal.over_def Q v.asIdeal).symm, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    rw [hcard_eq] at hfrob_raw
    have hpow_eq : α ^ Ideal.absNorm v.asIdeal =
        α * algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2)) := by
      calc α ^ Ideal.absNorm v.asIdeal
          = α ^ (2 * (Ideal.absNorm v.asIdeal / 2) + 1) := by rw [hq_sub]
        _ = (α ^ 2) ^ (Ideal.absNorm v.asIdeal / 2) * α := by rw [pow_add, pow_one, pow_mul]
        _ = α * algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2)) := by
            rw [hα_sq, map_pow, mul_comm]
    rwa [hpow_eq] at hfrob_raw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσα_sq with hfix | hneg
  · have hσ1 : σ = 1 := by
      refine AlgEquiv.ext fun x ↦ ?_
      have hx : x ∈ Algebra.adjoin K ({αK} : Set L) := by rw [hgen]; trivial
      exact Algebra.adjoin_induction
        (p := fun z _ ↦ σ z = z)
        (fun z hz ↦ by rcases Set.mem_singleton_iff.mp hz with rfl; exact hfix)
        (fun r ↦ σ.commutes r)
        (fun x₁ x₂ _ _ h1 h2 ↦ by rw [map_add, h1, h2])
        (fun x₁ x₂ _ _ h1 h2 ↦ by rw [map_mul, h1, h2])
        hx
    have hσα_eq : σ • α = α := Subtype.ext hfix
    rw [hσα_eq] at hfrob_rel
    have hprod : α * (1 - algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2))) ∈ Q := by
      convert hfrob_rel using 1; ring
    have hmemQ : 1 - algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2)) ∈ Q :=
      (hQp.mem_or_mem hprod).resolve_left hα_notMem
    have hmemv : 1 - a ^ (Ideal.absNorm v.asIdeal / 2) ∈ v.asIdeal := by
      have : algebraMap (𝓞 K) (𝓞 L) (1 - a ^ (Ideal.absNorm v.asIdeal / 2)) ∈ Q := by
        simpa [map_sub, map_one] using hmemQ
      have h_over : v.asIdeal = Ideal.under (𝓞 K) Q := Ideal.LiesOver.over
      have h_under : 1 - a ^ (Ideal.absNorm v.asIdeal / 2) ∈ Ideal.under (𝓞 K) Q :=
        Ideal.mem_comap.mp this
      rwa [← h_over] at h_under
    have hbar1 : abar ^ (Ideal.absNorm v.asIdeal / 2) = 1 := by
      have h0 : Ideal.Quotient.mk v.asIdeal (1 - a ^ (Ideal.absNorm v.asIdeal / 2)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmemv
      rw [map_sub, map_one, map_pow, sub_eq_zero] at h0
      exact h0.symm
    rw [hbar1] at hqpow_eq
    have hq1 : quadraticChar (𝓞 K ⧸ v.asIdeal) abar = 1 := by
      rcases hq_tri with h | h
      · exact h
      · rw [h, Int.cast_neg, Int.cast_one] at hqpow_eq
        exact absurd hqpow_eq hneg1_ne1
    rw [hσ1, map_one, Units.val_one, hq1, Int.cast_one]
  · have hσ_ne1 : σ ≠ 1 := by
      intro h1
      have hneg' : αK = -αK := by simpa [h1] using hneg
      have ha0 : a = 0 := by
        have h2α : (2 : L) * αK = 0 := by linear_combination hneg'
        have hα0 : αK = 0 := (mul_eq_zero.mp h2α).resolve_left (by norm_num)
        have haK0 : (a : K) = 0 := by
          apply (algebraMap K L).injective
          rw [← hαK_sq, hα0, zero_pow two_ne_zero, map_zero]
        exact Subtype.ext (by change (a : K) = (0 : K); exact haK0)
      exact hva (ha0 ▸ v.asIdeal.zero_mem)
    have hρσ_sq : (ρ σ : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      let _ : Fintype Gal(L/K) := Fintype.ofFinite _
      have hpow : σ ^ 2 = 1 := by
        rw [← hcardG, Nat.card_eq_fintype_card, pow_card_eq_one]
      rw [hpow, map_one, Units.val_one]
    have hρσ_ne1 : ρ σ ≠ 1 := by
      intro h1
      apply hρ_ne
      ext x
      by_cases hx : x = 1
      · rw [hx, map_one, map_one]
      · obtain ⟨u, -, hu⟩ := (Nat.card_eq_two_iff' (1 : Gal(L/K))).mp hcardG
        have heq : x = σ := (hu x hx).trans (hu σ hσ_ne1).symm
        rw [heq, h1, MonoidHom.one_apply]
    have hρσ_eq : (ρ σ : ℂ) = -1 :=
      (sq_eq_one_iff.mp hρσ_sq).resolve_left (fun h1 ↦ hρσ_ne1 (Units.ext h1))
    have hσα_eq : σ • α = -α := Subtype.ext hneg
    rw [hσα_eq] at hfrob_rel
    have hprod : α * (1 + algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2))) ∈ Q := by
      have : -(α * (1 + algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2)))) ∈ Q := by
        convert hfrob_rel using 1; ring
      simpa using Q.neg_mem this
    have hmemQ : 1 + algebraMap (𝓞 K) (𝓞 L) (a ^ (Ideal.absNorm v.asIdeal / 2)) ∈ Q :=
      (hQp.mem_or_mem hprod).resolve_left hα_notMem
    have hmemv : 1 + a ^ (Ideal.absNorm v.asIdeal / 2) ∈ v.asIdeal := by
      have : algebraMap (𝓞 K) (𝓞 L) (1 + a ^ (Ideal.absNorm v.asIdeal / 2)) ∈ Q := by
        simpa [map_add, map_one] using hmemQ
      have h_over : v.asIdeal = Ideal.under (𝓞 K) Q := Ideal.LiesOver.over
      have h_under : 1 + a ^ (Ideal.absNorm v.asIdeal / 2) ∈ Ideal.under (𝓞 K) Q :=
        Ideal.mem_comap.mp this
      rwa [← h_over] at h_under
    have hbar_neg1 : abar ^ (Ideal.absNorm v.asIdeal / 2) = -1 := by
      have h0 : Ideal.Quotient.mk v.asIdeal (1 + a ^ (Ideal.absNorm v.asIdeal / 2)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmemv
      rw [map_add, map_one, map_pow] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rw [hbar_neg1] at hqpow_eq
    have hqm1 : quadraticChar (𝓞 K ⧸ v.asIdeal) abar = -1 := by
      rcases hq_tri with h | h
      · rw [h, Int.cast_one] at hqpow_eq
        exact absurd hqpow_eq.symm hneg1_ne1
      · exact h
    rw [hρσ_eq, hqm1, Int.cast_neg, Int.cast_one]

end QuadraticCoeff

/-! ### Section 3: Explicit evaluation of `quadraticChar` for `-(d : 𝓞 K)` and `fixedRootO` -/

section ResidueEvaluations

private lemma geom_sum_mod_two_of_odd {p : ℕ} (hp : p % 2 = 1) (f : ℕ) :
    (∑ i ∈ Finset.range f, p ^ i) % 2 = f % 2 := by
  induction f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

private lemma int_pow_eq_of_sq_eq_one' {z : ℤ} (hz : z ^ 2 = 1) {a b : ℕ} (hab : a % 2 = b % 2) :
    z ^ a = z ^ b := by
  have ha : z ^ a = z ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hz, one_pow, one_mul]
  have hb : z ^ b = z ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [ha, hb, hab]

private lemma quadraticChar_neg_natCast_eq_jacobiSym {K : Type} [Field K] [NumberField K]
    {d : ℕ} (hd : d.Prime) (hd3 : d % 4 = 3)
    {v : HeightOneSpectrum (𝓞 K)} (hv2 : (2 : 𝓞 K) ∉ v.asIdeal) (hvd : (d : 𝓞 K) ∉ v.asIdeal) :
    let _ : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    quadraticChar (𝓞 K ⧸ v.asIdeal) (-(d : 𝓞 K ⧸ v.asIdeal)) =
      jacobiSym (Ideal.absNorm v.asIdeal : ℤ) d := by
  intro _ _ _ _
  let F := 𝓞 K ⧸ v.asIdeal
  let p := rationalPrimeBelow v
  let f := Ideal.inertiaDeg v.asIdeal ℤ
  have hp : p.Prime := prime_rationalPrimeBelow v
  have : Fact p.Prime := ⟨hp⟩
  have hcharP : CharP F p := charP_quotient_of_liesOver v
  have hp2 : p ≠ 2 := by
    intro h2
    apply hv2
    have hunder := under_eq_span_rationalPrimeBelow v
    have hmem : (2 : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [hunder, show (2 : ℤ) = (p : ℤ) by exact_mod_cast h2.symm]
      exact Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  have hpd : p ≠ d := by
    intro hpd'
    apply hvd
    have hunder := under_eq_span_rationalPrimeBelow v
    have hmem : (d : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [hunder, show (d : ℤ) = (p : ℤ) by exact_mod_cast hpd'.symm]
      exact Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hringChar : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
  have h2ne : (2 : F) ≠ 0 := fun h0 ↦ hv2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hneg1_ne1 : (-1 : F) ≠ 1 := fun h0 ↦ h2ne (by linear_combination -h0)
  have hnd_ne : (-(d : F)) ≠ 0 := fun h0 ↦ hvd (Ideal.Quotient.eq_zero_iff_mem.mp (neg_eq_zero.mp h0))
  have hnorm_eq : Ideal.absNorm v.asIdeal = p ^ f := absNorm_eq_rationalPrimeBelow_pow v
  have hcard : Fintype.card F = p ^ f := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hnorm_eq]
  let S : ℕ := ∑ i ∈ Finset.range f, p ^ i
  have hdiv2 : Fintype.card F / 2 = (p / 2) * S := by
    have hgeom : (p - 1) * S = p ^ f - 1 := by
      have haux : ∀ n : ℕ, (p - 1) * (∑ i ∈ Finset.range n, p ^ i) = p ^ n - 1 := fun n ↦ by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have hm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
          have hle_pm : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ m)
          have hpm : (p - 1) * p ^ m = p ^ (m + 1) - p ^ m := by
            rw [pow_succ', Nat.sub_mul, one_mul]
          rw [hpm]
          omega
      exact haux f
    have h2p : 2 * (p / 2) = p - 1 := by omega
    have h2pf : 2 * (p ^ f / 2) = p ^ f - 1 := by
      have : p ^ f % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; norm_num
      omega
    have h2eq : 2 * ((p / 2) * S) = 2 * (p ^ f / 2) := by
      calc 2 * ((p / 2) * S) = (2 * (p / 2)) * S := by ring
        _ = (p - 1) * S := by rw [h2p]
        _ = p ^ f - 1 := hgeom
        _ = 2 * (p ^ f / 2) := h2pf.symm
    rw [hcard]
    omega
  have hstep : (-(d : F)) ^ (p / 2) = ((jacobiSym (p : ℤ) d : ℤ) : F) := by
    let φ : ZMod p →+* F := ZMod.castHom dvd_rfl F
    have hφ_neg : φ (-(d : ZMod p)) = -(d : F) := by simp [φ]
    have hringCharZ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    have hcardZ : Fintype.card (ZMod p) = p := ZMod.card p
    have hqZ : (quadraticChar (ZMod p) (-(d : ZMod p)) : ZMod p) = (-(d : ZMod p)) ^ (p / 2) := by
      have h := quadraticChar_eq_pow_of_char_ne_two' hringCharZ (-(d : ZMod p))
      rwa [hcardZ] at h
    have hmap := congrArg φ hqZ
    rw [map_pow, hφ_neg, map_intCast] at hmap
    rw [← hmap]
    have hleg : quadraticChar (ZMod p) (-(d : ZMod p)) = legendreSym p (-(d : ℤ)) := by
      simp [legendreSym]
    rw [hleg, Lib.EffectivePIT.legendreSym_neg_prime_eq_jacobiSym hp2 hd hd3]
  have hpow_eq : (-(d : F)) ^ (Fintype.card F / 2) = ((jacobiSym (Ideal.absNorm v.asIdeal : ℤ) d : ℤ) : F) := by
    rw [hnorm_eq, hdiv2, pow_mul, hstep, ← Int.cast_pow, Nat.cast_pow, jacobiSym.pow_left]
    congr 1
    have hjp_ne : jacobiSym (p : ℤ) d ≠ 0 := by
      intro h0
      rw [jacobiSym.eq_zero_iff] at h0
      rcases h0 with ⟨_, hgcd⟩
      rw [Int.gcd_natCast_natCast] at hgcd
      have hdvd : d ∣ p := by
        have h2 : Nat.gcd p d ∣ d := Nat.gcd_dvd_right p d
        rcases (Nat.dvd_prime hd).mp h2 with h0 | heq
        · exact (hgcd h0).elim
        · rw [← heq]; exact Nat.gcd_dvd_left p d
      exact hpd ((Nat.prime_dvd_prime_iff_eq hd hp).mp hdvd).symm
    have hjp_sq : jacobiSym (p : ℤ) d ^ 2 = 1 := by
      rcases jacobiSym.trichotomy (p : ℤ) d with h0 | h1 | hm1
      · exact (hjp_ne h0).elim
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    exact int_pow_eq_of_sq_eq_one' hjp_sq (geom_sum_mod_two_of_odd hp_odd f)
  have hpow_q : ((quadraticChar F (-(d : F)) : ℤ) : F) = (-(d : F)) ^ (Fintype.card F / 2) :=
    quadraticChar_eq_pow_of_char_ne_two' hringChar (-(d : F))
  rw [hpow_eq] at hpow_q
  have hq_tri : quadraticChar F (-(d : F)) = 1 ∨ quadraticChar F (-(d : F)) = -1 :=
    sq_eq_one_iff.mp (quadraticChar_sq_one hnd_ne)
  have hj_tri : jacobiSym (Ideal.absNorm v.asIdeal : ℤ) d = 1 ∨
      jacobiSym (Ideal.absNorm v.asIdeal : ℤ) d = -1 := by
    rcases jacobiSym.trichotomy (Ideal.absNorm v.asIdeal : ℤ) d with h0 | h1 | hm1
    · exfalso
      rw [jacobiSym.eq_zero_iff, Int.gcd_natCast_natCast, hnorm_eq] at h0
      have h2 : Nat.gcd (p ^ f) d ∣ d := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime hd).mp h2 with h1' | heq
      · exact h0.2 h1'
      · exact hpd ((Nat.prime_dvd_prime_iff_eq hd hp).mp
          (hd.dvd_of_dvd_pow (heq ▸ Nat.gcd_dvd_left _ _))).symm
    · exact Or.inl h1
    · exact Or.inr hm1
  rcases hq_tri with hq1 | hqm1 <;> rcases hj_tri with hj1 | hjm1
  · rw [hq1, hj1]
  · rw [hq1, hjm1, Int.cast_one, Int.cast_neg, Int.cast_one] at hpow_q
    exact absurd hpow_q.symm hneg1_ne1
  · rw [hqm1, hj1, Int.cast_one, Int.cast_neg, Int.cast_one] at hpow_q
    exact absurd hpow_q hneg1_ne1
  · rw [hqm1, hjm1]

/-- The primitive `2 ^ (q₀.factorization 2)`-th root of unity `ζ_{2^v} ∈ 𝓞 K` inside
`K ⊇ ℚ(ζ_{q₀})`. Since it is a root of unity, it is a unit in `𝓞 K` with `|N(fixedRootO)| = 1`. -/
def fixedRootO (K : IntermediateField ℚ ℂ) [NumberField K]
    {q₀ : ℕ} [NeZero q₀] (_hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K) : 𝓞 K :=
  let v := q₀.factorization 2
  let h2v_dvd : 2 ^ v ∣ q₀ := Nat.ordProj_dvd q₀ 2
  let h2v_le : New.General.cycloField_ℂ (2 ^ v) ≤ K :=
    (New.General.cycloField_ℂ_le_of_dvd h2v_dvd).trans hC_le_K
  let ζ : K := ⟨New.General.zetaℂ (2 ^ v), h2v_le (New.General.zetaℂ_mem_cycloField_ℂ (2 ^ v))⟩
  have hprim : IsPrimitiveRoot ζ (2 ^ v) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (New.General.isPrimitiveRoot_zetaℂ (2 ^ v))
  ⟨ζ, ⟨Polynomial.X ^ (2 ^ v) - 1, Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero _ two_ne_zero), by
    simp [hprim.pow_eq_one]⟩⟩

lemma fixedRootO_pow_eq_one (K : IntermediateField ℚ ℂ) [NumberField K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K) :
    fixedRootO K hq2 hC_le_K ^ (2 ^ q₀.factorization 2) = 1 := by
  have hprim : IsPrimitiveRoot (fixedRootO K hq2 hC_le_K : K) (2 ^ q₀.factorization 2) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (New.General.isPrimitiveRoot_zetaℂ (2 ^ q₀.factorization 2))
  exact Subtype.ext (by
    change ((fixedRootO K hq2 hC_le_K ^ (2 ^ q₀.factorization 2) : 𝓞 K) : K) = ((1 : 𝓞 K) : K)
    simp [hprim.pow_eq_one])

lemma fixedRootO_pow_half_eq_neg_one (K : IntermediateField ℚ ℂ) [NumberField K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K) :
    fixedRootO K hq2 hC_le_K ^ (2 ^ (q₀.factorization 2 - 1)) = -1 := by
  set v := q₀.factorization 2
  have hv : 1 ≤ v :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (NeZero.ne q₀)).mp hq2
  have hprim : IsPrimitiveRoot (fixedRootO K hq2 hC_le_K : K) (2 ^ v) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp (New.General.isPrimitiveRoot_zetaℂ (2 ^ v))
  have hsq : (fixedRootO K hq2 hC_le_K ^ (2 ^ (v - 1))) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hv]
    exact fixedRootO_pow_eq_one K hq2 hC_le_K
  have hne : fixedRootO K hq2 hC_le_K ^ (2 ^ (v - 1)) ≠ 1 := by
    intro h1
    have hK1 : ((fixedRootO K hq2 hC_le_K : K) ^ (2 ^ (v - 1))) = 1 := by
      have h' := congrArg (fun x : 𝓞 K ↦ (x : K)) h1
      simpa using h'
    have hpos : 2 ^ (v - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hlt : 2 ^ (v - 1) < 2 ^ v := Nat.pow_lt_pow_right one_lt_two (by omega)
    exact hprim.pow_ne_one_of_pos_of_lt hpos hlt hK1
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

lemma fixedRootO_ne_zero (K : IntermediateField ℚ ℂ) [NumberField K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K) :
    fixedRootO K hq2 hC_le_K ≠ 0 := by
  intro h0
  have h := fixedRootO_pow_eq_one K hq2 hC_le_K
  rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at h
  exact zero_ne_one h

lemma natAbs_norm_fixedRootO (K : IntermediateField ℚ ℂ) [NumberField K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K) :
    (Algebra.norm ℤ (fixedRootO K hq2 hC_le_K)).natAbs = 1 := by
  have hu : IsUnit (fixedRootO K hq2 hC_le_K) := by
    have hpow := fixedRootO_pow_eq_one K hq2 hC_le_K
    have h2 : 1 ≤ 2 ^ q₀.factorization 2 := Nat.one_le_pow _ _ two_pos
    rw [isUnit_iff_exists_inv]
    refine ⟨fixedRootO K hq2 hC_le_K ^ (2 ^ q₀.factorization 2 - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel h2, hpow]
  have hnu : IsUnit (Algebra.norm ℤ (fixedRootO K hq2 hC_le_K)) := hu.map (Algebra.norm ℤ)
  rcases Int.isUnit_iff.mp hnu with h | h <;> simp [h]

private lemma fixedQuadraticModChar_eq_quadraticChar (K : IntermediateField ℚ ℂ) [NumberField K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {v : HeightOneSpectrum (𝓞 K)} (hvq₀ : (q₀ : 𝓞 K) ∉ v.asIdeal) :
    let _ : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    (fixedQuadraticModChar q₀ (Ideal.absNorm v.asIdeal : ZMod (2 ^ (q₀.factorization 2 + 1))) : ℂ) =
      ((quadraticChar (𝓞 K ⧸ v.asIdeal)
        (Ideal.Quotient.mk v.asIdeal (fixedRootO K hq2 hC_le_K)) : ℤ) : ℂ) := by
  intro _ _ _ _
  let F := 𝓞 K ⧸ v.asIdeal
  set v₂ := q₀.factorization 2
  have hv₂ : 1 ≤ v₂ :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (NeZero.ne q₀)).mp hq2
  have hv2 : (2 : 𝓞 K) ∉ v.asIdeal := by
    intro hmem
    obtain ⟨t, ht⟩ := hq2
    apply hvq₀
    rw [show (q₀ : 𝓞 K) = (2 : 𝓞 K) * (t : 𝓞 K) by exact_mod_cast ht]
    exact v.asIdeal.mul_mem_right _ hmem
  have hp2 : rationalPrimeBelow v ≠ 2 := by
    intro h2
    apply hv2
    have hunder := under_eq_span_rationalPrimeBelow v
    have hmem : (2 : ℤ) ∈ v.asIdeal.under ℤ := by
      rw [hunder, h2]; exact Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  have hcharP : CharP F (rationalPrimeBelow v) := charP_quotient_of_liesOver v
  have hringChar : ringChar F ≠ 2 := by rwa [ringChar.eq F (rationalPrimeBelow v)]
  have h2ne : (2 : F) ≠ 0 := fun h0 ↦ hv2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hneg1_ne1 : (-1 : F) ≠ 1 := fun h0 ↦ h2ne (by linear_combination -h0)
  let βbar : F := Ideal.Quotient.mk v.asIdeal (fixedRootO K hq2 hC_le_K)
  have hβ_pow : βbar ^ (2 ^ v₂) = 1 := by
    simpa [βbar, ← map_pow] using congrArg (Ideal.Quotient.mk v.asIdeal)
      (fixedRootO_pow_eq_one K hq2 hC_le_K)
  have hβ_half : βbar ^ (2 ^ (v₂ - 1)) = -1 := by
    simpa [βbar, ← map_pow] using congrArg (Ideal.Quotient.mk v.asIdeal)
      (fixedRootO_pow_half_eq_neg_one K hq2 hC_le_K)
  have hβ_ne : βbar ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at hβ_pow
    exact zero_ne_one hβ_pow
  let u : Fˣ := Units.mk0 βbar hβ_ne
  have hu_pow : u ^ (2 ^ v₂) = 1 := Units.ext (by simpa [u] using hβ_pow)
  have hord_dvd : orderOf u ∣ 2 ^ v₂ := orderOf_dvd_of_pow_eq_one hu_pow
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk_lt_false : ¬ k < v₂ := by
    intro hlt
    have hk_le_sub : k ≤ v₂ - 1 := by omega
    have hpow_dvd : orderOf u ∣ 2 ^ (v₂ - 1) := by
      rw [hk_eq]; exact Nat.pow_dvd_pow 2 hk_le_sub
    have hu_half : u ^ (2 ^ (v₂ - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hpow_dvd
    have hβ1 : βbar ^ (2 ^ (v₂ - 1)) = 1 := by simpa [u] using congrArg Units.val hu_half
    rw [hβ_half] at hβ1
    exact hneg1_ne1 hβ1
  have hkv : k = v₂ := by omega
  have hord_eq : orderOf u = 2 ^ v₂ := hk_eq.trans (congrArg (2 ^ ·) hkv)
  have hq_card : Fintype.card F = Ideal.absNorm v.asIdeal := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  have hq_gt1 : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hdvd_card : 2 ^ v₂ ∣ Ideal.absNorm v.asIdeal - 1 := by
    rw [← hord_eq, ← hq_card, ← Fintype.card_units]
    exact orderOf_dvd_card
  obtain ⟨m, hm⟩ := hdvd_card
  have hq_eq : Ideal.absNorm v.asIdeal = 1 + 2 ^ v₂ * m := by omega
  have hpow_q : ((quadraticChar F βbar : ℤ) : F) = βbar ^ (Fintype.card F / 2) :=
    quadraticChar_eq_pow_of_char_ne_two' hringChar βbar
  have h2v : 2 ^ v₂ = 2 * 2 ^ (v₂ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hv₂, pow_succ']
  have hdiv2 : Fintype.card F / 2 = 2 ^ (v₂ - 1) * m := by
    have hcard_eq : Fintype.card F = 2 * (2 ^ (v₂ - 1) * m) + 1 := by
      rw [hq_card, hq_eq, h2v]; ring
    rw [hcard_eq]
    omega
  rw [hdiv2, pow_mul, hβ_half] at hpow_q
  have hq_tri : quadraticChar F βbar = 1 ∨ quadraticChar F βbar = -1 :=
    sq_eq_one_iff.mp (quadraticChar_sq_one hβ_ne)
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hmod : (Ideal.absNorm v.asIdeal : ZMod (2 ^ (v₂ + 1))) = 1 := by
      rw [hq_eq, show 1 + 2 ^ v₂ * (r + r) = 1 + 2 ^ (v₂ + 1) * r by rw [pow_succ']; ring]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    have hF1 : ((-1 : F) ^ (r + r)) = 1 := (Even.add_self r).neg_one_pow
    rw [hF1] at hpow_q
    have hq1 : quadraticChar F βbar = 1 := by
      rcases hq_tri with h | h
      · exact h
      · rw [h, Int.cast_neg, Int.cast_one] at hpow_q
        exact absurd hpow_q hneg1_ne1
    rw [hmod, map_one, hq1, Int.cast_one]
  · have hmod : (Ideal.absNorm v.asIdeal : ZMod (2 ^ (v₂ + 1))) =
        ((1 + 2 ^ v₂ : ℕ) : ZMod (2 ^ (v₂ + 1))) := by
      rw [hq_eq, show 1 + 2 ^ v₂ * (2 * r + 1) = (1 + 2 ^ v₂) + 2 ^ (v₂ + 1) * r by
        rw [pow_succ']; ring]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    have hFm1 : ((-1 : F) ^ (2 * r + 1)) = -1 := (Odd.neg_one_pow ⟨r, rfl⟩)
    rw [hFm1] at hpow_q
    have hqm1 : quadraticChar F βbar = -1 := by
      rcases hq_tri with h | h
      · rw [h, Int.cast_one] at hpow_q
        exact absurd hpow_q.symm hneg1_ne1
      · exact h
    rw [hmod, fixedQuadraticModChar_apply_one_add_two_pow hq2, hqm1, Int.cast_neg, Int.cast_one]

end ResidueEvaluations

/-! ### Section 4: Nontriviality and Main B1 L-Function Equality Bridges -/

section Bridges

private lemma exists_ideleClass_chiK_neg_one_fixedQuadratic_one
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (_hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {d : ℕ} [hd : Fact d.Prime] (hd_odd : Odd d) (hd_ndvd : ¬ d ∣ q₀)
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀ * d) ≤ New.General.cycloField_ℂ q₀) :
    ∃ c : GroundTheory.Global.IdeleClassGroup (↥K),
      chiKHecke (↥K) d c = -1 ∧ fixedQuadraticHecke (↥K) q₀ c = 1 := by
  have hd_gt2 : 2 < d := by
    have := hd.out.two_le
    have hne2 : d ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd 2) hd_odd
    omega
  have hringChar_d : ringChar (ZMod d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨x_ns, hx_ns⟩ := FiniteField.exists_nonsquare hringChar_d
  have hx_ne0 : x_ns ≠ 0 := fun h0 ↦ hx_ns (h0 ▸ ⟨0, by simp⟩)
  let g_d : (ZMod d)ˣ := Units.mk0 x_ns hx_ne0
  have hg_d : ((New.chiK d).ringHomComp (algebraMap ℤ ℂ)) (g_d : ZMod d) = -1 := by
    have hq_m1 : quadraticChar (ZMod d) x_ns = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hx_ns
    rw [MulChar.ringHomComp_apply, show New.chiK d = quadraticChar (ZMod d) from rfl]
    change ((quadraticChar (ZMod d) x_ns : ℤ) : ℂ) = -1
    rw [hq_m1, Int.cast_neg, Int.cast_one]
  have hcop_qd : Nat.Coprime (2 * q₀) d := by
    have hcop_d : Nat.Coprime d (2 * q₀) := by
      rw [hd.out.coprime_iff_not_dvd]
      intro hdvd
      rcases hd.out.dvd_mul.mp hdvd with h2 | hq
      · have : d = 2 := (Nat.prime_dvd_prime_iff_eq hd.out Nat.prime_two).mp h2
        omega
      · exact hd_ndvd hq
    exact hcop_d.symm
  let cr := ZMod.chineseRemainder hcop_qd
  let e : (ZMod (2 * q₀ * d))ˣ ≃* (ZMod (2 * q₀))ˣ × (ZMod d)ˣ :=
    (Units.mapEquiv cr.toMulEquiv).trans MulEquiv.prodUnits
  let u : (ZMod (2 * q₀ * d))ˣ := e.symm (1, g_d)
  have hu_cr : cr (u : ZMod (2 * q₀ * d)) = ((1 : ZMod (2 * q₀)), (g_d : ZMod d)) := by
    have h1 := congrArg (fun p : (ZMod (2 * q₀))ˣ × (ZMod d)ˣ ↦ ((p.1 : ZMod (2 * q₀)), (p.2 : ZMod d)))
      (e.apply_symm_apply (1, g_d))
    exact h1
  have hu_2q₀ : ZMod.unitsMap (dvd_mul_right (2 * q₀) d) u = 1 := by
    apply Units.ext
    have hcast : ZMod.castHom (dvd_mul_right (2 * q₀) d) (ZMod (2 * q₀)) (u : ZMod (2 * q₀ * d)) =
        (cr (u : ZMod (2 * q₀ * d))).1 := by
      simp [cr, ZMod.chineseRemainder]
    change ZMod.castHom (dvd_mul_right (2 * q₀) d) (ZMod (2 * q₀)) (u : ZMod (2 * q₀ * d)) = 1
    rw [hcast]
    exact congrArg Prod.fst hu_cr
  have hu_q₀ : u ∈ (ZMod.unitsMap ((dvd_mul_left q₀ 2).trans (dvd_mul_right (2 * q₀) d))).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change ZMod.castHom ((dvd_mul_left q₀ 2).trans (dvd_mul_right (2 * q₀) d)) (ZMod q₀)
        (u : ZMod (2 * q₀ * d)) = 1
    rw [← ZMod.castHom_comp (dvd_mul_left q₀ 2) (dvd_mul_right (2 * q₀) d), RingHom.comp_apply]
    have hu_coe : ZMod.castHom (dvd_mul_right (2 * q₀) d) (ZMod (2 * q₀)) (u : ZMod (2 * q₀ * d)) = 1 :=
      congrArg Units.val hu_2q₀
    rw [hu_coe, map_one]
  have hu_d : ZMod.unitsMap (dvd_mul_left d (2 * q₀)) u = g_d := by
    apply Units.ext
    have hcast : ZMod.castHom (dvd_mul_left d (2 * q₀)) (ZMod d) (u : ZMod (2 * q₀ * d)) =
        (cr (u : ZMod (2 * q₀ * d))).2 := by
      simp [cr, ZMod.chineseRemainder]
    change ZMod.castHom (dvd_mul_left d (2 * q₀)) (ZMod d) (u : ZMod (2 * q₀ * d)) = (g_d : ZMod d)
    rw [hcast]
    exact congrArg Prod.snd hu_cr
  have : NeZero (2 * q₀ * d) := ⟨mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne q₀)) hd.out.ne_zero⟩
  have hrange := range_ideleClassNormMod_eq_ker K
    ((dvd_mul_left q₀ 2).trans (dvd_mul_right (2 * q₀) d)) hC_le_K hdisj
  obtain ⟨c, hc⟩ : u ∈ (ideleClassNormMod K (2 * q₀ * d)).range := hrange ▸ hu_q₀
  refine ⟨c, ?_, ?_⟩
  · apply Subtype.ext
    change ((chiKHecke (↥K) d c : Circle) : ℂ) = -1
    dsimp only [chiKHecke]
    rw [coe_alpogeDirichletBaseChange_apply,
      ← unitsMap_ideleClassNormMod (dvd_mul_left d (2 * q₀)) c, hc, hu_d, hg_d]
  · apply Subtype.ext
    change ((fixedQuadraticHecke (↥K) q₀ c : Circle) : ℂ) = 1
    dsimp only [fixedQuadraticHecke]
    set v := q₀.factorization 2
    have h2vp1_2q : 2 ^ (v + 1) ∣ 2 * q₀ := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd q₀ 2)
    have h2vp1 : 2 ^ (v + 1) ∣ 2 * q₀ * d := h2vp1_2q.trans (dvd_mul_right _ d)
    have hu_2vp1 : ZMod.unitsMap h2vp1 u = 1 := by
      apply Units.ext
      change ZMod.castHom h2vp1 (ZMod (2 ^ (v + 1))) (u : ZMod (2 * q₀ * d)) = 1
      rw [← ZMod.castHom_comp h2vp1_2q (dvd_mul_right (2 * q₀) d), RingHom.comp_apply]
      have hu_coe : ZMod.castHom (dvd_mul_right (2 * q₀) d) (ZMod (2 * q₀)) (u : ZMod (2 * q₀ * d)) = 1 :=
        congrArg Units.val hu_2q₀
      rw [hu_coe, map_one]
    rw [coe_alpogeDirichletBaseChange_apply, ← unitsMap_ideleClassNormMod h2vp1 c, hc, hu_2vp1,
      Units.val_one, map_one]

theorem chiKHecke_ne_one (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {d : ℕ} [Fact d.Prime] (hd_odd : Odd d) (hd_ndvd : ¬ d ∣ q₀)
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀ * d) ≤ New.General.cycloField_ℂ q₀) :
    chiKHecke (↥K) d ≠ 1 := by
  obtain ⟨c, hc, -⟩ := exists_ideleClass_chiK_neg_one_fixedQuadratic_one
    K hq2 hC_le_K hd_odd hd_ndvd hdisj
  intro h1
  rw [h1] at hc
  have hval := congrArg (fun z : Circle ↦ (z : ℂ)) hc
  norm_num at hval

theorem fixedQuadraticHecke_mul_chiKHecke_ne_one
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {d : ℕ} [Fact d.Prime] (hd_odd : Odd d) (hd_ndvd : ¬ d ∣ q₀)
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀ * d) ≤ New.General.cycloField_ℂ q₀) :
    fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d ≠ 1 := by
  obtain ⟨c, hc1, hc2⟩ := exists_ideleClass_chiK_neg_one_fixedQuadratic_one
    K hq2 hC_le_K hd_odd hd_ndvd hdisj
  intro h1
  have hc := DFunLike.congr_fun h1 c
  change fixedQuadraticHecke (↥K) q₀ c * chiKHecke (↥K) d c = 1 at hc
  rw [hc1, hc2, mul_neg_one] at hc
  have hval := congrArg (fun z : Circle ↦ (z : ℂ)) hc
  norm_num at hval

private lemma quadLOf_congr {H : Type} [Field H] [NumberField H]
    {a b : H} (hab : a = b) (hna : ¬ IsSquare a) (hnb : ¬ IsSquare b) :
    Lib.EffectivePIT.quadLOf H hna = Lib.EffectivePIT.quadLOf H hnb := by
  subst hab
  rfl

/-- **B1 Bridge (i):** `New.General.regularLHecke (chiKHecke K d)` equals
`Lib.EffectivePIT.quadLOf K (not_isSquare_neg_prime_one K hd hunram)`. -/
theorem regularLHecke_chiKHecke_eq_quadLOf
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {d : ℕ} [hd : Fact d.Prime] (hd3 : d % 4 = 3) (hd_ndvd : ¬ d ∣ q₀)
    (hunram : ¬ (d : ℤ) ∣ NumberField.discr (↥K))
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀ * d) ≤ New.General.cycloField_ℂ q₀) :
    New.General.regularLHecke (chiKHecke (↥K) d) =
      Lib.EffectivePIT.quadLOf (↥K)
        (Lib.EffectivePIT.not_isSquare_neg_prime_one (↥K) hd.out hunram) := by
  have hd_odd : Odd d := hd.out.odd_of_ne_two (by omega)
  have hne1 : chiKHecke (↥K) d ≠ 1 :=
    chiKHecke_ne_one K hq2 hC_le_K hd_odd hd_ndvd hdisj
  let a : 𝓞 (↥K) := -(d : 𝓞 (↥K))
  have ha_eq : (a : ↥K) = -(d : ↥K) * ((1 : 𝓞 (↥K)) : ↥K) := by simp [a]
  have hna : ¬ IsSquare (a : ↥K) := by
    rw [ha_eq]
    exact Lib.EffectivePIT.not_isSquare_neg_prime_one (↥K) hd.out hunram
  let L := Lib.EffectivePIT.quadFieldOf (↥K) (a : ↥K)
  have : IsAbelianGalois (↥K) L := Lib.EffectivePIT.isAbelianGalois_quadFieldOf (↥K) hna
  let ρ := Lib.EffectivePIT.quadNontrivialChar (↥K) hna
  let χ_artin : HeckeCharacter (↥K) := New.Tower.toAlpogeHecke
    (New.Tower.galCharToHecke (↥K) L ρ)
    (New.Tower.galCharToHecke_isFiniteOrder (↥K) L ρ)
  have hχ_fin : New.General.IsFiniteOrderHecke (chiKHecke (↥K) d) :=
    New.General.isFiniteOrderHecke_alpogeDirichletBaseChange (↥K) _
  have hArtin_fin : New.General.IsFiniteOrderHecke χ_artin :=
    New.General.isFiniteOrderHecke_toAlpogeHecke _ _
  let M : ℕ := 2 * d * (NumberField.discr L).natAbs
  have hM : M ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hd.out.ne_zero)
      (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L))
  have hchar_eq : chiKHecke (↥K) d = χ_artin := by
    refine heckeCharacter_eq_of_coeff_eventually_eq hχ_fin hArtin_fin hM fun v hvM ↦ ?_
    have hv2 : (2 : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      have := v.asIdeal.mul_mem_right ((d * (NumberField.discr L).natAbs : ℕ) : 𝓞 (↥K)) h
      simpa [M, mul_assoc] using this)
    have hvd : (d : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      have h1 := v.asIdeal.mul_mem_left (2 : 𝓞 (↥K)) h
      have h2 := v.asIdeal.mul_mem_right ((NumberField.discr L).natAbs : 𝓞 (↥K)) h1
      simpa [M, mul_assoc] using h2)
    have hva : a ∉ v.asIdeal := fun h ↦ hvd (by simpa [a] using v.asIdeal.neg_mem h)
    have hv_discr : ((NumberField.discr L).natAbs : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      have := v.asIdeal.mul_mem_left ((2 * d : ℕ) : 𝓞 (↥K)) h
      simpa [M, mul_assoc] using this)
    have hndvd_χ : ¬ v.asIdeal ∣ (chiKHecke (↥K) d).conductor := fun hc ↦ hvd <|
      Ideal.dvd_span_singleton.mp (hc.trans (New.General.conductor_alpogeDirichletBaseChange_dvd _ _))
    obtain ⟨hndvd_A, hcoeff_A⟩ := coeff_galCharToHecke_quadFieldOf hna hv2 hva hv_discr
    refine ⟨hndvd_χ, hndvd_A, ?_⟩
    rw [hcoeff_A]
    dsimp only [chiKHecke]
    rw [New.General.coeff_alpogeDirichletBaseChange_of_not_dvd (↥K) _ hvd,
      MulChar.ringHomComp_apply, New.chiK_eq_legendreSym, jacobiSym.legendreSym.to_jacobiSym]
    have hqc := quadraticChar_neg_natCast_eq_jacobiSym hd.out hd3 hv2 hvd
    simpa [a] using congrArg (fun z : ℤ ↦ (z : ℂ)) hqc.symm
  have hfun_eq : New.General.regularLHecke (chiKHecke (↥K) d) =
      Lib.EffectivePIT.quadLOf (↥K) hna := by
    funext s
    rw [New.General.regularLHecke, ite_eq_right hne1, div_one,
      New.General.entireLHecke_of_ne_one hne1, hchar_eq]
    rfl
  exact hfun_eq.trans (quadLOf_congr ha_eq hna _)

private lemma not_dvd_conductor_fixedQuadraticHecke (K : IntermediateField ℚ ℂ) [NumberField K]
    (q₀ : ℕ) [NeZero q₀] {v : HeightOneSpectrum (𝓞 K)}
    (hv : ((2 ^ (q₀.factorization 2 + 1) : ℕ) : 𝓞 (↥K)) ∉ v.asIdeal) :
    ¬ v.asIdeal ∣ (fixedQuadraticHecke (↥K) q₀).conductor := fun hc ↦ hv <|
  Ideal.dvd_span_singleton.mp (hc.trans (New.General.conductor_alpogeDirichletBaseChange_dvd _ _))

private lemma not_dvd_conductor_chiKHecke (K : IntermediateField ℚ ℂ) [NumberField K]
    (d : ℕ) [Fact d.Prime] {v : HeightOneSpectrum (𝓞 K)} (hv : (d : 𝓞 (↥K)) ∉ v.asIdeal) :
    ¬ v.asIdeal ∣ (chiKHecke (↥K) d).conductor := fun hc ↦ hv <|
  Ideal.dvd_span_singleton.mp (hc.trans (New.General.conductor_alpogeDirichletBaseChange_dvd _ _))

/-- **B1 Bridge (ii):** `New.General.regularLHecke (fixedQuadraticHecke K q₀ * chiKHecke K d)` equals
`Lib.EffectivePIT.quadLOf K (not_isSquare_neg_prime_mul (β := fixedRootO K hq2 hC_le_K) hd hunram _)`. -/
theorem regularLHecke_fixedQuadratic_mul_chiKHecke_eq_quadLOf
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {d : ℕ} [hd : Fact d.Prime] (hd3 : d % 4 = 3) (hd_ndvd : ¬ d ∣ q₀)
    (hunram : ¬ (d : ℤ) ∣ NumberField.discr (↥K))
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀ * d) ≤ New.General.cycloField_ℂ q₀) :
    New.General.regularLHecke (fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d) =
      Lib.EffectivePIT.quadLOf (↥K)
        (Lib.EffectivePIT.not_isSquare_neg_prime_mul (β := fixedRootO K hq2 hC_le_K)
          hd.out hunram (by rw [natAbs_norm_fixedRootO K hq2 hC_le_K]; exact hd.out.not_dvd_one)) := by
  have hd_odd : Odd d := hd.out.odd_of_ne_two (by omega)
  have hne1 : fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d ≠ 1 :=
    fixedQuadraticHecke_mul_chiKHecke_ne_one K hq2 hC_le_K hd_odd hd_ndvd hdisj
  let β₂ := fixedRootO K hq2 hC_le_K
  let a : 𝓞 (↥K) := -(d : 𝓞 (↥K)) * β₂
  have ha_eq : (a : ↥K) = -(d : ↥K) * (β₂ : ↥K) := by simp [a]
  have hna : ¬ IsSquare (a : ↥K) := by
    rw [ha_eq]
    exact Lib.EffectivePIT.not_isSquare_neg_prime_mul (β := β₂) hd.out hunram
      (by rw [natAbs_norm_fixedRootO K hq2 hC_le_K]; exact hd.out.not_dvd_one)
  let L := Lib.EffectivePIT.quadFieldOf (↥K) (a : ↥K)
  have : IsAbelianGalois (↥K) L := Lib.EffectivePIT.isAbelianGalois_quadFieldOf (↥K) hna
  let ρ := Lib.EffectivePIT.quadNontrivialChar (↥K) hna
  let χ_artin : HeckeCharacter (↥K) := New.Tower.toAlpogeHecke
    (New.Tower.galCharToHecke (↥K) L ρ)
    (New.Tower.galCharToHecke_isFiniteOrder (↥K) L ρ)
  have hψ₂_fin : New.General.IsFiniteOrderHecke (fixedQuadraticHecke (↥K) q₀) :=
    New.General.isFiniteOrderHecke_alpogeDirichletBaseChange (↥K) _
  have hχd_fin : New.General.IsFiniteOrderHecke (chiKHecke (↥K) d) :=
    New.General.isFiniteOrderHecke_alpogeDirichletBaseChange (↥K) _
  have hprod_fin : New.General.IsFiniteOrderHecke (fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d) :=
    hψ₂_fin.mul hχd_fin
  have hArtin_fin : New.General.IsFiniteOrderHecke χ_artin :=
    New.General.isFiniteOrderHecke_toAlpogeHecke _ _
  let M : ℕ := 2 * q₀ * d * (NumberField.discr L).natAbs
  have hM : M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (NeZero.ne q₀)) hd.out.ne_zero)
      (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L))
  have hchar_eq : fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d = χ_artin := by
    refine heckeCharacter_eq_of_coeff_eventually_eq hprod_fin hArtin_fin hM fun v hvM ↦ ?_
    have hv2 : (2 : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      have := v.asIdeal.mul_mem_right ((q₀ * d * (NumberField.discr L).natAbs : ℕ) : 𝓞 (↥K)) h
      simpa [M, mul_assoc] using this)
    have hvq₀ : (q₀ : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      have h1 := v.asIdeal.mul_mem_left (2 : 𝓞 (↥K)) h
      have h2 := v.asIdeal.mul_mem_right ((d * (NumberField.discr L).natAbs : ℕ) : 𝓞 (↥K)) h1
      simpa [M, mul_assoc] using h2)
    have hv2q₀ : ((2 ^ (q₀.factorization 2 + 1) : ℕ) : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      obtain ⟨t, ht⟩ : 2 ^ (q₀.factorization 2 + 1) ∣ 2 * q₀ := by
        rw [pow_succ']
        exact Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd q₀ 2)
      have hmem2q : ((2 * q₀ : ℕ) : 𝓞 (↥K)) ∈ v.asIdeal := by
        rw [ht, Nat.cast_mul]; exact v.asIdeal.mul_mem_right _ h
      have := v.asIdeal.mul_mem_right ((d * (NumberField.discr L).natAbs : ℕ) : 𝓞 (↥K)) hmem2q
      simpa [M, mul_assoc] using this)
    have hvd : (d : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      have h1 := v.asIdeal.mul_mem_left ((2 * q₀ : ℕ) : 𝓞 (↥K)) h
      have h2 := v.asIdeal.mul_mem_right ((NumberField.discr L).natAbs : 𝓞 (↥K)) h1
      simpa [M, mul_assoc] using h2)
    have hv_discr : ((NumberField.discr L).natAbs : 𝓞 (↥K)) ∉ v.asIdeal := fun h ↦ hvM (by
      have := v.asIdeal.mul_mem_left ((2 * q₀ * d : ℕ) : 𝓞 (↥K)) h
      simpa [M, mul_assoc] using this)
    have hva : a ∉ v.asIdeal := fun h ↦ hvd (by
      have h2 : 1 ≤ 2 ^ q₀.factorization 2 := Nat.one_le_pow _ _ two_pos
      have hinv : β₂ * β₂ ^ (2 ^ q₀.factorization 2 - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel h2]
        exact fixedRootO_pow_eq_one K hq2 hC_le_K
      have := v.asIdeal.neg_mem (v.asIdeal.mul_mem_right (β₂ ^ (2 ^ q₀.factorization 2 - 1)) h)
      simpa [a, mul_assoc, hinv] using this)
    have hndvd_ψ₂ : ¬ v.asIdeal ∣ (fixedQuadraticHecke (↥K) q₀).conductor :=
      not_dvd_conductor_fixedQuadraticHecke K q₀ hv2q₀
    have hndvd_χd : ¬ v.asIdeal ∣ (chiKHecke (↥K) d).conductor :=
      not_dvd_conductor_chiKHecke K d hvd
    have hndvd_prod : ¬ v.asIdeal ∣ (fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d).conductor :=
      heckeChar_mul_not_dvd_conductor hndvd_ψ₂ hndvd_χd
    have hcoeff_prod : (fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d).coeff v.asIdeal =
        (fixedQuadraticHecke (↥K) q₀).coeff v.asIdeal * (chiKHecke (↥K) d).coeff v.asIdeal :=
      heckeChar_mul_coeff_eq hndvd_ψ₂ hndvd_χd
    obtain ⟨hndvd_A, hcoeff_A⟩ := coeff_galCharToHecke_quadFieldOf hna hv2 hva hv_discr
    refine ⟨hndvd_prod, hndvd_A, ?_⟩
    rw [hcoeff_prod, hcoeff_A]
    dsimp only [fixedQuadraticHecke, chiKHecke]
    rw [New.General.coeff_alpogeDirichletBaseChange_of_not_dvd (↥K) _ hv2q₀,
      New.General.coeff_alpogeDirichletBaseChange_of_not_dvd (↥K) _ hvd,
      MulChar.ringHomComp_apply, New.chiK_eq_legendreSym, jacobiSym.legendreSym.to_jacobiSym]
    have hqc_d := quadraticChar_neg_natCast_eq_jacobiSym hd.out hd3 hv2 hvd
    have hqc_β := fixedQuadraticModChar_eq_quadraticChar K hq2 hC_le_K hvq₀
    rw [hqc_β, ← hqc_d]
    have : v.asIdeal.IsMaximal := v.isMaximal
    let _ : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let _ : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
    rw [eq_intCast, ← Int.cast_mul, mul_comm (quadraticChar (𝓞 K ⧸ v.asIdeal) _)]
    have hmul_q : quadraticChar (𝓞 K ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal a) =
        quadraticChar (𝓞 K ⧸ v.asIdeal) (-(d : 𝓞 K ⧸ v.asIdeal)) *
          quadraticChar (𝓞 K ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal β₂) := by
      have hmk : Ideal.Quotient.mk v.asIdeal a =
          (-(d : 𝓞 K ⧸ v.asIdeal)) * Ideal.Quotient.mk v.asIdeal β₂ := by simp [a]
      rw [hmk, map_mul]
    rw [hmul_q]
  have hfun_eq : New.General.regularLHecke (fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d) =
      Lib.EffectivePIT.quadLOf (↥K) hna := by
    funext s
    rw [New.General.regularLHecke, ite_eq_right hne1, div_one,
      New.General.entireLHecke_of_ne_one hne1, hchar_eq]
    rfl
  exact hfun_eq.trans (quadLOf_congr ha_eq hna _)

/-- Transport `quadLOf K (1, d)` no-real-zero exclusion to `regularLHecke (chiKHecke K d)` on
`‖z - 1‖ ≤ twistExclusionConst K 1 / Real.log Q`. -/
theorem regularLHecke_chiKHecke_ne_zero_of_noRealZero
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {Q : ℝ} (hQ : 3 ≤ Q)
    {d : ℕ} [hd : Fact d.Prime] (hd3 : d % 4 = 3) (hdQ : (d : ℝ) ≤ Q)
    (hd_ndvd : ¬ d ∣ q₀) (hunram : ¬ (d : ℤ) ∣ NumberField.discr (↥K))
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀ * d) ≤ New.General.cycloField_ℂ q₀)
    (hno_real : ∀ r : ℝ,
      1 - Lib.EffectivePIT.twistExclusionConst (↥K) (1 : 𝓞 (↥K)) / Real.log Q ≤ r → r < 1 →
      Lib.EffectivePIT.quadLOf (↥K)
        (Lib.EffectivePIT.not_isSquare_neg_prime_one (↥K) hd.out hunram) (r : ℂ) ≠ 0) :
    ∀ z : ℂ, ‖z - 1‖ ≤ Lib.EffectivePIT.twistExclusionConst (↥K) (1 : 𝓞 (↥K)) / Real.log Q →
      New.General.regularLHecke (chiKHecke (↥K) d) z ≠ 0 := by
  intro z hz
  rw [regularLHecke_chiKHecke_eq_quadLOf K hq2 hC_le_K hd3 hd_ndvd hunram hdisj]
  exact Lib.EffectivePIT.quadLOf_ne_zero_of_norm_sub_one_le (↥K) one_ne_zero hQ hd.out
    hdQ hunram (by simp [hd.out.ne_one]) hno_real hz

/-- Transport `quadLOf K (fixedRootO, d)` no-real-zero exclusion to
`regularLHecke (fixedQuadraticHecke K q₀ * chiKHecke K d)` on
`‖z - 1‖ ≤ twistExclusionConst K (fixedRootO ...) / Real.log Q`. -/
theorem regularLHecke_fixedQuadratic_mul_chiKHecke_ne_zero_of_noRealZero
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    {Q : ℝ} (hQ : 3 ≤ Q)
    {d : ℕ} [hd : Fact d.Prime] (hd3 : d % 4 = 3) (hdQ : (d : ℝ) ≤ Q)
    (hd_ndvd : ¬ d ∣ q₀) (hunram : ¬ (d : ℤ) ∣ NumberField.discr (↥K))
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀ * d) ≤ New.General.cycloField_ℂ q₀)
    (hno_real : ∀ r : ℝ,
      1 - Lib.EffectivePIT.twistExclusionConst (↥K) (fixedRootO K hq2 hC_le_K) / Real.log Q ≤ r →
      r < 1 →
      Lib.EffectivePIT.quadLOf (↥K)
        (Lib.EffectivePIT.not_isSquare_neg_prime_mul (β := fixedRootO K hq2 hC_le_K)
          hd.out hunram (by rw [natAbs_norm_fixedRootO K hq2 hC_le_K]; exact hd.out.not_dvd_one))
        (r : ℂ) ≠ 0) :
    ∀ z : ℂ, ‖z - 1‖ ≤
        Lib.EffectivePIT.twistExclusionConst (↥K) (fixedRootO K hq2 hC_le_K) / Real.log Q →
      New.General.regularLHecke (fixedQuadraticHecke (↥K) q₀ * chiKHecke (↥K) d) z ≠ 0 := by
  intro z hz
  rw [regularLHecke_fixedQuadratic_mul_chiKHecke_eq_quadLOf K hq2 hC_le_K hd3 hd_ndvd hunram hdisj]
  exact Lib.EffectivePIT.quadLOf_ne_zero_of_norm_sub_one_le (↥K)
    (fixedRootO_ne_zero K hq2 hC_le_K) hQ hd.out hdQ hunram
    (by rw [natAbs_norm_fixedRootO K hq2 hC_le_K]; exact hd.out.not_dvd_one) hno_real hz

end Bridges

end New.General.SplitPrimeCount
