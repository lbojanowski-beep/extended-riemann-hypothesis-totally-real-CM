module

public import Lib.Analytic.EffectivePIT.ZeroFreeRegion
public import Lib.LFunctions.Factorization
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Biquadratic exceptional-zero exclusion for quadratic twists

This module proves:
1. A sharp divisibility and upper bound for the discriminant of any quadratic extension
   `L = K(√a)` (`a ∈ 𝓞 K`, `a ≠ 0`):
   `(discr L).natAbs ∣ (discr K).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs`.
2. An abstract biquadratic exceptional-zero exclusion theorem (`atMostOne_real_zero_of_biquadratic`)
   and its abelian-extension specialization via `New.Tower.analyticOrderNatAt_dedekindZetaC_eq_sum`.
3. The concrete exclusion for quadratic twists `H(√(-d * β)) / H` (for any fixed number field `H`
   and nonzero `β : 𝓞 H`): for `Q ≥ 3`, among all odd primes `d ∈ [Q/2, Q]` unramified in `H`
   and not dividing `Norm_{H/ℚ}(β)`, **at most one** prime `d` has a real zero of the associated
   quadratic Hecke L-function `quadL H β d` in `[1 - c(H, β) / log Q, 1)`.

Taking `β = 1` gives the exclusion for `L_{H, d}`; taking `H(√β) = K(ζ_{2^{v+1}})` gives the
exclusion for `ψ₂ · χ_{-d} ∘ N_K` (eliminating fixed-field Siegel–Walfisz).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric NumberField IsDedekindDomain IntermediateField Polynomial Set
  TauCeti TauCeti.LFunctions TauCeti.ClassFieldTheory New.Tower
open scoped NumberField Topology Real nonZeroDivisors IsMulCommutative

namespace Lib.EffectivePIT

/-! ### Part 1: Quadratic discriminant divisibility and upper bound -/

section QuadraticDiscriminant

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Norm tower for algebraic integers: `Algebra.norm ℤ (algebraMap (𝓞 K) (𝓞 L) x) = (Algebra.norm ℤ x) ^ [L : K]`,
proved by passing to the fraction fields `ℚ ⊆ K ⊆ L` (requires no freeness of `𝓞 L` over `𝓞 K`). -/
theorem norm_int_algebraMap_eq_pow (x : 𝓞 K) :
    Algebra.norm ℤ (algebraMap (𝓞 K) (𝓞 L) x) = (Algebra.norm ℤ x) ^ Module.finrank K L := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Int.cast_pow, Algebra.coe_norm_int]
  change Algebra.norm ℚ (algebraMap K L (x : K)) = _
  rw [← Algebra.norm_norm (R := ℚ) (S := K) (A := L), Algebra.norm_algebraMap, map_pow]

/-- **Discriminant divisibility for a quadratic extension `L = K(α)` with `α ^ 2 = a ∈ 𝓞 K`**:
`(discr L).natAbs ∣ (discr K).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs`. -/
theorem natAbs_discr_dvd_of_sq_eq {α : 𝓞 L} {a : 𝓞 K} (_ha : a ≠ 0)
    (hfin : Module.finrank K L = 2)
    (hgen : Algebra.adjoin K ({(α : L)} : Set L) = ⊤)
    (hsq : α ^ 2 = algebraMap (𝓞 K) (𝓞 L) a) :
    (discr L).natAbs ∣ (discr K).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs := by
  -- 1. Identify `minpoly (𝓞 K) α = X ^ 2 - C a`.
  have hInt : IsIntegral (𝓞 K) α := IsIntegralClosure.isIntegral (𝓞 K) L α
  have hIntK : IsIntegral K (α : L) := Algebra.IsIntegral.isIntegral (α : L)
  have hdeg_minK : (minpoly K (α : L)).natDegree = 2 := by
    let hpb := (Algebra.adjoin.powerBasis' hIntK).map
      ((Subalgebra.equivOfEq _ _ hgen).trans Subalgebra.topEquiv)
    have hdim : hpb.dim = 2 := by
      rw [← hpb.finrank, hfin]
    have hgen_eq : hpb.gen = (α : L) := by simp [hpb]
    have hmp : (minpoly K (α : L)).natDegree = hpb.dim := hgen_eq ▸ hpb.natDegree_minpoly
    omega
  have hdeg_minO : (minpoly (𝓞 K) α).natDegree = 2 := by
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions (R := 𝓞 K) K L hInt
    have hmon := minpoly.monic hInt
    have := congrArg Polynomial.natDegree hmap
    rw [hmon.natDegree_map, hdeg_minK] at this
    exact this.symm
  let P : (𝓞 K)[X] := X ^ 2 - C a
  have hP_monic : P.Monic := monic_X_pow_sub_C a two_ne_zero
  have hP_deg : P.natDegree = 2 := natDegree_X_pow_sub_C a
  have hP_eval : aeval α P = 0 := by
    simp [P, hsq]
  have hdvdP : minpoly (𝓞 K) α ∣ P := minpoly.isIntegrallyClosed_dvd hInt hP_eval
  have hmin_eq : minpoly (𝓞 K) α = P := by
    obtain ⟨q, hq⟩ := hdvdP
    have hq_monic : q.Monic := (minpoly.monic hInt).of_mul_monic_left (hq ▸ hP_monic)
    have hq_deg : q.natDegree = 0 := by
      have h1 := (minpoly.monic hInt).natDegree_mul hq_monic
      rw [← hq, hP_deg, hdeg_minO] at h1
      omega
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_one, mul_one]
  -- 2. Apply `aeval_derivative_mem_differentIdeal` to get `2 * α ∈ differentIdeal (𝓞 K) (𝓞 L)`.
  have hderiv : aeval α (derivative (minpoly (𝓞 K) α)) = 2 * α := by
    rw [hmin_eq]
    simp [P, derivative_sub, derivative_C]
    norm_num
  have hmem : (2 * α : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [← hderiv]
    exact aeval_derivative_mem_differentIdeal (𝓞 K) K L α hgen
  have hle : Ideal.span ({2 * α} : Set (𝓞 L)) ≤ differentIdeal (𝓞 K) (𝓞 L) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  -- 3. Take `Ideal.absNorm` and compute `(Algebra.norm ℤ (2 * α)).natAbs = (Algebra.norm ℤ (4 * a)).natAbs`.
  have hdiff_dvd : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ∣
      Ideal.absNorm (Ideal.span ({2 * α} : Set (𝓞 L))) :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  have hspan_norm : Ideal.absNorm (Ideal.span ({2 * α} : Set (𝓞 L))) =
      (Algebra.norm ℤ (2 * α)).natAbs :=
    Ideal.absNorm_span_singleton (2 * α)
  have hsq2 : (2 * α) ^ 2 = algebraMap (𝓞 K) (𝓞 L) (4 * a) := by
    rw [mul_pow, hsq, map_mul, map_ofNat]
    ring
  have hnorm_sq : (Algebra.norm ℤ (2 * α)).natAbs ^ 2 = (Algebra.norm ℤ (4 * a)).natAbs ^ 2 := by
    have h1 : Algebra.norm ℤ ((2 * α) ^ 2) = Algebra.norm ℤ (algebraMap (𝓞 K) (𝓞 L) (4 * a)) :=
      congrArg (Algebra.norm ℤ) hsq2
    rw [map_pow, norm_int_algebraMap_eq_pow, hfin] at h1
    have := congrArg Int.natAbs h1
    simpa [Int.natAbs_pow] using this
  have hnorm_eq : (Algebra.norm ℤ (2 * α)).natAbs = (Algebra.norm ℤ (4 * a)).natAbs :=
    Nat.pow_left_injective two_ne_zero hnorm_sq
  -- 4. Combine with `natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow`.
  have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    K (𝓞 K) L (𝓞 L)
  rw [htower, hfin, mul_comm]
  rw [hspan_norm, hnorm_eq] at hdiff_dvd
  exact mul_dvd_mul_left _ hdiff_dvd

/-- A nonzero algebraic integer has positive norm absolute value. -/
theorem natAbs_norm_pos_of_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    0 < (Algebra.norm ℤ x).natAbs := by
  rw [Nat.pos_iff_ne_zero, ← Ideal.absNorm_span_singleton, ne_eq, Ideal.absNorm_eq_zero_iff,
    Ideal.span_singleton_eq_bot]
  exact hx

/-- Upper-bound corollary of `natAbs_discr_dvd_of_sq_eq`. -/
theorem natAbs_discr_le_of_sq_eq {α : 𝓞 L} {a : 𝓞 K} (ha : a ≠ 0)
    (hfin : Module.finrank K L = 2)
    (hgen : Algebra.adjoin K ({(α : L)} : Set L) = ⊤)
    (hsq : α ^ 2 = algebraMap (𝓞 K) (𝓞 L) a) :
    (discr L).natAbs ≤ (discr K).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs := by
  have hdvd := natAbs_discr_dvd_of_sq_eq ha hfin hgen hsq
  have hpos : 0 < (discr K).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs := by
    have hD : (discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
    have h4a : (4 * a : 𝓞 K) ≠ 0 := mul_ne_zero (by norm_num) ha
    exact Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hD) 2) (natAbs_norm_pos_of_ne_zero h4a)
  exact Nat.le_of_dvd hpos hdvd

end QuadraticDiscriminant

/-! ### Part 2: Abstract and abelian-compositum exceptional-zero exclusion -/

section AbstractExclusion

/-- **Abstract biquadratic exceptional-zero exclusion**:
If a family of functions `L_f : ι → ℂ → ℂ` on an index set `I` has the property that for every
distinct `i, j ∈ I` there exists a number field `M` of degree `≤ N` and discriminant `|discr M| ≤ B`
whose Dedekind zeta function captures the sum of zero orders of `L_f i` and `L_f j` on `(-∞, 1)`,
then **at most one** `i ∈ I` has a real zero in `[1 - zfrConstant N / log (3 * B), 1)`. -/
theorem atMostOne_real_zero_of_biquadratic {ι : Type*} {I : Set ι} {L_f : ι → ℂ → ℂ}
    {N : ℕ} {B : ℝ} (_hB : 1 ≤ B)
    (hord_pos : ∀ i ∈ I, ∀ β : ℝ, β < 1 → L_f i (β : ℂ) = 0 →
      1 ≤ analyticOrderNatAt (L_f i) (β : ℂ))
    (hcomp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ (M : Type) (_ : Field M) (_ : NumberField M),
        Module.finrank ℚ M ≤ N ∧
        |(discr M : ℝ)| ≤ B ∧
        ∀ β : ℝ, β < 1 →
          analyticOrderNatAt (L_f i) (β : ℂ) + analyticOrderNatAt (L_f j) (β : ℂ) ≤
            analyticOrderNatAt (dedekindZetaC M) (β : ℂ))
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    {β₁ β₂ : ℝ}
    (hβ₁ : 1 - zfrConstant N / Real.log (3 * B) ≤ β₁ ∧ β₁ < 1)
    (hβ₂ : 1 - zfrConstant N / Real.log (3 * B) ≤ β₂ ∧ β₂ < 1)
    (hz₁ : L_f i (β₁ : ℂ) = 0) (hz₂ : L_f j (β₂ : ℂ) = 0) :
    i = j := by
  by_contra hij
  obtain ⟨M, _, _, hdeg, hdiscr, hsum_ord⟩ := hcomp i hi j hj hij
  have hlog_le : Real.log (3 * |(discr M : ℝ)|) ≤ Real.log (3 * B) :=
    Real.log_le_log (by linarith [one_le_abs_discr M]) (by linarith)
  have hlogM_pos : 0 < Real.log (3 * |(discr M : ℝ)|) := by
    simpa [logScale_zero] using logScale_pos M 0
  have hwidth : zfrConstant N / Real.log (3 * B) ≤ zfrConstant N / Real.log (3 * |(discr M : ℝ)|) :=
    div_le_div_of_nonneg_left (zfrConstant_pos N).le hlogM_pos hlog_le
  have hβ₁M : 1 - zfrConstant N / Real.log (3 * |(discr M : ℝ)|) ≤ β₁ ∧ β₁ < 1 :=
    ⟨by linarith [hβ₁.1], hβ₁.2⟩
  have hβ₂M : 1 - zfrConstant N / Real.log (3 * |(discr M : ℝ)|) ≤ β₂ ∧ β₂ < 1 :=
    ⟨by linarith [hβ₂.1], hβ₂.2⟩
  have h1 : 1 ≤ analyticOrderNatAt (L_f i) (β₁ : ℂ) := hord_pos i hi β₁ hβ₁.2 hz₁
  have h2 : 1 ≤ analyticOrderNatAt (L_f j) (β₂ : ℂ) := hord_pos j hj β₂ hβ₂.2 hz₂
  by_cases hβeq : β₁ = β₂
  · subst hβeq
    have hM := sum_analyticOrderNatAt_real_zeros_le_one (K := M) hdeg {β₁} (fun β hβ ↦ by
      simpa [Finset.mem_singleton.mp hβ] using hβ₁M)
    rw [Finset.sum_singleton] at hM
    have := hsum_ord β₁ hβ₁.2
    omega
  · have hM := sum_analyticOrderNatAt_real_zeros_le_one (K := M) hdeg {β₁, β₂} (fun β hβ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβ
      rcases hβ with rfl | rfl
      · exact hβ₁M
      · exact hβ₂M)
    rw [Finset.sum_pair hβeq] at hM
    have ho₁ := hsum_ord β₁ hβ₁.2
    have ho₂ := hsum_ord β₂ hβ₂.2
    omega

/-- **Abelian-compositum exceptional-zero exclusion** via `New.Tower.analyticOrderNatAt_dedekindZetaC_eq_sum`:
Given a family of finite-order nontrivial Hecke characters `χ_i` over `H`, if every distinct pair
`i ≠ j` is realized by two distinct Galois characters of a common finite abelian extension `M / H`
of degree `≤ N` and discriminant `|discr M| ≤ B`, then at most one `i` has a real zero of
`heckeLContinued (χ i) _` in `[1 - zfrConstant N / log (3 * B), 1)`. -/
theorem atMostOne_real_zero_of_abelian_compositum {H : Type} [Field H] [NumberField H]
    {ι : Type*} {I : Set ι}
    (χ : ι → NumberField.HeckeCharacter (𝓞 H) H)
    (hχ_fin : ∀ i, HeckeCharacterIsFiniteOrder (χ i))
    (hχ_ne : ∀ i ∈ I, χ i ≠ 1)
    {N : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hcomp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra H M) (_ : IsAbelianGalois H M)
        (ρ₁ ρ₂ : Gal(M/H) →* ℂˣ),
        Module.finrank ℚ M ≤ N ∧
        |(discr M : ℝ)| ≤ B ∧
        ρ₁ ≠ ρ₂ ∧
        galCharToHecke H M ρ₁ = χ i ∧
        galCharToHecke H M ρ₂ = χ j)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    {β₁ β₂ : ℝ}
    (hβ₁ : 1 - zfrConstant N / Real.log (3 * B) ≤ β₁ ∧ β₁ < 1)
    (hβ₂ : 1 - zfrConstant N / Real.log (3 * B) ≤ β₂ ∧ β₂ < 1)
    (hz₁ : heckeLContinued (χ i) (hχ_fin i) (β₁ : ℂ) = 0)
    (hz₂ : heckeLContinued (χ j) (hχ_fin j) (β₂ : ℂ) = 0) :
    i = j := by
  refine atMostOne_real_zero_of_biquadratic (I := I)
    (L_f := fun k ↦ heckeLContinued (χ k) (hχ_fin k)) hB ?_ ?_ hi hj hβ₁ hβ₂ hz₁ hz₂
  · intro k hk β hβ hz
    have hdiff : Differentiable ℂ (heckeLContinued (χ k) (hχ_fin k)) :=
      heckeLContinued_differentiable (χ k) (hχ_fin k) (hχ_ne k hk)
    have han : AnalyticAt ℂ (heckeLContinued (χ k) (hχ_fin k)) (β : ℂ) := hdiff.analyticAt _
    -- Non-vanishing at `s = 2` (from the Euler product) ensures `analyticOrderAt ≠ ⊤`.
    have hne_top : analyticOrderAt (heckeLContinued (χ k) (hχ_fin k)) (β : ℂ) ≠ ⊤ := by
      intro htop
      have hzero_all := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (f := heckeLContinued (χ k) (hχ_fin k)) (U := univ)
        (fun z _ ↦ hdiff.analyticAt z) isConnected_univ.isPreconnected (mem_univ (β : ℂ))
        (analyticOrderAt_eq_top.mp htop)
      have h2 := hzero_all (mem_univ (2 : ℂ))
      have h2_ne : heckeLContinued (χ k) (hχ_fin k) (2 : ℂ) ≠ 0 := by
        rw [heckeLContinued, (toAlpogeHecke (χ k) (hχ_fin k)).continuedLFunction_eq (by norm_num)]
        exact (toAlpogeHecke (χ k) (hχ_fin k)).LFunction_ne_zero (by norm_num)
      exact h2_ne h2
    have hpos : 0 < analyticOrderAt (heckeLContinued (χ k) (hχ_fin k)) (β : ℂ) := by
      rw [pos_iff_ne_zero]
      intro h0
      exact han.analyticOrderAt_eq_zero.mp h0 hz
    rw [← Nat.cast_analyticOrderNatAt hne_top] at hpos
    exact_mod_cast hpos
  · intro a ha b hb hab
    obtain ⟨M, _, _, _, _, ρ₁, ρ₂, hdeg, hdiscr, hρne, hρ₁, hρ₂⟩ := hcomp a ha b hb hab
    refine ⟨M, inferInstance, inferInstance, hdeg, hdiscr, fun β hβ ↦ ?_⟩
    have hβ1 : (β : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
    have hord := analyticOrderNatAt_dedekindZetaC_eq_sum H M hβ1
    rw [hord]
    have hsub : ({ρ₁, ρ₂} : Finset (Gal(M/H) →* ℂˣ)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun ρ : Gal(M/H) →* ℂˣ ↦
      analyticOrderNatAt
        (heckeLContinued (galCharToHecke H M ρ) (galCharToHecke_isFiniteOrder H M ρ)) (β : ℂ)) hsub
    rw [Finset.sum_pair hρne] at hle
    have heq₁ : heckeLContinued (galCharToHecke H M ρ₁) (galCharToHecke_isFiniteOrder H M ρ₁) =
        heckeLContinued (χ a) (hχ_fin a) := by
      congr 1
    have heq₂ : heckeLContinued (galCharToHecke H M ρ₂) (galCharToHecke_isFiniteOrder H M ρ₂) =
        heckeLContinued (χ b) (hχ_fin b) := by
      congr 1
    rwa [heq₁, heq₂] at hle

end AbstractExclusion

/-! ### Part 3: Concrete quadratic extensions `H(√(-d * β))` and biquadratic composita -/

section ConcreteQuadratic

variable (H : Type) [Field H] [NumberField H]

/-- An integer `-d * β` (for a prime `d` unramified in `H` not dividing `N(β)`) is not a square
in `H`: at any prime `P` of `𝓞 H` lying over `d`, its `P`-adic valuation is `exp (-1)`. -/
theorem not_isSquare_neg_prime_mul {L : Type*} [Field L] [NumberField L]
    {d : ℕ} (hd : d.Prime) (hunram : ¬ (d : ℤ) ∣ discr L)
    {β : 𝓞 L} (hβ : ¬ d ∣ (Algebra.norm ℤ β).natAbs) :
    ¬ IsSquare (-(d : L) * (β : L)) := by
  -- Find a height-one prime `P` of `𝓞 L` lying over `d`.
  have hne_top : Ideal.span ({(d : 𝓞 L)} : Set (𝓞 L)) ≠ ⊤ := by
    intro htop
    have hd_unit : IsUnit (d : 𝓞 L) := Ideal.span_singleton_eq_top.mp htop
    have hnorm : IsUnit (Algebra.norm ℤ (d : 𝓞 L)) :=
      hd_unit.map (Algebra.norm ℤ)
    have hnd : Algebra.norm ℤ (d : 𝓞 L) = (d : ℤ) ^ Module.finrank ℚ L := by
      have : (d : 𝓞 L) = algebraMap ℤ (𝓞 L) (d : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
    rw [hnd, isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff] at hnorm
    have := hd.two_le
    omega
  obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hne_top
  have hd_mem : (d : 𝓞 L) ∈ M := hM_le (Ideal.mem_span_singleton_self _)
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hd_mem
    have : (d : ℕ) = 0 := by exact_mod_cast hd_mem
    exact hd.ne_zero this
  let P : HeightOneSpectrum (𝓞 L) := ⟨M, hM_max.isPrime, hM_ne_bot⟩
  have hd_prime_int : Prime (d : ℤ) := Nat.prime_iff_prime_int.mp hd
  have hP_over : M.LiesOver (Ideal.span ({(d : ℤ)} : Set ℤ)) :=
    (Ideal.liesOver_span_iff hM_max.ne_top hd_prime_int).mpr (by simpa using hd_mem)
  have hunramP : Algebra.IsUnramifiedAt ℤ M :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hd_prime_int).mp hunram M hM_max.isPrime
      (by simpa using hd_mem)
  have hram1 : M.ramificationIdx ℤ = 1 :=
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hv_d : P.intValuation (d : 𝓞 L) = WithZero.exp (-1 : ℤ) := by
    have h := P.intValuation_natCast_eq_exp_neg_ramificationIdx (p := d)
    simpa [P, hram1] using h
  -- `β ∉ P` because `d ∣ Ideal.absNorm P` and `β ∈ P → Ideal.absNorm P ∣ (Algebra.norm ℤ β).natAbs`.
  have hβ_notMem : β ∉ P.asIdeal := by
    intro hmem
    have hle : Ideal.span ({β} : Set (𝓞 L)) ≤ P.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hdvd1 : Ideal.absNorm P.asIdeal ∣ Ideal.absNorm (Ideal.span ({β} : Set (𝓞 L))) :=
      Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Ideal.absNorm_span_singleton] at hdvd1
    have hrat : rationalPrimeBelow P = d := by
      rw [rationalPrimeBelow_def]
      have hunder : Ideal.under ℤ P.asIdeal = Ideal.span ({(d : ℤ)} : Set ℤ) :=
        (hP_over.over).symm
      rw [hunder, Int.absNorm_span_singleton, Int.natAbs_natCast]
    have hd_dvd_P : d ∣ Ideal.absNorm P.asIdeal := by
      rw [absNorm_eq_rationalPrimeBelow_pow, hrat]
      exact dvd_pow_self d (P.asIdeal.inertiaDeg_pos ℤ).ne'
    exact hβ (hd_dvd_P.trans hdvd1)
  have hv_β : P.intValuation β = 1 :=
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hβ_notMem
  have hv_prod : P.valuation L (-(d : L) * (β : L)) = WithZero.exp (-1 : ℤ) := by
    have heq : (-(d : L) * (β : L)) = algebraMap (𝓞 L) L (-(d : 𝓞 L) * β) := by simp
    rw [heq, P.valuation_of_algebraMap, map_mul, Valuation.map_neg, hv_d, hv_β, mul_one]
  rintro ⟨x, hx⟩
  rw [← sq] at hx
  rw [hx, map_pow] at hv_prod
  have hxv_ne : P.valuation L x ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hv_prod
    exact WithZero.exp_ne_zero hv_prod.symm
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hxv_ne
  let m : ℤ := Multiplicative.toAdd k
  have hk' : WithZero.exp m = P.valuation L x := hk
  rw [← hk', ← WithZero.exp_nsmul] at hv_prod
  have h2k : (2 : ℕ) • m = (-1 : ℤ) := WithZero.exp_injective hv_prod
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h2k
  omega

/-- Choose a square root of `a : H` inside `AlgebraicClosure H`. -/
def algSqrt (a : H) : AlgebraicClosure H :=
  (IsAlgClosed.exists_root (X ^ 2 - C (algebraMap H (AlgebraicClosure H) a))
    (by rw [degree_X_pow_sub_C two_pos]; decide)).choose

omit [NumberField H] in
theorem algSqrt_sq (a : H) : (algSqrt H a) ^ 2 = algebraMap H (AlgebraicClosure H) a := by
  have h := (IsAlgClosed.exists_root (X ^ 2 - C (algebraMap H (AlgebraicClosure H) a))
    (by rw [degree_X_pow_sub_C two_pos]; decide)).choose_spec
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h
  exact h

/-- The quadratic extension `H(√a)` realized as an `IntermediateField H (AlgebraicClosure H)`. -/
def quadFieldOf (a : H) : IntermediateField H (AlgebraicClosure H) :=
  IntermediateField.adjoin H ({algSqrt H a} : Set (AlgebraicClosure H))

/-- The quadratic extension `H(√(-d * β))` as an `IntermediateField H (AlgebraicClosure H)`. -/
abbrev quadField (β : 𝓞 H) (d : ℕ) : IntermediateField H (AlgebraicClosure H) :=
  quadFieldOf H (-(d : H) * (β : H))

omit [NumberField H] in
theorem algSqrt_mem_quadFieldOf (a : H) : algSqrt H a ∈ quadFieldOf H a :=
  IntermediateField.subset_adjoin H _ (Set.mem_singleton _)

omit [NumberField H] in
theorem finrank_quadFieldOf {a : H} (hna : ¬ IsSquare a) :
    Module.finrank H (quadFieldOf H a) = 2 := by
  have hInt : IsIntegral H (algSqrt H a) := by
    refine ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, ?_⟩
    simp [algSqrt_sq]
  have hirr : Irreducible (X ^ 2 - C a : H[X]) := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [natDegree_X_pow_sub_C])
      (by rw [natDegree_X_pow_sub_C]; norm_num),
      Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots (monic_X_pow_sub_C a two_ne_zero).ne_zero,
      IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    exact hna ⟨r, by rw [← sq, hr]⟩
  have hmin : minpoly H (algSqrt H a) = X ^ 2 - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [algSqrt_sq])
      (monic_X_pow_sub_C a two_ne_zero)).symm
  rw [quadFieldOf, IntermediateField.adjoin.finrank hInt, hmin, natDegree_X_pow_sub_C]

instance instFiniteDimensional_quadFieldOf (a : H) :
    FiniteDimensional H (quadFieldOf H a) := by
  have hInt : IsIntegral H (algSqrt H a) :=
    ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, by simp [algSqrt_sq]⟩
  exact IntermediateField.adjoin.finiteDimensional hInt

instance instNumberField_quadFieldOf (a : H) : NumberField (quadFieldOf H a) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (quadFieldOf H a)).injective
  to_finiteDimensional := Module.Finite.trans H (quadFieldOf H a)

theorem isAbelianGalois_quadFieldOf {a : H} (hna : ¬ IsSquare a) :
    IsAbelianGalois H (quadFieldOf H a) := by
  have hfin : Module.finrank H (quadFieldOf H a) = 2 := finrank_quadFieldOf H hna
  -- Every degree-2 extension in characteristic 0 is normal (splitting field of `X^2 - a`),
  -- separable (char 0), and has cyclic Galois group of order 2 (hence abelian).
  have hnorm : Normal H (quadFieldOf H a) := by
    have hsplit : ((X ^ 2 - C a).map (algebraMap H (quadFieldOf H a))).Splits := by
      let α : quadFieldOf H a := ⟨algSqrt H a, algSqrt_mem_quadFieldOf H a⟩
      have hα2 : α ^ 2 = algebraMap H (quadFieldOf H a) a :=
        Subtype.ext (algSqrt_sq H a)
      have hfac : (X ^ 2 - C a).map (algebraMap H (quadFieldOf H a)) =
          (X - C α) * (X - C (-α)) := by
        simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hα2]
        rw [show (X - C α) * (X - C (-α)) = X ^ 2 - X * (C α + C (-α)) + C α * C (-α) by ring,
          ← map_add, add_neg_cancel, map_zero, mul_zero, sub_zero, ← map_mul, mul_neg, ← sq,
          map_neg, ← sub_eq_add_neg]
      rw [hfac]
      exact (Splits.X_sub_C α).mul (Splits.X_sub_C (-α))
    have hsf : Polynomial.IsSplittingField H (quadFieldOf H a) (X ^ 2 - C a) := by
      refine ⟨hsplit, ?_⟩
      rw [eq_top_iff]
      intro x _
      have hα_root : (⟨algSqrt H a, algSqrt_mem_quadFieldOf H a⟩ : quadFieldOf H a) ∈
          (X ^ 2 - C a : H[X]).rootSet (quadFieldOf H a) := by
        rw [mem_rootSet_of_ne (monic_X_pow_sub_C a two_ne_zero).ne_zero]
        simp [algSqrt_sq]
      have hsub : Algebra.adjoin H ({(⟨algSqrt H a, algSqrt_mem_quadFieldOf H a⟩ : quadFieldOf H a)} :
          Set (quadFieldOf H a)) ≤
          Algebra.adjoin H ((X ^ 2 - C a : H[X]).rootSet (quadFieldOf H a)) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_root)
      have htop : Algebra.adjoin H ({(⟨algSqrt H a, algSqrt_mem_quadFieldOf H a⟩ : quadFieldOf H a)} :
          Set (quadFieldOf H a)) = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨y, hy⟩ _
        have hInt : IsIntegral H (algSqrt H a) :=
          ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, by simp [algSqrt_sq]⟩
        have hy' : y ∈ Algebra.adjoin H ({algSqrt H a} : Set (AlgebraicClosure H)) := by
          have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic
          rw [← this]
          exact hy
        have himg : Algebra.adjoin H ({algSqrt H a} : Set (AlgebraicClosure H)) =
            (Algebra.adjoin H ({(⟨algSqrt H a, algSqrt_mem_quadFieldOf H a⟩ :
              quadFieldOf H a)} : Set (quadFieldOf H a))).map (quadFieldOf H a).val := by
          rw [AlgHom.map_adjoin, Set.image_singleton]
          rfl
        rw [himg] at hy'
        obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.mp hy'
        have : z = ⟨y, hy⟩ := Subtype.ext hzy
        rwa [← this]
      rw [htop] at hsub
      exact hsub trivial
    exact Normal.of_isSplittingField (X ^ 2 - C a)
  have hgal : IsGalois H (quadFieldOf H a) := ⟨⟩
  have hcard : Nat.card Gal(quadFieldOf H a / H) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic Gal(quadFieldOf H a / H) := isCyclic_of_prime_card hcard
  let _ : CommGroup Gal(quadFieldOf H a / H) := IsCyclic.commGroup
  exact { is_comm := ⟨fun σ τ ↦ mul_comm σ τ⟩ }

theorem exists_nontrivial_quadGalChar {a : H} (hna : ¬ IsSquare a) :
    ∃ ρ : Gal(quadFieldOf H a / H) →* ℂˣ, ρ ≠ 1 ∧ ∀ ρ' : Gal(quadFieldOf H a / H) →* ℂˣ,
      ρ' = 1 ∨ ρ' = ρ := by
  have : IsAbelianGalois H (quadFieldOf H a) := isAbelianGalois_quadFieldOf H hna
  have hcardG : Fintype.card Gal(quadFieldOf H a / H) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_quadFieldOf H hna]
  have : NeZero (Monoid.exponent Gal(quadFieldOf H a / H)) :=
    ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hcardDual : Fintype.card (Gal(quadFieldOf H a / H) →* ℂˣ) = 2 := by
    have e := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Gal(quadFieldOf H a / H) ℂ
    rw [Fintype.card_congr e.some.toEquiv, hcardG]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Gal(quadFieldOf H a / H) →* ℂˣ, ρ ≠ 1 := by
    have hnt : Nontrivial (Gal(quadFieldOf H a / H) →* ℂˣ) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne 1
  refine ⟨ρ, hρ, fun ρ' ↦ ?_⟩
  by_contra hneither
  push Not at hneither
  have h3 : 3 ≤ Fintype.card (Gal(quadFieldOf H a / H) →* ℂˣ) := by
    have hsub : ({1, ρ, ρ'} : Finset (Gal(quadFieldOf H a / H) →* ℂˣ)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hρ.symm, hneither.1.symm]),
      Finset.card_pair (Ne.symm hneither.2)] at hc
    simpa using hc
  omega

/-- The unique nontrivial character of `Gal(quadFieldOf H a / H)` for non-square `a : H`. -/
def quadNontrivialChar {a : H} (hna : ¬ IsSquare a) :
    Gal(quadFieldOf H a / H) →* ℂˣ :=
  (exists_nontrivial_quadGalChar H hna).choose

theorem quadNontrivialChar_ne_one {a : H} (hna : ¬ IsSquare a) :
    quadNontrivialChar H hna ≠ 1 :=
  (exists_nontrivial_quadGalChar H hna).choose_spec.1

theorem quadNontrivialChar_eq_or {a : H} (hna : ¬ IsSquare a)
    (ρ : Gal(quadFieldOf H a / H) →* ℂˣ) :
    ρ = 1 ∨ ρ = quadNontrivialChar H hna :=
  (exists_nontrivial_quadGalChar H hna).choose_spec.2 ρ

/-- The quadratic Hecke L-function `L(s, χ_{H(√a)/H})` associated to `H(√a) / H`. -/
def quadLOf {a : H} (hna : ¬ IsSquare a) : ℂ → ℂ :=
  have : IsAbelianGalois H (quadFieldOf H a) := isAbelianGalois_quadFieldOf H hna
  heckeLContinued (galCharToHecke H (quadFieldOf H a) (quadNontrivialChar H hna))
    (galCharToHecke_isFiniteOrder H (quadFieldOf H a) (quadNontrivialChar H hna))

/-- `quadLOf H hna` is entire. -/
theorem differentiable_quadLOf {a : H} (hna : ¬ IsSquare a) :
    Differentiable ℂ (quadLOf H hna) := by
  have : IsAbelianGalois H (quadFieldOf H a) := isAbelianGalois_quadFieldOf H hna
  refine heckeLContinued_differentiable _ _ ?_
  rw [Ne, galCharToHecke_eq_one_iff]
  exact quadNontrivialChar_ne_one H hna

/-- Quadratic zeta factorization: `ζ_{H(√a)}(s) = ζ_H(s) * quadLOf H hna s` for all `s ≠ 1`. -/
theorem dedekindZetaC_quadFieldOf_eq_mul {a : H} (hna : ¬ IsSquare a) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC (quadFieldOf H a) s = dedekindZetaC H s * quadLOf H hna s := by
  have : IsAbelianGalois H (quadFieldOf H a) := isAbelianGalois_quadFieldOf H hna
  obtain ⟨g, -, hfac, hg⟩ := dedekindZetaC_eq_mul_prod_nontrivial H (quadFieldOf H a)
  rw [hfac s hs, hg s]
  congr 1
  have herase : ((Finset.univ : Finset (Gal(quadFieldOf H a / H) →* ℂˣ)).erase 1) =
      {quadNontrivialChar H hna} := by
    ext ρ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    constructor
    · intro hne
      exact (quadNontrivialChar_eq_or H hna ρ).resolve_left hne
    · rintro rfl
      exact quadNontrivialChar_ne_one H hna
  rw [herase, Finset.prod_singleton]
  rfl

/-- Discriminant divisibility and upper bound for `quadFieldOf H (a : H)` with `a : 𝓞 H`. -/
theorem natAbs_discr_quadFieldOf_dvd {a : 𝓞 H} (ha : a ≠ 0) (hna : ¬ IsSquare (a : H)) :
    (discr (quadFieldOf H (a : H))).natAbs ∣
      (discr H).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs := by
  let αL : quadFieldOf H (a : H) := ⟨algSqrt H (a : H), algSqrt_mem_quadFieldOf H (a : H)⟩
  have hα_int : IsIntegral ℤ αL := by
    have : IsScalarTower ℤ (𝓞 H) (quadFieldOf H (a : H)) :=
      IsScalarTower.of_algebraMap_eq fun n ↦ by simp
    have h1 : IsIntegral (𝓞 H) αL := by
      refine ⟨X ^ 2 - C a, monic_X_pow_sub_C a two_ne_zero, ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact Subtype.ext (algSqrt_sq H (a : H))
    exact isIntegral_trans αL h1
  let α : 𝓞 (quadFieldOf H (a : H)) := ⟨αL, hα_int⟩
  have hsq : α ^ 2 = algebraMap (𝓞 H) (𝓞 (quadFieldOf H (a : H))) a := by
    apply Subtype.ext
    apply Subtype.ext
    change algSqrt H (a : H) ^ 2 = algebraMap H (AlgebraicClosure H) (a : H)
    exact algSqrt_sq H (a : H)
  have hgen : Algebra.adjoin H ({(α : quadFieldOf H (a : H))} : Set (quadFieldOf H (a : H))) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hInt : IsIntegral H (algSqrt H (a : H)) :=
      ⟨X ^ 2 - C (a : H), monic_X_pow_sub_C (a : H) two_ne_zero, by simp [algSqrt_sq]⟩
    have hy' : y ∈ Algebra.adjoin H ({algSqrt H (a : H)} : Set (AlgebraicClosure H)) := by
      have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hInt.isAlgebraic
      rw [← this]
      exact hy
    have himg : Algebra.adjoin H ({algSqrt H (a : H)} : Set (AlgebraicClosure H)) =
        (Algebra.adjoin H ({(α : quadFieldOf H (a : H))} : Set (quadFieldOf H (a : H)))).map
          (quadFieldOf H (a : H)).val := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [himg] at hy'
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.mp hy'
    have : z = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← this]
  exact natAbs_discr_dvd_of_sq_eq ha (finrank_quadFieldOf H hna) hgen hsq

/-- **Biquadratic compositum discriminant bound**:
For two non-squares `a₁, a₂ : 𝓞 H` such that `a₂` remains non-square in `H(√a₁)`, the compositum
`M = H(√a₁) ⊔ H(√a₂)` is finite abelian over `H` of degree `4 * [H : ℚ]` over `ℚ`, with
`(discr M).natAbs ≤ (discr H).natAbs ^ 4 * (Algebra.norm ℤ (4 * a₁)).natAbs ^ 2 * (Algebra.norm ℤ (4 * a₂)).natAbs ^ 2`,
and the two quadratic characters inflate to distinct characters of `Gal(M/H)`. -/
theorem exists_biquadratic_compositum {a₁ a₂ : 𝓞 H} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hna₁ : ¬ IsSquare (a₁ : H)) (hna₂ : ¬ IsSquare (a₂ : H))
    (hna₂_in_1 : ¬ IsSquare (algebraMap H (quadFieldOf H (a₁ : H)) (a₂ : H))) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra H M) (_ : IsAbelianGalois H M)
      (ρ₁ ρ₂ : Gal(M/H) →* ℂˣ),
      Module.finrank ℚ M = 4 * Module.finrank ℚ H ∧
      (discr M).natAbs ≤
        (discr H).natAbs ^ 4 * (Algebra.norm ℤ (4 * a₁)).natAbs ^ 2 *
          (Algebra.norm ℤ (4 * a₂)).natAbs ^ 2 ∧
      ρ₁ ≠ ρ₂ ∧
      have : IsAbelianGalois H (quadFieldOf H (a₁ : H)) := isAbelianGalois_quadFieldOf H hna₁
      have : IsAbelianGalois H (quadFieldOf H (a₂ : H)) := isAbelianGalois_quadFieldOf H hna₂
      galCharToHecke H M ρ₁ = galCharToHecke H (quadFieldOf H (a₁ : H)) (quadNontrivialChar H hna₁) ∧
      galCharToHecke H M ρ₂ = galCharToHecke H (quadFieldOf H (a₂ : H)) (quadNontrivialChar H hna₂) := by
  have : IsAbelianGalois H (quadFieldOf H (a₁ : H)) := isAbelianGalois_quadFieldOf H hna₁
  have : IsAbelianGalois H (quadFieldOf H (a₂ : H)) := isAbelianGalois_quadFieldOf H hna₂
  let K₁ := quadFieldOf H (a₁ : H)
  let K₂ := quadFieldOf H (a₂ : H)
  let M : IntermediateField H (AlgebraicClosure H) := K₁ ⊔ K₂
  have : FiniteDimensional H M := IntermediateField.finiteDimensional_sup K₁ K₂
  have : NumberField M :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
      to_finiteDimensional := Module.Finite.trans H M }
  have : IsAbelianGalois H M := IsAbelianGalois.sup K₁ K₂
  let ι₁ : K₁ →ₐ[H] M := IntermediateField.inclusion le_sup_left
  let ι₂ : K₂ →ₐ[H] M := IntermediateField.inclusion le_sup_right
  let ρ₁ : Gal(M/H) →* ℂˣ := (quadNontrivialChar H hna₁).comp ι₁.restrictNormalHom
  let ρ₂ : Gal(M/H) →* ℂˣ := (quadNontrivialChar H hna₂).comp ι₂.restrictNormalHom
  -- Scalar tower `H ⊆ K₁ ⊆ M`.
  let _ : Algebra K₁ M := ι₁.toAlgebra
  have : IsScalarTower H K₁ M := IsScalarTower.of_algebraMap_eq' ι₁.comp_algebraMap.symm
  have : IsScalarTower ℚ K₁ M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply ℚ H M, IsScalarTower.algebraMap_apply ℚ H K₁,
        ← IsScalarTower.algebraMap_apply H K₁ M]
  have : FiniteDimensional K₁ M := Module.Finite.of_restrictScalars_finite H K₁ M
  have : Module.Free K₁ M := Module.Free.of_divisionRing K₁ M
  -- Identify `M = K₁(α₂)` of degree 2 over `K₁`.
  let α₂M : M := ⟨algSqrt H (a₂ : H), (le_sup_right : K₂ ≤ M) (algSqrt_mem_quadFieldOf H (a₂ : H))⟩
  have hα₂_sq : α₂M ^ 2 = algebraMap K₁ M (algebraMap H K₁ (a₂ : H)) := by
    apply Subtype.ext
    change algSqrt H (a₂ : H) ^ 2 = algebraMap H (AlgebraicClosure H) (a₂ : H)
    exact algSqrt_sq H (a₂ : H)
  have hIntM : IsIntegral K₁ α₂M :=
    ⟨X ^ 2 - C (algebraMap H K₁ (a₂ : H)), monic_X_pow_sub_C _ two_ne_zero, by simp [hα₂_sq]⟩
  have hE'_top : IntermediateField.adjoin K₁ ({α₂M} : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let E : IntermediateField H (AlgebraicClosure H) :=
      ((IntermediateField.adjoin K₁ ({α₂M} : Set M)).restrictScalars H).map M.val
    have hK₁_le : K₁ ≤ E := fun y hy ↦ by
      refine ⟨⟨y, (le_sup_left : K₁ ≤ M) hy⟩, ?_, rfl⟩
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K₁ ({α₂M} : Set M)) ⟨y, hy⟩
    have hK₂_le : K₂ ≤ E := by
      rw [show K₂ = IntermediateField.adjoin H ({algSqrt H (a₂ : H)} : Set (AlgebraicClosure H)) from rfl,
        IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨α₂M, IntermediateField.subset_adjoin K₁ _ (Set.mem_singleton _), rfl⟩
    have hM_le : M ≤ E := sup_le hK₁_le hK₂_le
    obtain ⟨z, hz, hzx⟩ := hM_le x.2
    have hzx' : z = x := Subtype.ext hzx
    rwa [← hzx']
  have hgenM : Algebra.adjoin K₁ ({α₂M} : Set M) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIntM.isAlgebraic,
      hE'_top, IntermediateField.top_toSubalgebra]
  have hfin_K₁M : Module.finrank K₁ M = 2 := by
    have hirr : Irreducible (X ^ 2 - C (algebraMap H K₁ (a₂ : H)) : K₁[X]) := by
      rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
        (by rw [natDegree_X_pow_sub_C])
        (by rw [natDegree_X_pow_sub_C]; norm_num),
        Multiset.eq_zero_iff_forall_notMem]
      intro r hr
      rw [mem_roots (monic_X_pow_sub_C _ two_ne_zero).ne_zero,
        IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
      exact hna₂_in_1 ⟨r, by rw [← sq, hr]⟩
    have hmin : minpoly K₁ α₂M = X ^ 2 - C (algebraMap H K₁ (a₂ : H)) :=
      (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα₂_sq])
        (monic_X_pow_sub_C _ two_ne_zero)).symm
    have hfe := LinearEquiv.finrank_eq
      ((IntermediateField.equivOfEq hE'_top).trans IntermediateField.topEquiv).toLinearEquiv
    rw [← hfe, IntermediateField.adjoin.finrank hIntM, hmin, natDegree_X_pow_sub_C]
  have hfin_QM : Module.finrank ℚ M = 4 * Module.finrank ℚ H := by
    rw [← Module.finrank_mul_finrank ℚ K₁ M, hfin_K₁M,
      ← Module.finrank_mul_finrank ℚ H K₁, finrank_quadFieldOf H hna₁]
    ring
  -- Discriminant bound via two applications of `natAbs_discr_le_of_sq_eq`.
  have hdiscr_K₁ : (discr K₁).natAbs ≤ (discr H).natAbs ^ 2 * (Algebra.norm ℤ (4 * a₁)).natAbs := by
    have hdvd := natAbs_discr_quadFieldOf_dvd H ha₁ hna₁
    have hpos : 0 < (discr H).natAbs ^ 2 * (Algebra.norm ℤ (4 * a₁)).natAbs := by
      have hD : (discr H).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero H)
      have h4a : (4 * a₁ : 𝓞 H) ≠ 0 := mul_ne_zero (by norm_num) ha₁
      exact Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hD) 2) (natAbs_norm_pos_of_ne_zero h4a)
    exact Nat.le_of_dvd hpos hdvd
  have hα₂_int : IsIntegral ℤ α₂M := by
    have : IsScalarTower ℤ (𝓞 K₁) M :=
      IsScalarTower.of_algebraMap_eq fun n ↦ by simp
    have h1 : IsIntegral (𝓞 K₁) α₂M := by
      refine ⟨X ^ 2 - C (algebraMap (𝓞 H) (𝓞 K₁) a₂), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
      exact hα₂_sq
    exact isIntegral_trans α₂M h1
  let α₂O : 𝓞 M := ⟨α₂M, hα₂_int⟩
  let a₂O : 𝓞 K₁ := algebraMap (𝓞 H) (𝓞 K₁) a₂
  have ha₂O_ne : a₂O ≠ 0 := by
    intro h0
    exact ha₂ ((FaithfulSMul.algebraMap_injective (𝓞 H) (𝓞 K₁)) (by simpa [a₂O] using h0))
  have hsqM : α₂O ^ 2 = algebraMap (𝓞 K₁) (𝓞 M) a₂O := by
    apply Subtype.ext
    change α₂M ^ 2 = algebraMap K₁ M (algebraMap H K₁ (a₂ : H))
    exact hα₂_sq
  have hdiscr_M1 : (discr M).natAbs ≤ (discr K₁).natAbs ^ 2 * (Algebra.norm ℤ (4 * a₂O)).natAbs :=
    natAbs_discr_le_of_sq_eq ha₂O_ne hfin_K₁M hgenM hsqM
  have hnorm_a₂O : (Algebra.norm ℤ (4 * a₂O)).natAbs = (Algebra.norm ℤ (4 * a₂)).natAbs ^ 2 := by
    have heq : (4 * a₂O : 𝓞 K₁) = algebraMap (𝓞 H) (𝓞 K₁) (4 * a₂) := by
      simp [a₂O, map_mul, map_ofNat]
    rw [heq, norm_int_algebraMap_eq_pow, finrank_quadFieldOf H hna₁, Int.natAbs_pow]
  have hdiscr_M : (discr M).natAbs ≤
      (discr H).natAbs ^ 4 * (Algebra.norm ℤ (4 * a₁)).natAbs ^ 2 *
        (Algebra.norm ℤ (4 * a₂)).natAbs ^ 2 := by
    rw [hnorm_a₂O] at hdiscr_M1
    calc (discr M).natAbs
        ≤ (discr K₁).natAbs ^ 2 * (Algebra.norm ℤ (4 * a₂)).natAbs ^ 2 := hdiscr_M1
      _ ≤ ((discr H).natAbs ^ 2 * (Algebra.norm ℤ (4 * a₁)).natAbs) ^ 2 *
            (Algebra.norm ℤ (4 * a₂)).natAbs ^ 2 := by gcongr
      _ = (discr H).natAbs ^ 4 * (Algebra.norm ℤ (4 * a₁)).natAbs ^ 2 *
            (Algebra.norm ℤ (4 * a₂)).natAbs ^ 2 := by ring
  -- Distinctness of `ρ₁` and `ρ₂`: if `ρ₁ = ρ₂`, then `K₁ = K₂`, contradicting `hna₂_in_1`.
  have hρne : ρ₁ ≠ ρ₂ := by
    intro heq
    have hfix : ∀ σ : Gal(M/H), (∀ x : K₁, σ (ι₁ x) = ι₁ x) → σ α₂M = α₂M := by
      intro σ hσ1
      have h1 : ι₁.restrictNormalHom σ = 1 := by
        refine AlgEquiv.ext fun x ↦ ι₁.injective ?_
        change ι₁ ((ι₁.restrictNormalHom σ) x) = ι₁ ((1 : Gal(K₁/H)) x)
        rw [AlgEquiv.one_apply, ← hσ1 x]
        exact AlgHom.restrictNormalHom_commutes ι₁ σ x
      have hρ1_eq : ρ₁ σ = 1 := by simp [ρ₁, h1]
      have hρ2_eq : ρ₂ σ = 1 := by rw [← heq, hρ1_eq]
      have h2 : ι₂.restrictNormalHom σ = 1 := by
        by_contra hne
        have hcard2 : Nat.card Gal(K₂/H) = 2 := by
          rw [IsGalois.card_aut_eq_finrank, finrank_quadFieldOf H hna₂]
        have : Fact (Nat.card Gal(K₂/H)).Prime := ⟨by rw [hcard2]; exact Nat.prime_two⟩
        have hker : (quadNontrivialChar H hna₂).ker = ⊥ := by
          rcases (quadNontrivialChar H hna₂).ker.eq_bot_or_eq_top_of_prime_card with hbot | htop
          · exact hbot
          · exfalso
            apply quadNontrivialChar_ne_one H hna₂
            refine MonoidHom.ext fun g ↦ ?_
            have : g ∈ (quadNontrivialChar H hna₂).ker := by rw [htop]; trivial
            exact this
        have hmem : ι₂.restrictNormalHom σ ∈ (quadNontrivialChar H hna₂).ker := hρ2_eq
        rw [hker, Subgroup.mem_bot] at hmem
        exact hne hmem
      let α₂K₂ : K₂ := ⟨algSqrt H (a₂ : H), algSqrt_mem_quadFieldOf H (a₂ : H)⟩
      have hval : ι₂ ((ι₂.restrictNormalHom σ) α₂K₂) = ι₂ α₂K₂ := by rw [h2]; rfl
      have hcomm2 := AlgHom.restrictNormalHom_commutes ι₂ σ α₂K₂
      exact hcomm2.symm.trans hval
    have : IsGalois K₁ M := IsGalois.tower_top_of_isGalois H K₁ M
    have hα₂_mem_K₁ : α₂M ∈ (⊥ : IntermediateField K₁ M) := by
      rw [← IsGalois.fixedField_top (F := K₁) (E := M), IntermediateField.mem_fixedField_iff]
      intro σ _
      let σH : Gal(M/H) := σ.restrictScalars H
      have hσ1 : ∀ x : K₁, σH (ι₁ x) = ι₁ x := fun x ↦ σ.commutes x
      exact hfix σH hσ1
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hα₂_mem_K₁
    have hr_sq : r ^ 2 = algebraMap H K₁ (a₂ : H) := by
      apply ι₁.injective
      change algebraMap K₁ M (r ^ 2) = algebraMap K₁ M (algebraMap H K₁ (a₂ : H))
      rw [map_pow, hr, hα₂_sq]
    exact hna₂_in_1 ⟨r, by rw [← sq, hr_sq]⟩
  -- Pullback compatibility with `galCharToHecke` via `restrictNormalHom_ideleClassArtinMap`.
  have hgal₁ : galCharToHecke H M ρ₁ = galCharToHecke H K₁ (quadNontrivialChar H hna₁) := by
    ext c
    simp [ρ₁, galCharToHecke_apply, restrictNormalHom_ideleClassArtinMap]
  have hgal₂ : galCharToHecke H M ρ₂ = galCharToHecke H K₂ (quadNontrivialChar H hna₂) := by
    ext c
    simp [ρ₂, galCharToHecke_apply, restrictNormalHom_ideleClassArtinMap]
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ρ₁, ρ₂,
    hfin_QM, hdiscr_M, hρne, hgal₁, hgal₂⟩

/-- Entire zeta factorization `entireDedekindZeta (quadFieldOf H a) s = entireDedekindZeta H s * quadLOf H hna s`
holding for **all** `s : ℂ` (including `s = 1`). -/
theorem entireDedekindZeta_quadFieldOf_eq_mul {a : H} (hna : ¬ IsSquare a) (s : ℂ) :
    entireDedekindZeta (quadFieldOf H a) s = entireDedekindZeta H s * quadLOf H hna s := by
  by_cases hs : s = 1
  · subst hs
    have hcont₁ : ContinuousAt (entireDedekindZeta (quadFieldOf H a)) 1 :=
      differentiable_entireDedekindZeta.continuous.continuousAt
    have hcont₂ : ContinuousAt (fun z ↦ entireDedekindZeta H z * quadLOf H hna z) 1 :=
      (differentiable_entireDedekindZeta.continuous.mul
        (differentiable_quadLOf H hna).continuous).continuousAt
    have hev : entireDedekindZeta (quadFieldOf H a) =ᶠ[𝓝[≠] (1 : ℂ)]
        fun z ↦ entireDedekindZeta H z * quadLOf H hna z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [entireDedekindZeta_of_ne_one hz, entireDedekindZeta_of_ne_one hz,
        dedekindZetaC_quadFieldOf_eq_mul H hna hz]
      ring
    exact tendsto_nhds_unique (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont₂.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  · rw [entireDedekindZeta_of_ne_one hs, entireDedekindZeta_of_ne_one hs,
      dedekindZetaC_quadFieldOf_eq_mul H hna hs]
    ring

/-- The prime `d` ramifies in `quadField H β d = H(√(-d * β))`, hence `(d : ℤ) ∣ discr (quadField H β d)`
and `(d : ℝ) ≤ |discr (quadField H β d)|`. -/
theorem prime_dvd_discr_quadField {β : 𝓞 H} {d : ℕ} (hd : d.Prime)
    (hunram : ¬ (d : ℤ) ∣ discr H) (hβ : ¬ d ∣ (Algebra.norm ℤ β).natAbs) :
    (d : ℤ) ∣ discr (quadField H β d) := by
  by_contra hunramL
  have hna : ¬ IsSquare (-(d : H) * (β : H)) := not_isSquare_neg_prime_mul hd hunram hβ
  have hβL : ¬ d ∣ (Algebra.norm ℤ (algebraMap (𝓞 H) (𝓞 (quadField H β d)) β)).natAbs := by
    rw [norm_int_algebraMap_eq_pow, quadField, finrank_quadFieldOf H hna, Int.natAbs_pow]
    intro hdvd
    exact hβ (hd.dvd_of_dvd_pow hdvd)
  have hnot := not_isSquare_neg_prime_mul (L := quadField H β d) hd hunramL hβL
  apply hnot
  refine ⟨⟨algSqrt H (-(d : H) * (β : H)), algSqrt_mem_quadFieldOf H _⟩, ?_⟩
  have h1 : (-(d : quadField H β d) *
      (algebraMap (𝓞 H) (𝓞 (quadField H β d)) β : quadField H β d)) =
      algebraMap H (quadField H β d) (-(d : H) * (β : H)) := by
    rw [map_mul, map_neg, map_natCast]
    rfl
  rw [h1]
  apply Subtype.ext
  change algebraMap H (AlgebraicClosure H) (-(d : H) * (β : H)) =
    algSqrt H (-(d : H) * (β : H)) * algSqrt H (-(d : H) * (β : H))
  rw [← sq, algSqrt_sq]

theorem prime_le_abs_discr_quadField {β : 𝓞 H} {d : ℕ} (hd : d.Prime)
    (hunram : ¬ (d : ℤ) ∣ discr H) (hβ : ¬ d ∣ (Algebra.norm ℤ β).natAbs) :
    (d : ℝ) ≤ |(discr (quadField H β d) : ℝ)| := by
  have hdvd : d ∣ (discr (quadField H β d)).natAbs := by
    simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (prime_dvd_discr_quadField H hd hunram hβ)
  have hpos : 0 < (discr (quadField H β d)).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero _))
  have hle : d ≤ (discr (quadField H β d)).natAbs := Nat.le_of_dvd hpos hdvd
  have hcast : (d : ℝ) ≤ ((discr (quadField H β d)).natAbs : ℝ) := by exact_mod_cast hle
  simpa [Int.cast_abs] using hcast

/-- Explicit discriminant upper bound for `quadField H β d = H(√(-d * β))`. -/
theorem abs_discr_quadField_le {β : 𝓞 H} (hβ0 : β ≠ 0) {d : ℕ} (hd : d.Prime)
    (hunram : ¬ (d : ℤ) ∣ discr H) (hβ : ¬ d ∣ (Algebra.norm ℤ β).natAbs) :
    |(discr (quadField H β d) : ℝ)| ≤
      |(discr H : ℝ)| ^ 2 * (4 * (d : ℝ)) ^ Module.finrank ℚ H * |(Algebra.norm ℤ β : ℝ)| := by
  let a : 𝓞 H := -(d : 𝓞 H) * β
  have ha_ne : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne_zero)) hβ0
  have ha_coe : (a : H) = -(d : H) * (β : H) := by simp [a]
  have hna : ¬ IsSquare (a : H) := ha_coe ▸ not_isSquare_neg_prime_mul hd hunram hβ
  have hdvd := natAbs_discr_quadFieldOf_dvd H ha_ne hna
  have hnorm : (Algebra.norm ℤ (4 * a)).natAbs =
      (4 * d) ^ Module.finrank ℚ H * (Algebra.norm ℤ β).natAbs := by
    have heq : (4 * a : 𝓞 H) = algebraMap ℤ (𝓞 H) (-(4 * (d : ℤ))) * β := by
      simp [a, map_neg, map_mul, map_ofNat]
      ring
    rw [heq, map_mul, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_mul]
    rfl
  have hpos : 0 < (discr H).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs :=
    Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discr_ne_zero H))) 2)
      (natAbs_norm_pos_of_ne_zero (mul_ne_zero (by norm_num) ha_ne))
  have hle : (discr (quadField H β d)).natAbs ≤
      (discr H).natAbs ^ 2 * ((4 * d) ^ Module.finrank ℚ H * (Algebra.norm ℤ β).natAbs) := by
    have hdvd' : (discr (quadField H β d)).natAbs ∣
        (discr H).natAbs ^ 2 * (Algebra.norm ℤ (4 * a)).natAbs := by
      unfold quadField
      cases ha_coe
      exact hdvd
    rw [← hnorm]
    exact Nat.le_of_dvd hpos hdvd'
  have hcast : ((discr (quadField H β d)).natAbs : ℝ) ≤
      (((discr H).natAbs ^ 2 * ((4 * d) ^ Module.finrank ℚ H * (Algebra.norm ℤ β).natAbs) : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hcast' : |(discr (quadField H β d) : ℝ)| ≤
      |(discr H : ℝ)| ^ 2 * ((4 * (d : ℝ)) ^ Module.finrank ℚ H * |(Algebra.norm ℤ β : ℝ)|) := by
    simpa [Int.cast_abs, Nat.cast_mul, Nat.cast_pow] using hcast
  linarith

/-- Explicit constant `c_H(H, β) > 0` for the quadratic-twist exceptional-zero exclusion. -/
def twistExclusionConst (β : 𝓞 H) : ℝ :=
  let nH : ℕ := Module.finrank ℚ H
  let C_pre : ℝ := 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * |(Algebra.norm ℤ β : ℝ)| ^ 4
  zfrConstant (4 * nH) / (Real.log C_pre + 4 * (nH : ℝ))

theorem twistExclusionConst_pos {β : 𝓞 H} (hβ0 : β ≠ 0) : 0 < twistExclusionConst H β := by
  unfold twistExclusionConst
  have hNβ_ge : (1 : ℝ) ≤ |(Algebra.norm ℤ β : ℝ)| := by
    have hpos := natAbs_norm_pos_of_ne_zero hβ0
    have : (1 : ℝ) ≤ ((Algebra.norm ℤ β).natAbs : ℝ) := by exact_mod_cast hpos
    simpa [Int.cast_abs] using this
  have hD_ge : (1 : ℝ) ≤ |(discr H : ℝ)| := one_le_abs_discr H
  have h1 : (1 : ℝ) ≤ |(discr H : ℝ)| ^ 4 := one_le_pow₀ hD_ge
  have h2 : (1 : ℝ) ≤ (4 : ℝ) ^ (4 * Module.finrank ℚ H) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ |(Algebra.norm ℤ β : ℝ)| ^ 4 := one_le_pow₀ hNβ_ge
  have h123 : (1 : ℝ) ≤ |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
      |(Algebra.norm ℤ β : ℝ)| ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hCpre : (3 : ℝ) ≤ 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
      |(Algebra.norm ℤ β : ℝ)| ^ 4 := by linarith
  have hlog : 0 < Real.log (3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
      |(Algebra.norm ℤ β : ℝ)| ^ 4) := Real.log_pos (by linarith)
  exact div_pos (zfrConstant_pos _) (by positivity)

theorem twistExclusionConst_le_zfrConstant {β : 𝓞 H} (hβ0 : β ≠ 0) :
    twistExclusionConst H β ≤ zfrConstant (2 * Module.finrank ℚ H) := by
  unfold twistExclusionConst
  have hNβ_ge : (1 : ℝ) ≤ |(Algebra.norm ℤ β : ℝ)| := by
    have : (1 : ℝ) ≤ ((Algebra.norm ℤ β).natAbs : ℝ) := by
      exact_mod_cast natAbs_norm_pos_of_ne_zero hβ0
    simpa [Int.cast_abs] using this
  have h123 : (1 : ℝ) ≤ |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
      |(Algebra.norm ℤ β : ℝ)| ^ 4 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_abs_discr H)) (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ hNβ_ge)
  have hCpre : (3 : ℝ) ≤ 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
      |(Algebra.norm ℤ β : ℝ)| ^ 4 := by linarith
  have hdenom : 1 ≤ Real.log (3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
      |(Algebra.norm ℤ β : ℝ)| ^ 4) + 4 * (Module.finrank ℚ H : ℝ) := by
    have hlog : 0 ≤ Real.log (3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
        |(Algebra.norm ℤ β : ℝ)| ^ 4) := Real.log_nonneg (by linarith)
    have hn : (1 : ℝ) ≤ (Module.finrank ℚ H : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := H)
    linarith
  have hzfr : zfrConstant (4 * Module.finrank ℚ H) ≤ zfrConstant (2 * Module.finrank ℚ H) := by
    unfold zfrConstant landauConstant
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    push_cast
    linarith [show (0 : ℝ) ≤ (Module.finrank ℚ H : ℝ) by positivity]
  calc zfrConstant (4 * Module.finrank ℚ H) /
        (Real.log (3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * Module.finrank ℚ H) *
          |(Algebra.norm ℤ β : ℝ)| ^ 4) + 4 * (Module.finrank ℚ H : ℝ))
      ≤ zfrConstant (4 * Module.finrank ℚ H) := div_le_self (zfrConstant_pos _).le hdenom
    _ ≤ zfrConstant (2 * Module.finrank ℚ H) := hzfr

/-- **Concrete exceptional-zero exclusion for quadratic twists `H(√(-d * β))`**:
Fix any number field `H` and any nonzero `β : 𝓞 H` (`β = 1` gives `L_{H,d}`; `H(√β) = K(ζ_{2^{v+1}})`
gives `ψ₂ · χ_{-d} ∘ N_K`). For every `Q ≥ 3`, among all odd primes `d` with `d ≤ Q`,
`¬ (d : ℤ) ∣ discr H`, and `¬ d ∣ (Algebra.norm ℤ β).natAbs`, **at most one** prime `d` has a real
zero of the associated quadratic Hecke L-function `quadLOf H _` in
`[1 - twistExclusionConst H β / Real.log Q, 1)`. -/
theorem atMostOne_exceptional_prime_twist_explicit {β : 𝓞 H} (hβ0 : β ≠ 0) {Q : ℝ} (hQ : 3 ≤ Q)
    {d₁ d₂ : ℕ}
    (hd₁ : d₁.Prime) (_hd₁_odd : d₁ ≠ 2) (hd₁_Q : (d₁ : ℝ) ≤ Q)
    (hunram₁ : ¬ (d₁ : ℤ) ∣ discr H) (hβ₁ : ¬ d₁ ∣ (Algebra.norm ℤ β).natAbs)
    (hd₂ : d₂.Prime) (hd₂_odd : d₂ ≠ 2) (hd₂_Q : (d₂ : ℝ) ≤ Q)
    (hunram₂ : ¬ (d₂ : ℤ) ∣ discr H) (hβ₂ : ¬ d₂ ∣ (Algebra.norm ℤ β).natAbs)
    {r₁ r₂ : ℝ}
    (hr₁ : 1 - twistExclusionConst H β / Real.log Q ≤ r₁ ∧ r₁ < 1)
    (hr₂ : 1 - twistExclusionConst H β / Real.log Q ≤ r₂ ∧ r₂ < 1)
    (hz₁ : quadLOf H (not_isSquare_neg_prime_mul hd₁ hunram₁ hβ₁) (r₁ : ℂ) = 0)
    (hz₂ : quadLOf H (not_isSquare_neg_prime_mul hd₂ hunram₂ hβ₂) (r₂ : ℂ) = 0) :
    d₁ = d₂ := by
  let nH : ℕ := Module.finrank ℚ H
  let C_pre : ℝ := 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) *
      |(Algebra.norm ℤ β : ℝ)| ^ 4
  have hNβ_ge : (1 : ℝ) ≤ |(Algebra.norm ℤ β : ℝ)| := by
    have : (1 : ℝ) ≤ ((Algebra.norm ℤ β).natAbs : ℝ) := by
      exact_mod_cast natAbs_norm_pos_of_ne_zero hβ0
    simpa [Int.cast_abs] using this
  have hD_ge : (1 : ℝ) ≤ |(discr H : ℝ)| := one_le_abs_discr H
  have hCpre_ge : (3 : ℝ) ≤ C_pre := by
    dsimp only [C_pre]
    have h123 : (1 : ℝ) ≤ |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * |(Algebra.norm ℤ β : ℝ)| ^ 4 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD_ge) (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ hNβ_ge)
    linarith
  let K_log : ℝ := Real.log C_pre + 4 * (nH : ℝ)
  have hKlog_pos : 0 < K_log := by
    have h1 : 0 < Real.log C_pre := Real.log_pos (by linarith)
    positivity
  by_contra hne
  let a₁ : 𝓞 H := -(d₁ : 𝓞 H) * β
  let a₂ : 𝓞 H := -(d₂ : 𝓞 H) * β
  have ha₁_ne : a₁ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd₁.ne_zero)) hβ0
  have ha₂_ne : a₂ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd₂.ne_zero)) hβ0
  have ha₁_coe : (a₁ : H) = -(d₁ : H) * (β : H) := by simp [a₁]
  have ha₂_coe : (a₂ : H) = -(d₂ : H) * (β : H) := by simp [a₂]
  have hna₁ : ¬ IsSquare (a₁ : H) := ha₁_coe ▸ not_isSquare_neg_prime_mul hd₁ hunram₁ hβ₁
  have hna₂ : ¬ IsSquare (a₂ : H) := ha₂_coe ▸ not_isSquare_neg_prime_mul hd₂ hunram₂ hβ₂
  have hnorm_4a : ∀ d : ℕ, (Algebra.norm ℤ (4 * (-(d : 𝓞 H) * β))).natAbs =
      (4 * d) ^ nH * (Algebra.norm ℤ β).natAbs := fun d ↦ by
    have heq : (4 * (-(d : 𝓞 H) * β)) = algebraMap ℤ (𝓞 H) (-(4 * (d : ℤ))) * β := by
      simp [map_neg, map_mul, map_ofNat]
      ring
    rw [heq, map_mul, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_mul]
    rfl
  have hunram₂_K₁ : ¬ (d₂ : ℤ) ∣ discr (quadFieldOf H (a₁ : H)) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    intro hdvd
    have hdiv := hdvd.trans (natAbs_discr_quadFieldOf_dvd H ha₁_ne hna₁)
    rw [hnorm_4a d₁] at hdiv
    rcases hd₂.dvd_mul.mp hdiv with hD | hrest
    · exact hunram₂ (Int.natAbs_dvd_natAbs.mp (by simpa using hd₂.dvd_of_dvd_pow hD))
    · rcases hd₂.dvd_mul.mp hrest with h4d₁ | hNβ
      · have h4d₁' := hd₂.dvd_of_dvd_pow h4d₁
        rcases hd₂.dvd_mul.mp h4d₁' with h4 | hd₁'
        · have : d₂ ∣ 2 ^ 2 := h4
          have h2 := hd₂.dvd_of_dvd_pow this
          exact hd₂_odd ((Nat.prime_dvd_prime_iff_eq hd₂ Nat.prime_two).mp h2)
        · exact hne ((Nat.prime_dvd_prime_iff_eq hd₂ hd₁).mp hd₁').symm
      · exact hβ₂ hNβ
  have hβ₂_K₁ : ¬ d₂ ∣ (Algebra.norm ℤ (algebraMap (𝓞 H) (𝓞 (quadFieldOf H (a₁ : H))) β)).natAbs := by
    rw [norm_int_algebraMap_eq_pow, finrank_quadFieldOf H hna₁, Int.natAbs_pow]
    intro hdvd
    exact hβ₂ (hd₂.dvd_of_dvd_pow hdvd)
  have hna₂_in_1 : ¬ IsSquare (algebraMap H (quadFieldOf H (a₁ : H)) (a₂ : H)) := by
    have h := not_isSquare_neg_prime_mul (L := quadFieldOf H (a₁ : H)) hd₂ hunram₂_K₁ hβ₂_K₁
    have hcoe : (algebraMap H (quadFieldOf H (a₁ : H))) (a₂ : H) =
        -(d₂ : quadFieldOf H (a₁ : H)) * (algebraMap (𝓞 H) (𝓞 (quadFieldOf H (a₁ : H))) β :
          quadFieldOf H (a₁ : H)) := by
      rw [ha₂_coe, map_mul, map_neg, map_natCast]
      rfl
    rwa [hcoe]
  obtain ⟨M, _, _, _, _, ρ₁, ρ₂, hdegM, hdiscrM, hρne, hgal₁, hgal₂⟩ :=
    exists_biquadratic_compositum H ha₁_ne ha₂_ne hna₁ hna₂ hna₂_in_1
  let B : ℝ := (C_pre / 3) * Q ^ (4 * nH)
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have hdiscrM_le : |(discr M : ℝ)| ≤ B := by
    have hcast : |(discr M : ℝ)| ≤
        |(discr H : ℝ)| ^ 4 * (((4 * d₁ : ℕ) : ℝ) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2 *
          (((4 * d₂ : ℕ) : ℝ) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2 := by
      rw [hnorm_4a d₁, hnorm_4a d₂] at hdiscrM
      have hcast' : ((discr M).natAbs : ℝ) ≤
          (((discr H).natAbs ^ 4 * ((4 * d₁) ^ nH * (Algebra.norm ℤ β).natAbs) ^ 2 *
            ((4 * d₂) ^ nH * (Algebra.norm ℤ β).natAbs) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hdiscrM
      simpa [Int.cast_abs, Nat.cast_mul, Nat.cast_pow] using hcast'
    have h4d₁ : ((4 * d₁ : ℕ) : ℝ) ≤ 4 * Q := by push_cast; linarith
    have h4d₂ : ((4 * d₂ : ℕ) : ℝ) ≤ 4 * Q := by push_cast; linarith
    calc |(discr M : ℝ)|
        ≤ |(discr H : ℝ)| ^ 4 * (((4 * d₁ : ℕ) : ℝ) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2 *
            (((4 * d₂ : ℕ) : ℝ) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2 := hcast
      _ ≤ |(discr H : ℝ)| ^ 4 * ((4 * Q) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2 *
            ((4 * Q) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2 := by gcongr
      _ = B := by
          dsimp only [B, C_pre]
          have h4p : ((4 * Q) ^ nH) ^ 2 * ((4 * Q) ^ nH) ^ 2 = (4 : ℝ) ^ (4 * nH) * Q ^ (4 * nH) := by
            rw [← mul_pow, ← pow_add, ← pow_mul, mul_pow]
            congr 2 <;> omega
          calc |(discr H : ℝ)| ^ 4 * ((4 * Q) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2 *
                ((4 * Q) ^ nH * |(Algebra.norm ℤ β : ℝ)|) ^ 2
              = |(discr H : ℝ)| ^ 4 * (((4 * Q) ^ nH) ^ 2 * ((4 * Q) ^ nH) ^ 2) *
                  |(Algebra.norm ℤ β : ℝ)| ^ 4 := by ring
            _ = |(discr H : ℝ)| ^ 4 * ((4 : ℝ) ^ (4 * nH) * Q ^ (4 * nH)) *
                  |(Algebra.norm ℤ β : ℝ)| ^ 4 := by rw [h4p]
            _ = 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) *
                  |(Algebra.norm ℤ β : ℝ)| ^ 4 / 3 * Q ^ (4 * nH) := by ring
  have hlogQ_ge1 : 1 ≤ Real.log Q := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos 1) (he.le.trans hQ)
  have hlog3B : Real.log (3 * B) ≤ K_log * Real.log Q := by
    have h3B : 3 * B = C_pre * Q ^ (4 * nH) := by dsimp only [B]; ring
    rw [h3B, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    dsimp only [K_log]
    push_cast
    have : Real.log C_pre ≤ Real.log C_pre * Real.log Q :=
      le_mul_of_one_le_right (Real.log_nonneg (by linarith)) hlogQ_ge1
    linarith
  have hwidth : twistExclusionConst H β / Real.log Q ≤
      zfrConstant (4 * nH) / Real.log (3 * B) := by
    change zfrConstant (4 * nH) / K_log / Real.log Q ≤ _
    rw [div_div]
    exact div_le_div_of_nonneg_left (zfrConstant_pos _).le
      (Real.log_pos (by linarith)) hlog3B
  have : IsAbelianGalois H (quadFieldOf H (a₁ : H)) := isAbelianGalois_quadFieldOf H hna₁
  have : IsAbelianGalois H (quadFieldOf H (a₂ : H)) := isAbelianGalois_quadFieldOf H hna₂
  let χ : Bool → NumberField.HeckeCharacter (𝓞 H) H := fun b ↦
    if b then galCharToHecke H (quadFieldOf H (a₂ : H)) (quadNontrivialChar H hna₂)
    else galCharToHecke H (quadFieldOf H (a₁ : H)) (quadNontrivialChar H hna₁)
  have hχ_fin : ∀ b, HeckeCharacterIsFiniteOrder (χ b) := fun b ↦ by
    cases b <;> exact galCharToHecke_isFiniteOrder H _ _
  have hχ_ne : ∀ b ∈ (Set.univ : Set Bool), χ b ≠ 1 := fun b _ ↦ by
    cases b <;> dsimp only [χ] <;> simp [galCharToHecke_eq_one_iff, quadNontrivialChar_ne_one]
  have hz₁' : quadLOf H hna₁ (r₁ : ℂ) = 0 := by
    have hq : quadLOf H hna₁ = quadLOf H (not_isSquare_neg_prime_mul hd₁ hunram₁ hβ₁) := by
      cases ha₁_coe; rfl
    rw [hq]; exact hz₁
  have hz₂' : quadLOf H hna₂ (r₂ : ℂ) = 0 := by
    have hq : quadLOf H hna₂ = quadLOf H (not_isSquare_neg_prime_mul hd₂ hunram₂ hβ₂) := by
      cases ha₂_coe; rfl
    rw [hq]; exact hz₂
  have hfalse_eq_true : false = true :=
    atMostOne_real_zero_of_abelian_compositum (H := H) (I := Set.univ) χ hχ_fin hχ_ne hB1
      (fun b₁ _ b₂ _ hbne ↦ by
        cases b₁ <;> cases b₂
        · exact (hbne rfl).elim
        · exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ρ₁, ρ₂,
            hdegM.le, hdiscrM_le, hρne, hgal₁, hgal₂⟩
        · exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ρ₂, ρ₁,
            hdegM.le, hdiscrM_le, hρne.symm, hgal₂, hgal₁⟩
        · exact (hbne rfl).elim)
      (Set.mem_univ false) (Set.mem_univ true)
      ⟨by linarith [hr₁.1], hr₁.2⟩ ⟨by linarith [hr₂.1], hr₂.2⟩
      hz₁' hz₂'
  exact Bool.false_ne_true hfalse_eq_true

/-- Existential packaging of `atMostOne_exceptional_prime_twist_explicit`. -/
theorem atMostOne_exceptional_prime_twist (β : 𝓞 H) (hβ0 : β ≠ 0) :
    ∃ c_H > 0, ∀ (Q : ℝ), 3 ≤ Q →
      ∀ {d₁ d₂ : ℕ}
        (hd₁ : d₁.Prime) (_ : d₁ ≠ 2) (_ : (d₁ : ℝ) ≤ Q)
        (hunram₁ : ¬ (d₁ : ℤ) ∣ discr H) (hβ₁ : ¬ d₁ ∣ (Algebra.norm ℤ β).natAbs)
        (hd₂ : d₂.Prime) (_ : d₂ ≠ 2) (_ : (d₂ : ℝ) ≤ Q)
        (hunram₂ : ¬ (d₂ : ℤ) ∣ discr H) (hβ₂ : ¬ d₂ ∣ (Algebra.norm ℤ β).natAbs)
        {r₁ r₂ : ℝ},
        (1 - c_H / Real.log Q ≤ r₁ ∧ r₁ < 1) →
        (1 - c_H / Real.log Q ≤ r₂ ∧ r₂ < 1) →
        quadLOf H (not_isSquare_neg_prime_mul hd₁ hunram₁ hβ₁) (r₁ : ℂ) = 0 →
        quadLOf H (not_isSquare_neg_prime_mul hd₂ hunram₂ hβ₂) (r₂ : ℂ) = 0 →
        d₁ = d₂ :=
  ⟨twistExclusionConst H β, twistExclusionConst_pos H hβ0,
    fun _ hQ _ _ hd₁ hd₁_odd hd₁_Q hunram₁ hβ₁ hd₂ hd₂_odd hd₂_Q hunram₂ hβ₂ _ _ hr₁ hr₂ hz₁ hz₂ ↦
      atMostOne_exceptional_prime_twist_explicit H hβ0 hQ hd₁ hd₁_odd hd₁_Q hunram₁ hβ₁
        hd₂ hd₂_odd hd₂_Q hunram₂ hβ₂ hr₁ hr₂ hz₁ hz₂⟩

/-- **Full complex-disk non-vanishing near `s = 1`**:
If `quadLOf H _` has no real zero in `[1 - twistExclusionConst H β / Real.log Q, 1)`, then it has
**no complex zero** in the entire disk `‖z - 1‖ ≤ twistExclusionConst H β / Real.log Q`. -/
theorem quadLOf_ne_zero_of_norm_sub_one_le {β : 𝓞 H} (hβ0 : β ≠ 0) {Q : ℝ} (hQ : 3 ≤ Q)
    {d : ℕ} (hd : d.Prime) (hd_Q : (d : ℝ) ≤ Q)
    (hunram : ¬ (d : ℤ) ∣ discr H) (hβ : ¬ d ∣ (Algebra.norm ℤ β).natAbs)
    (hno_real : ∀ r : ℝ, 1 - twistExclusionConst H β / Real.log Q ≤ r → r < 1 →
      quadLOf H (not_isSquare_neg_prime_mul hd hunram hβ) (r : ℂ) ≠ 0)
    {z : ℂ} (hz : ‖z - 1‖ ≤ twistExclusionConst H β / Real.log Q) :
    quadLOf H (not_isSquare_neg_prime_mul hd hunram hβ) z ≠ 0 := by
  let hna := not_isSquare_neg_prime_mul hd hunram hβ
  have hlogQ_ge1 : 1 ≤ Real.log Q := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos 1) (he.le.trans hQ)
  have hc_pos : 0 < twistExclusionConst H β := twistExclusionConst_pos H hβ0
  have hc_le1 : twistExclusionConst H β ≤ 1 :=
    (twistExclusionConst_le_zfrConstant H hβ0).trans ((zfrConstant_le _).trans (by norm_num))
  have hre_lo : 1 - twistExclusionConst H β / Real.log Q ≤ z.re := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by simpa using Complex.abs_re_le_norm (z - 1)
    linarith [(abs_le.mp (h1.trans hz)).1]
  have him_le1 : |z.im| ≤ 1 := by
    have h1 : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
    have h2 : twistExclusionConst H β / Real.log Q ≤ 1 :=
      (div_le_one (by linarith)).mpr (hc_le1.trans hlogQ_ge1)
    exact (h1.trans hz).trans h2
  by_cases hz1 : z = 1
  · subst hz1
    intro h0
    have hent := entireDedekindZeta_quadFieldOf_eq_mul H hna 1
    rw [h0, mul_zero] at hent
    exact entireDedekindZeta_ne_zero_of_one_le_re (K := quadField H β d) (by norm_num) hent
  · by_cases him : z.im = 0
    · by_cases hre1 : 1 ≤ z.re
      · intro h0
        have hfac := dedekindZetaC_quadFieldOf_eq_mul H hna hz1
        rw [h0, mul_zero] at hfac
        exact dedekindZetaC_ne_zero_of_one_le_re (quadField H β d) hre1 hz1 hfac
      · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
        rw [hz_eq]
        exact hno_real z.re hre_lo (lt_of_not_ge hre1)
    · -- Non-real `z` with `|z.im| ≤ 1`: use `dedekindZetaC_ne_zero_of_im_ne_zero` on `quadField H β d`.
      intro h0
      have hfac := dedekindZetaC_quadFieldOf_eq_mul H hna hz1
      rw [h0, mul_zero] at hfac
      let nH : ℕ := Module.finrank ℚ H
      have hdegL : Module.finrank ℚ (quadField H β d) ≤ 4 * nH := by
        rw [← Module.finrank_mul_finrank ℚ H (quadField H β d), quadField,
          finrank_quadFieldOf H hna]
        dsimp only [nH]
        omega
      let C_pre : ℝ := 3 * |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * |(Algebra.norm ℤ β : ℝ)| ^ 4
      have hNβ_ge : (1 : ℝ) ≤ |(Algebra.norm ℤ β : ℝ)| := by
        have : (1 : ℝ) ≤ ((Algebra.norm ℤ β).natAbs : ℝ) := by
          exact_mod_cast natAbs_norm_pos_of_ne_zero hβ0
        simpa [Int.cast_abs] using this
      have hD_ge : (1 : ℝ) ≤ |(discr H : ℝ)| := one_le_abs_discr H
      have hnH1 : 1 ≤ nH := Module.finrank_pos
      have hdiscr_scale : |(discr (quadField H β d) : ℝ)| * (|z.im| + 3) ≤ C_pre * Q ^ (4 * nH) := by
        have hd_le := abs_discr_quadField_le H hβ0 hd hunram hβ
        have h4d_le : (4 * (d : ℝ)) ^ nH ≤ (4 * Q) ^ nH := by gcongr
        have h4_pow : (4 : ℝ) * (4 : ℝ) ^ nH ≤ 3 * (4 : ℝ) ^ (4 * nH) := by
          have h1 : (4 : ℝ) * (4 : ℝ) ^ nH = (4 : ℝ) ^ (nH + 1) := by rw [pow_succ']
          have h2 : (4 : ℝ) ^ (nH + 1) ≤ (4 : ℝ) ^ (4 * nH) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ (4 * nH) by positivity]
        have hD4 : |(discr H : ℝ)| ^ 2 ≤ |(discr H : ℝ)| ^ 4 :=
          pow_le_pow_right₀ hD_ge (by norm_num)
        have hN4 : |(Algebra.norm ℤ β : ℝ)| ≤ |(Algebra.norm ℤ β : ℝ)| ^ 4 :=
          le_self_pow₀ hNβ_ge (by norm_num)
        have hQ4 : Q ^ nH ≤ Q ^ (4 * nH) := pow_le_pow_right₀ (by linarith) (by omega)
        calc |(discr (quadField H β d) : ℝ)| * (|z.im| + 3)
            ≤ |(discr (quadField H β d) : ℝ)| * 4 := by gcongr; linarith
          _ ≤ (|(discr H : ℝ)| ^ 2 * (4 * (d : ℝ)) ^ nH * |(Algebra.norm ℤ β : ℝ)|) * 4 := by gcongr
          _ ≤ (|(discr H : ℝ)| ^ 2 * (4 * Q) ^ nH * |(Algebra.norm ℤ β : ℝ)|) * 4 := by gcongr
          _ = |(discr H : ℝ)| ^ 2 * (4 * (4 : ℝ) ^ nH) * |(Algebra.norm ℤ β : ℝ)| * Q ^ nH := by
                rw [mul_pow]; ring
          _ ≤ |(discr H : ℝ)| ^ 4 * (3 * (4 : ℝ) ^ (4 * nH)) * |(Algebra.norm ℤ β : ℝ)| ^ 4 *
                Q ^ (4 * nH) := by gcongr
          _ = C_pre * Q ^ (4 * nH) := by dsimp only [C_pre]; ring
      have hCpre_ge : (3 : ℝ) ≤ C_pre := by
        dsimp only [C_pre]
        have h123 : (1 : ℝ) ≤ |(discr H : ℝ)| ^ 4 * (4 : ℝ) ^ (4 * nH) * |(Algebra.norm ℤ β : ℝ)| ^ 4 :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD_ge) (one_le_pow₀ (by norm_num)))
            (one_le_pow₀ hNβ_ge)
        linarith
      have hlog_le : logScale (quadField H β d) z.im ≤ (Real.log C_pre + 4 * (nH : ℝ)) * Real.log Q := by
        unfold logScale
        calc Real.log (|(discr (quadField H β d) : ℝ)| * (|z.im| + 3))
            ≤ Real.log (C_pre * Q ^ (4 * nH)) :=
              Real.log_le_log (by linarith [three_le_discr_mul_add_three (quadField H β d) z.im]) hdiscr_scale
          _ = Real.log C_pre + (4 * nH : ℕ) * Real.log Q := by
              rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
          _ ≤ (Real.log C_pre + 4 * (nH : ℝ)) * Real.log Q := by
              push_cast
              have hCpre_ge1 : (1 : ℝ) ≤ C_pre := by linarith
              have := le_mul_of_one_le_right (Real.log_nonneg hCpre_ge1) hlogQ_ge1
              linarith
      have hwidth : twistExclusionConst H β / Real.log Q ≤
          zfrConstant (4 * nH) / logScale (quadField H β d) z.im := by
        change zfrConstant (4 * nH) / (Real.log C_pre + 4 * (nH : ℝ)) / Real.log Q ≤ _
        rw [div_div]
        exact div_le_div_of_nonneg_left (zfrConstant_pos _).le
          (logScale_pos (quadField H β d) z.im) hlog_le
      exact dedekindZetaC_ne_zero_of_im_ne_zero (K := quadField H β d) hdegL
        him (by linarith) hfac

end ConcreteQuadratic

end Lib.EffectivePIT
