module

public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Lib.CM.ChowlaSelberg
public import Lib.CM.Integrality.TorsionValues
import Mathlib.Algebra.Order.Star.Real

/-!
# Explicit `d`-uniform bounds for CM elliptic torsion values

This file replaces the non-explicit existential bounds in `Lib.CM.FiniteLattices`
(`exists_norm_twistedTranslate_theta_le`) and gives explicit `d`-independent coefficient bounds
corresponding to `Lib.CM.Integrality.TorsionValues` (`exists_norm_le_mul_naiveHeight_pow`,
`exists_norm_le_of_pow_mem_sections`).

For any prime `d ≡ 7 (mod 8)` (`New.PrimeSevenModEight d`), any CM lattice `C : New.CMLattice d`,
and any `u : ℂ`, we prove the explicit bound
```
  ‖C.twistedTranslate 1 u C.θ 0‖ ≤ 5 * exp (π * √d / 8) ≤ exp (vacuumBoundConst d)
                                                         ≤ exp (2 * (1 + √d)),
```
where `vacuumBoundConst d := 3 + Nat.sqrt d`, and deduce the same bound for all Galois conjugates
`σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)` under `σ ∈ Gal(ℂ / ℚ(√-d))` and all ring automorphisms
`σ : ℂ ≃+* ℂ`, uniformly in the torsion order of `x ∈ ℚ(√-d)`.

## Proof outline

1. **Reduced lattice parameter (`exists_reduced_lattice_eq_mul_tau`):** Write `C.Λ = a (ℤ τ + ℤ)`
   with `τ ∈ ModularGroup.fd` (`SL(2, ℤ)` fundamental domain) and `C.area = ‖a‖ ^ 2 * τ.im`.
   The fundamental domain gives `√3 / 2 ≤ τ.im`. Since `a ∈ C.Λ` and `C.Λ` is stable under
   `ω = (1 + i √d) / 2`, we have `ω = m τ + n` for some `m, n : ℤ`; taking imaginary parts gives
   `m * τ.im = √d / 2`, hence `m ≥ 1` and `τ.im ≤ √d / 2`.
2. **Uniform Gaussian-normalized upper bound (`exp_mul_norm_jacobiTheta₂_le`):** For `√3 / 2 ≤ τ.im`
   we have `π * τ.im > 2` and `exp (-π * τ.im) ≤ 1 / 5`. Completing the square in the bilateral
   series of `jacobiTheta₂` and shifting by the integer part of `z.im / τ.im` gives
   `exp (-π * z.im ^ 2 / τ.im) * ‖jacobiTheta₂ z τ‖ ≤ 5 / 2` for all `z : ℂ`.
3. **Uniform lower bounds on the three even theta constants:** Direct geometric tail comparison
   with `r = exp (-π * τ.im) ≤ 1 / 5` yields `‖jacobiTheta₂ 0 τ‖ ≥ 1 / 2`,
   `‖jacobiTheta₂ (1 / 2) τ‖ ≥ 1 / 2`, and `‖cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ‖ ≥
   exp (-π * τ.im / 4)`. All three are at least `(1 / 2) * exp (-π * τ.im / 4)`.
4. **Identification of `C.θ`:** Since `finrank ℂ (C.sections 1) = 1` and `C.θ 0 = 1`, checking the
   automorphy law of `z ↦ cexp (π * (z / a) ^ 2 / (2 * τ.im)) * G (z / a)` on the generators `a`
   and `a * τ` identifies `C.θ` with one of the three normalized even theta functions.
   Dividing the upper bound `5 / 2` by `(1 / 2) * exp (-π * τ.im / 4)` gives `5 * exp (π * τ.im / 4)
   ≤ 5 * exp (π * √d / 8)`.

## Main results

* `New.CMLattice.exists_reduced_lattice_eq_mul_tau`: reduced period parameter `τ ∈ 𝒟` with
  `√3 / 2 ≤ τ.im ≤ √d / 2`.
* `New.CMLattice.norm_twistedTranslate_theta_zero_le_five_mul_exp`: sharp bound
  `≤ 5 * exp (π * √d / 8)`.
* `New.CMLattice.vacuumBoundConst`, `New.CMLattice.vacuumBoundConst_le`: explicit `ℕ` log-space
  constant `3 + Nat.sqrt d ≤ 2 * (1 + √d)`.
* `New.CMLattice.norm_twistedTranslate_theta_zero_le`,
  `New.CMLattice.norm_gal_twistedTranslate_theta_zero_le`,
  `New.CMLattice.norm_ringEquiv_twistedTranslate_theta_zero_le`: explicit bound for all
  translates and all embeddings `σ`.
* `New.CMLattice.norm_sum_smul_monomialSection_le`,
  `New.CMLattice.norm_le_of_pow_eq_sum_smul_monomialSection`: explicit `d`-independent `p`-adic
  bounds for linear combinations of monomial sections.
-/

@[expose] public section

noncomputable section

open Complex Real ModularGroup PeriodPair Submodule ComplexConjugate
open scoped Modular UpperHalfPlane

namespace New

/-! ## Section 1: Reduced period parameter for a CM lattice -/

section ReducedLattice

/-- Every period lattice is `a (ℤ τ + ℤ)` with `τ` in the standard `SL(2, ℤ)` fundamental domain
`𝒟` and `L.area = ‖a‖ ^ 2 * τ.im`. -/
lemma exists_lattice_eq_mul_tau_mem_fd (L : PeriodPair) :
    ∃ (a : ℂ) (τ : ℍ) (e : ℤ × ℤ ≃ L.lattice),
      (∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) ∧
      a ≠ 0 ∧
      L.area = ‖a‖ ^ 2 * τ.im ∧
      τ ∈ 𝒟 := by
  obtain ⟨a₀, τ₀, e₀, h_enum₀, ha₀, h_area₀⟩ := exists_lattice_eq_mul_tau L
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ₀
  let τ : ℍ := g • τ₀
  let δ : ℂ := UpperHalfPlane.denom g τ₀
  have hδ_ne : δ ≠ 0 := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ₀
  have hδ_eq : δ = (g 1 0 : ℂ) * τ₀ + (g 1 1 : ℂ) := by
    simp [δ, ModularGroup.denom_apply]
  have hτ_eq : (τ : ℂ) = ((g 0 0 : ℂ) * τ₀ + (g 0 1 : ℂ)) / δ := by
    simpa [τ, δ, UpperHalfPlane.num, UpperHalfPlane.denom] using
      UpperHalfPlane.coe_specialLinearGroup_apply g τ₀
  let a : ℂ := a₀ * δ
  have ha_ne : a ≠ 0 := mul_ne_zero ha₀ hδ_ne
  have h_area : L.area = ‖a‖ ^ 2 * τ.im := by
    have h_im : τ.im = τ₀.im / Complex.normSq δ := ModularGroup.im_smul_eq_div_normSq g τ₀
    rw [h_area₀, h_im, norm_mul, mul_pow, Complex.normSq_eq_norm_sq]
    have hδ_norm : ‖δ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hδ_ne)
    field_simp
  -- Matrix multiplication by `g` gives an equivalence `ℤ × ℤ ≃ ℤ × ℤ` via `(m, n) ↦ (m, n) * g`.
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.prop
  let φ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 * g 0 0 + p.2 * g 1 0, p.1 * g 0 1 + p.2 * g 1 1)
      invFun := fun q ↦ (q.1 * g 1 1 - q.2 * g 1 0, -q.1 * g 0 1 + q.2 * g 0 0)
      left_inv := fun ⟨m, n⟩ ↦ Prod.ext (by linear_combination m * hdet)
        (by linear_combination n * hdet)
      right_inv := fun ⟨m, n⟩ ↦ Prod.ext (by linear_combination m * hdet)
        (by linear_combination n * hdet) }
  refine ⟨a, τ, φ.trans e₀, fun p ↦ ?_, ha_ne, h_area, hg⟩
  simp only [Equiv.trans_apply, h_enum₀]
  have h_mul : δ * (τ : ℂ) = (g 0 0 : ℂ) * τ₀ + (g 0 1 : ℂ) := by
    rw [hτ_eq, mul_div_cancel₀ _ hδ_ne]
  have h_lhs : a * (p.1 * (τ : ℂ) + p.2) =
      a₀ * (p.1 * (δ * (τ : ℂ)) + p.2 * δ) := by
    simp only [a]; ring
  rw [h_lhs, h_mul, hδ_eq]
  simp only [φ, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul]
  ring

/-- If `τ` lies in the standard fundamental domain `𝒟`, then `√3 / 2 ≤ τ.im`. -/
lemma sqrt_three_div_two_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ 𝒟) : √3 / 2 ≤ τ.im := by
  have h34 : 3 ≤ 4 * τ.im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hsq : (√3 / 2) ^ 2 ≤ τ.im ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [τ.im_pos, Real.sqrt_nonneg 3]

/-- For a CM lattice `C : CMLattice d` with `d` prime `≡ 7 (mod 8)`, any lattice basis
`C.Λ = a (ℤ τ + ℤ)` satisfies `τ.im ≤ √d / 2`: since `a ∈ C.Λ` and `ω a ∈ C.Λ`, writing
`ω = m τ + n` and taking imaginary parts gives `m * τ.im = √d / 2` with integer `m ≥ 1`. -/
lemma CMLattice.im_le_sqrt_div_two_of_lattice_eq_mul_tau {d : ℕ} [PrimeSevenModEight d]
    (C : CMLattice d) {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ C.Λ}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) (ha : a ≠ 0) :
    τ.im ≤ √d / 2 := by
  have ha_mem : a ∈ C.Λ := by
    have h := (e (0, 1)).property
    rw [h_enum (0, 1)] at h
    simpa using h
  have hωa_mem : quadGen d * a ∈ C.Λ :=
    C.mul_mem_of_quadInt ⟨QuadField.betaK d, rfl⟩ ha_mem
  obtain ⟨⟨m, n⟩, hmn⟩ := e.surjective ⟨quadGen d * a, hωa_mem⟩
  have h_eq : a * (m * (τ : ℂ) + n) = a * quadGen d := by
    have := congrArg Subtype.val hmn
    rw [h_enum (m, n)] at this
    simpa [mul_comm] using this
  have h_quad : (m : ℂ) * (τ : ℂ) + (n : ℂ) = quadGen d := mul_left_cancel₀ ha h_eq
  have h_im : (m : ℝ) * τ.im = √d / 2 := by
    have := congrArg Complex.im h_quad
    simpa [quadGen, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
      using this
  have hd_pos : (0 : ℝ) < √d / 2 := by
    have : 0 < d := NeZero.pos d
    positivity
  have hm_pos : (0 : ℝ) < m := by
    have : 0 < (m : ℝ) * τ.im := h_im.symm ▸ hd_pos
    exact pos_of_mul_pos_left this τ.im_pos.le
  have hm_ge : (1 : ℝ) ≤ m := by
    have hm_int : (1 : ℤ) ≤ m := Int.cast_pos.mp hm_pos
    exact_mod_cast hm_int
  calc τ.im = 1 * τ.im := (one_mul _).symm
    _ ≤ (m : ℝ) * τ.im := mul_le_mul_of_nonneg_right hm_ge τ.im_pos.le
    _ = √d / 2 := h_im

/-- Every CM lattice `C : CMLattice d` (for prime `d ≡ 7 (mod 8)`) has a reduced period parameter
`τ ∈ 𝒟` with `C.Λ = a (ℤ τ + ℤ)`, `C.area = ‖a‖ ^ 2 * τ.im`, and `√3 / 2 ≤ τ.im ≤ √d / 2`. -/
theorem CMLattice.exists_reduced_lattice_eq_mul_tau {d : ℕ} [PrimeSevenModEight d]
    (C : CMLattice d) :
    ∃ (a : ℂ) (τ : ℍ) (e : ℤ × ℤ ≃ C.Λ),
      (∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) ∧
      a ≠ 0 ∧
      C.area = ‖a‖ ^ 2 * τ.im ∧
      τ ∈ 𝒟 ∧
      √3 / 2 ≤ τ.im ∧
      τ.im ≤ √d / 2 := by
  obtain ⟨a, τ, e, h_enum, ha, h_area, hfd⟩ := exists_lattice_eq_mul_tau_mem_fd C.periodPair
  exact ⟨a, τ, e, h_enum, ha, h_area, hfd,
    sqrt_three_div_two_le_im_of_mem_fd hfd,
    C.im_le_sqrt_div_two_of_lattice_eq_mul_tau h_enum ha⟩

end ReducedLattice

/-! ## Section 2: Uniform upper and lower bounds for Jacobi theta functions -/

section ThetaBounds

/-- If `√3 / 2 ≤ y`, then `2 < π * y`. -/
lemma two_lt_pi_mul_of_sqrt_three_div_two_le {y : ℝ} (hy : √3 / 2 ≤ y) : 2 < π * y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hpi : 3 < π := Real.pi_gt_three
  have hy_sq : 3 / 4 ≤ y ^ 2 := by
    have h := sq_le_sq' (by linarith [Real.sqrt_nonneg 3]) hy
    rwa [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hsq : (2 : ℝ) ^ 2 < (π * y) ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg π]
  nlinarith [mul_pos Real.pi_pos hy_pos]

/-- `5 ≤ exp 2`, from the degree-2 Taylor truncation `1 + 2 + 2² / 2! = 5`. -/
lemma five_le_exp_two : (5 : ℝ) ≤ Real.exp 2 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- If `√3 / 2 ≤ y`, then `exp (-π * y) ≤ 1 / 5`. -/
lemma exp_neg_pi_mul_le_one_fifth {y : ℝ} (hy : √3 / 2 ≤ y) : Real.exp (-π * y) ≤ 1 / 5 := by
  have h2 : 2 ≤ π * y := (two_lt_pi_mul_of_sqrt_three_div_two_le hy).le
  calc Real.exp (-π * y) = (Real.exp (π * y))⁻¹ := by rw [neg_mul, Real.exp_neg]
    _ ≤ (Real.exp 2)⁻¹ := inv_anti₀ (Real.exp_pos 2) (Real.exp_le_exp.mpr h2)
    _ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) five_le_exp_two
    _ = 1 / 5 := one_div 5 |>.symm

/-- For `√3 / 2 ≤ y` and any real shift `t`, the bilateral Gaussian sum satisfies
`∑' n : ℤ, exp (-π * y * (n + t) ^ 2) ≤ 5 / 2`. -/
lemma tsum_exp_neg_pi_mul_sq_le {y : ℝ} (hy : √3 / 2 ≤ y) (t : ℝ) :
    ∑' n : ℤ, Real.exp (-π * y * (n + t) ^ 2) ≤ 5 / 2 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  set r : ℝ := Real.exp (-π * y) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 5 := exp_neg_pi_mul_le_one_fifth hy
  have hr_lt : r < 1 := hr_le.trans_lt (by norm_num)
  -- Shift the index by `⌊t⌋` so the shift `s = fract t` lies in `[0, 1)`.
  let k : ℤ := ⌊t⌋
  let s : ℝ := Int.fract t
  have hs0 : 0 ≤ s := Int.fract_nonneg t
  have hs1 : s ≤ 1 := (Int.fract_lt_one t).le
  have hshift : (∑' n : ℤ, Real.exp (-π * y * (n + t) ^ 2)) =
      ∑' n : ℤ, Real.exp (-π * y * (n + s) ^ 2) := by
    rw [← (Equiv.subRight k).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    congr 2
    simp only [Equiv.subRight_apply, Int.cast_sub, s, k, Int.fract]
    ring
  rw [hshift]
  -- Bound the `ℕ` and negative-`ℤ` halves separately by the geometric series `∑ r ^ n`.
  have hπy_pos : 0 < π * y := mul_pos Real.pi_pos hy_pos
  have h_pos_bound (n : ℕ) : Real.exp (-π * y * ((n : ℝ) + s) ^ 2) ≤ r ^ n := by
    rw [hr_def, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) ≤ ((n : ℝ) + s) ^ 2 := by
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      nlinarith
    nlinarith
  have h_neg_bound (n : ℕ) : Real.exp (-π * y * ((-(n + 1 : ℕ) : ℤ) + s) ^ 2) ≤ r ^ n := by
    rw [hr_def, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hsq : (n : ℝ) ≤ ((-(n + 1 : ℕ) : ℤ) + s) ^ 2 := by
      have h1 : ((-(n + 1 : ℕ) : ℤ) + s : ℝ) = -((n : ℝ) + (1 - s)) := by push_cast; ring
      rw [h1, neg_sq]
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
      nlinarith
    nlinarith
  have h_geom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr_pos.le hr_lt
  have h_sum_pos : Summable (fun n : ℕ ↦ Real.exp (-π * y * ((n : ℝ) + s) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) h_pos_bound h_geom.summable
  have h_sum_neg : Summable (fun n : ℕ ↦ Real.exp (-π * y * ((-(n + 1 : ℕ) : ℤ) + s) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) h_neg_bound h_geom.summable
  have h_sum_int : Summable (fun n : ℤ ↦ Real.exp (-π * y * (n + s) ^ 2)) :=
    Summable.of_nat_of_neg_add_one (by simpa using h_sum_pos) (by simpa using h_sum_neg)
  have h_nat_sum := h_sum_int.hasSum.nat_add_neg_add_one
  rw [← h_nat_sum.tsum_eq]
  have h_pair_le (n : ℕ) :
      Real.exp (-π * y * (((n : ℤ) : ℝ) + s) ^ 2) +
          Real.exp (-π * y * (((-((n : ℤ) + 1) : ℤ) : ℝ) + s) ^ 2) ≤
        2 * r ^ n := by
    have h1 := h_pos_bound n
    have h2 := h_neg_bound n
    push_cast at h1 h2 ⊢
    linarith
  have h_two_geom : HasSum (fun n : ℕ ↦ 2 * r ^ n) (2 * (1 - r)⁻¹) := h_geom.mul_left 2
  have h_le : ∑' n : ℕ, (Real.exp (-π * y * (((n : ℤ) : ℝ) + s) ^ 2) +
        Real.exp (-π * y * (((-((n : ℤ) + 1) : ℤ) : ℝ) + s) ^ 2)) ≤ 2 * (1 - r)⁻¹ :=
    (h_nat_sum.summable.tsum_le_tsum h_pair_le h_two_geom.summable).trans_eq h_two_geom.tsum_eq
  calc _ ≤ 2 * (1 - r)⁻¹ := h_le
    _ ≤ 2 * (1 - (1 / 5 : ℝ))⁻¹ := by gcongr
    _ = 5 / 2 := by norm_num

/-- **Unified Gaussian-normalized upper bound for `jacobiTheta₂`:** for every `τ : ℍ` with
`√3 / 2 ≤ τ.im` and every `z : ℂ`, `exp (-π * z.im ^ 2 / τ.im) * ‖jacobiTheta₂ z τ‖ ≤ 5 / 2`. -/
lemma exp_mul_norm_jacobiTheta₂_le {τ : ℍ} (hτ : √3 / 2 ≤ τ.im) (z : ℂ) :
    Real.exp (-π * z.im ^ 2 / τ.im) * ‖jacobiTheta₂ z τ‖ ≤ 5 / 2 := by
  have hy_pos : 0 < τ.im := τ.im_pos
  have h_sum : HasSum (fun n : ℤ ↦ jacobiTheta₂_term n z τ) (jacobiTheta₂ z τ) :=
    hasSum_jacobiTheta₂_term z hy_pos
  have h_term_norm (n : ℤ) :
      Real.exp (-π * z.im ^ 2 / τ.im) * ‖jacobiTheta₂_term n z τ‖ =
        Real.exp (-π * τ.im * (n + z.im / τ.im) ^ 2) := by
    rw [norm_jacobiTheta₂_term, UpperHalfPlane.coe_im, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have h_gauss_sum : Summable (fun n : ℤ ↦ Real.exp (-π * τ.im * (n + z.im / τ.im) ^ 2)) := by
    simpa only [← h_term_norm] using h_sum.summable.norm.mul_left (Real.exp (-π * z.im ^ 2 / τ.im))
  calc Real.exp (-π * z.im ^ 2 / τ.im) * ‖jacobiTheta₂ z τ‖
      = ‖∑' n : ℤ, (Real.exp (-π * z.im ^ 2 / τ.im) : ℂ) * jacobiTheta₂_term n z τ‖ := by
        rw [tsum_mul_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, jacobiTheta₂]
    _ ≤ ∑' n : ℤ, ‖(Real.exp (-π * z.im ^ 2 / τ.im) : ℂ) * jacobiTheta₂_term n z τ‖ :=
        norm_tsum_le_tsum_norm (by
          refine h_gauss_sum.congr fun n ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_term_norm])
    _ = ∑' n : ℤ, Real.exp (-π * τ.im * (n + z.im / τ.im) ^ 2) := by
        refine tsum_congr fun n ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, h_term_norm]
    _ ≤ 5 / 2 := tsum_exp_neg_pi_mul_sq_le hτ (z.im / τ.im)

/-- **Uniform lower bound for `θ₃(0 | τ)` and `θ₄(0 | τ)`:** for any `τ : ℍ` with `√3 / 2 ≤ τ.im`
and any real `z` (`z.im = 0`), `1 / 2 ≤ ‖jacobiTheta₂ z τ‖`. -/
lemma one_half_le_norm_jacobiTheta₂_of_im_eq_zero {τ : ℍ} (hτ : √3 / 2 ≤ τ.im) {z : ℂ}
    (hz : z.im = 0) : 1 / 2 ≤ ‖jacobiTheta₂ z τ‖ := by
  have hy_pos : 0 < τ.im := τ.im_pos
  set r : ℝ := Real.exp (-π * τ.im) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 5 := exp_neg_pi_mul_le_one_fifth hτ
  have hr_lt : r < 1 := hr_le.trans_lt (by norm_num)
  have h0 : jacobiTheta₂_term 0 z τ = 1 := by simp [jacobiTheta₂_term]
  have h_nat : HasSum (fun n : ℕ ↦
      jacobiTheta₂_term (n + 1 : ℕ) z τ + jacobiTheta₂_term (-(n + 1 : ℕ) : ℤ) z τ)
      (jacobiTheta₂ z τ - 1) := by
    have h1 := (hasSum_jacobiTheta₂_term z hy_pos).nat_add_neg
    rw [← hasSum_nat_add_iff' 1] at h1
    simpa [h0, Finset.sum_range_one] using h1
  have hπy_pos : 0 < π * τ.im := mul_pos Real.pi_pos hy_pos
  have h_bound (n : ℕ) :
      ‖jacobiTheta₂_term (n + 1 : ℕ) z τ + jacobiTheta₂_term (-(n + 1 : ℕ) : ℤ) z τ‖ ≤
        (2 * r) * r ^ n := by
    have h_each (m : ℤ) (hm : (n + 1 : ℝ) ≤ (m : ℝ) ^ 2) :
        ‖jacobiTheta₂_term m z τ‖ ≤ r * r ^ n := by
      rw [norm_jacobiTheta₂_term, UpperHalfPlane.coe_im, hz, mul_zero, sub_zero, hr_def,
        ← Real.exp_natCast_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsq : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (n + 1 : ℕ) ≤ (n + 1) ^ 2 := Nat.le_self_pow two_ne_zero (n + 1)
      exact_mod_cast this
    have hsq_neg : (n + 1 : ℝ) ≤ ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by
      have : ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
      linarith
    calc ‖jacobiTheta₂_term (n + 1 : ℕ) z τ + jacobiTheta₂_term (-(n + 1 : ℕ) : ℤ) z τ‖
        ≤ ‖jacobiTheta₂_term (n + 1 : ℕ) z τ‖ + ‖jacobiTheta₂_term (-(n + 1 : ℕ) : ℤ) z τ‖ :=
          norm_add_le _ _
      _ ≤ r * r ^ n + r * r ^ n := add_le_add (h_each _ (by simpa using hsq)) (h_each _ hsq_neg)
      _ = (2 * r) * r ^ n := by ring
  have h_geom : HasSum (fun n : ℕ ↦ (2 * r) * r ^ n) ((2 * r) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_left (2 * r)
  have h_sub : ‖jacobiTheta₂ z τ - 1‖ ≤ 1 / 2 := by
    calc ‖jacobiTheta₂ z τ - 1‖
        = ‖∑' n : ℕ, (jacobiTheta₂_term (n + 1 : ℕ) z τ +
            jacobiTheta₂_term (-(n + 1 : ℕ) : ℤ) z τ)‖ := by rw [h_nat.tsum_eq]
      _ ≤ ∑' n : ℕ, (2 * r) * r ^ n := norm_tsum_le_tsum_norm
          (h_geom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_bound) |>.trans
          (Summable.tsum_le_tsum h_bound
            (h_geom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_bound) h_geom.summable)
      _ = (2 * r) * (1 - r)⁻¹ := h_geom.tsum_eq
      _ ≤ (2 * (1 / 5)) * (1 - (1 / 5 : ℝ))⁻¹ := by gcongr
      _ = 1 / 2 := by norm_num
  have h_rev : ‖(1 : ℂ)‖ - ‖jacobiTheta₂ z τ‖ ≤ ‖(1 : ℂ) - jacobiTheta₂ z τ‖ :=
    norm_sub_norm_le 1 (jacobiTheta₂ z τ)
  rw [norm_one, norm_sub_rev] at h_rev
  linarith

/-- **Uniform lower bound for `θ₂(0 | τ)` (without the prefactor `q^{1/4}`):** for any `τ : ℍ` with
`√3 / 2 ≤ τ.im`, `1 ≤ ‖jacobiTheta₂ (τ / 2) τ‖`. -/
lemma one_le_norm_jacobiTheta₂_half {τ : ℍ} (hτ : √3 / 2 ≤ τ.im) :
    1 ≤ ‖jacobiTheta₂ ((τ : ℂ) / 2) τ‖ := by
  have hy_pos : 0 < τ.im := τ.im_pos
  set r : ℝ := Real.exp (-π * τ.im) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 5 := exp_neg_pi_mul_le_one_fifth hτ
  have hr_lt : r < 1 := hr_le.trans_lt (by norm_num)
  have h0 : jacobiTheta₂_term 0 ((τ : ℂ) / 2) τ = 1 := by simp [jacobiTheta₂_term]
  have hm1 : jacobiTheta₂_term (-1) ((τ : ℂ) / 2) τ = 1 := by
    simp only [jacobiTheta₂_term, Int.cast_neg, Int.cast_one]
    have hexp : 2 * ↑π * I * -1 * (↑τ / 2) + ↑π * I * (-1) ^ 2 * ↑τ = 0 := by ring
    rw [hexp, Complex.exp_zero]
  have h_nat : HasSum (fun k : ℕ ↦
      jacobiTheta₂_term (k + 1 : ℕ) ((τ : ℂ) / 2) τ +
        jacobiTheta₂_term (-((k + 1 : ℕ) + 1 : ℤ)) ((τ : ℂ) / 2) τ)
      (jacobiTheta₂ ((τ : ℂ) / 2) τ - 2) := by
    have h1 := (hasSum_jacobiTheta₂_term ((τ : ℂ) / 2) hy_pos).nat_add_neg_add_one
    rw [← hasSum_nat_add_iff' 1] at h1
    simpa [h0, hm1, Finset.sum_range_one, one_add_one_eq_two] using h1
  have h_norm_term (m : ℤ) :
      ‖jacobiTheta₂_term m ((τ : ℂ) / 2) τ‖ = Real.exp (-π * τ.im * (m ^ 2 + m)) := by
    rw [norm_jacobiTheta₂_term, UpperHalfPlane.coe_im]
    have h_im : ((τ : ℂ) / 2).im = τ.im / 2 := by simp
    rw [h_im]
    congr 1
    ring
  have hπy_pos : 0 < π * τ.im := mul_pos Real.pi_pos hy_pos
  have h_bound (k : ℕ) :
      ‖jacobiTheta₂_term (k + 1 : ℕ) ((τ : ℂ) / 2) τ +
          jacobiTheta₂_term (-((k + 1 : ℕ) + 1 : ℤ)) ((τ : ℂ) / 2) τ‖ ≤
        (2 * r ^ 2) * r ^ k := by
    have h_each (m : ℤ) (hm : (k + 2 : ℝ) ≤ (m : ℝ) ^ 2 + m) :
        ‖jacobiTheta₂_term m ((τ : ℂ) / 2) τ‖ ≤ r ^ 2 * r ^ k := by
      rw [h_norm_term, hr_def, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    have h1 : (k + 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have h2 : (k + 2 : ℝ) ≤ ((-((k + 1 : ℕ) + 1 : ℤ) : ℝ) ^ 2 + (-((k + 1 : ℕ) + 1 : ℤ) : ℝ)) := by
      push_cast; nlinarith
    calc _ ≤ ‖jacobiTheta₂_term (k + 1 : ℕ) ((τ : ℂ) / 2) τ‖ +
            ‖jacobiTheta₂_term (-((k + 1 : ℕ) + 1 : ℤ)) ((τ : ℂ) / 2) τ‖ := norm_add_le _ _
      _ ≤ r ^ 2 * r ^ k + r ^ 2 * r ^ k := add_le_add (h_each _ (by simpa using h1))
          (h_each _ (by simpa using h2))
      _ = (2 * r ^ 2) * r ^ k := by ring
  have h_geom : HasSum (fun k : ℕ ↦ (2 * r ^ 2) * r ^ k) ((2 * r ^ 2) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_left (2 * r ^ 2)
  have h_sub : ‖jacobiTheta₂ ((τ : ℂ) / 2) τ - 2‖ ≤ 1 := by
    calc ‖jacobiTheta₂ ((τ : ℂ) / 2) τ - 2‖
        = ‖∑' k : ℕ, (jacobiTheta₂_term (k + 1 : ℕ) ((τ : ℂ) / 2) τ +
            jacobiTheta₂_term (-((k + 1 : ℕ) + 1 : ℤ)) ((τ : ℂ) / 2) τ)‖ := by rw [h_nat.tsum_eq]
      _ ≤ ∑' k : ℕ, (2 * r ^ 2) * r ^ k := norm_tsum_le_tsum_norm
          (h_geom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_bound) |>.trans
          (Summable.tsum_le_tsum h_bound
            (h_geom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_bound) h_geom.summable)
      _ = (2 * r ^ 2) * (1 - r)⁻¹ := h_geom.tsum_eq
      _ ≤ (2 * (1 / 5 : ℝ) ^ 2) * (1 - (1 / 5 : ℝ))⁻¹ := by gcongr
      _ ≤ 1 := by norm_num
  have h_rev : ‖(2 : ℂ)‖ - ‖jacobiTheta₂ ((τ : ℂ) / 2) τ‖ ≤
      ‖(2 : ℂ) - jacobiTheta₂ ((τ : ℂ) / 2) τ‖ :=
    norm_sub_norm_le 2 (jacobiTheta₂ ((τ : ℂ) / 2) τ)
  rw [Complex.norm_ofNat, norm_sub_rev] at h_rev
  linarith

/-- Uniform lower bound for the `θ₂` theta constant:
`exp (-π * τ.im / 4) ≤ ‖cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ‖`. -/
lemma exp_neg_pi_mul_div_four_le_norm_thetaTwo_zero {τ : ℍ} (hτ : √3 / 2 ≤ τ.im) :
    Real.exp (-π * τ.im / 4) ≤ ‖cexp (π * I * τ / 4) * jacobiTheta₂ ((τ : ℂ) / 2) τ‖ := by
  have h_exp : ‖cexp (π * I * (τ : ℂ) / 4)‖ = Real.exp (-π * τ.im / 4) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.div_ofNat_re, Complex.mul_re, Complex.mul_im]
  rw [norm_mul, h_exp]
  exact le_mul_of_one_le_right (Real.exp_pos _).le (one_le_norm_jacobiTheta₂_half hτ)

end ThetaBounds

/-! ## Section 3: Identification of `C.θ` and explicit torsion bound -/

namespace CMLattice

section IdentifyTheta

variable {d : ℕ} (C : CMLattice d)

/-- Checking `C.twistedTranslate 1 l F = C.multiplier l • F` on two generators `a` and `a * τ`
of `C.Λ` suffices to show `F ∈ C.sections 1`. -/
private lemma mem_sections_one_of_generators {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ C.Λ}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2))
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (ha_law : C.twistedTranslate 1 a F = C.multiplier a • F)
    (haτ_law : C.twistedTranslate 1 (a * τ) F = C.multiplier (a * τ) • F) :
    F ∈ C.sections 1 := by
  have ha_mem : a ∈ C.Λ := by
    have h := (e (0, 1)).property
    rw [h_enum (0, 1)] at h
    simpa using h
  have haτ_mem : a * (τ : ℂ) ∈ C.Λ := by
    have h := (e (1, 0)).property
    rw [h_enum (1, 0)] at h
    simpa using h
  -- The lattice points where the twisted-translation law holds form an `AddSubgroup` of `ℂ`.
  let S : AddSubgroup ℂ :=
    { carrier := {l : ℂ | l ∈ C.Λ ∧ C.twistedTranslate 1 l F = C.multiplier l • F}
      zero_mem' := by
        refine ⟨zero_mem C.Λ, ?_⟩
        have hχ0 : C.multiplier 0 = 1 := by
          rw [C.multiplier_eq_neg_sigmaSign (zero_mem C.Λ), sigmaSign]
          simp [C.t_notMem]
        simp [twistedTranslate, thetaShift_zero, hχ0]
      add_mem' := by
        rintro l₁ l₂ ⟨hl₁, h₁⟩ ⟨hl₂, h₂⟩
        refine ⟨add_mem hl₁ hl₂, ?_⟩
        have hcomp := C.isAppellHumbert_multiplier.thetaShift_thetaShift (f := F) l₁ l₂
        simp only [twistedTranslate, one_smul] at h₁ h₂ ⊢
        rw [h₂, map_smul, h₁, smul_smul] at hcomp
        have hχ := C.isAppellHumbert_multiplier.semicharacter l₁ hl₁ l₂ hl₂
        have hswap : C.hermitianForm.riemannForm l₂ l₁ = -C.hermitianForm.riemannForm l₁ l₂ :=
          riemannForm_swap l₁ l₂
        have hmul_eq : C.multiplier l₂ * C.multiplier l₁ =
            cexp (π * I * C.hermitianForm.riemannForm l₁ l₂) * C.multiplier (l₁ + l₂) := by
          rw [hχ, hswap]
          simp only [ofReal_neg, mul_neg]
          rw [← mul_assoc, mul_comm (cexp _), mul_assoc (C.multiplier l₁ * C.multiplier l₂),
            ← Complex.exp_add]
          simp [mul_comm]
        rw [hmul_eq, mul_smul] at hcomp
        exact smul_right_injective (ℂ → ℂ) (Complex.exp_ne_zero _) hcomp.symm
      neg_mem' := by
        rintro l ⟨hl, h_law⟩
        refine ⟨neg_mem hl, ?_⟩
        have hcomp := C.isAppellHumbert_multiplier.thetaShift_thetaShift (f := F) (-l) l
        simp only [twistedTranslate, one_smul, neg_add_cancel, thetaShift_zero] at h_law hcomp ⊢
        have hE : C.hermitianForm.riemannForm (-l) l = 0 := by simp
        rw [h_law, map_smul, hE, ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hcomp
        have hχ0 : C.multiplier 0 = 1 := by
          rw [C.multiplier_eq_neg_sigmaSign (zero_mem C.Λ), sigmaSign]
          simp [C.t_notMem]
        have hχ_neg : C.multiplier (-l) * C.multiplier l = 1 := by
          have h := C.isAppellHumbert_multiplier.semicharacter (-l) (neg_mem hl) l hl
          have hE' : C.hermitianForm.riemannForm l (-l) = 0 := by simp
          rw [neg_add_cancel, hχ0, hE', ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
          exact h.symm
        calc C.hermitianForm.thetaShift (-l) F
            = (C.multiplier (-l) * C.multiplier l) • C.hermitianForm.thetaShift (-l) F := by
              rw [hχ_neg, one_smul]
          _ = C.multiplier (-l) • (C.multiplier l • C.hermitianForm.thetaShift (-l) F) :=
              mul_smul _ _ _
          _ = C.multiplier (-l) • F := by rw [hcomp] }
  have ha_S : a ∈ S := ⟨ha_mem, ha_law⟩
  have haτ_S : a * (τ : ℂ) ∈ S := ⟨haτ_mem, haτ_law⟩
  refine C.mem_sections_iff_twistedTranslate.mpr ⟨hF_diff, fun l hl ↦ ?_⟩
  obtain ⟨⟨m, n⟩, hmn⟩ := e.surjective ⟨l, hl⟩
  have hl_eq : l = m • (a * (τ : ℂ)) + n • a := by
    have hval := congrArg Subtype.val hmn
    dsimp only at hval
    rw [h_enum (m, n)] at hval
    rw [← hval]
    simp only [zsmul_eq_mul]
    ring
  rw [hl_eq]
  simpa only [pow_one] using (S.add_mem (S.zsmul_mem haτ_S m) (S.zsmul_mem ha_S n)).2

/-- If `F ∈ C.sections 1` and `F 0 ≠ 0`, then `C.θ z = F z / F 0` for all `z : ℂ`. -/
private lemma theta_eq_div_of_mem_sections_one {F : ℂ → ℂ} (hF : F ∈ C.sections 1) (hF0 : F 0 ≠ 0)
    (z : ℂ) : C.θ z = F z / F 0 := by
  have hθ_ne : C.θ ≠ 0 := Function.ne_iff.2 ⟨0, by simp [theta_zero]⟩
  have h_rank : Module.finrank ℂ (C.sections 1) = 1 := IsAppellHumbert.finrank_thetaSpace_nsmul
  have h_span : C.sections 1 = ℂ ∙ C.θ :=
    eq_span_singleton_of_mem_of_finrank_eq_one h_rank C.theta_mem hθ_ne
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • C.θ = F := Submodule.mem_span_singleton.1 (h_span.le hF)
  have hc_val : c = F 0 := by simpa [theta_zero] using congrFun hc 0
  have hz : F 0 * C.θ z = F z := by simpa [hc_val] using congrFun hc z
  exact eq_div_of_mul_eq hF0 (by rw [mul_comm, hz])

/-- The Gaussian prefactor `z ↦ cexp (π * (z / a) ^ 2 / (2 * τ.im)) * G (z / a)` transforms under
`C.twistedTranslate 1 a` and `C.twistedTranslate 1 (a * τ)` exactly as `G` transforms under
`w ↦ w + 1` and `w ↦ w + τ` (up to `cexp (π * I * (τ + 2 * w))`). -/
private lemma twistedTranslate_gaussian_mul {a : ℂ} (ha : a ≠ 0) {τ : ℍ}
    (h_area : C.area = ‖a‖ ^ 2 * τ.im) (G : ℂ → ℂ) (χ₁ χ₂ : ℂ)
    (hG₁ : ∀ w : ℂ, G (w + 1) = χ₁ * G w)
    (hG₂ : ∀ w : ℂ, G (w + τ) = χ₂ * cexp (-π * I * (τ + 2 * w)) * G w) :
    let F : ℂ → ℂ := fun z ↦ cexp (π * (z / a) ^ 2 / (2 * τ.im)) * G (z / a)
    C.twistedTranslate 1 a F = χ₁ • F ∧
    C.twistedTranslate 1 (a * τ) F = χ₂ • F := by
  intro F
  have hy_ne : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr τ.im_pos.ne'
  have ha_sq : (‖a‖ ^ 2 : ℂ) = a * conj a := by rw [Complex.mul_conj']
  have ha_conj_ne : conj a ≠ 0 := (map_ne_zero _).mpr ha
  constructor
  · funext z
    simp only [twistedTranslate, one_smul, thetaShift_apply, Pi.smul_apply, smul_eq_mul, F,
      hermitianForm_apply, h_area, ofReal_mul, ofReal_pow, ha_sq]
    rw [show (z + a) / a = z / a + 1 by field_simp, hG₁ (z / a)]
    rw [← mul_assoc (cexp _), ← Complex.exp_add, mul_left_comm (cexp _)]
    congr 2
    congr 1
    field_simp
    ring
  · funext z
    simp only [twistedTranslate, one_smul, thetaShift_apply, Pi.smul_apply, smul_eq_mul, F,
      hermitianForm_apply, h_area, ofReal_mul, ofReal_pow, ha_sq]
    rw [show (z + a * (τ : ℂ)) / a = z / a + (τ : ℂ) by field_simp, hG₂ (z / a)]
    have h_conj_τ : conj (τ : ℂ) = (τ : ℂ) - 2 * I * (τ.im : ℂ) := by
      have hsub : (τ : ℂ) - conj (τ : ℂ) = 2 * I * (τ.im : ℂ) := by
        rw [Complex.sub_conj, UpperHalfPlane.coe_im]
        push_cast
        ring
      linear_combination -hsub
    have h_rearrange :
        cexp (-(↑π / (a * conj a * ↑τ.im) * (a * ↑τ * conj (a * ↑τ)) / 2) +
            -(↑π / (a * conj a * ↑τ.im) * (z * conj (a * ↑τ)))) *
          (cexp (↑π * (z / a + ↑τ) ^ 2 / (2 * ↑τ.im)) *
            (χ₂ * cexp (-↑π * I * (↑τ + 2 * (z / a))) * G (z / a))) =
          χ₂ * (cexp (-(↑π / (a * conj a * ↑τ.im) * (a * ↑τ * conj (a * ↑τ)) / 2) +
            -(↑π / (a * conj a * ↑τ.im) * (z * conj (a * ↑τ))) +
            ↑π * (z / a + ↑τ) ^ 2 / (2 * ↑τ.im) + -↑π * I * (↑τ + 2 * (z / a))) * G (z / a)) := by
      simp only [Complex.exp_add]; ring
    rw [h_rearrange]
    congr 2
    congr 1
    rw [map_mul, h_conj_τ]
    field_simp
    ring

/-- Norm identity relating `C.twistedTranslate 1 (a * w) C.θ 0` to `exp (-π * w.im ^ 2 / τ.im) *
‖G w‖ / ‖G 0‖` whenever `C.θ z = exp (π * (z / a) ^ 2 / (2 * τ.im)) * G (z / a) / G 0`. -/
private lemma norm_twistedTranslate_of_theta_eq {a : ℂ} (ha : a ≠ 0) {τ : ℍ}
    (h_area : C.area = ‖a‖ ^ 2 * τ.im) {G : ℂ → ℂ}
    (hθ : ∀ z : ℂ, C.θ z = cexp (π * (z / a) ^ 2 / (2 * τ.im)) * G (z / a) / G 0) (u : ℂ) :
    ‖C.twistedTranslate 1 u C.θ 0‖ =
      Real.exp (-π * (u / a).im ^ 2 / τ.im) * ‖G (u / a)‖ / ‖G 0‖ := by
  set w : ℂ := u / a with hw_def
  have hu_norm : ‖u‖ ^ 2 = ‖a‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [hw_def, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]
  have h_re : (-(C.hermitianForm u u / 2)).re + (π * w ^ 2 / (2 * τ.im)).re =
      -π * w.im ^ 2 / τ.im := by
    have h1 : (-(C.hermitianForm u u / 2)).re = -π * ‖w‖ ^ 2 / (2 * τ.im) := by
      simp only [hermitianForm_apply, h_area, Complex.mul_conj', hu_norm, ← ofReal_pow,
        ← ofReal_mul, ← ofReal_div, Complex.neg_re, Complex.div_ofNat_re, ofReal_re]
      have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
      have hy : τ.im ≠ 0 := τ.im_pos.ne'
      field_simp
    have h2 : (π * w ^ 2 / (2 * (τ.im : ℂ))).re = π * (w.re ^ 2 - w.im ^ 2) / (2 * τ.im) := by
      have hw2 : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
      rw [show (π : ℂ) * w ^ 2 / (2 * (τ.im : ℂ)) = ((π / (2 * τ.im) : ℝ) : ℂ) * w ^ 2 by
        push_cast; ring, Complex.re_ofReal_mul, hw2]
      ring
    rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
    have hy : τ.im ≠ 0 := τ.im_pos.ne'
    field_simp
    ring
  simp only [twistedTranslate, one_smul, thetaShift_apply, map_zero, zero_add, neg_zero, add_zero,
    hθ u]
  rw [norm_mul, norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp, ← mul_div_assoc,
    ← mul_assoc, ← Real.exp_add, ← hw_def, h_re]

/-- **Core geometric bound (for any lattice with `√3 / 2 ≤ τ.im`):**
if `C.Λ = a (ℤ τ + ℤ)` with `C.area = ‖a‖ ^ 2 * τ.im` and `√3 / 2 ≤ τ.im`, then
`‖C.twistedTranslate 1 u C.θ 0‖ ≤ 5 * exp (π * τ.im / 4)` for every `u : ℂ`. -/
lemma norm_twistedTranslate_theta_zero_le_of_reduced {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ C.Λ}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) (ha : a ≠ 0)
    (h_area : C.area = ‖a‖ ^ 2 * τ.im) (hτ : √3 / 2 ≤ τ.im) (u : ℂ) :
    ‖C.twistedTranslate 1 u C.θ 0‖ ≤ 5 * Real.exp (π * τ.im / 4) := by
  have hy_pos : 0 < τ.im := τ.im_pos
  have ha_mem : a ∈ C.Λ := by
    have h := (e (0, 1)).property; rw [h_enum (0, 1)] at h; simpa using h
  have haτ_mem : a * (τ : ℂ) ∈ C.Λ := by
    have h := (e (1, 0)).property; rw [h_enum (1, 0)] at h; simpa using h
  -- Express `2 * C.t` in the lattice basis `a τ, a`.
  obtain ⟨⟨p, q⟩, hpq⟩ := e.surjective ⟨C.t + C.t, C.two_t_mem⟩
  have ht_eq : C.t = a * ((p : ℂ) / 2 * τ + (q : ℂ) / 2) := by
    have h := congrArg Subtype.val hpq
    rw [h_enum (p, q)] at h
    linear_combination -h / 2
  -- Criterion for `a * ((x : ℤ) / 2 * τ + (y : ℤ) / 2) ∈ C.Λ`: both `x` and `y` are even.
  have h_half_mem (x y : ℤ) :
      a * ((x : ℂ) / 2 * τ + (y : ℂ) / 2) ∈ C.Λ ↔ Even x ∧ Even y := by
    constructor
    · intro hmem
      obtain ⟨⟨m, n⟩, hmn⟩ := e.surjective ⟨_, hmem⟩
      have h1 : (m : ℂ) * (τ : ℂ) + (n : ℂ) = (x : ℂ) / 2 * (τ : ℂ) + (y : ℂ) / 2 := by
        have h := congrArg Subtype.val hmn
        rw [h_enum (m, n)] at h
        exact mul_left_cancel₀ ha h
      have him : (m : ℝ) * τ.im = (x : ℝ) / 2 * τ.im := by
        have := congrArg Complex.im h1
        simpa [Complex.add_im, Complex.mul_im, Complex.div_ofNat_im, Complex.div_ofNat_re,
          Complex.intCast_re, Complex.intCast_im] using this
      have hmx : (x : ℝ) = 2 * m := by
        have := mul_right_cancel₀ hy_pos.ne' him
        linarith
      have hx_int : x = m + m := by
        have : (x : ℝ) = ((m + m : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_injective this
      have hny : (y : ℝ) = 2 * n := by
        have hx_cast : (x : ℂ) / 2 = m := by
          rw [hx_int]; push_cast; ring
        rw [hx_cast] at h1
        have h2 : (n : ℂ) = (y : ℂ) / 2 := by linear_combination h1
        have hre := congrArg Complex.re h2
        simp only [Complex.div_ofNat_re, Complex.intCast_re] at hre
        linarith
      have hy_int : y = n + n := by
        have : (y : ℝ) = ((n + n : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_injective this
      exact ⟨⟨m, hx_int⟩, ⟨n, hy_int⟩⟩
    · rintro ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
      have h := (e (m, n)).property
      rw [h_enum (m, n)] at h
      convert h using 2
      push_cast
      ring
  have h_not_both_even : ¬ (Even p ∧ Even q) := by
    rw [← h_half_mem p q, ← ht_eq]
    exact C.t_notMem
  have hχ_a : C.multiplier a = if Even p ∧ Odd q then -1 else 1 := by
    rw [C.multiplier_eq_neg_sigmaSign ha_mem, sigmaSign]
    have hmem : (C.t + C.t + a) / 2 ∈ C.Λ ↔ Even p ∧ Odd q := by
      have heq : (C.t + C.t + a) / 2 = a * ((p : ℂ) / 2 * τ + ((q + 1 : ℤ) : ℂ) / 2) := by
        rw [ht_eq]; push_cast; ring
      rw [heq, h_half_mem p (q + 1), Int.even_add_one, Int.not_even_iff_odd]
    simp only [hmem]
    split_ifs <;> norm_num
  have hχ_aτ : C.multiplier (a * τ) = if Odd p ∧ Even q then -1 else 1 := by
    rw [C.multiplier_eq_neg_sigmaSign haτ_mem, sigmaSign]
    have hmem : (C.t + C.t + a * τ) / 2 ∈ C.Λ ↔ Odd p ∧ Even q := by
      have heq : (C.t + C.t + a * τ) / 2 = a * (((p + 1 : ℤ) : ℂ) / 2 * τ + (q : ℂ) / 2) := by
        rw [ht_eq]; push_cast; ring
      rw [heq, h_half_mem (p + 1) q, Int.even_add_one, Int.not_even_iff_odd]
    simp only [hmem]
    split_ifs <;> norm_num
  -- Helper to assemble the final quotient bound from any even theta function `G` matching `χ`.
  have finish (G : ℂ → ℂ) (hG_diff : Differentiable ℂ G)
      (hG₁ : ∀ w, G (w + 1) = C.multiplier a * G w)
      (hG₂ : ∀ w, G (w + τ) = C.multiplier (a * τ) * cexp (-π * I * (τ + 2 * w)) * G w)
      (hG_upper : Real.exp (-π * (u / a).im ^ 2 / τ.im) * ‖G (u / a)‖ ≤ 5 / 2)
      (hG_lower : (1 / 2) * Real.exp (-π * τ.im / 4) ≤ ‖G 0‖) :
      ‖C.twistedTranslate 1 u C.θ 0‖ ≤ 5 * Real.exp (π * τ.im / 4) := by
    let F : ℂ → ℂ := fun z ↦ cexp (π * (z / a) ^ 2 / (2 * τ.im)) * G (z / a)
    have hF_diff : Differentiable ℂ F := by
      refine Differentiable.mul ?_ (hG_diff.comp (differentiable_id.div_const a))
      fun_prop
    obtain ⟨hF₁, hF₂⟩ := C.twistedTranslate_gaussian_mul ha h_area G
      (C.multiplier a) (C.multiplier (a * τ)) hG₁ hG₂
    have hF_mem : F ∈ C.sections 1 :=
      C.mem_sections_one_of_generators h_enum hF_diff hF₁ hF₂
    have hG0_pos : 0 < ‖G 0‖ := lt_of_lt_of_le (by positivity) hG_lower
    have hF0_eq : F 0 = G 0 := by simp [F]
    have hF0_ne : F 0 ≠ 0 := by rw [hF0_eq]; exact norm_pos_iff.mp hG0_pos
    have hθ_eq (z : ℂ) : C.θ z = cexp (π * (z / a) ^ 2 / (2 * τ.im)) * G (z / a) / G 0 := by
      simpa [F, hF0_eq] using C.theta_eq_div_of_mem_sections_one hF_mem hF0_ne z
    rw [C.norm_twistedTranslate_of_theta_eq ha h_area hθ_eq u]
    calc Real.exp (-π * (u / a).im ^ 2 / τ.im) * ‖G (u / a)‖ / ‖G 0‖
        ≤ (5 / 2) / ((1 / 2) * Real.exp (-π * τ.im / 4)) :=
          div_le_div₀ (by norm_num) hG_upper (by positivity) hG_lower
      _ = 5 * Real.exp (π * τ.im / 4) := by
          rw [show -π * τ.im / 4 = -(π * τ.im / 4) by ring, Real.exp_neg]
          field_simp
  -- Split into the three nonzero parity cases of `(p, q) mod 2`.
  rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq
  · exact absurd ⟨hp, hq⟩ h_not_both_even
  · -- Case 1: `Even p ∧ Odd q` → `χ(a) = -1, χ(a τ) = 1` → `θ₂`
    have h1 : C.multiplier a = -1 := by simp [hχ_a, hp, hq]
    have h2 : C.multiplier (a * τ) = 1 := by
      simp [hχ_aτ, Int.not_odd_iff_even.mpr hp]
    let G : ℂ → ℂ := fun w ↦ cexp (π * I * w + π * I * τ / 4) * jacobiTheta₂ (w + τ / 2) τ
    refine finish G ?_ (fun w ↦ ?_) (fun w ↦ ?_) ?_ ?_
    · exact (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ cexp (π * I * w + π * I * τ / 4))).mul
        (fun w ↦ (differentiableAt_jacobiTheta₂_fst _ hy_pos).comp w (by fun_prop))
    · simp only [G, h1, neg_one_mul]
      rw [show w + 1 + (τ : ℂ) / 2 = (w + τ / 2) + 1 by ring, jacobiTheta₂_add_left]
      have hexp : cexp (↑π * I * (w + 1) + ↑π * I * ↑τ / 4) =
          -cexp (↑π * I * w + ↑π * I * ↑τ / 4) := by
        rw [show ↑π * I * (w + 1) + ↑π * I * ↑τ / 4 =
          ↑π * I + (↑π * I * w + ↑π * I * ↑τ / 4) by ring, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [hexp, neg_mul]
    · simp only [G, h2, one_mul]
      rw [show w + (τ : ℂ) + (τ : ℂ) / 2 = (w + (τ : ℂ) / 2) + (τ : ℂ) by ring,
        jacobiTheta₂_add_left', ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · set w : ℂ := u / a
      have h_mul_norm :
          Real.exp (-π * w.im ^ 2 / τ.im) * ‖G w‖ =
            Real.exp (-π * (w + (τ : ℂ) / 2).im ^ 2 / τ.im) * ‖jacobiTheta₂ (w + (τ : ℂ) / 2) τ‖ := by
        simp only [G, norm_mul, Complex.norm_exp, ← mul_assoc, ← Real.exp_add]
        congr 2
        have hre : (↑π * I * w + ↑π * I * (τ : ℂ) / 4).re = -π * w.im - π * τ.im / 4 := by
          simp [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re]
          ring
        have him : (w + (τ : ℂ) / 2).im = w.im + τ.im / 2 := by simp
        rw [hre, him]
        have hy : τ.im ≠ 0 := hy_pos.ne'
        field_simp
        ring
      rw [h_mul_norm]
      exact exp_mul_norm_jacobiTheta₂_le hτ (w + (τ : ℂ) / 2)
    · have h0 : G 0 = cexp (π * I * τ / 4) * jacobiTheta₂ ((τ : ℂ) / 2) τ := by simp [G]
      rw [h0]
      calc (1 / 2) * Real.exp (-π * τ.im / 4)
          ≤ Real.exp (-π * τ.im / 4) := by linarith [Real.exp_pos (-π * τ.im / 4)]
        _ ≤ ‖cexp (π * I * τ / 4) * jacobiTheta₂ ((τ : ℂ) / 2) τ‖ :=
            exp_neg_pi_mul_div_four_le_norm_thetaTwo_zero hτ
  · -- Case 2: `Odd p ∧ Even q` → `χ(a) = 1, χ(a τ) = -1` → `θ₄`
    have h1 : C.multiplier a = 1 := by
      simp [hχ_a, Int.not_even_iff_odd.mpr hp]
    have h2 : C.multiplier (a * τ) = -1 := by simp [hχ_aτ, hp, hq]
    let G : ℂ → ℂ := fun w ↦ jacobiTheta₂ (w + 1 / 2) τ
    refine finish G ?_ (fun w ↦ ?_) (fun w ↦ ?_) ?_ ?_
    · exact fun w ↦ (differentiableAt_jacobiTheta₂_fst _ hy_pos).comp w (by fun_prop)
    · simp only [G, h1, one_mul]
      rw [show w + 1 + 1 / 2 = (w + 1 / 2) + 1 by ring, jacobiTheta₂_add_left]
    · simp only [G, h2, neg_one_mul]
      rw [show w + (τ : ℂ) + 1 / 2 = (w + 1 / 2) + (τ : ℂ) by ring, jacobiTheta₂_add_left']
      have hexp : cexp (-↑π * I * (↑τ + 2 * (w + 1 / 2))) =
          -cexp (-↑π * I * (↑τ + 2 * w)) := by
        rw [show -↑π * I * (↑τ + 2 * (w + 1 / 2)) =
          -(↑π * I) + (-↑π * I * (↑τ + 2 * w)) by ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
        ring
      rw [hexp, neg_mul]
    · have him : ((u / a) + 1 / 2 : ℂ).im = (u / a).im := by simp
      simpa only [G, him] using exp_mul_norm_jacobiTheta₂_le hτ (u / a + 1 / 2)
    · have h0 : G 0 = jacobiTheta₂ (1 / 2) τ := by simp [G]
      rw [h0]
      have h_le1 : Real.exp (-π * τ.im / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_pos Real.pi_pos hy_pos; linarith)
      calc (1 / 2) * Real.exp (-π * τ.im / 4) ≤ 1 / 2 := by linarith
        _ ≤ ‖jacobiTheta₂ (1 / 2) τ‖ :=
            one_half_le_norm_jacobiTheta₂_of_im_eq_zero hτ (by simp)
  · -- Case 3: `Odd p ∧ Odd q` → `χ(a) = 1, χ(a τ) = 1` → `θ₃`
    have h1 : C.multiplier a = 1 := by simp [hχ_a, Int.not_even_iff_odd.mpr hp]
    have h2 : C.multiplier (a * τ) = 1 := by simp [hχ_aτ, Int.not_even_iff_odd.mpr hq]
    let G : ℂ → ℂ := fun w ↦ jacobiTheta₂ w τ
    refine finish G ?_ (fun w ↦ ?_) (fun w ↦ ?_) ?_ ?_
    · exact fun w ↦ differentiableAt_jacobiTheta₂_fst w hy_pos
    · simp only [G, h1, one_mul, jacobiTheta₂_add_left]
    · simp only [G, h2, one_mul, jacobiTheta₂_add_left']
    · exact exp_mul_norm_jacobiTheta₂_le hτ (u / a)
    · have h_le1 : Real.exp (-π * τ.im / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_pos Real.pi_pos hy_pos; linarith)
      calc (1 / 2) * Real.exp (-π * τ.im / 4) ≤ 1 / 2 := by linarith
        _ ≤ ‖jacobiTheta₂ 0 τ‖ :=
            one_half_le_norm_jacobiTheta₂_of_im_eq_zero hτ (by simp)

end IdentifyTheta

/-! ## Section 4: Public torsion bounds and `vacuumBoundConst` API -/

section PublicBounds

variable {d : ℕ} [PrimeSevenModEight d]

/-- Explicit natural-number log-space constant for normalized elliptic torsion values of `ℚ(√-d)`:
`vacuumBoundConst d = 3 + Nat.sqrt d`. Directly consumable by
`New/Derivatives/Vacuum/GeneralIntegralVacuum.lean` without `Classical.choose`. -/
def vacuumBoundConst (d : ℕ) : ℕ := 3 + Nat.sqrt d

/-- Explicit `O(1 + √d)` upper bound on `vacuumBoundConst d` for every prime `d ≡ 7 (mod 8)`:
`(vacuumBoundConst d : ℝ) ≤ 2 * (1 + √d)`. -/
theorem vacuumBoundConst_le (d : ℕ) [PrimeSevenModEight d] :
    (vacuumBoundConst d : ℝ) ≤ 2 * (1 + √d) := by
  have hd_ge : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := Nat.succ_le_of_lt (NeZero.pos d)
    exact_mod_cast this
  have h1_le_sqrt : (1 : ℝ) ≤ √d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hd_ge
  have h_nat_sqrt : (Nat.sqrt d : ℝ) ≤ √d := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hsq : d.sqrt ^ 2 ≤ d := by simpa only [sq] using Nat.sqrt_le d
    exact_mod_cast hsq
  simp only [vacuumBoundConst, Nat.cast_add, Nat.cast_ofNat]
  linarith

/-- Sharp explicit bound: for any prime `d ≡ 7 (mod 8)`, any CM lattice
`C : CMLattice d`, and any `u : ℂ`, `‖C.twistedTranslate 1 u C.θ 0‖ ≤ 5 * exp (π * √d / 8)`. -/
theorem norm_twistedTranslate_theta_zero_le_five_mul_exp (C : CMLattice d) (u : ℂ) :
    ‖C.twistedTranslate 1 u C.θ 0‖ ≤ 5 * Real.exp (π * √d / 8) := by
  obtain ⟨a, τ, e, h_enum, ha, h_area, -, h_low, h_high⟩ := C.exists_reduced_lattice_eq_mul_tau
  calc ‖C.twistedTranslate 1 u C.θ 0‖
      ≤ 5 * Real.exp (π * τ.im / 4) :=
        C.norm_twistedTranslate_theta_zero_le_of_reduced h_enum ha h_area h_low u
    _ ≤ 5 * Real.exp (π * (√d / 2) / 4) := by
        gcongr
    _ = 5 * Real.exp (π * √d / 8) := by ring_nf

/-- Explicit `ℕ`-exponent bound: for any prime `d ≡ 7 (mod 8)`, any CM lattice `C : CMLattice d`,
and any `u : ℂ`, `‖C.twistedTranslate 1 u C.θ 0‖ ≤ exp (vacuumBoundConst d)`. -/
theorem norm_twistedTranslate_theta_zero_le_exp_vacuumBoundConst (C : CMLattice d) (u : ℂ) :
    ‖C.twistedTranslate 1 u C.θ 0‖ ≤ Real.exp (vacuumBoundConst d) := by
  have hsqrt_le : √d ≤ (Nat.sqrt d : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hlt : d < (Nat.sqrt d + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt d
    exact_mod_cast hlt.le
  have hpi_le : π * √d / 8 ≤ √d := by
    have hpi : π < 4 := Real.pi_lt_four
    nlinarith [Real.sqrt_nonneg (d : ℝ)]
  calc ‖C.twistedTranslate 1 u C.θ 0‖
      ≤ 5 * Real.exp (π * √d / 8) := C.norm_twistedTranslate_theta_zero_le_five_mul_exp u
    _ ≤ Real.exp 2 * Real.exp (π * √d / 8) :=
        mul_le_mul_of_nonneg_right five_le_exp_two (Real.exp_pos _).le
    _ = Real.exp (2 + π * √d / 8) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (vacuumBoundConst d) := by
        apply Real.exp_le_exp.mpr
        simp only [vacuumBoundConst, Nat.cast_add, Nat.cast_ofNat]
        linarith

/-- **Explicit replacement for `Lib.CM.FiniteLattices.exists_norm_twistedTranslate_theta_le`:**
for any prime `d ≡ 7 (mod 8)`, any CM lattice `C : CMLattice d`, and any
`u : ℂ`, `‖C.twistedTranslate 1 u C.θ 0‖ ≤ exp (2 * (1 + √d))`. -/
theorem norm_twistedTranslate_theta_zero_le (C : CMLattice d) (u : ℂ) :
    ‖C.twistedTranslate 1 u C.θ 0‖ ≤ Real.exp (2 * (1 + √d)) :=
  (C.norm_twistedTranslate_theta_zero_le_exp_vacuumBoundConst u).trans
    (Real.exp_le_exp.mpr (vacuumBoundConst_le d))

/-- Equivalent `torsionValue` form of `norm_twistedTranslate_theta_zero_le`:
`‖C.torsionValue 1 C.θ u‖ ≤ exp (2 * (1 + √d))`. -/
theorem norm_torsionValue_theta_le (C : CMLattice d) (u : ℂ) :
    ‖C.torsionValue 1 C.θ u‖ ≤ Real.exp (2 * (1 + √d)) :=
  C.norm_twistedTranslate_theta_zero_le u

/-- **Torsion bound (`Gal(ℂ / ℚ(√-d))` conjugates, `ℕ`-exponent form):**
if `C.latticeModule = Ω₀ 𝓞_K`, then for every `σ ∈ Gal(ℂ / ℚ(√-d))` and every `x ∈ ℚ(√-d)`,
`‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ exp (vacuumBoundConst d)`. -/
theorem norm_gal_twistedTranslate_theta_zero_le_exp_vacuumBoundConst (C : CMLattice d) {Ω₀ : ℂˣ}
    (h₀ : C.latticeModule = QuadField.scaledIdeal d (Ω₀, 1))
    (σ : Gal(ℂ/QuadField d)) (x : QuadField d) :
    ‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ Real.exp (vacuumBoundConst d) := by
  obtain ⟨Ω, β, -, -, hβ⟩ := C.complex_multiplication_theta σ h₀
  obtain ⟨U, hU, h_translate⟩ := hβ x
  obtain ⟨x', hx'⟩ := denseRange_algebraMap_finAdele.mem_nhds hU
  have h_value : σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0) =
      (C.galConjugate σ).twistedTranslate 1 (x' * Ω) (C.galConjugate σ).θ 0 := by
    simpa using congrArg PowerSeries.constantCoeff (h_translate x' hx')
  rw [h_value]
  exact (C.galConjugate σ).norm_twistedTranslate_theta_zero_le_exp_vacuumBoundConst _

/-- **Torsion bound (`Gal(ℂ / ℚ(√-d))` conjugates):**
`‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ exp (2 * (1 + √d))`. -/
theorem norm_gal_twistedTranslate_theta_zero_le (C : CMLattice d) {Ω₀ : ℂˣ}
    (h₀ : C.latticeModule = QuadField.scaledIdeal d (Ω₀, 1))
    (σ : Gal(ℂ/QuadField d)) (x : QuadField d) :
    ‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ Real.exp (2 * (1 + √d)) :=
  (C.norm_gal_twistedTranslate_theta_zero_le_exp_vacuumBoundConst h₀ σ x).trans
    (Real.exp_le_exp.mpr (vacuumBoundConst_le d))

/-- Every ring automorphism of `ℂ` has the same absolute values as an automorphism fixing
`QuadField d = ℚ(√-d)`. -/
private lemma exists_gal_norm_eq (σ : ℂ ≃+* ℂ) :
    ∃ σ' : Gal(ℂ/QuadField d), ∀ z : ℂ, ‖σ z‖ = ‖σ' z‖ := by
  let φ : QuadField d →+* ℂ := RingHom.domRestrict (σ : ℂ →+* ℂ) (QuadField d)
  obtain h_fix | h_conj :
      φ = (QuadField d).subtype ∨ NumberField.ComplexEmbedding.conjugate φ = (QuadField d).subtype :=
    NumberField.InfinitePlace.mk_eq_iff.1 (Subsingleton.elim _ _)
  · exact ⟨AlgEquiv.ofRingEquiv (f := σ) (RingHom.congr_fun h_fix), fun _ ↦ rfl⟩
  · exact ⟨AlgEquiv.ofRingEquiv (f := σ.trans starRingAut) (RingHom.congr_fun h_conj),
      fun z ↦ (norm_star (σ z)).symm⟩

/-- **Torsion bound (arbitrary complex embeddings `σ : ℂ ≃+* ℂ`, `ℕ`-exponent form):**
`‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ exp (vacuumBoundConst d)`. -/
theorem norm_ringEquiv_twistedTranslate_theta_zero_le_exp_vacuumBoundConst (C : CMLattice d)
    {Ω₀ : ℂˣ} (h₀ : C.latticeModule = QuadField.scaledIdeal d (Ω₀, 1))
    (σ : ℂ ≃+* ℂ) (x : QuadField d) :
    ‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ Real.exp (vacuumBoundConst d) := by
  obtain ⟨σ', hσ'⟩ := exists_gal_norm_eq (d := d) σ
  rw [hσ']
  exact C.norm_gal_twistedTranslate_theta_zero_le_exp_vacuumBoundConst h₀ σ' x

/-- **Torsion bound (arbitrary complex embeddings `σ : ℂ ≃+* ℂ`):**
`‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ exp (2 * (1 + √d))`. -/
theorem norm_ringEquiv_twistedTranslate_theta_zero_le (C : CMLattice d) {Ω₀ : ℂˣ}
    (h₀ : C.latticeModule = QuadField.scaledIdeal d (Ω₀, 1))
    (σ : ℂ ≃+* ℂ) (x : QuadField d) :
    ‖σ (C.twistedTranslate 1 (x * Ω₀) C.θ 0)‖ ≤ Real.exp (2 * (1 + √d)) :=
  (C.norm_ringEquiv_twistedTranslate_theta_zero_le_exp_vacuumBoundConst h₀ σ x).trans
    (Real.exp_le_exp.mpr (vacuumBoundConst_le d))

/-- Ready-made product bound for `IntegralVacuum.lean`: a weighted product of conjugate normalized
elliptic torsion values has modulus at most `exp (vacuumBoundConst d * ∑ i, e i)`. -/
theorem norm_prod_gal_twistedTranslate_theta_zero_le {ι : Type*} (s : Finset ι)
    (C : CMLattice d) {Ω₀ : ℂˣ} (h₀ : C.latticeModule = QuadField.scaledIdeal d (Ω₀, 1))
    (σ : Gal(ℂ/QuadField d)) (x : ι → QuadField d) (e : ι → ℕ) :
    ‖∏ i ∈ s, σ (C.twistedTranslate 1 (x i * Ω₀) C.θ 0) ^ e i‖ ≤
      Real.exp ((vacuumBoundConst d : ℝ) * (∑ i ∈ s, e i : ℕ)) := by
  rw [norm_prod]
  calc ∏ i ∈ s, ‖σ (C.twistedTranslate 1 (x i * Ω₀) C.θ 0) ^ e i‖
      = ∏ i ∈ s, ‖σ (C.twistedTranslate 1 (x i * Ω₀) C.θ 0)‖ ^ e i := by
        refine Finset.prod_congr rfl fun i _ ↦ norm_pow _ _
    _ ≤ ∏ i ∈ s, Real.exp (vacuumBoundConst d) ^ e i := by
        gcongr with i
        exact C.norm_gal_twistedTranslate_theta_zero_le_exp_vacuumBoundConst h₀ σ (x i)
    _ = Real.exp (vacuumBoundConst d) ^ (∑ i ∈ s, e i) := Finset.prod_pow_eq_pow_sum s _ _
    _ = Real.exp ((vacuumBoundConst d : ℝ) * (∑ i ∈ s, e i : ℕ)) := by
        rw [← Real.exp_natCast_mul, mul_comm]

/-- Explicit `ℕ` vacuum bound constant for a tight-frame rank-one vacuum of parameters
`(baseFrameBound, degM'', sumFrameMult)` over `ℚ(√-d)`, directly replacing the `.choose` in
`IntegralVacuum.lean`. -/
def frameVacuumBoundConst (d baseFrameBound degM'' sumFrameMult : ℕ) : ℕ :=
  2 * baseFrameBound * degM'' + vacuumBoundConst d * baseFrameBound * sumFrameMult

/-- Explicit `O(1 + √d)` upper bound on `frameVacuumBoundConst` for every prime `d ≡ 7 (mod 8)`. -/
theorem frameVacuumBoundConst_le (d : ℕ) [PrimeSevenModEight d]
    (baseFrameBound degM'' sumFrameMult : ℕ) :
    (frameVacuumBoundConst d baseFrameBound degM'' sumFrameMult : ℝ) ≤
      2 * (baseFrameBound : ℝ) * degM'' +
        2 * (1 + √d) * (baseFrameBound : ℝ) * sumFrameMult := by
  have hv := vacuumBoundConst_le d
  have hnonneg : 0 ≤ (baseFrameBound : ℝ) * sumFrameMult := by positivity
  simp only [frameVacuumBoundConst, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

end PublicBounds

/-! ## Section 5: Explicit `d`-independent `p`-adic bounds for `TorsionValues` -/

section PadicExplicitBounds

variable {d : ℕ} [PrimeSevenModEight d] {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Explicit `d`-independent version of `Lib.CM.Integrality.TorsionValues`'s
`exists_norm_le_mul_naiveHeight_pow`: any finite linear combination of degree-`m` monomial sections
`∑ x ∈ s, c x • C.monomialSection x` is bounded `p`-adically by `(sup_{x ∈ s} ‖ιₚ (c x)‖) * h ^ m`,
independent of `d`. -/
theorem norm_sum_smul_monomialSection_le (C : CMLattice d) {m : ℕ} {s : Finset (ℕ × ℕ × ℕ)}
    (hs : ∀ x ∈ s, monomialDeg x = m) (c : ℕ × ℕ × ℕ → ℂ) (w : ℂ) :
    ‖ιₚ ((∑ x ∈ s, c x • C.monomialSection x) w)‖ ≤
      ((s.sup fun x ↦ ‖ιₚ (c x)‖₊ : NNReal) : ℝ) * C.naiveHeight w ^ m := by
  classical
  have h_eval : (∑ x ∈ s, c x • C.monomialSection x) w =
      ∑ x ∈ s, c x * C.monomialSection x w := by
    simp [Finset.sum_apply]
  rw [h_eval, map_sum]
  set B : ℝ := ((s.sup fun x ↦ ‖ιₚ (c x)‖₊ : NNReal) : ℝ) * C.naiveHeight w ^ m
  have hB_nonneg : 0 ≤ B := mul_nonneg (NNReal.coe_nonneg _) (pow_pos (C.naiveHeight_pos w) m).le
  have h_term (x : ℕ × ℕ × ℕ) (hx : x ∈ s) : ‖ιₚ (c x * C.monomialSection x w)‖ ≤ B := by
    rw [map_mul, norm_mul]
    have hc : ‖ιₚ (c x)‖ ≤ ((s.sup fun y ↦ ‖ιₚ (c y)‖₊ : NNReal) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun y ↦ ‖ιₚ (c y)‖₊) hx
    have hm : ‖ιₚ (C.monomialSection x w)‖ ≤ C.naiveHeight w ^ m := by
      simpa only [hs x hx] using C.norm_monomialSection_le x w
    exact mul_le_mul hc hm (norm_nonneg _) (NNReal.coe_nonneg _)
  -- Ultrametric triangle inequality over the finite sum `s`.
  suffices ∀ t : Finset (ℕ × ℕ × ℕ), (∀ x ∈ t, ‖ιₚ (c x * C.monomialSection x w)‖ ≤ B) →
      ‖∑ x ∈ t, ιₚ (c x * C.monomialSection x w)‖ ≤ B from this s h_term
  intro t
  induction t using Finset.induction_on with
  | empty => intro _; simp [hB_nonneg]
  | insert a t hat ih =>
    intro ht
    rw [Finset.sum_insert hat]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (ht a (Finset.mem_insert_self a t))
        (ih fun x hx ↦ ht x (Finset.mem_insert_of_mem hx)))

/-- Explicit `d`-independent version of `Lib.CM.Integrality.TorsionValues`'s
`exists_norm_le_of_pow_mem_sections`: if `g ^ e` (`e ≠ 0`) equals a finite linear combination of
degree-`e * m` monomial sections, then `‖ιₚ (g w)‖ ≤ max 1 (sup ‖ιₚ (c x)‖) * h ^ m`, independent
of `d`. -/
theorem norm_le_of_pow_eq_sum_smul_monomialSection (C : CMLattice d) {e m : ℕ} (he : e ≠ 0)
    {g : ℂ → ℂ} {s : Finset (ℕ × ℕ × ℕ)} (hs : ∀ x ∈ s, monomialDeg x = e * m)
    (c : ℕ × ℕ × ℕ → ℂ) (hg : g ^ e = ∑ x ∈ s, c x • C.monomialSection x) (w : ℂ) :
    ‖ιₚ (g w)‖ ≤ max 1 ((s.sup fun x ↦ ‖ιₚ (c x)‖₊ : NNReal) : ℝ) * C.naiveHeight w ^ m := by
  set K : ℝ := ((s.sup fun x ↦ ‖ιₚ (c x)‖₊ : NNReal) : ℝ)
  have h_pos : 0 < C.naiveHeight (p := p) w := C.naiveHeight_pos w
  have h_pow : ‖ιₚ (g w)‖ ^ e ≤ (max 1 K * C.naiveHeight w ^ m) ^ e := calc
    ‖ιₚ (g w)‖ ^ e = ‖ιₚ ((g ^ e) w)‖ := by rw [Pi.pow_apply, map_pow, norm_pow]
    _ ≤ K * C.naiveHeight w ^ (e * m) := by
        rw [hg]
        exact C.norm_sum_smul_monomialSection_le hs c w
    _ ≤ max 1 K ^ e * C.naiveHeight w ^ (e * m) := by
        gcongr
        exact (le_max_right 1 K).trans (le_self_pow₀ (le_max_left 1 K) he)
    _ = (max 1 K * C.naiveHeight w ^ m) ^ e := by rw [mul_pow, ← pow_mul, mul_comm e m]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) he).1 h_pow

/-- Explicit `d`-independent `p`-adic integrality of `C.θ` at every torsion point:
`‖ιₚ (C.torsionValue 1 C.θ u)‖ ≤ 1`. -/
theorem norm_torsionValue_theta_padic_le_one (C : CMLattice d) {u : ℂ} (hu : C.IsTorsion u) :
    ‖ιₚ (C.torsionValue 1 C.θ u)‖ ≤ 1 := by
  have h := C.hasIntegralValues_monomialSection (p := p) (1, 0, 0) u hu
  simpa [monomialSection, monomialDeg] using h

end PadicExplicitBounds

end CMLattice

end New
