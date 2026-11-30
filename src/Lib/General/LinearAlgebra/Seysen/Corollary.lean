module

public import Lib.General.LinearAlgebra.Seysen.Theorem

/-!
# Corollaries of Seysen (1993) Theorem 7

We package two standard consequences of `seysen_theorem`:

1. `seysen_upper_of_lower_bounds`: positive lower bounds on the shortest nonzero vectors of `L`
   and `ZLattice.dual L` yield explicit upper bounds on the individual basis norms
   `‖(z i : E)‖` and `‖(zDual i : E)‖`.
2. `seysen_dual_expansion` and `seysen_hermitian_skewAdjoint`: for a polarized lattice of rank
   `2f = finrank ℝ E` equipped with a skew-adjoint operator `J : E →ₗ[ℝ] E` satisfying `J² = -d • id`
   (representing multiplication by `√(-d)` in a CM extension over `ℚ(√(-d))`), any vector `x : E`
   expands cleanly in `(z i, J (z i))` and the basis vectors satisfy
   `‖z i‖ ≤ √(d / 2) * seysenBound n` and `‖zDual i‖ ≤ (√2)⁻¹ * seysenBound n`.
-/

@[expose] public section

open Finset Module Submodule
open scoped RealInnerProductSpace

universe u

namespace Lib.Seysen

/-- **Dual-coordinate expansion** in a dual pair of `ℤ`-bases `(z, zDual)` of a full discrete
`ℤ`-lattice `L`. -/
theorem seysen_dual_expansion (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (z : Basis (Fin (Module.finrank ℝ E)) ℤ L)
    (zDual : Basis (Fin (Module.finrank ℝ E)) ℤ (ZLattice.dual L))
    (hpair : ∀ i j : Fin (Module.finrank ℝ E),
      ⟪(z i : E), (zDual j : E)⟫ = if i = j then 1 else 0)
    (x : E) :
    x = ∑ i : Fin (Module.finrank ℝ E), ⟪x, (zDual i : E)⟫ • (z i : E) := by
  let zℝ : Basis (Fin (Module.finrank ℝ E)) ℝ E := z.ofZLatticeBasis ℝ L
  have hx_repr : x = ∑ j : Fin (Module.finrank ℝ E), zℝ.repr x j • (z j : E) := by
    conv_lhs => rw [← zℝ.sum_repr x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← z.ofZLatticeBasis_apply ℝ L j]
  have hcoeff : ∀ i : Fin (Module.finrank ℝ E),
      ⟪x, (zDual i : E)⟫ = zℝ.repr x i := fun i => by
    conv_lhs => rw [hx_repr]
    rw [sum_inner]
    simp only [inner_smul_left, conj_trivial]
    rw [Finset.sum_eq_single i (fun j _ hji => by
      rw [hpair j i]
      simp [hji])
      (fun hi => absurd (Finset.mem_univ i) hi)]
    rw [hpair i i]
    simp
  conv_lhs => rw [hx_repr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcoeff i]

/-- **Norm bounds from nonzero lower bounds**: if nonzero vectors in `L` and `ZLattice.dual L`
have Euclidean norms at least `cL > 0` and `cDual > 0` respectively, Seysen's theorem produces
dual `ℤ`-bases `(z, zDual)` whose individual basis vectors satisfy `‖z i‖ ≤ seysenBound n / cDual`
and `‖zDual i‖ ≤ seysenBound n / cL`. -/
theorem seysen_upper_of_lower_bounds (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < Module.finrank ℝ E)
    {cL cDual : ℝ} (hcL : 0 < cL) (hcDual : 0 < cDual)
    (hL_lb : ∀ x : E, x ∈ L → x ≠ 0 → cL ≤ ‖x‖)
    (hDual_lb : ∀ y : E, y ∈ ZLattice.dual L → y ≠ 0 → cDual ≤ ‖y‖) :
    let n := Module.finrank ℝ E
    ∃ (z : Basis (Fin n) ℤ L) (zDual : Basis (Fin n) ℤ (ZLattice.dual L)),
      (∀ i j : Fin n, ⟪(z i : E), (zDual j : E)⟫ = if i = j then 1 else 0) ∧
      (∀ i : Fin n, ‖(z i : E)‖ ≤ seysenBound n / cDual) ∧
      ∀ i : Fin n, ‖(zDual i : E)‖ ≤ seysenBound n / cL := by
  intro n
  obtain ⟨z, zDual, hpair, hprod⟩ := seysen_theorem E L hn
  refine ⟨z, zDual, hpair, fun i => ?_, fun i => ?_⟩
  · have hzDual_ne : (zDual i : E) ≠ 0 := fun h =>
      zDual.ne_zero i (Subtype.ext h)
    have hlow : cDual ≤ ‖(zDual i : E)‖ := hDual_lb _ (zDual i).2 hzDual_ne
    calc
      ‖(z i : E)‖ = (‖(z i : E)‖ * cDual) / cDual := by
          rw [mul_div_cancel_right₀ _ hcDual.ne']
      _ ≤ (‖(z i : E)‖ * ‖(zDual i : E)‖) / cDual := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlow (norm_nonneg _)) hcDual.le
      _ ≤ seysenBound n / cDual :=
          div_le_div_of_nonneg_right (hprod i) hcDual.le
  · have hz_ne : (z i : E) ≠ 0 := fun h => z.ne_zero i (Subtype.ext h)
    have hlow : cL ≤ ‖(z i : E)‖ := hL_lb _ (z i).2 hz_ne
    calc
      ‖(zDual i : E)‖ = (cL * ‖(zDual i : E)‖) / cL := by
          rw [mul_div_cancel_left₀ _ hcL.ne']
      _ ≤ (‖(z i : E)‖ * ‖(zDual i : E)‖) / cL := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)) hcL.le
      _ ≤ seysenBound n / cL :=
          div_le_div_of_nonneg_right (hprod i) hcL.le

/-- **Hermitian / skew-adjoint lattice reduction (Proposition 8.3 helper).**
Model multiplication by `√(-d)` (`d > 0`) as a skew-adjoint `ℝ`-linear map `J : E →ₗ[ℝ] E`
satisfying `J (J x) = (-d) • x` and `⟪J x, y⟫ = -⟪x, J y⟫`. Given the CM trace-form lower bounds
`‖x‖ ≥ √2` on `L \ {0}` and `‖y‖ ≥ √(2 / d)` on `(ZLattice.dual L) \ {0}`, Seysen's theorem yields
dual `ℤ`-bases `(z, zDual)` satisfying:
- `‖z i‖ ≤ √(d / 2) * seysenBound n ≤ √d * seysenBound n`,
- `‖zDual i‖ ≤ (√2)⁻¹ * seysenBound n ≤ seysenBound n`,
- the `ℚ(√(-d))`-linear resolution
  `x = ∑ i, (((1 / 2) * ⟪x, zDual i⟫) • z i + ((1 / (2 * d)) * ⟪x, J (zDual i)⟫) • J (z i))`. -/
theorem seysen_hermitian_skewAdjoint (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < Module.finrank ℝ E)
    {d : ℝ} (hd : 0 < d) (J : E →ₗ[ℝ] E)
    (hJ_sq : ∀ x : E, J (J x) = (-d) • x)
    (hJ_skew : ∀ x y : E, ⟪J x, y⟫ = -⟪x, J y⟫)
    (hL_lb : ∀ x : E, x ∈ L → x ≠ 0 → Real.sqrt 2 ≤ ‖x‖)
    (hDual_lb : ∀ y : E, y ∈ ZLattice.dual L → y ≠ 0 → Real.sqrt (2 / d) ≤ ‖y‖) :
    let n := Module.finrank ℝ E
    ∃ (z : Basis (Fin n) ℤ L) (zDual : Basis (Fin n) ℤ (ZLattice.dual L)),
      (∀ i j : Fin n, ⟪(z i : E), (zDual j : E)⟫ = if i = j then 1 else 0) ∧
      (∀ i : Fin n, ‖(z i : E)‖ ≤ Real.sqrt (d / 2) * seysenBound n) ∧
      (∀ i : Fin n, ‖(zDual i : E)‖ ≤ (Real.sqrt 2)⁻¹ * seysenBound n) ∧
      (∀ i : Fin n, ‖(z i : E)‖ ≤ Real.sqrt d * seysenBound n ∧ ‖(zDual i : E)‖ ≤ seysenBound n) ∧
      (∀ x : E, x = ∑ i : Fin (Module.finrank ℝ E),
        (((1 / 2 : ℝ) * ⟪x, (zDual i : E)⟫) • (z i : E) +
          ((1 / (2 * d)) * ⟪x, J (zDual i : E)⟫) • J (z i : E))) := by
  intro n
  have hcL : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hcDual : 0 < Real.sqrt (2 / d) := Real.sqrt_pos.2 (div_pos (by norm_num) hd)
  obtain ⟨z, zDual, hpair, hz_ub, hzDual_ub⟩ :=
    seysen_upper_of_lower_bounds E L hn hcL hcDual hL_lb hDual_lb
  have hz_ub' : ∀ i : Fin n, ‖(z i : E)‖ ≤ Real.sqrt (d / 2) * seysenBound n := fun i => by
    calc
      ‖(z i : E)‖ ≤ seysenBound n / Real.sqrt (2 / d) := hz_ub i
      _ = (Real.sqrt (2 / d))⁻¹ * seysenBound n := by rw [div_eq_inv_mul]
      _ = Real.sqrt (d / 2) * seysenBound n := by
          rw [← Real.sqrt_inv, inv_div]
  have hzDual_ub' : ∀ i : Fin n, ‖(zDual i : E)‖ ≤ (Real.sqrt 2)⁻¹ * seysenBound n := fun i => by
    simpa [div_eq_inv_mul] using hzDual_ub i
  refine ⟨z, zDual, hpair, hz_ub', hzDual_ub', fun i => ⟨?_, ?_⟩, fun x => ?_⟩
  · have hsqrt_le : Real.sqrt (d / 2) ≤ Real.sqrt d :=
      Real.sqrt_le_sqrt (by linarith)
    exact (hz_ub' i).trans (mul_le_mul_of_nonneg_right hsqrt_le (seysenBound_pos n).le)
  · have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
    have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt2_ge
    calc
      ‖(zDual i : E)‖ ≤ (Real.sqrt 2)⁻¹ * seysenBound n := hzDual_ub' i
      _ ≤ 1 * seysenBound n := mul_le_mul_of_nonneg_right hinv_le (seysenBound_pos n).le
      _ = seysenBound n := one_mul _
  · have hx := seysen_dual_expansion E L z zDual hpair x
    have hJx := seysen_dual_expansion E L z zDual hpair (J x)
    have hJ2x : (-d) • x = ∑ i : Fin n, (-⟪x, J (zDual i : E)⟫) • J (z i : E) := by
      calc
        (-d) • x = J (J x) := (hJ_sq x).symm
        _ = J (∑ i : Fin n, ⟪J x, (zDual i : E)⟫ • (z i : E)) := by rw [← hJx]
        _ = ∑ i : Fin n, ⟪J x, (zDual i : E)⟫ • J (z i : E) := by simp only [map_sum, map_smul]
        _ = ∑ i : Fin n, (-⟪x, J (zDual i : E)⟫) • J (z i : E) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hJ_skew x (zDual i : E)]
    have hx_J : x = ∑ i : Fin n, ((1 / d) * ⟪x, J (zDual i : E)⟫) • J (z i : E) := by
      have hscaled : x = (-1 / d) • ((-d) • x) := by
        rw [smul_smul]
        have hmul : (-1 / d) * (-d) = 1 := by
          field_simp [hd.ne']
        rw [hmul, one_smul]
      conv_lhs => rw [hscaled, hJ2x, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      field_simp [hd.ne']
    have hhalf : x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x := by
      rw [← add_smul]
      norm_num
    conv_lhs => rw [hhalf]
    conv_lhs =>
      arg 1
      rw [hx, Finset.smul_sum]
    conv_lhs =>
      arg 2
      rw [hx_J, Finset.smul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul]
    congr 2
    ring

end Lib.Seysen
