module

public import Lib.General.LinearAlgebra.Seysen.KZBasis
public import TauCeti.Algebra.Module.ZLattice.Dual
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Seysen (1993) Theorem 7: simultaneous primal–dual lattice reduction

Given a full discrete `ℤ`-lattice `L` in a positive-dimensional real inner product space `E` of
dimension `n ≥ 1`, we combine the Korkine–Zolotarev basis construction (`exists_kz_basis`), the
Schnorr–Seysen Gram–Schmidt ratio bound (`kz_gramSchmidt_ratio_bound`), and the balanced halving
reduction for upper-triangular matrices (`exists_unitUpperTriangular_seysen_bound`) to produce dual
`ℤ`-bases `z` of `L` and `zDual` of `ZLattice.dual L` satisfying

`‖(z i : E)‖ * ‖(zDual i : E)‖ ≤ exp (6 * (log (2 * n)) ^ 2)` for all `i : Fin n`.

This formalizes Theorem 7 of Seysen (1993), *Combinatorica* 13, 363–376.
-/

@[expose] public section

open Finset Matrix Module Submodule
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

universe u

namespace Lib.Seysen

/-- Explicit Seysen (1993) Theorem 7 dual-orthogonality defect bound `exp (6 * (log (2 * n)) ^ 2)`. -/
noncomputable def seysenBound (n : ℕ) : ℝ :=
  Real.exp (6 * (Real.log (2 * (n : ℝ))) ^ 2)

lemma seysenBound_pos (n : ℕ) : 0 < seysenBound n :=
  Real.exp_pos _

lemma seysenBound_eq_seysenConst_cube (n : ℕ) :
    seysenBound n = seysenConst n ^ 3 := by
  dsimp [seysenBound, seysenConst]
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma norm_eq_sqrt_sum_repr_sq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin n) ℝ E) (v : E) :
    ‖v‖ = Real.sqrt (∑ t : Fin n, (e.repr v t) ^ 2) := by
  have hv_sq : ‖v‖ ^ 2 = ∑ t : Fin n, (e.repr v t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← e.sum_repr v]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s (fun t _ hts => by
      rw [e.inner_eq_ite]
      simp [hts])
      (fun hs => absurd (Finset.mem_univ s) hs)]
    rw [e.inner_eq_ite]
    simp [← sq]
  rw [← hv_sq, Real.sqrt_sq (norm_nonneg v)]

private lemma exists_dual_basis_of_span_eq {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    {n : ℕ} (zℝ : Basis (Fin n) ℝ E) (hz_span : Submodule.span ℤ (Set.range zℝ) = L)
    (w : Fin n → E) (hw_pair : ∀ i j : Fin n, ⟪w j, zℝ i⟫ = if i = j then 1 else 0) :
    ∃ zDual : Basis (Fin n) ℤ (ZLattice.dual L), ∀ j : Fin n, (zDual j : E) = w j := by
  let D : Basis (Fin n) ℝ E := BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner zℝ
  have hDw : D = w := by
    rw [BilinForm.dualBasis_eq_iff]
    intro j i
    change ⟪w j, zℝ i⟫ = if i = j then 1 else 0
    exact hw_pair i j
  have hdual_span : Submodule.span ℤ (Set.range D) = ZLattice.dual L := by
    rw [← hz_span, ZLattice.dual_span_basis]
  let zDual : Basis (Fin n) ℤ (ZLattice.dual L) :=
    (D.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hdual_span)
  refine ⟨zDual, fun j => ?_⟩
  simp only [zDual, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.restrictScalars_apply]
  exact congrFun hDw j

/-- **Seysen (1993), Theorem 7 (Dual-Basis Lattice Reduction).**
For any full discrete `ℤ`-lattice `L` in a real inner product space `E` of dimension `n ≥ 1`,
there exists a `ℤ`-basis `z` of `L` with dual `ℤ`-basis `zDual` of `ZLattice.dual L` satisfying
`‖(z i : E)‖ * ‖(zDual i : E)‖ ≤ exp (6 * (log (2 * n)) ^ 2)` for every `i : Fin n`. -/
theorem seysen_theorem (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < Module.finrank ℝ E) :
    let n := Module.finrank ℝ E
    ∃ (z : Basis (Fin n) ℤ L) (zDual : Basis (Fin n) ℤ (ZLattice.dual L)),
      (∀ i j : Fin n, ⟪(z i : E), (zDual j : E)⟫ = if i = j then 1 else 0) ∧
      ∀ i : Fin n, ‖(z i : E)‖ * ‖(zDual i : E)‖ ≤ seysenBound n := by
  intro n
  obtain ⟨b, hb_kz⟩ := exists_kz_basis E L
  let bℝ : Basis (Fin n) ℝ E := b.ofZLatticeBasis ℝ L
  have hfun : (fun t => (b t : E)) = ⇑bℝ := funext fun t => (b.ofZLatticeBasis_apply ℝ L t).symm
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := (Fintype.card_fin n).symm
  let e : OrthonormalBasis (Fin n) ℝ E := InnerProductSpace.gramSchmidtOrthonormalBasis hcard bℝ
  let R : Matrix (Fin n) (Fin n) ℝ := e.toBasis.toMatrix bℝ
  have hR_tri : IsUpperTriangular R :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular hcard bℝ
  let r : Fin n → ℝ := fun i => ‖InnerProductSpace.gramSchmidt ℝ (fun t => (b t : E)) i‖
  have hR_diag : ∀ i : Fin n, R i i = r i := fun i => by
    change (e.toBasis.repr (bℝ i)) i = r i
    rw [OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply]
    dsimp only [r]
    rw [hfun]
    exact InnerProductSpace.inner_gramSchmidtOrthonormalBasis_eq_norm hcard bℝ i
  have hR_pos : ∀ i : Fin n, 0 < R i i := fun i => by
    rw [hR_diag i]
    exact kz_gramSchmidt_pos L b i
  obtain ⟨U, U_inv, R'_inv, _, _, hU_mul, hU_inv_mul, _, _, hR'_mul, hR'_inv_mul, hcol, hdual_col⟩ :=
    exists_unitUpperTriangular_seysen_bound n hn R hR_tri hR_pos
  -- Build the unimodularly updated basis `z i = ∑ t, U t i • b t` of `L`.
  let f : Fin n → L := fun j => ∑ i : Fin n, U i j • b i
  have hli : LinearIndependent ℤ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hcoeff : ∀ i : Fin n, ∑ j' : Fin n, c j' * U i j' = 0 := by
      have hswap : ∑ i : Fin n, (∑ j' : Fin n, c j' * U i j') • b i = 0 := by
        calc
          ∑ i : Fin n, (∑ j' : Fin n, c j' * U i j') • b i
            = ∑ i : Fin n, ∑ j' : Fin n, (c j' * U i j') • b i := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_smul
          _ = ∑ j' : Fin n, ∑ i : Fin n, (c j' * U i j') • b i := Finset.sum_comm
          _ = ∑ j' : Fin n, c j' • f j' := by
                refine Finset.sum_congr rfl fun j' _ => ?_
                simp only [f, Finset.smul_sum, smul_smul]
          _ = 0 := hc
      exact (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hswap
    have hmul : (U_inv * U) *ᵥ c = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hUc : U *ᵥ c = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoeff i
      rw [hUc, Matrix.mulVec_zero]
    rw [hU_inv_mul, Matrix.one_mulVec] at hmul
    exact congrFun hmul j
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range f) := by
    intro x _
    let c : Fin n → ℤ := fun i => b.repr x i
    let d : Fin n → ℤ := U_inv *ᵥ c
    have hx_eq : ∑ j : Fin n, d j • f j = x := by
      have hUd : U *ᵥ d = c := by
        dsimp only [d]
        rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
      calc
        ∑ j : Fin n, d j • f j
          = ∑ j : Fin n, ∑ i : Fin n, (d j * U i j) • b i := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [f, Finset.smul_sum, smul_smul]
        _ = ∑ i : Fin n, ∑ j : Fin n, (U i j * d j) • b i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [mul_comm]
        _ = ∑ i : Fin n, (U *ᵥ d) i • b i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_smul]
              rfl
        _ = ∑ i : Fin n, b.repr x i • b i := by rw [hUd]
        _ = x := b.sum_repr x
    rw [← hx_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let z : Basis (Fin n) ℤ L := Basis.mk hli hspan
  have hz_eq : ∀ j : Fin n, (z j : E) = ∑ i : Fin n, (U i j : ℝ) • bℝ i := fun j => by
    change ((Basis.mk hli hspan j : L) : E) = _
    rw [Basis.mk_apply]
    simp only [f, Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ,
      ← b.ofZLatticeBasis_apply ℝ L]
    rfl
  let R' : Matrix (Fin n) (Fin n) ℝ := R * U.map (Int.cast : ℤ → ℝ)
  have hrepr_z : ∀ t j : Fin n, e.repr (z j : E) t = R' t j := fun t j => by
    rw [e.repr_apply_apply, hz_eq j, inner_sum]
    simp only [inner_smul_right, R', Matrix.mul_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.repr_apply_apply, ← OrthonormalBasis.coe_toBasis_repr_apply, ← Basis.toMatrix_apply,
      mul_comm]
  have hnorm_z : ∀ j : Fin n, ‖(z j : E)‖ = colNorm R' j := fun j => by
    rw [norm_eq_sqrt_sum_repr_sq e, colNorm_eq_sqrt_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [hrepr_z t j]
  let zℝ : Basis (Fin n) ℝ E := z.ofZLatticeBasis ℝ L
  let w : Fin n → E := fun j => ∑ t : Fin n, R'_invᵀ t j • e t
  have hw_pair : ∀ i j : Fin n, ⟪w j, zℝ i⟫ = if i = j then 1 else 0 := fun i j => by
    have hz_coord : zℝ i = ∑ t : Fin n, R' t i • e t := by
      have hzrep : (z i : E) = ∑ t : Fin n, e.repr (z i : E) t • e t := (e.sum_repr (z i : E)).symm
      rw [z.ofZLatticeBasis_apply ℝ L i, hzrep]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hrepr_z t i]
    rw [hz_coord]
    calc
      ⟪∑ s : Fin n, R'_invᵀ s j • e s, ∑ t : Fin n, R' t i • e t⟫
        = ∑ t : Fin n, R' t i * ∑ s : Fin n, R'_invᵀ s j * ⟪e s, e t⟫ := by
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      _ = ∑ t : Fin n, R'_invᵀ t j * R' t i := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single t (fun s _ hst => by
              rw [e.inner_eq_ite]
              simp [hst])
              (fun ht => absurd (Finset.mem_univ t) ht)]
            rw [e.inner_eq_ite]
            simp [mul_comm]
      _ = (R'_inv * R') j i := by
            rw [Matrix.mul_apply]
            rfl
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) j i := by rw [hR'_inv_mul]
      _ = if i = j then 1 else 0 := by simp [Matrix.one_apply, eq_comm]
  obtain ⟨zDual, hzDual_eq⟩ :=
    exists_dual_basis_of_span_eq L zℝ (z.ofZLatticeBasis_span ℝ L) w hw_pair
  have hrepr_zDual : ∀ t j : Fin n, e.repr (zDual j : E) t = R'_invᵀ t j := fun t j => by
    rw [e.repr_apply_apply, hzDual_eq j]
    dsimp only [w]
    rw [inner_sum]
    simp only [inner_smul_right]
    rw [Finset.sum_eq_single t (fun s _ hst => by
      rw [e.inner_eq_ite]
      simp [hst.symm])
      (fun ht => absurd (Finset.mem_univ t) ht)]
    rw [e.inner_eq_ite]
    simp
  have hnorm_zDual : ∀ j : Fin n, ‖(zDual j : E)‖ = colNorm R'_invᵀ j := fun j => by
    rw [norm_eq_sqrt_sum_repr_sq e, colNorm_eq_sqrt_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [hrepr_zDual t j]
  refine ⟨z, zDual, fun i j => ?_, fun i => ?_⟩
  · rw [real_inner_comm, ← z.ofZLatticeBasis_apply ℝ L i, hzDual_eq j]
    exact hw_pair i j
  · obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨i, Finset.mem_Iic.2 le_rfl⟩ (fun t => R t t)
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := Finset.exists_mem_eq_sup'
      ⟨i, Finset.mem_Ici.2 le_rfl⟩ (fun t => (R t t)⁻¹)
    have ht₁_le : t₁ ≤ i := Finset.mem_Iic.1 ht₁_mem
    have ht₂_ge : i ≤ t₂ := Finset.mem_Ici.1 ht₂_mem
    have ht₁₂ : t₁ ≤ t₂ := ht₁_le.trans ht₂_ge
    have hz_bound : ‖(z i : E)‖ ≤ seysenConst n * r t₁ := by
      rw [hnorm_z i]
      have h1 := hcol i
      rw [ht₁_eq, hR_diag t₁] at h1
      exact h1
    have hzDual_bound : ‖(zDual i : E)‖ ≤ seysenConst n * (r t₂)⁻¹ := by
      rw [hnorm_zDual i]
      have h2 := hdual_col i
      rw [ht₂_eq, hR_diag t₂] at h2
      exact h2
    have hratio : r t₁ / r t₂ ≤ seysenConst n :=
      kz_gramSchmidt_ratio_bound L hn rfl b hb_kz t₁ t₂ ht₁₂
    have hr₂_pos : 0 < r t₂ := kz_gramSchmidt_pos L b t₂
    have hr₁_nn : 0 ≤ r t₁ := (kz_gramSchmidt_pos L b t₁).le
    rw [seysenBound_eq_seysenConst_cube]
    calc
      ‖(z i : E)‖ * ‖(zDual i : E)‖
        ≤ (seysenConst n * r t₁) * (seysenConst n * (r t₂)⁻¹) :=
            mul_le_mul hz_bound hzDual_bound (norm_nonneg _)
              (mul_nonneg (seysenConst_pos n).le hr₁_nn)
      _ = seysenConst n * seysenConst n * (r t₁ / r t₂) := by
            rw [div_eq_mul_inv]; ring
      _ ≤ seysenConst n * seysenConst n * seysenConst n := by
            exact mul_le_mul_of_nonneg_left hratio
              (mul_nonneg (seysenConst_pos n).le (seysenConst_pos n).le)
      _ = seysenConst n ^ 3 := by ring

end Lib.Seysen
