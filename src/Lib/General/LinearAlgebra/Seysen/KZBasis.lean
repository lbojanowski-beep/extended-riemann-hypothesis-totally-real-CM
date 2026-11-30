module

public import Lib.General.LinearAlgebra.Seysen.UpperTriangular
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# Korkine–Zolotarev bases and Gram–Schmidt ratio bounds

Given a full discrete `ℤ`-lattice `L` in a finite-dimensional real inner product space `E` of
dimension `n`, we construct a Korkine–Zolotarev (KZ) basis `b : Basis (Fin n) ℤ L` via inductive
orthogonal projection along a shortest nonzero vector, and combine Minkowski's first theorem on open
cubes with Schnorr's log-ratio telescoping argument to prove that every Gram–Schmidt norm
`r i = ‖gramSchmidt ℝ bℝ i‖` satisfies

`r i / r j ≤ seysenConst n = exp (2 * (log (2 * n)) ^ 2)` for all `i ≤ j`.
-/

@[expose] public section

open Finset Matrix Module Submodule
open scoped RealInnerProductSpace

universe u

namespace Lib.Seysen

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subspace spanned by the first `i` vectors of a family `f : Fin n → E`. -/
noncomputable def prefixSpan {n : ℕ} (f : Fin n → E) (i : Fin n) : Submodule ℝ E :=
  Submodule.span ℝ (f '' Set.Iio i)

/-- A `ℤ`-basis `b` of a lattice `L` is **Korkine–Zolotarev (KZ)** if for every index `i` and
every `x ∈ L` whose orthogonal projection `π_i(x)` onto `span {b_0, ..., b_{i-1}}ᗮ` is nonzero,
the `i`-th Gram–Schmidt residual norm does not exceed `‖π_i(x)‖`. -/
def IsKZBasis {n : ℕ} (L : Submodule ℤ E) (b : Basis (Fin n) ℤ L) : Prop :=
  ∀ (i : Fin n) (x : L),
    let U : Submodule ℝ E := prefixSpan (fun t => (b t : E)) i
    ∀ [U.HasOrthogonalProjection],
      Uᗮ.starProjection (x : E) ≠ 0 →
        ‖InnerProductSpace.gramSchmidt ℝ (fun t => (b t : E)) i‖ ≤
          ‖Uᗮ.starProjection (x : E)‖

end Definitions

section KZConstruction

private lemma starProjection_orthogonal_prefixSpan_eq_gramSchmidt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (f : Fin n → E) (i : Fin n) :
    (prefixSpan f i)ᗮ.starProjection (f i) = InnerProductSpace.gramSchmidt ℝ f i := by
  have : (prefixSpan f i).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rw [prefixSpan, ← InnerProductSpace.span_gramSchmidt_Iio ℝ f i] at hu
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
      simp [inner_add_left, ha, hb]) (fun r a _ ha => by
      simp [inner_smul_left, ha]) hu
    rintro _ ⟨t, ht, rfl⟩
    exact InnerProductSpace.gramSchmidt_orthogonal ℝ f (ne_of_lt ht)
  · rw [Submodule.orthogonal_orthogonal, InnerProductSpace.gramSchmidt_def' ℝ f i,
      add_sub_cancel_left]
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [Submodule.starProjection_singleton]
    refine Submodule.smul_mem _ _ ?_
    rw [prefixSpan, ← InnerProductSpace.span_gramSchmidt_Iio ℝ f i]
    exact Submodule.subset_span ⟨k, Finset.mem_Iio.1 hk, rfl⟩

private lemma exists_shortest_nonzero_mem_lattice {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [Nontrivial L] :
    ∃ v : L, v ≠ 0 ∧ ∀ w : L, w ≠ 0 → ‖(v : E)‖ ≤ ‖(w : E)‖ := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : L)
  have hx₀E : (x₀ : E) ≠ 0 := by simpa using hx₀
  have h_fin : Set.Finite (Metric.closedBall (0 : E) ‖(x₀ : E)‖ ∩ (L : Set E)) := by
    change ((_ : Set E) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  let S : Finset E := h_fin.toFinset.filter (· ≠ 0)
  have hS_ne : S.Nonempty := ⟨(x₀ : E), Finset.mem_filter.2
    ⟨h_fin.mem_toFinset.2 ⟨by simp, x₀.2⟩, hx₀E⟩⟩
  obtain ⟨vE, hvE_mem, hvE_min⟩ := S.exists_min_image (fun y : E => ‖y‖) hS_ne
  rw [Finset.mem_filter, h_fin.mem_toFinset] at hvE_mem
  refine ⟨⟨vE, hvE_mem.1.2⟩, fun h0 => hvE_mem.2 (congrArg Subtype.val h0), fun w hw => ?_⟩
  by_cases hw_ball : ‖(w : E)‖ ≤ ‖(x₀ : E)‖
  · refine hvE_min (w : E) (Finset.mem_filter.2 ⟨h_fin.mem_toFinset.2 ⟨?_, w.2⟩, ?_⟩)
    · simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
    · simpa using hw
  · have hv_le_x₀ : ‖vE‖ ≤ ‖(x₀ : E)‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hvE_mem.1.1
    exact hv_le_x₀.trans (le_of_not_ge hw_ball)

private lemma kz_primitive_of_shortest {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) (v : L)
    (hv_min : ∀ w : L, w ≠ 0 → ‖(v : E)‖ ≤ ‖(w : E)‖)
    {x : L} (hx : (x : E) ∈ Submodule.span ℝ {(v : E)}) :
    ∃ k : ℤ, x = k • v := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx
  let k : ℤ := round r
  refine ⟨k, ?_⟩
  by_contra hne
  have hsub_ne : x - k • v ≠ 0 := sub_ne_zero.2 hne
  have hnorm_le : ‖(v : E)‖ ≤ ‖((x - k • v : L) : E)‖ := hv_min (x - k • v) hsub_ne
  have hdiff : ((x - k • v : L) : E) = (r - (k : ℝ)) • (v : E) := by
    rw [Submodule.coe_sub, SetLike.val_smul, ← hr, sub_smul, ← Int.cast_smul_eq_zsmul ℝ]
  rw [hdiff, norm_smul, Real.norm_eq_abs] at hnorm_le
  have habs : |r - (k : ℝ)| ≤ 1 / 2 := abs_sub_round r
  have hv_nz : (v : E) ≠ 0 := by
    intro hv0
    have : ‖((x - k • v : L) : E)‖ = 0 := by simp [hdiff, hv0]
    exact hsub_ne (Subtype.ext (norm_eq_zero.1 this))
  have hvp : 0 < ‖(v : E)‖ := norm_pos_iff.2 hv_nz
  nlinarith

private lemma kz_proj_discrete {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (v : L) (hv0 : v ≠ 0)
    (hv_min : ∀ w : L, w ≠ 0 → ‖(v : E)‖ ≤ ‖(w : E)‖) :
    DiscreteTopology (L.map (((Submodule.span ℝ {(v : E)})ᗮ.orthogonalProjectionOnto :
      E →ₗ[ℝ] (Submodule.span ℝ {(v : E)})ᗮ).restrictScalars ℤ)) := by
  set W : Submodule ℝ E := Submodule.span ℝ {(v : E)}
  set L' : Submodule ℤ Wᗮ :=
    L.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ)
  have hvE : (v : E) ≠ 0 := by simpa using hv0
  have hv_pos : 0 < ‖(v : E)‖ := norm_pos_iff.2 hvE
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  refine DiscreteTopology.of_forall_le_norm (div_pos hv_pos zero_lt_two) fun y hy => ?_
  by_contra! hlt
  obtain ⟨x, hxL, hxy⟩ := Submodule.mem_map.1 y.2
  have hxyE : (y : E) = Wᗮ.starProjection x := by
    rw [← hxy]
    rfl
  let c : ℝ := ⟪(v : E), x⟫ / ‖(v : E)‖ ^ 2
  let k : ℤ := round c
  let x' : L := ⟨x, hxL⟩ - k • v
  have hx'proj : Wᗮ.starProjection (x' : E) = (y : E) := by
    have hvW : (v : E) ∈ W := Submodule.mem_span_singleton_self _
    have hvproj : Wᗮ.starProjection (v : E) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero hvW
    simp only [x', Submodule.coe_sub, SetLike.val_smul, map_sub, map_zsmul, hvproj, smul_zero,
      sub_zero, hxyE]
  have hW_proj : W.starProjection (x' : E) = (c - (k : ℝ)) • (v : E) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (Submodule.smul_mem W _ (Submodule.mem_span_singleton_self _)) ?_
    rw [Submodule.mem_orthogonal']
    intro u hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
    have hinner : ⟪(x' : E), (v : E)⟫ = (c - (k : ℝ)) * ‖(v : E)‖ ^ 2 := by
      simp only [x', Submodule.coe_sub, SetLike.val_smul, inner_sub_left, inner_smul_left,
        ← Int.cast_smul_eq_zsmul ℝ, conj_trivial, real_inner_self_eq_norm_sq, c]
      have hvsq : ‖(v : E)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
      rw [real_inner_comm]
      field_simp [hvsq]
    simp only [inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial, hinner,
      real_inner_self_eq_norm_sq]
    ring
  have hW_norm : ‖W.starProjection (x' : E)‖ ≤ ‖(v : E)‖ / 2 := by
    rw [hW_proj, norm_smul, Real.norm_eq_abs]
    have habs : |c - (k : ℝ)| ≤ 1 / 2 := abs_sub_round c
    nlinarith
  have hpyth := W.norm_sq_eq_add_norm_sq_starProjection (x' : E)
  rw [hx'proj] at hpyth
  have hlt' : ‖(y : E)‖ < ‖(v : E)‖ / 2 := hlt
  have h1 : ‖W.starProjection (x' : E)‖ ^ 2 ≤ (‖(v : E)‖ / 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hW_norm 2
  have h2 : ‖(y : E)‖ ^ 2 < (‖(v : E)‖ / 2) ^ 2 :=
    pow_lt_pow_left₀ hlt' (norm_nonneg _) (by norm_num)
  have hquart : (‖(v : E)‖ / 2) ^ 2 + (‖(v : E)‖ / 2) ^ 2 = ‖(v : E)‖ ^ 2 / 2 := by ring
  have hv2_pos : 0 < ‖(v : E)‖ ^ 2 := sq_pos_of_pos hv_pos
  have hx'_sq : ‖(x' : E)‖ ^ 2 < ‖(v : E)‖ ^ 2 := by linarith
  have hx'_lt : ‖(x' : E)‖ < ‖(v : E)‖ := by nlinarith [norm_nonneg (x' : E)]
  have hx'_zero : x' = 0 := by
    by_contra hx'nz
    linarith [hv_min x' hx'nz]
  have hy0 : (y : E) = 0 := by
    rw [← hx'proj, hx'_zero, Submodule.coe_zero, map_zero]
  exact hy (Subtype.ext (Subtype.ext hy0))

private lemma kz_proj_isZLattice {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (v : L)
    [DiscreteTopology (L.map (((Submodule.span ℝ {(v : E)})ᗮ.orthogonalProjectionOnto :
      E →ₗ[ℝ] (Submodule.span ℝ {(v : E)})ᗮ).restrictScalars ℤ))] :
    IsZLattice ℝ (L.map (((Submodule.span ℝ {(v : E)})ᗮ.orthogonalProjectionOnto :
      E →ₗ[ℝ] (Submodule.span ℝ {(v : E)})ᗮ).restrictScalars ℤ)) := by
  set W : Submodule ℝ E := Submodule.span ℝ {(v : E)}
  set L' : Submodule ℤ Wᗮ :=
    L.map ((Wᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Wᗮ).restrictScalars ℤ)
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  refine ⟨eq_top_iff.2 fun z _ => ?_⟩
  have hz_eq : Wᗮ.orthogonalProjectionOnto (z : E) = z := by
    ext1
    exact Submodule.starProjection_eq_self_iff.2 z.2
  have hz_mem : (z : E) ∈ Submodule.span ℝ (L : Set E) := by
    rw [IsZLattice.span_top]
    trivial
  rw [← hz_eq]
  refine Submodule.span_induction (p := fun w _ =>
      Wᗮ.orthogonalProjectionOnto w ∈ Submodule.span ℝ (L' : Set Wᗮ)) ?_ ?_ ?_ ?_ hz_mem
  · intro u hu
    exact Submodule.subset_span (Submodule.mem_map.2 ⟨u, hu, rfl⟩)
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

private lemma kz_proj_succ_eq {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (L : Submodule ℤ E) (v : L)
    (b : Basis (Fin (m + 1)) ℤ L)
    (hb0 : b 0 = v)
    (b' : Basis (Fin m) ℤ (L.map (((Submodule.span ℝ {(v : E)})ᗮ.orthogonalProjectionOnto :
      E →ₗ[ℝ] (Submodule.span ℝ {(v : E)})ᗮ).restrictScalars ℤ)))
    (hbw : ∀ j : Fin m, ((Submodule.span ℝ {(v : E)})ᗮ.orthogonalProjectionOnto (b j.succ : E)) =
      (b' j : (Submodule.span ℝ {(v : E)})ᗮ))
    (j : Fin m) (u : E) :
    let W : Submodule ℝ E := Submodule.span ℝ {(v : E)}
    let U : Submodule ℝ E := prefixSpan (fun t => (b t : E)) j.succ
    let V : Submodule ℝ Wᗮ := prefixSpan (fun t => (b' t : Wᗮ)) j
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
    Uᗮ.starProjection u = ((Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E) := by
  intro W U V _ _ _
  have hvU : (v : E) ∈ U := by
    rw [← hb0]
    exact Submodule.subset_span ⟨0, Fin.succ_pos j, rfl⟩
  have hW_le_U : W ≤ U := Submodule.span_le.2 (Set.singleton_subset_iff.2 hvU)
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction (p := fun w _ =>
        ⟪w, ((Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E)⟫ = 0)
      ?_ (by rw [inner_zero_left]) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha => by rw [inner_smul_left, ha, mul_zero]) hy
    rintro _ ⟨t, ht, rfl⟩
    cases t using Fin.cases with
    | zero =>
      dsimp only
      rw [hb0]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _)
        (Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u)).property
    | succ s =>
      have hs : s < j := Fin.succ_lt_succ_iff.1 ht
      have hV_mem : (b' s : Wᗮ) ∈ V := Submodule.subset_span ⟨s, hs, rfl⟩
      have hortho : ⟪(b' s : Wᗮ), Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u)⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hV_mem
          (Submodule.starProjection_apply_mem Vᗮ _)
      calc
        ⟪(b s.succ : E), ((Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E)⟫
          = ⟪Wᗮ.orthogonalProjectionOnto (b s.succ : E),
              Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u)⟫ := by
              rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
        _ = ⟪(b' s : Wᗮ), Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u)⟫ := by
              rw [hbw s]
        _ = 0 := hortho
  · rw [Submodule.orthogonal_orthogonal]
    have hsplit : u - ((Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E) =
        W.starProjection u +
          ((V.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E) := by
      have hW_val : u - (Wᗮ.orthogonalProjectionOnto u : E) = W.starProjection u := by
        rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
          sub_sub_cancel]
      have hV_val : ((Wᗮ.orthogonalProjectionOnto u -
          Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E) =
          ((V.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E) := by
        rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
      calc
        u - ((Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E)
          = (u - (Wᗮ.orthogonalProjectionOnto u : E)) +
              (((Wᗮ.orthogonalProjectionOnto u -
                Vᗮ.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E)) := by
              simp only [Submodule.coe_sub]; abel
        _ = W.starProjection u +
              ((V.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) : E) := by
              rw [hW_val, hV_val]
    rw [hsplit]
    refine U.add_mem (hW_le_U (Submodule.starProjection_apply_mem W u)) ?_
    have hV_mem : (V.starProjection (Wᗮ.orthogonalProjectionOnto u) : Wᗮ) ∈
        Submodule.span ℝ ((fun t => (b' t : Wᗮ)) '' Set.Iio j) :=
      Submodule.starProjection_apply_mem V _
    refine Submodule.span_induction (p := fun (y : Wᗮ) _ => (y : E) ∈ U) ?_ (by simp)
      (fun a b _ _ ha hb => by simpa using U.add_mem ha hb)
      (fun r a _ ha => by simpa using U.smul_mem r ha) hV_mem
    rintro _ ⟨s, hs, rfl⟩
    have hs' : s.succ < j.succ := Fin.succ_lt_succ_iff.2 hs
    have hbs : (b s.succ : E) ∈ U := Submodule.subset_span ⟨s.succ, hs', rfl⟩
    have hproj : (b' s : E) = (b s.succ : E) - W.starProjection (b s.succ : E) := by
      have h1 : (b' s : Wᗮ) = Wᗮ.orthogonalProjectionOnto (b s.succ : E) := (hbw s).symm
      rw [h1, Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val]
    rw [hproj]
    exact U.sub_mem hbs (hW_le_U (Submodule.starProjection_apply_mem W _))

private theorem exists_kz_basis_aux :
    ∀ (m : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      Module.finrank ℝ E = m →
      ∃ b : Basis (Fin m) ℤ L, IsKZBasis L b
  | 0, E, _, _, _, L, _, _, hm => by
    have hrank : Module.finrank ℤ L = 0 := by rw [ZLattice.rank ℝ L, hm]
    have : Subsingleton L := Module.finrank_zero_iff.1 hrank
    have hli : LinearIndependent ℤ (Fin.elim0 : Fin 0 → L) := linearIndependent_empty_type
    have hspan : ⊤ ≤ Submodule.span ℤ (Set.range (Fin.elim0 : Fin 0 → L)) := by
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    refine ⟨Basis.mk hli hspan, fun i => Fin.elim0 i⟩
  | m + 1, E, _, _, _, L, _, _, hm => by
    have hrank : Module.finrank ℤ L = m + 1 := by rw [ZLattice.rank ℝ L, hm]
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (by rw [hrank]; exact Nat.succ_pos m)
    obtain ⟨v, hv0, hv_min⟩ := exists_shortest_nonzero_mem_lattice L
    let W : Submodule ℝ E := Submodule.span ℝ {(v : E)}
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
    let π : E →ₗ[ℝ] Wᗮ := Wᗮ.orthogonalProjectionOnto.toLinearMap
    let L' : Submodule ℤ Wᗮ := L.map (π.restrictScalars ℤ)
    have : DiscreteTopology L' := kz_proj_discrete L v hv0 hv_min
    have : IsZLattice ℝ L' := kz_proj_isZLattice L v
    have hW_fin : Module.finrank ℝ W = 1 := finrank_span_singleton (by simpa using hv0)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq W Wᗮ
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection, W.orthogonal_disjoint.eq_bot,
      finrank_top, finrank_bot, add_zero, hW_fin, hm] at hdim
    obtain ⟨b', hb'_kz⟩ := exists_kz_basis_aux m L' (by omega)
    have hw_ex : ∀ j : Fin m, ∃ x : L, π (x : E) = (b' j : Wᗮ) := fun j =>
      let ⟨x, hxL, hx⟩ := Submodule.mem_map.1 (b' j).2
      ⟨⟨x, hxL⟩, hx⟩
    choose w hw using hw_ex
    let f : Fin (m + 1) → L := Fin.cons v w
    have hvE_zero : π (v : E) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
        (Submodule.mem_span_singleton_self _)
    have hli : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hproj : ∑ j : Fin m, c j.succ • b' j = 0 := by
        have hcE := congrArg (fun z : L => π (z : E)) hc
        simp only [Fin.sum_univ_succ, f, Fin.cons_zero, Fin.cons_succ, Submodule.coe_add,
          SetLike.val_smul, Submodule.coe_sum, map_add, map_sum, map_zsmul, hvE_zero, smul_zero,
          zero_add, Submodule.coe_zero, map_zero] at hcE
        apply Subtype.ext
        simpa [hw] using hcE
      have hcs : ∀ j : Fin m, c j.succ = 0 := fun j =>
        (Fintype.linearIndependent_iff.1 b'.linearIndependent) (fun s => c s.succ) hproj j
      have hcv : c 0 • v = 0 := by
        rw [Fin.sum_univ_succ] at hc
        simpa [f, hcs] using hc
      have hc0 : c 0 = 0 := by
        have hcvE : (c 0 : ℝ) • (v : E) = 0 := by
          rw [Int.cast_smul_eq_zsmul ℝ]
          exact congrArg Subtype.val hcv
        rcases smul_eq_zero.1 hcvE with hc0R | hvE0
        · exact Int.cast_eq_zero.1 hc0R
        · exact absurd (Subtype.ext hvE0) hv0
      intro i
      cases i using Fin.cases with
      | zero => exact hc0
      | succ j => exact hcs j
    have hspan : ⊤ ≤ Submodule.span ℤ (Set.range f) := by
      intro x _
      let x' : L' := ⟨π (x : E), Submodule.mem_map_of_mem x.2⟩
      let y : L := ∑ j : Fin m, b'.repr x' j • w j
      have hy_mem : y ∈ Submodule.span ℤ (Set.range f) :=
        Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)
      have hproj_sub : Wᗮ.starProjection ((x - y : L) : E) = 0 := by
        have hy_proj : π (y : E) = (x' : Wᗮ) := by
          simp only [y, Submodule.coe_sum, SetLike.val_smul, map_sum, map_zsmul, hw]
          have hrep' := congrArg (fun z : L' => (z : Wᗮ)) (b'.sum_repr x')
          simpa only [Submodule.coe_sum, SetLike.val_smul] using hrep'
        have hsub0 : π ((x - y : L) : E) = 0 := by
          simp only [Submodule.coe_sub, map_sub, hy_proj, sub_eq_zero]
          rfl
        change (Wᗮ.orthogonalProjectionOnto ((x - y : L) : E) : E) = 0
        rw [show Wᗮ.orthogonalProjectionOnto ((x - y : L) : E) = π ((x - y : L) : E) from rfl,
          hsub0, Submodule.coe_zero]
      have hW_mem : ((x - y : L) : E) ∈ W := by
        rw [← Submodule.orthogonal_orthogonal W, ← Submodule.starProjection_apply_eq_zero_iff]
        exact hproj_sub
      obtain ⟨k, hk⟩ := kz_primitive_of_shortest L v hv_min hW_mem
      have hkv : x = k • v + y := eq_add_of_sub_eq hk
      rw [hkv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) hy_mem
    let b : Basis (Fin (m + 1)) ℤ L := Basis.mk hli hspan
    have hb0 : b 0 = v := by simp [b, f]
    have hbw : ∀ j : Fin m, π (b j.succ : E) = (b' j : Wᗮ) := fun j => by
      simp [b, f, hw j]
    refine ⟨b, fun i x hU hx_nz => ?_⟩
    cases i using Fin.cases with
    | zero =>
      have hU0 : prefixSpan (fun t => (b t : E)) 0 = ⊥ := by simp [prefixSpan]
      have hproj_x : (prefixSpan (fun t => (b t : E)) 0)ᗮ.starProjection (x : E) = (x : E) := by
        rw [Submodule.starProjection_eq_self_iff, hU0, Submodule.bot_orthogonal_eq_top]
        trivial
      have hx_ne : x ≠ 0 := fun h0 => by
        rw [hproj_x, h0, Submodule.coe_zero] at hx_nz
        exact hx_nz rfl
      have hgs0 : InnerProductSpace.gramSchmidt ℝ (fun t => (b t : E)) 0 = (v : E) := by
        rw [InnerProductSpace.gramSchmidt_def,
          show Finset.Iio (0 : Fin (m + 1)) = ∅ from by ext t; simp]
        simp [hb0]
      rw [hgs0, hproj_x]
      exact hv_min x hx_ne
    | succ j =>
      have : (prefixSpan (fun t => (b' t : Wᗮ)) j).HasOrthogonalProjection :=
        Submodule.HasOrthogonalProjection.ofCompleteSpace _
      have hgs_eq : InnerProductSpace.gramSchmidt ℝ (fun t => (b t : E)) j.succ =
          (((InnerProductSpace.gramSchmidt ℝ (fun t => (b' t : Wᗮ)) j : Wᗮ)) : E) := by
        rw [← starProjection_orthogonal_prefixSpan_eq_gramSchmidt,
          ← starProjection_orthogonal_prefixSpan_eq_gramSchmidt]
        rw [kz_proj_succ_eq L v b hb0 b' hbw j (b j.succ : E)]
        congr 2
        exact hbw j
      have hproj_x := kz_proj_succ_eq L v b hb0 b' hbw j (x : E)
      have hx'_mem : π (x : E) ∈ L' := Submodule.mem_map_of_mem x.2
      let x' : L' := ⟨π (x : E), hx'_mem⟩
      have hx'_nz : (prefixSpan (fun t => (b' t : Wᗮ)) j)ᗮ.starProjection (x' : Wᗮ) ≠ 0 := by
        intro h0
        apply hx_nz
        change (prefixSpan (fun t => (b t : E)) j.succ)ᗮ.starProjection (x : E) = _ at hproj_x
        rw [hproj_x]
        simpa [x', π] using congrArg Subtype.val h0
      have hkz' := hb'_kz j x' hx'_nz
      calc
        ‖InnerProductSpace.gramSchmidt ℝ (fun t => (b t : E)) j.succ‖
          = ‖InnerProductSpace.gramSchmidt ℝ (fun t => (b' t : Wᗮ)) j‖ := by
              rw [hgs_eq]; rfl
        _ ≤ ‖(prefixSpan (fun t => (b' t : Wᗮ)) j)ᗮ.starProjection (x' : Wᗮ)‖ := hkz'
        _ = ‖(prefixSpan (fun t => (b t : E)) j.succ)ᗮ.starProjection (x : E)‖ := by
              change ‖(prefixSpan (fun t => (b' t : Wᗮ)) j)ᗮ.starProjection (π (x : E))‖ = _
              rw [show (prefixSpan (fun t => (b t : E)) j.succ)ᗮ.starProjection (x : E) =
                  ((prefixSpan (fun t => (b' t : Wᗮ)) j)ᗮ.starProjection (π (x : E)) : Wᗮ) from
                hproj_x]
              rfl

/-- Every full discrete `ℤ`-lattice in a finite-dimensional real inner product space admits a
Korkine–Zolotarev (KZ) basis. -/
theorem exists_kz_basis (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Basis (Fin (Module.finrank ℝ E)) ℤ L, IsKZBasis L b :=
  exists_kz_basis_aux (Module.finrank ℝ E) L rfl

end KZConstruction

section MinkowskiAndTelescoping

lemma kz_gramSchmidt_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (b : Basis (Fin n) ℤ L) (i : Fin n) :
    0 < ‖InnerProductSpace.gramSchmidt ℝ (fun t => (b t : E)) i‖ := by
  let bℝ : Basis (Fin n) ℝ E := b.ofZLatticeBasis ℝ L
  have hfun : (fun t => (b t : E)) = ⇑bℝ := by
    ext t; exact (b.ofZLatticeBasis_apply ℝ L t).symm
  rw [hfun]
  exact norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i bℝ.linearIndependent)

/-- **Minkowski's First Theorem on subintervals of a KZ basis.**
For any `i₀ ≤ j₀` (`m = j₀ - i₀ + 1`), the Gram–Schmidt residual norms `r t` of a KZ basis satisfy
`r i₀ ^ (2 * m) ≤ m ^ m * (∏_{t=i₀}^{j₀} r t) ^ 2`. -/
theorem kz_minkowski_interval_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (hn : Module.finrank ℝ E = n) (b : Basis (Fin n) ℤ L) (hb : IsKZBasis L b)
    (i₀ j₀ : Fin n) (hij : i₀ ≤ j₀) :
    let r : Fin n → ℝ := fun t => ‖InnerProductSpace.gramSchmidt ℝ (fun s => (b s : E)) t‖
    let m : ℕ := (j₀ : ℕ) - (i₀ : ℕ) + 1
    r i₀ ^ (2 * m) ≤ (m : ℝ) ^ m * (∏ t ∈ Finset.Icc i₀ j₀, r t) ^ 2 := by
  intro r m
  have hm_pos : 0 < m := by omega
  have hr_pos : ∀ t : Fin n, 0 < r t := fun t => kz_gramSchmidt_pos L b t
  let bℝ : Basis (Fin n) ℝ E := b.ofZLatticeBasis ℝ L
  have hfun : (fun s => (b s : E)) = ⇑bℝ := funext fun s => (b.ofZLatticeBasis_apply ℝ L s).symm
  have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by rw [hn, Fintype.card_fin]
  let e : OrthonormalBasis (Fin n) ℝ E := InnerProductSpace.gramSchmidtOrthonormalBasis hcard bℝ
  let ι : Fin m → Fin n := fun k => ⟨(i₀ : ℕ) + k, by
    have : (j₀ : ℕ) < n := j₀.2
    omega⟩
  have hι_strictMono : StrictMono ι := fun a b hab => by
    simp only [ι, Fin.lt_def] at hab ⊢
    omega
  have hι_mem : ∀ k : Fin m, ι k ∈ Finset.Icc i₀ j₀ := fun k => by
    simp only [Finset.mem_Icc, Fin.le_def, ι]
    have : (i₀ : ℕ) ≤ j₀ := hij
    omega
  have hIcc_eq : Finset.Icc i₀ j₀ = Finset.univ.image ι := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and, Fin.le_def, Fin.ext_iff,
      ι]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨(t : ℕ) - (i₀ : ℕ), by dsimp only [m]; omega⟩, ?_⟩
      change (i₀ : ℕ) + ((t : ℕ) - (i₀ : ℕ)) = (t : ℕ)
      omega
    · rintro ⟨k, hk⟩
      omega
  have hprod_eq : ∏ t ∈ Finset.Icc i₀ j₀, r t = ∏ k : Fin m, r (ι k) := by
    rw [hIcc_eq, Finset.prod_image (fun a _ b _ h => hι_strictMono.injective h)]
  -- Coordinate projection `x ↦ (⟪e (ι l), x⟫)_{l < m}` into `Fin m → ℝ`.
  let proj : E →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x l => ⟪e (ι l), x⟫
      map_add' := fun x y => funext fun l => inner_add_right _ _ _
      map_smul' := fun c x => funext fun l => inner_smul_right _ _ _ }
  let v : Fin m → (Fin m → ℝ) := fun k => proj (bℝ (ι k))
  let A : Matrix (Fin m) (Fin m) ℝ := (Matrix.of v)ᵀ
  have hA_tri : A.IsUpperTriangular := by
    intro l k hkl
    change ⟪e (ι l), bℝ (ι k)⟫ = 0
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard bℝ (hι_strictMono hkl)
  have hA_diag : ∀ k : Fin m, A k k = r (ι k) := fun k => by
    change ⟪e (ι k), bℝ (ι k)⟫ = r (ι k)
    dsimp only [r]
    rw [hfun]
    exact InnerProductSpace.inner_gramSchmidtOrthonormalBasis_eq_norm hcard bℝ (ι k)
  have hA_det : A.det = ∏ k : Fin m, r (ι k) := by
    rw [Matrix.det_of_isUpperTriangular hA_tri]
    exact Finset.prod_congr rfl fun k _ => hA_diag k
  have hA_det_pos : 0 < A.det := by
    rw [hA_det]
    exact Finset.prod_pos fun k _ => hr_pos (ι k)
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.2 hA_det_pos.ne'
  let eA : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap A.toLin' (A⁻¹).toLin'
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv A hA_unit, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul A hA_unit, Matrix.toLin'_one])
  let bv : Basis (Fin m) ℝ (Fin m → ℝ) := (Pi.basisFun ℝ (Fin m)).map eA
  have hbv_eq : ∀ k : Fin m, bv k = v k := fun k => by
    ext l
    simp [bv, eA, Matrix.mulVec_single, A]
  have hdet_bv : |(Matrix.of bv).det| = ∏ k : Fin m, r (ι k) := by
    have hof : Matrix.of bv = Matrix.of v := by ext k l; exact congrFun (hbv_eq k) l
    rw [hof, ← Matrix.det_transpose, show (Matrix.of v)ᵀ = A from rfl, hA_det, abs_of_pos]
    exact Finset.prod_pos fun k _ => hr_pos (ι k)
  by_contra! hgt
  let c : ℝ := r i₀ / Real.sqrt (m : ℝ)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_real_pos
  have hc_pos : 0 < c := div_pos (hr_pos i₀) hsqrt_pos
  let Q : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Ioo (-c) c
  have hQ_symm : ∀ y ∈ Q, -y ∈ Q := fun y hy l _ => by
    have hl := hy l (Set.mem_univ l)
    exact ⟨neg_lt_neg hl.2, neg_lt.1 hl.1⟩
  have hQ_conv : Convex ℝ Q := convex_pi fun _ _ => convex_Ioo (-c) c
  have hvol_F : MeasureTheory.volume (ZSpan.fundamentalDomain bv) =
      ENNReal.ofReal (∏ k : Fin m, r (ι k)) := by
    rw [ZSpan.volume_fundamentalDomain bv, hdet_bv]
  have hvol_Q : MeasureTheory.volume Q = ENNReal.ofReal ((2 * c) ^ m) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * c)]
  have hvol_lt :
      MeasureTheory.volume (ZSpan.fundamentalDomain bv) * 2 ^ Module.finrank ℝ (Fin m → ℝ) <
        MeasureTheory.volume Q := by
    rw [hvol_F, hvol_Q, finrank_fintype_fun_eq_card, Fintype.card_fin]
    have h2 : (2 : ENNReal) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow (by positivity)]
      norm_num
    rw [h2, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => (hr_pos (ι k)).le)]
    refine ENNReal.ofReal_lt_ofReal_iff (pow_pos (mul_pos zero_lt_two hc_pos) m) |>.2 ?_
    have hLHS_nn : 0 ≤ (∏ k : Fin m, r (ι k)) * (2 : ℝ) ^ m := by positivity
    have hRHS_nn : 0 ≤ (2 * c) ^ m := by positivity
    rw [← sq_lt_sq₀ hLHS_nn hRHS_nn]
    have hpow_sqrt : (Real.sqrt (m : ℝ)) ^ (2 * m) = (m : ℝ) ^ m := by
      rw [pow_mul, Real.sq_sqrt hm_real_pos.le]
    have hLHS_sq : ((∏ k : Fin m, r (ι k)) * (2 : ℝ) ^ m) ^ 2 =
        (2 : ℝ) ^ (2 * m) * (∏ t ∈ Finset.Icc i₀ j₀, r t) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, hprod_eq, mul_comm]
    have hRHS_sq : ((2 * c) ^ m) ^ 2 =
        ((2 : ℝ) ^ (2 * m) * r i₀ ^ (2 * m)) / (m : ℝ) ^ m := by
      dsimp only [c]
      rw [← pow_mul, mul_comm m 2, mul_div_assoc', div_pow, mul_pow, hpow_sqrt]
    rw [hLHS_sq, hRHS_sq, lt_div_iff₀ (pow_pos hm_real_pos m)]
    have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    nlinarith [hgt]
  have hfull_span : IsZLattice ℝ (Submodule.span ℤ (Set.range bv)) := ⟨ZSpan.span_top bv⟩
  have : Countable (Submodule.span ℤ (Set.range bv)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range bv)))
  have fund := ZSpan.isAddFundamentalDomain' bv MeasureTheory.volume
  obtain ⟨⟨y, hyΛ⟩, hy0, hyQ⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      fund hQ_symm hQ_conv hvol_lt
  have hy_ne : y ≠ 0 := fun h => hy0 (Subtype.ext h)
  choose d hd using fun k : Fin m => (bv.mem_span_iff_repr_mem ℤ y).1 hyΛ k
  have hy_sum : y = ∑ k : Fin m, (d k : ℝ) • bv k := by
    calc
      y = ∑ k : Fin m, bv.repr y k • bv k := (bv.sum_repr y).symm
      _ = ∑ k : Fin m, (d k : ℝ) • bv k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← hd k]
          rfl
  let x : L := ∑ k : Fin m, d k • b (ι k)
  have hproj_x : proj (x : E) = y := by
    have hxE : (x : E) = ∑ k : Fin m, (d k : ℝ) • bℝ (ι k) := by
      simp [x, SetLike.val_smul, bℝ, ← Int.cast_smul_eq_zsmul ℝ]
    rw [hxE, map_sum]
    simp only [map_smul, hy_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hbv_eq k]
  let U : Submodule ℝ E := prefixSpan (fun s => (b s : E)) i₀
  have : U.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let z : E := ∑ k : Fin m, y k • e (ι k)
  have hz_proj : Uᗮ.starProjection (x : E) = z := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        simp [inner_add_left, ha, hb]) (fun r a _ ha => by
        simp [inner_smul_left, ha]) hu
      rintro _ ⟨t, ht, rfl⟩
      rw [hfun]
      simp only [z, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun k _ => ?_
      have htk : t < ι k := lt_of_lt_of_le ht (by simp [Fin.le_def, ι])
      have hinner : ⟪e (ι k), bℝ t⟫ = 0 :=
        InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard bℝ htk
      rw [real_inner_comm, hinner, mul_zero]
    · rw [Submodule.orthogonal_orthogonal]
      have hx_expand : (x : E) = ∑ s : Fin n, ⟪e s, (x : E)⟫ • e s :=
        (e.sum_repr' (x : E)).symm
      have habove : ∀ s : Fin n, j₀ < s → ⟪e s, (x : E)⟫ = 0 := fun s hs => by
        have hxE : (x : E) = ∑ k : Fin m, (d k : ℝ) • bℝ (ι k) := by
          simp [x, SetLike.val_smul, bℝ, ← Int.cast_smul_eq_zsmul ℝ]
        rw [hxE, inner_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hks : ι k < s := lt_of_le_of_lt (Finset.mem_Icc.1 (hι_mem k)).2 hs
        rw [inner_smul_right, InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular
          hcard bℝ hks, mul_zero]
      have hsplit_sum : ∑ s : Fin n, ⟪e s, (x : E)⟫ • e s =
          (∑ s ∈ Finset.Iio i₀, ⟪e s, (x : E)⟫ • e s) + z := by
        have hpart : (Finset.univ : Finset (Fin n)) =
            Finset.Iio i₀ ∪ (Finset.Icc i₀ j₀ ∪ Finset.Ioi j₀) := by
          ext s
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_Icc,
            Finset.mem_Ioi, true_iff]
          by_cases h1 : s < i₀
          · exact Or.inl h1
          · by_cases h2 : s ≤ j₀
            · exact Or.inr (Or.inl ⟨not_lt.1 h1, h2⟩)
            · exact Or.inr (Or.inr (not_le.1 h2))
        have hdisj1 : Disjoint (Finset.Iio i₀) (Finset.Icc i₀ j₀ ∪ Finset.Ioi j₀) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioi] at hs1 hs2
          omega
        have hdisj2 : Disjoint (Finset.Icc i₀ j₀) (Finset.Ioi j₀) := by
          rw [Finset.disjoint_left]
          intro s hs1 hs2
          simp only [Finset.mem_Icc, Finset.mem_Ioi] at hs1 hs2
          omega
        rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
        have hzero_tail : ∑ s ∈ Finset.Ioi j₀, ⟪e s, (x : E)⟫ • e s = 0 :=
          Finset.sum_eq_zero fun s hs => by rw [habove s (Finset.mem_Ioi.1 hs), zero_smul]
        have hmid : ∑ s ∈ Finset.Icc i₀ j₀, ⟪e s, (x : E)⟫ • e s = z := by
          rw [hIcc_eq, Finset.sum_image (fun a _ b _ h => hι_strictMono.injective h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcomp : ⟪e (ι k), (x : E)⟫ = y k := by
            rw [← hproj_x]
            rfl
          rw [hcomp]
        rw [hzero_tail, add_zero, hmid]
      rw [hx_expand, hsplit_sum, add_sub_cancel_right]
      refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
      have hes : InnerProductSpace.gramSchmidtNormed ℝ bℝ s ≠ 0 := by
        have hgn := InnerProductSpace.gramSchmidt_ne_zero s bℝ.linearIndependent
        simpa [InnerProductSpace.gramSchmidtNormed, smul_eq_zero, norm_eq_zero] using hgn
      have he_eq : e s =
          ‖InnerProductSpace.gramSchmidt ℝ bℝ s‖⁻¹ • InnerProductSpace.gramSchmidt ℝ bℝ s := by
        rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard hes,
          InnerProductSpace.gramSchmidtNormed]
        rfl
      rw [he_eq]
      refine Submodule.smul_mem _ _ ?_
      have hmem := InnerProductSpace.gramSchmidt_mem_span ℝ bℝ (le_refl s)
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, lt_of_le_of_lt ht (Finset.mem_Iio.1 hs), (b.ofZLatticeBasis_apply ℝ L t).symm⟩
  have hz_nz : z ≠ 0 := by
    intro hz0
    apply hy_ne
    ext k
    have hk := congrArg (fun w : E => ⟪e (ι k), w⟫) hz0
    simp only [z, inner_sum, inner_smul_right, inner_zero_right] at hk
    rw [Finset.sum_eq_single k (fun l _ hlk => by
      have hne : ι k ≠ ι l := fun h => hlk (hι_strictMono.injective h).symm
      simp [e.inner_eq_ite, hne])
      (fun hk_mem => absurd (Finset.mem_univ k) hk_mem)] at hk
    simpa [e.inner_eq_ite] using hk
  have hz_proj_nz : Uᗮ.starProjection (x : E) ≠ 0 := by rw [hz_proj]; exact hz_nz
  have hkz := hb i₀ x hz_proj_nz
  have hz_norm_sq : ‖z‖ ^ 2 = ∑ k : Fin m, y k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [z]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hlk => by
      have hne : ι l ≠ ι k := fun h => hlk (hι_strictMono.injective h)
      simp [e.inner_eq_ite, hne])
      (fun hk_mem => absurd (Finset.mem_univ k) hk_mem)]
    simp [← sq]
  have hy_bound : ∑ k : Fin m, y k ^ 2 < r i₀ ^ 2 := by
    have hterm : ∀ k : Fin m, y k ^ 2 < c ^ 2 := fun k => by
      have hk_mem := hyQ k (Set.mem_univ k)
      have habs : |y k| < c := abs_lt.2 hk_mem
      have := sq_lt_sq' (by linarith [abs_nonneg (y k), habs]) habs
      simpa [sq_abs] using this
    have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
    calc
      ∑ k : Fin m, y k ^ 2 < ∑ _k : Fin m, c ^ 2 :=
        Finset.sum_lt_sum (fun k _ => (hterm k).le) ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hterm _⟩
      _ = (m : ℝ) * c ^ 2 := by simp
      _ = r i₀ ^ 2 := by
        dsimp only [c]
        rw [div_pow, Real.sq_sqrt hm_real_pos.le]
        field_simp [hm_real_pos.ne']
  have hz_lt : ‖z‖ < r i₀ := by
    have hz_sq_lt : ‖z‖ ^ 2 < r i₀ ^ 2 := by linarith
    nlinarith [norm_nonneg z, (hr_pos i₀).le]
  rw [hz_proj] at hkz
  linarith

private lemma inv_le_log_div_sub_one (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := div_pos hk_pos hk1_pos
  have hexp := Real.add_one_le_exp (Real.log ((k : ℝ) / ((k : ℝ) + 1)))
  rw [Real.exp_log hdiv_pos, Real.log_div hk_pos.ne' hk1_pos.ne'] at hexp
  have h1 : (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
    field_simp [hk1_pos.ne']
    ring
  linarith

private lemma harmonic_sum_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ a ∈ Finset.Icc 1 k, (1 : ℝ) / (a : ℝ) ≤ 1 + Real.log (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep := inv_le_log_div_sub_one k hk
    push_cast at hstep ⊢
    linarith

/-- **Schnorr–Seysen ratio bound on Gram–Schmidt norms of a KZ basis.**
For every `i ≤ j`, `r i / r j ≤ seysenConst n = exp (2 * (log (2 * n)) ^ 2)`. -/
theorem kz_gramSchmidt_ratio_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (hn_pos : 0 < n) (hn : Module.finrank ℝ E = n)
    (b : Basis (Fin n) ℤ L) (hb : IsKZBasis L b) (i₀ j₀ : Fin n) (hij : i₀ ≤ j₀) :
    let r : Fin n → ℝ := fun t => ‖InnerProductSpace.gramSchmidt ℝ (fun s => (b s : E)) t‖
    r i₀ / r j₀ ≤ seysenConst n := by
  intro r
  have hr_pos : ∀ t : Fin n, 0 < r t := fun t => kz_gramSchmidt_pos L b t
  by_cases heq : i₀ = j₀
  · subst heq
    rw [div_self (hr_pos i₀).ne']
    exact seysenConst_one_ge_one.trans (seysenConst_mono le_rfl hn_pos)
  have hij_lt : i₀ < j₀ := lt_of_le_of_ne hij heq
  set iN : ℕ := (i₀ : ℕ)
  set jN : ℕ := (j₀ : ℕ)
  set T : ℕ := jN - iN
  have hT_pos : 1 ≤ T := by
    have : iN < jN := hij_lt
    omega
  have hTn : T + 1 ≤ n := by
    have : jN < n := j₀.2
    omega
  let u : ℕ → ℝ := fun k =>
    if hk : jN - k < n then Real.log (r ⟨jN - k, hk⟩) else 0
  have hu_at : ∀ k : ℕ, k ≤ jN → (hk : jN - k < n) → u k = Real.log (r ⟨jN - k, hk⟩) :=
    fun k _ hk => by simp [u, hk]
  have hu0 : u 0 = Real.log (r j₀) := by
    have hlt : jN - 0 < n := by simp [jN]
    rw [hu_at 0 (Nat.zero_le _) hlt]
    simp [jN]
  have huT : u T = Real.log (r i₀) := by
    have hle : T ≤ jN := by omega
    have hlt : jN - T < n := by have : iN < n := i₀.2; omega
    rw [hu_at T hle hlt]
    refine congrArg Real.log (congrArg r ?_)
    ext; simp only [iN, jN, T]; omega
  let W : ℕ → ℝ := fun a => ∑ k ∈ Finset.range (a + 1), u k
  have hmink_step : ∀ a : ℕ, a ≤ T →
      u a ≤ W a / ((a : ℝ) + 1) + (1 / 2 : ℝ) * Real.log ((a : ℝ) + 1) := by
    intro a haT
    have ha_le_jN : a ≤ jN := by omega
    have hja_lt : jN - a < n := by have : jN < n := j₀.2; omega
    let ia : Fin n := ⟨jN - a, hja_lt⟩
    have hia_le : ia ≤ j₀ := by simp [Fin.le_def, ia, jN]
    have hm_eq : (j₀ : ℕ) - (ia : ℕ) + 1 = a + 1 := by simp [ia, jN]; omega
    have hbound : r ia ^ (2 * (a + 1)) ≤
        ((a + 1 : ℕ) : ℝ) ^ (a + 1) * (∏ t ∈ Finset.Icc ia j₀, r t) ^ 2 := by
      have hb0 := kz_minkowski_interval_bound L hn b hb ia j₀ hia_le
      dsimp only at hb0
      rwa [hm_eq] at hb0
    have hIcc_eq : Finset.Icc ia j₀ =
        (Finset.range (a + 1)).image (fun k => ⟨jN - k, by have : jN < n := j₀.2; omega⟩) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, Fin.le_def, Fin.ext_iff, ia, jN]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨jN - t, by omega, by omega⟩
      · rintro ⟨k, hk, hkt⟩
        omega
    have hinj : Set.InjOn (fun k => (⟨jN - k, by have : jN < n := j₀.2; omega⟩ : Fin n))
        (Finset.range (a + 1) : Set ℕ) := fun k₁ hk₁ k₂ hk₂ h => by
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hval := congrArg Fin.val h
      simp only at hval
      omega
    have hsum_log : ∑ t ∈ Finset.Icc ia j₀, Real.log (r t) = W a := by
      rw [hIcc_eq, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ jN := by
        rw [Finset.mem_range] at hk
        omega
      have hk_lt : jN - k < n := by have : jN < n := j₀.2; omega
      exact (hu_at k hk_le hk_lt).symm
    have hLHS_pos : 0 < r ia ^ (2 * (a + 1)) := pow_pos (hr_pos ia) _
    have hprod_pos : 0 < ∏ t ∈ Finset.Icc ia j₀, r t :=
      Finset.prod_pos fun t _ => hr_pos t
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hlog_le := Real.log_le_log hLHS_pos hbound
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_prod (fun t _ => (hr_pos t).ne'), hsum_log] at hlog_le
    push_cast at hlog_le
    have hria_u : Real.log (r ia) = u a := (hu_at a ha_le_jN hja_lt).symm
    rw [hria_u] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le (by positivity : 0 ≤ 2 * ((a : ℝ) + 1))
    have hL : (2 * ((a : ℝ) + 1) * u a) / (2 * ((a : ℝ) + 1)) = u a := by
      field_simp [ha1_pos.ne']
    have hR : (((a : ℝ) + 1) * Real.log ((a : ℝ) + 1) + 2 * W a) / (2 * ((a : ℝ) + 1)) =
        W a / ((a : ℝ) + 1) + (1 / 2 : ℝ) * Real.log ((a : ℝ) + 1) := by
      field_simp [ha1_pos.ne']
      ring
    rwa [hL, hR] at hdiv
  have hW_step : ∀ a : ℕ, 1 ≤ a → a ≤ T →
      W a / ((a : ℝ) + 1) - W (a - 1) / (a : ℝ) ≤
        Real.log ((a : ℝ) + 1) / (2 * (a : ℝ)) := by
    intro a ha1 haT
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 ha1
    have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hW_rec : W a = W (a - 1) + u a := by
      dsimp only [W]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      rw [Nat.succ_sub_one, Finset.sum_range_succ]
    have hm := hmink_step a haT
    rw [hW_rec] at hm ⊢
    have hm_mul : ((a : ℝ) + 1) * u a ≤ W (a - 1) + u a + (((a : ℝ) + 1) / 2) * Real.log ((a : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hm ha1_pos.le
      have h2 : ((a : ℝ) + 1) * ((W (a - 1) + u a) / ((a : ℝ) + 1) +
          1 / 2 * Real.log ((a : ℝ) + 1)) =
          W (a - 1) + u a + (((a : ℝ) + 1) / 2) * Real.log ((a : ℝ) + 1) := by
        field_simp [ha1_pos.ne']
      linarith
    have hm_sub : (a : ℝ) * u a - W (a - 1) ≤ (((a : ℝ) + 1) / 2) * Real.log ((a : ℝ) + 1) := by
      linarith
    have hdiff_id : (W (a - 1) + u a) / ((a : ℝ) + 1) - W (a - 1) / (a : ℝ) =
        ((a : ℝ) * u a - W (a - 1)) / ((a : ℝ) * ((a : ℝ) + 1)) := by
      field_simp [ha_pos.ne', ha1_pos.ne']
      ring
    rw [hdiff_id]
    calc
      ((a : ℝ) * u a - W (a - 1)) / ((a : ℝ) * ((a : ℝ) + 1))
        ≤ ((((a : ℝ) + 1) / 2) * Real.log ((a : ℝ) + 1)) / ((a : ℝ) * ((a : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hm_sub (by positivity)
      _ = Real.log ((a : ℝ) + 1) / (2 * (a : ℝ)) := by
            field_simp [ha_pos.ne', ha1_pos.ne']
  have hW_tele : ∀ k : ℕ, k ≤ T →
      W k / ((k : ℝ) + 1) - W 0 ≤
        ∑ a ∈ Finset.Icc 1 k, Real.log ((a : ℝ) + 1) / (2 * (a : ℝ)) := by
    intro k hkT
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := hW_step (k + 1) hk1 hkT
      have ih' := ih (by omega)
      push_cast at hstep ⊢
      linarith
  have hW0 : W 0 = u 0 := by simp [W]
  have hsum_log_bound :
      ∑ a ∈ Finset.Icc 1 T, Real.log ((a : ℝ) + 1) / (2 * (a : ℝ)) ≤
        (1 / 2 : ℝ) * Real.log (n : ℝ) * (1 + Real.log (T : ℝ)) := by
    have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn_pos)
    have hterm_le : ∀ a ∈ Finset.Icc 1 T,
        Real.log ((a : ℝ) + 1) / (2 * (a : ℝ)) ≤
          ((1 / 2 : ℝ) * Real.log (n : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.2 ha.1
      have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have han : (a : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : a + 1 ≤ n)
      have hlog_le : Real.log ((a : ℝ) + 1) ≤ Real.log (n : ℝ) := Real.log_le_log ha1_pos han
      calc
        Real.log ((a : ℝ) + 1) / (2 * (a : ℝ))
          ≤ Real.log (n : ℝ) / (2 * (a : ℝ)) := div_le_div_of_nonneg_right hlog_le (by positivity)
        _ = ((1 / 2 : ℝ) * Real.log (n : ℝ)) * ((1 : ℝ) / (a : ℝ)) := by ring
    calc
      ∑ a ∈ Finset.Icc 1 T, Real.log ((a : ℝ) + 1) / (2 * (a : ℝ))
        ≤ ∑ a ∈ Finset.Icc 1 T, ((1 / 2 : ℝ) * Real.log (n : ℝ)) * ((1 : ℝ) / (a : ℝ)) :=
            Finset.sum_le_sum hterm_le
      _ = ((1 / 2 : ℝ) * Real.log (n : ℝ)) * ∑ a ∈ Finset.Icc 1 T, ((1 : ℝ) / (a : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ ((1 / 2 : ℝ) * Real.log (n : ℝ)) * (1 + Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le T hT_pos) (by positivity)
  have huT_bound : u T - u 0 ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 + Real.log (n : ℝ)) := by
    have hmT := hmink_step T le_rfl
    have htele := hW_tele T le_rfl
    rw [hW0] at htele
    have hT_pos_real : (0 : ℝ) < T := Nat.cast_pos.2 hT_pos
    have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hT1_le : (T : ℝ) + 1 ≤ n := by exact_mod_cast hTn
    have hT_le : (T : ℝ) ≤ n := by exact_mod_cast (by omega : T ≤ n)
    have hlogT1 : Real.log ((T : ℝ) + 1) ≤ Real.log (n : ℝ) := Real.log_le_log hT1_pos hT1_le
    have hlogT : Real.log (T : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hT_pos_real hT_le
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn_pos)
    calc
      u T - u 0 ≤ (W T / ((T : ℝ) + 1) - u 0) + (1 / 2 : ℝ) * Real.log ((T : ℝ) + 1) := by
          linarith
      _ ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) * (1 + Real.log (T : ℝ)) +
            (1 / 2 : ℝ) * Real.log ((T : ℝ) + 1) := add_le_add (htele.trans hsum_log_bound) le_rfl
      _ ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) * (1 + Real.log (n : ℝ)) +
            (1 / 2 : ℝ) * Real.log (n : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlogT) (by positivity))
            (mul_le_mul_of_nonneg_left hlogT1 (by positivity))
      _ = (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 + Real.log (n : ℝ)) := by ring
  have hquad : (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 + Real.log (n : ℝ)) ≤
      2 * (Real.log (2 * (n : ℝ))) ^ 2 := by
    have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2n_eq : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
      Real.log_mul two_ne_zero hn_pos_real.ne'
    have h1 : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) := by linarith
    have h2 : 2 + Real.log (n : ℝ) ≤ 4 * Real.log (2 * (n : ℝ)) := by linarith
    have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := by linarith
    calc
      (1 / 2 : ℝ) * Real.log (n : ℝ) * (2 + Real.log (n : ℝ))
        ≤ (1 / 2 : ℝ) * Real.log (2 * (n : ℝ)) * (4 * Real.log (2 * (n : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
      _ = 2 * (Real.log (2 * (n : ℝ))) ^ 2 := by ring
  have hlog_div : Real.log (r i₀ / r j₀) ≤ 2 * (Real.log (2 * (n : ℝ))) ^ 2 := by
    rw [Real.log_div (hr_pos i₀).ne' (hr_pos j₀).ne', ← huT, ← hu0]
    exact huT_bound.trans hquad
  calc
    r i₀ / r j₀ = Real.exp (Real.log (r i₀ / r j₀)) :=
      (Real.exp_log (div_pos (hr_pos i₀) (hr_pos j₀))).symm
    _ ≤ seysenConst n := Real.exp_le_exp.2 hlog_div

end MinkowskiAndTelescoping

end Lib.Seysen
