module

public import New.Reduction.Lattices.TwistedLattice
public import New.Reduction.Lattices.AvgHeights
import Lib.General.LinearAlgebra.MinorProducts
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Averaged twisted lattices: signed finite-level index, covolume functions, and the lattice bound

This file generalizes the index, covolume, and Gram-determinant inequality of
`New/Reduction/Lattices/TwistedLattice.lean` to finite-level, signed place-dependent exponents
(`H1 §2`), building on `New.AvgHeightLe` (`New/Reduction/Lattices/AvgHeights.lean`).

* `New.TwistedLattice.CarriesC`: carrying a family over `ℂ` (not just `𝒪_ι`) into an
  `𝒪_ι`-submodule with signed loss `a : ℝ`.
* `New.TwistedLattice.AvgIndexLe`: averaged index bound with finite-level signed losses `a l`
  and tail threshold `T₀ : Finset Nat.Primes`.
* `New.TwistedLattice.CovFn`: finite-level covolume function `c : (k →ₐ[ℚ] ℂ) → ℝ` bounding
  `‖det formGram(G, conjCoord σ ∘ y)‖ ≤ exp (c (restrictTo k σ))`.
* `New.TwistedLattice.IndexLe.toAvgIndexLe`, `New.TwistedLattice.CovolumeLe.toCovFn`: uniform
  bounds imply averaged bounds.
* `New.TwistedLattice.AvgIndexLe.{mono, of_comp_equiv, sumElim, smul}`,
  `New.TwistedLattice.avgIndexLe_card_mul`, `New.TwistedLattice.avgIndexLe_of_colengthDvd`,
  `New.TwistedLattice.CovFn.sumElim`, `New.TwistedLattice.covFn_of_normSqAt_le`: calculus
  (H1 Lemma 2.3).
* `New.TwistedLattice.CovFn.norm_map_det_gram_le`: conjugates of Gram determinants (H1 Lemma 2.4).
* `New.TwistedLattice.heightLe_pow_mul_det_gram_avg`: averaged height of Gram determinants
  (H1 Lemma 2.5).
* `New.TwistedLattice.heightLe_volume_div_avg`,
  `New.TwistedLattice.covolume_add_index_nonneg_avg`: averaged forward volume height and the
  averaged covolume-plus-index inequality (H1 Theorem 2.6).

## Relation to the literature

Replacing uniform bounds by finite-level averages over embeddings turns the lattice comparison into
an Arakelov slope inequality independent of a choice of field of definition. Related work: Bost,
*Algebraic leaves of algebraic foliations over number fields*, 2001; Gaudron, *Pentes des fibrés
vectoriels adéliques sur un corps global*, 2006.
-/

@[expose] public section

noncomputable section

namespace New

namespace TwistedLattice

open Finset Matrix Module Real Submodule InnerProductSpace IntermediateField ComplexOrder TauCeti

/-! ### Carrying over `ℂ` with signed loss (H1 Definition 2.1) -/

/-- The square matrix `u` over `ℂ` carries the family `y` into the `𝒪_ι`-submodule `M` with signed
loss `a : ℝ`: the combinations `∑ u_ik y_k` lie in `M`, and `‖ι (det u)‖ ≥ l ^ (-a)`. The
`𝒪_ι`-module structure on `W` is the restriction of `[Module ℂ W]`, so `IsScalarTower ι.integers ℂ W`
holds canonically. -/
structure CarriesC (ι : PrimePadicIso) {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W]
    [Module ℂ W] (u : Matrix S S ℂ) (y : S → W) (M : Submodule ι.integers W) (a : ℝ) : Prop where
  /-- `‖ι (det u)‖ ≥ l ^ (-a)`: the valuation of `det u` at `ι ∣ l` is at most `a`. -/
  le_norm_det : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso u.det‖
  /-- The combinations `∑ u_ik y_k` lie in `M`. -/
  sum_smul_mem (i : S) : ∑ k : S, u i k • y k ∈ M

namespace CarriesC

/-- An integral carrying matrix (`PrimePadicIso.Carries`) is a complex carrying matrix
(`CarriesC`) after mapping entries along `𝒪_ι ↪ ℂ`. -/
lemma of_carries {ι : PrimePadicIso} {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W]
    [Module ℂ W] {M : Submodule ι.integers W} {u : Matrix S S ι.integers} {y : S → W} {a : ℝ}
    (hu : ι.Carries u y M a) :
    CarriesC ι (u.map (↑)) y M a where
  le_norm_det := by
    have hdet : (u.map (↑) : Matrix S S ℂ).det = u.det := (ι.integers.subtype.map_det u).symm
    rw [hdet]
    exact hu.le_norm_det
  sum_smul_mem i := by
    change ∑ k : S, u i k • y k ∈ M
    exact hu.sum_smul_mem i

/-- Monotonicity of `CarriesC` in the loss `a`. -/
lemma mono {ι : PrimePadicIso} {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W]
    [Module ℂ W] {M : Submodule ι.integers W} {u : Matrix S S ℂ} {y : S → W} {a a' : ℝ}
    (hu : CarriesC ι u y M a) (ha : a ≤ a') :
    CarriesC ι u y M a' where
  le_norm_det :=
    (rpow_le_rpow_of_exponent_le (mod_cast (Fact.out : ι.prime.Prime).one_le) (neg_le_neg ha)).trans
      hu.le_norm_det
  sum_smul_mem := hu.sum_smul_mem

/-- Block-diagonal carrying matrices add signed losses on `Sum.elim y y'`. -/
lemma fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ℂ W]
    {M : Submodule ι.integers W} {u : Matrix S S ℂ} {u' : Matrix S' S' ℂ}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : CarriesC ι u y M a) (hu' : CarriesC ι u' y' M a') :
    CarriesC ι (Matrix.fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') where
  le_norm_det := by
    rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast (Fact.out : ι.prime.Prime).pos), map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  sum_smul_mem := by
    rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using hu'.sum_smul_mem i

/-- Scaling a carried family by a nonzero complex scalar `c` with `‖ι c‖ ≤ l ^ b` shifts the loss
by `#S · b` (H1 Lemma 2.3, scaling). -/
lemma smul {ι : PrimePadicIso} {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W]
    [Module ℂ W] {M : Submodule ι.integers W} {u : Matrix S S ℂ} {y : S → W} {a b : ℝ} {c : ℂ}
    (hc : c ≠ 0) (hc_norm : ‖ι.iso c‖ ≤ ((ι.prime : ℕ) : ℝ) ^ b)
    (hu : CarriesC ι u y M a) :
    CarriesC ι (c⁻¹ • u) (fun i ↦ c • y i) M (a + Fintype.card S * b) where
  le_norm_det := by
    set l : ℕ := (ι.prime : ℕ)
    have hl_pos : (0 : ℝ) < l := mod_cast (Fact.out : ι.prime.Prime).pos
    have hc_pos : 0 < ‖ι.iso c‖ := norm_pos_iff.2 ((map_ne_zero_iff ι.iso ι.iso.injective).2 hc)
    have h_inv : (l : ℝ) ^ (-b) ≤ ‖ι.iso c‖⁻¹ := by
      rw [rpow_neg hl_pos.le]
      exact inv_anti₀ hc_pos hc_norm
    have h_pow : (l : ℝ) ^ (-(Fintype.card S * b)) ≤ ‖ι.iso c‖⁻¹ ^ Fintype.card S := by
      calc (l : ℝ) ^ (-(Fintype.card S * b))
          = ((l : ℝ) ^ (-b)) ^ Fintype.card S := by
            rw [← rpow_natCast, ← rpow_mul hl_pos.le]
            ring_nf
        _ ≤ ‖ι.iso c‖⁻¹ ^ Fintype.card S := pow_le_pow_left₀ (by positivity) h_inv _
    rw [Matrix.det_smul, map_mul, map_pow, map_inv₀, norm_mul, norm_pow, norm_inv,
      neg_add, rpow_add hl_pos, mul_comm ((l : ℝ) ^ (-a))]
    exact mul_le_mul h_pow hu.le_norm_det (by positivity) (by positivity)
  sum_smul_mem i := by
    have h_eq : ∑ k : S, (c⁻¹ • u) i k • (c • y k) = ∑ k : S, u i k • y k := by
      refine sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.smul_apply, smul_smul, mul_comm c⁻¹ (u i k), mul_assoc, inv_mul_cancel₀ hc]
    rw [h_eq]
    exact hu.sum_smul_mem i

/-- Equivalent form of `CarriesC.smul`: if `u` carries `c⁻¹ • y` with loss `a` and
`‖ι c‖ ≤ l ^ b`, then `c⁻¹ • u` carries `y` with loss `a + #S · b`. -/
lemma of_inv_smul {ι : PrimePadicIso} {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W]
    [Module ℂ W] {M : Submodule ι.integers W} {u : Matrix S S ℂ} {y : S → W} {a b : ℝ} {c : ℂ}
    (hc : c ≠ 0) (hc_norm : ‖ι.iso c‖ ≤ ((ι.prime : ℕ) : ℝ) ^ b)
    (hu : CarriesC ι u (fun i ↦ c⁻¹ • y i) M a) :
    CarriesC ι (c⁻¹ • u) y M (a + Fintype.card S * b) := by
  simpa [smul_smul, mul_inv_cancel₀ hc] using hu.smul hc hc_norm

end CarriesC

/-! ### Averaged index (H1 Definition 2.1, Lemma 2.3) -/

section AvgIndex

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

/-- **Averaged index** (H1 Definition 2.1): the family `y` has averaged index at most `δ` if there
are a finite-dimensional subfield `k ⊆ ℂ`, signed finite-level loss functions `a l`, and a finite
threshold set `T₀` of primes such that at every `ι ∣ l` some complex matrix carries `y` into
`L.integralVectors ι` with loss `a l (restrictTo k ι.iso)`, and
`∑_{l ∈ T} avgOver k (a l) * log l ≤ δ` for every finite set `T ⊇ T₀`. -/
def AvgIndexLe (y : S → V) (δ : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k)
    (a : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ) (T₀ : Finset Nat.Primes),
    (∀ ι : PrimePadicIso, ∃ u : Matrix S S ℂ,
      CarriesC ι u y (L.integralVectors ι) (a ι.toPrimes (restrictTo k ι.iso))) ∧
    ∀ T : Finset Nat.Primes, T₀ ⊆ T → ∑ l ∈ T, avgOver k (a l) * Real.log (l : ℕ) ≤ δ

variable {L}

/-- Every uniform index bound (`IndexLe`) yields an averaged index bound (`AvgIndexLe`) of level
`ℚ` (`⊥`) with empty tail threshold `T₀ = ∅`. -/
lemma IndexLe.toAvgIndexLe {y : S → V} {δ : ℝ} (hy : L.IndexLe y δ) : L.AvgIndexLe y δ := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hy
  refine ⟨⊥, inferInstance, fun l _ ↦ e l, ∅, fun ι ↦ ?_, fun T _ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h_carries ι
    exact ⟨u.map (↑), .of_carries hu⟩
  · simp only [avgOver_const]
    let T' : Finset ℕ := T.map ⟨fun l : Nat.Primes ↦ (l : ℕ), fun _ _ h ↦ Subtype.ext h⟩
    have hT' : ∀ l ∈ T', l.Prime := by
      intro l hl
      obtain ⟨p, -, rfl⟩ := mem_map.1 hl
      exact p.prop
    have h_le := he_sum T' hT'
    rwa [sum_map] at h_le

/-- Monotonicity of `AvgIndexLe` in the bound `δ`. -/
lemma AvgIndexLe.mono {y : S → V} {δ δ' : ℝ} (hy : L.AvgIndexLe y δ) (hδ : δ ≤ δ') :
    L.AvgIndexLe y δ' := by
  obtain ⟨k, hk, a, T₀, hu, ha_sum⟩ := hy
  exact ⟨k, hk, a, T₀, hu, fun T hT ↦ (ha_sum T hT).trans hδ⟩

/-- Averaged index does not depend on the indexing of the family (H1 Lemma 2.3). -/
lemma AvgIndexLe.of_comp_equiv {y : S → V} {δ : ℝ} (f : S' ≃ S) (hy : L.AvgIndexLe (y ∘ f) δ) :
    L.AvgIndexLe y δ := by
  obtain ⟨k, hk, a, T₀, h_carries, ha_sum⟩ := hy
  refine ⟨k, hk, a, T₀, fun ι ↦ ?_, ha_sum⟩
  obtain ⟨u, hu⟩ := h_carries ι
  refine ⟨u.submatrix f.symm f.symm, by simpa using hu.le_norm_det, fun i ↦ ?_⟩
  simpa [← f.sum_comp] using hu.sum_smul_mem (f.symm i)

/-- Averaged index is subadditive under adjoining families, merging levels to `k ⊔ k'`
(H1 Lemma 2.3). -/
lemma AvgIndexLe.sumElim {y : S → V} {y' : S' → V} {δ δ' : ℝ} (hy : L.AvgIndexLe y δ)
    (hy' : L.AvgIndexLe y' δ') : L.AvgIndexLe (Sum.elim y y') (δ + δ') := by
  obtain ⟨k, hk, a, T₀, h_carries, ha_sum⟩ := hy
  obtain ⟨k', hk', a', T₀', h_carries', ha'_sum⟩ := hy'
  let K : IntermediateField ℚ ℂ := k ⊔ k'
  let i₁ : k →ₐ[ℚ] K := inclusion le_sup_left
  let i₂ : k' →ₐ[ℚ] K := inclusion le_sup_right
  refine ⟨K, inferInstance, fun l j ↦ a l (j.comp i₁) + a' l (j.comp i₂), T₀ ∪ T₀',
    fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries' ι
    rw [restrictTo_eq_comp_inclusion le_sup_left] at hu
    rw [restrictTo_eq_comp_inclusion le_sup_right] at hu'
    exact ⟨fromBlocks u 0 0 u', hu.fromBlocks hu'⟩
  · have h_fin : ∑ l ∈ T, avgOver K (fun j ↦ a l (j.comp i₁) + a' l (j.comp i₂)) * log (l : ℕ) =
        ∑ l ∈ T, avgOver k (a l) * log (l : ℕ) + ∑ l ∈ T, avgOver k' (a' l) * log (l : ℕ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [avgOver_add, avgOver_comp_restrict le_sup_left, avgOver_comp_restrict le_sup_right,
        add_mul]
    rw [h_fin]
    exact add_le_add (ha_sum T (subset_union_left.trans hT))
      (ha'_sum T (subset_union_right.trans hT))

/-- Scaling a family by a nonzero complex scalar `c` with finite-level `l`-adic norm bounds
`‖ι c‖ ≤ l ^ (b l (restrictTo k ι.iso))` shifts its averaged index by `#S · δ'` (H1 Lemma 2.3). -/
lemma AvgIndexLe.smul {y : S → V} {δ δ' : ℝ} (hy : L.AvgIndexLe y δ)
    {k' : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k']
    {b : ∀ l : Nat.Primes, (k' →ₐ[ℚ] PadicAlgCl l) → ℝ} {T₀' : Finset Nat.Primes}
    {c : ℂ} (hc : c ≠ 0)
    (hc_norm : ∀ ι : PrimePadicIso,
      ‖ι.iso c‖ ≤ ((ι.prime : ℕ) : ℝ) ^ (b ι.toPrimes (restrictTo k' ι.iso)))
    (hb_sum : ∀ T : Finset Nat.Primes, T₀' ⊆ T →
      ∑ l ∈ T, avgOver k' (b l) * log (l : ℕ) ≤ δ') :
    L.AvgIndexLe (fun i ↦ c • y i) (δ + Fintype.card S * δ') := by
  obtain ⟨k, hk, a, T₀, h_carries, ha_sum⟩ := hy
  let K : IntermediateField ℚ ℂ := k ⊔ k'
  let i₁ : k →ₐ[ℚ] K := inclusion le_sup_left
  let i₂ : k' →ₐ[ℚ] K := inclusion le_sup_right
  refine ⟨K, inferInstance, fun l j ↦ a l (j.comp i₁) + Fintype.card S * b l (j.comp i₂),
    T₀ ∪ T₀', fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h_carries ι
    have hcb := hc_norm ι
    rw [restrictTo_eq_comp_inclusion le_sup_left] at hu
    rw [restrictTo_eq_comp_inclusion le_sup_right] at hcb
    exact ⟨c⁻¹ • u, hu.smul hc hcb⟩
  · have h_fin : ∑ l ∈ T, avgOver K
          (fun j ↦ a l (j.comp i₁) + Fintype.card S * b l (j.comp i₂)) * log (l : ℕ) =
        ∑ l ∈ T, avgOver k (a l) * log (l : ℕ) +
          Fintype.card S * ∑ l ∈ T, avgOver k' (b l) * log (l : ℕ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [avgOver_add, avgOver_smul, avgOver_comp_restrict le_sup_left,
        avgOver_comp_restrict le_sup_right]
      ring
    rw [h_fin]
    exact add_le_add (ha_sum T (subset_union_left.trans hT))
      (mul_le_mul_of_nonneg_left (hb_sum T (subset_union_right.trans hT)) (Nat.cast_nonneg _))

/-- If every finite family in each set `A s` (`s ∈ t`) has averaged index at most `δ`, then any
finite family supported in `⋃ s ∈ t, A s` has averaged index at most `#t · δ` (H1 Lemma 2.3). -/
lemma avgIndexLe_card_mul {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) → L.AvgIndexLe z δ)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.AvgIndexLe y (#t * δ) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    refine ⟨⊥, inferInstance, fun _ _ ↦ 0, ∅, fun ι ↦ ⟨1, by simp, isEmptyElim⟩, by simp⟩
  | cons s t hs ih =>
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have h_mem : L.AvgIndexLe (fun i : {i : S // p i} ↦ y i) δ :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.AvgIndexLe (fun i : {i : S // ¬p i} ↦ y i) (#t * δ) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, p] using hy i
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p)]
    exact h_mem.sumElim h_rest

/-- Local colength-with-scaling step (H1 Lemma 2.3): if `c ≠ 0`, `‖ι c‖ ≤ l ^ b`, `c⁻¹ • y` lies in
an `𝒪_ι`-module `M` of colength dividing `l ^ j` in `L.integralVectors ι`, and `j ≤ e`, then some
complex matrix carries `y` into `L.integralVectors ι` with loss `e + n · b`. -/
lemma exists_carriesC_of_colengthDvd_smul {n : ℕ} {y : Fin n → V} {ι : PrimePadicIso}
    {c : ℂ} {e b : ℝ} {j : ℕ} {M : Submodule ι.integers V}
    (hc : c ≠ 0) (hc_norm : ‖ι.iso c‖ ≤ ((ι.prime : ℕ) : ℝ) ^ b) (hj : (j : ℝ) ≤ e)
    (hy : ∀ i : Fin n, c⁻¹ • y i ∈ M)
    (h_colength : ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j)) :
    ∃ u : Matrix (Fin n) (Fin n) ℂ,
      CarriesC ι u y (L.integralVectors ι) (e + n * b) := by
  obtain ⟨m, hm_dvd, hm_mem⟩ := h_colength n (fun i ↦ c⁻¹ • y i) hy
  set l : ℕ := (ι.prime : ℕ)
  have hm_carries : ι.Carries m (fun i ↦ c⁻¹ • y i) (L.integralVectors ι) e := by
    refine ⟨?_, hm_mem⟩
    calc (l : ℝ) ^ (-e) ≤ (l : ℝ) ^ (-(j : ℝ)) :=
          rpow_le_rpow_of_exponent_le (mod_cast (Fact.out : ι.prime.Prime).one_le) (neg_le_neg hj)
      _ = ((l : ℝ) ^ j)⁻¹ := by rw [rpow_neg l.cast_nonneg, rpow_natCast]
      _ ≤ ‖ι.iso (m.det : ℂ)‖ := ι.inv_pow_le_norm_of_dvd hm_dvd
  refine ⟨c⁻¹ • m.map (↑), ?_⟩
  simpa using (CarriesC.of_carries hm_carries).of_inv_smul hc hc_norm

/-- Averaged index from local colength bounds with place-dependent scaling `λ ι` (H1 Lemma 2.3,
Proposition 4.3): if at each `ι ∣ l` the scaled family `(λ ι)⁻¹ • y` lies in a module of colength
dividing `l ^ j` (`j ≤ e l (restrictTo k ι.iso)`) and `‖ι (λ ι)‖ ≤ l ^ (b l (restrictTo k' ι.iso))`,
then `y` has averaged index at most `δ + n · δ'`. -/
lemma avgIndexLe_of_colengthDvd_smul {n : ℕ} {y : Fin n → V} {δ δ' : ℝ}
    {k k' : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k']
    {e : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ}
    {b : ∀ l : Nat.Primes, (k' →ₐ[ℚ] PadicAlgCl l) → ℝ}
    {T₀ T₀' : Finset Nat.Primes}
    (he_sum : ∀ T : Finset Nat.Primes, T₀ ⊆ T →
      ∑ l ∈ T, avgOver k (e l) * log (l : ℕ) ≤ δ)
    (hb_sum : ∀ T : Finset Nat.Primes, T₀' ⊆ T →
      ∑ l ∈ T, avgOver k' (b l) * log (l : ℕ) ≤ δ')
    {c : PrimePadicIso → ℂ} (hc : ∀ ι, c ι ≠ 0)
    (hc_norm : ∀ ι : PrimePadicIso,
      ‖ι.iso (c ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ (b ι.toPrimes (restrictTo k' ι.iso)))
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      (j : ℝ) ≤ e ι.toPrimes (restrictTo k ι.iso) ∧ (∀ i : Fin n, (c ι)⁻¹ • y i ∈ M) ∧
      ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j)) :
    L.AvgIndexLe y (δ + n * δ') := by
  let K : IntermediateField ℚ ℂ := k ⊔ k'
  let i₁ : k →ₐ[ℚ] K := inclusion le_sup_left
  let i₂ : k' →ₐ[ℚ] K := inclusion le_sup_right
  refine ⟨K, inferInstance, fun l j ↦ e l (j.comp i₁) + n * b l (j.comp i₂), T₀ ∪ T₀',
    fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨j, M, hj, hy, h_colength⟩ := h_local ι
    have hcb := hc_norm ι
    rw [restrictTo_eq_comp_inclusion le_sup_left] at hj
    rw [restrictTo_eq_comp_inclusion le_sup_right] at hcb
    exact exists_carriesC_of_colengthDvd_smul (hc ι) hcb hj hy h_colength
  · have h_fin : ∑ l ∈ T, avgOver K
          (fun j ↦ e l (j.comp i₁) + n * b l (j.comp i₂)) * log (l : ℕ) =
        ∑ l ∈ T, avgOver k (e l) * log (l : ℕ) +
          n * ∑ l ∈ T, avgOver k' (b l) * log (l : ℕ) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [avgOver_add, avgOver_smul, avgOver_comp_restrict le_sup_left,
        avgOver_comp_restrict le_sup_right]
      ring
    rw [h_fin]
    exact add_le_add (he_sum T (subset_union_left.trans hT))
      (mul_le_mul_of_nonneg_left (hb_sum T (subset_union_right.trans hT)) (Nat.cast_nonneg _))

/-- Averaged index from local colength bounds without scaling (H1 Lemma 2.3; averaged analogue of
`TwistedLattice.indexLe_of_colengthDvd`). -/
lemma avgIndexLe_of_colengthDvd {n : ℕ} {y : Fin n → V} {δ : ℝ}
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {e : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ} {T₀ : Finset Nat.Primes}
    (he_sum : ∀ T : Finset Nat.Primes, T₀ ⊆ T →
      ∑ l ∈ T, avgOver k (e l) * log (l : ℕ) ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      (j : ℝ) ≤ e ι.toPrimes (restrictTo k ι.iso) ∧ (∀ i : Fin n, y i ∈ M) ∧
      ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j)) :
    L.AvgIndexLe y δ := by
  have h := avgIndexLe_of_colengthDvd_smul (k' := ⊥) (b := fun _ _ ↦ 0) (T₀' := ∅) (δ' := 0)
    (c := fun _ ↦ 1) he_sum (by simp) (fun _ ↦ one_ne_zero) (by simp) (by simpa using h_local)
  simpa using h

end AvgIndex

/-! ### Finite-level covolume functions (H1 Definition 2.2, Lemmas 2.3–2.4) -/

section AvgCovolume

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
  [Fintype S] [DecidableEq S]

/-- **Covolume function** (H1 Definition 2.2): for a finite-level function `c : (k →ₐ[ℚ] ℂ) → ℝ`,
`L.CovFn y k c` asserts `‖det formGram(G, conjCoord σ ∘ y)‖ ≤ exp (c (restrictTo k σ))` for every
automorphism `σ` of `ℂ`. The averaged covolume bound is `avgOver k c`. -/
def CovFn (y : S → V) (k : IntermediateField ℚ ℂ) (c : (k →ₐ[ℚ] ℂ) → ℝ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y)).det‖ ≤
    Real.exp (c (restrictTo k σ))

variable {L}

/-- Every uniform covolume bound (`CovolumeLe`) is a constant covolume function of level `ℚ` (`⊥`). -/
lemma CovolumeLe.toCovFn {y : S → V} {c : ℝ} (hy : L.CovolumeLe y c) :
    L.CovFn y ⊥ (fun _ ↦ c) :=
  hy

/-- Monotonicity of `CovFn` in the exponent function. -/
lemma CovFn.mono {y : S → V} {k : IntermediateField ℚ ℂ} {c c' : (k →ₐ[ℚ] ℂ) → ℝ}
    (hy : L.CovFn y k c) (hcc' : ∀ j, c j ≤ c' j) : L.CovFn y k c' :=
  fun σ ↦ (hy σ).trans (exp_le_exp.2 (hcc' _))

/-- Lifting a covolume function from level `k` to a larger level `k' ≥ k`. -/
lemma CovFn.of_le {y : S → V} {k k' : IntermediateField ℚ ℂ} (hk : k ≤ k')
    {c : (k →ₐ[ℚ] ℂ) → ℝ} (hy : L.CovFn y k c) :
    L.CovFn y k' (fun j ↦ c (j.comp (inclusion hk))) := fun σ ↦ by
  simpa [restrictTo_eq_comp_inclusion hk] using hy σ

/-- Adjoining two families adds their covolume functions by Fischer's inequality at each `σ`
(H1 Lemma 2.3). -/
lemma CovFn.sumElim {S' : Type} [Fintype S'] [DecidableEq S']
    {y : S → V} {z : S' → V} {k : IntermediateField ℚ ℂ}
    {c c' : (k →ₐ[ℚ] ℂ) → ℝ} (hy : L.CovFn y k c) (hz : L.CovFn z k c') :
    L.CovFn (Sum.elim y z) k (fun j ↦ c j + c' j) := by
  intro σ
  rw [Sum.comp_elim]
  set M : Matrix (S ⊕ S') (S ⊕ S') ℂ :=
    formGram (L.gramMatrix.map (↑)) (Sum.elim (L.conjCoord σ ∘ y) (L.conjCoord σ ∘ z))
  calc ‖M.det‖ ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖ :=
        fischer_det_inequality (posSemidef_formGram L.posDef_gramMatrix.posSemidef _)
    _ ≤ exp (c (restrictTo k σ)) * exp (c' (restrictTo k σ)) :=
        mul_le_mul (hy σ) (hz σ) (norm_nonneg _) (exp_nonneg _)
    _ = exp (c (restrictTo k σ) + c' (restrictTo k σ)) := (Real.exp_add _ _).symm

/-- Hadamard's inequality with per-vector finite-level bounds `h i` (H1 Lemma 2.3): if
`L.normSqAt (z i) σ ≤ exp (h i (restrictTo k σ))` for all `i` and `σ`, then
`L.CovFn z k (fun j ↦ ∑ i, h i j)`. -/
lemma covFn_of_normSqAt_le {n : ℕ} {z : Fin n → V} {k : IntermediateField ℚ ℂ}
    {h : Fin n → (k →ₐ[ℚ] ℂ) → ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp (h i (restrictTo k σ))) :
    L.CovFn z k (fun j ↦ ∑ i : Fin n, h i j) := by
  intro σ
  have hG := L.posDef_gramMatrix.posSemidef
  calc ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ z)).det‖
      ≤ ∏ i : Fin n, ‖formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ z) i i‖ :=
        hadamard_det_inequality (posSemidef_formGram hG _)
    _ ≤ ∏ i : Fin n, exp (h i (restrictTo k σ)) := by
        gcongr with i
        simpa [formGram, normSqAt,
          Complex.re_eq_norm.mpr (hG.dotProduct_mulVec_nonneg (L.conjCoord σ (z i)))] using hz i σ
    _ = exp (∑ i : Fin n, h i (restrictTo k σ)) := (Real.exp_sum _ _).symm

/-- Specialization of `covFn_of_normSqAt_le` to a common finite-level bound `h` for all vectors. -/
lemma covFn_of_normSqAt_le_const {n : ℕ} {z : Fin n → V} {k : IntermediateField ℚ ℂ}
    {h : (k →ₐ[ℚ] ℂ) → ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp (h (restrictTo k σ))) :
    L.CovFn z k (fun j ↦ (n : ℝ) * h j) := by
  simpa [sum_const, card_fin, nsmul_eq_mul] using covFn_of_normSqAt_le (h := fun _ ↦ h) hz

/-- **Gram determinants, conjugates** (H1 Lemma 2.4): if `L.CovFn y k c`, then for every
automorphism `σ` of `ℂ`, `‖σ (gram ℂ (L.lift 1 ∘ y)).det‖ ≤ exp ((c(σ) + c(σ')) / 2)`. -/
lemma CovFn.norm_map_det_gram_le {y : S → V} {k : IntermediateField ℚ ℂ}
    {c : (k →ₐ[ℚ] ℂ) → ℝ} (hy : L.CovFn y k c) (σ : ℂ ≃+* ℂ) :
    ‖σ (gram ℂ (L.lift 1 ∘ y)).det‖ ≤
      exp ((c (restrictTo k σ) + c (restrictTo k (conjAut σ))) / 2) := by
  let G : Matrix L.Coord L.Coord ℂ := L.gramMatrix.map (↑)
  let v : S → L.Coord → ℂ := L.conjCoord (conjAut σ) ∘ y
  let w : S → L.Coord → ℂ := L.conjCoord σ ∘ y
  have h_pair :
      σ (gram ℂ (L.lift 1 ∘ y)).det = (of fun i k : S ↦ star (v i) ⬝ᵥ G *ᵥ w k).det := by
    rw [σ.map_det]
    exact congrArg det (Matrix.ext fun i k ↦ map_inner_lift_one σ (y i) (y k))
  refine le_of_sq_le_sq ?_ (exp_nonneg _)
  rw [h_pair]
  calc _ ≤ ‖(formGram G v).det‖ * ‖(formGram G w).det‖ :=
        L.posDef_gramMatrix.posSemidef.norm_det_pairing_sq_le v w
    _ ≤ exp (c (restrictTo k (conjAut σ))) * exp (c (restrictTo k σ)) :=
        mul_le_mul (hy (conjAut σ)) (hy σ) (norm_nonneg _) (exp_nonneg _)
    _ = exp ((c (restrictTo k σ) + c (restrictTo k (conjAut σ))) / 2) ^ 2 := by
        rw [← Real.exp_add, sq, ← Real.exp_add]
        congr 1
        ring

/-- Packaged finite-level form of H1 Lemma 2.4: a covolume function `c` of level `k` gives a
finite-level bound `e` on `k ⊔ conjField k` for all conjugates `‖σ Gram(1)‖` whose mean equals
`avgOver k c`. -/
lemma CovFn.exists_norm_map_det_gram_le {y : S → V} {k : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ k] {c : (k →ₐ[ℚ] ℂ) → ℝ} (hy : L.CovFn y k c) :
    ∃ (k' : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k') (e : (k' →ₐ[ℚ] ℂ) → ℝ),
      avgOver k' e = avgOver k c ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ (gram ℂ (L.lift 1 ∘ y)).det‖ ≤ exp (e (restrictTo k' σ)) := by
  let K : IntermediateField ℚ ℂ := k ⊔ conjField k
  let i₁ : k →ₐ[ℚ] K := inclusion le_sup_left
  let i₂ : conjField k →ₐ[ℚ] K := inclusion le_sup_right
  let e : (K →ₐ[ℚ] ℂ) → ℝ := fun j ↦
    2⁻¹ * (c (j.comp i₁) +
      c ((conjRatAlgEquiv.toAlgHom.comp (j.comp i₂)).comp (conjFieldEquiv k).toAlgHom))
  refine ⟨K, inferInstance, e, ?_, fun σ ↦ ?_⟩
  · have h1 : avgOver K (fun j ↦ c (j.comp i₁)) = avgOver k c :=
      avgOver_comp_restrict le_sup_left c
    have h2 : avgOver K (fun j ↦
          c ((conjRatAlgEquiv.toAlgHom.comp (j.comp i₂)).comp (conjFieldEquiv k).toAlgHom)) =
        avgOver k c := by
      have h_lift := avgOver_comp_restrict (k := conjField k) (k' := K) le_sup_right
        (fun j : conjField k →ₐ[ℚ] ℂ ↦
          c ((conjRatAlgEquiv.toAlgHom.comp j).comp (conjFieldEquiv k).toAlgHom))
      exact h_lift.trans (avgOver_conjAut k c)
    rw [show avgOver K e = 2⁻¹ * (avgOver K (fun j ↦ c (j.comp i₁)) +
          avgOver K (fun j ↦
            c ((conjRatAlgEquiv.toAlgHom.comp (j.comp i₂)).comp (conjFieldEquiv k).toAlgHom))) by
          simp only [e, avgOver_smul, avgOver_add]]
    rw [h1, h2]
    ring
  · have h_id1 : (restrictTo K σ).comp i₁ = restrictTo k σ :=
      (restrictTo_eq_comp_inclusion le_sup_left σ).symm
    have h_id2 : (conjRatAlgEquiv.toAlgHom.comp ((restrictTo K σ).comp i₂)).comp
        (conjFieldEquiv k).toAlgHom = restrictTo k (conjAut σ) := by
      rw [← restrictTo_eq_comp_inclusion le_sup_right σ]
      exact (restrictTo_conjAut k σ).symm
    have h_bound := hy.norm_map_det_gram_le σ
    simpa [e, h_id1, h_id2, div_eq_inv_mul] using h_bound

end AvgCovolume

/-! ### Valuations of Gram determinants and the averaged lattice inequality (H1 Lemma 2.5, Thm 2.6) -/

section AvgTwist

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  {L : TwistedLattice V T}

section

omit [Module.Finite ℂ V]

/-- Complex-matrix version of `TwistedLattice.exists_matrix_elim_mem_lattice`: if `u : Matrix (Fin n)
(Fin n) ℂ` carries `y` into `L.integralVectors ι` and `γ • Θ_ξ (z i) ∈ L.lattice ξ ι`, then
`fromBlocks u 0 0 (γ • 1)` carries `Θ_ξ ∘ (y, z)` into `L.lattice ξ ι` with determinant
`u.det * γ ^ n'`. -/
lemma exists_matrix_elim_mem_lattice_complex {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ i : Fin n, ∑ k : Fin n, u i k • y k ∈ L.integralVectors ι) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι) :
    ∃ v : Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') ℂ,
      v.det = u.det * γ ^ n' ∧
      ∀ i : Fin n ⊕ Fin n',
        ∑ k : Fin n ⊕ Fin n', v i k • L.lift ξ (Sum.elim y z k) ∈ L.lattice ξ ι := by
  refine ⟨fromBlocks u 0 0 (γ • 1), by simp, ?_⟩
  rintro (i | i)
  · have h_lift : L.lift ξ (∑ k : Fin n, u i k • y k) ∈ L.lattice ξ ι :=
      mem_integralVectors.1 (hu i) ξ hξ
    simpa using h_lift
  · simpa [Matrix.one_apply] using hz i

/-- Pointwise Gram-determinant valuation bound with separate signed losses `a`, `a'` at `ι` and `ῑ`
(H1 Lemma 2.5). -/
lemma norm_pow_mul_det_gram_le_avg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {a a' : ℝ}
    {u u' : Matrix (Fin n) (Fin n) ℂ}
    (hu : CarriesC ι u y (L.integralVectors ι) a)
    (hu' : CarriesC ι.conj u' y (L.integralVectors ι.conj) a') {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤
      exp ((a + a') * log ι.prime) := by
  obtain ⟨v, hv_det, hv_mem⟩ := exists_matrix_elim_mem_lattice_complex hξ hu.sum_smul_mem hz
  obtain ⟨v', hv'_det, hv'_mem⟩ :=
    exists_matrix_elim_mem_lattice_complex (ι := ι.conj) hξ hu'.sum_smul_mem hz'
  set Gram : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_integral_gram : ‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖ ≤ 1 :=
    norm_det_mul_det_gram_le_one hξ hv_mem hv'_mem
  set β : ℝ := a * log ι.prime with hβ
  set β' : ℝ := a' * log ι.prime with hβ'
  have h_exp : exp (-β) = ((ι.prime : ℕ) : ℝ) ^ (-a) := by
    rw [rpow_def_of_pos (mod_cast (Fact.out : ι.prime.Prime).pos), mul_neg, mul_comm, hβ]
  have h_exp' : exp (-β') = ((ι.prime : ℕ) : ℝ) ^ (-a') := by
    rw [rpow_def_of_pos (mod_cast (Fact.out : ι.prime.Prime).pos), mul_neg, mul_comm, hβ']
  have h_det : exp (-β) ≤ ‖ι.iso u.det‖ := h_exp.trans_le hu.le_norm_det
  have h_det' : exp (-β') ≤ ‖ι.conj.iso u'.det‖ := h_exp'.trans_le hu'.le_norm_det
  calc ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * Gram)‖
      = ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n' := by
        simp [← Complex.conj_mul', mul_pow, mul_right_comm]
    _ = exp (β + β') *
          (exp (-β') * ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * (exp (-β) * ‖ι.iso γ‖ ^ n')) := by
        rw [Real.exp_add, Real.exp_neg, Real.exp_neg]
        field_simp
    _ ≤ exp (β + β') * (‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖) := by
        simp only [hv_det, hv'_det, map_mul, map_pow, norm_mul, norm_pow]
        gcongr
    _ ≤ exp (β + β') := mul_le_of_le_one_right (exp_nonneg _) h_integral_gram
    _ = exp ((a + a') * log ι.prime) := by rw [hβ, hβ', add_mul]

/-- **Averaged height of Gram determinants** (H1 Lemma 2.5): if `L.AvgIndexLe y δ` and
`γ ι • Θ_{θ ι} (z i)` is integral at both `ι` and `ῑ`, then the family
`ι ↦ |γ ι| ^ (2 n') · Gram(θ ι)` has averaged height at most `2 * δ`. -/
lemma heightLe_pow_mul_det_gram_avg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {δ : ℝ}
    (hδ : L.AvgIndexLe y δ) {θ : PrimePadicIso → T}
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj) :
    AvgHeightLe (2 * δ) fun ι : PrimePadicIso ↦
      ((‖γ ι‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det := by
  obtain ⟨k, hk, a, T₀, h_carries, ha_sum⟩ := hδ
  let K : IntermediateField ℚ ℂ := k ⊔ conjField k
  let i₁ : k →ₐ[ℚ] K := inclusion le_sup_left
  let i₂ : conjField k →ₐ[ℚ] K := inclusion le_sup_right
  let e : ∀ l : Nat.Primes, (K →ₐ[ℚ] PadicAlgCl l) → ℝ := fun l j ↦
    (a l (j.comp i₁) + a l ((j.comp i₂).comp (conjFieldEquiv k).toAlgHom)) * log (l : ℕ)
  refine AvgHeightLe.of_le (k := K) (e := e) (T₀ := T₀) (fun T hT ↦ ?_) (fun ι ↦ ?_)
  · have h_term (l : Nat.Primes) : avgOver K (e l) = 2 * (avgOver k (a l) * log (l : ℕ)) := by
      have h1 : avgOver K (fun j ↦ a l (j.comp i₁)) = avgOver k (a l) :=
        avgOver_comp_restrict le_sup_left (a l)
      have h2 : avgOver K (fun j ↦ a l ((j.comp i₂).comp (conjFieldEquiv k).toAlgHom)) =
          avgOver k (a l) := by
        have h_lift := avgOver_comp_restrict (k := conjField k) (k' := K) le_sup_right
          (fun j : conjField k →ₐ[ℚ] PadicAlgCl l ↦ a l (j.comp (conjFieldEquiv k).toAlgHom))
        exact h_lift.trans (avgOver_conj k (a l))
      have h_mul : avgOver K (e l) = log (l : ℕ) * avgOver K
          (fun j ↦ a l (j.comp i₁) + a l ((j.comp i₂).comp (conjFieldEquiv k).toAlgHom)) := by
        simpa [e, mul_comm] using avgOver_smul K (log (l : ℕ))
          (fun j ↦ a l (j.comp i₁) + a l ((j.comp i₂).comp (conjFieldEquiv k).toAlgHom))
      rw [h_mul, avgOver_add, h1, h2]
      ring
    simp only [h_term, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (ha_sum T hT) (by norm_num)
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.conj
    have h_id1 : (restrictTo K ι.iso).comp i₁ = restrictTo k ι.iso :=
      (restrictTo_eq_comp_inclusion le_sup_left ι.iso).symm
    have h_id2 : ((restrictTo K ι.iso).comp i₂).comp (conjFieldEquiv k).toAlgHom =
        restrictTo k ι.conj.iso := by
      rw [← restrictTo_eq_comp_inclusion le_sup_right ι.iso]
      exact (restrictTo_conj k ι.iso).symm
    simpa [e, h_id1, h_id2] using norm_pow_mul_det_gram_le_avg (hθ ι) hu hu' (hz ι) (hz' ι)

end

/-- Averaged height of the forward volume ratio `Z(θ ι) / Z(1)` for a completed basis `(y, z)`,
generalizing `TwistedLattice.heightLe_volume_div`. -/
lemma heightLe_volume_div_avg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] {a : (k →ₐ[ℚ] ℂ) → ℝ}
    {δ bDenom : ℝ} (ha : L.CovFn (Sum.elim y z) k a) (hδ : L.AvgIndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ ι i, γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ ι i, γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj)
    (hγ : AvgHeightLe bDenom fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) :
    AvgHeightLe (avgOver k a + (2 * δ + n' * bDenom)) fun ι ↦ L.volume (θ ι) / L.volume 1 := by
  let G (ξ : T) := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have hG (ξ : T) : G ξ = L.volume ξ * (gram ℂ (Sum.elim y z)).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_one : G 1 ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ h_inj.injOn)
  obtain ⟨k', hk', e, he_avg, he_bound⟩ := ha.exists_norm_map_det_gram_le
  have h_inv : AvgHeightLe (avgOver k a) fun _ : PrimePadicIso ↦ (G 1)⁻¹ :=
    he_avg ▸ AvgHeightLe.inv_const h_one he_bound
  have h_fin : AvgHeightLe (2 * δ) fun ι ↦ ((‖γ ι‖ : ℂ) ^ 2) ^ n' * G (θ ι) :=
    heightLe_pow_mul_det_gram_avg hδ hθ hz_int hz_conj
  convert h_inv.mul (h_fin.mul (hγ.pow n')) using 1
  funext ι
  have h_norm : (‖γ ι‖ : ℂ) ≠ 0 := by simpa using hγ_ne ι
  simp [hG, field]
  exact (mul_div_mul_right _ _ (det_gram_ne_zero_iff_linearIndependent.2 h_indep)).symm

/-- **Averaged covolume-plus-index inequality** (H1 Theorem 2.6; averaged analogue of
`TwistedLattice.covolume_add_index_nonneg`). Let `(y, z)` be a basis of `V` with `L.lift 1`
injective and `L.volume (θ ι) ≠ 0`. Suppose:
* `y` has covolume function `c` of level `k` and averaged index at most `δ`;
* `γ ι ≠ 0` clears `Θ_{θ ι} (z i)` into `L.lattice (θ ι)` at both `ι` and `ῑ`;
* `L.normSqAt (z i) σ ≤ exp (bShort (restrictTo k σ))` for all `i` and `σ`;
* `|γ ι| ^ (-2)` and `Z(1) / Z(θ ι)` have averaged heights at most `bDenom` and `bVolume`.

Then `0 ≤ avgOver k c + 2 * δ + n' * (avgOver k bShort + bDenom) + bVolume`. -/
theorem covolume_add_index_nonneg_avg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {c bShort : (k →ₐ[ℚ] ℂ) → ℝ} {δ bVolume bDenom : ℝ}
    (hc : L.CovFn y k c) (hδ : L.AvgIndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp (bShort (restrictTo k σ)))
    (hγ : AvgHeightLe bDenom fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹)
    (hZ : AvgHeightLe bVolume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ avgOver k c + 2 * δ + n' * (avgOver k bShort + bDenom) + bVolume := by
  have h_forward := heightLe_volume_div_avg h_inj h_indep h_card hθ
    (hc.sumElim (covFn_of_normSqAt_le_const hz_short)) hδ hγ_ne hz_int hz_conj hγ
  have h_avg : avgOver k (fun j ↦ c j + (n' : ℝ) * bShort j) =
      avgOver k c + n' * avgOver k bShort := by
    rw [avgOver_add, avgOver_smul]
  rw [h_avg] at h_forward
  have h_one : AvgHeightLe
      ((avgOver k c + n' * avgOver k bShort) + (2 * δ + n' * bDenom) + bVolume) 1 := by
    convert h_forward.mul hZ using 1
    funext ι
    simp [field, volume_ne_zero h_inj, h_volume_ne ι]
  linarith [h_one.nonneg_of_one]

end AvgTwist

end TwistedLattice

end New

end
