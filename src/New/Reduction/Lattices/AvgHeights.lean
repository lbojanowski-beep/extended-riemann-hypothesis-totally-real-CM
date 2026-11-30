module

public import New.Reduction.Lattices.Heights
import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.NumberTheory.Padics.PadicNormProductFormula
import Lib.General.Algebra.ComplexEmbeddings
import Lib.PadicComparison.Descent.TestCategory

/-!
# Averaged heights over all places: finite-level means, calculus, and the product formula

This file generalizes Tau Ceti's `TauCeti.PrimePadicIso.HeightLe` from uniform exponents
to signed exponents of finite level (`H1 §1`): functions on the places `ι : ℂ ≃+* ℚ̄_l` and
`σ : ℂ ≃+* ℂ` that factor through restriction to a number field `k ⊆ ℂ`, bounded through their
uniform means over the `ℚ`-embeddings of `k`.

* `New.restrictTo k ι`: restriction of a ring isomorphism `ι : ℂ ≃+* Ω` to `k : IntermediateField ℚ ℂ`.
* `New.avgOver k u`: the uniform mean `(Nat.card (k →ₐ[ℚ] Ω))⁻¹ * ∑ᶠ j, u j` over the
  `ℚ`-embeddings of `k` into `Ω`.
* `New.avgOver_comp_restrict`, `New.avgOver_add`, `New.avgOver_smul`, `New.avgOver_const`,
  `New.avgOver_mono`, `New.avgOver_conj`, `New.avgOver_conjAut`: level-independence, linearity,
  monotonicity, and conjugation invariance of `avgOver`.
* `New.AvgHeightLe c y`: averaged height bound at most `c` with signed finite-level exponents and a
  tail threshold `T₀ : Finset Nat.Primes`.
* `TauCeti.PrimePadicIso.HeightLe.toAvgHeightLe`: uniform height bounds imply averaged height
  bounds.
* `New.AvgHeightLe.mono`, `New.AvgHeightLe.rpow_mul`, `New.AvgHeightLe.of_mul_le`,
  `New.AvgHeightLe.of_le`, `New.AvgHeightLe.inv_const`, `New.AvgHeightLe.mul`,
  `New.AvgHeightLe.prod`, `New.AvgHeightLe.pow`: calculus of averaged heights.
* `New.AvgHeightLe.nonneg_of_one`, `New.AvgHeightLe.neg_le_of_norm_map_le`: the product formula
  for averaged heights.

## Relation to the literature

Averaging local height exponents over Galois orbits of embeddings gives the standard normalized
Arakelov height on a number field without choosing a field of definition in advance. Related work:
Bombieri–Gubler, *Heights in Diophantine Geometry*, ch. 1, 2006; Gaudron, *Pentes des fibrés
vectoriels adéliques sur un corps global*, 2006.
-/

@[expose] public section

open Algebra Module Real Finset IntermediateField AdjoinSimple Padic PadicAlgCl TauCeti

namespace New

section Means

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- The restriction of a ring isomorphism `ι : ℂ ≃+* Ω` to a subfield `k ⊆ ℂ`, as a `ℚ`-algebra
map. -/
noncomputable def restrictTo (k : IntermediateField ℚ ℂ) (ι : ℂ ≃+* Ω) : k →ₐ[ℚ] Ω :=
  (ι.toRingHom.comp (algebraMap k ℂ)).toRatAlgHom

/-- The uniform mean of a function on the `ℚ`-embeddings of a number field `k` into `Ω`
(H1 Lemma 1.2(a)); for `Ω = ℚ̄_l`-type targets this is the mean `M_l` of a function of level `k`. -/
noncomputable def avgOver (k : IntermediateField ℚ ℂ) (u : (k →ₐ[ℚ] Ω) → ℝ) : ℝ :=
  (Nat.card (k →ₐ[ℚ] Ω) : ℝ)⁻¹ * ∑ᶠ j, u j

lemma restrictTo_apply (k : IntermediateField ℚ ℂ) (ι : ℂ ≃+* Ω) (x : k) :
    restrictTo k ι x = ι x := rfl

/-- Restricting `ι` to a smaller subfield `k ≤ k'` factors through `IntermediateField.inclusion`. -/
lemma restrictTo_eq_comp_inclusion {k k' : IntermediateField ℚ ℂ} (hk : k ≤ k')
    (ι : ℂ ≃+* Ω) :
    restrictTo k ι = (restrictTo k' ι).comp (inclusion hk) :=
  AlgHom.ext fun _ ↦ rfl

/-- For a finite-dimensional subfield `k ⊆ ℂ` and an algebraically closed field `Ω` of
characteristic zero, the number of `ℚ`-embeddings `k →ₐ[ℚ] Ω` equals `[k : ℚ]`. -/
lemma natCard_algHom_eq_finrank (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k]
    [IsAlgClosed Ω] :
    Nat.card (k →ₐ[ℚ] Ω) = finrank ℚ k := by
  classical
  rw [Nat.card_eq_fintype_card, AlgHom.card]

/-- Rewriting `avgOver` as a `Finset.sum` when `k →ₐ[ℚ] Ω` is equipped with a `Fintype` instance. -/
lemma avgOver_eq_sum (k : IntermediateField ℚ ℂ) [Fintype (k →ₐ[ℚ] Ω)]
    (u : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k u = (Fintype.card (k →ₐ[ℚ] Ω) : ℝ)⁻¹ * ∑ j : k →ₐ[ℚ] Ω, u j := by
  rw [avgOver, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]

/-- The uniform mean is independent of the choice of level `k ≤ k'` (H1 Lemma 1.2(a)). -/
lemma avgOver_comp_restrict {k k' : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k']
    [IsAlgClosed Ω] (hk : k ≤ k') (u : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k' (fun j ↦ u (j.comp (inclusion hk))) = avgOver k u := by
  classical
  let _ : Algebra k k' := (inclusion hk).toRingHom.toAlgebra
  have : IsScalarTower ℚ k k' := IsScalarTower.of_algebraMap_eq' (inclusion hk).comp_algebraMap.symm
  have : FiniteDimensional ℚ k := FiniteDimensional.left ℚ k k'
  have : FiniteDimensional k k' := FiniteDimensional.right ℚ k k'
  let _ : Fintype (k →ₐ[ℚ] Ω) := Fintype.ofFinite _
  let _ : Fintype (k' →ₐ[ℚ] Ω) := Fintype.ofFinite _
  -- Every embedding `j₀ : k →ₐ[ℚ] Ω` has exactly `[k' : k]` extensions to `k'`.
  have h_fiber (j₀ : k →ₐ[ℚ] Ω) :
      (univ.filter fun j : k' →ₐ[ℚ] Ω ↦ j.comp (inclusion hk) = j₀).card = finrank k k' := by
    let _ : Algebra k Ω := j₀.toRingHom.toAlgebra
    have : IsScalarTower ℚ k Ω := IsScalarTower.of_algebraMap_eq' j₀.comp_algebraMap.symm
    let e : {j : k' →ₐ[ℚ] Ω // j.comp (inclusion hk) = j₀} ≃ (k' →ₐ[k] Ω) :=
      { toFun := fun ⟨j, hj⟩ ↦
          { toRingHom := j.toRingHom
            commutes' := fun x ↦ AlgHom.congr_fun hj x }
        invFun := fun f ↦ ⟨f.restrictScalars ℚ, AlgHom.ext fun x ↦ f.commutes x⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
        right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
    calc (univ.filter fun j : k' →ₐ[ℚ] Ω ↦ j.comp (inclusion hk) = j₀).card
        = Fintype.card {j : k' →ₐ[ℚ] Ω // j.comp (inclusion hk) = j₀} :=
          (Fintype.card_subtype _).symm
      _ = Nat.card {j : k' →ₐ[ℚ] Ω // j.comp (inclusion hk) = j₀} :=
          (Nat.card_eq_fintype_card).symm
      _ = Nat.card (k' →ₐ[k] Ω) := Nat.card_congr e
      _ = finrank k k' := by rw [Nat.card_eq_fintype_card, AlgHom.card]
  have h_sum : ∑ j : k' →ₐ[ℚ] Ω, u (j.comp (inclusion hk)) =
      (finrank k k' : ℝ) * ∑ j₀ : k →ₐ[ℚ] Ω, u j₀ := by
    rw [← Finset.sum_fiberwise (g := fun j : k' →ₐ[ℚ] Ω ↦ j.comp (inclusion hk)) univ]
    rw [mul_sum]
    refine sum_congr rfl fun j₀ _ ↦ ?_
    calc ∑ j ∈ (univ : Finset (k' →ₐ[ℚ] Ω)) with j.comp (inclusion hk) = j₀,
            u (j.comp (inclusion hk))
        = ∑ _j ∈ (univ : Finset (k' →ₐ[ℚ] Ω)) with _j.comp (inclusion hk) = j₀, u j₀ :=
          sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2]
      _ = (finrank k k' : ℝ) * u j₀ := by rw [sum_const, h_fiber j₀, nsmul_eq_mul]
  have h_card_k : (Fintype.card (k →ₐ[ℚ] Ω) : ℝ) = finrank ℚ k := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := k →ₐ[ℚ] Ω)).symm.trans
      (natCard_algHom_eq_finrank k)
  have h_card_k' : (Fintype.card (k' →ₐ[ℚ] Ω) : ℝ) = finrank ℚ k * finrank k k' := by
    have h1 : Fintype.card (k' →ₐ[ℚ] Ω) = finrank ℚ k' :=
      (Nat.card_eq_fintype_card (α := k' →ₐ[ℚ] Ω)).symm.trans (natCard_algHom_eq_finrank k')
    rw [h1, ← Module.finrank_mul_finrank ℚ k k', Nat.cast_mul]
  have h_pos : (finrank k k' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [avgOver_eq_sum, avgOver_eq_sum, h_sum, h_card_k, h_card_k']
  field_simp [h_pos]

/-- `avgOver` is zero on the zero function. -/
@[simp]
lemma avgOver_zero (k : IntermediateField ℚ ℂ) :
    avgOver (Ω := Ω) k (0 : (k →ₐ[ℚ] Ω) → ℝ) = 0 := by
  simp [avgOver]

/-- `avgOver` is zero on `fun _ ↦ 0`. -/
@[simp]
lemma avgOver_zero' (k : IntermediateField ℚ ℂ) :
    avgOver (Ω := Ω) k (fun _ ↦ 0) = 0 := by
  simp [avgOver]

/-- Additivity of `avgOver` (H1 Lemma 1.2(c)). -/
lemma avgOver_add {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (u v : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k (fun j ↦ u j + v j) = avgOver k u + avgOver k v := by
  simp only [avgOver, finsum_add_distrib (Set.toFinite _) (Set.toFinite _), mul_add]

/-- Scalar multiplication commutes with `avgOver` (H1 Lemma 1.2(c)). -/
lemma avgOver_smul (k : IntermediateField ℚ ℂ) (r : ℝ) (u : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k (fun j ↦ r * u j) = r * avgOver k u := by
  simp only [avgOver, ← mul_finsum, mul_left_comm]

/-- Negation commutes with `avgOver`. -/
lemma avgOver_neg (k : IntermediateField ℚ ℂ) (u : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k (fun j ↦ -u j) = -avgOver k u := by
  simpa using avgOver_smul k (-1) u

/-- Subtraction commutes with `avgOver`. -/
lemma avgOver_sub {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (u v : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k (fun j ↦ u j - v j) = avgOver k u - avgOver k v := by
  simpa [sub_eq_add_neg, avgOver_neg] using avgOver_add u (fun j ↦ -v j)

/-- Finite sums commute with `avgOver`. -/
lemma avgOver_sum {ι : Type*} {s : Finset ι} {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    (u : ι → (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k (fun j ↦ ∑ i ∈ s, u i j) = ∑ i ∈ s, avgOver k (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi, avgOver_add, ih]

/-- The uniform mean of a constant function is that constant (H1 Lemma 1.2(c)). -/
lemma avgOver_const (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] [IsAlgClosed Ω] (c : ℝ) :
    avgOver (Ω := Ω) k (fun _ ↦ c) = c := by
  classical
  let _ : Fintype (k →ₐ[ℚ] Ω) := Fintype.ofFinite _
  rw [avgOver_eq_sum, sum_const, card_univ, nsmul_eq_mul]
  have h_pos : (Fintype.card (k →ₐ[ℚ] Ω) : ℝ) ≠ 0 := by
    have hcard : Fintype.card (k →ₐ[ℚ] Ω) = finrank ℚ k :=
      (Nat.card_eq_fintype_card (α := k →ₐ[ℚ] Ω)).symm.trans (natCard_algHom_eq_finrank k)
    rw [hcard]
    exact Nat.cast_ne_zero.2 finrank_pos.ne'
  field_simp [h_pos]

/-- Monotonicity of `avgOver` (H1 Lemma 1.2(c)). -/
lemma avgOver_mono {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {u v : (k →ₐ[ℚ] Ω) → ℝ} (huv : ∀ j, u j ≤ v j) :
    avgOver k u ≤ avgOver k v := by
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
  exact finsum_le_finsum (Set.toFinite _) (Set.toFinite _) huv

/-- Precomposing embeddings with a `ℚ`-algebra equivalence `e : k₁ ≃ₐ[ℚ] k₂` preserves `avgOver`. -/
lemma avgOver_comp_algEquiv {k₁ k₂ : IntermediateField ℚ ℂ} (e : k₁ ≃ₐ[ℚ] k₂)
    (u : (k₁ →ₐ[ℚ] Ω) → ℝ) :
    avgOver k₂ (fun j ↦ u (j.comp e.toAlgHom)) = avgOver k₁ u := by
  let φ : (k₂ →ₐ[ℚ] Ω) ≃ (k₁ →ₐ[ℚ] Ω) :=
    { toFun := fun j ↦ j.comp e.toAlgHom
      invFun := fun j ↦ j.comp e.symm.toAlgHom
      left_inv := fun j ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun j ↦ AlgHom.ext fun x ↦ by simp }
  simp only [avgOver, Nat.card_congr φ]
  congr 1
  exact finsum_comp_equiv φ

/-- Postcomposing embeddings with a `ℚ`-algebra automorphism `τ : Ω ≃ₐ[ℚ] Ω` preserves `avgOver`. -/
lemma avgOver_algEquiv_comp (k : IntermediateField ℚ ℂ) (τ : Ω ≃ₐ[ℚ] Ω)
    (u : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver k (fun j ↦ u (τ.toAlgHom.comp j)) = avgOver k u := by
  let ψ : (k →ₐ[ℚ] Ω) ≃ (k →ₐ[ℚ] Ω) :=
    { toFun := fun j ↦ τ.toAlgHom.comp j
      invFun := fun j ↦ τ.symm.toAlgHom.comp j
      left_inv := fun j ↦ AlgHom.ext fun x ↦ by simp
      right_inv := fun j ↦ AlgHom.ext fun x ↦ by simp }
  simp only [avgOver]
  congr 1
  exact finsum_comp_equiv ψ

/-- Complex conjugation on `ℂ`, viewed as a `ℚ`-algebra equivalence. -/
noncomputable def conjRatAlgEquiv : ℂ ≃ₐ[ℚ] ℂ :=
  Complex.conjAe.restrictScalars ℚ

/-- The complex conjugate subfield `c(k)` of an intermediate field `k ⊆ ℂ`. -/
noncomputable def conjField (k : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  k.map conjRatAlgEquiv.toAlgHom

instance finiteDimensional_conjField (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] :
    FiniteDimensional ℚ (conjField k) :=
  (k.equivMap conjRatAlgEquiv.toAlgHom).toLinearEquiv.finiteDimensional

/-- Complex conjugation restricted to a `ℚ`-algebra equivalence `k ≃ₐ[ℚ] conjField k`. -/
noncomputable def conjFieldEquiv (k : IntermediateField ℚ ℂ) : k ≃ₐ[ℚ] conjField k :=
  k.equivMap conjRatAlgEquiv.toAlgHom

/-- Restriction of the conjugated isomorphism `ῑ = ι ∘ c` to `k` factors through `conjField k`. -/
lemma restrictTo_conj (k : IntermediateField ℚ ℂ) (ι : ℂ ≃+* Ω) :
    restrictTo k (starRingAut.trans ι) =
      (restrictTo (conjField k) ι).comp (conjFieldEquiv k).toAlgHom :=
  AlgHom.ext fun _ ↦ rfl

/-- Restriction of the conjugated automorphism `σ' = c ∘ σ ∘ c` to `k` factors through
`conjField k`. -/
lemma restrictTo_conjAut (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ) :
    restrictTo k ((starRingAut.trans σ).trans starRingAut) =
      (conjRatAlgEquiv.toAlgHom.comp (restrictTo (conjField k) σ)).comp
        (conjFieldEquiv k).toAlgHom :=
  AlgHom.ext fun _ ↦ rfl

/-- Conjugation invariance of `avgOver` for `ι ↦ ῑ` (H1 Lemma 1.2(d)). -/
lemma avgOver_conj (k : IntermediateField ℚ ℂ) (u : (k →ₐ[ℚ] Ω) → ℝ) :
    avgOver (conjField k) (fun j ↦ u (j.comp (conjFieldEquiv k).toAlgHom)) = avgOver k u :=
  avgOver_comp_algEquiv (conjFieldEquiv k) u

/-- Conjugation invariance of `avgOver` for `σ ↦ c ∘ σ ∘ c` on `ℂ` (H1 Lemma 1.2(d)). -/
lemma avgOver_conjAut (k : IntermediateField ℚ ℂ) (u : (k →ₐ[ℚ] ℂ) → ℝ) :
    avgOver (conjField k)
      (fun j ↦ u ((conjRatAlgEquiv.toAlgHom.comp j).comp (conjFieldEquiv k).toAlgHom)) =
    avgOver k u := by
  have hcomp : ∀ j : conjField k →ₐ[ℚ] ℂ,
      (conjRatAlgEquiv.toAlgHom.comp j).comp (conjFieldEquiv k).toAlgHom =
        conjRatAlgEquiv.toAlgHom.comp (j.comp (conjFieldEquiv k).toAlgHom) :=
    fun _ ↦ AlgHom.ext fun _ ↦ rfl
  simp only [hcomp]
  rw [avgOver_conj k (fun j ↦ u (conjRatAlgEquiv.toAlgHom.comp j)),
    avgOver_algEquiv_comp k conjRatAlgEquiv u]

end Means

/-! ### Averaged heights -/

/-- The prime of a pair `ι`, as an element of `Nat.Primes`. -/
abbrev _root_.TauCeti.PrimePadicIso.toPrimes (ι : PrimePadicIso) : Nat.Primes :=
  ⟨ι.prime, Fact.out⟩

@[simp]
lemma _root_.TauCeti.PrimePadicIso.coe_toPrimes (ι : PrimePadicIso) :
    (ι.toPrimes : ℕ) = ι.prime :=
  rfl

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- **Averaged height** (H1 Def. 1.3): exponents are functions of level `k`, signed, and the sum of
their means over every finite set of primes containing `T₀` is at most `c`. -/
def AvgHeightLe (c : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k) (H : ℂ)
    (α : (k →ₐ[ℚ] ℂ) → ℝ) (h : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ)
    (T₀ : Finset Nat.Primes),
    H ≠ 0 ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ Real.exp (α (restrictTo k σ))) ∧
    (∀ ι : PrimePadicIso,
      ‖ι.iso (H * y ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ (h ι.toPrimes (restrictTo k ι.iso))) ∧
    ∀ T : Finset Nat.Primes, T₀ ⊆ T →
      avgOver k α + ∑ l ∈ T, avgOver k (h l) * Real.log (l : ℕ) ≤ c

/-- Every uniform height bound (`TauCeti.PrimePadicIso.HeightLe`) yields an averaged height bound (`AvgHeightLe`) with
constant exponents of level `ℚ` (`⊥`) and empty tail threshold `T₀ = ∅`. -/
lemma _root_.TauCeti.PrimePadicIso.HeightLe.toAvgHeightLe (hy : PrimePadicIso.HeightLe y c) :
    AvgHeightLe c y := by
  obtain ⟨H, hH, α, h, -, hα, hh, h_sum⟩ := PrimePadicIso.heightLe_iff.1 hy
  refine ⟨⊥, inferInstance, H, fun _ ↦ α, fun l _ ↦ h l, ∅, hH, hα, hh, fun T _ ↦ ?_⟩
  simp only [avgOver_const]
  let T' : Finset ℕ := T.map ⟨fun l : Nat.Primes ↦ (l : ℕ), fun _ _ h ↦ Subtype.ext h⟩
  have hT' : ∀ l ∈ T', l.Prime := by
    intro l hl
    obtain ⟨p, -, rfl⟩ := mem_map.1 hl
    exact p.prop
  have h_le := h_sum T' hT'
  rwa [sum_map] at h_le

namespace AvgHeightLe

/-! ### The calculus of averaged heights (H1 Proposition 1.5) -/

/-- Monotonicity of averaged heights: if `y` has averaged height at most `c ≤ c'` and
`‖ι (y' ι)‖ ≤ ‖ι (y ι)‖` at every `ι`, then `y'` has averaged height at most `c'`. -/
lemma mono (hy : AvgHeightLe c y) (hc : c ≤ c')
    (h_le : ∀ ι : PrimePadicIso, ‖ι.iso (y' ι)‖ ≤ ‖ι.iso (y ι)‖) : AvgHeightLe c' y' := by
  obtain ⟨k, hk, H, α, h, T₀, hH, hα, hh, h_sum⟩ := hy
  refine ⟨k, hk, H, α, h, T₀, hH, hα, fun ι ↦ ?_, fun T hT ↦ (h_sum T hT).trans hc⟩
  calc ‖ι.iso (H * y' ι)‖ ≤ ‖ι.iso (H * y ι)‖ := by
        simpa only [map_mul, norm_mul] using mul_le_mul_of_nonneg_left (h_le ι) (norm_nonneg _)
    _ ≤ ((ι.prime : ℕ) : ℝ) ^ (h ι.toPrimes (restrictTo k ι.iso)) := hh ι

/-- Multiplying `y ι` by a rational power `N ι ^ e ι` of a natural number `N ι` coprime to the
prime of `ι` preserves averaged height bounds. -/
lemma rpow_mul (hy : AvgHeightLe c y) (hc : c ≤ c') {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    AvgHeightLe c' fun ι : PrimePadicIso ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * y ι := by
  refine hy.mono hc fun ι ↦ ?_
  have h_exp : (e ι : ℝ) * (e ι).den = (e ι).num := mod_cast (e ι).mul_den_eq_num
  have h_pow : (((N ι : ℝ) ^ (e ι : ℝ) : ℝ) : ℂ) ^ (e ι).den = (N ι : ℂ) ^ (e ι).num := by
    simp [← Complex.ofReal_pow, ← rpow_mul_natCast, h_exp]
  have h_unit : ‖ι.iso ((N ι : ℝ) ^ (e ι : ℝ) : ℝ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (e ι).den_nz, ← norm_pow, ← map_pow, h_pow]
    simp [(hN ι).norm_natCast_eq_one]
  rw [map_mul, norm_mul, h_unit, one_mul]

/-- Constructing an `AvgHeightLe` witness from logarithmic bounds `exp (e l j)` at finite places;
the exponents `e l` may have any sign and no positive parts are taken. -/
lemma of_mul_le {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] {H : ℂ}
    {α : (k →ₐ[ℚ] ℂ) → ℝ} {e : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ}
    {T₀ : Finset Nat.Primes} (hH : H ≠ 0)
    (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp (α (restrictTo k σ)))
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e ι.toPrimes (restrictTo k ι.iso)))
    (h_sum : ∀ T : Finset Nat.Primes, T₀ ⊆ T → avgOver k α + ∑ l ∈ T, avgOver k (e l) ≤ c) :
    AvgHeightLe c y := by
  refine ⟨k, inferInstance, H, α, fun l j ↦ (log (l : ℕ))⁻¹ * e l j, T₀, hH, hα, fun ι ↦ ?_,
    fun T hT ↦ ?_⟩
  · have hlog : log (ι.prime : ℕ) ≠ 0 := (Fact.out : ι.prime.Prime).log_pos.ne'
    rw [rpow_def_of_pos (mod_cast (Fact.out : ι.prime.Prime).pos), mul_inv_cancel_left₀ hlog]
    exact he ι
  · convert h_sum T hT using 2
    refine sum_congr rfl fun l _ ↦ ?_
    have hlog : log (l : ℕ) ≠ 0 := l.prop.log_pos.ne'
    rw [avgOver_smul, mul_comm (log (l : ℕ))⁻¹, mul_assoc, inv_mul_cancel₀ hlog, mul_one]

/-- Constructing an `AvgHeightLe` witness with trivial multiplier `H = 1` from logarithmic bounds
`exp (e l j)` at finite places. -/
lemma of_le {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {e : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ} {T₀ : Finset Nat.Primes}
    (h_sum : ∀ T : Finset Nat.Primes, T₀ ⊆ T → ∑ l ∈ T, avgOver k (e l) ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.toPrimes (restrictTo k ι.iso))) :
    AvgHeightLe c y :=
  of_mul_le (α := 0) (T₀ := T₀) one_ne_zero (by simp) (by simpa using h_norm)
    (by simpa using h_sum)

/-- If `H ≠ 0` and `|σ H| ≤ exp (α (restrictTo k σ))` for all `σ : ℂ ≃+* ℂ`, then the constant
family `H⁻¹` has averaged height at most `avgOver k α`. -/
lemma inv_const {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] {H : ℂ}
    {α : (k →ₐ[ℚ] ℂ) → ℝ} (hH : H ≠ 0)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp (α (restrictTo k σ))) :
    AvgHeightLe (avgOver k α) fun _ : PrimePadicIso ↦ H⁻¹ :=
  of_mul_le (e := fun _ _ ↦ 0) (T₀ := ∅) hH h_conj (by simp [hH]) (by simp)

/-- Pointwise products of families add averaged height bounds, merging levels to `k ⊔ k'`. -/
lemma mul (hy : AvgHeightLe c y) (hy' : AvgHeightLe c' y') : AvgHeightLe (c + c') (y * y') := by
  obtain ⟨k, hk, H, α, h, T₀, hH, hα, hh, h_sum⟩ := hy
  obtain ⟨k', hk', H', α', h', T₀', hH', hα', hh', h_sum'⟩ := hy'
  let K : IntermediateField ℚ ℂ := k ⊔ k'
  let i₁ : k →ₐ[ℚ] K := inclusion le_sup_left
  let i₂ : k' →ₐ[ℚ] K := inclusion le_sup_right
  refine ⟨K, inferInstance, H * H',
    fun j ↦ α (j.comp i₁) + α' (j.comp i₂),
    fun l j ↦ h l (j.comp i₁) + h' l (j.comp i₂),
    T₀ ∪ T₀', mul_ne_zero hH hH', fun σ ↦ ?_, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · have h1 := hα σ
    have h2 := hα' σ
    rw [restrictTo_eq_comp_inclusion le_sup_left] at h1
    rw [restrictTo_eq_comp_inclusion le_sup_right] at h2
    simpa [exp_add] using mul_le_mul h1 h2 (norm_nonneg _) (exp_nonneg _)
  · have h1 := hh ι
    have h2 := hh' ι
    rw [restrictTo_eq_comp_inclusion le_sup_left] at h1
    rw [restrictTo_eq_comp_inclusion le_sup_right] at h2
    calc ‖ι.iso (H * H' * (y * y') ι)‖ = ‖ι.iso (H * y ι)‖ * ‖ι.iso (H' * y' ι)‖ := by
          rw [Pi.mul_apply, mul_mul_mul_comm, map_mul, norm_mul]
      _ ≤ ((ι.prime : ℕ) : ℝ) ^ (h ι.toPrimes ((restrictTo K ι.iso).comp i₁)) *
            ((ι.prime : ℕ) : ℝ) ^ (h' ι.toPrimes ((restrictTo K ι.iso).comp i₂)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ((ι.prime : ℕ) : ℝ) ^ (h ι.toPrimes ((restrictTo K ι.iso).comp i₁) +
            h' ι.toPrimes ((restrictTo K ι.iso).comp i₂)) :=
          (rpow_add (mod_cast (Fact.out : ι.prime.Prime).pos) _ _).symm
  · rw [avgOver_add, avgOver_comp_restrict le_sup_left, avgOver_comp_restrict le_sup_right]
    have h_fin : ∑ l ∈ T, avgOver K (fun j ↦ h l (j.comp i₁) + h' l (j.comp i₂)) * log (l : ℕ) =
        ∑ l ∈ T, avgOver k (h l) * log (l : ℕ) + ∑ l ∈ T, avgOver k' (h' l) * log (l : ℕ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [avgOver_add, avgOver_comp_restrict le_sup_left, avgOver_comp_restrict le_sup_right,
        add_mul]
    rw [h_fin]
    have hT₁ : T₀ ⊆ T := subset_union_left.trans hT
    have hT₂ : T₀' ⊆ T := subset_union_right.trans hT
    linarith only [h_sum T hT₁, h_sum' T hT₂]

/-- Finite pointwise products add averaged height bounds. -/
lemma prod {κ : Type*} {s : Finset κ} {c : κ → ℝ} {y : κ → PrimePadicIso → ℂ}
    (hy : ∀ i ∈ s, AvgHeightLe (c i) (y i)) : AvgHeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by
  induction s using cons_induction with
  | empty => exact of_le (k := ⊥) (e := fun _ _ ↦ 0) (T₀ := ∅) (by simp) (by simp)
  | cons i s hi ih =>
    simpa using (hy i (mem_cons_self i s)).mul (ih fun j hj ↦ hy j (mem_cons_of_mem hj))

/-- Pointwise natural powers scale averaged height bounds by the exponent. -/
lemma pow (hy : AvgHeightLe c y) (n : ℕ) : AvgHeightLe (n * c) (y ^ n) := by
  simpa using prod (s := range n) fun _ _ ↦ hy

/-! ### The product formula (H1 Theorem 1.4) -/

/-- Let `H ≠ 0` be algebraic over `ℚ` of degree `n = [ℚ(H) : ℚ]`, and let `F` be an algebraically
closed normed field of characteristic zero with `#ℂ = #F`. If `‖ι H‖ ≤ exp (f (restrictTo k ι))`
for all `ι : ℂ ≃+* F`, then `log ‖N_{ℚ(H)/ℚ}(H)‖_F ≤ n * avgOver k f`. -/
lemma log_norm_algebraMap_norm_gen_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
    (hF : Cardinal.mk ℂ = Cardinal.mk F) {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {H : ℂ} (hH : H ≠ 0) (h_alg : IsAlgebraic ℚ H) {f : (k →ₐ[ℚ] F) → ℝ}
    (hf : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp (f (restrictTo k ι))) :
    log ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖ ≤ finrank ℚ ℚ⟮H⟯ * avgOver k f := by
  classical
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional h_alg.isIntegral
  have : NumberField ℚ⟮H⟯ := { to_finiteDimensional := inferInstance }
  let K : IntermediateField ℚ ℂ := k ⊔ ℚ⟮H⟯
  have : NumberField K := { to_finiteDimensional := inferInstance }
  let _ : Fintype (ℚ⟮H⟯ →ₐ[ℚ] F) := Fintype.ofFinite _
  -- Express `log ‖N_{ℚ(H)/ℚ}(H)‖` as the sum of `log ‖σ H‖` over all embeddings `σ : ℚ(H) →ₐ[ℚ] F`.
  have hgen_ne : gen ℚ H ≠ 0 := by simpa [Subtype.ext_iff] using hH
  have h_log_norm : log ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖ =
      ∑ σ : ℚ⟮H⟯ →ₐ[ℚ] F, log ‖σ (gen ℚ H)‖ := by
    rw [norm_eq_prod_embeddings, norm_prod, log_prod fun (σ : ℚ⟮H⟯ →ₐ[ℚ] F) _ ↦
      _root_.norm_ne_zero_iff.2 ((map_ne_zero_iff σ σ.injective).2 hgen_ne)]
    exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl
  have h_card : (Fintype.card (ℚ⟮H⟯ →ₐ[ℚ] F) : ℝ) = finrank ℚ ℚ⟮H⟯ := by
    exact_mod_cast (Nat.card_eq_fintype_card (α := ℚ⟮H⟯ →ₐ[ℚ] F)).symm.trans
      (natCard_algHom_eq_finrank ℚ⟮H⟯)
  have h_fin_pos : (finrank ℚ ℚ⟮H⟯ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have h_eq_avg : log ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖ =
      finrank ℚ ℚ⟮H⟯ * avgOver ℚ⟮H⟯ (fun σ : ℚ⟮H⟯ →ₐ[ℚ] F ↦ log ‖σ (gen ℚ H)‖) := by
    rw [h_log_norm, avgOver_eq_sum, h_card]
    field_simp [h_fin_pos]
  -- Lift both means to `K = k ⊔ ℚ(H)` and compare pointwise by extending each `j : K →ₐ[ℚ] F`.
  rw [h_eq_avg]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← avgOver_comp_restrict (k' := K) le_sup_right,
    ← avgOver_comp_restrict (k' := K) le_sup_left]
  refine avgOver_mono fun j ↦ ?_
  obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* F, ∀ a : K, ι a = j a :=
    exists_ringEquiv_extend hF K.val.toRingHom j Subtype.val_injective j.injective
  have h_res : restrictTo k ι = j.comp (inclusion le_sup_left) :=
    AlgHom.ext fun x ↦ hι (inclusion le_sup_left x)
  have h_img : (j.comp (inclusion le_sup_right)) (gen ℚ H) = ι H :=
    (hι (inclusion le_sup_right (gen ℚ H))).symm
  rw [h_img, ← h_res]
  exact (log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero_iff ι ι.injective).2 hH))).2 (hf ι)

/-- **Product formula for averaged heights** (H1 Theorem 1.4(a)): if the constant family `1` has
averaged height at most `c`, then `0 ≤ c`. -/
lemma nonneg_of_one (h_one : AvgHeightLe c 1) : 0 ≤ c := by
  classical
  obtain ⟨k, hk, H, α, h, T₀, hH, hα, hh, h_sum⟩ := h_one
  have h_padic (l : Nat.Primes) (ι : ℂ ≃+* PadicAlgCl l) :
      ‖ι H‖ ≤ exp (h l (restrictTo k ι) * log (l : ℕ)) := by
    have hl : ‖ι (H * 1)‖ ≤ ((l : ℕ) : ℝ) ^ (h l (restrictTo k ι)) := hh ⟨l, ι⟩
    simpa [rpow_def_of_pos (mod_cast l.prop.pos : (0 : ℝ) < (l : ℕ)), mul_comm] using hl
  -- `H` is algebraic because `α` takes finitely many values, bounding every conjugate of `H`.
  have h_alg : IsAlgebraic ℚ H := by
    let _ : Fintype (k →ₐ[ℚ] ℂ) := Fintype.ofFinite _
    let B : ℝ := ∑ j : k →ₐ[ℚ] ℂ, exp (α j)
    refine isAlgebraic_of_bounded_real_orbits fun σ ↦ ⟨B, fun n ↦ ?_⟩
    exact (Complex.re_le_norm _).trans ((hα (σ ^ n).toRingEquiv).trans
      (single_le_sum (f := fun j ↦ exp (α j)) (fun j _ ↦ (exp_pos _).le) (mem_univ _)))
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional h_alg.isIntegral
  let q : ℚ := Algebra.norm ℚ (gen ℚ H)
  let n : ℕ := finrank ℚ ℚ⟮H⟯
  have h_inf : log q ≤ n * avgOver k α := by
    rw [← log_abs]
    simpa [Complex.norm_real] using log_norm_algebraMap_norm_gen_le rfl hH h_alg hα
  have h_fin (l : Nat.Primes) : log (padicNorm l q) ≤ n * (avgOver k (h l) * log (l : ℕ)) := by
    have h1 := log_norm_algebraMap_norm_gen_le (f := fun j ↦ h l j * log (l : ℕ))
      mk_complex_eq_mk_padicAlgCl hH h_alg (h_padic l)
    rw [← Padic.eq_padicNorm, ← PadicAlgCl.norm_extends]
    have hmul : avgOver k (fun j ↦ h l j * log (l : ℕ)) = avgOver k (h l) * log (l : ℕ) := by
      simpa [mul_comm] using avgOver_smul k (log (l : ℕ)) (h l)
    simpa [hmul, n, q] using h1
  -- Take a bound `M` exceeding `|q.num|`, `q.den`, and every prime in `T₀`.
  let M : ℕ := max (q.num.natAbs + q.den + 1) (T₀.sup (fun l : Nat.Primes ↦ (l : ℕ)) + 1)
  have h_num_lt : q.num.natAbs < M := lt_of_lt_of_le (by omega) (le_max_left _ _)
  have h_den_lt : q.den < M := lt_of_lt_of_le (by omega) (le_max_left _ _)
  let T : Finset Nat.Primes :=
    ((range M).filter Nat.Prime).attach.map
      ⟨fun p : { x // x ∈ (range M).filter Nat.Prime } ↦ ⟨p.1, (mem_filter.1 p.2).2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)⟩
  have hT₀ : T₀ ⊆ T := fun l hl ↦ by
    have hlM : (l : ℕ) < M :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := fun p : Nat.Primes ↦ (p : ℕ)) hl))
        (le_max_right _ _)
    exact mem_map.2 ⟨⟨(l : ℕ), mem_filter.2 ⟨mem_range.2 hlM, l.prop⟩⟩, mem_attach _ _, rfl⟩
  have h_sum_eq : ∑ l ∈ range M with l.Prime, log (padicNorm l q) =
      ∑ l ∈ T, log (padicNorm l q) := by
    rw [sum_map]
    exact (sum_attach ((range M).filter Nat.Prime) (fun l ↦ log (padicNorm l q))).symm
  refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.2 (finrank_pos : 0 < n))
  calc 0 = log q + ∑ l ∈ range M with l.Prime, log (padicNorm l q) := by
        simpa only [Real.log_abs] using
          (Rat.log_abs_add_sum_log_padicNorm_eq_zero q (B := M) h_num_lt h_den_lt).symm
    _ = log q + ∑ l ∈ T, log (padicNorm l q) := by rw [h_sum_eq]
    _ ≤ n * avgOver k α + ∑ l ∈ T, n * (avgOver k (h l) * log (l : ℕ)) :=
        add_le_add h_inf (sum_le_sum fun l _ ↦ h_fin l)
    _ = n * (avgOver k α + ∑ l ∈ T, avgOver k (h l) * log (l : ℕ)) := by rw [mul_add, mul_sum]
    _ ≤ n * c := mul_le_mul_of_nonneg_left (h_sum T hT₀) n.cast_nonneg

/-- Consequence of the product formula (H1 Theorem 1.4(b)): if `z ≠ 0`, the constant family `z`
has averaged height at most `c`, and `|σ z| ≤ exp (c' (restrictTo k σ))` for all `σ : ℂ ≃+* ℂ`,
then `-c ≤ avgOver k c'`. -/
lemma neg_le_of_norm_map_le {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {z : ℂ} {c' : (k →ₐ[ℚ] ℂ) → ℝ} (h_height : AvgHeightLe c fun _ : PrimePadicIso ↦ z)
    (hz : z ≠ 0) (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp (c' (restrictTo k σ))) :
    -c ≤ avgOver k c' := by
  have h_one : AvgHeightLe (avgOver k c' + c) 1 := by
    simpa [Pi.mul_def, Pi.one_def, hz] using (inv_const hz h_conj).mul h_height
  linarith only [h_one.nonneg_of_one]

end AvgHeightLe

end New
