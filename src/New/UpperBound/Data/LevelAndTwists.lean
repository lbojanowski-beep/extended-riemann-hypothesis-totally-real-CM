module

import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.RingTheory.DedekindDomain.Different
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.CM.Polarization
public import Lib.Weil.Construction.WeilDatum
public import Lib.Weil.Lift
public import New.Derivatives.Field.TowerChosenPlaces
public import New.Reduction.Data.TowerSizes

/-!
# Tower Level, Twists, Unconditional `WeilData (P.E s)`, and Chosen-Place Characters

Bridges `New.Reduction.Data.TowerSizes` and `New.Derivatives.Field.TowerChosenPlaces` to
`New.UpperBound.*`:

* `New.Tower.instWeilDataE`: unconditional `WeilData (P.E s)` via
  `exists_isPrincipalCMPolarization_with_traceOne`, `differentIdeal (𝓞 P.L) (𝓞 (P.E s))`
  conjugate-pair splitting, `TowerDatum.buildWeilDatum`, and `New.nonempty_splittingChar` (using
  `IsCyclotomicExtension.Rat.norm_toInteger_sub_one_eq_one` rather than `N_{E/L}(ζ - 1) = 1`).
* `New.Tower.Data.targetParameter`, `TameChar`, `Twist`, `MFoldTwist`, `LiftIndex`,
  `untwistedLiftChar`, `liftChar`, `liftTamePart`, `chainChar`.
* `New.Tower.Data.piM`, `IsChosen`, `ChosenPlace`, `chiMLocalRoot`, `chiMLocal`, `chiZero`, `chiM`,
  `CriticalPair`, `finite_criticalPair`, `not_isChosen_at_N`, `v_weilData_j_mul_alpha_mul_star`.
-/

public section

noncomputable section

open NumberField Ideal Polynomial Finset Complex Algebra MulChar
open scoped ComplexConjugate nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace New.Tower

/-! ## Unconditional `WeilData (P.E s)` via `TowerDatum` and `New.nonempty_splittingChar` -/

section WeilDataE

private lemma isIntegral_of_sq_sub_add_eq_zero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {c x : A} (hc : IsIntegral R c) (hx : x ^ 2 - x + c = 0) :
    IsIntegral R x := by
  classical
  let S : Subalgebra R A := Algebra.adjoin R ({c} : Set A)
  obtain ⟨s₀, hs₀⟩ := hc.fg_adjoin_singleton
  let t₀ : Finset A := s₀ ∪ s₀.image (· * x)
  let B : Subalgebra R A := Algebra.adjoin R ({c, x} : Set A)
  let M : Submodule R A := Submodule.span R (t₀ : Set A)
  have hS_eq : Submodule.span R (s₀ : Set A) = S.toSubmodule := hs₀
  have hS_sub : ∀ y ∈ S, y ∈ M := fun y hy ↦
    Submodule.span_mono (Finset.coe_subset.2 Finset.subset_union_left) (hS_eq.symm ▸ hy)
  have hSx_sub : ∀ y ∈ S, y * x ∈ M := by
    intro y hy
    rw [← Subalgebra.mem_toSubmodule, ← hS_eq] at hy
    refine Submodule.span_induction (fun a ha ↦ Submodule.subset_span ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact M.add_mem ha hb)
      (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact M.smul_mem r ha) hy
    exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, ha, rfl⟩))
  have hx2 : x * x = x - c := by linear_combination hx
  have hcS : c ∈ S := Algebra.subset_adjoin rfl
  have hgen_mul : ∀ u ∈ t₀, ∀ v ∈ t₀, u * v ∈ M := by
    intro u hu v hv
    rcases Finset.mem_union.1 hu with hu0 | hu1 <;>
      rcases Finset.mem_union.1 hv with hv0 | hv1
    · have haS : u ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span hu0
      have hbS : v ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span hv0
      exact hS_sub _ (S.mul_mem haS hbS)
    · obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.1 hv1
      have haS : u ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span hu0
      have hbS : b ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span hb0
      simpa only [mul_assoc] using hSx_sub _ (S.mul_mem haS hbS)
    · obtain ⟨a, ha0, rfl⟩ := Finset.mem_image.1 hu1
      have haS : a ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span ha0
      have hbS : v ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span hv0
      have heq : (a * x) * v = (a * v) * x := by ring
      rw [heq]
      exact hSx_sub _ (S.mul_mem haS hbS)
    · obtain ⟨a, ha0, rfl⟩ := Finset.mem_image.1 hu1
      obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.1 hv1
      have haS : a ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span ha0
      have hbS : b ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span hb0
      have heq : (a * x) * (b * x) = (a * b) * x - (a * b * c) := by
        calc (a * x) * (b * x) = (a * b) * (x * x) := by ring
          _ = (a * b) * (x - c) := by rw [hx2]
          _ = (a * b) * x - (a * b * c) := by ring
      rw [heq]
      exact M.sub_mem (hSx_sub _ (S.mul_mem haS hbS)) (hS_sub _ (S.mul_mem (S.mul_mem haS hbS) hcS))
  have hM_mul : ∀ y ∈ M, ∀ z ∈ M, y * z ∈ M := by
    intro y hy z hz
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact M.add_mem ha hb)
      (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact M.smul_mem r ha) hy
    refine Submodule.span_induction (fun v hv ↦ hgen_mul u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv))
      (by simp) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact M.add_mem ha hb)
      (fun r a _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem r ha) hz
  have hB_le_M : B.toSubmodule ≤ M := by
    intro y hy
    change y ∈ B at hy
    refine Algebra.adjoin_induction ?_ (fun r ↦ ?_) (fun _ _ _ _ ha hb ↦ M.add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ hM_mul _ ha _ hb) hy
    · intro b hb
      rcases Set.mem_insert_iff.1 hb with rfl | hb2
      · exact hS_sub b hcS
      · rw [Set.mem_singleton_iff.1 hb2]
        simpa using hSx_sub 1 S.one_mem
    · exact hS_sub _ (S.algebraMap_mem r)
  have hM_le_B : M ≤ B.toSubmodule := by
    refine Submodule.span_le.2 fun y hy ↦ ?_
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy0 | hy1
    · have hyS : y ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span hy0
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hyS
    · obtain ⟨a, ha0, rfl⟩ := Finset.mem_image.1 hy1
      have haS : a ∈ S := by rw [← Subalgebra.mem_toSubmodule, ← hS_eq]; exact Submodule.subset_span ha0
      have haB : a ∈ B := Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) haS
      exact B.mul_mem haB (Algebra.subset_adjoin (by simp))
  have hB_eq : B.toSubmodule = M := le_antisymm hB_le_M hM_le_B
  exact IsIntegral.of_mem_of_fg B ⟨t₀, hB_eq.symm⟩ x (Algebra.subset_adjoin (by simp))

private lemma exists_k8_delta_add_one (P : Parameters) : ∃ k8 : 𝓞 P.F, P.δ + 1 = 8 * k8 := by
  obtain ⟨k0, hk0⟩ := P.delta_congr_neg_sq
  obtain ⟨q8, hq8⟩ := P.two_dvd_q₀
  have h_u8 : (8 : ℤ) ∣ ((familyUnitShift P.F P.q₀ : ℤ) ^ 2 - 1) := by
    unfold familyUnitShift
    split_ifs with hEven
    · norm_num
    · obtain ⟨t, ht⟩ := P.sixteen_dvd_q₀
      have hq4 : P.q₀ / 4 = 4 * t := by omega
      rw [hq4]
      refine ⟨t + 2 * t ^ 2, ?_⟩
      push_cast
      ring
  obtain ⟨m8, hm8⟩ := h_u8
  refine ⟨(q8 : 𝓞 P.F) * k0 - (m8 : 𝓞 P.F), ?_⟩
  have hm8_O : ((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 P.F) ^ 2 - 1 = 8 * (m8 : 𝓞 P.F) := by
    exact_mod_cast hm8
  have h4q_O : ((4 * P.q₀ : ℕ) : 𝓞 P.F) = 8 * (q8 : 𝓞 P.F) := by
    exact_mod_cast show 4 * P.q₀ = 8 * q8 by omega
  simp only [Nat.cast_pow] at hk0
  rw [h4q_O] at hk0
  linear_combination hk0 - hm8_O

private def fFLplus (P : Parameters) : P.F →ₐ[ℚ] RealSubfield P.L where
  toFun a := ⟨algebraMap P.F P.L a, by
    rw [New.mem_maximalRealSubfield_iff_star_eq]
    obtain ⟨v⟩ : Nonempty (InfinitePlace P.L) := inferInstance
    apply (New.Φ v).injective
    have hreal : ComplexEmbedding.IsReal ((New.Φ v).comp (algebraMap P.F P.L)) :=
      NumberField.IsTotallyReal.complexEmbedding_isReal _
    have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) a
    rw [New.map_star_complex]
    exact hconj⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' _ := Subtype.ext (by simp)

private def eFLplus (P : Parameters) : P.F ≃ₐ[ℚ] RealSubfield P.L := by
  refine AlgEquiv.ofBijective (fFLplus P) ?_
  have hdegF : 2 * Module.finrank ℚ P.F = Module.finrank ℚ P.L := by
    have hFL : Module.finrank P.F P.L = 2 := by
      rw [(AdjoinRoot.powerBasis (P.irreducible_deltaPoly_F).ne_zero).finrank,
        AdjoinRoot.powerBasis_dim, P.deltaPoly_natDegree]
    rw [← Module.finrank_mul_finrank ℚ P.F P.L, hFL, mul_comm]
  have hdegLplus : 2 * Module.finrank ℚ (RealSubfield P.L) = Module.finrank ℚ P.L := by
    have hq : Module.finrank (RealSubfield P.L) P.L = 2 :=
      Algebra.IsQuadraticExtension.finrank_eq_two _ _
    rw [← Module.finrank_mul_finrank ℚ (RealSubfield P.L) P.L, hq, mul_comm]
  have hfin_eq : Module.finrank ℚ P.F = Module.finrank ℚ (RealSubfield P.L) := by omega
  have hinj : Function.Injective (fFLplus P).toLinearMap := (fFLplus P).injective
  have hsurj : Function.Surjective (fFLplus P).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj
  exact ⟨(fFLplus P).injective, hsurj⟩

@[simp]
private lemma coe_eFLplus (P : Parameters) (a : P.F) :
    ((eFLplus P a : RealSubfield P.L) : P.L) = algebraMap P.F P.L a := rfl

lemma exists_base_polarization (P : Parameters) :
    ∃ (𝔟_L : (FractionalIdeal (𝓞 P.L)⁰ P.L)ˣ) (j_L : P.L),
      IsPrincipalCMPolarization (CMTypeDatum.ofClass P.L) 𝔟_L j_L ∧
      IsIntegral ℤ j_L⁻¹ ∧
      IsIntegral ℤ ((1 - j_L⁻¹) / 2) := by
  let e : 𝓞 P.F ≃+* 𝓞 (RealSubfield P.L) :=
    NumberField.RingOfIntegers.mapRingEquiv (eFLplus P).toRingEquiv
  let δ_plus : 𝓞 (RealSubfield P.L) := e P.δ
  have hδ_plus_coe : (δ_plus : RealSubfield P.L) = eFLplus P (P.δ : P.F) := rfl
  have hδ_plus_L : ((δ_plus : RealSubfield P.L) : P.L) = algebraMap P.F P.L (P.δ : P.F) := rfl
  have hδ_pos : NumberField.IsTotallyPositive (δ_plus : RealSubfield P.L) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    let ψ : P.F →+* ℝ := (InfinitePlace.embedding_of_isReal hw).comp (eFLplus P).toRingHom
    have hpos := P.delta_isTotallyPositive ψ
    simpa [ψ, hδ_plus_coe] using hpos
  have hξ₀_int : IsIntegral ℤ P.sqrtNegDelta := by
    refine IsIntegral.of_pow two_pos ?_
    rw [P.sqrtNegDelta_sq]
    exact (P.δ.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ P.F P.L)).neg
  let ξ₀ : 𝓞 P.L := ⟨P.sqrtNegDelta, hξ₀_int⟩
  have hξ₀_star : star ξ₀ = -ξ₀ := by
    apply Subtype.ext
    obtain ⟨v⟩ : Nonempty (InfinitePlace P.L) := inferInstance
    apply (New.Φ v).injective
    have hre : (New.Φ v (ξ₀ : P.L)).re = 0 :=
      (P.embedding_sqrtNegDelta_re_and_im_ne_zero (New.Φ v)).1
    change New.Φ v ((star ξ₀ : 𝓞 P.L) : P.L) = New.Φ v (-(ξ₀ : P.L))
    rw [New.coe_star_ringOfIntegers, New.map_star_complex, map_neg]
    exact Complex.ext (by simp [hre]) (by simp)
  have hξ₀_sq : (ξ₀ : P.L) ^ 2 = -(algebraMap (𝓞 (RealSubfield P.L)) P.L δ_plus) := by
    change P.sqrtNegDelta ^ 2 = -((δ_plus : RealSubfield P.L) : P.L)
    rw [P.sqrtNegDelta_sq, hδ_plus_L]
  have h8 : (8 : 𝓞 (RealSubfield P.L)) ∣ δ_plus + 1 := by
    obtain ⟨c, hc⟩ := exists_k8_delta_add_one P
    refine ⟨e c, ?_⟩
    have hmap := congrArg e hc
    simpa only [map_add, map_mul, map_ofNat, map_one] using hmap
  have hnorm_δplus : Algebra.norm ℤ δ_plus = (P.ellDelta : ℤ) := by
    have hnormF : Algebra.norm ℤ P.δ = (P.ellDelta : ℤ) :=
      norm_int_eq_absNorm_of_isTotallyPositive P.delta_isTotallyPositive
    have hQ : Algebra.norm ℚ (δ_plus : RealSubfield P.L) = Algebra.norm ℚ (P.δ : P.F) := by
      apply (algebraMap ℚ ℂ).injective
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ, Algebra.norm_eq_prod_embeddings ℚ ℂ]
      let eEmb : (RealSubfield P.L →ₐ[ℚ] ℂ) ≃ (P.F →ₐ[ℚ] ℂ) :=
        { toFun := fun ψ ↦ ψ.comp (eFLplus P).toAlgHom
          invFun := fun φ ↦ φ.comp (eFLplus P).symm.toAlgHom
          left_inv := fun ψ ↦ by ext x; simp
          right_inv := fun φ ↦ by ext x; simp }
      exact Fintype.prod_equiv eEmb _ _ fun ψ ↦ by simp [eEmb, hδ_plus_coe]
    have hQ' : (Algebra.norm ℤ δ_plus : ℚ) = (Algebra.norm ℤ P.δ : ℚ) := by
      rw [Algebra.coe_norm_int, Algebra.coe_norm_int]
      exact hQ
    exact Int.cast_injective (α := ℚ) (hQ'.trans (congrArg (Int.cast : ℤ → ℚ) hnormF))
  have h_span_sq : Ideal.span {ξ₀} ^ 2 =
      (Ideal.span {δ_plus}).map (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L)) := by
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_eq_span_singleton]
    have hsqInt : ξ₀ ^ 2 = -(algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L) δ_plus) :=
      NumberField.RingOfIntegers.coe_injective hξ₀_sq
    rw [hsqInt]
    exact ⟨-1, by simp⟩
  have h_absNorm_ξ₀ : Ideal.absNorm (Ideal.span {ξ₀}) = P.ellDelta := by
    have h_rel : Ideal.absNorm ((Ideal.span {δ_plus}).map (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L))) =
        Ideal.absNorm (Ideal.span {δ_plus}) ^ 2 := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.absNorm_span_singleton,
        Ideal.absNorm_span_singleton]
      have hQ : Algebra.norm ℚ (algebraMap (RealSubfield P.L) P.L (δ_plus : RealSubfield P.L)) =
          Algebra.norm ℚ (δ_plus : RealSubfield P.L) ^ 2 := by
        rw [← Algebra.norm_norm (R := ℚ) (S := RealSubfield P.L),
          Algebra.norm_algebraMap,
          Algebra.IsQuadraticExtension.finrank_eq_two, map_pow]
      have h1 : (Algebra.norm ℤ (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L) δ_plus) : ℚ) =
          Algebra.norm ℚ (algebraMap (RealSubfield P.L) P.L (δ_plus : RealSubfield P.L)) :=
        Algebra.coe_norm_int _
      have h2 : (Algebra.norm ℤ δ_plus : ℚ) = Algebra.norm ℚ (δ_plus : RealSubfield P.L) :=
        Algebra.coe_norm_int _
      have h3 : Algebra.norm ℤ (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L) δ_plus) =
          Algebra.norm ℤ δ_plus ^ 2 :=
        Int.cast_injective (α := ℚ) (h1.trans (hQ.trans (by rw [← h2]; simp)))
      rw [h3, Int.natAbs_pow]
    have h1 : Ideal.absNorm (Ideal.span {ξ₀}) ^ 2 = P.ellDelta ^ 2 := by
      rw [← map_pow, h_span_sq, h_rel, Ideal.absNorm_span_singleton, hnorm_δplus, Int.natAbs_natCast]
    exact Nat.pow_left_injective two_ne_zero h1
  have hQ_max : (Ideal.span {ξ₀}).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, fun J x hJ_gt hx_not hxJ ↦ ?_⟩
    · intro h1
      have htop : Ideal.span {ξ₀} = ⊤ := (Ideal.eq_top_iff_one _).2 h1
      have : Ideal.absNorm (Ideal.span {ξ₀}) = 1 := by rw [htop, Ideal.absNorm_top]
      rw [h_absNorm_ξ₀] at this
      exact P.ellDelta_prime.ne_one this
    · have hle : Ideal.span {ξ₀} ≤ J := hJ_gt
      have hdvd_ideal : J ∣ Ideal.span {ξ₀} := Ideal.dvd_iff_le.2 hle
      obtain ⟨K, hK⟩ := hdvd_ideal
      have hdvd : Ideal.absNorm J ∣ Ideal.absNorm (Ideal.span {ξ₀}) :=
        Ideal.absNorm_dvd_absNorm_of_le hle
      rw [h_absNorm_ξ₀] at hdvd
      rcases (Nat.dvd_prime P.ellDelta_prime).1 hdvd with h1 | hell
      · exact (Ideal.eq_top_iff_one _).1 (Ideal.absNorm_eq_one_iff.1 h1)
      · have hnorm_eq := congrArg Ideal.absNorm hK
        rw [h_absNorm_ξ₀, map_mul, hell] at hnorm_eq
        have hK1 : Ideal.absNorm K = 1 := by
          have := P.ellDelta_prime.pos
          nlinarith
        have hK_top : K = ⊤ := Ideal.absNorm_eq_one_iff.1 hK1
        rw [hK_top, mul_top] at hK
        rw [hK] at hx_not
        exact absurd hxJ hx_not
  have hQ_prime : (Ideal.span {ξ₀}).IsPrime := hQ_max.isPrime
  have hQ_ne : Ideal.span {ξ₀} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    intro h0
    have : Ideal.absNorm (Ideal.span {ξ₀}) = 0 := by simp [h0]
    rw [h_absNorm_ξ₀] at this
    exact P.ellDelta_prime.ne_zero this
  have hδplus_max : (Ideal.span {δ_plus}).IsMaximal := by
    have hmap : Ideal.span {δ_plus} = (Ideal.span {P.δ}).map e.toRingHom := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    have _ : (Ideal.span {P.δ}).IsMaximal := P.span_delta_isMaximal
    rw [hmap]
    exact Ideal.map_isMaximal_of_equiv e
  have _ : (Ideal.span {ξ₀}).LiesOver (Ideal.span {δ_plus}) := by
    refine ⟨?_⟩
    have hle : Ideal.span {δ_plus} ≤
        (Ideal.span {ξ₀}).comap (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L)) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      have : algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L) δ_plus ∈
          (Ideal.span {δ_plus}).map (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L)) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
      rw [← h_span_sq] at this
      exact Ideal.pow_le_self two_ne_zero this
    exact hδplus_max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
  have hram_ge2 : 2 ≤ Ideal.ramificationIdx (Ideal.span {ξ₀}) (𝓞 (RealSubfield P.L)) := by
    have hmap_ne : (Ideal.span {δ_plus}).map (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L)) ≠ ⊥ := by
      rw [← h_span_sq]
      exact pow_ne_zero 2 hQ_ne
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {δ_plus})
      (Ideal.span {ξ₀}) hmap_ne]
    have hfin : FiniteMultiplicity (Ideal.span {ξ₀})
        ((Ideal.span {δ_plus}).map (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L))) :=
      FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hQ_ne hQ_prime) hmap_ne
    exact hfin.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 h_span_sq.symm.le)
  have h_dvd_diff : Ideal.span {ξ₀} ∣ differentIdeal (𝓞 (RealSubfield P.L)) (𝓞 P.L) := by
    have hδplus_ne : δ_plus ≠ 0 := by
      intro h0
      have : Algebra.norm ℤ δ_plus = 0 := by simp [h0]
      rw [hnorm_δplus] at this
      exact P.ellDelta_prime.ne_zero (by exact_mod_cast this)
    have hsq_dvd : Ideal.span {ξ₀} ^ 2 ∣
        (Ideal.span {δ_plus}).map (algebraMap (𝓞 (RealSubfield P.L)) (𝓞 P.L)) :=
      h_span_sq ▸ dvd_rfl
    simpa using pow_sub_one_dvd_differentIdeal (𝓞 (RealSubfield P.L)) (Ideal.span {ξ₀}) 2
      (mt Ideal.span_singleton_eq_bot.1 hδplus_ne) hsq_dvd
  have h8_copy := h8
  obtain ⟨k8, hk8⟩ := h8_copy
  have hβ_int : IsIntegral ℤ ((1 + (ξ₀ : P.L)) / 2) := by
    have hF_int : IsIntegral (𝓞 (RealSubfield P.L)) ((1 + (ξ₀ : P.L)) / 2) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 * k8), by monicity!, ?_⟩
      rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, map_ofNat]
      have hk8_L : (algebraMap (𝓞 (RealSubfield P.L)) P.L δ_plus) + 1 =
          8 * algebraMap (𝓞 (RealSubfield P.L)) P.L k8 := by
        have := congrArg (algebraMap (𝓞 (RealSubfield P.L)) P.L) hk8
        simpa [map_add, map_mul, map_ofNat] using this
      linear_combination (1 / 4 : P.L) * hξ₀_sq - (1 / 4 : P.L) * hk8_L
    exact isIntegral_trans (A := 𝓞 (RealSubfield P.L)) _ hF_int
  let β : 𝓞 P.L := ⟨(1 + (ξ₀ : P.L)) / 2, hβ_int⟩
  have hβ_gen : (RealSubfield P.L)[(β : P.L)] = ⊤ := by
    refine _root_.eq_top_iff.2 fun y _ ↦ ?_
    induction y using AdjoinRoot.induction_on with | ih q =>
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ i)
    · have : algebraMap P.F P.L (q.coeff i) =
          algebraMap (RealSubfield P.L) P.L (eFLplus P (q.coeff i)) := rfl
      change algebraMap P.F P.L (q.coeff i) ∈ _
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    · change P.sqrtNegDelta ∈ _
      have h2β : P.sqrtNegDelta = 2 * (β : P.L) - 1 := by
        change P.sqrtNegDelta = 2 * ((1 + P.sqrtNegDelta) / 2) - 1
        ring
      rw [h2β]
      exact sub_mem (mul_mem (Subalgebra.algebraMap_mem _ 2) (Algebra.subset_adjoin rfl))
        (Subalgebra.one_mem _)
  have hβ_eval : aeval β (X ^ 2 - X + C (2 * k8) : (𝓞 (RealSubfield P.L))[X]) = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    have hk8_L : (algebraMap (𝓞 (RealSubfield P.L)) P.L δ_plus) + 1 =
        8 * algebraMap (𝓞 (RealSubfield P.L)) P.L k8 := by
      have := congrArg (algebraMap (𝓞 (RealSubfield P.L)) P.L) hk8
      simpa [map_add, map_mul, map_ofNat] using this
    simp only [map_add, map_sub, map_pow, aeval_X, aeval_C, map_mul, map_ofNat, map_zero,
      ← IsScalarTower.algebraMap_apply (𝓞 (RealSubfield P.L)) (𝓞 P.L) P.L]
    change ((1 + (ξ₀ : P.L)) / 2) ^ 2 - (1 + (ξ₀ : P.L)) / 2 +
      2 * algebraMap (𝓞 (RealSubfield P.L)) P.L k8 = 0
    linear_combination (1 / 4 : P.L) * hξ₀_sq - (1 / 4 : P.L) * hk8_L
  have hβ_deriv : aeval β (X ^ 2 - X + C (2 * k8) : (𝓞 (RealSubfield P.L))[X]).derivative = ξ₀ := by
    apply NumberField.RingOfIntegers.coe_injective
    have hd : (X ^ 2 - X + C (2 * k8) : (𝓞 (RealSubfield P.L))[X]).derivative = 2 * X - 1 := by
      simp
      ring
    rw [hd]
    simp only [map_sub, map_mul, map_ofNat, aeval_X, map_one]
    change 2 * ((1 + (ξ₀ : P.L)) / 2) - 1 = (ξ₀ : P.L)
    ring
  have hdiff : differentIdeal (𝓞 (RealSubfield P.L)) (𝓞 P.L) = Ideal.span {ξ₀} :=
    (New.differentIdeal_eq_span_of_dvd (RealSubfield P.L) hβ_gen _ hβ_eval hβ_deriv h_dvd_diff).1
  have hram_odd : ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 P.L),
      (2 : 𝓞 P.L) ∉ w.asIdeal ∧ ¬ Algebra.IsUnramifiedAt (𝓞 (RealSubfield P.L)) w.asIdeal := by
    refine ⟨⟨Ideal.span {ξ₀}, hQ_prime, hQ_ne⟩, fun h2 ↦ ?_, fun hur ↦ ?_⟩
    · have hle : Ideal.span {((2 : ℕ) : 𝓞 P.L)} ≤ Ideal.span {ξ₀} :=
        (Ideal.span_singleton_le_iff_mem _).2 (by simpa using h2)
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
      rw [h_absNorm_ξ₀, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hdvd
      have hd := P.ellDelta_prime.dvd_of_dvd_pow hdvd
      have h13 := P.thirteen_le_ellDelta
      have hle2 := Nat.le_of_dvd two_pos hd
      omega
    · have h1 := @Ideal.ramificationIdx_eq_one (𝓞 P.L) _ (Ideal.span {ξ₀})
        (𝓞 (RealSubfield P.L)) _ _ hQ_prime inferInstance hur
      omega
  exact exists_isPrincipalCMPolarization_with_traceOne (CMTypeDatum.ofClass P.L)
    hδ_pos hξ₀_star hξ₀_sq hdiff h8 hram_odd

@[expose] def LToL₀ (P : Parameters) : P.L →ₐ[P.F] P.L₀ :=
  AdjoinRoot.liftAlgHom (P.deltaPoly P.F) (Algebra.ofId P.F P.L₀)
    (AdjoinRoot.root (P.deltaPoly P.M')) (by
      have hr : eval₂ (algebraMap P.M' P.L₀) (AdjoinRoot.root (P.deltaPoly P.M'))
          (P.deltaPoly P.M') = 0 := AdjoinRoot.eval₂_root (P.deltaPoly P.M')
      have hmap : (P.deltaPoly P.F).map (algebraMap P.F P.M') = P.deltaPoly P.M' := by
        simpa [Algebra.toRingHom_ofId] using P.map_deltaPoly (Algebra.ofId P.F P.M')
      change eval₂ (algebraMap P.F P.L₀) (AdjoinRoot.root (P.deltaPoly P.M'))
        (P.deltaPoly P.F) = 0
      rw [IsScalarTower.algebraMap_eq P.F P.M' P.L₀, ← Polynomial.eval₂_map, hmap]
      exact hr)

private lemma L₀ToE_comp_LToL₀ (P : Parameters) (s : ℕ) (x : P.L) :
    P.L₀ToE s (LToL₀ P x) = algebraMap P.L (P.E s) x := by
  induction x using AdjoinRoot.induction_on with | ih q =>
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : P.L₀ToE s (LToL₀ P (AdjoinRoot.root (P.deltaPoly P.F))) =
      algebraMap P.L (P.E s) P.sqrtNegDelta := by
    have hL : LToL₀ P (AdjoinRoot.root (P.deltaPoly P.F)) = AdjoinRoot.root (P.deltaPoly P.M') :=
      AdjoinRoot.liftAlgHom_root ..
    rw [hL, show P.L₀ToE s (AdjoinRoot.root (P.deltaPoly P.M')) = P.sqrtNegDeltaInE s from
      AdjoinRoot.liftAlgHom_root .., P.algebraMap_L_E_sqrtNegDelta s]
  have h2 : P.L₀ToE s (LToL₀ P (algebraMap P.F P.L (q.coeff i))) =
      algebraMap P.L (P.E s) (algebraMap P.F P.L (q.coeff i)) := by
    rw [(LToL₀ P).commutes, ← IsScalarTower.algebraMap_apply P.F P.L (P.E s),
      IsScalarTower.algebraMap_apply P.F P.M' P.L₀, (P.L₀ToE s).commutes,
      ← IsScalarTower.algebraMap_apply P.F P.M' (P.E s)]
  rw [h1, h2]
  rfl

@[expose] def baseB (P : Parameters) : (FractionalIdeal (𝓞 P.L)⁰ P.L)ˣ :=
  (exists_base_polarization P).choose

@[expose] def baseJ (P : Parameters) : P.L :=
  (exists_base_polarization P).choose_spec.choose

lemma base_spec (P : Parameters) :
    IsPrincipalCMPolarization (CMTypeDatum.ofClass P.L) (baseB P) (baseJ P) ∧
      IsIntegral ℤ (baseJ P)⁻¹ ∧
      IsIntegral ℤ ((1 - (baseJ P)⁻¹) / 2) :=
  (exists_base_polarization P).choose_spec.choose_spec

@[expose] def baseDenomElem (P : Parameters) : 𝓞 P.L :=
  (baseB P).val.isFractional.choose

lemma baseDenomElem_spec (P : Parameters) :
    baseDenomElem P ∈ (𝓞 P.L)⁰ ∧
      ∀ y ∈ (baseB P).val, ∃ c : 𝓞 P.L, (c : P.L) = baseDenomElem P • y :=
  (baseB P).val.isFractional.choose_spec

@[expose] def baseJInvInt (P : Parameters) : 𝓞 P.L :=
  ⟨(baseJ P)⁻¹, (base_spec P).2.1⟩

@[expose] def baseDenom (P : Parameters) : ℕ :=
  Ideal.absNorm (Ideal.span {baseDenomElem P})

lemma baseDenom_pos (P : Parameters) : 0 < baseDenom P := by
  dsimp only [baseDenom]
  have hd : baseDenomElem P ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.1 (baseDenomElem_spec P).1
  exact Nat.pos_of_ne_zero fun h0 ↦ hd
    (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 h0))

@[expose] def baseCL₀ (P : Parameters) : ℕ :=
  let _ : Algebra P.L P.L₀ := (LToL₀ P).toRingHom.toAlgebra
  Ideal.absNorm (differentIdeal (𝓞 P.L) (𝓞 P.L₀))

lemma baseCL₀_pos (P : Parameters) : 0 < baseCL₀ P := by
  dsimp only [baseCL₀]
  let _ : Algebra P.L P.L₀ := (LToL₀ P).toRingHom.toAlgebra
  exact Nat.pos_of_ne_zero fun h0 ↦ differentIdeal_ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)

@[expose] def baseNumIdeal (P : Parameters) : Ideal (𝓞 P.L) where
  carrier := {x : 𝓞 P.L | (x : P.L) ∈
    FractionalIdeal.spanSingleton (𝓞 P.L)⁰ ((baseDenom P : ℕ) : P.L) * (baseB P).val}
  add_mem' ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' c x hx := by
    change (c : P.L) * (x : P.L) ∈
      FractionalIdeal.spanSingleton (𝓞 P.L)⁰ ((baseDenom P : ℕ) : P.L) * (baseB P).val
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c hx

lemma coe_baseNumIdeal (P : Parameters) :
    (baseNumIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) =
      FractionalIdeal.spanSingleton (𝓞 P.L)⁰ ((baseDenom P : ℕ) : P.L) * (baseB P).val := by
  let d := baseDenomElem P
  have hd_spec := baseDenomElem_spec P
  have hmem_span : ((baseDenom P : ℕ) : 𝓞 P.L) ∈ Ideal.span {d} := Ideal.absNorm_mem _
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hmem_span
  have h_le : FractionalIdeal.spanSingleton (𝓞 P.L)⁰ ((baseDenom P : ℕ) : P.L) * (baseB P).val ≤ 1 := by
    rw [FractionalIdeal.mul_le]
    rintro _ hx y hy
    rcases (FractionalIdeal.mem_spanSingleton (𝓞 P.L)⁰).1 hx with ⟨r, rfl⟩
    obtain ⟨c, hc⟩ := hd_spec.2 y hy
    have hq_coe : ((baseDenom P : ℕ) : P.L) = (d : P.L) * (q : P.L) := by exact_mod_cast hq
    have hdy : (d : P.L) * y = (c : P.L) := by simpa [Algebra.smul_def] using hc.symm
    have hmul : (r • ((baseDenom P : ℕ) : P.L)) * y = ((r * q * c : 𝓞 P.L) : P.L) := by
      rw [Algebra.smul_def, hq_coe]
      calc (r : P.L) * ((d : P.L) * (q : P.L)) * y = (r : P.L) * (q : P.L) * ((d : P.L) * y) := by ring
        _ = (r : P.L) * (q : P.L) * (c : P.L) := by rw [hdy]
        _ = ((r * q * c : 𝓞 P.L) : P.L) := by simp [mul_assoc]
    rw [hmul]
    exact (FractionalIdeal.mem_one_iff (𝓞 P.L)⁰).2 ⟨r * q * c, rfl⟩
  ext x
  simp only [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 P.L)⁰).1 (h_le hx)
    refine ⟨a, ?_, ha⟩
    change (a : P.L) ∈
      FractionalIdeal.spanSingleton (𝓞 P.L)⁰ ((baseDenom P : ℕ) : P.L) * (baseB P).val
    rw [show (a : P.L) = x from ha]
    exact hx

lemma baseNumIdeal_ne_bot (P : Parameters) : baseNumIdeal P ≠ ⊥ := by
  intro h0
  have h0' : (baseNumIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) = 0 := by simp [h0]
  rw [coe_baseNumIdeal] at h0'
  rcases mul_eq_zero.1 h0' with h1 | h2
  · rw [FractionalIdeal.spanSingleton_eq_zero_iff] at h1
    exact (Nat.cast_ne_zero.2 (baseDenom_pos P).ne') h1
  · exact (baseB P).ne_zero h2

@[expose] def baseDenomIdeal (P : Parameters) : Ideal (𝓞 P.L) :=
  Ideal.span {((baseDenom P : ℕ) : 𝓞 P.L)}

lemma baseDenomIdeal_ne_bot (P : Parameters) : baseDenomIdeal P ≠ ⊥ := by
  rw [baseDenomIdeal, ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
  exact (baseDenom_pos P).ne'

lemma baseB_eq_num_div_denom (P : Parameters) :
    (baseB P).val = (baseNumIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
      ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L))⁻¹ := by
  have hd_ne : ((baseDenom P : ℕ) : P.L) ≠ 0 := Nat.cast_ne_zero.2 (baseDenom_pos P).ne'
  rw [coe_baseNumIdeal, baseDenomIdeal, FractionalIdeal.coeIdeal_span_singleton,
    show algebraMap (𝓞 P.L) P.L ((baseDenom P : ℕ) : 𝓞 P.L) = ((baseDenom P : ℕ) : P.L) from
      map_natCast (algebraMap (𝓞 P.L) P.L) (baseDenom P),
    FractionalIdeal.spanSingleton_inv, mul_assoc, mul_comm (baseB P).val, ← mul_assoc,
    ← map_mul (FractionalIdeal.spanSingleton (𝓞 P.L)⁰), mul_inv_cancel₀ hd_ne, map_one, one_mul]

private lemma starIdeal_eq_map (E : Type*) [Field E] [NumberField E] [IsCMField E] (K : Ideal (𝓞 E)) :
    starIdeal K = K.map (starRingAut (R := 𝓞 E)).toRingHom := by
  ext x
  rw [mem_starIdeal]
  constructor
  · intro hx
    have hmem : (starRingAut (R := 𝓞 E)) (star x) ∈ K.map (starRingAut (R := 𝓞 E)).toRingHom :=
      Ideal.mem_map_of_mem _ hx
    simpa using hmem
  · intro hx
    obtain ⟨y, hyK, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (starRingAut (R := 𝓞 E)).surjective).1 hx
    simpa [← hyx] using hyK

private lemma starIdeal_map_L_to_E (P : Parameters) (s : ℕ) (K : Ideal (𝓞 P.L)) :
    starIdeal (K.map (algebraMap (𝓞 P.L) (𝓞 (P.E s)))) =
      (starIdeal K).map (algebraMap (𝓞 P.L) (𝓞 (P.E s))) := by
  rw [starIdeal_eq_map, starIdeal_eq_map, Ideal.map_map, Ideal.map_map]
  congr 1
  ext1 x
  apply Subtype.ext
  change star (algebraMap P.L (P.E s) (x : P.L)) =
    algebraMap P.L (P.E s) ((star x : 𝓞 P.L) : P.L)
  rw [New.coe_star_ringOfIntegers, New.map_star_CM]

private lemma base_int_pol_eq (P : Parameters) :
    Ideal.span {(((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P)} =
      baseNumIdeal P * starIdeal (baseNumIdeal P) * differentIdeal ℤ (𝓞 P.L) := by
  have hpol := (base_spec P).1.principal
  rw [baseB_eq_num_div_denom, starFractionalIdeal_mul, starFractionalIdeal_inv,
    starFractionalIdeal_coeIdeal, starFractionalIdeal_coeIdeal] at hpol
  have hj_ne : (baseJ P) ≠ 0 := (base_spec P).1.ξ_ne_zero
  have hden_ne : (baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using baseDenomIdeal_ne_bot P
  have hsden : starIdeal (baseDenomIdeal P) = baseDenomIdeal P := by
    rw [baseDenomIdeal, starIdeal_eq_map, Ideal.map_span, Set.image_singleton]
    congr 2
    apply Subtype.ext
    simp
  have h_inv_den : (baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
      ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L))⁻¹ = 1 :=
    mul_inv_cancel₀ hden_ne
  have hspan_den : (baseDenomIdeal P * baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) =
      (Ideal.span {((baseDenom P : ℕ) : 𝓞 P.L) ^ 2} : FractionalIdeal (𝓞 P.L)⁰ P.L) := by
    rw [baseDenomIdeal, ← FractionalIdeal.coeIdeal_mul, Ideal.span_singleton_mul_span_singleton, sq]
  apply FractionalIdeal.coeIdeal_injective (K := P.L)
  have hclear := congrArg (fun X : FractionalIdeal (𝓞 P.L)⁰ P.L ↦
    FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P)⁻¹ *
      ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
        (starIdeal (baseDenomIdeal P) : FractionalIdeal (𝓞 P.L)⁰ P.L)) * X) hpol
  simp only [mul_one, hsden] at hclear
  have hLHS : FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P)⁻¹ *
      ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
        (baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L)) =
      (Ideal.span {((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P} :
        FractionalIdeal (𝓞 P.L)⁰ P.L) := by
    rw [hspan_den, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.coeIdeal_span_singleton,
      ← map_mul (FractionalIdeal.spanSingleton (𝓞 P.L)⁰)]
    congr 1
    change (baseJ P)⁻¹ * algebraMap (𝓞 P.L) P.L (((baseDenom P : ℕ) : 𝓞 P.L) ^ 2) =
      algebraMap (𝓞 P.L) P.L (((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P)
    simp only [map_mul, map_pow, map_natCast]
    change (baseJ P)⁻¹ * ((baseDenom P : ℕ) : P.L) ^ 2 = ((baseDenom P : ℕ) : P.L) ^ 2 * (baseJ P)⁻¹
    ring
  rw [hLHS] at hclear
  change (Ideal.span {((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P} :
    FractionalIdeal (𝓞 P.L)⁰ P.L) = _
  have h1 : FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P)⁻¹ *
      FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P) = 1 := by
    rw [← map_mul (FractionalIdeal.spanSingleton (𝓞 P.L)⁰), inv_mul_cancel₀ hj_ne,
      map_one (FractionalIdeal.spanSingleton (𝓞 P.L)⁰)]
  rw [← hclear, ← hLHS]
  simp only [FractionalIdeal.coeIdeal_mul]
  rw [show FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P)⁻¹ *
        ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
          (baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L)) *
        (FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P) *
          ((baseNumIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
            ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L))⁻¹) *
          ((starIdeal (baseNumIdeal P) : FractionalIdeal (𝓞 P.L)⁰ P.L) *
            ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L))⁻¹) *
          (differentIdeal ℤ (𝓞 P.L) : FractionalIdeal (𝓞 P.L)⁰ P.L)) =
      (FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P)⁻¹ *
          FractionalIdeal.spanSingleton (𝓞 P.L)⁰ (baseJ P)) *
        ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
          ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L))⁻¹) *
        ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
          ((baseDenomIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L))⁻¹) *
        ((baseNumIdeal P : FractionalIdeal (𝓞 P.L)⁰ P.L) *
          (starIdeal (baseNumIdeal P) : FractionalIdeal (𝓞 P.L)⁰ P.L) *
          (differentIdeal ℤ (𝓞 P.L) : FractionalIdeal (𝓞 P.L)⁰ P.L)) by ring,
    h1, h_inv_den, one_mul, one_mul, one_mul]

private lemma base_imagGen_mem_different (P : Parameters) (s : ℕ) :
    ((baseCL₀ P * (baseDenom P) ^ 2 : 𝓞 (P.E s)) *
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.isPrimitiveRoot_zeta s).toInteger *
      algebraMap (𝓞 P.L) (𝓞 (P.E s)) (baseJInvInt P)) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  have hL_mem : ((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P ∈ differentIdeal ℤ (𝓞 P.L) := by
    have hmem : ((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P ∈
        Ideal.span {((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [base_int_pol_eq] at hmem
    exact Ideal.mul_le_right hmem
  have hL_map : algebraMap (𝓞 P.L) (𝓞 (P.E s)) (((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P) ∈
      (differentIdeal ℤ (𝓞 P.L)).map (algebraMap (𝓞 P.L) (𝓞 (P.E s))) :=
    Ideal.mem_map_of_mem _ hL_mem
  let _ : Algebra P.L P.L₀ := (LToL₀ P).toRingHom.toAlgebra
  have _ : IsScalarTower P.L P.L₀ (P.E s) := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ by
    exact (L₀ToE_comp_LToL₀ P s x).symm)
  have _ : IsScalarTower (𝓞 P.L) (𝓞 P.L₀) (𝓞 (P.E s)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ NumberField.RingOfIntegers.coe_injective
      (L₀ToE_comp_LToL₀ P s (x : P.L)).symm
  have _ : IsScalarTower (𝓞 P.L) P.L P.L₀ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  have _ : IsScalarTower (𝓞 P.L) (𝓞 P.L₀) P.L₀ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  have _ : IsScalarTower (𝓞 P.L₀) P.L₀ (P.E s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  have _ : IsScalarTower (𝓞 P.L₀) (𝓞 (P.E s)) (P.E s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  have hL₀_mem : ((baseCL₀ P : ℕ) : 𝓞 P.L₀) ∈ differentIdeal (𝓞 P.L) (𝓞 P.L₀) := by
    simpa [baseCL₀] using Ideal.absNorm_mem (differentIdeal (𝓞 P.L) (𝓞 P.L₀))
  have hL₀_map : ((baseCL₀ P : ℕ) : 𝓞 (P.E s)) ∈
      (differentIdeal (𝓞 P.L) (𝓞 P.L₀)).map (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))) := by
    simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))) hL₀_mem
  have hP_mem : (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval
      (P.isPrimitiveRoot_zeta s).toInteger ∈ differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)) := by
    let z : 𝓞 (P.E s) := (P.isPrimitiveRoot_zeta s).toInteger
    have hz : IsPrimitiveRoot z (P.q₁ s) := (P.isPrimitiveRoot_zeta s).toInteger_isPrimitiveRoot
    have hgen : P.L₀[(z : P.E s)] = ⊤ := P.adjoin_L₀_zeta_eq_top s
    have hcond := conductor_mul_differentIdeal (𝓞 P.L₀) P.L₀ (P.E s) z hgen
    have hmin_dvd : minpoly (𝓞 P.L₀) z ∣ cyclotomic (P.q₁ s) (𝓞 P.L₀) := by
      refine minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 P.L₀) z) ?_
      rw [← eval_map_algebraMap, map_cyclotomic]
      exact hz.isRoot_cyclotomic NeZero.one_le
    obtain ⟨Q, hQ⟩ := hmin_dvd
    have hderiv_dvd : aeval z (minpoly (𝓞 P.L₀) z).derivative ∣
        (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z := by
      have h1' := congrArg (aeval z) (congrArg Polynomial.derivative hQ)
      simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1'
      rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic] at h1'
      exact ⟨aeval z Q, h1'⟩
    have hmem_cond : (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∈
        Ideal.span {aeval z (minpoly (𝓞 P.L₀) z).derivative} :=
      Ideal.mem_span_singleton.2 hderiv_dvd
    rw [← hcond] at hmem_cond
    exact Ideal.mul_le_right hmem_cond
  have hEL_mem : ((baseCL₀ P : ℕ) : 𝓞 (P.E s)) *
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.isPrimitiveRoot_zeta s).toInteger ∈
      differentIdeal (𝓞 P.L) (𝓞 (P.E s)) := by
    have htower :=
      differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 P.L) (𝓞 P.L₀) (𝓞 (P.E s))
    rw [htower, mul_comm (differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)))]
    exact Ideal.mul_mem_mul hL₀_map hP_mem
  have _ : IsScalarTower (𝓞 P.L) P.L (P.E s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  have _ : IsScalarTower (𝓞 P.L) (𝓞 (P.E s)) (P.E s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun _ ↦ rfl)
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.L) (𝓞 (P.E s)),
    mul_comm (differentIdeal (𝓞 P.L) (𝓞 (P.E s)))]
  have hprod_eq : ((baseCL₀ P * (baseDenom P) ^ 2 : 𝓞 (P.E s)) *
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.isPrimitiveRoot_zeta s).toInteger *
      algebraMap (𝓞 P.L) (𝓞 (P.E s)) (baseJInvInt P)) =
      algebraMap (𝓞 P.L) (𝓞 (P.E s)) (((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P) *
        (((baseCL₀ P : ℕ) : 𝓞 (P.E s)) *
          (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval
            (P.isPrimitiveRoot_zeta s).toInteger) := by
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hprod_eq]
  exact Ideal.mul_mem_mul hL_map hEL_mem

/-- Canonical tower datum `TowerDatum P.F P.L (P.E s)` over fixed parameters `P`. -/
@[expose] def toTowerDatum (P : Parameters) (s : ℕ) : TowerDatum P.F P.L (P.E s) where
  T_L := CMTypeDatum.ofClass P.L
  T_E := CMTypeDatum.ofClass (P.E s)
  isInduced := fun w ↦ P.phi_E_comp_L_eq_phi_L s w
  q₁ := P.q₁ s
  dvd_q₁ := by
    have h3_td : 3 ∣ towerDeg s :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : Nat.log 3 s + 5 ≠ 0)) _
    exact (by norm_num : 5040 ∣ 18480 * 3).trans (mul_dvd_mul P.dvd_q₀ h3_td)
  q₁_pos := NeZero.pos _
  ζ := P.ζ s
  isPrimitiveRoot_ζ := P.isPrimitiveRoot_zeta s
  absDiscBase := P.absDiscBase
  absDiscBase_pos := P.absDiscBase_pos
  conductor_mem_different := P.conductor_mem_differentIdeal s
  cFM := baseCL₀ P * (baseDenom P) ^ 2
  cFM_pos := mul_pos (baseCL₀_pos P) (pow_pos (baseDenom_pos P) 2)
  j_L := baseJ P
  star_j_L := (base_spec P).1.star_ξ
  im_pos_j_L := (base_spec P).1.im_pos
  j_L_inv_integral := (base_spec P).2.1
  imagGen_mem_different := by
    simpa only [baseJInvInt, Nat.cast_mul, Nat.cast_pow] using base_imagGen_mem_different P s

private lemma trace_star_L_to_E (P : Parameters) (s : ℕ) (x : P.E s) :
    Algebra.trace P.L (P.E s) (star x) = star (Algebra.trace P.L (P.E s) x) := by
  have he : RingHom.comp (algebraMap P.L (P.E s)) (cmStarAlgEquiv P.L).toRingEquiv =
      RingHom.comp (cmStarAlgEquiv (P.E s)).toRingEquiv (algebraMap P.L (P.E s)) :=
    RingHom.ext fun r ↦ by simp [New.map_star_CM]
  have h1 := Algebra.trace_eq_of_equiv_equiv (cmStarAlgEquiv P.L).toRingEquiv
    (cmStarAlgEquiv (P.E s)).toRingEquiv he (star x)
  simpa using h1

private lemma starIdeal_differentIdeal_L_to_E (P : Parameters) (s : ℕ) :
    starIdeal (differentIdeal (𝓞 P.L) (𝓞 (P.E s))) = differentIdeal (𝓞 P.L) (𝓞 (P.E s)) := by
  have htr_mem : ∀ {y : P.E s},
      y ∈ Submodule.traceDual (𝓞 P.L) P.L (1 : Submodule (𝓞 (P.E s)) (P.E s)) →
        star y ∈ Submodule.traceDual (𝓞 P.L) P.L (1 : Submodule (𝓞 (P.E s)) (P.E s)) := by
    intro y hy
    rw [Submodule.mem_traceDual_iff_isIntegral] at hy ⊢
    intro u hu
    obtain ⟨v, rfl⟩ := Submodule.mem_one.1 hu
    have hu' : ((star v : 𝓞 (P.E s)) : P.E s) ∈ (1 : Submodule (𝓞 (P.E s)) (P.E s)) :=
      Submodule.mem_one.2 ⟨star v, rfl⟩
    have h_int := hy ((star v : 𝓞 (P.E s)) : P.E s) hu'
    rw [Algebra.traceForm_apply] at h_int ⊢
    have h_eq : Algebra.trace P.L (P.E s) (star y * ((v : 𝓞 (P.E s)) : P.E s)) =
        star (Algebra.trace P.L (P.E s) (y * ((star v : 𝓞 (P.E s)) : P.E s))) := by
      rw [← trace_star_L_to_E, star_mul', New.coe_star_ringOfIntegers, star_star]
    have h_int_Z : IsIntegral ℤ (Algebra.trace P.L (P.E s) (y * ((star v : 𝓞 (P.E s)) : P.E s))) :=
      isIntegral_trans (A := 𝓞 P.L) _ h_int
    have h_star_int := h_int_Z.map ((cmStarAlgEquiv P.L).restrictScalars ℤ : P.L →ₐ[ℤ] P.L)
    rw [h_eq]
    exact IsIntegral.tower_top h_star_int
  have hmem_iff (x : 𝓞 (P.E s)) :
      star x ∈ differentIdeal (𝓞 P.L) (𝓞 (P.E s)) ↔ x ∈ differentIdeal (𝓞 P.L) (𝓞 (P.E s)) := by
    have _ : IsScalarTower (𝓞 P.L) P.L (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower (𝓞 P.L) (𝓞 (P.E s)) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
    have hcoe (a : 𝓞 (P.E s)) : a ∈ differentIdeal (𝓞 P.L) (𝓞 (P.E s)) ↔
        (a : P.E s) ∈ IsLocalization.coeSubmodule (P.E s) (differentIdeal (𝓞 P.L) (𝓞 (P.E s))) :=
      ⟨fun h ↦ (IsLocalization.mem_coeSubmodule (P.E s) _).2 ⟨a, h, rfl⟩,
       fun h ↦ by
         obtain ⟨b, hb, hba⟩ := (IsLocalization.mem_coeSubmodule (P.E s) _).1 h
         exact NumberField.RingOfIntegers.coe_injective hba ▸ hb⟩
    rw [hcoe, hcoe, _root_.coeSubmodule_differentIdeal (𝓞 P.L) P.L,
      Submodule.mem_div_iff_forall_mul_mem, Submodule.mem_div_iff_forall_mul_mem]
    constructor
    · intro h y hy
      have h1 := h (star y) (htr_mem hy)
      obtain ⟨b, hb⟩ := Submodule.mem_one.1 h1
      refine Submodule.mem_one.2 ⟨star b, ?_⟩
      have h2 : star (b : P.E s) = star (((star x : 𝓞 (P.E s)) : P.E s) * star y) :=
        congrArg star hb
      change ((star b : 𝓞 (P.E s)) : P.E s) = (x : P.E s) * y
      rw [New.coe_star_ringOfIntegers, h2, star_mul', star_star, New.coe_star_ringOfIntegers,
        star_star, mul_comm]
    · intro h y hy
      have h1 := h (star y) (htr_mem hy)
      obtain ⟨b, hb⟩ := Submodule.mem_one.1 h1
      refine Submodule.mem_one.2 ⟨star b, ?_⟩
      have h2 : star (b : P.E s) = star ((x : P.E s) * star y) := congrArg star hb
      change ((star b : 𝓞 (P.E s)) : P.E s) = ((star x : 𝓞 (P.E s)) : P.E s) * y
      rw [New.coe_star_ringOfIntegers, h2, star_mul', star_star, New.coe_star_ringOfIntegers,
        mul_comm]
  ext x
  rw [mem_starIdeal]
  exact hmem_iff x

private lemma q₁_mem_conductor_L₀_E (P : Parameters) (s : ℕ) :
    ((NumberField.discr P.M').natAbs * P.ellDelta * P.q₁ s : 𝓞 (P.E s)) ∈
      differentIdeal ℤ (𝓞 (P.E s)) := by
  have hM' : ((NumberField.discr P.M').natAbs : 𝓞 P.M') ∈ differentIdeal ℤ (𝓞 P.M') :=
    natAbs_discr_mem_differentIdeal P.M'
  obtain ⟨k8, hk8⟩ := exists_k8_delta_add_one P
  let r₀ : P.L₀ := AdjoinRoot.root (P.deltaPoly P.M')
  have hr₀_sq : r₀ ^ 2 = -algebraMap P.F P.L₀ (P.δ : P.F) := by
    have h0 : r₀ ^ 2 + algebraMap P.M' P.L₀ (algebraMap P.F P.M' (P.δ : P.F)) = 0 := by
      have hr := AdjoinRoot.eval₂_root (P.deltaPoly P.M')
      rwa [Parameters.deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C] at hr
    rw [← IsScalarTower.algebraMap_apply P.F P.M' P.L₀] at h0
    linear_combination h0
  have hβ₀_int : IsIntegral ℤ ((1 + r₀) / 2) := by
    have hM'_int : IsIntegral (𝓞 P.M') ((1 + r₀) / 2) := by
      refine ⟨X ^ 2 - X + C (2 * algebraMap (𝓞 P.F) (𝓞 P.M') k8), by monicity!, ?_⟩
      rw [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_mul, map_ofNat]
      have hk8_L₀ : algebraMap P.F P.L₀ (P.δ : P.F) + 1 =
          8 * algebraMap (𝓞 P.M') P.L₀ (algebraMap (𝓞 P.F) (𝓞 P.M') k8) := by
        have h1 := congrArg (algebraMap (𝓞 P.F) P.L₀) hk8
        have h2 : algebraMap (𝓞 P.F) P.L₀ k8 =
            algebraMap (𝓞 P.M') P.L₀ (algebraMap (𝓞 P.F) (𝓞 P.M') k8) := by
          change algebraMap P.F P.L₀ (k8 : P.F) =
            algebraMap P.M' P.L₀ (algebraMap P.F P.M' (k8 : P.F))
          exact IsScalarTower.algebraMap_apply P.F P.M' P.L₀ (k8 : P.F)
        simpa [h2, map_add, map_mul, map_ofNat,
          ← IsScalarTower.algebraMap_apply (𝓞 P.F) P.F P.L₀] using h1
      linear_combination (1 / 4 : P.L₀) * hr₀_sq - (1 / 4 : P.L₀) * hk8_L₀
    exact isIntegral_trans (A := 𝓞 P.M') _ hM'_int
  let β₀ : 𝓞 P.L₀ := ⟨(1 + r₀) / 2, hβ₀_int⟩
  have hβ₀_gen : P.M'[(β₀ : P.L₀)] = ⊤ := by
    refine _root_.eq_top_iff.2 fun x _ ↦ ?_
    induction x using AdjoinRoot.induction_on with | ih q =>
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ ?_ i)
    change r₀ ∈ _
    have hr_eq : r₀ = 2 * (β₀ : P.L₀) - 1 := by change r₀ = 2 * ((1 + r₀) / 2) - 1; ring
    rw [hr_eq]
    exact sub_mem (mul_mem (Subalgebra.algebraMap_mem _ 2) (Algebra.subset_adjoin rfl))
      (Subalgebra.one_mem _)
  let r₀Int : 𝓞 P.L₀ := 2 * β₀ - 1
  have hr₀_mem : r₀Int ∈ differentIdeal (𝓞 P.M') (𝓞 P.L₀) := by
    have hcond := conductor_mul_differentIdeal (𝓞 P.M') P.M' P.L₀ β₀ hβ₀_gen
    let f : (𝓞 P.M')[X] := X ^ 2 - X + C (2 * algebraMap (𝓞 P.F) (𝓞 P.M') k8)
    have hf_eval : aeval β₀ f = 0 := by
      apply NumberField.RingOfIntegers.coe_injective
      have hk8_L₀ : algebraMap P.F P.L₀ (P.δ : P.F) + 1 =
          8 * algebraMap (𝓞 P.M') P.L₀ (algebraMap (𝓞 P.F) (𝓞 P.M') k8) := by
        have h1 := congrArg (algebraMap (𝓞 P.F) P.L₀) hk8
        have h2 : algebraMap (𝓞 P.F) P.L₀ k8 =
            algebraMap (𝓞 P.M') P.L₀ (algebraMap (𝓞 P.F) (𝓞 P.M') k8) := by
          change algebraMap P.F P.L₀ (k8 : P.F) =
            algebraMap P.M' P.L₀ (algebraMap P.F P.M' (k8 : P.F))
          exact IsScalarTower.algebraMap_apply P.F P.M' P.L₀ (k8 : P.F)
        simpa [h2, map_add, map_mul, map_ofNat,
          ← IsScalarTower.algebraMap_apply (𝓞 P.F) P.F P.L₀] using h1
      simp only [f, map_add, map_sub, map_pow, aeval_X, aeval_C, map_mul, map_ofNat, map_zero,
        ← IsScalarTower.algebraMap_apply (𝓞 P.M') (𝓞 P.L₀) P.L₀]
      change ((1 + r₀) / 2) ^ 2 - (1 + r₀) / 2 +
        2 * algebraMap (𝓞 P.M') P.L₀ (algebraMap (𝓞 P.F) (𝓞 P.M') k8) = 0
      linear_combination (1 / 4 : P.L₀) * hr₀_sq - (1 / 4 : P.L₀) * hk8_L₀
    obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 P.M') β₀) hf_eval
    have h1' := congrArg (aeval β₀) (congrArg Polynomial.derivative hQ)
    have hfd : f.derivative = 2 * X - 1 := by simp [f]; ring
    rw [hfd] at h1'
    simp only [derivative_mul, map_add, map_sub, map_mul, map_ofNat, aeval_X, map_one,
      minpoly.aeval, zero_mul, add_zero] at h1'
    have hmem : r₀Int ∈ Ideal.span {aeval β₀ (minpoly (𝓞 P.M') β₀).derivative} :=
      Ideal.mem_span_singleton.2 ⟨aeval β₀ Q, by rw [← h1']⟩
    rw [← hcond] at hmem
    exact Ideal.mul_le_right hmem
  have hell_L₀ : (P.ellDelta : 𝓞 P.L₀) ∈ differentIdeal (𝓞 P.M') (𝓞 P.L₀) := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {P.δ}))
    have hsq : r₀Int ^ 2 = -algebraMap (𝓞 P.F) (𝓞 P.L₀) P.δ := by
      apply NumberField.RingOfIntegers.coe_injective
      change (2 * ((1 + r₀) / 2) - 1) ^ 2 = -algebraMap P.F P.L₀ (P.δ : P.F)
      linear_combination hr₀_sq
    have hmem : algebraMap (𝓞 P.F) (𝓞 P.L₀) P.δ ∈ differentIdeal (𝓞 P.M') (𝓞 P.L₀) := by
      have : algebraMap (𝓞 P.F) (𝓞 P.L₀) P.δ = -(r₀Int * r₀Int) := by rw [← sq, hsq, neg_neg]
      rw [this]
      exact neg_mem (Ideal.mul_mem_right _ _ hr₀_mem)
    have hmap := congrArg (algebraMap (𝓞 P.F) (𝓞 P.L₀)) hc
    simp only [map_natCast, map_mul] at hmap
    rw [hmap]
    exact Ideal.mul_mem_right _ _ hmem
  have hq₁_E : (P.q₁ s : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)) := by
    let z : 𝓞 (P.E s) := (P.isPrimitiveRoot_zeta s).toInteger
    have hz : IsPrimitiveRoot z (P.q₁ s) := (P.isPrimitiveRoot_zeta s).toInteger_isPrimitiveRoot
    have hgen : P.L₀[(z : P.E s)] = ⊤ := P.adjoin_L₀_zeta_eq_top s
    have hcond := conductor_mul_differentIdeal (𝓞 P.L₀) P.L₀ (P.E s) z hgen
    have hmin_dvd : minpoly (𝓞 P.L₀) z ∣ cyclotomic (P.q₁ s) (𝓞 P.L₀) := by
      refine minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 P.L₀) z) ?_
      rw [← eval_map_algebraMap, map_cyclotomic]
      exact hz.isRoot_cyclotomic NeZero.one_le
    obtain ⟨Q, hQ⟩ := hmin_dvd
    have hderiv_dvd : aeval z (minpoly (𝓞 P.L₀) z).derivative ∣
        (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z := by
      have h1' := congrArg (aeval z) (congrArg Polynomial.derivative hQ)
      simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1'
      rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic] at h1'
      exact ⟨aeval z Q, h1'⟩
    have hcycl_dvd : (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣
        (P.q₁ s : 𝓞 (P.E s)) := by
      set f : (𝓞 (P.E s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E s))
      have hroot : f.eval z = 0 := hz.isRoot_cyclotomic NeZero.one_le
      obtain ⟨R, hR⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
      refine ⟨R.eval z * z, ?_⟩
      calc (P.q₁ s : 𝓞 (P.E s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.E s))[X]).derivative.eval z * z := by
            simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, NeZero.ne]
        _ = f.derivative.eval z * (R.eval z * z) := by simp [hR, hroot, mul_assoc]
    have hmem_span : (P.q₁ s : 𝓞 (P.E s)) ∈ Ideal.span {aeval z (minpoly (𝓞 P.L₀) z).derivative} :=
      Ideal.mem_span_singleton.2 (hderiv_dvd.trans hcycl_dvd)
    rw [← hcond] at hmem_span
    exact Ideal.mul_le_right hmem_span
  have h1 : ((NumberField.discr P.M').natAbs * P.ellDelta : 𝓞 P.L₀) ∈ differentIdeal ℤ (𝓞 P.L₀) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.M') (𝓞 P.L₀),
      mul_comm (differentIdeal (𝓞 P.M') (𝓞 P.L₀))]
    exact Ideal.mul_mem_mul (by simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 P.M') (𝓞 P.L₀)) hM')
      hell_L₀
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.L₀) (𝓞 (P.E s)),
    mul_comm (differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)))]
  exact Ideal.mul_mem_mul
    (by simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))) h1) hq₁_E

private lemma ramificationIdx_E_over_L_eq_one_of_ellDelta (P : Parameters) (s : ℕ)
    {Q : Ideal (𝓞 (P.E s))} (hQ_max : Q.IsMaximal)
    (hell : (P.ellDelta : 𝓞 (P.E s)) ∈ Q) :
    Q.ramificationIdx (𝓞 P.L) = 1 := by
  have : Fact P.ellDelta.Prime := ⟨P.ellDelta_prime⟩
  have hQ_ne : Q ≠ ⊥ := isMaximal_ne_bot (P.E s) hQ_max
  have hmaxZ : (Ideal.span {(P.ellDelta : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.2 (show (P.ellDelta : ℤ).natAbs.Prime from P.ellDelta_prime)).irreducible
  have hQ_comapZ : Q.comap (algebraMap ℤ (𝓞 (P.E s))) = Ideal.span {(P.ellDelta : ℤ)} := by
    have hle : Ideal.span {(P.ellDelta : ℤ)} ≤ Q.comap (algebraMap ℤ (𝓞 (P.E s))) :=
      (Ideal.span_singleton_le_iff_mem _).2
        (by simpa only [Ideal.mem_comap, eq_intCast, Int.cast_natCast] using hell)
    exact (hmaxZ.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  let 𝔓 : Ideal (𝓞 (P.N s)) := Q.comap (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)))
  have h𝔓_ne : 𝔓 ≠ ⊥ := by
    intro hbot
    have hmem : (P.ellDelta : 𝓞 (P.N s)) ∈ 𝔓 := by
      show algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) (P.ellDelta : 𝓞 (P.N s)) ∈ Q
      simpa only [map_natCast] using hell
    rw [hbot, Ideal.mem_bot] at hmem
    exact P.ellDelta_prime.ne_zero (Nat.cast_eq_zero.1 hmem)
  have h𝔓_max : 𝔓.IsMaximal := (Ideal.IsPrime.comap _).isMaximal h𝔓_ne
  have h𝔓_comapZ : 𝔓.comap (algebraMap ℤ (𝓞 (P.N s))) = Ideal.span {(P.ellDelta : ℤ)} := by
    rw [← hQ_comapZ]; ext a; simp [𝔓]
  have h𝔓_e1 : Ideal.ramificationIdx 𝔓 ℤ = 1 :=
    P.ramificationIdx_N_over_ellDelta_eq_one s 𝔓 h𝔓_max h𝔓_comapZ
  have _ : 𝔓.LiesOver (Ideal.span {(P.ellDelta : ℤ)}) := ⟨h𝔓_comapZ.symm⟩
  have hQ_over_𝔓 : Q.LiesOver 𝔓 := ⟨rfl⟩
  let Q_L : Ideal (𝓞 P.L) := Q.comap (algebraMap (𝓞 P.L) (𝓞 (P.E s)))
  have hQ_L_ne : Q_L ≠ ⊥ := by
    intro hbot
    have hmem : (P.ellDelta : 𝓞 P.L) ∈ Q_L := by
      show algebraMap (𝓞 P.L) (𝓞 (P.E s)) (P.ellDelta : 𝓞 P.L) ∈ Q
      simpa only [map_natCast] using hell
    rw [hbot, Ideal.mem_bot] at hmem
    exact P.ellDelta_prime.ne_zero (Nat.cast_eq_zero.1 hmem)
  have hQ_L_max : Q_L.IsMaximal := (Ideal.IsPrime.comap _).isMaximal hQ_L_ne
  let Q_F : Ideal (𝓞 P.F) := Q.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s)))
  have hQ_F_ne : Q_F ≠ ⊥ := by
    intro hbot
    have hmem : (P.ellDelta : 𝓞 P.F) ∈ Q_F := by
      show algebraMap (𝓞 P.F) (𝓞 (P.E s)) (P.ellDelta : 𝓞 P.F) ∈ Q
      simpa only [map_natCast] using hell
    rw [hbot, Ideal.mem_bot] at hmem
    exact P.ellDelta_prime.ne_zero (Nat.cast_eq_zero.1 hmem)
  have hQ_F_max : Q_F.IsMaximal := (Ideal.IsPrime.comap _).isMaximal hQ_F_ne
  have _ : Q_L.LiesOver Q_F := ⟨by
    ext a
    simp only [Q_F, Q_L, Ideal.mem_comap]
    rw [IsScalarTower.algebraMap_apply (𝓞 P.F) (𝓞 P.L) (𝓞 (P.E s))]⟩
  have _ : Q.LiesOver Q_L := ⟨rfl⟩
  have _ : Q_F.LiesOver (Ideal.span {(P.ellDelta : ℤ)}) := ⟨by
    rw [← hQ_comapZ]; ext a; simp [Q_F]⟩
  have hfin_EN : Module.finrank (𝓞 (P.N s)) (𝓞 (P.E s)) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 (P.N s)) (P.N s) (𝓞 (P.E s)) (P.E s), P.finrank_E_over_N s]
  have he_EN_le2 : Ideal.ramificationIdx Q (𝓞 (P.N s)) ≤ 2 := by
    let _ : Fintype (𝔓.primesOver (𝓞 (P.E s))) := Fintype.ofFinite _
    have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔓 (𝓞 (P.E s))
    rw [hfin_EN] at hsum
    have hQ_mem : Q ∈ 𝔓.primesOver (𝓞 (P.E s)) := ⟨hQ_max.isPrime, hQ_over_𝔓⟩
    have hf_pos : 1 ≤ Ideal.inertiaDeg Q (𝓞 (P.N s)) := Ideal.inertiaDeg_pos Q (𝓞 (P.N s))
    have hle : Ideal.ramificationIdx Q (𝓞 (P.N s)) * Ideal.inertiaDeg Q (𝓞 (P.N s)) ≤ 2 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun R : 𝔓.primesOver (𝓞 (P.E s)) ↦
          R.val.ramificationIdx (𝓞 (P.N s)) * R.val.inertiaDeg (𝓞 (P.N s)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨Q, hQ_mem⟩)
    nlinarith
  have he_QZ_le2 : Ideal.ramificationIdx Q ℤ ≤ 2 := by
    have hmul := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (P.N s)) (T := 𝓞 (P.E s)) 𝔓 Q
    nlinarith
  have he_QL_pos : 1 ≤ Ideal.ramificationIdx Q (𝓞 P.L) := Ideal.ramificationIdx_pos (𝓞 P.L) Q
  by_cases hδ : P.δ ∈ Q_F
  · have hQ_F_eq : Q_F = Ideal.span {P.δ} := (P.span_delta_isMaximal.eq_of_le hQ_F_max.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hδ)).symm
    have hr_int : IsIntegral ℤ P.sqrtNegDelta := by
      refine IsIntegral.of_pow two_pos ?_
      rw [P.sqrtNegDelta_sq]
      exact (P.δ.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ P.F P.L)).neg
    let rL : 𝓞 P.L := ⟨P.sqrtNegDelta, hr_int⟩
    have hrL_sq : rL ^ 2 = -algebraMap (𝓞 P.F) (𝓞 P.L) P.δ :=
      NumberField.RingOfIntegers.coe_injective P.sqrtNegDelta_sq
    have hrL_mem : rL ∈ Q_L := by
      refine hQ_L_max.isPrime.mem_of_pow_mem 2 ?_
      rw [hrL_sq]
      exact neg_mem (by
        simpa [Q_F, Q_L, IsScalarTower.algebraMap_apply (𝓞 P.F) (𝓞 P.L) (𝓞 (P.E s))] using hδ)
    have hδ_QL2 : algebraMap (𝓞 P.F) (𝓞 P.L) P.δ ∈ Q_L ^ 2 := by
      have : algebraMap (𝓞 P.F) (𝓞 P.L) P.δ = -(rL * rL) := by rw [← sq, hrL_sq, neg_neg]
      rw [this, show Q_L ^ 2 = Q_L * Q_L from sq Q_L]
      exact neg_mem (Ideal.mul_mem_mul hrL_mem hrL_mem)
    have hmap_ne : Q_F.map (algebraMap (𝓞 P.F) (𝓞 P.L)) ≠ ⊥ := by
      rw [hQ_F_eq, Ideal.map_span, Set.image_singleton, ne_eq, Ideal.span_singleton_eq_bot]
      intro h0
      have hδ0 : (P.δ : P.F) = 0 := (algebraMap P.F P.L).injective (by
        have := congrArg (algebraMap (𝓞 P.L) P.L) h0
        simpa using this)
      exact isMaximal_ne_bot P.F P.span_delta_isMaximal
        (by rw [show P.δ = 0 from Subtype.ext hδ0, Ideal.span_singleton_eq_bot])
    have he_LF_ge2 : 2 ≤ Ideal.ramificationIdx Q_L (𝓞 P.F) := by
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity Q_F Q_L hmap_ne]
      have hfin : FiniteMultiplicity Q_L (Q_F.map (algebraMap (𝓞 P.F) (𝓞 P.L))) :=
        FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hQ_L_ne hQ_L_max.isPrime) hmap_ne
      exact hfin.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 (by
        rw [hQ_F_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
        exact hδ_QL2))
    have h1 := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 P.F) (T := 𝓞 P.L) Q_F Q_L
    have h2 := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 P.L) (T := 𝓞 (P.E s)) Q_L Q
    have h_pos_FZ : 1 ≤ Ideal.ramificationIdx Q_F ℤ := Ideal.ramificationIdx_pos ℤ Q_F
    nlinarith
  · have hδ_not_Q : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ ∉ Q := fun hmem ↦ hδ hmem
    have h2_not_Q : (2 : 𝓞 (P.E s)) ∉ Q := by
      intro h2
      have hcom : Ideal.span {(2 : ℤ)} ≤ Q.comap (algebraMap ℤ (𝓞 (P.E s))) :=
        (Ideal.span_singleton_le_iff_mem _).2 (by simpa using h2)
      rw [hQ_comapZ] at hcom
      have hd : P.ellDelta ∣ 2 := by
        exact_mod_cast Ideal.mem_span_singleton.1
          (hcom (Ideal.subset_span (Set.mem_singleton (2 : ℤ))))
      have h13 := P.thirteen_le_ellDelta
      have hd2 := Nat.le_of_dvd two_pos hd
      omega
    have hδ_intE : IsIntegral ℤ (algebraMap P.F (P.E s) (P.δ : P.F)) :=
      (algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ).isIntegral_coe
    have hr_int : IsIntegral ℤ (P.sqrtNegDeltaInE s) :=
      IsIntegral.of_pow two_pos ((P.sqrtNegDeltaInE_sq s).symm ▸ hδ_intE.neg)
    let rInt : 𝓞 (P.E s) := ⟨P.sqrtNegDeltaInE s, hr_int⟩
    have hr_gen : (P.N s)[(rInt : P.E s)] = ⊤ := by
      refine _root_.eq_top_iff.2 fun y _ ↦ ?_
      obtain ⟨c0, c1, rfl⟩ := P.exists_add_mul_sqrtNegDeltaInE s y
      exact add_mem (Subalgebra.algebraMap_mem _ _)
        (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl))
    have hcond := conductor_mul_differentIdeal (𝓞 (P.N s)) (P.N s) (P.E s) rInt hr_gen
    let g : (𝓞 (P.N s))[X] := X ^ 2 + C (algebraMap (𝓞 P.F) (𝓞 (P.N s)) P.δ)
    have hg_eval : aeval rInt g = 0 := by
      apply NumberField.RingOfIntegers.coe_injective
      simp only [g, map_add, map_pow, aeval_X, aeval_C, map_zero,
        ← IsScalarTower.algebraMap_apply (𝓞 (P.N s)) (𝓞 (P.E s)) (P.E s)]
      change P.sqrtNegDeltaInE s ^ 2 + algebraMap P.F (P.E s) (P.δ : P.F) = 0
      linear_combination P.sqrtNegDeltaInE_sq s
    obtain ⟨R, hR⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 (P.N s)) rInt) hg_eval
    have h1' := congrArg (aeval rInt) (congrArg Polynomial.derivative hR)
    have hgd : g.derivative = 2 * X := by simp [g]; ring
    rw [hgd] at h1'
    simp only [derivative_mul, map_add, map_mul, map_ofNat, aeval_X, minpoly.aeval, zero_mul,
      add_zero] at h1'
    have hmem_span : (2 : 𝓞 (P.E s)) * rInt ∈
        Ideal.span {aeval rInt (minpoly (𝓞 (P.N s)) rInt).derivative} :=
      Ideal.mem_span_singleton.2 ⟨aeval rInt R, by rw [← h1']⟩
    rw [← hcond] at hmem_span
    have h2r_mem : (2 : 𝓞 (P.E s)) * rInt ∈ differentIdeal (𝓞 (P.N s)) (𝓞 (P.E s)) :=
      Ideal.mul_le_right hmem_span
    have hQ_not_dvd_diff : ¬ Q ∣ differentIdeal (𝓞 (P.N s)) (𝓞 (P.E s)) := by
      intro hdvd
      have hmemQ : (2 : 𝓞 (P.E s)) * rInt ∈ Q := Ideal.le_of_dvd hdvd h2r_mem
      rcases hQ_max.isPrime.mem_or_mem hmemQ with h2Q | hrQ
      · exact h2_not_Q h2Q
      · have hr_sq : rInt ^ 2 = -algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ :=
          NumberField.RingOfIntegers.coe_injective (P.sqrtNegDeltaInE_sq s)
        have hδQ : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ ∈ Q := by
          have : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ = -(rInt * rInt) := by
            rw [← sq, hr_sq, neg_neg]
          rw [this]
          exact neg_mem (Q.mul_mem_right _ hrQ)
        exact hδ_not_Q hδQ
    have he_EN : Q.ramificationIdx (𝓞 (P.N s)) = 1 := by
      have he_pos := Ideal.ramificationIdx_pos (𝓞 (P.N s)) Q
      by_contra hne
      have hge2 : 2 ≤ Q.ramificationIdx (𝓞 (P.N s)) := by omega
      have hmap_ne : 𝔓.map (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))) ≠ ⊥ := by
        intro hbot
        have : (P.ellDelta : 𝓞 (P.E s)) ∈ (⊥ : Ideal (𝓞 (P.E s))) := by
          rw [← hbot]
          have hmem : (P.ellDelta : 𝓞 (P.N s)) ∈ 𝔓 := by
            show algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) (P.ellDelta : 𝓞 (P.N s)) ∈ Q
            simpa only [map_natCast] using hell
          simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))) hmem
        exact P.ellDelta_prime.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 this))
      have hge2' : 2 ≤ Ideal.ramificationIdx' 𝔓 Q := by
        rwa [Ideal.ramificationIdx'_eq_ramificationIdx' 𝔓 Q hmap_ne]
      have hle_sq : 𝔓.map (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))) ≤ Q ^ 2 :=
        Ideal.le_pow_of_le_ramificationIdx' hge2'
      have hdvd_diff : Q ∣ differentIdeal (𝓞 (P.N s)) (𝓞 (P.E s)) := by
        have _ : 𝔓.IsMaximal := h𝔓_max
        have _ : Algebra.IsSeparable (FractionRing (𝓞 (P.N s))) (FractionRing (𝓞 (P.E s))) :=
          inferInstance
        have h1 := pow_sub_one_dvd_differentIdeal (𝓞 (P.N s)) Q 2 h𝔓_ne
          (Ideal.dvd_iff_le.2 hle_sq)
        simpa using h1
      exact hQ_not_dvd_diff hdvd_diff
    have hmul_EN := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (P.N s)) (T := 𝓞 (P.E s)) 𝔓 Q
    have he_QZ : Q.ramificationIdx ℤ = 1 := by rw [hmul_EN, he_EN, h𝔓_e1, mul_one]
    have hmul_EL := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 P.L) (T := 𝓞 (P.E s)) Q_L Q
    have h_pos_LZ : 1 ≤ Q_L.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ Q_L
    nlinarith

private lemma finiteMultiplicity_ideal_local {E : Type*} [Field E] [NumberField E]
    (w : FinPlace E) {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    FiniteMultiplicity w.asIdeal I :=
  FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime) hI

private lemma starIdeal_prod {E ι : Type*} [Field E] [NumberField E] [IsCMField E]
    (s : Finset ι) (f : ι → Ideal (𝓞 E)) :
    starIdeal (∏ i ∈ s, f i) = ∏ i ∈ s, starIdeal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    ext x
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, starIdeal_mul, ih]

private lemma exists_half_differentIdeal_L_to_E (P : Parameters) (s : ℕ) :
    ∃ I_EL : Ideal (𝓞 (P.E s)), I_EL ≠ ⊥ ∧
      differentIdeal (𝓞 P.L) (𝓞 (P.E s)) = I_EL * starIdeal I_EL := by
  classical
  set D_EL : Ideal (𝓞 (P.E s)) := differentIdeal (𝓞 P.L) (𝓞 (P.E s))
  have hD_ne : D_EL ≠ ⊥ := differentIdeal_ne_bot
  have hstar_D : starIdeal D_EL = D_EL := starIdeal_differentIdeal_L_to_E P s
  let S : Finset (FinPlace (P.E s)) := (finite_factors hD_ne).toFinset
  have hS_star {w : FinPlace (P.E s)} (hw : w ∈ S) : star w ∈ S := by
    simp only [S, Set.Finite.mem_toFinset] at hw ⊢
    have h1 : starIdeal w.asIdeal ∣ starIdeal D_EL := by
      rcases hw with ⟨K, hK⟩
      refine ⟨starIdeal K, ?_⟩
      rw [hK, starIdeal_mul]
    rw [hstar_D] at h1
    rwa [show starIdeal w.asIdeal = (star w).asIdeal from by
      ext y; rw [mem_starIdeal, mem_star_place]] at h1
  have hS_ne_star {w : FinPlace (P.E s)} (hw : w ∈ S) : star w ≠ w := by
    have hw_dvd : w.asIdeal ∣ D_EL := by simpa [S] using hw
    have hw_diffZ : w.asIdeal ∣ differentIdeal ℤ (𝓞 (P.E s)) := by
      have ht := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.L) (𝓞 (P.E s))
      exact hw_dvd.trans (ht ▸ dvd_mul_right _ _)
    have hcond := Ideal.le_of_dvd hw_diffZ (q₁_mem_conductor_L₀_E P s)
    have hex_p : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal := by
      have hmain : ∀ n : ℕ, 0 < n → (n : 𝓞 (P.E s)) ∈ w.asIdeal →
          ∃ p : ℕ, p.Prime ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal := by
        intro n
        induction n using Nat.strongRecOn with | ind n ih =>
        intro hn_pos hn_mem
        have hn_ne1 : n ≠ 1 := by
          intro h1
          have : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by simpa [h1] using hn_mem
          exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal this isUnit_one)
        obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hn_ne1
        obtain ⟨m, rfl⟩ := hp_dvd
        rw [Nat.cast_mul] at hn_mem
        rcases w.isPrime.mem_or_mem hn_mem with hp_w | hm_w
        · exact ⟨p, hp, hp_w⟩
        · have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn_pos
          have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
          exact ih m hm_lt hm_pos hm_w
      exact hmain w.asIdeal.absNorm
        (Nat.pos_of_ne_zero fun h0 ↦ w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0))
        (Ideal.absNorm_mem w.asIdeal)
    obtain ⟨p, hp_prime, hp_mem_w⟩ := hex_p
    have : Fact p.Prime := ⟨hp_prime⟩
    have hcond_Z : ((NumberField.discr P.M').natAbs * P.ellDelta * P.q₁ s : ℤ) ∈
        w.asIdeal.comap (algebraMap ℤ (𝓞 (P.E s))) := by
      simpa using hcond
    have hmaxZ : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.2 (show (p : ℤ).natAbs.Prime from hp_prime)).irreducible
    have hcomapZ : w.asIdeal.comap (algebraMap ℤ (𝓞 (P.E s))) = Ideal.span {(p : ℤ)} := by
      have hle : Ideal.span {(p : ℤ)} ≤ w.asIdeal.comap (algebraMap ℤ (𝓞 (P.E s))) :=
        (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hp_mem_w)
      exact (hmaxZ.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
    rw [hcomapZ, Ideal.mem_span_singleton] at hcond_Z
    have hp_dvd : p ∣ (NumberField.discr P.M').natAbs * P.ellDelta * P.q₁ s := by
      exact_mod_cast hcond_Z
    have hp_ne_ell : p ≠ P.ellDelta := by
      intro hpe
      subst hpe
      have he1 : w.asIdeal.ramificationIdx (𝓞 P.L) = 1 :=
        ramificationIdx_E_over_L_eq_one_of_ellDelta P s w.isMaximal hp_mem_w
      let Q_L : Ideal (𝓞 P.L) := w.asIdeal.comap (algebraMap (𝓞 P.L) (𝓞 (P.E s)))
      have hQ_L_ne : Q_L ≠ ⊥ := by
        intro hbot
        have hmem : (P.ellDelta : 𝓞 P.L) ∈ Q_L := by
          show algebraMap (𝓞 P.L) (𝓞 (P.E s)) (P.ellDelta : 𝓞 P.L) ∈ w.asIdeal
          simpa only [map_natCast] using hp_mem_w
        rw [hbot, Ideal.mem_bot] at hmem
        exact P.ellDelta_prime.ne_zero (Nat.cast_eq_zero.1 hmem)
      have hQ_L_max : Q_L.IsMaximal := (Ideal.IsPrime.comap _).isMaximal hQ_L_ne
      have _ : w.asIdeal.LiesOver Q_L := ⟨rfl⟩
      have _ : Algebra.IsSeparable P.L (P.E s) := inferInstance
      let _ : Field (𝓞 P.L ⧸ Q_L) := Ideal.Quotient.field Q_L
      let _ : Field (𝓞 (P.E s) ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      have _ : Finite (𝓞 P.L ⧸ Q_L) := Ideal.finiteQuotientOfFreeOfNeBot Q_L hQ_L_ne
      have _ : PerfectField (𝓞 P.L ⧸ Q_L) := PerfectField.ofFinite
      have _ : Module.Finite (𝓞 P.L ⧸ Q_L) (𝓞 (P.E s) ⧸ w.asIdeal) :=
        Module.Finite.of_restrictScalars_finite (𝓞 P.L) _ _
      have hsep_res : Algebra.IsSeparable (𝓞 P.L ⧸ Q_L) (𝓞 (P.E s) ⧸ w.asIdeal) :=
        Algebra.IsAlgebraic.isSeparable_of_perfectField
      have _ : Algebra.IsSeparable (FractionRing (𝓞 P.L)) (FractionRing (𝓞 (P.E s))) :=
        inferInstance
      have hchar_ne : ((w.asIdeal.ramificationIdx (𝓞 P.L) : ℕ) : 𝓞 P.L ⧸ Q_L) ≠ 0 := by
        rw [he1, Nat.cast_one]
        exact one_ne_zero
      have hmult0 : multiplicity w.asIdeal D_EL = 0 := by
        have hm := (TauCeti.multiplicity_differentIdeal_eq_ramificationIdx_sub_one_iff (A := 𝓞 P.L)
          (B := 𝓞 (P.E s)) (p := Q_L) w.asIdeal).2 ⟨hsep_res, hchar_ne⟩
        rw [he1, Nat.sub_self] at hm
        exact hm
      have hfin : FiniteMultiplicity w.asIdeal D_EL :=
        FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime) hD_ne
      have hdvd1 := pow_one w.asIdeal ▸ hw_dvd
      have h1_le := hfin.pow_dvd_iff_le_multiplicity.1 hdvd1
      omega
    have hp_q₀ : p ∣ P.q₀ := by
      rcases hp_prime.dvd_mul.1 hp_dvd with h1 | hq₁
      · rcases hp_prime.dvd_mul.1 h1 with hdisc | hell
        · exact P.rad_discM'_dvd_q₀ p hp_prime (Int.dvd_natAbs.1 (by exact_mod_cast hdisc))
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp_prime P.ellDelta_prime).1 hell) hp_ne_ell
      · exact P.dvd_q₀_of_prime_dvd_q₁ s hp_prime hq₁
    intro hstar
    have hmem_star : ∀ x : 𝓞 (P.E s), x ∈ w.asIdeal → star x ∈ w.asIdeal := fun x hx ↦ by
      have : x ∈ (star w).asIdeal := hstar.symm ▸ hx
      rwa [mem_star_place] at this
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨k8, hk8⟩ := exists_k8_delta_add_one P
      have hδ_intE : IsIntegral ℤ (algebraMap P.F (P.E s) (P.δ : P.F)) :=
        (algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ).isIntegral_coe
      have hβ_int : IsIntegral ℤ ((1 + P.sqrtNegDeltaInE s) / 2) := by
        have hk8_int : IsIntegral ℤ (algebraMap (𝓞 P.F) (P.E s) (2 * k8)) :=
          map_isIntegral_int (algebraMap (𝓞 P.F) (P.E s)) (IsIntegral.of_finite ℤ (2 * k8))
        have hk8_E : algebraMap P.F (P.E s) (P.δ : P.F) + 1 =
            8 * algebraMap (𝓞 P.F) (P.E s) k8 := by
          have := congrArg (algebraMap (𝓞 P.F) (P.E s)) hk8
          simpa [map_add, map_mul, map_ofNat, ← IsScalarTower.algebraMap_apply (𝓞 P.F) P.F (P.E s)] using this
        refine isIntegral_of_sq_sub_add_eq_zero hk8_int ?_
        rw [map_mul, map_ofNat]
        linear_combination (1 / 4 : P.E s) * P.sqrtNegDeltaInE_sq s - (1 / 4 : P.E s) * hk8_E
      let βE : 𝓞 (P.E s) := ⟨(1 + P.sqrtNegDeltaInE s) / 2, hβ_int⟩
      have hβE_star : star βE = 1 - βE := by
        apply Subtype.ext
        change ((star βE : 𝓞 (P.E s)) : P.E s) = 1 - (1 + P.sqrtNegDeltaInE s) / 2
        rw [New.coe_star_ringOfIntegers]
        change star ((1 + P.sqrtNegDeltaInE s) / 2) = 1 - (1 + P.sqrtNegDeltaInE s) / 2
        have hstar_r : star (P.sqrtNegDeltaInE s) = -P.sqrtNegDeltaInE s := by
          obtain ⟨v⟩ : Nonempty (InfinitePlace (P.E s)) := inferInstance
          apply (New.Φ v).injective
          have hre : (New.Φ v (P.sqrtNegDeltaInE s)).re = 0 := by
            have h0 := (P.embedding_sqrtNegDelta_re_and_im_ne_zero
              ((New.Φ v).comp (algebraMap P.L (P.E s)))).1
            simpa [RingHom.comp_apply, P.algebraMap_L_E_sqrtNegDelta s] using h0
          rw [New.map_star_complex, map_neg]
          exact Complex.ext (by simp [hre]) (by simp)
        rw [star_div₀, star_add, star_one, star_ofNat, hstar_r]
        ring
      have hβE_prod : βE * (1 - βE) = 2 * algebraMap (𝓞 P.F) (𝓞 (P.E s)) k8 := by
        apply NumberField.RingOfIntegers.coe_injective
        have hk8_E : algebraMap P.F (P.E s) (P.δ : P.F) + 1 =
            8 * algebraMap (𝓞 P.F) (P.E s) k8 := by
          have := congrArg (algebraMap (𝓞 P.F) (P.E s)) hk8
          simpa [map_add, map_mul, map_ofNat, ← IsScalarTower.algebraMap_apply (𝓞 P.F) P.F (P.E s)] using this
        simp only [map_mul, map_sub, map_one, map_ofNat,
          ← IsScalarTower.algebraMap_apply (𝓞 P.F) (𝓞 (P.E s)) (P.E s)]
        change ((1 + P.sqrtNegDeltaInE s) / 2) * (1 - (1 + P.sqrtNegDeltaInE s) / 2) =
          2 * algebraMap (𝓞 P.F) (P.E s) k8
        linear_combination -(1 / 4 : P.E s) * P.sqrtNegDeltaInE_sq s + (1 / 4 : P.E s) * hk8_E
      have hprod_w : βE * (1 - βE) ∈ w.asIdeal := by
        rw [hβE_prod]
        exact w.asIdeal.mul_mem_right _ hp_mem_w
      rcases w.isPrime.mem_or_mem hprod_w with hβw | h1βw
      · have hs : 1 - βE ∈ w.asIdeal := hβE_star ▸ hmem_star βE hβw
        exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal
          (by simpa using w.asIdeal.add_mem hβw hs) isUnit_one)
      · have hs : βE ∈ w.asIdeal := by
          have := hmem_star (1 - βE) h1βw
          simpa [hβE_star] using this
        exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal
          (by simpa using w.asIdeal.add_mem hs h1βw) isUnit_one)
    · have hp_q₀4 : p ∣ P.q₀ / 4 := by
        have hcop : Nat.Coprime p 4 := hp_prime.coprime_iff_not_dvd.2 fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).1
            (hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)))
        exact hcop.dvd_of_dvd_mul_left (Nat.mul_div_cancel' P.four_dvd_q₀ |>.symm ▸ hp_q₀)
      obtain ⟨k0, hk0⟩ := P.delta_congr_neg_sq
      have hu_mem : ((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 (P.E s)) - 1 ∈ w.asIdeal := by
        unfold familyUnitShift
        split_ifs
        · simp
        · obtain ⟨c, hc⟩ := hp_q₀4
          have hsub : (((1 + P.q₀ / 4 : ℕ) : 𝓞 (P.E s)) - 1) =
              (p : 𝓞 (P.E s)) * (c : 𝓞 (P.E s)) := by
            rw [hc]; push_cast; ring
          rw [hsub]
          exact w.asIdeal.mul_mem_right _ hp_mem_w
      have hδ1_mem : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ + 1 ∈ w.asIdeal := by
        obtain ⟨kp, hkp⟩ := hp_q₀
        have hk0_E := congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hk0
        simp only [map_add, map_natCast, map_mul] at hk0_E
        have h4q_mem : ((4 * P.q₀ : ℕ) : 𝓞 (P.E s)) ∈ w.asIdeal := by
          have h4q_eq : 4 * P.q₀ = p * (4 * kp) := by rw [hkp]; ring
          rw [h4q_eq, Nat.cast_mul]
          exact w.asIdeal.mul_mem_right _ hp_mem_w
        have h_u_sq : ((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 (P.E s)) ^ 2 - 1 ∈ w.asIdeal := by
          have hsq : (((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 (P.E s)) ^ 2 - 1) =
              (((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 (P.E s)) - 1) *
                (((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 (P.E s)) + 1) := by ring
          rw [hsq]
          exact w.asIdeal.mul_mem_right _ hu_mem
        have heq : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ + 1 =
            ((4 * P.q₀ : ℕ) : 𝓞 (P.E s)) * algebraMap (𝓞 P.F) (𝓞 (P.E s)) k0 -
              (((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 (P.E s)) ^ 2 - 1) := by
          rw [← hk0_E]; push_cast; ring
        rw [heq]
        exact w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ h4q_mem) h_u_sq
      have hδ_intE : IsIntegral ℤ (algebraMap P.F (P.E s) (P.δ : P.F)) :=
        (algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ).isIntegral_coe
      have hr_int : IsIntegral ℤ (P.sqrtNegDeltaInE s) :=
        IsIntegral.of_pow two_pos ((P.sqrtNegDeltaInE_sq s).symm ▸ hδ_intE.neg)
      let rInt : 𝓞 (P.E s) := ⟨P.sqrtNegDeltaInE s, hr_int⟩
      have hr_star : star rInt = -rInt := by
        apply Subtype.ext
        change ((star rInt : 𝓞 (P.E s)) : P.E s) = -(rInt : P.E s)
        rw [New.coe_star_ringOfIntegers]
        obtain ⟨v⟩ : Nonempty (InfinitePlace (P.E s)) := inferInstance
        apply (New.Φ v).injective
        have hre : (New.Φ v (rInt : P.E s)).re = 0 := by
          have h0 := (P.embedding_sqrtNegDelta_re_and_im_ne_zero
            ((New.Φ v).comp (algebraMap P.L (P.E s)))).1
          rw [RingHom.comp_apply, P.algebraMap_L_E_sqrtNegDelta s] at h0
          exact h0
        rw [New.map_star_complex, map_neg]
        exact Complex.ext (by simp [hre]) (by simp)
      have h_fact : (rInt - 1) * (rInt + 1) ∈ w.asIdeal := by
        have hr_sq : rInt ^ 2 = -algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ :=
          NumberField.RingOfIntegers.coe_injective (P.sqrtNegDeltaInE_sq s)
        have h1 : (rInt - 1) * (rInt + 1) = -(algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ + 1) := by
          rw [show (rInt - 1) * (rInt + 1) = rInt ^ 2 - 1 by ring, hr_sq]
          ring
        rw [h1]
        exact w.asIdeal.neg_mem hδ1_mem
      have h2_mem : (2 : 𝓞 (P.E s)) ∈ w.asIdeal := by
        rcases w.isPrime.mem_or_mem h_fact with hm | hp'
        · have hst := hmem_star (rInt - 1) hm
          rw [star_sub, star_one, hr_star] at hst
          have : (2 : 𝓞 (P.E s)) = -(-rInt - 1) - (rInt - 1) := by ring
          rw [this]
          exact w.asIdeal.sub_mem (w.asIdeal.neg_mem hst) hm
        · have hst := hmem_star (rInt + 1) hp'
          rw [star_add, star_one, hr_star] at hst
          have : (2 : 𝓞 (P.E s)) = (rInt + 1) + (-rInt + 1) := by ring
          rw [this]
          exact w.asIdeal.add_mem hp' hst
      have h2_Z : (2 : ℤ) ∈ w.asIdeal.comap (algebraMap ℤ (𝓞 (P.E s))) := by
        simpa using h2_mem
      rw [hcomapZ, Ideal.mem_span_singleton] at h2_Z
      have hp_dvd_2 : p ∣ 2 := by exact_mod_cast h2_Z
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).1 hp_dvd_2)
  let e := S.equivFin
  let S_pos : Finset {w : FinPlace (P.E s) // w ∈ S} :=
    S.attach.filter fun w ↦ (e w).val < (e ⟨star w.1, hS_star w.2⟩).val
  let I_EL : Ideal (𝓞 (P.E s)) :=
    ∏ w ∈ S_pos, w.1.asIdeal ^ multiplicity w.1.asIdeal D_EL
  have hI_ne : I_EL ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ w.1.ne_bot
  refine ⟨I_EL, hI_ne, ?_⟩
  have hD_fac : D_EL = ∏ w ∈ S.attach, w.1.asIdeal ^ multiplicity w.1.asIdeal D_EL := by
    have hnf := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hD_ne)
    conv_lhs => rw [← hnf]
    have hmult_sum : ∀ m : Multiset (Ideal (𝓞 (P.E s))),
        m.prod = ∏ a ∈ m.toFinset, a ^ Multiset.count a m := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        by_cases ha : a ∈ s
        · have hto : (a ::ₘ s).toFinset = s.toFinset := by ext x; simp [ha]
          rw [Multiset.prod_cons, ih, hto, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.2 ha),
            ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.2 ha), ← mul_assoc, ← pow_succ',
            Multiset.count_cons_self]
          congr 1
          exact Finset.prod_congr rfl fun x hx ↦
            by rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by ext x; simp
          rw [Multiset.prod_cons, ih, hto, Finset.prod_insert (by simpa using ha),
            Multiset.count_cons_self, Multiset.count_eq_zero.2 ha, pow_one]
          congr 1
          exact Finset.prod_congr rfl fun x hx ↦
            by rw [Multiset.count_cons_of_ne (by rintro rfl; exact ha (Multiset.mem_toFinset.1 hx))]
    rw [hmult_sum]
    let f : {I // I ∈ (UniqueFactorizationMonoid.normalizedFactors D_EL).toFinset} →
        FinPlace (P.E s) := fun ⟨I, hI⟩ ↦
      ⟨I, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor I
        (Multiset.mem_toFinset.1 hI)),
        (UniqueFactorizationMonoid.prime_of_normalized_factor I
          (Multiset.mem_toFinset.1 hI)).ne_zero⟩
    have hS_eq : S = (UniqueFactorizationMonoid.normalizedFactors D_EL).toFinset.attach.map
        ⟨f, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)⟩ := by
      ext w
      simp only [S, Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, f]
      constructor
      · intro hdvd
        obtain ⟨I, hI, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
          hD_ne (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible hdvd
        exact ⟨I, Multiset.mem_toFinset.2 hI, by ext1; exact associated_iff_eq.mp hassoc.symm⟩
      · rintro ⟨I, hI, rfl⟩
        exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hI)
    conv_lhs =>
      rw [← Finset.prod_attach (f := fun I : Ideal (𝓞 (P.E s)) ↦
        I ^ Multiset.count I (UniqueFactorizationMonoid.normalizedFactors D_EL))]
    rw [Finset.prod_attach (s := S) (f := fun w : FinPlace (P.E s) ↦
      w.asIdeal ^ multiplicity w.asIdeal D_EL), hS_eq, Finset.prod_map]
    refine Finset.prod_congr rfl fun ⟨I, hI⟩ _ ↦ ?_
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor I (Multiset.mem_toFinset.1 hI)
    have hmc : multiplicity I D_EL =
        Multiset.count (normalize I) (UniqueFactorizationMonoid.normalizedFactors D_EL) :=
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible
    rw [normalize_eq] at hmc
    exact congrArg (I ^ ·) hmc.symm
  have hstar_I : starIdeal I_EL =
      ∏ w ∈ S_pos, (star w.1).asIdeal ^ multiplicity w.1.asIdeal D_EL := by
    simp only [I_EL, starIdeal_prod, starIdeal_pow]
    refine Finset.prod_congr rfl fun w _ ↦ congrArg (· ^ _) ?_
    ext y
    rw [mem_starIdeal, mem_star_place]
  have hmult_star (w : FinPlace (P.E s)) :
      multiplicity (star w).asIdeal D_EL = multiplicity w.asIdeal D_EL := by
    have h1 := finiteMultiplicity_ideal_local w hD_ne
    have h2 := finiteMultiplicity_ideal_local (star w) hD_ne
    have hdvd_iff (n : ℕ) : (star w).asIdeal ^ n ∣ D_EL ↔ w.asIdeal ^ n ∣ D_EL := by
      have hmap_eq : starIdeal (w.asIdeal ^ n) = (star w).asIdeal ^ n := by
        rw [starIdeal_pow]
        congr 1
        ext y; rw [mem_starIdeal, mem_star_place]
      rw [← hmap_eq]
      constructor
      · intro ⟨K, hK⟩
        refine ⟨starIdeal K, ?_⟩
        have hst := congrArg starIdeal hK
        rw [hstar_D, starIdeal_mul, starIdeal_starIdeal] at hst
        exact hst
      · intro ⟨K, hK⟩
        refine ⟨starIdeal K, ?_⟩
        rw [← hstar_D, hK, starIdeal_mul]
    exact le_antisymm
      (h1.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).1 (pow_multiplicity_dvd _ _)))
      (h2.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).2 (pow_multiplicity_dvd _ _)))
  have hstar_map : (∏ w ∈ S_pos, (star w.1).asIdeal ^ multiplicity w.1.asIdeal D_EL) =
      ∏ w ∈ (S.attach \ S_pos), w.1.asIdeal ^ multiplicity w.1.asIdeal D_EL := by
    refine Finset.prod_bij (fun w _ ↦ ⟨star w.1, hS_star w.2⟩) (fun w hw ↦ ?_)
      (fun w₁ _ w₂ _ h ↦ ?_) (fun w hw ↦ ?_) (fun w _ ↦ ?_)
    · rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_attach _ _, fun hnot ↦ ?_⟩
      simp only [S_pos, Finset.mem_filter, Finset.mem_attach, true_and] at hw hnot
      have hss : (⟨star (star w.1), hS_star (hS_star w.2)⟩ : {u // u ∈ S}) = w :=
        Subtype.ext (star_star w.1)
      rw [hss] at hnot
      omega
    · have hss := congrArg (fun x : {u // u ∈ S} ↦ x.1) h
      exact Subtype.ext (star_inj.1 hss)
    · rw [Finset.mem_sdiff] at hw
      have hne : w ≠ ⟨star w.1, hS_star w.2⟩ := fun heq ↦
        hS_ne_star w.2 (congrArg Subtype.val heq).symm
      have he_ne : e w ≠ e ⟨star w.1, hS_star w.2⟩ := e.injective.ne hne
      have hle : ¬ (e w).val < (e ⟨star w.1, hS_star w.2⟩).val := fun hlt ↦
        hw.2 (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hlt⟩)
      have hgt : (e ⟨star w.1, hS_star w.2⟩).val < (e w).val := by
        have := Fin.val_ne_of_ne he_ne
        omega
      refine ⟨⟨star w.1, hS_star w.2⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, ?_⟩,
        Subtype.ext (star_star w.1)⟩
      have hss : (⟨star (star w.1), hS_star (hS_star w.2)⟩ : {u // u ∈ S}) = w :=
        Subtype.ext (star_star w.1)
      simpa [hss] using hgt
    · rw [hmult_star w.1]
  rw [hD_fac, hstar_I, hstar_map, mul_comm I_EL, Finset.prod_sdiff (Finset.filter_subset _ _)]

lemma exists_selfDual_alpha_for_E_with_val (P : Parameters) (s : ℕ) :
    ∃ α : (𝔸f (P.E s))ˣ,
      (((baseDenom P * (P.absDiscBase * P.q₁ s) : ℕ) : 𝔸f (P.E s)) * α.val ∈ Ô (P.E s)) ∧
      (((baseDenom P ^ 2 * Ideal.absNorm (Ideal.span {baseJInvInt P}) *
          (P.absDiscBase * P.q₁ s) : ℕ) : 𝔸f (P.E s)) *
        (star α.val * α⁻¹.val) ∈ Ô (P.E s)) ∧
      (∀ w : FinPlace (P.E s),
        Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.L (P.E s) (baseJ P)) *
            α.val * star α.val) w) =
          WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ)) ∧
      (∃ I_EL : Ideal (𝓞 (P.E s)), I_EL ≠ ⊥ ∧
        I_EL * starIdeal I_EL = differentIdeal (𝓞 P.L) (𝓞 (P.E s)) ∧
        ∀ w : FinPlace (P.E s),
          Valued.v (α.val w) =
            WithZero.exp
              ((multiplicity w.asIdeal
                  ((baseDenomIdeal P).map (algebraMap (𝓞 P.L) (𝓞 (P.E s))) * I_EL) : ℤ) -
               (multiplicity w.asIdeal
                  ((baseNumIdeal P).map (algebraMap (𝓞 P.L) (𝓞 (P.E s)))) : ℤ))) := by
  obtain ⟨I_EL, hI_EL_ne, hI_EL_eq⟩ := exists_half_differentIdeal_L_to_E P s
  let fL : 𝓞 P.L →+* 𝓞 (P.E s) := algebraMap (𝓞 P.L) (𝓞 (P.E s))
  let I : Ideal (𝓞 (P.E s)) := (baseNumIdeal P).map fL
  let J : Ideal (𝓞 (P.E s)) := (baseDenomIdeal P).map fL * I_EL
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    exact baseNumIdeal_ne_bot P ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 P.L) (𝓞 (P.E s)))).1 hbot)
  have hJ_ne : J ≠ ⊥ := by
    refine mul_ne_zero ?_ hI_EL_ne
    intro hbot
    exact baseDenomIdeal_ne_bot P ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 P.L) (𝓞 (P.E s)))).1 hbot)
  have hsden : starIdeal (baseDenomIdeal P) = baseDenomIdeal P := by
    rw [baseDenomIdeal, starIdeal_eq_map, Ideal.map_span, Set.image_singleton]
    congr 2; apply Subtype.ext; simp
  have h_pol_E :
      Ideal.span {fL (baseJInvInt P)} * J * starIdeal J =
        I * starIdeal I * differentIdeal ℤ (𝓞 (P.E s)) := by
    have hmap := congrArg (Ideal.map fL) (base_int_pol_eq P)
    simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] at hmap
    have h1 : Ideal.span {fL (((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P)} =
        Ideal.span {fL (baseJInvInt P)} *
          (baseDenomIdeal P).map fL * starIdeal ((baseDenomIdeal P).map fL) := by
      have heq : fL (((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 * baseJInvInt P) =
          fL (baseJInvInt P) * fL ((baseDenom P : ℕ) : 𝓞 P.L) *
            fL ((baseDenom P : ℕ) : 𝓞 P.L) := by
        rw [map_mul, map_pow, sq]
        ring
      rw [starIdeal_map_L_to_E, hsden, baseDenomIdeal, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, heq]
    rw [h1] at hmap
    have h2 := congrArg (· * (I_EL * starIdeal I_EL)) hmap
    rw [← hI_EL_eq] at h2
    have _ : IsScalarTower (𝓞 P.L) P.L (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower (𝓞 P.L) (𝓞 (P.E s)) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
    calc Ideal.span {fL (baseJInvInt P)} * J * starIdeal J
        = Ideal.span {fL (baseJInvInt P)} *
            ((baseDenomIdeal P).map fL * I_EL) *
            (starIdeal ((baseDenomIdeal P).map fL) * starIdeal I_EL) := by
          simp only [J, starIdeal_mul]
      _ = (Ideal.span {fL (baseJInvInt P)} *
            (baseDenomIdeal P).map fL * starIdeal ((baseDenomIdeal P).map fL)) *
            (I_EL * starIdeal I_EL) := by ring
      _ = (I * starIdeal I * (differentIdeal ℤ (𝓞 P.L)).map fL) *
            differentIdeal (𝓞 P.L) (𝓞 (P.E s)) := by
          rw [← hI_EL_eq, h2, ← starIdeal_map_L_to_E]
      _ = I * starIdeal I * differentIdeal ℤ (𝓞 (P.E s)) := by
          rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.L) (𝓞 (P.E s))]; ring
  have hstar_ne_bot (K : Ideal (𝓞 (P.E s))) (hK : K ≠ ⊥) : starIdeal K ≠ ⊥ := by
    intro h0
    apply hK
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hst : star x ∈ starIdeal K := mem_starIdeal.2 (by simpa using hx)
      rw [h0] at hst
      simpa using congrArg star (Ideal.mem_bot.1 hst)
    · rintro rfl; exact K.zero_mem
  have hpol_frac :
      FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P)) *
        ((I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) * ((J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) *
        starFractionalIdeal ((I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) *
          ((J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) *
        (differentIdeal ℤ (𝓞 (P.E s)) : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) = 1 := by
    have hJ_frac_ne : (J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) ≠ 0 := by
      simpa [FractionalIdeal.coeIdeal_eq_zero] using hJ_ne
    have hsJ_ne : starIdeal J ≠ ⊥ := hstar_ne_bot J hJ_ne
    have hsJ_frac_ne : (starIdeal J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) ≠ 0 := by
      simpa [FractionalIdeal.coeIdeal_eq_zero] using hsJ_ne
    have hj_E_ne : algebraMap P.L (P.E s) (baseJ P) ≠ 0 :=
      (map_ne_zero_iff (algebraMap P.L (P.E s)) (algebraMap P.L (P.E s)).injective).2
        (base_spec P).1.ξ_ne_zero
    have h_coe : ((Ideal.span {fL (baseJInvInt P)} : Ideal (𝓞 (P.E s))) :
          FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) =
        FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P))⁻¹ := by
      rw [FractionalIdeal.coeIdeal_span_singleton]
      congr 1
      change algebraMap P.L (P.E s) (baseJ P)⁻¹ = _
      exact map_inv₀ (algebraMap P.L (P.E s)) (baseJ P)
    have h_int := congrArg ((↑) : Ideal (𝓞 (P.E s)) → FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) h_pol_E
    simp only [FractionalIdeal.coeIdeal_mul] at h_int
    rw [h_coe] at h_int
    rw [starFractionalIdeal_mul, starFractionalIdeal_inv, starFractionalIdeal_coeIdeal,
      starFractionalIdeal_coeIdeal]
    have hj_frac_inv :
        FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P)) *
          FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P))⁻¹ = 1 := by
      rw [← map_mul (FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰), mul_inv_cancel₀ hj_E_ne,
        map_one (FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰)]
    calc FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P)) *
          ((I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) * ((J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) *
          ((starIdeal I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) *
            ((starIdeal J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) *
          (differentIdeal ℤ (𝓞 (P.E s)) : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))
        = FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P)) *
            ((I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) *
              (starIdeal I : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) *
              (differentIdeal ℤ (𝓞 (P.E s)) : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))) *
            ((J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ *
            ((starIdeal J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹ := by ring
      _ = (FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P)) *
            FractionalIdeal.spanSingleton (𝓞 (P.E s))⁰ (algebraMap P.L (P.E s) (baseJ P))⁻¹) *
            ((J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) *
              ((J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) *
            ((starIdeal J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)) *
              ((starIdeal J : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹) := by
          rw [← h_int]; ring
      _ = 1 := by
          rw [hj_frac_inv, mul_inv_cancel₀ hJ_frac_ne, mul_inv_cancel₀ hsJ_frac_ne, one_mul, one_mul]
  obtain ⟨α, hv_α, hα⟩ :=
    (toTowerDatum P s).exists_selfDual_alpha_of_fractionalIdeal hI_ne hJ_ne hpol_frac
  have _ : IsScalarTower (𝓞 P.L) (𝓞 (P.E s)) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℤ (𝓞 P.L) (𝓞 (P.E s)) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have hdiff_le_EL : differentIdeal ℤ (𝓞 (P.E s)) ≤ differentIdeal (𝓞 P.L) (𝓞 (P.E s)) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.L) (𝓞 (P.E s))]
    exact Ideal.mul_le_left
  have hcond_IEL : ((P.absDiscBase * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ I_EL := by
    have h1 := hdiff_le_EL (P.conductor_mem_differentIdeal s)
    rw [hI_EL_eq] at h1
    exact Ideal.mul_le_left h1
  have hcond_starIEL : ((P.absDiscBase * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ starIdeal I_EL := by
    have h1 := hdiff_le_EL (P.conductor_mem_differentIdeal s)
    rw [hI_EL_eq] at h1
    exact Ideal.mul_le_right h1
  have hv_nat (n : ℕ) (hn : n ≠ 0) (w : FinPlace (P.E s)) :
      Valued.v ((n : 𝔸f (P.E s)) w) =
        WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {(n : 𝓞 (P.E s))}) : ℤ)) := by
    have hv_alg (x : P.E s) : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) x w) = w.valuation (P.E s) x := by
      simp
    have h1 : Valued.v ((n : 𝔸f (P.E s)) w) =
        w.valuation (P.E s) (algebraMap (𝓞 (P.E s)) (P.E s) (n : 𝓞 (P.E s))) := by
      have hn_eq : (n : 𝔸f (P.E s)) = algebraMap (P.E s) (𝔸f (P.E s)) ((n : 𝓞 (P.E s)) : P.E s) := by simp
      rw [hn_eq]
      exact hv_alg _
    rw [h1, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      w.intValuation_eq_exp_neg_multiplicity (by simp [hn])]
  have hmult_le_of_mem {K : Ideal (𝓞 (P.E s))} {n : ℕ} (hn : n ≠ 0)
      (hmem : (n : 𝓞 (P.E s)) ∈ K) (w : FinPlace (P.E s)) :
      multiplicity w.asIdeal K ≤ multiplicity w.asIdeal (Ideal.span {(n : 𝓞 (P.E s))}) := by
    have hspan_ne : Ideal.span {(n : 𝓞 (P.E s))} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (by simp [hn])
    have hfin := finiteMultiplicity_ideal_local w hspan_ne
    have hdvd : K ∣ Ideal.span {(n : 𝓞 (P.E s))} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem)
    exact hfin.pow_dvd_iff_le_multiplicity.1 ((pow_multiplicity_dvd _ _).trans hdvd)
  have hC_alpha_mem_J :
      ((baseDenom P * (P.absDiscBase * P.q₁ s) : ℕ) : 𝓞 (P.E s)) ∈ J := by
    have hden_mem : ((baseDenom P : ℕ) : 𝓞 (P.E s)) ∈ (baseDenomIdeal P).map fL := by
      rw [← map_natCast fL]
      exact Ideal.mem_map_of_mem fL (Ideal.subset_span (Set.mem_singleton _))
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_mul hden_mem hcond_IEL
  have hC_alpha_ne : baseDenom P * (P.absDiscBase * P.q₁ s) ≠ 0 :=
    mul_ne_zero (baseDenom_pos P).ne' (mul_ne_zero P.absDiscBase_pos.ne' (NeZero.ne _))
  have hmem_alpha :
      (((baseDenom P * (P.absDiscBase * P.q₁ s) : ℕ) : 𝔸f (P.E s)) * α.val ∈ Ô (P.E s)) := by
    refine mem_Ô.2 fun w ↦ ?_
    rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, hv_nat _ hC_alpha_ne w, hv_α w, ← WithZero.exp_add,
      ← WithZero.exp_zero]
    have hle := hmult_le_of_mem hC_alpha_ne hC_alpha_mem_J w
    exact WithZero.exp_le_exp.2 (by omega)
  have hmult_star (K : Ideal (𝓞 (P.E s))) (hK : K ≠ ⊥) (w : FinPlace (P.E s)) :
      multiplicity w.asIdeal (starIdeal K) = multiplicity (star w).asIdeal K := by
    have hfin1 := finiteMultiplicity_ideal_local w (hstar_ne_bot K hK)
    have hfin2 := finiteMultiplicity_ideal_local (star w) hK
    have hdvd_iff (n : ℕ) : w.asIdeal ^ n ∣ starIdeal K ↔ (star w).asIdeal ^ n ∣ K := by
      simp only [Ideal.dvd_iff_le]
      have hmap_w : (w.asIdeal ^ n).map (starRingAut (R := 𝓞 (P.E s)) : 𝓞 (P.E s) →+* 𝓞 (P.E s)) =
          (star w).asIdeal ^ n := by
        rw [Ideal.map_pow]
        congr 1
        ext y
        change y ∈ starIdeal w.asIdeal ↔ y ∈ (star w).asIdeal
        rw [mem_starIdeal, mem_star_place]
      have hmap_sw : ((star w).asIdeal ^ n).map (starRingAut (R := 𝓞 (P.E s)) : 𝓞 (P.E s) →+* 𝓞 (P.E s)) =
          w.asIdeal ^ n := by
        rw [Ideal.map_pow]
        congr 1
        ext y
        change y ∈ starIdeal (star w).asIdeal ↔ y ∈ w.asIdeal
        rw [mem_starIdeal, mem_star_place, star_star]
      constructor
      · intro hle x hx
        have h1 : star x ∈ w.asIdeal ^ n := hle (mem_starIdeal.2 (by simpa using hx))
        have h2 : star (star x) ∈ (star w).asIdeal ^ n := by
          rw [← hmap_w]
          exact Ideal.mem_map_of_mem _ h1
        simpa using h2
      · intro hle x hx
        have h1 : star x ∈ (star w).asIdeal ^ n := hle (mem_starIdeal.1 hx)
        have h2 : star (star x) ∈ w.asIdeal ^ n := by
          rw [← hmap_sw]
          exact Ideal.mem_map_of_mem _ h1
        simpa using h2
    exact le_antisymm
      (hfin2.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).1 (pow_multiplicity_dvd _ _)))
      (hfin1.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).2 (pow_multiplicity_dvd _ _)))
  have hC_flip_mem :
      ((baseDenom P ^ 2 * Ideal.absNorm (Ideal.span {baseJInvInt P}) *
          (P.absDiscBase * P.q₁ s) : ℕ) : 𝓞 (P.E s)) ∈ I * starIdeal I_EL := by
    have hnorm_mem : ((Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℕ) : 𝓞 P.L) ∈
        Ideal.span {baseJInvInt P} := Ideal.absNorm_mem _
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hnorm_mem
    have hmul_mem : (((baseDenom P : ℕ) : 𝓞 P.L) ^ 2 *
        (Ideal.absNorm (Ideal.span {baseJInvInt P}) : 𝓞 P.L)) ∈
        baseNumIdeal P * starIdeal (baseNumIdeal P) * differentIdeal ℤ (𝓞 P.L) := by
      rw [← base_int_pol_eq P, Ideal.mem_span_singleton]
      exact ⟨q, by rw [hq]; ring⟩
    have hnum_mem : ((baseDenom P ^ 2 * Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℕ) : 𝓞 P.L) ∈
        baseNumIdeal P := by
      have h1 := Ideal.mul_le_left hmul_mem
      have h2 := Ideal.mul_le_left h1
      simpa [Nat.cast_mul, Nat.cast_pow] using h2
    have hI_mem : ((baseDenom P ^ 2 * Ideal.absNorm (Ideal.span {baseJInvInt P}) : ℕ) : 𝓞 (P.E s)) ∈ I := by
      rw [← map_natCast fL]
      exact Ideal.mem_map_of_mem fL hnum_mem
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_mul hI_mem hcond_starIEL
  have hjInv_ne : baseJInvInt P ≠ 0 := by
    intro h0
    have h0' : ((baseJInvInt P : 𝓞 P.L) : P.L) = 0 := by simp [h0]
    exact inv_ne_zero (base_spec P).1.ξ_ne_zero h0'
  have hN_baseJ_pos : 0 < Ideal.absNorm (Ideal.span {baseJInvInt P}) :=
    Nat.pos_of_ne_zero fun h0 ↦ hjInv_ne
      (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 h0))
  have hC_flip_ne :
      baseDenom P ^ 2 * Ideal.absNorm (Ideal.span {baseJInvInt P}) * (P.absDiscBase * P.q₁ s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (baseDenom_pos P).ne') hN_baseJ_pos.ne')
      (mul_ne_zero P.absDiscBase_pos.ne' (NeZero.ne _))
  have hmem_flip :
      (((baseDenom P ^ 2 * Ideal.absNorm (Ideal.span {baseJInvInt P}) *
          (P.absDiscBase * P.q₁ s) : ℕ) : 𝔸f (P.E s)) * (star α.val * α⁻¹.val) ∈ Ô (P.E s)) := by
    refine mem_Ô.2 fun w ↦ ?_
    have hv_inv : Valued.v (α⁻¹.val w) =
        WithZero.exp ((multiplicity w.asIdeal I : ℤ) - (multiplicity w.asIdeal J : ℤ)) := by
      have hmul : Valued.v (α.val w) * Valued.v (α⁻¹.val w) = 1 := by
        rw [← map_mul, ← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          show (1 : 𝔸f (P.E s)) w = 1 from rfl, map_one]
      rw [hv_α w] at hmul
      have hinv : WithZero.exp ((multiplicity w.asIdeal J : ℤ) - (multiplicity w.asIdeal I : ℤ)) *
          WithZero.exp ((multiplicity w.asIdeal I : ℤ) - (multiplicity w.asIdeal J : ℤ)) = 1 := by
        rw [← WithZero.exp_add]; simp
      exact mul_left_cancel₀ WithZero.exp_ne_zero (hmul.trans hinv.symm)
    have hv_star : Valued.v ((star α.val) w) =
        WithZero.exp ((multiplicity (star w).asIdeal J : ℤ) - (multiplicity (star w).asIdeal I : ℤ)) := by
      rw [show Valued.v ((star α.val) w) = Valued.v (α.val (star w)) by simp, hv_α (star w)]
    have hprime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
    have hden_map_ne : (baseDenomIdeal P).map fL ≠ ⊥ := by
      intro hbot
      exact baseDenomIdeal_ne_bot P ((Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 P.L) (𝓞 (P.E s)))).1 hbot)
    have hsI_EL_ne : starIdeal I_EL ≠ ⊥ := hstar_ne_bot I_EL hI_EL_ne
    have hmult_J : multiplicity w.asIdeal J =
        multiplicity w.asIdeal ((baseDenomIdeal P).map fL) + multiplicity w.asIdeal I_EL := by
      dsimp only [J]
      exact multiplicity_mul hprime (finiteMultiplicity_ideal_local w (mul_ne_zero hden_map_ne hI_EL_ne))
    have hmult_sJ : multiplicity (star w).asIdeal J =
        multiplicity w.asIdeal ((baseDenomIdeal P).map fL) + multiplicity w.asIdeal (starIdeal I_EL) := by
      rw [← hmult_star J hJ_ne w]
      dsimp only [J]
      rw [starIdeal_mul, starIdeal_map_L_to_E, hsden]
      exact multiplicity_mul hprime (finiteMultiplicity_ideal_local w (mul_ne_zero hden_map_ne hsI_EL_ne))
    have hmult_le_flip := hmult_le_of_mem hC_flip_ne hC_flip_mem w
    rw [multiplicity_mul hprime (finiteMultiplicity_ideal_local w (mul_ne_zero hI_ne hsI_EL_ne))] at hmult_le_flip
    rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, map_mul,
      hv_nat _ hC_flip_ne w, hv_star, hv_inv, ← WithZero.exp_add, ← WithZero.exp_add,
      ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.2 (by omega)
  exact ⟨α, hmem_alpha, hmem_flip, hα, I_EL, hI_EL_ne, hI_EL_eq.symm, hv_α⟩

lemma exists_selfDual_alpha_for_E (P : Parameters) (s : ℕ) :
    ∃ α : (𝔸f (P.E s))ˣ, ∀ w : FinPlace (P.E s),
      Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.L (P.E s) (baseJ P)) *
          α.val * star α.val) w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) :=
  let ⟨α, _, _, hα, _⟩ := exists_selfDual_alpha_for_E_with_val P s
  ⟨α, hα⟩

private lemma norm_zetaN_sub_one_eq_one (P : Parameters) (s : ℕ) :
    Algebra.norm ℚ (P.zetaN s - 1) = 1 := by
  let n : ℕ := P.q₁ s
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  have hn_gt : 2 < n := by
    have hq₀ := Nat.le_of_dvd P.q₀_pos P.dvd_q₀
    have htd : 1 ≤ towerDeg s := NeZero.one_le
    dsimp only [n, Parameters.q₁]
    nlinarith
  have hn_not_pow : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ n := by
    intro p hp k hpk
    have h2_dvd : 2 ∣ p ^ k := hpk ▸ show 2 ∣ n from P.two_dvd_q₀.trans (dvd_mul_right _ _)
    have h3_dvd : 3 ∣ p ^ k := hpk ▸ show 3 ∣ n from P.three_dvd_q₀.trans (dvd_mul_right _ _)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd) |>.symm
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_dvd) |>.symm
    omega
  let zK : K := IsCyclotomicExtension.zeta n ℚ K
  have hzK : IsPrimitiveRoot zK n := IsCyclotomicExtension.zeta_spec n ℚ K
  have hnormZ : Algebra.norm ℤ (hzK.toInteger - 1) = 1 := by
    convert hzK.norm_toInteger_sub_one_eq_one hn_gt hn_not_pow
  have hnormQ : Algebra.norm ℚ (zK - 1) = 1 := by
    have h1 := Algebra.coe_norm_int (hzK.toInteger - 1)
    change ((Algebra.norm ℤ (hzK.toInteger - 1) : ℤ) : ℚ) =
      Algebra.norm ℚ (((hzK.toInteger : 𝓞 K) : K) - 1) at h1
    rw [hnormZ, Int.cast_one, hzK.coe_toInteger] at h1
    exact h1.symm
  let emb : K →ₐ[ℚ] P.N s :=
    (hzK.embeddingsEquivPrimitiveRoots (P.N s)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm
      ⟨P.zetaN s, (mem_primitiveRoots (NeZero.pos n)).2 (P.isPrimitiveRoot_zetaN s)⟩
  have hemb_z : emb zK = P.zetaN s := congrArg Subtype.val
    ((hzK.embeddingsEquivPrimitiveRoots (P.N s)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).apply_symm_apply
      ⟨P.zetaN s, (mem_primitiveRoots (NeZero.pos n)).2 (P.isPrimitiveRoot_zetaN s)⟩)
  have hemb_sub : P.zetaN s - 1 = emb (zK - 1) := by rw [map_sub, map_one, hemb_z]
  rw [hemb_sub]
  let _ : Algebra K (P.N s) := emb.toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K (P.N s) := IsScalarTower.of_algebraMap_eq' emb.comp_algebraMap.symm
  change Algebra.norm ℚ (algebraMap K (P.N s) (zK - 1)) = 1
  rw [← Algebra.norm_norm (R := ℚ) (S := K), Algebra.norm_algebraMap, map_pow, hnormQ, one_pow]

private lemma norm_zetaN_four_root_eq_one (P : Parameters) (s : ℕ) :
    let m := P.q₁ s / 4
    Algebra.norm ℚ (P.zetaN s ^ m) = 1 := by
  intro m
  have hm4 : 4 * m = P.q₁ s := Nat.mul_div_cancel' (P.four_dvd_q₀.trans (dvd_mul_right _ _))
  have h4 : IsPrimitiveRoot (P.zetaN s ^ m) 4 :=
    (P.isPrimitiveRoot_zetaN s).pow (NeZero.pos _) (by omega)
  have hsq : (P.zetaN s ^ m) ^ 2 = -1 := by
    have h2 : IsPrimitiveRoot ((P.zetaN s ^ m) ^ 2) 2 := h4.pow (by norm_num) (by norm_num)
    exact h2.eq_neg_one_of_two_right
  apply (algebraMap ℚ ℂ).injective
  rw [map_one, Algebra.norm_eq_prod_embeddings ℚ ℂ (P.zetaN s ^ m)]
  let eHom : (P.N s →ₐ[ℚ] ℂ) ≃ (P.N s →+* ℂ) :=
    { toFun := AlgHom.toRingHom
      invFun := RingHom.toRatAlgHom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.prod_equiv eHom (fun σ ↦ σ (P.zetaN s ^ m)) (fun ψ ↦ ψ (P.zetaN s ^ m)) fun _ ↦ rfl]
  refine Finset.prod_involution (fun ψ _ ↦ ComplexEmbedding.conjugate ψ) ?_ ?_ ?_ ?_
  · intro ψ _
    have hnorm : ‖ψ (P.zetaN s ^ m)‖ = 1 :=
      (h4.map_of_injective ψ.injective).norm'_eq_one (by norm_num)
    change ψ (P.zetaN s ^ m) * star (ψ (P.zetaN s ^ m)) = 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  · intro ψ _ _ heq
    have h1 : ψ (P.zetaN s ^ m) = star (ψ (P.zetaN s ^ m)) :=
      (RingHom.congr_fun heq (P.zetaN s ^ m)).symm
    have hnorm : ‖ψ (P.zetaN s ^ m)‖ = 1 :=
      (h4.map_of_injective ψ.injective).norm'_eq_one (by norm_num)
    have h_sq_pos : ψ (P.zetaN s ^ m) ^ 2 = 1 := by
      calc ψ (P.zetaN s ^ m) ^ 2 = ψ (P.zetaN s ^ m) * ψ (P.zetaN s ^ m) := sq _
        _ = ψ (P.zetaN s ^ m) * star (ψ (P.zetaN s ^ m)) := congrArg (_ * ·) h1
        _ = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
            Complex.ofReal_one]
    have h_sq_neg : ψ (P.zetaN s ^ m) ^ 2 = -1 := by
      rw [← map_pow, hsq, map_neg, map_one]
    rw [h_sq_neg] at h_sq_pos
    norm_num at h_sq_pos
  · intro ψ _; exact Finset.mem_univ _
  · intro ψ _; ext x; exact star_star _

lemma nonempty_splittingChar_E (P : Parameters) (s : ℕ) :
    Nonempty (SplittingChar (P.E s)) := by
  refine New.nonempty_splittingChar fun y hy ↦ ?_
  obtain ⟨k, -, hk⟩ := P.exists_zeta_pow_eq hy
  let m : ℕ := P.q₁ s / 4
  have hm4 : 4 * m = P.q₁ s := Nat.mul_div_cancel' (P.four_dvd_q₀.trans (dvd_mul_right _ _))
  let etaN : P.N s := P.zetaN s ^ m * (P.zetaN s - 1)
  have hzN_int : IsIntegral ℤ (P.zetaN s) :=
    (P.isPrimitiveRoot_zetaN s).isIntegral (NeZero.pos _)
  have hetaN_int : IsIntegral ℤ etaN := (hzN_int.pow m).mul (hzN_int.sub isIntegral_one)
  have hnorm_etaN : Algebra.norm ℚ etaN = 1 := by
    change Algebra.norm ℚ (P.zetaN s ^ m * (P.zetaN s - 1)) = 1
    rw [map_mul, norm_zetaN_four_root_eq_one, norm_zetaN_sub_one_eq_one, one_mul]
  let etaN_O : 𝓞 (P.N s) := ⟨etaN, hetaN_int⟩
  have hetaN_unit : IsUnit etaN_O :=
    NumberField.isUnit_iff_norm.2 (by
      rw [NumberField.RingOfIntegers.coe_norm]
      change |Algebra.norm ℚ etaN| = 1
      simp [hnorm_etaN])
  let eta : (𝓞 (P.E s))ˣ :=
    hetaN_unit.unit.map (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))).toMonoidHom
  refine ⟨eta ^ k, ?_, ?_⟩
  · have hcoe : ((eta : 𝓞 (P.E s)) : P.E s) = algebraMap (P.N s) (P.E s) etaN := rfl
    have hprod_eq :
        ∏ v : InfinitePlace (P.E s), New.Φ v ((eta : 𝓞 (P.E s)) : P.E s) =
          ∏ ψ : P.N s →+* ℂ, ψ etaN := by
      rw [hcoe]
      exact Fintype.prod_equiv (P.placeEquivEmbN s) _ _ fun _ ↦ rfl
    have hnormC : ∏ ψ : P.N s →+* ℂ, ψ etaN = 1 := by
      let eHom : (P.N s →ₐ[ℚ] ℂ) ≃ (P.N s →+* ℂ) :=
        { toFun := AlgHom.toRingHom
          invFun := RingHom.toRatAlgHom
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.prod_equiv eHom (fun σ ↦ σ etaN) (fun ψ ↦ ψ etaN) fun _ ↦ rfl,
        ← Algebra.norm_eq_prod_embeddings ℚ ℂ etaN, hnorm_etaN, map_one]
    rw [Units.val_pow_eq_pow_val, map_pow,
      Finset.prod_congr rfl fun v _ ↦ map_pow (New.Φ v) _ _, Finset.prod_pow, hprod_eq, hnormC,
      one_pow]
  · have hi_sq : P.ζ s ^ m * P.ζ s ^ m = -1 := by
      rw [← pow_add]
      have h4 : IsPrimitiveRoot (P.ζ s ^ m) 4 :=
        (P.isPrimitiveRoot_zeta s).pow (NeZero.pos _) (by omega)
      have h2 : IsPrimitiveRoot ((P.ζ s ^ m) ^ 2) 2 := h4.pow (by norm_num) (by norm_num)
      simpa [sq, pow_add] using h2.eq_neg_one_of_two_right
    have hi_star : star (P.ζ s ^ m) = -(P.ζ s ^ m) := by
      rw [star_pow, P.star_zeta, inv_pow]
      exact inv_eq_of_mul_eq_one_right (by linear_combination -hi_sq)
    have hcoe_eta : ((eta : 𝓞 (P.E s)) : P.E s) = P.ζ s ^ m * (P.ζ s - 1) := by
      change algebraMap (P.N s) (P.E s) (P.zetaN s ^ m * (P.zetaN s - 1)) = _
      simp [Parameters.ζ]
    have hη_star : P.ζ s * star ((eta : 𝓞 (P.E s)) : P.E s) = ((eta : 𝓞 (P.E s)) : P.E s) := by
      rw [hcoe_eta, star_mul', hi_star, star_sub, star_one, P.star_zeta]
      linear_combination -P.ζ s ^ m * mul_inv_cancel₀
        ((P.isPrimitiveRoot_zeta s).ne_zero (NeZero.ne _))
    rw [← hk, Units.val_pow_eq_pow_val, map_pow, star_pow, ← mul_pow, hη_star]

@[expose] def splittingCharDatum_E (P : Parameters) (s : ℕ) :
    SplittingCharDatum (P.E s) (CMTypeDatum.ofClass (P.E s)) :=
  let _ : SplittingChar (P.E s) := (nonempty_splittingChar_E P s).some
  { υ := (SplittingChar.υ (E := P.E s)).val
    υ_principal := (SplittingChar.υ (E := P.E s)).property
    υ_unit := SplittingChar.υ_unit
    υ_star := SplittingChar.υ_star
    υ_inert := fun w hw ↦ New.Cohomology.upsilon_atUniformizer_eq_neg_one w hw }

/-- Unconditional `WeilData (P.E s)` instance via `TowerDatum.buildWeilDatum`. -/
instance instWeilDataE (P : Parameters) (s : ℕ) : WeilData (P.E s) :=
  let S := splittingCharDatum_E P s
  let α := (exists_selfDual_alpha_for_E_with_val P s).choose
  let hα := (exists_selfDual_alpha_for_E_with_val P s).choose_spec.2.2.1
  let c₀ : 𝓞 P.L := ⟨(1 - (baseJ P)⁻¹) / 2, (base_spec P).2.2⟩
  have hc₀ : c₀ + star c₀ = 1 := by
    apply Subtype.ext
    change (c₀ : P.L) + ((star c₀ : 𝓞 P.L) : P.L) = 1
    rw [New.coe_star_ringOfIntegers]
    have hj_star : star (baseJ P) = -(baseJ P) := (base_spec P).1.star_ξ
    change (1 - (baseJ P)⁻¹) / 2 + star ((1 - (baseJ P)⁻¹) / 2) = 1
    rw [star_div₀, star_sub, star_one, star_inv₀, hj_star, star_ofNat, inv_neg]
    ring
  let W : WeilDatum (P.E s) (CMTypeDatum.ofClass (P.E s)) :=
    (toTowerDatum P s).buildWeilDatum S α hα c₀ hc₀
  W.toWeilData

lemma v_weilData_j_mul_alpha_mul_star {P : Parameters} {s : ℕ} (w : FinPlace (P.E s)) :
    Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j (E := P.E s)) *
        (WeilData.α (E := P.E s)).val * star (WeilData.α (E := P.E s)).val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) :=
  WeilData.self_dual w

lemma weilData_j_eq (P : Parameters) (s : ℕ) :
    WeilData.j (E := P.E s) = algebraMap P.L (P.E s) (baseJ P) := rfl

lemma weilData_alpha_clear_mem_Ô (P : Parameters) (s : ℕ) :
    (((baseDenom P * (P.absDiscBase * P.q₁ s) : ℕ) : 𝔸f (P.E s)) *
      (WeilData.α (E := P.E s)).val) ∈ Ô (P.E s) :=
  (exists_selfDual_alpha_for_E_with_val P s).choose_spec.1

lemma weilData_alpha_flip_clear_mem_Ô (P : Parameters) (s : ℕ) :
    (((baseDenom P ^ 2 * Ideal.absNorm (Ideal.span {baseJInvInt P}) *
        (P.absDiscBase * P.q₁ s) : ℕ) : 𝔸f (P.E s)) *
      (star (WeilData.α (E := P.E s)).val * (WeilData.α (E := P.E s))⁻¹.val)) ∈ Ô (P.E s) :=
  (exists_selfDual_alpha_for_E_with_val P s).choose_spec.2.1

lemma exists_half_differentIdeal_val_weilData_alpha (P : Parameters) (s : ℕ) :
    ∃ I_EL : Ideal (𝓞 (P.E s)), I_EL ≠ ⊥ ∧
      I_EL * starIdeal I_EL = differentIdeal (𝓞 P.L) (𝓞 (P.E s)) ∧
      ∀ w : FinPlace (P.E s),
        Valued.v ((WeilData.α (E := P.E s)).val w) =
          WithZero.exp
            ((multiplicity w.asIdeal
                ((baseDenomIdeal P).map (algebraMap (𝓞 P.L) (𝓞 (P.E s))) * I_EL) : ℤ) -
             (multiplicity w.asIdeal
                ((baseNumIdeal P).map (algebraMap (𝓞 P.L) (𝓞 (P.E s)))) : ℤ)) :=
  (exists_selfDual_alpha_for_E_with_val P s).choose_spec.2.2.2

end WeilDataE

/-! ## Complete splitting in `P.E s` from `SplitsCompletelyIn p P.Mtilde` and `p ≡ 1 [MOD q₁ s]` -/

section SplittingInE

private def L₀ToMtilde (P : Parameters) : P.L₀ →ₐ[ℚ] P.Mtilde :=
  let embL₀ : P.L₀ →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  { toFun := fun x ↦ ⟨embL₀ x, by
      change embL₀ x ∈ IntermediateField.normalClosure ℚ P.L₀ (AlgebraicClosure ℚ)
      exact (le_iSup (fun f : P.L₀ →ₐ[ℚ] AlgebraicClosure ℚ ↦ f.fieldRange) embL₀) ⟨x, rfl⟩⟩
    map_one' := Subtype.ext (map_one embL₀)
    map_mul' _ _ := Subtype.ext (map_mul embL₀ _ _)
    map_zero' := Subtype.ext (_root_.map_zero embL₀)
    map_add' _ _ := Subtype.ext (map_add embL₀ _ _)
    commutes' r := Subtype.ext (embL₀.commutes r) }

/-- If `p` splits completely in `P.Mtilde = (L · M')^gal` and `p ≡ 1 [MOD P.q₁ s]`, then `p`
splits completely in `P.E s = L₀(ζ_{q₁})`. -/
lemma isSplitCompletelyAt_of_splitsCompletelyIn_Mtilde (P : Parameters) (s : ℕ) {p : ℕ}
    [hp : Fact p.Prime] (hsp : SplitsCompletelyIn p P.Mtilde) (hmod : p ≡ 1 [MOD P.q₁ s]) :
    IsSplitCompletelyAt (P.E s) p := by
  have hspL₀ : SplitsCompletelyIn p P.L₀ := by
    let _ : Algebra P.L₀ P.Mtilde := (L₀ToMtilde P).toRingHom.toAlgebra
    exact SplitsCompletelyIn.of_algebra hp.out hsp
  have h_cop : p.Coprime (P.q₁ s) := by
    have hdvd : P.q₁ s ∣ p - 1 := (Nat.modEq_iff_dvd' hp.out.one_le).1 hmod.symm
    have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    refine hp.out.coprime_iff_not_dvd.2 fun hdp ↦ ?_
    have h1 := dvd_trans hdp hdvd
    have hle := Nat.le_of_dvd hpos h1
    omega
  intro w hw
  let Q₀ : Ideal (𝓞 P.L₀) := w.asIdeal.comap (algebraMap (𝓞 P.L₀) (𝓞 (P.E s)))
  have hQ₀_ne : Q₀ ≠ ⊥ := by
    intro hbot
    have hmem : (p : 𝓞 P.L₀) ∈ Q₀ := by simpa [Q₀] using hw
    rw [hbot, Ideal.mem_bot] at hmem
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hmem)
  have hQ₀_max : Q₀.IsMaximal := (Ideal.IsPrime.comap _).isMaximal hQ₀_ne
  have hpZ_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.2 (show (p : ℤ).natAbs.Prime from hp.out)).irreducible
  have hQ₀_overZ : Q₀.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    have hle : Ideal.span {(p : ℤ)} ≤ Q₀.comap (algebraMap ℤ (𝓞 P.L₀)) :=
      (Ideal.span_singleton_le_iff_mem _).2 (by simpa [Q₀] using hw)
    exact hpZ_max.eq_of_le (hQ₀_max.isPrime.comap _).ne_top hle
  have _ : w.asIdeal.LiesOver Q₀ := ⟨rfl⟩
  have hQ₀_mem : Q₀ ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 P.L₀) :=
    ⟨hQ₀_max.isPrime, hQ₀_overZ⟩
  obtain ⟨heQ₀, hfQ₀⟩ := hspL₀ Q₀ hQ₀_mem
  let z : 𝓞 (P.E s) := (P.isPrimitiveRoot_zeta s).toInteger
  have hz : IsPrimitiveRoot z (P.q₁ s) := (P.isPrimitiveRoot_zeta s).toInteger_isPrimitiveRoot
  have hgen : P.L₀[(z : P.E s)] = ⊤ := P.adjoin_L₀_zeta_eq_top s
  have hcond := conductor_mul_differentIdeal (𝓞 P.L₀) P.L₀ (P.E s) z hgen
  have hmin_dvd : minpoly (𝓞 P.L₀) z ∣ cyclotomic (P.q₁ s) (𝓞 P.L₀) := by
    refine minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 P.L₀) z) ?_
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hz.isRoot_cyclotomic NeZero.one_le
  obtain ⟨Q, hQ⟩ := hmin_dvd
  have hderiv_dvd : aeval z (minpoly (𝓞 P.L₀) z).derivative ∣
      (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z := by
    have h1' := congrArg (aeval z) (congrArg Polynomial.derivative hQ)
    simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1'
    rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic] at h1'
    exact ⟨aeval z Q, h1'⟩
  have hcycl_dvd : (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣
      (P.q₁ s : 𝓞 (P.E s)) := by
    set f : (𝓞 (P.E s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E s))
    have hroot : f.eval z = 0 := hz.isRoot_cyclotomic NeZero.one_le
    obtain ⟨R, hR⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
    refine ⟨R.eval z * z, ?_⟩
    calc (P.q₁ s : 𝓞 (P.E s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.E s))[X]).derivative.eval z * z := by
          simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, NeZero.ne]
      _ = f.derivative.eval z * (R.eval z * z) := by simp [hR, hroot, mul_assoc]
  have hq₁_mem_cond_diff :
      (P.q₁ s : 𝓞 (P.E s)) ∈ conductor (𝓞 P.L₀) z * differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)) := by
    rw [hcond]
    exact Ideal.mem_span_singleton.2 (hderiv_dvd.trans hcycl_dvd)
  have hq₁_notMem_w : (P.q₁ s : 𝓞 (P.E s)) ∉ w.asIdeal := by
    intro hq1
    have hc : IsCoprime (p : ℤ) (P.q₁ s : ℤ) := Nat.isCoprime_iff_coprime.2 h_cop
    obtain ⟨a, b, hab⟩ := hc
    have h1 : (1 : 𝓞 (P.E s)) = (a : 𝓞 (P.E s)) * (p : 𝓞 (P.E s)) +
        (b : 𝓞 (P.E s)) * (P.q₁ s : 𝓞 (P.E s)) := by
      exact_mod_cast hab.symm
    have hmem1 : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by
      rw [h1]
      exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hq1)
    exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal hmem1 isUnit_one)
  have he_wQ₀ : w.asIdeal.ramificationIdx (𝓞 P.L₀) = 1 := by
    have he_pos := Ideal.ramificationIdx_pos (𝓞 P.L₀) w.asIdeal
    by_contra hne
    have hge2 : 2 ≤ w.asIdeal.ramificationIdx (𝓞 P.L₀) := by omega
    have hmap_ne : Q₀.map (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))) ≠ ⊥ := by
      intro hbot
      have : (p : 𝓞 (P.E s)) ∈ (⊥ : Ideal (𝓞 (P.E s))) := by
        rw [← hbot]
        simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 P.L₀) (𝓞 (P.E s)))
          (show (p : 𝓞 P.L₀) ∈ Q₀ by simpa [Q₀] using hw)
      exact hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 this))
    have hge2' : 2 ≤ Ideal.ramificationIdx' Q₀ w.asIdeal := by
      rwa [Ideal.ramificationIdx'_eq_ramificationIdx' Q₀ w.asIdeal hmap_ne]
    have hle_sq : Q₀.map (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))) ≤ w.asIdeal ^ 2 :=
      Ideal.le_pow_of_le_ramificationIdx' hge2'
    have hdvd_diff : w.asIdeal ∣ differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)) := by
      have _ : Q₀.IsMaximal := hQ₀_max
      have _ : Algebra.IsSeparable (FractionRing (𝓞 P.L₀)) (FractionRing (𝓞 (P.E s))) :=
        inferInstance
      simpa using pow_sub_one_dvd_differentIdeal (𝓞 P.L₀) w.asIdeal 2 hQ₀_ne
        (Ideal.dvd_iff_le.2 hle_sq)
    have hq₁_diff : (P.q₁ s : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)) :=
      Ideal.mul_le_right hq₁_mem_cond_diff
    exact hq₁_notMem_w (Ideal.le_of_dvd hdvd_diff hq₁_diff)
  have he_wZ : w.asIdeal.ramificationIdx ℤ = 1 := by
    have hmul := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 P.L₀) (T := 𝓞 (P.E s)) Q₀ w.asIdeal
    rw [hmul, he_wQ₀, heQ₀, mul_one]
  have hp_not_sq : (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := by
    intro hp2
    have hmap_ne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 (P.E s))) ≠ ⊥ := by
      intro hbot
      have : (p : 𝓞 (P.E s)) ∈ (⊥ : Ideal (𝓞 (P.E s))) := by
        rw [← hbot]
        simpa using Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 (P.E s)))
          (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
      exact hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 this))
    have _ : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
      have hle : Ideal.span {(p : ℤ)} ≤ w.asIdeal.comap (algebraMap ℤ (𝓞 (P.E s))) :=
        (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hw)
      exact hpZ_max.eq_of_le (w.isPrime.comap _).ne_top hle⟩
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (Ideal.span {(p : ℤ)}) w.asIdeal hmap_ne] at he_wZ
    have hfin : FiniteMultiplicity w.asIdeal
        ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 (P.E s)))) :=
      FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime) hmap_ne
    have hle2 : 2 ≤ multiplicity w.asIdeal
        ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 (P.E s)))) :=
      hfin.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 (by
        rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
        simpa using hp2))
    omega
  -- Now prove `w.q = p` via `K_w := 𝓞 (P.E s) ⧸ w.asIdeal`.
  have hq₁_cond : (P.q₁ s : 𝓞 (P.E s)) ∈ _root_.conductor (𝓞 P.L₀) z :=
    Ideal.mul_le_left hq₁_mem_cond_diff
  let K_w := 𝓞 (P.E s) ⧸ w.asIdeal
  have _ : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field K_w := Ideal.Quotient.field w.asIdeal
  have _ : Finite K_w := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  let _ : Fintype K_w := Fintype.ofFinite K_w
  let _ : DecidableEq K_w := Classical.decEq K_w
  let π : 𝓞 (P.E s) →+* K_w := Ideal.Quotient.mk w.asIdeal
  have _ : CharP K_w p := CharP.mk fun n ↦ by
    have hp0 : (p : K_w) = 0 := by
      change π (p : 𝓞 (P.E s)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.2 hw
    constructor
    · intro hn0
      by_contra hndvd
      obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 (hp.out.coprime_iff_not_dvd.2 hndvd)
      have h1 : (1 : K_w) = (a : K_w) * (p : K_w) + (b : K_w) * (n : K_w) := by
        simpa using congrArg (Int.castRingHom K_w) hab.symm
      rw [hp0, hn0, mul_zero, mul_zero, add_zero] at h1
      exact one_ne_zero h1
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, hp0, zero_mul]
  let π₀ : 𝓞 P.L₀ →+* 𝓞 P.L₀ ⧸ Q₀ := Ideal.Quotient.mk Q₀
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := hpZ_max
  have _ : Q₀.IsMaximal := hQ₀_max
  have _ : Q₀.LiesOver (Ideal.span {(p : ℤ)}) := hQ₀_overZ
  let _ : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field _
  let _ : Field (𝓞 P.L₀ ⧸ Q₀) := Ideal.Quotient.field Q₀
  have _ : Finite (𝓞 P.L₀ ⧸ Q₀) := Ideal.finiteQuotientOfFreeOfNeBot Q₀ hQ₀_ne
  let _ : Fintype (𝓞 P.L₀ ⧸ Q₀) := Fintype.ofFinite _
  have hcard_Q₀ : Fintype.card (𝓞 P.L₀ ⧸ Q₀) = p := by
    have hfin : Module.finrank (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 P.L₀ ⧸ Q₀) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(p : ℤ)}) Q₀, hfQ₀]
    have h_eqv : (ℤ ⧸ Ideal.span {(p : ℤ)}) ≃ₗ[ℤ ⧸ Ideal.span {(p : ℤ)}] (𝓞 P.L₀ ⧸ Q₀) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [hfin])
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr h_eqv.toEquiv,
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card]
  have hbase_pow : ∀ a : 𝓞 P.L₀, (π (algebraMap (𝓞 P.L₀) (𝓞 (P.E s)) a)) ^ p =
      π (algebraMap (𝓞 P.L₀) (𝓞 (P.E s)) a) := by
    intro a
    let ι₀ : (𝓞 P.L₀ ⧸ Q₀) →+* K_w :=
      Ideal.Quotient.lift Q₀ (π.comp (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))))
        fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.2 hb
    have hpow_Q₀ : (π₀ a) ^ p = π₀ a := by
      simpa [hcard_Q₀] using FiniteField.pow_card (π₀ a)
    have h1 := congrArg ι₀ hpow_Q₀
    simpa only [map_pow, ι₀, π₀, Ideal.Quotient.lift_mk, RingHom.comp_apply] using h1
  have hz_pow : (π z) ^ p = π z := by
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hp.out.one_le).1 hmod.symm
    have hp_one : 1 ≤ p := hp.out.one_le
    have hp_eq : p = (P.q₁ s * m) + 1 := by omega
    have hzq : (π z) ^ P.q₁ s = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    rw [hp_eq, pow_succ, pow_mul, hzq, one_pow, one_mul]
  have hadj_pow : ∀ u ∈ Algebra.adjoin (𝓞 P.L₀) ({z} : Set (𝓞 (P.E s))), (π u) ^ p = π u := by
    intro u hu
    refine Algebra.adjoin_induction (p := fun y _ ↦ (π y) ^ p = π y) ?_ ?_ ?_ ?_ hu
    · intro b hb
      rw [Set.mem_singleton_iff.1 hb]
      exact hz_pow
    · intro a
      exact hbase_pow a
    · intro x y _ _ hx hy
      rw [map_add, add_pow_char, hx, hy]
    · intro x y _ _ hx hy
      rw [map_mul, mul_pow, hx, hy]
  have hall_pow : ∀ y : K_w, y ^ p = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hq1_mul : (P.q₁ s : 𝓞 (P.E s)) * x ∈ Algebra.adjoin (𝓞 P.L₀) ({z} : Set (𝓞 (P.E s))) :=
      (_root_.mem_conductor_iff.1 hq₁_cond) x
    have hpow_mul := hadj_pow _ hq1_mul
    have hq1_pow : (π (P.q₁ s : 𝓞 (P.E s))) ^ p = π (P.q₁ s : 𝓞 (P.E s)) := by
      have : (P.q₁ s : 𝓞 (P.E s)) = algebraMap (𝓞 P.L₀) (𝓞 (P.E s)) (P.q₁ s : 𝓞 P.L₀) := by simp
      rw [this]
      exact hbase_pow _
    have hq1_ne : π (P.q₁ s : 𝓞 (P.E s)) ≠ 0 := by
      intro h0
      exact hq₁_notMem_w (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    rw [map_mul, mul_pow, hq1_pow] at hpow_mul
    exact mul_left_cancel₀ hq1_ne (by simpa [map_mul] using hpow_mul)
  let poly : K_w[X] := X ^ p - X
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : K_w[X] ↦ f.coeff p) h0
    simp only [poly, coeff_sub, coeff_X_pow, coeff_X, coeff_zero, ↓reduceIte] at hc
    have hp_ne1 : (1 : ℕ) ≠ p := hp.out.ne_one.symm
    simp [hp_ne1] at hc
  have hpoly_deg : poly.natDegree ≤ p := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_X_pow_le p
    · exact natDegree_X_le.trans hp.out.one_le
  have hsub_roots : (Finset.univ : Finset K_w) ⊆ poly.roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot, eval_sub, eval_pow, eval_X, hall_pow,
      sub_self]
  have hcard_le : Fintype.card K_w ≤ p := by
    calc Fintype.card K_w ≤ poly.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
      _ ≤ p := hpoly_deg
  have hcard_ge : p ≤ Fintype.card K_w := by
    obtain ⟨q, n, hn_pos, hq_mem, hq_prime, hq_eq⟩ :=
      Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
    have hq_eq_p : q = p := by
      have hq0 : (q : K_w) = 0 := by
        change π (q : 𝓞 (P.E s)) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.2 hq_mem
      exact ((Nat.prime_dvd_prime_iff_eq hp.out hq_prime).1
        ((CharP.cast_eq_zero_iff K_w p q).1 hq0)).symm
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, hq_eq, hq_eq_p]
    exact Nat.le_self_pow hn_pos.ne' p
  have hcard_eq : w.q = p := by
    rw [FinPlace.q, Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    exact le_antisymm hcard_le hcard_ge
  exact ⟨hcard_eq, hp_not_sq⟩

end SplittingInE

end New.Tower

end
end

@[expose] public section

noncomputable section

/-! ## Bridge `New.Tower.Data` to `UpperBound` level, twists, and chosen-place characters -/

namespace New.Tower.Data

open NumberField Set Nat Parameters WeilData AutChar

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) {i : Fin 2} {w : FinPlace D.E}

/-- The prime-level norm `M = D.levelPrime 0 * D.levelPrime 1` as a nonzero integer of `𝓞 D.E` via
`D.piM`. -/
def piM : 𝓞 D.E := star (algebraMap (𝓞 P.L) (𝓞 D.E) D.piMBar)

lemma piMBar_ne_zero : D.piMBar ≠ 0 := by
  intro h0
  have h : ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : 𝓞 P.L) = 0 := by
    have h1 := D.piMBar_mul_star
    rw [h0, zero_mul] at h1
    simpa [Nat.cast_mul] using h1.symm
  have hpos : (0 : ℕ) < D.levelPrime 0 * D.levelPrime 1 :=
    Nat.mul_pos (D.levelPrime_prime 0).pos (D.levelPrime_prime 1).pos
  exact Nat.cast_ne_zero.2 hpos.ne' h

lemma piM_mul_star : D.piM * star D.piM = D.M := by
  have h_conj : algebraMap (𝓞 P.L) (𝓞 D.E) (star D.piMBar) = D.piM :=
    NumberField.RingOfIntegers.ext (New.map_star_CM (algebraMap P.L D.E) (D.piMBar : P.L))
  rw [piM, star_star, ← piM, ← h_conj, ← map_mul, mul_comm, D.piMBar_mul_star]
  simp [Data.M]

@[simp]
lemma piM_ne_zero : D.piM ≠ 0 := by
  intro h0
  have h1 := D.piM_mul_star
  rw [h0, zero_mul] at h1
  exact NeZero.ne D.M (Nat.cast_eq_zero.1 h1.symm)

lemma exists_piM_mul_star_eq_levelPrime_mul_coprime {i : Fin 2} : ∃ c : ℕ,
    D.piM * star D.piM = D.levelPrime i * c ∧ (D.levelPrime i).Coprime c := by
  have h_ne : i ≠ i.rev := by fin_cases i <;> decide
  have h_coprime : (D.levelPrime i).Coprime (D.levelPrime i.rev) :=
    (Nat.coprime_primes (D.levelPrime_prime i) (D.levelPrime_prime i.rev)).2
      (D.levelPrime_injective.ne h_ne)
  have h_prod : D.M = D.levelPrime i * D.levelPrime i.rev := by
    fin_cases i <;> simp [Data.M, mul_comm]
  exact ⟨D.levelPrime i.rev, by rw [D.piM_mul_star, h_prod, Nat.cast_mul], h_coprime⟩

/-- Canonical `ChosenDatum P.F P.L D.E` attached to `D : Data P`. -/
def toChosenDatum : ChosenDatum P.F P.L D.E where
  toTowerDatum := toTowerDatum P D.towerExp
  levelPrime := D.levelPrime
  levelPrime_prime := D.levelPrime_prime
  levelPrime_ne h := absurd (D.levelPrime_injective h) (by decide)
  levelPrime_splits i :=
    isSplitCompletelyAt_of_splitsCompletelyIn_Mtilde P D.towerExp (D.levelPrime_splits i)
      (D.levelPrime_modEq_one i)
  piMBar := D.piMBar
  piMBar_mul_star := by simpa using D.piMBar_mul_star
  q₂ := P.q₂ D.towerExp
  q₂_pos := NeZero.pos _
  q₁_dvd_q₂ := Parameters.q₁_dvd_q₂
  q₂_sq_dvd_levelPrime_sub_one := D.dvd_levelPrime_sub_one
  rootsOfUnity_eq_powers_ζ _ hu := (P.exists_zeta_pow_eq hu).imp fun _ hk ↦ hk.2
  norm_L_ζ := P.norm_zeta_eq_one

/-- The finite place `w` of `D.E` is chosen if `D.piM ∈ w.asIdeal`. -/
def IsChosen (w : FinPlace D.E) : Prop := D.piM ∈ w.asIdeal

/-- The chosen places above `p_i = D.levelPrime i`. -/
protected abbrev ChosenPlace (i : Fin 2) : Type :=
  {w : FinPlace D.E // D.piM ∈ w.asIdeal ∧ ↑(D.levelPrime i) ∈ w.asIdeal}

lemma exists_levelPrime_mem_of_isChosen (hw : D.IsChosen w) :
    ∃ i : Fin 2, ↑(D.levelPrime i) ∈ w.asIdeal := by
  have h_mem : D.piM * star D.piM ∈ w.asIdeal := w.asIdeal.mul_mem_right _ hw
  rw [D.piM_mul_star, Data.M, Nat.cast_mul] at h_mem
  exact Fin.exists_fin_two.2 (w.isPrime.mem_or_mem h_mem)

lemma isChosen_iff : D.IsChosen w ↔ ∃ i : Fin 2, D.IsChosen w ∧ ↑(D.levelPrime i) ∈ w.asIdeal :=
  ⟨fun hw ↦ (D.exists_levelPrime_mem_of_isChosen hw).imp fun _ h_mem ↦ ⟨hw, h_mem⟩,
   fun ⟨_, hw, _⟩ ↦ hw⟩

lemma q_eq_levelPrime (hw : ↑(D.levelPrime i) ∈ w.asIdeal) : w.q = D.levelPrime i :=
  D.toChosenDatum.q_eq_levelPrime (w := w) (i := i) hw

lemma finite_isChosen : {w : FinPlace D.E | D.IsChosen w}.Finite :=
  D.toChosenDatum.finite_isChosen

lemma not_isChosen_at_N {w : FinPlace D.E} (hw : ↑D.N ∈ w.asIdeal) : ¬ D.IsChosen w := by
  intro hc
  obtain ⟨i, hi⟩ := D.exists_levelPrime_mem_of_isChosen hc
  have h_lt : D.levelPrime i < D.N := D.nat_lt_of_hasLogBound
  have h_cop : Nat.Coprime (D.levelPrime i) D.N :=
    (Nat.coprime_primes (D.levelPrime_prime i) D.N_prime).2 h_lt.ne
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h_cop
  have h1 : (1 : 𝓞 D.E) =
      (a : 𝓞 D.E) * (D.levelPrime i : 𝓞 D.E) + (b : 𝓞 D.E) * (D.N : 𝓞 D.E) := by
    exact_mod_cast hab.symm
  have hmem1 : (1 : 𝓞 D.E) ∈ w.asIdeal := by
    rw [h1]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hi) (w.asIdeal.mul_mem_left _ hw)
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal hmem1 isUnit_one)

lemma exists_mulChar_orderOf_eq_sq_of_isChosen (hw : D.IsChosen w) :
    ∃ T : MulChar (ResField w) ℂ, orderOf T = P.q₂ D.towerExp ^ 2 :=
  D.toChosenDatum.exists_mulChar_orderOf_eq_sq_of_isChosen (w := w) hw

def chiMLocalRoot (h : D.IsChosen w) : MulChar (ResField w) ℂ :=
  (D.exists_mulChar_orderOf_eq_sq_of_isChosen h).choose

lemma orderOf_chiMLocalRoot (hw : D.IsChosen w) :
    orderOf (D.chiMLocalRoot hw) = P.q₂ D.towerExp ^ 2 :=
  (D.exists_mulChar_orderOf_eq_sq_of_isChosen hw).choose_spec

open scoped Classical in
def chiMLocal (w : FinPlace D.E) : MulChar (ResField w) ℂ :=
  if h : D.IsChosen w then D.chiMLocalRoot h ^ P.q₂ D.towerExp else 1

lemma chiMLocal_of_isChosen (hw : D.IsChosen w) :
    D.chiMLocal w = D.chiMLocalRoot hw ^ P.q₂ D.towerExp := dite_eq_left hw

lemma orderOf_chiMLocal (hw : D.IsChosen w) : orderOf (D.chiMLocal w) = P.q₂ D.towerExp := by
  rw [D.chiMLocal_of_isChosen hw, orderOf_pow' _ (NeZero.ne _), D.orderOf_chiMLocalRoot hw, sq,
    Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (NeZero.pos _)]

@[simp]
lemma chiMLocal_eq_one_of_not_isChosen (hw : ¬D.IsChosen w) : D.chiMLocal w = 1 := dite_eq_right hw

lemma chiMLocal_apply_eq_one_of_pow_q₁_eq_one {x : ResField w} (hx : x ^ D.q₁ = 1) :
    D.chiMLocal w x = 1 := by
  by_cases hw : D.IsChosen w
  · have h_dvd : D.q₁ ∣ P.q₂ D.towerExp := Parameters.q₁_dvd_q₂
    have hx_pow : x ^ P.q₂ D.towerExp = 1 := by
      obtain ⟨c, hc⟩ := h_dvd
      rw [hc, pow_mul, hx, one_pow]
    calc D.chiMLocal w x = D.chiMLocalRoot hw (x ^ P.q₂ D.towerExp) := by
          rw [D.chiMLocal_of_isChosen hw, MulChar.pow_apply' _ (NeZero.ne _), map_pow]
      _ = 1 := by rw [hx_pow, map_one]
  · have hx_unit : IsUnit x := .of_pow_eq_one hx (NeZero.ne _)
    rw [D.chiMLocal_eq_one_of_not_isChosen hw, MulChar.one_apply hx_unit]

lemma chiMLocal_zpow_mul_pow_eq_one {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (n : ℤ)
    (hψ : ψ w = 1) : (D.chiMLocal ^ n * ψ) w ^ P.q₂ D.towerExp = 1 := by
  by_cases hw : D.IsChosen w
  · simp [hψ, ← D.orderOf_chiMLocal hw]
  · simp [hψ, hw]

lemma exists_zeta_pow_eq_of_isIntegral {γ : unitary D.E} (hγ : IsIntegral ℤ (γ : D.E)) :
    ∃ k : ℕ, P.ζ D.towerExp ^ k = γ :=
  D.toChosenDatum.exists_zeta_pow_eq_of_isIntegral hγ (Unitary.coe_mul_star_self γ)

lemma prod_phi_zeta_pow_pow_liftWeight_zero_eq_one (k : ℕ) :
    ∏ v : D.Φ, New.Φ v (P.ζ D.towerExp ^ k) ^ D.liftWeight 0 v = 1 := by
  have h_weight (v : D.Φ) : D.liftWeight 0 v ≡ D.halfGap [MOD D.q₁] := by
    simpa [liftWeight_eq] using (D.q₁_dvd_weight v).modEq_zero_nat.add_right D.halfGap
  have h_pow : (P.ζ D.towerExp ^ k) ^ D.q₁ = 1 := by
    rw [pow_right_comm, (P.isPrimitiveRoot_zeta D.towerExp).pow_eq_one, one_pow]
  calc _ = ∏ v : D.Φ, New.Φ v ((P.ζ D.towerExp ^ k) ^ D.halfGap) :=
        Finset.prod_congr rfl fun v _ ↦ by rw [← map_pow, pow_eq_pow_of_modEq (h_weight v) h_pow]
    _ = ∏ _u : InfinitePlace P.L,
          New.Φ _u (Algebra.norm P.L ((P.ζ D.towerExp ^ k) ^ D.halfGap)) :=
        P.prod_phi_eq_norm
    _ = 1 := by simp [P.norm_zeta_eq_one]

lemma exists_char_hasWeight (a n : ℕ) :
    ∃ μ : AutChar D.E, HasWeight μ (fun v : InfinitePlace D.E ↦ -a * D.liftWeight 0 v)
      (D.chiMLocal ^ n) := by
  refine exists_hasWeight_of_prod_eq_one (S := D.finite_isChosen.toFinset)
    (fun w hw ↦ by simp [D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)]) fun γ hγ ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.ζ D.towerExp ^ k = γ :=
    D.exists_zeta_pow_eq_of_isIntegral (algebraMap_mem_Ô.1 hγ)
  have hγ_pow : (γ : D.E) ^ D.q₁ = 1 := by
    rw [← hk, pow_right_comm, (P.isPrimitiveRoot_zeta D.towerExp).pow_eq_one, one_pow]
  have h_inf : ∏ v : D.Φ, New.Φ v (γ : D.E) ^ (-a * D.liftWeight 0 v : ℤ) = 1 := by
    simp_rw [mul_comm (-a : ℤ), zpow_mul, zpow_natCast, Finset.prod_zpow, ← hk,
      D.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one, one_zpow]
  rw [h_inf, one_mul]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  set x : ResField w := reduceAt w ⟨algebraMap D.E (𝔸f D.E) γ, hγ⟩ with x_def
  have hx : x ^ D.q₁ = 1 := by simp [x_def, ← map_pow, hγ_pow, ← OneMemClass.one_def]
  obtain ⟨u, hu⟩ : IsUnit x := .of_pow_eq_one hx (NeZero.ne _)
  rw [← hu, Pi.pow_apply, MulChar.pow_apply_coe, hu, D.chiMLocal_apply_eq_one_of_pow_q₁_eq_one hx,
    one_pow]

def chiZero : AutChar D.E := (D.exists_char_hasWeight 1 0).choose

def chiM : AutChar D.E := (D.exists_char_hasWeight 0 1).choose

lemma chiZero_hasWeight :
    D.chiZero.HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight 0 v) 1 := by
  simpa [chiZero] using (D.exists_char_hasWeight 1 0).choose_spec

lemma chiM_hasWeight : D.chiM.HasWeight 0 D.chiMLocal := by
  simpa [chiM, Pi.zero_def] using (D.exists_char_hasWeight 0 1).choose_spec

structure CriticalPair where
  character : AutChar D.E
  negWeight : D.Φ → ℕ
  tamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ
  z : ℕ
  hasWeight : character.HasWeight (fun v : D.Φ ↦ -negWeight v) tamePart
  tamePart_eq_one (w : New.FinPlace D.E) (hw : ¬D.IsChosen w) : tamePart w = 1
  z_mem : z ∈ Set.Icc 1 D.t
  le_negWeight (v : D.Φ) : z ≤ negWeight v
  negWeight_le (v : D.Φ) : negWeight v ≤ 4 * D.b

instance finite_criticalPair : Finite D.CriticalPair := by
  let S : Finset (FinPlace D.E) := D.finite_isChosen.toFinset
  let data (p : D.CriticalPair) :
      Set.Iic (fun _ : D.Φ ↦ ⌊4 * D.b⌋₊) × Set.Icc 1 D.t × ∀ w : S, MulChar (ResField w.val) ℂ :=
    (⟨p.negWeight, fun v ↦ Nat.le_floor (p.negWeight_le v)⟩, ⟨p.z, p.z_mem⟩, S.restrict p.tamePart)
  have h_data {p q : D.CriticalPair} (h_eq : data p = data q) :
      p.negWeight = q.negWeight ∧ p.z = q.z ∧ p.tamePart = q.tamePart := by
    obtain ⟨hc, hz, hψ⟩ : p.negWeight = q.negWeight ∧ p.z = q.z ∧
        S.restrict p.tamePart = S.restrict q.tamePart := by
      simpa [data, Subtype.ext_iff] using h_eq
    refine ⟨hc, hz, funext fun w ↦ ?_⟩
    by_cases hw : D.IsChosen w
    · exact congrFun hψ ⟨w, by simpa [S] using hw⟩
    · rw [p.tamePart_eq_one w hw, q.tamePart_eq_one w hw]
  rw [← Set.finite_univ_iff]
  refine Set.Finite.of_finite_fibers data (Set.toFinite _) ?_
  rintro _ ⟨p, -, rfl⟩
  refine Set.Finite.of_finite_image (f := CriticalPair.character)
    ((finite_setOf_hasWeight (fun v : D.Φ ↦ -p.negWeight v) p.tamePart).subset ?_) ?_
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    obtain ⟨hc, -, hψ⟩ := h_data hq
    rw [← hc, ← hψ]
    exact q.hasWeight
  · rintro q ⟨-, hq⟩ q' ⟨-, hq'⟩ hν
    obtain ⟨hc, hz, hψ⟩ := h_data (hq.trans hq'.symm)
    cases q
    cases q'
    congr

/-! ### Row parameter, tame characters, twists, and lift characters -/

def targetParameter (v : D.Φ) (i : ℕ) : ℤ :=
  if i + 1 < D.k then D.k / 2 - 1 - i else -D.shiftedWeight (2 * (i + 1 - D.k) + 1) v

lemma targetParameter_eq (v : D.Φ) (i : ℕ) :
    D.targetParameter v i =
      if i + 1 < D.k then (D.k / 2 - 1 - i : ℤ) else D.halfGap - D.liftWeight (i + 2 - D.k) v := by
  rw [targetParameter]
  split_ifs with hi
  · rfl
  · rw [liftWeight, shiftedWeight, shiftedWeight, show i + 2 - D.k = i + 1 - D.k + 1 by omega]
    push_cast
    ring

lemma targetParameter_sub_one_add (τ : D.Φ) (a : ℕ) :
    D.targetParameter τ (D.k - 1 + a) = D.halfGap - D.liftWeight (a + 1) τ := by
  grind [targetParameter_eq, D.k_pos]

structure TameChar where
  toAutChar : AutChar D.E
  Q : Finset (New.FinPlace D.E)
  tamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ
  hasWeight : toAutChar.HasWeight 0 tamePart
  tamePart_eq_one : ∀ w ∉ Q, tamePart w = 1
  star_notMem : ∀ w ∈ Q, star w ∉ Q
  coprime : (D.M * D.N).Coprime (∏ w ∈ Q, w.q)

abbrev TameChar.normQ {D : Data P} (ϑ : D.TameChar) : ℕ := ∏ w ∈ ϑ.Q, w.q

structure Twist extends D.TameChar where
  tamePart_ne_one : ∀ w ∈ Q, tamePart w ≠ 1

instance : One D.Twist where
  one :=
    { toAutChar := 1
      Q := ∅
      tamePart := 1
      hasWeight := .one
      tamePart_eq_one := by simp
      star_notMem := by simp
      coprime := by simp
      tamePart_ne_one := by simp }

instance : Coe D.Twist D.TameChar := ⟨Twist.toTameChar⟩

abbrev TameChar.one {D : Data P} : D.TameChar := Twist.toTameChar 1

def untwistedLiftChar (j : ℕ) : AutChar D.E := D.chiZero * (upsilonU1 ^ (-D.gap : ℤ) * D.chiM) ^ j

lemma untwistedLiftChar_hasWeight (j : ℕ) :
    (D.untwistedLiftChar j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.chiMLocal ^ (j : ℤ)) := by
  have h_step : (upsilonU1 ^ (-D.gap : ℤ) * D.chiM).HasWeight (fun _ ↦ -D.gap) D.chiMLocal := by
    simpa only [add_zero, one_mul] using (hasWeight_upsilonU1_zpow (-D.gap : ℤ)).mul
      D.chiM_hasWeight
  have h_weight : (fun v : InfinitePlace D.E ↦ (-D.liftWeight j v : ℤ)) =
      (fun v : InfinitePlace D.E ↦ (-D.liftWeight 0 v : ℤ)) +
        (j : ℤ) • fun _ ↦ (-D.gap : ℤ) :=
    funext fun v ↦ by simp [liftWeight_eq, add_comm, add_left_comm]
  rw [h_weight, untwistedLiftChar, ← zpow_natCast]
  simpa only [one_mul] using D.chiZero_hasWeight.mul (h_step.zpow j)

def liftChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.untwistedLiftChar j * ϑ.toAutChar

def liftTamePart (ϑ : D.TameChar) (j : ℕ) : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.chiMLocal ^ (j : ℤ) * ϑ.tamePart

instance hasWeight_liftChar {ϑ : D.TameChar} {j : ℕ} :
    (D.liftChar ϑ j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.liftTamePart ϑ j) := by
  simpa only [liftChar, liftTamePart, add_zero] using (D.untwistedLiftChar_hasWeight j).mul
    ϑ.hasWeight

abbrev LiftIndex : Set ℕ := Set.Icc 1 D.m

def TameChar.pow {D : Data P} (ϑ : D.TameChar) (n : ℕ) : D.TameChar where
  toAutChar := ϑ.toAutChar ^ n
  Q := ϑ.Q
  tamePart := ϑ.tamePart ^ n
  hasWeight := by simpa only [zpow_natCast, smul_zero] using ϑ.hasWeight.zpow n
  tamePart_eq_one w hw := by rw [Pi.pow_apply, ϑ.tamePart_eq_one w hw, one_pow]
  star_notMem := ϑ.star_notMem
  coprime := ϑ.coprime

structure MFoldTwist extends D.Twist where
  pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, tamePart w ^ n ≠ 1

abbrev chainChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.liftChar (ϑ.pow j) j

instance : One D.MFoldTwist := ⟨⟨1, fun _ _ w hw ↦ absurd hw (Finset.notMem_empty w)⟩⟩

instance : Coe D.MFoldTwist D.Twist := ⟨MFoldTwist.toTwist⟩

def MFoldTwist.powTwist {D : Data P} (ϑ : D.MFoldTwist) (n : LiftIndex D) : D.Twist where
  toTameChar := ϑ.pow n
  tamePart_ne_one := ϑ.pow_ne_one n n.property

end New.Tower.Data

end
end
