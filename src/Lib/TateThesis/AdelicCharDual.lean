module

public import Lib.TateThesis.AdelicCharLocal
public import Lib.TateThesis.TracePairing
public import Lib.TateThesis.Adele.IntegersLattice
public import Lib.TateThesis.Adele.Discrete
public import Lib.TateThesis.Adele.IdeleBasis
public import Lib.TateThesis.ArchChars
public import Lib.TateThesis.NoSmallSubgroups
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace GroundTheory.Global

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

theorem mixedTrace_homeomorphMixedSpace (x : InfiniteAdeleRing K) :
    mixedTrace K (homeomorphMixedSpace K x) = infiniteTrace K x := by
  classical
  rw [mixedTrace_apply, homeomorphMixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
    infiniteTrace_apply, ← Fintype.sum_subtype_add_sum_subtype (fun w => IsReal w)]
  congr 1
  · refine Fintype.sum_congr _ _ fun w => ?_
    rw [w.2.mult_eq_one, Nat.cast_one, one_mul, ← extensionEmbeddingOfIsReal_apply w.2,
      Complex.ofReal_re]
  · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex.symm) _ _
      fun w => ?_
    have hw : IsComplex w.1 := w.2
    show 2 * (extensionEmbedding w.1 (x w.1)).re = (w.1.mult : ℝ) * _
    rw [hw.mult_eq_two, Nat.cast_ofNat]
    rfl

theorem exists_forall_valued_le_mem {v : HeightOneSpectrum (𝓞 K)} {W : Set (v.adicCompletion K)}
    (hW : W ∈ 𝓝 (0 : v.adicCompletion K)) :
    ∃ n : ℕ, ∀ y : v.adicCompletion K, Valued.v y ≤ exp (-(n : ℤ)) → y ∈ W := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hW
  set c := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with hc
  have hc0 : c ≠ 0 := fun h ↦ γ.ne_zero
    (MonoidWithZeroHom.ValueGroup₀.embedding_injective (h.trans (map_zero _).symm))
  refine ⟨(-(log c)).toNat + 1, fun y hy ↦ hγ ?_⟩
  change Valued.v.restrict (y - 0) < γ.1
  rw [sub_zero, Valuation.restrict_lt_iff_lt_embedding, ← hc]
  refine hy.trans_lt (lt_of_lt_of_eq ?_ (exp_log hc0))
  rw [exp_lt_exp]
  omega

theorem valued_coe_algebraMap (v : HeightOneSpectrum (𝓞 K)) (d : 𝓞 K) :
    Valued.v ((algebraMap (𝓞 K) K d : K) : v.adicCompletion K) = v.intValuation d := by
  rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]

theorem exists_ne_zero_forall_intValuation_le (T : Finset (HeightOneSpectrum (𝓞 K)))
    (n : HeightOneSpectrum (𝓞 K) → ℕ) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v.intValuation d ≤ exp (-(n v : ℤ)) := by
  classical
  have hJ : (∏ v ∈ T, v.asIdeal ^ n v) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
    exact fun v _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  exact ⟨d, hd0, fun v hv => (v.intValuation_le_pow_iff_mem d (n v)).mpr
    ((Ideal.prod_le_inf.trans (Finset.inf_le hv)) hd)⟩

theorem exists_forall_mul_mem_of_mem_nhds {W : Set (FiniteAdeleRing (𝓞 K) K)}
    (hW : W ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ y ∈ integralFiniteAdeles (𝓞 K) K,
      algebraMap K (FiniteAdeleRing (𝓞 K) K) (algebraMap (𝓞 K) K d) * y ∈ W := by
  classical
  obtain ⟨t, ⟨V, hVo, hVA, rfl⟩, h0, hsub⟩ :=
    (GroundTheory.Global.RestrictedProduct.isTopologicalBasis
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (fun v => Valued.isOpen_valuationSubring _)).mem_nhds_iff.mp hW
  have hT : {v | ¬ V v = (v.adicCompletionIntegers K : Set (v.adicCompletion K))}.Finite := hVA
  have hVn : ∀ v, V v ∈ 𝓝 (0 : v.adicCompletion K) := fun v => (hVo v).mem_nhds (h0 v)
  choose n hn using fun v => exists_forall_valued_le_mem (hVn v)
  obtain ⟨d, hd0, hd⟩ := exists_ne_zero_forall_intValuation_le hT.toFinset n
  refine ⟨d, hd0, fun y hy => hsub fun v => ?_⟩
  show ((algebraMap (𝓞 K) K d : K) : v.adicCompletion K) * y v ∈ V v
  by_cases hv : v ∈ hT.toFinset
  · refine hn v _ ?_
    rw [Valuation.map_mul, valued_coe_algebraMap]
    exact (mul_le_of_le_one_right' ((mem_adicCompletionIntegers _ _ _).mp (hy v))).trans
      (hd v hv)
  · have : V v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by simpa using hv
    rw [this]
    exact mul_mem (coe_algebraMap_mem_adicCompletionIntegers v d) (hy v)

@[simp] theorem adeleRing_mul_fst (x y : 𝔸[K]) : (x * y).1 = x.1 * y.1 := rfl

@[simp] theorem adeleRing_mul_snd (x y : 𝔸[K]) : (x * y).2 = x.2 * y.2 := rfl

end

end GroundTheory.Global
