module

public import Lib.TateThesis.Adele.Compact
public import Lib.TateThesis.Adele.Discrete
public import Lib.TateThesis.TraceFourier
public import Lib.TateThesis.AdeleMeasurable
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace GroundTheory.Global

open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise Classical

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

theorem countable_numberField : Countable K :=
  (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance

instance sigmaCompactSpace_finiteAdeleRing : SigmaCompactSpace (FiniteAdeleRing (𝓞 K) K) := by
  have := countable_numberField K
  rw [← isSigmaCompact_univ_iff]
  have hU : (Set.univ : Set (FiniteAdeleRing (𝓞 K) K)) =
      ⋃ k : K, algebraMap K (FiniteAdeleRing (𝓞 K) K) k +ᵥ
        (integralFiniteAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) := by
    refine (Set.eq_univ_of_forall fun a ↦ ?_).symm
    obtain ⟨k, hk⟩ := exists_sub_mem_integralFiniteAdeles a
    refine Set.mem_iUnion.2 ⟨k, ⟨a - algebraMap K _ k, hk, ?_⟩⟩
    simp
  rw [hU]
  exact isSigmaCompact_iUnion_of_isCompact _ fun k ↦
    (isCompact_integralFiniteAdeles K).vadd _

def integralFiniteAdelesPositiveCompacts : TopologicalSpace.PositiveCompacts (FiniteAdeleRing (𝓞 K) K) where
  carrier := integralFiniteAdeles (𝓞 K) K
  isCompact' := isCompact_integralFiniteAdeles K
  interior_nonempty' := by
    rw [isOpen_integralFiniteAdeles.interior_eq]
    exact ⟨0, Subring.zero_mem _⟩

theorem coe_integralFiniteAdelesPositiveCompacts :
    (integralFiniteAdelesPositiveCompacts K : Set (FiniteAdeleRing (𝓞 K) K)) =
      integralFiniteAdeles (𝓞 K) K :=
  rfl

def finiteAdeleMeasure : Measure (FiniteAdeleRing (𝓞 K) K) :=
  (NNReal.sqrt ‖discr K‖₊)⁻¹ • addHaarMeasure (integralFiniteAdelesPositiveCompacts K)

theorem sqrt_discr_ne_zero : NNReal.sqrt ‖discr K‖₊ ≠ 0 := by
  rw [Ne, NNReal.sqrt_eq_zero, nnnorm_eq_zero]
  exact discr_ne_zero K

instance : (finiteAdeleMeasure K).IsAddHaarMeasure := by
  rw [finiteAdeleMeasure]
  exact IsAddHaarMeasure.nnreal_smul _ (inv_ne_zero (sqrt_discr_ne_zero K))

instance : (finiteAdeleMeasure K).Regular := by
  rw [finiteAdeleMeasure]
  infer_instance

theorem finiteAdeleMeasure_integralFiniteAdeles :
    finiteAdeleMeasure K (integralFiniteAdeles (𝓞 K) K) = ((NNReal.sqrt ‖discr K‖₊)⁻¹ : ℝ≥0) := by
  rw [finiteAdeleMeasure, Measure.smul_apply, ← coe_integralFiniteAdelesPositiveCompacts,
    addHaarMeasure_self, ENNReal.smul_def, smul_eq_mul, mul_one]

def measurableEquivMixedSpace : InfiniteAdeleRing K ≃ᵐ mixedSpace K :=
  (homeomorphMixedSpace K).toMeasurableEquiv

theorem measurableEquivMixedSpace_apply (x : InfiniteAdeleRing K) :
    measurableEquivMixedSpace K x = homeomorphMixedSpace K x :=
  rfl

def addEquivMixedSpace : InfiniteAdeleRing K ≃+ mixedSpace K where
  __ := (homeomorphMixedSpace K).toEquiv
  map_add' x y := by
    change homeomorphMixedSpace K (x + y) = homeomorphMixedSpace K x + homeomorphMixedSpace K y
    simp only [homeomorphMixedSpace_apply, map_add (f := _)]

def infiniteAdeleMeasure : Measure (InfiniteAdeleRing K) :=
  (selfDualMeasure K).map (measurableEquivMixedSpace K).symm

instance : (infiniteAdeleMeasure K).IsAddHaarMeasure :=
  (addEquivMixedSpace K).symm.isAddHaarMeasure_map (selfDualMeasure K)
    (homeomorphMixedSpace K).symm.continuous (homeomorphMixedSpace K).continuous

theorem measurePreserving_measurableEquivMixedSpace :
    MeasurePreserving (measurableEquivMixedSpace K) (infiniteAdeleMeasure K) (selfDualMeasure K) :=
  MeasurePreserving.symm _ (⟨(measurableEquivMixedSpace K).symm.measurable, rfl⟩ :
    MeasurePreserving (measurableEquivMixedSpace K).symm (selfDualMeasure K) (infiniteAdeleMeasure K))

def adeleMeasure : Measure 𝔸[K] :=
  (infiniteAdeleMeasure K).prod (finiteAdeleMeasure K)

end

end GroundTheory.Global
