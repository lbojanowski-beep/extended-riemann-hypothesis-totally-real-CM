module

public import Lib.TateThesis.HeckeChar
public import Lib.TateThesis.IdeleGroups.UnitBound
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic.TypeStar

@[expose] public section

open Topology Filter NumberField IsDedekindDomain Function Complex
open scoped NumberField.AdeleRing

namespace GroundTheory.Global

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

def ofInfinite : (InfiniteAdeleRing K)ˣ →* IdeleGroup K :=
  (ContinuousMulEquiv.symm (prodEquiv K)).toMulEquiv.toMonoidHom.comp (MonoidHom.inl _ _)

@[simp]
theorem toInfinite_ofInfinite (x : (InfiniteAdeleRing K)ˣ) : toInfinite K (ofInfinite x) = x := by
  change ((prodEquiv K) ((ContinuousMulEquiv.symm (prodEquiv K)) (x, 1))).1 = x
  rw [ContinuousMulEquiv.apply_symm_apply]

@[simp]
theorem toFinite_ofInfinite (x : (InfiniteAdeleRing K)ˣ) : toFinite K (ofInfinite x) = 1 := by
  change ((prodEquiv K) ((ContinuousMulEquiv.symm (prodEquiv K)) (x, 1))).2 = 1
  rw [ContinuousMulEquiv.apply_symm_apply]

theorem ofFinite_mul_ofInfinite (x : IdeleGroup K) :
    ofFinite (toFinite K x) * ofInfinite (toInfinite K x) = x := by
  apply (prodEquiv K).injective
  refine Prod.ext ?_ ?_
  · change toInfinite K (ofFinite (toFinite K x) * ofInfinite (toInfinite K x)) = toInfinite K x
    rw [map_mul, toInfinite_ofFinite, toInfinite_ofInfinite, one_mul]
  · change toFinite K (ofFinite (toFinite K x) * ofInfinite (toInfinite K x)) = toFinite K x
    rw [map_mul, toFinite_ofFinite, toFinite_ofInfinite, mul_one]

def infiniteComponent (w : InfinitePlace K) : (InfiniteAdeleRing K)ˣ →* (w.Completion)ˣ :=
  Units.map (Pi.evalMonoidHom (fun u : InfinitePlace K ↦ u.Completion) w)

omit [NumberField K] in
@[simp]
theorem coe_infiniteComponent (w : InfinitePlace K) (x : (InfiniteAdeleRing K)ˣ) :
    ((infiniteComponent w x : (w.Completion)ˣ) : w.Completion) = (x : InfiniteAdeleRing K) w :=
  rfl

theorem ofInfinite_map_infiniteAdeleSingle (w : InfinitePlace K) (a : (w.Completion)ˣ) :
    ofInfinite (Units.map (infiniteAdeleSingle w) a) = infiniteEmbedding w a :=
  Units.ext rfl

variable (K) in
def infinitePositive : Subgroup (InfiniteAdeleRing K)ˣ where
  carrier := {x | ∀ (w : InfinitePlace K) (hw : w.IsReal),
    0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw ((x : InfiniteAdeleRing K) w)}
  one_mem' w hw := by
    show 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (1 : w.Completion)
    rw [map_one]
    exact one_pos
  mul_mem' {a b} ha hb w hw := by
    show 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      ((a : InfiniteAdeleRing K) w * (b : InfiniteAdeleRing K) w)
    rw [map_mul]
    exact mul_pos (ha w hw) (hb w hw)
  inv_mem' {a} ha w hw := by
    have h0 : ((a⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w *
        (a : InfiniteAdeleRing K) w = 1 :=
      congrFun a.inv_mul w
    have h1 : InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (((a⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) w) *
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hw ((a : InfiniteAdeleRing K) w) = 1 := by
      rw [← map_mul, h0, map_one]
    rw [eq_inv_of_mul_eq_one_left h1]
    exact inv_pos.2 (ha w hw)

end IdeleGroup

open IdeleGroup

namespace HeckeCharacter

variable (χ : HeckeCharacter K)

end HeckeCharacter

end

end GroundTheory.Global
