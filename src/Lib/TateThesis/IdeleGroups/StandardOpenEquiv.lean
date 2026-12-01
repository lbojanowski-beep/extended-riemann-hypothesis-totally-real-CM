module

public import Lib.TateThesis.IdeleGroups.InfiniteProjInfiniteEmbeddingOfNe
import Mathlib.Tactic.TypeStar

@[expose] public section

namespace GroundTheory.Global

open NumberField IsDedekindDomain Topology
open scoped NumberField.AdeleRing

noncomputable section

namespace IdeleGroup

variable {K : Type*} [Field K] [NumberField K]

def localIntegerUnit (v : HeightOneSpectrum (𝓞 K)) (x : standardOpenSubgroup K) :
    (v.adicCompletionIntegers K)ˣ where
  val := ⟨((x : IdeleGroup K) : 𝔸[K]).2 v, ((mem_standardOpenSubgroup K).1 x.2 v).1⟩
  inv := ⟨(((x : IdeleGroup K)⁻¹ : IdeleGroup K) : 𝔸[K]).2 v,
    ((mem_standardOpenSubgroup K).1 x.2 v).2⟩
  val_inv := Subtype.ext (congrArg (fun y : 𝔸[K] ↦ y.2 v) (x : IdeleGroup K).mul_inv)
  inv_val := Subtype.ext (congrArg (fun y : 𝔸[K] ↦ y.2 v) (x : IdeleGroup K).inv_mul)

theorem continuous_localIntegerUnit (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (localIntegerUnit (K := K) v) := by
  rw [Units.continuous_iff]
  constructor
  · exact ((Units.continuous_val.comp (continuous_finiteProj v)).comp
      continuous_subtype_val).subtype_mk _
  · exact ((Units.continuous_coe_inv.comp (continuous_finiteProj v)).comp
      continuous_subtype_val).subtype_mk _

def ofIntegerUnits (a : (InfiniteAdeleRing K)ˣ)
    (u : Π v : HeightOneSpectrum (𝓞 K), (v.adicCompletionIntegers K)ˣ) : IdeleGroup K where
  val := ((a : InfiniteAdeleRing K),
    _root_.RestrictedProduct.structureMap _ _ _ fun v ↦ (u v : v.adicCompletionIntegers K))
  inv := (((a⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K),
    _root_.RestrictedProduct.structureMap _ _ _ fun v ↦ ((u v)⁻¹ : (v.adicCompletionIntegers K)ˣ))
  val_inv := Prod.ext a.mul_inv (Subtype.ext (funext fun v ↦ congrArg Subtype.val (u v).mul_inv))
  inv_val := Prod.ext a.inv_mul (Subtype.ext (funext fun v ↦ congrArg Subtype.val (u v).inv_mul))

theorem ofIntegerUnits_mem (a : (InfiniteAdeleRing K)ˣ)
    (u : Π v : HeightOneSpectrum (𝓞 K), (v.adicCompletionIntegers K)ˣ) :
    ofIntegerUnits a u ∈ standardOpenSubgroup K :=
  (mem_standardOpenSubgroup K).2 fun v ↦
    ⟨(u v : v.adicCompletionIntegers K).2, (((u v)⁻¹ : (v.adicCompletionIntegers K)ˣ) :
      v.adicCompletionIntegers K).2⟩

theorem continuous_ofIntegerUnits :
    Continuous (fun p : (InfiniteAdeleRing K)ˣ ×
        (Π v : HeightOneSpectrum (𝓞 K), (v.adicCompletionIntegers K)ˣ) ↦
      ofIntegerUnits p.1 p.2) := by
  rw [Units.continuous_iff]
  constructor
  · exact (Units.continuous_val.comp continuous_fst).prodMk
      (_root_.RestrictedProduct.isEmbedding_structureMap.continuous.comp
        (continuous_pi fun v ↦ Units.continuous_val.comp ((continuous_apply v).comp continuous_snd)))
  · exact (Units.continuous_coe_inv.comp continuous_fst).prodMk
      (_root_.RestrictedProduct.isEmbedding_structureMap.continuous.comp
        (continuous_pi fun v ↦
          Units.continuous_coe_inv.comp ((continuous_apply v).comp continuous_snd)))

variable (K) in
def standardOpenSubgroupEquiv :
    standardOpenSubgroup K ≃ₜ* (InfiniteAdeleRing K)ˣ ×
      Π v : HeightOneSpectrum (𝓞 K), (v.adicCompletionIntegers K)ˣ where
  toFun x := (toInfinite K (x : IdeleGroup K), fun v ↦ localIntegerUnit v x)
  invFun p := ⟨ofIntegerUnits p.1 p.2, ofIntegerUnits_mem p.1 p.2⟩
  left_inv _ := Subtype.ext (Units.ext (Prod.ext rfl (Subtype.ext (funext fun _ ↦ rfl))))
  right_inv _ := Prod.ext (Units.ext rfl) (funext fun _ ↦ Units.ext (Subtype.ext rfl))
  map_mul' x y := Prod.ext (map_mul (toInfinite K) (x : IdeleGroup K) y)
    (funext fun _ ↦ Units.ext (Subtype.ext rfl))
  continuous_toFun := ((continuous_toInfinite K).comp continuous_subtype_val).prodMk
    (continuous_pi fun v ↦ continuous_localIntegerUnit v)
  continuous_invFun := continuous_ofIntegerUnits.subtype_mk _

end IdeleGroup

end

end GroundTheory.Global
