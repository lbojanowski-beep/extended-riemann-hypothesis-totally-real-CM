module

public import Lib.LFunctions.Parity
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.GroupTheory.Abelianization.Basic

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace IntermediateField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField IsMulCommutative

namespace New.Tower

/-- The kernel of a finite-order Hecke character is an open finite-index subgroup of `C_K`,
packaged as a `TauCeti.ClassFieldTheory.GlobalNormSubgroups K`. -/
def heckeKerNormSubgroup {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    GlobalNormSubgroups K :=
  ⟨⟨(toTauCetiHecke χ hχ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker,
    TauCeti.GlobalNumberFields.HeckeCharacter.isOpen_ker_of_isFiniteOrder
      (isFiniteOrder_toTauCetiHecke χ hχ)⟩, by
    have hfin := isFiniteOrder_toTauCetiHecke χ hχ
    obtain ⟨𝔪, η, hη⟩ :=
      (TauCeti.GlobalNumberFields.HeckeCharacter.isFiniteOrder_iff_exists_rayClassCharacter
        (toTauCetiHecke χ hχ)).mp hfin
    have hle : raySubgroup 𝔪 ≤ (toTauCetiHecke χ hχ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker :=
      TauCeti.GlobalNumberFields.HeckeCharacter.mem_range_ofRayClassCharacter_iff.mp ⟨η, hη⟩
    exact Subgroup.finiteIndex_of_le hle⟩

/-- The global class field `F_χ ⊆ Fˢ` attached to the kernel of a finite-order Hecke character `χ`. -/
def heckeClassField {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    IntermediateField K (SeparableClosure K) :=
  classField K (globalClassField (heckeKerNormSubgroup χ hχ)).val

instance finiteDimensional_heckeClassField {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    FiniteDimensional K (heckeClassField χ hχ) :=
  finiteDimensional_classField _

instance numberField_heckeClassField {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    NumberField (heckeClassField χ hχ) :=
  numberField_classField _

instance isAbelianGalois_heckeClassField {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    IsAbelianGalois K (heckeClassField χ hχ) :=
  isAbelianGalois_classField_iff.2 (globalClassField (heckeKerNormSubgroup χ hχ)).property

theorem range_ideleClassNormMap_heckeClassField {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    (ideleClassNormMap K (heckeClassField χ hχ) :
        IdeleClassGroup (𝓞 (heckeClassField χ hχ)) (heckeClassField χ hχ) →*
          IdeleClassGroup (𝓞 K) K).range =
      ((toTauCetiHecke χ hχ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker) := by
  exact (globalNormSubgroup_eq_range_classField K _).symm.trans
    (globalClassField_normSubgroup (heckeKerNormSubgroup χ hχ))

/-- `χ` factors through an injective Galois character `ψ : Gal(F_χ / K) →* ℂˣ` along the
global Artin map `ideleClassArtinMap K (heckeClassField χ hχ)`. -/
theorem exists_galChar_heckeClassField {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    ∃ ψ : Gal(heckeClassField χ hχ / K) →* ℂˣ,
      Function.Injective ψ ∧
      ∀ c : IdeleClassGroup (𝓞 K) K,
        (ψ (ideleClassArtinMap K (heckeClassField χ hχ) c) : ℂ) = χ c := by
  let M' := heckeClassField χ hχ
  let χtc := toTauCetiHecke χ hχ
  have hker : (ideleClassArtinMap K M').ker = (χtc : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker := by
    rw [ker_ideleClassArtinMap, range_ideleClassNormMap_heckeClassField]
  let ψ : Gal(M'/K) →* ℂˣ :=
    (ideleClassArtinMap K M').liftOfSurjective (ideleClassArtinMap_surjective K M')
      ⟨(χtc : IdeleClassGroup (𝓞 K) K →* ℂˣ), le_of_eq hker⟩
  have hψ : ∀ c : IdeleClassGroup (𝓞 K) K, ψ (ideleClassArtinMap K M' c) = χtc c := fun c ↦
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c
  refine ⟨ψ, ?_, fun c ↦ ?_⟩
  · intro σ₁ σ₂ h
    obtain ⟨c₁, rfl⟩ := ideleClassArtinMap_surjective K M' σ₁
    obtain ⟨c₂, rfl⟩ := ideleClassArtinMap_surjective K M' σ₂
    have h1 : χtc (c₁ * c₂⁻¹) = 1 := by
      rw [map_mul, map_inv, ← hψ c₁, ← hψ c₂, h, mul_inv_cancel]
    have hmem : c₁ * c₂⁻¹ ∈ (ideleClassArtinMap K M').ker := by
      rw [hker]
      exact h1
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hmem
    exact hmem
  · rw [hψ c, coe_toTauCetiHecke_apply]

/-- For an abelian extension `L/K` and a place `w` of `L` above `v` of `K`:
- if `w` is unramified over `K`, `ideleClassArtinMap K L (ofCompletion v (-1)) = 1`;
- if `w` is ramified over `K`, `ideleClassArtinMap K L (ofCompletion v (-1)) = complexConjugationAt K w hw`. -/
private theorem ideleClassArtinMap_ofCompletion_neg_one_of_isUnramified
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] {v : InfinitePlace K} (w : InfinitePlace L) [w.LiesOver v]
    (hw : w.IsUnramified K) :
    ideleClassArtinMap K L (IdeleClassGroup.ofCompletion (𝓞 K) K v (-1)) = 1 := by
  apply Group.Abelianization.of_injective
  rw [map_one]
  have h1 := of_ideleClassArtinMap K L IsSepClosed.lift (IdeleClassGroup.ofCompletion (𝓞 K) K v (-1))
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul] at h1
  rw [IdeleClassGroup.ofCompletion_apply, h1]
  exact infiniteLocalArtinAt_eq_one_of_isUnramified v w hw (-1)

private theorem ideleClassArtinMap_ofCompletion_neg_one_of_isRamified
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] {v : InfinitePlace K} (w : InfinitePlace L) [w.LiesOver v]
    (hw : w.IsRamified K) :
    ideleClassArtinMap K L (IdeleClassGroup.ofCompletion (𝓞 K) K v (-1)) =
      TauCeti.NumberField.complexConjugationAt K w hw := by
  apply Group.Abelianization.of_injective
  have h1 := of_ideleClassArtinMap K L IsSepClosed.lift (IdeleClassGroup.ofCompletion (𝓞 K) K v (-1))
  rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul] at h1
  rw [IdeleClassGroup.ofCompletion_apply, h1]
  exact infiniteLocalArtinAt_eq_complexConjugationAt v w hw (by simp)

/-- If `F` is totally real and `χ` is a finite-order totally even Hecke character of `F`,
then its class field `heckeClassField χ hχ` is totally real. -/
theorem isTotallyReal_heckeClassField {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ)
    (heven : ∀ v : InfinitePlace F, χ (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1)) = 1) :
    NumberField.IsTotallyReal (heckeClassField χ hχ) := by
  let M' := heckeClassField χ hχ
  obtain ⟨ψ, hψinj, hψ⟩ := exists_galChar_heckeClassField χ hχ
  refine ⟨fun w ↦ ?_⟩
  let v := w.comap (algebraMap F M')
  have : w.LiesOver v := ⟨rfl⟩
  have hvR : v.IsReal := NumberField.IsTotallyReal.isReal v
  by_contra hwC
  have hw_ram : w.IsRamified F := by
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.not_isReal_iff_isComplex.mp hwC, hvR⟩
  have hart := ideleClassArtinMap_ofCompletion_neg_one_of_isRamified (v := v) w hw_ram
  have hval : (ψ (TauCeti.NumberField.complexConjugationAt F w hw_ram) : ℂ) = 1 := by
    rw [← hart, hψ, heven v]
  have h1 : ψ (TauCeti.NumberField.complexConjugationAt F w hw_ram) = ψ 1 := by
    apply Units.ext
    simpa using hval
  exact TauCeti.NumberField.complexConjugationAt_ne_one F w hw_ram (hψinj h1)

/-- If `F` is totally real and `χ` is a finite-order totally odd Hecke character of `F`,
then its class field `heckeClassField χ hχ` is a CM field. -/
theorem isCMField_heckeClassField {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ)
    (hodd : ∀ v : InfinitePlace F, χ (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1)) = -1) :
    NumberField.IsCMField (heckeClassField χ hχ) := by
  let M' := heckeClassField χ hχ
  obtain ⟨ψ, hψinj, hψ⟩ := exists_galChar_heckeClassField χ hχ
  -- Every infinite place of M' is ramified over F, hence complex.
  have hram : ∀ w : InfinitePlace M', w.IsRamified F := by
    intro w
    let v := w.comap (algebraMap F M')
    have : w.LiesOver v := ⟨rfl⟩
    by_contra hw_unr
    have hart := ideleClassArtinMap_ofCompletion_neg_one_of_isUnramified (v := v) w hw_unr
    have hval := hψ (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1))
    rw [hart, map_one, Units.val_one, hodd v] at hval
    norm_num at hval
  have : NumberField.IsTotallyComplex M' := ⟨fun w ↦ (hram w).isComplex⟩
  -- All complex conjugations at infinite places of M' agree because ψ is injective and takes -1 on each.
  let w₀ : InfinitePlace M' := Classical.choice inferInstance
  let c : Gal(M'/F) := TauCeti.NumberField.complexConjugationAt F w₀ (hram w₀)
  have hψc : ∀ w : InfinitePlace M',
      (ψ (TauCeti.NumberField.complexConjugationAt F w (hram w)) : ℂ) = -1 := by
    intro w
    let v := w.comap (algebraMap F M')
    have : w.LiesOver v := ⟨rfl⟩
    rw [← ideleClassArtinMap_ofCompletion_neg_one_of_isRamified (v := v) w (hram w), hψ, hodd v]
  have hc_eq : ∀ w : InfinitePlace M', TauCeti.NumberField.complexConjugationAt F w (hram w) = c := by
    intro w
    apply hψinj
    apply Units.ext
    rw [hψc w, hψc w₀]
  have hc_ord : Nat.card (Subgroup.zpowers c) = 2 := by
    rw [Nat.card_zpowers, TauCeti.NumberField.orderOf_complexConjugationAt F w₀ (hram w₀)]
  let L : IntermediateField F M' := IntermediateField.fixedField (Subgroup.zpowers c)
  have : Finite (Subgroup.zpowers c) := Nat.finite_of_card_ne_zero (by omega)
  have : Module.Free L M' := Module.Free.of_divisionRing L M'
  have : Algebra.IsQuadraticExtension L M' := ⟨by
    rw [IntermediateField.finrank_fixedField_eq_card, hc_ord]⟩
  have : NumberField.IsTotallyReal L := ⟨fun wL ↦ by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := M') wL
    dsimp only
    rw [← InfinitePlace.mk_embedding w, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff,
      ComplexEmbedding.isReal_iff]
    have hconj : ComplexEmbedding.IsConj w.embedding c := by
      rw [← hc_eq w]
      exact TauCeti.NumberField.isConj_complexConjugationAt F w (hram w)
    ext x
    have hfix : c (x : M') = (x : M') := x.property ⟨c, Subgroup.mem_zpowers c⟩
    simpa [RingHom.comp_apply, RCLike.star_def, hfix] using (hconj.eq (x : M')).symm⟩
  exact NumberField.IsCMField.ofCMExtension L M'

/-- **I4 Export (`classField_of_parity`):** For a totally real number field `F` and a finite-order
Hecke character `χ` of `F` that is totally even or totally odd, there exists a finite abelian
extension `M'/F` (namely `heckeClassField χ hχ`) through whose Galois group `χ` factors
injectively via the global Artin map, such that `M'` is totally real if `χ` is totally even and
a CM field if `χ` is totally odd. -/
theorem classField_of_parity {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ)
    (hpar : HeckeCharacterIsTotallyEvenOrOdd χ) :
    ∃ (M' : IntermediateField F (SeparableClosure F))
      (_ : NumberField M') (_ : IsAbelianGalois F M'),
      (∃ ψ : Gal(M'/F) →* ℂˣ,
        Function.Injective ψ ∧
        ∀ c : IdeleClassGroup (𝓞 F) F,
          (ψ (ideleClassArtinMap F M' c) : ℂ) = χ c) ∧
      ((∀ v : InfinitePlace F, χ (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1)) = 1) →
        NumberField.IsTotallyReal M') ∧
      ((∀ v : InfinitePlace F, χ (IdeleClassGroup.ofCompletion (𝓞 F) F v (-1)) = -1) →
        NumberField.IsCMField M') ∧
      (NumberField.IsTotallyReal M' ∨ NumberField.IsCMField M') := by
  refine ⟨heckeClassField χ hχ, inferInstance, inferInstance,
    exists_galChar_heckeClassField χ hχ,
    fun heven ↦ isTotallyReal_heckeClassField χ hχ heven,
    fun hodd ↦ isCMField_heckeClassField χ hχ hodd, ?_⟩
  rcases hpar with heven | hodd
  · exact Or.inl (isTotallyReal_heckeClassField χ hχ heven)
  · exact Or.inr (isCMField_heckeClassField χ hχ hodd)

end New.Tower
