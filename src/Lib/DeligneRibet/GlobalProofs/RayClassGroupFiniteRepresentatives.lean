module

public import Lib.DeligneRibet.Boundary
public import Lib.DeligneRibet.SiegelKlingenDeligneRibet
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# Finite representatives of ray classes

Thin wrapper over `TauCeti.NumberTheory.NumberField.Global.RayClass.{Finite,Integral}`.
-/

@[expose] public section

noncomputable section

open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open TauCeti.GlobalNumberFields

namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

private lemma forall_realPlace_pos_iff {F : Type} [Field F] [NumberField F]
    [Fintype {w : InfinitePlace F // w.IsReal}] {x : F} :
    (∀ w ∈ (Finset.univ : Finset {w : InfinitePlace F // w.IsReal}),
      0 < InfinitePlace.embedding_of_isReal w.property x) ↔
    ∀ σ : F →+* ℝ, 0 < σ x := by
  refine ⟨fun h σ ↦ ?_, fun h w _ ↦ h (InfinitePlace.embedding_of_isReal w.property)⟩
  let φ : F →+* ℂ := Complex.ofRealHom.comp σ
  let w : InfinitePlace F := InfinitePlace.mk φ
  have hreal_φ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.2 (by ext z; simp [φ])
  have hw : w.IsReal := InfinitePlace.isReal_mk_iff.2 hreal_φ
  have h_emb : InfinitePlace.embedding_of_isReal hw x = σ x := by
    apply Complex.ofReal_injective
    rw [InfinitePlace.embedding_of_isReal_apply]
    rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding w) with h1 | h2
    · exact congrFun (congrArg DFunLike.coe h1) x
    · have h2' : w.embedding = ComplexEmbedding.conjugate φ := by
        simpa using congrArg ComplexEmbedding.conjugate h2
      rw [h2']
      simp [φ]
  simpa only [h_emb] using h ⟨w, hw⟩ (Finset.mem_univ _)

theorem finRay (F : Type) [Field F] [NumberField F] (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ S : Finset (Ideal (𝓞 F)), (∀ a ∈ S, CoprimeTo F 𝔣 a) ∧
      (∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b) ∧
      ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a := by
  classical
  let 𝔪 : Modulus F := ⟨𝔣, h𝔣, Finset.univ⟩
  have hmem (I : Ideal (𝓞 F)) : I ∈ integralIdealsPrimeTo 𝔪 ↔ CoprimeTo F 𝔣 I := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
    rfl
  have hrel (I J : integralIdealsPrimeTo 𝔪) :
      RayRel F 𝔣 (I : Ideal (𝓞 F)) (J : Ideal (𝓞 F)) ↔ idealClass 𝔪 I = idealClass 𝔪 J := by
    constructor
    · rintro ⟨a, b, ha0, hb0, ha1, hb1, hpos, hab⟩
      have ha_mem : Ideal.span {a} ∈ integralIdealsPrimeTo 𝔪 := by
        rw [hmem]
        refine ⟨by simpa using ha0, ?_⟩
        have h1 : (1 : 𝓞 F) = a - (a - 1) := by ring
        rw [Ideal.eq_top_iff_one, h1]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span rfl))
          (Submodule.mem_sup_right ha1)
      have hb_mem : Ideal.span {b} ∈ integralIdealsPrimeTo 𝔪 := by
        rw [hmem]
        refine ⟨by simpa using hb0, ?_⟩
        have h1 : (1 : 𝓞 F) = b - (b - 1) := by ring
        rw [Ideal.eq_top_iff_one, h1]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span rfl))
          (Submodule.mem_sup_right hb1)
      have ha_one : idealClass 𝔪 ⟨Ideal.span {a}, ha_mem⟩ = 1 :=
        (idealClass_eq_one_iff_exists_generator _).2
          ⟨a, ha1, forall_realPlace_pos_iff.2 fun σ ↦ (hpos σ).1, rfl⟩
      have hb_one : idealClass 𝔪 ⟨Ideal.span {b}, hb_mem⟩ = 1 :=
        (idealClass_eq_one_iff_exists_generator _).2
          ⟨b, hb1, forall_realPlace_pos_iff.2 fun σ ↦ (hpos σ).2, rfl⟩
      have hprod : (⟨Ideal.span {a}, ha_mem⟩ : integralIdealsPrimeTo 𝔪) * I =
          ⟨Ideal.span {b}, hb_mem⟩ * J := Subtype.ext hab
      have hcl := congrArg (idealClass 𝔪) hprod
      simpa only [map_mul, ha_one, hb_one, one_mul] using hcl
    · intro hcl
      obtain ⟨K, c, xc, hxc, hxc1, hJK⟩ := exists_isCongrOne_span_eq_mul J
      have hIK_one : idealClass 𝔪 (I * K) = 1 := by
        rw [map_mul, hcl]
        exact idealClass_mul_eq_one_of_span_eq_mul hxc hxc1 hJK
      obtain ⟨a, ha1, hapos, hIK⟩ := (idealClass_eq_one_iff_exists_generator (I * K)).1 hIK_one
      have hc0 : c ≠ 0 := by
        intro h0
        exact xc.ne_zero (by simp [hxc, h0])
      have ha0 : a ≠ 0 := by
        intro h0
        have hne : ((I * K : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 F)) ≠ ⊥ :=
          ((hmem _).1 (I * K).property).1
        exact hne (by simpa [h0] using hIK)
      have hc1 : c - 1 ∈ 𝔣 := sub_one_mem_of_isCongrOne hxc hxc1
      have hcpos : ∀ σ : F →+* ℝ, 0 < σ (c : F) :=
        forall_realPlace_pos_iff.1 fun w hw ↦ by
          simpa [hxc] using (isCongrOne_iff_mem_congruenceSubgroup_and_pos.1 hxc1).2 w hw
      refine ⟨c, a, hc0, ha0, hc1, ha1, fun σ ↦ ⟨hcpos σ, forall_realPlace_pos_iff.1 hapos σ⟩, ?_⟩
      calc Ideal.span {c} * (I : Ideal (𝓞 F))
          = (J : Ideal (𝓞 F)) * (K : Ideal (𝓞 F)) * (I : Ideal (𝓞 F)) := by rw [hJK]
        _ = (I : Ideal (𝓞 F)) * (K : Ideal (𝓞 F)) * (J : Ideal (𝓞 F)) := by ring
        _ = Ideal.span {a} * (J : Ideal (𝓞 F)) := by rw [← Submonoid.coe_mul, hIK]
  have : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite _
  choose rep hrep using idealClass_surjective 𝔪
  refine ⟨Finset.univ.image fun c : RayClassGroup 𝔪 ↦ (rep c : Ideal (𝓞 F)), ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hI
    exact (hmem _).1 (rep c).property
  · intro I hI J hJ hIJ
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.1 hJ
    have hc : c₁ = c₂ := by rw [← hrep c₁, ← hrep c₂]; exact (hrel _ _).1 hIJ
    rw [hc]
  · intro I hI
    let I' : integralIdealsPrimeTo 𝔪 := ⟨I, (hmem I).2 hI⟩
    let c := idealClass 𝔪 I'
    refine ⟨(rep c : Ideal (𝓞 F)), Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
    exact (hrel I' (rep c)).2 (hrep c).symm

end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
