module

public import Lib.DeligneRibet.Boundary
public import Lib.DeligneRibet.GlobalProofs.RayClassConeParametrization
public import Lib.DeligneRibet.SiegelKlingenDeligneRibet
public import Mathlib.FieldTheory.Normal.Closure
public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.DedekindDomain.Ideal.Congruence

/-!
# Degree-One Prime in a Ray Class avoiding a Finite Set of Algebraic Integers

Replaces `alpoge`'s `ExistsLargePrimeInRayClass` (which depended on `alpoge`'s full CFT stack)
using `TauCeti`'s zero-`sorry` `rayClassField` and `NumberField.Chebotarev.infinite_frobeniusPrimeSet`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Formalism.MainNotions.ShortIntervalPrimes
  GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
  TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors

namespace GlobalTheory.CompanionTheory.DegOneRay

section Helpers

private lemma absNorm_eq_natCard {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Finite ℤ R] [Module.Free ℤ R] [Infinite R] {I : Ideal R} (hI : I ≠ ⊥) :
    Ideal.absNorm I = Nat.card (R ⧸ I) := by
  rw [Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply]

private lemma card_quotient_eq_of_forall_pow {R : Type*} [CommRing R] (P : Ideal R) [P.IsMaximal]
    {q : ℕ} (hq : 1 < q) (hpow : ∀ x : R, x ^ q - x ∈ P) (hle : q ≤ Nat.card (R ⧸ P)) :
    Nat.card (R ⧸ P) = q := by
  classical
  let _ : Field (R ⧸ P) := Ideal.Quotient.field P
  have hfin : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (R ⧸ P) := Fintype.ofFinite _
  let f : Polynomial (R ⧸ P) := Polynomial.X ^ q - Polynomial.X
  have hf_deg : f.natDegree = q := by
    have : (Polynomial.X : Polynomial (R ⧸ P)).natDegree < (Polynomial.X ^ q : Polynomial (R ⧸ P)).natDegree := by
      simp [hq]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using this), Polynomial.natDegree_X_pow]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf_deg
    omega
  have hroot : ∀ z : R ⧸ P, z ∈ f.roots := by
    intro z
    rw [Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X]
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hpow x
  have hcard_le : Fintype.card (R ⧸ P) ≤ q := by
    have hsub : (Finset.univ : Finset (R ⧸ P)).val ≤ f.roots :=
      Multiset.le_iff_subset (Finset.nodup _) |>.mpr fun z _ ↦ hroot z
    calc Fintype.card (R ⧸ P) = (Finset.univ : Finset (R ⧸ P)).val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card hsub
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = q := hf_deg
  rw [Nat.card_eq_fintype_card] at hle ⊢
  exact le_antisymm hcard_le hle

private lemma rayRel_of_idealClass_eq {F : Type} [Field F] [NumberField F] {𝔣 𝔠 𝔞 : Ideal (𝓞 F)}
    (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞)
    (𝔪 : Modulus F) (hmfin : 𝔪.finitePart = 𝔣)
    (hmreal : ∀ (w : InfinitePlace F) (hw : w.IsReal), ⟨w, hw⟩ ∈ 𝔪.infinitePart)
    {I𝔠 I𝔞 : integralIdealsPrimeTo 𝔪} (hI𝔠 : (I𝔠 : Ideal (𝓞 F)) = 𝔠)
    (hI𝔞 : (I𝔞 : Ideal (𝓞 F)) = 𝔞) (heq : idealClass 𝔪 I𝔠 = idealClass 𝔪 I𝔞) :
    RayRel F 𝔣 𝔠 𝔞 := by
  have hmem : NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support I𝔠 *
      (NumberFieldArithmetic.integralIdealsAwayHom F 𝔪.support I𝔞)⁻¹ ∈ ray 𝔪 := by
    rw [← rayClassMk_eq_one_iff, map_mul, map_inv, ← idealClass_apply, ← idealClass_apply]
    exact mul_inv_eq_one.mpr heq
  obtain ⟨x, hx_congr, hx_eq⟩ := mem_ray_iff.mp hmem
  have hfrac : (𝔠 : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := congrArg Units.val hx_eq
    rw [coe_toPrincipalIdeal, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
      Units.val_inv_eq_inv_val,
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
      TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom,
      hI𝔠, hI𝔞] at h1
    have h𝔞_ne : (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
      exact h𝔞.1
    calc (𝔠 : FractionalIdeal (𝓞 F)⁰ F)
        = ((𝔠 : FractionalIdeal (𝓞 F)⁰ F) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
            (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := (inv_mul_cancel_right₀ h𝔞_ne _).symm
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [h1]
  obtain ⟨𝔟, x₀, _h𝔟, hx₀0, hx₀1, hx₀pos, h𝔞𝔟⟩ := exists_complement h𝔣 h𝔞
  have h𝔠𝔟 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((x : F) * (x₀ : F)) =
      ((𝔠 * 𝔟 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ((x : F) * (x₀ : F))
        = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) *
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (x₀ : F) := by
          rw [map_mul]
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) *
          ((Ideal.span {x₀} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [FractionalIdeal.coeIdeal_span_singleton]
      _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) *
          ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) * (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) := by
          rw [← h𝔞𝔟, FractionalIdeal.coeIdeal_mul]
      _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F)) *
          (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by ring
      _ = (𝔠 : FractionalIdeal (𝓞 F)⁰ F) * (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by rw [← hfrac]
      _ = ((𝔠 * 𝔟 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [← FractionalIdeal.coeIdeal_mul]
  have hmem_sp : (x : F) * (x₀ : F) ∈ ((𝔠 * 𝔟 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← h𝔠𝔟]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨ξ, -, hξ_eq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hmem_sp
  have hx₀F : (x₀ : F) ≠ 0 := by exact_mod_cast hx₀0
  let ux₀ : Fˣ := Units.mk0 (x₀ : F) hx₀F
  have hux₀_mem : ux₀ ∈ Ideal.congruenceSubgroup 𝔣 F h𝔣 :=
    (Ideal.mem_congruenceSubgroup_iff_sub_one_mem (m := 𝔣) (hm := h𝔣)
      (a := x₀) rfl).mpr hx₀1
  have hx_mem : x ∈ Ideal.congruenceSubgroup 𝔣 F h𝔣 :=
    @Ideal.congruenceSubgroup_antitone (𝓞 F) _ _ F _ _ _ 𝔣 𝔪.finitePart h𝔣 𝔪.finitePart_ne_bot
      (Ideal.dvd_iff_le.mpr hmfin.le) x (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp hx_congr).1
  have hξ0 : ξ ≠ 0 := by
    intro h0
    have := mul_ne_zero x.ne_zero hx₀F
    rw [← hξ_eq, h0, map_zero] at this
    exact this rfl
  let uξ : Fˣ := Units.mk0 (algebraMap (𝓞 F) F ξ)
    (mt (fun h ↦ RingOfIntegers.coe_injective (h.trans (map_zero _).symm)) hξ0)
  have huξ_eq : uξ = x * ux₀ := Units.ext (by simp [uξ, ux₀, hξ_eq])
  have huξ_mem : uξ ∈ Ideal.congruenceSubgroup 𝔣 F h𝔣 := by
    rw [huξ_eq]
    exact mul_mem hx_mem hux₀_mem
  have hξ1 : ξ - 1 ∈ 𝔣 :=
    (Ideal.mem_congruenceSubgroup_iff_sub_one_mem (m := 𝔣) (hm := h𝔣)
      (x := uξ) (a := ξ) rfl).mp huξ_mem
  have hxpos : ∀ σ : F →+* ℝ, 0 < σ (x : F) := by
    intro σ
    let φ : F →+* ℂ := Complex.ofRealHom.comp σ
    have hφ : ComplexEmbedding.IsReal φ := ComplexEmbedding.isReal_iff.mpr (by
      ext a; simp [φ])
    let w : InfinitePlace F := InfinitePlace.mk φ
    have hwR : w.IsReal := InfinitePlace.isReal_mk_iff.mpr hφ
    have hpos_w := hx_congr.pos (w := ⟨w, hwR⟩) (hmreal w hwR)
    have hemb : InfinitePlace.embedding_of_isReal hwR (x : F) = σ (x : F) := by
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply hwR (x : F),
        InfinitePlace.embedding_mk_eq_of_isReal hφ]
      rfl
    rwa [hemb] at hpos_w
  exact ⟨x₀, ξ, hx₀0, hξ0, hx₀1, hξ1, fun σ ↦ ⟨hx₀pos σ, by
    have hξF : (ξ : F) = (x : F) * (x₀ : F) := hξ_eq
    rw [hξF, map_mul]
    exact mul_pos (hxpos σ) (hx₀pos σ)⟩, by
      refine FractionalIdeal.coeIdeal_injective (K := F) ?_
      dsimp only
      rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton]
      calc FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F x₀) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)
          = (𝔠 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (x₀ : F) := mul_comm _ _
        _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (x : F) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F)) *
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (x₀ : F) := by rw [← hfrac]
        _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((x : F) * (x₀ : F)) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by
              rw [mul_right_comm, ← map_mul]
        _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F ξ) * (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by
              rw [hξ_eq]⟩

end Helpers

theorem exists_degOne_prime_in_rayClass (F : Type) [Field F] [NumberField F]
    (𝔣 𝔞 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) (W : Finset (𝓞 F)) (B : ℕ)
    (hW : ∀ x ∈ W, x ≠ 0) :
    ∃ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime ∧ (Ideal.absNorm 𝔠).Prime ∧ B < Ideal.absNorm 𝔠 ∧
      CoprimeTo F 𝔣 𝔠 ∧ RayRel F 𝔣 𝔠 𝔞 ∧ ∀ x ∈ W, x ∉ 𝔠 := by
  classical
  let 𝔪 : Modulus F := ⟨𝔣, h𝔣, Finset.univ⟩
  let H := rayClassField 𝔪
  have hI𝔞_mem : 𝔞 ∈ integralIdealsPrimeTo 𝔪 :=
    Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔞.1, h𝔞.2⟩)
  let I𝔞 : integralIdealsPrimeTo 𝔪 := ⟨𝔞, hI𝔞_mem⟩
  let σ₀ : H ≃ₐ[F] H :=
    rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪) (idealClass 𝔪 I𝔞)
  let ιF : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let : Algebra F (AlgebraicClosure ℚ) := ιF.toRingHom.toAlgebra
  have : IsScalarTower ℚ F (AlgebraicClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ιF.commutes x).symm
  let ιH : H →ₐ[F] AlgebraicClosure ℚ := IsAlgClosed.lift
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := (ιH.restrictScalars ℚ).fieldRange
  have : FiniteDimensional ℚ E :=
    (AlgEquiv.ofInjectiveField (ιH.restrictScalars ℚ)).toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ E (AlgebraicClosure ℚ)
  have : NumberField M := NumberField.of_module_finite ℚ M
  have : IsGalois ℚ M := ⟨⟩
  let g₀ : H →ₐ[ℚ] M :=
    (ιH.restrictScalars ℚ).codRestrict M.toSubalgebra fun x ↦
      (IntermediateField.le_normalClosure E) ⟨x, rfl⟩
  let f₀ : F →ₐ[ℚ] M := g₀.comp (IsScalarTower.toAlgHom ℚ F H)
  let : Algebra F M := f₀.toRingHom.toAlgebra
  have : IsScalarTower ℚ F M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (f₀.commutes x).symm
  have : Normal F M := Normal.tower_top_of_normal ℚ F M
  let g : H →ₐ[F] M :=
    { toRingHom := g₀.toRingHom
      commutes' := fun _ ↦ rfl }
  obtain ⟨σtilde, hσtilde⟩ := AlgHom.restrictNormalHom_surjective g σ₀
  let σM : M ≃ₐ[ℚ] M := σtilde.restrictScalars ℚ
  let N₀ : ℕ := max B (Ideal.absNorm 𝔣 * ∏ x ∈ W, Ideal.absNorm (Ideal.span {x}))
  let badSet : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    ⋃ k ∈ Finset.Iic N₀, {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal = k}
  have hbad_fin : badSet.Finite := by
    refine (Finset.Iic N₀).finite_toSet.biUnion fun k _ ↦ ?_
    refine (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 ℚ) k).preimage ?_
    intro v₁ _ v₂ _ hv
    exact HeightOneSpectrum.ext hv
  have hinf := (NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ M (ConjClasses.mk σM)).sdiff hbad_fin
  obtain ⟨v, hv_frob, hv_not_bad⟩ := hinf.nonempty
  set p : ℕ := Ideal.absNorm v.asIdeal
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_absNorm_asIdeal v
  have hp_gt : N₀ < p := by
    by_contra! hle
    exact hv_not_bad (Set.mem_biUnion (Finset.mem_Iic.mpr hle) rfl)
  obtain ⟨Q, hFrobM⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
  let P : Ideal (𝓞 M) := Q.val
  have hP_prime : P.IsPrime := Q.property.1
  have hP_over : P.LiesOver v.asIdeal := Q.property.2
  let φHM : 𝓞 H →+* 𝓞 M := RingOfIntegers.mapRingHom g.toRingHom
  let 𝔚 : Ideal (𝓞 H) := Ideal.comap φHM P
  let 𝔠 : Ideal (𝓞 F) := Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) 𝔚
  have h𝔚_prime : 𝔚.IsPrime := Ideal.IsPrime.comap _
  have h𝔠_prime : 𝔠.IsPrime := Ideal.IsPrime.comap _
  have hcomp_eq : φHM.comp ((algebraMap (𝓞 F) (𝓞 H)).comp (algebraMap (𝓞 ℚ) (𝓞 F))) =
      algebraMap (𝓞 ℚ) (𝓞 M) := by
    ext q
    change ((φHM (algebraMap (𝓞 F) (𝓞 H) (algebraMap (𝓞 ℚ) (𝓞 F) q)) : M) : AlgebraicClosure ℚ) =
      ((algebraMap (𝓞 ℚ) (𝓞 M) q : M) : AlgebraicClosure ℚ)
    have hsub : g (algebraMap F H (algebraMap ℚ F q)) = algebraMap ℚ M q := by
      change g₀ (algebraMap F H (algebraMap ℚ F q)) = algebraMap ℚ M q
      rw [← IsScalarTower.algebraMap_apply ℚ F H, g₀.commutes]
    exact congrArg Subtype.val hsub
  have h𝔠_under : 𝔠.under (𝓞 ℚ) = v.asIdeal := by
    rw [Ideal.under_def, Ideal.comap_comap, Ideal.comap_comap, hcomp_eq]
    exact hP_over.over.symm
  have h𝔠_lies : 𝔠.LiesOver v.asIdeal := ⟨h𝔠_under.symm⟩
  have h𝔠_bot : 𝔠 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot 𝔠
  have hP_under : P.under (𝓞 ℚ) = v.asIdeal := hP_over.over.symm
  have hcard_P : Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) = p := by
    rw [hP_under, ← absNorm_eq_natCard v.ne_bot]
  have hcard_v : Nat.card (𝓞 ℚ ⧸ v.asIdeal) = p :=
    (absNorm_eq_natCard v.ne_bot).symm
  have hpowF : ∀ x : 𝓞 F, x ^ p - x ∈ 𝔠 := by
    intro x
    let z : 𝓞 M := φHM (algebraMap (𝓞 F) (𝓞 H) x)
    have hfix : σM • z = z := by
      apply Subtype.ext
      change algebraMap (𝓞 M) M (σM • z) = (z : M)
      rw [NumberField.algebraMap_smul_eq_apply]
      change σtilde (g (algebraMap F H (x : F))) = g (algebraMap F H (x : F))
      rw [AlgHom.commutes, σtilde.commutes]
    have hmemP := hFrobM z
    change σM • z - z ^ Nat.card (𝓞 ℚ ⧸ P.under (𝓞 ℚ)) ∈ P at hmemP
    rw [hcard_P, hfix] at hmemP
    have hmemP' : z ^ p - z ∈ P := by
      simpa only [neg_sub] using P.neg_mem hmemP
    simpa only [𝔠, 𝔚, Ideal.mem_comap, map_sub, map_pow] using hmemP'
  have : Finite (𝓞 F ⧸ 𝔠) := Ideal.finiteQuotientOfFreeOfNeBot 𝔠 h𝔠_bot
  have hcomap_eq : Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) 𝔠 = v.asIdeal := h𝔠_under
  have hcard_comap : Nat.card (𝓞 ℚ ⧸ Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) 𝔠) = p := by
    rw [hcomap_eq, hcard_v]
  have : Finite (𝓞 ℚ ⧸ Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) 𝔠) := by
    rw [hcomap_eq]
    exact Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let _ : Fintype (𝓞 F ⧸ 𝔠) := Fintype.ofFinite _
  let _ : Fintype (𝓞 ℚ ⧸ Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 F)) 𝔠) := Fintype.ofFinite _
  have : 𝔠.IsMaximal := h𝔠_prime.isMaximal h𝔠_bot
  have hle_card : p ≤ Nat.card (𝓞 F ⧸ 𝔠) := by
    rw [← hcard_comap, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ Ideal.algebraMap_quotient_injective
  have hnorm_𝔠 : Ideal.absNorm 𝔠 = p := by
    rw [absNorm_eq_natCard h𝔠_bot]
    exact card_quotient_eq_of_forall_pow 𝔠 hp.one_lt hpowF hle_card
  have hB_lt : B < Ideal.absNorm 𝔠 := lt_of_le_of_lt (le_max_left _ _) (hnorm_𝔠 ▸ hp_gt)
  have hprod_pos : 0 < Ideal.absNorm 𝔣 * ∏ x ∈ W, Ideal.absNorm (Ideal.span {x}) := by
    refine mul_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔣)) ?_
    refine Finset.prod_pos fun x hx ↦ ?_
    refine Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ?_)
    simpa [Ideal.span_singleton_eq_bot] using hW x hx
  have hN_lt : Ideal.absNorm 𝔣 * ∏ x ∈ W, Ideal.absNorm (Ideal.span {x}) < p :=
    lt_of_le_of_lt (le_max_right _ _) hp_gt
  have h𝔠_cop : 𝔠 ⊔ 𝔣 = ⊤ := by
    by_contra hne
    have hle : 𝔣 ≤ 𝔠 := sup_eq_left.mp (‹𝔠.IsMaximal›.eq_of_le hne le_sup_left).symm
    have hdvd : p ∣ Ideal.absNorm 𝔣 := hnorm_𝔠 ▸ Ideal.absNorm_dvd_absNorm_of_le hle
    have h𝔣_pos : 0 < Ideal.absNorm 𝔣 :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔣)
    have hle1 : p ≤ Ideal.absNorm 𝔣 := Nat.le_of_dvd h𝔣_pos hdvd
    have hle2 : Ideal.absNorm 𝔣 ≤ Ideal.absNorm 𝔣 * ∏ x ∈ W, Ideal.absNorm (Ideal.span {x}) :=
      Nat.le_mul_of_pos_right _ (Finset.prod_pos fun x hx ↦ Nat.pos_of_ne_zero
        (mt Ideal.absNorm_eq_zero_iff.mp (by simpa [Ideal.span_singleton_eq_bot] using hW x hx)))
    omega
  have hW_not : ∀ x ∈ W, x ∉ 𝔠 := by
    intro x hx hxc
    have hdvd : p ∣ Ideal.absNorm (Ideal.span {x}) :=
      hnorm_𝔠 ▸ Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem 𝔠).mpr hxc)
    have hx_pos : 0 < Ideal.absNorm (Ideal.span {x}) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (by
        simpa [Ideal.span_singleton_eq_bot] using hW x hx))
    have hle1 : p ≤ Ideal.absNorm (Ideal.span {x}) := Nat.le_of_dvd hx_pos hdvd
    have hle_prod : Ideal.absNorm (Ideal.span {x}) ≤ ∏ y ∈ W, Ideal.absNorm (Ideal.span {y}) :=
      Finset.single_le_prod (f := fun y ↦ Ideal.absNorm (Ideal.span {y}))
        (fun y hy ↦ Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (by
          simpa [Ideal.span_singleton_eq_bot] using hW y hy))) hx
    have hle2 : ∏ y ∈ W, Ideal.absNorm (Ideal.span {y}) ≤
        Ideal.absNorm 𝔣 * ∏ y ∈ W, Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔣))
    omega
  have hI𝔠_mem : 𝔠 ∈ integralIdealsPrimeTo 𝔪 :=
    Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr ⟨h𝔠_bot, h𝔠_cop⟩)
  let I𝔠 : integralIdealsPrimeTo 𝔪 := ⟨𝔠, hI𝔠_mem⟩
  have h𝔚_lies : 𝔚.LiesOver (I𝔠 : Ideal (𝓞 F)) := ⟨rfl⟩
  have hFrobH₀ : IsArithFrobAt (𝓞 F) σ₀ 𝔚 := by
    intro y
    change σ₀ • y - y ^ Nat.card (𝓞 F ⧸ 𝔚.under (𝓞 F)) ∈ 𝔚
    have hunder : 𝔚.under (𝓞 F) = 𝔠 := rfl
    rw [hunder, ← absNorm_eq_natCard h𝔠_bot, hnorm_𝔠]
    rw [Ideal.mem_comap, map_sub, map_pow]
    have hcomm : φHM (σ₀ • y) = σM • φHM y := by
      apply Subtype.ext
      change g (algebraMap (𝓞 H) H (σ₀ • y)) = algebraMap (𝓞 M) M (σM • φHM y)
      rw [NumberField.algebraMap_smul_eq_apply, NumberField.algebraMap_smul_eq_apply]
      change g (σ₀ y) = σtilde (g y)
      rw [← hσtilde, AlgHom.restrictNormalHom_commutes]
    rw [hcomm, ← hcard_P]
    exact hFrobM (φHM y)
  have hFrobH₁ : IsArithFrobAt (𝓞 F)
      (rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪) (idealClass 𝔪 I𝔠)) 𝔚 :=
    isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) I𝔠 𝔚
  have hur : Algebra.IsUnramifiedAt (𝓞 F) 𝔚 :=
    (isAdmissibleModulus_rayClassField 𝔪).isUnramifiedAt_of_integralIdealsPrimeTo I𝔠 𝔚
  have hgal_eq : rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪) (idealClass 𝔪 I𝔠) = σ₀ := by
    change (MulSemiringAction.toAlgHom (𝓞 F) (𝓞 H) _).IsArithFrobAt 𝔚 at hFrobH₁
    change (MulSemiringAction.toAlgHom (𝓞 F) (𝓞 H) σ₀).IsArithFrobAt 𝔚 at hFrobH₀
    have hQ' := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hFrobH₁ hFrobH₀
      (by exact Ideal.primeCompl_le_nonZeroDivisors 𝔚)
    apply (galRestrict (𝓞 F) F H (𝓞 H)).injective
    ext y
    have hQ'' := congrArg (algebraMap (𝓞 H) H)
      (congrArg (fun f : (𝓞 H) →ₐ[𝓞 F] (𝓞 H) => f y) hQ')
    rw [MulSemiringAction.toAlgHom_apply, MulSemiringAction.toAlgHom_apply,
      NumberField.algebraMap_smul_eq_apply, NumberField.algebraMap_smul_eq_apply] at hQ''
    simpa [galRestrict_apply, algebraMap_galRestrict_apply] using hQ''
  have hclass_eq : idealClass 𝔪 I𝔠 = idealClass 𝔪 I𝔞 := by
    refine (rayClassArtinEquiv 𝔪).injective ?_
    simp only [σ₀, ← rayClassArtinEquiv_apply] at hgal_eq
    exact hgal_eq
  have hrel : RayRel F 𝔣 𝔠 𝔞 :=
    rayRel_of_idealClass_eq h𝔣 h𝔞 𝔪 rfl (fun _ _ ↦ Finset.mem_univ _) rfl rfl hclass_eq
  exact ⟨𝔠, h𝔠_prime, hnorm_𝔠 ▸ hp, hB_lt, ⟨h𝔠_bot, h𝔠_cop⟩, hrel, hW_not⟩

end GlobalTheory.CompanionTheory.DegOneRay
