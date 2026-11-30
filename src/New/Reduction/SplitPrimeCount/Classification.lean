module

public import Lib.General.NumberTheory.ImaginaryQuadraticField
public import New.Reduction.Data.GeneralFieldsAndPlaces
public import New.Reduction.Data.SplitPrimes
import Mathlib.Dynamics.Newton
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.LinearDisjoint
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Global.Cyclotomic.RayClass

/-!
# `L-a1`: Quadratic Base-Change Character Classification for Level `Q_lev = (d * q₀^(s+6))^2`

For a finite Galois extension `K / ℚ` containing `ℚ(ζ_{q₀})` (`16 ∣ q₀`) with
`K ∩ ℚ(ζ_∞) = ℚ(ζ_{q₀})`, an odd prime `d ∤ q₀`, and `Q_lev = (d * q₀^(s+6))^2`, every Dirichlet
character `ξ : DirichletCharacter ℂ Q_lev` whose base-change `χ = alpogeDirichletBaseChange K ξ`
satisfies `χ ^ 2 = 1` lies in `{1, ψ₂, χ_d, ψ₂ * χ_d}`, where:
* `ψ₂ = fixedQuadraticHecke K q₀` is the unique nontrivial quadratic character factoring through
  `K(ζ_{2^{v+1}})/K` (`v = v₂(q₀) ≥ 4`, fixed independently of `d` and `s`);
* `χ_d = alpogeDirichletBaseChange K ((New.chiK d).ringHomComp (algebraMap ℤ ℂ))` is the
  quadratic base-change of the Legendre symbol modulo `d` (which equals `χ_{-d}` when `d ≡ 7 (mod 8)`).

We also record `kerBaseChangeCard_eq_totient` (`# {ξ mod Q_lev | ξ ∘ N_K = 1} = φ(q₀)`).
-/

@[expose] public section

noncomputable section

open Complex Filter Set NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  GroundTheory.Global TauCeti.GlobalNumberFields DirichletCharacter Polynomial
open scoped NumberField BigOperators ComplexConjugate Classical AdicCompletionExtension

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace New.General.SplitPrimeCount

/-! ### Norm homomorphism to `(ZMod q)ˣ` and level invariance -/

/-- Norm homomorphism `C_K →* (ZMod q)ˣ` underlying `New.General.alpogeDirichletBaseChange K`. -/
def ideleClassNormMod (K : Type) [Field K] [NumberField K] (q : ℕ) [NeZero q] :
    GroundTheory.Global.IdeleClassGroup K →* (ZMod q)ˣ :=
  (ratModulusEquivZMod q (NeZero.ne q)).toMonoidHom.comp
    ((rayClassQuotient (ratModulus q (NeZero.ne q))).comp
      ((ideleClassNormMap ℚ K).toMonoidHom.comp
        (New.Tower.alpogeIdeleClassEquiv K).toMonoidHom))

@[simp]
theorem coe_alpogeDirichletBaseChange_apply {K : Type} [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : GroundTheory.Global.IdeleClassGroup K) :
    ((New.General.alpogeDirichletBaseChange K χ c : Circle) : ℂ) =
      χ ((ideleClassNormMod K q c : (ZMod q)ˣ) : ZMod q) :=
  rfl

/-- Compatibility of `ideleClassNormMod` with lowering the modulus `d ∣ q`. -/
theorem unitsMap_ideleClassNormMod {K : Type} [Field K] [NumberField K]
    {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q)
    (c : GroundTheory.Global.IdeleClassGroup K) :
    ZMod.unitsMap hd (ideleClassNormMod K q c) = ideleClassNormMod K d c := by
  have hm : ratModulus d (NeZero.ne d) ∣ ratModulus q (NeZero.ne q) :=
    ratModulus_dvd_ratModulus_iff.mpr hd
  dsimp only [ideleClassNormMod, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  symm
  rw [← classMap_rayClassQuotient hm, ratModulusEquivZMod_classMap hm]

/-- Lifting a Dirichlet character along `d ∣ q` preserves `alpogeDirichletBaseChange`. -/
theorem alpogeDirichletBaseChange_changeLevel {K : Type} [Field K] [NumberField K]
    {d q : ℕ} [NeZero d] [NeZero q] (hd : d ∣ q) (χ : DirichletCharacter ℂ d) :
    New.General.alpogeDirichletBaseChange K (DirichletCharacter.changeLevel hd χ) =
      New.General.alpogeDirichletBaseChange K χ := by
  ext c
  change ((New.General.alpogeDirichletBaseChange K (DirichletCharacter.changeLevel hd χ) c : Circle) : ℂ) =
    ((New.General.alpogeDirichletBaseChange K χ c : Circle) : ℂ)
  rw [coe_alpogeDirichletBaseChange_apply, coe_alpogeDirichletBaseChange_apply,
    ← unitsMap_ideleClassNormMod hd c]
  exact DirichletCharacter.changeLevel_eq_cast_of_dvd χ hd (ideleClassNormMod K q c)

/-- Value of `ideleClassNormMod K q` on a finite uniformizer embedding at a prime `v ∤ q`. -/
private lemma ideleClassNormMod_finiteEmbedding {K : Type} [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (v : HeightOneSpectrum (𝓞 K)) (hv : (q : 𝓞 K) ∉ v.asIdeal)
    (ϖ : (v.adicCompletion K)ˣ)
    (hϖ : Valued.v (ϖ : v.adicCompletion K) = WithZero.exp (-1 : ℤ)) :
    ((ideleClassNormMod K q
        (GroundTheory.Global.IdeleClassGroup.mk K
          (GroundTheory.Global.IdeleGroup.finiteEmbedding v ϖ)) : (ZMod q)ˣ) : ZMod q) =
      Ideal.absNorm v.asIdeal := by
  have hq : q ≠ 0 := NeZero.ne q
  have hfin_eq : GroundTheory.Global.IdeleGroup.finiteEmbedding v ϖ =
      NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v ϖ := by
    apply Units.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext; funext w; rfl
  have hv₀_prime : (v.asIdeal.under (𝓞 ℚ)).IsPrime := Ideal.IsPrime.under (𝓞 ℚ) v.asIdeal
  have hv₀_ne_bot : v.asIdeal.under (𝓞 ℚ) ≠ ⊥ := by
    intro hbot
    have hnorm_ne : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
    have hmem : (Ideal.absNorm v.asIdeal : 𝓞 ℚ) ∈ v.asIdeal.under (𝓞 ℚ) := by
      change algebraMap (𝓞 ℚ) (𝓞 K) (Ideal.absNorm v.asIdeal : 𝓞 ℚ) ∈ v.asIdeal
      simpa using Ideal.absNorm_mem v.asIdeal
    rw [hbot, Ideal.mem_bot] at hmem
    exact hnorm_ne (by exact_mod_cast hmem)
  let v₀ : HeightOneSpectrum (𝓞 ℚ) := ⟨v.asIdeal.under (𝓞 ℚ), hv₀_prime, hv₀_ne_bot⟩
  have : v.asIdeal.LiesOver v₀.asIdeal := ⟨rfl⟩
  have hv₀_not_mem : (q : 𝓞 ℚ) ∉ v₀.asIdeal := fun h ↦ hv (by
    change algebraMap (𝓞 ℚ) (𝓞 K) (q : 𝓞 ℚ) ∈ v.asIdeal at h
    simpa using h)
  have hnorm_idele : ideleClassNormMap ℚ K
      ((New.Tower.alpogeIdeleClassEquiv K)
        (GroundTheory.Global.IdeleClassGroup.mk K
          (GroundTheory.Global.IdeleGroup.finiteEmbedding v ϖ))) =
      (NumberField.IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v₀
        (TauCeti.Algebra.normUnits (v₀.adicCompletion ℚ) ϖ) :
          NumberField.IdeleClassGroup (𝓞 ℚ) ℚ) := by
    rw [New.Tower.alpogeIdeleClassEquiv_mk, hfin_eq, QuotientGroup.mk'_apply,
      ideleClassNormMap_mk, ideleNormMap_ofAdicCompletion v₀ v]
  dsimp only [ideleClassNormMod, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ContinuousMonoidHom.coe_toMonoidHom]
  change ((ratModulusEquivZMod q hq (rayClassQuotient (ratModulus q hq)
      (ideleClassNormMap ℚ K (New.Tower.alpogeIdeleClassEquiv K
        (GroundTheory.Global.IdeleClassGroup.mk K
          (GroundTheory.Global.IdeleGroup.finiteEmbedding v ϖ))))) : (ZMod q)ˣ) : ZMod q) = _
  rw [hnorm_idele]
  have hmem_congr : NumberField.IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v₀
      (TauCeti.Algebra.normUnits (v₀.adicCompletion ℚ) ϖ) ∈
      ideleCongrOneSubgroup (ratModulus q hq) := by
    rw [mem_ideleCongrOneSubgroup_iff]
    refine ⟨fun v' hv' ↦ ?_, fun w _ ↦ ?_⟩
    · have hne : v' ≠ v₀ := fun he ↦ hv₀_not_mem (by
        rw [he, ratModulus_finitePart] at hv'; exact Ideal.dvd_span_singleton.mp hv')
      simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hne]
    · simp [NumberField.InfinitePlace.ideleInfiniteCoord_ofAdicCompletion]
  rw [rayClassQuotient_mk_of_mem hmem_congr]
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 ℚ ⧸ v₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₀.ne_bot
  set f := v.asIdeal.inertiaDeg (𝓞 ℚ)
  have hvalN : Valued.v (Algebra.norm (v₀.adicCompletion ℚ) (ϖ : v.adicCompletion K)) =
      WithZero.exp (-(f : ℤ)) := by
    have hval : Valued.v (Algebra.norm (v₀.adicCompletion ℚ) (ϖ : v.adicCompletion K)) =
        Valued.v (ϖ : v.adicCompletion K) ^ f := by
      simpa only [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
        TauCeti.inertiaDegree_def, HeightOneSpectrum.finrank_residueField_adicCompletion,
        inv_pow, inv_inj] using
        TauCeti.normalizedValuationWithZero_norm (K := v₀.adicCompletion ℚ) (ϖ : v.adicCompletion K)
    rw [hval, hϖ, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
  have hprimeTo : v₀.asIdeal ^ f ∈ integralIdealsPrimeTo (ratModulus q hq) :=
    pow_mem (asIdeal_mem_integralIdealsPrimeTo_ratModulus_iff.mpr hv₀_not_mem) f
  let I : integralIdealsPrimeTo (ratModulus q hq) := ⟨v₀.asIdeal ^ f, hprimeTo⟩
  have hfrac_eq : rayClassMk (ratModulus q hq)
      ⟨FiniteAdeleRing.toFractionalIdeal (NumberField.IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ
        (NumberField.IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v₀
          (TauCeti.Algebra.normUnits (v₀.adicCompletion ℚ) ϖ))),
        toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hmem_congr⟩ =
      idealClass (ratModulus q hq) I := by
    rw [idealClass_apply]
    refine congrArg (rayClassMk (ratModulus q hq)) (Subtype.ext (Units.ext ?_))
    simp only [NumberField.IdeleGroup.toFiniteIdele_ofAdicCompletion,
      FiniteAdeleRing.toFractionalIdeal_unitsOfAdicCompletion, TauCeti.Algebra.coe_normUnits, hvalN,
      WithZero.log_exp, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val,
      HeightOneSpectrum.coe_unitOfPrime]
    rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
    simp [I, FractionalIdeal.coeIdeal_pow]
  rw [hfrac_eq, coe_ratModulusEquivZMod_idealClass]
  have hnorm_eq : Ideal.absNorm (I : Ideal (𝓞 ℚ)) = Ideal.absNorm v.asIdeal := by
    change Ideal.absNorm (v₀.asIdeal ^ f) = Ideal.absNorm v.asIdeal
    rw [map_pow]
    simpa only [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm] using
      (HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg
        (K := ℚ) (L := K) v₀ v).symm
  rw [hnorm_eq]

/-! ### Exact norm range `(ideleClassNormMod K q).range = ker((ZMod q)ˣ →* (ZMod q₀)ˣ)` -/

/-- Galois lift inside a compositum `K ⊔ B` over `ℚ`: if `K ⊓ B ≤ C ≤ K, B` and `σ_B ∈ Gal(B/ℚ)`
fixes `C`, then `(1, σ_B)` lifts to `τ ∈ Gal((K ⊔ B)/ℚ)`. -/
private lemma exists_algEquiv_sup_restrictNormal {K B C : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [FiniteDimensional ℚ B] [IsGalois ℚ B]
    [FiniteDimensional ℚ C] [IsGalois ℚ C]
    (hCK : C ≤ K) (hCB : C ≤ B) (hinf : K ⊓ B ≤ C)
    (σ_B : B ≃ₐ[ℚ] B) (hσC : ∀ c : C, (σ_B ⟨c.1, hCB c.2⟩ : ℂ) = c.1) :
    ∃ τ : ↥(K ⊔ B) ≃ₐ[ℚ] ↥(K ⊔ B),
      (∀ k : K, (τ ⟨k.1, (le_sup_left : K ≤ K ⊔ B) k.2⟩ : ℂ) = k.1) ∧
      (∀ b : B, (τ ⟨b.1, (le_sup_right : B ≤ K ⊔ B) b.2⟩ : ℂ) = (σ_B b).1) := by
  let L := ↥(K ⊔ B)
  let : Algebra K L := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra B L := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra C K := (IntermediateField.inclusion hCK).toAlgebra
  have : IsScalarTower ℚ C K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra C B := (IntermediateField.inclusion hCB).toAlgebra
  have : IsScalarTower ℚ C B := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra C L := (IntermediateField.inclusion (hCK.trans le_sup_left)).toAlgebra
  have : IsScalarTower ℚ C L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower C K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower C B L := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K B
  have : FiniteDimensional C L := FiniteDimensional.right ℚ C L
  have : FiniteDimensional C K := FiniteDimensional.right ℚ C K
  have : FiniteDimensional C B := FiniteDimensional.right ℚ C B
  have : IsGalois C B := IsGalois.tower_top_of_isGalois ℚ C B
  let A_C : IntermediateField C L := (IsScalarTower.toAlgHom C K L).fieldRange
  let B_C : IntermediateField C L := (IsScalarTower.toAlgHom C B L).fieldRange
  have hmem_A (x : L) : x ∈ A_C ↔ (x : ℂ) ∈ K :=
    ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
  have hmem_B (x : L) : x ∈ B_C ↔ (x : ℂ) ∈ B :=
    ⟨fun ⟨b, hb⟩ ↦ hb ▸ b.2, fun hx ↦ ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩⟩
  have hsup_top : B_C ⊔ A_C = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let S : IntermediateField ℚ ℂ := (B_C ⊔ A_C).restrictScalars ℚ |>.map (K ⊔ B).val
    have hK_le : K ≤ S := fun a ha ↦
      ⟨⟨a, (le_sup_left : K ≤ K ⊔ B) ha⟩,
        (le_sup_right : A_C ≤ B_C ⊔ A_C) ((hmem_A _).2 ha), rfl⟩
    have hB_le : B ≤ S := fun b hb ↦
      ⟨⟨b, (le_sup_right : B ≤ K ⊔ B) hb⟩,
        (le_sup_left : B_C ≤ B_C ⊔ A_C) ((hmem_B _).2 hb), rfl⟩
    obtain ⟨y, hy, hyx⟩ := (sup_le hK_le hB_le) x.2
    exact Subtype.ext hyx ▸ hy
  have hinf_bot : B_C ⊓ A_C = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxB, hxA⟩
    have hxC : (x : ℂ) ∈ C := hinf ⟨(hmem_A x).1 hxA, (hmem_B x).1 hxB⟩
    exact IntermediateField.mem_bot.2 ⟨⟨x.1, hxC⟩, rfl⟩
  let heB : B ≃ₐ[C] B_C := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom C B L)
  have : IsGalois C B_C := heB.transfer_galois.1 inferInstance
  have : FiniteDimensional C B_C := heB.toLinearEquiv.finiteDimensional
  have : IsGalois A_C L := IsGalois.sup_right B_C A_C hsup_top
  have : FiniteDimensional A_C L := FiniteDimensional.right C A_C L
  have : IsGalois ℚ L := inferInstance
  let σ_B_C : B ≃ₐ[C] B :=
    { toEquiv := σ_B.toEquiv
      map_mul' := σ_B.map_mul
      map_add' := σ_B.map_add
      commutes' := fun c ↦ Subtype.ext (hσC c) }
  let σ_BC : B_C ≃ₐ[C] B_C := (AlgEquiv.autCongr heB).toMonoidHom σ_B_C
  have hsurj := IntermediateField.restrictRestrictAlgEquivMapHom_surjective B_C A_C hinf_bot
  obtain ⟨τ_A, hτ_A⟩ := hsurj σ_BC
  let τ : L ≃ₐ[ℚ] L := τ_A.restrictScalars ℚ
  refine ⟨τ, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hmem : (⟨x, (le_sup_left : K ≤ K ⊔ B) hx⟩ : L) ∈ A_C := (hmem_A _).mpr hx
    have hfix : τ_A ⟨x, (le_sup_left : K ≤ K ⊔ B) hx⟩ = ⟨x, (le_sup_left : K ≤ K ⊔ B) hx⟩ :=
      τ_A.commutes ⟨⟨x, (le_sup_left : K ≤ K ⊔ B) hx⟩, hmem⟩
    exact congrArg Subtype.val hfix
  · rintro ⟨b, hb⟩
    have hcomm_res : ((IntermediateField.restrictRestrictAlgEquivMapHom C B_C A_C L τ_A
        (heB ⟨b, hb⟩) : B_C) : L) = τ_A (heB ⟨b, hb⟩ : L) :=
      IntermediateField.restrictRestrictAlgEquivMapHom_apply B_C A_C τ_A (heB ⟨b, hb⟩)
    rw [hτ_A] at hcomm_res
    have hσ_val : (σ_BC (heB ⟨b, hb⟩) : L) = (heB (σ_B_C ⟨b, hb⟩) : L) := by
      change (heB (σ_B_C (heB.symm (heB ⟨b, hb⟩))) : L) = _
      rw [heB.symm_apply_apply]
    have hb_coe : ((heB ⟨b, hb⟩ : B_C) : L) = ⟨b, (le_sup_right : B ≤ K ⊔ B) hb⟩ := rfl
    have hσb_coe : ((heB (σ_B_C ⟨b, hb⟩) : B_C) : L) =
        ⟨(σ_B ⟨b, hb⟩ : ℂ), (le_sup_right : B ≤ K ⊔ B) (σ_B ⟨b, hb⟩).2⟩ := rfl
    calc (τ ⟨b, (le_sup_right : B ≤ K ⊔ B) hb⟩ : ℂ)
        = ((τ_A (heB ⟨b, hb⟩ : L) : L) : ℂ) := by rw [hb_coe]; rfl
      _ = ((σ_BC (heB ⟨b, hb⟩) : B_C) : ℂ) := (congrArg Subtype.val hcomm_res).symm
      _ = (σ_B ⟨b, hb⟩ : ℂ) := congrArg (fun z : L ↦ (z : ℂ)) (hσ_val.trans hσb_coe)

/-- For a finite Galois `K / ℚ` with `ℚ(ζ_{q₀}) ≤ K` and `K ⊓ ℚ(ζ_q) ≤ ℚ(ζ_{q₀})`, the norm
map `ideleClassNormMod K q` has image equal to `ker ((ZMod q)ˣ →* (ZMod q₀)ˣ)`. -/
theorem range_ideleClassNormMod_eq_ker (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hq : q₀ ∣ q)
    (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hdisj : K ⊓ New.General.cycloField_ℂ q ≤ New.General.cycloField_ℂ q₀) :
    (ideleClassNormMod K q).range = (ZMod.unitsMap hq).ker := by
  ext a
  constructor
  · rintro ⟨c, rfl⟩
    rw [MonoidHom.mem_ker, unitsMap_ideleClassNormMod hq]
    let C := New.General.cycloField_ℂ q₀
    let : Algebra C K := (IntermediateField.inclusion hC_le_K).toAlgebra
    have : IsScalarTower ℚ C K := IsScalarTower.of_algebraMap_eq' rfl
    let y := ideleClassNormMap C K (New.Tower.alpogeIdeleClassEquiv K c)
    have hnorm : ideleClassNormMap ℚ K (New.Tower.alpogeIdeleClassEquiv K c) =
        ideleClassNormMap ℚ C y := by
      rw [← TauCeti.GlobalNumberFields.ideleClassNormMap_comp ℚ C K]
      rfl
    have hmem_ray : ideleClassNormMap ℚ C y ∈ raySubgroup (ratModulus q₀ (NeZero.ne q₀)) := by
      rw [← TauCeti.ClassFieldTheory.range_ideleClassNormMap_eq_raySubgroup_ratModulus q₀ C]
      exact ⟨y, rfl⟩
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker] at hmem_ray
    change ratModulusEquivZMod q₀ (NeZero.ne q₀) (rayClassQuotient (ratModulus q₀ (NeZero.ne q₀))
      (ideleClassNormMap ℚ K (New.Tower.alpogeIdeleClassEquiv K c))) = 1
    rw [hnorm, hmem_ray, map_one]
  · intro ha
    rw [MonoidHom.mem_ker] at ha
    let B := New.General.cycloField_ℂ q
    let C := New.General.cycloField_ℂ q₀
    have hCB : C ≤ B := New.General.cycloField_ℂ_le_of_dvd hq
    let : Algebra C B := (IntermediateField.inclusion hCB).toAlgebra
    have : IsScalarTower ℚ C B := IsScalarTower.of_algebraMap_eq' rfl
    let σ_B : B ≃ₐ[ℚ] B := (IsCyclotomicExtension.Rat.galEquivZMod q B).symm a
    have hσC : σ_B.restrictNormal C = 1 := by
      refine (IsCyclotomicExtension.Rat.galEquivZMod q₀ C).injective ?_
      rw [IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply q B C hq σ_B, map_one]
      have ha' : IsCyclotomicExtension.Rat.galEquivZMod q B σ_B = a :=
        MulEquiv.apply_symm_apply _ _
      rwa [ha']
    have hσC' : ∀ c : C, (σ_B ⟨c.1, hCB c.2⟩ : ℂ) = c.1 := fun c ↦ by
      have h1 := AlgEquiv.restrictNormal_commutes σ_B C c
      rw [hσC, AlgEquiv.one_apply] at h1
      exact congrArg Subtype.val h1.symm
    obtain ⟨τ, hτK_pt, hτB_pt⟩ := exists_algEquiv_sup_restrictNormal hC_le_K hCB hdisj σ_B hσC'
    let L := ↥(K ⊔ B)
    let : Algebra K L := (IntermediateField.inclusion le_sup_left).toAlgebra
    have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' rfl
    let : Algebra B L := (IntermediateField.inclusion le_sup_right).toAlgebra
    have : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
    have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup K B
    have : NumberField L := ⟨⟩
    have : IsGalois ℚ L := inferInstance
    have hτK : τ.restrictNormal K = 1 := by
      apply AlgEquiv.ext; intro k
      have hcomm := AlgEquiv.restrictNormal_commutes τ K k
      exact Subtype.ext ((congrArg Subtype.val hcomm).trans (hτK_pt k))
    have hτB : τ.restrictNormal B = σ_B := by
      apply AlgEquiv.ext; intro b
      have hcomm := AlgEquiv.restrictNormal_commutes τ B b
      exact Subtype.ext ((congrArg Subtype.val hcomm).trans (hτB_pt b))
    let S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (q : 𝓞 ℚ) ∈ v.asIdeal}
    have hS_fin : S.Finite := by
      have hq_ne : Ideal.span {(q : 𝓞 ℚ)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast NeZero.ne q
      have hfin := Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 ℚ)
        (Ideal.absNorm (Ideal.span {(q : 𝓞 ℚ)}))
      refine (hfin.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset fun v hv ↦ ?_
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hq_ne))
        (map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hv))
    obtain ⟨v₀, hv₀_frob, hv₀_not⟩ :=
      ((NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk τ)).sdiff
        hS_fin).nonempty
    have hv₀_not_mem : (q : 𝓞 ℚ) ∉ v₀.asIdeal := hv₀_not
    have hv₀_K : v₀ ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K 1 := by
      have hsub := NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom
        (K := ℚ) (L := L) (M := K) (ConjClasses.mk τ) hv₀_frob
      rw [ConjClasses.map_mk] at hsub
      change v₀ ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ K
        (ConjClasses.mk (τ.restrictNormal K)) at hsub
      rwa [hτK, ← ConjClasses.one_eq_mk_one] at hsub
    have hv₀_B : v₀ ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ B (ConjClasses.mk σ_B) := by
      have hsub := NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom
        (K := ℚ) (L := L) (M := B) (ConjClasses.mk τ) hv₀_frob
      rw [ConjClasses.map_mk] at hsub
      change v₀ ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ B
        (ConjClasses.mk (τ.restrictNormal B)) at hsub
      rwa [hτB] at hsub
    obtain ⟨w_id, -, hw_prime, hw_lo⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral v₀.asIdeal (⊥ : Ideal (𝓞 K))
        (by rw [Ideal.under_bot]; exact bot_le)
    have hw_lo' : w_id.LiesOver v₀.asIdeal := ⟨hw_lo.symm⟩
    let w : HeightOneSpectrum (𝓞 K) :=
      ⟨w_id, hw_prime, Ideal.ne_bot_of_liesOver_of_ne_bot v₀.ne_bot w_id⟩
    have : w.asIdeal.LiesOver v₀.asIdeal := hw_lo'
    have hw_not_mem : (q : 𝓞 K) ∉ w.asIdeal := fun hmem ↦ hv₀_not_mem (by
      have h1 : algebraMap (𝓞 ℚ) (𝓞 K) (q : 𝓞 ℚ) ∈ w.asIdeal := by simpa using hmem
      exact (Ideal.mem_of_liesOver w.asIdeal v₀.asIdeal (q : 𝓞 ℚ)).mpr h1)
    have hw_f : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
      NumberField.Chebotarev.inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one hv₀_K w.asIdeal
    have hw_norm : Ideal.absNorm w.asIdeal = Ideal.absNorm v₀.asIdeal := by
      have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
      have : Finite (𝓞 ℚ ⧸ v₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₀.ne_bot
      have hpow := HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg
        (K := ℚ) (L := K) v₀ w
      simp only [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, hw_f, pow_one]
        at hpow
      exact hpow
    obtain ⟨⟨P, hP⟩, hσ_frob⟩ :=
      NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv₀_B
    have hP_prime : P.IsPrime := hP.1
    have hP_lo : P.LiesOver v₀.asIdeal := hP.2
    have hmod_a : ((a : (ZMod q)ˣ) : ZMod q) = Ideal.absNorm v₀.asIdeal := by
      have hiff := (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_absNorm v₀ hv₀_not_mem P σ_B).mp
        hσ_frob
      have ha' : IsCyclotomicExtension.Rat.galEquivZMod q B σ_B = a := MulEquiv.apply_symm_apply _ _
      rwa [ha'] at hiff
    obtain ⟨ϖ, hϖ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer w
    refine ⟨GroundTheory.Global.IdeleClassGroup.mk K
        (GroundTheory.Global.IdeleGroup.finiteEmbedding w ϖ), Units.ext ?_⟩
    rw [ideleClassNormMod_finiteEmbedding w hw_not_mem ϖ hϖ, hw_norm, ← hmod_a]

/-- Equivalence between trivial base-change and factoring through `q₀`. -/
lemma alpogeDirichletBaseChange_eq_one_iff (K : IntermediateField ℚ ℂ) [NumberField K]
    [IsGalois ℚ K] {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hq : q₀ ∣ q)
    (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hdisj : K ⊓ New.General.cycloField_ℂ q ≤ New.General.cycloField_ℂ q₀)
    (ξ : DirichletCharacter ℂ q) :
    New.General.alpogeDirichletBaseChange K ξ = 1 ↔ ξ.FactorsThrough q₀ := by
  have hrange := range_ideleClassNormMod_eq_ker K hq hC_le_K hdisj
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hq]
  constructor
  · intro h1 x hx
    have hx' : x ∈ (ideleClassNormMod K q).range := hrange.symm ▸ hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := congrArg (fun ψ : GroundTheory.Global.HeckeCharacter K ↦ ((ψ c : Circle) : ℂ)) h1
    change ξ ((ideleClassNormMod K q c : (ZMod q)ˣ) : ZMod q) = 1 at hc
    rw [MonoidHom.mem_ker, MulChar.toUnitHom_eq, Units.ext_iff]
    exact hc
  · intro hker
    ext c
    change ((New.General.alpogeDirichletBaseChange K ξ c : Circle) : ℂ) = 1
    rw [coe_alpogeDirichletBaseChange_apply]
    have hmem : ideleClassNormMod K q c ∈ (ZMod.unitsMap hq).ker := hrange ▸ ⟨c, rfl⟩
    have h1 := hker hmem
    rw [MonoidHom.mem_ker, MulChar.toUnitHom_eq, Units.ext_iff] at h1
    exact h1

/-- Exact count of Dirichlet characters mod `q` with trivial base-change to `K`: `φ(q₀)`. -/
theorem kerBaseChangeCard_eq_totient (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ q : ℕ} [NeZero q₀] [NeZero q] (hq : q₀ ∣ q)
    (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hdisj : K ⊓ New.General.cycloField_ℂ q ≤ New.General.cycloField_ℂ q₀) :
    (Finset.univ.filter fun ξ : DirichletCharacter ℂ q ↦
        New.General.alpogeDirichletBaseChange K ξ = 1).card = q₀.totient := by
  have hsub : (Finset.univ.filter fun ξ : DirichletCharacter ℂ q ↦
      New.General.alpogeDirichletBaseChange K ξ = 1) =
      Finset.univ.image (DirichletCharacter.changeLevel hq :
        DirichletCharacter ℂ q₀ → DirichletCharacter ℂ q) := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      alpogeDirichletBaseChange_eq_one_iff K hq hC_le_K hdisj]
    constructor
    · rintro ⟨_, ξ₀, rfl⟩
      exact ⟨ξ₀, rfl⟩
    · rintro ⟨ξ₀, rfl⟩
      exact DirichletCharacter.changeLevel_factorsThrough ξ₀ hq
  rw [hsub, Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hq),
    Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q₀]

/-! ### Fixed quadratic character `ψ₂` and 2-adic / prime-power reductions -/

/-- Coprimality from `m ≡ 1 [MOD a]` and `b.Coprime a`. -/
private lemma coprime_of_modEq {m b a : ℕ} (hm : m ≡ b [MOD a]) (hb : b.Coprime a) :
    m.Coprime a := by
  rw [Nat.coprime_iff_gcd_eq_one] at hb ⊢
  rwa [Nat.ModEq.gcd_eq hm]

/-- Hensel square root in `ZMod (2 ^ e)`: for `v ≥ 2` and `e ≥ v + 1`, every `x ≡ 1 [MOD 2 ^ (v + 1)]`
is the square of some `w ≡ 1 [MOD 2 ^ v]` modulo `2 ^ e`. -/
private lemma exists_sq_eq_of_modEq_two_pow_succ {v e : ℕ} (hv : 2 ≤ v) (he : v + 1 ≤ e)
    (x : ZMod (2 ^ e)) (hx : x.val ≡ 1 [MOD 2 ^ (v + 1)]) :
    ∃ w : ZMod (2 ^ e), w ^ 2 = x ∧ w.val ≡ 1 [MOD 2 ^ v] := by
  have h1_lt : 1 < 2 ^ (v + 1) := one_lt_pow₀ one_lt_two (by omega)
  have hx_ge : 1 ≤ x.val := by
    have hmod := hx.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1_lt] at hmod
    by_contra hx0
    have : x.val = 0 := by omega
    rw [this, Nat.zero_mod] at hmod
    exact zero_ne_one hmod.symm
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hx_ge).mp hx.symm
  let R := ZMod (2 ^ e)
  let t : R := (q : R)
  have hx_eq : x = 1 + (2 : R) ^ (v + 1) * t := by
    have hval_nat : x.val = 1 + 2 ^ (v + 1) * q := by omega
    have hcast : (x.val : R) = ((1 + 2 ^ (v + 1) * q : ℕ) : R) := congrArg Nat.cast hval_nat
    rw [ZMod.natCast_zmod_val] at hcast
    push_cast at hcast
    exact hcast
  have h2e_zero : (2 : R) ^ e = 0 := by
    have h : ((2 ^ e : ℕ) : ZMod (2 ^ e)) = 0 := ZMod.natCast_self (2 ^ e)
    simpa [R, Nat.cast_pow] using h
  let P : R[X] := C ((2 : R) ^ (v - 1)) * X ^ 2 + X - C t
  have hP0 : IsNilpotent (aeval t P) := by
    refine ⟨e, ?_⟩
    have hae : aeval t P = (2 : R) ^ (v - 1) * t ^ 2 := by
      simp only [P, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [hae, mul_pow, ← pow_mul, mul_comm (v - 1) e, pow_mul, h2e_zero, zero_pow (by omega),
      zero_mul]
  have hP'0 : IsUnit (aeval t (derivative P)) := by
    have hae : aeval t (derivative P) = (2 : R) ^ v * t + 1 := by
      have hderiv : derivative P = C ((2 : R) ^ (v - 1)) * (2 * X) + 1 := by
        simp only [P, derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X,
          derivative_pow, zero_mul, sub_zero, map_ofNat, Nat.cast_ofNat]
        ring
      have hpow : (2 : R) * (2 : R) ^ (v - 1) = (2 : R) ^ v := by
        rw [← pow_succ', show v - 1 + 1 = v by omega]
      rw [hderiv, map_add, map_mul, map_mul, aeval_C, aeval_X, map_one, map_ofNat]
      calc (2 : R) ^ (v - 1) * (2 * t) + 1 = (2 : R) * (2 : R) ^ (v - 1) * t + 1 := by ring
        _ = (2 : R) ^ v * t + 1 := by rw [hpow]
    have hnilp : IsNilpotent ((2 : R) ^ v * t) :=
      ⟨e, by rw [mul_pow, ← pow_mul, mul_comm v e, pow_mul, h2e_zero, zero_pow (by omega),
        zero_mul]⟩
    rw [hae]
    exact hnilp.isUnit_add_one
  obtain ⟨r, ⟨-, hr_root⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero hP0 hP'0
  have hr_eq : (2 : R) ^ (v - 1) * r ^ 2 + r = t := by
    have h0 : aeval r P = (2 : R) ^ (v - 1) * r ^ 2 + r - t := by
      simp only [P, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [hr_root] at h0
    exact sub_eq_zero.mp h0.symm
  let w : R := 1 + (2 : R) ^ v * r
  refine ⟨w, ?_, ?_⟩
  · have h2v1 : (2 : R) ^ (v + 1) = 2 * (2 : R) ^ v := pow_succ' 2 v
    have h2v2 : (2 : R) ^ (2 * v) = (2 : R) ^ (v + 1) * (2 : R) ^ (v - 1) := by
      rw [← pow_add, show v + 1 + (v - 1) = 2 * v by omega]
    calc w ^ 2 = 1 + 2 * (2 : R) ^ v * r + ((2 : R) ^ v) ^ 2 * r ^ 2 := by
            dsimp only [w]; ring
      _ = 1 + (2 : R) ^ (v + 1) * r + (2 : R) ^ (2 * v) * r ^ 2 := by
            rw [h2v1, ← pow_mul, mul_comm v 2]
      _ = 1 + (2 : R) ^ (v + 1) * ((2 : R) ^ (v - 1) * r ^ 2 + r) := by
            rw [h2v2]; ring
      _ = 1 + (2 : R) ^ (v + 1) * t := by rw [hr_eq]
      _ = x := hx_eq.symm
  · have hmod_dvd : 2 ^ v ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
    have hcast : ZMod.castHom hmod_dvd (ZMod (2 ^ v)) ((w.val : ℕ) : R) = ((1 : ℕ) : ZMod (2 ^ v)) := by
      rw [ZMod.natCast_zmod_val]
      have hw' : w = 1 + ((2 ^ v : ℕ) : R) * r := by simp [w]
      rw [hw', map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
        Nat.cast_one]
    rw [map_natCast, ZMod.natCast_eq_natCast_iff] at hcast
    exact hcast

/-- Congruence lifting mod `m ^ k`: if `x ≡ 1 [MOD m]`, then `x ^ (m ^ (k - 1)) ≡ 1 [MOD m ^ k]`. -/
private lemma pow_pow_sub_one_modEq_pow {m k : ℕ} (hk : 1 ≤ k) {x : ℕ} (hx : x ≡ 1 [MOD m]) :
    x ^ m ^ (k - 1) ≡ 1 [MOD m ^ k] := by
  have step : ∀ j y : ℕ, 1 ≤ j → y ≡ 1 [MOD m ^ j] → y ^ m ≡ 1 [MOD m ^ (j + 1)] := by
    intro j y hj hy
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [zero_pow (by omega : j ≠ 0), zero_pow (by omega : j + 1 ≠ 0),
        Nat.modEq_zero_iff] at hy ⊢
      rw [hy, one_pow]
    · by_cases hm1 : m = 1
      · subst hm1; simpa using (Nat.modEq_one : y ^ 1 ≡ 1 [MOD 1])
      · have h1m : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
        have h1mj : 1 < m ^ j := one_lt_pow₀ h1m (by omega)
        have hy_ge : 1 ≤ y := by
          by_contra h0
          have hy0 : y = 0 := by omega
          rw [hy0] at hy
          have h0m := hy
          rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt h1mj] at h0m
          exact zero_ne_one h0m
        obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hy_ge).mp hy.symm
        let R := ZMod (m ^ (j + 1))
        have hy_z : (y : R) = ((m ^ j : ℕ) : R) * (t : R) + 1 := by
          have hy_eq : y = m ^ j * t + 1 := by omega
          have hcast : (y : R) = ((m ^ j * t + 1 : ℕ) : R) := congrArg Nat.cast hy_eq
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hcast
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, hy_z, add_pow,
          Finset.sum_range_succ']
        have hi0 : (((m ^ j : ℕ) : R) * (t : R)) ^ 0 * (1 : R) ^ (m - 0) * (m.choose 0 : R) = 1 := by
          simp
        rw [hi0]
        have hzero : ∑ i ∈ Finset.range m,
            (((m ^ j : ℕ) : R) * (t : R)) ^ (i + 1) * (1 : R) ^ (m - (i + 1)) *
              (m.choose (i + 1) : R) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hdiv : m ^ (j + 1) ∣ (m ^ j) ^ (i + 1) * m.choose (i + 1) := by
            cases i with
            | zero =>
              rw [pow_one, Nat.choose_one_right, pow_succ]
            | succ i' =>
              have h2j : j + 1 ≤ j * (i' + 2) := by nlinarith
              calc m ^ (j + 1) ∣ m ^ (j * (i' + 2)) := Nat.pow_dvd_pow m h2j
                _ = (m ^ j) ^ (i' + 2) := by rw [pow_mul]
                _ ∣ (m ^ j) ^ (i' + 2) * m.choose (i' + 2) := dvd_mul_right _ _
          have hcz : ((m ^ j : ℕ) : R) ^ (i + 1) * (m.choose (i + 1) : R) = 0 := by
            rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
            exact hdiv
          calc (((m ^ j : ℕ) : R) * (t : R)) ^ (i + 1) * (1 : R) ^ (m - (i + 1)) *
                  (m.choose (i + 1) : R)
              = (((m ^ j : ℕ) : R) ^ (i + 1) * (m.choose (i + 1) : R)) * (t : R) ^ (i + 1) := by
                  rw [one_pow, mul_one, mul_pow]; ring
            _ = 0 := by rw [hcz, zero_mul]
        rw [hzero, zero_add]
  have hind : ∀ r : ℕ, x ^ m ^ r ≡ 1 [MOD m ^ (r + 1)] := by
    intro r
    induction r with
    | zero => simpa using hx
    | succ r ih =>
      have heq : x ^ m ^ (r + 1) = (x ^ m ^ r) ^ m := by
        rw [pow_succ, pow_mul]
      rw [heq]
      exact step (r + 1) (x ^ m ^ r) (Nat.succ_pos r) ih
  have hk_eq : k - 1 + 1 = k := by omega
  rw [← hk_eq]
  exact hind (k - 1)

lemma exists_nontrivial_char_two_pow {v : ℕ} (hv : 1 ≤ v) :
    ∃ η : DirichletCharacter ℂ (2 ^ (v + 1)),
      η ((1 + 2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) ≠ 1 := by
  let u₀ : ZMod (2 ^ (v + 1)) := (1 + 2 ^ v : ℕ)
  have hu₀_ne : u₀ ≠ 1 := by
    intro h
    have h1' : (1 : ZMod (2 ^ (v + 1))) = ((1 : ℕ) : ZMod (2 ^ (v + 1))) := Nat.cast_one.symm
    have hval := congrArg ZMod.val h
    have hlt1 : 1 + 2 ^ v < 2 ^ (v + 1) := by
      have : 1 < 2 ^ v := one_lt_pow₀ one_lt_two (by omega)
      rw [pow_succ]; omega
    have hlt2 : 1 < 2 ^ (v + 1) := one_lt_pow₀ one_lt_two (by omega)
    simp only [u₀, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1] at hval
    rw [h1', ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hval
    omega
  have hsum : ∑ η : DirichletCharacter ℂ (2 ^ (v + 1)), η u₀ = 0 := by
    rw [DirichletCharacter.sum_characters_eq ℂ u₀]
    simp [hu₀_ne]
  by_contra h_all
  push Not at h_all
  have hsum1 : ∑ η : DirichletCharacter ℂ (2 ^ (v + 1)), η u₀ =
      ((2 ^ (v + 1)).totient : ℂ) := by
    rw [Finset.sum_congr rfl fun η _ ↦ h_all η, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (2 ^ (v + 1)),
      nsmul_eq_mul, mul_one]
  rw [hsum] at hsum1
  have hpos : (0 : ℂ) ≠ ((2 ^ (v + 1)).totient : ℂ) :=
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (pow_pos two_pos _)).ne').symm
  exact hpos hsum1

/-- The nontrivial quadratic Dirichlet character modulo `2 ^ (q₀.factorization 2 + 1)` taking value
`-1` on `1 + 2 ^ (q₀.factorization 2)`. Its base-change to `K` is `ψ₂`, fixed independently of `d, s`. -/
def fixedQuadraticModChar (q₀ : ℕ) [NeZero q₀] :
    DirichletCharacter ℂ (2 ^ (q₀.factorization 2 + 1)) :=
  if hv : 1 ≤ q₀.factorization 2 then (exists_nontrivial_char_two_pow hv).choose else 1

/-- Value of `fixedQuadraticModChar q₀` on `1 + 2 ^ (q₀.factorization 2)` is `-1` when `2 ∣ q₀`. -/
theorem fixedQuadraticModChar_apply_one_add_two_pow {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) :
    fixedQuadraticModChar q₀ ((1 + 2 ^ q₀.factorization 2 : ℕ) :
      ZMod (2 ^ (q₀.factorization 2 + 1))) = -1 := by
  have hv : 1 ≤ q₀.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (NeZero.ne q₀)).mp hq2
  let v := q₀.factorization 2
  let u₀ : ZMod (2 ^ (v + 1)) := (1 + 2 ^ v : ℕ)
  have hu₀_sq : u₀ ^ 2 = 1 := by
    change ((1 + 2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) ^ 2 = 1
    have h1' : (1 : ZMod (2 ^ (v + 1))) = ((1 : ℕ) : ZMod (2 ^ (v + 1))) := Nat.cast_one.symm
    rw [← Nat.cast_pow, h1', ZMod.natCast_eq_natCast_iff]
    have hpow_dvd : 2 ^ (v + 1) ∣ 2 ^ (2 * v) := Nat.pow_dvd_pow 2 (by omega)
    have hdvd : 2 ^ (v + 1) ∣ (1 + 2 ^ v) ^ 2 - 1 := by
      have hexp : (1 + 2 ^ v) ^ 2 - 1 = 2 ^ (v + 1) + 2 ^ (2 * v) := by
        have h1 : 2 ^ (v + 1) = 2 * 2 ^ v := pow_succ' 2 v
        have h2 : (2 ^ v) ^ 2 = 2 ^ (2 * v) := by rw [← pow_mul, mul_comm v 2]
        have h3 : (1 + 2 ^ v) ^ 2 = 1 + 2 * 2 ^ v + (2 ^ v) ^ 2 := by ring
        rw [h3, h2, h1]
        omega
      rw [hexp]
      exact dvd_add dvd_rfl hpow_dvd
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by positivity))).mpr hdvd |>.symm
  have hsq1 : (fixedQuadraticModChar q₀ u₀) ^ 2 = 1 := by
    rw [← map_pow, hu₀_sq, map_one]
  have hne1 : fixedQuadraticModChar q₀ u₀ ≠ 1 := by
    simp only [fixedQuadraticModChar, hv, dite_true]
    exact (exists_nontrivial_char_two_pow hv).choose_spec
  rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
  · exact absurd h1 hne1
  · exact hm1

/-- The fixed quadratic Hecke character `ψ₂` of `K(ζ_{2^{v+1}})/K`, independent of `d` and `s`. -/
def fixedQuadraticHecke (K : Type) [Field K] [NumberField K] (q₀ : ℕ) [NeZero q₀] :
    GroundTheory.Global.HeckeCharacter K :=
  New.General.alpogeDirichletBaseChange K (fixedQuadraticModChar q₀)

/-- `fixedQuadraticHecke K q₀` is always quadratic when `ℚ(ζ_{q₀}) ≤ K` and `2 ∣ q₀`. -/
theorem fixedQuadraticHecke_sq_eq_one (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K) :
    fixedQuadraticHecke K q₀ ^ 2 = 1 := by
  let v := q₀.factorization 2
  have hv : 1 ≤ v :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (NeZero.ne q₀)).mp hq2
  have h2v_dvd_q₀ : 2 ^ v ∣ q₀ := Nat.ordProj_dvd q₀ 2
  have h2v_le_K : New.General.cycloField_ℂ (2 ^ v) ≤ K :=
    (New.General.cycloField_ℂ_le_of_dvd h2v_dvd_q₀).trans hC_le_K
  ext c
  change (((fixedQuadraticHecke K q₀ c : Circle) : ℂ) ^ 2) = 1
  dsimp only [fixedQuadraticHecke]
  rw [coe_alpogeDirichletBaseChange_apply, ← map_pow]
  have hmem_ker : ideleClassNormMod K (2 ^ (v + 1)) c ∈
      (ZMod.unitsMap (Nat.pow_dvd_pow 2 (Nat.le_succ v))).ker := by
    rw [MonoidHom.mem_ker, unitsMap_ideleClassNormMod (Nat.pow_dvd_pow 2 (Nat.le_succ v))]
    let C := New.General.cycloField_ℂ (2 ^ v)
    let : Algebra C K := (IntermediateField.inclusion h2v_le_K).toAlgebra
    have : IsScalarTower ℚ C K := IsScalarTower.of_algebraMap_eq' rfl
    let y := ideleClassNormMap C K (New.Tower.alpogeIdeleClassEquiv K c)
    have hnorm : ideleClassNormMap ℚ K (New.Tower.alpogeIdeleClassEquiv K c) =
        ideleClassNormMap ℚ C y := by
      rw [← TauCeti.GlobalNumberFields.ideleClassNormMap_comp ℚ C K]
      rfl
    have hmem_ray : ideleClassNormMap ℚ C y ∈ raySubgroup (ratModulus (2 ^ v) (NeZero.ne _)) := by
      rw [← TauCeti.ClassFieldTheory.range_ideleClassNormMap_eq_raySubgroup_ratModulus (2 ^ v) C]
      exact ⟨y, rfl⟩
    rw [← ker_rayClassQuotient, MonoidHom.mem_ker] at hmem_ray
    change ratModulusEquivZMod (2 ^ v) (NeZero.ne _)
      (rayClassQuotient (ratModulus (2 ^ v) (NeZero.ne _))
        (ideleClassNormMap ℚ K (New.Tower.alpogeIdeleClassEquiv K c))) = 1
    rw [hnorm, hmem_ray, map_one]
  set u := ideleClassNormMod K (2 ^ (v + 1)) c
  have hu_mod : (u : ZMod (2 ^ (v + 1))).val ≡ 1 [MOD 2 ^ v] := by
    rw [MonoidHom.mem_ker] at hmem_ker
    have h1 : ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ v)) (ZMod (2 ^ v))
        (u : ZMod (2 ^ (v + 1))) = 1 :=
      congrArg Units.val hmem_ker
    rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ (v + 1))), map_natCast] at h1
    have h1' : (1 : ZMod (2 ^ v)) = ((1 : ℕ) : ZMod (2 ^ v)) := Nat.cast_one.symm
    rw [h1', ZMod.natCast_eq_natCast_iff] at h1
    exact h1
  have hu_sq : (u : ZMod (2 ^ (v + 1))) ^ 2 = 1 := by
    have h1_lt : 1 < 2 ^ v := one_lt_pow₀ one_lt_two (by omega)
    have hu_ge : 1 ≤ (u : ZMod (2 ^ (v + 1))).val := by
      have hmod := hu_mod.symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1_lt] at hmod
      by_contra h0
      have : (u : ZMod (2 ^ (v + 1))).val = 0 := by omega
      rw [this, Nat.zero_mod] at hmod
      exact zero_ne_one hmod.symm
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hu_ge).mp hu_mod.symm
    have hlt_u : (u : ZMod (2 ^ (v + 1))).val < 2 ^ (v + 1) := ZMod.val_lt _
    have hk_eq : (u : ZMod (2 ^ (v + 1))).val = 1 + 2 ^ v * k := by omega
    have hk_lt : k < 2 := by
      have hpos_v : (0 : ℕ) < 2 ^ v := pow_pos Nat.two_pos v
      rw [hk_eq, pow_succ] at hlt_u
      nlinarith
    rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ (v + 1))), hk_eq]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp
    · have h1' : (1 : ZMod (2 ^ (v + 1))) = ((1 : ℕ) : ZMod (2 ^ (v + 1))) := Nat.cast_one.symm
      rw [← Nat.cast_pow, h1', ZMod.natCast_eq_natCast_iff]
      have hexp : (1 + 2 ^ v * 1) ^ 2 - 1 = 2 ^ (v + 1) + 2 ^ (2 * v) := by
        have h1 : 2 ^ (v + 1) = 2 * 2 ^ v := pow_succ' 2 v
        have h2 : (2 ^ v) ^ 2 = 2 ^ (2 * v) := by rw [← pow_mul, mul_comm v 2]
        have h3 : (1 + 2 ^ v * 1) ^ 2 = 1 + 2 * 2 ^ v + (2 ^ v) ^ 2 := by ring
        rw [h3, h2, h1]
        omega
      have hdvd : 2 ^ (v + 1) ∣ (1 + 2 ^ v * 1) ^ 2 - 1 := by
        rw [hexp]
        exact dvd_add dvd_rfl (Nat.pow_dvd_pow 2 (by omega))
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by positivity))).mpr hdvd |>.symm
  rw [hu_sq, map_one]

/-- Helper: `1 + q₀` mod `2 * q₀` projects to `1 + 2^v` mod `2^(v+1)` when `2 ∣ q₀`. -/
private lemma one_add_q₀_mod_two_pow_succ {q₀ : ℕ} [NeZero q₀] (_hq2 : 2 ∣ q₀) :
    ((1 + q₀ : ℕ) : ZMod (2 ^ (q₀.factorization 2 + 1))) =
      ((1 + 2 ^ q₀.factorization 2 : ℕ) : ZMod (2 ^ (q₀.factorization 2 + 1))) := by
  set v := q₀.factorization 2
  have hord : 2 ^ v * ordCompl[2] q₀ = q₀ := Nat.ordProj_mul_ordCompl_eq_self q₀ 2
  have hu_odd : _root_.Odd (ordCompl[2] q₀) :=
    Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp fun h ↦
      Nat.not_dvd_ordCompl Nat.prime_two (NeZero.ne q₀) (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨m, hm⟩ := hu_odd
  rw [hm] at hord
  rw [ZMod.natCast_eq_natCast_iff]
  have hdiff : 1 + q₀ = (1 + 2 ^ v) + 2 ^ (v + 1) * m := by
    calc 1 + q₀ = 1 + 2 ^ v * (2 * m + 1) := by rw [← hord]
      _ = (1 + 2 ^ v) + (2 ^ v * 2) * m := by ring
      _ = (1 + 2 ^ v) + 2 ^ (v + 1) * m := by rw [← pow_succ]
  rw [hdiff]
  simpa only [add_zero] using
    Nat.ModEq.add_left (1 + 2 ^ v) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ m))

/-- `fixedQuadraticHecke K q₀` is nontrivial whenever `K ⊓ ℚ(ζ_{2 q₀}) ≤ ℚ(ζ_{q₀})`. -/
theorem fixedQuadraticHecke_ne_one (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    {q₀ : ℕ} [NeZero q₀] (hq2 : 2 ∣ q₀) (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hdisj : K ⊓ New.General.cycloField_ℂ (2 * q₀) ≤ New.General.cycloField_ℂ q₀) :
    fixedQuadraticHecke K q₀ ≠ 1 := by
  set v := q₀.factorization 2
  have h2vp1_dvd : 2 ^ (v + 1) ∣ 2 * q₀ := by
    have h2v : 2 ^ v ∣ q₀ := Nat.ordProj_dvd q₀ 2
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left 2 h2v
  have hcop : Nat.Coprime (1 + q₀) (2 * q₀) := by
    have h1 : Nat.Coprime (1 + q₀) q₀ := by simp
    have h2 : Nat.Coprime (1 + q₀) 2 := h1.coprime_dvd_right hq2
    exact h2.mul_right h1
  let u₂ : (ZMod (2 * q₀))ˣ := ZMod.unitOfCoprime (1 + q₀) hcop
  have hu₂_ker : u₂ ∈ (ZMod.unitsMap (dvd_mul_left q₀ 2)).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change ZMod.castHom (dvd_mul_left q₀ 2) (ZMod q₀) (u₂ : ZMod (2 * q₀)) = 1
    rw [ZMod.coe_unitOfCoprime, map_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_self,
      add_zero]
  have hrange := range_ideleClassNormMod_eq_ker K (dvd_mul_left q₀ 2) hC_le_K hdisj
  obtain ⟨c, hc⟩ : u₂ ∈ (ideleClassNormMod K (2 * q₀)).range := hrange ▸ hu₂_ker
  intro h1
  have hc_val := congrArg (fun ψ : GroundTheory.Global.HeckeCharacter K ↦ ((ψ c : Circle) : ℂ)) h1
  change ((fixedQuadraticHecke K q₀ c : Circle) : ℂ) = 1 at hc_val
  dsimp only [fixedQuadraticHecke] at hc_val
  rw [← alpogeDirichletBaseChange_changeLevel h2vp1_dvd (fixedQuadraticModChar q₀),
    coe_alpogeDirichletBaseChange_apply, hc,
    DirichletCharacter.changeLevel_eq_cast_of_dvd] at hc_val
  have hcast : ((u₂ : ZMod (2 * q₀)).cast : ZMod (2 ^ (v + 1))) =
      ((1 + 2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) := by
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h2vp1_dvd, one_add_q₀_mod_two_pow_succ hq2]
  rw [hcast, fixedQuadraticModChar_apply_one_add_two_pow hq2] at hc_val
  norm_num at hc_val

/-! ### `L-a1`: Quadratic classification modulo `Q_lev = d^2 * q₀^k` (`k ≥ 2`) and `(d * q₀^(s+6))^2` -/

/-- The quadratic character `χ_d = alpogeDirichletBaseChange K (chiK_ℂ d)` on `K`. -/
def chiKHecke (K : Type) [Field K] [NumberField K] (d : ℕ) [Fact d.Prime] :
    GroundTheory.Global.HeckeCharacter K :=
  New.General.alpogeDirichletBaseChange K ((New.chiK d).ringHomComp (algebraMap ℤ ℂ))

theorem chiKHecke_sq_eq_one (K : Type) [Field K] [NumberField K] (d : ℕ) [Fact d.Prime] :
    chiKHecke K d ^ 2 = 1 := by
  have hsq1 : ((New.chiK d).ringHomComp (algebraMap ℤ ℂ)) ^ 2 = 1 := by
    ext x
    rw [sq, MulChar.mul_apply, MulChar.ringHomComp_apply, MulChar.one_apply_coe]
    have hsq_z : (New.chiK d (x : ZMod d)) ^ 2 = 1 :=
      quadraticChar_sq_one x.ne_zero
    rw [eq_intCast, ← sq, ← Int.cast_pow, hsq_z, Int.cast_one]
  ext c
  change (((chiKHecke K d c : Circle) : ℂ) ^ 2) = 1
  dsimp only [chiKHecke]
  rw [coe_alpogeDirichletBaseChange_apply, sq, ← MulChar.mul_apply, ← sq, hsq1,
    MulChar.one_apply_coe]

private lemma chiK_gen_eq_neg_one (d : ℕ) [hd : Fact d.Prime] (hd_odd : Odd d)
    (g : (ZMod d)ˣ) (hg : ∀ x : (ZMod d)ˣ, x ∈ Subgroup.zpowers g) :
    ((New.chiK d).ringHomComp (algebraMap ℤ ℂ)) (g : ZMod d) = -1 := by
  have hd_gt2 : 2 < d := by
    have hp := hd.out.two_le
    have hne2 : d ≠ 2 := fun h ↦ by subst h; exact (by decide : ¬ Odd 2) hd_odd
    omega
  have h_ne1 : (New.chiK d).ringHomComp (algebraMap ℤ ℂ) ≠ 1 := by
    intro h1
    have hnot_inj : ¬ Function.Injective (fun x : (ZMod d)ˣ ↦ x ^ 2) := by
      intro hinj
      have hneg : (-1 : (ZMod d)ˣ) = 1 := hinj (by simp)
      have hval : (-1 : ZMod d) = 1 := congrArg Units.val hneg
      have : Fact (2 < d) := ⟨hd_gt2⟩
      exact ZMod.neg_one_ne_one hval
    have hnot_surj : ¬ Function.Surjective (fun x : (ZMod d)ˣ ↦ x ^ 2) :=
      fun hsurj ↦ hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨u, hu⟩ := hnot_surj
    have hnsq : ¬ IsSquare (u : ZMod d) := by
      rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hy
        exact u.ne_zero hy
      refine hu (Units.mk0 y hy0) (Units.ext ?_)
      simp [sq, hy]
    have hval_neg : ((New.chiK d).ringHomComp (algebraMap ℤ ℂ)) (u : ZMod d) = -1 := by
      rw [MulChar.ringHomComp_apply, eq_intCast]
      change ((quadraticChar (ZMod d) (u : ZMod d) : ℤ) : ℂ) = -1
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]
      norm_num
    have hu1 : ((New.chiK d).ringHomComp (algebraMap ℤ ℂ)) (u : ZMod d) = 1 := by
      rw [h1, MulChar.one_apply_coe]
    rw [hval_neg] at hu1
    norm_num at hu1
  have hsq : (((New.chiK d).ringHomComp (algebraMap ℤ ℂ)) (g : ZMod d)) ^ 2 = 1 := by
    rw [MulChar.ringHomComp_apply, eq_intCast, ← Int.cast_pow]
    have hval : New.chiK d (g : ZMod d) ^ 2 = 1 := quadraticChar_sq_one g.ne_zero
    rw [hval, Int.cast_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso; apply h_ne1; ext x
    rw [MulChar.one_apply_coe]
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    let b : ℕ := (z % (Fintype.card (ZMod d)ˣ : ℤ)).toNat
    have hx_pow : x = g ^ b := by
      have hcard_pos : (0 : ℤ) < Fintype.card (ZMod d)ˣ := Nat.cast_pos.mpr Fintype.card_pos
      have hdiv : z = (Fintype.card (ZMod d)ˣ : ℤ) * (z / Fintype.card (ZMod d)ˣ) +
          z % Fintype.card (ZMod d)ˣ := (Int.mul_ediv_add_emod z _).symm
      have hrem_nn : 0 ≤ z % Fintype.card (ZMod d)ˣ := Int.emod_nonneg z hcard_pos.ne'
      calc x = g ^ z := hz.symm
        _ = (g ^ (Fintype.card (ZMod d)ˣ : ℤ)) ^ (z / Fintype.card (ZMod d)ˣ) *
              g ^ (z % Fintype.card (ZMod d)ˣ) := by conv_lhs => rw [hdiv, zpow_add, zpow_mul]
        _ = g ^ (z % Fintype.card (ZMod d)ˣ) := by
            rw [zpow_natCast, pow_card_eq_one, one_zpow, one_mul]
        _ = g ^ b := by dsimp only [b]; rw [← zpow_natCast, Int.toNat_of_nonneg hrem_nn]
    rw [hx_pow, Units.val_pow_eq_pow_val, map_pow, h1, one_pow]
  · exact hm1

/-- **`L-a1` (General exponent `k ≥ 2`)**: Let `K / ℚ` be finite Galois with `16 ∣ q₀`,
`ℚ(ζ_{q₀}) ≤ K`, and `K ∩ ℚ(ζ_m) ≤ ℚ(ζ_{q₀})` for every `m` divisible by `q₀`. Let `d` be an odd
prime not dividing `q₀`, and let `k ≥ 2`, `Q = d ^ 2 * q₀ ^ k`. Then every Dirichlet character
`ξ : DirichletCharacter ℂ Q` whose base-change `χ = alpogeDirichletBaseChange K ξ` satisfies
`χ ^ 2 = 1` lies in `{1, ψ₂, χ_d, ψ₂ * χ_d}`, where `ψ₂ = fixedQuadraticHecke K q₀` is fixed
independently of `d` and `k`. -/
theorem sq_eq_one_alpogeDirichletBaseChange_classification_pow
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (q₀ : ℕ) [NeZero q₀] (hq16 : 16 ∣ q₀)
    (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hK_inter : ∀ m : ℕ, m ≠ 0 → q₀ ∣ m → K ⊓ New.General.cycloField_ℂ m ≤ New.General.cycloField_ℂ q₀)
    (d : ℕ) [hd : Fact d.Prime] (hd_odd : Odd d) (hd_ndvd : ¬ d ∣ q₀)
    (k : ℕ) (hk : 2 ≤ k) (ξ : DirichletCharacter ℂ (d ^ 2 * q₀ ^ k))
    (hsq : (New.General.alpogeDirichletBaseChange K ξ) ^ 2 = 1) :
    let ψ₂ := fixedQuadraticHecke K q₀
    let χ_d := chiKHecke K d
    New.General.alpogeDirichletBaseChange K ξ = 1 ∨
      New.General.alpogeDirichletBaseChange K ξ = ψ₂ ∨
      New.General.alpogeDirichletBaseChange K ξ = χ_d ∨
      New.General.alpogeDirichletBaseChange K ξ = ψ₂ * χ_d := by
  have hq₀_pos : 0 < q₀ := NeZero.pos q₀
  have hd_pos : 0 < d := hd.out.pos
  have : NeZero (d ^ 2 * q₀ ^ k) := ⟨mul_ne_zero (pow_ne_zero 2 hd_pos.ne') (pow_ne_zero k hq₀_pos.ne')⟩
  let v := q₀.factorization 2
  have hv4 : 4 ≤ v :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne q₀)).mp
      ((by norm_num : 2 ^ 4 ∣ 16).trans hq16)
  have hv2 : 2 ≤ v := by omega
  have hq2 : 2 ∣ q₀ := dvd_trans (by norm_num : 2 ∣ 16) hq16
  let u := ordCompl[2] q₀
  have hu_odd : _root_.Odd u :=
    Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp fun h ↦
      Nat.not_dvd_ordCompl Nat.prime_two (NeZero.ne q₀) (Nat.dvd_of_mod_eq_zero h))
  have hq₀_eq : 2 ^ v * u = q₀ := Nat.ordProj_mul_ordCompl_eq_self q₀ 2
  have hM₂_eq : q₀ ^ k = 2 ^ (k * v) * u ^ k := by
    calc q₀ ^ k = (2 ^ v * u) ^ k := by rw [hq₀_eq]
      _ = (2 ^ v) ^ k * u ^ k := mul_pow _ _ _
      _ = 2 ^ (k * v) * u ^ k := by rw [← pow_mul, mul_comm v k]
  have hQ_eq : d ^ 2 * q₀ ^ k = (d ^ 2 * u ^ k) * 2 ^ (k * v) := by
    rw [hM₂_eq]; ring
  have hd_cop_q₀ : d.Coprime q₀ := hd.out.coprime_iff_not_dvd.mpr hd_ndvd
  have hd_cop_u : d.Coprime u := hd_cop_q₀.coprime_dvd_right (Nat.ordCompl_dvd q₀ 2)
  have hd_cop_2 : d.Coprime 2 := hd_odd.coprime_two_right
  have hu_cop_2 : u.Coprime 2 := hu_odd.coprime_two_right
  have hcop_part : (d ^ 2 * u ^ k).Coprime (2 ^ (k * v)) :=
    ((hd_cop_2.pow_left 2).mul_left (hu_cop_2.pow_left k)).pow_right (k * v)
  let M₀ := 2 * q₀ * d
  have : NeZero M₀ := ⟨by positivity⟩
  have h2q₀_dvd_q₀k : 2 * q₀ ∣ q₀ ^ k := by
    have hk_pow : q₀ ^ 2 ∣ q₀ ^ k := Nat.pow_dvd_pow q₀ hk
    have h2q₀_sq : 2 * q₀ ∣ q₀ ^ 2 := by
      obtain ⟨q', hq'⟩ := hq2
      refine ⟨q', ?_⟩
      calc q₀ ^ 2 = q₀ * q₀ := sq q₀
        _ = (2 * q') * q₀ := by rw [hq']
        _ = 2 * q₀ * q' := by ring
    exact h2q₀_sq.trans hk_pow
  have hd_dvd_d2 : d ∣ d ^ 2 := ⟨d, sq d⟩
  have hM₀_dvd_Q : M₀ ∣ d ^ 2 * q₀ ^ k := by
    calc M₀ = d * (2 * q₀) := by ring
      _ ∣ d ^ 2 * q₀ ^ k := Nat.mul_dvd_mul hd_dvd_d2 h2q₀_dvd_q₀k
  have hq₀_dvd_M₀ : q₀ ∣ M₀ := ⟨2 * d, by dsimp only [M₀]; ring⟩
  have hq₀_dvd_Q : q₀ ∣ d ^ 2 * q₀ ^ k := hq₀_dvd_M₀.trans hM₀_dvd_Q
  -- Step 1: `ξ` factors through `M₀ = 2 * q₀ * d`.
  have hfac_M₀ : ξ.FactorsThrough M₀ := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hM₀_dvd_Q]
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hg_mod_M₀ : (g : ZMod (d ^ 2 * q₀ ^ k)).val ≡ 1 [MOD M₀] := by
      have h1 : ((ZMod.unitsMap hM₀_dvd_Q g : (ZMod M₀)ˣ) : ZMod M₀) = 1 := by
        rw [hg, Units.val_one]
      change ZMod.castHom hM₀_dvd_Q (ZMod M₀) (g : ZMod (d ^ 2 * q₀ ^ k)) = 1 at h1
      rw [← ZMod.natCast_zmod_val (g : ZMod (d ^ 2 * q₀ ^ k)), map_natCast] at h1
      have h1' : (1 : ZMod M₀) = ((1 : ℕ) : ZMod M₀) := Nat.cast_one.symm
      rw [h1', ZMod.natCast_eq_natCast_iff] at h1
      exact h1
    have hg_ker_q₀ : g ∈ (ZMod.unitsMap hq₀_dvd_Q).ker := by
      rw [MonoidHom.mem_ker, ← ZMod.unitsMap_comp hq₀_dvd_M₀ hM₀_dvd_Q]
      simp [hg]
    have hrangeQ := range_ideleClassNormMod_eq_ker K hq₀_dvd_Q hC_le_K
      (hK_inter (d ^ 2 * q₀ ^ k) (NeZero.ne _) hq₀_dvd_Q)
    have hξg_sq : (ξ (g : ZMod (d ^ 2 * q₀ ^ k))) ^ 2 = 1 := by
      obtain ⟨c, hc⟩ : g ∈ (ideleClassNormMod K (d ^ 2 * q₀ ^ k)).range := hrangeQ ▸ hg_ker_q₀
      have hc2 := congrArg (fun ψ : GroundTheory.Global.HeckeCharacter K ↦ ((ψ c : Circle) : ℂ)) hsq
      change (((New.General.alpogeDirichletBaseChange K ξ c : Circle) : ℂ) ^ 2) = 1 at hc2
      rw [coe_alpogeDirichletBaseChange_apply, hc] at hc2
      exact hc2
    -- Let `N := d * u ^ k` (odd). Show `ξ(g)^N = 1` by taking a square root `w^2 = g^N` in `H`.
    let N := d * u ^ k
    have hN_odd : _root_.Odd N := hd_odd.mul (hu_odd.pow)
    have hgN_d2 : (g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N ≡ 1 [MOD d ^ 2] := by
      have hg_d : (g : ZMod (d ^ 2 * q₀ ^ k)).val ≡ 1 [MOD d] :=
        hg_mod_M₀.of_dvd (dvd_mul_left d (2 * q₀))
      have hgd : (g : ZMod (d ^ 2 * q₀ ^ k)).val ^ d ≡ 1 [MOD d ^ 2] := by
        simpa using pow_pow_sub_one_modEq_pow (by norm_num : 1 ≤ 2) hg_d
      rw [pow_mul]
      simpa using hgd.pow (u ^ k)
    have hgN_uk : (g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N ≡ 1 [MOD u ^ k] := by
      have h_u_M₀ : u ∣ M₀ :=
        dvd_trans (hq₀_eq ▸ dvd_mul_left u (2 ^ v)) ((dvd_mul_left q₀ 2).trans (dvd_mul_right _ d))
      have hg_u : (g : ZMod (d ^ 2 * q₀ ^ k)).val ≡ 1 [MOD u] := hg_mod_M₀.of_dvd h_u_M₀
      have hgu : (g : ZMod (d ^ 2 * q₀ ^ k)).val ^ (u ^ (k - 1)) ≡ 1 [MOD u ^ k] :=
        pow_pow_sub_one_modEq_pow (by omega) hg_u
      have hN_eq : N = u ^ (k - 1) * (d * u) := by
        calc d * u ^ k = d * (u ^ (k - 1) * u) := by
                rw [← pow_succ, show k - 1 + 1 = k by omega]
          _ = u ^ (k - 1) * (d * u) := by ring
      rw [hN_eq, pow_mul]
      simpa using hgu.pow (d * u)
    have hgN_part1 : (g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N ≡ 1 [MOD d ^ 2 * u ^ k] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (hd_cop_u.pow 2 k)).mp ⟨hgN_d2, hgN_uk⟩
    have h2vp1_M₀ : 2 ^ (v + 1) ∣ M₀ := by
      calc 2 ^ (v + 1) = 2 * 2 ^ v := pow_succ' 2 v
        _ ∣ 2 * q₀ := Nat.mul_dvd_mul_left 2 (hq₀_eq ▸ dvd_mul_right _ _)
        _ ∣ M₀ := dvd_mul_right _ d
    have hgN_2vp1 : (g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N ≡ 1 [MOD 2 ^ (v + 1)] := by
      simpa using (hg_mod_M₀.of_dvd h2vp1_M₀).pow N
    have hkv : v + 1 ≤ k * v := by
      have h2v : 2 * v ≤ k * v := Nat.mul_le_mul_right v hk
      omega
    have hcast_mod : (((g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N : ℕ) :
        ZMod (2 ^ (k * v))).val ≡ 1 [MOD 2 ^ (v + 1)] := by
      rw [ZMod.val_natCast]
      have hmod := Nat.mod_modEq ((g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N) (2 ^ (k * v))
      exact (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 hkv) hmod).trans hgN_2vp1
    obtain ⟨w₂, hw₂_sq, hw₂_mod⟩ := exists_sq_eq_of_modEq_two_pow_succ hv2 hkv
      (((g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N : ℕ) : ZMod (2 ^ (k * v))) hcast_mod
    let m_n := (Nat.chineseRemainder hcop_part 1 w₂.val).1
    have hm1 : m_n ≡ 1 [MOD d ^ 2 * u ^ k] := (Nat.chineseRemainder hcop_part 1 w₂.val).2.1
    have hm2 : m_n ≡ w₂.val [MOD 2 ^ (k * v)] := (Nat.chineseRemainder hcop_part 1 w₂.val).2.2
    have hm_cop_part1 : Nat.Coprime m_n (d ^ 2 * u ^ k) :=
      coprime_of_modEq hm1 (Nat.coprime_one_left _)
    have hm_mod_2v : m_n ≡ 1 [MOD 2 ^ v] :=
      (hm2.of_dvd (Nat.pow_dvd_pow 2 (by omega : v ≤ k * v))).trans hw₂_mod
    have hm_odd : _root_.Odd m_n := by
      have hm_mod2 : m_n ≡ 1 [MOD 2] :=
        hm_mod_2v.of_dvd (dvd_pow_self 2 (by omega : v ≠ 0))
      rw [Nat.odd_iff]
      simpa [Nat.ModEq] using hm_mod2
    have hm_cop_part2 : Nat.Coprime m_n (2 ^ (k * v)) := hm_odd.coprime_two_right.pow_right _
    have hm_cop_Q : Nat.Coprime m_n (d ^ 2 * q₀ ^ k) := by
      rw [hQ_eq]
      exact hm_cop_part1.mul_right hm_cop_part2
    let w : (ZMod (d ^ 2 * q₀ ^ k))ˣ := ZMod.unitOfCoprime m_n hm_cop_Q
    have hw_ker : w ∈ (ZMod.unitsMap hq₀_dvd_Q).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff]
      change ZMod.castHom hq₀_dvd_Q (ZMod q₀) (w : ZMod (d ^ 2 * q₀ ^ k)) = 1
      rw [ZMod.coe_unitOfCoprime, map_natCast]
      have h1' : (1 : ZMod q₀) = ((1 : ℕ) : ZMod q₀) := Nat.cast_one.symm
      rw [h1', ZMod.natCast_eq_natCast_iff, ← hq₀_eq]
      have hcop_2v_u : (2 ^ v).Coprime u := hu_odd.coprime_two_right.symm.pow_left v
      have hm_u : m_n ≡ 1 [MOD u] :=
        hm1.of_dvd (dvd_trans (dvd_pow_self u (by omega)) (dvd_mul_left _ _))
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_2v_u).mp ⟨hm_mod_2v, hm_u⟩
    have hw_sq_eq : w ^ 2 = g ^ N := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
        ← ZMod.natCast_zmod_val (g : ZMod (d ^ 2 * q₀ ^ k)), ← Nat.cast_pow, ← Nat.cast_pow,
        ZMod.natCast_eq_natCast_iff]
      have hmod_prod : m_n ^ 2 ≡ (g : ZMod (d ^ 2 * q₀ ^ k)).val ^ N
          [MOD (d ^ 2 * u ^ k) * 2 ^ (k * v)] := by
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop_part]
        refine ⟨(hm1.pow 2).trans (by simpa using hgN_part1.symm), ?_⟩
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        have hm2_z : (m_n : ZMod (2 ^ (k * v))) = w₂ := by
          rw [← ZMod.natCast_zmod_val w₂, ZMod.natCast_eq_natCast_iff]
          exact hm2
        rw [hm2_z, hw₂_sq, Nat.cast_pow]
      exact hmod_prod.of_dvd (dvd_of_eq hQ_eq)
    have hξw_sq : (ξ (w : ZMod (d ^ 2 * q₀ ^ k))) ^ 2 = 1 := by
      obtain ⟨c, hc⟩ : w ∈ (ideleClassNormMod K (d ^ 2 * q₀ ^ k)).range := hrangeQ ▸ hw_ker
      have hc2 := congrArg (fun ψ : GroundTheory.Global.HeckeCharacter K ↦ ((ψ c : Circle) : ℂ)) hsq
      change (((New.General.alpogeDirichletBaseChange K ξ c : Circle) : ℂ) ^ 2) = 1 at hc2
      rw [coe_alpogeDirichletBaseChange_apply, hc] at hc2
      exact hc2
    have hξ_powN : (ξ (g : ZMod (d ^ 2 * q₀ ^ k))) ^ N = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hw_sq_eq, Units.val_pow_eq_pow_val, map_pow,
        hξw_sq]
    obtain ⟨t, ht⟩ := hN_odd
    have hξg1 : ξ (g : ZMod (d ^ 2 * q₀ ^ k)) = 1 := by
      calc ξ (g : ZMod (d ^ 2 * q₀ ^ k))
          = ξ (g : ZMod (d ^ 2 * q₀ ^ k)) * ((ξ (g : ZMod (d ^ 2 * q₀ ^ k))) ^ 2) ^ t := by
              rw [hξg_sq, one_pow, mul_one]
        _ = (ξ (g : ZMod (d ^ 2 * q₀ ^ k))) ^ (2 * t + 1) := by ring
        _ = (ξ (g : ZMod (d ^ 2 * q₀ ^ k))) ^ N := by rw [← ht]
        _ = 1 := hξ_powN
    rw [MonoidHom.mem_ker, MulChar.toUnitHom_eq, Units.ext_iff]
    exact hξg1
  -- Step 2: Drop to level `M₀ = 2 * q₀ * d`.
  obtain ⟨_, ξ', hξ_eq⟩ := hfac_M₀
  have hbc_eq : New.General.alpogeDirichletBaseChange K ξ = New.General.alpogeDirichletBaseChange K ξ' := by
    rw [hξ_eq, alpogeDirichletBaseChange_changeLevel]
  rw [hbc_eq] at hsq ⊢
  have hrangeM₀ := range_ideleClassNormMod_eq_ker K hq₀_dvd_M₀ hC_le_K
    (hK_inter M₀ (NeZero.ne M₀) hq₀_dvd_M₀)
  have hker_sq : ∀ x ∈ (ZMod.unitsMap hq₀_dvd_M₀).ker, (ξ' (x : ZMod M₀)) ^ 2 = 1 := by
    intro x hx
    obtain ⟨c, hc⟩ : x ∈ (ideleClassNormMod K M₀).range := hrangeM₀ ▸ hx
    have hc2 := congrArg (fun ψ : GroundTheory.Global.HeckeCharacter K ↦ ((ψ c : Circle) : ℂ)) hsq
    change (((New.General.alpogeDirichletBaseChange K ξ' c : Circle) : ℂ) ^ 2) = 1 at hc2
    rw [coe_alpogeDirichletBaseChange_apply, hc] at hc2
    exact hc2
  -- Generators of `H_M₀ := ker(ZMod.unitsMap (q₀ ∣ M₀))`:
  have hcop_2q₀_d : (2 * q₀).Coprime d := (hd_cop_2.symm).mul_left hd_cop_q₀.symm
  have hcop_1q₀ : Nat.Coprime (1 + q₀) (2 * q₀) := by
    have h1 : Nat.Coprime (1 + q₀) q₀ := by simp
    exact (h1.coprime_dvd_right hq2).mul_right h1
  let m₂ := (Nat.chineseRemainder hcop_2q₀_d (1 + q₀) 1).1
  have hm₂_1 : m₂ ≡ 1 + q₀ [MOD 2 * q₀] :=
    (Nat.chineseRemainder hcop_2q₀_d (1 + q₀) 1).2.1
  have hm₂_d : m₂ ≡ 1 [MOD d] :=
    (Nat.chineseRemainder hcop_2q₀_d (1 + q₀) 1).2.2
  have hm₂_cop : Nat.Coprime m₂ M₀ :=
    (coprime_of_modEq hm₂_1 hcop_1q₀).mul_right
      (coprime_of_modEq hm₂_d (Nat.coprime_one_left d))
  let gen_2 : (ZMod M₀)ˣ := ZMod.unitOfCoprime m₂ hm₂_cop
  obtain ⟨g_d, hg_d⟩ := IsCyclic.exists_generator (α := (ZMod d)ˣ)
  let m_d := (Nat.chineseRemainder hcop_2q₀_d 1 (g_d : ZMod d).val).1
  have hmd_1 : m_d ≡ 1 [MOD 2 * q₀] :=
    (Nat.chineseRemainder hcop_2q₀_d 1 (g_d : ZMod d).val).2.1
  have hmd_d : m_d ≡ (g_d : ZMod d).val [MOD d] :=
    (Nat.chineseRemainder hcop_2q₀_d 1 (g_d : ZMod d).val).2.2
  have hgd_cop : Nat.Coprime (g_d : ZMod d).val d := ZMod.val_coe_unit_coprime g_d
  have hmd_cop : Nat.Coprime m_d M₀ :=
    (coprime_of_modEq hmd_1 (Nat.coprime_one_left _)).mul_right
      (coprime_of_modEq hmd_d hgd_cop)
  let gen_d : (ZMod M₀)ˣ := ZMod.unitOfCoprime m_d hmd_cop
  have hgen2_ker : gen_2 ∈ (ZMod.unitsMap hq₀_dvd_M₀).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change ZMod.castHom hq₀_dvd_M₀ (ZMod q₀) (gen_2 : ZMod M₀) = 1
    rw [ZMod.coe_unitOfCoprime, map_natCast]
    have h1' : (1 : ZMod q₀) = ((1 : ℕ) : ZMod q₀) := Nat.cast_one.symm
    rw [h1', ZMod.natCast_eq_natCast_iff]
    exact (hm₂_1.of_dvd (dvd_mul_left q₀ 2)).trans (by simp [Nat.ModEq])
  have hgend_ker : gen_d ∈ (ZMod.unitsMap hq₀_dvd_M₀).ker := by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change ZMod.castHom hq₀_dvd_M₀ (ZMod q₀) (gen_d : ZMod M₀) = 1
    rw [ZMod.coe_unitOfCoprime, map_natCast]
    have h1' : (1 : ZMod q₀) = ((1 : ℕ) : ZMod q₀) := Nat.cast_one.symm
    rw [h1', ZMod.natCast_eq_natCast_iff]
    exact hmd_1.of_dvd (dvd_mul_left q₀ 2)
  have hgen_span : ∀ x ∈ (ZMod.unitsMap hq₀_dvd_M₀).ker,
      ∃ a b : ℕ, x = gen_2 ^ a * gen_d ^ b := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hx_q₀ : (x : ZMod M₀).val ≡ 1 [MOD q₀] := by
      have h1 : ZMod.castHom hq₀_dvd_M₀ (ZMod q₀) (x : ZMod M₀) = 1 :=
        congrArg Units.val hx
      rw [← ZMod.natCast_zmod_val (x : ZMod M₀), map_natCast] at h1
      have h1' : (1 : ZMod q₀) = ((1 : ℕ) : ZMod q₀) := Nat.cast_one.symm
      rw [h1', ZMod.natCast_eq_natCast_iff] at h1
      exact h1
    let r₂ := (x : ZMod M₀).val % (2 * q₀)
    have hr₂_lt : r₂ < 2 * q₀ := Nat.mod_lt _ (by positivity)
    have hr₂_mod : r₂ ≡ 1 [MOD q₀] :=
      (Nat.mod_modEq (x : ZMod M₀).val (2 * q₀)).of_dvd (dvd_mul_left q₀ 2) |>.trans hx_q₀
    have h1_lt_q₀ : 1 < q₀ := by omega
    have hr₂_ge : 1 ≤ r₂ := by
      by_contra h0
      have hr0 : r₂ = 0 := by omega
      rw [hr0] at hr₂_mod
      have h0q := hr₂_mod
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt h1_lt_q₀] at h0q
      exact zero_ne_one h0q
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hr₂_ge).mp hr₂_mod.symm
    have ht_lt : t < 2 := by
      have : q₀ * t < 2 * q₀ := by omega
      nlinarith
    have ha_ex : ∃ a : ℕ, (x : ZMod M₀).val ≡ (1 + q₀) ^ a [MOD 2 * q₀] := by
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
      · refine ⟨0, ?_⟩
        rw [pow_zero]
        have hr1 : r₂ = 1 := by omega
        exact (Nat.mod_modEq (x : ZMod M₀).val (2 * q₀)).symm.trans (show r₂ ≡ 1 [MOD 2 * q₀] by rw [hr1])
      · refine ⟨1, ?_⟩
        rw [pow_one]
        have hr1 : r₂ = 1 + q₀ := by omega
        exact (Nat.mod_modEq (x : ZMod M₀).val (2 * q₀)).symm.trans (show r₂ ≡ 1 + q₀ [MOD 2 * q₀] by rw [hr1])
    obtain ⟨a, ha⟩ := ha_ex
    have hd_dvd_M₀ : d ∣ M₀ := dvd_mul_left d (2 * q₀)
    let x_d : (ZMod d)ˣ := ZMod.unitsMap hd_dvd_M₀ x
    have hx_d_pow : ∃ b : ℕ, x_d = g_d ^ b := by
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hg_d x_d)
      refine ⟨(z % (Fintype.card (ZMod d)ˣ : ℤ)).toNat, ?_⟩
      have hcard_pos : (0 : ℤ) < Fintype.card (ZMod d)ˣ :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hdiv : z = (Fintype.card (ZMod d)ˣ : ℤ) * (z / Fintype.card (ZMod d)ˣ) +
          z % Fintype.card (ZMod d)ˣ := (Int.mul_ediv_add_emod z _).symm
      have hrem_nn : 0 ≤ z % Fintype.card (ZMod d)ˣ := Int.emod_nonneg z hcard_pos.ne'
      calc x_d = g_d ^ z := hz.symm
        _ = (g_d ^ (Fintype.card (ZMod d)ˣ : ℤ)) ^ (z / Fintype.card (ZMod d)ˣ) *
              g_d ^ (z % Fintype.card (ZMod d)ˣ) := by
            conv_lhs => rw [hdiv, zpow_add, zpow_mul]
        _ = g_d ^ (z % Fintype.card (ZMod d)ˣ) := by
            rw [zpow_natCast, pow_card_eq_one, one_zpow, one_mul]
        _ = g_d ^ (z % (Fintype.card (ZMod d)ˣ : ℤ)).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hrem_nn]
    obtain ⟨b, hb⟩ := hx_d_pow
    refine ⟨a, b, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
      ← ZMod.natCast_zmod_val (x : ZMod M₀), ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_2q₀_d]
    refine ⟨?_, ?_⟩
    · have h2 : m₂ ^ a * m_d ^ b ≡ (1 + q₀) ^ a * 1 ^ b [MOD 2 * q₀] :=
        (hm₂_1.pow a).mul (hmd_1.pow b)
      rw [one_pow, mul_one] at h2
      exact ha.trans h2.symm
    · have h_d : m₂ ^ a * m_d ^ b ≡ 1 ^ a * (g_d : ZMod d).val ^ b [MOD d] :=
        (hm₂_d.pow a).mul (hmd_d.pow b)
      rw [one_pow, one_mul] at h_d
      rw [← ZMod.natCast_eq_natCast_iff]
      have hx_eq_xd : ((x : ZMod M₀).val : ZMod d) = (x_d : ZMod d) := by
        rw [← map_natCast (ZMod.castHom hd_dvd_M₀ (ZMod d)), ZMod.natCast_zmod_val]
        rfl
      rw [hx_eq_xd, hb, Units.val_pow_eq_pow_val, ← ZMod.natCast_zmod_val (g_d : ZMod d),
        ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
      exact h_d.symm
  -- Build the comparison characters mod `M₀`:
  have h2vp1_dvd_M₀ : 2 ^ (v + 1) ∣ M₀ := by
    calc 2 ^ (v + 1) = 2 * 2 ^ v := pow_succ' 2 v
      _ ∣ 2 * q₀ := Nat.mul_dvd_mul_left 2 (hq₀_eq ▸ dvd_mul_right _ _)
      _ ∣ M₀ := dvd_mul_right _ d
  let η₂' : DirichletCharacter ℂ M₀ :=
    DirichletCharacter.changeLevel h2vp1_dvd_M₀ (fixedQuadraticModChar q₀)
  let η_d' : DirichletCharacter ℂ M₀ :=
    DirichletCharacter.changeLevel (dvd_mul_left d (2 * q₀))
      ((New.chiK d).ringHomComp (algebraMap ℤ ℂ))
  have hη₂_gen2 : η₂' (gen_2 : ZMod M₀) = -1 := by
    dsimp only [η₂']
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    have hcast : ((gen_2 : ZMod M₀).cast : ZMod (2 ^ (v + 1))) =
        ((1 + 2 ^ v : ℕ) : ZMod (2 ^ (v + 1))) := by
      rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h2vp1_dvd_M₀, ZMod.natCast_eq_natCast_iff]
      calc m₂ ≡ 1 + q₀ [MOD 2 ^ (v + 1)] :=
              hm₂_1.of_dvd (by
                calc 2 ^ (v + 1) = 2 * 2 ^ v := pow_succ' 2 v
                  _ ∣ 2 * q₀ := Nat.mul_dvd_mul_left 2 (hq₀_eq ▸ dvd_mul_right _ _))
        _ ≡ 1 + 2 ^ v [MOD 2 ^ (v + 1)] := by
              rw [← ZMod.natCast_eq_natCast_iff]
              exact one_add_q₀_mod_two_pow_succ hq2
    rw [hcast, fixedQuadraticModChar_apply_one_add_two_pow hq2]
  have hη₂_gend : η₂' (gen_d : ZMod M₀) = 1 := by
    dsimp only [η₂']
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    have hcast : ((gen_d : ZMod M₀).cast : ZMod (2 ^ (v + 1))) = 1 := by
      rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h2vp1_dvd_M₀]
      have h1' : (1 : ZMod (2 ^ (v + 1))) = ((1 : ℕ) : ZMod (2 ^ (v + 1))) := Nat.cast_one.symm
      rw [h1', ZMod.natCast_eq_natCast_iff]
      exact hmd_1.of_dvd (by
        calc 2 ^ (v + 1) = 2 * 2 ^ v := pow_succ' 2 v
          _ ∣ 2 * q₀ := Nat.mul_dvd_mul_left 2 (hq₀_eq ▸ dvd_mul_right _ _))
    rw [hcast, map_one]
  have hηd_gen2 : η_d' (gen_2 : ZMod M₀) = 1 := by
    dsimp only [η_d']
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    have hcast : ((gen_2 : ZMod M₀).cast : ZMod d) = 1 := by
      rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (dvd_mul_left d (2 * q₀))]
      have h1' : (1 : ZMod d) = ((1 : ℕ) : ZMod d) := Nat.cast_one.symm
      rw [h1', ZMod.natCast_eq_natCast_iff]
      exact hm₂_d
    rw [hcast, map_one]
  have hηd_gend : η_d' (gen_d : ZMod M₀) = -1 := by
    dsimp only [η_d']
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    have hcast : ((gen_d : ZMod M₀).cast : ZMod d) = (g_d : ZMod d) := by
      rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (dvd_mul_left d (2 * q₀)),
        ← ZMod.natCast_zmod_val (g_d : ZMod d), ZMod.natCast_eq_natCast_iff]
      exact hmd_d
    rw [hcast]
    exact chiK_gen_eq_neg_one d hd_odd g_d hg_d
  have h_agree (ζ : DirichletCharacter ℂ M₀)
      (h2 : ξ' (gen_2 : ZMod M₀) = ζ (gen_2 : ZMod M₀))
      (hd' : ξ' (gen_d : ZMod M₀) = ζ (gen_d : ZMod M₀)) :
      New.General.alpogeDirichletBaseChange K ξ' = New.General.alpogeDirichletBaseChange K ζ := by
    ext c
    change ((New.General.alpogeDirichletBaseChange K ξ' c : Circle) : ℂ) =
      ((New.General.alpogeDirichletBaseChange K ζ c : Circle) : ℂ)
    rw [coe_alpogeDirichletBaseChange_apply, coe_alpogeDirichletBaseChange_apply]
    obtain ⟨a, b, hab⟩ := hgen_span (ideleClassNormMod K M₀ c)
      (hrangeM₀ ▸ ⟨c, rfl⟩)
    rw [hab, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h2, hd']
  have hbc_η₂ : New.General.alpogeDirichletBaseChange K η₂' = fixedQuadraticHecke K q₀ :=
    alpogeDirichletBaseChange_changeLevel h2vp1_dvd_M₀ (fixedQuadraticModChar q₀)
  have hbc_ηd : New.General.alpogeDirichletBaseChange K η_d' = chiKHecke K d :=
    alpogeDirichletBaseChange_changeLevel (dvd_mul_left d (2 * q₀))
      ((New.chiK d).ringHomComp (algebraMap ℤ ℂ))
  rcases sq_eq_one_iff.mp (hker_sq gen_2 hgen2_ker) with h1_2 | hm1_2 <;>
    rcases sq_eq_one_iff.mp (hker_sq gen_d hgend_ker) with h1_d | hm1_d
  · left; rw [h_agree 1 (by simpa using h1_2) (by simpa using h1_d), New.General.alpogeDirichletBaseChange_one]
  · right; right; left
    rw [h_agree η_d' (by rw [h1_2, hηd_gen2]) (by rw [hm1_d, hηd_gend]), hbc_ηd]
  · right; left
    rw [h_agree η₂' (by rw [hm1_2, hη₂_gen2]) (by rw [h1_d, hη₂_gend]), hbc_η₂]
  · right; right; right
    rw [h_agree (η₂' * η_d') (by simp [hm1_2, hη₂_gen2, hηd_gen2])
        (by simp [hm1_d, hη₂_gend, hηd_gend]),
      New.General.alpogeDirichletBaseChange_mul, hbc_η₂, hbc_ηd]

/-- **`L-a1` (Exact level `Q_lev = (d * q₀ ^ (s + 6)) ^ 2`)**: classification of quadratic
base-change characters modulo `Q_lev`. -/
theorem sq_eq_one_alpogeDirichletBaseChange_classification
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (q₀ : ℕ) [NeZero q₀] (hq16 : 16 ∣ q₀)
    (hC_le_K : New.General.cycloField_ℂ q₀ ≤ K)
    (hK_inter : ∀ m : ℕ, m ≠ 0 → q₀ ∣ m → K ⊓ New.General.cycloField_ℂ m ≤ New.General.cycloField_ℂ q₀)
    (d : ℕ) [Fact d.Prime] (hd_odd : Odd d) (hd_ndvd : ¬ d ∣ q₀)
    (s : ℕ) (ξ : DirichletCharacter ℂ ((d * q₀ ^ (s + 6)) ^ 2))
    (hsq : (New.General.alpogeDirichletBaseChange K ξ) ^ 2 = 1) :
    let ψ₂ := fixedQuadraticHecke K q₀
    let χ_d := chiKHecke K d
    New.General.alpogeDirichletBaseChange K ξ = 1 ∨
      New.General.alpogeDirichletBaseChange K ξ = ψ₂ ∨
      New.General.alpogeDirichletBaseChange K ξ = χ_d ∨
      New.General.alpogeDirichletBaseChange K ξ = ψ₂ * χ_d := by
  have hQ_eq : (d * q₀ ^ (s + 6)) ^ 2 = d ^ 2 * q₀ ^ (2 * (s + 6)) := by
    rw [mul_pow, ← pow_mul, mul_comm (s + 6) 2]
  have : NeZero (d ^ 2 * q₀ ^ (2 * (s + 6))) := ⟨by rw [← hQ_eq]; exact NeZero.ne _⟩
  let ξ' : DirichletCharacter ℂ (d ^ 2 * q₀ ^ (2 * (s + 6))) :=
    DirichletCharacter.changeLevel (by rw [hQ_eq]) ξ
  have hbc : New.General.alpogeDirichletBaseChange K ξ' = New.General.alpogeDirichletBaseChange K ξ :=
    alpogeDirichletBaseChange_changeLevel (by rw [hQ_eq]) ξ
  have hsq' : (New.General.alpogeDirichletBaseChange K ξ') ^ 2 = 1 := by rwa [hbc]
  have hcls := sq_eq_one_alpogeDirichletBaseChange_classification_pow K q₀ hq16 hC_le_K
    hK_inter d hd_odd hd_ndvd (2 * (s + 6)) (by omega) ξ' hsq'
  simpa only [hbc] using hcls

/-! ### Explicit conductor bounds for the four exceptional-zero candidates -/

theorem absNorm_conductor_fixedQuadraticHecke_le (K : Type) [Field K] [NumberField K]
    (q₀ : ℕ) [NeZero q₀] :
    Ideal.absNorm (fixedQuadraticHecke K q₀).conductor ≤
      (2 ^ (q₀.factorization 2 + 1)) ^ Module.finrank ℚ K :=
  New.General.absNorm_conductor_alpogeDirichletBaseChange_le K (fixedQuadraticModChar q₀)

theorem absNorm_conductor_chiKHecke_le (K : Type) [Field K] [NumberField K]
    (d : ℕ) [Fact d.Prime] :
    Ideal.absNorm (chiKHecke K d).conductor ≤ d ^ Module.finrank ℚ K :=
  New.General.absNorm_conductor_alpogeDirichletBaseChange_le K _

theorem absNorm_conductor_fixedQuadratic_mul_chiK_le (K : Type) [Field K] [NumberField K]
    (q₀ d : ℕ) [NeZero q₀] [Fact d.Prime] :
    Ideal.absNorm (fixedQuadraticHecke K q₀ * chiKHecke K d).conductor ≤
      (2 ^ (q₀.factorization 2 + 1) * d) ^ Module.finrank ℚ K := by
  have heq : fixedQuadraticHecke K q₀ * chiKHecke K d =
      New.General.alpogeDirichletBaseChange K
        (DirichletCharacter.changeLevel (dvd_mul_right _ d) (fixedQuadraticModChar q₀) *
          DirichletCharacter.changeLevel (dvd_mul_left d _)
            ((New.chiK d).ringHomComp (algebraMap ℤ ℂ))) := by
    rw [New.General.alpogeDirichletBaseChange_mul,
      alpogeDirichletBaseChange_changeLevel (dvd_mul_right _ d),
      alpogeDirichletBaseChange_changeLevel (dvd_mul_left d _)]
    rfl
  rw [heq]
  exact New.General.absNorm_conductor_alpogeDirichletBaseChange_le K _

end New.General.SplitPrimeCount
