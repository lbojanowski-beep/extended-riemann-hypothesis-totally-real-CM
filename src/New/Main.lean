module

public import Statements
import Lib.Analytic.AramataBrauer
import Lib.ClassField.GaloisCMClosure
import New.Analytic.Endgame
import New.Reduction.OneSidedBound

/-!
# RH for the Dedekind zeta functions of totally real and CM fields

Assembles:
* `Lib.GaloisCMClosure.exists_fieldSetup` (constructs fixed `New.General.FieldData` with
  `M' = galoisCM K`);
* `New.General.natOSB_dedekindZetaRieszRemainder` (proves
  `NatOSB (dedekindZetaRieszRemainder P₀.M'') (1/2)`);
* `Lib.AramataBrauer.aramataBrauer_entire` (Aramata–Brauer Galois descent);
* `New.General.Analytic.totallyRealDedekindZetaZerosOnLine_of_enlargement_natOSB` and
  `New.General.Analytic.cmDedekindZetaZerosOnLine_of_enlargement_natOSB`

to prove `TotallyRealDedekindZetaZerosOnLine` and `CMDedekindZetaZerosOnLine` (`Statements.lean`),
depending only on the three standard axioms of Lean and the two results from the literature in
`Lib.Unformalized` (`Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary` and
`Lib.Unformalized.stickelberger_mem_fittingIdeal`).
-/

@[expose] public section

noncomputable section

namespace New.General

private lemma aramataBrauerHyp : New.General.Analytic.AramataBrauerHyp := fun K L _ _ _ _ _ _ ↦
  Lib.AramataBrauer.aramataBrauer_entire K L

/-- Enlargement `NatOSB` for every Galois CM field `K`: build `P₀ : New.General.FieldData` with
`P₀.M' = Lib.GaloisCMClosure.galoisCM K`, set `L := ↥P₀.M'' = P₀.M' ⊔ ℚ(ζ_{q₀})`, and invoke
`New.General.natOSB_dedekindZetaRieszRemainder P₀`. -/
private theorem exists_enlargement_natOSB
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [NumberField.IsCMField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : NumberField.IsCMField L)
      (_ : Algebra K L) (_ : IsGalois ℚ L) (_ : IsGalois K L),
      New.General.Analytic.NatOSB (New.General.Analytic.dedekindZetaRieszRemainder L) (1 / 2) := by
  obtain ⟨α, q₀, -, hα₂, -, hq₀_ne, h18480, hdisc, hn₀_dvd, hab⟩ :=
    Lib.GaloisCMClosure.exists_fieldSetup K
  have hCM_M' : NumberField.IsCMField (Lib.GaloisCMClosure.galoisCM K) :=
    Lib.GaloisCMClosure.isCMField_galoisCM K (Or.inr inferInstance)
  let P₀ : FieldData :=
    { M' := Lib.GaloisCMClosure.galoisCM K
      finDim_M' := inferInstance
      isGalois_M' := inferInstance
      isTotallyReal_or_isCM := Or.inr hCM_M'
      q₀ := q₀
      q₀_ne_zero := hq₀_ne
      dvd_q₀ := h18480
      discM'_rad_dvd_q₀ := hdisc
      abelianSubfield_le_cyclo := fun A hA_fin hA_ab hA_le ↦ by
        rw [IntermediateField.normalClosure_of_normal] at hA_le
        exact hab A hA_fin hA_ab hA_le
      primitiveElt := α
      adjoin_primitiveElt := hα₂
      n₀_rad_dvd_q₀ := hn₀_dvd }
  have : NeZero q₀ := ⟨hq₀_ne⟩
  have : NumberField (↥P₀.M'') := P₀.instNumberFieldM''
  have : IsGalois ℚ (↥P₀.M'') := P₀.instIsGaloisM''
  let emb : K →ₐ[ℚ] ↥P₀.M'' :=
    (IntermediateField.inclusion (le_sup_left : P₀.M' ≤ P₀.M'')).comp
      (Lib.GaloisCMClosure.embGaloisCM K)
  let _ : Algebra K (↥P₀.M'') := emb.toAlgebra
  have : IsScalarTower ℚ K (↥P₀.M'') :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (emb.commutes q).symm
  have hGal_KL : IsGalois K (↥P₀.M'') := IsGalois.tower_top_of_isGalois ℚ K (↥P₀.M'')
  let _ : Algebra P₀.M' (↥P₀.M'') :=
    (IntermediateField.inclusion (le_sup_left : P₀.M' ≤ P₀.M'')).toAlgebra
  have hCM_L : NumberField.IsCMField (↥P₀.M'') :=
    New.isCMField_of_forall_exists_conj P₀.M'
      ((hasGlobalConj_of_isCMField P₀.M').sup (hasGlobalConj_cycloField_ℂ q₀))
  exact ⟨↥P₀.M'', inferInstance, P₀.instNumberFieldM'', hCM_L, emb.toAlgebra,
    P₀.instIsGaloisM'', hGal_KL, natOSB_dedekindZetaRieszRemainder P₀⟩

/-- Every zero of the Dedekind zeta function `ζ_F(s)` of a totally real number field `F` in the
critical strip `0 < Re s < 1` lies on the critical line `Re s = 1 / 2`. -/
theorem totallyReal_dedekindZeta_zerosOnLine : TotallyRealDedekindZetaZerosOnLine :=
  New.General.Analytic.totallyRealDedekindZetaZerosOnLine_of_enlargement_natOSB
    aramataBrauerHyp exists_enlargement_natOSB

/-- Every zero of the Dedekind zeta function `ζ_E(s)` of a CM number field `E` in the critical
strip `0 < Re s < 1` lies on the critical line `Re s = 1 / 2`. -/
theorem cm_dedekindZeta_zerosOnLine : CMDedekindZetaZerosOnLine :=
  New.General.Analytic.cmDedekindZetaZerosOnLine_of_enlargement_natOSB
    aramataBrauerHyp exists_enlargement_natOSB

end New.General

end
