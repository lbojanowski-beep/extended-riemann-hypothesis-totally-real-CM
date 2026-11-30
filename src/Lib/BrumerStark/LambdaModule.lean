module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.NumberField.PlacesOver.Ramification
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.NumberTheory.Padics.MultiplicativeCompletion.Basic
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClassModule.Inflation
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.Iwasawa.EulerQuotient
public import TauCeti.RingTheory.Iwasawa.GenericFiber
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.StructureTheorem
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CompletedGroupAlgebraModule
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.Topology.Algebra.PontryaginDual
public import Lib.Base
public import Lib.ClassField.Global.CMSplittingCharacters
public import Lib.ClassField.GaloisCohomology.TameSelmerCocycles
public import Lib.General.Algebra.FittingIdealsAndLengths
public import Lib.General.NumberTheory.CoefficientRings
public import Lib.General.NumberTheory.PadicLimitsValuation
public import Lib.General.Topology
public import Lib.GaloisRep.Main.SelmerModules
public import Lib.LFunctions.Factorization
public import Lib.LFunctions.Hecke

import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.Group.CompactOpen
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormSubgroup
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Unramified.Subextension
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.Iwasawa.CompletedCoordinate
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Limit
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Iwasawa Algebra Modules, Coinvariant Formulas, and Global Towers

Literature-level infrastructure for finitely generated torsion modules over `Λ = O⟦X⟧`
(specializing `TauCeti.Iwasawa`), exact coinvariant length formulas via characteristic
polynomials (`BS2_lead` Eq. (3.1)), Galois restriction from `New.Selmer.shaOdd` to
`Gal(Ω / E_∞)` (`BS2_lead` Eq. (2.1)), and global arithmetic Iwasawa systems (`X_{K_∞}`,
`X'_{K_∞, p}`, `𝔛_{K_∞, S}`, `LeopoldtAt`).

## Main definitions and results

* `Lib.Iwasawa.NoFiniteSubmodule`: absence of nontrivial finite `Λ`-submodules.
* `Lib.Iwasawa.length_quotSMulTop_X_sub_C_eq_addVal_charPoly`: exact length formula for
  `M ⧸ (X - a)M` when `μ(M) = 0` and `M` has no nontrivial finite submodule (`BS2_lead` Eq. (3.1)).
* `Lib.Iwasawa.addVal_eval_le_of_monic_dvd_map`: Gauss-lemma evaluation inequality.
* `Lib.Iwasawa.length_hom_quotSpan_le_addVal_p`: `O`-length bound on `Hom_{ℤ_p}(Q, O / p^ν)`.
* `Lib.Iwasawa.length_shaOdd_le_addVal_two_add_twistedHom`: reduction from `shaOdd` to
  twisted unramified homomorphisms on `Gal(Ω / E_∞)` (`BS2_lead` Step 1, 0 `sorry`).
* `Lib.Iwasawa.cycZpField`, `Lib.Iwasawa.cycZpGal`, `Lib.Iwasawa.cycGenVal`,
  `Lib.Iwasawa.cycK0`, `Lib.Iwasawa.cycLevel`: canonical cyclotomic `ℤ_p`-tower over a
  number field `K`.
* `Lib.Iwasawa.unramIwasawaMod`, `Lib.Iwasawa.minusIwasawaMod`,
  `Lib.Iwasawa.pSplitMinusIwasawaMod`, `Lib.Iwasawa.CoinvYp`: canonical unramified `p`-class
  Iwasawa modules over `K` and CM quotients over `E`.
* `Lib.Iwasawa.classGroupDirectLimitDual`, `Lib.Iwasawa.IotaTwist`,
  `Lib.Iwasawa.kummerTwist`: Pontryagin dual of `varinjlim Cl(E_n)[p^∞]` and Galois twists.
* `Lib.Iwasawa.ramifiedProPGalMod`, `Lib.Iwasawa.isotypicQuotient`: canonical
  `∞`-unramified maximal abelian pro-`p` Galois module `𝔛_{k_∞, S}` and `χ`-quotients.
* `Lib.Iwasawa.LeopoldtAt`: injectivity of the `ℤ_p`-linearized global-to-local unit map.
* `Lib.Iwasawa.ClassFieldIwasawaBridge`, `Lib.Iwasawa.KummerTransferBridge`.
-/

@[expose] public section

noncomputable section

namespace Lib.Iwasawa

open IsLocalRing IsDiscreteValuationRing Module PowerSeries Submodule
open scoped NumberField Polynomial PowerSeries Topology PowerSeries.WithPiTopology Pointwise

/-! ### Part 1: Pure Iwasawa Algebra (`Λ = O⟦X⟧`) Infrastructure -/

/-- The Iwasawa algebra `Λ(O) = O⟦X⟧` over a coefficient ring `O`. -/
abbrev IwasawaAlgebra (O : Type*) [CommRing O] : Type _ := O⟦X⟧

section LinearDistinguished

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- For `a` in the maximal ideal of a local ring `O`, the linear polynomial `X - C a` is
distinguished at `maximalIdeal O`. -/
theorem isDistinguishedAt_X_sub_C {a : O} (ha : a ∈ maximalIdeal O) :
    (Polynomial.X - Polynomial.C a : O[X]).IsDistinguishedAt (maximalIdeal O) := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C a⟩
  rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hk
  subst hk
  simpa using (maximalIdeal O).neg_mem ha

end LinearDistinguished

section PseudoNullInjective

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]

omit [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] in
private theorem resultant_X_sub_C_eq (P : O[X]) (a : O) :
    P.resultant (Polynomial.X - Polynomial.C a) = (-1) ^ P.natDegree * P.eval a := by
  rw [Polynomial.natDegree_X_sub_C a]
  exact Polynomial.resultant_X_sub_C_right P P.natDegree a le_rfl

/-- A `Λ = O⟦X⟧`-module `M` has no nontrivial finite `Λ`-submodule. -/
def NoFiniteSubmodule (O : Type*) [CommRing O] (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] : Prop :=
  ∀ S : Submodule O⟦X⟧ M, Finite S → S = ⊥

omit [IsAdicComplete (maximalIdeal O) O] in
/-- Over a complete DVR with finite residue field, any pseudo-isomorphism out of a module with
no nontrivial finite `Λ`-submodule is injective. -/
theorem injective_of_isPseudoIsomorphism_of_noFiniteSubmodule
    {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    (hno : NoFiniteSubmodule O M) {f : M →ₗ[O⟦X⟧] N}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) : Function.Injective f := by
  have : IsNoetherianRing O⟦X⟧ := inferInstance
  have : Finite (ResidueField O⟦X⟧) :=
    Finite.of_equiv (ResidueField O) (TauCeti.PowerSeries.residueFieldEquiv (R := O)).symm.toEquiv
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hfin : Finite (LinearMap.ker f) :=
    (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp hf.isPseudoNull_ker
  exact LinearMap.ker_eq_bot.mp (hno (LinearMap.ker f) hfin)

/-- For a finitely generated torsion `O⟦X⟧`-module `M` with `NoFiniteSubmodule O M`, if `a` lies
in the maximal ideal of `O` and `(charPoly O M).eval a ≠ 0`, then multiplication by `X - a` has
trivial kernel and finite cokernel on `M`. -/
theorem torsionBy_X_sub_C_eq_bot_of_noFiniteSubmodule
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) (hno : NoFiniteSubmodule O M) {a : O}
    (ha : a ∈ IsLocalRing.maximalIdeal O) (heval : (TauCeti.Iwasawa.charPoly O M).eval a ≠ 0) :
    torsionBy O⟦X⟧ M ((Polynomial.X - Polynomial.C a : O[X]) : O⟦X⟧) = ⊥ ∧
      Finite (QuotSMulTop ((Polynomial.X - Polynomial.C a : O[X]) : O⟦X⟧) M) := by
  let G : O[X] := Polynomial.X - Polynomial.C a
  have hG : G.IsDistinguishedAt (IsLocalRing.maximalIdeal O) := isDistinguishedAt_X_sub_C ha
  have hres : (TauCeti.Iwasawa.charPoly O M).resultant G ≠ 0 := by
    rw [resultant_X_sub_C_eq]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) heval
  have hfin : Finite (QuotSMulTop (G : O⟦X⟧) M) :=
    (TauCeti.Iwasawa.finite_quotSMulTop_iff_resultant_charPoly_ne_zero hM hG).mpr hres
  refine ⟨?_, hfin⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨r, c, b, m, F, n, -, hFn, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hinj : Function.Injective f :=
    injective_of_isPseudoIsomorphism_of_noFiniteSubmodule hno hf
  rw [hf.charPoly_eq_prod hϖ (fun j ↦ (hFn j).1) (fun j ↦ (hFn j).2.1)] at hres
  have hbot : torsionBy O⟦X⟧ (TauCeti.Iwasawa.Elementary O ϖ r m F n) (G : O⟦X⟧) = ⊥ :=
    TauCeti.Iwasawa.torsionBy_elementary_eq_bot hϖ r m (fun j ↦ (hFn j).1) n hG.monic hres
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ torsionBy O⟦X⟧ (TauCeti.Iwasawa.Elementary O ϖ r m F n) (G : O⟦X⟧) := by
    rw [mem_torsionBy_iff] at hx ⊢
    rw [← f.map_smul, hx, map_zero]
  rw [hbot, mem_bot] at hfx
  exact hinj (hfx.trans (map_zero f).symm)

/-- **Exact coinvariant cardinality formula**: if `M` is a finitely generated torsion `O⟦X⟧`-module
with `μ(M) = 0` and no nontrivial finite submodule, and `a ∈ maximalIdeal O` satisfies
`(charPoly O M).eval a ≠ 0`, then
`#(M ⧸ (X - a)M) = #(O ⧸ Ideal.span {(charPoly O M).eval a})`. -/
theorem natCard_quotSMulTop_X_sub_C_eq
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) (hno : NoFiniteSubmodule O M)
    (hmu : TauCeti.Iwasawa.muInvariant O M = 0) {a : O} (ha : a ∈ IsLocalRing.maximalIdeal O)
    (heval : (TauCeti.Iwasawa.charPoly O M).eval a ≠ 0) :
    Nat.card (QuotSMulTop ((Polynomial.X - Polynomial.C a : O[X]) : O⟦X⟧) M) =
      Nat.card (O ⧸ Ideal.span {(TauCeti.Iwasawa.charPoly O M).eval a}) := by
  let G : O[X] := Polynomial.X - Polynomial.C a
  have hG : G.IsDistinguishedAt (IsLocalRing.maximalIdeal O) := isDistinguishedAt_X_sub_C ha
  obtain ⟨htor, hfin⟩ :=
    torsionBy_X_sub_C_eq_bot_of_noFiniteSubmodule hM hno ha heval
  have heuler := TauCeti.Iwasawa.natCard_quotSMulTop_div_natCard_torsionBy hG hfin
  have hcard_tor : Nat.card (torsionBy O⟦X⟧ M (G : O⟦X⟧)) = 1 := by
    rw [htor]
    exact Nat.card_unique
  have hres_eq : Ideal.span {(TauCeti.Iwasawa.charPoly O M).resultant G} =
      Ideal.span {(TauCeti.Iwasawa.charPoly O M).eval a} := by
    rw [resultant_X_sub_C_eq, Ideal.span_singleton_eq_span_singleton]
    rcases neg_one_pow_eq_or O (TauCeti.Iwasawa.charPoly O M).natDegree with h1 | h1
    · rw [h1, one_mul]
    · rw [h1, neg_one_mul]
      exact ⟨-1, by simp⟩
  rw [hcard_tor, Nat.cast_one, div_one, hmu, zero_mul, pow_zero, one_mul, hres_eq] at heuler
  exact_mod_cast heuler

end PseudoNullInjective

section PadicIntLength

variable {p : ℕ} [hp : Fact p.Prime]

instance instDVRPadicInt : New.DVR ℤ_[p] :=
  { not_a_field' := IsDiscreteValuationRing.not_a_field ℤ_[p] }

/-- Helper extracting a cyclic submodule of size `p` and length `1` inside any nontrivial finite
`ℤ_[p]`-module. -/
private theorem exists_cyclic_prime_submodule {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q]
    [Finite Q] [Nontrivial Q] :
    ∃ S : Submodule ℤ_[p] Q,
      Nonempty (S ≃ₗ[ℤ_[p]] ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ∧
      Nat.card S = p ∧ Module.length ℤ_[p] S = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : Q)
  have hex_nat : ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
    have := Fintype.ofFinite Q
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card Q + 1) ↦ (i : ℕ) • x) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · refine ⟨(b : ℕ) - (a : ℕ), Nat.sub_pos_of_lt h, ?_⟩
      have h1 : ((b : ℕ) - (a : ℕ) + (a : ℕ)) • x = (a : ℕ) • x := by
        rw [Nat.sub_add_cancel h.le, ← heq]
      rw [add_nsmul] at h1
      exact add_right_cancel (h1.trans (zero_add _).symm)
    · refine ⟨(a : ℕ) - (b : ℕ), Nat.sub_pos_of_lt h, ?_⟩
      have h1 : ((a : ℕ) - (b : ℕ) + (b : ℕ)) • x = (b : ℕ) • x := by
        rw [Nat.sub_add_cancel h.le, heq]
      rw [add_nsmul] at h1
      exact add_right_cancel (h1.trans (zero_add _).symm)
  have hex : ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • x = 0 := by
    obtain ⟨m, hm_pos, hm_smul⟩ := hex_nat
    have hm_ne : (m : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hcu := PadicInt.unitCoeff_spec hm_ne
    refine ⟨(m : ℤ_[p]).valuation, ?_⟩
    have hc' : (m : ℤ_[p]) • x = 0 := by rw [Nat.cast_smul_eq_nsmul, hm_smul]
    rw [hcu, mul_smul] at hc'
    have hu := congrArg (((PadicInt.unitCoeff hm_ne)⁻¹ : ℤ_[p]ˣ) • ·) hc'
    simpa [Units.smul_def, smul_smul] using hu
  obtain ⟨k, hk0, hk_succ⟩ : ∃ k, ((p : ℤ_[p]) ^ k) • x ≠ 0 ∧ ((p : ℤ_[p]) ^ (k + 1)) • x = 0 :=
    Nat.exists_not_and_succ_of_not_zero_of_exists (by simpa using hx) hex
  let y : Q := ((p : ℤ_[p]) ^ k) • x
  have hyp : (p : ℤ_[p]) • y = 0 := by simpa [y, pow_succ', mul_smul] using hk_succ
  let S : Submodule ℤ_[p] Q := Submodule.span ℤ_[p] {y}
  let f : ℤ_[p] →ₗ[ℤ_[p]] S :=
    (LinearMap.toSpanSingleton ℤ_[p] Q y).codRestrict S fun r ↦
      Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
  have hf_surj : Function.Surjective f := fun ⟨z, hz⟩ ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨r, rfl⟩
  have hker : LinearMap.ker f = Ideal.span {(p : ℤ_[p])} := by
    have hp_mem : (p : ℤ_[p]) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      exact hyp
    have hne_top : LinearMap.ker f ≠ ⊤ := fun htop ↦ hk0 <| by
      have h1 : (1 : ℤ_[p]) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, Subtype.ext_iff] at h1
      simpa [f] using h1
    have hmax : (Ideal.span {(p : ℤ_[p])} : Ideal ℤ_[p]).IsMaximal := by
      rw [← PadicInt.maximalIdeal_eq_span_p]
      exact IsLocalRing.maximalIdeal.isMaximal _
    exact (hmax.eq_of_le hne_top (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hp_mem)).symm
  let e : S ≃ₗ[ℤ_[p]] ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])} :=
    ((LinearMap.quotKerEquivOfSurjective f hf_surj).symm).trans (Submodule.quotEquivOfEq _ _ hker)
  have : New.DVR ℤ_[p] := instDVRPadicInt
  refine ⟨S, ⟨e⟩, ?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv,
      PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      PadicInt.valuation_p, pow_one]
  · rw [e.length_eq, New.length_quot_span_eq_addVal,
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p]

/-- Every finite `ℤ_[p]`-module `Q` has cardinality `p ^ (length ℤ_[p] Q).toNat`. -/
theorem natCard_eq_pow_length_padicInt {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q]
    [Finite Q] : Nat.card Q = p ^ (Module.length ℤ_[p] Q).toNat := by
  have : IsArtinian ℤ_[p] Q := isArtinian_of_finite
  have : IsNoetherian ℤ_[p] Q := isNoetherian_of_finite ℤ_[p] Q
  rw [TauCeti.natCard_eq_pow_length_toNat (A := ℤ_[p]) (M := Q), PadicInt.card_residueField p]

/-- For a finite `ℤ_[p]`-module `Q`, `length ℤ_[p] Q = padicValNat p (Nat.card Q)`. -/
theorem length_padicInt_eq_padicValNat {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q] [Finite Q] :
    Module.length ℤ_[p] Q = padicValNat p (Nat.card Q) := by
  have : IsArtinian ℤ_[p] Q := isArtinian_of_finite
  have : IsNoetherian ℤ_[p] Q := isNoetherian_of_finite ℤ_[p] Q
  have hfin : Module.length ℤ_[p] Q ≠ ⊤ := Module.length_ne_top
  rw [← ENat.natCast_toNat hfin, natCard_eq_pow_length_padicInt (p := p),
    Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- **Exact `BS2_lead` Eq. (3.1) over `ℤ_[p]⟦X⟧`**: if `M` is a finitely generated torsion
`ℤ_[p]⟦X⟧`-module with `μ(M) = 0` and no nontrivial finite submodule, and `a ∈ maximalIdeal ℤ_[p]`
satisfies `(charPoly ℤ_[p] M).eval a ≠ 0`, then
`length ℤ_[p] (M ⧸ (X - a)M) = addVal ℤ_[p] ((charPoly ℤ_[p] M).eval a)`. -/
theorem length_quotSMulTop_X_sub_C_eq_addVal_charPoly
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) (hno : NoFiniteSubmodule ℤ_[p] M)
    (hmu : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0) {a : ℤ_[p]} (ha : a ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (heval : (TauCeti.Iwasawa.charPoly ℤ_[p] M).eval a ≠ 0) :
    Module.length ℤ_[p] (QuotSMulTop ((Polynomial.X - Polynomial.C a : ℤ_[p][X]) : ℤ_[p]⟦X⟧) M) =
      addVal ℤ_[p] ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval a) := by
  have : IsAdicComplete (maximalIdeal ℤ_[p]) ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact PadicInt.isAdicComplete_span_p
  have : Finite (ResidueField ℤ_[p]) := PadicInt.finite_residueField
  have : New.DVR ℤ_[p] := instDVRPadicInt
  obtain ⟨-, hfin⟩ := torsionBy_X_sub_C_eq_bot_of_noFiniteSubmodule hM hno ha heval
  have : Finite (New.QuotSpan ((TauCeti.Iwasawa.charPoly ℤ_[p] M).eval a)) :=
    PadicInt.finite_quotient_span heval
  have hcard := natCard_quotSMulTop_X_sub_C_eq hM hno hmu ha heval
  rw [length_padicInt_eq_padicValNat (Q := QuotSMulTop _ M), hcard,
    ← New.length_quot_span_eq_addVal (O := ℤ_[p]), length_padicInt_eq_padicValNat]

/-- **Gauss-lemma evaluation inequality**: if `P Q : ℤ_[p][X]` are monic and `P ∣ Q` over `ℚ_[p]`,
then `P.eval a ∣ Q.eval a` in `ℤ_[p]`, hence `addVal ℤ_[p] (P.eval a) ≤ addVal ℤ_[p] (Q.eval a)`. -/
theorem addVal_eval_le_of_monic_dvd_map {P Q : ℤ_[p][X]} (hP : P.Monic) (hQ : Q.Monic)
    (hdvd : P.map (algebraMap ℤ_[p] ℚ_[p]) ∣ Q.map (algebraMap ℤ_[p] ℚ_[p])) (a : ℤ_[p]) :
    addVal ℤ_[p] (P.eval a) ≤ addVal ℤ_[p] (Q.eval a) := by
  have hdvd_int : P ∣ Q :=
    hQ.dvd_of_fraction_map_dvd_fraction_map (K := ℚ_[p]) hP hdvd
  obtain ⟨R, rfl⟩ := hdvd_int
  rw [Polynomial.eval_mul, addVal_mul]
  exact le_self_add

/-- The `p`-torsion of the cyclic `O`-module `O ⧸ (p^ν)` has `O`-length at most `addVal O (p : O)`. -/
private theorem length_torsionBy_quotSpan_pow_le {O : Type*} [CommRing O] [New.PadicIntegerRing O p]
    (ν : ℕ) :
    Module.length O (torsionBy O (New.QuotSpan ((p : O) ^ ν)) (p : O)) ≤ addVal O (p : O) := by
  let B := New.QuotSpan ((p : O) ^ ν)
  have hcyc : ∃ g : B, torsionBy O B (p : O) = O ∙ g :=
    (IsPrincipalIdealRing.principal _).of_comap _ (Ideal.span {(p : O) ^ ν}).mkQ_surjective |>.principal
  obtain ⟨g, hg⟩ := hcyc
  have hpg : (p : O) • g = 0 := by
    rw [← mem_torsionBy_iff, hg]
    exact Submodule.mem_span_singleton_self g
  let φ : New.QuotSpan (p : O) →ₗ[O] torsionBy O B (p : O) :=
    (Ideal.span {(p : O)}).liftQ
      ((LinearMap.toSpanSingleton O B g).codRestrict (torsionBy O B (p : O)) fun r ↦ by
        rw [hg]
        exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
      (by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, Subtype.ext_iff]
        exact hpg)
  have hsurj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
    rw [hg] at hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  calc Module.length O (torsionBy O B (p : O))
      ≤ Module.length O (New.QuotSpan (p : O)) := Module.length_le_of_surjective φ hsurj
    _ = addVal O (p : O) := New.length_quot_span_eq_addVal

/-- Over `O` with `New.PadicIntegerRing O p`, any finite `ℤ_[p]`-module `Q` satisfies
`length O (Q →ₗ[ℤ_[p]] QuotSpan (p^ν)) ≤ (length ℤ_[p] Q).toNat • addVal O (p : O)`. -/
theorem length_hom_quotSpan_le_addVal_p {O : Type*} [CommRing O] [New.PadicIntegerRing O p]
    {Q : Type*} [AddCommGroup Q] [Module ℤ_[p] Q] [Finite Q] (ν : ℕ) :
    Module.length O (Q →ₗ[ℤ_[p]] New.QuotSpan ((p : O) ^ ν)) ≤
      (Module.length ℤ_[p] Q).toNat • addVal O (p : O) := by
  classical
  induction hn : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
    have : IsArtinian ℤ_[p] Q := isArtinian_of_finite
    have : IsNoetherian ℤ_[p] Q := isNoetherian_of_finite ℤ_[p] Q
    rcases subsingleton_or_nontrivial Q with hsub | hnontriv
    · have : Subsingleton (Q →ₗ[ℤ_[p]] New.QuotSpan ((p : O) ^ ν)) :=
        ⟨fun f g ↦ LinearMap.ext fun q ↦ by rw [Subsingleton.elim q 0, map_zero, map_zero]⟩
      simp [Module.length_eq_zero]
    obtain ⟨S, ⟨eS⟩, hcardS, hlenS⟩ := exists_cyclic_prime_submodule (p := p) (Q := Q)
    have hfinQ : Finite (Q ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
    have hlt : Nat.card (Q ⧸ S) < n := by
      have hcard_mul : Nat.card Q = Nat.card (Q ⧸ S) * Nat.card S := by
        simpa [mul_comm] using Submodule.card_eq_card_quotient_mul_card S
      rw [← hn, hcard_mul, hcardS]
      exact lt_mul_of_one_lt_right Nat.card_pos hp.out.one_lt
    let B := New.QuotSpan ((p : O) ^ ν)
    let inc : ((Q ⧸ S) →ₗ[ℤ_[p]] B) →ₗ[O] (Q →ₗ[ℤ_[p]] B) :=
      { toFun := fun g ↦ g.comp S.mkQ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let res : (Q →ₗ[ℤ_[p]] B) →ₗ[O] (S →ₗ[ℤ_[p]] B) :=
      { toFun := fun g ↦ g.comp S.subtype
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h_ker : LinearMap.ker res = LinearMap.range inc := by
      ext g
      simp only [LinearMap.mem_ker, LinearMap.mem_range, inc, res]
      constructor
      · intro h0
        refine ⟨S.liftQ g fun s hs ↦ ?_, rfl⟩
        exact congrFun (congrArg DFunLike.coe h0) ⟨s, hs⟩
      · rintro ⟨h, rfl⟩
        ext ⟨s, hs⟩
        simp [S.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hs]
    have h_inj_inc : Function.Injective inc := fun g₁ g₂ h ↦ LinearMap.ext fun q ↦ by
      obtain ⟨q₀, rfl⟩ := S.mkQ_surjective q
      exact LinearMap.congr_fun h q₀
    have h1 : Module.length O (LinearMap.ker res) = Module.length O ((Q ⧸ S) →ₗ[ℤ_[p]] B) := by
      rw [h_ker]
      exact (LinearEquiv.ofInjective inc h_inj_inc).symm.length_eq
    have hex_res : Module.length O (Q →ₗ[ℤ_[p]] B) =
        Module.length O (LinearMap.ker res) + Module.length O (LinearMap.range res) := by
      have hex : Function.Exact (LinearMap.ker res).subtype res.rangeRestrict := fun y ↦ by
        simp [LinearMap.mem_ker, Subtype.ext_iff]
      have hlen := Module.length_eq_add_of_exact (LinearMap.ker res).subtype res.rangeRestrict
        (LinearMap.ker res).injective_subtype res.surjective_rangeRestrict hex
      simpa [LinearMap.range_rangeRestrict] using hlen
    -- Bound `Hom(S, B)` by `torsionBy O B (p : O)` via evaluating at the cyclic generator.
    let gen : S := eS.symm (Ideal.Quotient.mk _ 1)
    have hgen_tor : (p : ℤ_[p]) • gen = 0 := by
      apply eS.injective
      rw [map_smul, map_zero, eS.apply_symm_apply]
      change (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) (p : ℤ_[p])) *
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) 1 = 0
      rw [map_one, mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have hgen_span : ∀ s : S, ∃ r : ℤ_[p], r • gen = s := fun s ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eS s)
      refine ⟨r, eS.injective ?_⟩
      rw [map_smul, eS.apply_symm_apply]
      change Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) r *
        Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p])}) 1 = eS s
      rw [map_one, mul_one, hr]
    let ev : (S →ₗ[ℤ_[p]] B) →ₗ[O] torsionBy O B (p : O) :=
      { toFun := fun φ ↦ ⟨φ gen, by
          have hp0 : (p : O) • φ gen = 0 := by
            calc (p : O) • φ gen = (p : ℕ) • φ gen := Nat.cast_smul_eq_nsmul O p (φ gen)
              _ = (p : ℤ_[p]) • φ gen := (Nat.cast_smul_eq_nsmul ℤ_[p] p (φ gen)).symm
              _ = φ ((p : ℤ_[p]) • gen) := (φ.map_smul (p : ℤ_[p]) gen).symm
              _ = 0 := by rw [hgen_tor, map_zero]
          exact hp0⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hev_inj : Function.Injective ev := fun φ₁ φ₂ h ↦ LinearMap.ext fun s ↦ by
      obtain ⟨r, rfl⟩ := hgen_span s
      have hg : φ₁ gen = φ₂ gen := congrArg Subtype.val h
      rw [φ₁.map_smul, φ₂.map_smul, hg]
    have hS_hom : Module.length O (S →ₗ[ℤ_[p]] B) ≤ addVal O (p : O) :=
      (Module.length_le_of_injective ev hev_inj).trans (length_torsionBy_quotSpan_pow_le ν)
    have hlen_add : Module.length ℤ_[p] Q = Module.length ℤ_[p] S + Module.length ℤ_[p] (Q ⧸ S) :=
      Module.length_eq_add_of_exact S.subtype S.mkQ S.injective_subtype S.mkQ_surjective
        (LinearMap.exact_subtype_mkQ S)
    have hlen_fin : Module.length ℤ_[p] Q ≠ ⊤ := Module.length_ne_top
    have hlen_q_fin : Module.length ℤ_[p] (Q ⧸ S) ≠ ⊤ := by
      rw [hlen_add] at hlen_fin
      exact fun h ↦ hlen_fin (by simp [h])
    have h_len_hom : Module.length O (Q →ₗ[ℤ_[p]] B) ≤
        Module.length O ((Q ⧸ S) →ₗ[ℤ_[p]] B) + Module.length O (S →ₗ[ℤ_[p]] B) := by
      rw [hex_res, h1]
      gcongr
      exact Module.length_le_of_injective _ (Submodule.subtype_injective _)
    calc Module.length O (Q →ₗ[ℤ_[p]] B)
        ≤ Module.length O ((Q ⧸ S) →ₗ[ℤ_[p]] B) + Module.length O (S →ₗ[ℤ_[p]] B) := h_len_hom
      _ ≤ (Module.length ℤ_[p] (Q ⧸ S)).toNat • addVal O (p : O) + addVal O (p : O) :=
          add_le_add (ih _ hlt rfl) hS_hom
      _ = ((Module.length ℤ_[p] (Q ⧸ S)).toNat + 1) • addVal O (p : O) := by
          rw [add_nsmul, one_nsmul]
      _ = (Module.length ℤ_[p] Q).toNat • addVal O (p : O) := by
          rw [hlen_add, hlenS, add_comm (1 : ℕ∞), ENat.toNat_add hlen_q_fin (by simp), ENat.toNat_one]

end PadicIntLength

/-! ### Part 2: Concrete `shaOdd` Galois Restriction to `Gal(Ω / E_∞)` (`BS2_lead` Step 1) -/

section ShaOddRestriction

open New New.Selmer Matrix.Module

/-- The subgroup `cycKer E ℓ = ker(cyclotomicChar Ω ℓ) = Gal(Ω / E_∞)`. -/
def cycKer (E : Type) [Field E] [EmbeddedNumberField E] (ℓ : ℕ) [Fact ℓ.Prime] : Subgroup Gal(Ω/E) :=
  (cyclotomicChar Ω ℓ).ker

/-- Conjugation by complex conjugation preserves `cycKer E ℓ`. -/
lemma conjGal_mem_cycKer {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    {ℓ : ℕ} [ThePrime ℓ] {h : Gal(Ω/E)} (hh : h ∈ cycKer E ℓ) :
    conjGal h ∈ cycKer E ℓ := by
  rw [cycKer, MonoidHom.mem_ker] at hh ⊢
  rw [cyclotomicChar_conjGal, hh]

/-- Conjugation by any `g₀ : Gal(Ω/E)` preserves `cycKer E ℓ`. -/
lemma mul_conj_mem_cycKer {E : Type} [Field E] [EmbeddedNumberField E] {ℓ : ℕ} [Fact ℓ.Prime]
    (g₀ : Gal(Ω/E)) {h : Gal(Ω/E)} (hh : h ∈ cycKer E ℓ) :
    g₀ * h * g₀⁻¹ ∈ cycKer E ℓ := by
  rw [cycKer, MonoidHom.mem_ker] at hh ⊢
  simp [map_mul, map_inv, hh]

/-- Locally constant additive homomorphisms `Additive (cycKer E ℓ) →+ QuotSpan (ℓ^ν)` that are
unramified outside `ℓ`, trivial on `shaLocalSet ℓ E e`, odd under `conjGal` (for `e ≠ 0`), and
transform by `κ(g₀)^(-e)` under conjugation by `g₀`. -/
def TwistedUnramSplitHom (ℓ : ℕ) [ThePrime ℓ] (E : Type) [Field E] [CMFieldWithRoot5040 E]
    (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O] (e ν : ℕ) (g₀ : Gal(Ω/E)) :
    Submodule O (Additive (cycKer E ℓ) →+ New.QuotSpan ((ℓ : O) ^ ν)) where
  carrier := {φ | IsLocallyConstant (fun h : cycKer E ℓ ↦ φ (Additive.ofMul h)) ∧
    (∀ h : cycKer E ℓ, (h : Gal(Ω/E)) ∈ inertiaAbove (placesDividing E ℓ)ᶜ →
      φ (Additive.ofMul h) = 0) ∧
    (∀ h : cycKer E ℓ, (h : Gal(Ω/E)) ∈ shaLocalSet ℓ E e → φ (Additive.ofMul h) = 0) ∧
    (e ≠ 0 → ∀ h : cycKer E ℓ,
      φ (Additive.ofMul ⟨conjGal h.1, conjGal_mem_cycKer h.2⟩) = - φ (Additive.ofMul h)) ∧
    (∀ h : cycKer E ℓ,
      φ (Additive.ofMul ⟨g₀ * h.1 * g₀⁻¹, mul_conj_mem_cycKer g₀ h.2⟩) =
        cyclotomicInv ℓ E O g₀ ^ e • φ (Additive.ofMul h))}
  add_mem' := by
    rintro φ ψ ⟨hφ1, hφ2, hφ3, hφ4, hφ5⟩ ⟨hψ1, hψ2, hψ3, hψ4, hψ5⟩
    exact ⟨hφ1.add hψ1, fun h hh ↦ by simp [hφ2 h hh, hψ2 h hh],
      fun h hh ↦ by simp [hφ3 h hh, hψ3 h hh],
      fun he h ↦ by simp [hφ4 he h, hψ4 he h, add_comm],
      fun h ↦ by simp [hφ5 h, hψ5 h, smul_add]⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ neg_zero.symm, fun _ ↦ (smul_zero _).symm⟩
  smul_mem' := by
    rintro c φ ⟨hφ1, hφ2, hφ3, hφ4, hφ5⟩
    refine ⟨hφ1.comp (c • ·), fun h hh ↦ by simp [hφ2 h hh],
      fun h hh ↦ by simp [hφ3 h hh], fun he h ↦ by simp [hφ4 he h], fun h ↦ ?_⟩
    show c • φ (Additive.ofMul ⟨g₀ * h.1 * g₀⁻¹, _⟩) =
      cyclotomicInv ℓ E O g₀ ^ e • (c • φ (Additive.ofMul h))
    rw [hφ5 h, smul_comm]

/-- **Concrete Step 1 of `BS2_lead` (0 `sorry`)**: when `e ≠ 0` and `g₀` generates `Gal(Ω/E)`
modulo `ker(cyclotomicChar Ω ℓ)`, restriction to `cycKer E ℓ = Gal(Ω / E_∞)` has kernel of length
at most `addVal O (2 : O)`, hence
`length O (shaOdd ℓ E O e ν) ≤ addVal O (2 : O) + length O (TwistedUnramSplitHom ℓ E O e ν g₀)`. -/
theorem length_shaOdd_le_addVal_two_add_twistedHom {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E]
    [CMFieldWithRoot5040 E] {O : Type} [CommRing O] [PadicIntegerRing O ℓ] {e ν : ℕ}
    (he : e ≠ 0) {g₀ : Gal(Ω/E)} (hg₀ : (cyclotomicChar Ω ℓ).IsGeneratorModKer g₀) :
    Module.length O (shaOdd ℓ E O e ν) ≤
      addVal O (2 : O) + Module.length O (TwistedUnramSplitHom ℓ E O e ν g₀) := by
  have hcyc (h : cycKer E ℓ) : cyclotomicChar Ω ℓ h.1 = 1 := h.2
  -- Restrict `z ∈ shaOdd` to `Additive (cycKer E ℓ)` evaluating at `()`.
  let resFun (z : shaOdd ℓ E O e ν) : Additive (cycKer E ℓ) →+ New.QuotSpan ((ℓ : O) ^ ν) :=
    { toFun := fun h ↦ z.1 (Additive.toMul h).1 ()
      map_zero' := by
        obtain ⟨-, -, hsel⟩ := (mem_shaOdd).1 z.2
        obtain ⟨hcoc, -, -, -⟩ := (mem_selmerModule_iff).1 hsel
        have h1 : z.1 1 = 0 :=
          (add_left_cancel (by simpa [mul_one, tateTwist, map_one, one_smul, add_zero] using
            (hcoc 1 1).symm : z.1 1 + 0 = z.1 1 + z.1 1)).symm
        simp [h1]
      map_add' := fun h₁ h₂ ↦ by
        obtain ⟨-, -, hsel⟩ := (mem_shaOdd).1 z.2
        obtain ⟨hcoc, -, -, -⟩ := (mem_selmerModule_iff).1 hsel
        have ht : tateTwist ℓ E O e (Additive.toMul h₁).1 = 1 := by
          simp [tateTwist, cyclotomicInv, hcyc (Additive.toMul h₁)]
        have h12 := congrFun (hcoc (Additive.toMul h₁).1 (Additive.toMul h₂).1) ()
        simpa [ht] using h12 }
  have hres_mem (z : shaOdd ℓ E O e ν) : resFun z ∈ TwistedUnramSplitHom ℓ E O e ν g₀ := by
    obtain ⟨hloc, hminus, hsel⟩ := (mem_shaOdd).1 z.2
    obtain ⟨hcoc, hunr, -, hlc⟩ := (mem_selmerModule_iff).1 hsel
    refine ⟨(hlc.comp_continuous continuous_subtypeVal).comp (fun f : Unit → New.QuotSpan ((ℓ : O) ^ ν) ↦ f ()),
      fun h hh ↦ congrFun (hunr h.1 hh) (), fun h hh ↦ congrFun (hloc h.1 hh) (),
      fun _ h ↦ congrFun (hminus he h.1) (), fun h ↦ ?_⟩
    -- Compute `z(g₀ * h * g₀⁻¹) = cyclotomicInv g₀ ^ e • z(h)`.
    have h01 : z.1 (g₀ * h.1) = z.1 g₀ + cyclotomicInv ℓ E O g₀ ^ e • z.1 h.1 := by
      simpa [tateTwist] using hcoc g₀ h.1
    have hinv : z.1 (g₀ * g₀⁻¹) = z.1 g₀ + cyclotomicInv ℓ E O g₀ ^ e • z.1 g₀⁻¹ := by
      simpa [tateTwist] using hcoc g₀ g₀⁻¹
    have hz1 : z.1 1 = 0 :=
      (add_left_cancel (by simpa [mul_one, tateTwist, map_one, one_smul, add_zero] using
        (hcoc 1 1).symm : z.1 1 + 0 = z.1 1 + z.1 1)).symm
    rw [mul_inv_cancel, hz1] at hinv
    have h12 : z.1 (g₀ * h.1 * g₀⁻¹) =
        z.1 (g₀ * h.1) + cyclotomicInv ℓ E O g₀ ^ e • z.1 g₀⁻¹ := by
      simpa [tateTwist, cyclotomicInv, map_mul, hcyc h] using hcoc (g₀ * h.1) g₀⁻¹
    simp only [resFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
    rw [h12, h01]
    simp only [Pi.add_apply, Pi.smul_apply]
    have hinv0 : z.1 g₀ () + cyclotomicInv ℓ E O g₀ ^ e • z.1 g₀⁻¹ () = 0 :=
      congrFun hinv.symm ()
    linear_combination hinv0
  let res : shaOdd ℓ E O e ν →ₗ[O] TwistedUnramSplitHom ℓ E O e ν g₀ :=
    { toFun := fun z ↦ ⟨resFun z, hres_mem z⟩
      map_add' := fun _ _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (AddMonoidHom.ext fun _ ↦ rfl) }
  -- Map `ker res` injectively into `torsionBy O (QuotSpan (ℓ^ν)) 2` via `z ↦ z g₀ ()`.
  let evKer : LinearMap.ker res →ₗ[O] torsionBy O (New.QuotSpan ((ℓ : O) ^ ν)) (2 : O) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z.1 g₀ (), by
        rw [mem_torsionBy_iff]
        have hres0 : ∀ h ∈ cycKer E ℓ, z.1 h () = 0 := fun h hh ↦ by
          have := congrArg (fun φ ↦ (φ.1 : Additive (cycKer E ℓ) →+ _) (Additive.ofMul ⟨h, hh⟩)) hz
          simpa [res, resFun] using this
        have hδ : conjGal g₀ * g₀⁻¹ ∈ cycKer E ℓ := by
          rw [cycKer, MonoidHom.mem_ker, map_mul, map_inv, cyclotomicChar_conjGal, mul_inv_cancel]
        obtain ⟨-, hminus, hsel⟩ := (mem_shaOdd).1 z.2
        obtain ⟨hcoc, -, -, -⟩ := (mem_selmerModule_iff).1 hsel
        have hconj_eq : z.1 (conjGal g₀) () = z.1 g₀ () := by
          have := hcoc (conjGal g₀ * g₀⁻¹) g₀
          rw [mul_assoc, inv_mul_cancel, mul_one] at this
          have htriv : tateTwist ℓ E O e (conjGal g₀ * g₀⁻¹) = 1 := by
            simp [tateTwist, cyclotomicInv, show cyclotomicChar Ω ℓ (conjGal g₀ * g₀⁻¹) = 1 from hδ]
          simpa [htriv, hres0 _ hδ] using congrFun this ()
        have hneg : z.1 (conjGal g₀) () = -z.1 g₀ () := congrFun (hminus he g₀) ()
        have h2 : (2 : O) • z.1 g₀ () = z.1 g₀ () - (-z.1 g₀ ()) := by module
        rw [h2, ← hneg, hconj_eq, sub_self]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective evKer := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq ↦ by
    suffices hdiff : z₁ - z₂ = 0 by
      ext1
      exact sub_eq_zero.mp hdiff
    let z := z₁ - z₂
    have hz_ker : res z = 0 := by simp [z, map_sub, LinearMap.mem_ker.mp hz₁, LinearMap.mem_ker.mp hz₂]
    have hz_g₀ : z.1 g₀ = 0 := funext fun () ↦ sub_eq_zero.mpr (congrArg Subtype.val heq)
    obtain ⟨-, -, hsel⟩ := (mem_shaOdd).1 z.2
    obtain ⟨hcoc, -, -, hlc⟩ := (mem_selmerModule_iff).1 hsel
    have hz1 : z.1 1 = 0 :=
      (add_left_cancel (by simpa [mul_one, tateTwist, map_one, one_smul, add_zero] using
        (hcoc 1 1).symm : z.1 1 + 0 = z.1 1 + z.1 1)).symm
    let Z : Subgroup Gal(Ω/E) :=
      { carrier := {g | z.1 g = 0}
        one_mem' := hz1
        mul_mem' := fun {a b} ha hb ↦ by
          change z.1 (a * b) = 0
          rw [hcoc a b, ha, hb, smul_zero, add_zero]
        inv_mem' := fun {a} ha ↦ by
          change z.1 a⁻¹ = 0
          have hba := hcoc a⁻¹ a
          rw [inv_mul_cancel, hz1, ha, smul_zero, add_zero] at hba
          exact hba.symm }
    have hZ_closed : IsClosed (Z : Set Gal(Ω/E)) := hlc.isClosed_fiber 0
    have hZ_cyc : cycKer E ℓ ≤ Z := fun h hh ↦ by
      have := congrArg (fun φ ↦ (φ.1 : Additive (cycKer E ℓ) →+ _) (Additive.ofMul ⟨h, hh⟩)) hz_ker
      ext u
      simpa [res, resFun] using this
    have hZ_top : Z = ⊤ := hg₀ Z hZ_closed hZ_cyc hz_g₀
    ext g u
    have hgZ : z.1 g = 0 := hZ_top.ge (Subgroup.mem_top g)
    exact congrFun hgZ u
  have hex_top : Module.length O (shaOdd ℓ E O e ν) =
      Module.length O (LinearMap.ker res) + Module.length O (LinearMap.range res) := by
    have hex : Function.Exact (LinearMap.ker res).subtype res.rangeRestrict := by
      intro y
      constructor
      · intro hy
        exact ⟨⟨y, LinearMap.mem_ker.mpr (Subtype.ext_iff.mp hy)⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact Subtype.ext (LinearMap.mem_ker.mp hx)
    have hlen := Module.length_eq_add_of_exact (LinearMap.ker res).subtype res.rangeRestrict
      (LinearMap.ker res).injective_subtype res.surjective_rangeRestrict hex
    simpa [LinearMap.range_rangeRestrict] using hlen
  have hker_le : Module.length O (LinearMap.ker res) ≤ addVal O (2 : O) := by
    calc Module.length O (LinearMap.ker res)
        ≤ Module.length O (torsionBy O (New.QuotSpan ((ℓ : O) ^ ν)) (2 : O)) :=
          Module.length_le_of_injective evKer hev_inj
      _ ≤ addVal O (2 : O) := by
          obtain rfl | hodd := (Fact.out : ℓ.Prime).eq_two_or_odd'
          · exact length_torsionBy_quotSpan_pow_le ν
          · have h2u : IsUnit (2 : O) := by
              have h : IsUnit ((2 : ℕ) : O) := by
                simpa only [map_natCast] using
                  (PadicInt.isUnit_natCast_of_coprime (Nat.coprime_two_right.2 hodd)).map
                    (algebraMap ℤ_[ℓ] O)
              exact_mod_cast h
            have hbot : torsionBy O (New.QuotSpan ((ℓ : O) ^ ν)) (2 : O) = ⊥ :=
              eq_bot_iff.mpr fun x hx ↦ by
                have hx0 : (h2u.unit : O) • x = 0 := by rwa [IsUnit.unit_spec]
                have hx1 := congrArg (((h2u.unit⁻¹ : Oˣ) : O) • ·) hx0
                rwa [smul_smul, Units.inv_mul, one_smul, smul_zero] at hx1
            rw [hbot, Module.length_bot]
            exact zero_le
  have hrange_le : Module.length O (LinearMap.range res) ≤
      Module.length O (TwistedUnramSplitHom ℓ E O e ν g₀) :=
    Module.length_le_of_injective _ (Submodule.subtype_injective _)
  rw [hex_top]
  exact add_le_add hker_le hrange_le

end ShaOddRestriction

/-! ### Part 3: Canonical Global Arithmetic Iwasawa Modules and Bridges -/

/-! #### Part 3a: Canonical Cyclotomic `ℤ_p`-Tower -/

section CyclotomicZpTower

open Classical in
/-- Projection of `ℤ_[p]ˣ` onto the torsion-free principal unit group `1 + p^(2 or 1) ℤ_p`:
at `p = 2`, sends `u ↦ ±u` into `1 + 4ℤ_2`; at odd `p`, sends `u ↦ u^(p-1)` into `1 + pℤ_p`. -/
noncomputable def cycSignlessProj (p : ℕ) [hp : Fact p.Prime] : ℤ_[p]ˣ →* ℤ_[p]ˣ :=
  if hp2 : p = 2 then
    { toFun := fun u ↦ if u ∈ TauCeti.unitsPrincipal p 2 then u else -u
      map_one' := by simp
      map_mul' := fun u v ↦ by
        have hsq : ∀ w : ℤ_[p]ˣ, -w ∈ TauCeti.unitsPrincipal p 2 ↔
            w ∉ TauCeti.unitsPrincipal p 2 := by
          subst hp2
          exact fun w ↦ TauCeti.neg_mem_unitsPrincipal_two_two_iff
        by_cases hu : u ∈ TauCeti.unitsPrincipal p 2 <;>
          by_cases hv : v ∈ TauCeti.unitsPrincipal p 2
        · have huv := (TauCeti.unitsPrincipal p 2).mul_mem hu hv
          simp [hu, hv, huv]
        · have hv' : -v ∈ TauCeti.unitsPrincipal p 2 := (hsq v).2 hv
          have huv' : -(u * v) ∈ TauCeti.unitsPrincipal p 2 := by
            simpa [mul_neg] using (TauCeti.unitsPrincipal p 2).mul_mem hu hv'
          have huv : u * v ∉ TauCeti.unitsPrincipal p 2 := fun h ↦ (hsq (u * v)).1 huv' h
          simp [hu, hv, huv]
        · have hu' : -u ∈ TauCeti.unitsPrincipal p 2 := (hsq u).2 hu
          have huv' : -(u * v) ∈ TauCeti.unitsPrincipal p 2 := by
            simpa [neg_mul] using (TauCeti.unitsPrincipal p 2).mul_mem hu' hv
          have huv : u * v ∉ TauCeti.unitsPrincipal p 2 := fun h ↦ (hsq (u * v)).1 huv' h
          simp [hu, hv, huv]
        · have hu' : -u ∈ TauCeti.unitsPrincipal p 2 := (hsq u).2 hu
          have hv' : -v ∈ TauCeti.unitsPrincipal p 2 := (hsq v).2 hv
          have huv : u * v ∈ TauCeti.unitsPrincipal p 2 := by
            simpa [neg_mul_neg] using (TauCeti.unitsPrincipal p 2).mul_mem hu' hv'
          simp [hu, hv, huv] }
  else
    powMonoidHom (p - 1)

theorem continuous_cycSignlessProj (p : ℕ) [hp : Fact p.Prime] :
    Continuous (cycSignlessProj p) := by
  by_cases hp2 : p = 2
  · subst hp2
    classical
    rw [continuous_iff_isClosed]
    intro s hs
    have hopen : IsOpen (TauCeti.unitsPrincipal 2 2 : Set ℤ_[2]ˣ) :=
      TauCeti.isOpen_unitsPrincipal 2 2
    have hclosed : IsClosed (TauCeti.unitsPrincipal 2 2 : Set ℤ_[2]ˣ) :=
      TauCeti.isClosed_unitsPrincipal 2 2
    have hpre : (cycSignlessProj 2 ⁻¹' s) =
        ((TauCeti.unitsPrincipal 2 2 : Set ℤ_[2]ˣ) ∩ s) ∪
          ((TauCeti.unitsPrincipal 2 2 : Set ℤ_[2]ˣ)ᶜ ∩ ((-1 * · : ℤ_[2]ˣ → ℤ_[2]ˣ) ⁻¹' s)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, neg_one_mul]
      by_cases hu : u ∈ TauCeti.unitsPrincipal 2 2
      · have heq : cycSignlessProj 2 u = u := by
          rw [cycSignlessProj, dite_eq_left rfl]
          change (if u ∈ TauCeti.unitsPrincipal 2 2 then u else -u) = u
          exact ite_eq_left hu
        rw [heq]
        simp [hu]
      · have heq : cycSignlessProj 2 u = -u := by
          rw [cycSignlessProj, dite_eq_left rfl]
          change (if u ∈ TauCeti.unitsPrincipal 2 2 then u else -u) = -u
          exact ite_eq_right hu
        rw [heq]
        simp [hu]
    rw [hpre]
    exact (hclosed.inter hs).union
      (hopen.isClosed_compl.inter (hs.preimage (continuous_const.mul continuous_id)))
  · simp only [cycSignlessProj, dite_eq_right hp2]
    exact continuous_pow (p - 1)

theorem cycSignlessProj_mem_unitsPrincipal (p : ℕ) [hp : Fact p.Prime] (u : ℤ_[p]ˣ) :
    cycSignlessProj p u ∈ TauCeti.unitsPrincipal p (if p = 2 then 2 else 1) := by
  by_cases hp2 : p = 2
  · classical
    subst hp2
    rw [ite_eq_left rfl]
    change (if u ∈ TauCeti.unitsPrincipal 2 2 then u else -u) ∈ TauCeti.unitsPrincipal 2 2
    split_ifs with hu
    · exact hu
    · exact TauCeti.neg_mem_unitsPrincipal_two_two_iff.2 hu
  · simp only [cycSignlessProj, dite_eq_right hp2, ite_eq_right hp2, powMonoidHom_apply]
    rw [TauCeti.mem_unitsPrincipal_one_iff_residue, Units.val_pow_eq_pow_val, map_pow]
    have hne : IsLocalRing.residue ℤ_[p] (u : ℤ_[p]) ≠ 0 := by
      rw [Ne, IsLocalRing.residue_eq_zero_iff]
      exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
    have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := PadicInt.card_residueField p
    let : Fintype (IsLocalRing.ResidueField ℤ_[p]) :=
      Fintype.ofFinite (IsLocalRing.ResidueField ℤ_[p])
    have hpcard : Fintype.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
      rw [← Nat.card_eq_fintype_card, hcard]
    have hres := FiniteField.pow_card_sub_one_eq_one (IsLocalRing.residue ℤ_[p] (u : ℤ_[p])) hne
    rwa [hpcard] at hres

@[simp]
theorem cycSignlessProj_neg_one (p : ℕ) [hp : Fact p.Prime] :
    cycSignlessProj p (-1) = 1 := by
  by_cases hp2 : p = 2
  · classical
    subst hp2
    have hnot : (-1 : ℤ_[2]ˣ) ∉ TauCeti.unitsPrincipal 2 2 := by
      rw [TauCeti.neg_one_mem_unitsPrincipal_two_iff]
      omega
    change (if (-1 : ℤ_[2]ˣ) ∈ TauCeti.unitsPrincipal 2 2 then (-1 : ℤ_[2]ˣ) else -(-1)) = 1
    simp [hnot]
  · obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
    have hsub : p - 1 = 2 * k := by omega
    simp [cycSignlessProj, dite_eq_right hp2, hsub, pow_mul]

/-- Cyclotomic character of `Gal(AlgebraicClosure K / K)` composed with `cycSignlessProj p`. -/
def cycAbsChar (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Gal(AlgebraicClosure K / K) →* ℤ_[p]ˣ :=
  (cycSignlessProj p).comp
    ((cyclotomicCharacter (AlgebraicClosure K) p).comp
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure K / K) (AlgebraicClosure K)))

theorem continuous_cycAbsChar (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Continuous (cycAbsChar K p) :=
  (continuous_cycSignlessProj p).comp (cyclotomicCharacter.continuous p K (AlgebraicClosure K))

/-- For any number field `K` and prime `p`, `(localCyclotomicCharacter p K).range` is infinite. -/
theorem infinite_range_localCyclotomicCharacter_numberField (K : Type) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] :
    Infinite (TauCeti.localCyclotomicCharacter p K).range := by
  classical
  rw [← not_finite_iff_infinite]
  intro hfin
  set A : Set ℤ_[p]ˣ := ((TauCeti.localCyclotomicCharacter p K).range : Set ℤ_[p]ˣ)
  have hAfin : A.Finite := Set.finite_coe_iff.mp hfin
  set N := Module.finrank ℚ K
  set n := N * A.ncard + 1
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (p ^ n)
  have hint : IsIntegral K ξ := Algebra.IsIntegral.isIntegral ξ
  have hK : (minpoly K ξ).natDegree ≤ A.ncard := by
    have hroots : (minpoly K ξ).rootSet (AlgebraicClosure K) ⊆
        (fun a : ℤ_[p]ˣ ↦ ξ ^ (PadicInt.toZModPow n (a : ℤ_[p])).val) '' A := by
      intro y hy
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
        hint.isAlgebraic (Polynomial.mem_rootSet.mp hy).2
      let τ : Field.absoluteGaloisGroup K := σ
      refine ⟨TauCeti.localCyclotomicCharacter p K τ, ⟨τ, rfl⟩, ?_⟩
      beta_reduce
      rw [← hσ, TauCeti.localCyclotomicCharacter_apply]
      exact (cyclotomicCharacter.spec p τ.toRingEquiv ξ hξ.pow_eq_one).symm
    rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K ξ)
        (IsAlgClosed.splits ((minpoly K ξ).map (algebraMap K (AlgebraicClosure K)))),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hroots (hAfin.image _)).trans (Set.ncard_image_le hAfin)
  have hQ : (minpoly ℚ ξ).natDegree = (p ^ n).totient := by
    rw [← minpoly.eq_of_irreducible_of_monic
        (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.out.pos n)) ?_
        (Polynomial.cyclotomic.monic _ _),
      Polynomial.natDegree_cyclotomic]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hξ.isRoot_cyclotomic (pow_pos hp.out.pos n)
  have hle : (minpoly ℚ ξ).natDegree ≤ N * (minpoly K ξ).natDegree := by
    let L := IntermediateField.adjoin K {ξ}
    have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hint
    have : FiniteDimensional ℚ L := Module.Finite.trans (R := ℚ) K L
    let ξL : L := ⟨ξ, IntermediateField.subset_adjoin K _ (Set.mem_singleton ξ)⟩
    have hminQ : minpoly ℚ ξ = minpoly ℚ ξL := by
      have h := minpoly.algHom_eq (L.val.restrictScalars ℚ)
        (L.val.restrictScalars ℚ).injective ξL
      simpa [ξL] using h
    have hminK : minpoly K ξ = minpoly K ξL := by
      have h := minpoly.algHom_eq L.val L.val.injective ξL
      simpa [ξL] using h
    have hdegK : Module.finrank K L = (minpoly K ξ).natDegree :=
      IntermediateField.adjoin.finrank hint
    have h := minpoly.natDegree_le (A := ℚ) ξL
    rwa [← Module.finrank_mul_finrank ℚ K L, hdegK, ← hminQ] at h
  have hlt : N * A.ncard < (p ^ n).totient := by
    rw [Nat.totient_prime_pow_succ hp.out]
    have h1 : N * A.ncard < p ^ (N * A.ncard) := Nat.lt_pow_self hp.out.one_lt
    have h2 : 0 < p - 1 := by have := hp.out.two_le; omega
    exact h1.trans_le (Nat.le_mul_of_pos_right _ h2)
  have htot : (p ^ n).totient ≤ N * A.ncard := hQ ▸ hle.trans (Nat.mul_le_mul_left N hK)
  omega

theorem range_cycAbsChar_eq_unitsPrincipal_exists (K : Type) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ f : ℕ, (if p = 2 then 2 else 1) ≤ f ∧
      (cycAbsChar K p).range = TauCeti.unitsPrincipal p f := by
  classical
  have hle : (cycAbsChar K p).range ≤ TauCeti.unitsPrincipal p (if p = 2 then 2 else 1) := by
    rintro _ ⟨σ, rfl⟩
    exact cycSignlessProj_mem_unitsPrincipal p _
  have hclosed : IsClosed ((cycAbsChar K p).range : Set ℤ_[p]ˣ) :=
    (isCompact_range (continuous_cycAbsChar K p)).isClosed
  have hne : (cycAbsChar K p).range ≠ ⊥ := by
    intro hbot
    let m : ℕ := if p = 2 then 2 else p - 1
    have hm : 0 < m := by
      by_cases hp2 : p = 2
      · simp [m, hp2]
      · have := hp.out.two_le; simp [m, hp2]; omega
    have hpow_one : ∀ u ∈ (TauCeti.localCyclotomicCharacter p K).range, u ^ m = 1 := by
      rintro _ ⟨σ, rfl⟩
      have h1 : cycAbsChar K p (σ : Gal(AlgebraicClosure K / K)) = 1 := by
        rw [← Subgroup.mem_bot, ← hbot]
        exact ⟨σ, rfl⟩
      have hloc : ((cyclotomicCharacter (AlgebraicClosure K) p)
          ((MulSemiringAction.toRingAut Gal(AlgebraicClosure K / K) (AlgebraicClosure K)) σ)) =
          TauCeti.localCyclotomicCharacter p K σ :=
        (TauCeti.localCyclotomicCharacter_apply p K σ).symm
      have h1' : cycSignlessProj p (TauCeti.localCyclotomicCharacter p K σ) = 1 := by
        rw [← hloc]
        exact h1
      by_cases hp2 : p = 2
      · rw [cycSignlessProj, dite_eq_left hp2] at h1'
        have h1'' : (if TauCeti.localCyclotomicCharacter p K σ ∈ TauCeti.unitsPrincipal p 2
            then TauCeti.localCyclotomicCharacter p K σ
            else -TauCeti.localCyclotomicCharacter p K σ) = 1 := by
          simpa using h1'
        have hm2 : m = 2 := by simp [m, hp2]
        rw [hm2]
        split_ifs at h1''
        · rw [h1'', one_pow]
        · rw [← neg_sq, h1'', one_pow]
      · rw [cycSignlessProj, dite_eq_right hp2] at h1'
        have hm' : m = p - 1 := by simp [m, hp2]
        rw [hm']
        exact h1'
    have hne0 : (Polynomial.X ^ m - 1 : ℤ_[p][X]) ≠ 0 := by
      intro h
      have hc := congrArg (fun q : ℤ_[p][X] ↦ q.coeff m) h
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
      simp [hm.ne'] at hc
    have hfin_range : ((TauCeti.localCyclotomicCharacter p K).range : Set ℤ_[p]ˣ).Finite := by
      refine ((Polynomial.X ^ m - 1 : ℤ_[p][X]).roots.toFinset.preimage Units.val
        Units.val_injective.injOn).finite_toSet.subset ?_
      intro u hu
      have hpm := hpow_one u hu
      rw [Finset.mem_coe, Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hne0,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero, ← Units.val_pow_eq_pow_val,
        hpm, Units.val_one]
    exact (infinite_range_localCyclotomicCharacter_numberField K p).not_finite
      (Set.finite_coe_iff.mpr hfin_range)
  exact TauCeti.exists_eq_unitsPrincipal_of_isClosed (by split_ifs <;> omega)
    (fun h ↦ by simp [h]) hclosed hle hne

/-- The exact minimal `p`-adic level `k₀` of `(cycAbsChar K p).range = U^(k₀)`:
`k₀ ≥ 2` when `p = 2` (`1 + 4ℤ_2`), and `k₀ ≥ 1` when `p` is odd (`1 + pℤ_p`). -/
noncomputable def cycK0 (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : ℕ :=
  (range_cycAbsChar_eq_unitsPrincipal_exists K p).choose

theorem cycK0_ge (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    (if p = 2 then 2 else 1) ≤ cycK0 K p :=
  (range_cycAbsChar_eq_unitsPrincipal_exists K p).choose_spec.1

theorem cycK0_pos (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    0 < cycK0 K p := by
  have h := cycK0_ge K p
  split_ifs at h <;> omega

theorem range_cycAbsChar (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    (cycAbsChar K p).range = TauCeti.unitsPrincipal p (cycK0 K p) :=
  (range_cycAbsChar_eq_unitsPrincipal_exists K p).choose_spec.2

/-- The subgroup of `Gal(AlgebraicClosure K / K)` fixing the cyclotomic `ℤ_p`-extension `K_∞`. -/
def cycZpSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Subgroup Gal(AlgebraicClosure K / K) :=
  (cycAbsChar K p).ker

instance isClosed_cycZpSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    IsClosed (cycZpSubgroup K p : Set Gal(AlgebraicClosure K / K)) := by
  rw [cycZpSubgroup, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage (continuous_cycAbsChar K p)

instance normal_cycZpSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    (cycZpSubgroup K p).Normal :=
  MonoidHom.normal_ker (cycAbsChar K p)

/-- The canonical cyclotomic `ℤ_p`-extension `K_∞` of `K` inside `AlgebraicClosure K`. -/
noncomputable def cycZpField (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (cycZpSubgroup K p)

/-- Canonical closed subgroup representation of `cycZpSubgroup K p`. -/
def cycZpClosedSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ClosedSubgroup Gal(AlgebraicClosure K / K) :=
  ⟨cycZpSubgroup K p, isClosed_cycZpSubgroup K p⟩

instance normal_cycZpClosedSubgroup (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : (cycZpClosedSubgroup K p).toSubgroup.Normal :=
  normal_cycZpSubgroup K p

instance isGalois_cycZpField (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    IsGalois K (cycZpField K p) := by
  rw [← InfiniteGalois.normal_iff_isGalois]
  let H : ClosedSubgroup Gal(AlgebraicClosure K / K) := cycZpClosedSubgroup K p
  change (IntermediateField.fixedField H.toSubgroup).fixingSubgroup.Normal
  rw [InfiniteGalois.fixingSubgroup_fixedField H]
  exact normal_cycZpSubgroup K p

/-- The Galois group `Γ_K = Gal(K_∞ / K)` of the cyclotomic `ℤ_p`-extension of `K`. -/
abbrev cycZpGal (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Type _ :=
  Gal(cycZpField K p / K)

/-- The injective homomorphism `cycZpGal K p →* ℤ_[p]ˣ` induced by `cycAbsChar K p`. -/
noncomputable def cycZpToUnits (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    cycZpGal K p →* ℤ_[p]ˣ :=
  (QuotientGroup.kerLift (cycAbsChar K p)).comp
    (InfiniteGalois.normalAutEquivQuotient (cycZpClosedSubgroup K p)).symm.toMonoidHom

theorem cycZpToUnits_comp_restrictNormalHom (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (σ : Gal(AlgebraicClosure K / K)) :
    cycZpToUnits K p (AlgEquiv.restrictNormalHom (cycZpField K p) σ) = cycAbsChar K p σ :=
  congrArg (QuotientGroup.kerLift (cycAbsChar K p))
    ((InfiniteGalois.normalAutEquivQuotient (cycZpClosedSubgroup K p)).symm_apply_apply
      (QuotientGroup.mk σ))

theorem cycZpToUnits_injective (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Function.Injective (cycZpToUnits K p) :=
  (QuotientGroup.kerLift_injective (cycAbsChar K p)).comp
    (InfiniteGalois.normalAutEquivQuotient (cycZpClosedSubgroup K p)).symm.injective

theorem range_cycZpToUnits (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    (cycZpToUnits K p).range = TauCeti.unitsPrincipal p (cycK0 K p) := by
  rw [← range_cycAbsChar K p]
  ext u
  constructor
  · rintro ⟨γ, rfl⟩
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := ↥(cycZpField K p)) (E := AlgebraicClosure K) γ
    rw [cycZpToUnits_comp_restrictNormalHom]
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨AlgEquiv.restrictNormalHom (cycZpField K p) σ,
      cycZpToUnits_comp_restrictNormalHom K p σ⟩

theorem continuous_cycZpToUnits (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Continuous (cycZpToUnits K p) := by
  have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (cycZpField K p) :
      Gal(AlgebraicClosure K / K) →* cycZpGal K p) :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := ↥(cycZpField K p)) (E := AlgebraicClosure K)
  have hcont : Continuous (AlgEquiv.restrictNormalHom (cycZpField K p) :
      Gal(AlgebraicClosure K / K) →* cycZpGal K p) :=
    InfiniteGalois.restrictNormalHom_continuous (k := K) (K := AlgebraicClosure K) (cycZpField K p)
  have hqm : Topology.IsQuotientMap (AlgEquiv.restrictNormalHom (cycZpField K p) :
      Gal(AlgebraicClosure K / K) →* cycZpGal K p) :=
    Topology.IsQuotientMap.of_surjective_continuous hsurj hcont
  rw [hqm.continuous_iff]
  have heq : (cycZpToUnits K p) ∘ (AlgEquiv.restrictNormalHom (cycZpField K p) :
      Gal(AlgebraicClosure K / K) →* cycZpGal K p) = cycAbsChar K p :=
    funext (cycZpToUnits_comp_restrictNormalHom K p)
  rw [heq]
  exact continuous_cycAbsChar K p

/-- Canonical topological group isomorphism `cycZpGal K p ≃ₜ* 1 + p^(cycK0 K p) ℤ_p`. -/
noncomputable def cycZpGalEquiv (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    cycZpGal K p ≃ₜ* TauCeti.unitsPrincipal p (cycK0 K p) :=
  let f : cycZpGal K p →* TauCeti.unitsPrincipal p (cycK0 K p) :=
    (cycZpToUnits K p).codRestrict _ fun γ ↦ (range_cycZpToUnits K p) ▸ ⟨γ, rfl⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h ↦ cycZpToUnits_injective K p (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦ ?_⟩
    rw [← range_cycZpToUnits K p] at hu
    obtain ⟨γ, hγ⟩ := hu
    exact ⟨γ, Subtype.ext hγ⟩
  have hcont : Continuous f := (continuous_cycZpToUnits K p).subtype_mk _
  (MulEquiv.ofBijective f hbij).toContinuousMulEquiv fun _ ↦
    (hcont.homeoOfEquivCompactToT2 (f := (MulEquiv.ofBijective f hbij).toEquiv)).isOpen_preimage

theorem isProP_cycZpGal (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    TauCeti.IsProP p (cycZpGal K p) :=
  (TauCeti.isProP_unitsPrincipal p (cycK0_pos K p)).of_equiv (cycZpGalEquiv K p).symm

instance isAbelianGalois_cycZpField (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : IsAbelianGalois K (cycZpField K p) where
  is_comm := ⟨fun a b ↦ cycZpToUnits_injective K p (by
    rw [map_mul, map_mul, mul_comm])⟩

/-- Canonical cyclotomic value `u_K = 1 + p^(cycK0 K p) ∈ 1 + p^(cycK0 K p) ℤ_p` of the
canonical topological generator `cycGen K p`. -/
noncomputable def cycGenVal (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ℤ_[p]ˣ :=
  (PadicInt.isUnit_one_add_of_dvd (dvd_pow_self (p : ℤ_[p]) (cycK0_pos K p).ne')).unit

theorem cycGenVal_val (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    (cycGenVal K p : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ cycK0 K p := by
  simp [cycGenVal]

theorem cycGenVal_mem_unitsPrincipal (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    cycGenVal K p ∈ TauCeti.unitsPrincipal p (cycK0 K p) := by
  rw [TauCeti.mem_unitsPrincipal_iff, cycGenVal_val, add_sub_cancel_left]

theorem cycGenVal_notMem_unitsPrincipal_succ (K : Type) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] :
    cycGenVal K p ∉ TauCeti.unitsPrincipal p (cycK0 K p + 1) := by
  rw [TauCeti.mem_unitsPrincipal_iff, cycGenVal_val, add_sub_cancel_left,
    pow_dvd_pow_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero) PadicInt.p_nonunit]
  omega

/-- Canonical topological generator `γ_K` of `cycZpGal K p`, mapped by `cycZpToUnits` to
`1 + p^(cycK0 K p)`. -/
noncomputable def cycGen (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    cycZpGal K p :=
  (cycZpGalEquiv K p).symm ⟨cycGenVal K p, cycGenVal_mem_unitsPrincipal K p⟩

@[simp]
theorem cycZpToUnits_cycGen (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    cycZpToUnits K p (cycGen K p) = cycGenVal K p :=
  congrArg Subtype.val ((cycZpGalEquiv K p).apply_symm_apply
    ⟨cycGenVal K p, cycGenVal_mem_unitsPrincipal K p⟩)

theorem cycZpGal_topologicallyGenerated (K : Type) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] :
    (Subgroup.closure ({cycGen K p} : Set (cycZpGal K p))).topologicalClosure = ⊤ := by
  have hclos : (Subgroup.closure ({cycGenVal K p} : Set ℤ_[p]ˣ)).topologicalClosure =
      TauCeti.unitsPrincipal p (cycK0 K p) := by
    rw [← Subgroup.zpowers_eq_closure]
    exact TauCeti.topologicalClosure_zpowers_eq_unitsPrincipal (cycK0_pos K p)
      (fun h ↦ by simpa [h] using cycK0_ge K p)
      (cycGenVal_mem_unitsPrincipal K p) (cycGenVal_notMem_unitsPrincipal_succ K p)
  let genSub : TauCeti.unitsPrincipal p (cycK0 K p) :=
    ⟨cycGenVal K p, cycGenVal_mem_unitsPrincipal K p⟩
  let Ssub : Subgroup (TauCeti.unitsPrincipal p (cycK0 K p)) := Subgroup.closure {genSub}
  have hsub : Ssub.topologicalClosure = ⊤ := by
    apply SetLike.coe_injective
    rw [Subgroup.topologicalClosure_coe, Subgroup.coe_top]
    apply Set.eq_univ_of_forall
    intro ⟨u, hu⟩
    have hu' : u ∈ (Subgroup.closure ({cycGenVal K p} : Set ℤ_[p]ˣ)).topologicalClosure := by
      rw [hclos]; exact hu
    have himg : ⇑(TauCeti.unitsPrincipal p (cycK0 K p)).subtype ''
        (Ssub : Set (TauCeti.unitsPrincipal p (cycK0 K p))) =
        (Subgroup.closure ({cycGenVal K p} : Set ℤ_[p]ˣ) : Set ℤ_[p]ˣ) := by
      rw [← Subgroup.coe_map]
      simp [Ssub, MonoidHom.map_closure, genSub]
    have hmem : (⟨u, hu⟩ : TauCeti.unitsPrincipal p (cycK0 K p)) ∈
        closure (Ssub : Set (TauCeti.unitsPrincipal p (cycK0 K p))) := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
      show u ∈ closure (⇑(TauCeti.unitsPrincipal p (cycK0 K p)).subtype '' (Ssub : Set _))
      rw [himg]
      exact hu'
    exact hmem
  have him := DenseRange.topologicalClosure_map_subgroup
    (f := (cycZpGalEquiv K p).symm.toMonoidHom)
    (cycZpGalEquiv K p).symm.continuous (cycZpGalEquiv K p).symm.surjective.denseRange hsub
  dsimp [Ssub] at him
  rw [MonoidHom.map_closure, Set.image_singleton] at him
  simpa [cycGen, genSub] using him

/-- Exact `p`-adic valuation identity `v_p(u_K^n - 1) = cycK0 K p + v_p(n)` for `cycGenVal K p`
and every `n ≥ 1` (`0 sorry`). -/
theorem cycGenVal_pow_sub_one_addVal (K : Type) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    ((cycGenVal K p).val ^ n - 1 : ℤ_[p]) ≠ 0 ∧
      addVal ℤ_[p] ((cycGenVal K p).val ^ n - 1 : ℤ_[p]) =
        ((cycK0 K p + padicValNat p n : ℕ) : ℕ∞) := by
  let v := padicValNat p n
  have hdvd_n : p ^ v ∣ n := by
    change p ^ padicValNat p n ∣ n
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p n
  obtain ⟨m, hm_cop, hm_eq⟩ : ∃ m : ℕ, ¬ p ∣ m ∧ n = p ^ v * m := by
    refine ⟨n / p ^ v, ?_, (Nat.mul_div_cancel' hdvd_n).symm⟩
    intro hdvd
    have hpv : p ^ (v + 1) ∣ n := by
      calc p ^ (v + 1) = p ^ v * p := pow_succ _ _
        _ ∣ p ^ v * (n / p ^ v) := mul_dvd_mul_left _ hdvd
        _ = n := Nat.mul_div_cancel' hdvd_n
    have hle : v + 1 ≤ multiplicity p n :=
      (multiplicity_dvd_iff_le (Nat.ne_of_gt hn)).mp hpv
    change padicValNat p n + 1 ≤ _ at hle
    rw [Nat.padicValNat_def] at hle
    omega
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm_eq; omega
    · exact hpos
  let w : ℤ_[p]ˣ := cycGenVal K p ^ (p ^ v)
  have hw_mem : w ∈ TauCeti.unitsPrincipal p (cycK0 K p + v) :=
    TauCeti.pow_pow_mem_unitsPrincipal (cycK0_pos K p) (cycGenVal_mem_unitsPrincipal K p) v
  have hw_not : w ∉ TauCeti.unitsPrincipal p (cycK0 K p + v + 1) :=
    TauCeti.pow_pow_notMem_unitsPrincipal (cycK0_pos K p) (fun h ↦ by simpa [h] using cycK0_ge K p)
      (cycGenVal_mem_unitsPrincipal K p) (cycGenVal_notMem_unitsPrincipal_succ K p) v
  have hw_val : addVal ℤ_[p] ((w : ℤ_[p]) - 1) = ((cycK0 K p + v : ℕ) : ℕ∞) := by
    have hdvd : (p : ℤ_[p]) ^ (cycK0 K p + v) ∣ (w : ℤ_[p]) - 1 :=
      TauCeti.mem_unitsPrincipal_iff.mp hw_mem
    have hndvd : ¬ (p : ℤ_[p]) ^ (cycK0 K p + v + 1) ∣ (w : ℤ_[p]) - 1 :=
      (TauCeti.mem_unitsPrincipal_iff).not.mp hw_not
    have hne_w : (w : ℤ_[p]) - 1 ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
    have hfin : addVal ℤ_[p] ((w : ℤ_[p]) - 1) ≠ ⊤ := fun ht ↦ hne_w (addVal_eq_top_iff.mp ht)
    have hirr : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
    rw [← addVal_le_iff_dvd, hirr.addVal_pow] at hdvd hndvd
    rw [← ENat.natCast_toNat hfin] at hdvd hndvd ⊢
    exact_mod_cast (by
      have h1 : cycK0 K p + v ≤ (addVal ℤ_[p] ((w : ℤ_[p]) - 1)).toNat := by exact_mod_cast hdvd
      have h2 : ¬ cycK0 K p + v + 1 ≤ (addVal ℤ_[p] ((w : ℤ_[p]) - 1)).toNat := by
        exact_mod_cast hndvd
      omega : (addVal ℤ_[p] ((w : ℤ_[p]) - 1)).toNat = cycK0 K p + v)
  have hsum_unit : IsUnit (∑ i ∈ Finset.range m, (w : ℤ_[p]) ^ i) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    have hres_w : IsLocalRing.residue ℤ_[p] (w : ℤ_[p]) = 1 :=
      TauCeti.mem_unitsPrincipal_one_iff_residue.mp
        (TauCeti.unitsPrincipal_antitone p (by have := cycK0_pos K p; omega) hw_mem)
    rw [map_sum]
    simp only [map_pow, hres_w, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    intro h0
    have hdvd : (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
      have hmem : (m : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
        (IsLocalRing.residue_eq_zero_iff (m : ℤ_[p])).mp h0
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    rw [← PadicInt.isUnit_natCast_iff] at hm_cop
    exact (IsLocalRing.notMem_maximalIdeal.mpr hm_cop)
      (by rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton])
  have hfac : (cycGenVal K p).val ^ n - 1 =
      ((w : ℤ_[p]) - 1) * (∑ i ∈ Finset.range m, (w : ℤ_[p]) ^ i) := by
    rw [hm_eq, pow_mul]
    change (w : ℤ_[p]) ^ m - 1 = _
    simpa [mul_comm] using (geom_sum_mul (w : ℤ_[p]) m).symm
  have hne : ((cycGenVal K p).val ^ n - 1 : ℤ_[p]) ≠ 0 := by
    rw [hfac]
    refine mul_ne_zero (fun h0 ↦ ?_) hsum_unit.ne_zero
    rw [h0, addVal_zero] at hw_val
    exact absurd hw_val (ENat.natCast_ne_top _).symm
  refine ⟨hne, ?_⟩
  rw [hfac, addVal_mul, addVal_eq_zero_iff.mpr hsum_unit, add_zero, hw_val]

/-- The open normal subgroup of `cycZpGal K p` cutting out the `n`-th layer `cycLevel K p n`
(`Gal(K_∞ / K_n)`). -/
noncomputable def cycLevelSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : Subgroup (cycZpGal K p) :=
  (TauCeti.unitsPrincipal p (cycK0 K p + n)).comap (cycZpToUnits K p)

theorem isOpen_cycLevelSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : IsOpen (cycLevelSubgroup K p n : Set (cycZpGal K p)) :=
  (TauCeti.isOpen_unitsPrincipal p (cycK0 K p + n)).preimage (continuous_cycZpToUnits K p)

theorem isClosed_cycLevelSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : IsClosed (cycLevelSubgroup K p n : Set (cycZpGal K p)) :=
  (TauCeti.isClosed_unitsPrincipal p (cycK0 K p + n)).preimage (continuous_cycZpToUnits K p)

/-- The `n`-th finite layer `K_n` of the cyclotomic `ℤ_p`-extension `cycZpField K p`
(`[K_n : K] = p^n`). -/
noncomputable def cycLevel (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : IntermediateField K (cycZpField K p) :=
  IntermediateField.fixedField (cycLevelSubgroup K p n)

theorem cycLevel_mono (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Monotone (cycLevel K p) := fun _ _ hmn ↦
  IntermediateField.fixedField_le <| Subgroup.comap_mono <|
    TauCeti.unitsPrincipal_antitone p (Nat.add_le_add_left hmn _)

instance finiteDimensional_cycLevel (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : FiniteDimensional K (cycLevel K p n) := by
  rw [cycLevel, ← InfiniteGalois.isOpen_iff_finite]
  let H : ClosedSubgroup (cycZpGal K p) :=
    ⟨cycLevelSubgroup K p n, isClosed_cycLevelSubgroup K p n⟩
  change IsOpen ((IntermediateField.fixedField H.toSubgroup).fixingSubgroup : Set (cycZpGal K p))
  rw [InfiniteGalois.fixingSubgroup_fixedField H]
  exact isOpen_cycLevelSubgroup K p n

instance numberField_cycLevel (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : NumberField (cycLevel K p n) :=
  NumberField.of_module_finite K (cycLevel K p n)

instance isAbelianGalois_cycLevel (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : IsAbelianGalois K (cycLevel K p n) :=
  IsAbelianGalois.tower_bot K (cycLevel K p n) (cycZpField K p)

/-- Given an embedding `j : AlgebraicClosure K →+* ℂ`, produces an involution `c_alg` of
`AlgebraicClosure K` over `ℚ` satisfying `j (c_alg x) = star (j x)`. -/
private theorem exists_conjAut_of_ringHom {K : Type} [Field K] [NumberField K]
    (j : AlgebraicClosure K →+* ℂ) :
    ∃ c : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K,
      c * c = 1 ∧ ∀ x : AlgebraicClosure K, j (c x) = star (j x) := by
  classical
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let jQ : AlgebraicClosure K →ₐ[ℚ] ℂ := { j with commutes' := fun r ↦ map_ratCast j r }
  let jConjQ : AlgebraicClosure K →ₐ[ℚ] ℂ :=
    { (starRingEnd ℂ).comp j with
      commutes' := fun r ↦ by simp }
  have hmem : ∀ y : AlgebraicClosure K, ∃ z : AlgebraicClosure K, j z = star (j y) := by
    intro y
    let P : ℚ[X] := minpoly ℚ y
    have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
    have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable ℚ y
    have hsplit_alg : (P.map (algebraMap ℚ (AlgebraicClosure K))).Splits :=
      IsAlgClosed.splits _
    have hsplit_C : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
    let S_alg := (P.map (algebraMap ℚ (AlgebraicClosure K))).roots.toFinset
    let S_C := (P.map (algebraMap ℚ ℂ)).roots.toFinset
    have hcard_eq : (S_alg.image j).card = S_C.card := by
      rw [Finset.card_image_of_injective _ j.injective]
      have hsep_alg : (P.map (algebraMap ℚ (AlgebraicClosure K))).Separable := hP_sep.map
      have hsep_C : (P.map (algebraMap ℚ ℂ)).Separable := hP_sep.map
      have hnd_alg := Polynomial.nodup_roots hsep_alg
      have hnd_C := Polynomial.nodup_roots hsep_C
      rw [Multiset.toFinset_card_of_nodup hnd_alg, Multiset.toFinset_card_of_nodup hnd_C,
        ← Polynomial.Splits.natDegree_eq_card_roots hsplit_alg,
        ← Polynomial.Splits.natDegree_eq_card_roots hsplit_C,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ _)),
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ _))]
    have hsub : S_alg.image j ⊆ S_C := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      have h0_alg : P.map (algebraMap ℚ (AlgebraicClosure K)) ≠ 0 := Polynomial.map_ne_zero hP0
      have hz' : Polynomial.IsRoot (P.map (algebraMap ℚ (AlgebraicClosure K))) z :=
        (Polynomial.mem_roots h0_alg).mp (Multiset.mem_toFinset.mp hz)
      have h0 : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def]
      have hz0 : Polynomial.aeval z P = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hz'
      have h1 : Polynomial.aeval (jQ z) P = 0 := by
        simpa [Polynomial.aeval_algHom_apply] using congrArg jQ hz0
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
      exact h1
    have heq_set : S_alg.image j = S_C := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hyC : star (j y) ∈ S_C := by
      have hy0 : Polynomial.aeval y P = 0 := minpoly.aeval ℚ y
      have hyConj : Polynomial.aeval (jConjQ y) P = 0 := by
        simpa [Polynomial.aeval_algHom_apply] using congrArg jConjQ hy0
      have h0 : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hP0
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hyConj
      exact hyConj
    obtain ⟨z, -, hz⟩ := Finset.mem_image.mp (heq_set.symm ▸ hyC)
    exact ⟨z, hz⟩
  choose f hf using hmem
  let fHom : AlgebraicClosure K →ₐ[ℚ] AlgebraicClosure K :=
    { toFun := f
      map_one' := j.injective (by simp [hf])
      map_mul' := fun x y ↦ j.injective (by simp [hf, map_mul])
      map_zero' := j.injective (by simp [hf])
      map_add' := fun x y ↦ j.injective (by simp [hf, map_add])
      commutes' := fun r ↦ j.injective (by simp [hf]) }
  have hff : ∀ x : AlgebraicClosure K, fHom (fHom x) = x := fun x ↦
    j.injective (by simp [fHom, hf])
  let c : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofAlgHom fHom fHom (AlgHom.ext hff) (AlgHom.ext hff)
  refine ⟨c, AlgEquiv.ext hff, fun x ↦ hf x⟩

private theorem exists_ringHom_extension_to_complex {A B : Type*} [Field A] [Field B]
    [Algebra A B] [Algebra.IsAlgebraic A B] (φ : A →+* ℂ) :
    ∃ j : B →+* ℂ, j.comp (algebraMap A B) = φ := by
  let : Algebra A ℂ := φ.toAlgebra
  let ψ : B →ₐ[A] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, RingHom.ext ψ.commutes⟩

theorem isTotallyReal_cycLevel (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    NumberField.IsTotallyReal (cycLevel k p n) := by
  refine ⟨fun w ↦ NumberField.InfinitePlace.isReal_iff.mpr
    (NumberField.ComplexEmbedding.isReal_iff.mpr ?_)⟩
  let emb_alg : cycLevel k p n →ₐ[k] AlgebraicClosure k :=
    (cycZpField k p).val.comp (cycLevel k p n).val
  have h_ext : ∃ j : AlgebraicClosure k →+* ℂ,
      j.comp emb_alg.toRingHom = w.embedding := by
    let : Algebra (cycLevel k p n) (AlgebraicClosure k) := emb_alg.toRingHom.toAlgebra
    have : IsScalarTower k (cycLevel k p n) (AlgebraicClosure k) :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        simp [RingHom.algebraMap_toAlgebra, emb_alg]
    have : Algebra.IsAlgebraic (cycLevel k p n) (AlgebraicClosure k) :=
      Algebra.IsAlgebraic.tower_top (K := k) (L := cycLevel k p n) (A := AlgebraicClosure k)
    exact exists_ringHom_extension_to_complex w.embedding
  obtain ⟨j, hj⟩ := h_ext
  obtain ⟨c, -, hc⟩ := exists_conjAut_of_ringHom (K := k) j
  have hc_k : ∀ r : k, c (algebraMap k (AlgebraicClosure k) r) =
      algebraMap k (AlgebraicClosure k) r := by
    intro r
    apply j.injective
    rw [hc]
    have hreal : (NumberField.InfinitePlace.mk (w.embedding.comp (algebraMap k (cycLevel k p n)))).IsReal :=
      NumberField.IsTotallyReal.isReal _
    rw [NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff] at hreal
    have hr := congrArg (· r) hreal
    have hcomp : emb_alg (algebraMap k (cycLevel k p n) r) = algebraMap k (AlgebraicClosure k) r :=
      emb_alg.commutes r
    have hjw : j (algebraMap k (AlgebraicClosure k) r) =
        w.embedding (algebraMap k (cycLevel k p n) r) := by
      rw [← hcomp]
      exact RingHom.congr_fun hj (algebraMap k (cycLevel k p n) r)
    simpa [hjw, NumberField.ComplexEmbedding.conjugate_coe_eq] using hr
  let σ : Gal(AlgebraicClosure k / k) := { c with commutes' := hc_k }
  have hσ_cyc : cyclotomicCharacter (AlgebraicClosure k) p σ.toRingEquiv = -1 := by
    refine TauCeti.cyclotomicCharacter_eq_neg_one p fun m ζ hζ ↦ ?_
    have hpow : (j ζ) ^ p ^ m = 1 := by rw [← map_pow, hζ, map_one]
    have hpow2 : (j ζ) ^ p ^ m * starRingEnd ℂ ((j ζ) ^ p ^ m) = 1 := by
      rw [hpow, map_one, mul_one]
    have hstar : star (j ζ) = (j ζ)⁻¹ :=
      Complex.conj_eq_inv_of_pow_eq (pow_ne_zero m hp.out.ne_zero) rfl hpow2
    apply j.injective
    have hjσ : j (σ.toRingEquiv ζ) = star (j ζ) := hc ζ
    rw [map_mul, map_one, hjσ, hstar,
      inv_mul_cancel₀ fun h0 ↦ by
        rw [h0, zero_pow (pow_ne_zero m hp.out.ne_zero)] at hpow
        exact zero_ne_one hpow]
  have hσ_ker : σ ∈ cycZpSubgroup k p := by
    rw [cycZpSubgroup, MonoidHom.mem_ker, cycAbsChar, MonoidHom.comp_apply,
      MonoidHom.comp_apply, show (MulSemiringAction.toRingAut Gal(AlgebraicClosure k / k)
        (AlgebraicClosure k) σ) = σ.toRingEquiv from rfl, hσ_cyc, cycSignlessProj_neg_one]
  ext x
  have hx_mem : emb_alg x ∈ cycZpField k p := (x : cycZpField k p).property
  have hfix : σ (emb_alg x) = emb_alg x :=
    (IntermediateField.mem_fixedField_iff (cycZpSubgroup k p) _).mp hx_mem σ hσ_ker
  calc NumberField.ComplexEmbedding.conjugate w.embedding x
      = star (w.embedding x) := rfl
    _ = star (j (emb_alg x)) := by rw [← RingHom.congr_fun hj x]; rfl
    _ = j (σ (emb_alg x)) := (hc (emb_alg x)).symm
    _ = j (emb_alg x) := by rw [hfix]
    _ = w.embedding x := RingHom.congr_fun hj x

end CyclotomicZpTower

/-! #### Part 3b: Canonical Class Group Iwasawa Modules and Twists -/

section ClassGroupIwasawa

open scoped nonZeroDivisors

/-- Relative norm of nonzero integral ideals `Ideal (𝓞 B)⁰ →* Ideal (𝓞 A)⁰` for an extension of
number fields `B / A`. -/
noncomputable def idealRelNormZero {A B : Type*} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (I : (Ideal (𝓞 B))⁰) : (Ideal (𝓞 A))⁰ :=
  letI : Module.Finite (𝓞 A) (𝓞 B) := .of_restrictScalars_finite ℤ (𝓞 A) (𝓞 B)
  ⟨Ideal.relNorm (𝓞 A) I.1,
    mem_nonZeroDivisors_iff_ne_zero.mpr
      (Ideal.relNorm_eq_bot_iff.not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.2))⟩

theorem idealRelNormZero_mul {A B : Type*} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (I J : (Ideal (𝓞 B))⁰) :
    idealRelNormZero (A := A) (B := B) (I * J) =
      idealRelNormZero (A := A) (B := B) I * idealRelNormZero (A := A) (B := B) J := by
  let : Module.Finite (𝓞 A) (𝓞 B) := .of_restrictScalars_finite ℤ (𝓞 A) (𝓞 B)
  ext : 1
  exact map_mul (Ideal.relNorm (𝓞 A)) I.1 J.1

theorem classGroup_mk0_idealRelNormZero_spanSingleton {A B : Type*} [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B] {b : 𝓞 B} (hb : b ≠ 0) :
    ClassGroup.mk0 (idealRelNormZero (A := A) (B := B)
      ⟨Ideal.span {b}, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr hb)⟩) =
      1 := by
  let : Module.Finite (𝓞 A) (𝓞 B) := .of_restrictScalars_finite ℤ (𝓞 A) (𝓞 B)
  rw [ClassGroup.mk0_eq_one_iff]
  exact ⟨⟨Algebra.intNorm (𝓞 A) (𝓞 B) b, by
    change Ideal.relNorm (𝓞 A) (Ideal.span {b}) =
      Submodule.span (𝓞 A) {Algebra.intNorm (𝓞 A) (𝓞 B) b}
    rw [Ideal.relNorm_singleton, Ideal.submodule_span_eq]⟩⟩

theorem exists_ideal_div_eq_fractional {B K : Type*} [Field B] [NumberField B]
    [Field K] [Algebra (𝓞 B) K] [IsFractionRing (𝓞 B) K]
    (α : (FractionalIdeal (𝓞 B)⁰ K)ˣ) :
    ∃ (J₁ J₂ : (Ideal (𝓞 B))⁰),
      (α : FractionalIdeal (𝓞 B)⁰ K) * (J₂.1 : FractionalIdeal (𝓞 B)⁰ K) =
        (J₁.1 : FractionalIdeal (𝓞 B)⁰ K) := by
  obtain ⟨a, J, ha0, hα⟩ := FractionalIdeal.exists_eq_spanSingleton_mul α.val
  have hJ0 : J ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero α.ne_zero hα
  have ha_nz : algebraMap (𝓞 B) K a ≠ 0 := by
    simpa [IsFractionRing.to_map_eq_zero_iff] using ha0
  let J₁ : (Ideal (𝓞 B))⁰ := ⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩
  let J₂ : (Ideal (𝓞 B))⁰ :=
    ⟨Ideal.span {a}, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr ha0)⟩
  refine ⟨J₁, J₂, ?_⟩
  rw [hα, FractionalIdeal.coeIdeal_span_singleton, mul_right_comm,
    ← map_mul (FractionalIdeal.spanSingleton (𝓞 B)⁰), inv_mul_cancel₀ ha_nz,
    map_one, one_mul]

/-- Relative norm homomorphism `ClassGroup (𝓞 B) →* ClassGroup (𝓞 A)` induced by `Ideal.relNorm`
for an extension `B / A` of number fields. -/
noncomputable def classGroupRelNormOfAlgebra (A B : Type*) [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B] :
    ClassGroup (𝓞 B) →* ClassGroup (𝓞 A) :=
  let fracNorm : (FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B)))ˣ →* ClassGroup (𝓞 A) :=
    { toFun := fun α ↦
        let h := exists_ideal_div_eq_fractional α
        ClassGroup.mk0 (idealRelNormZero (A := A) (B := B) h.choose) *
          (ClassGroup.mk0 (idealRelNormZero (A := A) (B := B) h.choose_spec.choose))⁻¹
      map_one' := by
        let h := exists_ideal_div_eq_fractional
          (1 : (FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B)))ˣ)
        have hspec : (h.choose_spec.choose.1 : FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B))) =
            (h.choose.1 : _) := by
          simpa [Units.val_one, one_mul] using h.choose_spec.choose_spec
        have heq : idealRelNormZero (A := A) (B := B) h.choose =
            idealRelNormZero (A := A) (B := B) h.choose_spec.choose := by
          congr 1
          exact Subtype.ext
            ((FractionalIdeal.coeIdeal_inj (R := 𝓞 B) (K := FractionRing (𝓞 B))).mp hspec).symm
        change ClassGroup.mk0 (idealRelNormZero (A := A) (B := B) h.choose) *
          (ClassGroup.mk0 (idealRelNormZero (A := A) (B := B) h.choose_spec.choose))⁻¹ = 1
        rw [heq, mul_inv_cancel]
      map_mul' := fun α β ↦ by
        have hα := exists_ideal_div_eq_fractional α
        have hβ := exists_ideal_div_eq_fractional β
        have hαβ := exists_ideal_div_eq_fractional (α * β)
        let A₁ := hα.choose; let A₂ := hα.choose_spec.choose
        let B₁ := hβ.choose; let B₂ := hβ.choose_spec.choose
        let C₁ := hαβ.choose; let C₂ := hαβ.choose_spec.choose
        have hrel : (C₁.1 * (A₂.1 * B₂.1) : Ideal (𝓞 B)) = A₁.1 * B₁.1 * C₂.1 := by
          rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 B) (K := FractionRing (𝓞 B))]
          push_cast
          calc (C₁.1 : FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B))) * ((A₂.1 : _) * (B₂.1 : _))
              = ((α * β : (FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B)))ˣ).val * (C₂.1 : _)) *
                  ((A₂.1 : _) * (B₂.1 : _)) := by
                  rw [hαβ.choose_spec.choose_spec]
            _ = (α.val * (A₂.1 : _)) * (β.val * (B₂.1 : _)) * (C₂.1 : _) := by
                  rw [Units.val_mul]; ring
            _ = (A₁.1 : _) * (B₁.1 : _) * (C₂.1 : _) := by
                  rw [hα.choose_spec.choose_spec, hβ.choose_spec.choose_spec]
        have hrel0 : idealRelNormZero (A := A) (B := B) C₁ *
              (idealRelNormZero (A := A) (B := B) A₂ * idealRelNormZero (A := A) (B := B) B₂) =
            idealRelNormZero (A := A) (B := B) A₁ * idealRelNormZero (A := A) (B := B) B₁ *
              idealRelNormZero (A := A) (B := B) C₂ := by
          simp only [← idealRelNormZero_mul]
          congr 1
          exact Subtype.ext hrel
        have hmk := congrArg ClassGroup.mk0 hrel0
        simp only [map_mul] at hmk
        calc ClassGroup.mk0 (idealRelNormZero C₁) * (ClassGroup.mk0 (idealRelNormZero C₂))⁻¹
            = (ClassGroup.mk0 (idealRelNormZero A₁) * ClassGroup.mk0 (idealRelNormZero B₁)) *
                (ClassGroup.mk0 (idealRelNormZero A₂) * ClassGroup.mk0 (idealRelNormZero B₂))⁻¹ := by
                rw [_root_.eq_mul_inv_iff_mul_eq, mul_right_comm, mul_inv_eq_iff_eq_mul]
                exact hmk.trans (by ac_rfl)
          _ = (ClassGroup.mk0 (idealRelNormZero A₁) * (ClassGroup.mk0 (idealRelNormZero A₂))⁻¹) *
                (ClassGroup.mk0 (idealRelNormZero B₁) * (ClassGroup.mk0 (idealRelNormZero B₂))⁻¹) := by
                rw [mul_inv]; ac_rfl }
  QuotientGroup.lift _ fracNorm fun α hα ↦ by
    have hmk1 : ClassGroup.mk (FractionRing (𝓞 B)) α = 1 := by
      rw [← ClassGroup.Quot_mk_eq_mk]
      exact (QuotientGroup.eq_one_iff _).mpr hα
    obtain ⟨b, hb_gen⟩ := ClassGroup.mk_eq_one_iff.mp hmk1
    have hb_eq : (α : FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B))) =
        FractionalIdeal.spanSingleton (𝓞 B)⁰ b := by
      apply Subtype.coe_injective
      simp only [FractionalIdeal.val_eq_coe, hb_gen, FractionalIdeal.coeToSubmodule_spanSingleton]
    have hb : b ≠ 0 := by
      intro h0
      apply Units.ne_zero α
      simp [hb_eq, h0]
    obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 B) b
    have hn0 : n ≠ 0 := fun hn ↦ hb (by rw [← hnd, hn, map_zero, zero_div])
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
    have hbd : b * algebraMap (𝓞 B) (FractionRing (𝓞 B)) d =
        algebraMap (𝓞 B) (FractionRing (𝓞 B)) n := by
      have hd' : algebraMap (𝓞 B) (FractionRing (𝓞 B)) d ≠ 0 := by
        simpa [IsFractionRing.to_map_eq_zero_iff] using hd0
      rw [← hnd, div_mul_cancel₀ _ hd']
    have hspec := exists_ideal_div_eq_fractional α
    let C₁ := hspec.choose; let C₂ := hspec.choose_spec.choose
    let N : (Ideal (𝓞 B))⁰ :=
      ⟨Ideal.span {n}, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr hn0)⟩
    let D : (Ideal (𝓞 B))⁰ :=
      ⟨Ideal.span {d}, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr hd0)⟩
    have hrel : (C₁.1 * D.1 : Ideal (𝓞 B)) = N.1 * C₂.1 := by
      rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 B) (K := FractionRing (𝓞 B))]
      push_cast
      calc (C₁.1 : FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B))) * (D.1 : _)
          = ((α : FractionalIdeal (𝓞 B)⁰ (FractionRing (𝓞 B))) * (C₂.1 : _)) * (D.1 : _) := by
              rw [hspec.choose_spec.choose_spec]
        _ = (FractionalIdeal.spanSingleton (𝓞 B)⁰ b * (D.1 : _)) * (C₂.1 : _) := by
              rw [hb_eq]; ring
        _ = (N.1 : _) * (C₂.1 : _) := by
              rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
                ← map_mul (FractionalIdeal.spanSingleton (𝓞 B)⁰), hbd]
    have hrel0 := congrArg (fun I ↦ ClassGroup.mk0 (idealRelNormZero (A := A) (B := B) I))
      (Subtype.ext hrel : C₁ * D = N * C₂)
    simp only [idealRelNormZero_mul, map_mul] at hrel0
    rw [classGroup_mk0_idealRelNormZero_spanSingleton (A := A) (B := B) hd0, mul_one,
      classGroup_mk0_idealRelNormZero_spanSingleton (A := A) (B := B) hn0, one_mul] at hrel0
    change ClassGroup.mk0 (idealRelNormZero C₁) * (ClassGroup.mk0 (idealRelNormZero C₂))⁻¹ = 1
    rw [hrel0, mul_inv_cancel]

theorem classGroupRelNormOfAlgebra_mk0 (A B : Type*) [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B] (I : (Ideal (𝓞 B))⁰) :
    classGroupRelNormOfAlgebra A B (ClassGroup.mk0 I) =
      ClassGroup.mk0 (idealRelNormZero (A := A) (B := B) I) := by
  dsimp only [classGroupRelNormOfAlgebra]
  rw [ClassGroup.mk0_eq_quotientMk]
  erw [QuotientGroup.lift_mk]
  let h := exists_ideal_div_eq_fractional (FractionalIdeal.mk0 (FractionRing (𝓞 B)) I)
  let C₁ := h.choose
  let C₂ := h.choose_spec.choose
  have hspec := h.choose_spec.choose_spec
  have hrel : (C₁.1 : Ideal (𝓞 B)) = I.1 * C₂.1 := by
    rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 B) (K := FractionRing (𝓞 B))]
    push_cast
    dsimp only [C₁, C₂]
    simpa [FractionalIdeal.coe_mk0] using hspec.symm
  have hrel0 := congrArg (fun J ↦ ClassGroup.mk0 (idealRelNormZero (A := A) (B := B) J))
    (Subtype.ext hrel : C₁ = I * C₂)
  simp only [idealRelNormZero_mul, map_mul] at hrel0
  change ClassGroup.mk0 (idealRelNormZero C₁) * (ClassGroup.mk0 (idealRelNormZero C₂))⁻¹ =
    ClassGroup.mk0 (idealRelNormZero I)
  rw [hrel0, mul_inv_cancel_right]

theorem classGroupRelNormOfAlgebra_comp (A B C : Type*) [Field A] [NumberField A]
    [Field B] [NumberField B] [Field C] [NumberField C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (x : ClassGroup (𝓞 C)) :
    classGroupRelNormOfAlgebra A B (classGroupRelNormOfAlgebra B C x) =
      classGroupRelNormOfAlgebra A C x := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  rw [classGroupRelNormOfAlgebra_mk0, classGroupRelNormOfAlgebra_mk0,
    classGroupRelNormOfAlgebra_mk0]
  congr 1
  ext : 1
  let : Module.Finite (𝓞 A) (𝓞 B) := .of_restrictScalars_finite ℤ (𝓞 A) (𝓞 B)
  let : Module.Finite (𝓞 B) (𝓞 C) := .of_restrictScalars_finite ℤ (𝓞 B) (𝓞 C)
  let : Module.Finite (𝓞 A) (𝓞 C) := .of_restrictScalars_finite ℤ (𝓞 A) (𝓞 C)
  have : IsScalarTower (𝓞 A) (𝓞 B) (𝓞 C) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦
      NumberField.RingOfIntegers.ext (IsScalarTower.algebraMap_apply A B C _)
  change Ideal.relNorm (𝓞 A) (Ideal.relNorm (𝓞 B) I.1) = Ideal.relNorm (𝓞 A) I.1
  exact Ideal.relNorm_relNorm (𝓞 A) (𝓞 B) I.1

/-- Equivariance of `idealRelNorm` / `classGroupRelNormOfAlgebra` along compatible ring automorphisms
`eA : A ≃+* A`, `eB : B ≃+* B` when `IsGalois A B`. -/
theorem classGroupRelNormOfAlgebra_map {A B : Type*} [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B] [IsGalois A B]
    (eA : A ≃+* A) (eB : B ≃+* B)
    (he : ∀ a : A, eB (algebraMap A B a) = algebraMap A B (eA a))
    (x : ClassGroup (𝓞 B)) :
    classGroupRelNormOfAlgebra A B
        (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv eB) x) =
      ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv eA)
        (classGroupRelNormOfAlgebra A B x) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  simp only [ClassGroup.mulEquiv_mk0, classGroupRelNormOfAlgebra_mk0]
  congr 1
  ext : 1
  let : Module.Finite (𝓞 A) (𝓞 B) := .of_restrictScalars_finite ℤ (𝓞 A) (𝓞 B)
  let rA := NumberField.RingOfIntegers.mapRingEquiv eA
  let rB := NumberField.RingOfIntegers.mapRingEquiv eB
  change Ideal.relNorm (𝓞 A) (Ideal.map rB.toRingHom I.1) =
    Ideal.map rA.toRingHom (Ideal.relNorm (𝓞 A) I.1)
  have hsymm : ∀ a : A, eB.symm (algebraMap A B a) = algebraMap A B (eA.symm a) := fun a ↦
    eB.injective (by rw [eB.apply_symm_apply, he, eA.apply_symm_apply])
  let equivAut : (B ≃ₐ[A] B) ≃ (B ≃ₐ[A] B) :=
    { toFun := fun τ ↦
        AlgEquiv.ofRingEquiv (f := (eB.symm.trans τ.toRingEquiv).trans eB) fun a ↦ by
          simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
          rw [hsymm, τ.commutes, he, eA.apply_symm_apply]
      invFun := fun σ ↦
        AlgEquiv.ofRingEquiv (f := (eB.trans σ.toRingEquiv).trans eB.symm) fun a ↦ by
          simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
          rw [he, σ.commutes, ← he, eB.symm_apply_apply]
      left_inv := fun τ ↦ AlgEquiv.ext fun y ↦ by simp
      right_inv := fun σ ↦ AlgEquiv.ext fun y ↦ by simp }
  have hintNorm : ∀ y : 𝓞 B,
      Algebra.intNorm (𝓞 A) (𝓞 B) (rB y) = rA (Algebra.intNorm (𝓞 A) (𝓞 B) y) := by
    intro y
    apply NumberField.RingOfIntegers.coe_injective
    apply (algebraMap A B).injective
    have hc : ∀ z : 𝓞 B,
        algebraMap A B ((algebraMap (𝓞 A) A) (Algebra.intNorm (𝓞 A) (𝓞 B) z)) =
          ∏ τ : B ≃ₐ[A] B, τ (z : B) := fun z ↦ by
      rw [Algebra.algebraMap_intNorm (K := A) (L := B) z,
        ← Algebra.norm_eq_prod_automorphisms (K := A) (L := B)]
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap (rA (Algebra.intNorm (𝓞 A) (𝓞 B) y)),
      NumberField.RingOfIntegers.mapRingEquiv_apply, NumberField.RingOfIntegers.coe_eq_algebraMap,
      ← he, hc (rB y), hc y, map_prod]
    symm
    refine Fintype.prod_equiv equivAut _ _ fun τ ↦ ?_
    simp [equivAut, rB, NumberField.RingOfIntegers.mapRingEquiv_apply]
  have himgB : (Ideal.map rB.toRingHom I.1 : Set (𝓞 B)) = rB '' (I.1 : Set (𝓞 B)) := by
    ext w
    exact Ideal.mem_map_iff_of_surjective rB.toRingHom rB.surjective
  rw [Ideal.relNorm_apply, himgB, Ideal.relNorm_apply, Ideal.map_span, Set.image_image,
    Set.image_image]
  congr 1
  exact Set.image_congr fun y _ ↦ hintNorm y

/-- Subgroup of `p`-power torsion elements in `ClassGroup (𝓞 (cycLevel K p n))`. -/
def cycClassPPowerSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : Subgroup (ClassGroup (𝓞 (cycLevel K p n))) where
  carrier := {x | ∃ m : ℕ, x ^ (p ^ m) = 1}
  mul_mem' := fun {a b} ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨max m₁ m₂, by
    rw [mul_pow]
    have ha : a ^ p ^ max m₁ m₂ = 1 := by
      obtain ⟨k, hk⟩ := Nat.pow_dvd_pow p (le_max_left m₁ m₂)
      rw [hk, pow_mul, h₁, one_pow]
    have hb : b ^ p ^ max m₁ m₂ = 1 := by
      obtain ⟨k, hk⟩ := Nat.pow_dvd_pow p (le_max_right m₁ m₂)
      rw [hk, pow_mul, h₂, one_pow]
    rw [ha, hb, one_mul]⟩
  one_mem' := ⟨0, one_pow _⟩
  inv_mem' := fun ⟨m, h⟩ ↦ ⟨m, by rw [inv_pow, h, inv_one]⟩

/-- The `p`-Sylow subgroup `A_n = Cl(𝓞 K_n)[p^∞]` of the `n`-th layer `cycLevel K p n`. -/
abbrev CycClassPPower (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  cycClassPPowerSubgroup K p n

instance instTopologicalSpaceCycClassPPower (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : TopologicalSpace (CycClassPPower K p n) := ⊥

instance instDiscreteTopologyCycClassPPower (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : DiscreteTopology (CycClassPPower K p n) := ⟨rfl⟩

instance instIsTopologicalGroupCycClassPPower (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : IsTopologicalGroup (CycClassPPower K p n) :=
  { toContinuousMul := ⟨continuous_of_discreteTopology⟩
    toContinuousInv := ⟨continuous_of_discreteTopology⟩ }

theorem isPGroup_cycClassPPower (K : Type) [Field K] [NumberField K] (p : ℕ)
    [hp : Fact p.Prime] (n : ℕ) : IsPGroup p (CycClassPPower K p n) :=
  IsPGroup.iff_orderOf.mpr fun x ↦ by
    obtain ⟨m, hm⟩ := x.property
    have hdvd : orderOf x ∣ p ^ m := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      simpa [SubgroupClass.coe_pow] using (hm : (x : ClassGroup (𝓞 (cycLevel K p n))) ^ p ^ m = 1)))
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    exact ⟨k, hk⟩

theorem isProP_cycClassPPower (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (n : ℕ) : TauCeti.IsProP p (CycClassPPower K p n) :=
  (isPGroup_cycClassPPower K p n).isProP

/-- Canonical algebra structure `cycLevel K p m → cycLevel K p n` for `m ≤ n`. -/
@[instance_reducible]
noncomputable def cycLevelAlgebra {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) : Algebra (cycLevel K p m) (cycLevel K p n) :=
  (IntermediateField.inclusion (cycLevel_mono K p hmn)).toRingHom.toAlgebra

/-- Relative norm transition map `A_n →* A_m` for `m ≤ n` along `cycLevel_mono`. -/
noncomputable def cycClassNorm (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) : CycClassPPower K p n →* CycClassPPower K p m :=
  letI := cycLevelAlgebra (K := K) (p := p) hmn
  ((classGroupRelNormOfAlgebra (cycLevel K p m) (cycLevel K p n)).comp
    (cycClassPPowerSubgroup K p n).subtype).codRestrict
      (cycClassPPowerSubgroup K p m) fun x ↦ by
        obtain ⟨k, hk⟩ := x.property
        exact ⟨k, by rw [← map_pow]; change classGroupRelNormOfAlgebra _ _ (x.1 ^ p ^ k) = 1; rw [hk, map_one]⟩

@[simp]
theorem cycClassNorm_val (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) (x : CycClassPPower K p n) :
    letI := cycLevelAlgebra (K := K) (p := p) hmn
    (cycClassNorm K p hmn x : ClassGroup (𝓞 (cycLevel K p m))) =
      classGroupRelNormOfAlgebra (cycLevel K p m) (cycLevel K p n) x.1 :=
  rfl

theorem classGroupRelNormOfAlgebra_self_eq (A : Type*) [Field A] [NumberField A]
    (x : ClassGroup (𝓞 A)) : classGroupRelNormOfAlgebra A A x = x := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  rw [classGroupRelNormOfAlgebra_mk0]
  congr 1
  ext : 1
  let : Module.Finite (𝓞 A) (𝓞 A) := .of_restrictScalars_finite ℤ _ _
  have hnorm : ∀ y : 𝓞 A, Algebra.intNorm (𝓞 A) (𝓞 A) y = y := fun y ↦ by
    apply NumberField.RingOfIntegers.coe_injective
    have hnorm_y := Algebra.algebraMap_intNorm (A := 𝓞 A) (B := 𝓞 A) (K := A) (L := A) y
    have h1 := Algebra.norm_algebraMap (R := A) (S := A) (y : A)
    rw [Module.finrank_self, pow_one] at h1
    simpa using hnorm_y.trans h1
  change Ideal.relNorm (𝓞 A) I.1 = I.1
  refine le_antisymm ?_ ?_
  · rw [Ideal.relNorm_apply, Ideal.span_le]
    rintro z ⟨y, hy, rfl⟩
    simpa [hnorm y] using hy
  · intro y hy
    rw [Ideal.relNorm_apply]
    exact Ideal.subset_span ⟨y, hy, hnorm y⟩

theorem cycClassNorm_self (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : CycClassPPower K p n) : cycClassNorm K p (le_refl n) x = x := by
  ext : 1
  have halg : cycLevelAlgebra (K := K) (p := p) (le_refl n) = Algebra.id (cycLevel K p n) :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  let := cycLevelAlgebra (K := K) (p := p) (le_refl n)
  rw [cycClassNorm_val]
  have h := congrArg
    (fun inst : Algebra (cycLevel K p n) (cycLevel K p n) ↦
      @classGroupRelNormOfAlgebra (cycLevel K p n) (cycLevel K p n) _ _ _ _ inst x.1)
    halg
  exact h.trans (classGroupRelNormOfAlgebra_self_eq (cycLevel K p n) x.1)

theorem cycClassNorm_comp (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {m n r : ℕ} (hmn : m ≤ n) (hnr : n ≤ r) (x : CycClassPPower K p r) :
    cycClassNorm K p hmn (cycClassNorm K p hnr x) = cycClassNorm K p (hmn.trans hnr) x := by
  ext : 1
  let A_m := cycLevelAlgebra (K := K) (p := p) hmn
  let A_n := cycLevelAlgebra (K := K) (p := p) hnr
  let A_r := cycLevelAlgebra (K := K) (p := p) (hmn.trans hnr)
  have : IsScalarTower (cycLevel K p m) (cycLevel K p n) (cycLevel K p r) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [cycClassNorm_val, cycClassNorm_val, cycClassNorm_val]
  exact classGroupRelNormOfAlgebra_comp (cycLevel K p m) (cycLevel K p n) (cycLevel K p r) x.1

/-- Canonical inverse limit `X_{K_∞} = varprojlim_n A_n` inside `∏ n, A_n`. -/
def unramIwasawaSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Subgroup (∀ n : ℕ, CycClassPPower K p n) where
  carrier := {f | ∀ ⦃m n : ℕ⦄ (hmn : m ≤ n), cycClassNorm K p hmn (f n) = f m}
  mul_mem' hf hg _ _ hmn := by rw [Pi.mul_apply, map_mul, hf hmn, hg hmn]; rfl
  one_mem' _ _ _ := map_one _
  inv_mem' hf _ _ hmn := by rw [Pi.inv_apply, map_inv, hf hmn]; rfl

theorem isClosed_unramIwasawaSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] :
    IsClosed (unramIwasawaSubgroup K p : Set (∀ n : ℕ, CycClassPPower K p n)) := by
  have heq : (unramIwasawaSubgroup K p : Set (∀ n : ℕ, CycClassPPower K p n)) =
      ⋂ (p' : {q : ℕ × ℕ // q.1 ≤ q.2}),
        {f | cycClassNorm K p p'.property (f p'.1.2) = f p'.1.1} := by
    ext f
    simp only [SetLike.mem_coe, unramIwasawaSubgroup, Subgroup.mem_mk, Set.mem_ofPred_eq,
      Set.mem_iInter, Subtype.forall, Prod.forall]
    exact ⟨fun h a b hab ↦ h hab, fun h _ _ hab ↦ h _ _ hab⟩
  rw [heq]
  refine isClosed_iInter fun ⟨⟨m, n⟩, hmn⟩ ↦ ?_
  exact isClosed_eq ((continuous_of_discreteTopology).comp (continuous_apply n)) (continuous_apply m)

instance instCompactSpaceUnramIwasawaSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : CompactSpace (unramIwasawaSubgroup K p) :=
  isCompact_iff_compactSpace.mp (isClosed_unramIwasawaSubgroup K p).isCompact

instance instTotallyDisconnectedSpaceUnramIwasawaSubgroup (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : TotallyDisconnectedSpace (unramIwasawaSubgroup K p) :=
  inferInstance

theorem isProP_unramIwasawaSubgroup (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : TauCeti.IsProP p (unramIwasawaSubgroup K p) :=
  (TauCeti.IsProP.pi fun n ↦ isProP_cycClassPPower K p n).subgroup _

/-- Restriction of an automorphism `γ : Gal(cycZpField K p / K)` to `cycLevel K p n`. -/
noncomputable def cycZpGalToLevel (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (γ : cycZpGal K p) : cycLevel K p n ≃ₐ[K] cycLevel K p n :=
  AlgEquiv.restrictNormalHom (cycLevel K p n) γ

@[simp]
theorem cycZpGalToLevel_apply (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (γ : cycZpGal K p) (x : cycLevel K p n) :
    ((cycZpGalToLevel K p n γ x : cycLevel K p n) : cycZpField K p) = γ (x : cycZpField K p) :=
  AlgEquiv.restrictNormal_commutes γ (cycLevel K p n) x

theorem cycZpGalToLevel_eq_one_of_mem (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (n : ℕ) {γ : cycZpGal K p} (hγ : γ ∈ cycLevelSubgroup K p n) :
    cycZpGalToLevel K p n γ = 1 := by
  refine AlgEquiv.ext fun x ↦ Subtype.ext (Subtype.ext ?_)
  rw [AlgEquiv.one_apply, cycZpGalToLevel_apply]
  exact congrArg Subtype.val ((IntermediateField.mem_fixedField_iff (cycLevelSubgroup K p n) _).mp
    x.property γ hγ)

/-- Action of `cycZpGal K p` on `CycClassPPower K p n`. -/
noncomputable def cycZpGalSmulLayer (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (γ : cycZpGal K p) (x : CycClassPPower K p n) : CycClassPPower K p n :=
  ⟨ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (cycZpGalToLevel K p n γ).toRingEquiv) x.1, by
    obtain ⟨m, hm⟩ := x.property
    exact ⟨m, by rw [← map_pow, hm, map_one]⟩⟩

@[simp]
theorem cycZpGalSmulLayer_val (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (γ : cycZpGal K p) (x : CycClassPPower K p n) :
    (cycZpGalSmulLayer K p n γ x : ClassGroup (𝓞 (cycLevel K p n))) =
      ClassGroup.mulEquiv
        (NumberField.RingOfIntegers.mapRingEquiv (cycZpGalToLevel K p n γ).toRingEquiv) x.1 :=
  rfl

theorem cycClassNorm_cycZpGalSmulLayer (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) (γ : cycZpGal K p) (x : CycClassPPower K p n) :
    cycClassNorm K p hmn (cycZpGalSmulLayer K p n γ x) =
      cycZpGalSmulLayer K p m γ (cycClassNorm K p hmn x) := by
  ext : 1
  let := cycLevelAlgebra (K := K) (p := p) hmn
  have : IsScalarTower K (cycLevel K p m) (cycLevel K p n) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois (cycLevel K p m) (cycLevel K p n) :=
    IsGalois.tower_top_of_isGalois K (cycLevel K p m) (cycLevel K p n)
  rw [cycClassNorm_val, cycZpGalSmulLayer_val, cycZpGalSmulLayer_val, cycClassNorm_val]
  exact classGroupRelNormOfAlgebra_map (cycZpGalToLevel K p m γ).toRingEquiv
    (cycZpGalToLevel K p n γ).toRingEquiv (fun a ↦ Subtype.ext (by
      change ((cycZpGalToLevel K p n γ
          ((IntermediateField.inclusion (cycLevel_mono K p hmn)) a) : cycLevel K p n) :
          cycZpField K p) =
        ((cycZpGalToLevel K p m γ a : cycLevel K p m) : cycZpField K p)
      rw [cycZpGalToLevel_apply, cycZpGalToLevel_apply]; rfl)) x.1

instance instMulDistribMulActionCycZpGalUnramIwasawaSubgroup (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    MulDistribMulAction (cycZpGal K p) (unramIwasawaSubgroup K p) where
  smul γ f := ⟨fun n ↦ cycZpGalSmulLayer K p n γ (f.1 n), fun _ _ hmn ↦ by
    rw [cycClassNorm_cycZpGalSmulLayer, f.2 hmn]⟩
  one_smul f := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    change (cycZpGalSmulLayer K p n 1 (f.1 n)).1 = (f.1 n).1
    rw [cycZpGalSmulLayer_val]
    have h1 : cycZpGalToLevel K p n 1 = 1 := map_one _
    rw [h1]
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (f.1 n).1
    rw [← hI, ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    refine Ideal.ext fun z ↦ ?_
    rw [Ideal.mem_map_iff_of_surjective _ (NumberField.RingOfIntegers.mapRingEquiv _).surjective]
    have hfix : ∀ x : 𝓞 (cycLevel K p n),
        (NumberField.RingOfIntegers.mapRingEquiv
          (1 : cycLevel K p n ≃ₐ[K] cycLevel K p n).toRingEquiv) x = x := fun x ↦
      NumberField.RingOfIntegers.ext rfl
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ by simpa [← hwx, hfix w] using hw, fun hz ↦ ⟨z, hz, hfix z⟩⟩
  mul_smul γ₁ γ₂ f := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (f.1 n).1
    change (cycZpGalSmulLayer K p n (γ₁ * γ₂) (f.1 n)).1 =
      (cycZpGalSmulLayer K p n γ₁ (cycZpGalSmulLayer K p n γ₂ (f.1 n))).1
    rw [cycZpGalSmulLayer_val, cycZpGalSmulLayer_val, cycZpGalSmulLayer_val]
    rw [← hI, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv
        (cycZpGalToLevel K p n (γ₁ * γ₂)).toRingEquiv).toRingHom I.1 =
      Ideal.map (NumberField.RingOfIntegers.mapRingEquiv (cycZpGalToLevel K p n γ₁).toRingEquiv).toRingHom
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv (cycZpGalToLevel K p n γ₂).toRingEquiv).toRingHom I.1)
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe]
    apply Subtype.ext
    change ((cycZpGalToLevel K p n (γ₁ * γ₂) z : cycLevel K p n) : cycZpField K p) =
      ((cycZpGalToLevel K p n γ₁ (cycZpGalToLevel K p n γ₂ z) : cycLevel K p n) : cycZpField K p)
    simp only [cycZpGalToLevel_apply, AlgEquiv.mul_apply]
  smul_mul γ f g := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    change (cycZpGalSmulLayer K p n γ (f.1 n * g.1 n)).1 =
      (cycZpGalSmulLayer K p n γ (f.1 n)).1 * (cycZpGalSmulLayer K p n γ (g.1 n)).1
    rw [cycZpGalSmulLayer_val, cycZpGalSmulLayer_val, cycZpGalSmulLayer_val,
      Subgroup.coe_mul, map_mul]
  smul_one γ := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    change (cycZpGalSmulLayer K p n γ 1).1 = 1
    rw [cycZpGalSmulLayer_val, OneMemClass.coe_one, map_one]

instance instContinuousSMulCycZpGalUnramIwasawaSubgroup (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    ContinuousSMul (cycZpGal K p) (unramIwasawaSubgroup K p) where
  continuous_smul := by
    change Continuous (fun p_1 : cycZpGal K p × unramIwasawaSubgroup K p ↦
      (⟨fun n ↦ cycZpGalSmulLayer K p n p_1.1 (p_1.2.1 n), fun _ _ hmn ↦ by
        rw [cycClassNorm_cycZpGalSmulLayer, p_1.2.2 hmn]⟩ : unramIwasawaSubgroup K p))
    refine Continuous.subtype_mk (continuous_pi fun n ↦ ?_) _
    rw [continuous_discrete_rng]
    intro y
    refine isOpen_iff_mem_nhds.mpr fun ⟨γ₀, f₀⟩ hmem ↦ ?_
    have hopenU : IsOpen (cycLevelSubgroup K p n : Set (cycZpGal K p)) :=
      isOpen_cycLevelSubgroup K p n
    have hopen_coset : IsOpen ((fun γ : cycZpGal K p ↦ γ₀⁻¹ * γ) ⁻¹' (cycLevelSubgroup K p n)) :=
      hopenU.preimage (continuous_const.mul continuous_id)
    have hopen_f : IsOpen ((fun f : unramIwasawaSubgroup K p ↦ f.1 n) ⁻¹' {f₀.1 n}) :=
      (isOpen_discrete {f₀.1 n}).preimage ((continuous_apply n).comp continuous_subtypeVal)
    refine Filter.mem_of_superset (IsOpen.mem_nhds (hopen_coset.prod hopen_f) ⟨by simp, rfl⟩) ?_
    rintro ⟨γ, f⟩ ⟨hγ, hf⟩
    have hsame : cycZpGalToLevel K p n γ = cycZpGalToLevel K p n γ₀ := by
      have hm := cycZpGalToLevel_eq_one_of_mem K p n hγ
      refine AlgEquiv.ext fun x ↦ Subtype.ext (Subtype.ext ?_)
      have h1 : (γ₀⁻¹ * γ) (x : cycZpField K p) = (x : cycZpField K p) := by
        have := congrArg (fun e : cycLevel K p n ≃ₐ[K] cycLevel K p n ↦ (e x : cycZpField K p)) hm
        simpa [cycZpGalToLevel_apply] using this
      have h2 := congrArg γ₀ h1
      rw [cycZpGalToLevel_apply, cycZpGalToLevel_apply]
      simpa [← AlgEquiv.mul_apply, mul_assoc] using h2
    have hf' : f.1 n = f₀.1 n := hf
    change cycZpGalSmulLayer K p n γ (f.1 n) = y
    have h_eq : cycZpGalSmulLayer K p n γ (f.1 n) = cycZpGalSmulLayer K p n γ₀ (f₀.1 n) := by
      simp only [cycZpGalSmulLayer, hsame, hf']
    rw [h_eq]
    exact hmem

theorem not_isOfFinOrder_cycGen (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ¬ IsOfFinOrder (cycGen K p) := by
  intro hfin
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have h1 := congrArg (cycZpToUnits K p) hpow
  rw [map_pow, cycZpToUnits_cycGen, map_one] at h1
  have hval : ((cycGenVal K p).val ^ n - 1 : ℤ_[p]) = 0 := by
    have hv := congrArg Units.val h1
    simp [sub_eq_zero] at hv ⊢
    exact hv
  exact (cycGenVal_pow_sub_one_addVal K p hn).1 hval

instance instInfiniteCycZpGal (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Infinite (cycZpGal K p) :=
  Infinite.of_injective (fun n : ℕ ↦ cycGen K p ^ n) fun a b h ↦ by
    by_contra hne
    wlog hlt : a < b with H
    · exact H K p b a h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hpow : cycGen K p ^ (b - a) = 1 := by
      apply mul_left_cancel (a := cycGen K p ^ a)
      dsimp only at h
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, h]
    exact not_isOfFinOrder_cycGen K p (isOfFinOrder_iff_pow_eq_one.mpr ⟨b - a, by omega, hpow⟩)

/-- Canonical topological algebra isomorphism `ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p][[cycZpGal K p]]` sending
`1 + X ↦ [cycGen K p]`. -/
noncomputable def cycPowerSeriesCoord (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] :
    ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p) :=
  TauCeti.completedGroupAlgebra.powerSeriesCoordinate
    (isProP_cycZpGal K p) (cycZpGal_topologicallyGenerated K p)

/-- Canonical `ℤ_[p]⟦X⟧`-module `X_{K_∞} = varprojlim_n Cl(𝓞 K_n)[p^∞]` attached to the
cyclotomic `ℤ_p`-extension of `K` (with `(1 + X) • x = cycGen K p • x`). -/
structure unramIwasawaMod (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] where
  /-- Underlying element of the projective limit `unramIwasawaSubgroup K p`. -/
  val : Additive (unramIwasawaSubgroup K p)

@[ext]
theorem unramIwasawaMod.ext {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {x y : unramIwasawaMod K p} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem unramIwasawaMod.val_injective {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] :
    Function.Injective (unramIwasawaMod.val (K := K) (p := p)) :=
  fun _ _ h ↦ unramIwasawaMod.ext h

/-- Additive equivalence between `unramIwasawaMod K p` and `Additive (unramIwasawaSubgroup K p)`. -/
def unramIwasawaModEquiv (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    unramIwasawaMod K p ≃ Additive (unramIwasawaSubgroup K p) where
  toFun := unramIwasawaMod.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instAddCommGroupUnramIwasawaMod (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : AddCommGroup (unramIwasawaMod K p) :=
  letI : Zero (unramIwasawaMod K p) := ⟨⟨0⟩⟩
  letI : Add (unramIwasawaMod K p) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (unramIwasawaMod K p) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (unramIwasawaMod K p) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (unramIwasawaMod K p) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (unramIwasawaMod K p) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  unramIwasawaMod.val_injective.addCommGroup unramIwasawaMod.val rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleLambdaUnramIwasawaMod (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : Module ℤ_[p]⟦X⟧ (unramIwasawaMod K p) :=
  letI := (isProP_unramIwasawaSubgroup K p).completedGroupAlgebraModule (cycZpGal K p)
  letI : Module ℤ_[p]⟦X⟧ (Additive (unramIwasawaSubgroup K p)) :=
    Module.compHom _ (cycPowerSeriesCoord K p).toAlgHom.toRingHom
  { smul := fun r x ↦ ⟨r • x.val⟩
    one_smul := fun _ ↦ unramIwasawaMod.ext (one_smul _ _)
    mul_smul := fun _ _ _ ↦ unramIwasawaMod.ext (mul_smul _ _ _)
    smul_zero := fun _ ↦ unramIwasawaMod.ext (smul_zero _)
    smul_add := fun _ _ _ ↦ unramIwasawaMod.ext (smul_add _ _ _)
    add_smul := fun _ _ _ ↦ unramIwasawaMod.ext (add_smul _ _ _)
    zero_smul := fun _ ↦ unramIwasawaMod.ext (zero_smul _ _) }

noncomputable instance instModulePadicIntUnramIwasawaMod (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : Module ℤ_[p] (unramIwasawaMod K p) :=
  Module.compHom _ (algebraMap ℤ_[p] ℤ_[p]⟦X⟧)

instance instIsScalarTowerUnramIwasawaMod (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (unramIwasawaMod K p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

theorem unramIwasawaMod_smul_one_add_X (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (x : unramIwasawaMod K p) :
    ((1 + X : ℤ_[p]⟦X⟧) • x).val = cycGen K p • x.val := by
  let hA := isProP_unramIwasawaSubgroup K p
  let _ := hA.completedGroupAlgebraModule (cycZpGal K p)
  change (cycPowerSeriesCoord K p (1 + X) : TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p)) • x.val =
    cycGen K p • x.val
  rw [cycPowerSeriesCoord, TauCeti.completedGroupAlgebra.powerSeriesCoordinate_one_add_X]
  exact TauCeti.IsProP.completedGroupAlgebraModule_of_smul hA (cycGen K p) x.val

/-- Projection from `unramIwasawaMod K p` to the `n`-th layer `A_n = Cl(𝓞 K_n)[p^∞]`. -/
def unramIwasawaModProj (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    unramIwasawaMod K p →+ Additive (CycClassPPower K p n) where
  toFun x := Additive.ofMul (x.val.toMul.1 n)
  map_zero' := rfl
  map_add' _ _ := rfl

section CMMinusModule

/-- `cycZpField E p` lies inside `E(μ_{p^∞})`. -/
theorem cycZpField_le_adjoin_rootsOfUnity (E : Type) [Field E] [NumberField E] (p : ℕ)
    [Fact p.Prime] :
    cycZpField E p ≤ IntermediateField.adjoin E {ζ : AlgebraicClosure E | ∃ m : ℕ, ζ ^ p ^ m = 1} := by
  let M : IntermediateField E (AlgebraicClosure E) :=
    IntermediateField.adjoin E {ζ : AlgebraicClosure E | ∃ m : ℕ, ζ ^ p ^ m = 1}
  have hM_norm : Normal E M := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun σ ↦ ?_
    rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
    rintro ζ ⟨m, hm⟩
    exact IntermediateField.subset_adjoin E _ ⟨m, by rw [← map_pow, hm, map_one]⟩
  have : IsGalois E M := IsGalois.mk
  have hsub : M.fixingSubgroup ≤ cycZpSubgroup E p := by
    intro τ hτ
    have h1 : cyclotomicCharacter (AlgebraicClosure E) p τ.toRingEquiv = 1 := by
      refine (TauCeti.cyclotomicCharacter_eq_one_iff p).mpr fun m ζ hζ ↦ ?_
      have hfix := (IntermediateField.mem_fixingSubgroup_iff M τ).mp hτ ζ
        (IntermediateField.subset_adjoin E _ ⟨m, hζ⟩)
      exact hfix
    rw [cycZpSubgroup, MonoidHom.mem_ker, cycAbsChar, MonoidHom.comp_apply,
      MonoidHom.comp_apply, show (MulSemiringAction.toRingAut Gal(AlgebraicClosure E / E)
        (AlgebraicClosure E) τ) = τ.toRingEquiv from rfl, h1, map_one]
  calc cycZpField E p
      = IntermediateField.fixedField (cycZpSubgroup E p) := rfl
    _ ≤ IntermediateField.fixedField M.fixingSubgroup := IntermediateField.fixedField_le hsub
    _ = M := InfiniteGalois.fixedField_fixingSubgroup M

/-- Every finite layer `cycLevel E p n` of a CM field `E` is itself a CM field. -/
instance instIsCMFieldCycLevel (E : Type) [Field E] [NumberField E]
    [hE : NumberField.IsCMField E] (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    NumberField.IsCMField (cycLevel E p n) := by
  classical
  have : NumberField.IsTotallyComplex (cycLevel E p n) := ⟨fun w ↦
    NumberField.InfinitePlace.not_isReal_iff_isComplex.mp fun hw ↦
      (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
        (NumberField.IsTotallyComplex.isComplex (w.comap (algebraMap E (cycLevel E p n)))))
        (hw.comap _)⟩
  obtain ⟨j₀, hj₀_ext⟩ := exists_ringHom_extension_to_complex (A := E) (B := AlgebraicClosure E)
    (Classical.choice (inferInstance : Nonempty (E →+* ℂ)))
  obtain ⟨c_alg, hc_sq, hj₀⟩ := exists_conjAut_of_ringHom (K := E) j₀
  have hc_E : ∀ y : E, c_alg (algebraMap E (AlgebraicClosure E) y) =
      algebraMap E (AlgebraicClosure E) (NumberField.IsCMField.complexConj E y) := fun y ↦ by
    apply j₀.injective
    change j₀ (c_alg (algebraMap E (AlgebraicClosure E) y)) =
      (j₀.comp (algebraMap E (AlgebraicClosure E))) (NumberField.IsCMField.complexConj E y)
    rw [hj₀]
    exact (NumberField.IsCMField.complexEmbedding_complexConj E
      (j₀.comp (algebraMap E (AlgebraicClosure E))) y).symm
  have hc_root : ∀ {ζ : AlgebraicClosure E} {m : ℕ}, ζ ^ p ^ m = 1 → c_alg ζ = ζ⁻¹ := by
    intro ζ m hm
    apply j₀.injective
    have hpow : (j₀ ζ) ^ p ^ m = 1 := by rw [← map_pow, hm, map_one]
    have hpow2 : (j₀ ζ) ^ p ^ m * starRingEnd ℂ ((j₀ ζ) ^ p ^ m) = 1 := by
      rw [hpow, map_one, mul_one]
    have hstar : (starRingEnd ℂ) (j₀ ζ) = (j₀ ζ)⁻¹ :=
      Complex.conj_eq_inv_of_pow_eq (pow_ne_zero m hp.out.ne_zero) rfl hpow2
    rw [hj₀, map_inv₀]
    exact hstar
  have hc_emb : ∀ (φ : AlgebraicClosure E →+* ℂ) (x : AlgebraicClosure E),
      x ∈ IntermediateField.adjoin E {ζ : AlgebraicClosure E | ∃ m : ℕ, ζ ^ p ^ m = 1} →
      φ (c_alg x) = star (φ x) := by
    intro φ x hx
    let S_sub : Subfield (AlgebraicClosure E) :=
      { carrier := {x | φ (c_alg x) = star (φ x)}
        mul_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
          rw [ha, hb, star_mul']
        one_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
          rw [ha, hb, star_add]
        zero_mem' := by simp
        neg_mem' := fun {a} ha ↦ by
          simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢
          rw [ha, star_neg]
        inv_mem' := fun {a} ha ↦ by
          simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢
          rw [ha, star_inv₀] }
    have hle : IntermediateField.adjoin E {ζ : AlgebraicClosure E | ∃ m : ℕ, ζ ^ p ^ m = 1} ≤
        S_sub.toIntermediateField (by
          intro y
          have hc1 : c_alg (algebraMap E (AlgebraicClosure E) y) =
              algebraMap E (AlgebraicClosure E) (NumberField.IsCMField.complexConj E y) := hc_E y
          change φ (c_alg (algebraMap E (AlgebraicClosure E) y)) =
            (starRingEnd ℂ) (φ (algebraMap E (AlgebraicClosure E) y))
          rw [hc1]
          exact NumberField.IsCMField.complexEmbedding_complexConj E
            (φ.comp (algebraMap E (AlgebraicClosure E))) y) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro ζ ⟨m, hm⟩
      change φ (c_alg ζ) = star (φ ζ)
      rw [hc_root hm, map_inv₀]
      have hpow : (φ ζ) ^ p ^ m = 1 := by rw [← map_pow, hm, map_one]
      have hpow2 : (φ ζ) ^ p ^ m * starRingEnd ℂ ((φ ζ) ^ p ^ m) = 1 := by
        rw [hpow, map_one, mul_one]
      exact (Complex.conj_eq_inv_of_pow_eq (pow_ne_zero m hp.out.ne_zero) rfl hpow2).symm
    exact hle hx
  have hc_conj_gal : ∀ σ : Gal(AlgebraicClosure E / E),
      ∃ τ : Gal(AlgebraicClosure E / E),
        (∀ z : AlgebraicClosure E, σ (c_alg z) = c_alg (τ z)) ∧
        cyclotomicCharacter (AlgebraicClosure E) p τ.toRingEquiv =
          cyclotomicCharacter (AlgebraicClosure E) p σ.toRingEquiv := by
    intro σ
    have hc2 : ∀ z : AlgebraicClosure E, c_alg (c_alg z) = z := fun z ↦ by
      simpa [AlgEquiv.mul_apply] using congrArg (fun f ↦ f z) hc_sq
    let τ : Gal(AlgebraicClosure E / E) :=
      { toRingEquiv := (c_alg.toRingEquiv.trans σ.toRingEquiv).trans c_alg.toRingEquiv
        commutes' := fun y ↦ by
          change c_alg (σ (c_alg (algebraMap E (AlgebraicClosure E) y))) =
            algebraMap E (AlgebraicClosure E) y
          rw [hc_E, σ.commutes, hc_E, NumberField.IsCMField.complexConj_apply_apply] }
    refine ⟨τ, fun z ↦ ?_, ?_⟩
    · change σ (c_alg z) = c_alg (c_alg (σ (c_alg z)))
      rw [hc2]
    · refine TauCeti.cyclotomicCharacter_eq_of_forall_pow_eq_one p fun m ζ hζ ↦ ?_
      change c_alg (σ (c_alg ζ)) = σ ζ
      have hσζ_pow : (σ ζ) ^ p ^ m = 1 := by rw [← map_pow, hζ, map_one]
      rw [hc_root hζ, map_inv₀, map_inv₀, hc_root hσζ_pow, inv_inv]
  have hc_cyc : ∀ x ∈ cycZpField E p, c_alg x ∈ cycZpField E p := by
    intro x hx
    rw [cycZpField, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨τ, hστ, hcyc⟩ := hc_conj_gal σ
    have hτ : τ ∈ cycZpSubgroup E p := by
      rw [cycZpSubgroup, MonoidHom.mem_ker, cycAbsChar, MonoidHom.comp_apply,
        MonoidHom.comp_apply, show (MulSemiringAction.toRingAut Gal(AlgebraicClosure E / E)
          (AlgebraicClosure E) τ) = τ.toRingEquiv from rfl, hcyc]
      exact hσ
    have hx' : τ x = x := (IntermediateField.mem_fixedField_iff (cycZpSubgroup E p) _).mp hx τ hτ
    rw [hστ, hx']
  have hc_lvl' : ∀ x : cycLevel E p n, ∃ y : cycLevel E p n,
      (y : AlgebraicClosure E) = c_alg (x : AlgebraicClosure E) := by
    intro x
    let yz : cycZpField E p := ⟨c_alg (x : AlgebraicClosure E), hc_cyc _ (x : cycZpField E p).2⟩
    have hy_mem : yz ∈ cycLevel E p n := by
      rw [cycLevel, IntermediateField.mem_fixedField_iff]
      intro γ hγ
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective
        (F := E) (K₁ := ↥(cycZpField E p)) (E := AlgebraicClosure E) γ
      obtain ⟨τ, hστ, hcyc⟩ := hc_conj_gal σ
      let γ' : cycZpGal E p := AlgEquiv.restrictNormalHom (cycZpField E p) τ
      have hγ' : γ' ∈ cycLevelSubgroup E p n := by
        rw [cycLevelSubgroup, Subgroup.mem_comap]
        change cycZpToUnits E p (AlgEquiv.restrictNormalHom (cycZpField E p) τ) ∈ _
        rw [cycZpToUnits_comp_restrictNormalHom, cycAbsChar, MonoidHom.comp_apply,
          MonoidHom.comp_apply, show (MulSemiringAction.toRingAut Gal(AlgebraicClosure E / E)
            (AlgebraicClosure E) τ) = τ.toRingEquiv from rfl, hcyc]
        have hγ'' := hγ
        rw [cycLevelSubgroup, Subgroup.mem_comap, cycZpToUnits_comp_restrictNormalHom,
          cycAbsChar, MonoidHom.comp_apply, MonoidHom.comp_apply] at hγ''
        exact hγ''
      have hfix : γ' x = x :=
        (IntermediateField.mem_fixedField_iff (cycLevelSubgroup E p n) _).mp x.2 γ' hγ'
      ext : 1
      have h2 : (γ' (x : cycZpField E p) : AlgebraicClosure E) = τ (x : AlgebraicClosure E) :=
        AlgEquiv.restrictNormal_commutes τ (cycZpField E p) (x : cycZpField E p)
      have hyz_val : (yz : AlgebraicClosure E) = c_alg (x : AlgebraicClosure E) := rfl
      have hfix_val : ((γ' x : cycZpField E p) : AlgebraicClosure E) = (x : AlgebraicClosure E) :=
        congrArg Subtype.val hfix
      change ((AlgEquiv.restrictNormalHom (cycZpField E p) σ yz : cycZpField E p) : AlgebraicClosure E) =
        (yz : AlgebraicClosure E)
      rw [show (((AlgEquiv.restrictNormalHom (cycZpField E p)) σ) yz : AlgebraicClosure E) =
        σ (yz : AlgebraicClosure E) from AlgEquiv.restrictNormal_commutes σ (cycZpField E p) yz,
        hyz_val, hστ, ← h2, hfix_val]
    exact ⟨⟨yz, hy_mem⟩, rfl⟩
  choose f_n hf_n using hc_lvl'
  have hc2 : ∀ z : AlgebraicClosure E, c_alg (c_alg z) = z := fun z ↦ by
    simpa [AlgEquiv.mul_apply] using congrArg (fun f ↦ f z) hc_sq
  have hinj : Function.Injective (fun x : cycLevel E p n ↦ (x : AlgebraicClosure E)) := fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  let cHom : cycLevel E p n →ₐ[ℚ] cycLevel E p n :=
    { toFun := f_n
      map_one' := hinj (by dsimp only; rw [hf_n]; simp)
      map_mul' := fun a b ↦ hinj (by dsimp only; simp [hf_n])
      map_zero' := hinj (by dsimp only; rw [hf_n]; simp)
      map_add' := fun a b ↦ hinj (by dsimp only; simp [hf_n])
      commutes' := fun q ↦ hinj (by dsimp only; rw [hf_n]; simp) }
  have hcc : ∀ x : cycLevel E p n, cHom (cHom x) = x := fun x ↦ hinj (by
    change ((f_n (f_n x) : cycLevel E p n) : AlgebraicClosure E) = _
    rw [hf_n, hf_n, hc2])
  let c_n : cycLevel E p n ≃ₐ[ℚ] cycLevel E p n :=
    AlgEquiv.ofAlgHom cHom cHom (AlgHom.ext hcc) (AlgHom.ext hcc)
  refine TauCeti.NumberField.IsCMField.of_forall_isConj (cycLevel E p n) (σ := c_n) fun φ ↦ ?_
  let emb : cycLevel E p n →ₐ[E] AlgebraicClosure E := (cycZpField E p).val.comp (cycLevel E p n).val
  have h_ext : ∃ j : AlgebraicClosure E →+* ℂ, j.comp emb.toRingHom = φ := by
    let : Algebra (cycLevel E p n) (AlgebraicClosure E) := emb.toRingHom.toAlgebra
    have : IsScalarTower E (cycLevel E p n) (AlgebraicClosure E) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsAlgebraic (cycLevel E p n) (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.tower_top (K := E) (L := cycLevel E p n) (A := AlgebraicClosure E)
    exact exists_ringHom_extension_to_complex φ
  obtain ⟨j, hj⟩ := h_ext
  ext x
  have hx_mem : (x : AlgebraicClosure E) ∈
      IntermediateField.adjoin E {ζ : AlgebraicClosure E | ∃ m : ℕ, ζ ^ p ^ m = 1} :=
    cycZpField_le_adjoin_rootsOfUnity E p (x : cycZpField E p).2
  have hres := hc_emb j (x : AlgebraicClosure E) hx_mem
  change star (φ x) = φ (c_n x)
  have hφc : φ (c_n x) = j (c_alg (x : AlgebraicClosure E)) := by
    have h1 : (c_n x : AlgebraicClosure E) = c_alg (x : AlgebraicClosure E) := hf_n x
    rw [← RingHom.congr_fun hj (c_n x)]
    exact congrArg j h1
  have hφx : φ x = j (x : AlgebraicClosure E) := (RingHom.congr_fun hj x).symm
  rw [hφc, hφx, hres]

/-- Complex conjugation on `cycLevel E p n` (`NumberField.IsCMField.complexConj`). -/
noncomputable def cycLevelConj (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] (n : ℕ) : cycLevel E p n ≃+* cycLevel E p n :=
  (NumberField.IsCMField.complexConj (cycLevel E p n)).toRingEquiv

theorem cycLevelConj_sq (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (x : cycLevel E p n) :
    cycLevelConj E p n (cycLevelConj E p n x) = x :=
  NumberField.IsCMField.complexConj_apply_apply _ x

theorem cycLevelConj_compat (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) (x : cycLevel E p m) :
    letI := cycLevelAlgebra (K := E) (p := p) hmn
    cycLevelConj E p n (algebraMap (cycLevel E p m) (cycLevel E p n) x) =
      algebraMap (cycLevel E p m) (cycLevel E p n) (cycLevelConj E p m x) := by
  let := cycLevelAlgebra (K := E) (p := p) hmn
  have : IsScalarTower ℚ (cycLevel E p m) (cycLevel E p n) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact NumberField.IsCMField.complexConj_algebraMap (cycLevel E p m) (cycLevel E p n) x

theorem cycLevelConj_comm_cycZpGal (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (γ : cycZpGal E p) (x : cycLevel E p n) :
    cycLevelConj E p n (cycZpGalToLevel E p n γ x) =
      cycZpGalToLevel E p n γ (cycLevelConj E p n x) := by
  let φ : cycLevel E p n →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  have h1 : φ (cycLevelConj E p n (cycZpGalToLevel E p n γ x)) =
      (starRingEnd ℂ) (φ (cycZpGalToLevel E p n γ x)) := by
    simp [cycLevelConj]
  have h2 : φ (cycZpGalToLevel E p n γ (cycLevelConj E p n x)) =
      (starRingEnd ℂ) (φ (cycZpGalToLevel E p n γ x)) := by
    let ψ : cycLevel E p n →+* ℂ := φ.comp (cycZpGalToLevel E p n γ).toRingHom
    have hcc := NumberField.IsCMField.complexEmbedding_complexConj (cycLevel E p n) ψ x
    change ψ (cycLevelConj E p n x) = (starRingEnd ℂ) (ψ x) at hcc
    exact hcc
  exact h1.trans h2.symm

/-- Complex conjugation action on `CycClassPPower E p n`. -/
noncomputable def cycClassConjLayer (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] (n : ℕ) : CycClassPPower E p n ≃* CycClassPPower E p n :=
  let r := NumberField.RingOfIntegers.mapRingEquiv (cycLevelConj E p n)
  let f : ClassGroup (𝓞 (cycLevel E p n)) →* ClassGroup (𝓞 (cycLevel E p n)) :=
    (ClassGroup.mulEquiv r).toMonoidHom
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
    change (ClassGroup.mulEquiv r) ((ClassGroup.mulEquiv r) (ClassGroup.mk0 I)) = ClassGroup.mk0 I
    rw [ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    change Ideal.map r.toRingHom (Ideal.map r.toRingHom I.1) = I.1
    rw [Ideal.map_map]
    have hrr : r.toRingHom.comp r.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext
        (by simpa [r] using cycLevelConj_sq E p n (z : cycLevel E p n))
    rw [hrr, Ideal.map_id]
  { toFun := fun x ↦ ⟨f x.1, by obtain ⟨m, hm⟩ := x.property; exact ⟨m, by rw [← map_pow, hm, map_one]⟩⟩
    invFun := fun x ↦ ⟨f x.1, by obtain ⟨m, hm⟩ := x.property; exact ⟨m, by rw [← map_pow, hm, map_one]⟩⟩
    left_inv := fun x ↦ Subtype.ext (hinv x.1)
    right_inv := fun x ↦ Subtype.ext (hinv x.1)
    map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }

@[simp]
theorem cycClassConjLayer_val (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (x : CycClassPPower E p n) :
    (cycClassConjLayer E p n x : ClassGroup (𝓞 (cycLevel E p n))) =
      ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (cycLevelConj E p n)) x.1 :=
  rfl

/-- Continuous involution `c` on `unramIwasawaSubgroup E p`. -/
noncomputable def unramConjEquiv (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] : unramIwasawaSubgroup E p ≃ₜ* unramIwasawaSubgroup E p :=
  let toFun : unramIwasawaSubgroup E p →* unramIwasawaSubgroup E p :=
    { toFun := fun x ↦ ⟨fun n ↦ cycClassConjLayer E p n (x.1 n), fun m n hmn ↦ by
        ext : 1
        let := cycLevelAlgebra (K := E) (p := p) hmn
        have : IsScalarTower E (cycLevel E p m) (cycLevel E p n) :=
          IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have : IsGalois (cycLevel E p m) (cycLevel E p n) :=
          IsGalois.tower_top_of_isGalois E (cycLevel E p m) (cycLevel E p n)
        have h := classGroupRelNormOfAlgebra_map (cycLevelConj E p m) (cycLevelConj E p n)
          (fun a ↦ cycLevelConj_compat E p hmn a) (x.1 n).1
        have hx := congrArg Subtype.val (x.2 hmn)
        dsimp only
        rw [cycClassNorm_val, cycClassConjLayer_val, cycClassConjLayer_val]
        rw [cycClassNorm_val] at hx
        rw [h, hx]⟩
      map_one' := by
        apply Subtype.ext; funext n; apply Subtype.ext
        dsimp only
        rw [cycClassConjLayer_val]
        exact map_one _
      map_mul' := fun a b ↦ by
        apply Subtype.ext; funext n; apply Subtype.ext
        change (cycClassConjLayer E p n ((a.1 n) * (b.1 n))).1 =
          (cycClassConjLayer E p n (a.1 n)).1 * (cycClassConjLayer E p n (b.1 n)).1
        rw [cycClassConjLayer_val, cycClassConjLayer_val, cycClassConjLayer_val,
          Subgroup.coe_mul, map_mul] }
  have hinv : ∀ x, toFun (toFun x) = x := fun x ↦ by
    apply Subtype.ext; funext n
    exact (cycClassConjLayer E p n).left_inv (x.1 n)
  have hcont : Continuous toFun :=
    Continuous.subtype_mk (continuous_pi fun n ↦
      continuous_of_discreteTopology.comp ((continuous_apply n).comp continuous_subtypeVal)) _
  { toFun := toFun
    invFun := toFun
    left_inv := hinv
    right_inv := hinv
    map_mul' := toFun.map_mul
    continuous_toFun := hcont
    continuous_invFun := hcont }

/-- Complex conjugation `ℤ_[p]⟦X⟧`-linear involution on `unramIwasawaMod E p`. -/
noncomputable def cycConjEndo (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] : unramIwasawaMod E p →ₗ[ℤ_[p]⟦X⟧] unramIwasawaMod E p :=
  let hA := isProP_unramIwasawaSubgroup E p
  let c := unramConjEquiv E p
  let toAdd : unramIwasawaMod E p →+ unramIwasawaMod E p :=
    { toFun := fun x ↦ ⟨Additive.ofMul (c x.val.toMul)⟩
      map_zero' := unramIwasawaMod.ext (Additive.toMul.injective (map_one c))
      map_add' := fun _ _ ↦ unramIwasawaMod.ext (Additive.toMul.injective (map_mul c _ _)) }
  have hc_gal : ∀ (γ : cycZpGal E p) (x : unramIwasawaMod E p),
      toAdd ⟨γ • x.val⟩ = ⟨γ • (toAdd x).val⟩ := fun γ x ↦ by
    apply unramIwasawaMod.ext
    apply Additive.toMul.injective
    apply Subtype.ext
    funext n
    apply Subtype.ext
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (x.val.toMul.1 n).1
    dsimp only [toAdd, c, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hL : ((unramConjEquiv E p (γ • x.val.toMul)).1 n : ClassGroup (𝓞 (cycLevel E p n))) =
        (cycClassConjLayer E p n (cycZpGalSmulLayer E p n γ (x.val.toMul.1 n)) :
          ClassGroup (𝓞 (cycLevel E p n))) := rfl
    have hR : ((γ • (unramConjEquiv E p x.val.toMul)).1 n : ClassGroup (𝓞 (cycLevel E p n))) =
        (cycZpGalSmulLayer E p n γ (cycClassConjLayer E p n (x.val.toMul.1 n)) :
          ClassGroup (𝓞 (cycLevel E p n))) := rfl
    rw [show Additive.toMul (Additive.ofMul _) = _ from rfl]
    change ((unramConjEquiv E p (γ • x.val.toMul)).1 n).1 =
      ((γ • (unramConjEquiv E p x.val.toMul)).1 n).1
    rw [hL, hR, cycClassConjLayer_val, cycZpGalSmulLayer_val, cycZpGalSmulLayer_val,
      cycClassConjLayer_val, ← hI, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0,
      ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1) =
      Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1)
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    apply RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe]
    simpa [cycLevelConj] using cycLevelConj_comm_cycZpGal E p n γ (z : cycLevel E p n)
  { toFun := toAdd
    map_add' := toAdd.map_add
    map_smul' := fun r x ↦ by
      let := hA.completedGroupAlgebraModule (cycZpGal E p)
      have : ContinuousSMul (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p))
          (Additive (unramIwasawaSubgroup E p)) :=
        hA.continuousSMul_completedGroupAlgebraModule (cycZpGal E p)
      let f1 : TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p) →
          Additive (unramIwasawaSubgroup E p) := fun s ↦ (toAdd ⟨s • x.val⟩).val
      let f2 : TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p) →
          Additive (unramIwasawaSubgroup E p) := fun s ↦ s • (toAdd x).val
      have hcont_toAdd : Continuous (fun v : Additive (unramIwasawaSubgroup E p) ↦
          Additive.ofMul (c v.toMul)) :=
        continuous_ofMul.comp (c.continuous.comp continuous_toMul)
      have hf1 : Continuous f1 := hcont_toAdd.comp (continuous_id.smul continuous_const)
      have hf2 : Continuous f2 := continuous_id.smul continuous_const
      have heq_on : ∀ s ∈ (Submodule.span ℤ_[p] (Set.range
          (TauCeti.completedGroupAlgebra.of ℤ_[p] (cycZpGal E p))) :
          Set (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p))), f1 s = f2 s := by
        intro s hs
        induction hs using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨γ, rfl⟩ := hu
          dsimp only [f1, f2]
          rw [TauCeti.IsProP.completedGroupAlgebraModule_of_smul hA γ x.val,
            TauCeti.IsProP.completedGroupAlgebraModule_of_smul hA γ (toAdd x).val]
          exact congrArg unramIwasawaMod.val (hc_gal γ x)
        | zero =>
          change Additive.ofMul (c (Additive.toMul ((0 :
              TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p)) • x.val))) = 0 • (toAdd x).val
          rw [zero_smul, zero_smul]
          exact Additive.toMul.injective (map_one c)
        | add u v _ _ ihu ihv =>
          dsimp only [f1, f2] at ihu ihv ⊢
          rw [add_smul, add_smul, ← ihu, ← ihv]
          exact Additive.toMul.injective (map_mul c _ _)
        | smul a u _ ihu =>
          dsimp only [f1, f2] at ihu ⊢
          let : Module ℤ_[p] (Additive (unramIwasawaSubgroup E p)) :=
            Module.compHom _ (algebraMap ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p)))
          have : IsScalarTower ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p))
              (Additive (unramIwasawaSubgroup E p)) :=
            IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
          have : ContinuousSMul ℤ_[p] (Additive (unramIwasawaSubgroup E p)) :=
            ⟨((continuous_algebraMap ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal E p))).comp
              continuous_fst).smul continuous_snd⟩
          let cAdd : Additive (unramIwasawaSubgroup E p) →+ Additive (unramIwasawaSubgroup E p) :=
            { toFun := fun v ↦ Additive.ofMul (c v.toMul)
              map_zero' := Additive.toMul.injective (map_one c)
              map_add' := fun _ _ ↦ Additive.toMul.injective (map_mul c _ _) }
          have hpadic : ∀ (b : ℤ_[p]) (v : Additive (unramIwasawaSubgroup E p)),
              cAdd (b • v) = b • cAdd v := fun b v ↦ by
            have hct1 : Continuous (fun q : ℤ_[p] ↦ cAdd (q • v)) :=
              hcont_toAdd.comp (continuous_id.smul continuous_const)
            have hct2 : Continuous (fun q : ℤ_[p] ↦ q • cAdd v) :=
              continuous_id.smul continuous_const
            exact congrFun (PadicInt.denseRange_intCast.equalizer hct1 hct2 (funext fun k ↦ by
              change cAdd ((k : ℤ_[p]) • v) = (k : ℤ_[p]) • cAdd v
              rw [Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_smul_eq_zsmul ℤ_[p]]
              exact map_zsmul cAdd k v)) b
          rw [smul_assoc, smul_assoc]
          exact (hpadic a (u • x.val)).trans (congrArg (a • ·) ihu)
      have hdense := TauCeti.completedGroupAlgebra.dense_span_range_of ℤ_[p] (cycZpGal E p)
      have hfull := Continuous.ext_on hdense hf1 hf2 heq_on
      exact unramIwasawaMod.ext (congrFun hfull (cycPowerSeriesCoord E p r)) }

theorem cycConjEndo_sq (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] (x : unramIwasawaMod E p) :
    cycConjEndo E p (cycConjEndo E p x) = x := by
  apply unramIwasawaMod.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  funext n
  have hcc : ((unramConjEquiv E p (unramConjEquiv E p x.val.toMul)).1 n :
      ClassGroup (𝓞 (cycLevel E p n))) =
      (cycClassConjLayer E p n (cycClassConjLayer E p n (x.val.toMul.1 n)) :
        ClassGroup (𝓞 (cycLevel E p n))) := rfl
  apply Subtype.ext
  change ((unramConjEquiv E p (unramConjEquiv E p x.val.toMul)).1 n :
      ClassGroup (𝓞 (cycLevel E p n))) = (x.val.toMul.1 n).1
  rw [hcc, cycClassConjLayer_val, cycClassConjLayer_val]
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (x.val.toMul.1 n).1
  rw [← hI, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0]
  congr 1; apply Subtype.ext
  let r := NumberField.RingOfIntegers.mapRingEquiv (cycLevelConj E p n)
  change Ideal.map r.toRingHom (Ideal.map r.toRingHom I.1) = I.1
  rw [Ideal.map_map]
  have hrr : r.toRingHom.comp r.toRingHom = RingHom.id _ :=
    RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext
      (by simpa [r] using cycLevelConj_sq E p n (z : cycLevel E p n))
  rw [hrr, Ideal.map_id]

/-- Canonical minus Iwasawa module `X_{E_∞}^- := X_{E_∞} / (1 + c) X_{E_∞}`. -/
abbrev minusIwasawaMod (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] :=
  unramIwasawaMod E p ⧸ LinearMap.range (LinearMap.id + cycConjEndo E p)

/-- Canonical `ℤ_[p]⟦X⟧`-linear surjection `X_{E_∞} ↠ X_{E_∞}^-`. -/
def unramToMinus (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] :
    unramIwasawaMod E p →ₗ[ℤ_[p]⟦X⟧] minusIwasawaMod E p :=
  Submodule.mkQ _

theorem unramToMinus_surjective (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] : Function.Surjective (unramToMinus E p) :=
  Submodule.mkQ_surjective _

/-- Layerwise subgroup of ideal classes generated by primes above `p` inside `CycClassPPower E p n`. -/
def primeClassSubgroupLayer (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime]
    (n : ℕ) : Subgroup (CycClassPPower E p n) :=
  (Subgroup.closure {ClassGroup.mk0 Q | (Q : (Ideal (𝓞 (cycLevel E p n)))⁰)
    (_hQ : Q.1.IsPrime ∧ (p : 𝓞 (cycLevel E p n)) ∈ Q.1)}).comap
      (cycClassPPowerSubgroup E p n).subtype

/-- Subgroup of `unramIwasawaSubgroup E p` of families supported on primes above `p`. -/
def primeClassSubgroup (E : Type) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] :
    Subgroup (unramIwasawaSubgroup E p) where
  carrier := {f | ∀ n, f.1 n ∈ primeClassSubgroupLayer E p n}
  mul_mem' hf hg n := Subgroup.mul_mem _ (hf n) (hg n)
  one_mem' _ := Subgroup.one_mem _
  inv_mem' hf n := Subgroup.inv_mem _ (hf n)

/-- Canonical `ℤ_[p]⟦X⟧`-submodule `D_p^-` of `minusIwasawaMod E p` generated by classes of primes
above `p` in `unramIwasawaMod E p` (closed image in `X_{E_∞}^-`). -/
noncomputable def primeClassSubmod (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p]⟦X⟧ (minusIwasawaMod E p) :=
  Submodule.span ℤ_[p]⟦X⟧
    (unramToMinus E p '' {x : unramIwasawaMod E p | x.val.toMul ∈ primeClassSubgroup E p})

/-- Canonical `p`-split minus Iwasawa module `Y_p = X'_{E_∞, p} / (1 + c) = X_{E_∞}^- / D_p^-`. -/
abbrev pSplitMinusIwasawaMod (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] :=
  minusIwasawaMod E p ⧸ primeClassSubmod E p

/-- Canonical `ℤ_[p]⟦X⟧`-linear surjection `X_{E_∞}^- ↠ Y_p`. -/
def minusToPSplitMinus (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E]
    (p : ℕ) [Fact p.Prime] :
    minusIwasawaMod E p →ₗ[ℤ_[p]⟦X⟧] pSplitMinusIwasawaMod E p :=
  Submodule.mkQ _

theorem minusToPSplitMinus_surjective (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] (p : ℕ) [Fact p.Prime] :
    Function.Surjective (minusToPSplitMinus E p) :=
  Submodule.mkQ_surjective _

instance instModuleFiniteMinusIwasawaMod (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] (p : ℕ) [Fact p.Prime]
    [Module.Finite ℤ_[p]⟦X⟧ (unramIwasawaMod E p)] :
    Module.Finite ℤ_[p]⟦X⟧ (minusIwasawaMod E p) :=
  Module.Finite.of_surjective (unramToMinus E p) (unramToMinus_surjective E p)

theorem isTorsion_of_surjective {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : Module.IsTorsion R M) {f : M →ₗ[R] N}
    (hf : Function.Surjective f) : Module.IsTorsion R N := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨r, hr⟩ := @hM x
  exact ⟨r, by rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hr, map_zero]⟩

theorem isTorsion_minusIwasawaMod (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] (p : ℕ) [Fact p.Prime]
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ (unramIwasawaMod E p)) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (minusIwasawaMod E p) :=
  isTorsion_of_surjective hX (unramToMinus_surjective E p)

instance instModuleFinitePSplitMinusIwasawaMod (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] (p : ℕ) [Fact p.Prime]
    [Module.Finite ℤ_[p]⟦X⟧ (unramIwasawaMod E p)] :
    Module.Finite ℤ_[p]⟦X⟧ (pSplitMinusIwasawaMod E p) :=
  Module.Finite.of_surjective (minusToPSplitMinus E p) (minusToPSplitMinus_surjective E p)

theorem isTorsion_pSplitMinusIwasawaMod (E : Type) [Field E] [NumberField E]
    [NumberField.IsCMField E] (p : ℕ) [Fact p.Prime]
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ (unramIwasawaMod E p)) :
    Module.IsTorsion ℤ_[p]⟦X⟧ (pSplitMinusIwasawaMod E p) :=
  isTorsion_of_surjective (isTorsion_minusIwasawaMod E p hX) (minusToPSplitMinus_surjective E p)

end CMMinusModule

/-! #### Power-Series Twists (`IotaTwist`, `TateTwist`, `KummerTwist`) -/

section Twists

theorem isUnit_constantCoeff_one_add_X (O : Type*) [CommRing O] :
    IsUnit (PowerSeries.constantCoeff (1 + X : O⟦X⟧)) := by
  simp

/-- Power-series involution `O⟦X⟧ ≃ₐ[O] O⟦X⟧` sending `1 + X ↦ (1 + X)⁻¹`, i.e., `X ↦ (1 + X)⁻¹ - 1`. -/
noncomputable def iotaPowerSeriesEquiv (O : Type*) [CommRing O] : O⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  let u1X : O⟦X⟧ˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_one_add_X O)).unit
  let a : O⟦X⟧ := (u1X⁻¹ : O⟦X⟧ˣ).val - 1
  have hconst_inv : PowerSeries.constantCoeff (u1X⁻¹ : O⟦X⟧ˣ).val = 1 := by
    have hmul := congrArg PowerSeries.constantCoeff u1X.mul_inv
    rw [map_mul, map_one] at hmul
    have hu : PowerSeries.constantCoeff (u1X : O⟦X⟧) = 1 := by
      change PowerSeries.constantCoeff (1 + X : O⟦X⟧) = 1
      simp
    simpa [hu] using hmul
  have ha : PowerSeries.HasSubst a :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [a, hconst_inv])
  let φ : O⟦X⟧ →ₐ[O] O⟦X⟧ := PowerSeries.substAlgHom ha
  have hsub_u1X : ((u1X⁻¹ : O⟦X⟧ˣ) : O⟦X⟧) = (u1X : O⟦X⟧).subst a := by
    have h1 : (u1X : O⟦X⟧) = 1 + X := rfl
    rw [← PowerSeries.coe_substAlgHom ha, h1, map_add, map_one, PowerSeries.substAlgHom_X]
    simp [a]
  have hcomp_inv : φ (u1X⁻¹ : O⟦X⟧ˣ).val = u1X.val := by
    have heq := PowerSeries.coe_inv_eq_subst_of_coe_eq_subst ha (f := u1X)
      (u := u1X⁻¹) hsub_u1X
    rw [PowerSeries.coe_substAlgHom ha]
    exact heq.symm
  have hφa : φ a = X := by
    change φ ((u1X⁻¹ : O⟦X⟧ˣ).val - 1) = X
    rw [map_sub, map_one, hcomp_inv]
    simp [u1X]
  have hff : φ.comp φ = AlgHom.id O O⟦X⟧ := by
    have hfx : (φ.comp φ) X = X := by
      rw [AlgHom.comp_apply, show φ X = a from PowerSeries.substAlgHom_X ha, hφa]
    have hhas : PowerSeries.HasSubst ((φ.comp φ) X) := by
      rw [hfx]
      exact PowerSeries.HasSubst.X'
    rw [PowerSeries.algHom_eq_substAlgHom hhas]
    have hXid : PowerSeries.HasSubst ((AlgHom.id O O⟦X⟧) X) :=
      PowerSeries.HasSubst.X'
    rw [PowerSeries.algHom_eq_substAlgHom hXid]
    ext f
    rw [PowerSeries.coe_substAlgHom hhas, PowerSeries.coe_substAlgHom hXid]
    exact congrArg (fun b ↦ PowerSeries.coeff _ (PowerSeries.subst b f)) hfx
  AlgEquiv.ofAlgHom φ φ hff hff

@[simp]
theorem iotaPowerSeriesEquiv_one_add_X (O : Type*) [CommRing O] :
    iotaPowerSeriesEquiv O (1 + X) =
      ((PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_one_add_X O)).unit⁻¹ : O⟦X⟧ˣ).val := by
  unfold iotaPowerSeriesEquiv
  erw [AlgEquiv.ofAlgHom_apply]
  rw [map_add, map_one, PowerSeries.substAlgHom_X]
  ring

@[simp]
theorem iotaPowerSeriesEquiv_symm (O : Type*) [CommRing O] :
    (iotaPowerSeriesEquiv O).symm = iotaPowerSeriesEquiv O :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `ι`-twisted `O⟦X⟧`-module `M^ι` (where `1 + X` acts as `(1 + X)⁻¹` on `M`). -/
structure IotaTwist (O : Type*) (M : Type*) where
  /-- Underlying element of `M`. -/
  val : M

@[ext]
theorem IotaTwist.ext {O M : Type*} {x y : IotaTwist O M} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem IotaTwist.val_injective {O M : Type*} :
    Function.Injective (IotaTwist.val (O := O) (M := M)) :=
  fun _ _ h ↦ IotaTwist.ext h

instance instAddCommGroupIotaTwist {O M : Type*} [AddCommGroup M] :
    AddCommGroup (IotaTwist O M) :=
  letI : Zero (IotaTwist O M) := ⟨⟨0⟩⟩
  letI : Add (IotaTwist O M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (IotaTwist O M) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (IotaTwist O M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (IotaTwist O M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (IotaTwist O M) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  IotaTwist.val_injective.addCommGroup IotaTwist.val rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleLambdaIotaTwist {O M : Type*} [CommRing O] [AddCommGroup M]
    [Module O⟦X⟧ M] : Module O⟦X⟧ (IotaTwist O M) where
  smul r x := ⟨(iotaPowerSeriesEquiv O r) • x.val⟩
  one_smul x := IotaTwist.ext (by
    change (iotaPowerSeriesEquiv O 1) • x.val = x.val
    rw [map_one, one_smul])
  mul_smul r s x := IotaTwist.ext (by
    change (iotaPowerSeriesEquiv O (r * s)) • x.val =
      (iotaPowerSeriesEquiv O r) • ((iotaPowerSeriesEquiv O s) • x.val)
    rw [map_mul, mul_smul])
  smul_zero _ := IotaTwist.ext (smul_zero _)
  smul_add _ _ _ := IotaTwist.ext (smul_add _ _ _)
  add_smul r s x := IotaTwist.ext (by
    change (iotaPowerSeriesEquiv O (r + s)) • x.val =
      (iotaPowerSeriesEquiv O r) • x.val + (iotaPowerSeriesEquiv O s) • x.val
    rw [map_add, add_smul])
  zero_smul x := IotaTwist.ext (by
    change (iotaPowerSeriesEquiv O 0) • x.val = (0 : M)
    rw [map_zero, zero_smul])

noncomputable instance instModuleBaseIotaTwist {O M : Type*} [CommRing O] [AddCommGroup M]
    [Module O⟦X⟧ M] : Module O (IotaTwist O M) :=
  Module.compHom _ (algebraMap O O⟦X⟧)

instance instIsScalarTowerIotaTwist {O M : Type*} [CommRing O] [AddCommGroup M]
    [Module O⟦X⟧ M] : IsScalarTower O O⟦X⟧ (IotaTwist O M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

theorem tate_hasEval {p : ℕ} [Fact p.Prime] (v : ℤ_[p]ˣ)
    (hv : (p : ℤ_[p]) ∣ (v : ℤ_[p]) - 1) :
    PowerSeries.HasEval (PowerSeries.C (v : ℤ_[p]) * (X : ℤ_[p]⟦X⟧) +
      PowerSeries.C ((v : ℤ_[p]) - 1)) := by
  have h1 : IsTopologicallyNilpotent (PowerSeries.C (v : ℤ_[p]) * (X : ℤ_[p]⟦X⟧)) :=
    PowerSeries.HasEval.X.mul_left _
  have h2p : IsTopologicallyNilpotent ((v : ℤ_[p]) - 1 : ℤ_[p]) :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr hv
  have h2 : IsTopologicallyNilpotent (PowerSeries.C ((v : ℤ_[p]) - 1)) :=
    h2p.map PowerSeries.WithPiTopology.continuous_C
  exact h1.add h2

private theorem algHom_eq_id_of_X {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p]⟦X⟧) (hX : f X = X) :
    f = AlgHom.id ℤ_[p] ℤ_[p]⟦X⟧ := by
  have hp : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.irreducible_p (p := p)).not_isUnit
  have hcomp : (TauCeti.Iwasawa.completedCoordinate hp).comp f =
      TauCeti.Iwasawa.completedCoordinate hp := by
    apply TauCeti.Iwasawa.completedCoordinate_unique hp
    rw [AlgHom.comp_apply, hX, TauCeti.Iwasawa.completedCoordinate_X]
  exact AlgHom.ext fun g ↦ TauCeti.Iwasawa.completedCoordinate_injective hp (AlgHom.congr_fun hcomp g)

/-- For `u ∈ ℤ_[p]ˣ` with `p ∣ u - 1`, `ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧` sending `1 + X ↦ u • (1 + X)`. -/
noncomputable def tatePowerSeriesEquiv {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) : ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  have hu_inv : (p : ℤ_[p]) ∣ (u⁻¹ : ℤ_[p]ˣ).val - 1 := by
    obtain ⟨k, hk⟩ := hu
    refine ⟨-(u⁻¹ : ℤ_[p]ˣ).val * k, ?_⟩
    have h2 : (u⁻¹ : ℤ_[p]ˣ).val - 1 = -(u⁻¹ : ℤ_[p]ˣ).val * ((u : ℤ_[p]) - 1) := by
      calc (u⁻¹ : ℤ_[p]ˣ).val - 1 = (u⁻¹ : ℤ_[p]ˣ).val * (1 - (u : ℤ_[p])) := by
            rw [mul_sub, mul_one, Units.inv_mul]
        _ = -(u⁻¹ : ℤ_[p]ˣ).val * ((u : ℤ_[p]) - 1) := by ring
    rw [h2, hk]; ring
  let ψu : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ := PowerSeries.aeval (tate_hasEval u hu)
  let ψu' : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ := PowerSeries.aeval (tate_hasEval u⁻¹ hu_inv)
  have hψu_X : ψu (1 + X) = PowerSeries.C (u : ℤ_[p]) * (1 + X) := by
    rw [map_add, map_one]
    change 1 + PowerSeries.aeval (tate_hasEval u hu) X = _
    rw [PowerSeries.aeval_X, map_sub, map_one, mul_add, mul_one]
    ring
  have hψu'_X : ψu' (1 + X) = PowerSeries.C (u⁻¹ : ℤ_[p]ˣ).val * (1 + X) := by
    rw [map_add, map_one]
    change 1 + PowerSeries.aeval (tate_hasEval u⁻¹ hu_inv) X = _
    rw [PowerSeries.aeval_X, map_sub, map_one, mul_add, mul_one]
    ring
  have hinv_u : (u⁻¹ : ℤ_[p]ˣ).val * (u : ℤ_[p]) = 1 := Units.inv_mul u
  have hu_inv' : (u : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ).val = 1 := Units.mul_inv u
  have hleft : ψu'.comp ψu = AlgHom.id ℤ_[p] _ := by
    apply algHom_eq_id_of_X
    have h1 : ψu' (ψu (1 + X)) = 1 + X := by
      rw [hψu_X, map_mul, ← PowerSeries.algebraMap_eq, AlgHom.commutes, hψu'_X,
        ← PowerSeries.algebraMap_eq, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    rw [map_add, map_one, map_add, map_one] at h1
    exact add_left_cancel h1
  have hright : ψu.comp ψu' = AlgHom.id ℤ_[p] _ := by
    apply algHom_eq_id_of_X
    have h1 : ψu (ψu' (1 + X)) = 1 + X := by
      rw [hψu'_X, map_mul, ← PowerSeries.algebraMap_eq, AlgHom.commutes, hψu_X,
        ← PowerSeries.algebraMap_eq, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    rw [map_add, map_one, map_add, map_one] at h1
    exact add_left_cancel h1
  AlgEquiv.ofAlgHom ψu ψu' hright hleft

@[simp]
theorem tatePowerSeriesEquiv_one_add_X {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) :
    tatePowerSeriesEquiv u hu (1 + X) = PowerSeries.C (u : ℤ_[p]) * (1 + X) := by
  change PowerSeries.aeval (tate_hasEval u hu) (1 + X) = _
  rw [map_add, map_one, PowerSeries.aeval_X, map_sub, map_one, mul_add, mul_one]
  ring

/-- Tate twist `M(u)` over `ℤ_[p]⟦X⟧` where `1 + X` acts as `u • (1 + X)` on `M`. -/
structure TateTwist {p : ℕ} [Fact p.Prime] (M : Type*) (u : ℤ_[p]ˣ) where
  /-- Underlying element of `M`. -/
  val : M

@[ext]
theorem TateTwist.ext {p : ℕ} [Fact p.Prime] {M : Type*} {u : ℤ_[p]ˣ}
    {x y : TateTwist M u} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem TateTwist.val_injective {p : ℕ} [Fact p.Prime] {M : Type*} {u : ℤ_[p]ˣ} :
    Function.Injective (TateTwist.val (p := p) (M := M) (u := u)) :=
  fun _ _ h ↦ TateTwist.ext h

instance instAddCommGroupTateTwist {p : ℕ} [Fact p.Prime] {M : Type*} {u : ℤ_[p]ˣ}
    [AddCommGroup M] : AddCommGroup (TateTwist M u) :=
  letI : Zero (TateTwist M u) := ⟨⟨0⟩⟩
  letI : Add (TateTwist M u) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (TateTwist M u) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (TateTwist M u) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (TateTwist M u) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (TateTwist M u) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  TateTwist.val_injective.addCommGroup TateTwist.val rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module ℤ_[p]⟦X⟧ (TateTwist M u)` when `(p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1`. -/
@[instance_reducible]
noncomputable def moduleLambdaTateTwist {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] (u : ℤ_[p]ˣ) (hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) :
    Module ℤ_[p]⟦X⟧ (TateTwist M u) where
  smul r x := ⟨(tatePowerSeriesEquiv u hu r) • x.val⟩
  one_smul x := TateTwist.ext (by
    change (tatePowerSeriesEquiv u hu 1) • x.val = x.val
    rw [map_one, one_smul])
  mul_smul r s x := TateTwist.ext (by
    change (tatePowerSeriesEquiv u hu (r * s)) • x.val =
      (tatePowerSeriesEquiv u hu r) • ((tatePowerSeriesEquiv u hu s) • x.val)
    rw [map_mul, mul_smul])
  smul_zero _ := TateTwist.ext (smul_zero _)
  smul_add _ _ _ := TateTwist.ext (smul_add _ _ _)
  add_smul r s x := TateTwist.ext (by
    change (tatePowerSeriesEquiv u hu (r + s)) • x.val =
      (tatePowerSeriesEquiv u hu r) • x.val + (tatePowerSeriesEquiv u hu s) • x.val
    rw [map_add, add_smul])
  zero_smul x := TateTwist.ext (by
    change (tatePowerSeriesEquiv u hu 0) • x.val = (0 : M)
    rw [map_zero, zero_smul])

/-- For `p = 2`, every unit `u : ℤ_[2]ˣ` automatically satisfies `(2 : ℤ_[2]) ∣ u - 1`. -/
theorem two_dvd_sub_one_of_unit (u : ℤ_[2]ˣ) : (2 : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 := by
  rw [← Nat.cast_ofNat (n := 2) (R := ℤ_[2]), ← pow_one ((2 : ℕ) : ℤ_[2]),
    ← TauCeti.mem_unitsPrincipal_iff (p := 2) (f := 1),
    TauCeti.mem_unitsPrincipal_one_iff_residue]
  have h1 : IsLocalRing.residue ℤ_[2] (u : ℤ_[2]) ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]
    exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit
  have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[2]) = 2 := PadicInt.card_residueField 2
  let : Fintype (IsLocalRing.ResidueField ℤ_[2]) := Fintype.ofFinite _
  have hpcard : Fintype.card (IsLocalRing.ResidueField ℤ_[2]) = 2 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hpow := FiniteField.pow_card_sub_one_eq_one (IsLocalRing.residue ℤ_[2] (u : ℤ_[2])) h1
  simpa [hpcard] using hpow

noncomputable instance instModuleLambdaTateTwistTwo {M : Type*} [AddCommGroup M]
    [Module ℤ_[2]⟦X⟧ M] (u : ℤ_[2]ˣ) : Module ℤ_[2]⟦X⟧ (TateTwist M u) :=
  moduleLambdaTateTwist u (two_dvd_sub_one_of_unit u)

noncomputable instance instModuleBaseTateTwistTwo {M : Type*} [AddCommGroup M]
    [Module ℤ_[2]⟦X⟧ M] (u : ℤ_[2]ˣ) : Module ℤ_[2] (TateTwist M u) :=
  Module.compHom _ (algebraMap ℤ_[2] ℤ_[2]⟦X⟧)

instance instIsScalarTowerTateTwistTwo {M : Type*} [AddCommGroup M] [Module ℤ_[2]⟦X⟧ M]
    (u : ℤ_[2]ˣ) : IsScalarTower ℤ_[2] ℤ_[2]⟦X⟧ (TateTwist M u) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Coinvariants of `TateTwist M u` at `X` (`M(u) / X M(u)`) are `ℤ_[2]`-isomorphic to
`M / (X - (u⁻¹ - 1)) M`. -/
noncomputable def quotSMulTopXTateTwistEquiv {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    [Module ℤ_[2]⟦X⟧ M] [IsScalarTower ℤ_[2] ℤ_[2]⟦X⟧ M] (u : ℤ_[2]ˣ) :
    QuotSMulTop (X : ℤ_[2]⟦X⟧) (TateTwist M u) ≃ₗ[ℤ_[2]]
      QuotSMulTop ((Polynomial.X - Polynomial.C ((u⁻¹ : ℤ_[2]ˣ).val - 1) : ℤ_[2][X]) : ℤ_[2]⟦X⟧) M :=
  let a : ℤ_[2]⟦X⟧ := ((Polynomial.X - Polynomial.C ((u⁻¹ : ℤ_[2]ˣ).val - 1) : ℤ_[2][X]) : ℤ_[2]⟦X⟧)
  have huinv : (u : ℤ_[2]) * (u⁻¹ : ℤ_[2]ˣ).val = 1 := Units.mul_inv u
  have hXeq : tatePowerSeriesEquiv u (two_dvd_sub_one_of_unit u) (X : ℤ_[2]⟦X⟧) =
      PowerSeries.C (u : ℤ_[2]) * a := by
    have h1 := tatePowerSeriesEquiv_one_add_X u (two_dvd_sub_one_of_unit u)
    rw [map_add, map_one] at h1
    have h2 : tatePowerSeriesEquiv u (two_dvd_sub_one_of_unit u) (X : ℤ_[2]⟦X⟧) =
        PowerSeries.C (u : ℤ_[2]) * (1 + X) - 1 := eq_sub_of_add_eq' h1
    rw [h2]
    dsimp [a]
    rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_sub,
      mul_sub, mul_add, mul_one, mul_sub, ← map_mul PowerSeries.C, map_one, mul_one,
      show (u : ℤ_[2]) * (u⁻¹ : ℤ_[2]ˣ).val = 1 from huinv, map_one]
    ring
  let eM : TateTwist M u ≃ₗ[ℤ_[2]] M :=
    { toFun := TateTwist.val
      invFun := fun m ↦ ⟨m⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        change ((tatePowerSeriesEquiv u _ (algebraMap ℤ_[2] ℤ_[2]⟦X⟧ r)) • m.val) = r • m.val
        rw [AlgEquiv.commutes, _root_.algebraMap_smul ℤ_[2]⟦X⟧ r m.val] }
  have himg : Submodule.map (eM : TateTwist M u →ₗ[ℤ_[2]] M)
      (((X : ℤ_[2]⟦X⟧) • (⊤ : Submodule ℤ_[2]⟦X⟧ (TateTwist M u))).restrictScalars ℤ_[2]) =
      ((a • (⊤ : Submodule ℤ_[2]⟦X⟧ M)).restrictScalars ℤ_[2]) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      rintro ⟨m⟩ hm
      change m ∈ a • (⊤ : Submodule ℤ_[2]⟦X⟧ M)
      obtain ⟨⟨n⟩, -, hn⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hm
      have hn' : (tatePowerSeriesEquiv u (two_dvd_sub_one_of_unit u) X) • n = m :=
        congrArg TateTwist.val hn
      rw [← hn', hXeq, mul_smul]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨(PowerSeries.C (u : ℤ_[2])) • n, Submodule.mem_top, smul_comm _ _ _⟩
    · intro x hx
      change x ∈ a • (⊤ : Submodule ℤ_[2]⟦X⟧ M) at hx
      obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      rw [Submodule.mem_map]
      let w : TateTwist M u := ⟨(PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val) • m⟩
      refine ⟨(X : ℤ_[2]⟦X⟧) • w, ?_, ?_⟩
      · exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨w, Submodule.mem_top, rfl⟩
      · change (tatePowerSeriesEquiv u _ X) • ((PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val) • m) = a • m
        rw [hXeq, mul_smul, smul_comm a, ← mul_smul, ← map_mul PowerSeries.C, huinv, map_one,
          one_smul]
  Submodule.Quotient.equiv
    (((X : ℤ_[2]⟦X⟧) • (⊤ : Submodule ℤ_[2]⟦X⟧ (TateTwist M u))).restrictScalars ℤ_[2])
    ((a • (⊤ : Submodule ℤ_[2]⟦X⟧ M)).restrictScalars ℤ_[2]) eM himg

/-- Kummer–Iwasawa power-series involution `ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧` sending
`1 + X ↦ u • (1 + X)⁻¹`. -/
noncomputable def kummerPowerSeriesEquiv {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) : ℤ_[p]⟦X⟧ ≃ₐ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  (tatePowerSeriesEquiv u hu).trans (iotaPowerSeriesEquiv ℤ_[p])

@[simp]
theorem kummerPowerSeriesEquiv_one_add_X {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ)
    (hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) :
    kummerPowerSeriesEquiv u hu (1 + X) =
      PowerSeries.C (u : ℤ_[p]) * (iotaPowerSeriesEquiv ℤ_[p] (1 + X)) := by
  rw [kummerPowerSeriesEquiv, AlgEquiv.trans_apply, tatePowerSeriesEquiv_one_add_X, map_mul,
    ← PowerSeries.algebraMap_eq, AlgEquiv.commutes (iotaPowerSeriesEquiv ℤ_[p]) (u : ℤ_[p]),
    PowerSeries.algebraMap_eq]

/-- Kummer twist `M^•(u)` over `ℤ_[p]⟦X⟧` where `1 + X` acts as `u • (1 + X)⁻¹`. -/
structure KummerTwist {p : ℕ} [Fact p.Prime] (M : Type*) (u : ℤ_[p]ˣ) where
  /-- Underlying element of `M`. -/
  val : M

@[ext]
theorem KummerTwist.ext {p : ℕ} [Fact p.Prime] {M : Type*} {u : ℤ_[p]ˣ}
    {x y : KummerTwist M u} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem KummerTwist.val_injective {p : ℕ} [Fact p.Prime] {M : Type*} {u : ℤ_[p]ˣ} :
    Function.Injective (KummerTwist.val (p := p) (M := M) (u := u)) :=
  fun _ _ h ↦ KummerTwist.ext h

instance instAddCommGroupKummerTwist {p : ℕ} [Fact p.Prime] {M : Type*} {u : ℤ_[p]ˣ}
    [AddCommGroup M] : AddCommGroup (KummerTwist M u) :=
  letI : Zero (KummerTwist M u) := ⟨⟨0⟩⟩
  letI : Add (KummerTwist M u) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (KummerTwist M u) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (KummerTwist M u) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (KummerTwist M u) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (KummerTwist M u) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  KummerTwist.val_injective.addCommGroup KummerTwist.val rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module ℤ_[p]⟦X⟧ (KummerTwist M u)` when `(p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1`. -/
@[instance_reducible]
noncomputable def moduleLambdaKummerTwist {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] (u : ℤ_[p]ˣ) (hu : (p : ℤ_[p]) ∣ (u : ℤ_[p]) - 1) :
    Module ℤ_[p]⟦X⟧ (KummerTwist M u) where
  smul r x := ⟨(kummerPowerSeriesEquiv u hu r) • x.val⟩
  one_smul x := KummerTwist.ext (by
    change (kummerPowerSeriesEquiv u hu 1) • x.val = x.val
    rw [map_one, one_smul])
  mul_smul r s x := KummerTwist.ext (by
    change (kummerPowerSeriesEquiv u hu (r * s)) • x.val =
      (kummerPowerSeriesEquiv u hu r) • ((kummerPowerSeriesEquiv u hu s) • x.val)
    rw [map_mul, mul_smul])
  smul_zero _ := KummerTwist.ext (smul_zero _)
  smul_add _ _ _ := KummerTwist.ext (smul_add _ _ _)
  add_smul r s x := KummerTwist.ext (by
    change (kummerPowerSeriesEquiv u hu (r + s)) • x.val =
      (kummerPowerSeriesEquiv u hu r) • x.val + (kummerPowerSeriesEquiv u hu s) • x.val
    rw [map_add, add_smul])
  zero_smul x := KummerTwist.ext (by
    change (kummerPowerSeriesEquiv u hu 0) • x.val = (0 : M)
    rw [map_zero, zero_smul])

noncomputable instance instModuleLambdaKummerTwistTwo {M : Type*} [AddCommGroup M]
    [Module ℤ_[2]⟦X⟧ M] (u : ℤ_[2]ˣ) : Module ℤ_[2]⟦X⟧ (KummerTwist M u) :=
  moduleLambdaKummerTwist u (two_dvd_sub_one_of_unit u)

noncomputable instance instModuleBaseKummerTwistTwo {M : Type*} [AddCommGroup M]
    [Module ℤ_[2]⟦X⟧ M] (u : ℤ_[2]ˣ) : Module ℤ_[2] (KummerTwist M u) :=
  Module.compHom _ (algebraMap ℤ_[2] ℤ_[2]⟦X⟧)

instance instIsScalarTowerKummerTwistTwo {M : Type*} [AddCommGroup M] [Module ℤ_[2]⟦X⟧ M]
    (u : ℤ_[2]ˣ) : IsScalarTower ℤ_[2] ℤ_[2]⟦X⟧ (KummerTwist M u) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

theorem charIdeal_iotaTwist {O M : Type*} [CommRing O] [AddCommGroup M] [Module O⟦X⟧ M] :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ (IotaTwist O M) =
      (TauCeti.Iwasawa.charIdeal O⟦X⟧ M).comap (iotaPowerSeriesEquiv O).toRingHom := by
  let σ : O⟦X⟧ ≃+* O⟦X⟧ := (iotaPowerSeriesEquiv O).toRingEquiv
  have : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  have : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.symm _ _
  let e : IotaTwist O M ≃ₛₗ[σ.toRingHom] M :=
    { toFun := IotaTwist.val
      invFun := fun m ↦ ⟨m⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearEquiv.charIdeal_eq_comap e

theorem charIdeal_kummerTwistTwo {M : Type*} [AddCommGroup M] [Module ℤ_[2]⟦X⟧ M] (u : ℤ_[2]ˣ) :
    TauCeti.Iwasawa.charIdeal ℤ_[2]⟦X⟧ (KummerTwist M u) =
      (TauCeti.Iwasawa.charIdeal ℤ_[2]⟦X⟧ M).comap
        (kummerPowerSeriesEquiv u (two_dvd_sub_one_of_unit u)).toRingHom := by
  let σ : ℤ_[2]⟦X⟧ ≃+* ℤ_[2]⟦X⟧ :=
    (kummerPowerSeriesEquiv u (two_dvd_sub_one_of_unit u)).toRingEquiv
  have : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  have : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.symm _ _
  let e : KummerTwist M u ≃ₛₗ[σ.toRingHom] M :=
    { toFun := KummerTwist.val
      invFun := fun m ↦ ⟨m⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact LinearEquiv.charIdeal_eq_comap e

/-- Evaluation of `(charPoly (KummerTwist M u)).eval (u^{-e} - 1)` vs `(charPoly M).eval (u^{e+1} - 1)`
over `ℤ_[2]` when `muInvariant ℤ_[2] M = 0` and `muInvariant ℤ_[2] (KummerTwist M u) = 0`. -/
theorem exists_unit_mul_eval_charPoly_kummerTwistTwo {M : Type*} [AddCommGroup M]
    [Module ℤ_[2]⟦X⟧ M] (u : ℤ_[2]ˣ) (e : ℕ)
    (hM_tor : Module.IsTorsion ℤ_[2]⟦X⟧ M) (hMK_tor : Module.IsTorsion ℤ_[2]⟦X⟧ (KummerTwist M u))
    (hmu : TauCeti.Iwasawa.muInvariant ℤ_[2] M = 0)
    (hmuK : TauCeti.Iwasawa.muInvariant ℤ_[2] (KummerTwist M u) = 0) :
    ∃ v : ℤ_[2]ˣ,
      (TauCeti.Iwasawa.charPoly ℤ_[2] (KummerTwist M u)).eval (((u⁻¹ : ℤ_[2]ˣ).val ^ e : ℤ_[2]) - 1) =
        (v : ℤ_[2]) * (TauCeti.Iwasawa.charPoly ℤ_[2] M).eval (((u : ℤ_[2]) ^ (e + 1) : ℤ_[2]) - 1) := by
  let hu := two_dvd_sub_one_of_unit u
  let σ : ℤ_[2]⟦X⟧ ≃ₐ[ℤ_[2]] ℤ_[2]⟦X⟧ := kummerPowerSeriesEquiv u hu
  have hcharM : TauCeti.Iwasawa.charIdeal ℤ_[2]⟦X⟧ M =
      Ideal.span {(TauCeti.Iwasawa.charPoly ℤ_[2] M : ℤ_[2]⟦X⟧)} := by
    simpa [hmu] using TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly
      (PadicInt.irreducible_p (p := 2)) hM_tor
  have hcharK : TauCeti.Iwasawa.charIdeal ℤ_[2]⟦X⟧ (KummerTwist M u) =
      Ideal.span {(TauCeti.Iwasawa.charPoly ℤ_[2] (KummerTwist M u) : ℤ_[2]⟦X⟧)} := by
    simpa [hmuK] using TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly
      (PadicInt.irreducible_p (p := 2)) hMK_tor
  let u1X := (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_one_add_X ℤ_[2])).unit
  have hι : iotaPowerSeriesEquiv ℤ_[2] (1 + X) = (u1X⁻¹ : ℤ_[2]⟦X⟧ˣ).val :=
    iotaPowerSeriesEquiv_one_add_X ℤ_[2]
  have hmul : (1 + X : ℤ_[2]⟦X⟧) * iotaPowerSeriesEquiv ℤ_[2] (1 + X) = 1 := by
    rw [hι]
    change (u1X : ℤ_[2]⟦X⟧) * (u1X⁻¹ : ℤ_[2]⟦X⟧ˣ).val = 1
    exact Units.mul_inv u1X
  have hσ2 : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id ℤ_[2] ℤ_[2]⟦X⟧ := by
    apply algHom_eq_id_of_X
    have h1 : σ (σ (1 + X)) = 1 + X := by
      have h1X : σ (1 + X) = PowerSeries.C (u : ℤ_[2]) * (iotaPowerSeriesEquiv ℤ_[2] (1 + X)) :=
        kummerPowerSeriesEquiv_one_add_X u hu
      have htate_mul :
          tatePowerSeriesEquiv u hu (1 + X) *
            tatePowerSeriesEquiv u hu (iotaPowerSeriesEquiv ℤ_[2] (1 + X)) = 1 := by
        rw [← map_mul, hmul, map_one]
      have htate_iota :
          tatePowerSeriesEquiv u hu (iotaPowerSeriesEquiv ℤ_[2] (1 + X)) =
            PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val * iotaPowerSeriesEquiv ℤ_[2] (1 + X) := by
        have htate_ne : tatePowerSeriesEquiv u hu (1 + X) ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at htate_mul
          exact zero_ne_one htate_mul
        have hcalc : tatePowerSeriesEquiv u hu (1 + X) *
            (PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val * iotaPowerSeriesEquiv ℤ_[2] (1 + X)) = 1 := by
          rw [tatePowerSeriesEquiv_one_add_X u hu]
          calc (PowerSeries.C (u : ℤ_[2]) * (1 + X)) *
                (PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val * iotaPowerSeriesEquiv ℤ_[2] (1 + X))
              = (PowerSeries.C (u : ℤ_[2]) * PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val) *
                  ((1 + X) * iotaPowerSeriesEquiv ℤ_[2] (1 + X)) := by ring
            _ = 1 * 1 := by
                rw [← map_mul, Units.mul_inv, map_one, hmul]
            _ = 1 := one_mul 1
        exact mul_left_cancel₀ htate_ne (htate_mul.trans hcalc.symm)
      have hσι : σ (iotaPowerSeriesEquiv ℤ_[2] (1 + X)) =
          PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val * (1 + X) := by
        change iotaPowerSeriesEquiv ℤ_[2]
            (tatePowerSeriesEquiv u hu (iotaPowerSeriesEquiv ℤ_[2] (1 + X))) = _
        rw [htate_iota, map_mul, ← PowerSeries.algebraMap_eq, AlgEquiv.commutes,
          PowerSeries.algebraMap_eq]
        congr 1
        exact (iotaPowerSeriesEquiv ℤ_[2]).apply_symm_apply (1 + X)
      calc σ (σ (1 + X))
          = σ (PowerSeries.C (u : ℤ_[2]) * iotaPowerSeriesEquiv ℤ_[2] (1 + X)) := by rw [h1X]
        _ = PowerSeries.C (u : ℤ_[2]) * σ (iotaPowerSeriesEquiv ℤ_[2] (1 + X)) := by
            rw [map_mul, ← PowerSeries.algebraMap_eq, AlgEquiv.commutes, PowerSeries.algebraMap_eq]
        _ = (PowerSeries.C (u : ℤ_[2]) * PowerSeries.C (u⁻¹ : ℤ_[2]ˣ).val) * (1 + X) := by
            rw [hσι]; ring
        _ = 1 + X := by
            rw [← map_mul, Units.mul_inv, map_one, one_mul]
    rw [map_add, map_one, map_add, map_one] at h1
    exact add_left_cancel h1
  have hσ_symm : ∀ g : ℤ_[2]⟦X⟧, σ.symm g = σ g := fun g ↦ by
    calc σ.symm g = σ.symm (σ (σ g)) := by rw [show σ (σ g) = g from AlgHom.congr_fun hσ2 g]
      _ = σ g := σ.symm_apply_apply (σ g)
  let f_K : ℤ_[2][X] := TauCeti.Iwasawa.charPoly ℤ_[2] (KummerTwist M u)
  let f_M : ℤ_[2][X] := TauCeti.Iwasawa.charPoly ℤ_[2] M
  have hspan : Ideal.span {(f_K : ℤ_[2]⟦X⟧)} = Ideal.span {σ (f_M : ℤ_[2]⟦X⟧)} := by
    rw [← hcharK, charIdeal_kummerTwistTwo, hcharM]
    have hcomap : (Ideal.span {(f_M : ℤ_[2]⟦X⟧)}).comap σ.toRingEquiv.toRingHom =
        (Ideal.span {(f_M : ℤ_[2]⟦X⟧)}).map σ.toRingEquiv.symm.toRingHom := by
      erw [Ideal.comap_symm σ.toRingEquiv.symm]
      rfl
    rw [show (kummerPowerSeriesEquiv u hu).toRingHom = σ.toRingEquiv.toRingHom from rfl,
      hcomap, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x}) (hσ_symm (f_M : ℤ_[2]⟦X⟧))
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hfk_eq : (f_K : ℤ_[2]⟦X⟧) = ((w⁻¹ : ℤ_[2]⟦X⟧ˣ) : ℤ_[2]⟦X⟧) * σ (f_M : ℤ_[2]⟦X⟧) := by
    rw [← hw, mul_comm (f_K : ℤ_[2]⟦X⟧) _, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  let a : ℤ_[2] := ((u⁻¹ : ℤ_[2]ˣ).val ^ e : ℤ_[2]) - 1
  have ha_dvd : (2 : ℤ_[2]) ∣ a :=
    (two_dvd_sub_one_of_unit (u⁻¹ : ℤ_[2]ˣ)).trans (by
      simpa [a] using sub_dvd_pow_sub_pow (u⁻¹ : ℤ_[2]ˣ).val 1 e)
  have ha : PowerSeries.HasEval a :=
    TauCeti.Huber.PadicInt.isTopologicallyNilpotent_iff_dvd.mpr ha_dvd
  let eva : ℤ_[2]⟦X⟧ →ₐ[ℤ_[2]] ℤ_[2] := PowerSeries.aeval ha
  have heva_K : eva (f_K : ℤ_[2]⟦X⟧) = f_K.eval a := by
    rw [PowerSeries.algHom_coe_eq_aeval, PowerSeries.aeval_X, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id]
  have heva_ι : eva (iotaPowerSeriesEquiv ℤ_[2] (1 + X)) = (u : ℤ_[2]) ^ e := by
    have h1a : eva (1 + X) = (u⁻¹ : ℤ_[2]ˣ).val ^ e := by
      rw [map_add, map_one, PowerSeries.aeval_X]
      simp [a]
    have heva_mul : (u⁻¹ : ℤ_[2]ˣ).val ^ e * eva (iotaPowerSeriesEquiv ℤ_[2] (1 + X)) = 1 := by
      rw [← h1a, ← map_mul, hmul, map_one]
    have hpow_ne : ((u⁻¹ : ℤ_[2]ˣ).val ^ e : ℤ_[2]) ≠ 0 := by
      rw [← Units.val_pow_eq_pow_val]
      exact ((u⁻¹ : ℤ_[2]ˣ) ^ e).ne_zero
    apply mul_left_cancel₀ hpow_ne
    rw [heva_mul, ← mul_pow, Units.inv_mul, one_pow]
  have heva_σX : eva (σ X) = (u : ℤ_[2]) ^ (e + 1) - 1 := by
    have h1 : 1 + eva (σ X) = (u : ℤ_[2]) ^ (e + 1) := by
      calc 1 + eva (σ X) = eva (σ (1 + X)) := by rw [map_add, map_one, map_add, map_one]
        _ = eva (PowerSeries.C (u : ℤ_[2]) * iotaPowerSeriesEquiv ℤ_[2] (1 + X)) := by
            rw [kummerPowerSeriesEquiv_one_add_X u hu]
        _ = (u : ℤ_[2]) * (u : ℤ_[2]) ^ e := by
            rw [map_mul, ← PowerSeries.algebraMap_eq, AlgHom.commutes, heva_ι]; rfl
        _ = (u : ℤ_[2]) ^ (e + 1) := by rw [pow_succ']
    exact eq_sub_of_add_eq' h1
  have heva_M : eva (σ (f_M : ℤ_[2]⟦X⟧)) = f_M.eval ((u : ℤ_[2]) ^ (e + 1) - 1) := by
    change (eva.comp σ.toAlgHom) (f_M : ℤ_[2]⟦X⟧) = _
    rw [PowerSeries.algHom_coe_eq_aeval, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, heva_σX,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  refine ⟨Units.map eva.toRingHom.toMonoidHom w⁻¹, ?_⟩
  rw [← heva_K, hfk_eq, map_mul, heva_M]
  rfl

end Twists

end ClassGroupIwasawa

/-! #### Part 3c: Direct-Limit Duals, Restricted Ramification, Base-Changed Iwasawa Algebras, and `LeopoldtAt` -/

section DirectLimitDual

open scoped nonZeroDivisors

/-- Transition map on `p`-power class groups `Additive (CycClassPPower K p m) →+
Additive (CycClassPPower K p n)` for `m ≤ n`. -/
noncomputable def cycClassExt (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) :
    Additive (CycClassPPower K p m) →+ Additive (CycClassPPower K p n) :=
  letI := cycLevelAlgebra (K := K) (p := p) hmn
  letI : FaithfulSMul (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n))
      (cycLevel K p m) (cycLevel K p n)
  MonoidHom.toAdditive <|
    ((ClassGroup.extendedHom (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n))).comp
      (cycClassPPowerSubgroup K p m).subtype).codRestrict
      (cycClassPPowerSubgroup K p n) fun x ↦ by
        obtain ⟨k, hk⟩ := x.property
        exact ⟨k, by
          rw [← map_pow]
          change ClassGroup.extendedHom _ _ (x.1 ^ p ^ k) = 1
          rw [hk, map_one]⟩

@[simp]
theorem cycClassExt_toMul (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {m n : ℕ} (hmn : m ≤ n) (x : Additive (CycClassPPower K p m)) :
    letI := cycLevelAlgebra (K := K) (p := p) hmn
    letI : FaithfulSMul (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) :=
      FaithfulSMul.of_field_isFractionRing _ _ (cycLevel K p m) (cycLevel K p n)
    ((cycClassExt K p hmn x).toMul : ClassGroup (𝓞 (cycLevel K p n))) =
      ClassGroup.extendedHom (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) x.toMul.1 :=
  rfl

private noncomputable def classGroupExtOfAlgebra (A B : Type) [Field A] [NumberField A] [Field B]
    [NumberField B] [Algebra A B] : ClassGroup (𝓞 A) →* ClassGroup (𝓞 B) :=
  letI : FaithfulSMul (𝓞 A) (𝓞 B) := FaithfulSMul.of_field_isFractionRing (𝓞 A) (𝓞 B) A B
  ClassGroup.extendedHom (𝓞 A) (𝓞 B)

private theorem classGroupExtOfAlgebra_self (A : Type) [Field A] [NumberField A]
    (x : ClassGroup (𝓞 A)) : @classGroupExtOfAlgebra A A _ _ _ _ (Algebra.id A) x = x := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  change ClassGroup.extendedHom (𝓞 A) (𝓞 A) (ClassGroup.mk0 I) = ClassGroup.mk0 I
  rw [ClassGroup.extendedHom_mk0]
  congr 1; ext : 1
  have hid : algebraMap (𝓞 A) (𝓞 A) = RingHom.id _ :=
    RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext rfl
  change Ideal.map (algebraMap (𝓞 A) (𝓞 A)) I.1 = I.1
  rw [hid, Ideal.map_id]

theorem cycClassExt_self (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (x : Additive (CycClassPPower K p n)) :
    cycClassExt K p (le_refl n) x = x := by
  apply Additive.toMul.injective
  ext : 1
  have halg : cycLevelAlgebra (K := K) (p := p) (le_refl n) = Algebra.id (cycLevel K p n) :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  let _ := cycLevelAlgebra (K := K) (p := p) (le_refl n)
  rw [cycClassExt_toMul]
  change @classGroupExtOfAlgebra (cycLevel K p n) (cycLevel K p n) _ _ _ _
    (cycLevelAlgebra (K := K) (p := p) (le_refl n)) x.toMul.1 = x.toMul.1
  have h := congrArg (fun inst : Algebra (cycLevel K p n) (cycLevel K p n) ↦
    @classGroupExtOfAlgebra (cycLevel K p n) (cycLevel K p n) _ _ _ _ inst x.toMul.1) halg
  exact h.trans (classGroupExtOfAlgebra_self (cycLevel K p n) x.toMul.1)

theorem cycClassExt_comp (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    {m n r : ℕ} (hmn : m ≤ n) (hnr : n ≤ r) (x : Additive (CycClassPPower K p m)) :
    cycClassExt K p hnr (cycClassExt K p hmn x) = cycClassExt K p (hmn.trans hnr) x := by
  apply Additive.toMul.injective
  ext : 1
  let A_mn := cycLevelAlgebra (K := K) (p := p) hmn
  let A_nr := cycLevelAlgebra (K := K) (p := p) hnr
  let A_mr := cycLevelAlgebra (K := K) (p := p) (hmn.trans hnr)
  have : IsScalarTower (cycLevel K p m) (cycLevel K p n) (cycLevel K p r) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) (𝓞 (cycLevel K p r)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦
      NumberField.RingOfIntegers.ext (IsScalarTower.algebraMap_apply _ _ _ _)
  let : FaithfulSMul (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) :=
    FaithfulSMul.of_field_isFractionRing _ _ (cycLevel K p m) (cycLevel K p n)
  let : FaithfulSMul (𝓞 (cycLevel K p n)) (𝓞 (cycLevel K p r)) :=
    FaithfulSMul.of_field_isFractionRing _ _ (cycLevel K p n) (cycLevel K p r)
  let : FaithfulSMul (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p r)) :=
    FaithfulSMul.of_field_isFractionRing _ _ (cycLevel K p m) (cycLevel K p r)
  rw [cycClassExt_toMul, cycClassExt_toMul, cycClassExt_toMul]
  exact ClassGroup.extendedHom_comp_apply _ _ _ x.toMul.1

instance instDirectedSystemCycClassExt (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] :
    DirectedSystem (fun n ↦ Additive (CycClassPPower K p n)) (fun _ _ hmn ↦ cycClassExt K p hmn) where
  map_self _ _ := cycClassExt_self K p _ _
  map_map _ _ _ hij hjk _ := cycClassExt_comp K p hij hjk _

/-- Direct limit `A_{K_∞} = varinjlim_n Cl(𝓞 K_n)[p^∞]` along ideal extension. -/
abbrev cycClassDirectLimit (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :=
  AddCommGroup.DirectLimit (fun n : ℕ ↦ Additive (CycClassPPower K p n)) (fun _ _ hmn ↦ cycClassExt K p hmn)

/-- Multiplicative discrete copy of `A_{K_∞}` for Pontryagin duality. -/
abbrev cycClassDirectLimitGrp (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :=
  Multiplicative (cycClassDirectLimit K p)

instance instTopologicalSpaceCycClassDirectLimitGrp (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : TopologicalSpace (cycClassDirectLimitGrp K p) := ⊥

instance instDiscreteTopologyCycClassDirectLimitGrp (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : DiscreteTopology (cycClassDirectLimitGrp K p) := ⟨rfl⟩

instance instIsTopologicalGroupCycClassDirectLimitGrp (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : IsTopologicalGroup (cycClassDirectLimitGrp K p) where
  toContinuousMul := ⟨continuous_of_discreteTopology⟩
  toContinuousInv := ⟨continuous_of_discreteTopology⟩

theorem isPGroup_cycClassDirectLimitGrp (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : IsPGroup p (cycClassDirectLimitGrp K p) := by
  intro x
  induction hz : Multiplicative.toAdd x using AddCommGroup.DirectLimit.induction_on with
  | ih n y =>
    obtain ⟨m, hm⟩ := (y.toMul).property
    refine ⟨m, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_pow, hz, toAdd_one, ← map_nsmul]
    have hy0 : (p ^ m) • y = 0 := Additive.toMul.injective (by
      rw [toMul_nsmul, toMul_zero]
      exact Subtype.ext hm)
    rw [hy0, map_zero]

/-- Galois action of `cycZpGal K p` on `cycClassDirectLimit K p`. -/
noncomputable def cycZpGalSmulDirectLimit (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (γ : cycZpGal K p) :
    cycClassDirectLimit K p →+ cycClassDirectLimit K p :=
  AddCommGroup.DirectLimit.map
    (fun n ↦ (MonoidHom.toAdditive :
      (CycClassPPower K p n →* CycClassPPower K p n) ≃
        (Additive (CycClassPPower K p n) →+ Additive (CycClassPPower K p n)))
      { toFun := cycZpGalSmulLayer K p n γ
        map_one' := Subtype.ext (by rw [cycZpGalSmulLayer_val, OneMemClass.coe_one, map_one])
        map_mul' := fun x y ↦ Subtype.ext (by
          change (cycZpGalSmulLayer K p n γ (x * y)).1 =
            (cycZpGalSmulLayer K p n γ x * cycZpGalSmulLayer K p n γ y).1
          rw [cycZpGalSmulLayer_val, Subgroup.coe_mul, map_mul, Subgroup.coe_mul,
            cycZpGalSmulLayer_val, cycZpGalSmulLayer_val]) })
    fun m n hmn ↦ AddMonoidHom.ext fun x ↦ Additive.toMul.injective (Subtype.ext (by
      let := cycLevelAlgebra (K := K) (p := p) hmn
      let : FaithfulSMul (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) :=
        FaithfulSMul.of_field_isFractionRing _ _ (cycLevel K p m) (cycLevel K p n)
      obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective x.toMul.1
      change (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv
          (cycZpGalToLevel K p n γ).toRingEquiv))
          (ClassGroup.extendedHom (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) x.toMul.1) =
        ClassGroup.extendedHom (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n))
          (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv
            (cycZpGalToLevel K p m γ).toRingEquiv) x.toMul.1)
      rw [← hI, ClassGroup.extendedHom_mk0, ClassGroup.mulEquiv_mk0,
        ClassGroup.mulEquiv_mk0, ClassGroup.extendedHom_mk0]
      congr 1; apply Subtype.ext
      change Ideal.map _ (Ideal.map _ I.1) = Ideal.map _ (Ideal.map _ I.1)
      erw [Ideal.map_map, Ideal.map_map]
      congr 1
      refine RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext ?_
      simp only [RingHom.coe_comp, Function.comp_apply,
        NumberField.RingOfIntegers.mapRingHom_apply]
      apply Subtype.ext
      have halg : ∀ w : 𝓞 (cycLevel K p m),
          ((algebraMap (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) w : 𝓞 (cycLevel K p n)) :
            cycLevel K p n) = algebraMap (cycLevel K p m) (cycLevel K p n) (w : cycLevel K p m) :=
        fun _ ↦ rfl
      change ((cycZpGalToLevel K p n γ ((algebraMap (𝓞 (cycLevel K p m)) (𝓞 (cycLevel K p n)) z :
            𝓞 (cycLevel K p n)) : cycLevel K p n) : cycLevel K p n) : cycZpField K p) =
        ((algebraMap (cycLevel K p m) (cycLevel K p n)
          (cycZpGalToLevel K p m γ (z : cycLevel K p m)) : cycLevel K p n) : cycZpField K p)
      have hcoe : ∀ w : cycLevel K p m,
          ((algebraMap (cycLevel K p m) (cycLevel K p n) w : cycLevel K p n) : cycZpField K p) =
            (w : cycZpField K p) := fun _ ↦ rfl
      rw [halg, cycZpGalToLevel_apply, hcoe, hcoe, cycZpGalToLevel_apply] ))

theorem cycZpGalSmulDirectLimit_one (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (x : cycClassDirectLimit K p) :
    cycZpGalSmulDirectLimit K p 1 x = x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n y =>
    dsimp only [cycZpGalSmulDirectLimit]
    rw [AddCommGroup.DirectLimit.map_apply_of]
    have hy : cycZpGalSmulLayer K p n 1 y.toMul = y.toMul := by
      ext : 1
      obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective y.toMul.1
      have h1 : cycZpGalToLevel K p n 1 = 1 :=
        (AlgEquiv.restrictNormalHom (cycLevel K p n)).map_one
      rw [cycZpGalSmulLayer_val, h1, ← hI, ClassGroup.mulEquiv_mk0]
      congr 1; apply Subtype.ext
      refine Ideal.ext fun z ↦ ?_
      rw [Ideal.mem_map_iff_of_surjective _ (NumberField.RingOfIntegers.mapRingEquiv _).surjective]
      have hfix : ∀ w : 𝓞 (cycLevel K p n),
          (NumberField.RingOfIntegers.mapRingEquiv
            (1 : cycLevel K p n ≃ₐ[K] cycLevel K p n).toRingEquiv) w = w := fun w ↦
        NumberField.RingOfIntegers.ext rfl
      exact ⟨fun ⟨w, hw, hwx⟩ ↦ by simpa [← hwx, hfix w] using hw, fun hz ↦ ⟨z, hz, hfix z⟩⟩
    exact congrArg (AddCommGroup.DirectLimit.of _ _ n) (Additive.toMul.injective hy)

theorem cycZpGalSmulDirectLimit_mul (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (γ₁ γ₂ : cycZpGal K p) (x : cycClassDirectLimit K p) :
    cycZpGalSmulDirectLimit K p (γ₁ * γ₂) x =
      cycZpGalSmulDirectLimit K p γ₁ (cycZpGalSmulDirectLimit K p γ₂ x) := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih n y =>
    dsimp only [cycZpGalSmulDirectLimit]
    rw [AddCommGroup.DirectLimit.map_apply_of, AddCommGroup.DirectLimit.map_apply_of,
      AddCommGroup.DirectLimit.map_apply_of]
    congr 1
    apply Additive.toMul.injective
    apply Subtype.ext
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective y.toMul.1
    change (cycZpGalSmulLayer K p n (γ₁ * γ₂) y.toMul).1 =
      (cycZpGalSmulLayer K p n γ₁ (cycZpGalSmulLayer K p n γ₂ y.toMul)).1
    rw [cycZpGalSmulLayer_val, cycZpGalSmulLayer_val, cycZpGalSmulLayer_val, ← hI,
      ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1 =
      Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1)
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe]
    apply Subtype.ext
    change ((cycZpGalToLevel K p n (γ₁ * γ₂) z : cycLevel K p n) : cycZpField K p) =
      ((cycZpGalToLevel K p n γ₁ (cycZpGalToLevel K p n γ₂ z) : cycLevel K p n) : cycZpField K p)
    simp only [cycZpGalToLevel_apply, AlgEquiv.mul_apply]

/-- Pontryagin dual group `A_{K_∞}^∨ = Hom(A_{K_∞}, ℚ_p/ℤ_p)`. -/
abbrev classGroupDirectLimitDualGrp (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] :=
  PontryaginDual (cycClassDirectLimitGrp K p)

instance instTotallyDisconnectedSpaceClassGroupDirectLimitDualGrp (K : Type) [Field K]
    [NumberField K] (p : ℕ) [Fact p.Prime] :
    TotallyDisconnectedSpace (classGroupDirectLimitDualGrp K p) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, fun φ hφ ↦ ?_⟩
  apply PontryaginDual.ext
  intro a
  obtain ⟨m, hm⟩ := isPGroup_cycClassDirectLimitGrp K p a
  let T : Set Circle := {z : Circle | z ^ p ^ m = 1}
  have hfin : T.Finite := by
    have hp0 : (Polynomial.X ^ p ^ m - 1 : ℂ[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : ℂ[X] ↦ q.eval 0) h0
      have hm0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
      simp [zero_pow hm0] at hc
    refine ((Polynomial.X ^ p ^ m - 1 : ℂ[X]).roots.toFinset.preimage Subtype.val
      Subtype.val_injective.injOn).finite_toSet.subset fun z hz ↦ ?_
    have hz1 : (z : ℂ) ^ p ^ m = 1 := by
      have hz' : z ^ p ^ m = 1 := Set.mem_ofPred_eq.mp hz
      rw [← SubmonoidClass.coe_pow]
      exact congrArg Subtype.val hz'
    simp only [Finset.mem_coe, Finset.mem_preimage, Multiset.mem_toFinset,
      Polynomial.mem_roots hp0, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero, hz1]
  have : Finite T := hfin
  have : DiscreteTopology T := Finite.instDiscreteTopology
  let evT : classGroupDirectLimitDualGrp K p → T := fun ψ ↦
    ⟨ψ a, Set.mem_ofPred_eq.mpr (by rw [← map_pow, hm, map_one])⟩
  let coeD : classGroupDirectLimitDualGrp K p → (cycClassDirectLimitGrp K p → Circle) := fun φ ↦ φ
  have hind : Topology.IsInducing coeD := ContinuousMonoidHom.isClosedEmbedding_coe.isInducing
  have hevT : Continuous evT :=
    Continuous.subtype_mk ((continuous_apply a).comp hind.continuous) _
  have hsubsing :=
    ((isPreconnected_connectedComponent (x := (1 : classGroupDirectLimitDualGrp K p))).image
      evT hevT.continuousOn).subsingleton
  have hmem1 : (1 : classGroupDirectLimitDualGrp K p) ∈ connectedComponent 1 := mem_connectedComponent
  exact congrArg (fun t : T ↦ (t : Circle))
    (hsubsing ⟨φ, hφ, rfl⟩ ⟨1, hmem1, rfl⟩)

theorem isProP_classGroupDirectLimitDualGrp (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : TauCeti.IsProP p (classGroupDirectLimitDualGrp K p) := by
  classical
  rw [TauCeti.isProP_iff]
  intro U
  rw [isPGroup_iff_pow_pow_eq_one]
  let coeD : classGroupDirectLimitDualGrp K p → (cycClassDirectLimitGrp K p → Circle) := fun φ ↦ φ
  have hind : Topology.IsInducing coeD := ContinuousMonoidHom.isClosedEmbedding_coe.isInducing
  have hmemU : (U.toSubgroup : Set (classGroupDirectLimitDualGrp K p)) ∈ nhds (1 : _) :=
    U.toOpenSubgroup.isOpen.mem_nhds U.one_mem'
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hmemU
  obtain ⟨V, hV, hVU⟩ := hmemU
  change V ∈ nhds (coeD 1) at hV
  have h1eq : coeD 1 = (fun _ : cycClassDirectLimitGrp K p ↦ (1 : Circle)) := rfl
  rw [h1eq, nhds_pi, Filter.mem_pi] at hV
  obtain ⟨s, hsfin, t, ht, hst⟩ := hV
  let M : ℕ := hsfin.toFinset.sup fun a ↦ (isPGroup_cycClassDirectLimitGrp K p a).choose
  intro q
  refine ⟨M, ?_⟩
  induction q using QuotientGroup.induction_on with | H φ =>
  change (QuotientGroup.mk' U.toSubgroup φ) ^ p ^ M = 1
  rw [← map_pow (QuotientGroup.mk' U.toSubgroup) φ (p ^ M)]
  change QuotientGroup.mk (φ ^ p ^ M) = 1
  rw [QuotientGroup.eq_one_iff]
  apply hVU
  apply hst
  intro a ha
  have hM_le : (isPGroup_cycClassDirectLimitGrp K p a).choose ≤ M :=
    Finset.le_sup (f := fun b ↦ (isPGroup_cycClassDirectLimitGrp K p b).choose)
      (hsfin.mem_toFinset.mpr ha)
  obtain ⟨d, hd⟩ := Nat.le.dest hM_le
  have haM : a ^ p ^ M = 1 := by
    rw [← hd, pow_add, pow_mul, (isPGroup_cycClassDirectLimitGrp K p a).choose_spec, one_pow]
  have hval : coeD (φ ^ p ^ M) a = 1 := by
    calc coeD (φ ^ p ^ M) a = (φ ^ p ^ M) a := rfl
      _ = φ a ^ p ^ M := ContinuousMonoidHom.pow_apply φ (p ^ M) a
      _ = φ (a ^ p ^ M) := (map_pow φ a (p ^ M)).symm
      _ = φ 1 := by rw [haM]
      _ = 1 := map_one φ
  rw [hval]
  exact mem_of_mem_nhds (ht a)

/-- Multiplicative Galois action `(γ • φ) x = φ (γ⁻¹ • x)` on `A_{K_∞}^∨`. -/
noncomputable def cycZpGalDualHom (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (γ : cycZpGal K p) :
    cycClassDirectLimitGrp K p →ₜ* cycClassDirectLimitGrp K p :=
  { toFun := fun x ↦ Multiplicative.ofAdd (cycZpGalSmulDirectLimit K p γ⁻¹ x.toAdd)
    map_one' := Multiplicative.toAdd.injective (by simp only [toAdd_ofAdd, toAdd_one, map_zero])
    map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by
      simp only [toAdd_ofAdd, toAdd_mul, map_add])
    continuous_toFun := continuous_of_discreteTopology }

noncomputable instance instMulDistribMulActionDualGrp (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    MulDistribMulAction (cycZpGal K p) (classGroupDirectLimitDualGrp K p) where
  smul γ φ := φ.comp (cycZpGalDualHom K p γ)
  one_smul φ := PontryaginDual.ext fun x ↦ by
    change φ (cycZpGalDualHom K p 1 x) = φ x
    dsimp only [cycZpGalDualHom, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [inv_one, cycZpGalSmulDirectLimit_one]
    rfl
  mul_smul γ₁ γ₂ φ := PontryaginDual.ext fun x ↦ by
    change φ (cycZpGalDualHom K p (γ₁ * γ₂) x) =
      φ (cycZpGalDualHom K p γ₂ (cycZpGalDualHom K p γ₁ x))
    congr 1
    apply Multiplicative.toAdd.injective
    dsimp only [cycZpGalDualHom, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, mul_inv_rev, cycZpGalSmulDirectLimit_mul]
  smul_mul _ _ _ := PontryaginDual.ext fun _ ↦ rfl
  smul_one _ := PontryaginDual.ext fun _ ↦ rfl

instance instContinuousSMulDualGrp (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] :
    ContinuousSMul (cycZpGal K p) (classGroupDirectLimitDualGrp K p) where
  continuous_smul := by
    let coeD : classGroupDirectLimitDualGrp K p → (cycClassDirectLimitGrp K p → Circle) := fun φ ↦ φ
    have hind : Topology.IsInducing coeD := ContinuousMonoidHom.isClosedEmbedding_coe.isInducing
    rw [hind.continuous_iff, continuous_pi_iff]
    intro x
    induction hx : x.toAdd using AddCommGroup.DirectLimit.induction_on with
    | ih n y =>
      refine continuous_iff_continuousAt.mpr fun ⟨γ₀, φ₀⟩ ↦ ?_
      have hopenU : IsOpen ((fun γ : cycZpGal K p ↦ γ₀⁻¹ * γ) ⁻¹' (cycLevelSubgroup K p n)) :=
        (isOpen_cycLevelSubgroup K p n).preimage (continuous_const.mul continuous_id)
      have hconst : (fun p_pair : cycZpGal K p × classGroupDirectLimitDualGrp K p ↦
            p_pair.2 (cycZpGalDualHom K p γ₀ x)) =ᶠ[nhds (γ₀, φ₀)]
          fun p_pair ↦ coeD (p_pair.1 • p_pair.2) x := by
        refine Filter.mem_of_superset ((hopenU.prod isOpen_univ).mem_nhds ⟨by simp, trivial⟩) ?_
        rintro ⟨γ, φ⟩ ⟨hγ, -⟩
        have hsame : cycZpGalToLevel K p n γ⁻¹ = cycZpGalToLevel K p n γ₀⁻¹ := by
          have hm := cycZpGalToLevel_eq_one_of_mem K p n hγ
          have h1 : cycZpGalToLevel K p n (γ₀⁻¹ * γ) = 1 := hm
          calc cycZpGalToLevel K p n γ⁻¹
              = (cycZpGalToLevel K p n γ)⁻¹ := map_inv _ _
            _ = (cycZpGalToLevel K p n γ₀ * cycZpGalToLevel K p n (γ₀⁻¹ * γ))⁻¹ := by
                dsimp only [cycZpGalToLevel]
                rw [← map_mul, mul_inv_cancel_left]
            _ = (cycZpGalToLevel K p n γ₀)⁻¹ := by rw [h1, mul_one]
            _ = cycZpGalToLevel K p n γ₀⁻¹ := (map_inv _ _).symm
        have hx_eq : cycZpGalDualHom K p γ x = cycZpGalDualHom K p γ₀ x := by
          apply Multiplicative.toAdd.injective
          dsimp only [cycZpGalDualHom, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [toAdd_ofAdd, toAdd_ofAdd, hx]
          dsimp only [cycZpGalSmulDirectLimit]
          rw [AddCommGroup.DirectLimit.map_apply_of, AddCommGroup.DirectLimit.map_apply_of]
          congr 1
          apply Additive.toMul.injective
          apply Subtype.ext
          change (cycZpGalSmulLayer K p n γ⁻¹ y.toMul).1 =
            (cycZpGalSmulLayer K p n γ₀⁻¹ y.toMul).1
          simp only [cycZpGalSmulLayer_val, hsame]
        change φ (cycZpGalDualHom K p γ₀ x) = φ (cycZpGalDualHom K p γ x)
        rw [hx_eq]
      exact (((continuous_apply (cycZpGalDualHom K p γ₀ x)).comp
        hind.continuous).continuousAt.comp continuous_snd.continuousAt).congr
        hconst

/-- Canonical `ℤ_[p]⟦X⟧`-module `A_{K_∞}^∨ = Hom(varinjlim_n Cl(𝓞 K_n)[p^∞], ℚ_p/ℤ_p)`
with standard contragredient Iwasawa action `(1 + X) • φ = φ ∘ γ_K⁻¹`. -/
structure classGroupDirectLimitDual (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] where
  /-- Underlying Pontryagin dual element. -/
  val : Additive (classGroupDirectLimitDualGrp K p)

@[ext]
theorem classGroupDirectLimitDual.ext {K : Type} [Field K] [NumberField K] {p : ℕ}
    [Fact p.Prime] {x y : classGroupDirectLimitDual K p} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem classGroupDirectLimitDual.val_injective {K : Type} [Field K] [NumberField K] {p : ℕ}
    [Fact p.Prime] : Function.Injective (classGroupDirectLimitDual.val (K := K) (p := p)) :=
  fun _ _ h ↦ classGroupDirectLimitDual.ext h

instance instAddCommGroupClassGroupDirectLimitDual (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : AddCommGroup (classGroupDirectLimitDual K p) :=
  letI : Zero (classGroupDirectLimitDual K p) := ⟨⟨0⟩⟩
  letI : Add (classGroupDirectLimitDual K p) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (classGroupDirectLimitDual K p) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (classGroupDirectLimitDual K p) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (classGroupDirectLimitDual K p) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (classGroupDirectLimitDual K p) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  classGroupDirectLimitDual.val_injective.addCommGroup classGroupDirectLimitDual.val rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleLambdaClassGroupDirectLimitDual (K : Type) [Field K]
    [NumberField K] (p : ℕ) [Fact p.Prime] :
    Module ℤ_[p]⟦X⟧ (classGroupDirectLimitDual K p) :=
  letI := (isProP_classGroupDirectLimitDualGrp K p).completedGroupAlgebraModule (cycZpGal K p)
  letI : Module ℤ_[p]⟦X⟧ (Additive (classGroupDirectLimitDualGrp K p)) :=
    Module.compHom _ (cycPowerSeriesCoord K p).toAlgHom.toRingHom
  { smul := fun r x ↦ ⟨r • x.val⟩
    one_smul := fun _ ↦ classGroupDirectLimitDual.ext (one_smul _ _)
    mul_smul := fun _ _ _ ↦ classGroupDirectLimitDual.ext (mul_smul _ _ _)
    smul_zero := fun _ ↦ classGroupDirectLimitDual.ext (smul_zero _)
    smul_add := fun _ _ _ ↦ classGroupDirectLimitDual.ext (smul_add _ _ _)
    add_smul := fun _ _ _ ↦ classGroupDirectLimitDual.ext (add_smul _ _ _)
    zero_smul := fun _ ↦ classGroupDirectLimitDual.ext (zero_smul _ _) }

noncomputable instance instModulePadicIntClassGroupDirectLimitDual (K : Type) [Field K]
    [NumberField K] (p : ℕ) [Fact p.Prime] :
    Module ℤ_[p] (classGroupDirectLimitDual K p) :=
  Module.compHom _ (algebraMap ℤ_[p] ℤ_[p]⟦X⟧)

instance instIsScalarTowerClassGroupDirectLimitDual (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] :
    IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (classGroupDirectLimitDual K p) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end DirectLimitDual

section RestrictedRamificationModules

open IsDedekindDomain TauCeti.RestrictedRamification

/-- Finite set `S_p(K)` of finite primes of `𝓞 K` dividing `p`. -/
noncomputable def primesDividing (K : Type) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (Ideal.finite_factors (show Ideal.span {(p : 𝓞 K)} ≠ ⊥ by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact hp.out.ne_zero)).toFinset

@[simp]
theorem mem_primesDividing {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesDividing K p ↔ (p : 𝓞 K) ∈ v.asIdeal := by
  rw [primesDividing, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact Ideal.dvd_iff_le.trans (Ideal.span_singleton_le_iff_mem v.asIdeal)

/-- Finite set of finite primes of `𝓞 L` lying above `S ⊆ Spec(𝓞 K)`. -/
noncomputable def primesAboveFinset (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 L)) :=
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  (HeightOneSpectrum.primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).toFinset

@[simp]
theorem mem_primesAboveFinset {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {S : Finset (HeightOneSpectrum (𝓞 K))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ primesAboveFinset K L S ↔ w.under (𝓞 K) ∈ S := by
  let : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  rw [primesAboveFinset, Set.Finite.mem_toFinset]
  exact HeightOneSpectrum.mem_primesAbove_iff (𝓞 K) (𝓞 L) (S : Set _) w

theorem primesDividing_subset_primesAboveFinset {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {p : ℕ} [Fact p.Prime]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : primesDividing K p ⊆ S) :
    primesDividing L p ⊆ primesAboveFinset K L S := by
  intro w hw
  rw [mem_primesAboveFinset]
  apply hS
  rw [mem_primesDividing] at hw ⊢
  simpa using hw

/-- Maximal abelian extension Galois group `abGaloisGroupS K S := G_{K, S}^{ab}` for Deligne–Ribet. -/
abbrev abGaloisGroupS (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Type _ :=
  TopologicalAbelianization (galoisGroupS K (AlgebraicClosure K) (S : Set _))

instance instTotallyDisconnectedSpaceAbGaloisGroupS (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    TotallyDisconnectedSpace (abGaloisGroupS K S) :=
  letI : IsClosed ((commutator (galoisGroupS K (AlgebraicClosure K) (S : Set _))).topologicalClosure :
      Set (galoisGroupS K (AlgebraicClosure K) (S : Set _))) :=
    Subgroup.isClosed_topologicalClosure _
  TauCeti.QuotientGroup.instTotallyDisconnectedSpace

/-- For every `m`, the `p^m`-th cyclotomic intermediate field inside `AlgebraicClosure K`. -/
noncomputable def cycPowSubfield (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (p m : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K {ζ : Ω | ζ ^ p ^ m = 1}

theorem cycZpField_le_maxUnramifiedOutside (K : Type) [Field K] [NumberField K] (p : ℕ)
    [hp : Fact p.Prime] {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : primesDividing K p ⊆ S) :
    cycZpField K p ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _) := by
  have h1 : cycZpField K p ≤ IntermediateField.adjoin K {ζ : AlgebraicClosure K | ∃ m : ℕ, ζ ^ p ^ m = 1} :=
    cycZpField_le_adjoin_rootsOfUnity K p
  have h2 : IntermediateField.adjoin K {ζ : AlgebraicClosure K | ∃ m : ℕ, ζ ^ p ^ m = 1} ≤
      ⨆ m : ℕ, cycPowSubfield K (AlgebraicClosure K) p m := by
    rw [IntermediateField.adjoin_le_iff]
    rintro ζ ⟨m, hm⟩
    exact (le_iSup (fun m ↦ cycPowSubfield K (AlgebraicClosure K) p m) m)
      (IntermediateField.subset_adjoin K _ hm)
  have hle : ∀ m : ℕ, cycPowSubfield K (AlgebraicClosure K) p m ≤
      maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _) := by
    intro m
    let L := cycPowSubfield K (AlgebraicClosure K) p m
    have hm0 : p ^ m ≠ 0 := pow_ne_zero m hp.out.ne_zero
    obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) (p ^ m)
    have hL_eq : L = IntermediateField.adjoin K {ζ₀} := by
      refine le_antisymm ?_ ?_
      · change IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ p ^ m = 1} ≤
            IntermediateField.adjoin K {ζ₀}
        rw [IntermediateField.adjoin_le_iff]
        intro ζ hζ
        obtain ⟨i, -, rfl⟩ := hζ₀.eq_pow_of_pow_eq_one hζ
        exact pow_mem (IntermediateField.subset_adjoin K _ rfl) i
      · change IntermediateField.adjoin K {ζ₀} ≤
            IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ p ^ m = 1}
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact IntermediateField.subset_adjoin K _ hζ₀.pow_eq_one
    have hfin : FiniteDimensional K L := by
      rw [hL_eq]
      exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ₀)
    have hcyc : IsCyclotomicExtension {p ^ m} K L := by
      rw [IsCyclotomicExtension.iff_singleton (n := p ^ m) (A := K) (B := L)]
      have : NeZero (p ^ m) := ⟨hm0⟩
      let ζL : L := ⟨ζ₀, IntermediateField.subset_adjoin K _ hζ₀.pow_eq_one⟩
      have hζL : IsPrimitiveRoot ζL (p ^ m) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₀
      refine ⟨⟨ζL, hζL⟩, fun x ↦ ?_⟩
      change x ∈ Algebra.adjoin K {b : L | b ^ p ^ m = 1}
      have hx_alg : (x : AlgebraicClosure K) ∈ Algebra.adjoin K ({ζ₀} : Set (AlgebraicClosure K)) := by
        have hxL : (x : AlgebraicClosure K) ∈ IntermediateField.adjoin K ({ζ₀} : Set (AlgebraicClosure K)) :=
          hL_eq ▸ x.2
        rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
          (Algebra.IsAlgebraic.isAlgebraic ζ₀)]
      have hsub_map : Algebra.adjoin K ({ζ₀} : Set (AlgebraicClosure K)) =
          (Algebra.adjoin K ({ζL} : Set L)).map L.val := by
        rw [AlgHom.map_adjoin, Set.image_singleton]
        rfl
      rw [hsub_map, Subalgebra.mem_map] at hx_alg
      obtain ⟨y, hy, hyx⟩ := hx_alg
      obtain rfl : y = x := Subtype.ext hyx
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hζL.pow_eq_one) hy
    exact le_maxUnramifiedOutside (L := L) fun v hv ↦ fun Q hQp hQl ↦ by
      have hp_not : (p : 𝓞 K) ∉ v.asIdeal := fun hmem ↦ hv (hS (mem_primesDividing.mpr hmem))
      have hpm_not : ((p ^ m : ℕ) : 𝓞 K) ∉ v.asIdeal := by
        rw [Nat.cast_pow]
        exact fun hmem ↦ hp_not (Ideal.IsPrime.mem_of_pow_mem v.isPrime m hmem)
      exact IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem L (p ^ m) hpm_not Q
  exact (h1.trans h2).trans (iSup_le hle)

/-! ##### Galois group continuity and `maximalProPQuotient` action lifting -/

theorem continuous_monoidHom_of_nhds_one {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (f : G →* H) (hf1 : ContinuousAt f 1) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro g
  have hcomp : f = (fun y ↦ f g * y) ∘ f ∘ (fun x ↦ g⁻¹ * x) := by
    ext x
    simp [← map_mul]
  rw [hcomp]
  refine ContinuousAt.comp ?_ (ContinuousAt.comp ?_ (continuous_const_mul g⁻¹).continuousAt)
  · exact (continuous_const_mul (f g)).continuousAt
  · simpa using hf1

theorem continuous_autCongr_krull {k L₁ L₂ : Type*} [Field k] [Field L₁] [Field L₂]
    [Algebra k L₁] [Algebra k L₂] (e : L₁ ≃ₐ[k] L₂) :
    Continuous (AlgEquiv.autCongr e : Gal(L₁ / k) →* Gal(L₂ / k)) := by
  refine continuous_monoidHom_of_nhds_one _ ?_
  rw [ContinuousAt, map_one, Filter.tendsto_iff_comap]
  intro s hs
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
  rw [krullTopology_mem_nhds_one_iff] at ht
  obtain ⟨E, hEfin, hEs⟩ := ht
  let E' : IntermediateField k L₁ := E.map e.symm.toAlgHom
  have hE'fin : FiniteDimensional k E' :=
    (E.equivMapOfInjective e.symm.toAlgHom e.symm.injective).toLinearEquiv.finiteDimensional
  exact Filter.mem_of_superset
    (krullTopology_mem_nhds_one_iff k L₁ _ |>.mpr ⟨E', hE'fin, Set.Subset.rfl⟩)
    fun σ hσ ↦ hts (hEs <| by
      rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hx' : e.symm x ∈ E' := ⟨x, hx, rfl⟩
      have hfix : σ (e.symm x) = e.symm x :=
        (IntermediateField.mem_fixingSubgroup_iff E' σ).mp hσ (e.symm x) hx'
      change e (σ (e.symm x)) = x
      rw [hfix, e.apply_symm_apply])

/-- Maximal totally real (`∞`-unramified) extension inside `Ω` unramified outside `S`. -/
noncomputable def maxTotallyRealUnramifiedOutside (K Ω : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field Ω] [Algebra K Ω]
    (S : Set (HeightOneSpectrum (𝓞 K))) : IntermediateField K Ω :=
  ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
    (_ : NumberField.IsTotallyReal L) (_ : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal), L

theorem le_maxTotallyRealUnramifiedOutside {K Ω : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field Ω] [Algebra K Ω]
    {S : Set (HeightOneSpectrum (𝓞 K))} {L : IntermediateField K Ω}
    [FiniteDimensional K L] [hTR : NumberField.IsTotallyReal L]
    (hL : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    L ≤ maxTotallyRealUnramifiedOutside K Ω S :=
  le_iSup₂_of_le L ‹_› (le_iSup₂_of_le hTR hL le_rfl)

theorem maxTotallyRealUnramifiedOutside_le {K Ω : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field Ω] [Algebra K Ω]
    {S : Set (HeightOneSpectrum (𝓞 K))} {M : IntermediateField K Ω}
    (h : ∀ L : IntermediateField K Ω, FiniteDimensional K L → NumberField.IsTotallyReal L →
      (∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) → L ≤ M) :
    maxTotallyRealUnramifiedOutside K Ω S ≤ M :=
  iSup₂_le fun L hL ↦ iSup₂_le (h L hL)

instance isGalois_maxTotallyRealUnramifiedOutside (K Ω : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Field Ω] [Algebra K Ω] [Normal K Ω]
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsGalois K (maxTotallyRealUnramifiedOutside K Ω S) := by
  have : Normal K (maxTotallyRealUnramifiedOutside K Ω S) := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun σ ↦ ?_
    simp only [maxTotallyRealUnramifiedOutside, IntermediateField.map_iSup, iSup_le_iff]
    intro L _ hTR hL
    have : FiniteDimensional K (L.map (σ : Ω →ₐ[K] Ω)) :=
      (L.equivMap (σ : Ω →ₐ[K] Ω)).toLinearEquiv.finiteDimensional
    have : NumberField.IsTotallyReal (L.map (σ : Ω →ₐ[K] Ω)) :=
      NumberField.IsTotallyReal.ofRingEquiv (L.equivMap (σ : Ω →ₐ[K] Ω)).toRingEquiv
    exact le_maxTotallyRealUnramifiedOutside fun v hv ↦
      ((NumberField.RingOfIntegers.mapAlgEquiv (L.equivMap (σ : Ω →ₐ[K] Ω))).isUnramifiedIn_iff
        v.asIdeal).mp (hL v hv)
  exact IsGalois.mk

theorem isTotallyReal_maxTotallyRealUnramifiedOutside (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (S : Set (HeightOneSpectrum (𝓞 K))) :
    NumberField.IsTotallyReal (maxTotallyRealUnramifiedOutside K (AlgebraicClosure K) S) := by
  let Ω := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ K Ω
  have hbot : (⊥ : IntermediateField K Ω).toSubfield ≤ NumberField.maximalRealSubfield Ω := by
    have : NumberField.IsTotallyReal (⊥ : IntermediateField K Ω) :=
      NumberField.IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv K Ω).symm.toRingEquiv
    exact NumberField.IsTotallyReal.le_maximalRealSubfield _
  let M : IntermediateField K Ω :=
    { NumberField.maximalRealSubfield Ω with
      algebraMap_mem' := fun r ↦ hbot (IntermediateField.algebraMap_mem ⊥ r) }
  have hle : maxTotallyRealUnramifiedOutside K Ω S ≤ M := by
    refine maxTotallyRealUnramifiedOutside_le fun L _ hTR _ ↦ ?_
    intro x hx
    exact NumberField.IsTotallyReal.le_maximalRealSubfield L.toSubfield hx
  have hsub : (maxTotallyRealUnramifiedOutside K Ω S).toSubfield ≤
      NumberField.maximalRealSubfield Ω := fun x hx ↦ hle hx
  have htr : NumberField.IsTotallyReal (maxTotallyRealUnramifiedOutside K Ω S).toSubfield :=
    NumberField.isTotallyReal_iff_le_maximalRealSubfield.mpr hsub
  let e : (maxTotallyRealUnramifiedOutside K Ω S).toSubfield ≃+*
      maxTotallyRealUnramifiedOutside K Ω S :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact NumberField.IsTotallyReal.ofRingEquiv e

theorem cycZpField_le_maxTotallyRealUnramifiedOutside (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [hp : Fact p.Prime]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : primesDividing K p ⊆ S) :
    cycZpField K p ≤ maxTotallyRealUnramifiedOutside K (AlgebraicClosure K) (S : Set _) := by
  let M : IntermediateField K (cycZpField K p) := ⨆ n : ℕ, cycLevel K p n
  have hM_top : M = ⊤ := by
    let H : Subgroup (cycZpGal K p) := M.fixingSubgroup
    have hH_bot : H = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro γ hγ
      apply cycZpToUnits_injective K p
      rw [map_one]
      apply Units.ext
      rw [Units.val_one, ← sub_eq_zero]
      by_contra hne
      have hfin : IsDiscreteValuationRing.addVal ℤ_[p]
          ((cycZpToUnits K p γ : ℤ_[p]) - 1) ≠ ⊤ :=
        fun ht ↦ hne (IsDiscreteValuationRing.addVal_eq_top_iff.mp ht)
      let n := (IsDiscreteValuationRing.addVal ℤ_[p]
          ((cycZpToUnits K p γ : ℤ_[p]) - 1)).toNat + 1
      have hle : cycLevel K p n ≤ M := le_iSup (fun n ↦ cycLevel K p n) n
      have hγn : γ ∈ (cycLevel K p n).fixingSubgroup :=
        IntermediateField.fixingSubgroup_antitone hle hγ
      have hfix : (cycLevel K p n).fixingSubgroup = cycLevelSubgroup K p n := by
        let C : ClosedSubgroup (cycZpGal K p) :=
          ⟨cycLevelSubgroup K p n, isClosed_cycLevelSubgroup K p n⟩
        exact InfiniteGalois.fixingSubgroup_fixedField C
      rw [hfix] at hγn
      have hdvd := TauCeti.mem_unitsPrincipal_iff.mp hγn
      have hirr : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
      have hval := IsDiscreteValuationRing.addVal_le_iff_dvd.mpr hdvd
      rw [hirr.addVal_pow] at hval
      have h1 : cycK0 K p + n ≤
          (IsDiscreteValuationRing.addVal ℤ_[p] ((cycZpToUnits K p γ : ℤ_[p]) - 1)).toNat := by
        rw [← ENat.natCast_toNat hfin] at hval
        exact_mod_cast hval
      omega
    have hfix := InfiniteGalois.fixedField_fixingSubgroup M
    change IntermediateField.fixedField H = M at hfix
    rw [hH_bot, IntermediateField.fixedField_bot] at hfix
    exact hfix.symm
  have hcyc_le : ∀ n : ℕ, (cycLevel K p n).map (cycZpField K p).val ≤
      maxTotallyRealUnramifiedOutside K (AlgebraicClosure K) (S : Set _) := by
    intro n
    let L := (cycLevel K p n).map (cycZpField K p).val
    let e : cycLevel K p n ≃ₐ[K] L :=
      (cycLevel K p n).equivMapOfInjective _ Subtype.val_injective
    have : FiniteDimensional K L := e.toLinearEquiv.finiteDimensional
    have : NumberField.IsTotallyReal L := by
      have := isTotallyReal_cycLevel K p n
      exact NumberField.IsTotallyReal.ofRingEquiv e.toRingEquiv
    have hL_le_cyc : L ≤ cycZpField K p := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hL_le_max : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _) :=
      hL_le_cyc.trans (cycZpField_le_maxUnramifiedOutside K p hS)
    have hL_unr := le_maxUnramifiedOutside_iff.mp hL_le_max
    exact le_maxTotallyRealUnramifiedOutside hL_unr
  intro x hx
  have hxM : (⟨x, hx⟩ : cycZpField K p) ∈ M := by rw [hM_top]; trivial
  have hx_sup : x ∈ M.map (cycZpField K p).val := ⟨⟨x, hx⟩, hxM, rfl⟩
  have hmap_le : M.map (cycZpField K p).val ≤
      ⨆ n : ℕ, (cycLevel K p n).map (cycZpField K p).val := by
    simp only [M, IntermediateField.map_iSup, iSup_le_iff]
    exact fun n ↦ le_iSup (fun n ↦ (cycLevel K p n).map (cycZpField K p).val) n
  exact iSup_le hcyc_le (hmap_le hx_sup)

/-- Maximal totally real (`∞`-unramified) extension `K_{S ∪ S_p}^+` inside `AlgebraicClosure K`
unramified outside `S ∪ S_p`. -/
noncomputable abbrev ramifiedKS (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : IntermediateField K (AlgebraicClosure K) :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 K))
  maxTotallyRealUnramifiedOutside K (AlgebraicClosure K)
    ((S ∪ primesDividing K p : Finset _) : Set _)

theorem isTotallyReal_ramifiedKS (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    NumberField.IsTotallyReal (ramifiedKS K p S) :=
  isTotallyReal_maxTotallyRealUnramifiedOutside K _

theorem ramifiedKS_not_exists_sq_eq_neg_one (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (z : ramifiedKS K p S) : z ^ 2 ≠ -1 := by
  intro hz
  have : NumberField.IsTotallyReal (ramifiedKS K p S) := isTotallyReal_ramifiedKS K p S
  have : Algebra.IsAlgebraic ℚ (ramifiedKS K p S) := Algebra.IsAlgebraic.trans ℚ K _
  let φ : ramifiedKS K p S →+* ℂ := (IsAlgClosed.lift : ramifiedKS K p S →ₐ[ℚ] ℂ).toRingHom
  have hreal : NumberField.ComplexEmbedding.IsReal φ :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φ
  have hconj : star (φ z) = φ z :=
    RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hreal) z
  have him : (φ z).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have hsq : (φ z) ^ 2 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hre : ((φ z) ^ 2).re = (φ z).re ^ 2 - (φ z).im ^ 2 := by simp [sq]
  have himg : ((φ z) ^ 2).re = -1 := by rw [hsq]; simp
  rw [him] at hre
  nlinarith [sq_nonneg (φ z).re]

/-- `cycZpField K p` viewed inside `ramifiedKS K p S`. -/
noncomputable def cycZpInRamified (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : IntermediateField K (ramifiedKS K p S) :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 K))
  (cycZpField K p).restrict
    (cycZpField_le_maxTotallyRealUnramifiedOutside K p Finset.subset_union_right)

/-- `K`-algebra equivalence between `cycZpInRamified K p S` and `cycZpField K p`. -/
noncomputable def cycZpInRamifiedEquiv (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    cycZpInRamified K p S ≃ₐ[K] cycZpField K p :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 K))
  (IntermediateField.restrictAlgEquiv
    (cycZpField_le_maxTotallyRealUnramifiedOutside K p Finset.subset_union_right)).symm

instance isGalois_cycZpInRamified (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : IsGalois K (cycZpInRamified K p S) :=
  haveI : Normal K (cycZpInRamified K p S) := Normal.of_algEquiv (cycZpInRamifiedEquiv K p S).symm
  IsGalois.mk

/-- Normal subgroup `Gal(K_{S ∪ S_p}^+ / K_∞)` inside `Gal(K_{S ∪ S_p}^+ / K)`. -/
noncomputable def ramifiedCycSubgroup (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup Gal(ramifiedKS K p S / K) :=
  (cycZpInRamified K p S).fixingSubgroup

instance isClosed_ramifiedCycSubgroup (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosed (ramifiedCycSubgroup K p S : Set Gal(ramifiedKS K p S / K)) :=
  InfiniteGalois.fixingSubgroup_isClosed (cycZpInRamified K p S)

instance normal_ramifiedCycSubgroup (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : (ramifiedCycSubgroup K p S).Normal :=
  (InfiniteGalois.normal_iff_isGalois (L := cycZpInRamified K p S)).mpr inferInstance

/-- Continuous restriction surjection `Gal(K_{S ∪ S_p}^+ / K) →* cycZpGal K p`. -/
noncomputable def ramifiedResToCyc (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Gal(ramifiedKS K p S / K) →* cycZpGal K p :=
  (AlgEquiv.autCongr (cycZpInRamifiedEquiv K p S)).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom (cycZpInRamified K p S))

theorem ker_ramifiedResToCyc (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (ramifiedResToCyc K p S).ker = ramifiedCycSubgroup K p S := by
  ext σ
  change (AlgEquiv.autCongr (cycZpInRamifiedEquiv K p S)
      (AlgEquiv.restrictNormalHom (cycZpInRamified K p S) σ)) = 1 ↔
    σ ∈ (cycZpInRamified K p S).fixingSubgroup
  rw [MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]

theorem ramifiedResToCyc_surjective (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (ramifiedResToCyc K p S) := by
  intro γ
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (ramifiedKS K p S)
    ((AlgEquiv.autCongr (cycZpInRamifiedEquiv K p S)).symm γ)
  refine ⟨σ, ?_⟩
  change AlgEquiv.autCongr (cycZpInRamifiedEquiv K p S)
    (AlgEquiv.restrictNormalHom (cycZpInRamified K p S) σ) = γ
  rw [hσ, MulEquiv.apply_symm_apply]

theorem continuous_ramifiedResToCyc (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Continuous (ramifiedResToCyc K p S) :=
  (continuous_autCongr_krull (cycZpInRamifiedEquiv K p S)).comp
    (InfiniteGalois.restrictNormalHom_continuous (cycZpInRamified K p S))

/-- Continuous isomorphism `Gal(K_{S ∪ S_p}^+ / K) ⧸ Gal(K_{S ∪ S_p}^+ / K_∞) ≃ₜ* cycZpGal K p`. -/
noncomputable def ramifiedQuotEquivCyc (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (Gal(ramifiedKS K p S / K) ⧸ ramifiedCycSubgroup K p S) ≃ₜ* cycZpGal K p :=
  let φ : (Gal(ramifiedKS K p S / K) ⧸ ramifiedCycSubgroup K p S) →* cycZpGal K p :=
    (QuotientGroup.kerLift (ramifiedResToCyc K p S)).comp
      (QuotientGroup.quotientMulEquivOfEq (ker_ramifiedResToCyc K p S).symm).toMonoidHom
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · exact (QuotientGroup.kerLift_injective _).comp (MulEquiv.injective _)
    · intro γ
      obtain ⟨σ, rfl⟩ := ramifiedResToCyc_surjective K p S γ
      exact ⟨QuotientGroup.mk σ, rfl⟩
  have hcont : Continuous φ := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact continuous_ramifiedResToCyc K p S
  (MulEquiv.ofBijective φ hbij).toContinuousMulEquiv fun _ ↦
    (hcont.homeoOfEquivCompactToT2 (f := (MulEquiv.ofBijective φ hbij).toEquiv)).isOpen_preimage

/-! Helper: lift `MulDistribMulAction Γ A` + `ContinuousSMul Γ A` along `maximalProPQuotient p A`. -/
section LiftMaximalProP

@[instance_reducible]
def maximalProPMulDistribMulAction {p : ℕ} {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MulDistribMulAction Γ A]
    [ContinuousConstSMul Γ A] :
    MulDistribMulAction Γ (TauCeti.maximalProPQuotient p A) where
  smul γ := TauCeti.maximalProPQuotient.map (MulDistribMulAction.toMonoidHom A γ)
    (continuous_const_smul γ)
  one_smul x := QuotientGroup.induction_on x fun a ↦
    (TauCeti.maximalProPQuotient.map_mk (p := p) (MulDistribMulAction.toMonoidHom A (1 : Γ))
      (continuous_const_smul (1 : Γ)) a).trans
      (congrArg (TauCeti.maximalProPQuotient.mk p A) (one_smul Γ a))
  mul_smul γ₁ γ₂ x := QuotientGroup.induction_on x fun a ↦
    (TauCeti.maximalProPQuotient.map_mk (p := p) (MulDistribMulAction.toMonoidHom A (γ₁ * γ₂))
      (continuous_const_smul (γ₁ * γ₂)) a).trans <|
    (congrArg (TauCeti.maximalProPQuotient.mk p A) (mul_smul γ₁ γ₂ a)).trans <|
    (TauCeti.maximalProPQuotient.map_mk (p := p) (MulDistribMulAction.toMonoidHom A γ₁)
      (continuous_const_smul γ₁) _).symm.trans <|
      congrArg _ (TauCeti.maximalProPQuotient.map_mk (p := p) (MulDistribMulAction.toMonoidHom A γ₂)
        (continuous_const_smul γ₂) a).symm
  smul_mul γ x y := map_mul (TauCeti.maximalProPQuotient.map (MulDistribMulAction.toMonoidHom A γ)
    (continuous_const_smul γ)) x y
  smul_one γ := map_one (TauCeti.maximalProPQuotient.map (MulDistribMulAction.toMonoidHom A γ)
    (continuous_const_smul γ))

theorem maximalProP_continuousSMul {p : ℕ} {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [MulDistribMulAction Γ A]
    [ContinuousSMul Γ A] :
    letI := maximalProPMulDistribMulAction (p := p) (Γ := Γ) (A := A)
    ContinuousSMul Γ (TauCeti.maximalProPQuotient p A) := by
  let inst := maximalProPMulDistribMulAction (p := p) (Γ := Γ) (A := A)
  refine @ContinuousSMul.mk Γ (TauCeti.maximalProPQuotient p A) inst.toSMul _ _ ?_
  have hcomp : (fun p_pair : Γ × TauCeti.maximalProPQuotient p A ↦
        inst.smul p_pair.1 p_pair.2) ∘
      Prod.map id (QuotientGroup.mk : A → TauCeti.maximalProPQuotient p A) =
      TauCeti.maximalProPQuotient.mk p A ∘ fun p_pair : Γ × A ↦ p_pair.1 • p_pair.2 :=
    funext fun ⟨γ, a⟩ ↦ TauCeti.maximalProPQuotient.map_mk (p := p)
      (MulDistribMulAction.toMonoidHom A γ) (continuous_const_smul γ) a
  have hqm : Topology.IsQuotientMap
      (Prod.map (id : Γ → Γ) (QuotientGroup.mk : A → TauCeti.maximalProPQuotient p A)) :=
    (IsOpenQuotientMap.id.prodMap
      (QuotientGroup.isOpenQuotientMap_mk (G := A) (N := TauCeti.proPKernel p A))).isQuotientMap
  change Continuous (fun p_pair : Γ × TauCeti.maximalProPQuotient p A ↦ inst.smul p_pair.1 p_pair.2)
  rw [hqm.continuous_iff, hcomp]
  exact (TauCeti.maximalProPQuotient.continuous_mk p A).comp continuous_smul

end LiftMaximalProP

/-- Maximal abelian pro-`p` Galois group `𝔛_{K_∞, S}` unramified outside `S ∪ S_p` and `∞`. -/
abbrev ramifiedProPGalModGrp (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 K))) : Type _ :=
  TauCeti.maximalProPQuotient p (TopologicalAbelianization (ramifiedCycSubgroup K p S))

instance instCompactSpaceRamifiedProPGalModGrp (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CompactSpace (ramifiedProPGalModGrp K p S) :=
  haveI : CompactSpace (ramifiedCycSubgroup K p S) :=
    isCompact_iff_compactSpace.mp (isClosed_ramifiedCycSubgroup K p S).isCompact
  inferInstance

instance instTotallyDisconnectedSpaceRamifiedProPGalModGrp (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    TotallyDisconnectedSpace (ramifiedProPGalModGrp K p S) :=
  haveI : CompactSpace (ramifiedCycSubgroup K p S) :=
    isCompact_iff_compactSpace.mp (isClosed_ramifiedCycSubgroup K p S).isCompact
  haveI : IsClosed ((commutator (ramifiedCycSubgroup K p S)).topologicalClosure :
      Set (ramifiedCycSubgroup K p S)) :=
    Subgroup.isClosed_topologicalClosure _
  haveI : TotallyDisconnectedSpace (TopologicalAbelianization (ramifiedCycSubgroup K p S)) :=
    TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  TauCeti.QuotientGroup.instTotallyDisconnectedSpace

instance instCommGroupRamifiedProPGalModGrp (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CommGroup (ramifiedProPGalModGrp K p S) :=
  QuotientGroup.Quotient.commGroup _

theorem isProP_ramifiedProPGalModGrp (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    TauCeti.IsProP p (ramifiedProPGalModGrp K p S) :=
  TauCeti.isProP_maximalProPQuotient

noncomputable instance instMulDistribMulActionCycRamifiedProPGalModGrp (K : Type) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (cycZpGal K p) (ramifiedProPGalModGrp K p S) :=
  letI := maximalProPMulDistribMulAction (p := p)
    (Γ := Gal(ramifiedKS K p S / K) ⧸ ramifiedCycSubgroup K p S)
    (A := TopologicalAbelianization (ramifiedCycSubgroup K p S))
  MulDistribMulAction.compHom (ramifiedProPGalModGrp K p S) (ramifiedQuotEquivCyc K p S).symm.toMonoidHom

instance instContinuousSMulCycRamifiedProPGalModGrp (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ContinuousSMul (cycZpGal K p) (ramifiedProPGalModGrp K p S) :=
  letI := maximalProPMulDistribMulAction (p := p)
    (Γ := Gal(ramifiedKS K p S / K) ⧸ ramifiedCycSubgroup K p S)
    (A := TopologicalAbelianization (ramifiedCycSubgroup K p S))
  ⟨(maximalProP_continuousSMul (p := p)
    (Γ := Gal(ramifiedKS K p S / K) ⧸ ramifiedCycSubgroup K p S)
    (A := TopologicalAbelianization (ramifiedCycSubgroup K p S))).continuous_smul.comp
    ((ramifiedQuotEquivCyc K p S).symm.continuous.prodMap continuous_id)⟩

/-- Canonical `ℤ_[p]⟦X⟧`-module `𝔛_{K_∞, S}`: Galois group of the maximal abelian pro-`p`
extension of `K_∞` unramified outside `S ∪ S_p` and `∞`. -/
structure ramifiedProPGalMod (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) where
  /-- Underlying group element of `𝔛_{K_∞, S}`. -/
  val : Additive (ramifiedProPGalModGrp K p S)

@[ext]
theorem ramifiedProPGalMod.ext {K : Type} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {p : ℕ} [Fact p.Prime]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {x y : ramifiedProPGalMod K p S}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem ramifiedProPGalMod.val_injective {K : Type} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {p : ℕ} [Fact p.Prime]
    {S : Finset (HeightOneSpectrum (𝓞 K))} :
    Function.Injective (ramifiedProPGalMod.val (K := K) (p := p) (S := S)) :=
  fun _ _ h ↦ ramifiedProPGalMod.ext h

instance instAddCommGroupRamifiedProPGalMod (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    AddCommGroup (ramifiedProPGalMod K p S) :=
  letI : Zero (ramifiedProPGalMod K p S) := ⟨⟨0⟩⟩
  letI : Add (ramifiedProPGalMod K p S) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (ramifiedProPGalMod K p S) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (ramifiedProPGalMod K p S) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (ramifiedProPGalMod K p S) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (ramifiedProPGalMod K p S) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  ramifiedProPGalMod.val_injective.addCommGroup ramifiedProPGalMod.val rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleLambdaRamifiedProPGalMod (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module ℤ_[p]⟦X⟧ (ramifiedProPGalMod K p S) :=
  letI := (isProP_ramifiedProPGalModGrp K p S).completedGroupAlgebraModule (cycZpGal K p)
  letI : Module ℤ_[p]⟦X⟧ (Additive (ramifiedProPGalModGrp K p S)) :=
    Module.compHom _ (cycPowerSeriesCoord K p).toAlgHom.toRingHom
  { smul := fun r x ↦ ⟨r • x.val⟩
    one_smul := fun _ ↦ ramifiedProPGalMod.ext (one_smul _ _)
    mul_smul := fun _ _ _ ↦ ramifiedProPGalMod.ext (mul_smul _ _ _)
    smul_zero := fun _ ↦ ramifiedProPGalMod.ext (smul_zero _)
    smul_add := fun _ _ _ ↦ ramifiedProPGalMod.ext (smul_add _ _ _)
    add_smul := fun _ _ _ ↦ ramifiedProPGalMod.ext (add_smul _ _ _)
    zero_smul := fun _ ↦ ramifiedProPGalMod.ext (zero_smul _ _) }

noncomputable instance instModulePadicIntRamifiedProPGalMod (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Module ℤ_[p] (ramifiedProPGalMod K p S) :=
  Module.compHom _ (algebraMap ℤ_[p] ℤ_[p]⟦X⟧)

instance instIsScalarTowerRamifiedProPGalMod (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (ramifiedProPGalMod K p S) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-! ##### Equivariant extensions (`K ∩ k_∞ = k`), `ramifiedProPGalModExt`, and `unramIwasawaModExtAction` -/

/-- Canonical embedding of `K` into `AlgebraicClosure k` via `IsAlgClosed.lift`. -/
noncomputable def liftToAlgClosure (k K : Type) [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] : IntermediateField k (AlgebraicClosure k) :=
  (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k).fieldRange

/-- Linearly disjoint from cyclotomic `ℤ_p`-tower condition `K ∩ k_∞ = k` (Atsuta / Wiles type `S`). -/
def AreDisjointCyc (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] : Prop :=
  Disjoint (liftToAlgClosure k K) (cycZpField k p)

noncomputable def liftToAlgClosureEquiv (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] : K ≃ₐ[k] liftToAlgClosure k K :=
  AlgEquiv.ofInjectiveField (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k)

instance isGalois_liftToAlgClosure (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsGalois k K] : IsGalois k (liftToAlgClosure k K) :=
  have : Normal k (liftToAlgClosure k K) := Normal.of_algEquiv (liftToAlgClosureEquiv k K)
  IsGalois.mk

/-- When `Disjoint L (cycZpField k p)` in `AlgebraicClosure k` with `L/k` finite Galois,
`L.fixingSubgroup ⊔ (cycZpField k p).fixingSubgroup = ⊤` in `Gal(AlgebraicClosure k / k)`. -/
theorem fixingSubgroup_sup_cycZp_eq_top {k : Type} [Field k] [NumberField k] (p : ℕ)
    [Fact p.Prime] (L : IntermediateField k (AlgebraicClosure k)) [IsGalois k L]
    (hdisj : Disjoint L (cycZpField k p)) :
    L.fixingSubgroup ⊔ (cycZpField k p).fixingSubgroup = ⊤ := by
  have h1 : IsClosed (L.fixingSubgroup : Set Gal(AlgebraicClosure k / k)) :=
    InfiniteGalois.fixingSubgroup_isClosed L
  have h2 : IsClosed ((cycZpField k p).fixingSubgroup : Set Gal(AlgebraicClosure k / k)) :=
    InfiniteGalois.fixingSubgroup_isClosed (cycZpField k p)
  have hnorm2 : (cycZpField k p).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (L := cycZpField k p)).mpr inferInstance
  have hcomp_sup : IsCompact ((L.fixingSubgroup ⊔ (cycZpField k p).fixingSubgroup :
      Subgroup Gal(AlgebraicClosure k / k)) : Set Gal(AlgebraicClosure k / k)) := by
    have hmul_set : ((L.fixingSubgroup ⊔ (cycZpField k p).fixingSubgroup :
        Subgroup Gal(AlgebraicClosure k / k)) : Set Gal(AlgebraicClosure k / k)) =
        (L.fixingSubgroup : Set Gal(AlgebraicClosure k / k)) *
          ((cycZpField k p).fixingSubgroup : Set Gal(AlgebraicClosure k / k)) :=
      Subgroup.mul_normal _ _
    rw [hmul_set]
    exact h1.isCompact.mul h2.isCompact
  have hclosed_sup : IsClosed ((L.fixingSubgroup ⊔ (cycZpField k p).fixingSubgroup :
      Subgroup Gal(AlgebraicClosure k / k)) : Set Gal(AlgebraicClosure k / k)) :=
    hcomp_sup.isClosed
  let Hsup : ClosedSubgroup Gal(AlgebraicClosure k / k) :=
    ⟨L.fixingSubgroup ⊔ (cycZpField k p).fixingSubgroup, hclosed_sup⟩
  have hfix_sup : IntermediateField.fixedField Hsup.toSubgroup = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxL : x ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      exact fun σ hσ ↦ hx σ ((le_sup_left : L.fixingSubgroup ≤ _) hσ)
    have hxC : x ∈ cycZpField k p := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (cycZpField k p),
        IntermediateField.mem_fixedField_iff]
      exact fun σ hσ ↦ hx σ ((le_sup_right : (cycZpField k p).fixingSubgroup ≤ _) hσ)
    exact disjoint_iff.mp hdisj ▸ ⟨hxL, hxC⟩
  have hH_eq := InfiniteGalois.fixingSubgroup_fixedField Hsup
  rw [hfix_sup, IntermediateField.fixingSubgroup_bot] at hH_eq
  exact hH_eq.symm

/-- Ambient totally real (`∞`-unramified) extension `M_all = maxTotallyRealUnramifiedOutside k
(AlgebraicClosure k) (S ∪ S_p ∪ ram(K/k))`. -/
noncomputable abbrev ramifiedExtKS (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) :
    IntermediateField k (AlgebraicClosure k) :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 k))
  maxTotallyRealUnramifiedOutside k (AlgebraicClosure k)
    ((S ∪ primesDividing k p ∪ TauCeti.NumberField.ramifiedSupport k K : Finset _) : Set _)

theorem liftToAlgClosure_le_ramifiedExtKS (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) :
    liftToAlgClosure k K ≤ ramifiedExtKS k K p S := by
  classical
  have : FiniteDimensional k (liftToAlgClosure k K) :=
    (liftToAlgClosureEquiv k K).toLinearEquiv.finiteDimensional
  have : NumberField.IsTotallyReal (liftToAlgClosure k K) :=
    NumberField.IsTotallyReal.ofRingEquiv (liftToAlgClosureEquiv k K).toRingEquiv
  refine le_maxTotallyRealUnramifiedOutside fun v hv ↦ ?_
  have hvK : v ∉ TauCeti.NumberField.ramifiedSupport k K :=
    fun hmem ↦ hv (Finset.mem_coe.mpr (Finset.mem_union_right _ hmem))
  have hunrK : Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal := fun Q' _ _ ↦
    TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v hvK Q'
  exact ((NumberField.RingOfIntegers.mapAlgEquiv (liftToAlgClosureEquiv k K)).isUnramifiedIn_iff
    v.asIdeal).mp hunrK

/-- Compositum `K · k_∞` inside `ramifiedExtKS k K p S`. -/
noncomputable def liftKInfInRamifiedExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) :
    IntermediateField k (ramifiedExtKS k K p S) :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 k))
  (liftToAlgClosure k K ⊔ cycZpField k p).restrict (sup_le
    (liftToAlgClosure_le_ramifiedExtKS k K p S)
    (cycZpField_le_maxTotallyRealUnramifiedOutside k p
      (Finset.subset_union_right.trans Finset.subset_union_left)))

/-- Compositum `K · k_∞` inside `AlgebraicClosure k`. -/
noncomputable abbrev liftKInf (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] (p : ℕ) [Fact p.Prime] :
    IntermediateField k (AlgebraicClosure k) :=
  liftToAlgClosure k K ⊔ cycZpField k p

instance isGalois_liftKInf (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime] : IsGalois k (liftKInf k K p) :=
  letI : Normal k (liftToAlgClosure k K) := IsGalois.to_normal
  letI : Normal k (cycZpField k p) := IsGalois.to_normal
  have : Normal k (liftKInf k K p) := inferInstance
  IsGalois.mk

noncomputable def liftKInfInRamifiedExtEquiv (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) :
    liftKInfInRamifiedExt k K p S ≃ₐ[k] liftKInf k K p :=
  letI := Classical.decEq (HeightOneSpectrum (𝓞 k))
  (IntermediateField.restrictAlgEquiv (sup_le
    (liftToAlgClosure_le_ramifiedExtKS k K p S)
    (cycZpField_le_maxTotallyRealUnramifiedOutside k p
      (Finset.subset_union_right.trans Finset.subset_union_left)))).symm

instance isGalois_liftKInfInRamifiedExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) : IsGalois k (liftKInfInRamifiedExt k K p S) :=
  have : Normal k (liftKInfInRamifiedExt k K p S) :=
    Normal.of_algEquiv (liftKInfInRamifiedExtEquiv k K p S).symm
  IsGalois.mk

/-- `Gal(K · k_∞ / k) ≃ₜ* (K ≃ₐ[k] K) × cycZpGal k p` when `K ∩ k_∞ = k`. -/
noncomputable def galLiftKInfEquivProd (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (hdisj : AreDisjointCyc k K p) :
    Gal(liftKInf k K p / k) ≃ₜ* (K ≃ₐ[k] K) × cycZpGal k p :=
  let LK : IntermediateField k (liftKInf k K p) := (liftToAlgClosure k K).restrict le_sup_left
  let CK : IntermediateField k (liftKInf k K p) := (cycZpField k p).restrict le_sup_right
  let eLK : LK ≃ₐ[k] liftToAlgClosure k K := (IntermediateField.restrictAlgEquiv le_sup_left).symm
  let eCK : CK ≃ₐ[k] cycZpField k p := (IntermediateField.restrictAlgEquiv le_sup_right).symm
  haveI : Normal k LK := Normal.of_algEquiv eLK.symm
  haveI : Normal k CK := Normal.of_algEquiv eCK.symm
  have : IsGalois k LK := IsGalois.mk
  have : IsGalois k CK := IsGalois.mk
  let toK : Gal(liftKInf k K p / k) →* (K ≃ₐ[k] K) :=
    (AlgEquiv.autCongr (liftToAlgClosureEquiv k K).symm).toMonoidHom.comp
      ((AlgEquiv.autCongr eLK).toMonoidHom.comp (AlgEquiv.restrictNormalHom LK))
  let toC : Gal(liftKInf k K p / k) →* cycZpGal k p :=
    (AlgEquiv.autCongr eCK).toMonoidHom.comp (AlgEquiv.restrictNormalHom CK)
  let Φ : Gal(liftKInf k K p / k) →* (K ≃ₐ[k] K) × cycZpGal k p := toK.prod toC
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro σ hσ
      rw [MonoidHom.mem_ker, Prod.ext_iff] at hσ
      have hσ1 : (AlgEquiv.autCongr (liftToAlgClosureEquiv k K).symm)
          ((AlgEquiv.autCongr eLK) (AlgEquiv.restrictNormalHom LK σ)) = 1 := hσ.1
      have hσL : AlgEquiv.restrictNormalHom LK σ = 1 :=
        (AlgEquiv.autCongr eLK).injective
          ((AlgEquiv.autCongr (liftToAlgClosureEquiv k K).symm).injective (by
            rw [map_one, map_one]; exact hσ1))
      have hσ2 : (AlgEquiv.autCongr eCK) (AlgEquiv.restrictNormalHom CK σ) = 1 := hσ.2
      have hσC : AlgEquiv.restrictNormalHom CK σ = 1 :=
        (AlgEquiv.autCongr eCK).injective (by rw [map_one]; exact hσ2)
      let fixSub : IntermediateField k (liftKInf k K p) :=
        { carrier := {x | σ x = x}
          mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢; rw [hx, hy]
          one_mem' := by simp
          add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
          zero_mem' := by simp
          algebraMap_mem' := fun r ↦ σ.commutes r
          inv_mem' := fun _ hx ↦ by simp only [Set.mem_ofPred_eq, map_inv₀] at hx ⊢; rw [hx] }
      have hsubL : LK ≤ fixSub := fun x hx ↦ by
        have hfix := DFunLike.congr_fun hσL ⟨x, hx⟩
        have hval := congrArg (fun y : LK ↦ (y : liftKInf k K p)) hfix
        exact (AlgEquiv.restrictNormal_commutes σ LK ⟨x, hx⟩).symm.trans hval
      have hsubC : CK ≤ fixSub := fun x hx ↦ by
        have hfix := DFunLike.congr_fun hσC ⟨x, hx⟩
        have hval := congrArg (fun y : CK ↦ (y : liftKInf k K p)) hfix
        exact (AlgEquiv.restrictNormal_commutes σ CK ⟨x, hx⟩).symm.trans hval
      have hmap_sup : liftKInf k K p ≤ fixSub.map (liftKInf k K p).val := by
        change liftToAlgClosure k K ⊔ cycZpField k p ≤ _
        refine sup_le ?_ ?_
        · intro y hy
          have hy' : (⟨y, (le_sup_left : liftToAlgClosure k K ≤ liftKInf k K p) hy⟩ :
              liftKInf k K p) ∈ LK := by
            change (⟨y, _⟩ : liftKInf k K p) ∈ (liftToAlgClosure k K).restrict le_sup_left
            rw [IntermediateField.mem_restrict]
            exact hy
          exact ⟨⟨y, (le_sup_left : liftToAlgClosure k K ≤ liftKInf k K p) hy⟩, hsubL hy', rfl⟩
        · intro y hy
          have hy' : (⟨y, (le_sup_right : cycZpField k p ≤ liftKInf k K p) hy⟩ :
              liftKInf k K p) ∈ CK := by
            change (⟨y, _⟩ : liftKInf k K p) ∈ (cycZpField k p).restrict le_sup_right
            rw [IntermediateField.mem_restrict]
            exact hy
          exact ⟨⟨y, (le_sup_right : cycZpField k p ≤ liftKInf k K p) hy⟩, hsubC hy', rfl⟩
      refine AlgEquiv.ext fun x ↦ ?_
      obtain ⟨y, hy_fix, hyx⟩ := hmap_sup x.2
      obtain rfl : y = x := Subtype.ext hyx
      exact hy_fix
    · rintro ⟨α, β⟩
      let α' : Gal(liftToAlgClosure k K / k) := AlgEquiv.autCongr (liftToAlgClosureEquiv k K) α
      obtain ⟨g₁, hg₁⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k) α'
      obtain ⟨g₂, hg₂⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k) β
      have hsup : (liftToAlgClosure k K).fixingSubgroup ⊔ (cycZpField k p).fixingSubgroup = ⊤ :=
        fixingSubgroup_sup_cycZp_eq_top p (liftToAlgClosure k K) hdisj
      have hmem : g₁⁻¹ * g₂ ∈
          ((liftToAlgClosure k K).fixingSubgroup : Set Gal(AlgebraicClosure k / k)) *
            ((cycZpField k p).fixingSubgroup : Set Gal(AlgebraicClosure k / k)) := by
        have hnorm2 : (cycZpField k p).fixingSubgroup.Normal :=
          (InfiniteGalois.normal_iff_isGalois (L := cycZpField k p)).mpr inferInstance
        rw [← Subgroup.mul_normal, hsup]
        trivial
      obtain ⟨h₁, hh₁, h₂, hh₂, hh⟩ := Set.mem_mul.mp hmem
      let g : Gal(AlgebraicClosure k / k) := g₁ * h₁
      have hg_alt : g = g₂ * h₂⁻¹ := by
        calc g = g₁ * h₁ := rfl
          _ = g₁ * ((g₁⁻¹ * g₂) * h₂⁻¹) := by rw [← hh, mul_inv_cancel_right]
          _ = g₂ * h₂⁻¹ := by simp [mul_assoc]
      have hh₁_one : AlgEquiv.restrictNormalHom (liftToAlgClosure k K) h₁ = 1 :=
        MonoidHom.mem_ker.mp (by rw [IntermediateField.restrictNormalHom_ker]; exact hh₁)
      have hh₂_one : AlgEquiv.restrictNormalHom (cycZpField k p) h₂⁻¹ = 1 :=
        MonoidHom.mem_ker.mp (by
          rw [IntermediateField.restrictNormalHom_ker]
          exact (cycZpField k p).fixingSubgroup.inv_mem hh₂)
      have hgL : AlgEquiv.restrictNormalHom (liftToAlgClosure k K) g = α' := by
        rw [map_mul, hg₁, hh₁_one, mul_one]
      have hgC : AlgEquiv.restrictNormalHom (cycZpField k p) g = β := by
        rw [hg_alt, map_mul, hg₂, hh₂_one, mul_one]
      refine ⟨AlgEquiv.restrictNormalHom (liftKInf k K p) g, Prod.ext ?_ ?_⟩
      · apply (AlgEquiv.autCongr (liftToAlgClosureEquiv k K)).injective
        change (AlgEquiv.autCongr (liftToAlgClosureEquiv k K))
          ((AlgEquiv.autCongr (liftToAlgClosureEquiv k K).symm)
            (AlgEquiv.autCongr eLK (AlgEquiv.restrictNormalHom LK
              (AlgEquiv.restrictNormalHom (liftKInf k K p) g)))) = α'
        rw [← AlgEquiv.autCongr_symm, MulEquiv.apply_symm_apply, ← hgL]
        refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
        have h_lhs : (((AlgEquiv.autCongr eLK) (AlgEquiv.restrictNormalHom LK
            (AlgEquiv.restrictNormalHom (liftKInf k K p) g)) x :
            liftToAlgClosure k K) : AlgebraicClosure k) =
            g ((x : liftToAlgClosure k K) : AlgebraicClosure k) := by
          have heLK_in : ∀ y : liftToAlgClosure k K,
              (((eLK.symm y : LK) : liftKInf k K p) : AlgebraicClosure k) =
                (y : AlgebraicClosure k) := fun _ ↦ rfl
          have heLK_out : ∀ w : LK, ((eLK w : liftToAlgClosure k K) : AlgebraicClosure k) =
              ((w : liftKInf k K p) : AlgebraicClosure k) := fun w ↦
            (heLK_in (eLK w)).symm.trans
              (congrArg (fun t : LK ↦ ((t : liftKInf k K p) : AlgebraicClosure k))
                (eLK.symm_apply_apply w))
          simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, heLK_out]
          have h1 : (((AlgEquiv.restrictNormalHom LK
              (AlgEquiv.restrictNormalHom (liftKInf k K p) g) (eLK.symm x) : LK) :
              liftKInf k K p) : AlgebraicClosure k) =
              ((AlgEquiv.restrictNormalHom (liftKInf k K p) g ((eLK.symm x : LK) :
                liftKInf k K p) : liftKInf k K p) : AlgebraicClosure k) :=
            congrArg Subtype.val (AlgEquiv.restrictNormal_commutes
              (AlgEquiv.restrictNormalHom (liftKInf k K p) g) LK (eLK.symm x))
          have h2 : ((AlgEquiv.restrictNormalHom (liftKInf k K p) g ((eLK.symm x : LK) :
              liftKInf k K p) : liftKInf k K p) : AlgebraicClosure k) =
              g (((eLK.symm x : LK) : liftKInf k K p) : AlgebraicClosure k) :=
            AlgEquiv.restrictNormal_commutes g (liftKInf k K p) ((eLK.symm x : LK) : liftKInf k K p)
          exact h1.trans (h2.trans (congrArg g (heLK_in x)))
        exact h_lhs.trans (AlgEquiv.restrictNormal_commutes g (liftToAlgClosure k K) x).symm
      · change AlgEquiv.autCongr eCK (AlgEquiv.restrictNormalHom CK
            (AlgEquiv.restrictNormalHom (liftKInf k K p) g)) = β
        rw [← hgC]
        refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
        have heCK_in : ∀ y : cycZpField k p,
            (((eCK.symm y : CK) : liftKInf k K p) : AlgebraicClosure k) =
              (y : AlgebraicClosure k) := fun _ ↦ rfl
        have heCK_out : ∀ w : CK, ((eCK w : cycZpField k p) : AlgebraicClosure k) =
            ((w : liftKInf k K p) : AlgebraicClosure k) := fun w ↦
          (heCK_in (eCK w)).symm.trans
            (congrArg (fun t : CK ↦ ((t : liftKInf k K p) : AlgebraicClosure k))
              (eCK.symm_apply_apply w))
        simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, heCK_out]
        have h1 : (((AlgEquiv.restrictNormalHom CK
            (AlgEquiv.restrictNormalHom (liftKInf k K p) g) (eCK.symm x) : CK) :
            liftKInf k K p) : AlgebraicClosure k) =
            g (((eCK.symm x : CK) : liftKInf k K p) : AlgebraicClosure k) := by
          have ha := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes
            (AlgEquiv.restrictNormalHom (liftKInf k K p) g) CK (eCK.symm x))
          exact ha.trans (AlgEquiv.restrictNormal_commutes g (liftKInf k K p) _)
        exact h1.trans ((congrArg g (heCK_in x)).trans
          (AlgEquiv.restrictNormal_commutes g (cycZpField k p) x).symm)
  have hcont : Continuous Φ := by
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_autCongr_krull _).comp ((continuous_autCongr_krull eLK).comp
        (InfiniteGalois.restrictNormalHom_continuous LK)))
    · exact (continuous_autCongr_krull eCK).comp (InfiniteGalois.restrictNormalHom_continuous CK)
  (MulEquiv.ofBijective Φ hbij).toContinuousMulEquiv fun _ ↦
    (hcont.homeoOfEquivCompactToT2 (f := (MulEquiv.ofBijective Φ hbij).toEquiv)).isOpen_preimage

/-- Normal subgroup `Gal(M_all / K · k_∞)` inside `Gal(M_all / k)`. -/
noncomputable def ramifiedExtKInfSubgroup (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) :
    Subgroup Gal(ramifiedExtKS k K p S / k) :=
  (liftKInfInRamifiedExt k K p S).fixingSubgroup

instance isClosed_ramifiedExtKInfSubgroup (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) :
    IsClosed (ramifiedExtKInfSubgroup k K p S : Set Gal(ramifiedExtKS k K p S / k)) :=
  InfiniteGalois.fixingSubgroup_isClosed (liftKInfInRamifiedExt k K p S)

instance normal_ramifiedExtKInfSubgroup (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) : (ramifiedExtKInfSubgroup k K p S).Normal :=
  (InfiniteGalois.normal_iff_isGalois (L := liftKInfInRamifiedExt k K p S)).mpr inferInstance

/-- Continuous surjection `Gal(M_all / k) →* (K ≃ₐ[k] K) × cycZpGal k p`. -/
noncomputable def ramifiedExtResToProd (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    Gal(ramifiedExtKS k K p S / k) →* (K ≃ₐ[k] K) × cycZpGal k p :=
  (galLiftKInfEquivProd k K p hdisj).toMonoidHom.comp
    ((AlgEquiv.autCongr (liftKInfInRamifiedExtEquiv k K p S)).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom (liftKInfInRamifiedExt k K p S)))

theorem ker_ramifiedExtResToProd (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    (ramifiedExtResToProd k K p S hdisj).ker = ramifiedExtKInfSubgroup k K p S := by
  ext σ
  change (galLiftKInfEquivProd k K p hdisj).toMulEquiv
      (AlgEquiv.autCongr (liftKInfInRamifiedExtEquiv k K p S)
        (AlgEquiv.restrictNormalHom (liftKInfInRamifiedExt k K p S) σ)) = 1 ↔
    σ ∈ (liftKInfInRamifiedExt k K p S).fixingSubgroup
  rw [MulEquiv.map_eq_one_iff, MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker,
    IntermediateField.restrictNormalHom_ker]

theorem ramifiedExtResToProd_surjective (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    Function.Surjective (ramifiedExtResToProd k K p S hdisj) := by
  intro p_pair
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (ramifiedExtKS k K p S)
    ((AlgEquiv.autCongr (liftKInfInRamifiedExtEquiv k K p S)).symm
      ((galLiftKInfEquivProd k K p hdisj).symm p_pair))
  refine ⟨σ, ?_⟩
  change galLiftKInfEquivProd k K p hdisj
    (AlgEquiv.autCongr (liftKInfInRamifiedExtEquiv k K p S)
      (AlgEquiv.restrictNormalHom (liftKInfInRamifiedExt k K p S) σ)) = p_pair
  rw [hσ, MulEquiv.apply_symm_apply]
  exact (galLiftKInfEquivProd k K p hdisj).apply_symm_apply p_pair

theorem continuous_ramifiedExtResToProd (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    Continuous (ramifiedExtResToProd k K p S hdisj) :=
  (galLiftKInfEquivProd k K p hdisj).continuous.comp
    ((continuous_autCongr_krull (liftKInfInRamifiedExtEquiv k K p S)).comp
      (InfiniteGalois.restrictNormalHom_continuous (liftKInfInRamifiedExt k K p S)))

/-- Continuous isomorphism `Gal(M_all / k) ⧸ Gal(M_all / K k_∞) ≃ₜ* (K ≃ₐ[k] K) × cycZpGal k p`. -/
noncomputable def ramifiedExtQuotEquivProd (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    (Gal(ramifiedExtKS k K p S / k) ⧸ ramifiedExtKInfSubgroup k K p S) ≃ₜ*
      (K ≃ₐ[k] K) × cycZpGal k p :=
  let φ := (QuotientGroup.kerLift (ramifiedExtResToProd k K p S hdisj)).comp
    (QuotientGroup.quotientMulEquivOfEq (ker_ramifiedExtResToProd k K p S hdisj).symm).toMonoidHom
  have hbij : Function.Bijective φ :=
    ⟨(QuotientGroup.kerLift_injective _).comp (MulEquiv.injective _), fun x ↦ by
      obtain ⟨σ, rfl⟩ := ramifiedExtResToProd_surjective k K p S hdisj x
      exact ⟨QuotientGroup.mk σ, rfl⟩⟩
  have hcont : Continuous φ := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact continuous_ramifiedExtResToProd k K p S hdisj
  (MulEquiv.ofBijective φ hbij).toContinuousMulEquiv fun _ ↦
    (hcont.homeoOfEquivCompactToT2 (f := (MulEquiv.ofBijective φ hbij).toEquiv)).isOpen_preimage

/-- Underlying profinite pro-`p` group for `𝔛_{K k_∞, S}` with `Gal(K/k) × Γ_k` conjugation action. -/
abbrev ramifiedProPGalModExtGrp (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) : Type _ :=
  TauCeti.maximalProPQuotient p (TopologicalAbelianization (ramifiedExtKInfSubgroup k K p S))

instance instCompactSpaceRamifiedProPGalModExtGrp (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) :
    CompactSpace (ramifiedProPGalModExtGrp k K p S) :=
  haveI : CompactSpace (ramifiedExtKInfSubgroup k K p S) :=
    isCompact_iff_compactSpace.mp (isClosed_ramifiedExtKInfSubgroup k K p S).isCompact
  inferInstance

instance instTotallyDisconnectedSpaceRamifiedProPGalModExtGrp (k K : Type) [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra k K] [IsGalois k K] (p : ℕ)
    [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) :
    TotallyDisconnectedSpace (ramifiedProPGalModExtGrp k K p S) :=
  haveI : CompactSpace (ramifiedExtKInfSubgroup k K p S) :=
    isCompact_iff_compactSpace.mp (isClosed_ramifiedExtKInfSubgroup k K p S).isCompact
  haveI : IsClosed ((commutator (ramifiedExtKInfSubgroup k K p S)).topologicalClosure :
      Set (ramifiedExtKInfSubgroup k K p S)) :=
    Subgroup.isClosed_topologicalClosure _
  haveI : TotallyDisconnectedSpace (TopologicalAbelianization (ramifiedExtKInfSubgroup k K p S)) :=
    TauCeti.QuotientGroup.instTotallyDisconnectedSpace
  TauCeti.QuotientGroup.instTotallyDisconnectedSpace

instance instT2SpaceRamifiedProPGalModExtGrp (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) :
    T2Space (ramifiedProPGalModExtGrp k K p S) :=
  haveI : IsClosed ((commutator (ramifiedExtKInfSubgroup k K p S)).topologicalClosure :
      Set (ramifiedExtKInfSubgroup k K p S)) :=
    Subgroup.isClosed_topologicalClosure _
  inferInstance

instance instCommGroupRamifiedProPGalModExtGrp (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) :
    CommGroup (ramifiedProPGalModExtGrp k K p S) :=
  QuotientGroup.Quotient.commGroup _

theorem isProP_ramifiedProPGalModExtGrp (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) :
    TauCeti.IsProP p (ramifiedProPGalModExtGrp k K p S) :=
  TauCeti.isProP_maximalProPQuotient

/-- `ℤ_[p]⟦X⟧`-module `𝔛_{K · k_∞, S}` for totally real finite Galois `K/k` with `K ∩ k_∞ = k`,
carrying a commuting `Gal(K/k)`-action `ramifiedProPGalModExtAction`. -/
structure ramifiedProPGalModExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) where
  /-- Underlying group element of `𝔛_{K · k_∞, S}`. -/
  val : Additive (ramifiedProPGalModExtGrp k K p S)

@[ext]
theorem ramifiedProPGalModExt.ext {k K : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] {p : ℕ} [Fact p.Prime]
    {S : Finset (HeightOneSpectrum (𝓞 k))} {hdisj : AreDisjointCyc k K p}
    {x y : ramifiedProPGalModExt k K p S hdisj} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem ramifiedProPGalModExt.val_injective {k K : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] {p : ℕ} [Fact p.Prime]
    {S : Finset (HeightOneSpectrum (𝓞 k))} {hdisj : AreDisjointCyc k K p} :
    Function.Injective (ramifiedProPGalModExt.val (k := k) (K := K) (p := p) (S := S)
      (hdisj := hdisj)) :=
  fun _ _ h ↦ ramifiedProPGalModExt.ext h

instance instAddCommGroupRamifiedProPGalModExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    AddCommGroup (ramifiedProPGalModExt k K p S hdisj) :=
  letI : Zero (ramifiedProPGalModExt k K p S hdisj) := ⟨⟨0⟩⟩
  letI : Add (ramifiedProPGalModExt k K p S hdisj) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (ramifiedProPGalModExt k K p S hdisj) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (ramifiedProPGalModExt k K p S hdisj) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (ramifiedProPGalModExt k K p S hdisj) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (ramifiedProPGalModExt k K p S hdisj) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  ramifiedProPGalModExt.val_injective.addCommGroup ramifiedProPGalModExt.val rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[instance_reducible]
noncomputable def mulDistribProdRamifiedExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    MulDistribMulAction ((K ≃ₐ[k] K) × cycZpGal k p) (ramifiedProPGalModExtGrp k K p S) :=
  letI := maximalProPMulDistribMulAction (p := p)
    (Γ := Gal(ramifiedExtKS k K p S / k) ⧸ ramifiedExtKInfSubgroup k K p S)
    (A := TopologicalAbelianization (ramifiedExtKInfSubgroup k K p S))
  MulDistribMulAction.compHom (ramifiedProPGalModExtGrp k K p S)
    (ramifiedExtQuotEquivProd k K p S hdisj).symm.toMonoidHom

theorem continuousSMulProdRamifiedExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    letI := mulDistribProdRamifiedExt k K p S hdisj
    ContinuousSMul ((K ≃ₐ[k] K) × cycZpGal k p) (ramifiedProPGalModExtGrp k K p S) := by
  let inst := mulDistribProdRamifiedExt k K p S hdisj
  let := maximalProPMulDistribMulAction (p := p)
    (Γ := Gal(ramifiedExtKS k K p S / k) ⧸ ramifiedExtKInfSubgroup k K p S)
    (A := TopologicalAbelianization (ramifiedExtKInfSubgroup k K p S))
  exact @ContinuousSMul.mk ((K ≃ₐ[k] K) × cycZpGal k p) (ramifiedProPGalModExtGrp k K p S)
    inst.toSMul _ _
    ((maximalProP_continuousSMul (p := p)
      (Γ := Gal(ramifiedExtKS k K p S / k) ⧸ ramifiedExtKInfSubgroup k K p S)
      (A := TopologicalAbelianization (ramifiedExtKInfSubgroup k K p S))).continuous_smul.comp
      ((ramifiedExtQuotEquivProd k K p S hdisj).symm.continuous.prodMap continuous_id))

@[instance_reducible]
noncomputable def mulDistribCycRamifiedExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    MulDistribMulAction (cycZpGal k p) (ramifiedProPGalModExtGrp k K p S) :=
  letI := mulDistribProdRamifiedExt k K p S hdisj
  MulDistribMulAction.compHom (ramifiedProPGalModExtGrp k K p S) (MonoidHom.inr (K ≃ₐ[k] K) (cycZpGal k p))

theorem continuousSMulCycRamifiedExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    letI := mulDistribCycRamifiedExt k K p S hdisj
    ContinuousSMul (cycZpGal k p) (ramifiedProPGalModExtGrp k K p S) := by
  let inst := mulDistribCycRamifiedExt k K p S hdisj
  let := mulDistribProdRamifiedExt k K p S hdisj
  exact @ContinuousSMul.mk (cycZpGal k p) (ramifiedProPGalModExtGrp k K p S) inst.toSMul _ _
    ((continuousSMulProdRamifiedExt k K p S hdisj).continuous_smul.comp
      ((continuous_const.prodMk continuous_id).prodMap continuous_id))

noncomputable instance instModuleLambdaRamifiedProPGalModExt (k K : Type) [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra k K] [IsGalois k K] (p : ℕ)
    [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    Module ℤ_[p]⟦X⟧ (ramifiedProPGalModExt k K p S hdisj) :=
  letI := mulDistribCycRamifiedExt k K p S hdisj
  haveI := continuousSMulCycRamifiedExt k K p S hdisj
  letI := (isProP_ramifiedProPGalModExtGrp k K p S).completedGroupAlgebraModule (cycZpGal k p)
  letI : Module ℤ_[p]⟦X⟧ (Additive (ramifiedProPGalModExtGrp k K p S)) :=
    Module.compHom _ (cycPowerSeriesCoord k p).toAlgHom.toRingHom
  { smul := fun r x ↦ ⟨r • x.val⟩
    one_smul := fun _ ↦ ramifiedProPGalModExt.ext (one_smul _ _)
    mul_smul := fun _ _ _ ↦ ramifiedProPGalModExt.ext (mul_smul _ _ _)
    smul_zero := fun _ ↦ ramifiedProPGalModExt.ext (smul_zero _)
    smul_add := fun _ _ _ ↦ ramifiedProPGalModExt.ext (smul_add _ _ _)
    add_smul := fun _ _ _ ↦ ramifiedProPGalModExt.ext (add_smul _ _ _)
    zero_smul := fun _ ↦ ramifiedProPGalModExt.ext (zero_smul _ _) }

noncomputable instance instModulePadicIntRamifiedProPGalModExt (k K : Type) [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra k K] [IsGalois k K] (p : ℕ)
    [Fact p.Prime] (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    Module ℤ_[p] (ramifiedProPGalModExt k K p S hdisj) :=
  Module.compHom _ (algebraMap ℤ_[p] ℤ_[p]⟦X⟧)

instance instIsScalarTowerRamifiedProPGalModExt (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ (ramifiedProPGalModExt k K p S hdisj) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Commuting `ℤ_[p]⟦X⟧`-linear `Gal(K/k)`-action on `ramifiedProPGalModExt k K p S hdisj`. -/
noncomputable def ramifiedProPGalModExtAction (k K : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p) :
    (K ≃ₐ[k] K) →*
      (ramifiedProPGalModExt k K p S hdisj →ₗ[ℤ_[p]⟦X⟧] ramifiedProPGalModExt k K p S hdisj) :=
  let hA := isProP_ramifiedProPGalModExtGrp k K p S
  letI := mulDistribProdRamifiedExt k K p S hdisj
  haveI hcontProd : ContinuousSMul ((K ≃ₐ[k] K) × cycZpGal k p) (ramifiedProPGalModExtGrp k K p S) :=
    continuousSMulProdRamifiedExt k K p S hdisj
  letI := mulDistribCycRamifiedExt k K p S hdisj
  haveI := continuousSMulCycRamifiedExt k K p S hdisj
  letI := hA.completedGroupAlgebraModule (cycZpGal k p)
  haveI : ContinuousSMul (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal k p))
      (Additive (ramifiedProPGalModExtGrp k K p S)) :=
    hA.continuousSMul_completedGroupAlgebraModule (cycZpGal k p)
  let act (σ : K ≃ₐ[k] K) : ramifiedProPGalModExt k K p S hdisj →+
      ramifiedProPGalModExt k K p S hdisj :=
    { toFun := fun x ↦ ⟨Additive.ofMul ((σ, (1 : cycZpGal k p)) • x.val.toMul)⟩
      map_zero' := by
        apply ramifiedProPGalModExt.ext
        apply Additive.toMul.injective
        change ((σ, (1 : cycZpGal k p)) • (0 : Additive (ramifiedProPGalModExtGrp k K p S)).toMul) =
          (0 : Additive (ramifiedProPGalModExtGrp k K p S)).toMul
        rw [toMul_zero, smul_one]
      map_add' := fun x y ↦ by
        apply ramifiedProPGalModExt.ext
        apply Additive.toMul.injective
        change ((σ, (1 : cycZpGal k p)) • (x.val + y.val).toMul) =
          (Additive.ofMul ((σ, (1 : cycZpGal k p)) • x.val.toMul) +
            Additive.ofMul ((σ, (1 : cycZpGal k p)) • y.val.toMul)).toMul
        rw [toMul_add, toMul_add, toMul_ofMul, toMul_ofMul, smul_mul'] }
  have hcomm_γ : ∀ (σ : K ≃ₐ[k] K) (γ : cycZpGal k p) (x : ramifiedProPGalModExt k K p S hdisj),
      act σ ⟨γ • x.val⟩ = ⟨γ • (act σ x).val⟩ := fun σ γ x ↦ by
    apply ramifiedProPGalModExt.ext
    apply Additive.toMul.injective
    change ((σ, (1 : cycZpGal k p)) • (((1 : K ≃ₐ[k] K), γ) • x.val.toMul)) =
      (((1 : K ≃ₐ[k] K), γ) • ((σ, (1 : cycZpGal k p)) • x.val.toMul))
    rw [← mul_smul, ← mul_smul]
    simp
  let actLin (σ : K ≃ₐ[k] K) :
      ramifiedProPGalModExt k K p S hdisj →ₗ[ℤ_[p]⟦X⟧] ramifiedProPGalModExt k K p S hdisj :=
      { toFun := act σ
        map_add' := (act σ).map_add
        map_smul' := fun r x ↦ by
          have : T2Space (Additive (ramifiedProPGalModExtGrp k K p S)) :=
            ⟨fun a b hab ↦ by
              obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ :=
                t2_separation (Additive.toMul.injective.ne hab)
              exact ⟨Additive.toMul ⁻¹' u, Additive.toMul ⁻¹' v, hu.preimage continuous_toMul,
                hv.preimage continuous_toMul, hau, hbv, huv.preimage _⟩⟩
          let f1 : TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal k p) →
              Additive (ramifiedProPGalModExtGrp k K p S) := fun s ↦ (act σ ⟨s • x.val⟩).val
          let f2 : TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal k p) →
              Additive (ramifiedProPGalModExtGrp k K p S) := fun s ↦ s • (act σ x).val
          have hcont_act : Continuous (fun v : Additive (ramifiedProPGalModExtGrp k K p S) ↦
              Additive.ofMul ((σ, (1 : cycZpGal k p)) • v.toMul)) :=
            continuous_ofMul.comp
              ((hcontProd.continuous_smul.comp (continuous_const.prodMk continuous_id)).comp
                continuous_toMul)
          have hf1 : Continuous f1 := hcont_act.comp (continuous_id.smul continuous_const)
          have hf2 : Continuous f2 := continuous_id.smul continuous_const
          have heq_on : ∀ s ∈ (Submodule.span ℤ_[p] (Set.range
              (TauCeti.completedGroupAlgebra.of ℤ_[p] (cycZpGal k p))) :
              Set (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal k p))), f1 s = f2 s := by
            intro s hs
            induction hs using Submodule.span_induction with
            | mem u hu =>
              obtain ⟨γ, rfl⟩ := hu
              dsimp only [f1, f2]
              rw [TauCeti.IsProP.completedGroupAlgebraModule_of_smul hA γ x.val,
                TauCeti.IsProP.completedGroupAlgebraModule_of_smul hA γ (act σ x).val]
              exact congrArg ramifiedProPGalModExt.val (hcomm_γ σ γ x)
            | zero =>
              dsimp only [f1, f2, act, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
              rw [zero_smul, zero_smul]
              exact Additive.toMul.injective (by simp only [toMul_ofMul, toMul_zero, smul_one])
            | add u v _ _ ihu ihv =>
              dsimp only [f1, f2, act, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at ihu ihv ⊢
              rw [add_smul, add_smul, ← ihu, ← ihv]
              exact Additive.toMul.injective (by simp only [toMul_ofMul, toMul_add, smul_mul'])
            | smul a u _ ihu =>
              dsimp only [f1, f2] at ihu ⊢
              let : Module ℤ_[p] (Additive (ramifiedProPGalModExtGrp k K p S)) :=
                Module.compHom _ (algebraMap ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal k p)))
              have : IsScalarTower ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal k p))
                  (Additive (ramifiedProPGalModExtGrp k K p S)) :=
                IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
              have : ContinuousSMul ℤ_[p] (Additive (ramifiedProPGalModExtGrp k K p S)) :=
                ⟨((continuous_algebraMap ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal k p))).comp
                  continuous_fst).smul continuous_snd⟩
              let σAdd : Additive (ramifiedProPGalModExtGrp k K p S) →+
                  Additive (ramifiedProPGalModExtGrp k K p S) :=
                { toFun := fun v ↦ Additive.ofMul ((σ, (1 : cycZpGal k p)) • v.toMul)
                  map_zero' := Additive.toMul.injective
                    (by simp only [toMul_ofMul, toMul_zero, smul_one])
                  map_add' := fun _ _ ↦ Additive.toMul.injective
                    (by simp only [toMul_ofMul, toMul_add, smul_mul']) }
              have hpadic : ∀ (b : ℤ_[p]) (v : Additive (ramifiedProPGalModExtGrp k K p S)),
                  σAdd (b • v) = b • σAdd v := fun b v ↦ by
                have hct1 : Continuous (fun q : ℤ_[p] ↦ σAdd (q • v)) :=
                  hcont_act.comp (continuous_id.smul continuous_const)
                have hct2 : Continuous (fun q : ℤ_[p] ↦ q • σAdd v) :=
                  continuous_id.smul continuous_const
                exact congrFun (PadicInt.denseRange_intCast.equalizer hct1 hct2 (funext fun q ↦ by
                  change σAdd ((q : ℤ_[p]) • v) = (q : ℤ_[p]) • σAdd v
                  rw [Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_smul_eq_zsmul ℤ_[p]]
                  exact map_zsmul σAdd q v)) b
              rw [smul_assoc, smul_assoc]
              exact (hpadic a (u • x.val)).trans (congrArg (a • ·) ihu)
          have hdense := TauCeti.completedGroupAlgebra.dense_span_range_of ℤ_[p] (cycZpGal k p)
          have hfull := Continuous.ext_on hdense hf1 hf2 heq_on
          exact ramifiedProPGalModExt.ext (congrFun hfull (cycPowerSeriesCoord k p r)) }
  { toFun := actLin
    map_one' := by
      refine LinearMap.ext fun x ↦ ramifiedProPGalModExt.ext (Additive.toMul.injective ?_)
      change ((1 : (K ≃ₐ[k] K) × cycZpGal k p) • x.val.toMul) = x.val.toMul
      rw [one_smul]
    map_mul' := fun σ₁ σ₂ ↦ by
      refine LinearMap.ext fun x ↦ ramifiedProPGalModExt.ext (Additive.toMul.injective ?_)
      have hprod : (σ₁, (1 : cycZpGal k p)) * (σ₂, (1 : cycZpGal k p)) =
          (σ₁ * σ₂, (1 : cycZpGal k p)) := Prod.ext rfl (mul_one 1)
      change ((σ₁ * σ₂, (1 : cycZpGal k p)) • x.val.toMul) =
        ((σ₁, (1 : cycZpGal k p)) • ((σ₂, (1 : cycZpGal k p)) • x.val.toMul))
      rw [← mul_smul, hprod] }

theorem liftToAlgClosure_le_maxUnramifiedOutside (k K : Type) [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K]
    {S : Finset (HeightOneSpectrum (𝓞 k))} (hram : TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    liftToAlgClosure k K ≤ maxUnramifiedOutside k (AlgebraicClosure k) (S : Set _) := by
  classical
  have : FiniteDimensional k (liftToAlgClosure k K) :=
    (liftToAlgClosureEquiv k K).toLinearEquiv.finiteDimensional
  refine le_maxUnramifiedOutside fun v hv ↦ ?_
  have hvK : v ∉ TauCeti.NumberField.ramifiedSupport k K :=
    fun hmem ↦ hv (Finset.mem_coe.mpr (hram hmem))
  have hunrK : Algebra.IsUnramifiedIn (𝓞 K) v.asIdeal := fun Q' _ _ ↦
    TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v hvK Q'
  exact ((NumberField.RingOfIntegers.mapAlgEquiv (liftToAlgClosureEquiv k K)).isUnramifiedIn_iff
    v.asIdeal).mp hunrK

/-- Compositum `K · k_∞` inside `maxUnramifiedOutside k (AlgebraicClosure k) S`. -/
noncomputable def liftKInfInMaxUnram (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k)))
    (hram : primesDividing k p ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    IntermediateField k (maxUnramifiedOutside k (AlgebraicClosure k) (S : Set _)) :=
  (liftToAlgClosure k K ⊔ cycZpField k p).restrict (sup_le
    (liftToAlgClosure_le_maxUnramifiedOutside k K hram.2)
    (cycZpField_le_maxUnramifiedOutside k p hram.1))

noncomputable def liftKInfInMaxUnramEquiv (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k)))
    (hram : primesDividing k p ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    liftKInfInMaxUnram k K p S hram ≃ₐ[k] liftKInf k K p :=
  (IntermediateField.restrictAlgEquiv (sup_le
    (liftToAlgClosure_le_maxUnramifiedOutside k K hram.2)
    (cycZpField_le_maxUnramifiedOutside k p hram.1))).symm

instance isGalois_liftKInfInMaxUnram (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k)))
    (hram : primesDividing k p ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    IsGalois k (liftKInfInMaxUnram k K p S hram) :=
  have : Normal k (liftKInfInMaxUnram k K p S hram) :=
    Normal.of_algEquiv (liftKInfInMaxUnramEquiv k K p S hram).symm
  IsGalois.mk

/-- Continuous projection `abGaloisGroupS k S →ₜ* (K ≃ₐ[k] K) × cycZpGal k p` when
`primesDividing k p ⊆ S`, `ramifiedSupport k K ⊆ S`, and `K ∩ k_∞ = k`. -/
noncomputable def abGaloisGroupS_projProd (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsAbelianGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p)
    (hram : primesDividing k p ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    abGaloisGroupS k S →ₜ* (K ≃ₐ[k] K) × cycZpGal k p :=
  let toKS : Gal(maxUnramifiedOutside k (AlgebraicClosure k) (S : Set _) / k) →*
      (K ≃ₐ[k] K) × cycZpGal k p :=
    (galLiftKInfEquivProd k K p hdisj).toMonoidHom.comp
      ((AlgEquiv.autCongr (liftKInfInMaxUnramEquiv k K p S hram)).toMonoidHom.comp
        (AlgEquiv.restrictNormalHom (liftKInfInMaxUnram k K p S hram)))
  have hcont : Continuous toKS :=
    (galLiftKInfEquivProd k K p hdisj).continuous.comp
      ((continuous_autCongr_krull (liftKInfInMaxUnramEquiv k K p S hram)).comp
        (InfiniteGalois.restrictNormalHom_continuous (liftKInfInMaxUnram k K p S hram)))
  haveI : T2Space (K ≃ₐ[k] K) := krullTopology_t2
  haveI : T2Space (cycZpGal k p) := krullTopology_t2
  have hclosed1 : IsClosed ({(1 : K ≃ₐ[k] K)} : Set (K ≃ₐ[k] K)) :=
    @isClosed_singleton _ _ (@T2Space.t1Space _ _ krullTopology_t2) 1
  have hclosed2 : IsClosed ({(1 : cycZpGal k p)} : Set (cycZpGal k p)) :=
    @isClosed_singleton _ _ (@T2Space.t1Space _ _ krullTopology_t2) 1
  have hprod : IsClosed ({(1 : (K ≃ₐ[k] K) × cycZpGal k p)} :
      Set ((K ≃ₐ[k] K) × cycZpGal k p)) := by
    rw [← Set.singleton_prod_singleton]
    exact hclosed1.prod hclosed2
  have hker_closed : IsClosed (toKS.ker :
      Set Gal(maxUnramifiedOutside k (AlgebraicClosure k) (S : Set _) / k)) :=
    hprod.preimage hcont
  let ker_le : (commutator (galoisGroupS k (AlgebraicClosure k) (S : Set _))).topologicalClosure ≤
      toKS.ker :=
    (commutator (galoisGroupS k (AlgebraicClosure k) (S : Set _))).topologicalClosure_minimal (by
      change ⁅(⊤ : Subgroup (galoisGroupS k (AlgebraicClosure k) (S : Set _))), ⊤⁆ ≤ toKS.ker
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact Prod.ext (IsMulCommutative.is_comm.comm _ _) (IsMulCommutative.is_comm.comm _ _))
      hker_closed
  let φ : abGaloisGroupS k S →* (K ≃ₐ[k] K) × cycZpGal k p :=
    QuotientGroup.lift _ toKS ker_le
  { toFun := φ
    map_one' := φ.map_one
    map_mul' := φ.map_mul
    continuous_toFun := by
      rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
      exact hcont }

theorem abGaloisGroupS_projProd_surjective (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsAbelianGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p)
    (hram : primesDividing k p ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    Function.Surjective (abGaloisGroupS_projProd k K p S hdisj hram) := by
  rintro x
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective
    (maxUnramifiedOutside k (AlgebraicClosure k) (S : Set _))
    ((AlgEquiv.autCongr (liftKInfInMaxUnramEquiv k K p S hram)).symm
      ((galLiftKInfEquivProd k K p hdisj).symm x))
  refine ⟨QuotientGroup.mk σ, ?_⟩
  unfold abGaloisGroupS_projProd
  dsimp only [ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [QuotientGroup.lift_mk]
  change (galLiftKInfEquivProd k K p hdisj)
      ((AlgEquiv.autCongr (liftKInfInMaxUnramEquiv k K p S hram))
        ((AlgEquiv.restrictNormalHom (liftKInfInMaxUnram k K p S hram)) σ)) = x
  rw [hσ, MulEquiv.apply_symm_apply]
  exact (galLiftKInfEquivProd k K p hdisj).apply_symm_apply x

/-- Canonical clearing element `c₀ ∈ abGaloisGroupS k S` mapping to `(1, cycGen k p)`. -/
noncomputable def clearingElem (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsAbelianGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p)
    (hram : primesDividing k p ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    abGaloisGroupS k S :=
  (abGaloisGroupS_projProd_surjective k K p S hdisj hram (1, cycGen k p)).choose

@[simp]
theorem abGaloisGroupS_projProd_clearingElem (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsAbelianGalois k K] (p : ℕ) [Fact p.Prime]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K p)
    (hram : primesDividing k p ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S) :
    abGaloisGroupS_projProd k K p S hdisj hram (clearingElem k K p S hdisj hram) =
      (1, cycGen k p) :=
  (abGaloisGroupS_projProd_surjective k K p S hdisj hram (1, cycGen k p)).choose_spec

/-! ##### `unramIwasawaModExtAction` (`Gal(K / k)` on `unramIwasawaMod K p` when `K ∩ k_∞ = k`) -/

noncomputable def algClosureEquivOver (k K : Type) [Field k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] : AlgebraicClosure K ≃ₐ[k] AlgebraicClosure k :=
  let f : AlgebraicClosure K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure k) := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (AlgebraicClosure K) (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  haveI : Algebra.IsAlgebraic (AlgebraicClosure K) (AlgebraicClosure k) :=
    Algebra.IsAlgebraic.tower_top (K := k) (L := AlgebraicClosure K) (A := AlgebraicClosure k)
  AlgEquiv.ofBijective f IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem fieldRange_algHom_eq_lift {k K : Type} [Field k] [Field K] [Algebra k K]
    [IsGalois k K] (f : K →ₐ[k] AlgebraicClosure k) :
    f.fieldRange = liftToAlgClosure k K := by
  have hmem : ∀ (φ ψ : K →ₐ[k] AlgebraicClosure k), φ.fieldRange ≤ ψ.fieldRange := by
    intro φ ψ z hz
    obtain ⟨x, hx⟩ := hz
    subst hx
    let P := minpoly k x
    have hx_int : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have hsplit : (P.map (algebraMap k K)).Splits := @Normal.splits k K _ _ _ IsGalois.to_normal x
    have hroot : Polynomial.IsRoot (P.map (algebraMap k (AlgebraicClosure k))) (φ x) := by
      rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
      change Polynomial.aeval (φ x) P = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hprod : (P.map (algebraMap k K)).map ψ.toRingHom =
        P.map (algebraMap k (AlgebraicClosure k)) := by
      rw [Polynomial.map_map]
      congr 1
      ext r
      exact ψ.commutes r
    have hmem_roots : φ x ∈ (P.map (algebraMap k (AlgebraicClosure k))).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx_int))).mpr hroot
    rw [← hprod, hsplit.roots_map ψ.toRingHom, Multiset.mem_map] at hmem_roots
    obtain ⟨y, _, hy⟩ := hmem_roots
    exact ⟨y, hy⟩
  exact le_antisymm (hmem f _) (hmem _ f)

/-- When `K ∩ k_∞ = k`, every `σ : K ≃ₐ[k] K` acts `ℤ_[p]⟦X⟧`-linearly on `unramIwasawaMod K p`. -/
noncomputable def unramIwasawaModExtAction (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsAbelianGalois k K] (p : ℕ) [hp : Fact p.Prime]
    (hdisj : AreDisjointCyc k K p) :
    (K ≃ₐ[k] K) →* (unramIwasawaMod K p →ₗ[ℤ_[p]⟦X⟧] unramIwasawaMod K p) :=
  let e_alg : AlgebraicClosure K ≃ₐ[k] AlgebraicClosure k := algClosureEquivOver k K
  let ιK : K →ₐ[k] AlgebraicClosure k :=
    e_alg.toAlgHom.comp (IsScalarTower.toAlgHom k K (AlgebraicClosure K))
  have hrange_eq : ιK.fieldRange = liftToAlgClosure k K := fieldRange_algHom_eq_lift ιK
  let K_in_Ω : IntermediateField k (AlgebraicClosure K) :=
    (IsScalarTower.toAlgHom k K (AlgebraicClosure K)).fieldRange
  let cycZp_in_Ω : IntermediateField k (AlgebraicClosure K) :=
    (cycZpField k p).map e_alg.symm.toAlgHom
  have he_cyc_char : ∀ g : Gal(AlgebraicClosure K / k),
      cyclotomicCharacter (AlgebraicClosure k) p (AlgEquiv.autCongr e_alg g).toRingEquiv =
        cyclotomicCharacter (AlgebraicClosure K) p g.toRingEquiv :=
    fun g ↦ TauCeti.cyclotomicCharacter_autCongr p e_alg g
  let H₁ : Subgroup Gal(AlgebraicClosure K / k) := K_in_Ω.fixingSubgroup
  let H₂ : Subgroup Gal(AlgebraicClosure K / k) := cycZp_in_Ω.fixingSubgroup
  have hfix_sup : (K_in_Ω ⊔ cycZp_in_Ω).fixingSubgroup = H₁ ⊓ H₂ := by
    refine le_antisymm
      (le_inf (IntermediateField.fixingSubgroup_antitone le_sup_left)
        (IntermediateField.fixingSubgroup_antitone le_sup_right))
      fun g hg ↦ ?_
    rw [IntermediateField.mem_fixingSubgroup_iff]
    let fixSub : IntermediateField k (AlgebraicClosure K) :=
      { carrier := {x | g x = x}
        mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢; rw [hx, hy]
        one_mem' := by simp
        add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
        zero_mem' := by simp
        algebraMap_mem' := fun r ↦ g.commutes r
        inv_mem' := fun _ hx ↦ by simp only [Set.mem_ofPred_eq, map_inv₀] at hx ⊢; rw [hx] }
    have hle : K_in_Ω ⊔ cycZp_in_Ω ≤ fixSub :=
      sup_le
        (fun y hy ↦ (IntermediateField.mem_fixingSubgroup_iff K_in_Ω g).mp hg.1 y hy)
        (fun y hy ↦ (IntermediateField.mem_fixingSubgroup_iff cycZp_in_Ω g).mp hg.2 y hy)
    exact fun x hx ↦ hle hx
  have hfix_field_sup : IntermediateField.fixedField (H₁ ⊓ H₂) = K_in_Ω ⊔ cycZp_in_Ω := by
    rw [← hfix_sup]
    exact InfiniteGalois.fixedField_fixingSubgroup (K_in_Ω ⊔ cycZp_in_Ω)
  have hfix_k : (cycZpField k p).fixingSubgroup = cycZpSubgroup k p :=
    InfiniteGalois.fixingSubgroup_fixedField (cycZpClosedSubgroup k p)
  have hmem_H2_iff : ∀ g : Gal(AlgebraicClosure K / k),
      g ∈ H₂ ↔ cycSignlessProj p (cyclotomicCharacter (AlgebraicClosure K) p g.toRingEquiv) = 1 := by
    intro g
    have h1 : g ∈ H₂ ↔ AlgEquiv.autCongr e_alg g ∈ (cycZpField k p).fixingSubgroup := by
      simp only [H₂, IntermediateField.mem_fixingSubgroup_iff, cycZp_in_Ω, IntermediateField.mem_map,
        AlgEquiv.coe_toAlgHom, forall_exists_index, and_imp]
      constructor
      · intro hg y hy
        have h := hg _ y hy rfl
        change e_alg (g (e_alg.symm y)) = y
        rw [h, e_alg.apply_symm_apply]
      · intro hg _ y hy rfl
        have h := hg y hy
        change e_alg (g (e_alg.symm y)) = y at h
        exact e_alg.injective (by rw [e_alg.apply_symm_apply]; exact h)
    rw [h1, hfix_k, cycZpSubgroup, MonoidHom.mem_ker, cycAbsChar, MonoidHom.comp_apply,
      MonoidHom.comp_apply,
      show (MulSemiringAction.toRingAut Gal(AlgebraicClosure k / k) (AlgebraicClosure k)
        (AlgEquiv.autCongr e_alg g)) = (AlgEquiv.autCongr e_alg g).toRingEquiv from rfl,
      he_cyc_char g]
  have hcyc_set : (cycZpField K p : Set (AlgebraicClosure K)) =
      ((K_in_Ω ⊔ cycZp_in_Ω : IntermediateField k (AlgebraicClosure K)) :
        Set (AlgebraicClosure K)) := by
    ext x
    rw [← hfix_field_sup, SetLike.mem_coe, SetLike.mem_coe,
      IntermediateField.mem_fixedField_iff, cycZpField, IntermediateField.mem_fixedField_iff]
    constructor
    · intro hx g hg
      have hgK : ∀ r : K, g (algebraMap K (AlgebraicClosure K) r) =
          algebraMap K (AlgebraicClosure K) r := fun r ↦
        (IntermediateField.mem_fixingSubgroup_iff K_in_Ω g).mp hg.1 _ ⟨r, rfl⟩
      let g' : Gal(AlgebraicClosure K / K) := { g.toRingEquiv with commutes' := hgK }
      have hg'_mem : g' ∈ cycZpSubgroup K p := by
        rw [cycZpSubgroup, MonoidHom.mem_ker, cycAbsChar, MonoidHom.comp_apply,
          MonoidHom.comp_apply,
          show (MulSemiringAction.toRingAut Gal(AlgebraicClosure K / K) (AlgebraicClosure K) g') =
            g'.toRingEquiv from rfl]
        exact (hmem_H2_iff g).mp hg.2
      exact hx g' hg'_mem
    · intro hx g' hg'
      let g : Gal(AlgebraicClosure K / k) :=
        { g'.toRingEquiv with
          commutes' := fun r ↦ by
            rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
            exact g'.commutes (algebraMap k K r) }
      have hg1 : g ∈ H₁ := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        rintro _ ⟨r, rfl⟩
        exact g'.commutes r
      have hg2 : g ∈ H₂ := by
        rw [hmem_H2_iff]
        exact hg'
      exact hx g ⟨hg1, hg2⟩
  have he_mem : ∀ x ∈ cycZpField K p, e_alg x ∈ liftKInf k K p := by
    intro x hx
    have hx' : x ∈ K_in_Ω ⊔ cycZp_in_Ω := by rwa [← SetLike.mem_coe, ← hcyc_set]
    let S_sub : IntermediateField k (AlgebraicClosure K) :=
      (liftKInf k K p).comap e_alg.toAlgHom
    have hle : K_in_Ω ⊔ cycZp_in_Ω ≤ S_sub := by
      refine sup_le ?_ ?_
      · rintro _ ⟨y, rfl⟩
        change e_alg (algebraMap K (AlgebraicClosure K) y) ∈ liftKInf k K p
        have hy : ιK y ∈ liftToAlgClosure k K := by
          rw [← hrange_eq]
          exact ⟨y, rfl⟩
        exact (le_sup_left : liftToAlgClosure k K ≤ liftKInf k K p) hy
      · rintro _ ⟨z, hz, rfl⟩
        change e_alg (e_alg.symm z) ∈ liftKInf k K p
        rw [e_alg.apply_symm_apply]
        exact (le_sup_right : cycZpField k p ≤ liftKInf k K p) hz
    exact hle hx'
  have he_surj_mem : ∀ w ∈ liftKInf k K p, ∃ x ∈ cycZpField K p, e_alg x = w := by
    intro w hw
    let T_sub : IntermediateField k (AlgebraicClosure k) :=
      (K_in_Ω ⊔ cycZp_in_Ω).map e_alg.toAlgHom
    have hle : liftKInf k K p ≤ T_sub := by
      refine sup_le ?_ ?_
      · intro z hz
        rw [← hrange_eq] at hz
        obtain ⟨y, rfl⟩ := hz
        refine ⟨algebraMap K (AlgebraicClosure K) y,
          (le_sup_left : K_in_Ω ≤ K_in_Ω ⊔ cycZp_in_Ω) ⟨y, rfl⟩, rfl⟩
      · intro z hz
        refine ⟨e_alg.symm z,
          (le_sup_right : cycZp_in_Ω ≤ K_in_Ω ⊔ cycZp_in_Ω) ⟨z, hz, rfl⟩,
          e_alg.apply_symm_apply z⟩
    obtain ⟨x, hx, rfl⟩ := hle hw
    refine ⟨x, ?_, rfl⟩
    rwa [← SetLike.mem_coe, hcyc_set]
  let eCycHom : cycZpField K p →ₐ[k] liftKInf k K p :=
    { toFun := fun x ↦ ⟨e_alg x.1, he_mem x.1 x.2⟩
      map_one' := Subtype.ext (map_one e_alg)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e_alg _ _)
      map_zero' := Subtype.ext (map_zero e_alg)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e_alg _ _)
      commutes' := fun r ↦ Subtype.ext (by
        change e_alg (algebraMap k (AlgebraicClosure K) r) = algebraMap k (AlgebraicClosure k) r
        exact e_alg.commutes r) }
  have heCyc_bij : Function.Bijective eCycHom := by
    refine ⟨fun x y h ↦ Subtype.ext (e_alg.injective (congrArg Subtype.val h)), fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨x, hx, hxw⟩ := he_surj_mem w hw
    exact ⟨⟨x, hx⟩, Subtype.ext hxw⟩
  let eCyc : cycZpField K p ≃ₐ[k] liftKInf k K p := AlgEquiv.ofBijective eCycHom heCyc_bij
  have hgal_comm : ∀ (a b : cycZpField K p ≃ₐ[k] cycZpField K p), a * b = b * a := by
    intro a b
    let φ : (cycZpField K p ≃ₐ[k] cycZpField K p) →* (K ≃ₐ[k] K) × cycZpGal k p :=
      (galLiftKInfEquivProd k K p hdisj).toMonoidHom.comp (AlgEquiv.autCongr eCyc).toMonoidHom
    have hφ_inj : Function.Injective φ :=
      (galLiftKInfEquivProd k K p hdisj).injective.comp (AlgEquiv.autCongr eCyc).injective
    apply hφ_inj
    rw [map_mul, map_mul]
    apply Prod.ext
    · exact IsMulCommutative.is_comm.comm _ _
    · exact IsMulCommutative.is_comm.comm _ _
  let actInf : (K ≃ₐ[k] K) →* (cycZpField K p ≃ₐ[k] cycZpField K p) :=
    ((AlgEquiv.autCongr eCyc.symm).toMonoidHom.comp
      (galLiftKInfEquivProd k K p hdisj).symm.toMonoidHom).comp
      (MonoidHom.inl (K ≃ₐ[k] K) (cycZpGal k p))
  let toGalK (γ : cycZpGal K p) : cycZpField K p ≃ₐ[k] cycZpField K p :=
    { γ.toRingEquiv with
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply k K (cycZpField K p)]
        exact γ.commutes (algebraMap k K r) }
  have hact_mem : ∀ (σ : K ≃ₐ[k] K) (n : ℕ) (x : cycLevel K p n),
      actInf σ (x : cycZpField K p) ∈ cycLevel K p n := by
    intro σ n x
    change actInf σ (x : cycZpField K p) ∈ IntermediateField.fixedField (cycLevelSubgroup K p n)
    rw [IntermediateField.mem_fixedField_iff]
    intro γ hγ
    have hcomm : actInf σ * toGalK γ = toGalK γ * actInf σ := hgal_comm _ _
    have hcomm_x := congrArg (fun f : cycZpField K p ≃ₐ[k] cycZpField K p ↦ f (x : cycZpField K p))
      hcomm
    have hfix : γ (x : cycZpField K p) = x :=
      (IntermediateField.mem_fixedField_iff (cycLevelSubgroup K p n) _).mp x.2 γ hγ
    change toGalK γ (actInf σ x) = actInf σ x
    rw [← AlgEquiv.mul_apply, ← hcomm_x, AlgEquiv.mul_apply]
    change actInf σ (γ x) = actInf σ x
    rw [hfix]
  let actLevel (σ : K ≃ₐ[k] K) (n : ℕ) : cycLevel K p n ≃+* cycLevel K p n :=
    let toF : cycLevel K p n →+* cycLevel K p n :=
      { toFun := fun x ↦ ⟨actInf σ (x : cycZpField K p), hact_mem σ n x⟩
        map_one' := Subtype.ext (map_one (actInf σ))
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul (actInf σ) _ _)
        map_zero' := Subtype.ext (map_zero (actInf σ))
        map_add' := fun _ _ ↦ Subtype.ext (map_add (actInf σ) _ _) }
    let invF : cycLevel K p n →+* cycLevel K p n :=
      { toFun := fun x ↦ ⟨actInf σ⁻¹ (x : cycZpField K p), hact_mem σ⁻¹ n x⟩
        map_one' := Subtype.ext (map_one (actInf σ⁻¹))
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul (actInf σ⁻¹) _ _)
        map_zero' := Subtype.ext (map_zero (actInf σ⁻¹))
        map_add' := fun _ _ ↦ Subtype.ext (map_add (actInf σ⁻¹) _ _) }
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ Subtype.ext (by
        change (actInf σ⁻¹ * actInf σ) (x : cycZpField K p) = x
        rw [← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply])
      right_inv := fun x ↦ Subtype.ext (by
        change (actInf σ * actInf σ⁻¹) (x : cycZpField K p) = x
        rw [← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply])
      map_mul' := toF.map_mul
      map_add' := toF.map_add }
  let actLayer (σ : K ≃ₐ[k] K) (n : ℕ) : CycClassPPower K p n →* CycClassPPower K p n :=
    let f : ClassGroup (𝓞 (cycLevel K p n)) →* ClassGroup (𝓞 (cycLevel K p n)) :=
      (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (actLevel σ n))).toMonoidHom
    { toFun := fun x ↦ ⟨f x.1, by obtain ⟨m, hm⟩ := x.property; exact ⟨m, by rw [← map_pow, hm, map_one]⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
  let actSub (σ : K ≃ₐ[k] K) : unramIwasawaSubgroup K p →* unramIwasawaSubgroup K p :=
    { toFun := fun x ↦ ⟨fun n ↦ actLayer σ n (x.1 n), fun m n hmn ↦ by
        ext : 1
        let := cycLevelAlgebra (K := K) (p := p) hmn
        have : IsScalarTower K (cycLevel K p m) (cycLevel K p n) :=
          IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have : IsGalois (cycLevel K p m) (cycLevel K p n) :=
          IsGalois.tower_top_of_isGalois K (cycLevel K p m) (cycLevel K p n)
        have h := classGroupRelNormOfAlgebra_map (actLevel σ m) (actLevel σ n)
          (fun _ ↦ rfl) (x.1 n).1
        have hx := congrArg Subtype.val (x.2 hmn)
        dsimp only [actLayer]
        rw [cycClassNorm_val] at hx ⊢
        exact h.trans (by rw [hx]; rfl)⟩
      map_one' := by apply Subtype.ext; funext n; exact map_one (actLayer σ n)
      map_mul' := fun a b ↦ by apply Subtype.ext; funext n; exact map_mul (actLayer σ n) (a.1 n) (b.1 n) }
  have hact_comp : ∀ (σ₁ σ₂ : K ≃ₐ[k] K) (x : unramIwasawaSubgroup K p),
      actSub (σ₁ * σ₂) x = actSub σ₁ (actSub σ₂ x) := by
    intro σ₁ σ₂ x
    apply Subtype.ext; funext n; apply Subtype.ext
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (x.1 n).1
    change ((ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (actLevel (σ₁ * σ₂) n)))
        (x.1 n).1) =
      (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (actLevel σ₁ n)))
        ((ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (actLevel σ₂ n))) (x.1 n).1)
    rw [← hI, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1 =
      Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1)
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext (Subtype.ext (by
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe]
      change (actInf (σ₁ * σ₂) (z : cycZpField K p) : cycZpField K p) =
        actInf σ₁ (actInf σ₂ (z : cycZpField K p))
      rw [map_mul, AlgEquiv.mul_apply]))
  have hact_one : ∀ x : unramIwasawaSubgroup K p, actSub 1 x = x := by
    intro x
    apply Subtype.ext; funext n; apply Subtype.ext
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (x.1 n).1
    change (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (actLevel 1 n))) (x.1 n).1 = (x.1 n).1
    rw [← hI, ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    refine Ideal.ext fun z ↦ ?_
    rw [Ideal.mem_map_iff_of_surjective _ (NumberField.RingOfIntegers.mapRingEquiv _).surjective]
    have hfix : ∀ w : 𝓞 (cycLevel K p n),
        (NumberField.RingOfIntegers.mapRingEquiv (actLevel 1 n)) w = w := fun w ↦
      NumberField.RingOfIntegers.ext (Subtype.ext (by
        change (actInf 1 ((w : cycLevel K p n) : cycZpField K p) : cycZpField K p) = _
        rw [map_one, AlgEquiv.one_apply]))
    exact ⟨fun ⟨w, hw, hwx⟩ ↦ by simpa [← hwx, hfix w] using hw, fun hz ↦ ⟨z, hz, hfix z⟩⟩
  have hact_cont : ∀ σ : K ≃ₐ[k] K, Continuous (actSub σ) := fun σ ↦
    Continuous.subtype_mk (continuous_pi fun n ↦
      continuous_of_discreteTopology.comp ((continuous_apply n).comp continuous_subtypeVal)) _
  let hA := isProP_unramIwasawaSubgroup K p
  have hact_gal : ∀ (σ : K ≃ₐ[k] K) (γ : cycZpGal K p) (x : unramIwasawaMod K p),
      (⟨Additive.ofMul (actSub σ (γ • x.val.toMul))⟩ : unramIwasawaMod K p) =
        ⟨γ • (⟨Additive.ofMul (actSub σ x.val.toMul)⟩ : unramIwasawaMod K p).val⟩ := fun σ γ x ↦ by
    apply unramIwasawaMod.ext
    apply Additive.toMul.injective
    apply Subtype.ext
    funext n
    apply Subtype.ext
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (x.val.toMul.1 n).1
    change (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (actLevel σ n)))
        (cycZpGalSmulLayer K p n γ (x.val.toMul.1 n)).1 =
      (cycZpGalSmulLayer K p n γ ((actLayer σ n) (x.val.toMul.1 n))).1
    have hactLayer_val : ∀ z : CycClassPPower K p n,
        (actLayer σ n z).1 =
          ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv (actLevel σ n)) z.1 :=
      fun _ ↦ rfl
    rw [cycZpGalSmulLayer_val, cycZpGalSmulLayer_val, hactLayer_val, ← hI,
      ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0, ClassGroup.mulEquiv_mk0,
      ClassGroup.mulEquiv_mk0]
    congr 1; apply Subtype.ext
    change Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1) =
      Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom
        (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv _).toRingHom I.1)
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    apply RingHom.ext fun z ↦ NumberField.RingOfIntegers.ext (Subtype.ext (by
      simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe]
      have hcomm := congrArg (fun f : cycZpField K p ≃ₐ[k] cycZpField K p ↦
          f ((z : cycLevel K p n) : cycZpField K p)) (hgal_comm (actInf σ) (toGalK γ))
      change actInf σ ((cycZpGalToLevel K p n γ (z : cycLevel K p n) : cycLevel K p n) : cycZpField K p) =
        ((cycZpGalToLevel K p n γ ⟨actInf σ ((z : cycLevel K p n) : cycZpField K p),
          hact_mem σ n (z : cycLevel K p n)⟩ : cycLevel K p n) : cycZpField K p)
      rw [cycZpGalToLevel_apply, cycZpGalToLevel_apply]
      exact hcomm))
  let toAdd (σ : K ≃ₐ[k] K) : unramIwasawaMod K p →+ unramIwasawaMod K p :=
    { toFun := fun x ↦ ⟨Additive.ofMul (actSub σ x.val.toMul)⟩
      map_zero' := unramIwasawaMod.ext (Additive.toMul.injective (map_one (actSub σ)))
      map_add' := fun _ _ ↦
        unramIwasawaMod.ext (Additive.toMul.injective (map_mul (actSub σ) _ _)) }
  { toFun := fun σ ↦
      { toFun := toAdd σ
        map_add' := (toAdd σ).map_add
        map_smul' := fun r x ↦ by
          let := hA.completedGroupAlgebraModule (cycZpGal K p)
          have : ContinuousSMul (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p))
              (Additive (unramIwasawaSubgroup K p)) :=
            hA.continuousSMul_completedGroupAlgebraModule (cycZpGal K p)
          let f1 : TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p) →
              Additive (unramIwasawaSubgroup K p) := fun s ↦ (toAdd σ ⟨s • x.val⟩).val
          let f2 : TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p) →
              Additive (unramIwasawaSubgroup K p) := fun s ↦ s • (toAdd σ x).val
          have hcont_toAdd : Continuous (fun v : Additive (unramIwasawaSubgroup K p) ↦
              Additive.ofMul (actSub σ v.toMul)) :=
            continuous_ofMul.comp ((hact_cont σ).comp continuous_toMul)
          have hf1 : Continuous f1 := hcont_toAdd.comp (continuous_id.smul continuous_const)
          have hf2 : Continuous f2 := continuous_id.smul continuous_const
          have heq_on : ∀ s ∈ (Submodule.span ℤ_[p] (Set.range
              (TauCeti.completedGroupAlgebra.of ℤ_[p] (cycZpGal K p))) :
              Set (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p))), f1 s = f2 s := by
            intro s hs
            induction hs using Submodule.span_induction with
            | mem u hu =>
              obtain ⟨γ, rfl⟩ := hu
              dsimp only [f1, f2]
              rw [TauCeti.IsProP.completedGroupAlgebraModule_of_smul hA γ x.val,
                TauCeti.IsProP.completedGroupAlgebraModule_of_smul hA γ (toAdd σ x).val]
              exact congrArg unramIwasawaMod.val (hact_gal σ γ x)
            | zero =>
              change Additive.ofMul (actSub σ (Additive.toMul ((0 :
                  TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p)) • x.val))) = 0 • (toAdd σ x).val
              rw [zero_smul, zero_smul]
              exact Additive.toMul.injective (map_one (actSub σ))
            | add u v _ _ ihu ihv =>
              dsimp only [f1, f2] at ihu ihv ⊢
              rw [add_smul, add_smul, ← ihu, ← ihv]
              exact Additive.toMul.injective (map_mul (actSub σ) _ _)
            | smul a u _ ihu =>
              dsimp only [f1, f2] at ihu ⊢
              let : Module ℤ_[p] (Additive (unramIwasawaSubgroup K p)) :=
                Module.compHom _ (algebraMap ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p)))
              have : IsScalarTower ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p))
                  (Additive (unramIwasawaSubgroup K p)) :=
                IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
              have : ContinuousSMul ℤ_[p] (Additive (unramIwasawaSubgroup K p)) :=
                ⟨((continuous_algebraMap ℤ_[p] (TauCeti.completedGroupAlgebra ℤ_[p] (cycZpGal K p))).comp
                  continuous_fst).smul continuous_snd⟩
              let σAdd : Additive (unramIwasawaSubgroup K p) →+
                  Additive (unramIwasawaSubgroup K p) :=
                { toFun := fun v ↦ Additive.ofMul (actSub σ v.toMul)
                  map_zero' := Additive.toMul.injective (map_one (actSub σ))
                  map_add' := fun _ _ ↦ Additive.toMul.injective (map_mul (actSub σ) _ _) }
              have hpadic : ∀ (b : ℤ_[p]) (v : Additive (unramIwasawaSubgroup K p)),
                  σAdd (b • v) = b • σAdd v := fun b v ↦ by
                have hct1 : Continuous (fun q : ℤ_[p] ↦ σAdd (q • v)) :=
                  hcont_toAdd.comp (continuous_id.smul continuous_const)
                have hct2 : Continuous (fun q : ℤ_[p] ↦ q • σAdd v) :=
                  continuous_id.smul continuous_const
                exact congrFun (PadicInt.denseRange_intCast.equalizer hct1 hct2 (funext fun q ↦ by
                  change σAdd ((q : ℤ_[p]) • v) = (q : ℤ_[p]) • σAdd v
                  rw [Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_smul_eq_zsmul ℤ_[p]]
                  exact map_zsmul σAdd q v)) b
              rw [smul_assoc, smul_assoc]
              exact (hpadic a (u • x.val)).trans (congrArg (a • ·) ihu)
          have hdense := TauCeti.completedGroupAlgebra.dense_span_range_of ℤ_[p] (cycZpGal K p)
          have hfull := Continuous.ext_on hdense hf1 hf2 heq_on
          exact unramIwasawaMod.ext (congrFun hfull (cycPowerSeriesCoord K p r)) }
    map_one' := LinearMap.ext fun x ↦ unramIwasawaMod.ext (Additive.toMul.injective (hact_one _))
    map_mul' := fun σ₁ σ₂ ↦
      LinearMap.ext fun x ↦ unramIwasawaMod.ext (Additive.toMul.injective (hact_comp σ₁ σ₂ _)) }

/-! ##### Base change `O ⊗[ℤ_[p]] ℤ_[p]⟦X⟧ ≃ₐ[O] O⟦X⟧` and `isotypicQuotient` -/

/-- Canonical `O`-algebra equivalence `O ⊗[ℤ_[p]] ℤ_[p]⟦X⟧ ≃ₐ[O] O⟦X⟧` for any finite free
`ℤ_[p]`-algebra `O` (`[New.PadicIntegerRing O p]`). -/
noncomputable def baseChangePowerSeriesEquiv (O : Type*) (p : ℕ) [Fact p.Prime] [CommRing O]
    [New.PadicIntegerRing O p] :
    TensorProduct ℤ_[p] O ℤ_[p]⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  let gHom : ℤ_[p]⟦X⟧ →ₐ[ℤ_[p]] O⟦X⟧ :=
    { toFun := PowerSeries.map (algebraMap ℤ_[p] O)
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun r ↦ by
        rw [PowerSeries.algebraMap_eq, PowerSeries.map_C, PowerSeries.algebraMap_apply] }
  let toFun : TensorProduct ℤ_[p] O ℤ_[p]⟦X⟧ →ₐ[O] O⟦X⟧ :=
    Algebra.TensorProduct.lift (Algebra.ofId O O⟦X⟧) gHom fun _ _ ↦ Commute.all _ _
  let ι := Module.Free.ChooseBasisIndex ℤ_[p] O
  let b : Basis ι ℤ_[p] O := Module.Free.chooseBasis ℤ_[p] O
  let invFun : O⟦X⟧ → TensorProduct ℤ_[p] O ℤ_[p]⟦X⟧ := fun f ↦
    ∑ i : ι, (b i) ⊗ₜ[ℤ_[p]] (PowerSeries.mk fun n ↦ b.repr (PowerSeries.coeff n f) i)
  have hcoeff_tmul : ∀ (o : O) (g : ℤ_[p]⟦X⟧) (n : ℕ),
      PowerSeries.coeff n (toFun (o ⊗ₜ[ℤ_[p]] g)) = o * algebraMap ℤ_[p] O (PowerSeries.coeff n g) :=
    fun o g n ↦ by
      dsimp only [toFun]
      rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, PowerSeries.algebraMap_eq]
      change PowerSeries.coeff n (PowerSeries.C o * PowerSeries.map (algebraMap ℤ_[p] O) g) = _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  have hright : Function.RightInverse invFun toFun := fun f ↦ by
    ext n
    dsimp only [invFun]
    rw [map_sum, map_sum]
    have hterm : ∀ i : ι, PowerSeries.coeff n
        (toFun ((b i) ⊗ₜ[ℤ_[p]] (PowerSeries.mk fun k ↦ b.repr (PowerSeries.coeff k f) i))) =
        (b.repr (PowerSeries.coeff n f) i) • b i := fun i ↦ by
      rw [hcoeff_tmul, PowerSeries.coeff_mk, mul_comm, Algebra.smul_def]
    simp_rw [hterm]
    exact b.sum_repr (PowerSeries.coeff n f)
  have hleft : Function.LeftInverse invFun toFun := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul o g =>
      dsimp only [invFun]
      have hseries : ∀ i : ι,
          (PowerSeries.mk fun n ↦ b.repr (PowerSeries.coeff n (toFun (o ⊗ₜ[ℤ_[p]] g))) i) =
          (b.repr o i) • g := fun i ↦ by
        ext n
        rw [PowerSeries.coeff_mk, hcoeff_tmul, ← mul_comm, ← Algebra.smul_def, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
          mul_comm]
      calc ∑ i : ι, (b i) ⊗ₜ[ℤ_[p]]
            (PowerSeries.mk fun n ↦ b.repr (PowerSeries.coeff n (toFun (o ⊗ₜ[ℤ_[p]] g))) i)
          = ∑ i : ι, (b i) ⊗ₜ[ℤ_[p]] ((b.repr o i) • g) := by simp_rw [hseries]
        _ = ∑ i : ι, ((b.repr o i) • b i) ⊗ₜ[ℤ_[p]] g := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.smul_tmul]
        _ = (∑ i : ι, b.repr o i • b i) ⊗ₜ[ℤ_[p]] g := (TensorProduct.sum_tmul _ _ _).symm
        _ = o ⊗ₜ[ℤ_[p]] g := by rw [b.sum_repr]
    | add x y hx hy =>
      simp only [invFun] at hx hy ⊢
      rw [map_add]
      have hmk : ∀ i : ι,
          (PowerSeries.mk fun n ↦ b.repr (PowerSeries.coeff n (toFun x + toFun y)) i) =
          (PowerSeries.mk fun n ↦ b.repr (PowerSeries.coeff n (toFun x)) i) +
            (PowerSeries.mk fun n ↦ b.repr (PowerSeries.coeff n (toFun y)) i) := fun i ↦ by
        ext n
        simp only [map_add, PowerSeries.coeff_mk, Finsupp.coe_add, Pi.add_apply]
      simp_rw [hmk, TensorProduct.tmul_add, Finset.sum_add_distrib]
      rw [hx, hy]
  AlgEquiv.ofBijective toFun ⟨hleft.injective, hright.surjective⟩

/-- Wrapper for base-changed `O⟦X⟧`-module `O ⊗[ℤ_[p]] M`. -/
structure BaseChangeLambdaMod (O : Type*) (p : ℕ) (M : Type*) [Fact p.Prime] [CommRing O]
    [New.PadicIntegerRing O p] [AddCommGroup M] [Module ℤ_[p] M] where
  /-- Underlying tensor product element. -/
  val : TensorProduct ℤ_[p] O M

@[ext]
theorem BaseChangeLambdaMod.ext {O M : Type*} {p : ℕ} [Fact p.Prime] [CommRing O]
    [New.PadicIntegerRing O p] [AddCommGroup M] [Module ℤ_[p] M]
    {x y : BaseChangeLambdaMod O p M} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

theorem BaseChangeLambdaMod.val_injective {O M : Type*} {p : ℕ} [Fact p.Prime] [CommRing O]
    [New.PadicIntegerRing O p] [AddCommGroup M] [Module ℤ_[p] M] :
    Function.Injective (BaseChangeLambdaMod.val (O := O) (p := p) (M := M)) :=
  fun _ _ h ↦ BaseChangeLambdaMod.ext h

instance instAddCommGroupBaseChangeLambdaMod (O : Type*) (p : ℕ) (M : Type*) [Fact p.Prime]
    [CommRing O] [New.PadicIntegerRing O p] [AddCommGroup M] [Module ℤ_[p] M] :
    AddCommGroup (BaseChangeLambdaMod O p M) :=
  letI : Zero (BaseChangeLambdaMod O p M) := ⟨⟨0⟩⟩
  letI : Add (BaseChangeLambdaMod O p M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  letI : Neg (BaseChangeLambdaMod O p M) := ⟨fun x ↦ ⟨-x.val⟩⟩
  letI : Sub (BaseChangeLambdaMod O p M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  letI : SMul ℕ (BaseChangeLambdaMod O p M) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  letI : SMul ℤ (BaseChangeLambdaMod O p M) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  BaseChangeLambdaMod.val_injective.addCommGroup BaseChangeLambdaMod.val rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleLambdaBaseChangeLambdaMod (O : Type*) (p : ℕ) (M : Type*)
    [Fact p.Prime] [CommRing O] [New.PadicIntegerRing O p] [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] :
    Module O⟦X⟧ (BaseChangeLambdaMod O p M) :=
  let mulO (o₁ : O) : O →ₗ[ℤ_[p]] O := LinearMap.mulLeft ℤ_[p] o₁
  let smulF (f : ℤ_[p]⟦X⟧) : M →ₗ[ℤ_[p]] M :=
    { toFun := fun m ↦ f • m
      map_add' := fun _ _ ↦ smul_add f _ _
      map_smul' := fun a m ↦ by
        change f • (a • m) = a • (f • m)
        rw [← _root_.algebraMap_smul ℤ_[p]⟦X⟧ a m, ← mul_smul, mul_comm, mul_smul,
          _root_.algebraMap_smul ℤ_[p]⟦X⟧ a (f • m)] }
  let actHom : TensorProduct ℤ_[p] O ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]]
      TensorProduct ℤ_[p] O M →ₗ[ℤ_[p]] TensorProduct ℤ_[p] O M :=
    TensorProduct.lift
      { toFun := fun o₁ ↦
          { toFun := fun f ↦ TensorProduct.map (mulO o₁) (smulF f)
            map_add' := fun f₁ f₂ ↦ TensorProduct.ext (LinearMap.ext fun o₂ ↦
              LinearMap.ext fun m ↦ by
                change (o₁ * o₂) ⊗ₜ[ℤ_[p]] ((f₁ + f₂) • m) =
                  (o₁ * o₂) ⊗ₜ[ℤ_[p]] (f₁ • m) + (o₁ * o₂) ⊗ₜ[ℤ_[p]] (f₂ • m)
                rw [add_smul, TensorProduct.tmul_add])
            map_smul' := fun a f ↦ TensorProduct.ext (LinearMap.ext fun o₂ ↦
              LinearMap.ext fun m ↦ by
                change (o₁ * o₂) ⊗ₜ[ℤ_[p]] ((a • f) • m) = a • ((o₁ * o₂) ⊗ₜ[ℤ_[p]] (f • m))
                rw [← _root_.algebraMap_smul ℤ_[p]⟦X⟧ a f, smul_eq_mul, mul_smul,
                  _root_.algebraMap_smul ℤ_[p]⟦X⟧ a (f • m), TensorProduct.tmul_smul]) }
        map_add' := fun o₁ o₂ ↦ LinearMap.ext fun f ↦
          TensorProduct.ext (LinearMap.ext fun o₃ ↦ LinearMap.ext fun m ↦ by
            change ((o₁ + o₂) * o₃) ⊗ₜ[ℤ_[p]] (f • m) =
              (o₁ * o₃) ⊗ₜ[ℤ_[p]] (f • m) + (o₂ * o₃) ⊗ₜ[ℤ_[p]] (f • m)
            rw [add_mul, TensorProduct.add_tmul])
        map_smul' := fun a o₁ ↦ LinearMap.ext fun f ↦
          TensorProduct.ext (LinearMap.ext fun o₃ ↦ LinearMap.ext fun m ↦ by
            change ((a • o₁) * o₃) ⊗ₜ[ℤ_[p]] (f • m) = a • ((o₁ * o₃) ⊗ₜ[ℤ_[p]] (f • m))
            rw [smul_mul_assoc, TensorProduct.smul_tmul']) }
  have hact_tmul : ∀ (o₁ o₂ : O) (f : ℤ_[p]⟦X⟧) (m : M),
      actHom (o₁ ⊗ₜ[ℤ_[p]] f) (o₂ ⊗ₜ[ℤ_[p]] m) = (o₁ * o₂) ⊗ₜ[ℤ_[p]] (f • m) :=
    fun _ _ _ _ ↦ rfl
  letI : Module (TensorProduct ℤ_[p] O ℤ_[p]⟦X⟧) (BaseChangeLambdaMod O p M) :=
    { smul := fun r x ↦ ⟨actHom r x.val⟩
      one_smul := fun x ↦ BaseChangeLambdaMod.ext (by
        change actHom ((1 : O) ⊗ₜ[ℤ_[p]] (1 : ℤ_[p]⟦X⟧)) x.val = x.val
        induction x.val using TensorProduct.inductionOn with
        | tmul o m => rw [hact_tmul, one_mul, one_smul]
        | add a b ha hb => rw [map_add, ha, hb])
      mul_smul := fun r s x ↦ BaseChangeLambdaMod.ext (by
        change actHom (r * s) x.val = actHom r (actHom s x.val)
        induction r using TensorProduct.inductionOn with
        | tmul o₁ f₁ =>
          induction s using TensorProduct.inductionOn with
          | tmul o₂ f₂ =>
            induction x.val using TensorProduct.inductionOn with
            | tmul o₃ m =>
              rw [Algebra.TensorProduct.tmul_mul_tmul, hact_tmul, hact_tmul, hact_tmul,
                mul_assoc, mul_smul]
            | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
          | add a b ha hb =>
            rw [mul_add, map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply,
              map_add]
        | add a b ha hb =>
          rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb])
      smul_zero := fun _ ↦ BaseChangeLambdaMod.ext (map_zero _)
      smul_add := fun _ _ _ ↦ BaseChangeLambdaMod.ext (map_add _ _ _)
      add_smul := fun _ _ _ ↦ BaseChangeLambdaMod.ext (by
        change actHom (_ + _) _ = actHom _ _ + actHom _ _
        rw [map_add, LinearMap.add_apply])
      zero_smul := fun _ ↦ BaseChangeLambdaMod.ext (by
        change actHom 0 _ = 0
        rw [map_zero, LinearMap.zero_apply]) }
  Module.compHom (BaseChangeLambdaMod O p M)
    (baseChangePowerSeriesEquiv O p).symm.toAlgHom.toRingHom

/-- Submodule of `O ⊗[ℤ_[p]] M` spanned by `{ (1 ⊗ ρ g x) - C(χ g) • x }`. -/
noncomputable def isotypicSubmod (O : Type*) (p : ℕ) {G M : Type*} [Fact p.Prime] [CommRing O]
    [New.PadicIntegerRing O p] [Group G] [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (ρ : G →* (M →ₗ[ℤ_[p]⟦X⟧] M)) (χ : G →* Oˣ) :
    Submodule O⟦X⟧ (BaseChangeLambdaMod O p M) :=
  Submodule.span O⟦X⟧
    {⟨LinearMap.lTensor O ((ρ g).restrictScalars ℤ_[p]) x.val⟩ -
        (PowerSeries.C (χ g : O) : O⟦X⟧) • x |
      (g : G) (x : BaseChangeLambdaMod O p M)}

/-- Canonical `χ`-isotypic coinvariant quotient `(O ⊗[ℤ_[p]] M)_χ` as an `O⟦X⟧`-module. -/
abbrev isotypicQuotient (O : Type*) (p : ℕ) {G M : Type*} [Fact p.Prime] [CommRing O]
    [New.PadicIntegerRing O p] [Group G] [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (ρ : G →* (M →ₗ[ℤ_[p]⟦X⟧] M)) (χ : G →* Oˣ) :=
  BaseChangeLambdaMod O p M ⧸ isotypicSubmod O p ρ χ

end RestrictedRamificationModules

/-! ##### Canonical `LeopoldtAt K p` map -/

section Leopoldt

open IsDedekindDomain

/-- Canonical local unit completion embedding `ℤ_[p] ⊗[ℤ] Additive (𝓞 K)ˣ →ₗ[ℤ_[p]]
∀ v : {v : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∈ v.asIdeal},
Additive (TauCeti.padicCompletionUnits p (v.1.adicCompletionIntegers K))`. -/
noncomputable def leopoldtMap (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    TensorProduct ℤ (ℤ_[p]) (Additive (𝓞 K)ˣ) →ₗ[ℤ_[p]]
      ∀ v : {v : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∈ v.asIdeal},
        Additive (TauCeti.padicCompletionUnits p (v.1.adicCompletionIntegers K)) :=
  let locHom (v : {v : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∈ v.asIdeal}) :
      Additive (𝓞 K)ˣ →+ Additive (TauCeti.padicCompletionUnits p (v.1.adicCompletionIntegers K)) :=
    (MonoidHom.toAdditive <|
      (TauCeti.padicCompletionUnitsOf p (v.1.adicCompletionIntegers K)).comp
        (Units.map (algebraMap (𝓞 K) (v.1.adicCompletionIntegers K)).toMonoidHom))
  let globalHom : Additive (𝓞 K)ˣ →+
      ∀ v : {v : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∈ v.asIdeal},
        Additive (TauCeti.padicCompletionUnits p (v.1.adicCompletionIntegers K)) :=
    AddMonoidHom.pi locHom
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦
        { toFun := fun u ↦ r • globalHom u
          map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun z u ↦ by
            dsimp only [RingHom.id_apply]
            rw [map_zsmul]
            change r • (z : ℤ) • globalHom u = (z : ℤ) • r • globalHom u
            rw [← Int.cast_smul_eq_zsmul ℤ_[p] z (globalHom u),
              ← Int.cast_smul_eq_zsmul ℤ_[p] z (r • globalHom u), ← mul_smul, ← mul_smul, mul_comm] }
      map_add' := fun r s ↦ LinearMap.ext fun u ↦ add_smul r s (globalHom u)
      map_smul' := fun r s ↦ LinearMap.ext fun u ↦ mul_smul r s (globalHom u) }

/-- **Leopoldt's conjecture for `K` at `p`**: injectivity of the canonical `ℤ_p`-linear
map `ℤ_p ⊗_ℤ (𝓞 K)ˣ → ∏_{v ∣ p} \varprojlim_m (𝓞_{K_v}ˣ / (𝓞_{K_v}ˣ)^{p^m})`. -/
def LeopoldtAt (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] : Prop :=
  Function.Injective (leopoldtMap K p)

end Leopoldt

/-! #### Part 3d: Canonical `Prop` Bridges on Global Arithmetic Modules -/

section CanonicalBridges

open IsDiscreteValuationRing IsLocalRing PowerSeries

/-- Canonical `BS2_lead` Step 1 CFT + Pontryagin duality bridge relating `New.Selmer.shaOdd`,
`TwistedUnramSplitHom`, and the `e`-th Tate-twist coinvariants of `pSplitMinusIwasawaMod E 2`. -/
def ClassFieldIwasawaBridge (E : Type) [Field E] [New.CMFieldWithRoot5040 E]
    (g₀ : Gal(New.Ω/E)) : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : New.ThePrime 2 := ⟨⟩
  Module.Finite ℤ_[2]⟦X⟧ (unramIwasawaMod E 2) ∧
  Module.IsTorsion ℤ_[2]⟦X⟧ (unramIwasawaMod E 2) ∧
  (∀ {O : Type} [CommRing O] [New.PadicIntegerRing O 2] (e ν : ℕ), 1 ≤ e →
    let a : ℤ_[2] := ((cycGenVal E 2)⁻¹ : ℤ_[2]ˣ).val ^ e - 1
    Module.length O (TwistedUnramSplitHom 2 E O e ν g₀) ≤
      Module.length O
        (QuotSMulTop ((Polynomial.X - Polynomial.C a : ℤ_[2][X]) : ℤ_[2]⟦X⟧)
            (pSplitMinusIwasawaMod E 2) →ₗ[ℤ_[2]]
          New.QuotSpan ((2 : O) ^ ν))) ∧
  (∀ e : ℕ, 1 ≤ e →
    let a : ℤ_[2] := ((cycGenVal E 2)⁻¹ : ℤ_[2]ˣ).val ^ e - 1
    let d₂ : ℕ := Nat.log2 (NumberField.classNumber E) +
      4 * Module.finrank ℚ (NumberField.maximalRealSubfield E)
    ∃ f : (Fin d₂ → ℤ_[2]) →ₗ[ℤ_[2]]
        QuotSMulTop ((Polynomial.X - Polynomial.C a : ℤ_[2][X]) : ℤ_[2]⟦X⟧)
          (pSplitMinusIwasawaMod E 2),
      Function.Surjective f)

/-- Canonical `BS2_lead` Step 4.1 + 4.3 Kummer duality + `Ver` transfer + `W_2^-` divisibility bridge
between `minusIwasawaMod E 2` and `ramifiedProPGalMod (E⁺) 2 S'`. -/
def KummerTransferBridge (E : Type) [Field E] [New.CMFieldWithRoot5040 E]
    (S' : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 (NumberField.maximalRealSubfield E)))) :
    Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (TauCeti.Iwasawa.muInvariant ℤ_[2] (unramIwasawaMod E 2) = 0 →
    TauCeti.Iwasawa.muInvariant ℤ_[2]
      (ramifiedProPGalMod (NumberField.maximalRealSubfield E) 2 S') = 0) ∧
  ((∃ f : classGroupDirectLimitDual E 2 →ₗ[ℤ_[2]⟦X⟧] IotaTwist ℤ_[2] (unramIwasawaMod E 2),
      TauCeti.Iwasawa.IsPseudoIsomorphism f) →
    ∃ ds : List ℕ,
      (∀ d ∈ ds, 1 ≤ d) ∧
      ds.sum ≤ Module.finrank ℚ (NumberField.maximalRealSubfield E) ∧
      let P_prime : ℤ_[2][X] := (ds.map fun d ↦ (Polynomial.X + 1) ^ d - 1).prod
      TauCeti.Iwasawa.charPoly ℤ_[2] (minusIwasawaMod E 2) ∣
        P_prime *
          TauCeti.Iwasawa.charPoly ℤ_[2]
            (KummerTwist (ramifiedProPGalMod (NumberField.maximalRealSubfield E) 2 S')
              (cycGenVal E 2)))

end CanonicalBridges




