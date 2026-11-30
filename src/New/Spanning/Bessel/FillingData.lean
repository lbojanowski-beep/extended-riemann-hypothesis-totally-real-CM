module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Tactic.Monotonicity.Lemmas
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import New.UpperBound.Objects.Rows
public import New.Spanning.Bessel.LargeFunction
public import New.Spanning.Frames.RealPlaceGauge
public import New.Spanning.Unfolding.TowerSetup
import Lib.DiscreteSeries.Bessel.SchurBound
import Lib.DiscreteSeries.Character.FormalDegree
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.GLn.SchurModule.SchurNorm
import Lib.ClassField.RelativeDifferent
import New.Derivatives.Field.GeneralWeilData
import New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
import New.Spanning.Bessel.CutTailBound
import New.Spanning.Bessel.SchurBound
import New.Spanning.Frames.RealBandLimits
import New.Spanning.Unfolding.Climbing

/-!
# Filling data from admissible data, with Bessel systems at the real places

The filling theorem is stated for abstract data (`New.Filling`). This file builds such data from
admissible data D (`New.Data`). At each real place it constructs a Bessel system of the type fixed
by D. It then assembles these systems, the relevant primes and places, and the level `D.levelX 0`
into the filling data. It identifies that level with the preimage of the level K(M) of
`New.Filling.principalLevel`: here M = p₀ p₁, and K(M) includes a congruence modulo π.

## Main definitions and results

* `New.Data.exists_besselSystem`: the Bessel function at a real place, with its normalisation,
  Schur's bound, decay, cut and local bounds. That its coordinates are orthonormal is
  `New.BesselSystem.orthonormal`, in `New.Spanning.Bessel.Orthonormality`.
* `New.Data.filling`: the prime `New.Data.N`, the primes p₀, p₁ (field `levelPrime`) with their
  chosen places, the level `D.levelX 0` and a Bessel system at each infinite place.
* `New.Data.levelX_zero_eq_comap`: the level `D.levelX 0` is the preimage of the principal
  congruence subgroup K(M), that is `New.Filling.principalLevel`.

Notions from other files:
* `New.Data.piNIdele`: the principal finite idele of `π`, where `N = π π̄`; `New.Data.piNPlaces` is
  the set of places dividing `π`.
* `New.Data.piM`: the conjugate of the integer `D.piMBar` of norm `p₀ p₁`; the chosen places are its
  prime divisors.

## Relation to the literature

At a real place, integrals of a Bessel function on an indefinite unitary group against its
translates have Fourier transforms decaying beyond a band; the bounds themselves are proved in the
imported files. These integrals replace Petersson's J-Bessel kernel in showing that few translates
almost span the target forms. Rank one is classical, and Bessel kernels are studied for GL(n) and
GSp(4).

Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF
§10.22; Baruch, On Bessel distributions for quasi-split groups, 2001, and Bessel distributions for
GL(3) over the p-adics, 2004; Comtat et al., Effective Kuznetsov trace formula for GSp(4), 2025.
-/

@[expose] public section
open New New.IsBesselFunction

namespace New.General.Data

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`New.DiscreteSeries.IsSteep.exists_stationary_point`.
-/

section DifferentData

open Ideal NumberField IsDedekindDomain Real Polynomial NeZero IsCyclotomicExtension RingOfIntegers
open scoped nonZeroDivisors IntermediateField

variable {P : Parameters} (D : Data P)

private lemma moduleIsTorsionFree_of_inj {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    [IsDomain S] [Algebra R S] (h : Function.Injective (algebraMap R S)) :
    Module.IsTorsionFree R S :=
  ⟨fun r hr x y hxy ↦ by
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ (fun h0 ↦ hr.ne_zero (h (by simpa using h0))) hxy⟩

private lemma multiset_prod_eq_prod_toFinset_pow {M : Type*} [CommMonoid M] [DecidableEq M]
    (s : Multiset M) : s.prod = ∏ a ∈ s.toFinset, a ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      conv_lhs => rw [← Finset.mul_prod_erase s.toFinset (fun x ↦ x ^ s.count x) ha]
      conv_rhs => rw [← Finset.mul_prod_erase s.toFinset (fun x ↦ x ^ (a ::ₘ s).count x) ha]
      rw [Multiset.count_cons_self, ← mul_assoc, ← pow_succ']
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.2 (by simpa using ha), pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (fun h : x = a ↦ ha (h ▸ hx))]

private lemma adjoin_E₀_primitiveElt_eq_top (P : Parameters) (s : ℕ) :
    let _ : Algebra P.M' (P.E s) :=
      (IntermediateField.inclusion ((le_sup_left : P.M' ≤ P.M'').trans (P.M''_le_E s))).toAlgebra
    Algebra.adjoin (P.E₀ s) {algebraMap P.M' (P.E s) (P.primitiveElt : P.M')} = ⊤ := by
  let _ : Algebra P.M' (P.E s) :=
    (IntermediateField.inclusion ((le_sup_left : P.M' ≤ P.M'').trans (P.M''_le_E s))).toAlgebra
  rw [_root_.eq_top_iff]
  intro x _
  let αE : P.E s := algebraMap P.M' (P.E s) (P.primitiveElt : P.M')
  let S_sub : IntermediateField ℚ ℂ :=
    ((IntermediateField.adjoin (P.E₀ s) ({αE} : Set (P.E s))).restrictScalars ℚ).map
      (P.E_field s).val
  have hE₀_le : P.E₀_field s ≤ S_sub := fun a ha ↦
    ⟨algebraMap (P.E₀ s) (P.E s) ⟨a, ha⟩, IntermediateField.algebraMap_mem _ (⟨a, ha⟩ : P.E₀ s), rfl⟩
  have hM'_le : P.M' ≤ S_sub := by
    intro a ha
    have ha_mem : (⟨a, ha⟩ : P.M') ∈ Algebra.adjoin ℚ ({(P.primitiveElt : P.M')} : Set P.M') := by
      rw [P.adjoin_primitiveElt]; trivial
    have h_alg : algebraMap P.M' (P.E s) ⟨a, ha⟩ ∈
        (IntermediateField.adjoin (P.E₀ s) ({αE} : Set (P.E s))).restrictScalars ℚ := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha_mem
      · rintro _ rfl
        exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      · intro r
        have hr : algebraMap P.M' (P.E s) (algebraMap ℚ P.M' r) =
            algebraMap (P.E₀ s) (P.E s) (algebraMap ℚ (P.E₀ s) r) := rfl
        rw [hr]
        exact IntermediateField.algebraMap_mem _ _
      · intro u v _ _ hu hv
        rw [map_add]
        exact add_mem hu hv
      · intro u v _ _ hu hv
        rw [map_mul]
        exact mul_mem hu hv
    exact ⟨algebraMap P.M' (P.E s) ⟨a, ha⟩, h_alg, rfl⟩
  have hE_le : P.E_field s ≤ S_sub := by
    rw [P.E_field_eq_M''_sup_E₀]
    exact sup_le (sup_le hM'_le ((P.F₀_le_E₀ s).trans hE₀_le)) hE₀_le
  obtain ⟨z, hz, hzx⟩ := hE_le x.2
  have hmem_adjoin : x ∈ IntermediateField.adjoin (P.E₀ s) ({αE} : Set (P.E s)) :=
    Subtype.ext hzx ▸ hz
  have : Algebra.IsAlgebraic (P.E₀ s) (P.E s) := Algebra.IsAlgebraic.of_finite (P.E₀ s) (P.E s)
  rwa [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun y _ ↦ Algebra.IsAlgebraic.isAlgebraic y)]

private lemma natCast_n₀_mem_differentIdeal_E₀_E (P : Parameters) (s : ℕ) :
    (P.n₀ : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s)) := by
  let _ : Algebra P.M' (P.E s) :=
    (IntermediateField.inclusion ((le_sup_left : P.M' ≤ P.M'').trans (P.M''_le_E s))).toAlgebra
  exact Lib.RelativeDifferent.natCast_elementDiscr_mem_differentIdeal (adjoin_E₀_primitiveElt_eq_top P s)

private lemma map_differentIdeal_E₀_eq_span (P : Parameters) (s : ℕ) :
    (differentIdeal ℤ (𝓞 (P.E₀ s))).map (algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s))) =
      Ideal.span {P.relDifferentGen s * P.sqrtNegDInE s} := by
  let z₀ : 𝓞 (P.E₀ s) := P.zeta₀Int s
  have hz₀ : IsPrimitiveRoot z₀ (P.q₁ s) := P.isPrimitiveRoot_zeta₀Int
  have hz_val : IsPrimitiveRoot z₀.val (P.q₁ s) := hz₀.map_of_injective Subtype.val_injective
  have : IsCyclotomicExtension {P.q₁ s} ℚ ℚ⟮z₀.val⟯ :=
    hz_val.intermediateField_adjoin_isCyclotomicExtension _
  have h_gen : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ z₀.val) (P.q₁ s) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 hz_val
  set g : 𝓞 ℚ⟮z₀.val⟯ := h_gen.toInteger
  have h_map_adjoin :
      (differentIdeal ℤ (𝓞 ℚ⟮z₀.val⟯)).map (algebraMap (𝓞 ℚ⟮z₀.val⟯) (𝓞 (P.E₀ s))) =
        Ideal.span {(cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀} := by
    have h_cond : conductor ℤ g * differentIdeal ℤ (𝓞 ℚ⟮z₀.val⟯) =
        Ideal.span {aeval g (minpoly ℤ g).derivative} :=
      conductor_mul_differentIdeal ℤ ℚ _ g (adjoin_primitive_root_eq_top h_gen)
    have h_minpoly : cyclotomic (P.q₁ s) ℤ = minpoly ℤ g :=
      (cyclotomic_eq_minpoly h_gen one_le).trans (minpoly_coe g)
    have h_image : algebraMap (𝓞 ℚ⟮z₀.val⟯) (𝓞 (P.E₀ s)) g = z₀ := rfl
    rw [conductor_eq_top_of_adjoin_eq_top (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top h_gen),
      top_mul] at h_cond
    rw [h_cond, ← h_minpoly, map_span, Set.image_singleton, ← aeval_algebraMap_apply, h_image,
      ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
  have h_eval_dvd : (cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀ ∣ P.q₁ s := by
    set f : (𝓞 (P.E₀ s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))
    have h_root : f.eval z₀ = 0 := hz₀.isRoot_cyclotomic one_le
    obtain ⟨Q, hQ⟩ : f ∣ Polynomial.X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
    refine ⟨Q.eval z₀ * z₀, ?_⟩
    calc (P.q₁ s : 𝓞 (P.E₀ s)) =
          (Polynomial.X ^ P.q₁ s - 1 : (𝓞 (P.E₀ s))[X]).derivative.eval z₀ * z₀ := by
          simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz₀.pow_eq_one, ne]
      _ = f.derivative.eval z₀ * (Q.eval z₀ * z₀) := by simp [hQ, h_root, mul_assoc]
  let sqd₀ : 𝓞 (P.E₀ s) := algebraMap (𝓞 P.K) (𝓞 (P.E₀ s)) (QuadField.sqrtNegDInt P.d)
  have hsqd₀_dvd : sqd₀ ∣ P.d := by
    refine ⟨-sqd₀, ?_⟩
    rw [mul_neg, ← sq, ← map_pow, QuadField.sqrtNegDInt_sq, map_neg, map_natCast, neg_neg]
  have h_map_K :
      (differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E₀ s))) = Ideal.span {sqd₀} := by
    rw [(QuadField.different_eq_span_and_adjoin_betaK P.d).1, map_span, Set.image_singleton]
  have h_coprime : IsCoprime sqd₀ ((cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀) :=
    (P.coprime_q₁_d s).symm.cast.mono hsqd₀_dvd h_eval_dvd
  have h_coprime_diff :
      IsCoprime ((differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E₀ s))))
        ((differentIdeal ℤ (𝓞 ℚ⟮z₀.val⟯)).map (algebraMap (𝓞 ℚ⟮z₀.val⟯) (𝓞 (P.E₀ s)))) := by
    rwa [h_map_K, h_map_adjoin, isCoprime_span_singleton_iff]
  have h_dvd : Ideal.span {(cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀} ∣
      differentIdeal (𝓞 P.K) (𝓞 (P.E₀ s)) := by
    rw [← h_map_adjoin]
    exact IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ (𝓞 (P.E₀ s)) (𝓞 P.K)
      (𝓞 ℚ⟮z₀.val⟯) h_coprime_diff
  have h_root : aeval z₀ (cyclotomic (P.q₁ s) (𝓞 P.K)) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hz₀.isRoot_cyclotomic one_le
  have h_deriv : aeval z₀ (cyclotomic (P.q₁ s) (𝓞 P.K)).derivative =
      (cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀ := by
    rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
  have h_diff_K_E₀ : differentIdeal (𝓞 P.K) (𝓞 (P.E₀ s)) =
      Ideal.span {(cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀} :=
    (differentIdeal_eq_span_of_dvd P.K (adjoin_primitive_root_eq_top hz_val) _ h_root h_deriv
      h_dvd).1
  have : Module.IsTorsionFree (𝓞 P.K) (𝓞 (P.E₀ s)) :=
    moduleIsTorsionFree_of_inj fun a b hab ↦ RingOfIntegers.coe_injective
      ((algebraMap P.K (P.E₀ s)).injective (congrArg Subtype.val hab))
  have : Module.Finite (𝓞 P.K) (𝓞 (P.E₀ s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 P.K) (𝓞 (P.E₀ s))
  have h_diff_E₀ : differentIdeal ℤ (𝓞 (P.E₀ s)) =
      Ideal.span {(cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀ * sqd₀} := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.K) (𝓞 (P.E₀ s)),
      h_diff_K_E₀, h_map_K, Ideal.span_singleton_mul_span_singleton]
  rw [h_diff_E₀, Ideal.map_span, Set.image_singleton, map_mul]
  have h1 : algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s))
      ((cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀) = P.relDifferentGen s := by
    rw [← eval_map_apply, ← derivative_map, map_cyclotomic]
    have hz_map : algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s)) z₀ = P.zetaInt s := RingOfIntegers.ext rfl
    rw [hz_map]
  have h2 : algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s)) sqd₀ = P.sqrtNegDInE s := RingOfIntegers.ext rfl
  rw [h1, h2]

private lemma exists_excessIdeal_n₀ :
    ∃ K : Ideal (𝓞 D.E),
      Ideal.span {D.deltaE} = differentIdeal ℤ (𝓞 D.E) * K ∧ (P.n₀ : 𝓞 D.E) ∈ K := by
  have : Module.IsTorsionFree (𝓞 (P.E₀ D.towerExp)) (𝓞 D.E) :=
    moduleIsTorsionFree_of_inj fun a b hab ↦ RingOfIntegers.coe_injective
      ((algebraMap (P.E₀ D.towerExp) D.E).injective (congrArg Subtype.val hab))
  have : Module.Finite (𝓞 (P.E₀ D.towerExp)) (𝓞 D.E) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 (P.E₀ D.towerExp)) (𝓞 D.E)
  have hdvd : differentIdeal (𝓞 (P.E₀ D.towerExp)) (𝓞 D.E) ∣ Ideal.span {(P.n₀ : 𝓞 D.E)} :=
    Ideal.dvd_span_singleton.2 (natCast_n₀_mem_differentIdeal_E₀_E P D.towerExp)
  obtain ⟨K, hK⟩ := hdvd
  refine ⟨K, ?_, ?_⟩
  · have h_span_delta : Ideal.span {D.deltaE} =
        Ideal.span {(P.n₀ : 𝓞 D.E)} *
          Ideal.span {P.relDifferentGen D.towerExp * P.sqrtNegDInE D.towerExp} := by
      rw [Data.deltaE, show (P.n₀ : 𝓞 D.E) *
          (P.differentGenPhase D.towerExp *
            (P.relDifferentGen D.towerExp * P.sqrtNegDInE D.towerExp)) =
          P.differentGenPhase D.towerExp *
            ((P.n₀ : 𝓞 D.E) * (P.relDifferentGen D.towerExp * P.sqrtNegDInE D.towerExp)) by ring,
        Ideal.span_singleton_mul_left_unit P.isUnit_differentGenPhase,
        Ideal.span_singleton_mul_span_singleton]
    rw [h_span_delta, hK, ← map_differentIdeal_E₀_eq_span P D.towerExp,
      differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (P.E₀ D.towerExp)) (𝓞 D.E)]
    ac_rfl
  · have hmem : (P.n₀ : 𝓞 D.E) ∈ Ideal.span {(P.n₀ : 𝓞 D.E)} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [hK] at hmem
    exact Ideal.mul_le_right hmem

lemma deltaE_mem_different : D.deltaE ∈ differentIdeal ℤ (𝓞 D.E) := by
  obtain ⟨K, hK, -⟩ := D.exists_excessIdeal_n₀
  have hmem : D.deltaE ∈ Ideal.span {D.deltaE} := Ideal.subset_span (Set.mem_singleton _)
  rw [hK] at hmem
  exact Ideal.mul_le_left hmem

/-- Finite-adelic generator `δ_f = (j · α · ᾱ)⁻¹` of the different of `D.E / ℚ`. -/
noncomputable def deltaFin : (𝔸f D.E)ˣ :=
  (principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
    WeilData.α * star WeilData.α)⁻¹

lemma star_deltaFin : star D.deltaFin.val = -D.deltaFin.val := by
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have hx_val : x.val = algebraMap D.E (𝔸f D.E) (WeilData.j : D.E) *
      (WeilData.α : (𝔸f D.E)ˣ).val * star (WeilData.α : (𝔸f D.E)ˣ).val := rfl
  have hx_star : star x.val = -x.val := by
    rw [hx_val, star_mul', star_mul', star_algebraMap_finAdele, WeilData.star_j, map_neg,
      star_star]
    ring
  have h1 : star D.deltaFin.val * (-x.val) = (-D.deltaFin.val) * (-x.val) := by
    have hmul : D.deltaFin.val * x.val = 1 := x.inv_mul
    calc star D.deltaFin.val * (-x.val)
        = star D.deltaFin.val * star x.val := by rw [hx_star]
      _ = star (D.deltaFin.val * x.val) := (star_mul' _ _).symm
      _ = 1 := by rw [hmul, star_one]
      _ = (-D.deltaFin.val) * (-x.val) := by rw [neg_mul_neg]; exact hmul.symm
  have hunit : IsUnit (-x.val) := x.isUnit.neg
  exact hunit.mul_right_cancel h1

lemma uFin_mul_deltaFin : D.uFin.val * D.deltaFin.val = algebraMap D.E (𝔸f D.E) D.deltaE.val := by
  let p : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (D.deltaE : D.E) (RingOfIntegers.coe_ne_zero_iff.2 D.deltaE_ne_zero))
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have hu : D.uFin = p * x := rfl
  have hd : D.deltaFin = x⁻¹ := rfl
  rw [hu, hd, Units.val_mul, mul_assoc]
  have hxinv : x.val * (x⁻¹).val = 1 := x.mul_inv
  rw [hxinv, mul_one]
  rfl

private lemma multiplicity_le_of_dvd_ideal {E : Type} [Field E] [NumberField E]
    (w : FinPlace E) {I J : Ideal (𝓞 E)} (_hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hdvd : I ∣ J) :
    multiplicity w.asIdeal I ≤ multiplicity w.asIdeal J := by
  obtain ⟨K, rfl⟩ := hdvd
  have hfin : FiniteMultiplicity w.asIdeal (I * K) := FiniteMultiplicity.of_prime_left w.prime hJ
  rw [multiplicity_mul w.prime hfin]
  exact Nat.le_add_right _ _

lemma uFin_mem : (D.uFin : 𝔸f D.E) ∈ Ô D.E := by
  rw [mem_Ô]
  intro w
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have hu_w : D.uFin.val w = algebraMap D.E (LocField w) D.deltaE.val * x.val w := rfl
  have h_delta_ne : D.deltaE ≠ 0 := D.deltaE_ne_zero
  have h_span_ne : Ideal.span {D.deltaE} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 h_delta_ne
  have h_diff_ne : differentIdeal ℤ (𝓞 D.E) ≠ ⊥ := differentIdeal_ne_bot
  have h_le : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) ≤
      multiplicity w.asIdeal (Ideal.span {D.deltaE}) :=
    multiplicity_le_of_dvd_ideal w h_diff_ne h_span_ne
      (Ideal.dvd_span_singleton.2 D.deltaE_mem_different)
  have hv_delta : Valued.v (algebraMap D.E (LocField w) D.deltaE.val) =
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {D.deltaE}) : ℤ)) := by
    rw [v_algebraMap_eq_intValuation, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h_delta_ne]
  have hv_x : Valued.v (x.val w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) :=
    WeilData.self_dual w
  rw [hu_w, map_mul, hv_delta, hv_x, ← WithZero.exp_add]
  change WithZero.exp _ ≤ WithZero.exp 0
  rw [WithZero.exp_le_exp]
  omega

lemma genIndex_deltaFin : genIndex D.deltaFin.val = (NumberField.discr D.E).natAbs := by
  classical
  have hgen : genIndex D.deltaFin.val = finIdeleAbs D.deltaFin⁻¹ := by
    rw [genIndex_eq_inv_finIdeleAbs, ← map_inv]
  let x : (𝔸f D.E)ˣ := D.deltaFin⁻¹
  rw [hgen, show D.deltaFin⁻¹ = x from rfl, finIdeleAbs_apply]
  have hnorm_w (w : FinPlace D.E) :
      ‖x.val w‖ = (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) := by
    have hx_ne : x.val w ≠ 0 := by
      intro h0
      have h1 : x.val w * x⁻¹.val w = 1 := by
        rw [← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel]; rfl
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    rw [norm_locField_eq_q_zpow hx_ne,
      show Valued.v (x.val w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) from
        WeilData.self_dual w,
      WithZero.log_exp]
  simp_rw [hnorm_w]
  have hD_ne : differentIdeal ℤ (𝓞 D.E) ≠ ⊥ := differentIdeal_ne_bot
  let S : Finset (FinPlace D.E) := (finite_factors hD_ne).toFinset
  have hsupp : Function.mulSupport
      (fun w : FinPlace D.E ↦ (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ)) ⊆
      (S : Set (FinPlace D.E)) := by
    intro w hw
    simp only [Function.mem_mulSupport] at hw
    simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset]
    by_contra hnot
    have h0 : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) = 0 :=
      multiplicity_eq_zero_of_not_dvd hnot
    simp [h0] at hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  have hprod_nat : ∏ w ∈ S, w.q ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) =
      Ideal.absNorm (differentIdeal ℤ (𝓞 D.E)) := by
    have hfac : differentIdeal ℤ (𝓞 D.E) =
        ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) := by
      have hnf := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hD_ne)
      conv_lhs => rw [← hnf, multiset_prod_eq_prod_toFinset_pow]
      let f : {I // I ∈ (UniqueFactorizationMonoid.normalizedFactors
          (differentIdeal ℤ (𝓞 D.E))).toFinset} → FinPlace D.E := fun ⟨I, hI⟩ ↦
        ⟨I, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor I
          (Multiset.mem_toFinset.1 hI)),
          (UniqueFactorizationMonoid.prime_of_normalized_factor I
            (Multiset.mem_toFinset.1 hI)).ne_zero⟩
      have hS_eq : S = (UniqueFactorizationMonoid.normalizedFactors
          (differentIdeal ℤ (𝓞 D.E))).toFinset.attach.map
          ⟨f, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)⟩ := by
        ext w
        simp only [S, Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists, f]
        constructor
        · intro hdvd
          obtain ⟨I, hI, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
            hD_ne (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible hdvd
          exact ⟨I, Multiset.mem_toFinset.2 hI, by ext1; exact associated_iff_eq.mp hassoc.symm⟩
        · rintro ⟨I, hI, rfl⟩
          exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hI)
      rw [hS_eq, Finset.prod_map, ← Finset.prod_attach]
      refine Finset.prod_congr rfl fun ⟨I, hI⟩ _ ↦ ?_
      have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor I
        (Multiset.mem_toFinset.1 hI)
      have hmc : multiplicity I (differentIdeal ℤ (𝓞 D.E)) =
          Multiset.count (normalize I)
            (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 D.E))) :=
        UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible
      rw [normalize_eq] at hmc
      exact congrArg (I ^ ·) hmc.symm
    conv_rhs => rw [hfac, map_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [map_pow]
  have hcast : (∏ w ∈ S, (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ)) =
      ((∏ w ∈ S, w.q ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℕ) : ℝ) := by
    simp [zpow_natCast]
  rw [hcast, hprod_nat, NumberField.absNorm_differentIdeal D.E]

lemma selfDual_deltaFin :
    ∀ a : 𝔸f D.E, (∀ r : Ô D.E, ψf D.E ((r : 𝔸f D.E) * (-(D.deltaFin⁻¹).val * a)) = 1) ↔
      a ∈ Ô D.E := by
  intro a
  have h_iff : (∀ r : Ô D.E, ψf D.E ((r : 𝔸f D.E) * (-(D.deltaFin⁻¹).val * a)) = 1) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 D.E),
        algebraMap D.E (𝔸f D.E) d * (-(D.deltaFin⁻¹).val * a) ∈ Ô D.E := by
    simpa [Subtype.forall] using forall_ψf_mul_eq_one_iff (x := -(D.deltaFin⁻¹).val * a)
  rw [h_iff]
  have hv_inv (w : FinPlace D.E) :
      Valued.v ((D.deltaFin⁻¹).val w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) :=
    WeilData.self_dual w
  have h_diff_ne : differentIdeal ℤ (𝓞 D.E) ≠ ⊥ := differentIdeal_ne_bot
  constructor
  · intro h
    rw [mem_Ô]
    intro w
    obtain ⟨d, hd_mem, hd_notMem⟩ :
        ∃ d ∈ differentIdeal ℤ (𝓞 D.E), d ∉ w.asIdeal * differentIdeal ℤ (𝓞 D.E) := by
      by_contra! hle
      have heq : w.asIdeal * differentIdeal ℤ (𝓞 D.E) = differentIdeal ℤ (𝓞 D.E) :=
        le_antisymm Ideal.mul_le_right hle
      have h1 : w.asIdeal = 1 := (mul_eq_right₀ h_diff_ne).1 heq
      exact w.isPrime.ne_top (h1 ▸ Ideal.one_eq_top)
    have hd_ne : d ≠ 0 := fun h0 ↦ hd_notMem (by simp [h0])
    have h_span_ne : Ideal.span {d} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hd_ne
    have hdvd : differentIdeal ℤ (𝓞 D.E) ∣ Ideal.span {d} := Ideal.dvd_span_singleton.2 hd_mem
    obtain ⟨K, hK⟩ := hdvd
    have hK_not_dvd : ¬ w.asIdeal ∣ K := by
      intro ⟨L, hL⟩
      apply hd_notMem
      have h_le : Ideal.span {d} ≤ w.asIdeal * differentIdeal ℤ (𝓞 D.E) := by
        rw [hK, hL, mul_left_comm]
        exact Ideal.mul_mono_right Ideal.mul_le_left
      exact h_le (Ideal.subset_span (Set.mem_singleton d))
    have hfin : FiniteMultiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E) * K) :=
      FiniteMultiplicity.of_prime_left w.prime (hK ▸ h_span_ne)
    have hmult : multiplicity w.asIdeal (Ideal.span {d}) =
        multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) := by
      have h_eq0 : multiplicity w.asIdeal K = 0 := multiplicity_eq_zero_of_not_dvd hK_not_dvd
      rw [hK, multiplicity_mul w.prime hfin, h_eq0, add_zero]
    have hmem_w := (mem_Ô.1 (h d hd_mem)) w
    change Valued.v (algebraMap D.E (LocField w) d.val *
        (-((D.deltaFin⁻¹).val w) * a w)) ≤ 1 at hmem_w
    have hv_d : Valued.v (algebraMap D.E (LocField w) d.val) =
        WithZero.exp (-(multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ)) := by
      rw [v_algebraMap_eq_intValuation, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hd_ne,
        hmult]
    rw [map_mul, map_mul, Valuation.map_neg, hv_d, hv_inv w, ← mul_assoc, ← WithZero.exp_add,
      neg_add_cancel, WithZero.exp_zero, one_mul] at hmem_w
    exact hmem_w
  · intro ha d hd_mem
    rw [mem_Ô] at ha ⊢
    intro w
    change Valued.v (algebraMap D.E (LocField w) d.val *
        (-((D.deltaFin⁻¹).val w) * a w)) ≤ 1
    rcases eq_or_ne d 0 with rfl | hd_ne
    · simp
    have h_span_ne : Ideal.span {d} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hd_ne
    have h_le : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) ≤
        multiplicity w.asIdeal (Ideal.span {d}) :=
      multiplicity_le_of_dvd_ideal w h_diff_ne h_span_ne (Ideal.dvd_span_singleton.2 hd_mem)
    have hv_d : Valued.v (algebraMap D.E (LocField w) d.val) =
        WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {d}) : ℤ)) := by
      rw [v_algebraMap_eq_intValuation, HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hd_ne]
    rw [map_mul, map_mul, Valuation.map_neg, ← mul_assoc, hv_d, hv_inv w, ← WithZero.exp_add]
    have hprod_le : WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {d}) : ℤ) +
        (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ)) ≤ 1 := by
      change WithZero.exp _ ≤ WithZero.exp 0
      rw [WithZero.exp_le_exp]
      omega
    exact (mul_le_mul_of_nonneg_left (ha w) zero_le).trans (by simpa using hprod_le)

/-- Global denominator bound `c_W = P.n₀` for `D.uFin`. -/
noncomputable def cW (_ : Data P) : ℕ := P.n₀

lemma cW_pos (D : Data P) : 0 < D.cW := NeZero.pos P.n₀

lemma uFin_dvd_cW : (D.cW : 𝔸f D.E) * D.uFin⁻¹.val ∈ Ô D.E := by
  obtain ⟨K, hK_eq, hcW_mem⟩ := D.exists_excessIdeal_n₀
  have h_delta_ne : D.deltaE ≠ 0 := D.deltaE_ne_zero
  have h_span_ne : Ideal.span {D.deltaE} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 h_delta_ne
  have hK_ne : K ≠ ⊥ := fun h0 ↦ h_span_ne (by rw [hK_eq, h0, mul_bot])
  rw [mem_Ô]
  intro w
  let x : (𝔸f D.E)ˣ :=
    principalIdele (Units.mk0 (WeilData.j (E := D.E)) WeilData.j_ne_zero) *
      WeilData.α * star WeilData.α
  have hfin : FiniteMultiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E) * K) :=
    FiniteMultiplicity.of_prime_left w.prime (hK_eq ▸ h_span_ne)
  have hmult_delta : multiplicity w.asIdeal (Ideal.span {D.deltaE}) =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) + multiplicity w.asIdeal K := by
    rw [hK_eq, multiplicity_mul w.prime hfin]
  have hu_w : D.uFin.val w = algebraMap D.E (LocField w) D.deltaE.val * x.val w := rfl
  have hv_x : Valued.v (x.val w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E)) : ℤ) :=
    WeilData.self_dual w
  have hv_u : Valued.v (D.uFin.val w) =
      WithZero.exp (-(multiplicity w.asIdeal K : ℤ)) := by
    rw [hu_w, map_mul, v_algebraMap_eq_intValuation,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h_delta_ne, hmult_delta,
      hv_x, ← WithZero.exp_add]
    congr 1
    omega
  have hv_u_inv : Valued.v (D.uFin⁻¹.val w) =
      WithZero.exp (multiplicity w.asIdeal K : ℤ) := by
    have hmul : D.uFin⁻¹.val w * D.uFin.val w = 1 := by
      rw [← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl
    have hvmul := congrArg Valued.v hmul
    rw [map_mul, map_one, hv_u] at hvmul
    exact (eq_inv_of_mul_eq_one_left hvmul).trans (by rw [← WithZero.exp_neg, neg_neg])
  have hcW_ne : (D.cW : 𝓞 D.E) ≠ 0 := Nat.cast_ne_zero.2 D.cW_pos.ne'
  have hcW_span_ne : Ideal.span {(D.cW : 𝓞 D.E)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hcW_ne
  have hcW_le : multiplicity w.asIdeal K ≤
      multiplicity w.asIdeal (Ideal.span {(D.cW : 𝓞 D.E)}) :=
    multiplicity_le_of_dvd_ideal w hK_ne hcW_span_ne (Ideal.dvd_span_singleton.2 hcW_mem)
  have hv_cW : Valued.v ((D.cW : 𝔸f D.E) w) =
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {(D.cW : 𝓞 D.E)}) : ℤ)) := by
    change Valued.v (D.cW : LocField w) = _
    have hcW_coe : ((D.cW : 𝓞 D.E) : D.E) = (D.cW : D.E) := rfl
    rw [← map_natCast (algebraMap D.E (LocField w)), ← hcW_coe, v_algebraMap_eq_intValuation,
      HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hcW_ne]
  rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, hv_cW, hv_u_inv, ← WithZero.exp_add]
  change WithZero.exp _ ≤ WithZero.exp 0
  rw [WithZero.exp_le_exp]
  omega

private lemma n₀_le_constantBound (P : Parameters) : (P.n₀ : ℝ) ≤ P.constantBound := by
  rw [Parameters.constantBound]
  have h1 : (0 : ℝ) ≤ P.q₀ := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (P.degM'' + (P.degM'' : ℝ) ^ 2 + P.baseFrameBound) +
      P.baseFrameBound * (P.degM'' + ∑ k, P.baseFrameMult k) +
      |Real.log (|(NumberField.discr P.M' : ℝ)|)| +
      ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| := by
    have : (0 : ℝ) ≤ P.baseFrameBound := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ P.baseFrameBound := Nat.cast_nonneg _
    positivity
  linarith

lemma cW_le_b : (D.cW : ℝ) ≤ D.b := by
  have hcW : (D.cW : ℝ) ≤ P.constantBound := n₀_le_constantBound P
  have hC_pos : 0 ≤ P.constantBound := (Nat.cast_nonneg P.n₀).trans hcW
  have hlogB_pos : 0 < D.logB := by
    have : 1 ≤ D.logB := D.le_of_hasLogBound
    linarith
  have hlog_le : Real.log D.logB ≤ D.logB := by
    linarith [Real.log_le_sub_one_of_pos hlogB_pos]
  have hC_le_logB : P.constantBound ≤ D.logB := by
    have := D.constantBound_le
    linarith
  calc (D.cW : ℝ) ≤ P.constantBound := hcW
    _ ≤ D.logB := hC_le_logB
    _ ≤ Real.exp D.logB := by linarith [Real.add_one_le_exp D.logB]
    _ = D.b := rfl

/-- At every infinite place `v`, the purely imaginary different element `ϖ = D.deltaE` satisfies
`2 ≤ |ϖ|_v ≤ b`. -/
lemma apply_deltaE_mem_Icc (v : D.Φ) : v D.deltaE.val ∈ Set.Icc 2 D.b := by
  have hζ : IsPrimitiveRoot (v.embedding (P.ζ D.towerExp)) (P.q₁ D.towerExp) :=
    P.isPrimitiveRoot_zeta.map_of_injective v.embedding.injective
  set ξ : ℂ := v.embedding (P.ζ D.towerExp) ^ towerDeg D.towerExp
  have hξ : ξ ∈ primitiveRoots P.q₀ ℂ :=
    (mem_primitiveRoots one_le).2 (hζ.pow one_le (mul_comm P.q₀ (towerDeg D.towerExp)))
  set A : ℝ := ‖(cyclotomic P.q₀ ℂ).derivative.eval ξ‖
  have h_relDiff : v (P.relDifferentGen D.towerExp).val = A * towerDeg D.towerExp := by
    simp [← v.norm_embedding_eq, ← eval_map_apply, ← derivative_map,
      ← P.expand_towerDeg_cyclotomic, derivative_expand, hζ.norm'_eq_one NeZero.out, ξ, A]
  have hA_pos : 0 < A := by
    simpa [h_relDiff, NeZero.pos] using v.pos_iff.2 (P.relDifferentGen_ne_zero D.towerExp)
  have h_logA : |Real.log A| ≤ P.constantBound := by
    refine (Finset.single_le_sum
      (f := fun w : ℂ ↦ |Real.log ‖(cyclotomic P.q₀ ℂ).derivative.eval w‖|)
      (fun _ _ ↦ abs_nonneg _) hξ).trans ?_
    rw [Parameters.constantBound, ← add_assoc]
    exact le_add_of_nonneg_left (by positivity)
  have hA_lo : Real.exp (-P.constantBound) ≤ A := by
    rw [← Real.exp_log hA_pos]
    exact Real.exp_le_exp.2 (neg_le_of_abs_le h_logA)
  have hA_hi : A ≤ Real.exp P.constantBound := by
    rw [← Real.exp_log hA_pos]
    exact Real.exp_le_exp.2 (le_of_abs_le h_logA)
  have hdelta_eq : v D.deltaE.val = (P.n₀ : ℝ) * (A * (towerDeg D.towerExp : ℝ) * √P.d) := by
    have apply_eq_norm (x : D.E) : v x = ‖New.Φ v x‖ := by rw [← InfinitePlace.apply, mk_Φ]
    have h_sqrt : ‖New.Φ v (P.sqrtNegDInE D.towerExp).val‖ = √P.d := by simp
    have h_n0 : ‖New.Φ v ((P.n₀ : 𝓞 D.E) : D.E)‖ = (P.n₀ : ℝ) := by
      rw [show ((P.n₀ : 𝓞 D.E) : D.E) = (P.n₀ : D.E) from rfl, map_natCast, Complex.norm_natCast]
    have h_rel : ‖New.Φ v (P.relDifferentGen D.towerExp).val‖ = A * towerDeg D.towerExp := by
      rw [← apply_eq_norm, h_relDiff]
    rw [apply_eq_norm, Data.deltaE]
    simp only [map_mul, norm_mul, h_n0, P.norm_Φ_differentGenPhase, h_rel, h_sqrt, one_mul]
  have hn0_lo : (1 : ℝ) ≤ P.n₀ := by exact_mod_cast D.cW_pos
  have hn0_hi : (P.n₀ : ℝ) ≤ Real.exp P.constantBound :=
    (n₀_le_constantBound P).trans (by linarith [Real.add_one_le_exp P.constantBound])
  have htd_lo : D.x ^ 10 ≤ (towerDeg D.towerExp : ℝ) := by
    have hpow : D.x ^ 10 ≤ (2 : ℝ) ^ D.towerExp := D.le_of_hasLogBound
    have htd : (2 : ℝ) ^ D.towerExp ≤ (towerDeg D.towerExp : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (2 ^ D.towerExp) (by positivity)
    exact hpow.trans htd
  have htd_hi : (towerDeg D.towerExp : ℝ) ≤ D.b / D.x₁ := by
    have hb_pos : 0 < D.natB := by
      rw [← Nat.cast_pos (α := ℝ), ← D.exp_logB]
      exact Real.exp_pos D.logB
    have hdvd : D.q₁ * D.natX₁ ≤ D.natB := Nat.le_of_dvd hb_pos D.dvd_natB
    have hmul : (towerDeg D.towerExp : ℝ) * D.x₁ ≤ D.b := by
      have htd_q1 : towerDeg D.towerExp ≤ D.q₁ := Nat.le_mul_of_pos_left _ (NeZero.pos P.q₀)
      calc (towerDeg D.towerExp : ℝ) * D.x₁ ≤ (D.q₁ : ℝ) * D.x₁ := by gcongr
        _ = ((D.q₁ * D.natX₁ : ℕ) : ℝ) := by push_cast; rw [← D.exp_logX₁]
        _ ≤ (D.natB : ℝ) := by exact_mod_cast hdvd
        _ = D.b := D.exp_logB.symm
    exact (le_div_iff₀ (Real.exp_pos D.logX₁)).2 hmul
  have hsqd_lo : (1 : ℝ) ≤ √(P.d : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast P.d_prime.one_le
  have hsqd_hi : √(P.d : ℝ) ≤ Real.exp (2 * D.logX) := by
    rw [Real.sqrt_le_left (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    simpa [show (2 : ℝ) * (2 * D.logX) = 4 * D.logX by ring] using D.d_le
  have hC_pos : 0 ≤ P.constantBound := (Nat.cast_nonneg P.n₀).trans (n₀_le_constantBound P)
  have hC_le_X : 1e12 * P.constantBound ≤ D.logX := by
    have h1 := D.constantBound_le
    have h2 := D.mul_log_logB_le_logX
    have h3 : 0 ≤ Real.log D.logB := by linarith
    linarith
  have hX_ge : 10 ≤ D.logX := by
    have h1 : (59049 : ℝ) ≤ D.x := D.le_of_hasLogBound
    have h2 : Real.exp 10 ≤ 59049 := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 10 = Real.exp ((10 : ℕ) * (1 : ℝ)) := by norm_num
        _ = (Real.exp 1) ^ 10 := Real.exp_natCast_mul 10 1
        _ ≤ 3 ^ 10 := pow_le_pow_left₀ (Real.exp_nonneg 1) he 10
        _ = 59049 := by norm_num
    exact Real.exp_le_exp.1 (h2.trans h1)
  rw [hdelta_eq]
  constructor
  · have h_log2 : (2 : ℝ) ≤ Real.exp (10 * D.logX - P.constantBound) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
      exact h2e.trans (Real.exp_le_exp.2 (by linarith))
    calc (2 : ℝ) ≤ Real.exp (10 * D.logX - P.constantBound) := h_log2
      _ = 1 * (Real.exp (-P.constantBound) * D.x ^ 10 * 1) := by
          rw [Data.x, ← Real.exp_natCast_mul, one_mul, mul_one, ← Real.exp_add]
          ring_nf
      _ ≤ (P.n₀ : ℝ) * (A * (towerDeg D.towerExp : ℝ) * √P.d) := by gcongr
  · have h_exp_le : 2 * P.constantBound + 2 * D.logX ≤ D.logX₁ := by
      have := D.logX_le_logX₁
      linarith
    calc (P.n₀ : ℝ) * (A * (towerDeg D.towerExp : ℝ) * √P.d)
        ≤ Real.exp P.constantBound * (Real.exp P.constantBound * (D.b / D.x₁) * Real.exp (2 * D.logX)) := by
          gcongr
      _ = (Real.exp P.constantBound * Real.exp P.constantBound * Real.exp (2 * D.logX)) * D.b / D.x₁ := by
          ring
      _ = Real.exp (2 * P.constantBound + 2 * D.logX) * D.b / D.x₁ := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ D.x₁ * D.b / D.x₁ := by
          gcongr
          rw [Data.x₁, Real.exp_le_exp]
          exact h_exp_le
      _ = D.b := mul_div_cancel_left₀ _ (Real.exp_ne_zero D.logX₁)

/-- Unconditional inequality `c_W ≤ M * ‖Φ_v(ϖ)‖ / (2 π)` at every infinite place. -/
lemma cW_le_abs_realM (v : D.Φ) :
    (D.cW : ℝ) ≤ D.M * ‖New.Φ v D.deltaE.val‖ / (2 * Real.pi) := by
  have hv_norm : ‖New.Φ v D.deltaE.val‖ = v D.deltaE.val := by
    rw [← InfinitePlace.apply, New.PlaceEmbedding.mk_Φ]
  rw [hv_norm]
  have h2 : (2 : ℝ) ≤ v D.deltaE.val := (D.apply_deltaE_mem_Icc v).1
  have hcW : (D.cW : ℝ) ≤ D.b := D.cW_le_b
  have hM : D.b ^ 20 ≤ D.M := D.M_mem_Icc.1
  have hb4 : (4 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb_step : D.b ≤ D.b ^ 20 * 2 / (2 * Real.pi) := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    have hpow : D.b * 4 ≤ D.b ^ 20 := by
      have h4_le : (4 : ℝ) ≤ D.b ^ 19 :=
        hb4.trans (le_self_pow₀ (by linarith) (by norm_num))
      calc D.b * 4 ≤ D.b * D.b ^ 19 := by gcongr
        _ = D.b ^ 20 := by ring
    calc D.b = (D.b * 4) * 2 / 8 := by ring
      _ ≤ (D.b ^ 20) * 2 / (2 * Real.pi) := by gcongr
  calc (D.cW : ℝ) ≤ D.b := hcW
    _ ≤ D.b ^ 20 * 2 / (2 * Real.pi) := hb_step
    _ ≤ D.M * v D.deltaE.val / (2 * Real.pi) := by gcongr

end DifferentData

section BesselSystemExists

open MeasureTheory Matrix Finset Fintype _root_.New.Tower.Filling _root_.New.Tower.RealPlace
  _root_.New.Tower.DiscreteSeries _root_.New.Tower.Floors
  Norms.L2Operator CStarRing MatrixOrder ConjAct
open _root_.New.Tower (BesselSystem IsCutPair HasLocalBounds FullOrCut besselLength
  exists_isCutPair_besselAverage besselCut formalDegree_mul_volume_ball_le)

variable {P : Parameters} (D : Data P)

lemma card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- An orthonormal frame with the signs of `Y₀`. -/
noncomputable instance unitarySignFrameY : UnitarySignFrame D.shape (D.signsY 0 ·) :=
  Nonempty.some <|
  -- For a string of length `2 ϱ + 1`, `exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` asks
  -- for `ϱ + 1` minus signs.
  have ⟨p, hp_form, hp_unitary⟩ := Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix
    D.shape.generalBesselIndexEquiv (.id ℂ)
    one_pos ((D.negCount_gridSigns false 0 0).trans (by grind))
  ⟨{ matrix := (.mkOfMulEqOne _ _ (hp_unitary rfl))⁻¹
     gram_eq := by
       -- The two Gram matrices agree entry by entry.
       convert! hp_form
       simp [← ext_iff, gradedGram, Shape.generalBesselIndexEquiv, splitGram, middleGram, Fin.rev,
         Matrix.one_apply]
       lia
     mem_unitary := ⟨hp_unitary rfl, Units.inv_mul _⟩ }⟩

/-- The Schur matrices of weight `w`, written in an orthonormal basis for their Gram form, give a
continuous unitary representation of U(n), with n = `𝔰.κ`, which is conjugate to the transposed
Schur matrices of transposes and is irreducible: only scalars commute with it. If `u` is the
Harish-Chandra parameter of the weight `w`, then `dsCoeff`, the coefficient attached to `u`, is a
diagonal matrix coefficient of it, seen as operators by `besselValueRep`. -/
lemma exists_unitary_schur_rep {𝔰 : Shape} {w : Unit → ℕ → ℕ} {u : Unit → HCParam (n := 𝔰.κ) 1}
    (hu : IsHCParam w 0 u) :
    ∃ rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ,
      -- (a) `rep` is conjugate to the transposed Schur matrices of the transposes
      (∃ C : (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ)ˣ, ∀ h : U 1,
        C.val * (rep h).val = (schur w fun _ : Unit ↦ h.val.valᵀ)ᵀ * C.val) ∧
      -- (b) only scalars commute with `rep`
      (∀ M : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
        (∀ h : U 1, Commute M (rep h).val) → M ∈ Set.range (scalar (WeylIndex 𝔰.κ w))) ∧
      -- (c) continuity
      Continuous rep ∧
      -- (d) `dsCoeff` is a diagonal matrix coefficient
      ∃ v : EuclideanSpace ℂ (WeylIndex 𝔰.κ w), ∀ k : U 1,
        inner ℂ v ((_root_.New.DiscreteSeries.besselValueRep rep k).val v) = (u ()).dsCoeff k := by
  -- Write the positive definite Gram matrix as `star B * B` and conjugate the Schur matrices by
  -- `B`: adjointness for the Gram form becomes adjointness for the standard form.
  obtain ⟨_, ⟨B, rfl⟩, h_gram⟩ : ∃ b : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
      IsUnit b ∧ weylGramOver = star b * b :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp weylGramOver_posDef.isStrictlyPositive
  let φ :=
    MulSemiringAction.toAlgEquiv ℂ (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) (toConjAct B)
  have hφ (A : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) : φ A = B.val * A * B.val⁻¹ := by
    simp [φ, units_smul_def]
  have h_unitary (g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      φ (schur w fun _ : Unit ↦ g.val.val) ∈ unitaryGroup (WeylIndex 𝔰.κ w) ℂ := by
    -- The Schur matrix of a unitary `g` keeps the Gram form.
    have h_form : (schur w fun _ : Unit ↦ g.val.val)ᴴ *
        (weylGramOver * schur w fun _ : Unit ↦ g.val.val) = weylGramOver (R := ℂ) := by
      simpa [← U.inv_val_eq_conjTranspose] using GL.schur_conjTranspose_weylGram_schur .refl
        (κ := w) (fun _ : Unit ↦ g.val.val) (fun _ : Unit ↦ g.val.val)
    rw [mem_unitaryGroup_iff', hφ]
    simpa [h_gram, star_eq_conjTranspose, conjTranspose_nonsing_inv, mul_assoc] using
      congrArg (fun A ↦ B.valᴴ⁻¹ * A * B.val⁻¹) h_form
  let rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ :=
    .mk' (fun g ↦ ⟨φ (schur w fun _ : Unit ↦ g.val.val), h_unitary g⟩) (by simp [schur_mul_left])
  refine ⟨rep, ⟨star B, fun g ↦ ?_⟩, fun M hM ↦ ?_, ?_,
    .toLp 2 (B.val *ᵥ highestVector w u), fun k ↦ ?_⟩
  · -- `star B = weylGramOver * B⁻¹`, so this is adjointness for the Gram form.
    have h_adjoint : (weylGramOver * schur w fun _ : Unit ↦ g.val.val) =
        (schur w fun _ : Unit ↦ g.val.valᵀ)ᵀ * weylGramOver := weylGramOver_mul_schur (R := ℂ) _
    rw [h_gram] at h_adjoint
    simp [rep, hφ, ← mul_assoc, h_adjoint]
  · -- Schur's lemma for `φ.symm M`.
    obtain ⟨c, hc⟩ : φ.symm M ∈ Set.range (scalar (WeylIndex 𝔰.κ w)) :=
      mem_range_scalar_of_commute_schur fun g hg ↦ by
        simpa [rep] using! (hM (U.of isUnit_one (g ()) (by simp [hg]))).map φ.symm
    exact ⟨c, (φ.commutes c).symm.trans (φ.eq_symm_apply.mp hc)⟩
  · refine Continuous.subtype_mk ?_ h_unitary
    simp only [hφ]
    fun_prop
  · -- The coefficient at `B x`, with `x` the highest vector, is that of `x` for the Gram form: a
    -- product of principal minors of `k` in the decreasing order `p` of `u ()`, as is `dsCoeff` on
    -- this group.
    obtain ⟨p, hp⟩ := exists_equiv_decreasingPosition (hu ()).1
    set x : WeylIndex 𝔰.κ w → ℂ := highestVector w u with hx
    calc _ = star (B.val *ᵥ x) ⬝ᵥ φ (schur w fun _ : Unit ↦ k.val.val) *ᵥ B.val *ᵥ x :=
          dotProduct_comm _ _
      _ = x ⬝ᵥ weylGramOver *ᵥ (schur w fun _ : Unit ↦ k.val.val) *ᵥ x := by
          simp [hx, hφ, h_gram, star_mulVec, star_highestVector, dotProduct_mulVec, mul_assoc,
            star_eq_conjTranspose]
      _ = (u ()).dsCoeff k := by
          simpa [hx, weylRep, hp, highestVector, funext (hu.lowestKType_eq _),
            dsCoeff_of_mem_maxCompactU (hu.hasGap () 0) (k := ⟨k, _⟩) k.prop] using!
            weylRep_coeff_eq_prod_weightMinors (κ := w) (e := 0) (fun _ : Unit ↦ p) _

/-- If the parameter `D.paramW v` of the discrete series at the place `v` has entries of size at
most `3 a`, then Weyl's dimension polynomial at it is at most `b ^ (2 r ^ 2)`, where `a` and `b` are
the size parameters of D and `r` is the number of its row indices. -/
lemma weylDimensionPoly_paramW_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) ≤ D.b ^ (2 * D.r ^ 2) := by
  -- Each of the at most `r ^ 2` halved differences is at most `3 a ≤ b ^ 2`, and the denominator is
  -- at least one.
  have hb : 1 ≤ D.b ^ 2 := one_le_pow₀ D.le_of_hasLogBound
  have h_factor (i j : D.RowIndex) : |(D.paramW v i - D.paramW v j : ℝ) / 2| ≤ D.b ^ 2 := by
    rify at h_abs
    grw [abs_div, abs_sub, h_abs, h_abs, abs_two, add_self_div_two]
    exact D.le_of_hasLogBound
  have h_denom : (1 : ℝ) ≤ ∏ i ∈ Finset.range (Fintype.card D.RowIndex), ↑i.factorial :=
    Finset.one_le_prod₀ fun i _ ↦ mod_cast i.factorial_pos
  calc weylDimensionPoly (D.paramW v)
      ≤ ∏ i, ∏ j with D.paramW v j < D.paramW v i, |(D.paramW v i - D.paramW v j : ℝ) / 2| := by
        grw [weylDimensionPoly, le_abs_self (∏ _, _), ← h_denom, div_one]
        simp only [abs_prod, le_refl]
    _ ≤ ∏ _ : D.RowIndex, (D.b ^ 2) ^ D.r := by
        gcongr with i
        grw [h_factor, prod_const, card_filter_le, card_univ, card_rowIndex]
    _ = D.b ^ (2 * D.r ^ 2) := by
        rw [prod_const, card_univ, card_rowIndex, ← pow_mul, ← pow_mul, ← sq]

/-- The quotient of the volumes of U(k) and U(r) is at most `(b ^ r) ^ r`, where `k` and `r` are the
rank of X₀ and the number of row indices of D, and `b` is its size parameter. -/
lemma volU_div_volU_le : volU D.k / volU D.r ≤ (D.b ^ D.r) ^ D.r := by
  -- The quotient is a product of `r - k` numbers `i! / (2 π ^ (i + 1)) ≤ b ^ r`.
  have h_factor (i : ℕ) (hi : i < D.r) : (sphereDensity (i + 1) 1)⁻¹ ≤ D.b ^ D.r := by
    calc (sphereDensity (i + 1) 1)⁻¹ = i.factorial / (2 * Real.pi ^ (i + 1)) := by
          simp [sphereDensity, div_eq_mul_inv]
      _ ≤ (D.r : ℝ) ^ D.r := by
          grw [← show 1 ≤ 2 * Real.pi ^ (i + 1) by bound [Real.two_le_pi], div_one,
            Nat.factorial_le hi.le, Nat.factorial_le_pow, Nat.cast_pow]
      _ ≤ D.b ^ D.r := pow_le_pow_left₀ D.r.cast_nonneg D.le_of_hasLogBound _
  calc volU D.k / volU D.r = ∏ i ∈ Ico D.k D.r, (sphereDensity (i + 1) 1)⁻¹ := by
        rw [volU.eq_1 D.r, ← prod_range_mul_prod_Ico _ D.k_le_r, ← volU, prod_inv_distrib,
          div_mul_cancel_left₀ (volU_pos _).ne']
    _ ≤ ∏ _ ∈ Ico D.k D.r, D.b ^ D.r := by
        gcongr with i hi
        exact h_factor i (mem_Ico.1 hi).2
    _ ≤ (D.b ^ D.r) ^ D.r := by
        grw [prod_const, Nat.card_Ico, tsub_le_self]
        exact one_le_pow₀ D.le_of_hasLogBound

/-- The constant `towerScaledVolumeRatio` of the local bounds for the shape of D is at most
`b ^ (2 r ^ 2)`, where `b` is the size parameter of D and `r` the number of its row indices. -/
lemma scaledVolumeRatio_le : D.shape.towerScaledVolumeRatio ≤ D.b ^ (2 * D.r ^ 2) := by
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have h_pi : Real.pi ≤ D.b := D.le_of_hasLogBound
  have h_mul : (2 * D.shape.ϱ + 1) * D.k ≤ D.r ^ 2 := D.nat_le_of_hasLogBound
  grw [Shape.towerScaledVolumeRatio, show D.shape.k = D.k from D.card_X₀,
    show D.shape.r = D.r from D.card_rowIndex, D.volU_div_volU_le, h_pi, h_mul]
  exact le_of_eq (by ring)

/-- If every entry `D.paramW v i` has absolute value at most `3 * D.a`, then Weyl's dimension
polynomial at `D.paramW v`, times the constant `D.shape.towerScaledVolumeRatio` of the local bounds, is
at most `D.b ^ (4 r ^ 2)`, where `r = D.shape.r` is the rank of G₁. -/
lemma weylDimensionPoly_mul_scaledVolumeRatio_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) * D.shape.towerScaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
  have h_nonneg : 0 ≤ D.shape.towerScaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  grw [D.weylDimensionPoly_paramW_le v h_abs, D.scaledVolumeRatio_le,
    show D.shape.r = D.r from D.card_rowIndex, ← pow_add]
  exact le_of_eq (by ring)

/-- The entries of `D.paramW v`, twice the Harish-Chandra parameter at the place `v` of the discrete
series on G₁, have absolute value at most `3 a`, where `a = D.a` is a size parameter of D. -/
lemma abs_paramW_le (v : D.Φ) (i : D.RowIndex) : |D.paramW v i| ≤ ↑(3 * D.a) :=
  (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast D.nat_le_of_hasLogBound)

/-- Let `u ()`, indexed by the basis `D.shape.κ` of X₀, list twice the Harish-Chandra parameter of
the weight on the compact group U(X₀) that has `D.columnCount v h` columns of height `h` for each
`h` below the rank. Then the highest weight `lowestKType` attached to `u ()` is `D.columnCount v 1`
at one index `i` and `0` at the others, and the entries of `u ()` have absolute value at most
`3 * D.a`. Here the natural number `D.a` is a size parameter of the data D, the product
`D.natX * D.natB`. -/
lemma exists_lowestKType_eq_ite (v : D.Φ) {u : Unit → D.shape.κ → ℤ}
    (hu : IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u) :
    ∃ i : D.shape.κ,
      (∀ j : D.shape.κ, (toHCParam 1 (u ())).lowestKType j =
        ↑(if j = i then D.columnCount v 1 else 0 : ℕ)) ∧
      ∀ j : D.shape.κ, |u () j| ≤ ↑(3 * D.a) := by
  have h_card : card D.shape.κ = D.k := D.card_X₀
  -- The index `i` is the one at which `u` is largest.
  obtain ⟨i, hi⟩ := hu.exists_decreasingPosition_eq () card_pos
  have hk : D.k ≤ D.a := D.nat_le_of_hasLogBound
  -- Of the heights above `p` and below `k`, only height 1 has columns; so the sum vanishes
  -- unless `p = 0`.
  have h_column (p : ℕ) :
      ∑ q ∈ Ioo p (card D.shape.κ), D.columnCount v q = if p = 0 then D.columnCount v 1 else 0 := by
    rw [sum_eq_ite 1] <;> grind [columnCount]
  refine ⟨i, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h_position : decreasingPosition (u ()) j = 0 ↔ j = i := by
      grind [(hu ()).1, hu.eq_hcParameter () j]
    rw [hu.lowestKType_eq, diagramWeight_apply, rankAt, h_column]
    simp [h_position]
  · -- The entry at `j` is the Harish-Chandra value at the position of `j`.
    rw [hu.eq_hcParameter () j, hcParameter, diagramWeight_apply, h_column, Pi.zero_apply]
    grind [columnCount, decreasingPosition]

/-- The size inequalities `Floors.RealPlaceSizes`, under which cut Bessel functions have local
bounds, hold for `D.shape` with box radius `b ^ (6 n + 2)`, exponent `k - (3 n + 6)` and base
`b = D.b`. Here `D.shape` describes the hermitian space Y₀, the sum of some hyperbolic planes, a
space X₀ and a line; `n = D.shape.n` is the number of planes plus one and `k = D.shape.k` is the
rank of X₀. -/
lemma realPlaceSizes : RealPlaceSizes D.shape (D.b ^ (6 * D.shape.n + 2))
    (D.shape.k - (3 * D.shape.n + 6)) D.b := by
  have h_card : D.shape.k = D.k := D.card_X₀
  have h_room : 10 ^ 9 * D.shape.n ^ 3 + (3 * D.shape.n + 6) < D.shape.k :=
    h_card.ge.trans_lt' D.nat_lt_of_hasLogBound
  exact {
    rho_eq := rfl, k_eq := by omega, mul_cube_lt_s := by omega
    eight_mul_r_le_rho := D.le_of_hasLogBound.trans (le_self_pow₀ D.le_of_hasLogBound nofun)
    pow_seven_le_k := h_card.ge.trans' D.nat_le_of_hasLogBound
    ten_pow_le_varrho := D.nat_le_of_hasLogBound
    two_le_b := D.le_of_hasLogBound }

/-- An inequality of exponents of `b = D.b`, where `r` and `k` are the ranks of G₁ and U(X₀): the
loss `3 * (20 * (r + k) ^ 2)` in the lower bound for the period and the further `99 r ^ 2` allowed
for cutting the Bessel function add up to at most `400 r ^ 2`. -/
lemma exponent_add_le_mul_sq_r :
    3 * (20 * (D.shape.r + D.shape.k) ^ 2) + 99 * D.shape.r ^ 2 ≤ 400 * D.shape.r ^ 2 := by
  have hk : D.shape.k ≤ D.shape.r := D.card_X₀.trans_le (D.k_le_r.trans D.card_rowIndex.ge)
  nlinarith

/-- At an infinite place `v`, three times `D.liftWeight 0 v`, which is the weight of the character
of the lift of index `0` (the first one), plus the number `D.columnCount v 1` of columns of height 1
in the weight on X₀ is at most `b ^ 2`, where `b = D.b` is the size parameter of D. -/
lemma liftWeight_add_columnCount_le (v : D.Φ) :
    3 * (D.liftWeight 0 v : ℝ) + D.columnCount v 1 ≤ D.b ^ 2 := by
  have h_count : D.columnCount v 1 ≤ D.a := by grind [columnCount]
  grw [h_count]
  exact D.le_of_hasLogBound

/-- The ranks `r` of G₁ and `k` of U(X₀) and the bound `3 a` on the entries of the parameters
`D.paramW v` add up to at most `b ^ 3`, where `a` and `b` are the size parameters of D. -/
lemma rank_add_le_cube : D.shape.r + D.shape.k + (3 * D.a : ℕ) ≤ D.b ^ 3 := by
  have h_card : D.shape.k = D.k := D.card_X₀
  rw [h_card]
  exact D.le_of_hasLogBound

/-- For the ranks `r` of G₁ and `k` of U(X₀) and the size parameter `b` of D, the number `r ^ 7`,
which bounds from below the gaps of the Harish-Chandra parameters at the real places, is at least
`10 ^ 30` times the cube of `(r + k) ^ 2 log (b ^ 3)`. -/
lemma rank_sq_mul_log_le :
    10 ^ 30 * ((D.shape.r + D.shape.k) ^ 2 * (D.b ^ 3).log) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
  have h_card : D.shape.k = D.k := D.card_X₀
  rw [h_card]
  exact D.le_of_hasLogBound

open _root_.New.DiscreteSeries in
/-- Let `l` be a parameter of large gap, with coefficient `c_l` on G₁ and formal degree `deg`. If a
Bessel function `F` is fixed by convolution with `deg * c_l`, then each coordinate of `F` is fixed
by right convolution with the kernel `l.dsKernel`, carried over from `USign ε` by the frame. -/
lemma _root_.New.IsBesselFunction.integral_dsKernel_mul_eq_of_convolve_eq {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] [IsHermitianInvolution 𝔰.J₁] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (hF_fix : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (y : 𝔰.G₁) (j : I) :
    ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j = F y j := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  calc ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j := by
        simp [← integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j :=
        (eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j).symm
    _ = F y j := by rw [hF_fix]

/-- **Bessel functions at a real place**: for each infinite place `v : D.Φ` of the field of `D`
there is a Bessel system `B : BesselSystem D.shape D.b D.f`. Such a system is a full Bessel function
on the group G₁, the unitary group of the hermitian form of the shape `D.shape`, together with a cut
version of bounded support, and the two satisfy the bounds listed in `BesselSystem`. It is built for
the shape `D.shape` of the hermitian space Y₀ of `D`, with size parameter `D.b`, and the number
`D.f` of infinite places sets the rate of decay. Its type (`IsDiscreteSeriesBessel`) is
`(D.paramW v, D.columnCount v)`: the doubled parameter of the discrete series whose Bessel function
is the full function, and the numbers of columns of each height in the weight of the representation
on the values. -/
lemma exists_besselSystem (v : D.Φ) :
    ∃ B : BesselSystem D.shape D.b D.f, IsDiscreteSeriesBessel B (D.paramW v)
      (D.columnCount v) := by
  -- `F` is the normalised Bessel average `besselAverage` at a stationary point `x`; it is fixed by
  -- the kernel of the parameter `l`, and the second function of the system is its cut. The L² norm
  -- of `F` and the volume of balls give the local bounds of the cut.
  have : IsHermitianInvolution D.shape.J₁ := _root_.New.RealPlace.isHermitianInvolution_J₁
  -- The parameter `l` on `G₁`, in the frame of signs `ε`: size, gap and formal degree.
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let frame : _root_.New.DiscreteSeries.SignFrame D.shape.J₁ ε := D.unitarySignFrameY.toSignFrame
  let l : HCParam ε := toHCParam ε (D.paramW v)
  have h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a) := D.abs_paramW_le v
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  have h_deg : l.formalDegree = weylDimensionPoly (D.paramW v) :=
    (Orbital.harish_chandra_degree_and_orbital (h_gap.mono D.nat_le_of_hasLogBound)).1
  -- The representation on the values, with a unit vector `e` at which its coefficient is `dsCoeff`.
  obtain ⟨u, hu⟩ : ∃ u : Unit → D.shape.κ → ℤ, IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u :=
    ⟨_, isHCParam_hcParameter D.shape.κ _ 0⟩
  obtain ⟨rep, ⟨C, hC⟩, h_irred, h_cont, e, h_coef⟩ := exists_unitary_schur_rep hu
  have he : ‖e‖ = 1 := by
    have h_sq : ‖e‖ ^ 2 = 1 := by simpa using congrArg norm (h_coef 1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 h_sq
  -- A point `x` of length at most `b ^ (5 n)` where the volume of the unit ball is bounded by the
  -- L² norm of the average.
  obtain ⟨x, hx, h_volume⟩ : ∃ x : D.shape.G₁, besselLength x ≤ D.b ^ (5 * D.shape.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (D.b ^ (3 * (20 * (D.shape.r + D.shape.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : D.shape.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    obtain ⟨i, h_weight, h_abs_u⟩ := D.exists_lowestKType_eq_ite v hu
    obtain ⟨numbering, h_steep⟩ := D.exists_isSteep false
    have hu_gap : (toHCParam 1 (u ())).HasLargeGap (D.r ^ 7) := hu.hasGap () _
    -- At the stationary point the period is large.
    let τ : D.InitIndex 0 ⊕ Unit ≃ D.shape.κ := Equiv.swap (.inr ()) i
    have hτ_eq (j : D.shape.κ) : (toHCParam 1 (u ())).lowestKType j =
        if j = τ (.inr ()) then (D.columnCount v 1 : ℤ) else 0 := by
      have hτ_val : τ (.inr ()) = i := by simp [τ]
      rw [hτ_val]
      simpa [apply_ite Nat.cast] using h_weight j
    obtain ⟨x, hx, h_period⟩ := (h_steep v).exists_stationary_point τ
      (ha := hτ_eq) (hB := D.le_of_hasLogBound)
      (hb := D.liftWeight_add_columnCount_le v) (hb_rank := D.le_of_hasLogBound) (hl := h_gap)
      (hu := hu_gap) (hL := h_abs) (hK := h_abs_u) (hβ := D.le_of_hasLogBound)
      (h_rank := D.rank_add_le_cube) (h_excess := D.rank_sq_mul_log_le)
    refine ⟨x, hx, ?_⟩
    rw [pow_mul]
    exact besselBallVolume_le_of_period x h_cont h_gap (by positivity) h_coef h_period
  -- The normalised average `F` is fixed by the kernel and forms a cut pair with its cut.
  let I : Type := WeylIndex D.shape.κ fun _ : Unit ↦ D.columnCount v
  obtain ⟨c, F, hF_eq, hF_fix, h_tail⟩ : ∃ (c : ℝ) (F : C(D.shape.G₁, EuclideanSpace ℂ I)),
      (∀ y : D.shape.G₁, F y = c • besselAverage l rep x e y) ∧
      convolve F (fun g : D.shape.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair D.b D.f rep (FullOrCut.select F (besselCut D.b F)) :=
    exists_isCutPair_besselAverage h_gap h_abs D.f h_cont he h_volume hx
      (hb_large := D.le_of_hasLogBound) (hr := D.nat_le_of_hasLogBound)
      (hm := D.exponent_add_le_mul_sq_r) (hL_le := D.le_of_hasLogBound)
      (hf := D.nat_le_of_hasLogBound)
  have hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : D.shape.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P : ℝ) (hP : D.b ^ 5 ≤ P) :
      HasSchurBound F rep P (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P hF_fix
      (D.le_of_hasLogBound.trans hP)
  have h_const : l.formalDegree * D.shape.towerScaledVolumeRatio ≤ D.b ^ (4 * D.shape.r ^ 2) := by
    grw [h_deg, D.weylDimensionPoly_mul_scaledVolumeRatio_le v h_abs]
  -- The local bounds use the norm of the matrix coefficient of `F` and the volume of balls.
  obtain ⟨J, h_band⟩ : ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ,
      HasLocalBounds D.b (besselCut D.b F) l.formalDegree J := by
    have h_coeff : ∫⁻ g : D.shape.G₁, ‖quotientPairing F F g‖ₑ ^ 2 =
        .ofReal l.formalDegree⁻¹ * card I ^ 2 := by
      rw [← hF_norm]
      exact hF.lintegral_enorm_sq_integral_inner_translate h_gap h_tail.integrable hF_fix
    exact exists_hasLocalBounds_of_isCutBessel ⟨h_tail, D.realPlaceSizes, h_irred⟩ h_deg_pos
      h_coeff.le h_const (fun _ ↦ formalDegree_mul_volume_ball_le h_gap h_abs D.le_of_hasLogBound
        D.le_of_hasLogBound) D.nat_le_of_hasLogBound
  refine ⟨{
      Index := I, besselFn := FullOrCut.select F (besselCut D.b F),
      deg := l.formalDegree, deg_pos := h_deg_pos, rep := rep, isCutPair := h_tail,
      irreducible := h_irred, hasSchurBound := h_schur, eight_mul_rank_le := D.le_of_hasLogBound,
      bandLimit := J, hasLocalBounds := h_band }, {
      deg_eq := h_deg, exists_conj_rep_eq_schur := ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩,
      exists_eq_besselAverage :=
        ⟨c, x, e, fun y ↦ ⟨integrable_besselIntegrand x h_cont he h_gap y, hF_eq y⟩⟩,
      integral_dsKernel_mul := hF.integral_dsKernel_mul_eq_of_convolve_eq h_gap hF_fix }⟩

end BesselSystemExists

section FillingData

open Real _root_.New.Parameters _root_.New.General.Parameters Nat

variable {P : Parameters} (D : Data P)

/-- The prime `D.levelPrime i` divides an integral finite adele `r` (an element of `Ô D.E`) iff the
component of `r` has valuation less than 1 at each chosen place `w` above that prime (the type
`D.ChosenPlace i`) and at the conjugate place `star w`. -/
lemma natCast_levelPrime_dvd_iff (i : Fin 2) (r : Ô D.E) :
    ↑(D.levelPrime i) ∣ r ↔
      ∀ w : D.ChosenPlace i, Valued.v (r.val w) < 1 ∧ Valued.v (r.val (star w.val)) < 1 := by
  -- As the prime is unramified, it divides `r` iff `r` vanishes modulo every place above it.
  have h_red : ↑(D.levelPrime i) ∣ r ↔ ∀ w : FinPlace D.E,
    ↑(D.levelPrime i) ∈ w.asIdeal → Valued.v (r.val w) < 1 := by
    simpa using dvd_iff_reduceAt_eq_zero
      (intValuation_natCast_eq_exp_neg_one ·
        (not_dvd_q₁_mul_d_of_modEq_one (D.levelPrime_modEq_one i))) r
  refine h_red.trans ⟨fun h_vanish ⟨w, _, hw⟩ ↦ ⟨h_vanish w hw, h_vanish (star w) (by simpa)⟩,
    fun h_pairs w hw ↦ ?_⟩
  -- A place above the prime is chosen or is the conjugate of a chosen place.
  by_cases h_chosen : D.IsChosen w
  · exact (h_pairs ⟨w, h_chosen, hw⟩).1
  · have h_conj := (h_pairs ⟨star w, (isChosen_star_iff hw).2 h_chosen, by simpa⟩).2
    rwa [star_star] at h_conj

instance : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) where
  out := by
    -- Take logarithms and replace log 2 by a rational lower bound, which `D.le_of_hasLogBound` can
    -- compare.
    suffices h : 10 * D.logB ≤ D.ϱ * Real.log 2 by simpa [← le_log_iff_exp_le] using h
    grw [← log_two_gt_d9]
    norm_num
    exact D.le_of_hasLogBound

/-- The filling data `New.Filling` attached to the admissible data D. They record the prime N, the
idele of π (in the field `piN`), the primes p₀, p₁ with chosen places, `deltaE`, and Bessel systems
chosen from `New.Data.exists_besselSystem`. The type of the chosen systems is stated in
`New.Data.isDiscreteSeriesBessel_filling_besselSystem`. -/
noncomputable def filling : _root_.New.Tower.Filling D.E D.shape where
  N := D.N
  levelPrime := D.levelPrime
  piN := D.piNIdele
  deltaE := D.deltaE
  b := D.b
  chosenPlaces i := {w | D.piM ∈ w.asIdeal ∧ ↑(D.levelPrime i) ∈ w.asIdeal}
  fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
  sourceLevel := D.levelX 0
  classAut_eq_bot := D.classAut_levelX_zero_eq_bot
  besselSystem v := (D.exists_besselSystem v).choose
  piN_mul_star := mod_cast D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star.symm
  N_prime := D.N_prime
  N_split w := by
    by_cases hw : w ∈ D.piNPlaces
    · refine .inr ⟨D.isSplitLevel_piNPlaces.q_eq w hw, ?_⟩
      rw [D.isSplitSquarefree_piNIdele.v_apply,
        ite_eq_right (D.isSplitSquarefree_piNIdele.star_notMem w hw)]
    · exact .inl (by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right hw])
  piN_mem := coe_mem_Ô D.piN
  levelPrime_prime_and_ne i := ⟨D.levelPrime_prime i, D.nat_lt_of_hasLogBound.ne⟩
  le_levelPrime i := (D.levelPrime_mem i).1
  levelPrime_le i := (D.levelPrime_mem i).2
  chosenPlaces_q i w hw := D.q_eq_levelPrime hw.2
  chosenPlaces_injective := D.isConjApart_chosenPlace.injective
  star_notMem_chosenPlaces hw hw' := IsChosen.not_star hw.1 hw'.1
  M_dvd_iff r := by
    -- The primes `D.levelPrime 0` and `D.levelPrime 1` are distinct, so their product divides `r`
    -- iff both do.
    have h_prod : ↑(D.levelPrime 0 * D.levelPrime 1) ∣ r ↔ ∀ i : Fin 2, ↑(D.levelPrime i) ∣ r := by
      have h_cop : (D.levelPrime 0).Coprime (D.levelPrime 1) := by grind [coprime_primes, Data]
      simpa using ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨h₀, h₁⟩ ↦ h_cop.cast.mul_dvd h₀ h₁⟩
    rw [h_prod, Sigma.forall]
    exact forall_congr' fun i ↦ (D.natCast_levelPrime_dvd_iff i r).trans
      (forall_congr' fun w ↦ by simp)
  card_chosenPlaces := D.card_chosenPlace
  star_deltaE := D.star_deltaE
  deltaE_ne_zero' := D.deltaE_ne_zero
  deltaE_mem_different := D.deltaE_mem_different
  deltaFin := D.deltaFin
  star_deltaFin := D.star_deltaFin
  genIndex_deltaFin := D.genIndex_deltaFin
  selfDual_deltaFin := D.selfDual_deltaFin
  uFin := D.uFin
  uFin_mul_deltaFin := D.uFin_mul_deltaFin
  uFin_mem := D.uFin_mem
  cW := D.cW
  cW_pos := D.cW_pos
  uFin_dvd_cW := D.uFin_dvd_cW
  -- Each size inequality is compared on the logarithmic scale; `D.card_X₀` identifies the rank.
  ten_pow_five_le_varrho := D.nat_le_of_hasLogBound
  half_pow_le_inv_pow_six := by
                 rify [inv_pow]
                 exact D.le_of_hasLogBound
  mul_finrank_le_pow := by
             rify [finrank_eq_two_mul_card_infinitePlace, pow_mul']
             exact D.le_of_hasLogBound
  pow_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  k_le_f := D.card_X₀.trans_le D.nat_le_of_hasLogBound
  mul_rootDiscr_pow_le := by
                 rify [Shape.k, card_X₀]
                 exact D.le_of_hasLogBound
  numInfPlaces_le_div := D.le_of_hasLogBound
  k_le_b := (Nat.cast_le.2 D.card_X₀.le).trans D.le_of_hasLogBound
  rootDiscr_le_b := D.le_of_hasLogBound
  succ_le_b := D.le_of_hasLogBound
  thousand_le_b := D.le_of_hasLogBound
  one_le_b := D.le_of_hasLogBound
  M_le_b_pow := D.le_of_hasLogBound
  le_M := D.le_of_hasLogBound
  five_le_N := D.le_of_hasLogBound

/-- The Bessel system of `D.filling` at the infinite place `v` has type
`(D.paramW v, D.columnCount v)`: its full function is the Bessel function of the discrete series of
parameter `D.paramW v`, with values in the representation of U(X₀) of weight `D.columnCount v`. -/
lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    _root_.New.Tower.Filling.IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v)
      (D.columnCount v) :=
  (D.exists_besselSystem v).choose_spec

/-- The level of index `0`, `D.levelX 0`, is a level on the first hermitian space X₀ of the sequence
X_j of D. It is the preimage, under the embedding `inclHFin` of the finite adelic points of U(X₀) in
those of U(Y₀), of `New.Tower.Filling.principalLevel`, the level K(M) of the elements that satisfy the
congruence modulo π and reduce to 1 at the chosen places. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  -- Both sides say that `k` satisfies the congruence modulo `piN` and reduces to `1` at the chosen
  -- places; the left side also asks for `k ∈ stdLevel` (integrality), which the congruence
  -- contains.
  ext k
  -- The chosen places stay subtypes (`-Subtype.forall`), as the lemma on reductions is stated.
  simp [levelX, _root_.New.Tower.Filling.principalLevel, levelOf, Subgroup.mem_comap, funext_iff,
    Sigma.forall, D.filling.reduction_inclHFin_eq_one_iff,
    D.filling.inclHFin_mem_latticeStabilizer_iff, -Subtype.forall]
  exact ⟨fun ⟨⟨_, h_red⟩, h_cong⟩ ↦ ⟨h_cong, h_red⟩,
    fun ⟨h_cong, h_red⟩ ↦ ⟨⟨h_cong.1, h_red⟩, h_cong⟩⟩

end FillingData

end New.General.Data
