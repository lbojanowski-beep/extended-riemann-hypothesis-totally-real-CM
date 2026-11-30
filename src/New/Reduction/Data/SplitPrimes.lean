module

public import New.Reduction.Data.HeckeZeroFree
public import New.Reduction.Data.GeneralFieldsAndPlaces
import New.Reduction.KeyIdentity
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm

/-!
# Dirichlet Character Base Change and Split Residue-Class Sums

Base-changes Dirichlet characters `χ mod q` to finite-order Tate-thesis Hecke characters
`alpogeDirichletBaseChange K χ` on a number field `K`, bounds their conductors by `q 𝓞_K`,
evaluates their unramified coefficients, and defines the normalized ideal von Mangoldt sum
`splitResidueClass K q n` on the residue class `1 mod q` along with the splitting criterion
`isSplitCompletely_of_absNorm_eq_prime_of_not_dvd_discr`.
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  GroundTheory.Global TauCeti.GlobalNumberFields ArithmeticFunction DirichletCharacter LSeries
  Polynomial
open scoped NumberField Topology BigOperators ComplexConjugate AdicCompletionExtension
  nonZeroDivisors Classical

namespace New.General
open New

/-! ### Section 1: Base-change of Dirichlet characters to Hecke characters on `K` -/

/-- Pull back a Dirichlet character `χ : DirichletCharacter ℂ q` to a continuous Mathlib Hecke
character on `ℚ` via the canonical isomorphism `RayClassGroup ((q)·∞) ≃* (ZMod q)ˣ`. -/
def dirichletToRatHecke (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    NumberField.HeckeCharacter (𝓞 ℚ) ℚ where
  toFun c := χ (((ratModulusEquivZMod q (NeZero.ne q)
    (rayClassQuotient (ratModulus q (NeZero.ne q)) c) : (ZMod q)ˣ) : ZMod q))
  map_one' := by simp
  map_mul' x y := by simp
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun c ↦ ?_
    let R := raySubgroup (ratModulus q (NeZero.ne q))
    have hopen : IsOpen (R : Set (IdeleClassGroup (𝓞 ℚ) ℚ)) := isOpen_raySubgroup _
    have hU : IsOpen ((c * ·) '' (R : Set (IdeleClassGroup (𝓞 ℚ) ℚ))) :=
      (isOpenMap_mul_left c) _ hopen
    have hcU : c ∈ (c * ·) '' (R : Set (IdeleClassGroup (𝓞 ℚ) ℚ)) := ⟨1, R.one_mem, mul_one c⟩
    refine (continuousAt_const (y := χ (((ratModulusEquivZMod q (NeZero.ne q)
      (rayClassQuotient (ratModulus q (NeZero.ne q)) c) : (ZMod q)ˣ) : ZMod q)))).congr ?_
    filter_upwards [hU.mem_nhds hcU] with y hy
    rcases hy with ⟨r, hr, rfl⟩
    have hr_ker : rayClassQuotient (ratModulus q (NeZero.ne q)) r = 1 := by
      rw [← MonoidHom.mem_ker, ker_rayClassQuotient]
      exact hr
    simp [map_mul, hr_ker]

@[simp]
lemma dirichletToRatHecke_apply (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (c : IdeleClassGroup (𝓞 ℚ) ℚ) :
    dirichletToRatHecke q χ c = χ (((ratModulusEquivZMod q (NeZero.ne q)
      (rayClassQuotient (ratModulus q (NeZero.ne q)) c) : (ZMod q)ˣ) : ZMod q)) :=
  rfl

/-- Base-change of a Dirichlet character `χ mod q` to a finite-order Mathlib Hecke character on `K`
via the global idele-class norm `N_{K/ℚ} : C_K →ₜ* C_ℚ`. -/
def dirichletBaseChange (K : Type) [Field K] [NumberField K] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : NumberField.HeckeCharacter (𝓞 K) K where
  toFun c := dirichletToRatHecke q χ (ideleClassNormMap ℚ K c)
  map_one' := by simp
  map_mul' x y := by simp
  continuous_toFun := (dirichletToRatHecke q χ).continuous.comp (continuous_ideleClassNormMap ℚ K)

@[simp]
lemma dirichletBaseChange_apply (K : Type) [Field K] [NumberField K] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (c : IdeleClassGroup (𝓞 K) K) :
    dirichletBaseChange K χ c = dirichletToRatHecke q χ (ideleClassNormMap ℚ K c) :=
  rfl

lemma dirichletBaseChange_isFiniteOrder (K : Type) [Field K] [NumberField K] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : HeckeCharacterIsFiniteOrder (dirichletBaseChange K χ) := by
  refine ⟨Fintype.card (ZMod q)ˣ, Fintype.card_pos, fun c ↦ ?_⟩
  rw [dirichletBaseChange_apply, dirichletToRatHecke_apply, ← map_pow, ← Units.val_pow_eq_pow_val,
    pow_card_eq_one, Units.val_one, map_one]

/-- Tate-thesis (`GroundTheory.Global.HeckeCharacter K`) lift of `dirichletBaseChange K χ`. -/
def alpogeDirichletBaseChange (K : Type) [Field K] [NumberField K] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : GroundTheory.Global.HeckeCharacter K :=
  New.Tower.toAlpogeHecke (dirichletBaseChange K χ) (dirichletBaseChange_isFiniteOrder K χ)

lemma isFiniteOrderHecke_alpogeDirichletBaseChange (K : Type) [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    IsFiniteOrderHecke (alpogeDirichletBaseChange K χ) :=
  isFiniteOrderHecke_toAlpogeHecke _ _

@[simp]
lemma alpogeDirichletBaseChange_one (K : Type) [Field K] [NumberField K] {q : ℕ} [NeZero q] :
    alpogeDirichletBaseChange K (1 : DirichletCharacter ℂ q) = 1 := by
  ext c
  change ((New.Tower.toAlpogeHecke (dirichletBaseChange K (1 : DirichletCharacter ℂ q))
    (dirichletBaseChange_isFiniteOrder K 1) c : Circle) : ℂ) = 1
  rw [New.Tower.coe_toAlpogeHecke_apply, dirichletBaseChange_apply, dirichletToRatHecke_apply,
    MulChar.one_apply_coe]

lemma alpogeDirichletBaseChange_mul (K : Type) [Field K] [NumberField K] {q : ℕ} [NeZero q]
    (χ₁ χ₂ : DirichletCharacter ℂ q) :
    alpogeDirichletBaseChange K (χ₁ * χ₂) =
      alpogeDirichletBaseChange K χ₁ * alpogeDirichletBaseChange K χ₂ := by
  ext c
  change ((alpogeDirichletBaseChange K (χ₁ * χ₂) c : Circle) : ℂ) =
    ((alpogeDirichletBaseChange K χ₁ c : Circle) : ℂ) *
      ((alpogeDirichletBaseChange K χ₂ c : Circle) : ℂ)
  simp [alpogeDirichletBaseChange]

/-! ### Section 2: Conductor bound and local Euler coefficients of `alpogeDirichletBaseChange` -/

/-- The valuation of a nonzero natural number `q` in `v.adicCompletion K` equals
`exp (-multiplicity v.asIdeal (Ideal.span {(q : 𝓞 K)}))`. -/
private lemma valued_natCast_eq_exp_neg_multiplicity {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {q : ℕ} (hq : q ≠ 0) :
    Valued.v ((q : ℕ) : v.adicCompletion K) =
      WithZero.exp (-(multiplicity v.asIdeal (Ideal.span {(q : 𝓞 K)}) : ℤ)) := by
  have hcoe : ((q : ℕ) : v.adicCompletion K) = ((q : 𝓞 K) : v.adicCompletion K) :=
    (map_natCast (algebraMap (𝓞 K) (v.adicCompletion K)) q).symm
  rw [hcoe, HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v ((q : 𝓞 K) : K),
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ (by exact_mod_cast hq)]

/-- Local norm congruence: in a completion extension `w ∣ v₀` of `K / ℚ`, if `u ∈ 𝒪_wˣ` satisfies
`u ≡ 1 (mod q 𝒪_w)`, then `N_{K_w/ℚ_{v₀}}(u) ≡ 1 (mod q 𝒪_{v₀})`. -/
private lemma valued_norm_sub_one_le_of_sub_one_le {K : Type} [Field K] [NumberField K]
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v₀.asIdeal]
    (q : ℕ) {u : (w.adicCompletion K)ˣ} (hu1 : Valued.v (u : w.adicCompletion K) = 1)
    (huq : Valued.v ((u : w.adicCompletion K) - 1) ≤ Valued.v ((q : ℕ) : w.adicCompletion K)) :
    Valued.v (Algebra.norm (v₀.adicCompletion ℚ) (u : w.adicCompletion K) - 1) ≤
      Valued.v ((q : ℕ) : v₀.adicCompletion ℚ) := by
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have : Finite (𝓞 ℚ ⧸ v₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₀.ne_bot
  by_cases hq : q = 0
  · subst hq
    simp only [Nat.cast_zero, _root_.map_zero, nonpos_iff_eq_zero, Valuation.zero_iff,
      sub_eq_zero] at huq ⊢
    rw [huq, map_one]
  · let A := v₀.adicCompletionIntegers ℚ
    let B := w.adicCompletionIntegers K
    let K_v := v₀.adicCompletion ℚ
    let L_w := w.adicCompletion K
    have hqK : ((q : ℕ) : L_w) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have ha_le : Valued.v (((u : L_w) - 1) / (q : L_w)) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ huq zero_le
    let a : B := ⟨((u : L_w) - 1) / (q : L_w), by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact ha_le⟩
    let u_int : B := ⟨(u : L_w), by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hu1.le⟩
    have hu_eq : u_int = 1 + (q : A) • a := by
      apply Subtype.ext
      change (u : L_w) = B.subtype (1 + (q : A) • a)
      rw [map_add, map_one, Algebra.smul_def, map_mul, map_natCast, map_natCast]
      change (u : L_w) = 1 + (q : L_w) * (((u : L_w) - 1) / (q : L_w))
      rw [mul_div_cancel₀ _ hqK]
      ring
    -- `A` is a DVR (hence PID) and `B` is a finite torsion-free `A`-module, hence free.
    have : IsDiscreteValuationRing A := inferInstance
    have : IsPrincipalIdealRing A := inferInstance
    have : Module.Finite A B := adicCompletionIntegers_moduleFinite ℚ K v₀ w
    have : Module.IsTorsionFree A B := Module.IsTorsionFree.of_smul_eq_zero fun r x h ↦ by
      have hL : algebraMap K_v L_w (algebraMap A K_v r) * (x : L_w) = 0 := by
        have h' := congrArg B.subtype h
        simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply A B L_w,
          IsScalarTower.algebraMap_apply A K_v L_w] using h'
      rcases mul_eq_zero.mp hL with hr | hx
      · left
        exact IsFractionRing.injective A K_v
          ((map_eq_zero_iff _ (algebraMap K_v L_w).injective).mp hr)
      · right
        exact Subtype.ext hx
    have : Module.Free A B := Module.free_of_finite_type_torsion_free'
    let ι := Module.Free.ChooseBasisIndex A B
    let b : Module.Basis ι A B := Module.Free.chooseBasis A B
    -- Promote `b` to a `K_v`-basis of `L_w`.
    have hli : LinearIndependent K_v (fun i : ι ↦ (b i : L_w)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsec (i : ι) : ∃ n : A, ∃ d : A⁰, algebraMap A K_v (d : A) * c i = algebraMap A K_v n := by
        obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj A⁰ (c i)
        exact ⟨n, d, by rw [mul_comm]; exact hnd⟩
      choose num den hden using hsec
      let D : A⁰ := ∏ i : ι, den i
      have hD_mul (i : ι) : ∃ m : A, algebraMap A K_v (D : A) * c i = algebraMap A K_v m := by
        let D' : A := ∏ j ∈ Finset.univ.erase i, (den j : A)
        refine ⟨D' * num i, ?_⟩
        have hD_eq : (D : A) = D' * (den i : A) := by
          change A⁰.subtype (∏ j : ι, den j) = _
          rw [map_prod, mul_comm,
            Finset.mul_prod_erase Finset.univ (fun j ↦ (den j : A)) (Finset.mem_univ i)]
          rfl
        rw [hD_eq, map_mul, mul_assoc, hden i, ← map_mul]
      choose coeff hcoeff using hD_mul
      have hsumB : ∑ i : ι, coeff i • b i = 0 := by
        apply Subtype.val_injective
        change B.subtype (∑ i : ι, coeff i • b i) = 0
        rw [map_sum]
        have h0 := congrArg (fun x : L_w ↦ algebraMap K_v L_w (algebraMap A K_v (D : A)) * x) hc
        rw [mul_zero, Finset.mul_sum] at h0
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h0
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        dsimp only [L_w] at *
        rw [← mul_assoc, ← map_mul (algebraMap K_v (w.adicCompletion K)), hcoeff i]
        change ((algebraMap A B (coeff i) : B) : w.adicCompletion K) * (b i : w.adicCompletion K) =
          algebraMap K_v (w.adicCompletion K) (algebraMap A K_v (coeff i)) * (b i : w.adicCompletion K)
        rw [← IsScalarTower.algebraMap_apply A K_v (w.adicCompletion K),
          IsScalarTower.algebraMap_apply A B (w.adicCompletion K)]
        rfl
      have hcoeff0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeff hsumB
      intro i
      have hD_ne : algebraMap A K_v (D : A) ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A K_v)]
        exact nonZeroDivisors.ne_zero D.2
      have hci := hcoeff i
      rw [hcoeff0 i, _root_.map_zero] at hci
      exact (mul_eq_zero.mp hci).resolve_left hD_ne
    have hcard : Fintype.card ι = Module.finrank K_v L_w := by
      rw [← Module.finrank_eq_card_basis b]
      exact finrank_adicCompletionIntegers ℚ K v₀ w
    let b_K : Module.Basis ι K_v L_w := basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hb_K_apply (i : ι) : b_K i = (b i : L_w) := by
      simp [b_K]
    -- The matrix of left multiplication by `x : B` on `b_K` is the image of its matrix on `b`.
    have hmat (x : B) :
        Algebra.leftMulMatrix b_K (x : L_w) =
          (Algebra.leftMulMatrix b x).map (algebraMap A K_v) := by
      apply Matrix.ext; intro i j
      have hrep : (x : L_w) * b_K j =
          ∑ k : ι, algebraMap A K_v (Algebra.leftMulMatrix b x k j) • b_K k := by
        have hB := (b.sum_repr (x * b j)).symm
        have hL := congrArg B.subtype hB
        rw [map_mul, map_sum] at hL
        rw [hb_K_apply]
        refine hL.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [Algebra.smul_def, map_mul, Algebra.smul_def, hb_K_apply, Algebra.leftMulMatrix_apply,
          LinearMap.toMatrix_apply]
        change ((algebraMap A B (b.repr (x * b j) k) : B) : L_w) * (b k : L_w) =
          algebraMap K_v L_w (algebraMap A K_v (b.repr (x * b j) k)) * (b k : L_w)
        rw [← IsScalarTower.algebraMap_apply A K_v L_w, IsScalarTower.algebraMap_apply A B L_w]
        rfl
      rw [Algebra.leftMulMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
      change b_K.repr ((x : L_w) * b_K j) i = _
      rw [hrep, map_sum]
      change Finsupp.applyAddHom i (∑ k, _) = _
      rw [map_sum]
      simp only [map_smul, b_K.repr_self, Finsupp.applyAddHom_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    have hnorm_eq (x : B) :
        Algebra.norm K_v (x : L_w) = algebraMap A K_v (Algebra.norm A x) := by
      rw [Algebra.norm_eq_matrix_det b_K, Algebra.norm_eq_matrix_det b, hmat x,
        ← RingHom.mapMatrix_apply, RingHom.map_det]
    -- Reduce `Algebra.norm A u_int` modulo `(q : A)` to get `1`.
    let I : Ideal A := Ideal.span {(q : A)}
    let π : A →+* A ⧸ I := Ideal.Quotient.mk I
    have hπq : π (q : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hdet1 : π (Algebra.norm A u_int) = 1 := by
      rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, hu_eq, map_add, map_one, map_smul]
      have hmap1 : π.mapMatrix (1 + (q : A) • Algebra.leftMulMatrix b a) =
          (1 : Matrix ι ι (A ⧸ I)) := by
        apply Matrix.ext; intro i j
        by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.one_apply, hij, hπq]
      rw [hmap1, Matrix.det_one]
    have hmemI : Algebra.norm A u_int - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hdet1, map_one, sub_self]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmemI
    have hsub : Algebra.norm K_v (u : L_w) - 1 = ((q : ℕ) : K_v) * (c : K_v) := by
      have h1 : (Algebra.norm A u_int - 1 : A) = (q : A) * c := hc
      have h2 := congrArg (algebraMap A K_v) h1
      rw [map_sub, map_one, map_mul, ← hnorm_eq u_int, map_natCast] at h2
      exact h2
    rw [hsub, map_mul]
    exact mul_le_of_le_one_right zero_le c.2

/-- The conductor of `alpogeDirichletBaseChange K χ` divides `(q) 𝓞_K`. -/
theorem conductor_alpogeDirichletBaseChange_dvd (K : Type) [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (alpogeDirichletBaseChange K χ).conductor ∣ Ideal.span {(q : 𝓞 K)} := by
  have hq : q ≠ 0 := NeZero.ne q
  have hspan_ne : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq
  rw [← (alpogeDirichletBaseChange K χ).map_idealLevel_le_ker_iff hspan_ne]
  rintro _ ⟨x, hx, rfl⟩
  rw [MonoidHom.mem_ker]
  apply Subtype.ext
  rw [Circle.coe_one, alpogeDirichletBaseChange, New.Tower.coe_toAlpogeHecke_toIdele,
    dirichletBaseChange_apply, dirichletToRatHecke_apply]
  -- Show `ideleNormMap ℚ K (ofFinite x)` lies in `ideleCongruenceSubgroup (ratModulus q hq)`.
  set y : IdeleGroup (𝓞 ℚ) ℚ := ideleNormMap ℚ K (IdeleGroup.ofFinite x)
  have hy_mem : y ∈ ideleCongruenceSubgroup (ratModulus q hq) := by
    rw [mem_ideleCongruenceSubgroup_iff]
    have hcoord_ofFinite (w : HeightOneSpectrum (𝓞 K)) :
        w.ideleFiniteCoord (IdeleGroup.ofFinite x) = IdeleGroup.finiteComponent w x := by
      apply Units.ext
      rw [HeightOneSpectrum.coe_ideleFiniteCoord]
      exact congrArg (fun u : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ (u : FiniteAdeleRing (𝓞 K) K) w)
        (IdeleGroup.toFinite_ofFinite x)
    have hx_w (w : HeightOneSpectrum (𝓞 K)) :
        Valued.v (w.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.adicCompletion K) = 1 ∧
        Valued.v ((w.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.adicCompletion K) - 1) ≤
          Valued.v ((q : ℕ) : w.adicCompletion K) := by
      have hm := IdeleGroup.mem_finiteLevel.mp hx w
      rw [← hcoord_ofFinite w, mem_unitsLevel] at hm
      exact ⟨hm.1, hm.2.trans_eq (valued_natCast_eq_exp_neg_multiplicity w hq).symm⟩
    refine ⟨fun v₀ _ ↦ ?_, fun v₀ hv₀ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [ideleFiniteCoord_ideleNormMap, ← Units.coeHom_apply, map_finprod _ (Set.toFinite _),
        map_finprod _ (Set.toFinite _)]
      refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
      have : Finite (𝓞 K ⧸ w.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.1.ne_bot
      have : Finite (𝓞 ℚ ⧸ v₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₀.ne_bot
      have hval : Valued.v (Algebra.norm (v₀.adicCompletion ℚ)
          (w.1.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.1.adicCompletion K)) =
          Valued.v (w.1.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.1.adicCompletion K) ^
            w.1.asIdeal.inertiaDeg (𝓞 ℚ) := by
        simpa only [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
          TauCeti.inertiaDegree_def, HeightOneSpectrum.finrank_residueField_adicCompletion,
          inv_pow, inv_inj] using
          TauCeti.normalizedValuationWithZero_norm (K := v₀.adicCompletion ℚ)
            (w.1.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.1.adicCompletion K)
      rw [Units.coeHom_apply, TauCeti.Algebra.coe_normUnits, hval, (hx_w w.1).1, one_pow]
    · -- Every local norm factor lies in `unitsLevel v₀ m`, so their product does too.
      let m := (ratModulus q hq).exponent v₀
      have hm_val : WithZero.exp (-(m : ℤ)) = Valued.v ((q : ℕ) : v₀.adicCompletion ℚ) := by
        dsimp only [m]
        rw [Modulus.exponent_eq_multiplicity, ratModulus_finitePart,
          valued_natCast_eq_exp_neg_multiplicity v₀ hq]
      have hprod_mem : v₀.ideleFiniteCoord y ∈ unitsLevel v₀ m := by
        let _ : Fintype {w : HeightOneSpectrum (𝓞 K) // w.asIdeal.LiesOver v₀.asIdeal} :=
          Fintype.ofFinite _
        rw [ideleFiniteCoord_ideleNormMap, finprod_eq_prod_of_fintype]
        refine Subgroup.prod_mem (unitsLevel v₀ m) fun w _ ↦ ?_
        rw [mem_unitsLevel, TauCeti.Algebra.coe_normUnits]
        have : Finite (𝓞 K ⧸ w.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.1.ne_bot
        have : Finite (𝓞 ℚ ⧸ v₀.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₀.ne_bot
        have hval1 : Valued.v (Algebra.norm (v₀.adicCompletion ℚ)
            (w.1.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.1.adicCompletion K)) = 1 := by
          have hval : Valued.v (Algebra.norm (v₀.adicCompletion ℚ)
              (w.1.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.1.adicCompletion K)) =
              Valued.v (w.1.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.1.adicCompletion K) ^
                w.1.asIdeal.inertiaDeg (𝓞 ℚ) := by
            simpa only [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion,
              TauCeti.inertiaDegree_def, HeightOneSpectrum.finrank_residueField_adicCompletion,
              inv_pow, inv_inj] using
              TauCeti.normalizedValuationWithZero_norm (K := v₀.adicCompletion ℚ)
                (w.1.ideleFiniteCoord (IdeleGroup.ofFinite x) : w.1.adicCompletion K)
          rw [hval, (hx_w w.1).1, one_pow]
        exact ⟨hval1, (valued_norm_sub_one_le_of_sub_one_le v₀ w.1 q
          (hx_w w.1).1 (hx_w w.1).2).trans_eq hm_val.symm⟩
      exact (mem_unitsLevel.mp hprod_mem).2
    · have hinf1 : w.1.ideleInfiniteCoord y = 1 := by
        rw [ideleInfiniteCoord_ideleNormMap]
        refine finprod_eq_one_of_forall_eq_one fun w' ↦ ?_
        have h1 : w'.1.ideleInfiniteCoord (IdeleGroup.ofFinite x) = 1 := by
          apply Units.ext
          rw [InfinitePlace.coe_ideleInfiniteCoord]
          exact congrArg (fun u : (InfiniteAdeleRing K)ˣ ↦ (u : InfiniteAdeleRing K) w'.1)
            (IdeleGroup.toInfinite_ofFinite x)
        rw [h1, map_one]
      rw [hinf1, Units.val_one, map_one]
      exact one_pos
  have hrcq : rayClassQuotient (ratModulus q hq)
      (ideleClassNormMap ℚ K
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) (IdeleGroup.ofFinite x))) = 1 := by
    rw [QuotientGroup.mk'_apply, ideleClassNormMap_mk, ← MonoidHom.mem_ker, ker_rayClassQuotient,
      mem_raySubgroup_iff]
    exact ⟨y, hy_mem, rfl⟩
  rw [hrcq, map_one, Units.val_one, map_one]

/-- Conductor norm bound: `Ideal.absNorm (alpogeDirichletBaseChange K χ).conductor ≤ q ^ [K : ℚ]`. -/
theorem absNorm_conductor_alpogeDirichletBaseChange_le (K : Type) [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Ideal.absNorm (alpogeDirichletBaseChange K χ).conductor ≤ q ^ Module.finrank ℚ K := by
  have hdvd := map_dvd Ideal.absNorm (conductor_alpogeDirichletBaseChange_dvd K χ)
  have hnorm_span : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast,
      NumberField.RingOfIntegers.rank K]
  rw [hnorm_span] at hdvd
  exact Nat.le_of_dvd (pow_pos (NeZero.pos q) _) hdvd

/-- Euler coefficient of `alpogeDirichletBaseChange K χ` at primes `v ∤ q`:
`(alpogeDirichletBaseChange K χ).coeff v.asIdeal = χ (Ideal.absNorm v.asIdeal)`. -/
theorem coeff_alpogeDirichletBaseChange_of_not_dvd (K : Type) [Field K] [NumberField K]
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {v : HeightOneSpectrum (𝓞 K)}
    (hv : (q : 𝓞 K) ∉ v.asIdeal) :
    (alpogeDirichletBaseChange K χ).coeff v.asIdeal = χ (Ideal.absNorm v.asIdeal) := by
  have hq : q ≠ 0 := NeZero.ne q
  have hndvd_span : ¬ v.asIdeal ∣ Ideal.span {(q : 𝓞 K)} := by
    rw [Ideal.dvd_span_singleton]
    exact hv
  have hndvd : ¬ v.asIdeal ∣ (alpogeDirichletBaseChange K χ).conductor :=
    fun h ↦ hndvd_span (h.trans (conductor_alpogeDirichletBaseChange_dvd K χ))
  obtain ⟨ϖ, hϖ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
  rw [(alpogeDirichletBaseChange K χ).coeff_asIdeal_of_not_dvd hndvd,
    (alpogeDirichletBaseChange K χ).idealCharacter_primeIdealUnit hndvd hϖ,
    HeckeCharacter.localComponent_apply, alpogeDirichletBaseChange,
    New.Tower.coe_toAlpogeHecke_toIdele, dirichletBaseChange_apply, dirichletToRatHecke_apply]
  have hfin_eq : GroundTheory.Global.IdeleGroup.finiteEmbedding v ϖ =
      IdeleGroup.ofAdicCompletion (𝓞 K) K v ϖ := by
    classical
    apply Units.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext; funext w; rfl
  -- Prime `v₀` of `𝓞 ℚ` below `v`.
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
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)
        (GroundTheory.Global.IdeleGroup.finiteEmbedding v ϖ)) =
      (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v₀ (TauCeti.Algebra.normUnits (v₀.adicCompletion ℚ) ϖ) :
        IdeleClassGroup (𝓞 ℚ) ℚ) := by
    rw [hfin_eq, QuotientGroup.mk'_apply, ideleClassNormMap_mk, ideleNormMap_ofAdicCompletion v₀ v]
  rw [hnorm_idele]
  -- `ofAdicCompletion v₀ (N ϖ)` lies in `ideleCongrOneSubgroup (ratModulus q hq)` since `v₀ ∤ q`.
  have hmem_congr : IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v₀
      (TauCeti.Algebra.normUnits (v₀.adicCompletion ℚ) ϖ) ∈ ideleCongrOneSubgroup (ratModulus q hq) := by
    rw [mem_ideleCongrOneSubgroup_iff]
    refine ⟨fun v' hv' ↦ ?_, fun w _ ↦ ?_⟩
    · have hne : v' ≠ v₀ := fun he ↦ hv₀_not_mem (by
        rw [he, ratModulus_finitePart] at hv'; exact Ideal.dvd_span_singleton.mp hv')
      simp [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v' hne]
    · simp [InfinitePlace.ideleInfiniteCoord_ofAdicCompletion]
  rw [rayClassQuotient_mk_of_mem hmem_congr]
  -- Identify its fractional ideal with `v₀.asIdeal ^ f` (`f = inertiaDeg v`).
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
  have hprimeTo : v₀.asIdeal ^ f ∈ integralIdealsPrimeTo (ratModulus q hq) := by
    have h1 : v₀.asIdeal ∈ integralIdealsPrimeTo (ratModulus q hq) :=
      asIdeal_mem_integralIdealsPrimeTo_ratModulus_iff.mpr hv₀_not_mem
    exact pow_mem h1 f
  let I : integralIdealsPrimeTo (ratModulus q hq) := ⟨v₀.asIdeal ^ f, hprimeTo⟩
  have hfrac_eq : rayClassMk (ratModulus q hq)
      ⟨FiniteAdeleRing.toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 ℚ) ℚ
        (IdeleGroup.ofAdicCompletion (𝓞 ℚ) ℚ v₀ (TauCeti.Algebra.normUnits (v₀.adicCompletion ℚ) ϖ))),
        toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hmem_congr⟩ =
      idealClass (ratModulus q hq) I := by
    rw [idealClass_apply]
    refine congrArg (rayClassMk (ratModulus q hq)) (Subtype.ext (Units.ext ?_))
    simp only [IdeleGroup.toFiniteIdele_ofAdicCompletion,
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

/-! ### Section 4: Ideal von Mangoldt Dirichlet series on `n ≡ 1 mod M^k` and Euler correction -/

/-- The normalized ideal von Mangoldt sum on the residue class `1 mod q`:
`a_K(q, n) = (1 / [K : ℚ]) * ∑_{N I = n} Λ_K(I)` if `n ≡ 1 (mod q)`, else `0`. -/
def splitResidueClass (K : Type) [Field K] [NumberField K] (q : ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod q) = 1 then
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), New.Tower.idealVonMangoldt K I) /
      (Module.finrank ℚ K : ℝ)
  else 0

lemma splitResidueClass_nonneg (K : Type) [Field K] [NumberField K] (q n : ℕ) :
    0 ≤ splitResidueClass K q n := by
  unfold splitResidueClass
  split_ifs
  · exact div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
      New.Tower.idealVonMangoldt_nonneg K _) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma sum_idealVonMangoldt_le_finrank_mul_vonMangoldt (K : Type) [Field K] [NumberField K]
    (n : ℕ) :
    ∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), New.Tower.idealVonMangoldt K I ≤
      (Module.finrank ℚ K : ℝ) * vonMangoldt n := by
  by_cases hpp : IsPrimePow n
  · set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hpp.ne_one
    set e := n.factorization p
    have he : 0 < e := by
      have hmem : p ∈ n.factorization.support := by
        rw [Nat.support_factorization]
        exact Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hpp.ne_zero⟩
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    have hpe : p ^ e = n := by
      obtain ⟨q, k, hq_prime, _, hqk⟩ := hpp
      have hq : q.Prime := Nat.prime_iff.mpr hq_prime
      have hpdvd : p ∣ q ^ k := by rw [hqk]; exact Nat.minFac_dvd n
      have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd)
      subst hqp
      have hk : e = k := by
        simp [e, ← hqk, hp.factorization_pow]
      rw [hk, hqk]
    have hΛ : vonMangoldt n = Real.log p := by
      rw [← hpe, ArithmeticFunction.vonMangoldt_apply_pow he.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    let _ : Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
      (New.Tower.finite_primesOver_span_prime K hp).fintype
    have h1 := New.Tower.sum_idealVonMangoldt_mul_prime_pow K (fun _ ↦ 1) hp he
    simp only [mul_one, hpe] at h1
    rw [h1, hΛ]
    calc ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
            (if P.1.inertiaDeg ℤ ∣ e then (P.1.inertiaDeg ℤ : ℝ) * Real.log p else 0)
        ≤ ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
            (P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ : ℕ) * Real.log p := by
          refine Finset.sum_le_sum fun P _ ↦ ?_
          have hlog_nn : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          split_ifs
          · refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            have : P.1.IsPrime := P.2.1
            have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
            have he_pos : 1 ≤ P.1.ramificationIdx ℤ := by
              have hne : P.1.ramificationIdx ℤ ≠ 0 := by
                have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
                  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne,
                    Ideal.span_singleton_eq_bot]
                  exact_mod_cast hp.ne_zero
                rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P.1
                    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero),
                  Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap_ne P.2.1]
                have hfin : FiniteMultiplicity P.1
                    (Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)})) :=
                  FiniteMultiplicity.of_not_isUnit
                    (fun h ↦ P.2.1.ne_top (Ideal.isUnit_iff.mp h)) hmap_ne
                have hdvd : P.1 ∣ Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) := by
                  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.dvd_span_singleton]
                  have hlo : Ideal.under ℤ P.1 = Ideal.span {(p : ℤ)} := P.2.2.over.symm
                  have hmem : (p : ℤ) ∈ Ideal.under ℤ P.1 := by
                    rw [hlo]; exact Ideal.subset_span rfl
                  simpa using hmem
                have hge : 1 ≤ multiplicity P.1
                    (Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)})) :=
                  hfin.le_multiplicity_of_pow_dvd (by simpa using hdvd)
                omega
              omega
            exact_mod_cast Nat.le_mul_of_pos_left (P.1.inertiaDeg ℤ) he_pos
          · positivity
      _ = ((∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
            P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ : ℕ) : ℝ) * Real.log p := by
          rw [← Finset.sum_mul, Nat.cast_sum]
      _ = (Module.finrank ℚ K : ℝ) * Real.log p := by
          have : (Ideal.span {(p : ℤ)}).IsPrime :=
            (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
              (Nat.prime_iff_prime_int.mp hp)
          rw [Ideal.sum_ramification_inertia_eq_finrank, NumberField.RingOfIntegers.rank K]
  · have hsum0 : (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
        New.Tower.idealVonMangoldt K I) = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun I ↦ ?_
      by_cases hI : I ≠ ⊥ ∧ Ideal.absNorm I = n
      · rw [eq_true hI, finsum_true]
        unfold New.Tower.idealVonMangoldt
        refine dite_eq_right ?_
        rintro ⟨P, k, hP, hk, rfl⟩
        apply hpp
        have hP_ne_bot : P ≠ ⊥ := New.Tower.isMaximal_ne_bot K hP
        obtain ⟨p, hp, hp_mem⟩ : ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P := by
          have hu_ne : P.under ℤ ≠ ⊥ := by
            intro hbot
            have hm : (Ideal.absNorm P : ℤ) ∈ P.under ℤ := by
              change algebraMap ℤ (𝓞 K) (Ideal.absNorm P : ℤ) ∈ P
              simpa using Ideal.absNorm_mem P
            rw [hbot, Ideal.mem_bot] at hm
            exact ((Ideal.absNorm_eq_zero_iff).not.mpr hP_ne_bot) (by exact_mod_cast hm)
          have hu_prime : (P.under ℤ).IsPrime := Ideal.IsPrime.under ℤ P
          obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal (P.under ℤ)
          have hz_ne : z ≠ 0 := fun h0 ↦ hu_ne (by simpa [h0] using hz)
          have hz_prime : Prime z := by
            refine (Ideal.span_singleton_prime hz_ne).mp ?_
            simpa [← hz] using hu_prime
          refine ⟨z.natAbs, Int.prime_iff_natAbs_prime.mp hz_prime, ?_⟩
          have hz_mem : (z.natAbs : ℤ) ∈ P.under ℤ := by
            rw [hz, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
            exact Int.dvd_natAbs.mpr dvd_rfl
          rw [Ideal.mem_comap, eq_intCast, Int.cast_natCast] at hz_mem
          exact hz_mem
        have hlo : P.LiesOver (Ideal.span {(p : ℤ)}) :=
          (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
            (by simpa using hp_mem)
        have hnormP : Ideal.absNorm P = p ^ P.inertiaDeg ℤ := (Ideal.pow_inertiaDeg p P).symm
        rw [← hI.2, map_pow, hnormP, ← pow_mul]
        exact hp.isPrimePow.pow (mul_ne_zero (Ideal.inertiaDeg_pos P ℤ).ne' hk.ne')
      · simp [hI]
    rw [hsum0]
    exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg

lemma splitResidueClass_le_residueClass (K : Type) [Field K] [NumberField K] (q n : ℕ) :
    splitResidueClass K q n ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod q) n := by
  unfold splitResidueClass ArithmeticFunction.vonMangoldt.residueClass
  split_ifs with h
  · rw [Set.indicator_of_mem (by simpa using h)]
    have hd : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    rw [div_le_iff₀ hd, mul_comm]
    exact sum_idealVonMangoldt_le_finrank_mul_vonMangoldt K n
  · exact Set.indicator_nonneg (fun _ _ ↦ vonMangoldt_nonneg) n

/-! ### Section 5: Complete splitting criterion and Lemma P -/

/-- In a finite Galois extension `K / ℚ`, if a rational prime `p` does not divide `discr K` and
there exists a nonzero ideal `I` of `𝓞 K` with `Ideal.absNorm I = p`, then `p` splits completely
in `K`. -/
lemma isSplitCompletely_of_absNorm_eq_prime_of_not_dvd_discr {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] {p : ℕ} (hp : p.Prime) (hndvd : ¬ (p : ℤ) ∣ NumberField.discr K)
    {I : Ideal (𝓞 K)} (_hI_ne : I ≠ ⊥) (hI_norm : Ideal.absNorm I = p) :
    New.General.IsSplitCompletely K p := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- `I` is maximal because `Ideal.absNorm I = p` is prime.
  have hI_max : I.IsMaximal := by
    have hI_ne_top : I ≠ ⊤ := fun ht ↦ hp.ne_one (by rw [← hI_norm, ht, Ideal.absNorm_top])
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI_ne_top
    have hdvd : Ideal.absNorm M ∣ p := hI_norm ▸ map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hIM)
    have hM_ne_one : Ideal.absNorm M ≠ 1 := (Ideal.absNorm_eq_one_iff).not.mpr hM.ne_top
    have hM_eq_p : Ideal.absNorm M = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hM_ne_one
    have hIM_eq : I = M := by
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hIM
      have hQnorm : Ideal.absNorm Q = 1 := by
        have hmul := congrArg Ideal.absNorm hQ
        rw [map_mul, hI_norm, hM_eq_p] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul.symm)
      rw [hQ, Ideal.absNorm_eq_one_iff.mp hQnorm, Ideal.mul_top]
    rwa [hIM_eq]
  have hp_in_I : (p : 𝓞 K) ∈ I := hI_norm ▸ Ideal.absNorm_mem I
  have hI_lo : I.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hI_max.ne_top hp_int).mpr (by simpa using hp_in_I)
  have hI_f : I.inertiaDeg ℤ = 1 := by
    have hpow : p ^ I.inertiaDeg ℤ = p ^ 1 := by
      rw [pow_one, Ideal.pow_inertiaDeg p I, hI_norm]
    exact Nat.pow_right_injective hp.one_lt hpow
  -- Now take any finite place `w` above `p`.
  intro w hw
  have hw_lo : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff w.isPrime.ne_top hp_int).mpr (by simpa using hw)
  have hw_f : w.asIdeal.inertiaDeg ℤ = 1 := by
    have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) := inferInstance
    rw [Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) w.asIdeal I (K ≃ₐ[ℚ] K), hI_f]
  have hw_q : w.q = p := by
    change Ideal.absNorm w.asIdeal = p
    rw [← Ideal.pow_inertiaDeg p w.asIdeal, hw_f, pow_one]
  refine ⟨hw_q, ?_⟩
  -- Unramifiedness: `¬ p ∣ discr K` implies `w.asIdeal.ramificationIdx ℤ = 1`, so `p ∉ w ^ 2`.
  have hunram : Algebra.IsUnramifiedAt ℤ w.asIdeal :=
    (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hp_int).mp hndvd w.asIdeal w.isPrime
      (by simpa using hw)
  have he1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    have := hunram
    exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  intro hp2
  have hdvd2 : w.asIdeal ^ 2 ∣ Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.dvd_span_singleton]
    exact hp2
  have hmap_ne : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hle : 2 ≤ w.asIdeal.ramificationIdx ℤ := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) w.asIdeal
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero)]
    have hfin : FiniteMultiplicity w.asIdeal (Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)})) :=
      FiniteMultiplicity.of_not_isUnit (fun h ↦ w.isPrime.ne_top (Ideal.isUnit_iff.mp h)) hmap_ne
    rw [Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hmap_ne w.isPrime]
    exact hfin.le_multiplicity_of_pow_dvd hdvd2
  omega

end New.General

