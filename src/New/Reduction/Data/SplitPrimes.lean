module

public import New.Reduction.Data.HeckeZeroFree
public import New.Reduction.Data.GeneralFieldsAndPlaces
import New.Reduction.KeyIdentity
import Lib.Analytic.EntireLFunction
import Lib.Analytic.Primes
import Mathlib.Dynamics.Newton
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt
import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegralClosure
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm

/-!
# Lemma P (`(H-P)`): Primes `p ≡ 1 (mod M^k)` splitting completely in a Galois field `K / ℚ`

For a finite Galois extension `K / ℚ`, a modulus `M` with `4 ∣ M`, and a fixed exponent `A : ℕ`,
this file proves `New.General.exists_prime_modEq_one_split_log_mem`: for all sufficiently large `W`,
every `k > 1` with `M ^ k ≤ W ^ A` and every `U ∈ [W, W ^ A]`, there is a rational prime `p`
with `p ≡ 1 [MOD M ^ k]`, `New.IsSplitCompletely K p`, and `Real.log p ∈ [U, U + W]`.

The proof base-changes Dirichlet characters `χ mod M ^ k` to finite-order Tate-thesis Hecke
characters `χ_K := χ ∘ N_{K/ℚ}` on `K`, bounds their conductors by `(M ^ k) 𝓞_K`, rules out
uniform Siegel zeros via a 25-line Newton-iteration lemma showing every quadratic `χ_K` supported
on primes above `M` factors through the finite ray class group of `(M ^ 2) 𝓞_K`, invokes
`New.General.exists_norm_logDeriv_entireLHecke_le`, and runs Newman's circle bound
`New.norm_sub_mul_sum_term_le` on the ideal von Mangoldt sum on `n ≡ 1 mod M ^ k`.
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

/-! ### Section 3: Uniform Siegel-zero exclusion via Newton iteration -/

/-- **Quadratic conductor bound (Newton iteration).** If `4 ∣ M`, `M ≠ 0`, `χ ^ 2 = 1` on `K`, and
every prime dividing `χ.conductor` contains `M`, then `χ.conductor ∣ Ideal.span {M ^ 2}`.
Works uniformly at both dyadic (`v ∣ 2`) and odd primes. -/
theorem conductor_dvd_sq_of_sq_eq_one {K : Type} [Field K] [NumberField K]
    {M : ℕ} [NeZero M] (hM : 4 ∣ M) {χ : GroundTheory.Global.HeckeCharacter K} (hsq : χ ^ 2 = 1)
    (hsupp : ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ χ.conductor → (M : 𝓞 K) ∈ v.asIdeal) :
    χ.conductor ∣ Ideal.span {((M ^ 2 : ℕ) : 𝓞 K)} := by
  have hM2_ne : M ^ 2 ≠ 0 := pow_ne_zero 2 (NeZero.ne M)
  have hspan_ne : Ideal.span {((M ^ 2 : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hM2_ne
  rw [← χ.map_idealLevel_le_ker_iff hspan_ne]
  -- By `finiteLevel_le_ker_iff`, it suffices to check each local component `v`.
  rw [Subgroup.map_le_iff_le_comap, MonoidHom.comap_ker,
    IdeleGroup.idealLevel, IdeleGroup.finiteLevel_le_ker_iff Circle.noSmallSubgroups _
      (χ.continuous_toIdele.comp IdeleGroup.continuous_ofFinite)]
  intro v
  rw [IdeleGroup.conductorExponentAt, ← unitsLevel_le_ker_iff v Circle.noSmallSubgroups _
    ((χ.continuous_toIdele.comp IdeleGroup.continuous_ofFinite).comp
      (IdeleGroup.continuous_finiteUnitsSingle v))]
  -- Identify the local homomorphism with `χ.localComponent v`.
  have hloc : ((χ.toIdele.comp IdeleGroup.ofFinite).comp (IdeleGroup.finiteUnitsSingle v)) =
      (χ.localComponent v : (v.adicCompletion K)ˣ →* Circle) := by
    ext a
    simp only [MonoidHom.comp_apply, IdeleGroup.ofFinite_finiteUnitsSingle]
    rfl
  rw [hloc]
  by_cases hdv : v.asIdeal ∣ χ.conductor
  · -- At `v ∣ χ.conductor`, every `u ∈ unitsLevel v (multiplicity v (span {M^2}))` is a square
    -- modulo `π ^ N` (`N = multiplicity v χ.conductor`).
    set N := multiplicity v.asIdeal χ.conductor
    have hN_pos : 0 < N := by
      have hfin : FiniteMultiplicity v.asIdeal χ.conductor :=
        FiniteMultiplicity.of_not_isUnit (fun h ↦ v.isPrime.ne_top (Ideal.isUnit_iff.mp h))
          χ.conductor_ne_bot
      by_contra h0
      have : N = 0 := by omega
      exact hfin.not_pow_dvd_of_multiplicity_lt (by omega : N < 1) (by simpa using hdv)
    have hN_ker : unitsLevel v N ≤ (χ.localComponent v : (v.adicCompletion K)ˣ →* Circle).ker := by
      have hcond := χ.map_idealLevel_conductor_le_ker
      rw [Subgroup.map_le_iff_le_comap, MonoidHom.comap_ker, IdeleGroup.idealLevel,
        IdeleGroup.finiteLevel_le_ker_iff Circle.noSmallSubgroups _
          (χ.continuous_toIdele.comp IdeleGroup.continuous_ofFinite)] at hcond
      have hv := hcond v
      rw [IdeleGroup.conductorExponentAt, ← unitsLevel_le_ker_iff v Circle.noSmallSubgroups _
        ((χ.continuous_toIdele.comp IdeleGroup.continuous_ofFinite).comp
          (IdeleGroup.continuous_finiteUnitsSingle v)), hloc] at hv
      exact hv
    intro u hu
    rw [mem_unitsLevel, ← valued_natCast_eq_exp_neg_multiplicity v hM2_ne] at hu
    obtain ⟨m₀, hm₀⟩ := hM
    -- `a := (u - 1) / 4` satisfies `Valued.v a ≤ Valued.v M < 1`.
    have h4_ne : (4 : v.adicCompletion K) ≠ 0 := by norm_num
    have hM_lt : Valued.v ((M : ℕ) : v.adicCompletion K) < 1 := by
      have hM_mem := hsupp v hdv
      have hcoe : ((M : ℕ) : v.adicCompletion K) = ((M : 𝓞 K) : v.adicCompletion K) :=
        (map_natCast (algebraMap (𝓞 K) (v.adicCompletion K)) M).symm
      rw [hcoe, HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v ((M : 𝓞 K) : K),
        HeightOneSpectrum.valuation_of_algebraMap]
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v (M : 𝓞 K)).mpr hM_mem
    have ha_val : Valued.v (((u : v.adicCompletion K) - 1) / 4) ≤
        Valued.v ((M : ℕ) : v.adicCompletion K) := by
      have hM2_eq : ((M ^ 2 : ℕ) : v.adicCompletion K) =
          (4 : v.adicCompletion K) * ((m₀ : ℕ) : v.adicCompletion K) * ((M : ℕ) : v.adicCompletion K) := by
        have : M ^ 2 = 4 * m₀ * M := by rw [sq, hm₀]
        exact_mod_cast this
      rw [map_div₀, div_le_iff₀ (by rw [pos_iff_ne_zero, ne_eq, Valuation.zero_iff]; exact h4_ne)]
      calc Valued.v ((u : v.adicCompletion K) - 1)
          ≤ Valued.v ((M ^ 2 : ℕ) : v.adicCompletion K) := hu.2
        _ = Valued.v (4 : v.adicCompletion K) * Valued.v ((m₀ : ℕ) : v.adicCompletion K) *
              Valued.v ((M : ℕ) : v.adicCompletion K) := by rw [hM2_eq, map_mul, map_mul]
        _ ≤ Valued.v (4 : v.adicCompletion K) * 1 * Valued.v ((M : ℕ) : v.adicCompletion K) := by
            have hm₀_le : Valued.v ((m₀ : ℕ) : v.adicCompletion K) ≤ 1 := by
              have hcoe : ((m₀ : ℕ) : v.adicCompletion K) = ((m₀ : 𝓞 K) : v.adicCompletion K) :=
                (map_natCast (algebraMap (𝓞 K) (v.adicCompletion K)) m₀).symm
              rw [hcoe, HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v ((m₀ : 𝓞 K) : K),
                HeightOneSpectrum.valuation_of_algebraMap]
              exact v.intValuation_le_one _
            gcongr
        _ = Valued.v ((M : ℕ) : v.adicCompletion K) * Valued.v (4 : v.adicCompletion K) := by
            rw [mul_one, mul_comm]
    have ha_lt1 : Valued.v (((u : v.adicCompletion K) - 1) / 4) < 1 := ha_val.trans_lt hM_lt
    -- Pick uniformizer `ϖ` of `𝒪_v` and work in `R = 𝒪_v ⧸ (ϖ ^ N)`.
    obtain ⟨ϖ, hϖ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
    let ϖ_int : v.adicCompletionIntegers K := ⟨(ϖ : v.adicCompletion K), by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, hϖ]
      exact WithZero.exp_le_one_iff.mpr (by omega)⟩
    let a_int : v.adicCompletionIntegers K := ⟨((u : v.adicCompletion K) - 1) / 4, by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact ha_lt1.le⟩
    let J : Ideal (v.adicCompletionIntegers K) := Ideal.span {ϖ_int ^ N}
    let R := v.adicCompletionIntegers K ⧸ J
    let mk : v.adicCompletionIntegers K →+* R := Ideal.Quotient.mk J
    have ha_nilp : IsNilpotent (mk a_int) := by
      refine ⟨N, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hval_aN : Valued.v ((a_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) ≤
          Valued.v ((ϖ_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) := by
        push_cast
        rw [map_pow, map_pow]
        dsimp only [ϖ_int]
        rw [hϖ]
        have ha_exp : Valued.v (a_int : v.adicCompletion K) ≤ WithZero.exp (-1 : ℤ) := by
          by_cases ha0 : (a_int : v.adicCompletion K) = 0
          · simp [ha0]
          · have hv0 : Valued.v (a_int : v.adicCompletion K) ≠ 0 := by simpa using ha0
            rw [← WithZero.exp_log hv0] at ha_lt1 ⊢
            rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha_lt1
            rw [WithZero.exp_le_exp]
            omega
        exact pow_le_pow_left' ha_exp N
      have hϖN_ne : ((ϖ_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) ≠ 0 := by
        simp [ϖ_int]
      have hq_le : Valued.v (((a_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((ϖ_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K)) ≤ 1 := by
        rw [map_div₀]
        exact div_le_one_of_le₀ hval_aN zero_le
      refine ⟨⟨((a_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) /
          ((ϖ_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K), by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact hq_le⟩, ?_⟩
      apply Subtype.ext
      change ((a_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) =
        ((ϖ_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) *
          (((a_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K) /
            ((ϖ_int ^ N : v.adicCompletionIntegers K) : v.adicCompletion K))
      rw [mul_div_cancel₀ _ hϖN_ne]
    -- Apply Newton iteration to `P(X) = X^2 + X - mk a_int` at `x = 0`.
    let P : R[X] := X ^ 2 + X - C (mk a_int)
    have hP0 : IsNilpotent (aeval (0 : R) P) := by
      have : aeval (0 : R) P = -(mk a_int) := by simp [P]
      rw [this]
      exact ha_nilp.neg
    have hP'0 : IsUnit (aeval (0 : R) (derivative P)) := by
      have : aeval (0 : R) (derivative P) = 1 := by
        simp [P, derivative_sub, derivative_add, derivative_pow]
      rw [this]
      exact isUnit_one
    obtain ⟨r, ⟨hr_nilp, hr_root⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero hP0 hP'0
    rw [zero_sub, isNilpotent_neg_iff] at hr_nilp
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
    -- `c` has `Valued.v c < 1` because `mk c` is nilpotent in `𝒪_v ⧸ (ϖ ^ N)` (`N ≥ 1`).
    have hc_lt1 : Valued.v (c : v.adicCompletion K) < 1 := by
      obtain ⟨m, hm⟩ := hr_nilp
      by_cases hm0 : m = 0
      · subst hm0
        rw [pow_zero] at hm
        have h1mem : (1 : v.adicCompletionIntegers K) ∈ J := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
          exact hm
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp h1mem
        have h1v := congrArg (fun x : v.adicCompletionIntegers K ↦ Valued.v (x : v.adicCompletion K)) ht
        push_cast at h1v
        rw [map_one, map_mul, map_pow] at h1v
        dsimp only [ϖ_int] at h1v
        rw [hϖ] at h1v
        have hle : Valued.v (t : v.adicCompletion K) ≤ 1 := t.2
        have hpow_lt : WithZero.exp (-1 : ℤ) ^ N < 1 := by
          rw [← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          simp only [smul_neg, nsmul_eq_mul, mul_one]
          omega
        have : (1 : WithZero (Multiplicative ℤ)) < 1 := by
          calc (1 : WithZero (Multiplicative ℤ))
              = WithZero.exp (-1 : ℤ) ^ N * Valued.v (t : v.adicCompletion K) := h1v
            _ ≤ WithZero.exp (-1 : ℤ) ^ N * 1 := by gcongr
            _ < 1 := by rwa [mul_one]
        exact (lt_irrefl _ this).elim
      · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hm
        obtain ⟨t, ht⟩ := hm
        have hcv := congrArg (fun x : v.adicCompletionIntegers K ↦ Valued.v (x : v.adicCompletion K)) ht
        push_cast at hcv
        rw [map_pow, map_mul, map_pow] at hcv
        dsimp only [ϖ_int] at hcv
        rw [hϖ] at hcv
        have hpow_lt : Valued.v (c : v.adicCompletion K) ^ m < 1 := by
          calc Valued.v (c : v.adicCompletion K) ^ m
              = WithZero.exp (-1 : ℤ) ^ N * Valued.v (t : v.adicCompletion K) := hcv
            _ ≤ WithZero.exp (-1 : ℤ) ^ N * 1 := by gcongr; exact t.2
            _ = WithZero.exp (-1 : ℤ) ^ N := mul_one _
            _ < 1 := by
                rw [← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
                simp only [smul_neg, nsmul_eq_mul, mul_one]
                omega
        by_contra hc_ge
        push Not at hc_ge
        have : (1 : WithZero (Multiplicative ℤ)) ≤ Valued.v (c : v.adicCompletion K) ^ m := by
          simpa using pow_le_pow_left' hc_ge m
        exact not_lt_of_ge this hpow_lt
    -- Hence `w := 1 + 2 * c` is a unit of `K_v` with `Valued.v w = 1` and `u ≡ w^2 (mod ϖ^N)`.
    have hw_val : Valued.v (1 + 2 * (c : v.adicCompletion K)) = 1 := by
      have h2_le : Valued.v (2 : v.adicCompletion K) ≤ 1 := by
        have hcoe : (2 : v.adicCompletion K) = ((2 : 𝓞 K) : v.adicCompletion K) :=
          (map_ofNat (algebraMap (𝓞 K) (v.adicCompletion K)) 2).symm
        rw [hcoe, HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v ((2 : 𝓞 K) : K),
          HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one _
      have h2c_lt : Valued.v (2 * (c : v.adicCompletion K)) < 1 := by
        rw [map_mul]
        calc Valued.v (2 : v.adicCompletion K) * Valued.v (c : v.adicCompletion K)
            ≤ 1 * Valued.v (c : v.adicCompletion K) := by gcongr
          _ < 1 := by rwa [one_mul]
      have := Valuation.map_add_eq_of_lt_left Valued.v (x := (1 : v.adicCompletion K))
        (y := 2 * (c : v.adicCompletion K)) (by rw [map_one]; exact h2c_lt)
      rwa [map_one] at this
    have hw_ne : (1 + 2 * (c : v.adicCompletion K)) ≠ 0 := by
      intro h0; rw [h0, _root_.map_zero] at hw_val; exact zero_ne_one hw_val
    let w_u : (v.adicCompletion K)ˣ := Units.mk0 (1 + 2 * (c : v.adicCompletion K)) hw_ne
    have hdiff_mem : c ^ 2 + c - a_int ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_pow]
      simpa [P] using hr_root
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hdiff_mem
    have hdiff_val : Valued.v ((u : v.adicCompletion K) - (w_u : v.adicCompletion K) ^ 2) ≤
        WithZero.exp (-(N : ℤ)) := by
      have hrel : (u : v.adicCompletion K) - (w_u : v.adicCompletion K) ^ 2 =
          -(4 : v.adicCompletion K) * (((c ^ 2 + c - a_int : v.adicCompletionIntegers K) :
            v.adicCompletion K)) := by
        simp only [w_u, Units.val_mk0]
        push_cast
        simp only [a_int]
        field_simp [h4_ne]
        ring
      have h4_le : Valued.v (4 : v.adicCompletion K) ≤ 1 := by
        have hcoe : (4 : v.adicCompletion K) = ((4 : 𝓞 K) : v.adicCompletion K) :=
          (map_ofNat (algebraMap (𝓞 K) (v.adicCompletion K)) 4).symm
        rw [hcoe, HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v ((4 : 𝓞 K) : K),
          HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_le_one _
      rw [hrel, ht]
      push_cast
      rw [map_mul, Valuation.map_neg, map_mul, map_pow]
      dsimp only [ϖ_int]
      rw [hϖ, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]
      calc Valued.v (4 : v.adicCompletion K) *
            (WithZero.exp (-(N : ℤ)) * Valued.v (t : v.adicCompletion K))
          ≤ 1 * (WithZero.exp (-(N : ℤ)) * 1) := by gcongr; exact t.2
        _ = WithZero.exp (-(N : ℤ)) := by rw [mul_one, one_mul]
    have hquot_mem : u * (w_u ^ 2)⁻¹ ∈ unitsLevel v N := by
      rw [mem_unitsLevel]
      have hw2_val : Valued.v ((w_u ^ 2 : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
        simp [w_u, hw_val]
      refine ⟨by rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hu.1, hw2_val,
        inv_one, mul_one], ?_⟩
      have hsub_eq : ((u * (w_u ^ 2)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 =
          ((u : v.adicCompletion K) - (w_u : v.adicCompletion K) ^ 2) *
            ((w_u : v.adicCompletion K) ^ 2)⁻¹ := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, sub_mul,
          mul_inv_cancel₀ (pow_ne_zero 2 w_u.ne_zero)]
      rw [hsub_eq, map_mul, map_inv₀, show Valued.v ((w_u : v.adicCompletion K) ^ 2) = 1 by
        simpa using hw2_val, inv_one, mul_one]
      exact hdiff_val
    have h1 := hN_ker hquot_mem
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow] at h1
    have hsq_w : χ.localComponent v w_u ^ 2 = 1 := by
      have := DFunLike.congr_fun hsq (IdeleClassGroup.mk K (IdeleGroup.finiteEmbedding v w_u))
      simpa [HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply, sq] using this
    change χ.localComponent v u * (χ.localComponent v w_u ^ 2)⁻¹ = 1 at h1
    rw [hsq_w, inv_one, mul_one] at h1
    exact h1
  · -- At `v ∤ χ.conductor`, `χ.localComponent v` already kills `unitsLevel v 0 ≥ unitsLevel v _`.
    have h0 := (χ.not_dvd_conductor_iff v).mp hdv
    rw [← unitsLevel_zero] at h0
    exact (unitsLevel_antitone v (Nat.zero_le _)).trans h0

/-- Every quadratic Hecke character `χ` with `χ.conductor ∣ 𝔪` kills `rayGroup K 𝔪`
(since every element of `infinitePositive K` is a square in `(InfiniteAdeleRing K)ˣ`). -/
private lemma rayGroup_le_ker_of_sq_eq_one {K : Type} [Field K] [NumberField K]
    {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥) {χ : GroundTheory.Global.HeckeCharacter K}
    (hsq : χ ^ 2 = 1) (hdvd : χ.conductor ∣ 𝔪) :
    IdeleGroup.rayGroup K 𝔪 ≤ χ.toIdele.ker := by
  rw [IdeleGroup.rayGroup]
  refine sup_le (sup_le ?_ ?_) ?_
  · rintro _ ⟨a, rfl⟩
    exact χ.toIdele_diagonal a
  · exact (χ.map_idealLevel_le_ker_iff h𝔪).mpr hdvd
  · rintro _ ⟨x, hx, rfl⟩
    -- Every `x ∈ infinitePositive K` is a square `y ^ 2` in `(InfiniteAdeleRing K)ˣ`.
    have hsq_coord (w : InfinitePlace K) :
        ∃ y : (w.Completion)ˣ, y ^ 2 = IdeleGroup.infiniteComponent w x := by
      by_cases hw : w.IsReal
      · have hpos : 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
            ((x : InfiniteAdeleRing K) w) := hx w hw
        let r : ℝ := Real.sqrt (InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
          ((x : InfiniteAdeleRing K) w))
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
        let y : (w.Completion)ˣ := GroundTheory.Global.realUnitsHom hw (Units.mk0 r hr_pos.ne')
        refine ⟨y, Units.ext ?_⟩
        apply (InfinitePlace.Completion.ringEquivRealOfIsReal hw).injective
        rw [Units.val_pow_eq_pow_val, map_pow]
        have hy_eval : InfinitePlace.Completion.ringEquivRealOfIsReal hw (y : w.Completion) = r := by
          exact (InfinitePlace.Completion.ringEquivRealOfIsReal hw).apply_symm_apply r
        rw [hy_eval, Real.sq_sqrt hpos.le]
        rfl
      · have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
        let z : ℂ := InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
          ((x : InfiniteAdeleRing K) w)
        have hz_ne : z ≠ 0 := by
          rw [Ne, map_eq_zero]
          exact (IdeleGroup.infiniteComponent w x).ne_zero
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by norm_num)
        have hs_ne : s ≠ 0 := fun h0 ↦ hz_ne (by rw [← hs, h0, zero_pow two_ne_zero])
        let y : (w.Completion)ˣ := GroundTheory.Global.complexUnitsHom hc (Units.mk0 s hs_ne)
        refine ⟨y, Units.ext ?_⟩
        apply (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).injective
        rw [Units.val_pow_eq_pow_val, map_pow]
        have hy_eval : InfinitePlace.Completion.ringEquivComplexOfIsComplex hc (y : w.Completion) = s := by
          exact (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).apply_symm_apply s
        rw [hy_eval, hs]
        rfl
    choose y hy using hsq_coord
    let yA : (InfiniteAdeleRing K)ˣ := MulEquiv.piUnits.symm y
    have hyA_sq : yA ^ 2 = x := by
      apply MulEquiv.piUnits.injective
      funext w
      rw [map_pow, MulEquiv.apply_symm_apply]
      exact hy w
    rw [MonoidHom.mem_ker, ← hyA_sq, map_pow, map_pow]
    have := DFunLike.congr_fun hsq (IdeleClassGroup.mk K (IdeleGroup.ofInfinite yA))
    simpa [HeckeCharacter.toIdele_apply, sq] using this

/-- The set of quadratic Hecke characters on `K` whose conductor divides a fixed nonzero ideal `𝔪`
is finite. -/
theorem finite_quadratic_heckeCharacters {K : Type} [Field K] [NumberField K]
    {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪 ≠ ⊥) :
    {χ : GroundTheory.Global.HeckeCharacter K | χ ^ 2 = 1 ∧ χ.conductor ∣ 𝔪}.Finite := by
  have : Finite (GroundTheory.Global.RayClassGroup K 𝔪) := RayClassGroup.finite h𝔪
  have : Finite {z : Circle // z ^ 2 = 1} := by
    refine Finite.of_injective
      (fun z : {z : Circle // z ^ 2 = 1} ↦ decide ((z.1 : ℂ) = 1)) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    have ha' : (a : ℂ) = 1 ∨ (a : ℂ) = -1 :=
      sq_eq_one_iff.mp (by rw [← Circle.coe_pow, ha, Circle.coe_one])
    have hb' : (b : ℂ) = 1 ∨ (b : ℂ) = -1 :=
      sq_eq_one_iff.mp (by rw [← Circle.coe_pow, hb, Circle.coe_one])
    apply Subtype.ext; apply Subtype.ext
    rcases ha' with ha1 | ha1 <;> rcases hb' with hb1 | hb1
    · rw [ha1, hb1]
    · simp [ha1, hb1] at hEq; norm_num at hEq
    · simp [ha1, hb1] at hEq; norm_num at hEq
    · rw [ha1, hb1]
  let f : {χ : GroundTheory.Global.HeckeCharacter K | χ ^ 2 = 1 ∧ χ.conductor ∣ 𝔪} →
      (GroundTheory.Global.RayClassGroup K 𝔪 → {z : Circle // z ^ 2 = 1}) :=
    fun ⟨χ, hsq, hdvd⟩ c ↦
      ⟨QuotientGroup.lift (IdeleGroup.rayGroup K 𝔪) χ.toIdele
        (rayGroup_le_ker_of_sq_eq_one h𝔪 hsq hdvd) c, by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
        rw [QuotientGroup.lift_mk]
        have := DFunLike.congr_fun hsq (IdeleClassGroup.mk K x)
        simpa [HeckeCharacter.toIdele_apply, sq] using this⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨χ₁, hsq₁, hdvd₁⟩ ⟨χ₂, hsq₂, hdvd₂⟩ hEq
    apply Subtype.ext
    ext c
    obtain ⟨x, rfl⟩ := IdeleClassGroup.mk_surjective K c
    have hx := congrArg (fun g ↦ ((g (QuotientGroup.mk x)).1 : ℂ)) hEq
    simpa [f, HeckeCharacter.toIdele_apply] using hx
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

/-- **Uniform near-`1` zero-free bound** for base-changed Dirichlet characters modulo `M ^ k`
(`4 ∣ M`, `1 < k`, `M ^ k ≤ X ^ A`): `entireLHecke χ_K s ≠ 0` and
`‖logDeriv (entireLHecke χ_K) s‖ ≤ X / 2` on `‖s - 1‖ ≤ X⁻¹`. -/
theorem eventually_norm_logDeriv_alpogeDirichletBaseChange_le (K : Type) [Field K] [NumberField K]
    (A : ℕ) {M : ℕ} [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 1 < k → ∀ (χ : DirichletCharacter ℂ (M ^ k)) (s : ℂ),
      (M : ℝ) ^ k ≤ X ^ A → ‖s - 1‖ ≤ X⁻¹ →
        entireLHecke (alpogeDirichletBaseChange K χ) s ≠ 0 ∧
          ‖logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) s‖ ≤ X / 2 := by
  obtain ⟨L₁, hL₁_10, hZFR⟩ := exists_norm_logDeriv_entireLHecke_le K
  let d := Module.finrank ℚ K
  have hM2_ne : M ^ 2 ≠ 0 := pow_ne_zero 2 (NeZero.ne M)
  have hspan_ne : Ideal.span {((M ^ 2 : ℕ) : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hM2_ne
  let Qset : Set (GroundTheory.Global.HeckeCharacter K) :=
    {ψ | ψ ^ 2 = 1 ∧ ψ.conductor ∣ Ideal.span {((M ^ 2 : ℕ) : 𝓞 K)}}
  have hQ_fin : Qset.Finite := finite_quadratic_heckeCharacters hspan_ne
  have hQ_near : ∀ᶠ r : ℝ in 𝓝 0, ∀ ψ ∈ Qset, ∀ z : ℂ, ‖z - 1‖ ≤ r → r ≤ ‖regularLHecke ψ z‖ := by
    refine hQ_fin.eventually_all.mpr fun ψ hψ ↦ ?_
    have hψ_fin : IsFiniteOrderHecke ψ := ⟨2, two_pos, fun c ↦ by
      have := DFunLike.congr_fun hψ.1 c; simpa [sq] using this⟩
    exact eventually_le_norm_regularLHecke hψ_fin (entireLHecke_one_ne_zero_of_sq_eq_one hψ.1)
  let B : ℕ := A * d + 1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have h_log : Tendsto (fun X : ℝ ↦ (B : ℕ) * Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop hB_pos
  have h_inv : Tendsto (fun X : ℝ ↦ 1 / ((B : ℕ) * Real.log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_log
  have h_small : (fun X : ℝ ↦ 4 * ((B : ℕ) * Real.log X) ^ 25) =o[atTop] id := by
    simpa only [mul_pow, ← mul_assoc] using
      (Real.isLittleO_pow_log_id_atTop (n := 25)).const_mul_left (4 * ((B : ℕ) : ℝ) ^ 25)
  filter_upwards [h_log.eventually_ge_atTop L₁, h_small.eventuallyLE, eventually_ge_atTop (2 : ℝ),
    h_inv.eventually hQ_near] with X hl h_pow hX h_near k hk χ s hq hs
  set l : ℝ := (B : ℕ) * Real.log X with l_def
  have hX_pos : 0 < X := by linarith
  have hl10 : (10 ^ 10 : ℝ) ≤ l := hL₁_10.trans hl
  have hl_pow : 0 < l ^ 25 := pow_pos (by linarith) 25
  replace h_pow : 4 * l ^ 25 ≤ X := (le_abs_self _).trans (h_pow.trans_eq (abs_of_pos hX_pos))
  have h_exp : Real.exp l = X ^ (A * d) * X := by
    rw [l_def, Real.exp_natCast_mul, Real.exp_log hX_pos, pow_succ]
  have h_cond : (Ideal.absNorm (alpogeDirichletBaseChange K χ).conductor : ℝ) ≤ Real.exp l := by
    have hle : (Ideal.absNorm (alpogeDirichletBaseChange K χ).conductor : ℝ) ≤
        ((M ^ k : ℕ) : ℝ) ^ d := by
      exact_mod_cast absNorm_conductor_alpogeDirichletBaseChange_le K χ
    have hle2 : ((M ^ k : ℕ) : ℝ) ^ d ≤ X ^ (A * d) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa using hq) d
    have h1 : 1 ≤ X := by linarith
    have h2 : X ^ (A * d) ≤ X ^ (A * d) * X := le_mul_of_one_le_right (by positivity) h1
    exact hle.trans (hle2.trans (h2.trans_eq h_exp.symm))
  have h_re_lower : 1 - 1 / l ^ 25 ≤ s.re := by
    have h_inv_le : X⁻¹ ≤ 1 / l ^ 25 := by
      simpa using inv_anti₀ hl_pow (show l ^ 25 ≤ X by linarith)
    have h_re : |s.re - 1| ≤ X⁻¹ := by simpa using (Complex.abs_re_le_norm (s - 1)).trans hs
    linarith [abs_le.1 h_re]
  have h_norm : ‖s‖ ≤ Real.exp l := by
    have h2 : ‖s‖ ≤ 2 := by
      linarith [norm_le_norm_sub_add s 1, norm_one (α := ℂ),
        inv_le_one_of_one_le₀ (show 1 ≤ X by linarith)]
    linarith [Real.add_one_le_exp l]
  have h_not_small : (alpogeDirichletBaseChange K χ) ^ 2 = 1 →
      ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularLHecke (alpogeDirichletBaseChange K χ) z‖ := by
    intro hsq
    have hmemQ : alpogeDirichletBaseChange K χ ∈ Qset := by
      refine ⟨hsq, conductor_dvd_sq_of_sq_eq_one hM hsq fun v hv ↦ ?_⟩
      have hdvd_k : v.asIdeal ∣ Ideal.span {((M ^ k : ℕ) : 𝓞 K)} :=
        hv.trans (conductor_alpogeDirichletBaseChange_dvd K χ)
      rw [Ideal.dvd_span_singleton, Nat.cast_pow] at hdvd_k
      exact v.isPrime.mem_of_pow_mem k hdvd_k
    exact h_near (alpogeDirichletBaseChange K χ) hmemQ
  exact (hZFR (alpogeDirichletBaseChange K χ) (isFiniteOrderHecke_alpogeDirichletBaseChange K χ)
    hl h_cond h_not_small h_re_lower h_norm).imp_right fun h_le ↦ by linarith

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

/-- Finite set of height-one primes of `𝓞 K` dividing `M`. -/
private def primesDividingNat (K : Type) [Field K] [NumberField K] (M : ℕ) [NeZero M] :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  have hM_ne : Ideal.span {(M : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast NeZero.ne M
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K)
    (Ideal.absNorm (Ideal.span {(M : 𝓞 K)}))).preimage
      HeightOneSpectrum.asIdeal_injective.injOn |>.subset
      (t := {v : HeightOneSpectrum (𝓞 K) | (M : 𝓞 K) ∈ v.asIdeal}) fun v hv ↦
        Nat.le_of_dvd (Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff).not.mpr hM_ne))
          (map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hv))).toFinset

private lemma mem_primesDividingNat {K : Type} [Field K] [NumberField K] {M : ℕ} [NeZero M]
    {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesDividingNat K M ↔ (M : 𝓞 K) ∈ v.asIdeal := by
  simp [primesDividingNat]

/-- Local Euler correction term at a prime `v ∣ M`:
`E(χ, v, s) = log (N v) * (χ(v) * (N v)^(-s)) / (1 - χ(v) * (N v)^(-s))`. -/
private def eulerCorrectionTerm {K : Type} [Field K] [NumberField K]
    (ψ : GroundTheory.Global.HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) *
    (ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) /
    (1 - ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

private lemma one_lt_absNorm_asIdeal' {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := (Ideal.absNorm_eq_one_iff).not.mpr v.isPrime.ne_top
  omega

private lemma norm_eulerCorrectionTerm_le {K : Type} [Field K] [NumberField K]
    (ψ : GroundTheory.Global.HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖eulerCorrectionTerm ψ v s‖ ≤ 4 * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hv2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast one_lt_absNorm_asIdeal' v
  have hv_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_nonneg (by linarith)
  set w : ℂ := ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have hw_le : ‖w‖ ≤ (3 / 4 : ℝ) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, neg_re]
    have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos two_pos hv2 (by norm_num)
    have h2sq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      norm_num
    have h2le : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 :=
      (sq_le_sq₀ (Real.rpow_nonneg two_pos.le _) (by norm_num)).mp h2sq
    calc ‖ψ.coeff v.asIdeal‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
        ≤ 1 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul (ψ.norm_coeff_le _) hpow
          (Real.rpow_nonneg hv_pos.le _) zero_le_one
      _ ≤ 3 / 4 := by linarith
  have hden_ge : (1 / 4 : ℝ) ≤ ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  rw [eulerCorrectionTerm, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog_nn]
  calc Real.log (Ideal.absNorm v.asIdeal : ℝ) * ‖w‖ / ‖1 - w‖
      ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) * 1 / (1 / 4) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hw_le.trans (by norm_num)) hlog_nn)
          (by norm_num) hden_ge
    _ = 4 * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by ring

private lemma analyticAt_eulerCorrectionTerm {K : Type} [Field K] [NumberField K]
    (ψ : GroundTheory.Global.HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (eulerCorrectionTerm ψ v) s := by
  have hv2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast one_lt_absNorm_asIdeal' v
  have hv_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by linarith
  have hcpow_an : AnalyticAt ℂ (fun z : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) s := by
    have heq : (fun z : ℂ ↦ (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) =
        fun z ↦ Complex.exp (Complex.log (Ideal.absNorm v.asIdeal : ℂ) * (-z)) := by
      ext z
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv_pos.ne')]
    rw [heq]
    exact (analyticAt_const.mul analyticAt_id.neg).cexp
  have hden_ne : 1 - ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
    have hlt : ‖ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, neg_re]
      calc ‖ψ.coeff v.asIdeal‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (ψ.norm_coeff_le _) (Real.rpow_nonneg hv_pos.le _)
        _ < 1 := by
            rw [one_mul]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact (IsUnit.one_sub_of_norm_lt_one hlt).ne_zero
  exact (analyticAt_const.mul (analyticAt_const.mul hcpow_an)).div
    (analyticAt_const.sub (analyticAt_const.mul hcpow_an)) hden_ne

/-- Difference between `heckeVonMangoldtCoeff (alpogeDirichletBaseChange K χ)` and the twisted
ideal von Mangoldt function `n ↦ χ n * ∑_{N I = n} Λ_K(I)` equals the geometric series over
primes `v ∣ M`. -/
private lemma LSeriesHasSum_dirichlet_mul_idealVonMangoldt {K : Type} [Field K] [NumberField K]
    {M k : ℕ} [NeZero M] (hk : 1 ≤ k) (χ : DirichletCharacter ℂ (M ^ k)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum
      (fun n : ℕ ↦ χ n *
        ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
          New.Tower.idealVonMangoldt K I : ℝ) : ℂ))
      s
      ((if alpogeDirichletBaseChange K χ = 1 then (1 : ℂ) else 0) / (s - 1) -
        logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) s -
        ∑ v ∈ primesDividingNat K M, eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v s) := by
  set ψ := alpogeDirichletBaseChange K χ
  have hψ : IsFiniteOrderHecke ψ := isFiniteOrderHecke_alpogeDirichletBaseChange K χ
  have hmain := LSeriesHasSum_hecke_mul_idealVonMangoldt hψ hs
  -- For each `v ∈ primesDividingNat K M`, compute the geometric series of `v ^ r` (`r ≥ 1`).
  let g_v (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : ℂ :=
    if h : ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n then
      ψ.coeff (v.asIdeal ^ h.choose) * (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)
    else 0
  have hgv_hasSum (v : HeightOneSpectrum (𝓞 K)) :
      LSeriesHasSum (g_v v) s (eulerCorrectionTerm ψ v s) := by
    have hv_gt : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_asIdeal' v
    have hv_pos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast (zero_lt_one.trans hv_gt)
    have hcoeff_pow (r : ℕ) : ψ.coeff (v.asIdeal ^ r) = ψ.coeff v.asIdeal ^ r := by
      induction r with
      | zero => simp [Ideal.one_eq_top]
      | succ r ih => rw [pow_succ, pow_succ, ψ.coeff_mul, ih]
    set w : ℂ := ψ.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, neg_re]
      calc ‖ψ.coeff v.asIdeal‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ 1 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (ψ.norm_coeff_le _) (Real.rpow_nonneg hv_pos.le _)
        _ < 1 := by
            rw [one_mul]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hv_gt) (by linarith)
    have hgeom : HasSum (fun r : ℕ ↦ (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * w ^ (r + 1))
        (eulerCorrectionTerm ψ v s) := by
      have h1 : HasSum (fun r : ℕ ↦ w ^ r) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw_lt
      have h2 := (h1.mul_left w).mul_left (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ)
      rw [show (Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℂ) * (w * (1 - w)⁻¹) =
          eulerCorrectionTerm ψ v s by rw [eulerCorrectionTerm, div_eq_mul_inv]; ring] at h2
      exact h2.congr_fun fun r ↦ by rw [pow_succ']
    -- Push `hgeom` along the injection `r ↦ (N v) ^ (r + 1)`.
    let emb : ℕ → ℕ := fun r ↦ Ideal.absNorm v.asIdeal ^ (r + 1)
    have hemb_inj : Function.Injective emb := fun r₁ r₂ h ↦
      Nat.succ.inj (Nat.pow_right_injective hv_gt h)
    refine (Function.Injective.hasSum_iff hemb_inj ?_).mp (hgeom.congr_fun fun r ↦ ?_)
    · intro n hn
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [LSeries.term_of_ne_zero h0]
        have hnot : ¬ ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n := by
          rintro ⟨r, hr, rfl⟩
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
          exact hn ⟨r', rfl⟩
        simp [g_v, hnot]
    · have hex : ∃ r' : ℕ, 0 < r' ∧ Ideal.absNorm v.asIdeal ^ r' = emb r :=
        ⟨r + 1, Nat.succ_pos r, rfl⟩
      have hch : hex.choose = r + 1 := Nat.pow_right_injective hv_gt hex.choose_spec.2
      have hemb_ne : emb r ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hv_gt).ne'
      change LSeries.term (g_v v) s (emb r) = _
      rw [LSeries.term_of_ne_zero hemb_ne]
      simp only [g_v, dite_eq_left hex, hch, hcoeff_pow, emb, Nat.cast_pow, div_eq_mul_inv,
        ← Complex.cpow_neg, w, mul_pow]
      have hpow_cpow (k : ℕ) : ((Ideal.absNorm v.asIdeal : ℂ) ^ k) ^ (-s) =
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, pow_succ, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
            Complex.ofReal_mul_cpow (pow_nonneg hv_pos.le m), Complex.ofReal_pow,
            Complex.ofReal_natCast, ih]
      rw [hpow_cpow (r + 1)]; ring
  have hsum_corr := LSeriesHasSum.sum fun v (_ : v ∈ primesDividingNat K M) ↦ hgv_hasSum v
  have hdiff := hmain.sub hsum_corr
  -- Show pointwise equality of coefficients.
  refine hdiff.congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    congr 1
    symm
    simp only [Pi.sub_apply, Finset.sum_apply]
    change heckeVonMangoldtCoeff ψ n - ∑ v ∈ primesDividingNat K M, g_v v n =
      χ n * ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
        New.Tower.idealVonMangoldt K I : ℝ) : ℂ)
    have hfinN : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Fintype.ofFinite _
    have hfinN' : {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}.Finite :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).subset fun _ h ↦ h.2
    have hsum_eq_finset :
        ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
          New.Tower.idealVonMangoldt K I : ℝ) : ℂ) =
        ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (New.Tower.idealVonMangoldt K I.1 : ℂ) := by
      rw [show (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), New.Tower.idealVonMangoldt K I) =
          ∑ᶠ I ∈ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = n}, New.Tower.idealVonMangoldt K I from rfl,
        finsum_mem_eq_finite_toFinset_sum _ hfinN', Complex.ofReal_sum]
      let e : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ≃ hfinN'.toFinset :=
        { toFun := fun I ↦ ⟨I.1, hfinN'.mem_toFinset.mpr
            ⟨fun h0 ↦ hn (by rw [← I.2, h0, Ideal.absNorm_bot]), I.2⟩⟩
          invFun := fun I ↦ ⟨I.1, (hfinN'.mem_toFinset.mp I.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact ((Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).trans (Finset.sum_coe_sort _ _)).symm
    rw [heckeVonMangoldtCoeff, tsum_fintype, hsum_eq_finset, Finset.mul_sum]
    -- Split the sum over `I` by whether `I` is a power of some `v ∈ primesDividingNat K M`.
    by_cases hcop : Nat.Coprime n (M ^ k)
    · -- Case 1: `n` is coprime to `M ^ k`, hence to `M`. Every `g_v v n = 0` and `ψ.coeff I = χ n`
      -- whenever `idealVonMangoldt K I ≠ 0`.
      have hcopM : Nat.Coprime n M := hcop.coprime_dvd_right (dvd_pow_self M (by omega))
      have hgv0 : ∀ v ∈ primesDividingNat K M, g_v v n = 0 := by
        intro v hv
        refine dite_eq_right ?_
        rintro ⟨r, hr, hrn⟩
        have hM_mem : (M : 𝓞 K) ∈ v.asIdeal := mem_primesDividingNat.mp hv
        have hdvd_M : Ideal.absNorm v.asIdeal ∣ M ^ Module.finrank ℚ K := by
          have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hM_mem)
          rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow,
            Int.natAbs_natCast, NumberField.RingOfIntegers.rank K] at h1
          exact h1
        have hdvd_n : Ideal.absNorm v.asIdeal ∣ n := hrn ▸ dvd_pow_self _ hr.ne'
        have hgcd : Ideal.absNorm v.asIdeal ∣ Nat.gcd n (M ^ Module.finrank ℚ K) :=
          Nat.dvd_gcd hdvd_n hdvd_M
        rw [hcopM.pow_right (Module.finrank ℚ K), Nat.dvd_one] at hgcd
        exact (one_lt_absNorm_asIdeal' v).ne' hgcd
      rw [Finset.sum_eq_zero hgv0, sub_zero]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hΛ : New.Tower.idealVonMangoldt K I.1 = 0
      · simp [hΛ]
      · have hIpow : ∃ (P : Ideal (𝓞 K)) (r : ℕ), P.IsMaximal ∧ 0 < r ∧ I.1 = P ^ r := by
          by_contra hnot
          exact hΛ (by unfold New.Tower.idealVonMangoldt; exact dite_eq_right hnot)
        obtain ⟨P, r, hP, hr, hIeq⟩ := hIpow
        let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, New.Tower.isMaximal_ne_bot K hP⟩
        have hv_not : ((M ^ k : ℕ) : 𝓞 K) ∉ v.asIdeal := by
          intro hmem
          have hdvd_Mk : Ideal.absNorm v.asIdeal ∣ (M ^ k) ^ Module.finrank ℚ K := by
            have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hmem)
            rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow,
              Int.natAbs_natCast, NumberField.RingOfIntegers.rank K] at h1
            exact h1
          have hdvd_n : Ideal.absNorm v.asIdeal ∣ n := by
            rw [← I.2, hIeq, map_pow]
            exact dvd_pow_self _ hr.ne'
          have hgcd : Ideal.absNorm v.asIdeal ∣ Nat.gcd n ((M ^ k) ^ Module.finrank ℚ K) :=
            Nat.dvd_gcd hdvd_n hdvd_Mk
          rw [hcop.pow_right (Module.finrank ℚ K), Nat.dvd_one] at hgcd
          exact (one_lt_absNorm_asIdeal' v).ne' hgcd
        have hcoeff_pow (m : ℕ) : ψ.coeff (v.asIdeal ^ m) = ψ.coeff v.asIdeal ^ m := by
          induction m with
          | zero => simp [Ideal.one_eq_top]
          | succ m ih => rw [pow_succ, pow_succ, ψ.coeff_mul, ih]
        have hψI : ψ.coeff I.1 = χ n := by
          rw [hIeq, show P = v.asIdeal from rfl, hcoeff_pow r,
            coeff_alpogeDirichletBaseChange_of_not_dvd K χ hv_not, ← map_pow, ← Nat.cast_pow,
            ← map_pow Ideal.absNorm, show v.asIdeal ^ r = I.1 from hIeq.symm, I.2]
        rw [hψI]
    · -- Case 2: `¬ Nat.Coprime n (M ^ k)`, so `χ n = 0`. Every nonzero `Λ_K(I)` term comes from a
      -- prime power `I = v ^ r` with `v ∈ primesDividingNat K M` (since `n` is a prime power
      -- sharing a prime factor with `M`).
      have hχ0 : χ n = 0 := by
        rw [MulChar.map_nonunit]
        rwa [ZMod.isUnit_iff_coprime]
      rw [hχ0]
      simp only [zero_mul, Finset.sum_const_zero]
      rw [sub_eq_zero]
      -- Match the two finite sums via the map `v ↦ v ^ r` when `(N v)^r = n`.
      let S := (primesDividingNat K M).filter fun v ↦ ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n
      have hRHS_eq : ∑ v ∈ primesDividingNat K M, g_v v n =
          ∑ v ∈ S, g_v v n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases h : ∃ r : ℕ, 0 < r ∧ Ideal.absNorm v.asIdeal ^ r = n <;> simp [g_v, h]
      rw [hRHS_eq]
      let toI : S → {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := fun v ↦
        let h := (Finset.mem_filter.mp v.2).2
        ⟨v.1.asIdeal ^ h.choose, by rw [map_pow]; exact h.choose_spec.2⟩
      have htoI_inj : Function.Injective toI := by
        rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have heqI : v₁.asIdeal ^ h1.choose = v₂.asIdeal ^ h2.choose := congrArg Subtype.val hEq
        have hdvd : v₁.asIdeal ∣ v₂.asIdeal ^ h2.choose :=
          heqI ▸ dvd_pow_self _ h1.choose_spec.1.ne'
        exact Subtype.ext (GroundTheory.Global.heightOneSpectrum_eq_of_dvd_pow hdvd)
      rw [← Finset.sum_coe_sort S (fun v ↦ g_v v n)]
      have hterm_eq : ∀ v : S,
          ψ.coeff (toI v).1 * (New.Tower.idealVonMangoldt K (toI v).1 : ℂ) = g_v v.1 n := by
        rintro ⟨v, hv⟩
        have h := (Finset.mem_filter.mp hv).2
        simp only [toI, g_v, dite_eq_left h]
        rw [New.Tower.idealVonMangoldt_prime_pow K v.isMaximal h.choose_spec.1]
      have hsub_eq : ∑ I ∈ (Finset.univ : Finset S).image toI,
          ψ.coeff I.1 * (New.Tower.idealVonMangoldt K I.1 : ℂ) =
          ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          ψ.coeff I.1 * (New.Tower.idealVonMangoldt K I.1 : ℂ) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun I _ hnot ↦ ?_
        by_cases hΛ : New.Tower.idealVonMangoldt K I.1 = 0
        · simp [hΛ]
        · exfalso
          have hIpow : ∃ (P : Ideal (𝓞 K)) (r : ℕ), P.IsMaximal ∧ 0 < r ∧ I.1 = P ^ r := by
            by_contra hnotp
            exact hΛ (by unfold New.Tower.idealVonMangoldt; exact dite_eq_right hnotp)
          obtain ⟨P, r, hP, hr, hIeq⟩ := hIpow
          let v : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, New.Tower.isMaximal_ne_bot K hP⟩
          -- Since `¬ Nat.Coprime n (M ^ k)` and `n = (N v)^r` is a prime power, `p ∣ M` and `p ∈ v`.
          have hcopM : ¬ Nat.Coprime n M := fun h ↦ hcop (h.pow_right k)
          have hv_memM : (M : 𝓞 K) ∈ v.asIdeal := by
            -- Let `p` be the rational prime under `v.asIdeal`.
            have hunder_prime : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
            have hunder_ne : v.asIdeal.under ℤ ≠ ⊥ := by
              intro hbot
              have hne : Ideal.absNorm v.asIdeal ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.mpr v.ne_bot
              have hmem : (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal.under ℤ := by
                change algebraMap ℤ (𝓞 K) (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal
                simpa using Ideal.absNorm_mem v.asIdeal
              rw [hbot, Ideal.mem_bot] at hmem
              exact hne (Int.natCast_eq_zero.mp hmem)
            obtain ⟨p_int, hp_span⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
            change v.asIdeal.under ℤ = Ideal.span {p_int} at hp_span
            have hp_int_prime : Prime p_int := by
              have hne : p_int ≠ 0 := fun h0 ↦ hunder_ne (by rw [hp_span, h0, Ideal.span_singleton_zero])
              exact (Ideal.span_singleton_prime hne).mp (hp_span ▸ hunder_prime)
            let p := p_int.natAbs
            have hp_prime : p.Prime := Int.prime_iff_natAbs_prime.mp hp_int_prime
            have hlo : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
              rw [hp_span]
              exact (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs p_int)).symm⟩
            have hNv : Ideal.absNorm v.asIdeal = p ^ v.asIdeal.inertiaDeg ℤ :=
              (Ideal.pow_inertiaDeg p v.asIdeal).symm
            have hn_pow : n = p ^ (v.asIdeal.inertiaDeg ℤ * r) := by
              rw [← I.2, hIeq, map_pow, show P = v.asIdeal from rfl, hNv, ← pow_mul]
            have hp_dvd_M : p ∣ M := by
              by_contra hndvd
              have hcop_p : Nat.Coprime p M := (hp_prime.coprime_iff_not_dvd).mpr hndvd
              exact hcopM (hn_pow ▸ hcop_p.pow_left _)
            obtain ⟨m', hm'⟩ := hp_dvd_M
            have hp_in_v : (p : 𝓞 K) ∈ v.asIdeal := by
              have h1 : (p : ℤ) ∈ v.asIdeal.under ℤ := by
                rw [← hlo.over]; exact Ideal.subset_span rfl
              change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ v.asIdeal at h1
              simpa using h1
            rw [hm', Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ hp_in_v
          have hv_ex : ∃ r' : ℕ, 0 < r' ∧ Ideal.absNorm v.asIdeal ^ r' = n :=
            ⟨r, hr, by rw [← map_pow, show v.asIdeal ^ r = I.1 from hIeq.symm, I.2]⟩
          have hv_S : v ∈ S := Finset.mem_filter.mpr ⟨mem_primesDividingNat.mpr hv_memM, hv_ex⟩
          have hch_eq : hv_ex.choose = r :=
            Nat.pow_right_injective (one_lt_absNorm_asIdeal' v)
              (hv_ex.choose_spec.2.trans (by rw [← I.2, hIeq, map_pow]))
          have htoI_eq : toI ⟨v, hv_S⟩ = I := by
            apply Subtype.ext
            change v.asIdeal ^ hv_ex.choose = I.1
            rw [hch_eq]; exact hIeq.symm
          exact hnot (Finset.mem_image.mpr ⟨⟨v, hv_S⟩, Finset.mem_univ _, htoI_eq⟩)
      rw [← hsub_eq, Finset.sum_image (fun a _ b _ h ↦ htoI_inj h)]
      exact Finset.sum_congr rfl fun v _ ↦ hterm_eq v

/-- Number of Dirichlet characters mod `q` whose base-change to `K` is trivial. -/
private def kerBaseChangeCard (K : Type) [Field K] [NumberField K] (q : ℕ) [NeZero q] : ℕ :=
  (Finset.univ.filter fun χ : DirichletCharacter ℂ q ↦ alpogeDirichletBaseChange K χ = 1).card

private lemma one_le_kerBaseChangeCard (K : Type) [Field K] [NumberField K] (q : ℕ) [NeZero q] :
    1 ≤ kerBaseChangeCard K q := by
  have h1 : (1 : DirichletCharacter ℂ q) ∈ Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q ↦ alpogeDirichletBaseChange K χ = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, alpogeDirichletBaseChange_one K⟩
  exact Finset.one_le_card.mpr ⟨1, h1⟩

/-- The holomorphic numerator `F z` in Newman's method for `splitResidueClass K (M ^ k)`. -/
private def splitNewmanF (K : Type) [Field K] [NumberField K] (M k : ℕ) [NeZero M] (z : ℂ) : ℂ :=
  ((kerBaseChangeCard K (M ^ k) : ℂ) - z * ∑ χ : DirichletCharacter ℂ (M ^ k),
    (logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) +
      ∑ v ∈ primesDividingNat K M, eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z))) /
    (((M ^ k).totient : ℂ) * (Module.finrank ℚ K : ℂ))

private lemma hasSum_splitResidueClass {K : Type} [Field K] [NumberField K]
    {M k : ℕ} [NeZero M] (hk : 1 ≤ k) {z : ℂ} (hz : 0 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ (splitResidueClass K (M ^ k) n : ℂ)) (1 + z)
      (splitNewmanF K M k z / z) := by
  set q := M ^ k
  have hre : 1 < (1 + z).re := by simpa using hz
  have hcoeff : (fun n : ℕ ↦ (splitResidueClass K q n : ℂ)) =
      (((q.totient : ℂ) * (Module.finrank ℚ K : ℂ))⁻¹) •
        ∑ χ : DirichletCharacter ℂ q, fun n : ℕ ↦
          χ n * ((∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
            New.Tower.idealVonMangoldt K I : ℝ) : ℂ) := by
    ext n
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.sum_mul]
    have horth : ∑ χ : DirichletCharacter ℂ q, χ n =
        if (n : ZMod q) = 1 then (q.totient : ℂ) else 0 :=
      DirichletCharacter.sum_characters_eq ℂ (n : ZMod q)
    rw [horth, splitResidueClass]
    split_ifs with h
    · push_cast
      have hq_ne : (q.totient : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
      have hd_ne : (Module.finrank ℚ K : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
      field_simp [hq_ne, hd_ne]
    · simp
  have hval : splitNewmanF K M k z / z =
      (((q.totient : ℂ) * (Module.finrank ℚ K : ℂ))⁻¹) *
        ∑ χ : DirichletCharacter ℂ q,
          ((if alpogeDirichletBaseChange K χ = 1 then (1 : ℂ) else 0) / (1 + z - 1) -
            logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) -
            ∑ v ∈ primesDividingNat K M,
              eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z)) := by
    have hz_ne : z ≠ 0 := ne_zero_of_re_pos hz
    have hq_ne : (q.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have hd_ne : (Module.finrank ℚ K : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hsum_ite : (∑ χ : DirichletCharacter ℂ q,
        (if alpogeDirichletBaseChange K χ = 1 then (1 : ℂ) else 0)) =
        (kerBaseChangeCard K q : ℂ) := by
      rw [kerBaseChangeCard, Finset.sum_boole]
    simp only [splitNewmanF, add_sub_cancel_left, Finset.sum_sub_distrib, ← Finset.sum_div,
      hsum_ite, Finset.sum_add_distrib]
    dsimp only [q] at hq_ne ⊢
    field_simp [hz_ne, hq_ne, hd_ne]
    ring
  rw [hcoeff, hval]
  exact (LSeriesHasSum.sum fun χ _ ↦ LSeriesHasSum_dirichlet_mul_idealVonMangoldt hk χ hre).smul _

/-- Analytic bound `kerBaseChangeCard K (M ^ k) ≤ Module.finrank ℚ K` (zero CFT needed:
follows directly from comparing `ε * LSeries a_K (1 + ε)` with `ε * LSeries (residueClass 1) (1 + ε)`
as `ε → 0+`). -/
private lemma kerBaseChangeCard_le_finrank {K : Type} [Field K] [NumberField K]
    {M k : ℕ} [NeZero M] (hk : 1 ≤ k) :
    kerBaseChangeCard K (M ^ k) ≤ Module.finrank ℚ K := by
  set q := M ^ k
  -- Every `entireLHecke (alpogeDirichletBaseChange K χ) 1 ≠ 0` by `eventually_norm_logDeriv_entireLHecke_le`.
  have hne1 (χ : DirichletCharacter ℂ q) :
      entireLHecke (alpogeDirichletBaseChange K χ) 1 ≠ 0 := by
    obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
      (eventually_norm_logDeriv_entireLHecke_le (isFiniteOrderHecke_alpogeDirichletBaseChange K χ))
    let l := max L 2
    have hl1 : (1 : ℝ) ≤ l := by linarith [le_max_right L (2 : ℝ)]
    have hre : 1 - 1 / l ^ 25 ≤ (1 : ℂ).re := by simp; positivity
    have hnorm : ‖(1 : ℂ)‖ ≤ Real.exp l := by
      rw [norm_one]; exact Real.one_le_exp (by linarith)
    exact (hL l (le_max_left _ _) 1 hre hnorm).1
  have hF_cont : ContinuousAt (splitNewmanF K M k) 0 := by
    have h_an : AnalyticAt ℂ (splitNewmanF K M k) 0 := by
      unfold splitNewmanF
      have hsum_an : AnalyticAt ℂ (fun z : ℂ ↦ ∑ χ : DirichletCharacter ℂ q,
          (logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) +
            ∑ v ∈ primesDividingNat K M,
              eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z))) 0 := by
        refine Finset.analyticAt_fun_sum (f := fun (χ : DirichletCharacter ℂ q) (z : ℂ) ↦
            logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) +
              ∑ v ∈ primesDividingNat K M,
                eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z))
          Finset.univ fun χ _ ↦ ?_
        have hψ := isFiniteOrderHecke_alpogeDirichletBaseChange K χ
        have hld : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv (entireLHecke (alpogeDirichletBaseChange K χ))
            (1 + z)) 0 := by
          have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ (1 : ℂ) + z) 0 := analyticAt_const.add analyticAt_id
          have h1 : AnalyticAt ℂ (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + (0 : ℂ)) := by
            rw [add_zero]; exact analyticAt_entireLHecke hψ 1
          have hne : entireLHecke (alpogeDirichletBaseChange K χ) (1 + (0 : ℂ)) ≠ 0 := by
            rw [add_zero]; exact hne1 χ
          exact (h1.deriv.div h1 hne).comp hcomp
        refine hld.add (Finset.analyticAt_fun_sum (f := fun v (z : ℂ) ↦
            eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z))
          (primesDividingNat K M) fun v _ ↦ ?_)
        exact (analyticAt_eulerCorrectionTerm _ v
          (by norm_num : (1 / 2 : ℝ) < (1 + (0 : ℂ)).re)).comp (analyticAt_const.add analyticAt_id)
      exact (analyticAt_const.sub (analyticAt_id.mul hsum_an)).div analyticAt_const
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne')
          (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'))
    exact h_an.continuousAt
  have hF0 : (splitNewmanF K M k 0).re =
      (kerBaseChangeCard K q : ℝ) / ((q.totient : ℝ) * (Module.finrank ℚ K : ℝ)) := by
    simp only [splitNewmanF, q, zero_mul, sub_zero]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
  have htend_K : Tendsto (fun ε : ℝ ↦ (splitNewmanF K M k (ε : ℂ)).re) (𝓝[>] (0 : ℝ))
      (𝓝 ((kerBaseChangeCard K q : ℝ) / ((q.totient : ℝ) * (Module.finrank ℚ K : ℝ)))) := by
    rw [← hF0]
    have hcomp : ContinuousAt (fun ε : ℝ ↦ (splitNewmanF K M k (ε : ℂ)).re) 0 :=
      ContinuousAt.comp (f := fun ε : ℝ ↦ splitNewmanF K M k (ε : ℂ)) (g := Complex.re)
        Complex.continuous_re.continuousAt
        (ContinuousAt.comp (f := Complex.ofReal) (g := splitNewmanF K M k)
          (by simpa using hF_cont) Complex.continuous_ofReal.continuousAt)
    exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
  -- Compare with `New.hasSum_residueClass_one q`:
  let G (z : ℂ) : ℂ :=
    (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / (q.totient : ℂ)
  have hG_cont : ContinuousAt G 0 := by
    have h_an : AnalyticAt ℂ G 0 := by
      unfold G
      have hsum_an : AnalyticAt ℂ
          (fun z : ℂ ↦ ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) 0 := by
        refine Finset.analyticAt_fun_sum (f := fun (χ : DirichletCharacter ℂ q) (z : ℂ) ↦
            logDeriv (entireL χ) (1 + z)) Finset.univ fun χ _ ↦ ?_
        have hne : entireL χ (1 + (0 : ℂ)) ≠ 0 := by
          rw [add_zero]
          exact New.entireL_ne_zero χ le_rfl
        have h1 : AnalyticAt ℂ (entireL χ) (1 + (0 : ℂ)) :=
          New.analyticAt_entireL χ (1 + (0 : ℂ))
        exact (h1.deriv.div h1 hne).comp (analyticAt_const.add analyticAt_id)
      exact (analyticAt_const.sub (analyticAt_id.mul hsum_an)).div analyticAt_const
        (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne')
    exact h_an.continuousAt
  have hG0 : (G 0).re = 1 / (q.totient : ℝ) := by simp [G]
  have htend_Q : Tendsto (fun ε : ℝ ↦ (G (ε : ℂ)).re) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / (q.totient : ℝ))) := by
    rw [← hG0]
    have hcomp : ContinuousAt (fun ε : ℝ ↦ (G (ε : ℂ)).re) 0 :=
      ContinuousAt.comp (f := fun ε : ℝ ↦ G (ε : ℂ)) (g := Complex.re)
        Complex.continuous_re.continuousAt
        (ContinuousAt.comp (f := Complex.ofReal) (g := G)
          (by simpa using hG_cont) Complex.continuous_ofReal.continuousAt)
    exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (splitNewmanF K M k (ε : ℂ)).re ≤ (G (ε : ℂ)).re := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hεC : 0 < (ε : ℂ).re := by simpa using hε
    have hsK := hasSum_splitResidueClass (K := K) (M := M) hk hεC
    have hsQ := New.hasSum_residueClass_one q hεC
    have hreK := (Complex.hasSum_re hsK).mul_left ε
    have hreQ := (Complex.hasSum_re hsQ).mul_left ε
    have hsumK : ε * (splitNewmanF K M k (ε : ℂ) / (ε : ℂ)).re = (splitNewmanF K M k (ε : ℂ)).re := by
      rw [Complex.div_ofReal_re, mul_div_cancel₀ _ hε.ne']
    have hsumQ : ε * (G (ε : ℂ) / (ε : ℂ)).re = (G (ε : ℂ)).re := by
      rw [Complex.div_ofReal_re, mul_div_cancel₀ _ hε.ne']
    rw [hsumK] at hreK
    rw [hsumQ] at hreQ
    refine hasSum_le (fun n ↦ ?_) hreK hreQ
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      have hpow : ((n : ℂ) ^ (1 + (ε : ℂ))) = (((n : ℝ) ^ (1 + ε) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, show (1 : ℂ) + (ε : ℂ) = ((1 + ε : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [hpow, Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right (splitResidueClass_le_residueClass K q n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hlim : (kerBaseChangeCard K q : ℝ) / ((q.totient : ℝ) * (Module.finrank ℚ K : ℝ)) ≤
      1 / (q.totient : ℝ) :=
    le_of_tendsto_of_tendsto htend_K htend_Q hle_ev
  have hq_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hd_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hreal : (kerBaseChangeCard K q : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hq_pos hd_pos) hq_pos] at hlim
    nlinarith
  exact_mod_cast hreal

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

/-- **Lemma P (`(H-P)`):** Let `K / ℚ` be a finite Galois extension, `4 ∣ M`, and `A : ℕ`.
For all sufficiently large `W`, every `k > 1` with `M ^ k ≤ W ^ A`, and every `U ∈ [W, W ^ A]`,
there is a rational prime `p` with `p ≡ 1 [MOD M ^ k]`, `New.IsSplitCompletely K p`, and
`Real.log p ∈ [U, U + W]`. -/
theorem exists_prime_modEq_one_split_log_mem (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A → ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ New.General.IsSplitCompletely K p ∧
        Real.log p ∈ Set.Icc U (U + W) := by
  let b (n : ℕ) : ℂ := ↑(if n.Prime then 0 else vonMangoldt n : ℝ)
  have h_sum : Summable fun n ↦ ‖term b (1 + -4⁻¹) n‖ := by
    refine (ArithmeticFunction.vonMangoldt.summable_nonprime_div_rpow
      (σ := (1 + -(4 : ℂ)⁻¹).re)
      (by norm_num [Complex.inv_re, Complex.normSq_apply])).congr fun n ↦ ?_
    rw [norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    simp [b, hn, apply_ite, abs_of_nonneg vonMangoldt_nonneg]
  obtain ⟨C, hC⟩ := h_sum
  let C_M : ℝ := ∑ v ∈ primesDividingNat K M, 4 * Real.log (Ideal.absNorm v.asIdeal : ℝ)
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  rw [← Real.comap_sqrt_atTop, eventually_comap]
  filter_upwards [eventually_norm_logDeriv_alpogeDirichletBaseChange_le K (2 * A) hM,
    (tendsto_exp_mul_div_rpow_atTop (↑(4 * A) : ℝ) (4⁻¹ : ℝ) (by positivity)).eventually_gt_atTop
      (Real.exp 2 * 3 * d),
    eventually_ge_atTop (200 : ℝ), eventually_ge_atTop C, eventually_ge_atTop (2 * C_M),
    eventually_ge_atTop (Real.log ((NumberField.discr K).natAbs + 1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with
    X h_free h_exp hX200 hXC hXCM hXdiscr hX W hW k hk hq U ⟨hWU, hU⟩
  obtain rfl : W = X ^ 2 := by rw [← hW, Real.sq_sqrt (Real.sqrt_pos.1 (hX.trans_eq hW.symm)).le]
  have hU_pos : 0 < U := (pow_pos hX 2).trans_le hWU
  set q : ℕ := M ^ k
  simp only [← pow_mul, Real.rpow_natCast, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one,
    Set.mem_Icc] at hq hU h_exp ⊢
  have hq_cast : (q : ℝ) ≤ X ^ (2 * A) := by simpa [q] using hq
  let a : ℕ → ℝ := splitResidueClass K q
  let F : ℂ → ℂ := splitNewmanF K M k
  have hk1 : 1 ≤ k := by omega
  have h_series (z : ℂ) (hz : 0 < z.re) :
      LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z) :=
    hasSum_splitResidueClass hk1 hz
  have h_disc {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) (χ : DirichletCharacter ℂ q) :
      entireLHecke (alpogeDirichletBaseChange K χ) (1 + z) ≠ 0 ∧
      ‖logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z)‖ ≤ X / 2 :=
    h_free k hk χ (1 + z) hq (by simpa)
  have h_re_half {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) : (1 / 2 : ℝ) < (1 + z).re := by
    have hre : |z.re| ≤ X⁻¹ := (Complex.abs_re_le_norm z).trans hz
    have hinv : X⁻¹ ≤ 200⁻¹ := inv_anti₀ (by norm_num) hX200
    simp only [add_re, one_re]
    linarith [(abs_le.mp hre).1]
  have h_euler {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) (χ : DirichletCharacter ℂ q) :
      ‖∑ v ∈ primesDividingNat K M,
        eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z)‖ ≤ X / 2 := by
    calc ‖∑ v ∈ primesDividingNat K M,
            eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z)‖
        ≤ ∑ v ∈ primesDividingNat K M,
            ‖eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z)‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ primesDividingNat K M, 4 * Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ norm_eulerCorrectionTerm_le _ v (h_re_half hz).le
      _ = C_M := rfl
      _ ≤ X / 2 := by linarith
  have hr_ge : (1 : ℝ) ≤ kerBaseChangeCard K q := mod_cast one_le_kerBaseChangeCard K q
  have hr_le : (kerBaseChangeCard K q : ℝ) ≤ d := mod_cast kerBaseChangeCard_le_finrank hk1
  have hq_tot_ge : (1 : ℝ) ≤ q.totient := mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hd_ge : (1 : ℝ) ≤ d := mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hF (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) : ‖F z‖ ≤ 2 := by
    rw [show F z = splitNewmanF K M k z from rfl, splitNewmanF, norm_div, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast, div_le_iff₀ (mul_pos (by linarith) hd_pos)]
    have hsum_le : ‖z * ∑ χ : DirichletCharacter ℂ q,
        (logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) +
          ∑ v ∈ primesDividingNat K M,
            eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z))‖ ≤ q.totient := by
      rw [Finset.mul_sum]
      calc ‖∑ χ : DirichletCharacter ℂ q, z *
              (logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) +
                ∑ v ∈ primesDividingNat K M,
                  eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z))‖
          ≤ ∑ χ : DirichletCharacter ℂ q, ‖z *
              (logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) +
                ∑ v ∈ primesDividingNat K M,
                  eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z))‖ := norm_sum_le _ _
        _ ≤ ∑ _χ : DirichletCharacter ℂ q, (1 : ℝ) := by
            refine Finset.sum_le_sum fun χ _ ↦ ?_
            rw [norm_mul]
            have hadd : ‖logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) +
                ∑ v ∈ primesDividingNat K M,
                  eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z)‖ ≤ X := by
              linarith [norm_add_le
                (logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z))
                (∑ v ∈ primesDividingNat K M,
                  eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + z)),
                (h_disc hz χ).2, h_euler hz χ]
            calc ‖z‖ * ‖_‖ ≤ X⁻¹ * X := mul_le_mul hz hadd (norm_nonneg _) (by positivity)
              _ = 1 := inv_mul_cancel₀ hX.ne'
        _ = q.totient := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, nsmul_eq_mul, mul_one]
    calc ‖(kerBaseChangeCard K q : ℂ) - z * _‖
        ≤ ‖(kerBaseChangeCard K q : ℂ)‖ + ‖z * _‖ := norm_sub_le _ _
      _ = (kerBaseChangeCard K q : ℝ) + ‖z * _‖ := by rw [Complex.norm_natCast]
      _ ≤ d + q.totient := add_le_add hr_le hsum_le
      _ ≤ 2 * (q.totient * d) := by nlinarith
  by_contra h_none
  let P (z : ℂ) : ℂ := ∑ n ∈ Finset.range ⌈Real.exp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n
  let G (z : ℂ) : ℂ := (F z - z * P z) / Complex.exp (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2)
  suffices h_circle : ∀ z : ℂ, ‖z‖ = X⁻¹ → ‖G z‖ ≤ 3 * U by
    have hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 X⁻¹) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hF_an : AnalyticAt ℂ F z := by
        unfold F splitNewmanF
        have hsum_an : AnalyticAt ℂ (fun w : ℂ ↦ ∑ χ : DirichletCharacter ℂ q,
            (logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + w) +
              ∑ v ∈ primesDividingNat K M,
                eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + w))) z := by
          refine Finset.analyticAt_fun_sum (f := fun (χ : DirichletCharacter ℂ q) (w : ℂ) ↦
              logDeriv (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + w) +
                ∑ v ∈ primesDividingNat K M,
                  eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + w))
            Finset.univ fun χ _ ↦ ?_
          have hψ := isFiniteOrderHecke_alpogeDirichletBaseChange K χ
          have h1 : AnalyticAt ℂ (entireLHecke (alpogeDirichletBaseChange K χ)) (1 + z) :=
            analyticAt_entireLHecke hψ (1 + z)
          have hld : AnalyticAt ℂ (fun w ↦ logDeriv (entireLHecke (alpogeDirichletBaseChange K χ))
              (1 + w)) z :=
            (h1.deriv.div h1 (h_disc hz χ).1).comp (analyticAt_const.add analyticAt_id)
          refine hld.add (Finset.analyticAt_fun_sum (f := fun v (w : ℂ) ↦
              eulerCorrectionTerm (alpogeDirichletBaseChange K χ) v (1 + w))
            (primesDividingNat K M) fun v _ ↦ ?_)
          exact (analyticAt_eulerCorrectionTerm _ v (h_re_half hz)).comp
            (analyticAt_const.add analyticAt_id)
        exact (analyticAt_const.sub (analyticAt_id.mul hsum_an)).div analyticAt_const
          (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne')
            (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'))
      have hP_an : AnalyticAt ℂ P z := by
        refine Finset.analyticAt_fun_sum (f := fun (i : ℕ) (w : ℂ) ↦
            term (fun n : ℕ ↦ (a n : ℂ)) (1 + w) i) (Finset.range ⌈Real.exp U⌉₊) fun i _ ↦ ?_
        have hterm : AnalyticAt ℂ (fun s ↦ term (fun n : ℕ ↦ (a n : ℂ)) s i) (1 + z) :=
          Differentiable.analyticAt (fun s ↦ (hasDerivAt_term _ i s).differentiableAt) _
        exact hterm.comp (analyticAt_const.add analyticAt_id)
      exact (hF_an.sub (analyticAt_id.mul hP_an)).div (by fun_prop) (Complex.exp_ne_zero _)
    have h_zero : ‖G 0‖ ≤ 3 * U := by
      simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (inv_pos.2 hX)
        (hG.differentiableOn.diffContOnCl_ball le_rfl) (by simpa using h_circle)
    have h_value : ‖G 0‖ = (kerBaseChangeCard K q : ℝ) *
        (Real.exp (4⁻¹ * X) / Real.exp 2 / (q.totient * d)) := by
      dsimp only [G, F, splitNewmanF, q, d]
      simp only [mul_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one, norm_div,
        Complex.norm_exp, norm_mul, Complex.norm_natCast]
      have hre_exp : (2 - (4⁻¹ : ℂ) * (X : ℂ)).re = 2 - 4⁻¹ * X := by
        simp [Complex.inv_re]
      rw [hre_exp, Real.exp_sub]
      field_simp [Real.exp_ne_zero,
        (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos (M ^ k))).ne' :
          ((M ^ k).totient : ℝ) ≠ 0),
        (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne' :
          (Module.finrank ℚ K : ℝ) ≠ 0)]
    have h_large : 3 * U < ‖G 0‖ := by
      rw [h_value]
      have h1 : Real.exp (4⁻¹ * X) / Real.exp 2 / (q.totient * d) ≤
          (kerBaseChangeCard K q : ℝ) * (Real.exp (4⁻¹ * X) / Real.exp 2 / (q.totient * d)) :=
        le_mul_of_one_le_left (by positivity) hr_ge
      refine lt_of_lt_of_le ?_ h1
      rw [lt_div_iff₀ (mul_pos (by linarith) hd_pos), lt_div_iff₀ (Real.exp_pos 2)]
      calc 3 * U * (q.totient * d) * Real.exp 2
          ≤ 3 * X ^ (2 * A) * (X ^ (2 * A) * d) * Real.exp 2 := by
            grw [Nat.totient_le, hq_cast, hU]
        _ = Real.exp 2 * 3 * d * X ^ (4 * A) := by ring
        _ < Real.exp (4⁻¹ * X) := (lt_div_iff₀ (by positivity)).1 h_exp
    linarith
  intro z hz
  rw [norm_div, Complex.norm_exp, div_le_iff₀' (Real.exp_pos _)]
  refine New.norm_sub_mul_sum_term_le (splitResidueClass_nonneg K q) h_series hF hC hXC hX200 hWU
    (fun n hn ↦ ?_) hz
  by_cases h_prime : n.Prime
  · by_cases h_class : (n : ZMod q) = 1
    · -- `n` is prime, `n ≡ 1 (mod q)`, `log n ∈ [U, U + X^2]`, so by `h_none`, `¬ IsSplitCompletely K n`.
      have h_not_split : ¬ New.General.IsSplitCompletely K n := fun hs ↦
        h_none ⟨n, h_prime, h_class, hs, hn⟩
      -- Since `log n ≥ U ≥ X ^ 2 ≥ X ≥ log (|discr K| + 1)`, `n > |discr K|`, so `¬ n ∣ discr K`.
      have hndvd_discr : ¬ (n : ℤ) ∣ NumberField.discr K := by
        have hX_le_U : X ≤ U := (le_self_pow₀ (by linarith) two_ne_zero).trans hWU
        have hlog_lt : Real.log ((NumberField.discr K).natAbs + 1 : ℝ) ≤ Real.log n :=
          hXdiscr.trans (hX_le_U.trans hn.1)
        have hn_gt : ((NumberField.discr K).natAbs + 1 : ℝ) ≤ n :=
          (Real.log_le_log_iff (by positivity) (by exact_mod_cast h_prime.pos)).mp hlog_lt
        have hn_nat : (NumberField.discr K).natAbs < n := by
          have : (NumberField.discr K).natAbs + 1 ≤ n := by exact_mod_cast hn_gt
          omega
        intro hdvd
        have hdvd_nat : n ∣ (NumberField.discr K).natAbs := Int.natCast_dvd.mp hdvd
        have hpos_d : 0 < (NumberField.discr K).natAbs :=
          Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
        exact absurd (Nat.le_of_dvd hpos_d hdvd_nat) (by omega)
      -- Therefore NO nonzero ideal `I` of `𝓞 K` has `Ideal.absNorm I = n`, so `a n = 0`.
      have ha0 : a n = 0 := by
        unfold a splitResidueClass
        rw [ite_eq_left h_class]
        have hno : ∀ I : Ideal (𝓞 K), ¬ (I ≠ ⊥ ∧ Ideal.absNorm I = n) := fun I hI ↦
          h_not_split (isSplitCompletely_of_absNorm_eq_prime_of_not_dvd_discr h_prime
            hndvd_discr hI.1 hI.2)
        have hsum0 : (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
            New.Tower.idealVonMangoldt K I) = 0 := by
          simp only [hno, finsum_false, finsum_zero]
        rw [hsum0, zero_div]
      change ‖(a n : ℂ)‖ ≤ ‖b n‖
      rw [ha0]
      simp
    · have ha0 : a n = 0 := by simp [a, splitResidueClass, h_class]
      change ‖(a n : ℂ)‖ ≤ ‖b n‖
      rw [ha0]
      simp
  · have hle : a n ≤ vonMangoldt n :=
      (splitResidueClass_le_residueClass K q n).trans
        (ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod q) n)
    simpa [b, h_prime, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (splitResidueClass_nonneg K q n),
      abs_of_nonneg vonMangoldt_nonneg] using hle

end New.General

