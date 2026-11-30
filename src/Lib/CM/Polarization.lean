module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Lib.Weil.Construction.WeilDatum
public import Lib.Shimura.ComplexTheta.DimensionFormula
public import Lib.General.NumberTheory.ImaginaryQuadraticField
public import Lib.CM.GoodReduction
public import Lib.CM.Sigma.Basic
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.RingTheory.Trace.Basic
import Lib.General.NumberTheory.EmbeddingsAndDifferent
import TauCeti.FieldTheory.Galois.FiberProduct
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.NumberTheory.NumberField.SignApproximation
import TauCeti.RingTheory.Ideal.Norm.RelNorm

/-!
# Complex CM tori, principal polarizations, and existence of principal polarizations

This file develops:

1. **Complex CM tori:** For a CM number field `L`, an explicit CM type
   `T : CMTypeDatum L`, and an invertible fractional ideal `𝔟` of `𝓞 L`, we define the embedding
   `cmEmbedding T : L →+* (InfinitePlace L → ℂ)`, the full-rank period lattice `cmLattice T 𝔟`,
   and the compact complex CM torus `CMTorus T 𝔟 := (InfinitePlace L → ℂ) ⧸ cmLattice T 𝔟` with its
   `𝓞 L`-action.
2. **Hermitian forms, Riemann forms, and principal polarizations:** We define the Hermitian form
   `cmHermitianForm T ξ` (`H_ξ(u, v) = ∑_w 2π Im(Φ_w ξ) · ū_w v_w`), prove that its Riemann form
   on `cmEmbedding T` is `Tr_{L/ℚ}(ξ x ȳ)`, define `IsPrincipalCMPolarization T 𝔟 ξ`
   (`ξ · 𝔟 · 𝔟̄ · 𝔇_{L/ℚ} = 1`), prove `dualLattice = cmLattice T 𝔟`, construct the canonical
   Appell–Humbert multiplier from any `c₀ ∈ 𝓞 L` with `c₀ + c̄₀ = 1`, and deduce `dim H^0 = 1` via
   Frobenius's dimension formula (`IsAppellHumbert.finrank_sq_eq_relIndex`).
3. **Exact existence criterion and unconditional constructions:**
   Let `F = maximalRealSubfield L`. We prove:
   - `exists_purelyImaginary_different_descent`: for any purely imaginary
     `ξ₀ ∈ Lˣ`, `(ξ₀) · 𝔇_{L/F} = 𝔪₀ · 𝓞 L` for a unique fractional ideal `𝔪₀` of `F`;
   - `polarizationObstruction L T : NarrowClassGroup F` and its independence of `ξ₀`;
   - `exists_isPrincipalCMPolarization_iff`: fixed-`𝔟` exact criterion
     `[N_{L/F}(𝔟)]_+ = κ(L, T)⁻¹` in `Cl⁺(F)`;
   - `exists_isPrincipalCMPolarization_caseA`: whenever `L/F` ramifies at a
     finite prime, `Cl⁺(F)` is covered by norms of split primes via the narrow Hilbert class field
     and Chebotarev, so **every** CM type `T` admits a principal polarization `(𝔟, ξ)`;
   - `exists_isPrincipalCMPolarization_with_traceOne`: for `L = F(√-δ)`
     with `8 ∣ (δ + 1)` and odd ramification, `Cl_{2∞}(F)` produces `(𝔟, j_L)` with
     `IsPrincipalCMPolarization T 𝔟 j_L`, `j_L⁻¹ ∈ 𝓞 L`, and `c₀ = (1 - j_L⁻¹)/2 ∈ 𝓞 L`.
4. **`g = 1` sanity check:** For `L = QuadField d` (`[PrimeSevenModEight d]`), `𝔟 = 1`, and
   `j_L = -(sqrtNegD d)⁻¹`, we verify `IsPrincipalCMPolarization`, `c₀ = betaK d`, lattice
   identification with `QuadField.scaledIdeal d (1, 1)`, and Hermitian-form agreement with
   `PeriodPair.hermitianForm`.

## Relation to the literature

Sources: G. Shimura, *Abelian Varieties with Complex Multiplication and Modular Functions*;
M. Streng, *Complex multiplication of abelian surfaces*, Thm. 4.2 & Prop. 4.4.
-/

@[expose] public section

noncomputable section

open NumberField Complex Ideal FractionalIdeal Module Submodule
open scoped Real nonZeroDivisors

namespace New.Tower

/-! ## Complex conjugation on ideals and fractional ideals of a CM field -/

section StarIdeals

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

/-- Complex conjugation on `𝓞 L` as a ring automorphism. -/
def ringOfIntegersStarEquiv (L : Type*) [Field L] [NumberField L] [IsCMField L] :
    𝓞 L ≃+* 𝓞 L :=
  starRingAut

/-- Complex conjugation on a CM field `L` as a `ℚ`-algebra automorphism. -/
def cmStarAlgEquiv (L : Type*) [Field L] [NumberField L] [IsCMField L] :
    L ≃ₐ[ℚ] L where
  __ := starRingAut (R := L)
  commutes' q := by simp

@[simp]
lemma cmStarAlgEquiv_apply (x : L) : cmStarAlgEquiv L x = star x := rfl

@[simp]
lemma cmStarAlgEquiv_symm : (cmStarAlgEquiv L).symm = cmStarAlgEquiv L := by
  ext x
  simp [AlgEquiv.symm_apply_eq]

/-- Complex conjugation on ideals of `𝓞 L`. -/
def starIdeal (I : Ideal (𝓞 L)) : Ideal (𝓞 L) :=
  I.map (starRingAut (R := 𝓞 L) : 𝓞 L →+* 𝓞 L)

@[simp]
lemma mem_starIdeal {I : Ideal (𝓞 L)} {x : 𝓞 L} :
    x ∈ starIdeal I ↔ star x ∈ I := by
  simp only [starIdeal]
  constructor
  · intro hx
    rw [Ideal.mem_map_iff_of_surjective (starRingAut (R := 𝓞 L) : 𝓞 L →+* 𝓞 L)
      (starRingAut (R := 𝓞 L)).surjective] at hx
    rcases hx with ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    simpa using Ideal.mem_map_of_mem (starRingAut (R := 𝓞 L) : 𝓞 L →+* 𝓞 L) hx

@[simp]
lemma starIdeal_starIdeal (I : Ideal (𝓞 L)) : starIdeal (starIdeal I) = I := by
  ext x
  simp

lemma starIdeal_mul (I J : Ideal (𝓞 L)) : starIdeal (I * J) = starIdeal I * starIdeal J :=
  Ideal.map_mul _ I J

@[simp]
lemma starIdeal_top : starIdeal (⊤ : Ideal (𝓞 L)) = ⊤ := by
  ext x
  simp

@[simp]
lemma starIdeal_bot : starIdeal (⊥ : Ideal (𝓞 L)) = ⊥ := by
  ext x
  simp

lemma starIdeal_span_singleton (a : 𝓞 L) :
    starIdeal (Ideal.span {a}) = Ideal.span {star a} := by
  simp [starIdeal, Ideal.map_span]

lemma starIdeal_eq_bot_iff {I : Ideal (𝓞 L)} : starIdeal I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [← starIdeal_starIdeal I, h, starIdeal_bot]
  · rintro rfl
    exact starIdeal_bot

lemma starIdeal_isPrime {I : Ideal (𝓞 L)} [I.IsPrime] : (starIdeal I).IsPrime :=
  Ideal.map_isPrime_of_equiv (starRingAut (R := 𝓞 L))

/-- Complex conjugation on fractional ideals of `𝓞 L` in `L`. -/
def starFractionalIdeal (I : FractionalIdeal (𝓞 L)⁰ L) : FractionalIdeal (𝓞 L)⁰ L where
  val :=
    { carrier := {x : L | star x ∈ I}
      add_mem' := fun {x y} hx hy ↦ by
        rw [Set.mem_ofPred_eq, star_add]
        exact I.coeToSubmodule.add_mem hx hy
      zero_mem' := by
        rw [Set.mem_ofPred_eq, star_zero]
        exact I.zero_mem
      smul_mem' := fun a x hx ↦ by
        rw [Set.mem_ofPred_eq, Algebra.smul_def, star_mul']
        have hcoe : star (algebraMap (𝓞 L) L a) = algebraMap (𝓞 L) L (star a) :=
          (coe_star_ringOfIntegers a).symm
        rw [hcoe, ← Algebra.smul_def]
        exact I.coeToSubmodule.smul_mem (star a) hx }
  property := by
    obtain ⟨d, hd, hI⟩ := I.isFractional
    have hsd : star d ∈ (𝓞 L)⁰ := by
      rw [mem_nonZeroDivisors_iff_ne_zero] at hd ⊢
      exact star_ne_zero.mpr hd
    refine ⟨star d, hsd, fun b hb ↦ ?_⟩
    obtain ⟨c, hc⟩ := hI (star b) hb
    refine ⟨star c, ?_⟩
    change algebraMap (𝓞 L) L (star c) = algebraMap (𝓞 L) L (star d) * b
    rw [Algebra.smul_def] at hc
    have h1 := congrArg star hc
    have hsc : star (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L (star c) :=
      (coe_star_ringOfIntegers c).symm
    have hsd' : star (algebraMap (𝓞 L) L d) = algebraMap (𝓞 L) L (star d) :=
      (coe_star_ringOfIntegers d).symm
    rw [star_mul', star_star, hsc, hsd'] at h1
    exact h1

@[simp]
lemma mem_starFractionalIdeal {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} :
    x ∈ starFractionalIdeal I ↔ star x ∈ I := Iff.rfl

@[simp]
lemma starFractionalIdeal_starFractionalIdeal (I : FractionalIdeal (𝓞 L)⁰ L) :
    starFractionalIdeal (starFractionalIdeal I) = I := by
  ext x
  simp

@[simp]
lemma starFractionalIdeal_one : starFractionalIdeal (1 : FractionalIdeal (𝓞 L)⁰ L) = 1 := by
  ext x
  simp only [mem_starFractionalIdeal, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨star y, ?_⟩
    have h1 := congrArg star hy
    have hsy : star (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L (star y) :=
      (coe_star_ringOfIntegers y).symm
    rw [hsy, star_star] at h1
    exact h1
  · rintro ⟨y, hy⟩
    refine ⟨star y, ?_⟩
    have h1 := congrArg star hy
    have hsy : star (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L (star y) :=
      (coe_star_ringOfIntegers y).symm
    rw [hsy] at h1
    exact h1

omit [IsCMField L] in
private lemma spanSingleton_neg_eq (x : L) :
    FractionalIdeal.spanSingleton (𝓞 L)⁰ (-x) = FractionalIdeal.spanSingleton (𝓞 L)⁰ x :=
  FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩

@[simp]
lemma starFractionalIdeal_zero : starFractionalIdeal (0 : FractionalIdeal (𝓞 L)⁰ L) = 0 := by
  ext x
  simp

lemma starFractionalIdeal_mul (I J : FractionalIdeal (𝓞 L)⁰ L) :
    starFractionalIdeal (I * J) = starFractionalIdeal I * starFractionalIdeal J := by
  apply FractionalIdeal.coeToSubmodule_injective
  refine Submodule.ext fun x ↦ ?_
  simp only [FractionalIdeal.mem_coeToSubmodule, mem_starFractionalIdeal]
  constructor
  · intro hx
    have hx' : star x ∈ I.coeToSubmodule * J.coeToSubmodule := by
      rwa [← FractionalIdeal.coeToSubmodule_mul]
    have hgoal : ∀ y, y ∈ I.coeToSubmodule * J.coeToSubmodule →
        star y ∈ starFractionalIdeal I * starFractionalIdeal J := by
      intro y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        rw [star_mul']
        exact FractionalIdeal.mul_mem_mul (mem_starFractionalIdeal.mpr (by simpa using ha))
          (mem_starFractionalIdeal.mpr (by simpa using hb))
      · intro u v hu hv
        rw [star_add]
        exact (starFractionalIdeal I * starFractionalIdeal J).coeToSubmodule.add_mem hu hv
    simpa using hgoal (star x) hx'
  · intro hx
    have hx' : x ∈ (starFractionalIdeal I).coeToSubmodule *
        (starFractionalIdeal J).coeToSubmodule := by
      rwa [← FractionalIdeal.coeToSubmodule_mul]
    refine Submodule.mul_induction_on hx' ?_ ?_
    · intro a ha b hb
      rw [star_mul']
      exact FractionalIdeal.mul_mem_mul (mem_starFractionalIdeal.mp ha)
        (mem_starFractionalIdeal.mp hb)
    · intro u v hu hv
      rw [star_add]
      exact (I * J).coeToSubmodule.add_mem hu hv

lemma starFractionalIdeal_coeIdeal (I : Ideal (𝓞 L)) :
    starFractionalIdeal (I : FractionalIdeal (𝓞 L)⁰ L) = (starIdeal I : FractionalIdeal (𝓞 L)⁰ L) := by
  ext x
  simp only [mem_starFractionalIdeal, FractionalIdeal.mem_coeIdeal, mem_starIdeal]
  constructor
  · rintro ⟨a, ha, hax⟩
    exact ⟨star a, by simpa using ha, by simpa using congrArg star hax⟩
  · rintro ⟨a, ha, hax⟩
    exact ⟨star a, ha, by simpa using congrArg star hax⟩

lemma starFractionalIdeal_spanSingleton (x : L) :
    starFractionalIdeal (FractionalIdeal.spanSingleton (𝓞 L)⁰ x) =
      FractionalIdeal.spanSingleton (𝓞 L)⁰ (star x) := by
  ext y
  simp only [mem_starFractionalIdeal, FractionalIdeal.mem_spanSingleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨star a, ?_⟩
    have h := congrArg star ha
    simpa [Algebra.smul_def, star_mul', mul_comm] using h
  · rintro ⟨a, ha⟩
    refine ⟨star a, ?_⟩
    have h := congrArg star ha
    simpa [Algebra.smul_def, star_mul', mul_comm] using h

/-- Complex conjugation on the group of invertible fractional ideals of `𝓞 L`. -/
def starFractionalIdealUnits :
    (FractionalIdeal (𝓞 L)⁰ L)ˣ ≃* (FractionalIdeal (𝓞 L)⁰ L)ˣ where
  toFun I :=
    { val := starFractionalIdeal I.val
      inv := starFractionalIdeal I.inv
      val_inv := by rw [← starFractionalIdeal_mul, I.val_inv, starFractionalIdeal_one]
      inv_val := by rw [← starFractionalIdeal_mul, I.inv_val, starFractionalIdeal_one] }
  invFun I :=
    { val := starFractionalIdeal I.val
      inv := starFractionalIdeal I.inv
      val_inv := by rw [← starFractionalIdeal_mul, I.val_inv, starFractionalIdeal_one]
      inv_val := by rw [← starFractionalIdeal_mul, I.inv_val, starFractionalIdeal_one] }
  left_inv I := Units.ext (starFractionalIdeal_starFractionalIdeal I.val)
  right_inv I := Units.ext (starFractionalIdeal_starFractionalIdeal I.val)
  map_mul' I J := Units.ext (starFractionalIdeal_mul I.val J.val)

@[simp]
lemma starFractionalIdealUnits_val (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    (starFractionalIdealUnits I).val = starFractionalIdeal I.val := rfl

@[simp]
lemma starFractionalIdealUnits_symm_apply (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    starFractionalIdealUnits.symm I = starFractionalIdealUnits I := rfl

lemma starFractionalIdealUnits_involutive (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    starFractionalIdealUnits (starFractionalIdealUnits I) = I :=
  Units.ext (starFractionalIdeal_starFractionalIdeal I.val)

lemma starFractionalIdeal_inv (I : FractionalIdeal (𝓞 L)⁰ L) :
    starFractionalIdeal I⁻¹ = (starFractionalIdeal I)⁻¹ := by
  by_cases hI : I = 0
  · simp [hI]
  · have hu : IsUnit I := isUnit_iff_ne_zero.mpr hI
    have hsu : IsUnit (starFractionalIdeal I) := by
      refine isUnit_iff_ne_zero.mpr fun h0 ↦ hI ?_
      rw [← starFractionalIdeal_starFractionalIdeal I, h0, starFractionalIdeal_zero]
    rw [eq_comm]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← starFractionalIdeal_mul, mul_inv_cancel₀ hI, starFractionalIdeal_one]

/-- The absolute different `𝔇_{L/ℚ}` of a CM field `L` is stable under complex conjugation. -/
lemma starIdeal_differentIdeal_rat :
    starIdeal (differentIdeal ℤ (𝓞 L)) = differentIdeal ℤ (𝓞 L) := by
  apply FractionalIdeal.coeIdeal_injective (K := L)
  dsimp only
  rw [← starFractionalIdeal_coeIdeal, coeIdeal_differentIdeal ℤ ℚ L (𝓞 L),
    starFractionalIdeal_inv]
  congr 1
  ext x
  simp only [mem_starFractionalIdeal, FractionalIdeal.mem_dual one_ne_zero,
    FractionalIdeal.mem_one_iff, Algebra.traceForm_apply, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hx y
    obtain ⟨c, hc⟩ := hx (star y)
    refine ⟨c, ?_⟩
    have htr : Algebra.trace ℚ L (x * algebraMap (𝓞 L) L y) =
        Algebra.trace ℚ L (star x * algebraMap (𝓞 L) L (star y)) := by
      have h := Algebra.trace_eq_of_algEquiv (cmStarAlgEquiv L)
        (x * algebraMap (𝓞 L) L y)
      simpa [star_mul', coe_star_ringOfIntegers] using h.symm
    rw [htr, hc]
  · intro hx y
    obtain ⟨c, hc⟩ := hx (star y)
    refine ⟨c, ?_⟩
    have htr : Algebra.trace ℚ L (star x * algebraMap (𝓞 L) L y) =
        Algebra.trace ℚ L (x * algebraMap (𝓞 L) L (star y)) := by
      have h := Algebra.trace_eq_of_algEquiv (cmStarAlgEquiv L)
        (star x * algebraMap (𝓞 L) L y)
      simpa [star_mul', coe_star_ringOfIntegers] using h.symm
    rw [htr, hc]

end StarIdeals

/-! ## Section 1: Complex CM tori `B_Φ(𝔟) = ℂ^Φ / Φ(𝔟)` -/

section CMTorus

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- The diagonal embedding `L →+* (InfinitePlace L → ℂ)` given by an explicit CM type `T`. -/
def cmEmbedding (T : CMTypeDatum L) : L →+* (InfinitePlace L → ℂ) :=
  RingHom.pi T.Φ

omit [NumberField L] [IsCMField L] in
@[simp]
lemma cmEmbedding_apply (T : CMTypeDatum L) (x : L) (w : InfinitePlace L) :
    cmEmbedding T x w = T.Φ w x := rfl

omit [IsCMField L] in
lemma cmEmbedding_injective (T : CMTypeDatum L) : Function.Injective (cmEmbedding T) := by
  intro x y hxy
  obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
  exact (T.Φ w).injective (congrFun hxy w)

/-- `cmEmbedding T` viewed as a `ℚ`-linear map `L →ₗ[ℚ] (InfinitePlace L → ℂ)`. -/
def cmEmbeddingLinearMap (T : CMTypeDatum L) : L →ₗ[ℚ] (InfinitePlace L → ℂ) where
  toFun := cmEmbedding T
  map_add' x y := (cmEmbedding T).map_add x y
  map_smul' q x := by
    ext w
    simp [cmEmbedding, Algebra.smul_def]

omit [IsCMField L] in
@[simp]
lemma cmEmbeddingLinearMap_apply (T : CMTypeDatum L) (x : L) :
    cmEmbeddingLinearMap T x = cmEmbedding T x := rfl

/-- The coordinatewise real-linear equivalence aligning `w.embedding` with `T.Φ w`. -/
def cmAlignAt (T : CMTypeDatum L) (w : InfinitePlace L) : ℂ ≃L[ℝ] ℂ := by
  classical
  exact if w.embedding = T.Φ w then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

omit [NumberField L] [IsCMField L] in
lemma cmAlignAt_apply_embedding (T : CMTypeDatum L) (w : InfinitePlace L) (x : L) :
    cmAlignAt T w (w.embedding x) = T.Φ w x := by
  classical
  unfold cmAlignAt
  split_ifs with h
  · exact RingHom.congr_fun h x
  · have hmk : InfinitePlace.mk w.embedding = InfinitePlace.mk (T.Φ w) := by
      rw [InfinitePlace.mk_embedding, T.mk_Φ]
    rcases InfinitePlace.mk_eq_iff.mp hmk with heq | hconj
    · exact absurd heq h
    · change star (w.embedding x) = T.Φ w x
      have hx := RingHom.congr_fun hconj x
      simp only [ComplexEmbedding.conjugate_coe_eq] at hx
      simp [hx]

/-- The continuous `ℝ`-linear equivalence `mixedEmbedding.mixedSpace L ≃L[ℝ] (InfinitePlace L → ℂ)`
carrying `mixedEmbedding L x` to `cmEmbedding T x`. -/
def cmMixedEquiv (T : CMTypeDatum L) :
    mixedEmbedding.mixedSpace L ≃L[ℝ] (InfinitePlace L → ℂ) := by
  classical
  have hreal : IsEmpty {w : InfinitePlace L // w.IsReal} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyComplex.nrRealPlaces_eq_zero L)
  let e_snd : mixedEmbedding.mixedSpace L ≃L[ℝ] ({w : InfinitePlace L // w.IsComplex} → ℂ) :=
    { toFun := Prod.snd
      invFun := fun y ↦ (isEmptyElim, y)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun w ↦ isEmptyElim w) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_snd
      continuous_invFun := continuous_prodMk.mpr ⟨continuous_const, continuous_id⟩ }
  let e_idx : {w : InfinitePlace L // w.IsComplex} ≃ InfinitePlace L :=
    Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex
  let e_pi : ({w : InfinitePlace L // w.IsComplex} → ℂ) ≃L[ℝ] (InfinitePlace L → ℂ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℂ) e_idx
  let e_align : (InfinitePlace L → ℂ) ≃L[ℝ] (InfinitePlace L → ℂ) :=
    ContinuousLinearEquiv.piCongrRight (cmAlignAt T)
  exact e_snd.trans (e_pi.trans e_align)

@[simp]
lemma cmMixedEquiv_mixedEmbedding (T : CMTypeDatum L) (x : L) :
    cmMixedEquiv T (mixedEmbedding L x) = cmEmbedding T x := by
  ext w
  change cmAlignAt T w ((mixedEmbedding L x).2 ⟨w, IsTotallyComplex.isComplex w⟩) = T.Φ w x
  rw [mixedEmbedding.mixedEmbedding_apply_isComplex]
  exact cmAlignAt_apply_embedding T w x

/-- The period lattice `Φ(𝔟) ⊂ ℂ^(InfinitePlace L)` of an invertible fractional ideal `𝔟` of `𝓞 L`
under an explicit CM type `T`. -/
def cmLattice (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    Submodule ℤ (InfinitePlace L → ℂ) :=
  (𝔟.val.coeToSubmodule.restrictScalars ℤ).map ((cmEmbeddingLinearMap T).restrictScalars ℤ)

omit [IsCMField L] in
lemma mem_cmLattice {T : CMTypeDatum L} {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    {z : InfinitePlace L → ℂ} :
    z ∈ cmLattice T 𝔟 ↔ ∃ x ∈ 𝔟.val, cmEmbedding T x = z := by
  simp [cmLattice]

lemma cmLattice_eq_map_idealLattice (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    cmLattice T 𝔟 = (mixedEmbedding.idealLattice L 𝔟).map
      ((cmMixedEquiv T).toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
  ext z
  rw [mem_cmLattice, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mixedEmbedding L x, (mixedEmbedding.mem_idealLattice L 𝔟).mpr ⟨x, hx, rfl⟩, ?_⟩
    exact cmMixedEquiv_mixedEmbedding T x
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mixedEmbedding.mem_idealLattice L 𝔟).mp hv
    exact ⟨x, hx, (cmMixedEquiv_mixedEmbedding T x).symm⟩

/-- `cmLattice T 𝔟` is a full-rank discrete `ℤ`-lattice in `ℂ^(InfinitePlace L)`. -/
instance isFullRankLattice_cmLattice (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    IsFullRankLattice (cmLattice T 𝔟) := by
  rw [cmLattice_eq_map_idealLattice T 𝔟]
  let e : mixedEmbedding.mixedSpace L ≃L[ℝ] (InfinitePlace L → ℂ) := cmMixedEquiv T
  have hdisc : DiscreteTopology
      ((mixedEmbedding.idealLattice L 𝔟).map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)) := by
    let f : mixedEmbedding.idealLattice L 𝔟 ≃ₜ
        ((mixedEmbedding.idealLattice L 𝔟).map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)) :=
      { toFun := fun x ↦ ⟨e x.1, Submodule.mem_map_of_mem x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩
          have : e.symm y.1 = x := by
            rw [← hxy]
            exact e.symm_apply_apply x
          rwa [this]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk fun y ↦ by
          rcases y.2 with ⟨x, hx, hxy⟩
          have : e.symm y.1 = x := by
            rw [← hxy]
            exact e.symm_apply_apply x
          show e.symm y.1 ∈ mixedEmbedding.idealLattice L 𝔟
          rwa [this] }
    exact f.symm.isEmbedding.discreteTopology
  have hspan : Submodule.span ℝ
      (((mixedEmbedding.idealLattice L 𝔟).map
        (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) : Submodule ℤ _) :
        Set (InfinitePlace L → ℂ)) = ⊤ := by
    have hcoe : (((mixedEmbedding.idealLattice L 𝔟).map
        (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) : Submodule ℤ _) :
        Set (InfinitePlace L → ℂ)) =
        e.toLinearMap '' ((mixedEmbedding.idealLattice L 𝔟 : Submodule ℤ _) :
          Set (mixedEmbedding.mixedSpace L)) := by
      ext y
      simp [e]
    have htop : Submodule.span ℝ
        ((mixedEmbedding.idealLattice L 𝔟 : Submodule ℤ _) : Set (mixedEmbedding.mixedSpace L)) =
        ⊤ := by
      rw [← mixedEmbedding.span_idealLatticeBasis, Submodule.span_span_of_tower,
        (mixedEmbedding.fractionalIdealLatticeBasis L 𝔟).span_eq]
    rw [hcoe, ← Submodule.map_span, htop, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  have : DiscreteTopology
      ((mixedEmbedding.idealLattice L 𝔟).map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)) :=
    hdisc
  have : IsZLattice ℝ
      ((mixedEmbedding.idealLattice L 𝔟).map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)) :=
    ⟨hspan⟩
  exact {}

/-- Multiplication by `a ∈ 𝓞 L` on `ℂ^(InfinitePlace L)` via `T.Φ`. -/
def cmAction (T : CMTypeDatum L) (a : 𝓞 L) :
    (InfinitePlace L → ℂ) →L[ℂ] (InfinitePlace L → ℂ) :=
  ContinuousLinearMap.pi fun w ↦ (T.Φ w (a : L)) • ContinuousLinearMap.proj w

omit [NumberField L] [IsCMField L] in
@[simp]
lemma cmAction_apply (T : CMTypeDatum L) (a : 𝓞 L) (z : InfinitePlace L → ℂ)
    (w : InfinitePlace L) :
    cmAction T a z w = T.Φ w (a : L) * z w := rfl

omit [IsCMField L] in
lemma cmAction_mem_cmLattice (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ)
    (a : 𝓞 L) {z : InfinitePlace L → ℂ} (hz : z ∈ cmLattice T 𝔟) :
    cmAction T a z ∈ cmLattice T 𝔟 := by
  obtain ⟨x, hx, rfl⟩ := mem_cmLattice.mp hz
  refine mem_cmLattice.mpr ⟨a • x, 𝔟.val.coeToSubmodule.smul_mem a hx, ?_⟩
  ext w
  simp [Algebra.smul_def]

/-- The complex CM torus `B_Φ(𝔟) = ℂ^(InfinitePlace L) / Φ(𝔟)`. -/
def CMTorus (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : Type :=
  (InfinitePlace L → ℂ) ⧸ (cmLattice T 𝔟).toAddSubgroup

instance (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    AddCommGroup (CMTorus T 𝔟) :=
  inferInstanceAs (AddCommGroup ((InfinitePlace L → ℂ) ⧸ (cmLattice T 𝔟).toAddSubgroup))

instance (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    TopologicalSpace (CMTorus T 𝔟) :=
  inferInstanceAs (TopologicalSpace ((InfinitePlace L → ℂ) ⧸ (cmLattice T 𝔟).toAddSubgroup))

instance (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    IsTopologicalAddGroup (CMTorus T 𝔟) :=
  inferInstanceAs (IsTopologicalAddGroup ((InfinitePlace L → ℂ) ⧸ (cmLattice T 𝔟).toAddSubgroup))

instance (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    CompactSpace (CMTorus T 𝔟) :=
  inferInstanceAs (CompactSpace ((InfinitePlace L → ℂ) ⧸ (cmLattice T 𝔟).toAddSubgroup))

/-- The complex multiplication endomorphism of `CMTorus T 𝔟` induced by `a ∈ 𝓞 L`. -/
def CMTorus.cmEnd (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) (a : 𝓞 L) :
    CMTorus T 𝔟 →+ CMTorus T 𝔟 :=
  QuotientAddGroup.map (cmLattice T 𝔟).toAddSubgroup (cmLattice T 𝔟).toAddSubgroup
    (cmAction T a).toLinearMap.toAddMonoidHom fun _ hz ↦ cmAction_mem_cmLattice T 𝔟 a hz

/-- The `𝓞 L`-module structure (complex multiplication) on `CMTorus T 𝔟`. -/
instance (T : CMTypeDatum L) (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    Module (𝓞 L) (CMTorus T 𝔟) where
  smul a x := CMTorus.cmEnd T 𝔟 a x
  one_smul x := by
    refine QuotientAddGroup.induction_on x fun z ↦ ?_
    change QuotientAddGroup.mk (cmAction T 1 z) = QuotientAddGroup.mk z
    congr 1; ext w; simp
  mul_smul a b x := by
    refine QuotientAddGroup.induction_on x fun z ↦ ?_
    change QuotientAddGroup.mk (cmAction T (a * b) z) =
      QuotientAddGroup.mk (cmAction T a (cmAction T b z))
    congr 1; ext w; simp [mul_assoc]
  smul_zero a := (CMTorus.cmEnd T 𝔟 a).map_zero
  smul_add a x y := (CMTorus.cmEnd T 𝔟 a).map_add x y
  add_smul a b x := by
    refine QuotientAddGroup.induction_on x fun z ↦ ?_
    change QuotientAddGroup.mk (cmAction T (a + b) z) =
      QuotientAddGroup.mk (cmAction T a z + cmAction T b z)
    congr 1; ext w; simp [add_mul]
  zero_smul x := by
    refine QuotientAddGroup.induction_on x fun z ↦ ?_
    change QuotientAddGroup.mk (cmAction T 0 z) = 0
    have h0 : cmAction T 0 z = 0 := by ext w; simp
    rw [h0]
    rfl

end CMTorus

/-! ## Section 2: Hermitian form, Riemann form, principal polarizations, and `dim H^0 = 1` -/

section Polarizations

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- The Hermitian form `H_ξ(u, v) = ∑_w 2π Im(Φ_w ξ) · ū_w v_w` on `ℂ^(InfinitePlace L)`
attached to a CM type `T` and an element `ξ ∈ L`. -/
def cmHermitianForm (T : CMTypeDatum L) (ξ : L) : RealComplexForm (InfinitePlace L → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            ∑ w : InfinitePlace L,
              ((2 * Real.pi * (T.Φ w ξ).im : ℝ) : ℂ) * star (u w) * v w
          map_add' := fun v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            ring }
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, Pi.smul_apply, Complex.real_smul, RingHom.id_apply,
          star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring }

omit [IsCMField L] in
@[simp]
lemma cmHermitianForm_apply (T : CMTypeDatum L) (ξ : L) (u v : InfinitePlace L → ℂ) :
    cmHermitianForm T ξ u v =
      ∑ w : InfinitePlace L, ((2 * Real.pi * (T.Φ w ξ).im : ℝ) : ℂ) * star (u w) * v w := rfl

omit [IsCMField L] in
lemma re_cmHermitianForm_symm (T : CMTypeDatum L) (ξ : L) (u v : InfinitePlace L → ℂ) :
    (cmHermitianForm T ξ u v).re = (cmHermitianForm T ξ v u).re := by
  simp only [cmHermitianForm_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 : (star (u w) * v w).re = (star (v w) * u w).re := by
    simp [Complex.star_def, mul_comm]
  simp only [mul_assoc, Complex.re_ofReal_mul, h1]

omit [IsCMField L] in
lemma isPosRiemann_cmHermitianForm (T : CMTypeDatum L) {ξ : L}
    (hpos : ∀ w : InfinitePlace L, 0 < (T.Φ w ξ).im) :
    IsPosRiemann (cmHermitianForm T ξ) := by
  refine isPosRiemann_of_re_pos fun u hu ↦ ?_
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : InfinitePlace L, u w₀ ≠ 0 := Function.ne_iff.mp hu
  simp only [cmHermitianForm_apply, Complex.re_sum]
  refine Finset.sum_pos' (fun w _ ↦ ?_) ⟨w₀, Finset.mem_univ w₀, ?_⟩
  · have hc : 0 < 2 * Real.pi * (T.Φ w ξ).im := by positivity [hpos w]
    have hre : (star (u w) * u w).re = ‖u w‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, Complex.re_ofReal_mul, hre]
    exact mul_nonneg hc.le (sq_nonneg _)
  · have hc : 0 < 2 * Real.pi * (T.Φ w₀ ξ).im := by positivity [hpos w₀]
    have hre : (star (u w₀) * u w₀).re = ‖u w₀‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, Complex.re_ofReal_mul, hre]
    have hnorm : 0 < ‖u w₀‖ := norm_pos_iff.mpr hw₀
    exact mul_pos hc (sq_pos_of_pos hnorm)

omit [IsCMField L] in
lemma cmRiemannForm_apply (T : CMTypeDatum L) (ξ : L) (u v : InfinitePlace L → ℂ) :
    (cmHermitianForm T ξ).riemannForm u v =
      ∑ w : InfinitePlace L, 2 * (T.Φ w ξ).im * (star (u w) * v w).im := by
  rw [riemannForm_def, cmHermitianForm_apply, cmHermitianForm_apply, ← Finset.sum_sub_distrib,
    Complex.im_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsub : ((2 * Real.pi * (T.Φ w ξ).im : ℝ) : ℂ) * star (u w) * v w -
      ((2 * Real.pi * (T.Φ w ξ).im : ℝ) : ℂ) * star (v w) * u w =
      ((2 * Real.pi * (T.Φ w ξ).im : ℝ) : ℂ) * (star (u w) * v w - star (v w) * u w) := by ring
  rw [hsub, Complex.im_ofReal_mul]
  have him : (star (u w) * v w - star (v w) * u w).im = 2 * (star (u w) * v w).im := by
    simp [Complex.star_def]
    ring
  rw [him]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- On the CM lattice embedding `cmEmbedding T`, the Riemann form of `cmHermitianForm T ξ` for
purely imaginary `ξ` (`star ξ = -ξ`) equals `Tr_{L/ℚ}(ξ x ȳ)`. -/
lemma cmRiemannForm_cmEmbedding (T : CMTypeDatum L) {ξ : L} (hξ : star ξ = -ξ) (x y : L) :
    (cmHermitianForm T ξ).riemannForm (cmEmbedding T x) (cmEmbedding T y) =
      (Algebra.trace ℚ L (ξ * x * star y) : ℝ) := by
  let _ : PlaceEmbedding L := T.toPlaceEmbedding
  have htr_C : ((Algebra.trace ℚ L (ξ * x * star y) : ℚ) : ℂ) =
      ∑ φ : L →+* ℂ, φ (ξ * x * star y) := by
    have h1 : algebraMap ℚ ℂ (Algebra.trace ℚ L (ξ * x * star y)) =
        ∑ σ : L →ₐ[ℚ] ℂ, σ (ξ * x * star y) :=
      _root_.trace_eq_sum_embeddings (K := ℚ) (L := L) ℂ (x := ξ * x * star y)
    change algebraMap ℚ ℂ (Algebra.trace ℚ L (ξ * x * star y)) = _
    rw [h1]
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom (R := L) (S := ℂ)).symm _ _ fun _ ↦ rfl
  have htr_pairs : ∑ φ : L →+* ℂ, φ (ξ * x * star y) =
      ∑ w : InfinitePlace L,
        (T.Φ w (ξ * x * star y) + ComplexEmbedding.conjugate (T.Φ w) (ξ * x * star y)) :=
    New.Variety.sum_embeddings_eq_sum_pairs (E := L) (fun φ ↦ φ (ξ * x * star y))
  have htr_R : (Algebra.trace ℚ L (ξ * x * star y) : ℝ) =
      ∑ w : InfinitePlace L, 2 * (T.Φ w (ξ * x * star y)).re := by
    have hre := congrArg Complex.re (htr_C.trans htr_pairs)
    rw [← Complex.ofReal_ratCast, Complex.ofReal_re] at hre
    simp only [Complex.re_sum, Complex.add_re, ComplexEmbedding.conjugate_coe_eq,
      Complex.conj_re, ← two_mul] at hre
    exact hre
  rw [htr_R, cmRiemannForm_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hre_ξ : (T.Φ w ξ).re = 0 := by
    have h1 : star (T.Φ w ξ) = -(T.Φ w ξ) := by
      rw [← T.map_star w ξ, hξ, map_neg]
    have h2 := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
    linarith
  simp only [cmEmbedding_apply, map_mul, T.map_star]
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hre_ξ]
  ring

/-- A principal `𝓞 L`-linear polarization on the CM torus `B_T(𝔟)`: a purely imaginary `T`-positive
element `ξ ∈ L` such that `ξ · 𝔟 · 𝔟̄ · 𝔇_{L/ℚ} = 1`. -/
structure IsPrincipalCMPolarization (T : CMTypeDatum L)
    (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) (ξ : L) : Prop where
  /-- `ξ` is purely imaginary. -/
  star_ξ : star ξ = -ξ
  /-- `ξ` has positive imaginary part under every embedding of `T`. -/
  im_pos : ∀ w : InfinitePlace L, 0 < (T.Φ w ξ).im
  /-- Unimodularity: `ξ · 𝔟 · 𝔟̄ · 𝔇_{L/ℚ} = 1`. -/
  principal :
    FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ * 𝔟.val * starFractionalIdeal 𝔟.val *
      (differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) = 1

namespace IsPrincipalCMPolarization

lemma ξ_ne_zero {T : CMTypeDatum L} {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ} {ξ : L}
    (h : IsPrincipalCMPolarization T 𝔟 ξ) : ξ ≠ 0 := by
  intro h0
  obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
  simpa [h0] using h.im_pos w

lemma isPosRiemann {T : CMTypeDatum L} {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ} {ξ : L}
    (h : IsPrincipalCMPolarization T 𝔟 ξ) : IsPosRiemann (cmHermitianForm T ξ) :=
  isPosRiemann_cmHermitianForm T h.im_pos

/-- Under `IsPrincipalCMPolarization T 𝔟 ξ`, `cmEmbedding T a` lies in the dual lattice of
`cmLattice T 𝔟` for `cmHermitianForm T ξ` if and only if `a ∈ 𝔟`. -/
lemma cmEmbedding_mem_dualLattice_iff {T : CMTypeDatum L} {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    {ξ : L} (h : IsPrincipalCMPolarization T 𝔟 ξ) (a : L) :
    cmEmbedding T a ∈
      RealComplexForm.dualLattice (L := cmLattice T 𝔟) (cmHermitianForm T ξ) ↔ a ∈ 𝔟.val := by
  have hstar_ne : starFractionalIdeal 𝔟.val ≠ 0 := (starFractionalIdealUnits 𝔟).ne_zero
  have hdiff_ne : (differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    simpa using differentIdeal_ne_bot (A := ℤ) (B := 𝓞 L)
  have hξ_ne : FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ ≠ 0 := by
    simpa using h.ξ_ne_zero
  have hmem_dual :
      cmEmbedding T a ∈
          RealComplexForm.dualLattice (L := cmLattice T 𝔟) (cmHermitianForm T ξ) ↔
        ξ * a ∈ FractionalIdeal.dual ℤ ℚ (starFractionalIdeal 𝔟.val) := by
    rw [FractionalIdeal.mem_dual hstar_ne]
    constructor
    · intro ha y hy
      have hsy : star y ∈ 𝔟.val := mem_starFractionalIdeal.mp hy
      obtain ⟨n, hn⟩ := ha (cmEmbedding T (star y)) (mem_cmLattice.mpr ⟨star y, hsy, rfl⟩)
      rw [cmRiemannForm_cmEmbedding T h.star_ξ a (star y), star_star] at hn
      refine ⟨n, ?_⟩
      exact_mod_cast hn.symm
    · intro ha z hz
      obtain ⟨b, hb, rfl⟩ := mem_cmLattice.mp hz
      obtain ⟨n, hn⟩ := ha (star b) (mem_starFractionalIdeal.mpr (by simpa using hb))
      refine ⟨n, ?_⟩
      rw [cmRiemannForm_cmEmbedding T h.star_ξ a b]
      exact_mod_cast hn.symm
  rw [hmem_dual, FractionalIdeal.dual_eq_mul_inv ℤ ℚ (starFractionalIdeal 𝔟.val),
    ← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L)),
    ← coeIdeal_differentIdeal ℤ ℚ L (𝓞 L)]
  have hinv : (starFractionalIdeal 𝔟.val)⁻¹ *
      (differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)⁻¹ =
      FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ * 𝔟.val := by
    have hmul : (FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ * 𝔟.val) *
        (starFractionalIdeal 𝔟.val * (differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)) = 1 := by
      simpa [mul_assoc] using h.principal
    rw [← mul_inv_rev, mul_comm (differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)]
    exact inv_eq_of_mul_eq_one_left hmul
  rw [mul_comm, hinv]
  constructor
  · intro hxa
    have hmul := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ ξ⁻¹) hxa
    have hcancel : FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ⁻¹ *
        (FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ * 𝔟.val) = 𝔟.val := by
      rw [← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰), inv_mul_cancel₀ h.ξ_ne_zero,
        map_one, one_mul]
    rw [hcancel] at hmul
    simpa [← mul_assoc, inv_mul_cancel₀ h.ξ_ne_zero] using hmul
  · intro ha
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ ξ) ha

/-- **Unimodularity of a principal CM polarization:** the dual lattice of `cmLattice T 𝔟` for
`cmHermitianForm T ξ` equals `cmLattice T 𝔟`. -/
theorem dualLattice_eq {T : CMTypeDatum L} {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ} {ξ : L}
    (h : IsPrincipalCMPolarization T 𝔟 ξ) :
    RealComplexForm.dualLattice (L := cmLattice T 𝔟) (cmHermitianForm T ξ) = cmLattice T 𝔟 := by
  have : IsPosRiemann (cmHermitianForm T ξ) := h.isPosRiemann
  apply le_antisymm
  · intro v hv
    -- First show `v = cmEmbedding T a` for some `a ∈ L` using the nondegenerate `ℚ`-trace pairing.
    let e_int : Basis (Free.ChooseBasisIndex ℤ 𝔟.val) ℤ 𝔟.val :=
      NumberField.fractionalIdealBasis L 𝔟.val
    let e_L : Basis (Free.ChooseBasisIndex ℤ 𝔟.val) ℚ L :=
      NumberField.basisOfFractionalIdeal L 𝔟
    -- The `ℚ`-bilinear form `(a, b) ↦ Tr_{L/ℚ}(ξ a b̄)` is nondegenerate.
    let Bℚ : LinearMap.BilinForm ℚ L :=
      LinearMap.mk₂ ℚ (fun a b ↦ Algebra.trace ℚ L (ξ * a * star b))
        (fun a₁ a₂ b ↦ by simp [mul_add, add_mul])
        (fun q a b ↦ by
          have : ξ * (q • a) * star b = q • (ξ * a * star b) := by
            simp [Algebra.smul_def]; ring
          rw [this, map_smul])
        (fun a b₁ b₂ ↦ by simp [mul_add])
        (fun q a b ↦ by
          have : ξ * a * star (q • b) = q • (ξ * a * star b) := by
            simp [Algebra.smul_def]; ring
          rw [this, map_smul])
    have hBℚ_nd : Bℚ.Nondegenerate := by
      refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun a ha ↦ ?_
      by_contra ha0
      have hne : ξ * a ≠ 0 := mul_ne_zero h.ξ_ne_zero ha0
      have h1 : Bℚ a (star (ξ * a)⁻¹) = (Module.finrank ℚ L : ℚ) := by
        change Algebra.trace ℚ L (ξ * a * star (star (ξ * a)⁻¹)) = _
        rw [star_star, mul_inv_cancel₀ hne, ← map_one (algebraMap ℚ L), Algebra.trace_algebraMap,
          nsmul_eq_mul, mul_one]
      have hpos : (0 : ℚ) < (Module.finrank ℚ L : ℚ) := Nat.cast_pos.mpr Module.finrank_pos
      linarith [ha (star (ξ * a)⁻¹)]
    let d_L := Bℚ.dualBasis hBℚ_nd e_L
    -- Each `E(v, Φ(e_L i))` is an integer because `e_L i ∈ 𝔟`.
    have he_mem : ∀ i, e_L i ∈ 𝔟.val := fun i ↦ by
      simp [e_L, NumberField.basisOfFractionalIdeal]
    choose n hn using fun i ↦ hv (cmEmbedding T (e_L i)) (mem_cmLattice.mpr ⟨e_L i, he_mem i, rfl⟩)
    let a : L := ∑ i, (n i : ℚ) • d_L i
    have hv_eq : v = cmEmbedding T a := by
      have hker : v - cmEmbedding T a ∈ LinearMap.ker (cmHermitianForm T ξ).riemannForm := by
        rw [LinearMap.mem_ker]
        refine LinearMap.ext fun y ↦ ?_
        rw [LinearMap.zero_apply]
        -- `cmLattice T 𝔟` spans `ℂ^Φ` over `ℝ`, and `{cmEmbedding T (e_L i)}` spans `cmLattice T 𝔟`.
        have hy_span : y ∈ Submodule.span ℝ (Set.range (fun i ↦ cmEmbedding T (e_L i))) := by
          have h1 : y ∈ Submodule.span ℝ
              ((cmLattice T 𝔟 : Submodule ℤ _) : Set (InfinitePlace L → ℂ)) := by
            rw [IsZLattice.span_top (K := ℝ)]
            trivial
          refine (Submodule.span_le.mpr ?_) h1
          intro z hz
          obtain ⟨x, hx, rfl⟩ := mem_cmLattice.mp hz
          have hrepr := e_int.sum_repr ⟨x, hx⟩
          have hx_eq : x = ∑ i, (e_int.repr ⟨x, hx⟩ i : ℤ) • e_L i := by
            have hval := congrArg (fun u : 𝔟.val ↦ (u : L)) hrepr.symm
            have he : ∀ i, (e_int i : L) = e_L i := fun i ↦ by
              simp [e_L, e_int, NumberField.basisOfFractionalIdeal]
            simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, he] using hval
          rw [hx_eq, map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          rw [map_zsmul]
          have hsmul : (e_int.repr ⟨x, hx⟩ i : ℤ) • cmEmbedding T (e_L i) =
              ((e_int.repr ⟨x, hx⟩ i : ℤ) : ℝ) • cmEmbedding T (e_L i) := by
            rw [← Int.cast_smul_eq_zsmul ℝ]
          rw [hsmul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        induction hy_span using Submodule.span_induction with
        | mem _ hmem =>
          rcases hmem with ⟨i, rfl⟩
          simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
          rw [hn i, cmRiemannForm_cmEmbedding T h.star_ξ a (e_L i)]
          have hba : Algebra.trace ℚ L (ξ * a * star (e_L i)) = (n i : ℚ) := by
            change Bℚ (∑ j, (n j : ℚ) • d_L j) (e_L i) = (n i : ℚ)
            simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
              d_L, Bℚ.apply_dualBasis_left hBℚ_nd e_L, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [hba]
          norm_cast
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
        | smul _ _ _ h1 => rw [map_smul, h1, smul_zero]
      have h0 : v - cmEmbedding T a = 0 := by
        have hnd := @New.IsPosRiemann.nondegenerate _ _ (cmLattice T 𝔟) (cmHermitianForm T ξ) h.isPosRiemann
        rw [LinearMap.ker_eq_bot'.mp hnd.ker_eq_bot _ hker]
      exact sub_eq_zero.mp h0
    rw [hv_eq] at hv ⊢
    exact mem_cmLattice.mpr ⟨a, (h.cmEmbedding_mem_dualLattice_iff a).mp hv, rfl⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_cmLattice.mp hz
    exact (h.cmEmbedding_mem_dualLattice_iff a).mpr ha

/-- **Frobenius dimension formula for a principally polarized CM torus:** for ANY Appell–Humbert
multiplier `χ` on `(cmLattice T 𝔟, cmHermitianForm T ξ)`, the space of theta functions has complex
dimension `1`. -/
theorem finrank_thetaSpace_eq_one {T : CMTypeDatum L} {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ} {ξ : L}
    (h : IsPrincipalCMPolarization T 𝔟 ξ) {χ : (InfinitePlace L → ℂ) → ℂ}
    (hAH : IsAppellHumbert (L := cmLattice T 𝔟) (cmHermitianForm T ξ) χ) :
    Module.finrank ℂ
      (RealComplexForm.thetaSpace (L := cmLattice T 𝔟) χ (cmHermitianForm T ξ)) = 1 := by
  have : IsPosRiemann (cmHermitianForm T ξ) := h.isPosRiemann
  obtain ⟨-, hsq, -⟩ := hAH.finrank_sq_eq_relIndex
  have hrel : (cmLattice T 𝔟).toAddSubgroup.relIndex
      (RealComplexForm.dualLattice (L := cmLattice T 𝔟) (cmHermitianForm T ξ)).toAddSubgroup = 1 :=
    AddSubgroup.relIndex_eq_one.mpr (by rw [h.dualLattice_eq])
  rw [hrel] at hsq
  exact (pow_eq_one_iff.mp hsq).resolve_right two_ne_zero

end IsPrincipalCMPolarization

/-- The complex-linear endomorphism `b_L : u ↦ (w ↦ conj (Φ_w c₀) * u w)` attached to an element
`c₀ ∈ L`. -/
def cmShiftOp (T : CMTypeDatum L) (c₀ : L) :
    (InfinitePlace L → ℂ) →L[ℂ] (InfinitePlace L → ℂ) :=
  ContinuousLinearMap.pi fun w ↦ star (T.Φ w c₀) • ContinuousLinearMap.proj w

omit [NumberField L] [IsCMField L] in
@[simp]
lemma cmShiftOp_apply (T : CMTypeDatum L) (c₀ : L) (u : InfinitePlace L → ℂ)
    (w : InfinitePlace L) :
    cmShiftOp T c₀ u w = star (T.Φ w c₀) * u w := rfl

lemma cmRiemannForm_cmShiftOp_adj (T : CMTypeDatum L) (ξ : L) {c₀ : L}
    (hc₀ : c₀ + star c₀ = 1) (u v : InfinitePlace L → ℂ) :
    (cmHermitianForm T ξ).riemannForm (cmShiftOp T c₀ u) v =
      (cmHermitianForm T ξ).riemannForm u v -
        (cmHermitianForm T ξ).riemannForm u (cmShiftOp T c₀ v) := by
  simp only [cmRiemannForm_apply, cmShiftOp_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsum : T.Φ w c₀ + star (T.Φ w c₀) = 1 := by
    rw [← T.map_star, ← map_add, hc₀, map_one]
  have hmul : star (star (T.Φ w c₀) * u w) * v w =
      star (u w) * v w - star (u w) * (star (T.Φ w c₀) * v w) := by
    rw [star_mul', star_star]
    linear_combination (star (u w) * v w) * hsum
  rw [hmul, Complex.sub_im]
  ring

/-- Given a principal CM polarization `(𝔟, ξ)` and an algebraic integer `c₀ ∈ 𝓞 L` with
`c₀ + c̄₀ = 1`, the canonical multiplier `ThetaTori.canonicalMultiplier` for `cmShiftOp T c₀` makes
`(cmHermitianForm T ξ, χ)` an Appell–Humbert datum for `cmLattice T 𝔟`, with 1-dimensional space
of theta functions. -/
lemma isAppellHumbert_cmCanonicalMultiplier {T : CMTypeDatum L}
    {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ} {ξ c₀ : L}
    (h : IsPrincipalCMPolarization T 𝔟 ξ)
    (hc₀_int : IsIntegral ℤ c₀) (hc₀_sum : c₀ + star c₀ = 1) :
    IsAppellHumbert (L := cmLattice T 𝔟) (cmHermitianForm T ξ)
      (ThetaTori.canonicalMultiplier (cmHermitianForm T ξ) (cmShiftOp T c₀)) := by
  refine ThetaTori.isAppellHumbert_canonicalMultiplier (B := cmHermitianForm T ξ)
    (b := cmShiftOp T c₀)
    (cmRiemannForm_cmShiftOp_adj T ξ hc₀_sum) (re_cmHermitianForm_symm T ξ) fun l hl m hm ↦ ?_
  have hbl : cmShiftOp T c₀ l ∈ cmLattice T 𝔟 := by
    obtain ⟨x, hx, rfl⟩ := mem_cmLattice.mp hl
    have hsc : IsIntegral ℤ (star c₀) := by
      have h1 := hc₀_int.map (cmStarAlgEquiv L).toRingHom.toIntAlgHom
      simpa using h1
    refine mem_cmLattice.mpr ⟨(⟨star c₀, hsc⟩ : 𝓞 L) • x, 𝔟.val.coeToSubmodule.smul_mem _ hx, ?_⟩
    ext w
    simp [Algebra.smul_def]
  have hmem : cmShiftOp T c₀ l ∈
      RealComplexForm.dualLattice (L := cmLattice T 𝔟) (cmHermitianForm T ξ) := by
    rw [h.dualLattice_eq]
    exact hbl
  exact hmem m hm

lemma finrank_cmCanonicalThetaSpace_eq_one {T : CMTypeDatum L}
    {𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ} {ξ c₀ : L}
    (h : IsPrincipalCMPolarization T 𝔟 ξ)
    (hc₀_int : IsIntegral ℤ c₀) (hc₀_sum : c₀ + star c₀ = 1) :
    Module.finrank ℂ (RealComplexForm.thetaSpace (L := cmLattice T 𝔟)
      (ThetaTori.canonicalMultiplier (cmHermitianForm T ξ) (cmShiftOp T c₀))
      (cmHermitianForm T ξ)) = 1 :=
  h.finrank_thetaSpace_eq_one (isAppellHumbert_cmCanonicalMultiplier h hc₀_int hc₀_sum)

end Polarizations

/-! ## Section 3: Exact existence criterion and unconditional polarizations -/

section ComplexConjugation

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

open scoped Classical in
/-- The automorphisms of a CM field over its maximal real subfield are the identity and complex
conjugation. -/
lemma pair_complexConj_eq_univ :
    ({1, IsCMField.complexConj L} : Finset (L ≃ₐ[maximalRealSubfield L] L)) = Finset.univ :=
  Finset.eq_univ_of_card _ <| by
    rw [Finset.card_pair (IsCMField.complexConj_ne_one L).symm, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]

end ComplexConjugation

section ExistenceCriterion

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- The maximal totally real subfield `F = L⁺` of a CM field `L`. -/
abbrev RealSubfield (L : Type*) [Field L] [NumberField L] [IsCMField L] : Type _ :=
  maximalRealSubfield L

/-- Extension of invertible fractional ideals from `F = L⁺` to `L`. -/
def extendIdeal (L : Type) [Field L] [NumberField L] [IsCMField L] :
    (FractionalIdeal (𝓞 (RealSubfield L))⁰ (RealSubfield L))ˣ →*
      (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  Units.map (FractionalIdeal.extendedHom L (𝓞 L)).toMonoidHom

@[simp]
lemma extendIdeal_val (I : (FractionalIdeal (𝓞 (RealSubfield L))⁰ (RealSubfield L))ˣ) :
    (extendIdeal L I).val = FractionalIdeal.extendedHom L (𝓞 L) I.val := rfl

lemma extendIdeal_injective : Function.Injective (extendIdeal L) := by
  intro I J hIJ
  apply Units.ext
  exact FractionalIdeal.extendedHom_injective (𝓞 (RealSubfield L)) (RealSubfield L) L (𝓞 L)
    (congrArg Units.val hIJ)

lemma extendIdeal_toPrincipalIdeal (x : (RealSubfield L)ˣ) :
    extendIdeal L (toPrincipalIdeal (𝓞 (RealSubfield L)) (RealSubfield L) x) =
      toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap (RealSubfield L) L).toMonoidHom x) := by
  apply Units.ext
  rw [extendIdeal_val, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    FractionalIdeal.extendedHom_spanSingleton, Units.coe_map]
  congr 1
  exact (RingHom.congr_fun
    (IsLocalization.algebraMap_eq_map_map_submonoid (𝓞 (RealSubfield L))⁰ (𝓞 L)
      (RealSubfield L) L) (x : RealSubfield L)).symm

lemma extendIdeal_mk0 (I : (Ideal (𝓞 (RealSubfield L)))⁰) :
    extendIdeal L (FractionalIdeal.mk0 (RealSubfield L) I) =
      FractionalIdeal.mk0 L ⟨I.val.map (algebraMap (𝓞 (RealSubfield L)) (𝓞 L)), by
        rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
        intro hbot
        have hI : I.val ≠ ⊥ := by
          have := mem_nonZeroDivisors_iff_ne_zero.mp I.property
          rwa [Ideal.zero_eq_bot] at this
        exact hI ((Ideal.map_eq_bot_iff_of_injective
          (FaithfulSMul.algebraMap_injective (𝓞 (RealSubfield L)) (𝓞 L))).mp hbot)⟩ := by
  apply Units.ext
  simp [extendIdeal, FractionalIdeal.coe_mk0]

/-- The relative ideal norm `N_{L/F}` on nonzero integral ideals. -/
def relIdealNorm₀ (L : Type) [Field L] [NumberField L] [IsCMField L] :
    (Ideal (𝓞 L))⁰ →* (Ideal (𝓞 (RealSubfield L)))⁰ where
  toFun I := ⟨Ideal.relNorm (𝓞 (RealSubfield L)) I.val, by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
    intro h
    have hI : I.val ≠ ⊥ := by
      have := mem_nonZeroDivisors_iff_ne_zero.mp I.property
      rwa [Ideal.zero_eq_bot] at this
    exact hI (Ideal.relNorm_eq_bot_iff.mp h)⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top])
  map_mul' I J := Subtype.ext (by simp)

/-- For a nonzero integral ideal `I` of `𝓞 L`, `(N_{L/F}(I)) · 𝓞 L = I * star I`. -/
lemma map_relNorm_eq_mul_starIdeal (I : Ideal (𝓞 L)) (hI : I ≠ ⊥) :
    (Ideal.relNorm (𝓞 (RealSubfield L)) I).map (algebraMap (𝓞 (RealSubfield L)) (𝓞 L)) =
      I * starIdeal I := by
  classical
  let F := RealSubfield L
  -- Prove by induction on prime factors of `I`.
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    have hx' : x = ⊤ := Ideal.isUnit_iff.mp hx
    subst hx'
    simp [Ideal.relNorm_top, Ideal.map_top, starIdeal_top]
  | h₃ J P hJ hP ih =>
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
    have hPmax : P.IsMaximal := hPprime.isMaximal hP0
    have hIH := ih hJ
    rw [map_mul, Ideal.map_mul, hIH, starIdeal_mul]
    suffices hPeq :
        (Ideal.relNorm (𝓞 F) P).map (algebraMap (𝓞 F) (𝓞 L)) = P * starIdeal P by
      rw [hPeq]
      ring
    -- Compute for the single prime `P` above `p = P.under (𝓞 F)`.
    set p : Ideal (𝓞 F) := P.under (𝓞 F)
    have hp0 : p ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
    have hpprime : p.IsPrime := Ideal.IsPrime.under (𝓞 F) P
    have hpmax : p.IsMaximal := hpprime.isMaximal hp0
    have hPover : P.LiesOver p := ⟨rfl⟩
    have hsPover : (starIdeal P).LiesOver p := by
      refine ⟨Ideal.ext fun a ↦ ?_⟩
      simp only [Ideal.mem_comap, mem_starIdeal]
      have hstar_a : star (algebraMap (𝓞 F) (𝓞 L) a) = algebraMap (𝓞 F) (𝓞 L) a := by
        apply RingOfIntegers.coe_injective
        exact (New.mem_maximalRealSubfield_iff_star_eq.mp a.val.property)
      rw [hstar_a]
      rfl
    have hsPprime : (starIdeal P).IsPrime := starIdeal_isPrime
    have hmap_ne : p.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).not.mpr
        hp0
    have hrelP : Ideal.relNorm (𝓞 F) P = p ^ P.inertiaDeg (𝓞 F) :=
      Ideal.relNorm_eq_pow_of_isMaximal P p
    have hrank : Module.finrank (𝓞 F) (𝓞 L) = 2 := by
      rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, Algebra.IsQuadraticExtension.finrank_eq_two]
    let _ : Fintype (p.primesOver (𝓞 L)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 L) p
    rw [hrank] at hsum
    have he_pos : 0 < P.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos (𝓞 F) P
    have hf_pos : 0 < P.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos P (𝓞 F)
    have hP_mem : (⟨P, hPprime, hPover⟩ : p.primesOver (𝓞 L)) ∈ Finset.univ := Finset.mem_univ _
    have hsP_mem : (⟨starIdeal P, hsPprime, hsPover⟩ : p.primesOver (𝓞 L)) ∈ Finset.univ :=
      Finset.mem_univ _
    by_cases hsplit : P = starIdeal P
    · -- Inert (`e = 1, f = 2`) or ramified (`e = 2, f = 1`).
      have hle : P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) ≤ 2 := by
        rw [← hsum]
        exact Finset.single_le_sum
          (f := fun q : p.primesOver (𝓞 L) ↦ q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
          (fun _ _ ↦ Nat.zero_le _) hP_mem
      -- Helper: every prime above `p` equals `P` when `P = starIdeal P`.
      have huniq_ideal : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver p → Q = P := by
        open scoped Pointwise in
        intro Q hQp hQo
        have := hQp; have := hQo
        obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 L)
          (L ≃ₐ[F] L) P Q (by rw [← P.over_def p, ← Q.over_def p])
        have hσ_mem : σ ∈ ({1, NumberField.IsCMField.complexConj L} : Finset (L ≃ₐ[F] L)) := by
          rw [pair_complexConj_eq_univ]; exact Finset.mem_univ σ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
        rcases hσ_mem with rfl | rfl
        · simpa using hσ
        · have hconj : ((NumberField.IsCMField.complexConj L : L ≃ₐ[F] L) • P : Ideal (𝓞 L)) =
              starIdeal P := by
            ext x
            simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_starIdeal]
            have hinv : (NumberField.IsCMField.complexConj L)⁻¹ =
                NumberField.IsCMField.complexConj L := by
              ext y
              change (NumberField.IsCMField.complexConj L).symm y =
                NumberField.IsCMField.complexConj L y
              rw [AlgEquiv.symm_apply_eq]
              exact (star_star y).symm
            have hsmul : ((NumberField.IsCMField.complexConj L : L ≃ₐ[F] L) • x : 𝓞 L) = star x := by
              apply RingOfIntegers.coe_injective
              exact (coe_star_ringOfIntegers x).symm
            rw [hinv, hsmul]
          rw [hconj, ← hsplit] at hσ
          exact hσ
      -- Check if any other prime lies over `p`: impossible because `e * f = 2` (Galois transitive).
      have heq_ef : P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) = 2 := by
        have huniq : ∀ Q : p.primesOver (𝓞 L), Q = ⟨P, hPprime, hPover⟩ := fun ⟨Q, hQp, hQo⟩ ↦
          Subtype.ext (huniq_ideal Q hQp hQo)
        rw [← hsum, Finset.sum_eq_single ⟨P, hPprime, hPover⟩ (fun Q _ hQ ↦ absurd (huniq Q) hQ)
          (fun h ↦ absurd hP_mem h)]
      -- Factor `p · 𝓞 L = P ^ e`.
      have hmap_eq : p.map (algebraMap (𝓞 F) (𝓞 L)) = P ^ P.ramificationIdx (𝓞 F) := by
        rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) (by rwa [Ideal.zero_eq_bot])]
        have hP_fin : P ∈ (p.primesOver (𝓞 L)).toFinset :=
          Set.mem_toFinset.mpr ⟨hPprime, hPover⟩
        refine Finset.prod_eq_single P ?_ (fun h ↦ absurd hP_fin h)
        intro Q hQ hQP
        have hQ' : Q ∈ p.primesOver (𝓞 L) := Set.mem_toFinset.mp hQ
        exact absurd (huniq_ideal Q hQ'.1 hQ'.2) hQP
      rw [hrelP, Ideal.map_pow, hmap_eq, ← pow_mul, heq_ef, sq, ← hsplit]
    · -- Split (`P ≠ starIdeal P`, so `e = f = 1` and `p · 𝓞 L = P * starIdeal P`).
      have hne_sub : (⟨P, hPprime, hPover⟩ : p.primesOver (𝓞 L)) ≠
          ⟨starIdeal P, hsPprime, hsPover⟩ := fun h ↦ hsplit (congrArg Subtype.val h)
      have hge2 : 2 ≤ (p.primesOver (𝓞 L)).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        have hsub : ({P, starIdeal P} : Finset (Ideal (𝓞 L))) ⊆ (p.primesOver (𝓞 L)).toFinset := by
          intro Q hQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
          rcases hQ with rfl | rfl
          · exact Set.mem_toFinset.mpr ⟨hPprime, hPover⟩
          · exact Set.mem_toFinset.mpr ⟨hsPprime, hsPover⟩
        calc 2 = ({P, starIdeal P} : Finset (Ideal (𝓞 L))).card := (Finset.card_pair hsplit).symm
          _ ≤ (p.primesOver (𝓞 L)).toFinset.card := Finset.card_le_card hsub
      have hle2 : (p.primesOver (𝓞 L)).ncard ≤ 2 := by
        rw [Set.ncard_eq_toFinset_card', ← hsum]
        calc (p.primesOver (𝓞 L)).toFinset.card
            = ∑ _Q : p.primesOver (𝓞 L), 1 := by simp [Set.toFinset_card]
          _ ≤ ∑ Q : p.primesOver (𝓞 L), Q.1.ramificationIdx (𝓞 F) * Q.1.inertiaDeg (𝓞 F) :=
              Finset.sum_le_sum fun Q _ ↦ by
                have := Q.2.1; have := Q.2.2
                exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
                  (Ideal.ramificationIdx_pos (𝓞 F) Q.1).ne'
                  (Ideal.inertiaDeg_pos Q.1 (𝓞 F)).ne')
      have hcard : (p.primesOver (𝓞 L)).ncard = 2 := le_antisymm hle2 hge2
      have hset : (p.primesOver (𝓞 L)).toFinset = {P, starIdeal P} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro Q hQ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
          rcases hQ with rfl | rfl
          · exact Set.mem_toFinset.mpr ⟨hPprime, hPover⟩
          · exact Set.mem_toFinset.mpr ⟨hsPprime, hsPover⟩
        · rw [Finset.card_pair hsplit, ← Set.ncard_eq_toFinset_card', hcard]
      have hP_ef := Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        p P (by rw [hrank]; exact hcard)
      have hsP_ef := Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        p (starIdeal P) (by rw [hrank]; exact hcard)
      rw [hrelP, hP_ef.2, pow_one,
        Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) (by rwa [Ideal.zero_eq_bot]), hset,
        Finset.prod_pair hsplit, hP_ef.1, hsP_ef.1, pow_one, pow_one]

lemma exists_extendIdeal_eq_mul_star (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    ∃ N : (FractionalIdeal (𝓞 (RealSubfield L))⁰ (RealSubfield L))ˣ,
      extendIdeal L N = I * starFractionalIdealUnits I := by
  let F := RealSubfield L
  obtain ⟨d, hd, hI⟩ := I.val.isFractional
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hd_mem : Ideal.span {d} ∈ (Ideal (𝓞 L))⁰ :=
    Ideal.span_singleton_nonZeroDivisors.mpr hd
  let dI : FractionalIdeal (𝓞 L)⁰ L :=
    FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L d) * I.val
  let J : Ideal (𝓞 L) :=
    { carrier := {a : 𝓞 L | algebraMap (𝓞 L) L a ∈ dI}
      add_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, map_add]
        exact dI.coeToSubmodule.add_mem ha hb
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero]
        exact dI.zero_mem
      smul_mem' := fun c a ha ↦ by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, ← Algebra.smul_def]
        exact dI.coeToSubmodule.smul_mem c ha }
  have hJ_coe : (J : FractionalIdeal (𝓞 L)⁰ L) = dI := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      have hle : dI ≤ 1 := by
        rw [FractionalIdeal.mul_le]
        intro a ha b hb
        rw [FractionalIdeal.mem_spanSingleton] at ha
        obtain ⟨c, rfl⟩ := ha
        obtain ⟨e, he⟩ := hI b hb
        rw [FractionalIdeal.mem_one_iff]
        refine ⟨c * e, ?_⟩
        simp only [map_mul, Algebra.smul_def, mul_assoc, he]
      have hx1 := hle hx
      rw [FractionalIdeal.mem_one_iff] at hx1
      obtain ⟨a, rfl⟩ := hx1
      exact ⟨a, hx, rfl⟩
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have h0 : dI = 0 := by
      rw [← hJ_coe, hbot, FractionalIdeal.coeIdeal_bot]
    rcases mul_eq_zero.mp h0 with hd' | hI'
    · exact hd0 (RingOfIntegers.coe_injective (FractionalIdeal.spanSingleton_eq_zero_iff.mp hd'))
    · exact I.ne_zero hI'
  have hJ_mem : J ∈ (Ideal (𝓞 L))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact hJ_ne
  have hI_eq : I = FractionalIdeal.mk0 L ⟨J, hJ_mem⟩ * (FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩)⁻¹ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
      hJ_coe, FractionalIdeal.coeIdeal_span_singleton]
    dsimp only [dI]
    rw [mul_comm (FractionalIdeal.spanSingleton _ _), mul_assoc,
      mul_inv_cancel₀ (by simpa using hd0), mul_one]
  refine ⟨FractionalIdeal.mk0 F (relIdealNorm₀ L ⟨J, hJ_mem⟩) *
      (FractionalIdeal.mk0 F (relIdealNorm₀ L ⟨Ideal.span {d}, hd_mem⟩))⁻¹, ?_⟩
  rw [map_mul, map_inv, extendIdeal_mk0, extendIdeal_mk0, hI_eq, map_mul, map_inv]
  have hstep (K : (Ideal (𝓞 L))⁰) :
      extendIdeal L (FractionalIdeal.mk0 F (relIdealNorm₀ L K)) =
        FractionalIdeal.mk0 L K * starFractionalIdealUnits (FractionalIdeal.mk0 L K) := by
    apply Units.ext
    have hK0 : K.val ≠ ⊥ := by
      have := mem_nonZeroDivisors_iff_ne_zero.mp K.property
      rwa [Ideal.zero_eq_bot] at this
    rw [extendIdeal_val, FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map,
      Units.val_mul, starFractionalIdealUnits_val, FractionalIdeal.coe_mk0,
      starFractionalIdeal_coeIdeal, ← FractionalIdeal.coeIdeal_mul]
    exact congrArg (fun M : Ideal (𝓞 L) ↦ (M : FractionalIdeal (𝓞 L)⁰ L))
      (map_relNorm_eq_mul_starIdeal K.val hK0)
  rw [← extendIdeal_mk0, ← extendIdeal_mk0, hstep, hstep, mul_inv]
  calc (FractionalIdeal.mk0 L ⟨J, hJ_mem⟩ *
          starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨J, hJ_mem⟩)) *
        ((FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩)⁻¹ *
          (starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩))⁻¹)
      = FractionalIdeal.mk0 L ⟨J, hJ_mem⟩ *
          (starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨J, hJ_mem⟩) *
            (FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩)⁻¹) *
          (starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩))⁻¹ := by
        simp only [mul_assoc]
    _ = FractionalIdeal.mk0 L ⟨J, hJ_mem⟩ *
          ((FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩)⁻¹ *
            starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨J, hJ_mem⟩)) *
          (starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩))⁻¹ := by
        rw [mul_comm (starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨J, hJ_mem⟩))]
    _ = (FractionalIdeal.mk0 L ⟨J, hJ_mem⟩ *
          (FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩)⁻¹) *
        (starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨J, hJ_mem⟩) *
          (starFractionalIdealUnits (FractionalIdeal.mk0 L ⟨Ideal.span {d}, hd_mem⟩))⁻¹) := by
        simp only [mul_assoc]

/-- The relative ideal norm `N_{L/F} : I_L →* I_F` on invertible fractional ideals, characterized
uniquely by `extendIdeal L (relIdealNorm L 𝔟) = 𝔟 * starFractionalIdealUnits 𝔟`. -/
def relIdealNorm (L : Type) [Field L] [NumberField L] [IsCMField L] :
    (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 (RealSubfield L))⁰ (RealSubfield L))ˣ where
  toFun I := (exists_extendIdeal_eq_mul_star I).choose
  map_one' := extendIdeal_injective <| by
    rw [(exists_extendIdeal_eq_mul_star (1 : (FractionalIdeal (𝓞 L)⁰ L)ˣ)).choose_spec,
      map_one, map_one, one_mul]
  map_mul' I J := extendIdeal_injective <| by
    change extendIdeal L (exists_extendIdeal_eq_mul_star (I * J)).choose =
      extendIdeal L ((exists_extendIdeal_eq_mul_star I).choose *
        (exists_extendIdeal_eq_mul_star J).choose)
    rw [(exists_extendIdeal_eq_mul_star (I * J)).choose_spec, map_mul (extendIdeal L),
      (exists_extendIdeal_eq_mul_star I).choose_spec,
      (exists_extendIdeal_eq_mul_star J).choose_spec, map_mul]
    ac_rfl

@[simp]
lemma extendIdeal_relIdealNorm (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    extendIdeal L (relIdealNorm L I) = I * starFractionalIdealUnits I :=
  (exists_extendIdeal_eq_mul_star I).choose_spec

lemma relIdealNorm_mk0 (I : (Ideal (𝓞 L))⁰) :
    relIdealNorm L (FractionalIdeal.mk0 L I) =
      FractionalIdeal.mk0 (RealSubfield L) (relIdealNorm₀ L I) := by
  apply extendIdeal_injective
  rw [extendIdeal_relIdealNorm]
  apply Units.ext
  have hI0 : I.val ≠ ⊥ := by
    have := mem_nonZeroDivisors_iff_ne_zero.mp I.property
    rwa [Ideal.zero_eq_bot] at this
  rw [extendIdeal_val, FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map,
    Units.val_mul, starFractionalIdealUnits_val, FractionalIdeal.coe_mk0,
    starFractionalIdeal_coeIdeal, ← FractionalIdeal.coeIdeal_mul]
  exact congrArg (fun M : Ideal (𝓞 L) ↦ (M : FractionalIdeal (𝓞 L)⁰ L))
    (map_relNorm_eq_mul_starIdeal I.val hI0).symm

lemma relIdealNorm_toPrincipalIdeal (x : Lˣ) :
    relIdealNorm L (toPrincipalIdeal (𝓞 L) L x) =
      toPrincipalIdeal (𝓞 (RealSubfield L)) (RealSubfield L)
        (Units.mk0 (Algebra.norm (RealSubfield L) (x : L))
          ((Algebra.norm_ne_zero_iff (S := L)).mpr x.ne_zero)) := by
  apply extendIdeal_injective
  rw [extendIdeal_relIdealNorm, extendIdeal_toPrincipalIdeal]
  apply Units.ext
  rw [Units.val_mul, starFractionalIdealUnits_val, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
    starFractionalIdeal_spanSingleton, ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰),
    Units.coe_map, Units.val_mk0]
  exact congrArg (FractionalIdeal.spanSingleton (𝓞 L)⁰)
    (New.norm_maximalRealSubfield_eq_mul_star (x : L)).symm

/-! ### Descent of `star`-invariant ideals and Proposition 3.1(1) -/

/-- Any nonzero integral `star`-invariant ideal of `𝓞 L` whose multiplicity at every ramified prime
of `L/F` is even descends to an integral ideal of `𝓞 F`. -/
private lemma exists_map_eq_of_starIdeal_eq {J : Ideal (𝓞 L)} (hJ0 : J ≠ ⊥)
    (hJ_star : starIdeal J = J)
    (hJ_even : ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ →
      P.ramificationIdx (𝓞 (RealSubfield L)) = 2 → Even (multiplicity P J)) :
    ∃ A : Ideal (𝓞 (RealSubfield L)),
      A.map (algebraMap (𝓞 (RealSubfield L)) (𝓞 L)) = J := by
  classical
  let F := RealSubfield L
  -- Strong induction on the number of prime factors `card (normalizedFactors J)`.
  suffices ∀ n : ℕ, ∀ J : Ideal (𝓞 L),
      (UniqueFactorizationMonoid.normalizedFactors J).card ≤ n →
      J ≠ ⊥ → starIdeal J = J →
      (∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ →
        P.ramificationIdx (𝓞 F) = 2 → Even (multiplicity P J)) →
      ∃ A : Ideal (𝓞 F), A.map (algebraMap (𝓞 F) (𝓞 L)) = J from
    this _ J le_rfl hJ0 hJ_star hJ_even
  intro n
  induction n with
  | zero =>
    intro J hcard hJ0 _ _
    have hempty : UniqueFactorizationMonoid.normalizedFactors J = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hunit : IsUnit J := by
      have hprod := UniqueFactorizationMonoid.prod_normalizedFactors (a := J)
        (by rwa [Ideal.zero_eq_bot])
      rw [hempty, Multiset.prod_zero] at hprod
      exact associated_one_iff_isUnit.mp hprod.symm
    refine ⟨⊤, ?_⟩
    rw [Ideal.isUnit_iff.mp hunit, Ideal.map_top]
  | succ n ih =>
    intro J hcard hJ0 hJ_star hJ_even
    by_cases htop : J = ⊤
    · exact ⟨⊤, by rw [htop, Ideal.map_top]⟩
    have hnf_ne : UniqueFactorizationMonoid.normalizedFactors J ≠ 0 := by
      intro h0
      have hprod := UniqueFactorizationMonoid.prod_normalizedFactors (a := J)
        (by rwa [Ideal.zero_eq_bot])
      rw [h0, Multiset.prod_zero] at hprod
      exact htop (Ideal.isUnit_iff.mp (associated_one_iff_isUnit.mp hprod.symm))
    obtain ⟨P, hP_mem⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
    have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
    have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP_prime
    have hP0 : P ≠ ⊥ := hP_prime.ne_zero
    have hP_dvd : P ∣ J := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem
    set p : Ideal (𝓞 F) := P.under (𝓞 F)
    have hp0 : p ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
    have hp_isPrime : p.IsPrime := Ideal.IsPrime.under (𝓞 F) P
    have hP_over : P.LiesOver p := ⟨rfl⟩
    have hrank : Module.finrank (𝓞 F) (𝓞 L) = 2 := by
      rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, Algebra.IsQuadraticExtension.finrank_eq_two]
    let _ : Fintype (p.primesOver (𝓞 L)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 L) p
    rw [hrank] at hsum
    have : P.IsMaximal := hP_isPrime.isMaximal hP0
    have hrel := map_relNorm_eq_mul_starIdeal P hP0
    have hrelP : Ideal.relNorm (𝓞 F) P = p ^ P.inertiaDeg (𝓞 F) :=
      Ideal.relNorm_eq_pow_of_isMaximal P p
    have hP_le2 : P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) ≤ 2 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun q : p.primesOver (𝓞 L) ↦ q.1.ramificationIdx (𝓞 F) * q.1.inertiaDeg (𝓞 F))
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨P, hP_isPrime, hP_over⟩ : p.primesOver (𝓞 L)))
    have he_pos : 0 < P.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos (𝓞 F) P
    have hf_pos : 0 < P.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos P (𝓞 F)
    -- Show `p.map ι ∣ J` in all three splitting cases (inert, ramified, split).
    have hp_map_dvd : p.map (algebraMap (𝓞 F) (𝓞 L)) ∣ J := by
      by_cases hsplit : P = starIdeal P
      · have he_cases : P.ramificationIdx (𝓞 F) = 1 ∨ P.ramificationIdx (𝓞 F) = 2 := by
          have : P.ramificationIdx (𝓞 F) ≤ 2 :=
            (Nat.le_mul_of_pos_right _ hf_pos).trans hP_le2
          omega
        rcases he_cases with he1 | he2
        · -- Inert: `P * P = (p^f) · 𝓞 L` with `e = 1, f = 2`, so `p · 𝓞 L = P`.
          have hf2 : P.inertiaDeg (𝓞 F) = 2 := by
            have hmap := hrel
            rw [hrelP, Ideal.map_pow, ← hsplit] at hmap
            have hne : p.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
              (Ideal.map_eq_bot_iff_of_injective
                (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).not.mpr hp0
            have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P hne
            have hfin_pow : multiplicity P (p.map (algebraMap (𝓞 F) (𝓞 L)) ^ P.inertiaDeg (𝓞 F)) =
                P.inertiaDeg (𝓞 F) * multiplicity P (p.map (algebraMap (𝓞 F) (𝓞 L))) :=
              multiplicity_pow hP_prime
            rw [hmap, ← sq, multiplicity_pow_self_of_prime hP_prime, ← hm, he1, mul_one] at hfin_pow
            exact hfin_pow.symm
          -- Since `p · 𝓞 L` has square `P^2`, `p · 𝓞 L = P`!
          have hpmap_eq : p.map (algebraMap (𝓞 F) (𝓞 L)) = P := by
            have hsq : p.map (algebraMap (𝓞 F) (𝓞 L)) ^ 2 = P ^ 2 := by
              calc p.map (algebraMap (𝓞 F) (𝓞 L)) ^ 2
                  = p.map (algebraMap (𝓞 F) (𝓞 L)) ^ P.inertiaDeg (𝓞 F) := by rw [hf2]
                _ = (p ^ P.inertiaDeg (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 L)) :=
                    (Ideal.map_pow _ _ _).symm
                _ = (Ideal.relNorm (𝓞 F) P).map (algebraMap (𝓞 F) (𝓞 L)) := by rw [← hrelP]
                _ = P * starIdeal P := hrel
                _ = P ^ 2 := by rw [← hsplit, sq]
            have hpmap_ne' : p.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
              (Ideal.map_eq_bot_iff_of_injective
                (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).not.mpr hp0
            have hnf := congrArg UniqueFactorizationMonoid.normalizedFactors hsq
            rw [UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_pow] at hnf
            have hnf_eq : UniqueFactorizationMonoid.normalizedFactors
                (p.map (algebraMap (𝓞 F) (𝓞 L))) =
                UniqueFactorizationMonoid.normalizedFactors P := by
              ext Q
              have h := congrArg (Multiset.count Q) hnf
              simp only [Multiset.count_nsmul] at h
              omega
            have hassoc : Associated (p.map (algebraMap (𝓞 F) (𝓞 L))) P :=
              (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
                (by rwa [Ideal.zero_eq_bot]) (by rwa [Ideal.zero_eq_bot])).mpr hnf_eq
            exact associated_iff_eq.mp hassoc
          rwa [hpmap_eq]
        · -- Ramified: `e = 2`, `f = 1`, `p · 𝓞 L = P^2`, and `Even (mult_P J)` gives `P^2 ∣ J`.
          have hf1 : P.inertiaDeg (𝓞 F) = 1 := by nlinarith
          have hpmap_eq : p.map (algebraMap (𝓞 F) (𝓞 L)) = P ^ 2 := by
            rw [← pow_one p, ← hf1, ← hrelP, hrel, ← hsplit, sq]
          rw [hpmap_eq]
          have hfinPJ : FiniteMultiplicity P J :=
            FiniteMultiplicity.of_prime_left hP_prime (by rwa [Ideal.zero_eq_bot])
          have hmul_pos : 1 ≤ multiplicity P J := by
            rw [← pow_one P] at hP_dvd
            exact hfinPJ.pow_dvd_iff_le_multiplicity.mp hP_dvd
          obtain ⟨k, hk⟩ := hJ_even P hP_isPrime hP0 he2
          have hge2 : 2 ≤ multiplicity P J := by omega
          exact hfinPJ.pow_dvd_iff_le_multiplicity.mpr hge2
      · -- Split: `P ≠ starIdeal P`, so `e = f = 1`, `p · 𝓞 L = P * starIdeal P`, both divide `J`.
        have hf1 : P.inertiaDeg (𝓞 F) = 1 := by
          have hsPover : (starIdeal P).LiesOver p := by
            refine ⟨Ideal.ext fun a ↦ ?_⟩
            simp only [Ideal.mem_comap, mem_starIdeal]
            have hstar_a : star (algebraMap (𝓞 F) (𝓞 L) a) = algebraMap (𝓞 F) (𝓞 L) a := by
              apply RingOfIntegers.coe_injective
              exact New.mem_maximalRealSubfield_iff_star_eq.mp a.val.property
            rw [hstar_a]; rfl
          have hsPprime : (starIdeal P).IsPrime := starIdeal_isPrime
          have hne_sub : (⟨P, hP_isPrime, hP_over⟩ : p.primesOver (𝓞 L)) ≠
              ⟨starIdeal P, hsPprime, hsPover⟩ := fun h ↦ hsplit (congrArg Subtype.val h)
          have h2 : P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) +
              (starIdeal P).ramificationIdx (𝓞 F) * (starIdeal P).inertiaDeg (𝓞 F) ≤ 2 := by
            rw [← hsum]
            have hsub : ({⟨P, hP_isPrime, hP_over⟩, ⟨starIdeal P, hsPprime, hsPover⟩} :
                Finset (p.primesOver (𝓞 L))) ⊆ Finset.univ := Finset.subset_univ _
            calc _ = ∑ Q ∈ ({⟨P, hP_isPrime, hP_over⟩, ⟨starIdeal P, hsPprime, hsPover⟩} :
                    Finset (p.primesOver (𝓞 L))),
                  Q.1.ramificationIdx (𝓞 F) * Q.1.inertiaDeg (𝓞 F) :=
                  (Finset.sum_pair hne_sub).symm
              _ ≤ _ := Finset.sum_le_sum_of_subset hsub
          have hs_pos : 1 ≤ (starIdeal P).ramificationIdx (𝓞 F) *
              (starIdeal P).inertiaDeg (𝓞 F) :=
            Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
              (Ideal.ramificationIdx_pos (𝓞 F) (starIdeal P)).ne'
              (Ideal.inertiaDeg_pos (starIdeal P) (𝓞 F)).ne')
          nlinarith
        have hpmap_eq : p.map (algebraMap (𝓞 F) (𝓞 L)) = P * starIdeal P := by
          rw [← pow_one p, ← hf1, ← hrelP, hrel]
        rw [hpmap_eq]
        have hsP_dvd : starIdeal P ∣ J := by
          rw [← hJ_star]
          obtain ⟨K, rfl⟩ := hP_dvd
          exact ⟨starIdeal K, starIdeal_mul P K⟩
        have hP_max : P.IsMaximal := hP_isPrime.isMaximal hP0
        have hsP_max : (starIdeal P).IsMaximal :=
          starIdeal_isPrime.isMaximal (starIdeal_eq_bot_iff.not.mpr hP0)
        have hcop : IsCoprime P (starIdeal P) :=
          Ideal.isCoprime_iff_sup_eq.mpr (hP_max.coprime_of_ne hsP_max hsplit)
        exact hcop.mul_dvd hP_dvd hsP_dvd
    obtain ⟨J', hJ'_eq⟩ := hp_map_dvd
    have hpmap_ne : p.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).not.mpr
        hp0
    have hJ'0 : J' ≠ ⊥ := fun h0 ↦ hJ0 (by rw [hJ'_eq, h0, Ideal.mul_bot])
    have hpmap_star : starIdeal (p.map (algebraMap (𝓞 F) (𝓞 L))) =
        p.map (algebraMap (𝓞 F) (𝓞 L)) := by
      rw [starIdeal, Ideal.map_map]
      congr 1
      ext a
      change star ((a : F) : L) = ((a : F) : L)
      exact New.mem_maximalRealSubfield_iff_star_eq.mp a.val.property
    have hJ'_star : starIdeal J' = J' := by
      have h1 : p.map (algebraMap (𝓞 F) (𝓞 L)) * starIdeal J' =
          p.map (algebraMap (𝓞 F) (𝓞 L)) * J' := by
        conv_lhs => rw [← hpmap_star, ← starIdeal_mul, ← hJ'_eq, hJ_star]
        exact hJ'_eq
      exact mul_left_cancel₀ (by rw [Ideal.zero_eq_bot]; exact hpmap_ne) h1
    have hJ'_even : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ →
        Q.ramificationIdx (𝓞 F) = 2 → Even (multiplicity Q J') := by
      intro Q hQp hQ0 hQe
      have hQprime : Prime Q := Ideal.prime_of_isPrime hQ0 hQp
      have hmult_J := hJ_even Q hQp hQ0 hQe
      rw [hJ'_eq, multiplicity_mul hQprime (FiniteMultiplicity.of_prime_left hQprime
        (by rw [← hJ'_eq]; rwa [Ideal.zero_eq_bot]))] at hmult_J
      have hmult_p : Even (multiplicity Q (p.map (algebraMap (𝓞 F) (𝓞 L)))) := by
        by_cases hQover : Q.LiesOver p
        · rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p Q hpmap_ne, hQe]
          exact ⟨1, rfl⟩
        · have hnotdvd : ¬ Q ∣ p.map (algebraMap (𝓞 F) (𝓞 L)) := by
            intro hdvd
            apply hQover
            have hle : p ≤ Q.under (𝓞 F) := Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)
            have hpmax : p.IsMaximal := hp_isPrime.isMaximal hp0
            exact ⟨hpmax.eq_of_le (Ideal.IsPrime.under (𝓞 F) Q).ne_top hle⟩
          rw [multiplicity_eq_zero_of_not_dvd hnotdvd]
          exact Even.zero
      exact (Nat.even_add.mp hmult_J).mp hmult_p
    have hpmap_not_unit : ¬ IsUnit (p.map (algebraMap (𝓞 F) (𝓞 L))) := by
      intro hu
      have htop' : p.map (algebraMap (𝓞 F) (𝓞 L)) = ⊤ := Ideal.isUnit_iff.mp hu
      have hP_le : p.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P :=
        Ideal.map_le_iff_le_comap.mpr (le_of_eq rfl)
      rw [htop'] at hP_le
      exact hP_isPrime.ne_top (top_le_iff.mp hP_le)
    have hpmap_card_pos : 0 < (UniqueFactorizationMonoid.normalizedFactors
        (p.map (algebraMap (𝓞 F) (𝓞 L)))).card := by
      by_contra h0
      have hemp : UniqueFactorizationMonoid.normalizedFactors
          (p.map (algebraMap (𝓞 F) (𝓞 L))) = 0 :=
        Multiset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      have hprod := UniqueFactorizationMonoid.prod_normalizedFactors
        (a := p.map (algebraMap (𝓞 F) (𝓞 L))) (by rwa [Ideal.zero_eq_bot])
      rw [hemp, Multiset.prod_zero] at hprod
      exact hpmap_not_unit (associated_one_iff_isUnit.mp hprod.symm)
    have hJ'_card : (UniqueFactorizationMonoid.normalizedFactors J').card ≤ n := by
      have hcard_mul : (UniqueFactorizationMonoid.normalizedFactors J).card =
          (UniqueFactorizationMonoid.normalizedFactors (p.map (algebraMap (𝓞 F) (𝓞 L)))).card +
          (UniqueFactorizationMonoid.normalizedFactors J').card := by
        rw [hJ'_eq, ← Multiset.card_add]
        exact congrArg Multiset.card (UniqueFactorizationMonoid.normalizedFactors_mul
          (by rwa [Ideal.zero_eq_bot]) (by rwa [Ideal.zero_eq_bot]))
      omega
    obtain ⟨A', hA'⟩ := ih J' hJ'_card hJ'0 hJ'_star hJ'_even
    exact ⟨p * A', by rw [Ideal.map_mul, hA', hJ'_eq]⟩

/-- For any ramified prime `P` of `L/F`, the multiplicity of `P` in `differentIdeal (𝓞 F) (𝓞 L)`
equals the minimum over `y ∈ 𝓞 L` of `multiplicity P (span {y - star y})`, achieved at some
`θ ∈ 𝓞 L` (local parity lemma, global Dedekind-domain proof). -/
private lemma exists_sub_star_multiplicity_eq_differentIdeal
    {P : Ideal (𝓞 L)} (hP_prime : P.IsPrime) (hP0 : P ≠ ⊥)
    (hPe : P.ramificationIdx (𝓞 (RealSubfield L)) = 2) :
    ∃ θ : 𝓞 L, θ - star θ ≠ 0 ∧
      multiplicity P (Ideal.span {θ - star θ}) =
        multiplicity P (differentIdeal (𝓞 (RealSubfield L)) (𝓞 L)) := by
  classical
  let F := RealSubfield L
  set p : Ideal (𝓞 F) := P.under (𝓞 F)
  have hp0 : p ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
  have hp_isPrime : p.IsPrime := Ideal.IsPrime.under (𝓞 F) P
  have hp_isMax : p.IsMaximal := hp_isPrime.isMaximal hp0
  have hP_over : P.LiesOver p := ⟨rfl⟩
  have hP_Prime : Prime P := Ideal.prime_of_isPrime hP0 hP_prime
  -- Step 1: `∃ y : 𝓞 L, y - star y ≠ 0`.
  have hex : ∃ k : ℕ, ∃ y : 𝓞 L, y - star y ≠ 0 ∧ multiplicity P (Ideal.span {y - star y}) = k := by
    have hne : NumberField.IsCMField.complexConj L ≠ 1 :=
      NumberField.IsCMField.complexConj_ne_one L
    obtain ⟨x, hx⟩ : ∃ x : L, star x ≠ x := by
      by_contra h
      push Not at h
      exact hne (AlgEquiv.ext h)
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (x - star x)
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    -- Clear denominator with `b * star b ∈ 𝓞 F` so `y := (star b) * a` has `y - star y = 2 * y ≠ 0`.
    let y : 𝓞 L := star b * a
    have hy_coe : (y : L) = ((star b * b : 𝓞 L) : L) * (x - star x) := by
      have hba : (a : L) = (b : L) * (x - star x) := by
        rw [← hab]; field_simp [RingOfIntegers.coe_ne_zero_iff.mpr hb0]
      simp only [y, map_mul, hba]; ring
    have hy_star : star y = -y := by
      apply RingOfIntegers.coe_injective
      change ((star y : 𝓞 L) : L) = -((y : 𝓞 L) : L)
      rw [coe_star_ringOfIntegers, hy_coe, star_mul', star_sub, star_star]
      have hbb : star (((star b * b : 𝓞 L) : L)) = ((star b * b : 𝓞 L) : L) := by
        simp [mul_comm]
      rw [hbb]; ring
    have hy_ne : y - star y ≠ 0 := by
      rw [hy_star, sub_neg_eq_add]
      intro h0
      have h2y : ((2 : L) * (y : L)) = 0 := by
        have := congrArg (algebraMap (𝓞 L) L) h0
        simpa [two_mul] using this
      have hy0 : (y : L) = 0 := (mul_eq_zero.mp h2y).resolve_left two_ne_zero
      rw [hy_coe] at hy0
      have hbb0 : ((star b * b : 𝓞 L) : L) ≠ 0 := by
        rw [RingOfIntegers.coe_ne_zero_iff]
        exact mul_ne_zero (star_ne_zero.mpr hb0) hb0
      exact hx (sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left hbb0)).symm
    exact ⟨multiplicity P (Ideal.span {y - star y}), y, hy_ne, rfl⟩
  set k := Nat.find hex
  obtain ⟨θ, hθ_ne, hθ_mult⟩ := Nat.find_spec hex
  change multiplicity P (Ideal.span {θ - star θ}) = k at hθ_mult
  have hk_min : ∀ z : 𝓞 L, z - star z ≠ 0 → k ≤ multiplicity P (Ideal.span {z - star z}) :=
    fun z hz ↦ Nat.find_min' hex ⟨z, hz, rfl⟩
  -- Step 2: `differentIdeal (𝓞 F) (𝓞 L) ∣ Ideal.span {θ - star θ}`, so `d ≤ k`.
  have hθ_mem_diff : θ - star θ ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have hcoe : ((θ - star θ : 𝓞 L) : L) ∈
        IsLocalization.coeSubmodule L (differentIdeal (𝓞 F) (𝓞 L)) := by
      rw [coeSubmodule_differentIdeal (𝓞 F) F, Submodule.mem_div_iff_forall_mul_mem]
      intro x hx
      have hint := New.isIntegral_sub_star_mul_of_mem_traceDual θ hx
      exact Submodule.mem_one.mpr ⟨⟨((θ - star θ : 𝓞 L) : L) * x, hint⟩, rfl⟩
    obtain ⟨j, hj_mem, hj_eq⟩ := (IsLocalization.mem_coeSubmodule L _).mp hcoe
    rwa [RingOfIntegers.coe_injective hj_eq] at hj_mem
  have hd_le_k : multiplicity P (differentIdeal (𝓞 F) (𝓞 L)) ≤ k := by
    rw [← hθ_mult]
    have hfin : FiniteMultiplicity P (Ideal.span {θ - star θ}) :=
      FiniteMultiplicity.of_prime_left hP_Prime (by
        rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hθ_ne)
    exact hfin.le_multiplicity_of_pow_dvd
      ((pow_multiplicity_dvd P (differentIdeal (𝓞 F) (𝓞 L))).trans
        (Ideal.dvd_span_singleton.mpr hθ_mem_diff))
  -- Step 3: `P` is the unique prime of `𝓞 L` lying over `p` (since `e(P/p) = 2 = [L : F]`).
  have hrank : Module.finrank (𝓞 F) (𝓞 L) = 2 := by
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, Algebra.IsQuadraticExtension.finrank_eq_two]
  have huniq_over : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver p → Q = P := by
    intro Q hQp hQo
    by_contra hQP
    let _ : Fintype (p.primesOver (𝓞 L)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) p).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 L) p
    rw [hrank] at hsum
    have hne_sub : (⟨P, hP_prime, hP_over⟩ : p.primesOver (𝓞 L)) ≠ ⟨Q, hQp, hQo⟩ :=
      fun h ↦ hQP (congrArg Subtype.val h).symm
    have h2 : P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) +
        Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F) ≤ 2 := by
      rw [← hsum]
      calc _ = ∑ R ∈ ({⟨P, hP_prime, hP_over⟩, ⟨Q, hQp, hQo⟩} : Finset (p.primesOver (𝓞 L))),
            R.1.ramificationIdx (𝓞 F) * R.1.inertiaDeg (𝓞 F) := (Finset.sum_pair hne_sub).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hPf : 1 ≤ P.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos P (𝓞 F)
    have hQpos : 1 ≤ Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F) :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Ideal.ramificationIdx_pos (𝓞 F) Q).ne'
        (Ideal.inertiaDeg_pos Q (𝓞 F)).ne')
    nlinarith
  -- Step 4: Choose `s ∈ 𝓞 F \ p` clearing denominators of `(θ - star θ)⁻¹` away from `P`.
  let I₀ : Ideal (𝓞 F) := Ideal.relNorm (𝓞 F) (Ideal.span {θ - star θ})
  have hI₀_ne : I₀ ≠ ⊥ := by
    intro h0
    exact hθ_ne (Ideal.span_singleton_eq_bot.mp (Ideal.relNorm_eq_bot_iff.mp h0))
  obtain ⟨J₀, hJ₀_cop, hJ₀_eq⟩ := Ideal.eq_prime_pow_mul_coprime hI₀_ne p
  have hnotle : ¬ (J₀ ≤ p) := by
    intro hle
    have htop : p ⊔ J₀ = p := sup_eq_left.mpr hle
    exact hp_isPrime.ne_top (htop ▸ hJ₀_cop)
  obtain ⟨s, hsJ₀, hs_not_p⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  have hs_ne : s ≠ 0 := fun h0 ↦ hs_not_p (h0 ▸ p.zero_mem)
  -- Step 5: Show `x := s / (θ - star θ)` lies in `traceDual (𝓞 F) F 1 = D⁻¹`.
  let x : L := algebraMap (𝓞 F) L s / algebraMap (𝓞 L) L (θ - star θ)
  have hθ_coe_ne : (algebraMap (𝓞 L) L (θ - star θ)) ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr hθ_ne
  have hx_star : star x = -x := by
    have hs_star : star (algebraMap (𝓞 F) L s) = algebraMap (𝓞 F) L s :=
      New.mem_maximalRealSubfield_iff_star_eq.mp s.val.property
    have hθ_star : star (algebraMap (𝓞 L) L (θ - star θ)) = -(algebraMap (𝓞 L) L (θ - star θ)) := by
      simp
    simp only [x, star_div₀, hs_star, hθ_star, div_neg]
  have hx_dual : x ∈ FractionalIdeal.dual (𝓞 F) F (1 : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    intro y hy
    rw [FractionalIdeal.mem_one_iff] at hy
    obtain ⟨z, rfl⟩ := hy
    -- `Tr_{L/F}(x * z) = x * (z - star z)`.
    have htr_coe : (Algebra.trace F L (x * algebraMap (𝓞 L) L z) : L) =
        x * algebraMap (𝓞 L) L (z - star z) := by
      rw [New.trace_maximalRealSubfield_eq_add_star, star_mul', hx_star, map_sub]
      simp only [coe_star_ringOfIntegers]
      ring
    -- Show `Ideal.span {θ - star θ} ∣ Ideal.span {algebraMap (𝓞 F) (𝓞 L) s * (z - star z)}`.
    have h_dvd_int : Ideal.span {θ - star θ} ∣
        Ideal.span {algebraMap (𝓞 F) (𝓞 L) s * (z - star z)} := by
      by_cases hz : z - star z = 0
      · simp [hz]
      have hsz_ne : algebraMap (𝓞 F) (𝓞 L) s * (z - star z) ≠ 0 :=
        mul_ne_zero (by simpa using hs_ne) hz
      have hθ_span_ne : Ideal.span {θ - star θ} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hθ_ne
      have hsz_span_ne : Ideal.span {algebraMap (𝓞 F) (𝓞 L) s * (z - star z)} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hsz_ne
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (by rwa [Ideal.zero_eq_bot]) (by rwa [Ideal.zero_eq_bot]), Multiset.le_iff_count]
      intro Q
      by_cases hQ_mem : Q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {θ - star θ})
      · have hQ_Prime : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ_mem
        have hQ0 : Q ≠ ⊥ := hQ_Prime.ne_zero
        have hQ_isPrime : Q.IsPrime := Ideal.isPrime_of_prime hQ_Prime
        let vQ : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨Q, hQ_isPrime, hQ0⟩
        rw [vQ.count_normalizedFactors_eq_multiplicity hθ_span_ne,
            vQ.count_normalizedFactors_eq_multiplicity hsz_span_ne,
            ← Ideal.span_singleton_mul_span_singleton,
            multiplicity_mul hQ_Prime (FiniteMultiplicity.of_prime_left hQ_Prime
              (by rw [Ideal.span_singleton_mul_span_singleton, Ideal.zero_eq_bot]; exact hsz_span_ne))]
        by_cases hQP : Q = P
        · subst hQP
          rw [hθ_mult]
          exact (hk_min z hz).trans (Nat.le_add_left _ _)
        · have hQ_not_over : ¬ Q.LiesOver p := fun hQo ↦ hQP (huniq_over Q hQ_isPrime hQo)
          have hQ_not_p : ¬ Q ∣ p.map (algebraMap (𝓞 F) (𝓞 L)) := by
            intro hdvd
            apply hQ_not_over
            have hle : p ≤ Q.under (𝓞 F) := Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)
            exact ⟨hp_isMax.eq_of_le (Ideal.IsPrime.under (𝓞 F) Q).ne_top hle⟩
          have hI₀_map : I₀.map (algebraMap (𝓞 F) (𝓞 L)) = Ideal.span {θ - star θ} ^ 2 := by
            rw [map_relNorm_eq_mul_starIdeal _ hθ_span_ne, starIdeal_span_singleton]
            have hneg : star (θ - star θ) = -(θ - star θ) := by simp
            rw [hneg, Ideal.span_singleton_neg, sq]
          have hJ₀_dvd_s : J₀.map (algebraMap (𝓞 F) (𝓞 L)) ∣
              Ideal.span {algebraMap (𝓞 F) (𝓞 L) s} := by
            rw [← Set.image_singleton, ← Ideal.map_span]
            exact Ideal.dvd_iff_le.mpr
              (Ideal.map_mono (Ideal.dvd_iff_le.mp (Ideal.dvd_span_singleton.mpr hsJ₀)))
          have hI₀_mult : multiplicity Q (I₀.map (algebraMap (𝓞 F) (𝓞 L))) =
              multiplicity Q (J₀.map (algebraMap (𝓞 F) (𝓞 L))) := by
            have hI₀_map_ne : I₀.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
              (Ideal.map_eq_bot_iff_of_injective
                (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).not.mpr hI₀_ne
            rw [hJ₀_eq, Ideal.map_mul, Ideal.map_pow,
              multiplicity_mul hQ_Prime (FiniteMultiplicity.of_prime_left hQ_Prime
                (by rw [← Ideal.map_pow, ← Ideal.map_mul, ← hJ₀_eq]; rwa [Ideal.zero_eq_bot])),
              multiplicity_pow hQ_Prime, multiplicity_eq_zero_of_not_dvd hQ_not_p,
              mul_zero, zero_add]
          have h2 : 2 * multiplicity Q (Ideal.span {θ - star θ}) ≤
              multiplicity Q (Ideal.span {algebraMap (𝓞 F) (𝓞 L) s}) := by
            rw [← multiplicity_pow hQ_Prime, ← hI₀_map, hI₀_mult]
            have hfin_s : FiniteMultiplicity Q (Ideal.span {algebraMap (𝓞 F) (𝓞 L) s}) :=
              FiniteMultiplicity.of_prime_left hQ_Prime (by
                rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; simpa using hs_ne)
            exact hfin_s.le_multiplicity_of_pow_dvd
              ((pow_multiplicity_dvd Q _).trans hJ₀_dvd_s)
          dsimp only [vQ]
          omega
      · rw [Multiset.count_eq_zero_of_notMem hQ_mem]
        exact Nat.zero_le _
    obtain ⟨w, hw⟩ : θ - star θ ∣ algebraMap (𝓞 F) (𝓞 L) s * (z - star z) :=
      Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp h_dvd_int
    have hw_eq : (Algebra.trace F L (x * algebraMap (𝓞 L) L z) : L) = algebraMap (𝓞 L) L w := by
      rw [htr_coe]
      dsimp only [x]
      rw [div_mul_eq_mul_div, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, ← map_mul, hw,
        map_mul, mul_div_cancel_left₀ _ hθ_coe_ne]
    have htr_int : IsIntegral ℤ (Algebra.trace F L (x * algebraMap (𝓞 L) L z)) := by
      have hw_int : IsIntegral ℤ (algebraMap (𝓞 L) L w) := w.isIntegral_coe
      rw [← hw_eq] at hw_int
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L)).mp hw_int
    rw [Algebra.traceForm_apply]
    exact ⟨⟨_, htr_int⟩, rfl⟩
  -- Step 6: `x ∈ D⁻¹` implies `(θ - star θ) ∣ (s) * D`, hence `k ≤ d`.
  have hx_mul_le : FractionalIdeal.spanSingleton (𝓞 L)⁰ x *
      (differentIdeal (𝓞 F) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) ≤ 1 := by
    rw [coeIdeal_differentIdeal (𝓞 F) F L (𝓞 L), mul_comm]
    have hle : FractionalIdeal.spanSingleton (𝓞 L)⁰ x ≤
        FractionalIdeal.dual (𝓞 F) F (1 : FractionalIdeal (𝓞 L)⁰ L) := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem]
      exact hx_dual
    calc (FractionalIdeal.dual (𝓞 F) F (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ *
          FractionalIdeal.spanSingleton (𝓞 L)⁰ x
        ≤ (FractionalIdeal.dual (𝓞 F) F (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ *
            FractionalIdeal.dual (𝓞 F) F (1 : FractionalIdeal (𝓞 L)⁰ L) := by gcongr
      _ = 1 := inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero (𝓞 F) F one_ne_zero)
  have hsd_dvd : Ideal.span {θ - star θ} ∣
      Ideal.span {algebraMap (𝓞 F) (𝓞 L) s} * differentIdeal (𝓞 F) (𝓞 L) := by
    rw [Ideal.dvd_iff_le, ← FractionalIdeal.coeIdeal_le_coeIdeal (K := L),
      FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.coeIdeal_span_singleton]
    have h1 : FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L (θ - star θ)) *
        (FractionalIdeal.spanSingleton (𝓞 L)⁰ x *
          (differentIdeal (𝓞 F) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)) ≤
        FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 L) L (θ - star θ)) * 1 := by gcongr
    rw [mul_one, ← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰),
      show algebraMap (𝓞 L) L (θ - star θ) * x = algebraMap (𝓞 F) L s by
        dsimp only [x]; exact mul_div_cancel₀ _ hθ_coe_ne] at h1
    simpa [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L] using h1
  have hs_not_P : algebraMap (𝓞 F) (𝓞 L) s ∉ P := fun hmem ↦ hs_not_p hmem
  have hs_mult0 : multiplicity P (Ideal.span {algebraMap (𝓞 F) (𝓞 L) s}) = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun hdvd ↦ hs_not_P (Ideal.dvd_span_singleton.mp hdvd))
  have hk_le_d : k ≤ multiplicity P (differentIdeal (𝓞 F) (𝓞 L)) := by
    rw [← hθ_mult]
    have hne : Ideal.span {algebraMap (𝓞 F) (𝓞 L) s} * differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ :=
      mul_ne_zero (by rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; simpa using hs_ne)
        differentIdeal_ne_bot
    have hfin_sd : FiniteMultiplicity P
        (Ideal.span {algebraMap (𝓞 F) (𝓞 L) s} * differentIdeal (𝓞 F) (𝓞 L)) :=
      FiniteMultiplicity.of_prime_left hP_Prime (by rw [Ideal.zero_eq_bot]; exact hne)
    have hle := hfin_sd.le_multiplicity_of_pow_dvd
      ((pow_multiplicity_dvd P (Ideal.span {θ - star θ})).trans hsd_dvd)
    rw [multiplicity_mul hP_Prime hfin_sd, hs_mult0, zero_add] at hle
    exact hle
  exact ⟨θ, hθ_ne, hθ_mult.trans (le_antisymm hk_le_d hd_le_k)⟩

/-- **Different descent:** For every nonzero purely imaginary element `ξ₀ ∈ Lˣ`
(`star ξ₀ = -ξ₀`), there exists a unique invertible fractional ideal `𝔪₀` of `F = maximalRealSubfield L`
such that `𝔪₀ · 𝓞 L = (ξ₀) · 𝔇_{L/F}`. -/
theorem exists_purelyImaginary_different_descent {ξ₀ : L} (hξ₀_ne : ξ₀ ≠ 0)
    (hξ₀_star : star ξ₀ = -ξ₀) :
    ∃! 𝔪₀ : (FractionalIdeal (𝓞 (RealSubfield L))⁰ (RealSubfield L))ˣ,
      extendIdeal L 𝔪₀ =
        toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ₀ hξ₀_ne) *
          FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 (RealSubfield L)) (𝓞 L), by
            rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
            exact differentIdeal_ne_bot⟩ := by
  let F := RealSubfield L
  have hD_mem : differentIdeal (𝓞 F) (𝓞 L) ∈ (Ideal (𝓞 L))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
    exact differentIdeal_ne_bot
  refine existsUnique_of_exists_of_unique ?_ fun m₁ m₂ h₁ h₂ ↦ extendIdeal_injective (h₁.trans h₂.symm)
  obtain ⟨a₀, d₀, hd₀, ha₀d₀⟩ := IsFractionRing.div_surjective (A := 𝓞 L) ξ₀
  have hd₀_ne : d₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd₀
  let bL : 𝓞 L := d₀ * star d₀
  have hbL_star : star bL = bL := by simp [bL, mul_comm]
  have hbL_memF : (bL : L) ∈ maximalRealSubfield L :=
    New.mem_maximalRealSubfield_iff_star_eq.mpr
      (by simpa [coe_star_ringOfIntegers] using congrArg (algebraMap (𝓞 L) L) hbL_star)
  have hb_int : IsIntegral ℤ (⟨(bL : L), hbL_memF⟩ : F) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L)).mp bL.isIntegral_coe
  let b : 𝓞 F := ⟨⟨(bL : L), hbL_memF⟩, hb_int⟩
  have hb_coe : algebraMap (𝓞 F) (𝓞 L) b = bL := RingOfIntegers.coe_injective rfl
  have hb_ne : b ≠ 0 := by
    intro h0
    have : bL = 0 := by rw [← hb_coe, h0, map_zero]
    exact mul_ne_zero hd₀_ne (star_ne_zero.mpr hd₀_ne) this
  let a : 𝓞 L := star d₀ * a₀
  have hab_eq : (a : L) = algebraMap (𝓞 F) L b * ξ₀ := by
    have h1 : (a₀ : L) = (d₀ : L) * ξ₀ := by
      rw [← ha₀d₀]; field_simp [RingOfIntegers.coe_ne_zero_iff.mpr hd₀_ne]
    simp only [a, map_mul, h1, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, hb_coe, bL]
    ring
  have ha_ne : a ≠ 0 := by
    intro h0
    have h1 : algebraMap (𝓞 F) L b * ξ₀ = 0 := by rw [← hab_eq, h0]; simp
    exact hξ₀_ne ((mul_eq_zero.mp h1).resolve_left (by
      rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, ← ne_eq,
        RingOfIntegers.coe_ne_zero_iff, hb_coe]
      exact mul_ne_zero hd₀_ne (star_ne_zero.mpr hd₀_ne)))
  have ha_star : star a = -a := by
    apply RingOfIntegers.coe_injective
    change ((star a : 𝓞 L) : L) = -((a : 𝓞 L) : L)
    have hb_star : star (algebraMap (𝓞 F) L b) = algebraMap (𝓞 F) L b :=
      New.mem_maximalRealSubfield_iff_star_eq.mp b.val.property
    rw [coe_star_ringOfIntegers, hab_eq, star_mul', hξ₀_star, hb_star]
    ring
  let J : Ideal (𝓞 L) := Ideal.span {a} * differentIdeal (𝓞 F) (𝓞 L)
  have hJ0 : J ≠ ⊥ := mul_ne_zero
    (by rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact ha_ne)
    differentIdeal_ne_bot
  have hD_star : starIdeal (differentIdeal (𝓞 F) (𝓞 L)) = differentIdeal (𝓞 F) (𝓞 L) := by
    have htower := differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 L)
    have hF_star : starIdeal ((differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 L))) =
        (differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 L)) := by
      rw [starIdeal, Ideal.map_map]
      congr 1; ext x
      change star ((x : F) : L) = ((x : F) : L)
      exact New.mem_maximalRealSubfield_iff_star_eq.mp x.val.property
    have h1 : starIdeal (differentIdeal (𝓞 F) (𝓞 L)) *
        (differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 L)) =
        differentIdeal (𝓞 F) (𝓞 L) * (differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 L)) := by
      conv_lhs => rw [← hF_star, ← starIdeal_mul, ← htower, starIdeal_differentIdeal_rat, htower]
    have hF_ne : (differentIdeal ℤ (𝓞 F)).map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).not.mpr differentIdeal_ne_bot
    exact mul_right_cancel₀ (by rw [Ideal.zero_eq_bot]; exact hF_ne) h1
  have hJ_star : starIdeal J = J := by
    rw [starIdeal_mul, starIdeal_span_singleton, ha_star, Ideal.span_singleton_neg, hD_star]
  have hJ_even : ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 2 →
      Even (multiplicity P J) := by
    intro P hPp hP0 hPe
    have hP_Prime : Prime P := Ideal.prime_of_isPrime hP0 hPp
    rw [multiplicity_mul hP_Prime (FiniteMultiplicity.of_prime_left hP_Prime
      (by rwa [Ideal.zero_eq_bot]))]
    obtain ⟨θ, hθ_ne, hθ_eq⟩ := exists_sub_star_multiplicity_eq_differentIdeal hPp hP0 hPe
    rw [← hθ_eq]
    let tL : L := (a : L) / ((θ - star θ : 𝓞 L) : L)
    have ht_star : star tL = tL := by
      have ha' : star (a : L) = -(a : L) := by rw [← coe_star_ringOfIntegers, ha_star]; simp
      have hθ' : star ((θ - star θ : 𝓞 L) : L) = -((θ - star θ : 𝓞 L) : L) := by simp
      simp only [tL, star_div₀, ha', hθ', neg_div_neg_eq]
    let tF : F := ⟨tL, New.mem_maximalRealSubfield_iff_star_eq.mpr ht_star⟩
    obtain ⟨c₂, c₁, hc₁, hc₁₂⟩ := IsFractionRing.div_surjective (A := 𝓞 F) tF
    have hc₁_ne : c₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc₁
    have hc_eq : algebraMap (𝓞 F) (𝓞 L) c₁ * a = algebraMap (𝓞 F) (𝓞 L) c₂ * (θ - star θ) := by
      apply RingOfIntegers.coe_injective
      have h1 : (c₂ : F) = (c₁ : F) * tF := by
        rw [← hc₁₂]; field_simp [RingOfIntegers.coe_ne_zero_iff.mpr hc₁_ne]
      have h2 := congrArg (algebraMap F L) h1
      simp only [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 F) F L] at h2
      have h3 : algebraMap (𝓞 F) L c₁ * (a : L) =
          algebraMap (𝓞 F) L c₂ * ((θ - star θ : 𝓞 L) : L) := by
        have ht : algebraMap F L tF = (a : L) / ((θ - star θ : 𝓞 L) : L) := rfl
        rw [h2, ht, mul_assoc, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr hθ_ne)]
      simpa [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L] using h3
    have hc₂_ne : c₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hc_eq
      exact mul_ne_zero (by simpa using hc₁_ne) ha_ne hc_eq
    have heven_F (c : 𝓞 F) (hc : c ≠ 0) :
        Even (multiplicity P (Ideal.span {algebraMap (𝓞 F) (𝓞 L) c})) := by
      set p : Ideal (𝓞 F) := P.under (𝓞 F)
      have hp0 : p ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
      have hp_isPrime : p.IsPrime := Ideal.IsPrime.under (𝓞 F) P
      have : p.IsMaximal := hp_isPrime.isMaximal hp0
      have hP_over : P.LiesOver p := ⟨rfl⟩
      have hpmap_ne : p.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ :=
        (Ideal.map_eq_bot_iff_of_injective
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))).not.mpr hp0
      have hc_span_ne : Ideal.span {c} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hc
      obtain ⟨K, hK_cop, hK_eq⟩ := Ideal.eq_prime_pow_mul_coprime hc_span_ne p
      have hK_not_P : ¬ P ∣ K.map (algebraMap (𝓞 F) (𝓞 L)) := by
        intro hdvd
        have hle : K ≤ p := Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)
        exact hp_isPrime.ne_top ((sup_eq_left.mpr hle) ▸ hK_cop)
      have hmap_span : Ideal.span {algebraMap (𝓞 F) (𝓞 L) c} =
          (p.map (algebraMap (𝓞 F) (𝓞 L))) ^
              (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c})).count p *
            K.map (algebraMap (𝓞 F) (𝓞 L)) := by
        conv_lhs => rw [← Set.image_singleton, ← Ideal.map_span, hK_eq, Ideal.map_mul, Ideal.map_pow]
      rw [hmap_span,
        multiplicity_mul hP_Prime (FiniteMultiplicity.of_prime_left hP_Prime
          (by rw [← hmap_span, Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
              simpa using hc)),
        multiplicity_pow hP_Prime,
        ← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p P hpmap_ne, hPe,
        multiplicity_eq_zero_of_not_dvd hK_not_P, add_zero]
      exact ⟨_, by ring⟩
    have hmult_eq : multiplicity P (Ideal.span {algebraMap (𝓞 F) (𝓞 L) c₁}) +
        multiplicity P (Ideal.span {a}) =
        multiplicity P (Ideal.span {algebraMap (𝓞 F) (𝓞 L) c₂}) +
        multiplicity P (Ideal.span {θ - star θ}) := by
      have hspan : Ideal.span {algebraMap (𝓞 F) (𝓞 L) c₁} * Ideal.span {a} =
          Ideal.span {algebraMap (𝓞 F) (𝓞 L) c₂} * Ideal.span {θ - star θ} := by
        rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hc_eq]
      have hne1 : Ideal.span {algebraMap (𝓞 F) (𝓞 L) c₁} * Ideal.span {a} ≠ ⊥ :=
        mul_ne_zero (by rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; simpa using hc₁_ne)
          (by rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact ha_ne)
      have hne2 : Ideal.span {algebraMap (𝓞 F) (𝓞 L) c₂} * Ideal.span {θ - star θ} ≠ ⊥ := by
        rwa [← hspan]
      rw [← multiplicity_mul hP_Prime (FiniteMultiplicity.of_prime_left hP_Prime
            (by rw [Ideal.zero_eq_bot]; exact hne1)),
          ← multiplicity_mul hP_Prime (FiniteMultiplicity.of_prime_left hP_Prime
            (by rw [Ideal.zero_eq_bot]; exact hne2)), hspan]
    obtain ⟨m₁, hm₁⟩ := heven_F c₁ hc₁_ne
    obtain ⟨m₂, hm₂⟩ := heven_F c₂ hc₂_ne
    rw [Nat.even_iff] at *
    omega
  obtain ⟨A, hA⟩ := exists_map_eq_of_starIdeal_eq hJ0 hJ_star hJ_even
  have hA0 : A ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.map_bot] at hA
    exact hJ0 hA.symm
  have hA_mem : A ∈ (Ideal (𝓞 F))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact hA0
  let bu : Fˣ := Units.mk0 (b : F) (RingOfIntegers.coe_ne_zero_iff.mpr hb_ne)
  refine ⟨FractionalIdeal.mk0 F ⟨A, hA_mem⟩ * (toPrincipalIdeal (𝓞 F) F bu)⁻¹, ?_⟩
  rw [map_mul, map_inv, extendIdeal_mk0, extendIdeal_toPrincipalIdeal]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0,
    coe_toPrincipalIdeal, Units.coe_map, Units.val_mk0, hA, J,
    FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.spanSingleton_inv]
  change FractionalIdeal.spanSingleton (𝓞 L)⁰ (a : L) *
      (differentIdeal (𝓞 F) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) *
      FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 F) L b)⁻¹ = _
  rw [hab_eq, map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰)]
  have hcancel : FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 F) L b) *
      FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 F) L b)⁻¹ = 1 := by
    rw [← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰),
      mul_inv_cancel₀ (by
        rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
          RingOfIntegers.coe_ne_zero_iff, hb_coe]
        exact mul_ne_zero hd₀_ne (star_ne_zero.mpr hd₀_ne)),
      map_one]
  calc FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 F) L b) *
          FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ₀ *
          (differentIdeal (𝓞 F) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) *
          FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 F) L b)⁻¹
      = (FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 F) L b) *
          FractionalIdeal.spanSingleton (𝓞 L)⁰ (algebraMap (𝓞 F) L b)⁻¹) *
          (FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ₀ *
          (differentIdeal (𝓞 F) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L)) := by ring
    _ = FractionalIdeal.spanSingleton (𝓞 L)⁰ ξ₀ *
          (differentIdeal (𝓞 F) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) := by rw [hcancel, one_mul]

/-- The unique fractional ideal `𝔪₀` of `F = RealSubfield L` with `𝔪₀ · 𝓞 L = (ξ₀) · 𝔇_{L/F}`. -/
def diffDescentIdeal {ξ₀ : L} (hξ₀_ne : ξ₀ ≠ 0) (hξ₀_star : star ξ₀ = -ξ₀) :
    (FractionalIdeal (𝓞 (RealSubfield L))⁰ (RealSubfield L))ˣ :=
  (exists_purelyImaginary_different_descent hξ₀_ne hξ₀_star).choose

lemma extendIdeal_diffDescentIdeal {ξ₀ : L} (hξ₀_ne : ξ₀ ≠ 0) (hξ₀_star : star ξ₀ = -ξ₀) :
    extendIdeal L (diffDescentIdeal hξ₀_ne hξ₀_star) =
      toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ₀ hξ₀_ne) *
        FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 (RealSubfield L)) (𝓞 L), by
          rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
          exact differentIdeal_ne_bot⟩ :=
  (exists_purelyImaginary_different_descent hξ₀_ne hξ₀_star).choose_spec.1

/-! ### Real embeddings, sign witnesses, and the canonical obstruction class `κ(L, T)` -/

/-- For a real element `t ∈ RealSubfield L` and an infinite place `w` of `L`, `T.Φ w t` is real and
equals `embedding_of_isReal _ t` at the place `equivInfinitePlace L w` of `RealSubfield L`. -/
lemma cmType_apply_realSubfield (T : CMTypeDatum L) (w : InfinitePlace L) (t : RealSubfield L) :
    T.Φ w (t : L) =
      (InfinitePlace.embedding_of_isReal
        (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w)) t : ℂ) := by
  let F := RealSubfield L
  let φ : F →+* ℂ := (T.Φ w).comp (algebraMap F L)
  have hbelow : IsCMField.equivInfinitePlace L w = InfinitePlace.mk φ := by
    change w.comap (algebraMap F L) = InfinitePlace.mk ((T.Φ w).comp (algebraMap F L))
    rw [← InfinitePlace.comap_mk, T.mk_Φ w]
  have hemb : (IsCMField.equivInfinitePlace L w).embedding = φ := by
    rw [hbelow, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)]
  change φ t = _
  rw [← hemb, ← InfinitePlace.embedding_of_isReal_apply]

lemma im_cmType_mul_realSubfield (T : CMTypeDatum L) (w : InfinitePlace L)
    (t : RealSubfield L) (ξ : L) :
    (T.Φ w ((t : L) * ξ)).im =
      InfinitePlace.embedding_of_isReal
        (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w)) t * (T.Φ w ξ).im := by
  rw [map_mul, cmType_apply_realSubfield T w t, Complex.im_ofReal_mul]

/-- Every CM field `L` contains a nonzero purely imaginary element. -/
lemma exists_purelyImaginary_ne_zero (L : Type*) [Field L] [NumberField L] [IsCMField L] :
    ∃ ξ₀ : L, ξ₀ ≠ 0 ∧ star ξ₀ = -ξ₀ := by
  have hne : NumberField.IsCMField.complexConj L ≠ 1 :=
    NumberField.IsCMField.complexConj_ne_one L
  obtain ⟨x, hx⟩ : ∃ x : L, star x ≠ x := by
    by_contra h
    push Not at h
    exact hne (AlgEquiv.ext h)
  exact ⟨x - star x, sub_ne_zero.mpr hx.symm, by simp⟩

/-- For any nonzero purely imaginary `ξ₀ ∈ L` and CM type `T`, there exists a unit `a ∈ Fˣ`
with `0 < Im(T.Φ w (a * ξ₀))` at every infinite place `w` of `L`. -/
lemma exists_signWitness (T : CMTypeDatum L) {ξ₀ : L} (hξ₀_ne : ξ₀ ≠ 0)
    (hξ₀_star : star ξ₀ = -ξ₀) :
    ∃ a : (RealSubfield L)ˣ, ∀ w : InfinitePlace L, 0 < (T.Φ w ((a : L) * ξ₀)).im := by
  let F := RealSubfield L
  let e : InfinitePlace L ≃ {v : InfinitePlace F // v.IsReal} :=
    (IsCMField.equivInfinitePlace L).trans (Equiv.subtypeUnivEquiv IsTotallyReal.isReal).symm
  let s : {v : InfinitePlace F // v.IsReal} → ℝ := fun v ↦ (T.Φ (e.symm v) ξ₀).im
  have hs : ∀ v, s v ≠ 0 := fun v ↦ by
    intro him0
    have hre0 : (T.Φ (e.symm v) ξ₀).re = 0 := by
      have h1 : star (T.Φ (e.symm v) ξ₀) = -(T.Φ (e.symm v) ξ₀) := by
        rw [← T.map_star, hξ₀_star, map_neg]
      have h2 := congrArg Complex.re h1
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
      linarith
    have hz : T.Φ (e.symm v) ξ₀ = 0 := Complex.ext hre0 him0
    exact hξ₀_ne ((T.Φ (e.symm v)).injective (hz.trans (map_zero _).symm))
  obtain ⟨a₀, ha₀_ne, ha₀_pos⟩ := NumberField.exists_ne_zero_forall_isReal_pos s hs
  refine ⟨Units.mk0 a₀ ha₀_ne, fun w ↦ ?_⟩
  rw [im_cmType_mul_realSubfield T w (Units.mk0 a₀ ha₀_ne) ξ₀]
  have h := ha₀_pos (e w)
  have hew : e.symm (e w) = w := e.symm_apply_apply w
  change 0 < (T.Φ (e.symm (e w)) ξ₀).im *
    InfinitePlace.embedding_of_isReal (e w).2 a₀ at h
  rw [hew, mul_comm] at h
  exact h

/-- Candidate polarization obstruction class in `Cl⁺(F)` computed from a choice of purely imaginary
`ξ₀ ∈ Lˣ` and sign witness `a ∈ Fˣ`. -/
def polarizationObstructionOf {ξ₀ : L} (hξ₀_ne : ξ₀ ≠ 0)
    (hξ₀_star : star ξ₀ = -ξ₀) (a : (RealSubfield L)ˣ) :
    NarrowClassGroup (RealSubfield L) :=
  NarrowClassGroup.mkPrincipal a *
    NarrowClassGroup.mk (diffDescentIdeal hξ₀_ne hξ₀_star) *
    NarrowClassGroup.mk0 ⟨differentIdeal ℤ (𝓞 (RealSubfield L)), by
      rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
      exact differentIdeal_ne_bot⟩

/-- `polarizationObstructionOf` is independent of the choice of purely
imaginary `ξ₀` and sign witness `a`. -/
lemma polarizationObstructionOf_eq (T : CMTypeDatum L)
    {ξ₀ ξ₁ : L} (hξ₀_ne : ξ₀ ≠ 0) (hξ₀_star : star ξ₀ = -ξ₀)
    (hξ₁_ne : ξ₁ ≠ 0) (hξ₁_star : star ξ₁ = -ξ₁)
    {a₀ a₁ : (RealSubfield L)ˣ}
    (ha₀ : ∀ w, 0 < (T.Φ w ((a₀ : L) * ξ₀)).im)
    (ha₁ : ∀ w, 0 < (T.Φ w ((a₁ : L) * ξ₁)).im) :
    polarizationObstructionOf hξ₀_ne hξ₀_star a₀ =
      polarizationObstructionOf hξ₁_ne hξ₁_star a₁ := by
  let F := RealSubfield L
  have ht_star : star (ξ₁ / ξ₀) = ξ₁ / ξ₀ := by
    rw [star_div₀, hξ₁_star, hξ₀_star, neg_div_neg_eq]
  let tF : F := ⟨ξ₁ / ξ₀, New.mem_maximalRealSubfield_iff_star_eq.mpr ht_star⟩
  have htF_ne : tF ≠ 0 := by
    intro h0
    have : ξ₁ / ξ₀ = 0 := congrArg Subtype.val h0
    exact hξ₁_ne ((div_eq_zero_iff.mp this).resolve_right hξ₀_ne)
  let t : Fˣ := Units.mk0 tF htF_ne
  have hξ₁_eq : ξ₁ = (t : L) * ξ₀ := by
    change ξ₁ = (ξ₁ / ξ₀) * ξ₀
    exact (div_mul_cancel₀ ξ₁ hξ₀_ne).symm
  have hm_eq : diffDescentIdeal hξ₁_ne hξ₁_star =
      toPrincipalIdeal (𝓞 F) F t * diffDescentIdeal hξ₀_ne hξ₀_star := by
    apply extendIdeal_injective
    rw [map_mul, extendIdeal_diffDescentIdeal, extendIdeal_diffDescentIdeal,
      extendIdeal_toPrincipalIdeal, ← mul_assoc]
    congr 1
    apply Units.ext
    rw [Units.val_mul, coe_toPrincipalIdeal, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
      ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰)]
    exact congrArg (FractionalIdeal.spanSingleton (𝓞 L)⁰) hξ₁_eq
  have hpos : NumberField.IsTotallyPositive (((a₁ * t * a₀⁻¹ : Fˣ) : F)) := by
    rw [NumberField.isTotallyPositive_iff]
    intro v hv
    let w : InfinitePlace L := (IsCMField.equivInfinitePlace L).symm v
    have hvw : IsCMField.equivInfinitePlace L w = v :=
      (IsCMField.equivInfinitePlace L).apply_symm_apply v
    have h0 := ha₀ w
    have h1 := ha₁ w
    rw [im_cmType_mul_realSubfield T w a₀ ξ₀] at h0
    have h1_mul : (a₁ : L) * ((t : L) * ξ₀) = ((((a₁ : F) * (t : F)) : F) : L) * ξ₀ := by
      rw [Subring.coe_mul, mul_assoc]
    rw [hξ₁_eq, h1_mul, im_cmType_mul_realSubfield T w ((a₁ : F) * (t : F)) ξ₀] at h1
    have hmul : 0 < (InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w))
          ((a₁ : F) * (t : F)) * (T.Φ w ξ₀).im) /
        (InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w))
          (a₀ : F) * (T.Φ w ξ₀).im) := div_pos h1 h0
    have him_ne : (T.Φ w ξ₀).im ≠ 0 := fun him0 ↦ by simp [him0] at h0
    rw [mul_div_mul_right _ _ him_ne] at hmul
    have hemb : InfinitePlace.embedding_of_isReal hv (((a₁ * t * a₀⁻¹ : Fˣ) : F)) =
        InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w)) ((a₁ : F) * (t : F)) /
        InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w)) (a₀ : F) := by
      clear_value w
      subst hvw
      simp [map_mul, div_eq_mul_inv]
    rw [hemb]
    exact hmul
  have ha_rel : NarrowClassGroup.mkPrincipal a₁ * NarrowClassGroup.mkPrincipal t =
      NarrowClassGroup.mkPrincipal a₀ := by
    have h1 : NarrowClassGroup.mkPrincipal (a₁ * t * a₀⁻¹) = 1 :=
      NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive hpos
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  unfold polarizationObstructionOf
  rw [hm_eq, map_mul, ← NarrowClassGroup.mkPrincipal_apply]
  calc NarrowClassGroup.mkPrincipal a₀ * NarrowClassGroup.mk (diffDescentIdeal hξ₀_ne hξ₀_star) * _
      = (NarrowClassGroup.mkPrincipal a₁ * NarrowClassGroup.mkPrincipal t) *
          NarrowClassGroup.mk (diffDescentIdeal hξ₀_ne hξ₀_star) * _ := by rw [← ha_rel]
    _ = NarrowClassGroup.mkPrincipal a₁ *
          (NarrowClassGroup.mkPrincipal t *
            NarrowClassGroup.mk (diffDescentIdeal hξ₀_ne hξ₀_star)) * _ := by
        simp only [mul_assoc]

/-- The **canonical polarization obstruction class** `κ(L, T) ∈ Cl⁺(L⁺)`. -/
def polarizationObstruction (L : Type) [Field L] [NumberField L] [IsCMField L]
    (T : CMTypeDatum L) : NarrowClassGroup (RealSubfield L) :=
  let hξ := (exists_purelyImaginary_ne_zero L).choose_spec
  let a := (exists_signWitness T hξ.1 hξ.2).choose
  polarizationObstructionOf hξ.1 hξ.2 a

lemma polarizationObstruction_eq (T : CMTypeDatum L)
    {ξ₀ : L} (hξ₀_ne : ξ₀ ≠ 0) (hξ₀_star : star ξ₀ = -ξ₀)
    {a : (RealSubfield L)ˣ} (ha : ∀ w, 0 < (T.Φ w ((a : L) * ξ₀)).im) :
    polarizationObstruction L T = polarizationObstructionOf hξ₀_ne hξ₀_star a := by
  let hξ := (exists_purelyImaginary_ne_zero L).choose_spec
  let ha' := (exists_signWitness T hξ.1 hξ.2).choose_spec
  exact polarizationObstructionOf_eq T hξ.1 hξ.2 hξ₀_ne hξ₀_star ha' ha

/-- **Polarization existence criterion:** For a fixed fractional ideal `𝔟` of `L` and CM type `T`,
there exists a principal `𝓞 L`-linear polarization `ξ` on `B_T(𝔟)` if and only if
`[N_{L/F}(𝔟)]_+ = κ(L, T)⁻¹` in `Cl⁺(F)`. -/
theorem exists_isPrincipalCMPolarization_iff (T : CMTypeDatum L)
    (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    (∃ ξ : L, IsPrincipalCMPolarization T 𝔟 ξ) ↔
      NarrowClassGroup.mk (relIdealNorm L 𝔟) = (polarizationObstruction L T)⁻¹ := by
  let F := RealSubfield L
  have hDF_mem : differentIdeal ℤ (𝓞 F) ∈ (Ideal (𝓞 F))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  have hDLF_mem : differentIdeal (𝓞 F) (𝓞 L) ∈ (Ideal (𝓞 L))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  have hDL_mem : differentIdeal ℤ (𝓞 L) ∈ (Ideal (𝓞 L))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
  have htower_units : FractionalIdeal.mk0 L ⟨differentIdeal ℤ (𝓞 L), hDL_mem⟩ =
      FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 F) (𝓞 L), hDLF_mem⟩ *
        extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩) := by
    apply Units.ext
    rw [Units.val_mul, extendIdeal_val, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
      FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map,
      ← FractionalIdeal.coeIdeal_mul]
    exact congrArg (fun I : Ideal (𝓞 L) ↦ (I : FractionalIdeal (𝓞 L)⁰ L))
      (differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 L))
  constructor
  · rintro ⟨ξ, hpol⟩
    have hξ_ne : ξ ≠ 0 := hpol.ξ_ne_zero
    have ha1 : ∀ w, 0 < (T.Φ w (((1 : Fˣ) : L) * ξ)).im := by
      intro w; simpa using hpol.im_pos w
    rw [polarizationObstruction_eq T hξ_ne hpol.star_ξ ha1, polarizationObstructionOf,
      map_one, one_mul, eq_inv_iff_mul_eq_one, ← NarrowClassGroup.mk_mk0, ← map_mul, ← map_mul,
      NarrowClassGroup.mk_eq_one_iff]
    have hprod1 : relIdealNorm L 𝔟 * diffDescentIdeal hξ_ne hpol.star_ξ *
        FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩ = 1 := by
      apply extendIdeal_injective
      rw [map_mul, map_mul, map_one, extendIdeal_relIdealNorm, extendIdeal_diffDescentIdeal]
      apply Units.ext
      have h1 : (𝔟 * starFractionalIdealUnits 𝔟 *
          (toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ hξ_ne) *
            FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 F) (𝓞 L), hDLF_mem⟩) *
          extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩)) =
          toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ hξ_ne) * 𝔟 * starFractionalIdealUnits 𝔟 *
            FractionalIdeal.mk0 L ⟨differentIdeal ℤ (𝓞 L), hDL_mem⟩ := by
        rw [htower_units]
        ac_rfl
      rw [h1]
      simpa [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] using hpol.principal
    rw [← mul_assoc, hprod1]
    exact one_mem _
  · intro hκ
    obtain ⟨ξ₀, hξ₀_ne, hξ₀_star⟩ := exists_purelyImaginary_ne_zero L
    obtain ⟨a, ha⟩ := exists_signWitness T hξ₀_ne hξ₀_star
    rw [polarizationObstruction_eq T hξ₀_ne hξ₀_star ha, polarizationObstructionOf,
      eq_inv_iff_mul_eq_one, ← NarrowClassGroup.mk_mk0, NarrowClassGroup.mkPrincipal_apply,
      ← map_mul, ← map_mul, ← map_mul, NarrowClassGroup.mk_eq_one_iff,
      mem_narrowPrincipalSubgroup] at hκ
    obtain ⟨u, hu_pos, hu_eq⟩ := hκ
    let t : Fˣ := u⁻¹ * a
    let ξ : L := (t : L) * ξ₀
    have hξ_star : star ξ = -ξ := by
      rw [star_mul', hξ₀_star, New.mem_maximalRealSubfield_iff_star_eq.mp (t : F).property]
      ring
    have hξ_pos : ∀ w, 0 < (T.Φ w ξ).im := fun w ↦ by
      have h1 : ξ = (((u⁻¹ : Fˣ) : F) : L) * ((a : L) * ξ₀) := by
        change (((u⁻¹ * a : Fˣ) : F) : L) * ξ₀ = _
        rw [Units.val_mul, Subring.coe_mul, mul_assoc]
      rw [h1, im_cmType_mul_realSubfield T w (u⁻¹ : Fˣ) ((a : L) * ξ₀)]
      have hu_inv_pos : 0 < InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w)) (u⁻¹ : Fˣ) := by
        have hv := NumberField.isTotallyPositive_iff.mp hu_pos (IsCMField.equivInfinitePlace L w)
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w))
        simpa [map_inv₀] using inv_pos.mpr hv
      exact mul_pos hu_inv_pos (ha w)
    have hξ_ne : ξ ≠ 0 := by
      intro h0
      obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
      simpa [h0] using hξ_pos w
    refine ⟨ξ, hξ_star, hξ_pos, ?_⟩
    have h_units : toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ hξ_ne) * 𝔟 *
        starFractionalIdealUnits 𝔟 *
        FractionalIdeal.mk0 L ⟨differentIdeal ℤ (𝓞 L), hDL_mem⟩ = 1 := by
      have hξ_prin : toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ hξ_ne) =
          extendIdeal L (toPrincipalIdeal (𝓞 F) F u)⁻¹ *
            extendIdeal L (toPrincipalIdeal (𝓞 F) F a) *
            toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ₀ hξ₀_ne) := by
        rw [← map_inv, ← map_mul, ← map_mul, extendIdeal_toPrincipalIdeal]
        apply Units.ext
        rw [Units.val_mul, coe_toPrincipalIdeal, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
          ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰)]
        rfl
      rw [hξ_prin, htower_units]
      have h_ext := congrArg (extendIdeal L) hu_eq
      rw [map_mul, map_mul, map_mul, extendIdeal_relIdealNorm,
        extendIdeal_diffDescentIdeal] at h_ext
      calc extendIdeal L (toPrincipalIdeal (𝓞 F) F u)⁻¹ *
              extendIdeal L (toPrincipalIdeal (𝓞 F) F a) *
              toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ₀ hξ₀_ne) * 𝔟 *
              starFractionalIdealUnits 𝔟 *
              (FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 F) (𝓞 L), hDLF_mem⟩ *
                extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩))
          = (extendIdeal L (toPrincipalIdeal (𝓞 F) F u))⁻¹ *
              (𝔟 * starFractionalIdealUnits 𝔟 *
                (extendIdeal L (toPrincipalIdeal (𝓞 F) F a) *
                  (toPrincipalIdeal (𝓞 L) L (Units.mk0 ξ₀ hξ₀_ne) *
                    FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 F) (𝓞 L), hDLF_mem⟩) *
                  extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩))) := by
            rw [map_inv]
            ac_rfl
        _ = (extendIdeal L (toPrincipalIdeal (𝓞 F) F u))⁻¹ *
              extendIdeal L (toPrincipalIdeal (𝓞 F) F u) := by rw [← h_ext]
        _ = 1 := inv_mul_cancel _
    simpa [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0] using congrArg Units.val h_units

/-! ### Chebotarev density helpers and polarization existence -/

open TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory NumberField.Chebotarev

/-- **Chebotarev prime avoiding any finite set:** for every finite Galois extension `M/K` of
number fields, every conjugacy class `C` of `Gal(M/K)`, and every finite set `S` of finite primes
of `K`, there exists a prime `𝔭 ∉ S` lying in `frobeniusPrimeSet K M C`. -/
theorem exists_mem_frobeniusPrimeSet_notMem {K M : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (C : ConjClasses (M ≃ₐ[K] M)) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ 𝔭 ∈ frobeniusPrimeSet K M C, 𝔭 ∉ S := by
  classical
  by_contra h
  push Not at h
  have hfin : (frobeniusPrimeSet K M C).Finite :=
    S.finite_toSet.subset (fun 𝔭 h𝔭 ↦ h 𝔭 h𝔭)
  have hzero : NumberField.Set.HasNaturalDensity (frobeniusPrimeSet K M C) 0 :=
    NumberField.Set.hasNaturalDensity_of_finite hfin
  have hdens := hasNaturalDensity_frobeniusPrimeSet K M C
  have heq : ((Nat.card C.carrier : ℝ) / Nat.card (M ≃ₐ[K] M)) = 0 :=
    tendsto_nhds_unique (NumberField.Set.hasNaturalDensity_def.mp hdens)
      (NumberField.Set.hasNaturalDensity_def.mp hzero)
  have hne : ((Nat.card C.carrier : ℝ) / Nat.card (M ≃ₐ[K] M)) ≠ 0 := by
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    have hC_pos : 0 < Nat.card (ConjClasses.mk σ).carrier :=
      Nat.card_pos_iff.mpr ⟨⟨σ, ConjClasses.mem_carrier_mk⟩, Finite.of_fintype _⟩
    exact div_ne_zero (Nat.cast_ne_zero.mpr hC_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact hne heq

/-- Every ray class `c : RayClassGroup 𝔪` contains a prime ideal avoiding any finite set `S`.
Used both here for `Cl⁺(F)`/`Cl_{2∞}(F)` and in `TightFrames.lean` for universal unit-linear-form
seed vectors. -/
theorem exists_prime_in_rayClass_notMem {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) (c : RayClassGroup 𝔪)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    ∃ (𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hcop : 𝔮.asIdeal ∈ integralIdealsPrimeTo 𝔪),
      𝔮 ∉ S ∧ 𝔮 ∉ 𝔪.support ∧ idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩ = c := by
  classical
  let H := rayClassField 𝔪
  let σ : Gal(H/K) := rayClassArtinEquiv 𝔪 c
  obtain ⟨𝔮, h𝔮_frob, h𝔮_notS⟩ :=
    exists_mem_frobeniusPrimeSet_notMem (K := K) (M := H) (ConjClasses.mk σ) (S ∪ 𝔪.support)
  have hnotS : 𝔮 ∉ S := fun h ↦ h𝔮_notS (Finset.mem_union_left _ h)
  have hnotM : 𝔮 ∉ 𝔪.support := fun h ↦ h𝔮_notS (Finset.mem_union_right _ h)
  have hcop : 𝔮.asIdeal ∈ integralIdealsPrimeTo 𝔪 := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨𝔮.ne_bot, fun v hv hdvd ↦ hnotM ?_⟩
    have hvq : v = 𝔮 := IsDedekindDomain.HeightOneSpectrum.ext
      ((prime_dvd_prime_iff_eq v.prime 𝔮.prime).mp hdvd)
    rwa [← hvq]
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  rw [mem_frobeniusPrimeSet_iff] at h𝔮_frob
  obtain ⟨hur, hartin⟩ := h𝔮_frob
  have hmk_eq : ConjClasses.mk (rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪)
      (idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩)) = ConjClasses.mk σ := by
    rw [rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) ⟨𝔮.asIdeal, hcop⟩ hur,
      hartin]
  have hσ_eq : rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩) = rayClassArtinEquiv 𝔪 c := by
    have hcomm : ∀ x y : Gal(H/K), x * y = y * x := fun x y ↦ by
      obtain ⟨a, rfl⟩ := (rayClassArtinEquiv 𝔪).surjective x
      obtain ⟨b, rfl⟩ := (rayClassArtinEquiv 𝔪).surjective y
      rw [← map_mul, mul_comm, map_mul]
    obtain ⟨g, hg⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk_eq
    have h1 : (g : Gal(H/K)) * rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩) =
        (g : Gal(H/K)) * rayClassArtinEquiv 𝔪 c := by
      rw [rayClassArtinEquiv_apply, hg.eq, hcomm]
    exact mul_left_cancel h1
  exact ⟨𝔮, hcop, hnotS, hnotM, (rayClassArtinEquiv 𝔪).injective hσ_eq⟩

private lemma mem_frobeniusPrimeSet_of_mem_sup {F : Type} [Field F] [NumberField F]
    (H L' : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F H] [IsGalois F H] [NumberField H]
    [FiniteDimensional F L'] [IsGalois F L'] [NumberField L']
    [FiniteDimensional F ↥(H ⊔ L')] [NumberField ↥(H ⊔ L')]
    {τ : Gal(↥(H ⊔ L')/F)} {𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
    (h𝔮 : 𝔮 ∈ frobeniusPrimeSet F ↥(H ⊔ L') (ConjClasses.mk τ)) :
    𝔮 ∈ frobeniusPrimeSet F H
      (ConjClasses.mk (IntermediateField.restrictNormalHomSupProd H L' τ).1) ∧
    𝔮 ∈ frobeniusPrimeSet F L'
      (ConjClasses.mk (IntermediateField.restrictNormalHomSupProd H L' τ).2) := by
  have : IsGalois F ↥(H ⊔ L') := inferInstance
  constructor
  · let : Algebra H ↥(H ⊔ L') := (IntermediateField.inclusion le_sup_left).toAlgebra
    have : IsScalarTower F H ↥(H ⊔ L') :=
      IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion le_sup_left).commutes x).symm
    have hsub := frobeniusPrimeSet_subset_map_restrictNormalHom (K := F) (L := ↥(H ⊔ L')) (M := H)
      (ConjClasses.mk τ) h𝔮
    have heq : AlgEquiv.restrictNormalHom H τ =
        (IntermediateField.restrictNormalHomSupProd H L' τ).1 := rfl
    rw [ConjClasses.map_mk, heq] at hsub
    exact hsub
  · let : Algebra L' ↥(H ⊔ L') := (IntermediateField.inclusion le_sup_right).toAlgebra
    have : IsScalarTower F L' ↥(H ⊔ L') :=
      IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion le_sup_right).commutes x).symm
    have hsub := frobeniusPrimeSet_subset_map_restrictNormalHom (K := F) (L := ↥(H ⊔ L')) (M := L')
      (ConjClasses.mk τ) h𝔮
    have heq : AlgEquiv.restrictNormalHom L' τ =
        (IntermediateField.restrictNormalHomSupProd H L' τ).2 := rfl
    rw [ConjClasses.map_mk, heq] at hsub
    exact hsub

/-- **Disjoint compositum split-prime theorem:** if `L/F` is a quadratic CM extension not contained
in `rayClassField 𝔪`, then every ray class `c : RayClassGroup 𝔪` contains a prime `𝔮 ∉ S` that
splits completely in `L/F` as `𝔮 · 𝓞 L = 𝔔 · 𝔔̄` with `N_{L/F}(𝔔) = 𝔮`. -/
theorem exists_split_prime_in_rayClass (𝔪 : Modulus (RealSubfield L))
    (ι : L →ₐ[RealSubfield L] SeparableClosure (RealSubfield L))
    (hnotle : ¬ (ι.fieldRange ≤ rayClassField 𝔪))
    (c : RayClassGroup 𝔪)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 (RealSubfield L)))) :
    ∃ (𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 (RealSubfield L)))
      (hcop : 𝔮.asIdeal ∈ integralIdealsPrimeTo 𝔪)
      (𝔔 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)),
      𝔮 ∉ S ∧ 𝔮 ∉ 𝔪.support ∧ idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩ = c ∧
      𝔔.asIdeal.LiesOver 𝔮.asIdeal ∧
      Ideal.relNorm (𝓞 (RealSubfield L)) 𝔔.asIdeal = 𝔮.asIdeal ∧
      𝔔.asIdeal ≠ starIdeal 𝔔.asIdeal := by
  classical
  let F := RealSubfield L
  let H : IntermediateField F (SeparableClosure F) := rayClassField 𝔪
  let L' : IntermediateField F (SeparableClosure F) := ι.fieldRange
  have hfinL' : Module.finrank F L' = 2 := by
    rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq, Algebra.IsQuadraticExtension.finrank_eq_two]
  have : FiniteDimensional F L' := Module.finite_of_finrank_pos (by omega)
  have : NumberField L' := NumberField.of_module_finite F L'
  have : IsGalois F L' := IsGalois.of_algEquiv ι.equivFieldRange
  have : FiniteDimensional F ↥(H ⊔ L') := IntermediateField.finiteDimensional_sup H L'
  have : NumberField ↥(H ⊔ L') := NumberField.of_module_finite F ↥(H ⊔ L')
  have : IsGalois F ↥(H ⊔ L') := inferInstance
  have hinf : H ⊓ L' = ⊥ := by
    have hle2 : Module.finrank F (H ⊓ L' : IntermediateField F (SeparableClosure F)) ≤ 2 := by
      rw [← hfinL']
      exact Submodule.finrank_mono
        (show (H ⊓ L').toSubalgebra.toSubmodule ≤ L'.toSubalgebra.toSubmodule from fun _ h ↦ h.2)
    have hpos : 0 < Module.finrank F (H ⊓ L' : IntermediateField F (SeparableClosure F)) :=
      Module.finrank_pos
    have hcases : Module.finrank F (H ⊓ L' : IntermediateField F (SeparableClosure F)) = 1 ∨
        Module.finrank F (H ⊓ L' : IntermediateField F (SeparableClosure F)) = 2 := by omega
    rcases hcases with h1 | h2
    · exact IntermediateField.finrank_eq_one_iff.mp h1
    · exfalso
      have heq : H ⊓ L' = L' := IntermediateField.eq_of_le_of_finrank_eq inf_le_right
        (h2.trans hfinL'.symm)
      exact hnotle (show L' ≤ H from heq ▸ inf_le_left)
  have hres_surj := (IntermediateField.restrictNormalHomSupProd_bijective_of_inf_eq_bot H L' hinf).2
  obtain ⟨τ, hτ⟩ := hres_surj (rayClassArtinEquiv 𝔪 c, 1)
  obtain ⟨𝔮, h𝔮_M, h𝔮_notS⟩ :=
    exists_mem_frobeniusPrimeSet_notMem (K := F) (M := ↥(H ⊔ L')) (ConjClasses.mk τ) (S ∪ 𝔪.support)
  have hnotS : 𝔮 ∉ S := fun h ↦ h𝔮_notS (Finset.mem_union_left _ h)
  have hnotM : 𝔮 ∉ 𝔪.support := fun h ↦ h𝔮_notS (Finset.mem_union_right _ h)
  have hcop : 𝔮.asIdeal ∈ integralIdealsPrimeTo 𝔪 := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨𝔮.ne_bot, fun v hv hdvd ↦ hnotM ?_⟩
    have hvq : v = 𝔮 := IsDedekindDomain.HeightOneSpectrum.ext
      ((prime_dvd_prime_iff_eq v.prime 𝔮.prime).mp hdvd)
    rwa [← hvq]
  have : 𝔮.asIdeal.IsMaximal := 𝔮.isMaximal
  obtain ⟨h𝔮_H, h𝔮_L'⟩ := mem_frobeniusPrimeSet_of_mem_sup H L' h𝔮_M
  rw [hτ] at h𝔮_H h𝔮_L'
  rw [mem_frobeniusPrimeSet_iff] at h𝔮_H
  obtain ⟨hurH, hartinH⟩ := h𝔮_H
  have hmkH : ConjClasses.mk (rayClassArtinMap 𝔪 (isAdmissibleModulus_rayClassField 𝔪)
      (idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩)) = ConjClasses.mk (rayClassArtinEquiv 𝔪 c) := by
    rw [rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField 𝔪) ⟨𝔮.asIdeal, hcop⟩ hurH,
      hartinH]
  have hc_eq : idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩ = c := by
    have hcomm : ∀ x y : Gal(H/F), x * y = y * x := fun x y ↦ by
      obtain ⟨a, rfl⟩ := (rayClassArtinEquiv 𝔪).surjective x
      obtain ⟨b, rfl⟩ := (rayClassArtinEquiv 𝔪).surjective y
      rw [← map_mul, mul_comm, map_mul]
    obtain ⟨g, hg⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hmkH
    have h1 : (g : Gal(H/F)) * rayClassArtinEquiv 𝔪 (idealClass 𝔪 ⟨𝔮.asIdeal, hcop⟩) =
        (g : Gal(H/F)) * rayClassArtinEquiv 𝔪 c := by
      rw [rayClassArtinEquiv_apply, hg.eq, hcomm]
    exact (rayClassArtinEquiv 𝔪).injective (mul_left_cancel h1)
  rw [← ConjClasses.one_eq_mk_one] at h𝔮_L'
  have h𝔮_L : 𝔮 ∈ frobeniusPrimeSet F L 1 := by
    have heq := frobeniusPrimeSet_map_autCongr (K := F) (L := L) (L' := L') 1 ι.equivFieldRange
    rw [ConjClasses.one_eq_mk_one, ConjClasses.map_mk, map_one, ← ConjClasses.one_eq_mk_one] at heq
    exact heq ▸ h𝔮_L'
  have hsplit_card : (𝔮.asIdeal.primesOver (𝓞 L)).ncard = 2 := by
    have h := mem_frobeniusPrimeSet_one_iff_ncard_primesOver_eq_finrank.mp h𝔮_L
    rwa [Algebra.IsQuadraticExtension.finrank_eq_two] at h
  obtain ⟨⟨Q, hQp, hQo⟩⟩ := (inferInstance : Nonempty (𝔮.asIdeal.primesOver (𝓞 L)))
  have := hQp; have := hQo
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔮.ne_bot Q
  let 𝔔 : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, hQ0⟩
  have hQ_f1 : Q.inertiaDeg (𝓞 F) = 1 :=
    inertiaDeg_eq_one_of_mem_frobeniusPrimeSet_one h𝔮_L Q
  have : Q.IsMaximal := hQp.isMaximal hQ0
  have hQ_norm : Ideal.relNorm (𝓞 F) Q = 𝔮.asIdeal := by
    rw [Ideal.relNorm_eq_pow_of_isMaximal Q 𝔮.asIdeal, hQ_f1, pow_one]
  have hQ_ne_star : Q ≠ starIdeal Q := by
    open scoped Pointwise in
    intro heq
    have huniq : ∀ R ∈ 𝔮.asIdeal.primesOver (𝓞 L), R = Q := by
      rintro R ⟨hRp, hRo⟩
      have := hRp; have := hRo
      obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 F) (𝓞 L)
        (L ≃ₐ[F] L) Q R (by rw [← Q.over_def 𝔮.asIdeal, ← R.over_def 𝔮.asIdeal])
      have hσ_mem : σ ∈ ({1, NumberField.IsCMField.complexConj L} : Finset (L ≃ₐ[F] L)) := by
        rw [pair_complexConj_eq_univ]; exact Finset.mem_univ σ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
      rcases hσ_mem with rfl | rfl
      · simpa using hσ
      · have hconj : ((NumberField.IsCMField.complexConj L : L ≃ₐ[F] L) • Q : Ideal (𝓞 L)) =
            starIdeal Q := by
          ext y
          simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mem_starIdeal]
          have hinv : (NumberField.IsCMField.complexConj L)⁻¹ =
              NumberField.IsCMField.complexConj L := by
            ext z
            change (NumberField.IsCMField.complexConj L).symm z =
              NumberField.IsCMField.complexConj L z
            rw [AlgEquiv.symm_apply_eq]
            exact (star_star z).symm
          have hsmul : ((NumberField.IsCMField.complexConj L : L ≃ₐ[F] L) • y : 𝓞 L) = star y := by
            apply RingOfIntegers.coe_injective
            exact (coe_star_ringOfIntegers y).symm
          rw [hinv, hsmul]
        rw [hconj, ← heq] at hσ
        exact hσ
    have hsub : 𝔮.asIdeal.primesOver (𝓞 L) ⊆ {Q} := fun R hR ↦ huniq R hR
    have hle1 : (𝔮.asIdeal.primesOver (𝓞 L)).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton Q)).trans (by simp)
    omega
  exact ⟨𝔮, hcop, 𝔔, hnotS, hnotM, hc_eq, hQo, hQ_norm, hQ_ne_star⟩

/-- Helper instance: a quadratic CM extension `L / L⁺` is abelian Galois. -/
private lemma isAbelianGalois_cm (L : Type) [Field L] [NumberField L] [IsCMField L] :
    IsAbelianGalois (RealSubfield L) L := by
  classical
  have : IsMulCommutative (L ≃ₐ[RealSubfield L] L) :=
    isMulCommutative_iff.mpr fun a b ↦ by
      have ha : a ∈ ({1, NumberField.IsCMField.complexConj L} :
          Finset (L ≃ₐ[RealSubfield L] L)) := by
        rw [pair_complexConj_eq_univ]; exact Finset.mem_univ a
      have hb : b ∈ ({1, NumberField.IsCMField.complexConj L} :
          Finset (L ≃ₐ[RealSubfield L] L)) := by
        rw [pair_complexConj_eq_univ]; exact Finset.mem_univ b
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  exact ⟨⟩

/-- **Ramified case:** If `L / L⁺` ramifies at at least one finite prime,
then `NarrowClassGroup.mk ∘ relIdealNorm : I_L →* Cl⁺(L⁺)` is surjective, and hence **every** CM
type `T` of `L` admits a principally polarized CM torus `(B_T(𝔟), E_ξ)`. -/
theorem exists_isPrincipalCMPolarization_caseA (T : CMTypeDatum L)
    (hram : ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      ¬ Algebra.IsUnramifiedAt (𝓞 (RealSubfield L)) w.asIdeal) :
    ∃ (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) (ξ : L), IsPrincipalCMPolarization T 𝔟 ξ := by
  let F := RealSubfield L
  let ι : L →ₐ[F] SeparableClosure F := IsSepClosed.lift
  have : IsAbelianGalois F L := isAbelianGalois_cm L
  have hnotle : ¬ (ι.fieldRange ≤ narrowHilbertClassField F) := by
    rw [fieldRange_le_narrowHilbertClassField_iff ι]
    push Not
    exact hram
  let c : RayClassGroup (narrowModulus F) :=
    narrowEquivNarrowClassGroup.symm (polarizationObstruction L T)⁻¹
  obtain ⟨𝔮, hcop, 𝔔, -, -, hc_eq, -, hQ_norm, -⟩ :=
    exists_split_prime_in_rayClass (narrowModulus F) ι hnotle c ∅
  have h𝔔_mem : 𝔔.asIdeal ∈ (Ideal (𝓞 L))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact 𝔔.ne_bot
  let 𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ := FractionalIdeal.mk0 L ⟨𝔔.asIdeal, h𝔔_mem⟩
  refine ⟨𝔟, (exists_isPrincipalCMPolarization_iff T 𝔟).mpr ?_⟩
  have h𝔮_mem : 𝔮.asIdeal ∈ (Ideal (𝓞 F))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact 𝔮.ne_bot
  have hnorm_eq : relIdealNorm L 𝔟 = FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ := by
    rw [relIdealNorm_mk0]
    exact congrArg (FractionalIdeal.mk0 F) (Subtype.ext hQ_norm)
  rw [hnorm_eq]
  have h1 := congrArg narrowEquivNarrowClassGroup hc_eq
  rw [MulEquiv.apply_symm_apply, idealClass_apply, narrowEquivNarrowClassGroup_rayClassMk] at h1
  have hq_unit :
      ((TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowModulus F).support
        ⟨𝔮.asIdeal, hcop⟩ : idealsPrimeTo (narrowModulus F)) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
      FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ := by
    apply Units.ext
    rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]
  rwa [hq_unit] at h1

/-- The ray modulus `2 · ∞` on a number field `K`: finite part `(2)` and all real places. -/
private def twoInfModulus (K : Type*) [Field K] [NumberField K] : Modulus K where
  finitePart := Ideal.span {(2 : 𝓞 K)}
  finitePart_ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact two_ne_zero
  infinitePart := (Set.finite_univ (α := {w : InfinitePlace K // w.IsReal})).toFinset

/-- **Trace-one polarization existence:** Let `L / F` (`F = L⁺`) satisfy:
there exist totally positive `δ ∈ 𝓞 F` and purely imaginary `ξ₀ ∈ 𝓞 L` with `ξ₀² = -δ`,
`𝔇_{L/F} = (ξ₀)`, `8 ∣ (δ + 1)` in `𝓞 F`, and some odd prime ramifying in `L/F`. Then for every
CM type `T : CMTypeDatum L`, there exist a fractional ideal `𝔟` and `j_L ∈ L` such that:
1. `IsPrincipalCMPolarization T 𝔟 j_L`,
2. `IsIntegral ℤ j_L⁻¹`,
3. `IsIntegral ℤ ((1 - j_L⁻¹) / 2)` (so `c₀ = (1 - j_L⁻¹) / 2 ∈ 𝓞 L` gives `isIntegral_traceOne`). -/
theorem exists_isPrincipalCMPolarization_with_traceOne (T : CMTypeDatum L)
    {δ : 𝓞 (RealSubfield L)} {ξ₀ : 𝓞 L}
    (hδ_pos : NumberField.IsTotallyPositive (δ : RealSubfield L))
    (hξ₀_star : star ξ₀ = -ξ₀)
    (hξ₀_sq : (ξ₀ : L) ^ 2 = -(algebraMap (𝓞 (RealSubfield L)) L δ))
    (hdiff : differentIdeal (𝓞 (RealSubfield L)) (𝓞 L) = Ideal.span {ξ₀})
    (h8 : (8 : 𝓞 (RealSubfield L)) ∣ δ + 1)
    (hram_odd : ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
      (2 : 𝓞 L) ∉ w.asIdeal ∧ ¬ Algebra.IsUnramifiedAt (𝓞 (RealSubfield L)) w.asIdeal) :
    ∃ (𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ) (j_L : L),
      IsPrincipalCMPolarization T 𝔟 j_L ∧
      IsIntegral ℤ j_L⁻¹ ∧
      IsIntegral ℤ ((1 - j_L⁻¹) / 2) := by
  classical
  let F := RealSubfield L
  have : IsAbelianGalois F L := isAbelianGalois_cm L
  have hδ_ne_F : (δ : F) ≠ 0 := by
    intro h0
    obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hv := NumberField.isTotallyPositive_iff.mp hδ_pos v (IsTotallyReal.isReal v)
    simp [h0] at hv
  have hδ_ne : δ ≠ 0 := fun h0 ↦ hδ_ne_F (by simp [h0])
  have hξ₀_ne : (ξ₀ : L) ≠ 0 := by
    intro h0
    have h1 : algebraMap F L (δ : F) = 0 := by
      have hsq' := hξ₀_sq.symm
      rw [h0, zero_pow two_ne_zero, neg_eq_zero,
        IsScalarTower.algebraMap_apply (𝓞 F) F L] at hsq'
      exact hsq'
    exact hδ_ne_F ((algebraMap F L).injective (by simpa using h1))
  have hξ₀_int_ne : ξ₀ ≠ 0 := fun h0 ↦ hξ₀_ne (by simp [h0])
  have hξ₀_star_L : star (ξ₀ : L) = -(ξ₀ : L) := by
    rw [← coe_star_ringOfIntegers, hξ₀_star]
    simp
  -- Step 1: `β := (1 + ξ₀) / 2` is integral in `𝓞 L`, and every prime `𝔭 ∣ 2` of `F` splits in `L/F`.
  obtain ⟨k8, hk8⟩ := h8
  have hβ_int : IsIntegral ℤ ((1 + (ξ₀ : L)) / 2) := by
    have hF_int : IsIntegral (𝓞 F) ((1 + (ξ₀ : L)) / 2) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 * k8), by monicity!, ?_⟩
      rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, map_ofNat]
      have hk8_L : (algebraMap (𝓞 F) L δ) + 1 = 8 * algebraMap (𝓞 F) L k8 := by
        have := congrArg (algebraMap (𝓞 F) L) hk8
        simpa [map_add, map_mul, map_ofNat] using this
      have hξ₀_sq' : (ξ₀ : L) ^ 2 = -(algebraMap (𝓞 F) L δ) := hξ₀_sq
      linear_combination (1 / 4 : L) * hξ₀_sq' - (1 / 4 : L) * hk8_L
    exact isIntegral_trans (A := 𝓞 F) _ hF_int
  let β : 𝓞 L := ⟨(1 + (ξ₀ : L)) / 2, hβ_int⟩
  have hβ_coe : ((β : 𝓞 L) : L) = (1 + (ξ₀ : L)) / 2 := rfl
  have hβ_two : 2 * β - 1 = ξ₀ := by
    apply RingOfIntegers.coe_injective
    have hmap : algebraMap (𝓞 L) L (2 * β - 1) = 2 * ((β : 𝓞 L) : L) - 1 := by
      simp only [map_sub, map_mul, map_ofNat, map_one]
    rw [hmap, hβ_coe]
    change 2 * ((1 + (ξ₀ : L)) / 2) - 1 = (ξ₀ : L)
    ring
  have hβ_star : star β = 1 - β := by
    apply RingOfIntegers.coe_injective
    change ((star β : 𝓞 L) : L) = algebraMap (𝓞 L) L (1 - β)
    rw [coe_star_ringOfIntegers, map_sub, map_one]
    change star ((β : 𝓞 L) : L) = 1 - ((β : 𝓞 L) : L)
    rw [hβ_coe, star_div₀, star_add, star_one, star_ofNat, hξ₀_star_L]
    ring
  have hβ_mul : β * (1 - β) = 2 * algebraMap (𝓞 F) (𝓞 L) k8 := by
    apply RingOfIntegers.coe_injective
    have hlhs : algebraMap (𝓞 L) L (β * (1 - β)) = ((β : 𝓞 L) : L) * (1 - ((β : 𝓞 L) : L)) := by
      simp
    have hrhs : algebraMap (𝓞 L) L (2 * algebraMap (𝓞 F) (𝓞 L) k8) =
        2 * algebraMap (𝓞 F) L k8 := by
      simp only [map_mul, map_ofNat, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L]
    rw [hlhs, hrhs, hβ_coe]
    have hk8_L : (algebraMap (𝓞 F) L δ) + 1 = 8 * algebraMap (𝓞 F) L k8 := by
      have := congrArg (algebraMap (𝓞 F) L) hk8
      simpa [map_add, map_mul, map_ofNat] using this
    have hξ₀_sq' : (ξ₀ : L) ^ 2 = -(algebraMap (𝓞 F) L δ) := hξ₀_sq
    linear_combination (-1 / 4 : L) * hξ₀_sq' + (1 / 4 : L) * hk8_L
  -- Every prime `𝔭 ∈ (twoInfModulus F).support` (i.e. `𝔭 ∣ (2)`) splits in `L/F`.
  have h2_splits : ∀ 𝔭 ∈ (twoInfModulus F).support,
      ∃ 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
        Ideal.relNorm (𝓞 F) 𝔓.asIdeal = 𝔭.asIdeal := by
    intro 𝔭 h𝔭
    have h2_mem : (2 : 𝓞 F) ∈ 𝔭.asIdeal :=
      Ideal.dvd_span_singleton.mp ((Modulus.mem_support_iff (twoInfModulus F) 𝔭).mp h𝔭)
    obtain ⟨⟨Q, hQp, hQo⟩⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 L)))
    have := hQp; have := hQo
    have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
    have h2Q : (2 : 𝓞 L) ∈ Q := by
      have hle : 𝔭.asIdeal = Q.under (𝓞 F) := Ideal.LiesOver.over
      have h2' : algebraMap (𝓞 F) (𝓞 L) 2 ∈ Q :=
        Ideal.mem_comap.mp (by rw [← Ideal.under_def, ← hle]; exact h2_mem)
      simpa only [map_ofNat] using h2'
    have hQ_ne_star : Q ≠ starIdeal Q := by
      intro heq
      have hprod : β * (1 - β) ∈ Q := by
        rw [hβ_mul]; exact Q.mul_mem_right _ h2Q
      rcases hQp.mem_or_mem hprod with hβQ | h1βQ
      · have hs : 1 - β ∈ Q := by
          rw [heq, mem_starIdeal, star_sub, star_one, hβ_star]
          simpa using hβQ
        have h1 : (1 : 𝓞 L) ∈ Q := by simpa using Q.add_mem hβQ hs
        exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
      · have hs : β ∈ Q := by
          rw [heq, mem_starIdeal, hβ_star]
          exact h1βQ
        have h1 : (1 : 𝓞 L) ∈ Q := by simpa using Q.add_mem hs h1βQ
        exact hQp.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
    -- Since `Q ≠ starIdeal Q`, both lie over `𝔭` and `e = f = 1`, so `relNorm Q = 𝔭`.
    have hsQo : (starIdeal Q).LiesOver 𝔭.asIdeal := by
      refine ⟨Ideal.ext fun a ↦ ?_⟩
      simp only [Ideal.mem_comap, mem_starIdeal]
      have hstar_a : star (algebraMap (𝓞 F) (𝓞 L) a) = algebraMap (𝓞 F) (𝓞 L) a := by
        apply RingOfIntegers.coe_injective
        change ((star (algebraMap (𝓞 F) (𝓞 L) a) : 𝓞 L) : L) = ((a : F) : L)
        rw [coe_star_ringOfIntegers]
        exact New.mem_maximalRealSubfield_iff_star_eq.mp a.val.property
      rw [hstar_a]
      exact Ideal.ext_iff.mp (Ideal.LiesOver.over (p := 𝔭.asIdeal) (P := Q)) a
    have hrank : Module.finrank (𝓞 F) (𝓞 L) = 2 := by
      rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L, Algebra.IsQuadraticExtension.finrank_eq_two]
    let _ : Fintype (𝔭.asIdeal.primesOver (𝓞 L)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) 𝔭.asIdeal).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 L) 𝔭.asIdeal
    rw [hrank] at hsum
    have hne_sub : (⟨Q, hQp, hQo⟩ : 𝔭.asIdeal.primesOver (𝓞 L)) ≠
        ⟨starIdeal Q, starIdeal_isPrime, hsQo⟩ := fun h ↦ hQ_ne_star (congrArg Subtype.val h)
    have h2le : Q.ramificationIdx (𝓞 F) * Q.inertiaDeg (𝓞 F) +
        (starIdeal Q).ramificationIdx (𝓞 F) * (starIdeal Q).inertiaDeg (𝓞 F) ≤ 2 := by
      rw [← hsum]
      calc _ = ∑ R ∈ ({⟨Q, hQp, hQo⟩, ⟨starIdeal Q, starIdeal_isPrime, hsQo⟩} :
              Finset (𝔭.asIdeal.primesOver (𝓞 L))),
            R.1.ramificationIdx (𝓞 F) * R.1.inertiaDeg (𝓞 F) := (Finset.sum_pair hne_sub).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hQpos := Ideal.ramificationIdx_pos (𝓞 F) Q
    have hQfpos := Ideal.inertiaDeg_pos Q (𝓞 F)
    have : (starIdeal Q).IsPrime := starIdeal_isPrime
    have hspos : 1 ≤ (starIdeal Q).ramificationIdx (𝓞 F) * (starIdeal Q).inertiaDeg (𝓞 F) :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
        (Ideal.ramificationIdx_pos (𝓞 F) (starIdeal Q)).ne'
        (Ideal.inertiaDeg_pos (starIdeal Q) (𝓞 F)).ne')
    have hf1 : Q.inertiaDeg (𝓞 F) = 1 := by nlinarith
    have : Q.IsMaximal := hQp.isMaximal hQ0
    exact ⟨⟨Q, hQp, hQ0⟩, by rw [Ideal.relNorm_eq_pow_of_isMaximal Q 𝔭.asIdeal, hf1, pow_one]⟩
  choose 𝔓2 h𝔓2_norm using h2_splits
  -- Step 2: Strip the 2-part of `𝔇_{F/ℚ}` using `𝔟₀ = ∏_{𝔭 ∣ 2} 𝔓_𝔭^{-v_𝔭(𝔇_{F/ℚ})}`.
  let 𝔟₀ : (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    ∏ 𝔭 ∈ (twoInfModulus F).support.attach,
      (FractionalIdeal.mk0 L ⟨(𝔓2 𝔭.1 𝔭.2).asIdeal, by
        rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact (𝔓2 𝔭.1 𝔭.2).ne_bot⟩)⁻¹ ^
        multiplicity 𝔭.1.asIdeal (differentIdeal ℤ (𝓞 F))
  have hDF_ne : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hDF_mem : differentIdeal ℤ (𝓞 F) ∈ (Ideal (𝓞 F))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact hDF_ne
  -- Factor `differentIdeal ℤ (𝓞 F)` into its 2-part and its odd part `I_odd`.
  let twoPart : Ideal (𝓞 F) :=
    ∏ 𝔭 ∈ (twoInfModulus F).support, 𝔭.asIdeal ^ multiplicity 𝔭.asIdeal (differentIdeal ℤ (𝓞 F))
  have htwoPart_dvd : twoPart ∣ differentIdeal ℤ (𝓞 F) := by
    have hcop_pair : Pairwise fun (a b : (twoInfModulus F).support) ↦
        IsCoprime (a.1.asIdeal ^ multiplicity a.1.asIdeal (differentIdeal ℤ (𝓞 F)))
          (b.1.asIdeal ^ multiplicity b.1.asIdeal (differentIdeal ℤ (𝓞 F))) := by
      intro a b hab
      refine IsCoprime.pow ?_
      exact Ideal.isCoprime_iff_sup_eq.mpr
        (a.1.isMaximal.coprime_of_ne b.1.isMaximal fun heq ↦
          hab (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext heq)))
    rw [show twoPart = ∏ 𝔭 ∈ (twoInfModulus F).support.attach,
        𝔭.1.asIdeal ^ multiplicity 𝔭.1.asIdeal (differentIdeal ℤ (𝓞 F)) by
      simpa [twoPart] using (Finset.prod_attach (twoInfModulus F).support _).symm]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ hcop_pair hab) fun 𝔭 _ ↦ ?_
    exact pow_multiplicity_dvd _ _
  obtain ⟨I_odd, hI_odd_eq⟩ := htwoPart_dvd
  have hI_odd_ne : I_odd ≠ ⊥ := fun h0 ↦ hDF_ne (by rw [hI_odd_eq, h0, Ideal.mul_bot])
  have hI_odd_mem : I_odd ∈ (Ideal (𝓞 F))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact hI_odd_ne
  have hI_odd_cop : I_odd ∈ integralIdealsPrimeTo (twoInfModulus F) := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨hI_odd_ne, fun v hv hdvd ↦ ?_⟩
    -- If `v ∣ I_odd` with `v ∈ support`, then `v^(mult_v D + 1) ∣ twoPart * I_odd = D`, absurd!
    have hpow_dvd : v.asIdeal ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) ∣ twoPart :=
      Finset.dvd_prod_of_mem _ hv
    have hsucc : v.asIdeal ^ (multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) + 1) ∣
        differentIdeal ℤ (𝓞 F) := by
      rw [pow_succ]
      conv_rhs => rw [hI_odd_eq]
      exact mul_dvd_mul hpow_dvd hdvd
    have hle := (FiniteMultiplicity.of_prime_left v.prime
      (by rwa [Ideal.zero_eq_bot])).pow_dvd_iff_le_multiplicity.mp hsucc
    omega
  have hnorm_b0_DF : relIdealNorm L 𝔟₀ * FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩ =
      FractionalIdeal.mk0 F ⟨I_odd, hI_odd_mem⟩ := by
    have htwo_mk : relIdealNorm L 𝔟₀ =
        (FractionalIdeal.mk0 F ⟨twoPart, by
          rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]
          intro h0; exact hDF_ne (by rw [hI_odd_eq, h0, Ideal.bot_mul])⟩)⁻¹ := by
      simp only [𝔟₀, map_prod, map_pow, map_inv, relIdealNorm_mk0, inv_pow]
      rw [Finset.prod_inv_distrib]
      congr 1
      apply Units.ext
      rw [FractionalIdeal.coe_mk0, Units.coe_prod]
      have htwo_prod : (twoPart : FractionalIdeal (𝓞 F)⁰ F) =
          ∏ 𝔭 ∈ (twoInfModulus F).support,
            ((𝔭.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^
              multiplicity 𝔭.asIdeal (differentIdeal ℤ (𝓞 F))) := by
        change FractionalIdeal.coeIdealHom (𝓞 F)⁰ F twoPart = _
        simp only [twoPart, map_prod, map_pow, FractionalIdeal.coeIdealHom_apply]
      rw [htwo_prod]
      simp only [Units.val_pow_eq_pow_val, FractionalIdeal.coe_mk0]
      rw [← Finset.prod_attach (twoInfModulus F).support]
      refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
      change ((Ideal.relNorm (𝓞 F) (𝔓2 𝔭.1 𝔭.2).asIdeal : FractionalIdeal (𝓞 F)⁰ F)) ^ _ = _
      rw [h𝔓2_norm 𝔭.1 𝔭.2]
    rw [htwo_mk, inv_mul_eq_iff_eq_mul, ← map_mul]
    exact congrArg (FractionalIdeal.mk0 F) (Subtype.ext hI_odd_eq)
  -- Step 3: `δ` is coprime to `2` (`δ + 1 = 8 * k8`).
  have hδ_cop : Ideal.span {δ} ∈ integralIdealsPrimeTo (twoInfModulus F) := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hδ_ne, fun v hv hdvd ↦ ?_⟩
    have h2v : (2 : 𝓞 F) ∈ v.asIdeal :=
      Ideal.dvd_span_singleton.mp ((Modulus.mem_support_iff (twoInfModulus F) v).mp hv)
    have hδv : δ ∈ v.asIdeal := Ideal.dvd_span_singleton.mp hdvd
    have h8v : δ + 1 ∈ v.asIdeal := by
      rw [hk8, show (8 : 𝓞 F) * k8 = 2 * (4 * k8) by ring]
      exact v.asIdeal.mul_mem_right _ h2v
    have h1v : (1 : 𝓞 F) ∈ v.asIdeal := by
      simpa using v.asIdeal.sub_mem h8v hδv
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal h1v isUnit_one)
  -- Step 4: Weak approximation picks `a ∈ Fˣ` with `a ≡ 1 mod 2` locally and matching `Im(Φ ξ₀)`.
  let eInf : InfinitePlace L ≃ {v : InfinitePlace F // v.IsReal} :=
    (IsCMField.equivInfinitePlace L).trans (Equiv.subtypeUnivEquiv IsTotallyReal.isReal).symm
  let sgn : {v : InfinitePlace F // v.IsReal} → ℤˣ :=
    fun v ↦ if 0 < (T.Φ (eInf.symm v) (ξ₀ : L)).im then 1 else -1
  obtain ⟨a, ha_fin, ha_sgn⟩ := exists_fieldUnit_valuation_sub_lt_and_signHom_eq (K := F)
    (S := (twoInfModulus F).support) (fun _ ↦ (1 : F))
    (fun v ↦ WithZero.exp (-((twoInfModulus F).exponent v : ℤ)))
    (fun _ _ ↦ WithZero.exp_ne_zero) sgn
  have ha_im_pos : ∀ w : InfinitePlace L, 0 < (T.Φ w ((a : L) * (ξ₀ : L))).im := fun w ↦ by
    rw [im_cmType_mul_realSubfield T w a (ξ₀ : L)]
    have him_ne : (T.Φ w (ξ₀ : L)).im ≠ 0 := by
      intro him0
      have hre0 : (T.Φ w (ξ₀ : L)).re = 0 := by
        have h1 : star (T.Φ w (ξ₀ : L)) = -(T.Φ w (ξ₀ : L)) := by
          rw [← T.map_star, hξ₀_star_L, map_neg]
        have h2 := congrArg Complex.re h1
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
        linarith
      exact hξ₀_ne ((T.Φ w).injective ((Complex.ext hre0 him0).trans (map_zero _).symm))
    have hs := congrFun ha_sgn (eInf w)
    have hew : eInf.symm (eInf w) = w := eInf.symm_apply_apply w
    rcases him_ne.lt_or_gt with hneg | hpos
    · have hs' : signHom a (eInf w) = -1 := by simpa [sgn, hew, hneg.not_gt] using hs
      have ha_neg : InfinitePlace.embedding_of_isReal (eInf w).2 (a : F) < 0 :=
        (signHom_apply_eq_neg_one_iff a (eInf w)).mp hs'
      exact mul_pos_of_neg_of_neg ha_neg hneg
    · have hs' : signHom a (eInf w) = 1 := by simpa [sgn, hew, hpos] using hs
      have ha_pos : 0 < InfinitePlace.embedding_of_isReal (eInf w).2 (a : F) :=
        (signHom_apply_eq_one_iff a (eInf w)).mp hs'
      exact mul_pos ha_pos hpos
  have ha_primeTo : toPrincipalIdeal (𝓞 F) F a ∈ idealsPrimeTo (twoInfModulus F) := by
    rw [TauCeti.NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff]
    intro v hv
    have hv' : v ∈ (twoInfModulus F).support := by simpa using hv
    have hlt : v.valuation F ((a : F) - 1) < 1 :=
      (ha_fin v hv').trans (WithZero.exp_lt_one_iff.mpr (by
        simpa using Modulus.exponent_pos_of_mem_support hv'))
    simpa using Valuation.map_one_add_of_lt (v.valuation F) hlt
  -- Step 5: Pick a split prime `𝔮` in ray class `c = [(a) * I_odd⁻¹ * (δ)⁻¹]_{2∞}`.
  let ι : L →ₐ[F] SeparableClosure F := IsSepClosed.lift
  have hnotle : ¬ (ι.fieldRange ≤ rayClassField (twoInfModulus F)) := by
    intro hle
    have hadm : IsAdmissibleModulus F L (twoInfModulus F) :=
      (isAdmissibleModulus_iff_le_rayClassField (twoInfModulus F) ι).mpr hle
    obtain ⟨w, hw2, hw_ram⟩ := hram_odd
    have hw_not_supp : w.asIdeal.under (𝓞 F) ∉ (twoInfModulus F).support.image
        (fun v ↦ v.asIdeal) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro v hv hvu
      have h2v : (2 : 𝓞 F) ∈ v.asIdeal :=
        Ideal.dvd_span_singleton.mp ((Modulus.mem_support_iff (twoInfModulus F) v).mp hv)
      have h2w : algebraMap (𝓞 F) (𝓞 L) 2 ∈ w.asIdeal := by
        rw [← Ideal.mem_comap (f := algebraMap (𝓞 F) (𝓞 L)), ← Ideal.under_def, ← hvu]
        exact h2v
      exact hw2 (by simpa only [map_ofNat] using h2w)
    have hv_not : (⟨w.asIdeal.under (𝓞 F), Ideal.IsPrime.under (𝓞 F) w.asIdeal,
        mt Ideal.eq_bot_of_under_eq_bot w.ne_bot⟩ : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) ∉
        (twoInfModulus F).support := fun hv ↦ hw_not_supp (Finset.mem_image_of_mem _ hv)
    have : w.asIdeal.LiesOver (w.asIdeal.under (𝓞 F)) := ⟨rfl⟩
    exact hw_ram (hadm.isUnramifiedAway _ hv_not w.asIdeal)
  let c : RayClassGroup (twoInfModulus F) :=
    rayClassMk (twoInfModulus F) ⟨toPrincipalIdeal (𝓞 F) F a, ha_primeTo⟩ *
      (idealClass (twoInfModulus F) ⟨I_odd, hI_odd_cop⟩)⁻¹ *
      (idealClass (twoInfModulus F) ⟨Ideal.span {δ}, hδ_cop⟩)⁻¹
  obtain ⟨𝔮, h𝔮_cop, 𝔔, -, -, h𝔮_c, -, h𝔔_norm, -⟩ :=
    exists_split_prime_in_rayClass (twoInfModulus F) ι hnotle c ∅
  -- Step 6: Extract `u ∈ Fˣ` with `IsCongrOne (twoInfModulus F) u` and `(u) = 𝔮 * I_odd * (δ) * (a)⁻¹`.
  have hprod_ray : idealClass (twoInfModulus F) ⟨𝔮.asIdeal, h𝔮_cop⟩ *
      idealClass (twoInfModulus F) ⟨I_odd, hI_odd_cop⟩ *
      idealClass (twoInfModulus F) ⟨Ideal.span {δ}, hδ_cop⟩ *
      (rayClassMk (twoInfModulus F) ⟨toPrincipalIdeal (𝓞 F) F a, ha_primeTo⟩)⁻¹ = 1 := by
    rw [h𝔮_c]
    dsimp only [c]
    have hrearr : ∀ x y z : RayClassGroup (twoInfModulus F),
        x * y⁻¹ * z⁻¹ * y * z * x⁻¹ = (x * x⁻¹) * (y⁻¹ * y) * (z⁻¹ * z) := fun x y z ↦ by ac_rfl
    rw [hrearr, mul_inv_cancel, inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
  simp only [idealClass_apply, ← map_inv, ← map_mul, rayClassMk_eq_one_iff, mem_ray_iff] at hprod_ray
  obtain ⟨u, hu_congr, hu_eq⟩ := hprod_ray
  -- Step 7: Set `𝔟 := 𝔟₀ * 𝔔`, `α_F := u * a`, `j_L := α_F⁻¹ * ξ₀`.
  have h𝔔_mem : 𝔔.asIdeal ∈ (Ideal (𝓞 L))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact 𝔔.ne_bot
  let 𝔟 : (FractionalIdeal (𝓞 L)⁰ L)ˣ := 𝔟₀ * FractionalIdeal.mk0 L ⟨𝔔.asIdeal, h𝔔_mem⟩
  let αF : Fˣ := u * a
  let j_L : L := ((αF : F) : L)⁻¹ * (ξ₀ : L)
  have hu_pos : NumberField.IsTotallyPositive (u : F) :=
    NumberField.isTotallyPositive_iff.mpr fun v hv ↦
      hu_congr.pos ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ ⟨v, hv⟩))
  have hj_star : star j_L = -j_L := by
    have hα_star : star (((αF : F) : L)⁻¹) = (((αF : F) : L)⁻¹) := by
      rw [star_inv₀, New.mem_maximalRealSubfield_iff_star_eq.mp (αF : F).property]
    rw [star_mul', hξ₀_star_L, hα_star]; ring
  have hj_pos : ∀ w : InfinitePlace L, 0 < (T.Φ w j_L).im := fun w ↦ by
    have hF : ((αF : F) : F)⁻¹ = ((u⁻¹ * (a⁻¹ * a⁻¹) : Fˣ) : F) * (a : F) := by
      simp only [αF, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero, a.ne_zero]
    have h1 : j_L = (((u⁻¹ * (a⁻¹ * a⁻¹) : Fˣ) : F) : L) * ((a : L) * (ξ₀ : L)) := by
      have hL := congrArg (algebraMap F L) hF
      simp only [map_inv₀, map_mul] at hL
      dsimp only [j_L]
      rw [show ((αF : F) : L) = algebraMap F L (αF : F) from rfl, hL, mul_assoc]
      rfl
    rw [h1, im_cmType_mul_realSubfield T w (u⁻¹ * (a⁻¹ * a⁻¹) : Fˣ) ((a : L) * (ξ₀ : L))]
    have hpos_pref : 0 < InfinitePlace.embedding_of_isReal
        (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w))
        ((u⁻¹ * (a⁻¹ * a⁻¹) : Fˣ) : F) := by
      have hv_u : 0 < InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w)) (u : F) :=
        NumberField.isTotallyPositive_iff.mp hu_pos _ (IsTotallyReal.isReal _)
      have hv_a : InfinitePlace.embedding_of_isReal
          (IsTotallyReal.isReal (IsCMField.equivInfinitePlace L w)) (a : F) ≠ 0 :=
        (_root_.map_ne_zero _).mpr a.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      exact mul_pos (inv_pos.mpr hv_u) (mul_self_pos.mpr (inv_ne_zero hv_a))
    exact mul_pos hpos_pref (ha_im_pos w)
  have hj_ne : j_L ≠ 0 := by
    intro h0; obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
    simpa [h0] using hj_pos w
  -- Principal ideal equality `(αF) = 𝔮 * I_odd * (δ)`.
  have h𝔮_mem : 𝔮.asIdeal ∈ (Ideal (𝓞 F))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact 𝔮.ne_bot
  have hδ_mem : Ideal.span {δ} ∈ (Ideal (𝓞 F))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hδ_ne
  have hαF_ideal : toPrincipalIdeal (𝓞 F) F αF =
      FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ *
        FractionalIdeal.mk0 F ⟨I_odd, hI_odd_mem⟩ *
        FractionalIdeal.mk0 F ⟨Ideal.span {δ}, hδ_mem⟩ := by
    have h1 : toPrincipalIdeal (𝓞 F) F u =
        FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ *
        FractionalIdeal.mk0 F ⟨I_odd, hI_odd_mem⟩ *
        FractionalIdeal.mk0 F ⟨Ideal.span {δ}, hδ_mem⟩ *
        (toPrincipalIdeal (𝓞 F) F a)⁻¹ := by
      rw [hu_eq]
      apply Units.ext
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0,
        Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
      rfl
    rw [show αF = u * a from rfl, map_mul, h1, mul_assoc, inv_mul_cancel, mul_one]
  -- Check `IsPrincipalCMPolarization T 𝔟 j_L`.
  have hpol : IsPrincipalCMPolarization T 𝔟 j_L := by
    refine ⟨hj_star, hj_pos, ?_⟩
    have hDL_mem : differentIdeal ℤ (𝓞 L) ∈ (Ideal (𝓞 L))⁰ := by
      rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
    have hDLF_mem : differentIdeal (𝓞 F) (𝓞 L) ∈ (Ideal (𝓞 L))⁰ := by
      rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact differentIdeal_ne_bot
    have htower_units : FractionalIdeal.mk0 L ⟨differentIdeal ℤ (𝓞 L), hDL_mem⟩ =
        FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 F) (𝓞 L), hDLF_mem⟩ *
          extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩) := by
      apply Units.ext
      rw [Units.val_mul, extendIdeal_val, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
        FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map,
        ← FractionalIdeal.coeIdeal_mul]
      exact congrArg (fun I : Ideal (𝓞 L) ↦ (I : FractionalIdeal (𝓞 L)⁰ L))
        (differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 L))
    have hδ_ext : extendIdeal L (FractionalIdeal.mk0 F ⟨Ideal.span {δ}, hδ_mem⟩) =
        toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne) ^ 2 := by
      apply Units.ext
      rw [extendIdeal_val, FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map,
        Ideal.map_span, Set.image_singleton, FractionalIdeal.coeIdeal_span_singleton,
        Units.val_pow_eq_pow_val, coe_toPrincipalIdeal, sq,
        ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰), Units.val_mk0, ← sq, hξ₀_sq,
        spanSingleton_neg_eq, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L]
    have hdiff_unit : FractionalIdeal.mk0 L ⟨differentIdeal (𝓞 F) (𝓞 L), hDLF_mem⟩ =
        toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne) := by
      apply Units.ext
      rw [FractionalIdeal.coe_mk0, coe_toPrincipalIdeal, Units.val_mk0]
      change (differentIdeal (𝓞 F) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) = _
      rw [hdiff, FractionalIdeal.coeIdeal_span_singleton]
    have hrel_b : relIdealNorm L 𝔟 * FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩ =
        FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ * FractionalIdeal.mk0 F ⟨I_odd, hI_odd_mem⟩ := by
      rw [show 𝔟 = 𝔟₀ * FractionalIdeal.mk0 L ⟨𝔔.asIdeal, h𝔔_mem⟩ from rfl, map_mul,
        relIdealNorm_mk0, show relIdealNorm₀ L ⟨𝔔.asIdeal, h𝔔_mem⟩ = ⟨𝔮.asIdeal, h𝔮_mem⟩ from
          Subtype.ext h𝔔_norm]
      calc relIdealNorm L 𝔟₀ * FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ *
              FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩
          = (relIdealNorm L 𝔟₀ * FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩) *
              FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ := by ac_rfl
        _ = FractionalIdeal.mk0 F ⟨I_odd, hI_odd_mem⟩ *
              FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ := by rw [hnorm_b0_DF]
        _ = FractionalIdeal.mk0 F ⟨𝔮.asIdeal, h𝔮_mem⟩ *
              FractionalIdeal.mk0 F ⟨I_odd, hI_odd_mem⟩ := mul_comm _ _
    have hj_inv_unit : (toPrincipalIdeal (𝓞 L) L (Units.mk0 j_L hj_ne))⁻¹ =
        𝔟 * starFractionalIdealUnits 𝔟 *
          FractionalIdeal.mk0 L ⟨differentIdeal ℤ (𝓞 L), hDL_mem⟩ := by
      have h1 : (toPrincipalIdeal (𝓞 L) L (Units.mk0 j_L hj_ne))⁻¹ =
          extendIdeal L (toPrincipalIdeal (𝓞 F) F αF) *
            (toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne))⁻¹ := by
        rw [extendIdeal_toPrincipalIdeal]
        apply Units.ext
        rw [Units.val_inv_eq_inv_val, Units.val_mul, Units.val_inv_eq_inv_val,
          coe_toPrincipalIdeal, coe_toPrincipalIdeal, coe_toPrincipalIdeal,
          FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_inv,
          ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰), Units.coe_map, Units.val_mk0,
          Units.val_mk0]
        congr 1
        simp only [j_L, mul_inv, inv_inv]
        rfl
      rw [h1, hαF_ideal, map_mul, ← hrel_b, map_mul, extendIdeal_relIdealNorm, hδ_ext,
        htower_units, hdiff_unit, sq]
      calc 𝔟 * starFractionalIdealUnits 𝔟 *
              extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩) *
              (toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne) *
                toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne)) *
              (toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne))⁻¹
          = 𝔟 * starFractionalIdealUnits 𝔟 *
              (toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne) *
                extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩)) *
              (toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne) *
                (toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne))⁻¹) := by ac_rfl
        _ = 𝔟 * starFractionalIdealUnits 𝔟 *
              (toPrincipalIdeal (𝓞 L) L (Units.mk0 (ξ₀ : L) hξ₀_ne) *
                extendIdeal L (FractionalIdeal.mk0 F ⟨differentIdeal ℤ (𝓞 F), hDF_mem⟩)) := by
            rw [mul_inv_cancel, mul_one]
    have h_units : toPrincipalIdeal (𝓞 L) L (Units.mk0 j_L hj_ne) *
        (𝔟 * starFractionalIdealUnits 𝔟 *
          FractionalIdeal.mk0 L ⟨differentIdeal ℤ (𝓞 L), hDL_mem⟩) = 1 := by
      rw [← hj_inv_unit, mul_inv_cancel]
    have hval := congrArg Units.val h_units
    simpa [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, mul_assoc] using hval
  -- Check `IsIntegral ℤ j_L⁻¹`: `(j_L⁻¹) = (𝔮 * I_odd) · 𝓞 L * (ξ₀)` is integral!
  have hj_inv_int : IsIntegral ℤ j_L⁻¹ := by
    have h1 : FractionalIdeal.spanSingleton (𝓞 L)⁰ j_L⁻¹ =
        (((𝔮.asIdeal * I_odd).map (algebraMap (𝓞 F) (𝓞 L)) * Ideal.span {ξ₀} : Ideal (𝓞 L)) :
          FractionalIdeal (𝓞 L)⁰ L) := by
      have hα_ext := congrArg (fun I ↦ (extendIdeal L I).val) hαF_ideal
      conv_lhs at hα_ext => rw [extendIdeal_toPrincipalIdeal]
      conv_rhs at hα_ext => rw [map_mul, map_mul]
      have hδ_ext : (extendIdeal L (FractionalIdeal.mk0 F ⟨Ideal.span {δ}, hδ_mem⟩)).val =
          FractionalIdeal.spanSingleton (𝓞 L)⁰ (ξ₀ : L) *
            FractionalIdeal.spanSingleton (𝓞 L)⁰ (ξ₀ : L) := by
        rw [extendIdeal_val, FractionalIdeal.coe_mk0, FractionalIdeal.extendedHom_coeIdeal_eq_map,
          Ideal.map_span, Set.image_singleton, FractionalIdeal.coeIdeal_span_singleton,
          ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰), ← sq, hξ₀_sq,
          spanSingleton_neg_eq, IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L]
      have hj_eq : j_L⁻¹ = ((αF : F) : L) * (ξ₀ : L)⁻¹ := by simp [j_L, mul_comm]
      rw [hj_eq, map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰)]
      have hα_span : FractionalIdeal.spanSingleton (𝓞 L)⁰ ((αF : F) : L) =
          (toPrincipalIdeal (𝓞 L) L (Units.map (algebraMap F L).toMonoidHom αF)).val := by
        rw [coe_toPrincipalIdeal, Units.coe_map]; rfl
      rw [hα_span, hα_ext, Units.val_mul, Units.val_mul, hδ_ext, mul_assoc, mul_assoc, mul_assoc,
        ← map_mul (FractionalIdeal.spanSingleton (𝓞 L)⁰), mul_inv_cancel₀ hξ₀_ne,
        map_one, mul_one, extendIdeal_val, extendIdeal_val,
        FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
        FractionalIdeal.extendedHom_coeIdeal_eq_map, FractionalIdeal.extendedHom_coeIdeal_eq_map,
        FractionalIdeal.coeIdeal_mul, Ideal.map_mul, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_span_singleton, mul_assoc]
    have hmem : j_L⁻¹ ∈ (1 : FractionalIdeal (𝓞 L)⁰ L) := by
      have hself : j_L⁻¹ ∈ FractionalIdeal.spanSingleton (𝓞 L)⁰ j_L⁻¹ :=
        FractionalIdeal.mem_spanSingleton_self _ _
      rw [h1] at hself
      exact FractionalIdeal.coeIdeal_le_one hself
    rw [FractionalIdeal.mem_one_iff] at hmem
    obtain ⟨y, hy⟩ := hmem
    rw [← hy]
    exact y.isIntegral_coe
  -- Check `IsIntegral ℤ ((1 - j_L⁻¹) / 2)` locally at every finite place `w` of `L` via `Ô L`.
  have hc0_int : IsIntegral ℤ ((1 - j_L⁻¹) / 2) := by
    rw [← algebraMap_mem_Ô, mem_Ô]
    intro w
    suffices w.valuation L ((1 - j_L⁻¹) / 2) ≤ 1 by simpa
    by_cases hw2 : (2 : 𝓞 L) ∈ w.asIdeal
    · -- `w ∣ 2`: write `1 - j_L⁻¹ = -(αF - 1) * ξ₀⁻¹ - (ξ₀⁻¹ - 1)`.
      set v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
        ⟨w.asIdeal.under (𝓞 F), Ideal.IsPrime.under (𝓞 F) w.asIdeal,
          mt Ideal.eq_bot_of_under_eq_bot w.ne_bot⟩
      have hv_supp : v ∈ (twoInfModulus F).support := by
        rw [Modulus.mem_support_iff]
        refine Ideal.dvd_span_singleton.mpr ?_
        change algebraMap (𝓞 F) (𝓞 L) 2 ∈ w.asIdeal
        simpa only [map_ofNat] using hw2
      -- `(u - 1) / 2` and `(a - 1) / 2` have `v`-valuation `≤ 1`, hence lie in `𝓞_{F, v}`,
      -- so `(αF - 1) / 2` has `w`-valuation `≤ 1`!
      have hv2 : v.valuation F (2 : F) = WithZero.exp (-((twoInfModulus F).exponent v : ℤ)) := by
        rw [show (2 : F) = algebraMap (𝓞 F) F 2 by rw [map_ofNat],
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ two_ne_zero,
          Modulus.exponent_def]
        rfl
      have hα_sub_div2 : v.valuation F (((αF : F) - 1) / 2) ≤ 1 := by
        have hα_split : ((αF : F) - 1) / 2 = (u : F) * (((a : F) - 1) / 2) + ((u : F) - 1) / 2 := by
          simp only [αF, Units.val_mul]; ring
        rw [hα_split]
        refine ((v.valuation F).map_add _ _).trans (max_le ?_ ?_)
        · rw [map_mul, map_div₀, hv2]
          have hu1 : v.valuation F (u : F) = 1 :=
            congruenceSubgroup_le_primeToSubgroup (twoInfModulus F)
              (mem_congruenceSubgroup.mpr hu_congr) v (by simpa using hv_supp)
          rw [hu1, one_mul]
          exact div_le_one_of_le₀ (ha_fin v hv_supp).le _root_.zero_le
        · rw [map_div₀, hv2]
          exact div_le_one_of_le₀ (hu_congr.valuation_sub_one_le
            ((Modulus.mem_support_iff _ _).mp hv_supp)) _root_.zero_le
      -- Lift `v`-valuation `≤ 1` to `w`-valuation `≤ 1` via `v.valuationSubringAtPrime F`.
      have h_lift_le_one : ∀ y : F, v.valuation F y ≤ 1 → w.valuation L (algebraMap F L y) ≤ 1 := by
        intro y hy
        have hy_mem : y ∈ v.valuationSubringAtPrime F := by
          rw [v.valuationSubringAtPrime_eq_valuationSubring]
          exact hy
        obtain ⟨num, den, hden, rfl⟩ := hy_mem
        have hden_not_w : algebraMap (𝓞 F) (𝓞 L) den ∉ w.asIdeal := hden
        have hw_den : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) den)) = 1 := by
          rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
          exact hden_not_w
        have hval_num : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) num)) ≤ 1 :=
          w.valuation_le_one _
        simpa only [map_mul, map_inv₀, map_div₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F L,
          IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, hw_den, inv_one, mul_one, _root_.div_one]
          using hval_num
      have hw_α : w.valuation L ((((αF : F) : L) - 1) / 2) ≤ 1 := by
        have h := h_lift_le_one (((αF : F) - 1) / 2) hα_sub_div2
        rw [map_div₀, map_sub, map_one, map_ofNat] at h
        exact h
      -- `δ` is a unit at `w` (since `δ + 1 = 8 * k8` and `2 ∈ w`).
      have hw_δ : w.valuation L (algebraMap (𝓞 F) L δ) = 1 := by
        have hδ_not_w : algebraMap (𝓞 F) (𝓞 L) δ ∉ w.asIdeal := by
          intro hmem
          have h8w : algebraMap (𝓞 F) (𝓞 L) (δ + 1) ∈ w.asIdeal := by
            rw [hk8, show (8 : 𝓞 F) * k8 = 2 * (4 * k8) by ring, map_mul, map_ofNat]
            exact w.asIdeal.mul_mem_right _ hw2
          have h1w : (1 : 𝓞 L) ∈ w.asIdeal := by
            rw [map_add, map_one] at h8w
            simpa using w.asIdeal.sub_mem h8w hmem
          exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h1w isUnit_one)
        rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact hδ_not_w
      have hw_ξ₀ : w.valuation L (ξ₀ : L) = 1 := by
        have hsq : w.valuation L (ξ₀ : L) ^ 2 = 1 := by
          rw [← map_pow, hξ₀_sq, Valuation.map_neg, hw_δ]
        exact (pow_eq_one_iff_of_nonneg _root_.zero_le two_ne_zero).mp hsq
      have hw_split' : (1 - j_L⁻¹) / 2 =
          -((((αF : F) : L) - 1) / 2) * (ξ₀ : L)⁻¹ +
            (((β - 1 : 𝓞 L) : L) + 4 * algebraMap (𝓞 F) L k8) / algebraMap (𝓞 F) L δ := by
        have hj_eq : j_L⁻¹ = ((αF : F) : L) * (ξ₀ : L)⁻¹ := by simp [j_L, mul_comm]
        have hδL : algebraMap (𝓞 F) L δ ≠ 0 := by
          rw [IsScalarTower.algebraMap_apply (𝓞 F) F L]
          exact (algebraMap F L).injective.ne hδ_ne_F
        have hξ₀_sq' : (ξ₀ : L) ^ 2 = -(algebraMap (𝓞 F) L δ) := hξ₀_sq
        have hξ_inv : (ξ₀ : L)⁻¹ = -(ξ₀ : L) / algebraMap (𝓞 F) L δ := by
          rw [eq_div_iff hδL, inv_mul_eq_iff_eq_mul₀ hξ₀_ne]
          linear_combination hξ₀_sq'
        have hk8_L : algebraMap (𝓞 F) L δ + 1 = 8 * algebraMap (𝓞 F) L k8 := by
          have := congrArg (algebraMap (𝓞 F) L) hk8
          simpa [map_add, map_mul, map_ofNat] using this
        have hβ_L : 2 * algebraMap (𝓞 L) L β - 1 = (ξ₀ : L) := by
          have := congrArg (algebraMap (𝓞 L) L) hβ_two
          simpa only [map_sub, map_mul, map_ofNat, map_one] using this
        have h2 : (1 - (ξ₀ : L)⁻¹) / 2 =
            (((β - 1 : 𝓞 L) : L) + 4 * algebraMap (𝓞 F) L k8) / algebraMap (𝓞 F) L δ := by
          rw [hξ_inv]
          field_simp [hδL]
          simp only [map_sub, map_one]
          linear_combination hk8_L - hβ_L
        rw [hj_eq, ← h2]
        ring
      rw [hw_split']
      refine ((w.valuation L).map_add _ _).trans (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_inv₀, hw_ξ₀, inv_one, mul_one]
        exact hw_α
      · rw [map_div₀, hw_δ, _root_.div_one]
        have hnum : (((β - 1 : 𝓞 L) : L) + 4 * algebraMap (𝓞 F) L k8) =
            algebraMap (𝓞 L) L ((β - 1) + 4 * algebraMap (𝓞 F) (𝓞 L) k8) := by
          simp only [map_add, map_sub, map_mul, map_ofNat, map_one,
            ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L]
        rw [hnum]
        exact w.valuation_le_one _
    · -- `w ∤ 2`: `w.valuation L 2 = 1` and `1 - j_L⁻¹ ∈ 𝓞 L`.
      rw [map_div₀]
      have hw2_eq : w.valuation L (2 : L) = 1 := by
        rw [show (2 : L) = algebraMap (𝓞 L) L 2 by rw [map_ofNat],
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
        exact hw2
      rw [hw2_eq, _root_.div_one]
      have h1j : IsIntegral ℤ (1 - j_L⁻¹) := isIntegral_one.sub hj_inv_int
      exact w.valuation_le_one ⟨1 - j_L⁻¹, h1j⟩
  exact ⟨𝔟, j_L, hpol, hj_inv_int, hc0_int⟩

end ExistenceCriterion

/-! ## Section 4: `g = 1` sanity check against `QuadField d` and `PeriodPair.hermitianForm` -/

section QuadFieldSanityCheck

variable (d : ℕ) [PrimeSevenModEight d]

/-- The canonical CM type on `QuadField d = ℚ(i√d)` choosing the inclusion `QuadField d ↪ ℂ` at its
unique infinite place. -/
def quadFieldCMType : CMTypeDatum (QuadField d) where
  Φ _ := (QuadField d).val.toRingHom
  mk_Φ w := Unique.eq_default w |>.symm ▸ rfl

@[simp]
lemma quadFieldCMType_Φ_apply (w : InfinitePlace (QuadField d)) (x : QuadField d) :
    (quadFieldCMType d).Φ w x = (x : ℂ) := rfl

/-- For `K = QuadField d` (`d` prime `≡ 7 mod 8`), `j_K = -(√-d)⁻¹` gives a principal CM
polarization on `(quadFieldCMType d, 1)`. -/
theorem quadField_isPrincipalCMPolarization :
    IsPrincipalCMPolarization (quadFieldCMType d) 1 (-(QuadField.sqrtNegD d)⁻¹) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_pos : (0 : ℝ) < √d := Real.sqrt_pos.mpr hd_pos
  refine ⟨?_, ?_, ?_⟩
  · simp [star_inv₀, QuadField.star_sqrtNegD]
  · intro w
    have hval : ((quadFieldCMType d).Φ w (-(QuadField.sqrtNegD d)⁻¹)) = I / √d := by
      simp only [quadFieldCMType_Φ_apply, map_neg, map_inv₀, QuadField.sqrtNegD_coe]
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hsqrt_pos.ne']
      rw [Complex.I_sq]
    rw [hval, Complex.div_ofReal_im, Complex.I_im]
    exact div_pos one_pos hsqrt_pos
  · rw [Units.val_one, starFractionalIdeal_one, mul_one, mul_one,
      (QuadField.different_eq_span_and_adjoin_betaK d).1,
      FractionalIdeal.coeIdeal_span_singleton, spanSingleton_neg_eq,
      ← map_mul (FractionalIdeal.spanSingleton (𝓞 (QuadField d))⁰)]
    have hcoe : algebraMap (𝓞 (QuadField d)) (QuadField d) (QuadField.sqrtNegDInt d) =
        QuadField.sqrtNegD d := by
      simp only [QuadField.sqrtNegDInt, map_sub, map_mul, map_ofNat, map_one]
      change 2 * (QuadField.betaK d : QuadField d) - 1 = QuadField.sqrtNegD d
      rw [QuadField.coe_betaK]
      ring
    have hne : QuadField.sqrtNegD d ≠ 0 := by
      intro h0
      have := congrArg (fun x : QuadField d ↦ (x : ℂ)) h0
      simp [hsqrt_pos.ne'] at this
    rw [hcoe, inv_mul_cancel₀ hne, map_one]

/-- On `QuadField d`, `(1 - j_K⁻¹) / 2 = betaK d = (1 + √-d) / 2`. -/
lemma quadField_traceOne_eq_betaK :
    (1 - (-(QuadField.sqrtNegD d)⁻¹)⁻¹) / 2 = (QuadField.betaK d : QuadField d) := by
  simp [QuadField.coe_betaK, sub_neg_eq_add]

/-- The `g = 1` CM period lattice `cmLattice (quadFieldCMType d) 1` matches
`QuadField.scaledIdeal d (1, 1)` at the unique infinite place `default`. -/
lemma mem_cmLattice_quadField_iff (z : InfinitePlace (QuadField d) → ℂ) :
    z ∈ cmLattice (quadFieldCMType d) 1 ↔ z default ∈ QuadField.scaledIdeal d (1, 1) := by
  rw [mem_cmLattice, QuadField.mem_scaledIdeal]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, hzx⟩
    refine ⟨x, hx, funext fun w ↦ ?_⟩
    rw [Unique.eq_default w]
    simpa using hzx

/-- On `QuadField d`, `cmHermitianForm (quadFieldCMType d) (-(sqrtNegD d)⁻¹)` agrees on the nose
with `PeriodPair.hermitianForm` for any period pair of area `√d / 2` (the covolume of `𝓞 K`). -/
lemma cmHermitianForm_quadField_eq_periodPair (P : PeriodPair) (harea : P.area = √d / 2)
    (u v : InfinitePlace (QuadField d) → ℂ) :
    cmHermitianForm (quadFieldCMType d) (-(QuadField.sqrtNegD d)⁻¹) u v =
      P.hermitianForm (u default) (v default) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsqrt_pos : (0 : ℝ) < √d := Real.sqrt_pos.mpr hd_pos
  have him : ((quadFieldCMType d).Φ default (-(QuadField.sqrtNegD d)⁻¹)).im = (√d)⁻¹ := by
    have hval : ((quadFieldCMType d).Φ default (-(QuadField.sqrtNegD d)⁻¹)) = I / √d := by
      simp only [quadFieldCMType_Φ_apply, map_neg, map_inv₀, QuadField.sqrtNegD_coe]
      field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hsqrt_pos.ne']
      rw [Complex.I_sq]
    rw [hval, Complex.div_ofReal_im, Complex.I_im, one_div]
  rw [cmHermitianForm_apply, Fintype.sum_unique, him, New.hermitianForm_apply, harea]
  simp only [Complex.star_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  have hsq : (√(d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  field_simp [hsq]

end QuadFieldSanityCheck

end New.Tower
