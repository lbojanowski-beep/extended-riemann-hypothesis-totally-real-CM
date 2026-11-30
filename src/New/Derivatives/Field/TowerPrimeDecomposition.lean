module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.Different
public import Lib.Weil.Construction.WeilDatum
public import Lib.CM.TightFrames
public import Lib.General.NumberTheory.EmbeddingsAndDifferent
public import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Different, imaginary generator, and non-Galois prime decomposition for CM towers

This module extends `New.Derivatives.Field.PrimeDecomposition` to the totally real and CM
setting where `E / L / F` is a general CM tower (`[L : ℚ] = 2g`, `F = L⁺`, `E = L · M'(ζ_{q₁})`)
that is NOT assumed Galois over `L` or `ℚ`, and whose infinite places carry NO `CommGroup`
structure.

## Main definitions and results

* `New.Tower.placePerm`, `New.Tower.placePerm_conjAut`, `New.Tower.apply_Phi_eq_Phi_placePerm`:
  explicit `Aut(ℂ)` action on `InfinitePlace E` targeting the conjugated CM type `T.mapAut σ`,
  together with centrality `placePerm (conjAut σ) = placePerm σ`.
* `New.Tower.TowerDatum`: hypothesis-injected CM tower datum bundling `(F, L, E)`, induced CM types
  `(T_L, T_E)`, primitive `q₁`-th root of unity `ζ` with `5040 ∣ q₁`, unified conductor
  `absDiscBase * q₁`, clearing multiplier `cFM`, and polarization generator `j_L` with `j_L⁻¹ ∈ 𝓞 L`.
* Pure cyclotomic block: `TowerDatum.hasPrimitiveRoot5040`, `TowerDatum.zetaInt`,
  `TowerDatum.relDifferentGen`, `TowerDatum.eval_derivative_cyclotomic_dvd_q₁`,
  `TowerDatum.map_differentIdeal_adjoin_eq_span`, `TowerDatum.differentGenPhase`,
  `TowerDatum.star_differentGenPhase_mul_relDifferentGen`.
* Purely imaginary different multiple `TowerDatum.deltaE` (`cFM * phase * P'(ζ) * j_L⁻¹`):
  `star_deltaE`, `deltaE_mem_differentIdeal`, `infinitePlace_apply_deltaE`,
  `TowerDatum.excessIdeal`, `TowerDatum.excessFactor`, `one_le_excessFactor`, and
  `prod_deltaE_eq_excess_mul_rootDiscr_pow`.
* Unramified primes off `conductor := absDiscBase * q₁`: `conductor_mem_differentIdeal`,
  `natCast_notMem_sq`, `intValuation_natCast_eq_exp_neg_one`.
* Non-Galois per-`ιₚ` Frobenius crossing-set API: `FrobCrossingContext`, `crossingExponents`,
  `crossingPartner`, `crossingPartner_injective`, and `ramifiedCrossingExponents`.

## Relation to the literature

Extends `New.Derivatives.Field.PrimeDecomposition` to arbitrary-degree non-Galois CM towers `E / L`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open NumberField Polynomial Ideal Finset Complex Algebra
open scoped IntermediateField

/-! ## Section 1: Explicit `Aut(ℂ)` action on infinite places and conjugated CM types -/

section PlacePerm

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The permutation of `InfinitePlace E` induced by any automorphism `σ : ℂ ≃+* ℂ`, sending an
infinite place `v` to the place of `σ ∘ v.embedding`. Unlike the proof over `ℚ`, this requires neither `Gal(ℂ/K)`
nor any group structure on `InfinitePlace E`. -/
def placePerm (σ : ℂ ≃+* ℂ) : Equiv.Perm (InfinitePlace E) :=
  CMTypeDatum.placeEquiv σ

@[simp]
lemma placePerm_apply (σ : ℂ ≃+* ℂ) (v : InfinitePlace E) :
    placePerm σ v = CMTypeDatum.placeMap σ v := rfl

@[simp]
lemma placePerm_refl : placePerm (E := E) (RingEquiv.refl ℂ) = 1 :=
  CMTypeDatum.placeEquiv_refl

lemma placePerm_trans (β α : ℂ ≃+* ℂ) :
    placePerm (E := E) (β.trans α) = (placePerm β).trans (placePerm α) :=
  Equiv.ext fun v ↦ CMTypeDatum.placeMap_trans β α v

@[simp]
lemma placePerm_symm (σ : ℂ ≃+* ℂ) :
    (placePerm (E := E) σ).symm = placePerm σ.symm :=
  CMTypeDatum.placeEquiv_symm σ

@[simp]
lemma placePerm_starRingAut : placePerm (E := E) (starRingAut (R := ℂ)) = 1 :=
  CMTypeDatum.placeEquiv_starRingAut

/-- On any CM field `E`, `conjAut σ = c ∘ σ ∘ c` induces the exact same permutation of
`InfinitePlace E` as `σ`. -/
@[simp]
lemma placePerm_conjAut (σ : ℂ ≃+* ℂ) :
    placePerm (E := E) (conjAut σ) = placePerm σ :=
  CMTypeDatum.placeEquiv_conjAut σ

/-- **CM-type conjugation law:** applying `σ : ℂ ≃+* ℂ` to `T.Φ v x` yields
the value of the **conjugated** CM type `T.mapAut σ` at the permuted place `placePerm σ v`. -/
@[simp]
lemma apply_Phi_eq_Phi_placePerm (T : CMTypeDatum E) (σ : ℂ ≃+* ℂ) (v : InfinitePlace E) (x : E) :
    σ (T.Φ v x) = (T.mapAut σ).Φ (placePerm σ v) x :=
  (T.mapAut_Φ_apply σ v x).symm

/-- When `σ` fixes the CM type `T` (`T.mapAut σ = T`), `σ (T.Φ v x) = T.Φ (placePerm σ v) x`. -/
lemma apply_Phi_eq_Phi_placePerm_of_fixed {T : CMTypeDatum E} {σ : ℂ ≃+* ℂ}
    (hfix : T.mapAut σ = T) (v : InfinitePlace E) (x : E) :
    σ (T.Φ v x) = T.Φ (placePerm σ v) x := by
  rw [apply_Phi_eq_Phi_placePerm, hfix]

end PlacePerm

/-! ## Section 2: Hypothesis-injected CM tower datum and pure cyclotomic different -/

/-- Hypothesis-injected arithmetic datum for a CM field tower `E / L / F` at cyclotomic level `q₁`. -/
structure TowerDatum (F L E : Type)
    [Field F] [NumberField F] [IsTotallyReal F]
    [Field L] [NumberField L] [IsCMField L]
    [Field E] [NumberField E] [IsCMField E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E] where
  /-- Explicit CM type on the base CM field `L`. -/
  T_L : CMTypeDatum L
  /-- Explicit CM type on the tower CM field `E`. -/
  T_E : CMTypeDatum E
  /-- `T_E` is induced from `T_L`. -/
  isInduced : IsInducedCMType T_L T_E
  /-- The cyclotomic level `q₁`, divisible by `5040`. -/
  q₁ : ℕ
  /-- `5040 ∣ q₁` (so `4 ∣ q₁`, `12 ∣ q₁`, and `E / E⁺` is unramified everywhere). -/
  dvd_q₁ : 5040 ∣ q₁
  /-- `q₁ > 0`. -/
  q₁_pos : 0 < q₁
  /-- Chosen primitive `q₁`-th root of unity `ζ ∈ E`. -/
  ζ : E
  /-- `ζ` is a primitive `q₁`-th root of unity. -/
  isPrimitiveRoot_ζ : IsPrimitiveRoot ζ q₁
  /-- Base discriminant factor `absDiscBase > 0` (`rad(absDiscBase) = rad(c_{F,M'} p_δ)`). -/
  absDiscBase : ℕ
  /-- `absDiscBase > 0`. -/
  absDiscBase_pos : 0 < absDiscBase
  /-- Unified conductor divisibility: `(absDiscBase * q₁) ∈ 𝔇_{E/ℚ}`. -/
  conductor_mem_different : ((absDiscBase * q₁ : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)
  /-- Integer clearing multiplier `c_{F,M'} > 0` for the relative different. -/
  cFM : ℕ
  /-- `cFM > 0`. -/
  cFM_pos : 0 < cFM
  /-- Polarization generator `j_L ∈ L`. -/
  j_L : L
  /-- `j_L` is purely imaginary. -/
  star_j_L : star j_L = -j_L
  /-- `j_L` has positive imaginary part under every embedding of `T_L`. -/
  im_pos_j_L : ∀ φ : InfinitePlace L, 0 < (T_L.Φ φ j_L).im
  /-- `j_L⁻¹` is integral in `L`. -/
  j_L_inv_integral : IsIntegral ℤ j_L⁻¹
  /-- Relative-different divisibility: `cFM * P'(ζ) * j_L⁻¹ ∈ 𝔇_{E/ℚ}`. -/
  imagGen_mem_different :
    ((cFM : 𝓞 E) *
      (cyclotomic q₁ (𝓞 E)).derivative.eval ⟨ζ, isPrimitiveRoot_ζ.isIntegral q₁_pos⟩ *
      algebraMap (𝓞 L) (𝓞 E) ⟨j_L⁻¹, j_L_inv_integral⟩) ∈ differentIdeal ℤ (𝓞 E)

namespace TowerDatum

variable {F L E : Type}
  [Field F] [NumberField F] [IsTotallyReal F]
  [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E]
  [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
  (W : TowerDatum F L E)

lemma q₁_ne_zero : W.q₁ ≠ 0 := W.q₁_pos.ne'

lemma four_dvd_q₁ : 4 ∣ W.q₁ :=
  (show 4 ∣ 5040 by norm_num).trans W.dvd_q₁

lemma twelve_dvd_q₁ : 12 ∣ W.q₁ :=
  (show 12 ∣ 5040 by norm_num).trans W.dvd_q₁

lemma two_dvd_q₁ : 2 ∣ W.q₁ :=
  (show 2 ∣ 5040 by norm_num).trans W.dvd_q₁

/-- `E` contains a primitive `5040`-th root of unity (`New.HasPrimitiveRoot5040 E`). -/
lemma hasPrimitiveRoot5040 (W : TowerDatum F L E) : HasPrimitiveRoot5040 E where
  exists_primitive_root :=
    ⟨W.ζ ^ (W.q₁ / 5040),
      W.isPrimitiveRoot_ζ.pow W.q₁_pos (Nat.div_mul_cancel W.dvd_q₁).symm⟩

/-- `ζ` as an algebraic integer in `𝓞 E`. -/
def zetaInt : 𝓞 E := ⟨W.ζ, W.isPrimitiveRoot_ζ.isIntegral W.q₁_pos⟩

@[simp]
lemma coe_zetaInt : (W.zetaInt : E) = W.ζ := rfl

lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot W.zetaInt W.q₁ :=
  IsPrimitiveRoot.of_map_of_injective W.isPrimitiveRoot_ζ
    NumberField.RingOfIntegers.coe_injective

lemma star_ζ : star W.ζ = W.ζ⁻¹ := by
  have h1 : ‖W.T_E.Φ (Classical.arbitrary (InfinitePlace E)) W.ζ‖ = 1 :=
    (W.isPrimitiveRoot_ζ.map_of_injective (W.T_E.Φ _).injective).norm'_eq_one W.q₁_ne_zero
  have hmul : W.ζ * star W.ζ = 1 := by
    apply (W.T_E.Φ (Classical.arbitrary (InfinitePlace E))).injective
    rw [map_mul, map_one, map_star_complex, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h1, one_pow, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_right hmul

lemma star_zetaInt_mul_zetaInt : star W.zetaInt * W.zetaInt = 1 := by
  apply NumberField.RingOfIntegers.ext
  change star W.ζ * W.ζ = 1
  rw [W.star_ζ, inv_mul_cancel₀ (W.isPrimitiveRoot_ζ.ne_zero W.q₁_ne_zero)]

lemma star_zetaInt_pow_mul_zetaInt_pow (n : ℕ) :
    star W.zetaInt ^ n * W.zetaInt ^ n = 1 := by
  rw [← mul_pow, W.star_zetaInt_mul_zetaInt, one_pow]

/-- An algebraic integer `i ∈ 𝓞 E` with `i * i = -1` and `star i = -i`, built explicitly from
`ζ ^ (q₁ / 4)`. -/
lemma exists_i_ringOfIntegers (W : TowerDatum F L E) :
    ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i := by
  obtain ⟨m, hm⟩ := W.four_dvd_q₁
  have h4 : IsPrimitiveRoot (W.zetaInt ^ m) 4 :=
    W.isPrimitiveRoot_zetaInt.pow W.q₁_pos (by omega)
  have hsq : (W.zetaInt ^ m) * (W.zetaInt ^ m) = -1 := by
    have h2 : IsPrimitiveRoot ((W.zetaInt ^ m) ^ 2) 2 := h4.pow (by norm_num) (by norm_num)
    simpa [sq] using h2.eq_neg_one_of_two_right
  refine ⟨W.zetaInt ^ m, hsq, ?_⟩
  have hmul : star (W.zetaInt ^ m) * W.zetaInt ^ m = 1 := by
    rw [star_pow]
    exact W.star_zetaInt_pow_mul_zetaInt_pow m
  have hdiff : (star (W.zetaInt ^ m) + W.zetaInt ^ m) * W.zetaInt ^ m = 0 := by
    rw [add_mul, hmul, hsq, add_neg_cancel]
  have hne : W.zetaInt ^ m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdiff).resolve_right hne)

/-! ### Pure cyclotomic different generator `P'(ζ)` and phase -/

/-- The derivative of the `q₁`-th cyclotomic polynomial evaluated at a primitive `q₁`-th root of
unity `z ∈ 𝓞 E` divides `q₁` in `𝓞 E`. -/
lemma eval_derivative_cyclotomic_dvd_q₁ {z : 𝓞 E} (hz : IsPrimitiveRoot z W.q₁) :
    (cyclotomic W.q₁ (𝓞 E)).derivative.eval z ∣ W.q₁ := by
  set f : (𝓞 E)[X] := cyclotomic W.q₁ (𝓞 E)
  have h_root : f.eval z = 0 := hz.isRoot_cyclotomic W.q₁_pos
  obtain ⟨Q, hQ⟩ : f ∣ X ^ W.q₁ - 1 := cyclotomic.dvd_X_pow_sub_one _ _
  refine ⟨Q.eval z * z, ?_⟩
  calc (W.q₁ : 𝓞 E) = (X ^ W.q₁ - 1 : (𝓞 E)[X]).derivative.eval z * z := by
        simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, W.q₁_ne_zero]
    _ = f.derivative.eval z * (Q.eval z * z) := by simp [hQ, h_root, mul_assoc]

/-- Euler–Dedekind formula for the cyclotomic subfield `ℚ(z) ⊆ E`: the different of `ℚ(z)`
extended to `𝓞 E` is generated by `Φ_{q₁}'(z)`. -/
lemma map_differentIdeal_adjoin_eq_span {z : 𝓞 E} (hz : IsPrimitiveRoot z W.q₁) :
    (differentIdeal ℤ (𝓞 ℚ⟮z.val⟯)).map (algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 E)) =
      span {(cyclotomic W.q₁ (𝓞 E)).derivative.eval z} := by
  have : NeZero W.q₁ := ⟨W.q₁_ne_zero⟩
  have hz_val : IsPrimitiveRoot z.val W.q₁ :=
    hz.map_of_injective NumberField.RingOfIntegers.coe_injective
  have : IsCyclotomicExtension {W.q₁} ℚ ℚ⟮z.val⟯ :=
    hz_val.intermediateField_adjoin_isCyclotomicExtension _
  have h_gen : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen ℚ z.val) W.q₁ :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 hz_val
  set g : 𝓞 ℚ⟮z.val⟯ := h_gen.toInteger
  have h_cond : conductor ℤ g * differentIdeal ℤ (𝓞 ℚ⟮z.val⟯) =
      span {aeval g (minpoly ℤ g).derivative} :=
    conductor_mul_differentIdeal ℤ ℚ _ g (IsCyclotomicExtension.adjoin_primitive_root_eq_top h_gen)
  have h_minpoly : cyclotomic W.q₁ ℤ = minpoly ℤ g :=
    (cyclotomic_eq_minpoly h_gen W.q₁_pos).trans (NumberField.RingOfIntegers.minpoly_coe g)
  have h_image : algebraMap (𝓞 ℚ⟮z.val⟯) (𝓞 E) g = z := rfl
  rw [conductor_eq_top_of_adjoin_eq_top (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top h_gen),
    top_mul] at h_cond
  rw [h_cond, ← h_minpoly, map_span, Set.image_singleton, ← aeval_algebraMap_apply, h_image,
    ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]

/-- The cyclotomic different factor `P'(ζ) = Φ_{q₁}'(ζ) ∈ 𝓞 E`. -/
def relDifferentGen : 𝓞 E :=
  (cyclotomic W.q₁ (𝓞 E)).derivative.eval W.zetaInt

lemma relDifferentGen_dvd_q₁ : W.relDifferentGen ∣ W.q₁ :=
  W.eval_derivative_cyclotomic_dvd_q₁ W.isPrimitiveRoot_zetaInt

@[simp]
lemma relDifferentGen_ne_zero : (W.relDifferentGen : E) ≠ 0 :=
  NumberField.RingOfIntegers.coe_ne_zero_iff.2
    (ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.2 W.q₁_ne_zero) W.relDifferentGen_dvd_q₁)

lemma relDifferentGen_eq_prod_sub [DecidableEq (𝓞 E)] :
    W.relDifferentGen =
      ∏ a ∈ (primitiveRoots W.q₁ (𝓞 E)).erase W.zetaInt, (W.zetaInt - a) := by
  rw [relDifferentGen, cyclotomic_eq_prod_X_sub_primitiveRoots W.isPrimitiveRoot_zetaInt,
    ← mul_prod_erase _ _ ((mem_primitiveRoots W.q₁_pos).2 W.isPrimitiveRoot_zetaInt)]
  simp [eval_prod]

lemma exists_unit_mul_zetaInt_sub_real {a : 𝓞 E} (ha : IsPrimitiveRoot a W.q₁) :
    ∃ u : 𝓞 E, star u * u = 1 ∧ star (u * (W.zetaInt - a)) = u * (W.zetaInt - a) := by
  have : NeZero W.q₁ := ⟨W.q₁_ne_zero⟩
  obtain ⟨l, -, hl, rfl⟩ := W.isPrimitiveRoot_zetaInt.isPrimitiveRoot_iff.1 ha
  obtain ⟨e, rfl⟩ : Odd l := (hl.of_dvd_right W.two_dvd_q₁).odd_of_right
  obtain ⟨i, hi_sq, hi_star⟩ := W.exists_i_ringOfIntegers
  set ξ : 𝓞 E := W.zetaInt
  have h_unit (n : ℕ) : star ξ ^ n * ξ ^ n = 1 := W.star_zetaInt_pow_mul_zetaInt_pow n
  have h_factor : star ξ ^ (e + 1) * (ξ - ξ ^ (2 * e + 1)) = star ξ ^ e - ξ ^ e := by
    linear_combination star ξ ^ e * h_unit 1 - ξ ^ e * h_unit (e + 1)
  refine ⟨i * star ξ ^ (e + 1), ?_, ?_⟩
  · rw [star_mul', hi_star, star_pow, star_star]
    linear_combination -(star ξ ^ (e + 1) * ξ ^ (e + 1)) * hi_sq + h_unit (e + 1)
  · rw [mul_assoc, h_factor, star_mul', hi_star, star_sub, star_pow, star_pow, star_star]
    ring

lemma exists_unit_mul_relDifferentGen_real :
    ∃ c : 𝓞 E, star c * c = 1 ∧ star (c * W.relDifferentGen) = c * W.relDifferentGen := by
  classical
  set S : Finset (𝓞 E) := (primitiveRoots W.q₁ (𝓞 E)).erase W.zetaInt
  have h_factor : ∀ a ∈ S, ∃ u : 𝓞 E, star u * u = 1 ∧
      star (u * (W.zetaInt - a)) = u * (W.zetaInt - a) := fun a ha ↦
    W.exists_unit_mul_zetaInt_sub_real (isPrimitiveRoot_of_mem_primitiveRoots (mem_of_mem_erase ha))
  choose! u hu hu_real using h_factor
  refine ⟨∏ a ∈ S, u a, ?_, ?_⟩
  · rw [star_prod, ← prod_mul_distrib, prod_eq_one hu]
  · rw [W.relDifferentGen_eq_prod_sub, ← prod_mul_distrib, star_prod, prod_congr rfl hu_real]

/-- Chosen unit phase `c ∈ (𝓞 E)ˣ` with `star c * c = 1` such that `c * P'(ζ)` is real. -/
def differentGenPhase : 𝓞 E :=
  W.exists_unit_mul_relDifferentGen_real.choose

lemma star_differentGenPhase_mul_self :
    star W.differentGenPhase * W.differentGenPhase = 1 :=
  W.exists_unit_mul_relDifferentGen_real.choose_spec.1

lemma star_differentGenPhase_mul_relDifferentGen :
    star (W.differentGenPhase * W.relDifferentGen) = W.differentGenPhase * W.relDifferentGen :=
  W.exists_unit_mul_relDifferentGen_real.choose_spec.2

lemma isUnit_differentGenPhase : IsUnit W.differentGenPhase :=
  .of_mul_eq_one_right _ W.star_differentGenPhase_mul_self

lemma norm_Φ_differentGenPhase (v : InfinitePlace E) :
    ‖W.T_E.Φ v (W.differentGenPhase : E)‖ = 1 := by
  have h_sq : ‖W.T_E.Φ v (W.differentGenPhase : E)‖ ^ 2 = 1 := by
    have hmul := congrArg (fun x : 𝓞 E ↦ ‖W.T_E.Φ v (x : E)‖) W.star_differentGenPhase_mul_self
    simpa [map_mul, norm_mul, map_star_complex, sq] using hmul
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq

/-! ### Section 3: Unified conductor and imaginary different multiple `deltaE` -/

/-- Unified tower conductor `absDiscBase * q₁`. -/
def conductor : ℕ := W.absDiscBase * W.q₁

lemma conductor_pos : 0 < W.conductor := Nat.mul_pos W.absDiscBase_pos W.q₁_pos

lemma conductor_mem_differentIdeal :
    ((W.conductor : ℕ) : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) :=
  W.conductor_mem_different

/-- The base polarization inverse `j_L⁻¹` viewed as an integer in `𝓞 L`. -/
def jLInvIntL : 𝓞 L := ⟨W.j_L⁻¹, W.j_L_inv_integral⟩

@[simp]
lemma coe_jLInvIntL : (W.jLInvIntL : L) = W.j_L⁻¹ := rfl

lemma j_L_ne_zero : W.j_L ≠ 0 := by
  intro h0
  obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
  simpa [h0] using W.im_pos_j_L φ

lemma star_jLInvIntL : star W.jLInvIntL = -W.jLInvIntL := by
  apply NumberField.RingOfIntegers.ext
  change star W.j_L⁻¹ = -W.j_L⁻¹
  rw [star_inv₀, W.star_j_L, inv_neg]

/-- `j_L⁻¹` viewed as an integer in `𝓞 E`. -/
def jLInvInt : 𝓞 E := algebraMap (𝓞 L) (𝓞 E) W.jLInvIntL

@[simp]
lemma coe_jLInvInt : (W.jLInvInt : E) = algebraMap L E W.j_L⁻¹ := rfl

lemma jLInvInt_ne_zero : W.jLInvInt ≠ 0 := by
  intro h0
  have h1 : (W.jLInvInt : E) = 0 := congrArg Subtype.val h0
  rw [coe_jLInvInt, map_eq_zero_iff (algebraMap L E) (algebraMap L E).injective] at h1
  exact inv_ne_zero W.j_L_ne_zero h1

lemma star_jLInvInt : star W.jLInvInt = -W.jLInvInt := by
  apply NumberField.RingOfIntegers.ext
  change star (algebraMap L E W.j_L⁻¹) = -(algebraMap L E W.j_L⁻¹)
  rw [← map_star_CM, star_inv₀, W.star_j_L, inv_neg, map_neg]

/-- Purely imaginary different multiple
`ϖ_{E_W} = c_{F,M'} · differentGenPhase · P'(ζ) · j_L⁻¹ ∈ 𝓞 E`.
No principal-different hypothesis on `E` is required. -/
def deltaE : 𝓞 E :=
  (W.cFM : 𝓞 E) * (W.differentGenPhase * (W.relDifferentGen * W.jLInvInt))

lemma deltaE_def :
    W.deltaE = (W.cFM : 𝓞 E) * (W.differentGenPhase * (W.relDifferentGen * W.jLInvInt)) := rfl

lemma deltaE_ne_zero : W.deltaE ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.2 W.cFM_pos.ne')
    (mul_ne_zero W.isUnit_differentGenPhase.ne_zero
      (mul_ne_zero (NumberField.RingOfIntegers.coe_ne_zero_iff.1 W.relDifferentGen_ne_zero)
        W.jLInvInt_ne_zero))

/-- `deltaE` is purely imaginary (`star deltaE = -deltaE`). -/
lemma star_deltaE : star W.deltaE = -W.deltaE := by
  rw [deltaE_def, star_mul', star_natCast, ← mul_assoc, star_mul',
    W.star_differentGenPhase_mul_relDifferentGen, W.star_jLInvInt, mul_neg, mul_neg, mul_assoc]

/-- `deltaE` lies in `𝔇_{E/ℚ}` (`differentIdeal ℤ (𝓞 E)`). -/
lemma deltaE_mem_differentIdeal : W.deltaE ∈ differentIdeal ℤ (𝓞 E) := by
  have heq : W.deltaE = W.differentGenPhase *
      ((W.cFM : 𝓞 E) * W.relDifferentGen * W.jLInvInt) := by
    rw [deltaE_def]; ring
  rw [heq]
  exact (differentIdeal ℤ (𝓞 E)).mul_mem_left W.differentGenPhase W.imagGen_mem_different

/-- At every infinite place `v` of `E`,
`v(deltaE) = c_{F,M'} · v(P'(ζ)) · (v|_{L})(j_L⁻¹)`. -/
lemma infinitePlace_apply_deltaE (v : InfinitePlace E) :
    v (W.deltaE : E) =
      (W.cFM : ℝ) * v (W.relDifferentGen : E) *
        (v.comap (algebraMap L E)) W.j_L⁻¹ := by
  have h_apply (x : E) : v x = ‖W.T_E.Φ v x‖ := by
    rw [← InfinitePlace.apply, W.T_E.mk_Φ]
  have h_applyL (y : L) :
      (v.comap (algebraMap L E)) y = ‖W.T_L.Φ (v.comap (algebraMap L E)) y‖ := by
    rw [← InfinitePlace.apply, W.T_L.mk_Φ]
  have h_jL : ‖W.T_E.Φ v (algebraMap L E W.j_L⁻¹)‖ =
      ‖W.T_L.Φ (v.comap (algebraMap L E)) W.j_L⁻¹‖ := by
    rw [W.isInduced.apply]
  have hcoe : (W.deltaE : E) = (W.cFM : E) *
      ((W.differentGenPhase : E) * ((W.relDifferentGen : E) * (W.jLInvInt : E))) := by
    rw [deltaE_def]
    push_cast
    rfl
  rw [h_apply, h_apply, h_applyL, hcoe]
  simp only [map_mul, norm_mul, map_natCast, Complex.norm_natCast,
    W.norm_Φ_differentGenPhase, one_mul, coe_jLInvInt, h_jL]
  ring

/-- The integral excess ideal `u_f` such that `(deltaE) = 𝔇_{E/ℚ} · u_f`. -/
def excessIdeal : Ideal (𝓞 E) :=
  (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr W.deltaE_mem_differentIdeal)).choose

lemma span_deltaE_eq_different_mul_excessIdeal :
    span {W.deltaE} = differentIdeal ℤ (𝓞 E) * W.excessIdeal :=
  (Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr
    W.deltaE_mem_differentIdeal)).choose_spec

lemma excessIdeal_ne_bot : W.excessIdeal ≠ ⊥ := by
  intro hbot
  have h0 : span {W.deltaE} = ⊥ := by
    rw [W.span_deltaE_eq_different_mul_excessIdeal, hbot, mul_bot]
  exact W.deltaE_ne_zero (Ideal.span_singleton_eq_bot.mp h0)

lemma one_le_absNorm_excessIdeal : 1 ≤ Ideal.absNorm W.excessIdeal :=
  Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp W.excessIdeal_ne_bot)

/-- The root-discriminant excess factor `μ = N(u_f)^{1/(2f)} ≥ 1`. -/
def excessFactor : ℝ :=
  (Ideal.absNorm W.excessIdeal : ℝ) ^ ((1 : ℝ) / (2 * Core.numInfPlaces E))

lemma one_le_excessFactor : 1 ≤ W.excessFactor := by
  refine Real.one_le_rpow (Nat.one_le_cast.mpr W.one_le_absNorm_excessIdeal) ?_
  positivity

lemma excessFactor_pos : 0 < W.excessFactor :=
  lt_of_lt_of_le zero_lt_one W.one_le_excessFactor

/-- **Exact product identity:**
`∏_{v ∈ Φ_E} v(deltaE) = (μ · rd(E)) ^ f`, where `μ = excessFactor = N(u_f)^{1/(2f)} ≥ 1`. -/
lemma prod_deltaE_eq_excess_mul_rootDiscr_pow :
    ∏ v : InfinitePlace E, v (W.deltaE : E) =
      (W.excessFactor * rootDiscr E) ^ Core.numInfPlaces E := by
  have h_absNorm : Ideal.absNorm (span {W.deltaE}) =
      (NumberField.discr E).natAbs * Ideal.absNorm W.excessIdeal := by
    rw [W.span_deltaE_eq_different_mul_excessIdeal, map_mul, NumberField.absNorm_differentIdeal E]
  have hf_pos : (0 : ℝ) < Core.numInfPlaces E := by
    have : Nonempty (InfinitePlace E) := inferInstance
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h_exc_sq : (W.excessFactor ^ Core.numInfPlaces E) ^ 2 = (Ideal.absNorm W.excessIdeal : ℝ) := by
    have hnn : (0 : ℝ) ≤ Ideal.absNorm W.excessIdeal := Nat.cast_nonneg _
    rw [← pow_mul, excessFactor, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
    have hexp : (1 : ℝ) / (2 * (Core.numInfPlaces E : ℝ)) * ((Core.numInfPlaces E * 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [hf_pos.ne']
    rw [hexp, Real.rpow_one]
  have hv_nonneg (v : InfinitePlace E) : 0 ≤ v (W.deltaE : E) := by
    rw [← W.T_E.mk_Φ v, InfinitePlace.apply]
    exact norm_nonneg _
  rw [← sq_eq_sq₀ (prod_nonneg fun v _ ↦ hv_nonneg v)
    (pow_pos (mul_pos W.excessFactor_pos (rootDiscr_pos E)) _).le]
  calc (∏ v : InfinitePlace E, v (W.deltaE : E)) ^ 2
      = |(Algebra.norm ℚ (W.deltaE : E) : ℝ)| := by
        simpa [prod_pow] using InfinitePlace.prod_eq_abs_norm (W.deltaE : E)
    _ = ((Ideal.absNorm (span {W.deltaE}) : ℕ) : ℝ) := by
        have h1 : (Ideal.absNorm (span {W.deltaE}) : ℤ) = |Algebra.norm ℤ W.deltaE| := by
          rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs]
        have h2 : ((Ideal.absNorm (span {W.deltaE}) : ℕ) : ℝ) = |(Algebra.norm ℤ W.deltaE : ℝ)| := by
          exact_mod_cast h1
        have h3 : (Algebra.norm ℚ (W.deltaE : E) : ℝ) = (Algebra.norm ℤ W.deltaE : ℝ) := by
          exact_mod_cast (Algebra.coe_norm_int W.deltaE).symm
        rw [h2, h3]
    _ = |(NumberField.discr E : ℝ)| * (Ideal.absNorm W.excessIdeal : ℝ) := by
        have hd : ((NumberField.discr E).natAbs : ℝ) = |(NumberField.discr E : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [h_absNorm, Nat.cast_mul, hd]
    _ = (rootDiscr E ^ Core.numInfPlaces E) ^ 2 * (W.excessFactor ^ Core.numInfPlaces E) ^ 2 := by
        rw [abs_discr_eq_rootDiscr_pow, h_exc_sq]
    _ = ((W.excessFactor * rootDiscr E) ^ Core.numInfPlaces E) ^ 2 := by
        rw [mul_pow, mul_pow, mul_comm]

/-! ### Section 4: Unramified primes off `conductor` -/

section Unramified

variable {p : ℕ} [hp : Fact p.Prime] {w : FinPlace E}

/-- If `p ∤ conductor` is prime and `w` lies above `p`, then `p ∉ w ^ 2`. -/
lemma natCast_notMem_sq (hp_mem : (p : 𝓞 E) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ W.conductor) :
    (p : 𝓞 E) ∉ w.asIdeal ^ 2 := by
  refine fun h_sq ↦ hp_not_dvd ((w.natCast_mem_iff_dvd hp_mem).1 ?_)
  exact le_of_dvd (dvd_differentIdeal_of_mem_sq h_sq) W.conductor_mem_differentIdeal

/-- If `p ∤ conductor` is prime and `w` lies above `p`, then `v_w(p) = exp (-1)`. -/
lemma intValuation_natCast_eq_exp_neg_one (hp_mem : (p : 𝓞 E) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ W.conductor) :
    w.intValuation p = WithZero.exp (-1) := by
  have mult : multiplicity w.asIdeal (span {(p : 𝓞 E)}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using hp_mem)
      (by simpa using W.natCast_notMem_sq hp_mem hp_not_dvd)
  simp [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity,
    hp.out.ne_zero, mult]

end Unramified

end TowerDatum

/-! ## Section 5: Non-Galois per-`ιₚ` Frobenius crossing-set API -/

section NonGaloisCrossing

/-- Abstract per-`ιₚ` Frobenius action on all complex embeddings `Emb = (E ↪ ℂ)` of a (not
necessarily Galois) CM field `E`, supporting both unramified (`e ≥ 1`) and mixed ramified (`e ≥ 0`)
crossing exponents. -/
structure FrobCrossingContext (Emb : Type*) [Fintype Emb] [DecidableEq Emb] where
  /-- Complex conjugation on `Emb`. -/
  conjEmb : Equiv.Perm Emb
  /-- `conjEmb` is an involution. -/
  conjEmb_involutive : ∀ x, conjEmb (conjEmb x) = x
  /-- `conjEmb` has no fixed points (`E` is totally complex). -/
  conjEmb_ne : ∀ x, conjEmb x ≠ x
  /-- The chosen CM type `Φ ⊆ Emb` (selecting one from each `{x, conjEmb x}` pair). -/
  inCMType : Emb → Prop
  /-- Decidability of membership in `Φ`. -/
  decInCMType : DecidablePred inCMType
  /-- Every pair `{x, conjEmb x}` meets `Φ` in a unique element. -/
  inCMType_xor : ∀ x, inCMType x ↔ ¬ inCMType (conjEmb x)
  /-- The `ιₚ`-Frobenius permutation `F_{ιₚ}` on `Emb` (commuting with `conjEmb`). -/
  frob : Equiv.Perm Emb
  /-- `conjEmb` commutes with `frob`. -/
  conjEmb_comm_frob : ∀ x, conjEmb (frob x) = frob (conjEmb x)

attribute [instance] FrobCrossingContext.decInCMType

namespace FrobCrossingContext

variable {Emb : Type*} [Fintype Emb] [DecidableEq Emb] (C : FrobCrossingContext Emb)

/-- The crossing partner `partner_{ιₚ}(e, τ) = c ∘ F_{ιₚ}^e ∘ τ`. -/
def crossingPartner (e : ℕ) (τ : Emb) : Emb :=
  C.conjEmb ((C.frob ^ e) τ)

/-- The crossing set `Cr_{ιₚ}(τ)` of exponents `e ∈ {1, ..., orderOf frob}` for which
`c ∘ F_{ιₚ}^e ∘ τ ∈ Φ`, allowing both odd AND even `e`. -/
def crossingExponents (τ : Emb) : Finset ℕ :=
  (Finset.Icc 1 (orderOf C.frob)).filter fun e ↦ C.inCMType (C.crossingPartner e τ)

lemma mem_crossingExponents_iff {τ : Emb} {e : ℕ} :
    e ∈ C.crossingExponents τ ↔
      1 ≤ e ∧ e ≤ orderOf C.frob ∧ C.inCMType (C.crossingPartner e τ) := by
  simp [crossingExponents, and_assoc]

/-- For every fixed exponent `e`, `τ ↦ crossingPartner e τ` is injective. -/
lemma crossingPartner_injective (e : ℕ) : Function.Injective (C.crossingPartner e) :=
  C.conjEmb.injective.comp (C.frob ^ e).injective

/-- For `e ∈ crossingExponents τ`, `crossingPartner e τ` lies in `Φ` while `F^e τ` lies in `Φ̄`. -/
lemma crossingPartner_inCMType {τ : Emb} {e : ℕ} (he : e ∈ C.crossingExponents τ) :
    C.inCMType (C.crossingPartner e τ) ∧ ¬ C.inCMType ((C.frob ^ e) τ) := by
  have h1 : C.inCMType (C.crossingPartner e τ) := (C.mem_crossingExponents_iff.1 he).2.2
  refine ⟨h1, ?_⟩
  rw [C.inCMType_xor]
  exact not_not.mpr h1

/-- Mixed ramified-fiber partner set (`e ≥ 0`, including `e = 0` for `p = p_δ`). -/
def ramifiedCrossingExponents (τ : Emb) : Finset ℕ :=
  (Finset.range (orderOf C.frob)).filter fun e ↦ C.inCMType (C.crossingPartner e τ)

lemma mem_ramifiedCrossingExponents_iff {τ : Emb} {e : ℕ} :
    e ∈ C.ramifiedCrossingExponents τ ↔
      e < orderOf C.frob ∧ C.inCMType (C.crossingPartner e τ) := by
  simp [ramifiedCrossingExponents]

end FrobCrossingContext

end NonGaloisCrossing

end New.Tower
