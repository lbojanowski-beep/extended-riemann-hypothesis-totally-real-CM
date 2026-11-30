module

import TauCeti.NumberTheory.Cyclotomic.Irreducible
public import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.RingTheory.Trace.Basic
public import Lib.ClassField.Places.DecompositionCyclotomic
public import Lib.General.NumberTheory.ImaginaryQuadraticField
public import Lib.General.NumberTheory.EmbeddingsAndDifferent
public import Lib.General.NumberTheory.CMFields
public import Lib.Cyclotomic.OddSha
public import Lib.ClassField.RelativeDifferent
import Lib.ClassField.Places.ProfiniteGalois

/-!
# The non-Galois `g = 1` parameters `(M', q₀, d)`, the CM field `E = K · M'(ζ_{q₁})`, and its places

Fix a finite extension `M' ⊆ ℂ` of `ℚ` (totally real or CM, NOT assumed Galois), a modulus `q₀`
satisfying `(Q*)` (`18480 ∣ q₀`, `rad(disc M') ∣ q₀`, every abelian subfield of `(M')^gal` inside
`ℚ(ζ_{q₀/2})`), and a prime `d ≡ q₀/2 - 1 mod q₀`. Let `K = ℚ(√-d)`, `M'' = M'(ζ_{q₀})`,
`N = M'(ζ_{q₁})`, and `E = K · N = K · M'(ζ_{q₁})`, with `q₁ = q₀ * towerDeg s`.

Unlike the cyclotomic abelian setting, `E/ℚ` is NOT assumed abelian and its infinite places `P.Φ s` do
NOT carry a `CommGroup` structure. Instead, restriction `resM'' : P.Φ s → (P.M'' →ₐ[ℚ] ℂ)` fibers
`P.Φ s` uniformly into fibres of size `towerDeg s` (torsors for `A = Gal(ℚ(ζ_{q₁})/ℚ(ζ_{q₀}))`),
with `a`-places over `ν₀''` (the inclusion `M'' ↪ ℂ`) and `c`-places over `conjM'' ν₀''`.

## Main definitions and results

* `New.General.FieldData`, `New.General.ParametersCore`, `New.General.Parameters`: the fixed data (independent of
  the prime `d`) and the parameters `(FieldData, d)` of the uniform `g = 1` argument.
* `New.IsSplitCompletely`: complete splitting (`w.q = p` and `p ∉ w^2` for all `w ∣ p`).
* `New.Parameters.E`, `New.Parameters.M''`, `New.Parameters.N`, `New.Parameters.E₀`,
  `New.Parameters.N_gal`, `New.Parameters.E_gal`: the field tower inside `ℂ`.
* `New.Parameters.instCMTypeE`: canonical CM type of `E` induced from `K = ℚ(√-d)`.
* `New.Parameters.numInfPlaces_E`: `Core.numInfPlaces (P.E s) = towerDeg s * P.degM''`.
* `New.Parameters.resM''`, `New.Parameters.resCyclo`, `New.Parameters.resTwoPow`,
  `New.Parameters.aPlaces`, `New.Parameters.cPlaces`: `CommGroup`-free fibre structure and
  cyclotomic coordinates.
* `New.Parameters.exists_zeta_pow_eq`, `New.Parameters.norm_zeta_eq_one`,
  `New.Parameters.prod_phi_eq_norm`, `New.Parameters.coe_trace_eq_sum`: roots of unity, norms,
  and traces from `E` to `K`.

## Relation to the literature

Implements the non-Galois `F = ℚ` field tower where `M'' / ℚ(ζ_{q₀})` is unramified at all
finite places (satisfied by all odd-squarefree-discriminant `S_n` fields via Abhyankar's lemma),
preserving principal different in `E` while using the relative-different construction.
-/

@[expose] public section
open New

noncomputable section

/-! ## Cyclotomic subfields of `ℂ`, global conjugation, and commutator disjointness -/

section Helpers

open NumberField Polynomial IsCyclotomicExtension IntermediateField Complex NeZero

namespace New.General

/-- Complex conjugation on `ℂ` as a `ℚ`-algebra automorphism. -/
def conjAutℚ : ℂ ≃ₐ[ℚ] ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := star_star
  right_inv := star_star
  map_mul' := map_mul (starRingEnd ℂ)
  map_add' := map_add (starRingEnd ℂ)
  commutes' q := by
    change starRingEnd ℂ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q
    simp

@[simp]
lemma conjAutℚ_apply (z : ℂ) : conjAutℚ z = star z := rfl

@[simp]
lemma conjAutℚ_symm : conjAutℚ.symm = conjAutℚ := by
  ext z
  rfl

/-- The primitive `n`-th root of unity `exp (2 π i / n)` in `ℂ`. -/
def zetaℂ (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma isPrimitiveRoot_zetaℂ (n : ℕ) [NeZero n] : IsPrimitiveRoot (zetaℂ n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

/-- The cyclotomic subfield `ℚ(exp (2 π i / n))` inside `ℂ`. -/
def cycloField_ℂ (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaℂ n}

lemma zetaℂ_mem_cycloField_ℂ (n : ℕ) : zetaℂ n ∈ cycloField_ℂ n :=
  IntermediateField.subset_adjoin ℚ {zetaℂ n} (Set.mem_singleton _)

lemma isPrimitiveRoot_zetaℂ_in (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (⟨zetaℂ n, zetaℂ_mem_cycloField_ℂ n⟩ : cycloField_ℂ n) n :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaℂ n)

instance instIsCyclotomicExtensionCycloFieldℂ (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (cycloField_ℂ n) :=
  (isPrimitiveRoot_zetaℂ n).intermediateField_adjoin_isCyclotomicExtension ℚ

instance instFiniteDimensionalCycloFieldℂ (n : ℕ) [NeZero n] :
    FiniteDimensional ℚ (cycloField_ℂ n) :=
  IsCyclotomicExtension.finite {n} ℚ (cycloField_ℂ n)

instance instNumberFieldCycloFieldℂ (n : ℕ) [NeZero n] : NumberField (cycloField_ℂ n) where

instance instIsAbelianGaloisCycloFieldℂ (n : ℕ) [NeZero n] :
    IsAbelianGalois ℚ (cycloField_ℂ n) :=
  IsCyclotomicExtension.isAbelianGalois {n} ℚ (cycloField_ℂ n)

lemma cycloField_ℂ_le_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    cycloField_ℂ m ≤ cycloField_ℂ n := by
  obtain ⟨k, rfl⟩ := h
  rw [cycloField_ℂ, IntermediateField.adjoin_le_iff]
  rintro _ rfl
  have hk_eq : zetaℂ m = zetaℂ (m * k) ^ k := by
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (NeZero.ne (m * k)))
    simp only [zetaℂ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp [hm, hk]
  rw [hk_eq]
  exact pow_mem (zetaℂ_mem_cycloField_ℂ (m * k)) k

lemma finrank_cycloField_ℂ (n : ℕ) [NeZero n] :
    Module.finrank ℚ (cycloField_ℂ n) = n.totient :=
  IsCyclotomicExtension.Rat.finrank n (cycloField_ℂ n)

/-- A subfield `L` of `ℂ` has a global complex conjugation if every `x ∈ L` has an element `y ∈ L`
mapping to `star (φ x)` under every ring embedding `φ : L →+* ℂ`. -/
def HasGlobalConj (L : IntermediateField ℚ ℂ) : Prop :=
  ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)

lemma hasGlobalConj_of_isTotallyReal (L : IntermediateField ℚ ℂ) [NumberField L]
    [IsTotallyReal L] : HasGlobalConj L := by
  intro x
  refine ⟨x, fun φ ↦ ?_⟩
  have hreal : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
  exact (RingHom.congr_fun hreal x).symm

lemma hasGlobalConj_of_isCMField (L : IntermediateField ℚ ℂ) [NumberField L]
    [IsCMField L] : HasGlobalConj L := by
  intro x
  exact ⟨star x, fun φ ↦ map_star_complex φ x⟩

/-- The elements of an intermediate field `L` admitting a global conjugate form a subfield of `L`. -/
private def globalConjSubfield (L : IntermediateField ℚ ℂ) : IntermediateField ℚ L where
  carrier := {x : L | ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)}
  mul_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨y₁ * y₂, fun φ ↦ by rw [map_mul, hy₁, hy₂, map_mul, star_mul']⟩
  one_mem' := ⟨1, fun φ ↦ by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨y₁ + y₂, fun φ ↦ by rw [map_add, hy₁, hy₂, map_add, star_add]⟩
  zero_mem' := ⟨0, fun φ ↦ by simp⟩
  inv_mem' := by
    rintro x ⟨y, hy⟩
    exact ⟨y⁻¹, fun φ ↦ by rw [map_inv₀, map_inv₀, hy, star_inv₀]⟩
  algebraMap_mem' q := ⟨algebraMap ℚ L q, fun φ ↦ by simp [map_ratCast]⟩

lemma hasGlobalConj_cycloField_ℂ (n : ℕ) [NeZero n] : HasGlobalConj (cycloField_ℂ n) := by
  let S : IntermediateField ℚ ℂ := (globalConjSubfield (cycloField_ℂ n)).map (cycloField_ℂ n).val
  have hS : cycloField_ℂ n ≤ S := by
    rw [cycloField_ℂ, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    refine ⟨⟨zetaℂ n, zetaℂ_mem_cycloField_ℂ n⟩,
      ⟨⟨zetaℂ n, zetaℂ_mem_cycloField_ℂ n⟩⁻¹, fun φ ↦ ?_⟩, rfl⟩
    have hprim : IsPrimitiveRoot (φ ⟨zetaℂ n, zetaℂ_mem_cycloField_ℂ n⟩) n :=
      (isPrimitiveRoot_zetaℂ_in n).map_of_injective φ.injective
    have hnorm : ‖φ ⟨zetaℂ n, zetaℂ_mem_cycloField_ℂ n⟩‖ = 1 :=
      hprim.norm'_eq_one NeZero.out
    rw [map_inv₀, Complex.inv_eq_conj hnorm, Complex.star_def]
  intro x
  obtain ⟨x', hx', hxx'⟩ := hS x.2
  exact Subtype.ext hxx' ▸ hx'

lemma HasGlobalConj.sup {L₁ L₂ : IntermediateField ℚ ℂ}
    (h₁ : HasGlobalConj L₁) (h₂ : HasGlobalConj L₂) : HasGlobalConj (L₁ ⊔ L₂) := by
  let S : IntermediateField ℚ ℂ := (globalConjSubfield (L₁ ⊔ L₂)).map (L₁ ⊔ L₂).val
  have hS₁ : L₁ ≤ S := by
    intro a ha
    obtain ⟨b, hb⟩ := h₁ ⟨a, ha⟩
    refine ⟨⟨a, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) ha⟩,
      ⟨⟨b.1, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) b.2⟩, fun φ ↦ ?_⟩, rfl⟩
    exact hb (φ.comp (IntermediateField.inclusion le_sup_left).toRingHom)
  have hS₂ : L₂ ≤ S := by
    intro a ha
    obtain ⟨b, hb⟩ := h₂ ⟨a, ha⟩
    refine ⟨⟨a, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) ha⟩,
      ⟨⟨b.1, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) b.2⟩, fun φ ↦ ?_⟩, rfl⟩
    exact hb (φ.comp (IntermediateField.inclusion le_sup_right).toRingHom)
  have hsup : L₁ ⊔ L₂ ≤ S := sup_le hS₁ hS₂
  intro x
  obtain ⟨x', hx', hxx'⟩ := hsup x.2
  exact Subtype.ext hxx' ▸ hx'

lemma HasGlobalConj.normalClosure {L : IntermediateField ℚ ℂ} (hL : HasGlobalConj L) :
    HasGlobalConj (IntermediateField.normalClosure ℚ L ℂ) := by
  set L_gal : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ L ℂ
  let S : IntermediateField ℚ ℂ := (globalConjSubfield L_gal).map L_gal.val
  have hS : L_gal ≤ S := by
    dsimp only [L_gal]
    rw [normalClosure_def, iSup_le_iff]
    intro σ a ha
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, hy⟩ := hL x
    have hmem (z : L) : σ z ∈ L_gal :=
      (le_iSup (fun τ : L →ₐ[ℚ] ℂ ↦ τ.fieldRange) σ : σ.fieldRange ≤ L_gal) ⟨z, rfl⟩
    refine ⟨⟨σ x, hmem x⟩, ⟨⟨σ y, hmem y⟩, fun φ ↦ ?_⟩, rfl⟩
    exact hy (φ.comp (σ.codRestrict L_gal.toSubalgebra hmem).toRingHom)
  intro x
  obtain ⟨x', hx', hxx'⟩ := hS x.2
  exact Subtype.ext hxx' ▸ hx'

/-- If `L : IntermediateField ℚ ℂ` is finite-dimensional over `ℚ`, its normal closure in `ℂ` is
normal (hence Galois) over `ℚ`. -/
lemma normal_normalClosure_complex (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    Normal ℚ ↥(IntermediateField.normalClosure ℚ L ℂ) := by
  rw [Algebra.IsAlgebraic.normalClosure_eq_iSup_adjoin_of_splits (fun x ↦ IsAlgClosed.splits _)]
  exact IntermediateField.normal_iSup (h := fun x ↦
    Normal.of_isSplittingField
      (hFEp := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)))

/-- Every quadratic subfield `QuadField d` is abelian Galois over `ℚ`. -/
instance instIsAbelianGaloisQuadField (d : ℕ) [PrimeSevenModEight d] :
    IsAbelianGalois ℚ (QuadField d) := by
  have hnorm : Normal ℚ (QuadField d) := by
    have hsplit : IntermediateField.normalClosure ℚ (QuadField d) ℂ = QuadField d := by
      apply le_antisymm
      · rw [normalClosure_def, iSup_le_iff]
        intro σ a ⟨x, hx⟩
        rw [← hx]
        have hgen : σ (QuadField.sqrtNegD d) ∈ QuadField d := by
          have hsq : (σ (QuadField.sqrtNegD d)) ^ 2 = -(d : ℂ) := by
            have h1 : (QuadField.sqrtNegD d) ^ 2 = -(d : QuadField d) := QuadField.sqrtNegD_sq d
            simpa [← map_pow] using congrArg σ h1
          have hfac : (σ (QuadField.sqrtNegD d) - (QuadField.sqrtNegD d : ℂ)) *
              (σ (QuadField.sqrtNegD d) + (QuadField.sqrtNegD d : ℂ)) = 0 := by
            have h2 : ((QuadField.sqrtNegD d : ℂ)) ^ 2 = -(d : ℂ) := by
              simpa [← map_pow] using congrArg (QuadField d).val (QuadField.sqrtNegD_sq d)
            linear_combination hsq - h2
          rcases mul_eq_zero.1 hfac with h | h
          · rw [sub_eq_zero.1 h]
            exact (QuadField.sqrtNegD d).2
          · rw [eq_neg_of_add_eq_zero_left h]
            exact neg_mem (QuadField.sqrtNegD d).2
        let S : IntermediateField ℚ ℂ := (QuadField d).comap σ |>.map (QuadField d).val
        have hle : QuadField d ≤ S := by
          rw [QuadField, IntermediateField.adjoin_le_iff]
          rintro _ rfl
          exact ⟨QuadField.sqrtNegD d, hgen, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hle x.2
        have : y = x := Subtype.ext hyx
        exact this ▸ hy
      · exact IntermediateField.le_normalClosure (QuadField d)
    have hnc : Normal ℚ ↥(IntermediateField.normalClosure ℚ (QuadField d) ℂ) :=
      normal_normalClosure_complex (QuadField d)
    exact hsplit ▸ hnc
  have : IsGalois ℚ (QuadField d) := { }
  have hcard : Nat.card Gal(QuadField d / ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, QuadField.finrank_eq_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic Gal(QuadField d / ℚ) := isCyclic_of_prime_card hcard
  exact IsAbelianGalois.of_isCyclic ℚ (QuadField d)

/-- If `K₁, K₂ : IntermediateField ℚ ℂ` are finite-dimensional over `ℚ`, so is `K₁ ⊔ K₂`. -/
lemma finiteDimensional_sup (K₁ K₂ : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K₁] [FiniteDimensional ℚ K₂] :
    FiniteDimensional ℚ ↥(K₁ ⊔ K₂) :=
  IntermediateField.finiteDimensional_sup K₁ K₂

/-- Key commutator disjointness lemma: if `M̃ / ℚ` is finite Galois, `A / ℚ` is finite abelian
Galois, and every abelian subfield of `M̃` lies in `A`, then every abelian subfield of `M̃ ⊔ A`
lies in `A`. -/
lemma abelianSubfield_sup_le {Mtilde A B : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ Mtilde] [IsGalois ℚ Mtilde]
    [FiniteDimensional ℚ A] [IsAbelianGalois ℚ A]
    [FiniteDimensional ℚ B] [IsAbelianGalois ℚ B]
    (hM : ∀ (K₀ : IntermediateField ℚ ℂ), FiniteDimensional ℚ K₀ → IsAbelianGalois ℚ K₀ →
      K₀ ≤ Mtilde → K₀ ≤ A)
    (hB : B ≤ Mtilde ⊔ A) : B ≤ A := by
  set L : IntermediateField ℚ ℂ := Mtilde ⊔ A
  have : FiniteDimensional ℚ L := finiteDimensional_sup Mtilde A
  have : IsGalois ℚ L := by
    have : Normal ℚ L := IntermediateField.normal_sup (F := ℚ) (K := ℂ) Mtilde A
    exact { }
  let A_L : IntermediateField ℚ L := A.comap L.val
  let B_L : IntermediateField ℚ L := B.comap L.val
  suffices hfix : A_L.fixingSubgroup ≤ B_L.fixingSubgroup by
    have hle : B_L ≤ A_L := by
      have h1 : IntermediateField.fixedField A_L.fixingSubgroup = A_L :=
        IsGalois.fixedField_fixingSubgroup A_L
      have h2 : IntermediateField.fixedField B_L.fixingSubgroup = B_L :=
        IsGalois.fixedField_fixingSubgroup B_L
      rw [← h1, ← h2]
      exact IntermediateField.fixedField_antitone hfix
    intro x hx
    exact hle (x := ⟨x, hB hx⟩) hx
  intro τ hτ
  let _ : Algebra Mtilde L := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower ℚ Mtilde L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A L := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower ℚ A L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra B L := (IntermediateField.inclusion hB).toAlgebra
  have : IsScalarTower ℚ B L := IsScalarTower.of_algebraMap_eq' rfl
  let resM : Gal(L/ℚ) →* Gal(Mtilde/ℚ) := AlgEquiv.restrictNormalHom Mtilde
  let resA : Gal(L/ℚ) →* Gal(A/ℚ) := AlgEquiv.restrictNormalHom A
  let resB : Gal(L/ℚ) →* Gal(B/ℚ) := AlgEquiv.restrictNormalHom B
  have hcomm_to_comm {H : Type} [Group H] [IsMulCommutative H] (f : Gal(L/ℚ) →* H)
      {g : Gal(L/ℚ)} (hg : g ∈ commutator Gal(L/ℚ)) : f g = 1 := by
    have hle : commutator Gal(L/ℚ) ≤ f.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨u, v, rfl⟩
      change f (u * v * u⁻¹ * v⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv,
        IsMulCommutative.is_comm.comm (f u) (f v), mul_assoc (f v), mul_inv_cancel,
        mul_one, mul_inv_cancel]
    exact hle hg
  let Mab' : IntermediateField ℚ Mtilde :=
    IntermediateField.fixedField (commutator Gal(Mtilde/ℚ))
  let Mab : IntermediateField ℚ ℂ := Mab'.map Mtilde.val
  have hMab_le_M : Mab ≤ Mtilde := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hMab_fin : FiniteDimensional ℚ Mab :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hMab_le_M).toLinearMap
      (IntermediateField.inclusion hMab_le_M).injective
  have hMab'_ab : IsAbelianGalois ℚ Mab' := by
    have : IsGalois ℚ Mab' := IsGalois.of_fixedField_normal_subgroup (commutator Gal(Mtilde/ℚ))
    have : IsMulCommutative Gal(Mab'/ℚ) := by
      refine .of_comm fun a b ↦ ?_
      obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := Mab') Mtilde a
      obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := Mab') Mtilde b
      rw [← map_mul, ← map_mul]
      let resMab : Gal(Mtilde/ℚ) →* Gal(Mab'/ℚ) := AlgEquiv.restrictNormalHom Mab'
      have hfr : (IsScalarTower.toAlgHom ℚ ↥Mab' ↥Mtilde).fieldRange = Mab' := by
        ext x
        exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
      have hker : a' * b' * (b' * a')⁻¹ ∈ resMab.ker := by
        rw [AlgEquiv.ker_restrictNormalHom, hfr,
          show Mab'.fixingSubgroup = commutator Gal(Mtilde/ℚ) from
            IntermediateField.fixingSubgroup_fixedField (commutator Gal(Mtilde/ℚ)),
          commutator_eq_closure]
        have heq : a' * b' * (b' * a')⁻¹ = a' * b' * a'⁻¹ * b'⁻¹ := by group
        rw [heq]
        exact Subgroup.subset_closure ⟨a', b', rfl⟩
      exact eq_of_mul_inv_eq_one (by simpa [resMab, MonoidHom.mem_ker] using hker)
    exact { }
  have hMab_ab : IsAbelianGalois ℚ Mab := by
    let e : Mab' ≃ₐ[ℚ] Mab := Mab'.equivMap Mtilde.val
    exact IsAbelianGalois.of_algHom e.symm.toAlgHom
  have hMab_le_A : Mab ≤ A := hM Mab hMab_fin hMab_ab hMab_le_M
  have hresM_mem : resM τ ∈ commutator Gal(Mtilde/ℚ) := by
    rw [← IntermediateField.fixingSubgroup_fixedField (commutator Gal(Mtilde/ℚ))]
    intro ⟨x, hx⟩
    have hxA : (x : ℂ) ∈ A := hMab_le_A ⟨x, hx, rfl⟩
    have hτx : τ ⟨(x : ℂ), (le_sup_right : A ≤ L) hxA⟩ = ⟨(x : ℂ), (le_sup_right : A ≤ L) hxA⟩ :=
      hτ ⟨⟨(x : ℂ), (le_sup_right : A ≤ L) hxA⟩, hxA⟩
    apply Subtype.ext
    have hres_eq : ((resM τ x : Mtilde) : ℂ) = (τ ⟨(x : ℂ), (le_sup_left : Mtilde ≤ L) x.2⟩ : ℂ) :=
      congrArg Subtype.val (AlgEquiv.restrictNormal_commutes τ Mtilde x)
    exact hres_eq.trans (congrArg Subtype.val hτx)
  have hsurj : Function.Surjective resM := AlgEquiv.restrictNormalHom_surjective L
  have hmap_comm : Subgroup.map resM (commutator Gal(L/ℚ)) = commutator Gal(Mtilde/ℚ) := by
    rw [commutator_eq_closure, commutator_eq_closure, MonoidHom.map_closure]
    congr 1
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, v, rfl⟩, rfl⟩
      exact ⟨resM u, resM v, by simp [commutatorElement_def]⟩
    · rintro ⟨u, v, rfl⟩
      obtain ⟨u', rfl⟩ := hsurj u
      obtain ⟨v', rfl⟩ := hsurj v
      exact ⟨u' * v' * u'⁻¹ * v'⁻¹, ⟨u', v', rfl⟩, by simp [commutatorElement_def]⟩
  obtain ⟨σ, hσ_mem, hσ_eq⟩ : ∃ σ ∈ commutator Gal(L/ℚ), resM σ = resM τ := by
    rw [← hmap_comm] at hresM_mem
    exact hresM_mem
  have hresA_eq : resA σ = resA τ := by
    rw [hcomm_to_comm resA hσ_mem]
    symm
    ext ⟨a, ha⟩
    have hτa : τ ⟨a, (le_sup_right : A ≤ L) ha⟩ = ⟨a, (le_sup_right : A ≤ L) ha⟩ :=
      hτ ⟨⟨a, (le_sup_right : A ≤ L) ha⟩, ha⟩
    have := congrArg Subtype.val (AlgEquiv.restrictNormal_commutes τ A ⟨a, ha⟩)
    exact this.trans (congrArg Subtype.val hτa)
  have hστ : σ = τ :=
    IntermediateField.restrictNormalHomSupProd_injective Mtilde A (Prod.ext hσ_eq hresA_eq)
  have hresB_one : resB τ = 1 := hστ ▸ hcomm_to_comm resB hσ_mem
  intro ⟨x, hx⟩
  have h1 : algebraMap B L (resB τ ⟨(x : ℂ), hx⟩) = τ (algebraMap B L ⟨(x : ℂ), hx⟩) :=
    AlgEquiv.restrictNormal_commutes τ B ⟨(x : ℂ), hx⟩
  rw [hresB_one, AlgEquiv.one_apply] at h1
  exact (Subtype.ext (congrArg Subtype.val h1)).symm

/-- Galois diamond theorem inside `ℂ`: if `B / ℚ` is finite Galois and `A ⊓ B = C`, then
`[A ⊔ B : ℚ] * [C : ℚ] = [A : ℚ] * [B : ℚ]`. -/
lemma finrank_sup_mul_finrank_inf_eq_of_isGalois {A B C : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] [IsGalois ℚ B]
    (hinf : A ⊓ B = C) :
    Module.finrank ℚ ↥(A ⊔ B) * Module.finrank ℚ C = Module.finrank ℚ A * Module.finrank ℚ B := by
  let _ : Algebra A ↥(A ⊔ B) := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower ℚ A ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra B ↥(A ⊔ B) := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower ℚ B ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra C A := (IntermediateField.inclusion (hinf ▸ inf_le_left)).toAlgebra
  have : IsScalarTower ℚ C A := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra C B := (IntermediateField.inclusion (hinf ▸ inf_le_right)).toAlgebra
  have : IsScalarTower ℚ C B := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra C ↥(A ⊔ B) :=
    (IntermediateField.inclusion ((hinf ▸ inf_le_left).trans le_sup_left)).toAlgebra
  have : IsScalarTower ℚ C ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower C A ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower C B ↥(A ⊔ B) := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional ℚ ↥(A ⊔ B) := finiteDimensional_sup A B
  have : FiniteDimensional C ↥(A ⊔ B) := FiniteDimensional.right ℚ C ↥(A ⊔ B)
  have : FiniteDimensional A ↥(A ⊔ B) := FiniteDimensional.right ℚ A ↥(A ⊔ B)
  have : FiniteDimensional C A := FiniteDimensional.right ℚ C A
  have : FiniteDimensional C B := FiniteDimensional.right ℚ C B
  have : IsGalois C B := IsGalois.tower_top_of_isGalois ℚ C B
  let A_C : IntermediateField C ↥(A ⊔ B) := (IsScalarTower.toAlgHom C A ↥(A ⊔ B)).fieldRange
  let B_C : IntermediateField C ↥(A ⊔ B) := (IsScalarTower.toAlgHom C B ↥(A ⊔ B)).fieldRange
  have hmem_A_C (x : ↥(A ⊔ B)) : x ∈ A_C ↔ (x : ℂ) ∈ A := by
    constructor
    · rintro ⟨a, rfl⟩; exact a.2
    · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
  have hmem_B_C (x : ↥(A ⊔ B)) : x ∈ B_C ↔ (x : ℂ) ∈ B := by
    constructor
    · rintro ⟨b, rfl⟩; exact b.2
    · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
  have hsup_top : B_C ⊔ A_C = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let S : IntermediateField ℚ ℂ := (B_C ⊔ A_C).restrictScalars ℚ |>.map (A ⊔ B).val
    have hA_le : A ≤ S := fun a ha ↦
      ⟨⟨a, (le_sup_left : A ≤ A ⊔ B) ha⟩,
        (le_sup_right : A_C ≤ B_C ⊔ A_C) ((hmem_A_C _).2 ha), rfl⟩
    have hB_le : B ≤ S := fun b hb ↦
      ⟨⟨b, (le_sup_right : B ≤ A ⊔ B) hb⟩,
        (le_sup_left : B_C ≤ B_C ⊔ A_C) ((hmem_B_C _).2 hb), rfl⟩
    obtain ⟨y, hy, hyx⟩ := (sup_le hA_le hB_le) x.2
    exact Subtype.ext hyx ▸ hy
  have hinf_bot : B_C ⊓ A_C = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxB, hxA⟩
    have hxC : (x : ℂ) ∈ C := hinf ▸ ⟨(hmem_A_C x).1 hxA, (hmem_B_C x).1 hxB⟩
    exact IntermediateField.mem_bot.2 ⟨⟨x.1, hxC⟩, rfl⟩
  have heB : B ≃ₐ[C] B_C := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom C B ↥(A ⊔ B))
  have heA : A ≃ₐ[C] A_C := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom C A ↥(A ⊔ B))
  have : IsGalois C B_C := heB.transfer_galois.1 inferInstance
  have : FiniteDimensional C B_C := heB.toLinearEquiv.finiteDimensional
  have : FiniteDimensional C A_C := heA.toLinearEquiv.finiteDimensional
  have : IsGalois A_C ↥(A ⊔ B) := IsGalois.sup_right B_C A_C hsup_top
  have : FiniteDimensional A_C ↥(A ⊔ B) := FiniteDimensional.right C A_C ↥(A ⊔ B)
  have hbij : Function.Bijective (IntermediateField.restrictRestrictAlgEquivMapHom C B_C A_C ↥(A ⊔ B)) :=
    ⟨IntermediateField.restrictRestrictAlgEquivMapHom_injective B_C A_C hsup_top,
      IntermediateField.restrictRestrictAlgEquivMapHom_surjective B_C A_C hinf_bot⟩
  have hcard : Nat.card Gal(↥(A ⊔ B)/A_C) = Nat.card Gal(B_C/C) :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [IsGalois.card_aut_eq_finrank A_C ↥(A ⊔ B), IsGalois.card_aut_eq_finrank C B_C] at hcard
  have hfin_B : Module.finrank C B_C = Module.finrank C B := heB.symm.toLinearEquiv.finrank_eq
  have hfin_A : Module.finrank A_C ↥(A ⊔ B) = Module.finrank A ↥(A ⊔ B) := by
    have : Module.Free C A_C := Module.Free.of_divisionRing C A_C
    have : Module.Free A_C ↥(A ⊔ B) := Module.Free.of_divisionRing A_C ↥(A ⊔ B)
    have : Module.Free C A := Module.Free.of_divisionRing C A
    have : Module.Free A ↥(A ⊔ B) := Module.Free.of_divisionRing A ↥(A ⊔ B)
    have hmul1 := Module.finrank_mul_finrank C A_C ↥(A ⊔ B)
    have hmul2 := Module.finrank_mul_finrank C A ↥(A ⊔ B)
    rw [heA.symm.toLinearEquiv.finrank_eq] at hmul1
    exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := C) (M := A)) (hmul1.trans hmul2.symm)
  have hdeg_eq : Module.finrank A ↥(A ⊔ B) = Module.finrank C B := by omega
  have h1 := Module.finrank_mul_finrank ℚ A ↥(A ⊔ B)
  have h2 := Module.finrank_mul_finrank ℚ C B
  calc Module.finrank ℚ ↥(A ⊔ B) * Module.finrank ℚ C
      = (Module.finrank ℚ A * Module.finrank A ↥(A ⊔ B)) * Module.finrank ℚ C := by rw [h1]
    _ = Module.finrank ℚ A * (Module.finrank ℚ C * Module.finrank C B) := by rw [hdeg_eq]; ring
    _ = Module.finrank ℚ A * Module.finrank ℚ B := by rw [h2]

/-- A rational prime `p` splits completely in a number field `K` if every finite place `w` of `K`
above `p` has residue norm `w.q = p` and is unramified (`p ∉ w ^ 2`). -/
def IsSplitCompletely (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ w : FinPlace K, (p : 𝓞 K) ∈ w.asIdeal → w.q = p ∧ (p : 𝓞 K) ∉ w.asIdeal ^ 2

end New.General

end Helpers

/-! ## The tower degree `towerDeg s`, `FieldData`, `ParametersCore`, and `Parameters` -/

section Parameters

open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative IntermediateField

/-- The number `l₀`: for `s ≥ 1`, the least power of `3` above `27 s`. -/
def New.General.l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

lemma New.General.mul_lt_l₀ (s : ℕ) : 27 * s < New.General.l₀ s := by
  have h_log : s < 3 ^ (Nat.log 3 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  rw [New.General.l₀, pow_add] at *
  omega

lemma New.General.l₀_le_mul {s : ℕ} (hs : s ≠ 0) : New.General.l₀ s ≤ 81 * s := by
  have h_log : 3 ^ Nat.log 3 s ≤ s := Nat.pow_log_le_self 3 hs
  rw [New.General.l₀, pow_add]
  omega

/-- The ratio `q₁ / q₀ = 3 l₀ 2 ^ s`; see `towerDeg_eq`. -/
def New.General.towerDeg (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 5) * 2 ^ s
  deriving NeZero

lemma New.General.towerDeg_eq (s : ℕ) : New.General.towerDeg s = 3 * New.General.l₀ s * 2 ^ s := by
  rw [New.General.towerDeg, New.General.l₀, ← pow_succ']

/-- The fixed data of the uniform `g = 1` argument: a finite Galois extension `M' ⊆ ℂ` of `ℚ`,
totally real or CM, a modulus `q₀` satisfying `(Q*)`, and an integral primitive element `α` of `M'`
whose element discriminant `n₀ = Lib.RelativeDifferent.elementDiscr primitiveElt` has all its prime factors in
`q₀`. None of
these depend on the prime `d`, which grows with the length `x` of the prime sum; so every constant
attached to `FieldData` is uniform in `d` (see `New.General.Parameters.constantBound_congr`). -/
structure New.General.FieldData where
  /-- The base number field `M' ⊆ ℂ`, totally real or CM. -/
  M' : IntermediateField ℚ ℂ
  /-- `M'` is a finite extension of `ℚ`. -/
  finDim_M' : FiniteDimensional ℚ M'
  /-- `M'` is Galois over `ℚ` (for a totally real or CM field `F`, take `M'` a Galois CM field
  containing `F`, as in `Lib.GaloisCMClosure.galoisCM`). -/
  isGalois_M' : IsGalois ℚ M'
  /-- `M'` is totally real or CM. -/
  isTotallyReal_or_isCM : NumberField.IsTotallyReal M' ∨ NumberField.IsCMField M'
  /-- The modulus `q₀`. -/
  q₀ : ℕ
  /-- `q₀` is not zero. -/
  q₀_ne_zero : q₀ ≠ 0
  /-- `q₀` is a multiple of `18480 = 16 · 3 · 5 · 7 · 11`. -/
  dvd_q₀ : 18480 ∣ q₀
  /-- `(Q*)` part 1: every prime dividing `disc M'` divides `q₀`. -/
  discM'_rad_dvd_q₀ :
    have : NumberField M' := ⟨⟩
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr M' → p ∣ q₀
  /-- `(Q*)` part 2: every abelian subfield of `(M')^gal` lies in `ℚ(ζ_{q₀/2})`. -/
  abelianSubfield_le_cyclo :
    ∀ (A : IntermediateField ℚ ℂ), FiniteDimensional ℚ A → IsAbelianGalois ℚ A →
      A ≤ IntermediateField.normalClosure ℚ M' ℂ → A ≤ New.General.cycloField_ℂ (q₀ / 2)
  /-- An integral primitive element `α` of `M'` over `ℚ` (not called `α`, which is the idele of
  the Weil data, `New.General.Parameters.α`). -/
  primitiveElt : 𝓞 M'
  /-- The primitive element generates `M'` over `ℚ`. -/
  adjoin_primitiveElt : Algebra.adjoin ℚ {(primitiveElt : M')} = ⊤
  /-- Every prime dividing the element discriminant `n₀ = |N_{M'/ℚ}(f'(α))|` of `α` divides
  `q₀`. -/
  n₀_rad_dvd_q₀ :
    have : NumberField M' := ⟨⟩
    ∀ p : ℕ, p.Prime → p ∣ Lib.RelativeDifferent.elementDiscr primitiveElt → p ∣ q₀

attribute [instance] New.General.FieldData.finDim_M'

namespace New.General.FieldData

variable (P : FieldData)

instance : NumberField P.M' where

instance : NeZero P.q₀ := ⟨P.q₀_ne_zero⟩

/-- The element discriminant `n₀ = |N_{M'/ℚ}(f'(α))|` of the primitive element `α` of `M'`, where
`f` is the minimal polynomial of `α` over `ℤ`. It lies in the relative different of every
compositum `B = A ⊔ M'` over `A` (`Lib.RelativeDifferent.natCast_elementDiscr_mem_differentIdeal`). -/
def n₀ : ℕ := Lib.RelativeDifferent.elementDiscr P.primitiveElt

instance : NeZero P.n₀ := ⟨(Lib.RelativeDifferent.elementDiscr_pos P.primitiveElt).ne'⟩

/-- Every prime dividing `n₀` divides `q₀`. -/
lemma dvd_q₀_of_dvd_n₀ {p : ℕ} (hp : p.Prime) (h_dvd : p ∣ P.n₀) : p ∣ P.q₀ :=
  P.n₀_rad_dvd_q₀ p hp h_dvd

/-- The base cyclotomic field `F₀ = ℚ(ζ_{q₀}) ⊆ ℂ` attached to fixed `FieldData`. -/
abbrev F₀ : IntermediateField ℚ ℂ := cycloField_ℂ P.q₀

/-- The fixed base Galois CM working field `M'' = M' ⊔ ℚ(ζ_{q₀}) ⊆ ℂ` attached to `FieldData`. -/
abbrev M'' : IntermediateField ℚ ℂ := P.M' ⊔ P.F₀

lemma two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 18480).trans P.dvd_q₀
lemma four_dvd_q₀ : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_q₀
lemma eight_dvd_q₀ : 8 ∣ P.q₀ := (by norm_num : 8 ∣ 18480).trans P.dvd_q₀
lemma sixteen_dvd_q₀ : 16 ∣ P.q₀ := (by norm_num : 16 ∣ 18480).trans P.dvd_q₀

instance instFiniteDimensionalM'' : FiniteDimensional ℚ P.M'' := finiteDimensional_sup P.M' P.F₀

instance instNumberFieldM'' : NumberField P.M'' where

instance instNormalM'' : Normal ℚ P.M'' := by
  have : Normal ℚ P.M' := P.isGalois_M'.to_normal
  exact IntermediateField.normal_sup (F := ℚ) (K := ℂ) P.M' P.F₀

instance instIsGaloisM'' : IsGalois ℚ P.M'' := {}

lemma F₀_le_M'' : P.F₀ ≤ P.M'' := le_sup_right

end New.General.FieldData

/-- The parameters for one length `x` of the prime sum: the fixed data `FieldData` and a prime
`d ≡ q₀/2 - 1 mod q₀`, which grows with `x`. -/
structure New.General.ParametersCore extends New.General.FieldData where
  /-- The prime `d` with `K = ℚ(√-d)`. -/
  d : ℕ
  /-- `d` is prime. -/
  d_prime : d.Prime
  /-- `d ≡ q₀/2 - 1 mod q₀`, stated as: `q₀` divides `2 (d + 1)` but not `d + 1`. -/
  q₀_dvd_and_not_dvd : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1

namespace New.General.ParametersCore

variable (P : ParametersCore) (s : ℕ)

instance : NumberField P.M' where

instance : NeZero P.q₀ := ⟨by
  rintro h
  have := P.q₀_dvd_and_not_dvd.1
  rw [h] at this
  exact absurd (zero_dvd_iff.1 this) (by omega)⟩

@[local grind! .]
instance instPrimeSevenModEight : PrimeSevenModEight P.d where
  out := P.d_prime
  mod_eight := by
    have h16 : 16 ∣ P.q₀ := (by norm_num : 16 ∣ 18480).trans P.dvd_q₀
    obtain ⟨k, hk⟩ := h16
    obtain ⟨m, hm⟩ := P.q₀_dvd_and_not_dvd.1
    have hnot : ¬P.q₀ ∣ P.d + 1 := P.q₀_dvd_and_not_dvd.2
    have hm_odd : m % 2 = 1 := by
      by_contra h
      obtain ⟨r, rfl⟩ : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have h2 : 2 * (P.d + 1) = 2 * (P.q₀ * r) := by rw [hm]; ring
      exact hnot ⟨r, by omega⟩
    have h2 : 2 * (P.d + 1) = 16 * (k * m) := by rw [hm, hk]; ring
    have h8 : 8 ∣ P.d + 1 := ⟨k * m, by omega⟩
    omega

/-- The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

/-- The imaginary quadratic field `K = ℚ(i√d) ⊆ ℂ`. -/
abbrev K : IntermediateField ℚ ℂ := QuadField P.d

/-- The base cyclotomic field `F₀ = ℚ(ζ_{q₀}) ⊆ ℂ`. -/
abbrev F₀ : IntermediateField ℚ ℂ := cycloField_ℂ P.q₀

/-- The tower cyclotomic field `F₁ = ℚ(ζ_{q₁}) ⊆ ℂ`. -/
abbrev F₁ : IntermediateField ℚ ℂ := cycloField_ℂ (P.q₁ s)

/-- The base CM field `M'' = M' ⊔ ℚ(ζ_{q₀}) ⊆ ℂ`. -/
abbrev M'' : IntermediateField ℚ ℂ := P.M' ⊔ P.F₀

/-- The intermediate field `N = M' ⊔ ℚ(ζ_{q₁}) ⊆ ℂ`. -/
abbrev N_field : IntermediateField ℚ ℂ := P.M' ⊔ P.F₁ s

/-- The cyclotomic CM subfield `E₀ = K ⊔ ℚ(ζ_{q₁}) ⊆ ℂ`. -/
abbrev E₀_field : IntermediateField ℚ ℂ := P.K ⊔ P.F₁ s

/-- The CM field `E = K ⊔ M'(ζ_{q₁}) ⊆ ℂ` as an `IntermediateField ℚ ℂ`. -/
abbrev E_field : IntermediateField ℚ ℂ := P.K ⊔ P.N_field s

/-- The field `E = K · M'(ζ_{q₁})` as a `Type`. -/
abbrev E : Type := ↥(P.E_field s)

instance : FiniteDimensional ℚ P.M'' := finiteDimensional_sup P.M' P.F₀
instance : NumberField P.M'' where

instance : FiniteDimensional ℚ (P.N_field s) := finiteDimensional_sup P.M' (P.F₁ s)
instance : NumberField (P.N_field s) where

instance : FiniteDimensional ℚ (P.E₀_field s) := finiteDimensional_sup P.K (P.F₁ s)
instance : NumberField (P.E₀_field s) where
instance : IsAbelianGalois ℚ (P.E₀_field s) := IsAbelianGalois.sup P.K (P.F₁ s)

instance : FiniteDimensional ℚ (P.E_field s) := finiteDimensional_sup P.K (P.N_field s)
instance : NumberField (P.E_field s) where

instance : Algebra P.K (P.E s) :=
  (IntermediateField.inclusion (le_sup_left : P.K ≤ P.E_field s)).toAlgebra

instance : IsScalarTower ℚ P.K (P.E s) := IsScalarTower.of_algebraMap_eq' rfl

lemma hasGlobalConj_M' : HasGlobalConj P.M' :=
  P.isTotallyReal_or_isCM.elim (fun _ ↦ hasGlobalConj_of_isTotallyReal P.M')
    (fun _ ↦ hasGlobalConj_of_isCMField P.M')

lemma hasGlobalConj_E_field : HasGlobalConj (P.E_field s) :=
  (hasGlobalConj_of_isCMField P.K).sup (P.hasGlobalConj_M'.sup (hasGlobalConj_cycloField_ℂ _))

instance instIsCMFieldE : IsCMField (P.E s) :=
  isCMField_of_forall_exists_conj P.K (P.hasGlobalConj_E_field s)

end New.General.ParametersCore

/-- The parameters of the uniform `g = 1` argument. The odd-class bound `(H-S)` that the
non-uniform version assumed is now a theorem (`New.General.exists_length_shaOdd_le_of_base_le`, from
the external results `Lib.Unformalized`), so there is nothing beyond `ParametersCore`. -/
structure New.General.Parameters extends New.General.ParametersCore

namespace New.General.Parameters

variable (P : Parameters) (s : ℕ)

instance : NumberField P.M' := inferInstanceAs (NumberField P.toParametersCore.M')
instance : NeZero P.q₀ := inferInstanceAs (NeZero P.toParametersCore.q₀)

@[local grind! .]
instance instPrimeSevenModEight : PrimeSevenModEight P.d :=
  P.toParametersCore.instPrimeSevenModEight

/-- The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

lemma two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 18480).trans P.dvd_q₀
lemma three_dvd_q₀ : 3 ∣ P.q₀ := (by norm_num : 3 ∣ 18480).trans P.dvd_q₀
lemma four_dvd_q₀ : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_q₀

/-- Every prime `p` dividing `P.q₁ s = q₀ · 3 ^ (Nat.log 3 s + 5) · 2 ^ s` divides `q₀`. -/
lemma dvd_q₀_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) : p ∣ P.q₀ := by
  obtain h_left | h_three | h_two := (hp.dvd_mul.1 hp_dvd).imp_right hp.dvd_mul.1
  · exact h_left
  · exact (hp.dvd_of_dvd_pow h_three).trans P.three_dvd_q₀
  · exact (hp.dvd_of_dvd_pow h_two).trans P.two_dvd_q₀

/-- Every prime `p` dividing `P.q₁ s` divides `(d + 1) / 4`. -/
lemma dvd_d_add_one_div_four_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) :
    p ∣ (P.d + 1) / 4 := by
  have h_dvd_q₀ : p ∣ P.q₀ := P.dvd_q₀_of_dvd_q₁ hp hp_dvd
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : p ∣ 2 * (P.d + 1) := h_dvd_q₀.trans P.q₀_dvd_and_not_dvd.1
  rw [show 2 * (P.d + 1) = 2 ^ 3 * ((P.d + 1) / 4) by omega] at h_dvd
  obtain h_two | h_quot := hp.dvd_mul.1 h_dvd
  · exact (hp.dvd_of_dvd_pow h_two).trans (by omega)
  · exact h_quot

/-- The prime `d` exceeds `64`. -/
lemma sixty_four_lt_d : 64 < P.d := by
  have h_le : 18480 ≤ 2 * (P.d + 1) := Nat.le_of_dvd (by omega)
    (P.dvd_q₀.trans P.q₀_dvd_and_not_dvd.1)
  omega

/-- Every prime dividing `P.q₁ s` splits in `K = ℚ(√-d)`. -/
lemma chiK_eq_one_of_dvd {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) : chiK P.d p = 1 := by
  have hp_pos : 0 < p := hp.pos
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : 4 * p ∣ P.d + 1 := Nat.mul_dvd_of_dvd_div (by omega)
    (P.dvd_d_add_one_div_four_of_dvd_q₁ hp hp_dvd)
  have h_mod : P.d % (4 * p) = 4 * p - 1 := (Nat.mod_eq_sub_iff one_pos (by omega)).2 h_dvd
  have h_cast : (4 * p : ℤ) = 1 + (4 * p - 1 : ℕ) := by omega
  calc chiK P.d p = jacobiSym p (4 * p - 1) := by
        rw [chiK_eq_legendreSym, legendreSym.to_jacobiSym,
          mod_right' p (Nat.odd_iff.2 (by omega)), h_mod]
    _ = jacobiSym (4 * p : ℤ) (4 * p - 1) := by
        rw [← div_four_left (a := 4 * p) (by omega) (by omega),
          Int.mul_ediv_cancel_left _ four_ne_zero]
    _ = 1 := by rw [h_cast, mod_left' (Int.add_emod_right 1 _), one_left]

/-- A prime not split in `K` is at least `13`. -/
lemma thirteen_le_of_chiK_ne_one {p : ℕ} (hp : p.Prime) (h_ne : chiK P.d p ≠ 1) : 13 ≤ p := by
  by_contra h_lt
  have h_dvd : p ∣ 18480 := by interval_cases p <;> trivial
  exact h_ne (P.chiK_eq_one_of_dvd hp (h_dvd.trans (P.dvd_q₀.mul_right (towerDeg 0))))

/-! ### The field tower `K, F₀, F₁, M'', N, E₀, E, N_gal, E_gal` -/

/-- The imaginary quadratic field `K = ℚ(i√d) ⊆ ℂ`. -/
abbrev K : IntermediateField ℚ ℂ := QuadField P.d

/-- The number `q₂ = d q₀ ^ (s + 6)`. Its square is the modulus of the levels; `log q₂ = O(log x)`
for `d ≤ x⁴`. -/
def q₂ : ℕ := P.d * P.q₀ ^ (s + 6)
  deriving NeZero

lemma q₁_mul_d_dvd_q₂ {P : Parameters} {s : ℕ} : q₁ P s * P.d ∣ P.q₂ s := by
  have h_six : 3 * 2 ∣ P.q₀ := (by norm_num : 3 * 2 ∣ 18480).trans P.dvd_q₀
  calc P.q₁ s * P.d = P.d * (P.q₀ * (3 ^ (Nat.log 3 s + 5) * 2 ^ s)) := mul_comm ..
    _ ∣ P.d * (P.q₀ * (3 ^ (s + 5) * 2 ^ (s + 5))) := by grw [Nat.log_le_self, ← s.le_add_right 5]
    _ ∣ P.d * (P.q₀ * P.q₀ ^ (s + 5)) := by grw [← mul_pow, h_six]
    _ = P.q₂ s := congrArg (P.d * ·) (pow_succ' ..).symm

lemma coprime_q₁_d : (P.q₁ s).Coprime P.d := by
  refine (P.d_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ ?_).symm
  simpa [chiK, ZMod.natCast_self] using P.chiK_eq_one_of_dvd P.d_prime h_dvd

/-- The element discriminant `n₀` of the fixed data is prime to `d`: its prime factors divide
`q₀`, and `d` does not. -/
lemma coprime_n₀_d : P.n₀.Coprime P.d := by
  refine (P.d_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ ?_).symm
  have h_q₁ : P.d ∣ P.q₁ 0 :=
    (P.toFieldData.dvd_q₀_of_dvd_n₀ P.d_prime h_dvd).trans (Nat.dvd_mul_right _ _)
  exact P.d_prime.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (P.coprime_q₁_d 0).symm h_q₁)

/-- Base cyclotomic field `F₀ = ℚ(ζ_{q₀}) ⊆ ℂ`. -/
abbrev F₀ : IntermediateField ℚ ℂ := P.toParametersCore.F₀

/-- Cyclotomic field `F₁ = ℚ(ζ_{q₁}) ⊆ ℂ`. -/
abbrev F₁ : IntermediateField ℚ ℂ := P.toParametersCore.F₁ s

/-- Base CM field `M'' = M' ⊔ ℚ(ζ_{q₀}) ⊆ ℂ`. -/
abbrev M'' : IntermediateField ℚ ℂ := P.toParametersCore.M''

/-- Absolute degree `[M'' : ℚ]`. -/
def degM'' : ℕ := Module.finrank ℚ P.M''

instance : NeZero P.degM'' := ⟨Module.finrank_pos.ne'⟩

/-- Intermediate field `N = M' ⊔ ℚ(ζ_{q₁}) ⊆ ℂ`. -/
abbrev N_field : IntermediateField ℚ ℂ := P.toParametersCore.N_field s

/-- The field `N = M'(ζ_{q₁})` as a `Type`. -/
abbrev N : Type := ↥(P.N_field s)

/-- Cyclotomic CM subfield `E₀ = K ⊔ ℚ(ζ_{q₁}) ⊆ ℂ`. -/
abbrev E₀_field : IntermediateField ℚ ℂ := P.toParametersCore.E₀_field s

/-- The cyclotomic CM subfield `E₀ = K(ζ_{q₁})` as a `Type`. -/
abbrev E₀ : Type := ↥(P.E₀_field s)

/-- The field `E = K · M'(ζ_{q₁})` as an `IntermediateField ℚ ℂ`. -/
abbrev E_field : IntermediateField ℚ ℂ := P.toParametersCore.E_field s

/-- The field `E = K · M'(ζ_{q₁})` as a `Type`. -/
abbrev E : Type := P.toParametersCore.E s

/-- Galois closure `M̃ = (M')^gal ⊆ ℂ`. -/
abbrev M_gal : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ P.M' ℂ

/-- Galois closure `Ñ = N^gal ⊆ ℂ`. -/
abbrev N_gal : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ (P.N_field s) ℂ

/-- Galois closure `Ẽ = E^gal ⊆ ℂ`. -/
abbrev E_gal : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ (P.E_field s) ℂ

/-- The infinite places of `E = K · M'(ζ_{q₁})` at level `s`. -/
protected abbrev Φ : Type := InfinitePlace (P.E s)

/-- The real number `exp(γ − Re L′/L(1, χ_K)) · 2π / rd_E`. -/
def bigOmega : ℝ := Real.exp (chowlaSelbergConst P.d) * (2 * Real.pi / rootDiscr (P.E s))

instance : FiniteDimensional ℚ P.M_gal := normalClosure.is_finiteDimensional ℚ P.M' ℂ
instance : Normal ℚ P.M_gal := normal_normalClosure_complex P.M'
instance : IsGalois ℚ P.M_gal := { }
instance : NumberField P.M_gal where

instance : FiniteDimensional ℚ (P.N_gal s) :=
  normalClosure.is_finiteDimensional ℚ (P.N_field s) ℂ
instance : Normal ℚ (P.N_gal s) := normal_normalClosure_complex (P.N_field s)
instance : IsGalois ℚ (P.N_gal s) := { }
instance : NumberField (P.N_gal s) where

instance : FiniteDimensional ℚ (P.E_gal s) :=
  normalClosure.is_finiteDimensional ℚ (P.E_field s) ℂ
instance : Normal ℚ (P.E_gal s) := normal_normalClosure_complex (P.E_field s)
instance : IsGalois ℚ (P.E_gal s) := { }
instance : NumberField (P.E_gal s) where

lemma F₀_le_F₁ : P.F₀ ≤ P.F₁ s := cycloField_ℂ_le_of_dvd (P.q₀.dvd_mul_right (towerDeg s))

lemma M''_le_N : P.M'' ≤ P.N_field s := sup_le_sup_left (P.F₀_le_F₁ s) P.M'

lemma N_le_E : P.N_field s ≤ P.E_field s := le_sup_right

lemma M''_le_E : P.M'' ≤ P.E_field s := (P.M''_le_N s).trans (P.N_le_E s)

lemma F₁_le_E₀ : P.F₁ s ≤ P.E₀_field s := le_sup_right

lemma E₀_le_E : P.E₀_field s ≤ P.E_field s := sup_le_sup_left le_sup_right P.K

lemma F₀_le_E₀ : P.F₀ ≤ P.E₀_field s := (P.F₀_le_F₁ s).trans (P.F₁_le_E₀ s)

lemma F₀_le_M'' : P.F₀ ≤ P.M'' := le_sup_right

lemma E_field_eq_M''_sup_E₀ : P.E_field s = P.M'' ⊔ P.E₀_field s := by
  apply le_antisymm
  · exact sup_le (le_trans le_sup_left le_sup_right)
      (sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_right le_sup_right))
  · exact sup_le (P.M''_le_E s) (P.E₀_le_E s)

lemma N_field_eq_M''_sup_F₁ : P.N_field s = P.M'' ⊔ P.F₁ s := by
  apply le_antisymm
  · exact sup_le (le_trans le_sup_left le_sup_left) le_sup_right
  · exact sup_le (P.M''_le_N s) le_sup_right

instance : Algebra P.F₀ P.M'' := (IntermediateField.inclusion P.F₀_le_M'').toAlgebra
instance : IsScalarTower ℚ P.F₀ P.M'' := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra P.F₀ (P.F₁ s) := (IntermediateField.inclusion (P.F₀_le_F₁ s)).toAlgebra
instance : IsScalarTower ℚ P.F₀ (P.F₁ s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra P.F₀ (P.E₀ s) := (IntermediateField.inclusion (P.F₀_le_E₀ s)).toAlgebra
instance : IsScalarTower ℚ P.F₀ (P.E₀ s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra P.K (P.E₀ s) := (IntermediateField.inclusion le_sup_left).toAlgebra
instance : IsScalarTower ℚ P.K (P.E₀ s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra (P.F₁ s) (P.E₀ s) := (IntermediateField.inclusion (P.F₁_le_E₀ s)).toAlgebra
instance : IsScalarTower ℚ (P.F₁ s) (P.E₀ s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra P.M'' (P.N s) := (IntermediateField.inclusion (P.M''_le_N s)).toAlgebra
instance : IsScalarTower ℚ P.M'' (P.N s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra (P.N s) (P.E s) := (IntermediateField.inclusion (P.N_le_E s)).toAlgebra
instance : IsScalarTower ℚ (P.N s) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra P.M'' (P.E s) := (IntermediateField.inclusion (P.M''_le_E s)).toAlgebra
instance : IsScalarTower ℚ P.M'' (P.E s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra P.F₀ (P.E s) :=
  (IntermediateField.inclusion ((P.F₀_le_E₀ s).trans (P.E₀_le_E s))).toAlgebra
instance : IsScalarTower ℚ P.F₀ (P.E s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra (P.E₀ s) (P.E s) := (IntermediateField.inclusion (P.E₀_le_E s)).toAlgebra
instance : IsScalarTower ℚ (P.E₀ s) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
instance : IsScalarTower P.K (P.E₀ s) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
instance : IsScalarTower P.F₀ (P.E₀ s) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
instance : IsScalarTower P.F₀ P.M'' (P.E s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra (P.E s) ℂ := (P.E_field s).val.toAlgebra
instance : IsScalarTower ℚ (P.E s) ℂ := IsScalarTower.of_algebraMap_eq' rfl
instance : IsScalarTower P.K (P.E s) ℂ := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra (P.E s) (P.E_gal s) :=
  (IntermediateField.inclusion (IntermediateField.le_normalClosure (P.E_field s))).toAlgebra
instance : IsScalarTower ℚ (P.E s) (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl

instance : Algebra (P.N s) (P.N_gal s) :=
  (IntermediateField.inclusion (IntermediateField.le_normalClosure (P.N_field s))).toAlgebra
instance : IsScalarTower ℚ (P.N s) (P.N_gal s) := IsScalarTower.of_algebraMap_eq' rfl

lemma zetaℂ_four : zetaℂ 4 = Complex.I := by
  have harg : (2 * ↑Real.pi * Complex.I / (4 : ℕ) : ℂ) = ↑Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [zetaℂ, harg, Complex.exp_pi_div_two_mul_I]

instance : IsTotallyComplex P.F₀ := by
  have hi_mem : Complex.I ∈ P.F₀ := by
    have h4le : cycloField_ℂ 4 ≤ P.F₀ := cycloField_ℂ_le_of_dvd P.four_dvd_q₀
    exact h4le (zetaℂ_four ▸ zetaℂ_mem_cycloField_ℂ 4)
  refine ⟨fun w ↦ ?_⟩
  rw [InfinitePlace.isComplex_iff]
  intro hreal
  have hsq : w.embedding ⟨Complex.I, hi_mem⟩ ^ 2 = -1 := by
    have h1 : (⟨Complex.I, hi_mem⟩ : P.F₀) ^ 2 = -1 := Subtype.ext (by simp)
    simpa [← map_pow] using congrArg w.embedding h1
  have hre : (w.embedding ⟨Complex.I, hi_mem⟩).im = 0 :=
    Complex.conj_eq_iff_im.1 (RingHom.congr_fun hreal _)
  have hsq_re : ((w.embedding ⟨Complex.I, hi_mem⟩).re) ^ 2 = -1 := by
    have := congrArg Complex.re hsq
    simp [sq, hre] at this
    nlinarith
  nlinarith [sq_nonneg (w.embedding ⟨Complex.I, hi_mem⟩).re]

instance : IsCMField P.M'' :=
  isCMField_of_forall_exists_conj P.F₀
    (P.toParametersCore.hasGlobalConj_M'.sup (hasGlobalConj_cycloField_ℂ P.q₀))

instance : IsCMField (P.N s) :=
  isCMField_of_forall_exists_conj P.M''
    (P.toParametersCore.hasGlobalConj_M'.sup (hasGlobalConj_cycloField_ℂ (P.q₁ s)))

instance : IsCMField (P.E₀ s) :=
  isCMField_of_forall_exists_conj P.K
    ((hasGlobalConj_of_isCMField P.K).sup (hasGlobalConj_cycloField_ℂ (P.q₁ s)))

instance : IsCMField (P.N_gal s) :=
  isCMField_of_forall_exists_conj (P.N s)
    ((P.toParametersCore.hasGlobalConj_M'.sup (hasGlobalConj_cycloField_ℂ (P.q₁ s))).normalClosure)

instance : IsCMField (P.E_gal s) :=
  isCMField_of_forall_exists_conj (P.E s)
    (P.toParametersCore.hasGlobalConj_E_field s).normalClosure

instance : IsTotallyComplex (P.E s) := isTotallyComplex_of_algebra P.K _

/-- The primitive `q₁`-th root of unity `ζ` in `E₀ = K(ζ_{q₁})`. -/
def ζ₀ : P.E₀ s := ⟨zetaℂ (P.q₁ s), P.F₁_le_E₀ s (zetaℂ_mem_cycloField_ℂ (P.q₁ s))⟩

lemma isPrimitiveRoot_zeta₀ {P : Parameters} {s : ℕ} : IsPrimitiveRoot (P.ζ₀ s) (P.q₁ s) :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaℂ (P.q₁ s))

/-- A chosen primitive `q₁`-th root of unity `ζ` in `E`. -/
def ζ : P.E s := algebraMap (P.E₀ s) (P.E s) (P.ζ₀ s)

lemma coe_zeta : (P.ζ s : ℂ) = zetaℂ (P.q₁ s) := rfl

lemma isPrimitiveRoot_zeta {P : Parameters} {s : ℕ} : IsPrimitiveRoot (P.ζ s) (P.q₁ s) :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaℂ (P.q₁ s))

/-- The cyclotomic polynomial of order `q₁` is irreducible over `K = ℚ(√-d)`. -/
lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.q₁ s) P.K) := by
  let M : IntermediateField ℚ Ω := cycloField P.d
  let L : Type := CyclotomicField (P.q₁ s) M
  have hζ : IsPrimitiveRoot (zeta (P.q₁ s) M L) (P.q₁ s) := zeta_spec (P.q₁ s) M L
  have h_deg : P.d.totient * (P.q₁ s).totient ≤ P.d.totient * Module.finrank M L := by
    rw [← IsCyclotomicExtension.Rat.finrank P.d M, Module.finrank_mul_finrank,
      IsCyclotomicExtension.Rat.finrank P.d M]
    exact totient_mul_totient_le_finrank _ _ (P.coprime_q₁_d s) hζ
      ((zeta_spec P.d ℚ M).map_of_injective (algebraMap M L).injective)
  refine (monic (P.q₁ s) P.K).irreducible_of_irreducible_map
    (QuadField.embOfPrimitiveRoot P.d (zeta_spec P.d ℚ M)).toRingHom (cyclotomic (P.q₁ s) P.K) ?_
  simpa using IsCyclotomicExtension.irreducible_cyclotomic_of_totient_le_finrank M L
    (Nat.le_of_mul_le_mul_left h_deg (Nat.totient_pos.2 (NeZero.pos P.d)))

/-- `E₀ = K ⊔ ℚ(ζ_{q₁})` is a `q₁`-th cyclotomic extension of `K`. -/
instance instIsCyclotomicExtensionE₀ : IsCyclotomicExtension {P.q₁ s} P.K (P.E₀ s) := by
  refine ⟨fun {n} hn _ ↦ ?_, fun x ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hn
    subst hn
    exact ⟨P.ζ₀ s, isPrimitiveRoot_zeta₀⟩
  · have h_adjoin_top : IntermediateField.adjoin P.K ({P.ζ₀ s} : Set (P.E₀ s)) = ⊤ := by
      let S : IntermediateField ℚ ℂ :=
        ((IntermediateField.adjoin P.K ({P.ζ₀ s} : Set (P.E₀ s))).restrictScalars ℚ).map
          (P.E₀_field s).val
      have hK_le : P.K ≤ S := fun k hk ↦
        ⟨algebraMap P.K (P.E₀ s) ⟨k, hk⟩,
          IntermediateField.algebraMap_mem _ (⟨k, hk⟩ : P.K), rfl⟩
      have hF₁_le : P.F₁ s ≤ S := by
        rw [F₁, ParametersCore.F₁, cycloField_ℂ, IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact ⟨P.ζ₀ s, IntermediateField.subset_adjoin P.K _ (Set.mem_singleton _), rfl⟩
      have hE₀_le : P.E₀_field s ≤ S := sup_le hK_le hF₁_le
      rw [eq_top_iff]
      intro y _
      obtain ⟨z, hz, hzy⟩ := hE₀_le y.2
      exact Subtype.ext hzy ▸ hz
    have h_alg_top : Algebra.adjoin P.K ({P.ζ₀ s} : Set (P.E₀ s)) = ⊤ := by
      have : Algebra.IsAlgebraic P.K (P.E₀ s) := Algebra.IsAlgebraic.of_finite P.K (P.E₀ s)
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ ↦ Algebra.IsAlgebraic.isAlgebraic x), h_adjoin_top]
      rfl
    have h_le : Algebra.adjoin P.K ({P.ζ₀ s} : Set (P.E₀ s)) ≤
        Algebra.adjoin P.K {b : P.E₀ s | ∃ n, n ∈ ({P.q₁ s} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1} :=
      Algebra.adjoin_mono (Set.singleton_subset_iff.2
        ⟨P.q₁ s, rfl, NeZero.ne _, isPrimitiveRoot_zeta₀.pow_eq_one⟩)
    rw [h_alg_top] at h_le
    exact h_le trivial

/-! ### The canonical CM type of `E` induced from `K = ℚ(√-d)` -/

/-- Two `K`-embeddings of `E` in `ℂ` that induce the same infinite place are equal. -/
lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ}
    (h_mk : InfinitePlace.mk φ.toRingHom = InfinitePlace.mk ψ.toRingHom) : φ = ψ := by
  obtain h_eq | h_conj := mk_eq_iff.1 h_mk
  · exact AlgHom.toRingHom_injective h_eq
  · have h_real : ComplexEmbedding.IsReal (algebraMap P.K ℂ) := RingHom.ext fun x ↦ by
      simpa using RingHom.congr_fun h_conj (algebraMap P.K (P.E s) x)
    exact absurd h_real (IsTotallyComplex.complexEmbedding_not_isReal _)

/-- Every complex embedding of `E` restricts on `K = ℚ(√-d)` either to the inclusion `K ↪ ℂ` or to
its complex conjugate. -/
lemma comp_algebraMap_K_eq_or_conj (φ : P.E s →+* ℂ) :
    φ.comp (algebraMap P.K (P.E s)) = P.K.val.toRingHom ∨
      (ComplexEmbedding.conjugate φ).comp (algebraMap P.K (P.E s)) = P.K.val.toRingHom := by
  have hmk : InfinitePlace.mk (φ.comp (algebraMap P.K (P.E s))) =
      InfinitePlace.mk P.K.val.toRingHom := Subsingleton.elim _ _
  rcases mk_eq_iff.1 hmk with h | h
  · exact .inl h
  · refine .inr ?_
    ext x
    exact RingHom.congr_fun h x

open scoped Classical in
/-- The CM type of `E = K · M'(ζ_{q₁})`: for each infinite place `v`, the unique embedding
inducing `v` that fixes `K ⊆ ℂ` pointwise. -/
instance instCMTypeE : CMType (P.E s) where
  Φ v :=
    if v.embedding.comp (algebraMap P.K (P.E s)) = P.K.val.toRingHom then
      v.embedding
    else
      ComplexEmbedding.conjugate v.embedding
  mk_Φ v := by
    split_ifs <;> simp

@[simp]
lemma phi_algebraMap (v : InfinitePlace (P.E s)) (x : P.K) :
    Φ v (algebraMap P.K (P.E s) x) = x := by
  classical
  change (if v.embedding.comp (algebraMap P.K (P.E s)) = P.K.val.toRingHom then
      v.embedding else ComplexEmbedding.conjugate v.embedding) (algebraMap P.K (P.E s) x) = x
  split_ifs with h
  · exact RingHom.congr_fun h x
  · exact RingHom.congr_fun ((P.comp_algebraMap_K_eq_or_conj s v.embedding).resolve_left h) x

/-- The `K`-algebra embedding `E →ₐ[K] ℂ` attached to an infinite place `v : P.Φ s`. -/
def phiAlgHom (v : P.Φ s) : P.E s →ₐ[P.K] ℂ where
  toRingHom := Φ v
  commutes' x := P.phi_algebraMap s v x

@[simp]
lemma phiAlgHom_apply (v : P.Φ s) (x : P.E s) : P.phiAlgHom s v x = Φ v x := rfl

/-- Bijection between infinite places `P.Φ s` and `K`-embeddings `E →ₐ[K] ℂ`. -/
def equivKAlgHom : P.Φ s ≃ (P.E s →ₐ[P.K] ℂ) where
  toFun := P.phiAlgHom s
  invFun φ := InfinitePlace.mk φ.toRingHom
  left_inv v := mk_Φ v
  right_inv φ := P.algHom_eq_of_mk_eq s (mk_Φ (InfinitePlace.mk φ.toRingHom))

/-- The distinguished identity place `τ₀ : P.Φ s` corresponding to the inclusion `E ↪ ℂ`. -/
def tautPlace : P.Φ s := InfinitePlace.mk (P.E_field s).val.toRingHom

@[simp]
lemma phi_tautPlace (x : P.E s) : Φ (P.tautPlace s) x = (x : ℂ) := by
  have h : P.phiAlgHom s (P.tautPlace s) =
      { toRingHom := (P.E_field s).val.toRingHom, commutes' := fun _ ↦ rfl } :=
    P.algHom_eq_of_mk_eq s (mk_Φ (P.tautPlace s))
  exact AlgHom.congr_fun h x

instance : Nonempty (P.Φ s) := ⟨P.tautPlace s⟩

/-! ### Cyclotomic expansion, linear disjointness, and degree counts -/

lemma expand_pow_cyclotomic {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (k : ℕ) (R : Type*)
    [CommRing R] : expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', expand_mul, ih, cyclotomic_expand_eq_cyclotomic hp (hpN.mul_right _)]
    ring_nf

lemma expand_towerDeg_cyclotomic {P : Parameters} {s : ℕ} :
    expand ℂ (towerDeg s) (cyclotomic P.q₀ ℂ) = cyclotomic (P.q₁ s) ℂ := by
  rw [q₁, towerDeg, expand_mul, expand_pow_cyclotomic Nat.prime_two P.two_dvd_q₀,
    expand_pow_cyclotomic Nat.prime_three (P.three_dvd_q₀.mul_right _), mul_right_comm, mul_assoc]

lemma totient_q₁ : (P.q₁ s).totient = P.q₀.totient * towerDeg s := by
  simp [← natDegree_cyclotomic _ ℂ, ← expand_towerDeg_cyclotomic (P := P) (s := s),
    natDegree_expand]

lemma finrank_F₀_F₁ : Module.finrank P.F₀ (P.F₁ s) = towerDeg s := by
  have hmul := Module.finrank_mul_finrank ℚ P.F₀ (P.F₁ s)
  rw [finrank_cycloField_ℂ, finrank_cycloField_ℂ, P.totient_q₁ s] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 (NeZero.pos P.q₀)) hmul

lemma finrank_K_E₀ : Module.finrank P.K (P.E₀ s) = (P.q₁ s).totient :=
  IsCyclotomicExtension.finrank (P.E₀ s) (P.irreducible_cyclotomic s)

lemma finrank_E₀_over_Q : Module.finrank ℚ (P.E₀ s) = 2 * (P.q₁ s).totient := by
  rw [← Module.finrank_mul_finrank ℚ P.K (P.E₀ s), P.finrank_K_E₀ s]
  have hK : Module.finrank ℚ P.K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ P.K
  rw [hK]

/-- Linear disjointness: `M'' ∩ E₀ = F₀ = ℚ(ζ_{q₀})`. -/
lemma M''_inf_E₀_eq_F₀ : P.M'' ⊓ P.E₀_field s = P.F₀ := by
  apply le_antisymm
  · have hq₀_half : cycloField_ℂ (P.q₀ / 2) ≤ P.F₀ := by
      have : NeZero (P.q₀ / 2) := ⟨by
        have h16 : 16 ≤ P.q₀ :=
          Nat.le_of_dvd (NeZero.pos _) ((by norm_num : 16 ∣ 18480).trans P.dvd_q₀)
        omega⟩
      exact cycloField_ℂ_le_of_dvd (Nat.div_dvd_of_dvd P.two_dvd_q₀)
    have hB_le : P.M'' ⊓ P.E₀_field s ≤ P.M_gal ⊔ P.F₀ :=
      le_trans inf_le_left (sup_le_sup_right (IntermediateField.le_normalClosure P.M') P.F₀)
    have : FiniteDimensional ℚ ↥(P.M'' ⊓ P.E₀_field s) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_right).toLinearMap
        (IntermediateField.inclusion inf_le_right).injective
    have : IsAbelianGalois ℚ ↥(P.M'' ⊓ P.E₀_field s) :=
      IsAbelianGalois.of_algHom (IntermediateField.inclusion inf_le_right)
    exact abelianSubfield_sup_le (fun K₀ hfin hab hle ↦
      (P.abelianSubfield_le_cyclo K₀ hfin hab hle).trans hq₀_half) hB_le
  · exact le_inf P.F₀_le_M'' (P.F₀_le_E₀ s)

/-- Linear disjointness: `M'' ∩ F₁ = F₀`. -/
lemma M''_inf_F₁_eq_F₀ : P.M'' ⊓ P.F₁ s = P.F₀ := by
  apply le_antisymm
  · exact (inf_le_inf_left P.M'' (P.F₁_le_E₀ s)).trans (P.M''_inf_E₀_eq_F₀ s).le
  · exact le_inf P.F₀_le_M'' (P.F₀_le_F₁ s)

/-- Linear disjointness: `K ∩ F₁ = ⊥`. -/
lemma K_inf_F₁_eq_bot : P.K ⊓ P.F₁ s = ⊥ := by
  by_contra hne
  have hK2 : Module.finrank ℚ P.K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ P.K
  have hle : P.K ≤ P.F₁ s := by
    let _ : Algebra ↥(P.K ⊓ P.F₁ s) P.K := (IntermediateField.inclusion inf_le_left).toAlgebra
    have : IsScalarTower ℚ ↥(P.K ⊓ P.F₁ s) P.K := IsScalarTower.of_algebraMap_eq' rfl
    have h1 : Module.finrank ℚ ↥(P.K ⊓ P.F₁ s) ∣ 2 :=
      hK2 ▸ ⟨Module.finrank ↥(P.K ⊓ P.F₁ s) P.K,
        (Module.finrank_mul_finrank ℚ ↥(P.K ⊓ P.F₁ s) P.K).symm⟩
    have hne1 : Module.finrank ℚ ↥(P.K ⊓ P.F₁ s) ≠ 1 := by
      intro h1'
      apply hne
      rw [eq_bot_iff]
      intro x hx
      have hbot : (⊥ : IntermediateField ℚ ↥(P.K ⊓ P.F₁ s)).toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (show Module.finrank ℚ ↥(⊥ : IntermediateField ℚ ↥(P.K ⊓ P.F₁ s)) =
              Module.finrank ℚ ↥(P.K ⊓ P.F₁ s) by
            rw [IntermediateField.finrank_bot, h1'])
      have hmem : (⟨x, hx⟩ : ↥(P.K ⊓ P.F₁ s)) ∈ (⊥ : IntermediateField ℚ ↥(P.K ⊓ P.F₁ s)) := by
        change (⟨x, hx⟩ : ↥(P.K ⊓ P.F₁ s)) ∈ (⊥ : IntermediateField ℚ ↥(P.K ⊓ P.F₁ s)).toSubmodule
        rw [hbot]; trivial
      obtain ⟨q, hq⟩ := hmem
      exact ⟨q, congrArg Subtype.val hq⟩
    have h2 : Module.finrank ℚ ↥(P.K ⊓ P.F₁ s) = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
      · exact absurd h hne1
      · exact h
    have hsurj : Function.Surjective (IntermediateField.inclusion (inf_le_left : P.K ⊓ P.F₁ s ≤ P.K)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (IntermediateField.inclusion (inf_le_left : P.K ⊓ P.F₁ s ≤ P.K)).toLinearMap)
        (h2.trans hK2.symm)).1
        (IntermediateField.inclusion inf_le_left).injective
    intro x hx
    obtain ⟨z, hz⟩ := hsurj ⟨x, hx⟩
    have hzx : (z : ℂ) = x := congrArg Subtype.val hz
    exact hzx ▸ z.2.2
  have hE₀ : P.E₀_field s = P.F₁ s := sup_eq_right.2 hle
  have hdeg := P.finrank_E₀_over_Q s
  have hdeg' : Module.finrank ℚ (P.E₀ s) = (P.q₁ s).totient := by
    rw [(IntermediateField.equivOfEq hE₀).toLinearEquiv.finrank_eq, finrank_cycloField_ℂ]
  have hpos : 0 < (P.q₁ s).totient := Nat.totient_pos.2 (NeZero.pos _)
  omega

/-- Linear disjointness: `K ∩ N = ⊥`. -/
lemma K_inf_N_eq_bot : P.K ⊓ P.N_field s = ⊥ := by
  have hq₀_half : cycloField_ℂ (P.q₀ / 2) ≤ P.F₁ s := by
    have : NeZero (P.q₀ / 2) := ⟨by
      have h16 : 16 ≤ P.q₀ :=
        Nat.le_of_dvd (NeZero.pos _) ((by norm_num : 16 ∣ 18480).trans P.dvd_q₀)
      omega⟩
    exact (cycloField_ℂ_le_of_dvd (Nat.div_dvd_of_dvd P.two_dvd_q₀)).trans (P.F₀_le_F₁ s)
  have hB_le : P.K ⊓ P.N_field s ≤ P.M_gal ⊔ P.F₁ s :=
    le_trans inf_le_right (sup_le_sup_right (IntermediateField.le_normalClosure P.M') (P.F₁ s))
  have : FiniteDimensional ℚ ↥(P.K ⊓ P.N_field s) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
      (IntermediateField.inclusion inf_le_left).injective
  have : IsAbelianGalois ℚ ↥(P.K ⊓ P.N_field s) :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion inf_le_left)
  have hleF₁ : P.K ⊓ P.N_field s ≤ P.F₁ s :=
    abelianSubfield_sup_le (fun K₀ hfin hab hle ↦
      (P.abelianSubfield_le_cyclo K₀ hfin hab hle).trans hq₀_half) hB_le
  exact le_antisymm ((le_inf inf_le_left hleF₁).trans (P.K_inf_F₁_eq_bot s).le) bot_le

lemma finrank_N_over_Q : Module.finrank ℚ (P.N s) = towerDeg s * P.degM'' := by
  have h := finrank_sup_mul_finrank_inf_eq_of_isGalois (A := P.M'') (B := P.F₁ s) (C := P.F₀)
    (P.M''_inf_F₁_eq_F₀ s)
  have heq : Module.finrank ℚ ↥(P.M'' ⊔ P.F₁ s) = Module.finrank ℚ (P.N s) :=
    (IntermediateField.equivOfEq (P.N_field_eq_M''_sup_F₁ s).symm).toLinearEquiv.finrank_eq
  rw [heq, finrank_cycloField_ℂ, finrank_cycloField_ℂ, P.totient_q₁ s] at h
  have hpos : 0 < P.q₀.totient := Nat.totient_pos.2 (NeZero.pos P.q₀)
  change Module.finrank ℚ (P.N s) = towerDeg s * Module.finrank ℚ P.M''
  exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)

lemma finrank_M''_N : Module.finrank P.M'' (P.N s) = towerDeg s := by
  have : FiniteDimensional P.M'' (P.N s) := FiniteDimensional.right ℚ P.M'' (P.N s)
  have hmul := Module.finrank_mul_finrank ℚ P.M'' (P.N s)
  rw [P.finrank_N_over_Q s, degM''] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ) (M := P.M'')) (by linarith)

lemma finrank_K_E : Module.finrank P.K (P.E s) = towerDeg s * P.degM'' := by
  have h := finrank_sup_mul_finrank_inf_eq_of_isGalois (A := P.N_field s) (B := P.K) (C := ⊥)
    (by rw [inf_comm, P.K_inf_N_eq_bot s])
  have heq : Module.finrank ℚ ↥(P.N_field s ⊔ P.K) = Module.finrank ℚ (P.E s) :=
    (IntermediateField.equivOfEq (sup_comm (P.N_field s) P.K)).toLinearEquiv.finrank_eq
  have hbot : Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ) = 1 := IntermediateField.finrank_bot
  have hK : Module.finrank ℚ P.K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ P.K
  rw [heq, hbot, mul_one, P.finrank_N_over_Q s, hK] at h
  have : FiniteDimensional P.K (P.E s) := FiniteDimensional.right ℚ P.K (P.E s)
  have hmul := Module.finrank_mul_finrank ℚ P.K (P.E s)
  rw [hK, h] at hmul
  omega

lemma finrank_E₀_E : Module.finrank (P.E₀ s) (P.E s) = Module.finrank P.F₀ P.M'' := by
  have h1 := Module.finrank_mul_finrank P.K (P.E₀ s) (P.E s)
  have h2 := Module.finrank_mul_finrank ℚ P.F₀ P.M''
  rw [P.finrank_K_E₀ s, P.finrank_K_E s, P.totient_q₁ s] at h1
  rw [finrank_cycloField_ℂ, show Module.finrank ℚ P.M'' = P.degM'' from rfl] at h2
  have hpos : 0 < P.q₀.totient * towerDeg s :=
    Nat.mul_pos (Nat.totient_pos.2 (NeZero.pos P.q₀)) (NeZero.pos _)
  have h1' : P.q₀.totient * towerDeg s * Module.finrank (P.E₀ s) (P.E s) =
      P.q₀.totient * towerDeg s * Module.finrank P.F₀ P.M'' := by
    calc P.q₀.totient * towerDeg s * Module.finrank (P.E₀ s) (P.E s)
        = towerDeg s * P.degM'' := h1
      _ = towerDeg s * (P.q₀.totient * Module.finrank P.F₀ P.M'') := by rw [← h2]
      _ = P.q₀.totient * towerDeg s * Module.finrank P.F₀ P.M'' := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos h1'

lemma sup_range_M''_E₀_eq_top :
    (IsScalarTower.toAlgHom P.F₀ P.M'' (P.E s)).fieldRange ⊔
      (IsScalarTower.toAlgHom P.F₀ (P.E₀ s) (P.E s)).fieldRange = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let A_E : IntermediateField P.F₀ (P.E s) := (IsScalarTower.toAlgHom P.F₀ P.M'' (P.E s)).fieldRange
  let B_E : IntermediateField P.F₀ (P.E s) := (IsScalarTower.toAlgHom P.F₀ (P.E₀ s) (P.E s)).fieldRange
  let S : IntermediateField ℚ ℂ := ((A_E ⊔ B_E).restrictScalars ℚ).map (P.E_field s).val
  have hM : P.M'' ≤ S := fun m hm ↦
    ⟨⟨m, P.M''_le_E s hm⟩, (le_sup_left : A_E ≤ A_E ⊔ B_E) ⟨⟨m, hm⟩, rfl⟩, rfl⟩
  have hE₀ : P.E₀_field s ≤ S := fun y hy ↦
    ⟨⟨y, P.E₀_le_E s hy⟩, (le_sup_right : B_E ≤ A_E ⊔ B_E) ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  have hE : P.E_field s ≤ S := by
    rw [P.E_field_eq_M''_sup_E₀ s]
    exact sup_le hM hE₀
  obtain ⟨z, hz, hzx⟩ := hE x.2
  exact Subtype.ext hzx ▸ hz

/-- Linear disjointness of `M''` and `E₀` over `F₀` inside `E`. -/
lemma linearDisjoint_M''_E₀ :
    ((IsScalarTower.toAlgHom P.F₀ P.M'' (P.E s)).fieldRange).LinearDisjoint
      ((IsScalarTower.toAlgHom P.F₀ (P.E₀ s) (P.E s)).fieldRange) := by
  let A_E : IntermediateField P.F₀ (P.E s) := (IsScalarTower.toAlgHom P.F₀ P.M'' (P.E s)).fieldRange
  let B_E : IntermediateField P.F₀ (P.E s) := (IsScalarTower.toAlgHom P.F₀ (P.E₀ s) (P.E s)).fieldRange
  have heA : P.M'' ≃ₐ[P.F₀] A_E := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom P.F₀ P.M'' (P.E s))
  have heB : P.E₀ s ≃ₐ[P.F₀] B_E := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom P.F₀ (P.E₀ s) (P.E s))
  have : FiniteDimensional P.F₀ (P.E s) := FiniteDimensional.right ℚ P.F₀ (P.E s)
  have : FiniteDimensional P.F₀ (P.E₀ s) := FiniteDimensional.right ℚ P.F₀ (P.E₀ s)
  have : FiniteDimensional (P.E₀ s) (P.E s) := FiniteDimensional.right ℚ (P.E₀ s) (P.E s)
  have : Module.Free P.F₀ (P.E₀ s) := Module.Free.of_divisionRing P.F₀ (P.E₀ s)
  have : Module.Free (P.E₀ s) (P.E s) := Module.Free.of_divisionRing (P.E₀ s) (P.E s)
  have : FiniteDimensional P.F₀ A_E := heA.toLinearEquiv.finiteDimensional
  have : FiniteDimensional P.F₀ B_E := heB.toLinearEquiv.finiteDimensional
  refine IntermediateField.LinearDisjoint.of_finrank_sup ?_
  rw [P.sup_range_M''_E₀_eq_top s, IntermediateField.finrank_top',
    heA.symm.toLinearEquiv.finrank_eq, heB.symm.toLinearEquiv.finrank_eq,
    ← Module.finrank_mul_finrank P.F₀ (P.E₀ s) (P.E s), P.finrank_E₀_E s, mul_comm]

/-- The number of infinite places of `E = K · M'(ζ_{q₁})` is `towerDeg s * [M'' : ℚ]`. -/
lemma numInfPlaces_E (s : ℕ) : Core.numInfPlaces (P.E s) = towerDeg s * P.degM'' := by
  have : FiniteDimensional P.K (P.E s) := FiniteDimensional.right ℚ P.K (P.E s)
  rw [Core.numInfPlaces, Fintype.card_congr (P.equivKAlgHom s), AlgHom.card P.K (P.E s) ℂ,
    P.finrank_K_E s]

/-! ### `CommGroup`-free fibre structure over `Hom(M'', ℂ)` and cyclotomic coordinates -/

/-- Restrict a place `v : P.Φ s` to a `ℚ`-embedding `N →ₐ[ℚ] ℂ`. -/
def resN (v : P.Φ s) : P.N s →ₐ[ℚ] ℂ :=
  ((P.phiAlgHom s v).restrictScalars ℚ).comp (IsScalarTower.toAlgHom ℚ (P.N s) (P.E s))

@[simp]
lemma resN_apply (v : P.Φ s) (x : P.N s) : P.resN s v x = Φ v (algebraMap (P.N s) (P.E s) x) := rfl

lemma resN_bijective : Function.Bijective (P.resN s) := by
  have hinj : Function.Injective (P.resN s) := by
    intro u v huv
    apply (P.equivKAlgHom s).injective
    apply AlgHom.ext
    intro x
    let S : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ P.E_field s, Φ u ⟨z, hz⟩ = Φ v ⟨z, hz⟩}
        mul_mem' := by
          rintro a b ⟨ha, haeq⟩ ⟨hb, hbeq⟩
          exact ⟨mul_mem ha hb, by
            change Φ u (⟨a, ha⟩ * ⟨b, hb⟩) = Φ v (⟨a, ha⟩ * ⟨b, hb⟩)
            rw [map_mul, map_mul, haeq, hbeq]⟩
        one_mem' := ⟨one_mem _, by
          change Φ u 1 = Φ v 1
          simp⟩
        add_mem' := by
          rintro a b ⟨ha, haeq⟩ ⟨hb, hbeq⟩
          exact ⟨add_mem ha hb, by
            change Φ u (⟨a, ha⟩ + ⟨b, hb⟩) = Φ v (⟨a, ha⟩ + ⟨b, hb⟩)
            rw [map_add, map_add, haeq, hbeq]⟩
        zero_mem' := ⟨zero_mem _, by
          change Φ u 0 = Φ v 0
          simp⟩
        inv_mem' := by
          rintro a ⟨ha, haeq⟩
          exact ⟨inv_mem ha, by
            change Φ u (⟨a, ha⟩⁻¹) = Φ v (⟨a, ha⟩⁻¹)
            rw [map_inv₀, map_inv₀, haeq]⟩
        algebraMap_mem' := fun q ↦ ⟨IntermediateField.algebraMap_mem _ q, by
          change Φ u (algebraMap ℚ (P.E s) q) = Φ v (algebraMap ℚ (P.E s) q)
          simp⟩ }
    have hK_le : P.K ≤ S := fun k hk ↦ ⟨(le_sup_left : P.K ≤ P.E_field s) hk, by
      change Φ u (algebraMap P.K (P.E s) ⟨k, hk⟩) = Φ v (algebraMap P.K (P.E s) ⟨k, hk⟩)
      simp⟩
    have hN_le : P.N_field s ≤ S := fun n hn ↦
      ⟨(le_sup_right : P.N_field s ≤ P.E_field s) hn, AlgHom.congr_fun huv ⟨n, hn⟩⟩
    obtain ⟨_, hxeq⟩ := (sup_le hK_le hN_le) x.2
    exact hxeq
  have hcard : Fintype.card (P.Φ s) = Fintype.card (P.N s →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card ℚ (P.N s) ℂ, P.finrank_N_over_Q s]
    exact P.numInfPlaces_E s
  exact (Fintype.bijective_iff_injective_and_card (P.resN s)).2 ⟨hinj, hcard⟩

/-- Bijection `P.Φ s ≃ (P.N s →ₐ[ℚ] ℂ)`. -/
def equivNAlgHom : P.Φ s ≃ (P.N s →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (P.resN s) (P.resN_bijective s)

/-- Restriction of an infinite place of `E` to a base embedding `M'' →ₐ[ℚ] ℂ`. -/
def resM'' (v : P.Φ s) : P.M'' →ₐ[ℚ] ℂ :=
  ((P.phiAlgHom s v).restrictScalars ℚ).comp (IsScalarTower.toAlgHom ℚ P.M'' (P.E s))

@[simp]
lemma resM''_apply (v : P.Φ s) (x : P.M'') :
    P.resM'' s v x = Φ v (algebraMap P.M'' (P.E s) x) := rfl

/-- Complex conjugation on `Hom(M'', ℂ)`. -/
def conjM'' (ν : P.M'' →ₐ[ℚ] ℂ) : P.M'' →ₐ[ℚ] ℂ := conjAutℚ.toAlgHom.comp ν

@[simp]
lemma conjM''_apply (ν : P.M'' →ₐ[ℚ] ℂ) (x : P.M'') : P.conjM'' ν x = star (ν x) := rfl

lemma conjM''_involutive : Function.Involutive P.conjM'' := by
  intro ν
  ext x
  simp

/-- The distinguished base embedding `ν₀'' : M'' ↪ ℂ`. -/
def ν₀'' : P.M'' →ₐ[ℚ] ℂ := P.M''.val

@[simp]
lemma ν₀''_apply (x : P.M'') : P.ν₀'' x = (x : ℂ) := rfl

lemma conjM''_ν₀''_ne : P.conjM'' P.ν₀'' ≠ P.ν₀'' := by
  intro h
  have hi_mem : Complex.I ∈ P.M'' :=
    P.F₀_le_M'' ((cycloField_ℂ_le_of_dvd P.four_dvd_q₀) (zetaℂ_four ▸ zetaℂ_mem_cycloField_ℂ 4))
  have hI_eq := AlgHom.congr_fun h ⟨Complex.I, hi_mem⟩
  simp only [conjM''_apply, ν₀''_apply, Complex.star_def, Complex.conj_I] at hI_eq
  exact Complex.I_ne_zero (neg_eq_self.1 hI_eq)

lemma resM''_tautPlace : P.resM'' s (P.tautPlace s) = P.ν₀'' := by
  ext x
  change Φ (P.tautPlace s) (algebraMap P.M'' (P.E s) x) = (x : ℂ)
  rw [P.phi_tautPlace s]
  rfl

open scoped Classical in
/-- The `a`-places of `E`: places restricting to `ν₀'' : M'' ↪ ℂ`. -/
def aPlaces : Finset (P.Φ s) :=
  Finset.univ.filter fun v : P.Φ s ↦ P.resM'' s v = P.ν₀''

open scoped Classical in
/-- The `c`-places (conjugate fibre): places restricting to `conjM'' ν₀''`. -/
def cPlaces : Finset (P.Φ s) :=
  Finset.univ.filter fun v : P.Φ s ↦ P.resM'' s v = P.conjM'' P.ν₀''

@[simp]
lemma mem_aPlaces {v : P.Φ s} : v ∈ P.aPlaces s ↔ P.resM'' s v = P.ν₀'' := by
  classical
  simp [aPlaces]

@[simp]
lemma mem_cPlaces {v : P.Φ s} : v ∈ P.cPlaces s ↔ P.resM'' s v = P.conjM'' P.ν₀'' := by
  classical
  simp [cPlaces]

/-! ### Cyclotomic coordinates `resCyclo`, `resCycloMod`, `resTwoPow` and uniform fibre sizes -/

lemma exists_unique_resCyclo (v : P.Φ s) :
    ∃! u : (ZMod (P.q₁ s))ˣ, Φ v (P.ζ s) = zetaℂ (P.q₁ s) ^ (u : ZMod (P.q₁ s)).val := by
  have hprim : IsPrimitiveRoot (Φ v (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective (Φ v).injective
  obtain ⟨k, hk_lt, hk_eq⟩ := (isPrimitiveRoot_zetaℂ (P.q₁ s)).eq_pow_of_pow_eq_one hprim.pow_eq_one
  have hk_cop : k.Coprime (P.q₁ s) :=
    ((isPrimitiveRoot_zetaℂ (P.q₁ s)).pow_iff_coprime (NeZero.pos _) k).1 (hk_eq.symm ▸ hprim)
  have hunit : IsUnit (k : ZMod (P.q₁ s)) := (ZMod.isUnit_iff_coprime k (P.q₁ s)).2 hk_cop
  refine ⟨hunit.unit, ?_, fun u' hu' ↦ ?_⟩
  · dsimp only
    have hval : (hunit.unit : ZMod (P.q₁ s)).val = k := by
      simpa using ZMod.val_natCast_of_lt hk_lt
    rw [hval, hk_eq]
  · dsimp only at hu'
    apply Units.ext
    apply ZMod.val_injective (P.q₁ s)
    have hval : (hunit.unit : ZMod (P.q₁ s)).val = k := by
      simpa using ZMod.val_natCast_of_lt hk_lt
    rw [hval]
    exact (isPrimitiveRoot_zetaℂ (P.q₁ s)).pow_inj (ZMod.val_lt _) hk_lt (hu'.symm.trans hk_eq.symm)

/-- The cyclotomic coordinate `resCyclo v ∈ (ℤ/q₁)ˣ`, characterized by
`Φ v ζ = exp(2πi / q₁) ^ (resCyclo v)`. -/
def resCyclo (v : P.Φ s) : (ZMod (P.q₁ s))ˣ := (P.exists_unique_resCyclo s v).choose

lemma phi_zeta_eq_pow_resCyclo (v : P.Φ s) :
    Φ v (P.ζ s) = zetaℂ (P.q₁ s) ^ (P.resCyclo s v : ZMod (P.q₁ s)).val :=
  (P.exists_unique_resCyclo s v).choose_spec.1

lemma resCyclo_eq_iff (v : P.Φ s) (u : (ZMod (P.q₁ s))ˣ) :
    P.resCyclo s v = u ↔ Φ v (P.ζ s) = zetaℂ (P.q₁ s) ^ (u : ZMod (P.q₁ s)).val :=
  ⟨fun h ↦ h ▸ P.phi_zeta_eq_pow_resCyclo s v,
    fun h ↦ ((P.exists_unique_resCyclo s v).choose_spec.2 u h).symm⟩

/-- Reduction of `resCyclo` modulo any divisor `m ∣ q₁`. -/
def resCycloMod {m : ℕ} (h : m ∣ P.q₁ s) (v : P.Φ s) : (ZMod m)ˣ :=
  ZMod.unitsMap h (P.resCyclo s v)

lemma two_pow_dvd_q₁ {P : Parameters} {s : ℕ} : 2 ^ (s + 1) ∣ P.q₁ s :=
  (dvd_of_eq (pow_succ' 2 s)).trans (mul_dvd_mul P.two_dvd_q₀ (dvd_mul_left _ _))

/-- Restriction of `resCyclo` modulo `2 ^ (s + 1)`. -/
def resTwoPow (v : P.Φ s) : (ZMod (2 ^ (s + 1)))ˣ :=
  P.resCycloMod s two_pow_dvd_q₁ v

/-- On any fixed fibre of `resM''`, `resCyclo` is injective. -/
lemma eq_of_resM''_eq_of_resCyclo_eq {u v : P.Φ s}
    (hm : P.resM'' s u = P.resM'' s v) (hc : P.resCyclo s u = P.resCyclo s v) : u = v := by
  apply (P.equivNAlgHom s).injective
  apply AlgHom.ext
  intro x
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ P.N_field s, P.resN s u ⟨z, hz⟩ = P.resN s v ⟨z, hz⟩}
      mul_mem' := by
        rintro a b ⟨ha, haeq⟩ ⟨hb, hbeq⟩
        exact ⟨mul_mem ha hb, by
          change P.resN s u (⟨a, ha⟩ * ⟨b, hb⟩) = P.resN s v (⟨a, ha⟩ * ⟨b, hb⟩)
          rw [map_mul, map_mul, haeq, hbeq]⟩
      one_mem' := ⟨one_mem _, by change P.resN s u 1 = P.resN s v 1; simp⟩
      add_mem' := by
        rintro a b ⟨ha, haeq⟩ ⟨hb, hbeq⟩
        exact ⟨add_mem ha hb, by
          change P.resN s u (⟨a, ha⟩ + ⟨b, hb⟩) = P.resN s v (⟨a, ha⟩ + ⟨b, hb⟩)
          rw [map_add, map_add, haeq, hbeq]⟩
      zero_mem' := ⟨zero_mem _, by change P.resN s u 0 = P.resN s v 0; simp⟩
      inv_mem' := by
        rintro a ⟨ha, haeq⟩
        exact ⟨inv_mem ha, by
          change P.resN s u (⟨a, ha⟩⁻¹) = P.resN s v (⟨a, ha⟩⁻¹)
          rw [map_inv₀, map_inv₀, haeq]⟩
      algebraMap_mem' := fun q ↦ ⟨IntermediateField.algebraMap_mem _ q, by
        change P.resN s u (algebraMap ℚ (P.N s) q) = P.resN s v (algebraMap ℚ (P.N s) q)
        simp⟩ }
  have hM'' : P.M'' ≤ S := fun a ha ↦ ⟨P.M''_le_N s ha, AlgHom.congr_fun hm ⟨a, ha⟩⟩
  have hF₁ : P.F₁ s ≤ S := by
    rw [F₁, ParametersCore.F₁, cycloField_ℂ, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    refine ⟨(le_sup_right : P.F₁ s ≤ P.N_field s) (zetaℂ_mem_cycloField_ℂ (P.q₁ s)), ?_⟩
    change Φ u (P.ζ s) = Φ v (P.ζ s)
    rw [P.phi_zeta_eq_pow_resCyclo s u, P.phi_zeta_eq_pow_resCyclo s v, hc]
  have hN : P.N_field s ≤ S := by
    rw [P.N_field_eq_M''_sup_F₁ s]
    exact sup_le hM'' hF₁
  exact (hN x.2).2

private lemma modEq_of_zetaℂ_pow_eq {n a b : ℕ} [NeZero n]
    (h : zetaℂ n ^ a = zetaℂ n ^ b) : a ≡ b [MOD n] := by
  have hprim := isPrimitiveRoot_zetaℂ n
  have ha : zetaℂ n ^ (a % n) = zetaℂ n ^ a := by
    conv_rhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
  have hb : zetaℂ n ^ (b % n) = zetaℂ n ^ b := by
    conv_rhs => rw [← Nat.div_add_mod b n, pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
  exact hprim.pow_inj (Nat.mod_lt a (NeZero.pos n)) (Nat.mod_lt b (NeZero.pos n))
    (ha.trans (h.trans hb.symm))

private lemma card_unitsMap_fiber (u₀ : (ZMod P.q₀)ˣ) :
    Fintype.card {u : (ZMod (P.q₁ s))ˣ // ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) u = u₀} =
      towerDeg s := by
  let f := ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s))
  have hsurj : Function.Surjective f := ZMod.unitsMap_surjective _
  have hidx : f.ker.index = P.q₀.totient := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hker : Nat.card f.ker = towerDeg s := by
    have hmul := f.ker.card_mul_index
    simp_rw [hidx, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, P.totient_q₁ s] at hmul
    rw [Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.2 (NeZero.pos P.q₀)) (by linarith)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : (ZMod (P.q₁ s))ˣ, f u₁ = u₀ := hsurj u₀
  let e : f.ker ≃ {u : (ZMod (P.q₁ s))ˣ // f u = u₀} :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k * u₁, by simp [map_mul, MonoidHom.mem_ker.1 hk, hu₁]⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u * u₁⁻¹, by simp [MonoidHom.mem_ker, map_mul, hu, hu₁]⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by simp) }
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e, hker]

open scoped Classical in
/-- Every fibre of `resM'' : P.Φ s → (P.M'' →ₐ[ℚ] ℂ)` has cardinality `towerDeg s`. -/
lemma card_fiber_resM'' (m : P.M'' →ₐ[ℚ] ℂ) :
    (Finset.univ.filter fun v : P.Φ s ↦ P.resM'' s v = m).card = towerDeg s := by
  have hζ₀ : zetaℂ P.q₀ = zetaℂ (P.q₁ s) ^ towerDeg s := by
    have hq₀ : (P.q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have ht : (towerDeg s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    simp only [zetaℂ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp [hq₀, ht]
  have h_le (m' : P.M'' →ₐ[ℚ] ℂ) :
      (Finset.univ.filter fun v : P.Φ s ↦ P.resM'' s v = m').card ≤ towerDeg s := by
    let z₀ : P.M'' := ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩
    have hprim_m' : IsPrimitiveRoot (m' z₀) P.q₀ :=
      ((isPrimitiveRoot_zetaℂ_in P.q₀).map_of_injective
        (IntermediateField.inclusion P.F₀_le_M'').injective).map_of_injective m'.injective
    obtain ⟨k, hk_lt, hk_eq⟩ := (isPrimitiveRoot_zetaℂ P.q₀).eq_pow_of_pow_eq_one hprim_m'.pow_eq_one
    have hk_cop : k.Coprime P.q₀ :=
      ((isPrimitiveRoot_zetaℂ P.q₀).pow_iff_coprime (NeZero.pos _) k).1 (hk_eq.symm ▸ hprim_m')
    let u₀ : (ZMod P.q₀)ˣ := ((ZMod.isUnit_iff_coprime k P.q₀).2 hk_cop).unit
    have hmod_m' (v : P.Φ s) (hv : P.resM'' s v = m') :
        ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) (P.resCyclo s v) = u₀ := by
      have h1 : Φ v (algebraMap P.M'' (P.E s) z₀) = zetaℂ P.q₀ ^ k := by
        rw [← P.resM''_apply s v z₀, hv, ← hk_eq]
      have h2 : algebraMap P.M'' (P.E s) z₀ = P.ζ s ^ towerDeg s := Subtype.ext hζ₀
      rw [h2, map_pow, P.phi_zeta_eq_pow_resCyclo s v, ← pow_mul, mul_comm, pow_mul, ← hζ₀] at h1
      have hmod : (P.resCyclo s v : ZMod (P.q₁ s)).val ≡ k [MOD P.q₀] := modEq_of_zetaℂ_pow_eq h1
      apply Units.ext
      change ZMod.castHom (P.q₀.dvd_mul_right (towerDeg s)) (ZMod P.q₀)
        (P.resCyclo s v : ZMod (P.q₁ s)) = (k : ZMod P.q₀)
      rw [← ZMod.natCast_zmod_val (P.resCyclo s v : ZMod (P.q₁ s)), map_natCast]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
    have hinj : Function.Injective (fun v : {v : P.Φ s // P.resM'' s v = m'} ↦
        (⟨P.resCyclo s v.1, hmod_m' v.1 v.2⟩ :
          {u : (ZMod (P.q₁ s))ˣ // ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) u = u₀})) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      exact Subtype.ext (P.eq_of_resM''_eq_of_resCyclo_eq s (ha.trans hb.symm) (congrArg Subtype.val hab))
    rw [← Fintype.card_subtype, ← P.card_unitsMap_fiber s u₀]
    exact Fintype.card_le_of_injective _ hinj
  have hsum_eq : ∑ m' : P.M'' →ₐ[ℚ] ℂ,
      (Finset.univ.filter fun v : P.Φ s ↦ P.resM'' s v = m').card =
      ∑ _m' : P.M'' →ₐ[ℚ] ℂ, towerDeg s := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := P.resM'' s)
      (s := (Finset.univ : Finset (P.Φ s))) (t := (Finset.univ : Finset (P.M'' →ₐ[ℚ] ℂ)))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib, Finset.card_univ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      AlgHom.card ℚ P.M'' ℂ, ← degM'', mul_comm]
    exact P.numInfPlaces_E s
  exact (Finset.sum_eq_sum_iff_of_le (fun m' _ ↦ h_le m')).1 hsum_eq m (Finset.mem_univ m)

lemma card_aPlaces : (P.aPlaces s).card = towerDeg s := by
  classical
  simpa [aPlaces] using P.card_fiber_resM'' s P.ν₀''

lemma card_cPlaces : (P.cPlaces s).card = towerDeg s := by
  classical
  simpa [cPlaces] using P.card_fiber_resM'' s (P.conjM'' P.ν₀'')

lemma resCycloMod_q₀_of_mem_aPlaces {v : P.Φ s} (hv : v ∈ P.aPlaces s) :
    P.resCycloMod s (P.q₀.dvd_mul_right (towerDeg s)) v = 1 := by
  have hζ₀ : zetaℂ P.q₀ = zetaℂ (P.q₁ s) ^ towerDeg s := by
    have hq₀ : (P.q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have ht : (towerDeg s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    simp only [zetaℂ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp [hq₀, ht]
  have h1 : Φ v (algebraMap P.M'' (P.E s) ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩) =
      zetaℂ P.q₀ := by
    have := AlgHom.congr_fun (P.mem_aPlaces s |>.1 hv)
      ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩
    simpa [resM''_apply] using this
  have h2 : algebraMap P.M'' (P.E s) ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩ =
      P.ζ s ^ towerDeg s := Subtype.ext hζ₀
  rw [h2, map_pow, P.phi_zeta_eq_pow_resCyclo s v, ← pow_mul, mul_comm, pow_mul, ← hζ₀] at h1
  have hmod : (P.resCyclo s v : ZMod (P.q₁ s)).val ≡ 1 [MOD P.q₀] :=
    modEq_of_zetaℂ_pow_eq (by simpa using h1)
  apply Units.ext
  change ZMod.castHom (P.q₀.dvd_mul_right (towerDeg s)) (ZMod P.q₀)
    (P.resCyclo s v : ZMod (P.q₁ s)) = 1
  rw [← ZMod.natCast_zmod_val (P.resCyclo s v : ZMod (P.q₁ s)), map_natCast]
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod

lemma resCycloMod_q₀_of_mem_cPlaces {v : P.Φ s} (hv : v ∈ P.cPlaces s) :
    P.resCycloMod s (P.q₀.dvd_mul_right (towerDeg s)) v = -1 := by
  have hζ₀ : zetaℂ P.q₀ = zetaℂ (P.q₁ s) ^ towerDeg s := by
    have hq₀ : (P.q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have ht : (towerDeg s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    simp only [zetaℂ, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp [hq₀, ht]
  have h1 : Φ v (algebraMap P.M'' (P.E s) ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩) =
      star (zetaℂ P.q₀) := by
    have := AlgHom.congr_fun (P.mem_cPlaces s |>.1 hv)
      ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩
    simpa [resM''_apply] using this
  have h2 : algebraMap P.M'' (P.E s) ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩ =
      P.ζ s ^ towerDeg s := Subtype.ext hζ₀
  have hstar : star (zetaℂ P.q₀) = zetaℂ P.q₀ ^ (P.q₀ - 1) := by
    have hnorm : ‖zetaℂ P.q₀‖ = 1 := (isPrimitiveRoot_zetaℂ P.q₀).norm'_eq_one NeZero.out
    rw [Complex.star_def, ← Complex.inv_eq_conj hnorm]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le]
    exact (isPrimitiveRoot_zetaℂ P.q₀).pow_eq_one
  rw [h2, map_pow, P.phi_zeta_eq_pow_resCyclo s v, ← pow_mul, mul_comm, pow_mul, ← hζ₀, hstar] at h1
  have hmod : (P.resCyclo s v : ZMod (P.q₁ s)).val ≡ P.q₀ - 1 [MOD P.q₀] :=
    modEq_of_zetaℂ_pow_eq h1
  apply Units.ext
  change ZMod.castHom (P.q₀.dvd_mul_right (towerDeg s)) (ZMod P.q₀)
    (P.resCyclo s v : ZMod (P.q₁ s)) = -1
  rw [← ZMod.natCast_zmod_val (P.resCyclo s v : ZMod (P.q₁ s)), map_natCast]
  have hcast : ((P.resCyclo s v : ZMod (P.q₁ s)).val : ZMod P.q₀) = ((P.q₀ - 1 : ℕ) : ZMod P.q₀) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
  have hneg : ((P.q₀ - 1 : ℕ) : ZMod P.q₀) = -1 := by
    rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one]
  exact hcast.trans hneg

/-- Bijection between `cPlaces` and `{u : (ZMod (P.q₁ s))ˣ // ZMod.unitsMap h u = -1}`
(used for Behrend sparsity on the `c`-fibre). -/
def cPlacesEquivUnitsNegOne :
    P.cPlaces s ≃ {u : (ZMod (P.q₁ s))ˣ // ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) u = -1} :=
  Equiv.ofBijective
    (fun v ↦ ⟨P.resCyclo s v.1, P.resCycloMod_q₀_of_mem_cPlaces s v.2⟩)
    (by
      have hinj : Function.Injective (fun v : P.cPlaces s ↦
          (⟨P.resCyclo s v.1, P.resCycloMod_q₀_of_mem_cPlaces s v.2⟩ :
            {u : (ZMod (P.q₁ s))ˣ // ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s)) u = -1})) := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
        apply Subtype.ext
        exact P.eq_of_resM''_eq_of_resCyclo_eq s
          ((P.mem_cPlaces s |>.1 hu).trans (P.mem_cPlaces s |>.1 hv).symm)
          (congrArg Subtype.val heq)
      have hcard_lhs : Fintype.card (P.cPlaces s) = towerDeg s := by
        rw [Fintype.card_coe, P.card_cPlaces s]
      exact (Fintype.bijective_iff_injective_and_card _).2
        ⟨hinj, hcard_lhs.trans (P.card_unitsMap_fiber s (-1)).symm⟩)

/-! ### Roots of unity, norms, traces, and `d ^ n ≠ -1 mod q₀` -/

/-- The involution `star` of the CM field `E` inverts `ζ`. -/
@[simp]
lemma star_zeta {P : Parameters} {s : ℕ} : star (P.ζ s) = (P.ζ s)⁻¹ := by
  have h_norm : ‖Φ (P.tautPlace s) (P.ζ s)‖ = 1 :=
    (isPrimitiveRoot_zeta.map_of_injective (Φ (P.tautPlace s)).injective).norm'_eq_one NeZero.out
  refine (Φ (P.tautPlace s)).injective ?_
  rw [map_star_complex, map_inv₀, Complex.star_def, ← Complex.inv_eq_conj h_norm]

/-- No power of `d` is congruent to `-1` modulo `q₀`. -/
lemma d_pow_ne_neg_one (n : ℕ) : (P.d : ZMod P.q₀) ^ n ≠ -1 := by
  obtain ⟨w, hw⟩ : Odd P.d := P.d_prime.odd_of_ne_two (P.sixty_four_lt_d.trans' (by norm_num)).ne'
  have hd : (P.d : ZMod P.q₀) = 2 * w + 1 := by simp [hw]
  have h_zero : 2 * (P.d + 1 : ZMod P.q₀) = 0 :=
    mod_cast (ZMod.natCast_eq_zero_iff _ _).2 P.q₀_dvd_and_not_dvd.1
  have h_ne : (P.d + 1 : ZMod P.q₀) ≠ 0 :=
    mod_cast (ZMod.natCast_eq_zero_iff _ _).not.2 P.q₀_dvd_and_not_dvd.2
  have h_sq : (P.d : ZMod P.q₀) ^ 2 = 1 := by linear_combination (P.d + 1) * hd + w * h_zero
  induction n using Nat.twoStepInduction with
  | zero => exact fun h_one ↦ h_ne (by linear_combination hd + (w + 1) * h_one)
  | one => exact fun h_one ↦ h_ne (by linear_combination h_one)
  | more n ih _ => simpa [pow_add, h_sq] using ih

/-- Embedding of `E₀ = K(ζ_{q₁})` into `ℚ(ζ_{q₁ d})`. -/
private def toCycloFieldE₀ {P : Parameters} {s : ℕ} :
    P.E₀ s →ₐ[ℚ] cycloField (P.q₁ s * P.d) :=
  have hζ := zeta_spec (P.q₁ s * P.d) ℚ (cycloField (P.q₁ s * P.d))
  let _ : Algebra P.K (cycloField (P.q₁ s * P.d)) :=
    (QuadField.embOfPrimitiveRoot P.d (hζ.pow NeZero.one_le rfl)).toAlgebra
  have : IsScalarTower ℚ P.K (cycloField (P.q₁ s * P.d)) :=
    IsScalarTower.of_algebraMap_eq fun q ↦
      ((QuadField.embOfPrimitiveRoot P.d (hζ.pow NeZero.one_le rfl)).commutes q).symm
  have hK_alg : P.E₀ s →ₐ[P.K] cycloField (P.q₁ s * P.d) :=
    let pb := (isPrimitiveRoot_zeta₀ (P := P) (s := s)).powerBasis P.K
    pb.lift (zeta (P.q₁ s * P.d) ℚ (cycloField (P.q₁ s * P.d)) ^ P.d) (by
      rw [IsPrimitiveRoot.powerBasis_gen,
        ← isPrimitiveRoot_zeta₀.minpoly_eq_cyclotomic_of_irreducible (P.irreducible_cyclotomic s),
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact (hζ.pow NeZero.one_le (mul_comm ..)).isRoot_cyclotomic NeZero.one_le)
  hK_alg.restrictScalars ℚ

/-- Every root of unity of `E = K · M'(ζ_{q₁})` is a power of `ζ` of exponent `< q₁`. -/
lemma exists_zeta_pow_eq {P : Parameters} {s : ℕ} {y : P.E s} (hy : IsOfFinOrder y) :
    ∃ k < P.q₁ s, P.ζ s ^ k = y := by
  -- Step 1: `ℚ(y)` is an abelian subfield of `E ≤ M_gal ⊔ E₀`, hence `y ∈ E₀` by commutator lemma.
  have hq₀_half : cycloField_ℂ (P.q₀ / 2) ≤ P.E₀_field s := by
    have : NeZero (P.q₀ / 2) := ⟨by
      have h16 : 16 ≤ P.q₀ :=
        Nat.le_of_dvd (NeZero.pos _) ((by norm_num : 16 ∣ 18480).trans P.dvd_q₀)
      omega⟩
    exact (cycloField_ℂ_le_of_dvd (Nat.div_dvd_of_dvd P.two_dvd_q₀)).trans (P.F₀_le_E₀ s)
  let Qy : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {(y : ℂ)}
  have hy_ord : IsOfFinOrder (y : ℂ) := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by simpa [← map_pow] using congrArg Subtype.val hpow⟩
  have : NeZero (orderOf (y : ℂ)) := ⟨hy_ord.orderOf_pos.ne'⟩
  have hprim_y : IsPrimitiveRoot (y : ℂ) (orderOf (y : ℂ)) := IsPrimitiveRoot.orderOf (y : ℂ)
  have : IsCyclotomicExtension {orderOf (y : ℂ)} ℚ Qy :=
    hprim_y.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ Qy := IsCyclotomicExtension.finite {orderOf (y : ℂ)} ℚ Qy
  have : IsAbelianGalois ℚ Qy := IsCyclotomicExtension.isAbelianGalois {orderOf (y : ℂ)} ℚ Qy
  have hQy_le : Qy ≤ P.M_gal ⊔ P.E₀_field s := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    have hE_le : P.E_field s ≤ P.M_gal ⊔ P.E₀_field s := by
      rw [P.E_field_eq_M''_sup_E₀ s]
      exact sup_le (sup_le (le_trans (IntermediateField.le_normalClosure P.M') le_sup_left)
        (le_trans (P.F₀_le_E₀ s) le_sup_right)) le_sup_right
    exact hE_le y.2
  have hy_mem_E₀ : (y : ℂ) ∈ P.E₀_field s :=
    abelianSubfield_sup_le (fun K₀ hfin hab hle ↦
      (P.abelianSubfield_le_cyclo K₀ hfin hab hle).trans hq₀_half) hQy_le
      (IntermediateField.subset_adjoin ℚ {(y : ℂ)} (Set.mem_singleton _))
  -- Step 2: Apply the cyclotomic root-of-unity bound inside `E₀ = K(ζ_{q₁})`.
  set y₀ : P.E₀ s := ⟨(y : ℂ), hy_mem_E₀⟩
  have hy₀_eq : algebraMap (P.E₀ s) (P.E s) y₀ = y := Subtype.ext rfl
  have hy₀_ord : IsOfFinOrder y₀ := by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hy
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, (algebraMap (P.E₀ s) (P.E s)).injective ?_⟩
    rw [map_pow, map_one, hy₀_eq, hpow]
  refine isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one ?_
  rw [← hy₀_eq, ← map_pow, ← map_one (algebraMap (P.E₀ s) (P.E s))]
  congr 1
  by_contra h_ne
  have : NeZero (orderOf y₀) := ⟨hy₀_ord.orderOf_pos.ne'⟩
  have h_dvd : orderOf y₀ ∣ P.q₁ s * P.d := by
    simpa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := P.q₁ s * P.d), parity_simps,
      even_iff_two_dvd.2 P.two_dvd_q₀] using NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
        ((IsPrimitiveRoot.orderOf y₀).map_of_injective toCycloFieldE₀.injective)
  have h_prim : IsPrimitiveRoot (y₀ ^ P.q₁ s) P.d :=
    .iff_orderOf.2 (orderOf_eq_prime (by rwa [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]) h_ne)
  have h_mul : P.d.totient * (P.q₁ s).totient ≤ 2 * (P.q₁ s).totient :=
    (totient_mul_totient_le_finrank _ _ (P.coprime_q₁_d s) isPrimitiveRoot_zeta₀ h_prim).trans
      (P.finrank_E₀_over_Q s).le
  rw [Nat.totient_prime P.d_prime] at h_mul
  have h_le : P.d - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h_mul (Nat.totient_pos.2 (NeZero.pos _))
  exact absurd P.sixty_four_lt_d (by omega)

/-- The norm of `ζ` from `E` to `K` is `1`. -/
lemma norm_zeta_eq_one {P : Parameters} {s : ℕ} : Algebra.norm P.K (P.ζ s) = 1 := by
  have : FiniteDimensional (P.E₀ s) (P.E s) := FiniteDimensional.right ℚ (P.E₀ s) (P.E s)
  have : Module.Free (P.E₀ s) (P.E s) := Module.Free.of_divisionRing (P.E₀ s) (P.E s)
  have : Module.Free P.K (P.E₀ s) := Module.Free.of_divisionRing P.K (P.E₀ s)
  have h_le : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_q₀.mul_right _)
  have hE₀ : Algebra.norm P.K (P.ζ₀ s) = 1 :=
    isPrimitiveRoot_zeta₀.norm_eq_one (by omega) (P.irreducible_cyclotomic s)
  rw [ζ, ← Algebra.norm_norm (R := P.K) (S := P.E₀ s), Algebra.norm_algebraMap, map_pow, hE₀,
    one_pow]

/-- The norm of `ζ - 1` from `E` to `K` is `1`. -/
lemma norm_zeta_sub_one_eq_one {P : Parameters} {s : ℕ} : Algebra.norm P.K (P.ζ s - 1) = 1 := by
  have : FiniteDimensional (P.E₀ s) (P.E s) := FiniteDimensional.right ℚ (P.E₀ s) (P.E s)
  have : Module.Free (P.E₀ s) (P.E s) := Module.Free.of_divisionRing (P.E₀ s) (P.E s)
  have : Module.Free P.K (P.E₀ s) := Module.Free.of_divisionRing P.K (P.E₀ s)
  have h_dvd : 12 ∣ P.q₁ s := (show 12 ∣ 18480 by norm_num).trans (P.dvd_q₀.mul_right (towerDeg s))
  have h_two_lt : 2 < P.q₁ s := lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (NeZero.pos _) h_dvd)
  have h_not_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : p ^ k ≠ P.q₁ s := by
    intro h_eq
    rw [← h_eq] at h_dvd
    have h_two : 2 = p :=
      Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp (.trans (by norm_num) h_dvd)
    have h_three : 3 = p :=
      Nat.prime_eq_prime_of_dvd_pow Nat.prime_three hp (.trans (by norm_num) h_dvd)
    omega
  have hE₀ : Algebra.norm P.K (P.ζ₀ s - 1) = 1 := by
    rw [isPrimitiveRoot_zeta₀.sub_one_norm_eq_eval_cyclotomic h_two_lt (P.irreducible_cyclotomic s),
      eval_one_cyclotomic_not_prime_pow h_not_prime_pow, Int.cast_one]
  have hsub : P.ζ s - 1 = algebraMap (P.E₀ s) (P.E s) (P.ζ₀ s - 1) := by simp [ζ]
  rw [hsub, ← Algebra.norm_norm (R := P.K) (S := P.E₀ s), Algebra.norm_algebraMap, map_pow, hE₀,
    one_pow]

/-- The product of `Φ v y` over all infinite places `v` of `E` is the norm of `y` from `E` to `K`. -/
lemma prod_phi_eq_norm {P : Parameters} {s : ℕ} {y : P.E s} :
    ∏ v : NumberField.InfinitePlace (P.E s), Φ v y = Algebra.norm P.K y := by
  have : FiniteDimensional P.K (P.E s) := FiniteDimensional.right ℚ P.K (P.E s)
  have h := Algebra.norm_eq_prod_embeddings P.K (E := ℂ) y
  change ∏ v : P.Φ s, P.phiAlgHom s v y = algebraMap P.K ℂ (Algebra.norm P.K y)
  rw [h]
  exact Fintype.prod_equiv (P.equivKAlgHom s) (fun v ↦ P.phiAlgHom s v y) (fun σ ↦ σ y) fun _ ↦ rfl

/-- The trace of `z` from `E` to `K`, as a complex number, is the sum of `Φ τ z`. -/
lemma coe_trace_eq_sum {P : Parameters} {s : ℕ} (z : P.E s) :
    (Algebra.trace P.K (P.E s) z : ℂ) = ∑ τ : InfinitePlace (P.E s), Φ τ z := by
  have : FiniteDimensional P.K (P.E s) := FiniteDimensional.right ℚ P.K (P.E s)
  have h := trace_eq_sum_embeddings (K := P.K) (L := P.E s) (E := ℂ) (x := z)
  change algebraMap P.K ℂ (Algebra.trace P.K (P.E s) z) = ∑ τ : P.Φ s, P.phiAlgHom s τ z
  rw [h]
  exact (Fintype.sum_equiv (P.equivKAlgHom s) (fun v ↦ P.phiAlgHom s v z) (fun σ ↦ σ z)
    fun _ ↦ rfl).symm

end New.General.Parameters

end Parameters

end