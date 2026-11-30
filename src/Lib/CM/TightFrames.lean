module

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.NumberTheory.NumberField.SignApproximation
public import Lib.ClassField.Places.ValuationSubrings
public import Lib.General.LinearAlgebra.PolarDecomposition
public import Lib.CM.Polarization
public import Lib.Weil.Construction.ThetaDictionary

/-!
# Block-diagonal `𝓞 L`-tight frames, Cone-and-Coset Lemma, and unit linear forms

This file formalizes block-diagonal tight frames over `𝓞 L` for a tower of CM fields `E / L`,
Hermitian pullback to `New.fockForm`, the elementary Cone-and-Coset Lemma for the norm monoid
`S_L ⊆ 𝓞 F`, simultaneous Hermitian square-root rounding and rank-1 decomposition over `𝓞 L`,
split-prime local exactness modulo `c_*²`, global per-place scaling `ρ_τ` with universal
unit-linear-form seed vectors, and tight-frame existence.

## Main definitions and results

* `New.Tower.IsInducedCMType`, `New.Tower.CMTypeDatum.induce`: CM types on `E` induced from `T_L` on `L`,
  with the fiber bijection `IsInducedCMType.fiberEquivAlgHom` and trace formula
  `IsInducedCMType.phi_trace_eq_sum_fiber`.
* `New.Tower.traceHerm`, `New.Tower.gramMatrix`, `New.Tower.dualCoord`: the `L`-valued Hermitian form
  `h(x, y) = Tr_{E/L}(x ȳ)` and dual-coordinate dictionary.
* `New.Tower.IsOLTightFrame`: block-diagonal `𝓞 L`-tight frames, with
  combinatorics (`repeat_vectors`, `mul_left`, `sumElim`, `of_coprime`, `mul_primitiveRoot_pow`),
  the `g = 1` equivalence with `New.IsTightFrame`
  (`isOLTightFrame_iff_isTightFrame_of_quadField`), and the Gram-matrix equivalence
  `isOLTightFrame_iff_gram`.
* `New.Tower.framePullback`, `New.Tower.sum_pullForm_cmHermitianForm_eq_fockForm`,
  `New.Tower.framePullback_comm_cmAction`: exact Layer-1 pullback of `cmHermitianForm T_L j_L` to
  `New.fockForm (InfinitePlace E × n)` and commutation with `cmAction`.
* `New.Tower.normMonoid`, `New.Tower.lemma_cone_and_coset`: the norm monoid `S_L ⊆ 𝓞 F` and the
  elementary Cone-and-Coset Lemma.
* `New.Tower.exists_hermitian_sum_rankOne_over_OL`: simultaneous Hermitian rounding + off-diagonal
  elimination + diagonal Cone-and-Coset decomposition over `𝓞 L`.
* `New.Tower.exists_split_rankOne_mod_ideal`, `New.Tower.exists_local_exact_vectors_in_lattice`:
  split-prime local exactness modulo `c_*²` inside a unimodular lattice `Λ`.
* `New.Tower.perPlaceScale`, `New.Tower.HasUnitLinearFormOL`,
  `New.Tower.exists_universal_unitLinearForm_seeds`: global per-place scale `ρ_τ` and finite
  universal seed set `U ⊂ Λ` covering every prime `p` and `p`-adic place `ιₚ`.
* `New.Tower.exists_isOLTightFrame_integral`, `New.Tower.exists_isOLTightFrame_integral_tower`:
  integral tight frames in `𝓞 E`.
* `New.Tower.exists_isOLTightFrame_with_seeds`, `New.Tower.exists_isOLTightFrame_with_unitLinearForm`,
  `New.Tower.exists_isOLTightFrame_with_multiplicity_floor`: dense `𝓞 L`-tight frames of all
  sufficiently large bounds `ℓ ≥ L₀` containing universal unit-linear-form vectors, and
  coprime-length / multiplicity-floor frames.

## Relation to the literature

Extends the `g = 1` tight-frame construction (`New.IsTightFrame` in
`Lib.General.LinearAlgebra.PolarDecomposition`, `New.Derivatives.Vacuum.TightFrames`, and
`New.Derivatives.Vacuum.ShortVectors`) to arbitrary-degree CM base fields `L` (`[L : ℚ] = 2g`).
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Finset
open scoped ComplexConjugate ComplexOrder nonZeroDivisors

namespace New.Tower

/-! ## Section 1: Induced CM types, trace-Hermitian form, and `IsOLTightFrame` -/

section InducedCMType

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- A CM type `T_E` on `E` is **induced** from a CM type `T_L` on `L` if every chosen embedding
`T_E.Φ τ` restricts on `L` to `T_L.Φ (τ.comap (algebraMap L E))`. -/
def IsInducedCMType (T_L : CMTypeDatum L) (T_E : CMTypeDatum E) : Prop :=
  ∀ τ : InfinitePlace E,
    (T_E.Φ τ).comp (algebraMap L E) = T_L.Φ (τ.comap (algebraMap L E))

namespace IsInducedCMType

lemma apply {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (h : IsInducedCMType T_L T_E)
    (τ : InfinitePlace E) (x : L) :
    T_E.Φ τ (algebraMap L E x) = T_L.Φ (τ.comap (algebraMap L E)) x :=
  RingHom.congr_fun (h τ) x

/-- The `φ`-fiber of infinite places of `E` lying over `φ : InfinitePlace L`. -/
def fiber (L E : Type*) [Field L] [Field E] [Algebra L E] [NumberField E]
    (φ : InfinitePlace L) : Finset (InfinitePlace E) :=
  Finset.univ.filter fun τ : InfinitePlace E ↦ τ.comap (algebraMap L E) = φ

@[simp]
lemma mem_fiber [NumberField E] {φ : InfinitePlace L} {τ : InfinitePlace E} :
    τ ∈ fiber L E φ ↔ τ.comap (algebraMap L E) = φ := by
  simp [fiber]

end IsInducedCMType

end InducedCMType

/-- Every CM type `T_L` on a CM field `L` induces a canonical CM type on any CM extension `E / L`. -/
def CMTypeDatum.induce {L : Type*} [Field L] [NumberField L] [IsCMField L]
    (T_L : CMTypeDatum L) (E : Type*) [Field E] [NumberField E] [IsCMField E] [Algebra L E] :
    CMTypeDatum E where
  Φ τ :=
    letI := Classical.decEq (L →+* ℂ)
    if τ.embedding.comp (algebraMap L E) = T_L.Φ (τ.comap (algebraMap L E)) then
      τ.embedding
    else
      ComplexEmbedding.conjugate τ.embedding
  mk_Φ τ := by
    let := Classical.decEq (L →+* ℂ)
    split_ifs
    · exact InfinitePlace.mk_embedding τ
    · rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]

section InducedCMTypeCont

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

lemma isInducedCMType_induce [NumberField L] [IsCMField L] [NumberField E] [IsCMField E]
    (T_L : CMTypeDatum L) : IsInducedCMType T_L (T_L.induce E) := by
  intro τ
  classical
  dsimp only [CMTypeDatum.induce]
  split_ifs with h
  · exact h
  · have hmk : InfinitePlace.mk (τ.embedding.comp (algebraMap L E)) =
        InfinitePlace.mk (T_L.Φ (τ.comap (algebraMap L E))) := by
      rw [T_L.mk_Φ, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    rcases InfinitePlace.mk_eq_iff.mp hmk with h1 | h2
    · exact absurd h1 h
    · ext x
      exact RingHom.congr_fun h2 x

/-- For an induced CM type `T_E` on a CM extension `E / L`, the infinite places in the `φ`-fiber
are in bijection with `E →ₐ[L] ℂ` (where `ℂ` is an `L`-algebra via `T_L.Φ φ`). -/
def IsInducedCMType.fiberEquivAlgHom [NumberField L] [IsCMField L] [NumberField E] [IsCMField E]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (h : IsInducedCMType T_L T_E)
    (φ : InfinitePlace L) :
    letI : Algebra L ℂ := (T_L.Φ φ).toAlgebra
    {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} ≃ (E →ₐ[L] ℂ) := by
  letI : Algebra L ℂ := (T_L.Φ φ).toAlgebra
  refine Equiv.ofBijective (fun τ ↦
    { toRingHom := T_E.Φ τ.1
      commutes' := fun x ↦ by
        change T_E.Φ τ.1 (algebraMap L E x) = T_L.Φ φ x
        rw [h.apply, τ.2] }) ⟨?_, ?_⟩
  · intro τ₁ τ₂ heq
    apply Subtype.ext
    have hring : T_E.Φ τ₁.1 = T_E.Φ τ₂.1 := congrArg AlgHom.toRingHom heq
    rw [← T_E.mk_Φ τ₁.1, ← T_E.mk_Φ τ₂.1, hring]
  · intro σ
    let τ : InfinitePlace E := InfinitePlace.mk σ.toRingHom
    have hcomap : τ.comap (algebraMap L E) = φ := by
      change (InfinitePlace.mk σ.toRingHom).comap (algebraMap L E) = φ
      rw [InfinitePlace.comap_mk]
      have hcomp : σ.toRingHom.comp (algebraMap L E) = T_L.Φ φ := by
        ext x; exact σ.commutes x
      rw [hcomp, T_L.mk_Φ]
    refine ⟨⟨τ, hcomap⟩, ?_⟩
    rcases T_E.eq_Φ_or_conjugate_Φ σ.toRingHom with h1 | h2
    · exact AlgHom.ext fun x ↦ (RingHom.congr_fun h1 x).symm
    · exfalso
      have hreal : ComplexEmbedding.IsReal (T_L.Φ φ) := by
        ext x
        have hcomp1 : σ (algebraMap L E x) = T_L.Φ φ x := σ.commutes x
        have hcomp2 : σ (algebraMap L E x) = star (T_E.Φ τ (algebraMap L E x)) :=
          RingHom.congr_fun h2 (algebraMap L E x)
        rw [h.apply, hcomap] at hcomp2
        change star (T_L.Φ φ x) = T_L.Φ φ x
        exact hcomp2.symm.trans hcomp1
      have hnotreal : ¬ φ.IsReal :=
        InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex φ)
      apply hnotreal
      rw [← T_L.mk_Φ φ, InfinitePlace.isReal_mk_iff]
      exact hreal

/-- Under an induced CM type, `T_L.Φ φ (Tr_{E/L}(z))` equals the sum of `T_E.Φ τ z` over the
`φ`-fiber. -/
lemma IsInducedCMType.phi_trace_eq_sum_fiber [NumberField L] [IsCMField L] [NumberField E]
    [IsCMField E] {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (h : IsInducedCMType T_L T_E)
    (φ : InfinitePlace L) (z : E) :
    T_L.Φ φ (Algebra.trace L E z) = ∑ τ ∈ fiber L E φ, T_E.Φ τ z := by
  classical
  let : Algebra L ℂ := (T_L.Φ φ).toAlgebra
  have h1 : algebraMap L ℂ (Algebra.trace L E z) = ∑ σ : E →ₐ[L] ℂ, σ z :=
    _root_.trace_eq_sum_embeddings (K := L) (L := E) ℂ (x := z)
  change algebraMap L ℂ (Algebra.trace L E z) = _
  rw [h1, ← (h.fiberEquivAlgHom φ).sum_comp]
  exact (Finset.sum_subtype (fiber L E φ) (fun _ ↦ IsInducedCMType.mem_fiber)
    (fun τ ↦ T_E.Φ τ z)).symm

/-- Every `φ`-fiber of an induced CM type has cardinality `[E : L]`. -/
lemma IsInducedCMType.card_fiber_eq_finrank [NumberField L] [IsCMField L] [NumberField E]
    [IsCMField E] {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (h : IsInducedCMType T_L T_E)
    (φ : InfinitePlace L) :
    (fiber L E φ).card = Module.finrank L E := by
  classical
  have htr := h.phi_trace_eq_sum_fiber φ 1
  have h1 : Algebra.trace L E 1 = (Module.finrank L E : L) := by
    rw [← map_one (algebraMap L E), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  rw [h1, map_natCast] at htr
  have hsum : ∑ τ ∈ fiber L E φ, T_E.Φ τ 1 = ((fiber L E φ).card : ℂ) := by
    simp
  rw [hsum] at htr
  exact Nat.cast_injective htr.symm

/-- For CM fields `L ⊆ E`, `algebraMap L E` commutes with `star` (complex conjugation). -/
lemma algebraMap_star_eq [NumberField L] [IsCMField L] [NumberField E] [IsCMField E] (x : L) :
    algebraMap L E (star x) = star (algebraMap L E x) := by
  obtain ⟨τ⟩ : Nonempty (InfinitePlace E) := inferInstance
  apply τ.embedding.injective
  change τ.embedding (algebraMap L E (NumberField.IsCMField.complexConj L x)) =
    τ.embedding (NumberField.IsCMField.complexConj E (algebraMap L E x))
  rw [NumberField.IsCMField.complexEmbedding_complexConj E τ.embedding,
    ← RingHom.comp_apply, NumberField.IsCMField.complexEmbedding_complexConj L
      (τ.embedding.comp (algebraMap L E)) x, RingHom.comp_apply]

/-- The `L`-valued Hermitian trace form `h_{E/L}(x, y) = Tr_{E/L}(x ȳ)`. -/
def traceHerm (L E : Type*) [Field L] [Field E] [Algebra L E] [Star E] (x y : E) : L :=
  Algebra.trace L E (x * star y)

lemma traceHerm_add_left [Star E] (x₁ x₂ y : E) :
    traceHerm L E (x₁ + x₂) y = traceHerm L E x₁ y + traceHerm L E x₂ y := by
  simp [traceHerm, add_mul, map_add]

lemma traceHerm_add_right [StarAddMonoid E] (x y₁ y₂ : E) :
    traceHerm L E x (y₁ + y₂) = traceHerm L E x y₁ + traceHerm L E x y₂ := by
  simp only [traceHerm, star_add, mul_add, map_add]

lemma traceHerm_smul_left [Star E] (a : L) (x y : E) :
    traceHerm L E (a • x) y = a * traceHerm L E x y := by
  rw [traceHerm, smul_mul_assoc, map_smul, smul_eq_mul, traceHerm]

lemma traceHerm_smul_right [NumberField L] [IsCMField L] [NumberField E] [IsCMField E]
    (a : L) (x y : E) :
    traceHerm L E x (a • y) = star a * traceHerm L E x y := by
  rw [traceHerm, Algebra.smul_def, star_mul', ← algebraMap_star_eq,
    show x * (algebraMap L E (star a) * star y) = (star a) • (x * star y) by
      rw [Algebra.smul_def]; ring,
    map_smul, smul_eq_mul, traceHerm]

lemma traceHerm_star_symm [NumberField L] [IsCMField L] [NumberField E] [IsCMField E] (x y : E) :
    star (traceHerm L E x y) = traceHerm L E y x := by
  obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
  let T_L : CMTypeDatum L := ⟨fun w ↦ w.embedding, fun w ↦ InfinitePlace.mk_embedding w⟩
  let T_E : CMTypeDatum E := T_L.induce E
  have hind : IsInducedCMType T_L T_E := isInducedCMType_induce T_L
  apply (T_L.Φ φ).injective
  rw [T_L.map_star, traceHerm, traceHerm, hind.phi_trace_eq_sum_fiber, hind.phi_trace_eq_sum_fiber,
    star_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp [mul_comm]

lemma phi_traceHerm [NumberField L] [IsCMField L] [NumberField E] [IsCMField E]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (h : IsInducedCMType T_L T_E)
    (φ : InfinitePlace L) (x y : E) :
    T_L.Φ φ (traceHerm L E x y) =
      ∑ τ ∈ IsInducedCMType.fiber L E φ, T_E.Φ τ x * star (T_E.Φ τ y) := by
  rw [traceHerm, h.phi_trace_eq_sum_fiber]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp

lemma traceHerm_mem_ringOfIntegers [NumberField L] [IsCMField L] [NumberField E] [IsCMField E]
    {x y : E} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    IsIntegral ℤ (traceHerm L E x y) := by
  have hsy : IsIntegral ℤ (star y) := by
    let y' : 𝓞 E := ⟨y, hy⟩
    have : star y = ((star y' : 𝓞 E) : E) := (coe_star_ringOfIntegers y').symm
    rw [this]
    exact (star y').isIntegral_coe
  have hxy : IsIntegral (𝓞 L) (x * star y) := (hx.mul hsy).tower_top
  have htr := Algebra.isIntegral_trace (R := 𝓞 L) (L := L) (F := E) hxy
  exact isIntegral_trans (A := 𝓞 L) _ htr

end InducedCMTypeCont

section OLTightFrame

variable {L E : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E] [Algebra L E]

/-- A finite family `w : I → E` inside an `𝓞 L`-lattice `Λ ⊆ E` with multiplicities `m : I → ℕ`
is a **block-diagonal `𝓞 L`-tight frame** of bound `M : ℕ` if on every
`φ`-fiber of `InfinitePlace E → InfinitePlace L`,
`∑ i, m i * T_E.Φ σ (w i) * conj (T_E.Φ τ (w i)) = M δ_{σ, τ}`. -/
structure IsOLTightFrame {I : Type*} [Fintype I] (T_E : CMTypeDatum E)
    (Λ : Submodule (𝓞 L) E) (w : I → E) (m : I → ℕ) (M : ℕ) : Prop where
  /-- Every frame vector lies in the `𝓞 L`-lattice `Λ`. -/
  mem_lattice : ∀ i : I, w i ∈ Λ
  /-- Fiberwise tight-frame identity. -/
  sum_mul_conj_fiber : ∀ σ τ : InfinitePlace E,
    σ.comap (algebraMap L E) = τ.comap (algebraMap L E) →
      ∑ i : I, (m i : ℂ) * (T_E.Φ σ (w i) * star (T_E.Φ τ (w i))) =
        if σ = τ then (M : ℂ) else 0

namespace IsOLTightFrame

omit [NumberField L] [IsCMField L] [NumberField E] [IsCMField E] in
/-- Repeating each vector `w i` `m i` times yields an `IsOLTightFrame` with multiplicities `1`. -/
lemma repeat_vectors {I : Type*} [Fintype I] {T_E : CMTypeDatum E} {Λ : Submodule (𝓞 L) E}
    {w : I → E} {m : I → ℕ} {M : ℕ} (hw : IsOLTightFrame T_E Λ w m M) :
    IsOLTightFrame T_E Λ (fun x : Σ i : I, Fin (m i) ↦ w x.1) 1 M :=
  ⟨fun x ↦ hw.mem_lattice x.1, fun σ τ hfib ↦ by
    simpa [Fintype.sum_sigma] using hw.sum_mul_conj_fiber σ τ hfib⟩

omit [NumberField L] [IsCMField L] [NumberField E] [IsCMField E] in
/-- Scaling all multiplicities by `k` multiplies the frame bound by `k`. -/
lemma mul_left {I : Type*} [Fintype I] {T_E : CMTypeDatum E} {Λ : Submodule (𝓞 L) E}
    {w : I → E} {m : I → ℕ} {M : ℕ} (hw : IsOLTightFrame T_E Λ w m M) (k : ℕ) :
    IsOLTightFrame T_E Λ w (fun i ↦ k * m i) (k * M) := by
  refine ⟨hw.mem_lattice, fun σ τ hfib ↦ ?_⟩
  simp only [Nat.cast_mul, mul_assoc, ← Finset.mul_sum, hw.sum_mul_conj_fiber σ τ hfib, mul_ite,
    mul_zero]

omit [NumberField L] [IsCMField L] [NumberField E] [IsCMField E] in
/-- Disjoint union of two `𝓞 L`-tight frames adds their frame bounds. -/
lemma sumElim {I J : Type*} [Fintype I] [Fintype J] {T_E : CMTypeDatum E} {Λ : Submodule (𝓞 L) E}
    {w₁ : I → E} {w₂ : J → E} {m₁ : I → ℕ} {m₂ : J → ℕ} {M₁ M₂ : ℕ}
    (h₁ : IsOLTightFrame T_E Λ w₁ m₁ M₁) (h₂ : IsOLTightFrame T_E Λ w₂ m₂ M₂) :
    IsOLTightFrame T_E Λ (Sum.elim w₁ w₂) (Sum.elim m₁ m₂) (M₁ + M₂) := by
  refine ⟨Sum.forall.2 ⟨h₁.mem_lattice, h₂.mem_lattice⟩, fun σ τ hfib ↦ ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, h₁.sum_mul_conj_fiber σ τ hfib,
    h₂.sum_mul_conj_fiber σ τ hfib]
  split_ifs <;> simp

omit [NumberField L] [IsCMField L] [NumberField E] [IsCMField E] in
/-- Frobenius-coin combination of any two coprime-bound `𝓞 L`-tight frames achieves every bound
`m ≥ M₁ * M₂ + R * (M₁ + M₂)` with all multiplicities at least `R` (tower analogue of
`New.Parameters.exists_isTightFrame_of_coprime`). -/
lemma of_coprime {I J : Type*} [Fintype I] [Fintype J] {T_E : CMTypeDatum E}
    {Λ : Submodule (𝓞 L) E} {w₁ : I → E} {w₂ : J → E} {M₁ M₂ : ℕ}
    (h₁ : IsOLTightFrame T_E Λ w₁ 1 M₁) (h₂ : IsOLTightFrame T_E Λ w₂ 1 M₂)
    (hcop : M₁.Coprime M₂) {m R : ℕ} (hlarge : M₁ * M₂ + R * (M₁ + M₂) ≤ m) :
    ∃ c : I ⊕ J → ℕ,
      IsOLTightFrame T_E Λ (Sum.elim w₁ w₂) c m ∧ ∀ x : I ⊕ J, R ≤ c x := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, a * M₁ + b * M₂ = m - R * (M₁ + M₂) :=
    Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le M₁ M₂ _
      (by simp [hcop.gcd_eq_one])
      ((Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)).trans (Nat.le_sub_of_add_le hlarge))
  have hle : R * (M₁ + M₂) ≤ m := le_trans (Nat.le_add_left _ _) hlarge
  have hsum : (a + R) * M₁ + (b + R) * M₂ = m := by
    calc (a + R) * M₁ + (b + R) * M₂
        = (a * M₁ + b * M₂) + R * (M₁ + M₂) := by ring
      _ = (m - R * (M₁ + M₂)) + R * (M₁ + M₂) := by rw [hab]
      _ = m := Nat.sub_add_cancel hle
  have h1' : IsOLTightFrame T_E Λ w₁ (fun _ ↦ a + R) ((a + R) * M₁) := by
    simpa using h₁.mul_left (a + R)
  have h2' : IsOLTightFrame T_E Λ w₂ (fun _ ↦ b + R) ((b + R) * M₂) := by
    simpa using h₂.mul_left (b + R)
  exact ⟨Sum.elim (fun _ ↦ a + R) (fun _ ↦ b + R),
    by simpa only [hsum] using h1'.sumElim h2',
    Sum.forall.2 ⟨fun _ ↦ Nat.le_add_left R a, fun _ ↦ Nat.le_add_left R b⟩⟩

omit [NumberField L] [IsCMField L] [NumberField E] [IsCMField E] in
/-- **Tower multiplication by roots of unity:** if `w` is an `IsOLTightFrame`
for a subextension `L₀ / L` of bound `M₀`, and `ζ ∈ E` is a primitive `T`-th root of unity
generating `E` over `L₀` (with `T > 0` and `∀ i j, algebraMap L₀ E (w i) * ζ^j ∈ Λ_E`), then
`(i, j) ↦ w i * ζ^j` is an `IsOLTightFrame` for `E / L` of bound `M₀ * T`. -/
lemma mul_primitiveRoot_pow {L₀ : Type} [Field L₀] [Algebra L L₀] [Algebra L₀ E]
    [IsScalarTower L L₀ E]
    {I : Type*} [Fintype I] {T_L₀ : CMTypeDatum L₀} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L₀ T_E)
    {Λ₀ : Submodule (𝓞 L) L₀} {Λ_E : Submodule (𝓞 L) E}
    {w : I → L₀} {m : I → ℕ} {M₀ T : ℕ} (hT : 0 < T)
    (hw : IsOLTightFrame T_L₀ Λ₀ w m M₀)
    {ζ : E} (hζ : IsPrimitiveRoot ζ T)
    (hgen : ∀ σ τ : InfinitePlace E,
      σ.comap (algebraMap L₀ E) = τ.comap (algebraMap L₀ E) → T_E.Φ σ ζ = T_E.Φ τ ζ → σ = τ)
    (hmem : ∀ (i : I) (j : Fin T), algebraMap L₀ E (w i) * ζ ^ j.val ∈ Λ_E) :
    IsOLTightFrame T_E Λ_E (fun p : I × Fin T ↦ algebraMap L₀ E (w p.1) * ζ ^ p.2.val)
      (fun p ↦ m p.1) (M₀ * T) := by
  refine ⟨fun p ↦ hmem p.1 p.2, fun σ τ hfib ↦ ?_⟩
  have h_sum_prod :
      ∑ p : I × Fin T, (m p.1 : ℂ) *
          (T_E.Φ σ (algebraMap L₀ E (w p.1) * ζ ^ p.2.val) *
            star (T_E.Φ τ (algebraMap L₀ E (w p.1) * ζ ^ p.2.val))) =
        (∑ i : I, (m i : ℂ) *
            (T_L₀.Φ (σ.comap (algebraMap L₀ E)) (w i) *
              star (T_L₀.Φ (τ.comap (algebraMap L₀ E)) (w i)))) *
          (∑ j : Fin T, (T_E.Φ σ ζ * star (T_E.Φ τ ζ)) ^ j.val) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, star_mul', star_pow, hind.apply, mul_pow]
    ring
  rw [h_sum_prod]
  have hfib0 : (σ.comap (algebraMap L₀ E)).comap (algebraMap L L₀) =
      (τ.comap (algebraMap L₀ E)).comap (algebraMap L L₀) := by
    have hcomp (u : InfinitePlace E) :
        (u.comap (algebraMap L₀ E)).comap (algebraMap L L₀) = u.comap (algebraMap L E) := by
      rw [← u.mk_embedding, InfinitePlace.comap_mk, InfinitePlace.comap_mk, InfinitePlace.comap_mk]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply L L₀ E]
    rw [hcomp σ, hcomp τ, hfib]
  rw [hw.sum_mul_conj_fiber _ _ hfib0]
  by_cases h0 : σ.comap (algebraMap L₀ E) = τ.comap (algebraMap L₀ E)
  · rw [ite_eq_left h0]
    have hprimσ : IsPrimitiveRoot (T_E.Φ σ ζ) T := hζ.map_of_injective (T_E.Φ σ).injective
    have hprimτ : IsPrimitiveRoot (T_E.Φ τ ζ) T := hζ.map_of_injective (T_E.Φ τ).injective
    have hτne : T_E.Φ τ ζ ≠ 0 := hprimτ.ne_zero hT.ne'
    have hstar : star (T_E.Φ τ ζ) = (T_E.Φ τ ζ)⁻¹ := by
      rw [Complex.star_def]
      exact (Complex.inv_eq_conj (hprimτ.norm'_eq_one hT.ne')).symm
    rw [hstar]
    by_cases hστ : σ = τ
    · subst hστ
      rw [ite_eq_left rfl, mul_inv_cancel₀ hτne]
      simp [Nat.cast_mul]
    · rw [ite_eq_right hστ]
      have hne1 : T_E.Φ σ ζ * (T_E.Φ τ ζ)⁻¹ ≠ 1 := fun h1 ↦
        hστ (hgen σ τ h0 ((mul_inv_eq_one₀ hτne).mp h1))
      have hgeom : ∑ j : Fin T, (T_E.Φ σ ζ * (T_E.Φ τ ζ)⁻¹) ^ j.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hne1]
        simp [mul_pow, hprimσ.pow_eq_one, hprimτ.pow_eq_one]
      rw [hgeom, mul_zero]
  · rw [ite_eq_right h0, zero_mul]
    have hne : σ ≠ τ := fun h ↦ h0 (congrArg (fun u ↦ u.comap (algebraMap L₀ E)) h)
    rw [ite_eq_right hne]

end IsOLTightFrame

/-- **Sanity check (`g = 1`):** when `L = QuadField d` (`InfinitePlace L` is a singleton),
`IsOLTightFrame` coincides verbatim with `New.IsTightFrame`. -/
theorem isOLTightFrame_iff_isTightFrame_of_quadField {d : ℕ} [PrimeSevenModEight d]
    {E' I : Type} [Field E'] [CMType E'] [WeilData E'] [Fintype I]
    [Algebra (QuadField d) E'] (w : I → E') (m : I → ℕ) (M : ℕ) :
    let Λ : Submodule (𝓞 (QuadField d)) E' :=
      { carrier := {y : E' | New.finiteImage (I := Unit) (fun _ ↦ y) () ∈ Ô E'}
        add_mem' := fun {x y} hx hy ↦ by
          change New.finiteImage (I := Unit) (fun _ ↦ x + y) () ∈ Ô E'
          have hadd : New.finiteImage (I := Unit) (fun _ ↦ x + y) () =
              New.finiteImage (I := Unit) (fun _ ↦ x) () +
              New.finiteImage (I := Unit) (fun _ ↦ y) () := by
            simp [New.finiteImage, mul_add]
          rw [hadd]
          exact add_mem hx hy
        zero_mem' := by
          change New.finiteImage (I := Unit) (fun _ ↦ (0 : E')) () ∈ Ô E'
          simp [New.finiteImage, zero_mem]
        smul_mem' := fun a x hx ↦ by
          change New.finiteImage (I := Unit) (fun _ ↦ a • x) () ∈ Ô E'
          have hsmul : New.finiteImage (I := Unit) (fun _ ↦ a • x) () =
              algebraMap E' (𝔸f E') (algebraMap (QuadField d) E' a) *
                New.finiteImage (I := Unit) (fun _ ↦ x) () := by
            simp only [New.finiteImage, LinearMap.compLeft_apply, Function.comp_apply,
              LinearMap.smul_apply, Algebra.linearMap_apply, Algebra.smul_def,
              IsScalarTower.algebraMap_apply (𝓞 (QuadField d)) (QuadField d) E', map_mul]
            ring
          rw [hsmul]
          refine mul_mem (algebraMap_mem_Ô.mpr ?_) hx
          exact a.isIntegral_coe.algebraMap }
    IsOLTightFrame (L := QuadField d) (CMTypeDatum.ofClass E') Λ w m M ↔
      New.IsTightFrame w m M := by
  intro Λ
  constructor
  · intro h
    refine ⟨fun i ↦ h.mem_lattice i, fun σ τ ↦ ?_⟩
    have hfib : σ.comap (algebraMap (QuadField d) E') = τ.comap (algebraMap (QuadField d) E') :=
      Subsingleton.elim _ _
    simpa [CMTypeDatum.ofClass, Complex.star_def] using h.sum_mul_conj_fiber σ τ hfib
  · intro h
    refine ⟨fun i ↦ h.finiteImage_mem i, fun σ τ _ ↦ ?_⟩
    simpa [CMTypeDatum.ofClass, Complex.star_def] using h.sum_mul_conj σ τ

/-! ### Gram matrix and dual-coordinate dictionary -/

section GramDictionary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hermitian Gram matrix `G_{i j} = Tr_{E/L}(b i * star (b j))` of an `L`-basis `b` of `E`. -/
def gramMatrix (L E : Type*) [Field L] [Field E] [Algebra L E] [Star E] (b : ι → E) :
    Matrix ι ι L :=
  Matrix.of fun i j ↦ traceHerm L E (b i) (b j)

/-- The dual coordinate vector `y(v)_k = Tr_{E/L}(b k * star v)`. -/
def dualCoord (L E : Type*) [Field L] [Field E] [Algebra L E] [Star E] (b : ι → E) (v : E) :
    ι → L :=
  fun k ↦ traceHerm L E (b k) v

omit [Fintype ι] [DecidableEq ι] in
lemma gramMatrix_isHermitian (b : ι → E) : (gramMatrix L E b)ᴴ = gramMatrix L E b := by
  ext i j
  simp [gramMatrix, traceHerm_star_symm]

omit [Fintype ι] [DecidableEq ι] in
lemma gramMatrix_map_eq_mul_conjTranspose {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) (b : ι → E) (φ : InfinitePlace L) :
    let U : Matrix ι {τ : InfinitePlace E // τ ∈ IsInducedCMType.fiber L E φ} ℂ :=
      Matrix.of fun i τ ↦ T_E.Φ τ.1 (b i)
    (gramMatrix L E b).map (T_L.Φ φ) = U * Uᴴ := by
  intro U
  ext i j
  simp only [Matrix.map_apply, gramMatrix, Matrix.of_apply, phi_traceHerm hind, Matrix.mul_apply,
    Matrix.conjTranspose_apply, U]
  rw [← Finset.sum_coe_sort (IsInducedCMType.fiber L E φ)]

/-- For any `L`-basis `b` of `E`, the `φ`-fiber embedding matrix `U_{i, τ} = T_E.Φ τ (b i)` is
invertible (`det U ≠ 0`, and `G_φ = U Uᴴ` is positive definite). -/
lemma phi_gramMatrix_posDef {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) (b : Module.Basis ι L E) (φ : InfinitePlace L) :
    ((gramMatrix L E b).map (T_L.Φ φ)).PosDef := by
  classical
  let : Algebra L ℂ := (T_L.Φ φ).toAlgebra
  let U : Matrix ι {τ : InfinitePlace E // τ ∈ IsInducedCMType.fiber L E φ} ℂ :=
    Matrix.of fun i τ ↦ T_E.Φ τ.1 (b i)
  have hGU : (gramMatrix L E b).map (T_L.Φ φ) = U * Uᴴ :=
    gramMatrix_map_eq_mul_conjTranspose hind b φ
  have hdet_ne : ((gramMatrix L E b).map (T_L.Φ φ)).det ≠ 0 := by
    -- Express `U` via `embeddingsMatrix` of `E →ₐ[L] ℂ` using `fiberEquivAlgHom`.
    let e : {τ : InfinitePlace E // τ ∈ IsInducedCMType.fiber L E φ} ≃ (E →ₐ[L] ℂ) :=
      (Equiv.subtypeEquivRight (fun _ ↦ IsInducedCMType.mem_fiber)).trans
        (hind.fiberEquivAlgHom φ)
    let U' : Matrix ι (E →ₐ[L] ℂ) ℂ := Matrix.of fun i σ ↦ σ (b i)
    have hUU' : U * Uᴴ = U' * U'ᴴ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U, U']
      exact Fintype.sum_equiv e _ _ fun τ ↦ rfl
    rw [hGU, hUU']
    -- `U'` is square (both sides have cardinality `[E : L]`) and `U' * U'ᵀ = traceMatrix L b` has nonzero det!
    have hcard : Fintype.card ι = Fintype.card (E →ₐ[L] ℂ) := by
      rw [← Module.finrank_eq_card_basis b, ← Fintype.card_congr e,
        Fintype.card_coe, hind.card_fiber_eq_finrank φ]
    let eι : ι ≃ (E →ₐ[L] ℂ) := Fintype.equivOfCardEq hcard
    let V : Matrix ι ι ℂ := U'.submatrix id eι
    have hV_mul : U' * U'ᴴ = V * Vᴴ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, V]
      exact (Fintype.sum_equiv eι _ _ fun _ ↦ rfl).symm
    have hV_trace : V * Vᵀ = (Algebra.traceMatrix L b).map (T_L.Φ φ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.of_apply, Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        V, U']
      have htr : T_L.Φ φ (Algebra.trace L E (b i * b j)) = ∑ σ : E →ₐ[L] ℂ, σ (b i * b j) :=
        _root_.trace_eq_sum_embeddings (K := L) (L := E) ℂ (x := b i * b j)
      rw [htr]
      exact Fintype.sum_equiv eι _ _ fun k ↦ (map_mul (eι k) (b i) (b j)).symm
    have htr_det : ((Algebra.traceMatrix L b).map (T_L.Φ φ)).det ≠ 0 := by
      change ((T_L.Φ φ).mapMatrix (Algebra.traceMatrix L b)).det ≠ 0
      rw [← RingHom.map_det, ← Algebra.discr_def, ← map_zero (T_L.Φ φ)]
      exact (T_L.Φ φ).injective.ne (Algebra.discr_not_zero_of_basis L b)
    have hV_det : V.det ≠ 0 := by
      intro h0
      apply htr_det
      rw [← hV_trace, Matrix.det_mul, h0, zero_mul]
    rw [hV_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero hV_det (star_ne_zero.mpr hV_det)
  have hpsd : ((gramMatrix L E b).map (T_L.Φ φ)).PosSemidef := by
    rw [hGU]
    exact Matrix.posSemidef_self_mul_conjTranspose U
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet_ne

/-- **Dual-coordinate Gram-matrix equivalence:** for an `L`-basis `b` of `E`,
a family `w : I → E` inside `Λ` is an `IsOLTightFrame` of bound `M` if and only if
`∑ r, m r * y(w r) * y(w r)ᴴ = M * G` in `Matrix ι ι L`. -/
theorem isOLTightFrame_iff_gram {I : Type*} [Fintype I] {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) {Λ : Submodule (𝓞 L) E} (b : Module.Basis ι L E)
    {w : I → E} (hw_mem : ∀ r, w r ∈ Λ) (m : I → ℕ) (M : ℕ) :
    IsOLTightFrame T_E Λ w m M ↔
      ∀ i j : ι, ∑ r : I, (m r : L) * (dualCoord L E b (w r) i * star (dualCoord L E b (w r) j)) =
        (M : L) * gramMatrix L E b i j := by
  classical
  have hphi_eq (φ : InfinitePlace L) :
      let U : Matrix ι {τ : InfinitePlace E // τ ∈ IsInducedCMType.fiber L E φ} ℂ :=
        Matrix.of fun i τ ↦ T_E.Φ τ.1 (b i)
      let W : Matrix {τ : InfinitePlace E // τ ∈ IsInducedCMType.fiber L E φ}
          {τ : InfinitePlace E // τ ∈ IsInducedCMType.fiber L E φ} ℂ :=
        Matrix.of fun σ τ ↦ ∑ r : I, (m r : ℂ) * (T_E.Φ σ.1 (w r) * star (T_E.Φ τ.1 (w r)))
      Matrix.of (fun i j ↦ T_L.Φ φ (∑ r : I, (m r : L) *
          (dualCoord L E b (w r) i * star (dualCoord L E b (w r) j)))) = U * W.transpose * Uᴴ := by
    intro U W
    ext i j
    simp only [Matrix.of_apply, map_sum, map_mul, map_natCast, T_L.map_star, dualCoord,
      phi_traceHerm hind, Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      U, W]
    -- Expand `U * Wᵀ * Uᴴ` carefully: `(U * Wᵀ) i τ = ∑ σ, U i σ * W τ σ`, so
    -- `(U * Wᵀ * Uᴴ) i j = ∑ τ, (∑ σ, Φ_σ(b i) * ∑ r, m_r Φ_τ(w r) conj(Φ_σ(w r))) * conj(Φ_τ(b j))`.
    simp_rw [← Finset.sum_coe_sort (IsInducedCMType.fiber L E φ)]
    calc ∑ r : I, (m r : ℂ) * ((∑ σ : {x // x ∈ IsInducedCMType.fiber L E φ},
            T_E.Φ σ.1 (b i) * star (T_E.Φ σ.1 (w r))) *
          star (∑ τ : {x // x ∈ IsInducedCMType.fiber L E φ},
            T_E.Φ τ.1 (b j) * star (T_E.Φ τ.1 (w r))))
        = ∑ r : I, ∑ τ : {x // x ∈ IsInducedCMType.fiber L E φ},
            ∑ σ : {x // x ∈ IsInducedCMType.fiber L E φ},
              (m r : ℂ) * (T_E.Φ σ.1 (b i) * (T_E.Φ τ.1 (w r) * star (T_E.Φ σ.1 (w r))) *
                star (T_E.Φ τ.1 (b j))) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [star_mul', star_star]
          ring
      _ = ∑ τ : {x // x ∈ IsInducedCMType.fiber L E φ},
            (∑ σ : {x // x ∈ IsInducedCMType.fiber L E φ},
              T_E.Φ σ.1 (b i) * ∑ r : I, (m r : ℂ) * (T_E.Φ τ.1 (w r) * star (T_E.Φ σ.1 (w r)))) *
              star (T_E.Φ τ.1 (b j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
  constructor
  · intro h i j
    obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
    apply (T_L.Φ φ).injective
    have hmat := congrArg (fun M' : Matrix ι ι ℂ ↦ M' i j) (hphi_eq φ)
    dsimp only [Matrix.of_apply] at hmat
    rw [hmat, map_mul, map_natCast]
    have hW : (Matrix.of fun (σ τ : {x // x ∈ IsInducedCMType.fiber L E φ}) ↦
        ∑ r : I, (m r : ℂ) * (T_E.Φ σ.1 (w r) * star (T_E.Φ τ.1 (w r)))).transpose =
        (M : ℂ) • (1 : Matrix _ _ ℂ) := by
      ext σ τ
      have hfib : τ.1.comap (algebraMap L E) = σ.1.comap (algebraMap L E) :=
        (IsInducedCMType.mem_fiber.mp τ.2).trans (IsInducedCMType.mem_fiber.mp σ.2).symm
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [h.sum_mul_conj_fiber τ.1 σ.1 hfib]
      by_cases hστ : σ = τ
      · subst hστ; simp
      · have hne : τ.1 ≠ σ.1 := fun heq ↦ hστ (Subtype.ext heq.symm)
        simp [hστ, hne]
    rw [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hGU := congrArg (fun M' : Matrix ι ι ℂ ↦ M' i j) (gramMatrix_map_eq_mul_conjTranspose hind b φ)
    simpa [Matrix.smul_apply, smul_eq_mul] using congrArg ((M : ℂ) * ·) hGU.symm
  · intro hgram
    refine ⟨hw_mem, fun σ τ hfib ↦ ?_⟩
    set φ : InfinitePlace L := σ.comap (algebraMap L E)
    have hσ : σ ∈ IsInducedCMType.fiber L E φ := IsInducedCMType.mem_fiber.mpr rfl
    have hτ : τ ∈ IsInducedCMType.fiber L E φ := IsInducedCMType.mem_fiber.mpr hfib.symm
    let U : Matrix ι {x // x ∈ IsInducedCMType.fiber L E φ} ℂ :=
      Matrix.of fun i x ↦ T_E.Φ x.1 (b i)
    let W : Matrix {x // x ∈ IsInducedCMType.fiber L E φ}
        {x // x ∈ IsInducedCMType.fiber L E φ} ℂ :=
      Matrix.of fun x y ↦ ∑ r : I, (m r : ℂ) * (T_E.Φ x.1 (w r) * star (T_E.Φ y.1 (w r)))
    have hUW : U * W.transpose * Uᴴ = U * ((M : ℂ) • (1 : Matrix _ _ ℂ)) * Uᴴ := by
      rw [← hphi_eq φ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← gramMatrix_map_eq_mul_conjTranspose hind b φ]
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hgram i j,
        map_mul, map_natCast]
    -- `U` is square and invertible (`det (U * Uᴴ) ≠ 0` by `phi_gramMatrix_posDef`).
    have hcard : Fintype.card ι = Fintype.card {x // x ∈ IsInducedCMType.fiber L E φ} := by
      rw [← Module.finrank_eq_card_basis b, ← hind.card_fiber_eq_finrank φ, Fintype.card_coe]
    let e : {x // x ∈ IsInducedCMType.fiber L E φ} ≃ ι := Fintype.equivOfCardEq hcard.symm
    let U₀ : Matrix ι ι ℂ := U.submatrix id e.symm
    have hdetU₀ : U₀.det ≠ 0 := by
      have hpos := phi_gramMatrix_posDef hind b φ
      have hne : ((gramMatrix L E b).map (T_L.Φ φ)).det ≠ 0 := hpos.det_pos.ne'
      rw [gramMatrix_map_eq_mul_conjTranspose hind b φ] at hne
      have hmul : U * Uᴴ = U₀ * U₀ᴴ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, U₀]
        exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      rw [hmul, Matrix.det_mul] at hne
      exact left_ne_zero_of_mul hne
    have hW0 : W.transpose = (M : ℂ) • (1 : Matrix _ _ ℂ) := by
      let W₀ : Matrix ι ι ℂ := W.transpose.submatrix e.symm e.symm
      have h1 : U₀ * W₀ * U₀ᴴ = U₀ * ((M : ℂ) • (1 : Matrix ι ι ℂ)) * U₀ᴴ := by
        have hsub : U₀ * W₀ * U₀ᴴ = U * W.transpose * Uᴴ := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
            U₀, W₀]
          rw [← Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        have hsub2 : U₀ * ((M : ℂ) • (1 : Matrix ι ι ℂ)) * U₀ᴴ =
            U * ((M : ℂ) • (1 : Matrix _ _ ℂ)) * Uᴴ := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          congr 1
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq, U₀]
          exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
        rw [hsub, hsub2, hUW]
      have hU₀_inv : U₀⁻¹ * U₀ = 1 := Matrix.nonsing_inv_mul U₀ (isUnit_iff_ne_zero.mpr hdetU₀)
      have hU₀H_inv : U₀ᴴ * (U₀ᴴ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv U₀ᴴ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hdetU₀))
      have hW0_eq : W₀ = (M : ℂ) • (1 : Matrix ι ι ℂ) := by
        calc W₀ = (U₀⁻¹ * U₀) * W₀ * (U₀ᴴ * (U₀ᴴ)⁻¹) := by rw [hU₀_inv, hU₀H_inv, Matrix.one_mul, Matrix.mul_one]
          _ = U₀⁻¹ * (U₀ * W₀ * U₀ᴴ) * (U₀ᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = U₀⁻¹ * (U₀ * ((M : ℂ) • 1) * U₀ᴴ) * (U₀ᴴ)⁻¹ := by rw [h1]
          _ = (U₀⁻¹ * U₀) * ((M : ℂ) • 1) * (U₀ᴴ * (U₀ᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
          _ = (M : ℂ) • 1 := by rw [hU₀_inv, hU₀H_inv, Matrix.one_mul, Matrix.mul_one]
      ext x y
      have hxy := congrArg (fun M' : Matrix ι ι ℂ ↦ M' (e x) (e y)) hW0_eq
      simpa [W₀, Matrix.one_apply, e.injective.eq_iff] using hxy
    have hentry := congrArg (fun M' : Matrix _ _ ℂ ↦ M' ⟨τ, hτ⟩ ⟨σ, hσ⟩) hW0
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, W] at hentry
    rw [hentry]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · have hne : (⟨τ, hτ⟩ : {x // x ∈ IsInducedCMType.fiber L E φ}) ≠ ⟨σ, hσ⟩ :=
        fun h ↦ hστ (congrArg Subtype.val h).symm
      simp [hστ, hne]

end GramDictionary

/-! ### Hermitian pullback to `New.fockForm` -/

section Layer1Pullback

variable {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]

/-- The normalized linear pullback `A_{i, k} : ℂ^(InfinitePlace E × n) → ℂ^(InfinitePlace L)`
attached to an `𝓞 L`-tight frame `w : I → E` of bound `M`. -/
def framePullback (T_L : CMTypeDatum L) (T_E : CMTypeDatum E) (j_L : L)
    (w : I → E) (M : ℕ) (p : I × n) :
    (InfinitePlace E × n → ℂ) →L[ℂ] (InfinitePlace L → ℂ) :=
  ContinuousLinearMap.pi fun φ ↦
    ((((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) •
      ∑ τ ∈ IsInducedCMType.fiber L E φ,
        (star (T_E.Φ τ (w p.1))) • ContinuousLinearMap.proj (τ, p.2))

omit [NumberField L] [IsCMField L] [IsCMField E] [Fintype I] [Fintype n] [DecidableEq n] in
@[simp]
lemma framePullback_apply (T_L : CMTypeDatum L) (T_E : CMTypeDatum E) (j_L : L)
    (w : I → E) (M : ℕ) (p : I × n) (z : InfinitePlace E × n → ℂ) (φ : InfinitePlace L) :
    framePullback T_L T_E j_L w M p z φ =
      (((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
        ∑ τ ∈ IsInducedCMType.fiber L E φ, star (T_E.Φ τ (w p.1)) * z (τ, p.2) := by
  simp [framePullback, smul_eq_mul]

omit [IsCMField L] [IsCMField E] [DecidableEq n] in
/-- **Hermitian pullback identity:**
Pulling back `cmHermitianForm T_L j_L` along `framePullback` with multiplicities `m i`
reproduces `New.fockForm (InfinitePlace E × n)` identically! -/
theorem sum_pullForm_cmHermitianForm_eq_fockForm {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    {Λ : Submodule (𝓞 L) E} {j_L : L} (hj_pos : ∀ φ : InfinitePlace L, 0 < (T_L.Φ φ j_L).im)
    {w : I → E} {m : I → ℕ} {M : ℕ} (hM : 0 < M) (hw : IsOLTightFrame T_E Λ w m M)
    (u z : InfinitePlace E × n → ℂ) :
    ∑ i : I, ∑ k : n, (m i : ℂ) *
        cmHermitianForm T_L j_L (framePullback T_L T_E j_L w M (i, k) u)
          (framePullback T_L T_E j_L w M (i, k) z) =
      New.fockForm (InfinitePlace E × n) u z := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  simp only [cmHermitianForm_apply, framePullback_apply]
  -- Swap sums: put `φ` and `k` outside `i`.
  calc ∑ i : I, ∑ k : n, (m i : ℂ) * ∑ φ : InfinitePlace L,
          ((2 * Real.pi * (T_L.Φ φ j_L).im : ℝ) : ℂ) *
            star ((((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
              ∑ σ ∈ IsInducedCMType.fiber L E φ, star (T_E.Φ σ (w i)) * u (σ, k)) *
            ((((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
              ∑ τ ∈ IsInducedCMType.fiber L E φ, star (T_E.Φ τ (w i)) * z (τ, k))
      = ∑ φ : InfinitePlace L, ∑ k : n,
          ((M : ℂ)⁻¹ *
            ∑ σ ∈ IsInducedCMType.fiber L E φ, ∑ τ ∈ IsInducedCMType.fiber L E φ,
              (∑ i : I, (m i : ℂ) * (T_E.Φ σ (w i) * star (T_E.Φ τ (w i)))) *
                (star (u (σ, k)) * z (τ, k))) := by
        -- Move `∑ φ` to the outside.
        have hstep1 (i : I) (k : n) :
            (m i : ℂ) * ∑ φ : InfinitePlace L,
              ((2 * Real.pi * (T_L.Φ φ j_L).im : ℝ) : ℂ) *
                star ((((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
                  ∑ σ ∈ IsInducedCMType.fiber L E φ, star (T_E.Φ σ (w i)) * u (σ, k)) *
                ((((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
                  ∑ τ ∈ IsInducedCMType.fiber L E φ, star (T_E.Φ τ (w i)) * z (τ, k)) =
            ∑ φ : InfinitePlace L,
              (M : ℂ)⁻¹ *
                ∑ σ ∈ IsInducedCMType.fiber L E φ, ∑ τ ∈ IsInducedCMType.fiber L E φ,
                  ((m i : ℂ) * (T_E.Φ σ (w i) * star (T_E.Φ τ (w i)))) *
                    (star (u (σ, k)) * z (τ, k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          have hc_pos : 0 < 2 * Real.pi * (T_L.Φ φ j_L).im := by positivity [hj_pos φ]
          have hscale :
              ((2 * Real.pi * (T_L.Φ φ j_L).im : ℝ) : ℂ) *
                star (((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
                (((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) =
              (M : ℂ)⁻¹ := by
            rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_inv,
              ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            have hreal : (2 * Real.pi * (T_L.Φ φ j_L).im) *
                (Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im))⁻¹ *
                (Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im))⁻¹ = (M : ℝ)⁻¹ := by
              rw [mul_assoc, ← mul_inv, ← sq, mul_pow, Real.sq_sqrt hM_pos.le,
                Real.sq_sqrt hc_pos.le]
              field_simp [hM_pos.ne', (hj_pos φ).ne', Real.pi_ne_zero]
            rw [hreal, Complex.ofReal_inv, Complex.ofReal_natCast]
          rw [star_mul', star_sum,
            show ((2 * Real.pi * (T_L.Φ φ j_L).im : ℝ) : ℂ) *
                (star (((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
                  ∑ σ ∈ IsInducedCMType.fiber L E φ, star (star (T_E.Φ σ (w i)) * u (σ, k))) *
                ((((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
                  ∑ τ ∈ IsInducedCMType.fiber L E φ, star (T_E.Φ τ (w i)) * z (τ, k)) =
                (((2 * Real.pi * (T_L.Φ φ j_L).im : ℝ) : ℂ) *
                  star (((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹) *
                  (((Real.sqrt M * Real.sqrt (2 * Real.pi * (T_L.Φ φ j_L).im) : ℝ) : ℂ)⁻¹)) *
                ((∑ σ ∈ IsInducedCMType.fiber L E φ, star (star (T_E.Φ σ (w i)) * u (σ, k))) *
                  (∑ τ ∈ IsInducedCMType.fiber L E φ, star (T_E.Φ τ (w i)) * z (τ, k))) by ring,
            hscale]
          rw [← mul_assoc, mul_comm (m i : ℂ), mul_assoc]
          congr 1
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          simp only [star_mul', star_star]
          ring
        simp_rw [hstep1]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext k
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.sum_mul]
    _ = ∑ φ : InfinitePlace L, ∑ k : n,
          ∑ σ ∈ IsInducedCMType.fiber L E φ, star (u (σ, k)) * z (σ, k) := by
        refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hinner (σ : InfinitePlace E) (hσ : σ ∈ IsInducedCMType.fiber L E φ) :
            ∑ τ ∈ IsInducedCMType.fiber L E φ,
              (∑ i : I, (m i : ℂ) * (T_E.Φ σ (w i) * star (T_E.Φ τ (w i)))) *
                (star (u (σ, k)) * z (τ, k)) =
              (M : ℂ) * (star (u (σ, k)) * z (σ, k)) := by
          rw [Finset.sum_eq_single σ]
          · have h1 := hw.sum_mul_conj_fiber σ σ rfl
            rw [ite_eq_left rfl] at h1
            rw [h1]
          · intro τ hτ hτσ
            have hfib : σ.comap (algebraMap L E) = τ.comap (algebraMap L E) :=
              (IsInducedCMType.mem_fiber.mp hσ).trans (IsInducedCMType.mem_fiber.mp hτ).symm
            have h1 := hw.sum_mul_conj_fiber σ τ hfib
            rw [ite_eq_right (Ne.symm hτσ)] at h1
            rw [h1, zero_mul]
          · intro h; exact absurd hσ h
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast hM_ne), one_mul]
    _ = New.fockForm (InfinitePlace E × n) u z := by
        rw [New.fockForm_apply, dotProduct, Fintype.sum_prod_type_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : InfinitePlace E ↦ σ.comap (algebraMap L E))
          (fun _ _ ↦ Finset.mem_univ _)]
        rfl

omit [NumberField L] [IsCMField L] [IsCMField E] [Fintype I] [Fintype n] [DecidableEq n] in
/-- `framePullback` intertwines diagonal `𝓞 L`-multiplication on `ℂ^(InfinitePlace E × n)` with
`cmAction T_L a` on `ℂ^(InfinitePlace L)` (used for the canonical multiplier
`b_L = star c₀ · id`). -/
theorem framePullback_comm_cmAction {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) (j_L : L) (w : I → E) (M : ℕ) (p : I × n)
    (a : 𝓞 L) (z : InfinitePlace E × n → ℂ) :
    framePullback T_L T_E j_L w M p
        (fun x ↦ T_E.Φ x.1 (algebraMap L E (a : L)) * z x) =
      cmAction T_L a (framePullback T_L T_E j_L w M p z) := by
  ext φ
  simp only [framePullback_apply, cmAction_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  rw [hind.apply, IsInducedCMType.mem_fiber.mp hτ]
  ring

end Layer1Pullback

end OLTightFrame

/-! ## Section 2: Norm monoid, Cone-and-Coset Lemma, and Hermitian decomposition -/

section NormMonoidAndConeCoset

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- The additive submonoid `S_L ⊆ 𝓞 (RealSubfield L)` generated by relative norms
`N_{L/F}(α) = α · ᾱ` for `α ∈ 𝓞 L`. -/
def normMonoid (L : Type) [Field L] [NumberField L] [IsCMField L] :
    AddSubmonoid (𝓞 (RealSubfield L)) :=
  AddSubmonoid.closure
    {x : 𝓞 (RealSubfield L) | ∃ α : 𝓞 L, algebraMap (𝓞 (RealSubfield L)) (𝓞 L) x = α * star α}

lemma mem_normMonoid_of_eq_mul_star {x : 𝓞 (RealSubfield L)} {α : 𝓞 L}
    (h : algebraMap (𝓞 (RealSubfield L)) (𝓞 L) x = α * star α) :
    x ∈ normMonoid L :=
  AddSubmonoid.subset_closure ⟨α, h⟩

lemma sq_mem_normMonoid (y : 𝓞 (RealSubfield L)) : y ^ 2 ∈ normMonoid L := by
  refine mem_normMonoid_of_eq_mul_star (α := algebraMap (𝓞 (RealSubfield L)) (𝓞 L) y) ?_
  have hs : star (algebraMap (𝓞 (RealSubfield L)) (𝓞 L) y) =
      algebraMap (𝓞 (RealSubfield L)) (𝓞 L) y := by
    apply RingOfIntegers.coe_injective
    change ((star (algebraMap (𝓞 (RealSubfield L)) (𝓞 L) y) : 𝓞 L) : L) = ((y : RealSubfield L) : L)
    rw [coe_star_ringOfIntegers]
    exact New.mem_maximalRealSubfield_iff_star_eq.mp y.val.property
  rw [hs, sq, map_mul]

/-- Characterization of `normMonoid L`: elements whose image in `𝓞 L` is a finite sum
`∑_i α_i · ᾱ_i`. -/
lemma mem_normMonoid_iff_exists_sum {d : 𝓞 (RealSubfield L)} :
    d ∈ normMonoid L ↔
      ∃ (k : ℕ) (α : Fin k → 𝓞 L),
        algebraMap (𝓞 (RealSubfield L)) (𝓞 L) d = ∑ i : Fin k, α i * star (α i) := by
  constructor
  · intro hd
    induction hd using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨α, hα⟩ := hx
      exact ⟨1, fun _ ↦ α, by simpa using hα⟩
    | zero =>
      exact ⟨0, Fin.elim0, by simp [Fin.sum_univ_zero]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨k₁, α₁, h₁⟩ := ihx
      obtain ⟨k₂, α₂, h₂⟩ := ihy
      refine ⟨k₁ + k₂, Fin.append α₁ α₂, ?_⟩
      rw [map_add, h₁, h₂, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Fin.append_right]
  · rintro ⟨k, α, h⟩
    have hmem : ∀ i : Fin k, ∃ x : 𝓞 (RealSubfield L),
        algebraMap (𝓞 (RealSubfield L)) (𝓞 L) x = α i * star (α i) := fun i ↦ by
      have hs : star (((α i * star (α i) : 𝓞 L) : L)) = ((α i * star (α i) : 𝓞 L) : L) := by
        simp [mul_comm]
      have hF : ((α i * star (α i) : 𝓞 L) : L) ∈ maximalRealSubfield L :=
        New.mem_maximalRealSubfield_iff_star_eq.mpr hs
      have hint : IsIntegral ℤ (⟨_, hF⟩ : RealSubfield L) :=
        (isIntegral_algebraMap_iff (R := ℤ) (A := RealSubfield L) (B := L)).mp
          (α i * star (α i)).isIntegral_coe
      exact ⟨⟨⟨_, hF⟩, hint⟩, RingOfIntegers.coe_injective rfl⟩
    choose x hx using hmem
    have hd_eq : d = ∑ i : Fin k, x i := by
      apply FaithfulSMul.algebraMap_injective (𝓞 (RealSubfield L)) (𝓞 L)
      rw [h, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hx i).symm
    rw [hd_eq]
    exact sum_mem fun i _ ↦ mem_normMonoid_of_eq_mul_star (hx i)

/-- **Full `ℤ`-span of `normMonoid L`:** if `c₀ ∈ 𝓞 L` satisfies
`c₀ + star c₀ = 1`, then every `x ∈ 𝓞 F` is a difference `s₁ - s₂` with `s₁, s₂ ∈ normMonoid L`. -/
lemma normMonoid_span_eq_top {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1) (x : 𝓞 (RealSubfield L)) :
    ∃ s₁ ∈ normMonoid L, ∃ s₂ ∈ normMonoid L, x = s₁ - s₂ := by
  let F := RealSubfield L
  have hx_star : star (algebraMap (𝓞 F) (𝓞 L) x) = algebraMap (𝓞 F) (𝓞 L) x := by
    apply RingOfIntegers.coe_injective
    change ((star (algebraMap (𝓞 F) (𝓞 L) x) : 𝓞 L) : L) = ((x : F) : L)
    rw [coe_star_ringOfIntegers]
    exact New.mem_maximalRealSubfield_iff_star_eq.mp x.val.property
  have mkNorm (α : 𝓞 L) : ∃ s : 𝓞 F, s ∈ normMonoid L ∧
      algebraMap (𝓞 F) (𝓞 L) s = α * star α := by
    have hs : star (((α * star α : 𝓞 L) : L)) = ((α * star α : 𝓞 L) : L) := by simp [mul_comm]
    have hF : ((α * star α : 𝓞 L) : L) ∈ maximalRealSubfield L :=
      New.mem_maximalRealSubfield_iff_star_eq.mpr hs
    have hint : IsIntegral ℤ (⟨_, hF⟩ : F) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L)).mp (α * star α).isIntegral_coe
    let s : 𝓞 F := ⟨⟨_, hF⟩, hint⟩
    have hs_eq : algebraMap (𝓞 F) (𝓞 L) s = α * star α := RingOfIntegers.coe_injective rfl
    exact ⟨s, mem_normMonoid_of_eq_mul_star hs_eq, hs_eq⟩
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := mkNorm (algebraMap (𝓞 F) (𝓞 L) x + c₀)
  obtain ⟨sc, hsc_mem, hsc_eq⟩ := mkNorm c₀
  refine ⟨s₁, hs₁_mem, x ^ 2 + sc, add_mem (sq_mem_normMonoid x) hsc_mem, ?_⟩
  apply FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)
  rw [map_sub, map_add, map_pow, hs₁_eq, hsc_eq, star_add, hx_star]
  have hident : (algebraMap (𝓞 F) (𝓞 L) x + c₀) * (algebraMap (𝓞 F) (𝓞 L) x + star c₀) -
      (algebraMap (𝓞 F) (𝓞 L) x ^ 2 + c₀ * star c₀) =
      algebraMap (𝓞 F) (𝓞 L) x * (c₀ + star c₀) := by ring
  rw [hident, hc₀, mul_one]

/-- Helper: every element `y` of a number field `F` can be scaled by a positive rational integer
`N : ℕ` so that `(N : F) * y` lies in `𝓞 F` (preserving ratios of all real embeddings!). -/
private lemma exists_pos_nat_mul_isIntegral {F : Type*} [Field F] [NumberField F] (y : F) :
    ∃ N : ℕ, 0 < N ∧ IsIntegral ℤ ((N : F) * y) := by
  obtain ⟨a, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) y
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hspan_ne : Ideal.span {d} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hd0
  set N : ℕ := Ideal.absNorm (Ideal.span {d})
  have hN_pos : 0 < N :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff _).mpr (Ideal.finiteQuotientOfFreeOfNeBot _ hspan_ne))
  have hN_mem : (N : 𝓞 F) ∈ Ideal.span {d} := Ideal.absNorm_mem (Ideal.span {d})
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hN_mem
  refine ⟨N, hN_pos, ?_⟩
  have hcoe : ((N : F) * (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F d)) =
      algebraMap (𝓞 F) F (q * a) := by
    have hqF : (N : F) = algebraMap (𝓞 F) F d * algebraMap (𝓞 F) F q := by
      have := congrArg (algebraMap (𝓞 F) F) hq
      simpa only [map_natCast, map_mul] using this
    rw [hqF, map_mul]
    have hdF : algebraMap (𝓞 F) F d ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
    field_simp [hdF]
  rw [hcoe]
  exact (q * a).isIntegral_coe

/-- **Elementary Cone-and-Coset Lemma for `S_L`:**
Assume `c₀ ∈ 𝓞 L` satisfies `c₀ + star c₀ = 1`. Then there exists a threshold `Λ_L > 0` depending
only on `L` such that every `d ∈ 𝓞 F` whose real embeddings all lie in `[7/8 · lam, 9/8 · lam]`
for some `lam ≥ Λ_L` belongs to `normMonoid L`. -/
theorem lemma_cone_and_coset {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1) :
    ∃ Λ_L : ℝ, 0 < Λ_L ∧
      ∀ (d : 𝓞 (RealSubfield L)) (lam : ℝ), Λ_L ≤ lam →
        (∀ v : InfinitePlace (RealSubfield L),
          (7 / 8 : ℝ) * lam ≤ InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) (d : RealSubfield L) ∧
          InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) (d : RealSubfield L) ≤ (9 / 8 : ℝ) * lam) →
        d ∈ normMonoid L := by
  classical
  let F := RealSubfield L
  let emb (v : InfinitePlace F) : F →+* ℝ :=
    InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v)
  have hemb_abs (v : InfinitePlace F) (x : F) : |emb v x| = v x := by
    rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal]
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : 0 < g := Fintype.card_pos
  -- Step (b): Weak approximation constructs `w : InfinitePlace F → 𝓞 F` in `normMonoid L`
  -- whose normalized embedding matrix `M` is strictly diagonally dominant with off-diag sum `< 1/8`.
  let ε : ℝ := (1 : ℝ) / (4 * (g : ℝ) + 4)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_half : ε < 1 / 2 := by
    dsimp only [ε]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h_approx (v₀ : InfinitePlace F) :
      ∃ w : 𝓞 F, w ∈ normMonoid L ∧ 0 < emb v₀ (w : F) ∧
        ∀ v : InfinitePlace F, v ≠ v₀ →
          0 ≤ emb v (w : F) ∧ emb v (w : F) / emb v₀ (w : F) ≤ 1 / (8 * (g : ℝ)) := by
    obtain ⟨y₀, hy₀⟩ := NumberField.exists_forall_infinitePlace_sub_lt (K := F)
      (fun v ↦ if v = v₀ then (1 : F) else 0) (fun _ ↦ ε) (fun _ ↦ hε_pos)
    obtain ⟨N, hN_pos, hNy⟩ := exists_pos_nat_mul_isIntegral y₀
    let y : 𝓞 F := ⟨(N : F) * y₀, hNy⟩
    refine ⟨y ^ 2, sq_mem_normMonoid y, ?_, ?_⟩
    · have h1 : |emb v₀ y₀ - 1| < ε := by
        have hv0 := hy₀ v₀
        rw [ite_eq_left rfl, ← hemb_abs, map_sub, map_one] at hv0
        exact hv0
      have hy₀_pos : 1 - ε < emb v₀ y₀ := by linarith [(abs_lt.mp h1).1]
      have hpos : 0 < emb v₀ (y : F) := by
        change 0 < emb v₀ ((N : F) * y₀)
        rw [map_mul, map_natCast]
        exact mul_pos (Nat.cast_pos.mpr hN_pos) (by linarith)
      have hsq : emb v₀ ((y ^ 2 : 𝓞 F) : F) = (emb v₀ (y : F)) ^ 2 := by
        rw [show ((y ^ 2 : 𝓞 F) : F) = (y : F) ^ 2 from map_pow (algebraMap (𝓞 F) F) y 2, map_pow]
      rw [hsq]
      exact sq_pos_of_pos hpos
    · intro v hvv₀
      have hv_lt : |emb v y₀| < ε := by
        have hv := hy₀ v
        rw [ite_eq_right hvv₀, sub_zero, ← hemb_abs] at hv
        exact hv
      have hv₀_lt : |emb v₀ y₀ - 1| < ε := by
        have hv0 := hy₀ v₀
        rw [ite_eq_left rfl, ← hemb_abs, map_sub, map_one] at hv0
        exact hv0
      have hy₀_ge : 1 - ε ≤ emb v₀ y₀ := by linarith [(abs_lt.mp hv₀_lt).1]
      have h1ε_pos : 0 < 1 - ε := by linarith
      have hN_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hwy (u : InfinitePlace F) : emb u ((y ^ 2 : 𝓞 F) : F) = (N : ℝ) ^ 2 * (emb u y₀) ^ 2 := by
        change emb u (((N : F) * y₀) ^ 2) = _
        rw [map_pow, map_mul, map_natCast, mul_pow]
      rw [hwy v, hwy v₀]
      refine ⟨by positivity, ?_⟩
      rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN_R.ne')]
      have hnum : (emb v y₀) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hv_lt.le 2
      have hden : (1 - ε) ^ 2 ≤ (emb v₀ y₀) ^ 2 :=
        pow_le_pow_left₀ h1ε_pos.le hy₀_ge 2
      have hratio : (emb v y₀) ^ 2 / (emb v₀ y₀) ^ 2 ≤ ε ^ 2 / (1 - ε) ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1ε_pos) hden
      refine hratio.trans ?_
      have h1ε : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
      have hden2 : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
      have hε_sq : ε ^ 2 / (1 - ε) ^ 2 ≤ 4 * ε ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      refine hε_sq.trans ?_
      have hg_R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      dsimp only [ε]
      rw [div_pow, one_pow, mul_div_assoc', mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  choose w hw_mem hw_pos hw_off using h_approx
  -- Normalized matrix `M v v₀ = emb v (w v₀) / emb v₀ (w v₀)` satisfies off-diag row sum `≤ 1/8`.
  let M : Matrix (InfinitePlace F) (InfinitePlace F) ℝ :=
    Matrix.of fun v v₀ ↦ emb v (w v₀ : F) / emb v₀ (w v₀ : F)
  have hM_diag (v : InfinitePlace F) : M v v = 1 := div_self (hw_pos v).ne'
  have hM_off_nonneg {v v₀ : InfinitePlace F} (hne : v ≠ v₀) : 0 ≤ M v v₀ :=
    div_nonneg (hw_off v₀ v hne).1 (hw_pos v₀).le
  have hM_off_sum (v : InfinitePlace F) :
      ∑ v₀ ∈ Finset.univ.erase v, M v v₀ ≤ 1 / 8 := by
    calc ∑ v₀ ∈ Finset.univ.erase v, M v v₀
        ≤ ∑ _v₀ ∈ Finset.univ.erase v, (1 / (8 * (g : ℝ))) :=
          Finset.sum_le_sum fun v₀ hv₀ ↦ (hw_off v₀ v (Finset.ne_of_mem_erase hv₀).symm).2
      _ = ((Finset.univ.erase v).card : ℝ) * (1 / (8 * (g : ℝ))) := by simp
      _ ≤ (g : ℝ) * (1 / (8 * (g : ℝ))) := by
          gcongr
          exact_mod_cast (Finset.card_erase_le : (Finset.univ.erase v).card ≤ g)
      _ = 1 / 8 := by field_simp [(Nat.cast_pos.mpr hg_pos).ne']
  -- Key 6-line strict-diagonal-dominance lemma: `M *ᵥ c = u` with `|u v - 1| ≤ 1/4` forces `c v > 0`,
  -- and `M *ᵥ c = 0` forces `c = 0`.
  have hM_bound (c u : InfinitePlace F → ℝ) (hcu : M *ᵥ c = u) :
      ∀ v, |c v| * (7 / 8 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun v' ↦ |u v'|) := by
    obtain ⟨vmax, -, hvmax⟩ := Finset.exists_max_image Finset.univ (fun v ↦ |c v|) Finset.univ_nonempty
    have hrow : c vmax + ∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * c v₀ = u vmax := by
      have h := congrFun hcu vmax
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ vmax),
        hM_diag vmax, one_mul] at h
      exact h
    have hsum_le : |∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * c v₀| ≤ (1 / 8 : ℝ) * |c vmax| := by
      calc |∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * c v₀|
          ≤ ∑ v₀ ∈ Finset.univ.erase vmax, |M vmax v₀ * c v₀| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * |c v₀| :=
            Finset.sum_congr rfl fun v₀ hv₀ ↦ by
              rw [abs_mul, abs_of_nonneg (hM_off_nonneg (Finset.ne_of_mem_erase hv₀).symm)]
        _ ≤ ∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * |c vmax| :=
            Finset.sum_le_sum fun v₀ hv₀ ↦
              mul_le_mul_of_nonneg_left (hvmax v₀ (Finset.mem_univ v₀))
                (hM_off_nonneg (Finset.ne_of_mem_erase hv₀).symm)
        _ = (∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀) * |c vmax| := (Finset.sum_mul ..).symm
        _ ≤ (1 / 8 : ℝ) * |c vmax| := mul_le_mul_of_nonneg_right (hM_off_sum vmax) (abs_nonneg _)
    have htri : |c vmax| - |∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * c v₀| ≤ |u vmax| := by
      rw [← hrow]
      have hadd := abs_add_le (c vmax + ∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * c v₀)
        (-(∑ v₀ ∈ Finset.univ.erase vmax, M vmax v₀ * c v₀))
      rw [add_neg_cancel_right, abs_neg] at hadd
      linarith
    have hvmax_bound : |c vmax| * (7 / 8 : ℝ) ≤ |u vmax| := by linarith
    intro v
    calc |c v| * (7 / 8 : ℝ) ≤ |c vmax| * (7 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (hvmax v (Finset.mem_univ v)) (by norm_num)
      _ ≤ |u vmax| := hvmax_bound
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun v' ↦ |u v'|) :=
          Finset.le_sup' (fun v' ↦ |u v'|) (Finset.mem_univ vmax)
  have hM_pos (c u : InfinitePlace F → ℝ) (hcu : M *ᵥ c = u)
      (hu : ∀ v, |u v - 1| ≤ 1 / 4) : ∀ v, 0 < c v := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun v' ↦ |u v'|) ≤ 5 / 4 := by
      rw [Finset.sup'_le_iff]
      intro v' _
      have := (abs_le.mp (hu v'))
      rw [abs_le]
      constructor <;> linarith
    have hc_le (v : InfinitePlace F) : |c v| ≤ 10 / 7 := by
      have := (hM_bound c u hcu v).trans hsup
      linarith
    intro v
    have hrow : c v + ∑ v₀ ∈ Finset.univ.erase v, M v v₀ * c v₀ = u v := by
      have h := congrFun hcu v
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        hM_diag v, one_mul] at h
      exact h
    have hsum_le : |∑ v₀ ∈ Finset.univ.erase v, M v v₀ * c v₀| ≤ (1 / 8 : ℝ) * (10 / 7) := by
      calc |∑ v₀ ∈ Finset.univ.erase v, M v v₀ * c v₀|
          ≤ ∑ v₀ ∈ Finset.univ.erase v, M v v₀ * |c v₀| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v₀ hv₀ ↦ by
              rw [abs_mul, abs_of_nonneg (hM_off_nonneg (Finset.ne_of_mem_erase hv₀).symm)])
        _ ≤ ∑ v₀ ∈ Finset.univ.erase v, M v v₀ * (10 / 7 : ℝ) :=
            Finset.sum_le_sum fun v₀ hv₀ ↦
              mul_le_mul_of_nonneg_left (hc_le v₀) (hM_off_nonneg (Finset.ne_of_mem_erase hv₀).symm)
        _ = (∑ v₀ ∈ Finset.univ.erase v, M v v₀) * (10 / 7 : ℝ) := (Finset.sum_mul ..).symm
        _ ≤ (1 / 8 : ℝ) * (10 / 7) := mul_le_mul_of_nonneg_right (hM_off_sum v) (by norm_num)
    have huv : 3 / 4 ≤ u v := by linarith [(abs_le.mp (hu v)).1]
    have hsum_upper : ∑ v₀ ∈ Finset.univ.erase v, M v v₀ * c v₀ ≤ (1 / 8 : ℝ) * (10 / 7) :=
      (le_abs_self _).trans hsum_le
    linarith
  -- Step (c): `{w v₀}` is a `ℚ`-basis of `F`, so `Z := span ℤ (range w)` has finite index in `𝓞 F`.
  have hw_linind : LinearIndependent ℚ (fun v₀ : InfinitePlace F ↦ (w v₀ : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro q hq v₀
    let c : InfinitePlace F → ℝ := fun v ↦ (q v : ℝ) * emb v (w v : F)
    have hMc : M *ᵥ c = 0 := by
      ext v
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, Matrix.of_apply, c]
      have hv := congrArg (emb v) hq
      rw [map_sum, map_zero] at hv
      rw [← hv]
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      rw [Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap, eq_ratCast]
      field_simp [(hw_pos v').ne']
    have hc0 : |c v₀| * (7 / 8 : ℝ) ≤ 0 := by
      simpa using hM_bound c 0 hMc v₀
    have hc_eq : c v₀ = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have hqR : (q v₀ : ℝ) = 0 := (mul_eq_zero.mp hc_eq).resolve_right (hw_pos v₀).ne'
    exact Rat.cast_eq_zero.mp hqR
  have hfinF : Module.finrank ℚ F = Fintype.card (InfinitePlace F) := by
    have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
    have hreal : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv IsTotallyReal.isReal)
    have hcomp : NumberField.InfinitePlace.nrComplexPlaces F = 0 := by
      rw [NumberField.InfinitePlace.nrComplexPlaces, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨v, hv⟩ ↦ InfinitePlace.not_isReal_iff_isComplex.mpr hv (IsTotallyReal.isReal v)⟩
    omega
  let bF : Module.Basis (InfinitePlace F) ℚ F :=
    basisOfLinearIndependentOfCardEqFinrank hw_linind hfinF.symm
  let Z : Submodule ℤ (𝓞 F) := Submodule.span ℤ (Set.range w)
  -- Find a common positive integer `I₀ > 0` with `I₀ • x ∈ Z` for all `x ∈ 𝓞 F`.
  let eOF := Module.Free.chooseBasis ℤ (𝓞 F)
  have h_clear (i : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
      ∃ N : ℕ, 0 < N ∧ (N : ℤ) • eOF i ∈ Z := by
    let D : ℕ := ∏ v : InfinitePlace F, (bF.repr (eOF i : F) v).den
    have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (bF.repr (eOF i : F) v).pos
    refine ⟨D, hD_pos, ?_⟩
    have hrepr := bF.sum_repr (eOF i : F)
    have hcoeff (v : InfinitePlace F) : ∃ k : ℤ, (D : ℚ) * bF.repr (eOF i : F) v = (k : ℚ) := by
      have hdvd : (bF.repr (eOF i : F) v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨(bF.repr (eOF i : F) v).num * (m : ℤ), ?_⟩
      rw [hm, Nat.cast_mul, mul_comm ((bF.repr (eOF i : F) v).den : ℚ), mul_assoc,
        mul_comm ((bF.repr (eOF i : F) v).den : ℚ), Rat.mul_den_eq_num]
      push_cast; ring
    choose k hk using hcoeff
    have heq : (D : ℤ) • eOF i = ∑ v : InfinitePlace F, k v • w v := by
      apply RingOfIntegers.coe_injective
      change (((D : ℤ) • eOF i : 𝓞 F) : F) = ((∑ v : InfinitePlace F, k v • w v : 𝓞 F) : F)
      rw [show (((D : ℤ) • eOF i : 𝓞 F) : F) = (D : ℤ) • (eOF i : F) from
          map_zsmul (algebraMap (𝓞 F) F) _ _,
        show ((∑ v : InfinitePlace F, k v • w v : 𝓞 F) : F) =
            ∑ v : InfinitePlace F, ((k v • w v : 𝓞 F) : F) from
          map_sum (algebraMap (𝓞 F) F) _ _,
        ← hrepr, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show ((k v • w v : 𝓞 F) : F) = k v • (w v : F) from map_zsmul (algebraMap (𝓞 F) F) _ _,
        ← Int.cast_smul_eq_zsmul ℚ, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      have hbv : bF v = (w v : F) := by simp [bF]
      rw [hbv]
      congr 1
      simpa using hk v
    rw [heq]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)
  choose Ni hNi_pos hNi_mem using h_clear
  let I₀ : ℕ := ∏ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F), Ni i
  have hI₀_pos : 0 < I₀ := Finset.prod_pos fun i _ ↦ hNi_pos i
  have hI₀_mem : ∀ x : 𝓞 F, (I₀ : ℤ) • x ∈ Z := by
    intro x
    rw [← eOF.sum_repr x, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem Ni (Finset.mem_univ i)
    have hI₀_eq : I₀ = m * Ni i := hm.trans (mul_comm _ _)
    rw [hI₀_eq, Nat.cast_mul, smul_comm, mul_smul, smul_comm]
    exact Z.smul_mem _ (Z.smul_mem _ (hNi_mem i))
  -- Quotient `(𝓞 F) ⧸ Z` is finite (surjection from `ChooseBasisIndex → Fin I₀`).
  have hquot_fin : Finite ((𝓞 F) ⧸ Z) := by
    let f : (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → Fin I₀) → (𝓞 F) ⧸ Z :=
      fun c ↦ Submodule.Quotient.mk (∑ i, (c i : ℤ) • eOF i)
    refine Finite.of_surjective f fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Z q
    refine ⟨fun i ↦ ⟨((eOF.repr x i) % (I₀ : ℤ)).toNat, ?_⟩, ?_⟩
    · have hlt : (eOF.repr x i) % (I₀ : ℤ) < (I₀ : ℤ) :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hI₀_pos)
      omega
    · dsimp only [f]
      rw [Submodule.Quotient.eq]
      have hdiff : (∑ i, (((eOF.repr x i % (I₀ : ℤ)).toNat : ℤ) • eOF i)) - x =
          (I₀ : ℤ) • (-(∑ i, (eOF.repr x i / (I₀ : ℤ)) • eOF i)) := by
        conv_lhs => rhs; rw [← eOF.sum_repr x]
        rw [← Finset.sum_sub_distrib, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_smul, smul_smul, ← neg_smul]
        congr 1
        have hnn : 0 ≤ eOF.repr x i % (I₀ : ℤ) :=
          Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hI₀_pos.ne')
        have hto : ((eOF.repr x i % (I₀ : ℤ)).toNat : ℤ) = eOF.repr x i % (I₀ : ℤ) :=
          Int.toNat_of_nonneg hnn
        have hdiv := Int.mul_ediv_add_emod (eOF.repr x i) (I₀ : ℤ)
        rw [hto]
        linarith
      rw [hdiff]
      exact hI₀_mem _
  let : Fintype ((𝓞 F) ⧸ Z) := Fintype.ofFinite _
  -- Pick a representative `r q ∈ normMonoid L` for every coset `q : (𝓞 F) ⧸ Z`.
  have hcoset_rep (q : (𝓞 F) ⧸ Z) :
      ∃ r : 𝓞 F, r ∈ normMonoid L ∧ Submodule.Quotient.mk r = q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Z q
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := normMonoid_span_eq_top hc₀ x
    refine ⟨s₁ + (I₀ - 1) • s₂, add_mem hs₁ (nsmul_mem hs₂ _), ?_⟩
    rw [Submodule.Quotient.eq]
    have hsub : s₁ + (I₀ - 1) • s₂ - (s₁ - s₂) = (I₀ : ℤ) • s₂ := by
      rw [← natCast_zsmul, Nat.cast_sub hI₀_pos, Nat.cast_one]
      module
    rw [hsub]
    exact hI₀_mem s₂
  choose r hr_mem hr_mk using hcoset_rep
  let R_L : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun p : ((𝓞 F) ⧸ Z) × InfinitePlace F ↦ |emb p.2 (r p.1 : F)|
  have hR_nonneg : 0 ≤ R_L :=
    (abs_nonneg _).trans (Finset.le_sup' (fun p : ((𝓞 F) ⧸ Z) × InfinitePlace F ↦ |emb p.2 (r p.1 : F)|)
      (Finset.mem_univ (0, Classical.arbitrary _)))
  -- Step (d): Set `Λ_L := max 1 (8 * R_L)`.
  refine ⟨max 1 (8 * R_L), by positivity, fun d lam hlam hd ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  let q : (𝓞 F) ⧸ Z := Submodule.Quotient.mk d
  have hsub_mem : d - r q ∈ Z := (Submodule.Quotient.eq Z).mp (hr_mk q).symm
  -- Expand `d - r q = ∑ v₀, k v₀ • w v₀` (`k v₀ : ℤ`).
  have h_exists_k : ∃ k : InfinitePlace F → ℤ, d - r q = ∑ v₀ : InfinitePlace F, k v₀ • w v₀ := by
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hsub_mem
    obtain ⟨c, hc⟩ := hsub_mem
    exact ⟨fun v₀ ↦ c v₀, by rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • w i) (fun _ ↦ zero_smul _ _)]⟩
  obtain ⟨k, hk⟩ := h_exists_k
  let u : InfinitePlace F → ℝ := fun v ↦ emb v ((d - r q : 𝓞 F) : F) / lam
  let c : InfinitePlace F → ℝ := fun v₀ ↦ (k v₀ : ℝ) * emb v₀ (w v₀ : F) / lam
  have hMc : M *ᵥ c = u := by
    ext v
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, c, u]
    have hv := congrArg (fun x : 𝓞 F ↦ emb v (x : F)) hk
    have hcoe_sum : ((∑ v₀ : InfinitePlace F, k v₀ • w v₀ : 𝓞 F) : F) =
        ∑ v₀ : InfinitePlace F, k v₀ • (w v₀ : F) := by
      change algebraMap (𝓞 F) F (∑ v₀ : InfinitePlace F, k v₀ • w v₀) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun v₀ _ ↦ map_zsmul (algebraMap (𝓞 F) F) _ _
    rw [hcoe_sum, map_sum] at hv
    rw [hv, Finset.sum_div]
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul]
    field_simp [(hw_pos v₀).ne', hlam_pos.ne']
  have hu_close : ∀ v, |u v - 1| ≤ 1 / 4 := fun v ↦ by
    have hdu : u v - 1 = (emb v (d : F) / lam - 1) - emb v (r q : F) / lam := by
      dsimp only [u]
      rw [show ((d - r q : 𝓞 F) : F) = (d : F) - (r q : F) from rfl, map_sub]
      ring
    rw [hdu]
    have h1 : |emb v (d : F) / lam - 1| ≤ 1 / 8 := by
      rw [abs_le]
      have ⟨hlo, hhi⟩ := hd v
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hlam_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hlam_pos]; linarith
    have h2 : |emb v (r q : F) / lam| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
      have hle : |emb v (r q : F)| ≤ R_L :=
        Finset.le_sup' (fun p : ((𝓞 F) ⧸ Z) × InfinitePlace F ↦ |emb p.2 (r p.1 : F)|)
          (Finset.mem_univ (q, v))
      have h8R : 8 * R_L ≤ lam := (le_max_right 1 (8 * R_L)).trans hlam
      linarith
    calc |(emb v (d : F) / lam - 1) - emb v (r q : F) / lam|
        ≤ |emb v (d : F) / lam - 1| + |emb v (r q : F) / lam| := abs_sub _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add h1 h2
      _ = 1 / 4 := by norm_num
  have hc_pos := hM_pos c u hMc hu_close
  have hk_nonneg (v₀ : InfinitePlace F) : 0 ≤ k v₀ := by
    have hpos := hc_pos v₀
    dsimp only [c] at hpos
    have hmul : 0 < (k v₀ : ℝ) * emb v₀ (w v₀ : F) := (div_pos_iff_of_pos_right hlam_pos).mp hpos
    have hkR : (0 : ℝ) < (k v₀ : ℝ) := (mul_pos_iff_of_pos_right (hw_pos v₀)).mp hmul
    exact_mod_cast hkR.le
  have hd_eq : d = r q + ∑ v₀ : InfinitePlace F, (k v₀).toNat • w v₀ := by
    have h1 : d = r q + (d - r q) := (add_sub_cancel _ _).symm
    rw [h1, hk]
    congr 1
    refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hk_nonneg v₀)]
  rw [hd_eq]
  exact add_mem (hr_mem q) (sum_mem fun v₀ _ ↦ nsmul_mem (hw_mem v₀) _)

/-! ### Covering radius of `cmLattice T_L 1`, Hermitian square root, and rank-1 decomposition -/

/-- The full-rank lattice `cmLattice T_L 1 = Φ(𝓞 L) ⊂ ℂ^(InfinitePlace L)` has a finite covering
radius `ρ_L > 0`: every `x : InfinitePlace L → ℂ` lies within `ρ_L` (in `ℓ^∞`) of some `a ∈ 𝓞 L`. -/
lemma exists_cmLattice_coveringRadius (T_L : CMTypeDatum L) :
    ∃ ρ_L : ℝ, 0 < ρ_L ∧
      ∀ x : InfinitePlace L → ℂ, ∃ a : 𝓞 L, ∀ φ : InfinitePlace L,
        ‖T_L.Φ φ (a : L) - x φ‖ ≤ ρ_L := by
  classical
  let e : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) ℤ (𝓞 L) :=
    Module.Free.chooseBasis ℤ (𝓞 L)
  -- `e` maps to an `ℝ`-basis of `ℂ^(InfinitePlace L)` because `cmLattice T_L 1` is a full-rank lattice.
  let v : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → (InfinitePlace L → ℂ) :=
    fun i ↦ cmEmbedding T_L (e i : L)
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    have htop := (inferInstance : IsZLattice ℝ (cmLattice T_L 1)).span_top
    rw [← top_le_iff, ← htop, Submodule.span_le]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_cmLattice.mp hz
    rw [Units.val_one, FractionalIdeal.mem_one_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    have hrepr := e.sum_repr a
    rw [← hrepr, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard_eq : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) =
      Module.finrank ℝ (InfinitePlace L → ℂ) := by
    have h1 : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) = Module.finrank ℤ (𝓞 L) :=
      (Module.finrank_eq_card_basis e).symm
    have h2 : Module.finrank ℤ (𝓞 L) = Module.finrank ℚ L :=
      IsFractionRing.finrank_eq ℤ ℚ (𝓞 L) L |>.symm
    have h3 : Module.finrank ℝ (InfinitePlace L → ℂ) = Module.finrank ℚ L := by
      rw [← (cmMixedEquiv T_L).toLinearEquiv.finrank_eq, NumberField.mixedEmbedding.finrank]
    omega
  let bℝ : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) ℝ (InfinitePlace L → ℂ) :=
    Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hspan_v.ge hcard_eq)
      hspan_v.ge
  let ρ_L : ℝ := 1 + ∑ i, ‖v i‖
  refine ⟨ρ_L, by positivity, fun x ↦ ?_⟩
  let a : 𝓞 L := ∑ i, ⌊bℝ.repr x i⌋ • e i
  refine ⟨a, fun φ ↦ ?_⟩
  have hsub : cmEmbedding T_L (a : L) - x =
      ∑ i, (((⌊bℝ.repr x i⌋ : ℝ) - bℝ.repr x i) • v i) := by
    conv_lhs => rhs; rw [← bℝ.sum_repr x]
    simp only [a, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, bℝ, Module.Basis.mk_apply,
      ← Finset.sum_sub_distrib, sub_smul]
    rfl
  have hnorm_le : ‖cmEmbedding T_L (a : L) - x‖ ≤ ρ_L := by
    rw [hsub]
    calc ‖∑ i, ((⌊bℝ.repr x i⌋ : ℝ) - bℝ.repr x i) • v i‖
        ≤ ∑ i, ‖((⌊bℝ.repr x i⌋ : ℝ) - bℝ.repr x i) • v i‖ := norm_sum_le _ _
      _ = ∑ i, |((⌊bℝ.repr x i⌋ : ℝ) - bℝ.repr x i)| * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, 1 * ‖v i‖ := Finset.sum_le_sum fun i _ ↦ by
          gcongr
          rw [abs_le]
          constructor <;> linarith [Int.floor_le (bℝ.repr x i), Int.lt_floor_add_one (bℝ.repr x i)]
      _ ≤ ρ_L := by simp [ρ_L]
  exact (norm_le_pi_norm (cmEmbedding T_L (a : L) - x) φ).trans hnorm_le

/-- Canonical covering-radius constant `ρ_L > 0` for `cmLattice T_L 1`, depending only on
`(L, T_L)`. -/
def coveringRadiusBound (T_L : CMTypeDatum L) : ℝ :=
  (exists_cmLattice_coveringRadius T_L).choose

lemma coveringRadiusBound_pos (T_L : CMTypeDatum L) : 0 < coveringRadiusBound T_L :=
  (exists_cmLattice_coveringRadius T_L).choose_spec.1

/-- Coordinate bound for the `ℤ`-basis `e` of `𝓞 L`: there exists `C_b > 0` such that
`|(e.repr x i : ℝ)| ≤ C_b * max_φ ‖T_L.Φ φ x‖` for all `x ∈ 𝓞 L`. -/
lemma exists_ringOfIntegers_basis_coord_bound (T_L : CMTypeDatum L) :
    let e := Module.Free.chooseBasis ℤ (𝓞 L)
    ∃ C_b : ℝ, 0 < C_b ∧
      ∀ (x : 𝓞 L) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 L)),
        |(e.repr x i : ℝ)| ≤ C_b * ‖cmEmbedding T_L (x : L)‖ := by
  classical
  let e := Module.Free.chooseBasis ℤ (𝓞 L)
  let v : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → (InfinitePlace L → ℂ) :=
    fun i ↦ cmEmbedding T_L (e i : L)
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    have htop := (inferInstance : IsZLattice ℝ (cmLattice T_L 1)).span_top
    rw [← top_le_iff, ← htop, Submodule.span_le]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_cmLattice.mp hz
    rw [Units.val_one, FractionalIdeal.mem_one_iff] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [← e.sum_repr a, map_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard_eq : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) =
      Module.finrank ℝ (InfinitePlace L → ℂ) := by
    have h1 : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) = Module.finrank ℤ (𝓞 L) :=
      (Module.finrank_eq_card_basis e).symm
    have h2 : Module.finrank ℤ (𝓞 L) = Module.finrank ℚ L :=
      IsFractionRing.finrank_eq ℤ ℚ (𝓞 L) L |>.symm
    have h3 : Module.finrank ℝ (InfinitePlace L → ℂ) = Module.finrank ℚ L := by
      rw [← (cmMixedEquiv T_L).toLinearEquiv.finrank_eq, NumberField.mixedEmbedding.finrank]
    omega
  let bℝ : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) ℝ (InfinitePlace L → ℂ) :=
    Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hspan_v.ge hcard_eq)
      hspan_v.ge
  let coordCLM (i : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) : (InfinitePlace L → ℂ) →L[ℝ] ℝ :=
    (bℝ.coord i).toContinuousLinearMap
  let C_b : ℝ := 1 + ∑ i, ‖coordCLM i‖
  refine ⟨C_b, by positivity, fun x i ↦ ?_⟩
  have hcoord_eq : coordCLM i (cmEmbedding T_L (x : L)) = (e.repr x i : ℝ) := by
    change bℝ.repr (cmEmbedding T_L (x : L)) i = (e.repr x i : ℝ)
    conv_lhs => rw [← e.sum_repr x]
    have hv_eq (j : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) :
        cmEmbedding T_L (e j : L) = bℝ j := by
      simp [bℝ, v]
    have hsum_eq : cmEmbedding T_L (((∑ j, e.repr x j • e j : 𝓞 L) : L)) =
        ∑ j, (e.repr x j : ℝ) • bℝ j := by
      change cmEmbedding T_L (algebraMap (𝓞 L) L (∑ j, e.repr x j • e j)) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, hv_eq]
    rw [hsum_eq, map_sum]
    simp [Finset.sum_apply, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
  rw [← hcoord_eq, ← Real.norm_eq_abs]
  calc ‖coordCLM i (cmEmbedding T_L (x : L))‖
      ≤ ‖coordCLM i‖ * ‖cmEmbedding T_L (x : L)‖ := (coordCLM i).le_opNorm _
    _ ≤ C_b * ‖cmEmbedding T_L (x : L)‖ := by
        gcongr
        have hle : ‖coordCLM i‖ ≤ ∑ j, ‖coordCLM j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
        linarith

/-- Hermitian square root of `H - μ • 1` with entrywise bound `‖A i j‖ ≤ √lam_max` via
`Matrix.IsHermitian.spectral_theorem` and Cauchy–Schwarz. -/
private lemma exists_hermitian_sqrt_sub_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ lam_max : ℝ} (hμ_nn : 0 ≤ μ)
    (_hlam_nn : 0 ≤ lam_max)
    (heig : ∀ r, μ ≤ hH.eigenvalues r ∧ hH.eigenvalues r ≤ lam_max) :
    ∃ A : Matrix ι ι ℂ, A.IsHermitian ∧ A * A = H - ((μ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ∧
      ∀ i j, ‖A i j‖ ≤ Real.sqrt lam_max := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal fun r ↦ ((Real.sqrt (hH.eigenvalues r - μ) : ℝ) : ℂ)
  let A : Matrix ι ι ℂ := U * D * Uᴴ
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_unit' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [D, h, eq_comm]
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD_herm.eq]
    simp only [A, Matrix.mul_assoc]
  have hA_sq : A * A = H - ((μ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) -
        ((μ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_mul_diagonal, Matrix.sub_apply, Matrix.diagonal_apply_eq,
          Matrix.smul_apply, Matrix.one_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          smul_eq_mul, mul_one, D]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (heig i).1),
          Complex.ofReal_sub]
      · simp [D, h]
    calc A * A = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [A, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - ((μ : ℝ) : ℂ) • 1) * Uᴴ := by
          rw [hD_sq]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ -
            ((μ : ℝ) : ℂ) • (U * Uᴴ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = H - ((μ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          have hspec := hH.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec
          change U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U -
            ((μ : ℝ) : ℂ) • (U * Uᴴ) = _
          rw [← hspec, hU_unit']
  have hrow_norm (i : ι) : ∑ r : ι, ‖U i r‖ ^ 2 = 1 := by
    have h := congrArg (fun M' : Matrix ι ι ℂ ↦ (M' i i).re) hU_unit'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hA_bound (i j : ι) : ‖A i j‖ ≤ Real.sqrt lam_max := by
    have hAij : A i j = ∑ r : ι, U i r * ((Real.sqrt (hH.eigenvalues r - μ) : ℝ) : ℂ) * star (U j r) := by
      simp [A, D, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hAij]
    have h1 : ‖∑ r : ι, U i r * ((Real.sqrt (hH.eigenvalues r - μ) : ℝ) : ℂ) * star (U j r)‖ ≤
        Real.sqrt lam_max * ∑ r : ι, ‖U i r‖ * ‖U j r‖ := by
      calc ‖∑ r : ι, U i r * ((Real.sqrt (hH.eigenvalues r - μ) : ℝ) : ℂ) * star (U j r)‖
          ≤ ∑ r : ι, ‖U i r * ((Real.sqrt (hH.eigenvalues r - μ) : ℝ) : ℂ) * star (U j r)‖ :=
            norm_sum_le _ _
        _ = ∑ r : ι, Real.sqrt (hH.eigenvalues r - μ) * (‖U i r‖ * ‖U j r‖) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              norm_star]
            ring
        _ ≤ ∑ r : ι, Real.sqrt lam_max * (‖U i r‖ * ‖U j r‖) :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt (by linarith [(heig r).2])) (by positivity)
        _ = Real.sqrt lam_max * ∑ r : ι, ‖U i r‖ * ‖U j r‖ := (Finset.mul_sum ..).symm
    have hcs : ∑ r : ι, ‖U i r‖ * ‖U j r‖ ≤ 1 := by
      have h2 : ∑ r : ι, ‖U i r‖ * ‖U j r‖ ≤
          (∑ r : ι, ‖U i r‖ ^ 2 + ∑ r : ι, ‖U j r‖ ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        nlinarith [sq_nonneg (‖U i r‖ - ‖U j r‖)]
      rw [hrow_norm i, hrow_norm j] at h2
      linarith
    exact h1.trans (by nlinarith [Real.sqrt_nonneg lam_max])
  exact ⟨A, hA_herm, hA_sq, hA_bound⟩

/-- The complex embedding `𝓞 L →+* ℂ` induced by `T_L.Φ φ`. -/
def embOL (T_L : CMTypeDatum L) (φ : InfinitePlace L) : 𝓞 L →+* ℂ :=
  (T_L.Φ φ).comp (algebraMap (𝓞 L) L)

lemma isHermitian_map_embOL {ι : Type*} [Fintype ι] [DecidableEq ι] (T_L : CMTypeDatum L)
    (φ : InfinitePlace L) {G : Matrix ι ι (𝓞 L)} (hG : Gᴴ = G) :
    (G.map (embOL T_L φ)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, embOL, RingHom.comp_apply]
  rw [← T_L.map_star, ← coe_star_ringOfIntegers]
  exact congrArg (fun x : 𝓞 L ↦ T_L.Φ φ (x : L)) (congrFun (congrFun hG i) j)

private lemma exists_infinitePlace_over (T_L : CMTypeDatum L) (v : InfinitePlace (RealSubfield L)) :
    ∃ φ : InfinitePlace L,
      ∀ x : RealSubfield L,
        T_L.Φ φ (algebraMap (RealSubfield L) L x) =
          ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) x : ℝ) : ℂ) := by
  let F := RealSubfield L
  let emb_v : F →+* ℂ := Complex.ofRealHom.comp (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))
  let : Algebra F ℂ := emb_v.toAlgebra
  let σ : L →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : InfinitePlace L := InfinitePlace.mk σ.toRingHom
  refine ⟨φ, fun x ↦ ?_⟩
  rcases T_L.eq_Φ_or_conjugate_Φ σ.toRingHom with h1 | h2
  · have hx := RingHom.congr_fun h1 (algebraMap F L x)
    rw [← hx]
    exact σ.commutes x
  · have hx := RingHom.congr_fun h2 (algebraMap F L x)
    have hcomm : σ.toRingHom (algebraMap F L x) = emb_v x := σ.commutes x
    change T_L.Φ φ (algebraMap F L x) = emb_v x
    have hstar : star (T_L.Φ φ (algebraMap F L x)) = emb_v x := by
      rw [← hcomm, hx]; rfl
    rw [← star_star (T_L.Φ φ (algebraMap F L x)), hstar]
    dsimp only [emb_v, RingHom.comp_apply]
    rw [Complex.star_def, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]

private lemma exists_rankOne_sum_add {ι : Type*} [Fintype ι] {A B : Matrix ι ι (𝓞 L)}
    (hA : ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L), ∀ i j, A i j = ∑ m, z m i * star (z m j))
    (hB : ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L), ∀ i j, B i j = ∑ m, z m i * star (z m j)) :
    ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L), ∀ i j, (A + B) i j = ∑ m, z m i * star (z m j) := by
  obtain ⟨K₁, z₁, hz₁⟩ := hA
  obtain ⟨K₂, z₂, hz₂⟩ := hB
  refine ⟨K₁ + K₂, Fin.append z₁ z₂, fun i j ↦ ?_⟩
  rw [Matrix.add_apply, hz₁, hz₂, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_; simp [Fin.append_right]

private lemma exists_rankOne_sum_finset {ι α : Type*} [Fintype ι] (s : Finset α)
    (M : α → Matrix ι ι (𝓞 L))
    (hM : ∀ a ∈ s, ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L), ∀ i j, M a i j = ∑ m, z m i * star (z m j)) :
    ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L), ∀ i j, (∑ a ∈ s, M a) i j = ∑ m, z m i * star (z m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun i j ↦ by simp [Fin.sum_univ_zero]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact exists_rankOne_sum_add (hM a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hM b (Finset.mem_insert_of_mem hb))

/-- Entrywise formula for a single rank-1 off-diagonal elimination matrix. -/
private lemma rankOne_offDiag_entry {ι : Type*} [DecidableEq ι] {p₁ p₂ : ι} (hne : p₁ ≠ p₂)
    (c : ℤ) (ek : 𝓞 L) (a b : ι) :
    let sgn : 𝓞 L := if 0 ≤ c then 1 else -1
    let v : ι → 𝓞 L := fun r ↦ (if r = p₁ then 1 else 0) + (if r = p₂ then sgn * star ek else 0)
    (c.natAbs : 𝓞 L) * (v a * star (v b)) =
      if a = p₁ ∧ b = p₁ then (c.natAbs : 𝓞 L)
      else if a = p₂ ∧ b = p₂ then (c.natAbs : 𝓞 L) * (ek * star ek)
      else if a = p₁ ∧ b = p₂ then c • ek
      else if a = p₂ ∧ b = p₁ then c • star ek
      else 0 := by
  intro sgn v
  have hsgn_mul : sgn * star sgn = 1 := by dsimp only [sgn]; split_ifs <;> simp
  have hsgn_star : star sgn = sgn := by dsimp only [sgn]; split_ifs <;> simp
  have hsgn_coeff : (c.natAbs : 𝓞 L) * sgn = (c : 𝓞 L) := by
    dsimp only [sgn]
    split_ifs with h0
    · rw [mul_one, ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
    · push Not at h0
      rw [mul_neg_one, ← Int.cast_natCast, ← Int.cast_neg, Int.ofNat_natAbs_of_nonpos h0.le, neg_neg]
  by_cases ha1 : a = p₁
  · rw [ha1]
    by_cases hb1 : b = p₁
    · rw [hb1]; simp [v, hne]
    · by_cases hb2 : b = p₂
      · rw [hb2]
        simp only [v, hne, hne.symm, ↓reduceIte, add_zero, zero_add, one_mul, star_mul', star_star,
          hsgn_star, zsmul_eq_mul, and_self, and_false, false_and]
        rw [← mul_assoc, hsgn_coeff]
      · simp [v, hne, hb1, hb2]
  · by_cases ha2 : a = p₂
    · rw [ha2]
      by_cases hb1 : b = p₁
      · rw [hb1]
        simp only [v, hne, hne.symm, ↓reduceIte, add_zero, zero_add, mul_one, star_one,
          zsmul_eq_mul, and_self, and_false, false_and]
        rw [← mul_assoc, hsgn_coeff]
      · by_cases hb2 : b = p₂
        · rw [hb2]
          simp only [v, hne.symm, ↓reduceIte, zero_add, star_mul', star_star, and_self]
          have : sgn * star ek * (star sgn * ek) = (sgn * star sgn) * (ek * star ek) := by ring
          rw [this, hsgn_mul, one_mul]
        · simp [v, hne.symm, hb1, hb2]
    · simp [v, ha1, ha2]

/-- Counting ordered pairs `(p₁, p₂)` with `eι p₁ < eι p₂` touching a fixed index `i`: at most `n`. -/
private lemma card_pairs_touching_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eι : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    ((Finset.univ.filter fun p : ι × ι ↦ eι p.1 < eι p.2).filter
      fun p : ι × ι ↦ p.1 = i ∨ p.2 = i).card ≤ Fintype.card ι := by
  let s := (Finset.univ.filter fun p : ι × ι ↦ eι p.1 < eι p.2).filter
    fun p : ι × ι ↦ p.1 = i ∨ p.2 = i
  have hinj : Set.InjOn (fun p : ι × ι ↦ if p.1 = i then p.2 else p.1) (s : Set (ι × ι)) := by
    intro p hp q hq heq
    dsimp only at heq
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hpne : p.1 ≠ p.2 := fun h ↦ hp.1.ne (congrArg eι h)
    have hqne : q.1 ≠ q.2 := fun h ↦ hq.1.ne (congrArg eι h)
    rcases hp.2 with hp1 | hp2 <;> rcases hq.2 with hq1 | hq2
    · rw [ite_eq_left hp1, ite_eq_left hq1] at heq
      exact Prod.ext (hp1.trans hq1.symm) heq
    · have hq1' : q.1 ≠ i := fun h ↦ hqne (h.trans hq2.symm)
      rw [ite_eq_left hp1, ite_eq_right hq1'] at heq
      exfalso
      exact lt_asymm (hp1 ▸ hp.1) (heq ▸ hq2 ▸ hq.1)
    · have hp1' : p.1 ≠ i := fun h ↦ hpne (h.trans hp2.symm)
      rw [ite_eq_right hp1', ite_eq_left hq1] at heq
      exfalso
      exact lt_asymm (hq1 ▸ hq.1) (heq.symm ▸ hp2 ▸ hp.1)
    · have hp1' : p.1 ≠ i := fun h ↦ hpne (h.trans hp2.symm)
      have hq1' : q.1 ≠ i := fun h ↦ hqne (h.trans hq2.symm)
      rw [ite_eq_right hp1', ite_eq_right hq1'] at heq
      exact Prod.ext heq (hp2.trans hq2.symm)
  calc s.card = (s.image (fun p : ι × ι ↦ if p.1 = i then p.2 else p.1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset ι).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card ι := rfl

/-- Canonical Cone-and-Coset rank-1 decomposition constant `C_L > 0`, depending only on
`(L, T_L, c₀)` (and completely independent of index cardinality `n`). -/
def rankOneConeConst (T_L : CMTypeDatum L) {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1) : ℝ :=
  let Λ_L := (lemma_cone_and_coset hc₀).choose
  let ρ_L := (exists_cmLattice_coveringRadius T_L).choose
  let e := Module.Free.chooseBasis ℤ (𝓞 L)
  let C_b := (exists_ringOfIntegers_basis_coord_bound T_L).choose
  let d_L : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L))
  let M_e : ℝ := 1 + ∑ k, ‖cmEmbedding T_L (e k : L)‖
  let K_off : ℝ := 1 + (d_L : ℝ) * C_b * (1 + M_e ^ 2)
  max (2 * Λ_L) (16 * K_off * max (2 * ρ_L) (ρ_L ^ 2))

lemma rankOneConeConst_pos (T_L : CMTypeDatum L) {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1) :
    0 < rankOneConeConst T_L hc₀ := by
  have hΛ_pos := (lemma_cone_and_coset hc₀).choose_spec.1
  have hρ_pos := (exists_cmLattice_coveringRadius T_L).choose_spec.1
  have hCb_pos := (exists_ringOfIntegers_basis_coord_bound T_L).choose_spec.1
  dsimp only [rankOneConeConst]
  positivity

/-- **Hermitian rank-1 decomposition over `𝓞 L` using `rankOneConeConst T_L hc₀`:**
Every Hermitian matrix `G : Matrix ι ι (𝓞 L)` whose `T_L.Φ φ`-eigenvalues lie in
`[lam_min, lam_max]` with `rankOneConeConst T_L hc₀ * (1 + n^2 * √lam_max + n^2) ≤ lam_min`
decomposes as a finite sum of rank-1 Hermitian matrices over `𝓞 L`. -/
theorem exists_hermitian_sum_rankOne_over_OL_spec (T_L : CMTypeDatum L) {c₀ : 𝓞 L}
    (hc₀ : c₀ + star c₀ = 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι (𝓞 L)) (hG : Gᴴ = G) (lam_min lam_max : ℝ)
    (hlam_nn : 0 ≤ lam_max)
    (heig : ∀ (φ : InfinitePlace L) (r : ι),
      lam_min ≤ (isHermitian_map_embOL T_L φ hG).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ hG).eigenvalues r ≤ lam_max)
    (hlarge : rankOneConeConst T_L hc₀ *
      (1 + (Fintype.card ι : ℝ) ^ 2 * Real.sqrt lam_max + (Fintype.card ι : ℝ) ^ 2) ≤
      lam_min) :
    ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L),
      ∀ i j : ι, G i j = ∑ m : Fin K, z m i * star (z m j) := by
  classical
  let F := RealSubfield L
  let Λ_L := (lemma_cone_and_coset hc₀).choose
  have hΛ_pos := (lemma_cone_and_coset hc₀).choose_spec.1
  have hcone := (lemma_cone_and_coset hc₀).choose_spec.2
  let ρ_L := (exists_cmLattice_coveringRadius T_L).choose
  have hρ_pos := (exists_cmLattice_coveringRadius T_L).choose_spec.1
  have hcov := (exists_cmLattice_coveringRadius T_L).choose_spec.2
  let e := Module.Free.chooseBasis ℤ (𝓞 L)
  let C_b := (exists_ringOfIntegers_basis_coord_bound T_L).choose
  have hCb_pos := (exists_ringOfIntegers_basis_coord_bound T_L).choose_spec.1
  have hcoord := (exists_ringOfIntegers_basis_coord_bound T_L).choose_spec.2
  let d_L : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L))
  let M_e : ℝ := 1 + ∑ k, ‖cmEmbedding T_L (e k : L)‖
  have hMe_pos : 0 < M_e := by positivity
  have he_bound (k : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) (φ : InfinitePlace L) :
      ‖embOL T_L φ (e k)‖ ≤ M_e := by
    have h1 : ‖embOL T_L φ (e k)‖ ≤ ‖cmEmbedding T_L (e k : L)‖ :=
      norm_le_pi_norm (cmEmbedding T_L (e k : L)) φ
    have h2 : ‖cmEmbedding T_L (e k : L)‖ ≤ ∑ j, ‖cmEmbedding T_L (e j : L)‖ :=
      Finset.single_le_sum (f := fun j ↦ ‖cmEmbedding T_L (e j : L)‖)
        (fun j _ ↦ norm_nonneg _) (Finset.mem_univ k)
    linarith
  let K_off : ℝ := 1 + (d_L : ℝ) * C_b * (1 + M_e ^ 2)
  have hKoff_pos : 0 < K_off := by positivity
  let C_L : ℝ := rankOneConeConst T_L hc₀
  have hCL_pos : 0 < C_L := rankOneConeConst_pos T_L hc₀
  set n : ℕ := Fintype.card ι
  have hCL_eq : C_L = max (2 * Λ_L) (16 * K_off * max (2 * ρ_L) (ρ_L ^ 2)) := by
    dsimp only [C_L, rankOneConeConst]
  have hCL_ge_Λ : 2 * Λ_L ≤ C_L := by rw [hCL_eq]; exact le_max_left _ _
  have hCL_ge_off : 16 * K_off * max (2 * ρ_L) (ρ_L ^ 2) ≤ C_L := by rw [hCL_eq]; exact le_max_right _ _
  have hlam_min_ge_2Λ : 2 * Λ_L ≤ lam_min := by
    have h1 : (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2 := by positivity
      linarith
    calc 2 * Λ_L ≤ C_L * 1 := by linarith
      _ ≤ C_L * (1 + (n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ lam_min := hlarge
  set μ : ℝ := lam_min / 2
  have hμ_ge_Λ : Λ_L ≤ μ := by dsimp only [μ]; linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le hΛ_pos hμ_ge_Λ
  -- Step 1: Hermitian square root `A φ` of `G_φ - μ • 1` at each `φ`, then simultaneous rounding `B`.
  have h_sqrt (φ : InfinitePlace L) :
      ∃ A : Matrix ι ι ℂ, A.IsHermitian ∧
        A * A = G.map (embOL T_L φ) - ((μ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ∧
        ∀ i j, ‖A i j‖ ≤ Real.sqrt lam_max :=
    exists_hermitian_sqrt_sub_scalar (isHermitian_map_embOL T_L φ hG) hμ_pos.le hlam_nn
      fun r ↦ ⟨by dsimp only [μ]; linarith [(heig φ r).1], (heig φ r).2⟩
  choose A hA_herm hA_sq hA_bound using h_sqrt
  have h_round (i j : ι) :
      ∃ b : 𝓞 L, ∀ φ : InfinitePlace L, ‖embOL T_L φ b - A φ i j‖ ≤ ρ_L :=
    hcov (fun φ ↦ A φ i j)
  choose B hB_round using h_round
  let Bmat : Matrix ι ι (𝓞 L) := Matrix.of B
  let R : Matrix ι ι (𝓞 L) := G - Bmat * Bmatᴴ
  have hR_herm : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hG]
  -- Entrywise error bound on `R_φ - μ • 1`.
  let δ_off : ℝ := 2 * (n : ℝ) * ρ_L * Real.sqrt lam_max + (n : ℝ) * ρ_L ^ 2
  have hδ_nn : 0 ≤ δ_off := by positivity
  have hR_err (φ : InfinitePlace L) (i j : ι) :
      ‖embOL T_L φ (R i j) - (if i = j then ((μ : ℝ) : ℂ) else 0)‖ ≤ δ_off := by
    let Eφ : Matrix ι ι ℂ := Bmat.map (embOL T_L φ) - A φ
    have hE_bound (a b : ι) : ‖Eφ a b‖ ≤ ρ_L := by
      simpa [Eφ, Bmat, embOL] using hB_round a b φ
    have hB_map : Bmat.map (embOL T_L φ) = A φ + Eφ := by simp [Eφ]
    have hBH_map : Bmatᴴ.map (embOL T_L φ) = A φ + Eφᴴ := by
      ext a b
      simp only [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.add_apply, embOL,
        RingHom.comp_apply]
      change T_L.Φ φ ((star (Bmat b a) : 𝓞 L) : L) = _
      rw [coe_star_ringOfIntegers, T_L.map_star]
      have hsub : T_L.Φ φ (Bmat b a : L) = A φ b a + Eφ b a := by
        simpa [Matrix.map_apply, Matrix.add_apply, embOL] using congrFun (congrFun hB_map b) a
      rw [hsub, star_add]
      have hAh : star (A φ b a) = A φ a b := congrFun (congrFun (hA_herm φ) a) b
      rw [hAh]
    have hR_eq : R.map (embOL T_L φ) - ((μ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
        -(A φ * Eφᴴ + Eφ * A φ + Eφ * Eφᴴ) := by
      have hmap : R.map (embOL T_L φ) =
          G.map (embOL T_L φ) - Bmat.map (embOL T_L φ) * Bmatᴴ.map (embOL T_L φ) := by
        ext a b
        simp [R, Matrix.mul_apply, map_sub, map_sum, map_mul]
      rw [hmap, hB_map, hBH_map]
      have hG_eq : G.map (embOL T_L φ) = A φ * A φ + ((μ : ℝ) : ℂ) • 1 := by
        rw [hA_sq φ, sub_add_cancel]
      rw [hG_eq]
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    have hentry := congrFun (congrFun hR_eq i) j
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.neg_apply, Matrix.add_apply] at hentry
    rw [hentry, norm_neg]
    have h1 : ‖(A φ * Eφᴴ) i j‖ ≤ (n : ℝ) * ρ_L * Real.sqrt lam_max := by
      rw [Matrix.mul_apply]
      calc ‖∑ k : ι, A φ i k * star (Eφ j k)‖
          ≤ ∑ k : ι, ‖A φ i k * star (Eφ j k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : ι, Real.sqrt lam_max * ρ_L := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_star]
            exact mul_le_mul (hA_bound φ i k) (hE_bound j k) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = (n : ℝ) * ρ_L * Real.sqrt lam_max := by simp [n]; ring
    have h2 : ‖(Eφ * A φ) i j‖ ≤ (n : ℝ) * ρ_L * Real.sqrt lam_max := by
      rw [Matrix.mul_apply]
      calc ‖∑ k : ι, Eφ i k * A φ k j‖
          ≤ ∑ k : ι, ‖Eφ i k * A φ k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : ι, ρ_L * Real.sqrt lam_max := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (hE_bound i k) (hA_bound φ k j) (norm_nonneg _) hρ_pos.le
        _ = (n : ℝ) * ρ_L * Real.sqrt lam_max := by simp [n]; ring
    have h3 : ‖(Eφ * Eφᴴ) i j‖ ≤ (n : ℝ) * ρ_L ^ 2 := by
      rw [Matrix.mul_apply]
      calc ‖∑ k : ι, Eφ i k * star (Eφ j k)‖
          ≤ ∑ k : ι, ‖Eφ i k * star (Eφ j k)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : ι, ρ_L * ρ_L := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, norm_star]
            exact mul_le_mul (hE_bound i k) (hE_bound j k) (norm_nonneg _) hρ_pos.le
        _ = (n : ℝ) * ρ_L ^ 2 := by simp [n, sq]
    calc ‖(A φ * Eφᴴ) i j + (Eφ * A φ) i j + (Eφ * Eφᴴ) i j‖
        ≤ ‖(A φ * Eφᴴ) i j + (Eφ * A φ) i j‖ + ‖(Eφ * Eφᴴ) i j‖ := norm_add_le _ _
      _ ≤ ‖(A φ * Eφᴴ) i j‖ + ‖(Eφ * A φ) i j‖ + ‖(Eφ * Eφᴴ) i j‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ δ_off := by dsimp only [δ_off]; linarith
  -- Step 2: Off-diagonal elimination over ordered pairs `eι i < eι j`.
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  let pairs : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ eι p.1 < eι p.2
  let coeff (p : ι × ι) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) : ℤ :=
    e.repr (R p.1 p.2) k
  let sgn (c : ℤ) : 𝓞 L := if 0 ≤ c then 1 else -1
  let vecOff (p : ι × ι) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) : ι → 𝓞 L :=
    fun r ↦ (if r = p.1 then 1 else 0) + (if r = p.2 then sgn (coeff p k) * star (e k) else 0)
  let matOff (p : ι × ι) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) : Matrix ι ι (𝓞 L) :=
    (coeff p k).natAbs • Matrix.of fun a b ↦ vecOff p k a * star (vecOff p k b)
  let S : Matrix ι ι (𝓞 L) := ∑ p ∈ pairs, ∑ k, matOff p k
  have hmatOff_entry {p : ι × ι} (hp : p ∈ pairs) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 L))
      (a b : ι) :
      matOff p k a b =
        if a = p.1 ∧ b = p.1 then ((coeff p k).natAbs : 𝓞 L)
        else if a = p.2 ∧ b = p.2 then ((coeff p k).natAbs : 𝓞 L) * (e k * star (e k))
        else if a = p.1 ∧ b = p.2 then coeff p k • e k
        else if a = p.2 ∧ b = p.1 then coeff p k • star (e k)
        else 0 := by
    have hne : p.1 ≠ p.2 := fun h ↦ (Finset.mem_filter.mp hp).2.ne (congrArg eι h)
    dsimp only [matOff, Matrix.smul_apply, Matrix.of_apply, vecOff, sgn]
    rw [nsmul_eq_mul]
    exact rankOne_offDiag_entry hne (coeff p k) (e k) a b
  -- `D := R - S` is purely diagonal!
  let D : Matrix ι ι (𝓞 L) := R - S
  have hD_off {a b : ι} (hab : a ≠ b) : D a b = 0 := by
    have hSab : S a b = R a b := by
      simp only [S, Matrix.sum_apply]
      rcases lt_or_gt_of_ne (eι.injective.ne hab) with hlt | hgt
      · have hp : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        rw [Finset.sum_eq_single (a, b)]
        · have hsum : ∑ k, matOff (a, b) k a b = ∑ k, coeff (a, b) k • e k :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [hmatOff_entry hp k a b]
              simp [hab, hab.symm]
          rw [hsum]
          exact e.sum_repr (R a b)
        · intro p hp' hne
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hmatOff_entry hp' k a b]
          have h1 : ¬ (a = p.1 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
          have h2 : ¬ (a = p.2 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦
            lt_asymm hlt (by simpa [h1, h2] using (Finset.mem_filter.mp hp').2)
          have h3 : ¬ (a = p.1 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
          have h4 : ¬ (a = p.2 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
          simp [h1, h2, h3, h4]
        · intro h; exact absurd hp h
      · have hp : (b, a) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        rw [Finset.sum_eq_single (b, a)]
        · have hsum : ∑ k, matOff (b, a) k a b = ∑ k, coeff (b, a) k • star (e k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [hmatOff_entry hp k a b]
              simp [hab, hab.symm]
          rw [hsum]
          have hstar_repr : ∑ k, coeff (b, a) k • star (e k) = star (R b a) := by
            rw [← e.sum_repr (R b a), star_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [coeff, zsmul_eq_mul]
          rw [hstar_repr]
          exact congrFun (congrFun hR_herm a) b
        · intro p hp' hne
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hmatOff_entry hp' k a b]
          have h1 : ¬ (a = p.1 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦
            lt_asymm hgt (by simpa [h1, h2] using (Finset.mem_filter.mp hp').2)
          have h2 : ¬ (a = p.2 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h2.symm h1.symm)
          have h3 : ¬ (a = p.1 ∧ b = p.1) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
          have h4 : ¬ (a = p.2 ∧ b = p.2) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
          simp [h1, h2, h3, h4]
        · intro h; exact absurd hp h
    simp [D, hSab]
  -- Bound `‖embOL T_L φ (S i i)‖` on the diagonal!
  have hcoeff_bound {p : ι × ι} (hp : p ∈ pairs) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 L)) :
      ((coeff p k).natAbs : ℝ) ≤ C_b * δ_off := by
    have hne : p.1 ≠ p.2 := fun h ↦ (Finset.mem_filter.mp hp).2.ne (congrArg eι h)
    have hnorm : ‖cmEmbedding T_L (R p.1 p.2 : L)‖ ≤ δ_off := by
      rw [pi_norm_le_iff_of_nonneg hδ_nn]
      intro φ
      simpa [hne, embOL] using hR_err φ p.1 p.2
    have hc := hcoord (R p.1 p.2) k
    have habs : ((coeff p k).natAbs : ℝ) = |(e.repr (R p.1 p.2) k : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact hc.trans (mul_le_mul_of_nonneg_left hnorm hCb_pos.le)
  have hS_diag_bound (φ : InfinitePlace L) (i : ι) :
      ‖embOL T_L φ (S i i)‖ ≤ (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off := by
    simp only [S, Matrix.sum_apply, map_sum]
    have hpair_le (p : ι × ι) (hp : p ∈ pairs) :
        ‖∑ k, embOL T_L φ (matOff p k i i)‖ ≤
          if p.1 = i ∨ p.2 = i then (d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off else 0 := by
      have hne : p.1 ≠ p.2 := fun h ↦ (Finset.mem_filter.mp hp).2.ne (congrArg eι h)
      split_ifs with hor
      · calc ‖∑ k, embOL T_L φ (matOff p k i i)‖
            ≤ ∑ k, ‖embOL T_L φ (matOff p k i i)‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Module.Free.ChooseBasisIndex ℤ (𝓞 L), C_b * (1 + M_e ^ 2) * δ_off := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [hmatOff_entry hp k i i]
              rcases hor with rfl | rfl
              · simp only [true_and, ↓reduceIte, map_natCast, Complex.norm_natCast]
                have hcb := hcoeff_bound hp k
                nlinarith [sq_nonneg M_e]
              · simp only [hne.symm, false_and, ↓reduceIte, true_and, map_mul, map_natCast,
                  norm_mul, Complex.norm_natCast]
                have hek : ‖embOL T_L φ (e k)‖ ≤ M_e := he_bound k φ
                have hsek : ‖embOL T_L φ (star (e k))‖ ≤ M_e := by
                  simpa [embOL, coe_star_ringOfIntegers, T_L.map_star] using hek
                have hprod : ‖embOL T_L φ (e k)‖ * ‖embOL T_L φ (star (e k))‖ ≤ M_e ^ 2 := by
                  rw [sq]; exact mul_le_mul hek hsek (norm_nonneg _) hMe_pos.le
                have hcb := hcoeff_bound hp k
                have h1 : ((coeff p k).natAbs : ℝ) *
                    (‖embOL T_L φ (e k)‖ * ‖embOL T_L φ (star (e k))‖) ≤
                    (C_b * δ_off) * M_e ^ 2 :=
                  mul_le_mul hcb hprod (by positivity) (by positivity)
                nlinarith [mul_nonneg hCb_pos.le hδ_nn]
          _ = (d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off := by simp [d_L]; ring
      · push Not at hor
        have h0 : ∑ k, embOL T_L φ (matOff p k i i) = 0 := Finset.sum_eq_zero fun k _ ↦ by
          rw [hmatOff_entry hp k i i]
          simp [Ne.symm hor.1, Ne.symm hor.2]
        rw [h0, norm_zero]
    -- Count pairs in `pairs` containing `i`: at most `n`.
    let pairs_i := pairs.filter fun p : ι × ι ↦ p.1 = i ∨ p.2 = i
    have hcard_i : pairs_i.card ≤ n := card_pairs_touching_le eι i
    calc ‖∑ p ∈ pairs, ∑ k, embOL T_L φ (matOff p k i i)‖
        ≤ ∑ p ∈ pairs, ‖∑ k, embOL T_L φ (matOff p k i i)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ pairs, (if p.1 = i ∨ p.2 = i then (d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off else 0) :=
          Finset.sum_le_sum fun p hp ↦ hpair_le p hp
      _ = (pairs_i.card : ℝ) * ((d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off) := by
          simp [pairs_i, Finset.sum_ite]
      _ ≤ (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off := by
          have : (pairs_i.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_i
          have hnn : 0 ≤ (d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off := by positivity
          nlinarith
  -- Step 3: Each diagonal entry `D i i` lies in `𝓞 F` and satisfies `(7/8) μ ≤ emb v (D i i) ≤ (9/8) μ`,
  -- hence belongs to `normMonoid L` by `lemma_cone_and_coset`!
  have hS_herm : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    apply Matrix.ext; intro a b
    dsimp only [Matrix.conjTranspose_apply, matOff, Matrix.smul_apply, Matrix.of_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul, star_mul', star_mul', star_star, star_natCast]
    ring
  have hD_herm : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_sub, hR_herm, hS_herm]
  have h_diag_rank1 (i : ι) :
      ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L),
        ∀ a b, (if a = i ∧ b = i then D i i else 0) = ∑ m, z m a * star (z m b) := by
    have hstar_D : star ((D i i : 𝓞 L) : L) = ((D i i : 𝓞 L) : L) := by
      rw [← coe_star_ringOfIntegers]
      exact congrArg (fun x : 𝓞 L ↦ (x : L)) (congrFun (congrFun hD_herm i) i)
    have hF_mem : ((D i i : 𝓞 L) : L) ∈ maximalRealSubfield L :=
      New.mem_maximalRealSubfield_iff_star_eq.mpr hstar_D
    have hint : IsIntegral ℤ (⟨_, hF_mem⟩ : F) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L)).mp (D i i).isIntegral_coe
    let d_i : 𝓞 F := ⟨⟨_, hF_mem⟩, hint⟩
    have hd_coe : algebraMap (𝓞 F) (𝓞 L) d_i = D i i := RingOfIntegers.coe_injective rfl
    have hd_in_cone : d_i ∈ normMonoid L := by
      refine hcone d_i μ hμ_ge_Λ fun v ↦ ?_
      obtain ⟨φ, hφ⟩ := exists_infinitePlace_over T_L v
      have hemb : embOL T_L φ (D i i) =
          ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) (d_i : F) : ℝ) : ℂ) := by
        rw [← hd_coe, embOL, RingHom.comp_apply,
          ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
          IsScalarTower.algebraMap_apply (𝓞 F) F L, hφ]
      have herr : |InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) (d_i : F) - μ| ≤
          μ / 8 := by
        have hnorm_eq : |InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v) (d_i : F) - μ| =
            ‖embOL T_L φ (D i i) - ((μ : ℝ) : ℂ)‖ := by
          rw [hemb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm_eq]
        have htri : ‖embOL T_L φ (D i i) - ((μ : ℝ) : ℂ)‖ ≤
            ‖embOL T_L φ (R i i) - ((μ : ℝ) : ℂ)‖ + ‖embOL T_L φ (S i i)‖ := by
          have : embOL T_L φ (D i i) - ((μ : ℝ) : ℂ) =
              (embOL T_L φ (R i i) - ((μ : ℝ) : ℂ)) - embOL T_L φ (S i i) := by
            simp [D, map_sub]; ring
          rw [this]
          exact norm_sub_le _ _
        have hRii : ‖embOL T_L φ (R i i) - ((μ : ℝ) : ℂ)‖ ≤ δ_off := by
          simpa using hR_err φ i i
        have hSii := hS_diag_bound φ i
        have htot : ‖embOL T_L φ (D i i) - ((μ : ℝ) : ℂ)‖ ≤
            (1 + (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2)) * δ_off := by
          calc ‖embOL T_L φ (D i i) - ((μ : ℝ) : ℂ)‖
              ≤ δ_off + (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2) * δ_off := by linarith
            _ = (1 + (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2)) * δ_off := by ring
        refine htot.trans ?_
        -- `(1 + n * d_L * C_b * (1 + M_e^2)) * δ_off ≤ (n * K_off) * (max (2ρ) ρ^2 * n * (√lam_max + 1))`
        -- when `n ≥ 1` (and when `n = 0`, `δ_off = 0` so LHS = 0 ≤ μ / 8!).
        by_cases hn0 : n = 0
        · simp [δ_off, hn0]; positivity
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
          have h1 : 1 + (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2) ≤ (n : ℝ) * K_off := by
            dsimp only [K_off]; nlinarith
          have h2 : δ_off ≤ max (2 * ρ_L) (ρ_L ^ 2) * (n : ℝ) * (Real.sqrt lam_max + 1) := by
            dsimp only [δ_off]
            have ha : 2 * ρ_L ≤ max (2 * ρ_L) (ρ_L ^ 2) := le_max_left _ _
            have hb : ρ_L ^ 2 ≤ max (2 * ρ_L) (ρ_L ^ 2) := le_max_right _ _
            have h2a : 2 * (n : ℝ) * ρ_L * Real.sqrt lam_max ≤
                max (2 * ρ_L) (ρ_L ^ 2) * (n : ℝ) * Real.sqrt lam_max := by
              rw [show 2 * (n : ℝ) * ρ_L * Real.sqrt lam_max =
                  (2 * ρ_L) * ((n : ℝ) * Real.sqrt lam_max) by ring,
                show max (2 * ρ_L) (ρ_L ^ 2) * (n : ℝ) * Real.sqrt lam_max =
                  max (2 * ρ_L) (ρ_L ^ 2) * ((n : ℝ) * Real.sqrt lam_max) by ring]
              exact mul_le_mul_of_nonneg_right ha (by positivity)
            have h2b : (n : ℝ) * ρ_L ^ 2 ≤ max (2 * ρ_L) (ρ_L ^ 2) * (n : ℝ) := by
              rw [mul_comm (n : ℝ)]
              exact mul_le_mul_of_nonneg_right hb (by positivity)
            linarith
          have h3 : (1 + (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2)) * δ_off ≤
              (K_off * max (2 * ρ_L) (ρ_L ^ 2)) * ((n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2) := by
            calc (1 + (n : ℝ) * (d_L : ℝ) * C_b * (1 + M_e ^ 2)) * δ_off
                ≤ ((n : ℝ) * K_off) * (max (2 * ρ_L) (ρ_L ^ 2) * (n : ℝ) * (Real.sqrt lam_max + 1)) :=
                  mul_le_mul h1 h2 hδ_nn (by positivity)
              _ = (K_off * max (2 * ρ_L) (ρ_L ^ 2)) *
                    ((n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2) := by ring
          have h4 : 16 * ((K_off * max (2 * ρ_L) (ρ_L ^ 2)) *
              ((n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2)) ≤ lam_min := by
            calc 16 * ((K_off * max (2 * ρ_L) (ρ_L ^ 2)) *
                    ((n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2))
                = (16 * K_off * max (2 * ρ_L) (ρ_L ^ 2)) *
                    ((n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2) := by ring
              _ ≤ C_L * (1 + (n : ℝ) ^ 2 * Real.sqrt lam_max + (n : ℝ) ^ 2) := by
                  refine mul_le_mul hCL_ge_off (by linarith) (by positivity) (by positivity)
              _ ≤ lam_min := hlarge
          dsimp only [μ]
          linarith
      have ⟨hlo, hhi⟩ := abs_le.mp herr
      constructor <;> linarith
    obtain ⟨k, α, hα⟩ := mem_normMonoid_iff_exists_sum.mp hd_in_cone
    refine ⟨k, fun m a ↦ if a = i then α m else 0, fun a b ↦ ?_⟩
    by_cases ha : a = i <;> by_cases hb : b = i
    · simp only [ha, hb, and_self, ↓reduceIte]
      rw [← hd_coe, hα]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  -- Step 4: Assemble `G = Bmat * Bmatᴴ + S + D`.
  have hBB : ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L),
      ∀ a b, (Bmat * Bmatᴴ) a b = ∑ m, z m a * star (z m b) := by
    refine ⟨n, fun m a ↦ Bmat a (eι.symm m), fun a b ↦ ?_⟩
    rw [Matrix.mul_apply]
    exact (Fintype.sum_equiv eι.symm _ _ fun _ ↦ rfl).symm
  have hS_r1 : ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L),
      ∀ a b, S a b = ∑ m, z m a * star (z m b) := by
    refine exists_rankOne_sum_finset pairs (fun p ↦ ∑ k, matOff p k) fun p _ ↦ ?_
    refine exists_rankOne_sum_finset Finset.univ (fun k ↦ matOff p k) fun k _ ↦ ?_
    exact ⟨(coeff p k).natAbs, fun _ ↦ vecOff p k, fun a b ↦ by simp [matOff]⟩
  have hD_r1 : ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L),
      ∀ a b, D a b = ∑ m, z m a * star (z m b) := by
    have hD_sum : D = ∑ i : ι, Matrix.of fun a b ↦ if a = i ∧ b = i then D i i else 0 := by
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [hia.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [hD_off hab, Finset.sum_eq_zero]
        intro i _
        simp only [Matrix.of_apply, ite_eq_right_iff, and_imp]
        intro ha hb; exact absurd (ha.trans hb.symm) hab
    rw [hD_sum]
    exact exists_rankOne_sum_finset Finset.univ _ fun i _ ↦ h_diag_rank1 i
  have hG_eq : G = Bmat * Bmatᴴ + (S + D) := by simp [D, R]
  rw [hG_eq]
  exact exists_rankOne_sum_add hBB (exists_rankOne_sum_add hS_r1 hD_r1)

/-- **Hermitian rank-1 decomposition over `𝓞 L`:**
Given `c₀ ∈ 𝓞 L` with `c₀ + star c₀ = 1` and CM type `T_L`, there exists a constant `C_L > 0`
(depending ONLY on `L`, `T_L`, `c₀`, independent of `ι`) such that for every finite index type `ι`
of cardinality `n`, every Hermitian matrix `G : Matrix ι ι (𝓞 L)` whose `T_L.Φ φ`-eigenvalues all
lie in `[lam_min, lam_max]` with `C_L * (1 + n^2 * √lam_max + n^2) ≤ lam_min`, decomposes as a
finite sum of rank-1 Hermitian matrices over `𝓞 L`:
`G i j = ∑ m, z m i * star (z m j)`. -/
theorem exists_hermitian_sum_rankOne_over_OL (T_L : CMTypeDatum L) {c₀ : 𝓞 L}
    (hc₀ : c₀ + star c₀ = 1) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι (𝓞 L))
        (hG : Gᴴ = G) (lam_min lam_max : ℝ),
        0 ≤ lam_max →
        (∀ (φ : InfinitePlace L) (r : ι),
          lam_min ≤ (isHermitian_map_embOL T_L φ hG).eigenvalues r ∧
          (isHermitian_map_embOL T_L φ hG).eigenvalues r ≤ lam_max) →
        C_L * (1 + (Fintype.card ι : ℝ) ^ 2 * Real.sqrt lam_max + (Fintype.card ι : ℝ) ^ 2) ≤
          lam_min →
        ∃ (K : ℕ) (z : Fin K → ι → 𝓞 L),
          ∀ i j : ι, G i j = ∑ m : Fin K, z m i * star (z m j) :=
  ⟨rankOneConeConst T_L hc₀, rankOneConeConst_pos T_L hc₀,
    exists_hermitian_sum_rankOne_over_OL_spec T_L hc₀⟩

end NormMonoidAndConeCoset

/-! ## Section 3: Local exactness modulo `c_*²` and universal unit-linear-form seeds -/

section LocalExactness

variable {L E : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E] [Algebra L E]

/-- **Split-ideal rank-1 decomposition:**
If `J : Ideal (𝓞 L)` is coprime to its complex conjugate `starIdeal J` (`J ⊔ starIdeal J = ⊤`),
then every Hermitian matrix `A : Matrix ι ι (𝓞 L)` decomposes modulo `J * starIdeal J` as a sum
of `n` rank-1 Hermitian matrices `z j (z j)ᴴ` over `𝓞 L`. -/
theorem exists_split_rankOne_mod_ideal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Ideal (𝓞 L)} (hcop : J ⊔ starIdeal J = ⊤)
    {A : Matrix ι ι (𝓞 L)} (hA : Aᴴ = A) :
    ∃ z : ι → ι → 𝓞 L,
      ∀ i i' : ι, (∑ j : ι, z j i * star (z j i')) - A i i' ∈ J * starIdeal J := by
  have h1 : (1 : 𝓞 L) ∈ J ⊔ starIdeal J := by rw [hcop]; exact Submodule.mem_top
  obtain ⟨a, haJ, e, heS, hae⟩ := Submodule.mem_sup.mp h1
  have he1 : e - 1 ∈ J := by
    have : e - 1 = -a := by linear_combination hae
    rw [this]; exact J.neg_mem haJ
  have hseJ : star e ∈ J := by
    have h := (mem_starIdeal (I := starIdeal J) (x := star e)).mpr (by simpa using heS)
    rwa [starIdeal_starIdeal] at h
  have hse1 : star e - 1 ∈ starIdeal J := by
    have : star e - 1 = star (e - 1) := by simp
    rw [this]
    exact (mem_starIdeal (I := J) (x := star (e - 1))).mpr (by simpa using he1)
  have h_prod1 : e * star e ∈ J * starIdeal J := by
    rw [mul_comm e (star e)]; exact Ideal.mul_mem_mul hseJ heS
  have h_prod2 : e ^ 2 + star e ^ 2 - 1 ∈ J * starIdeal J := by
    have hident : e ^ 2 + star e ^ 2 - 1 =
        (e - 1) * e + star e * (star e - 1) + star e * e - (e - 1) * (star e - 1) := by ring
    rw [hident]
    exact sub_mem (add_mem (add_mem (Ideal.mul_mem_mul he1 heS) (Ideal.mul_mem_mul hseJ hse1))
      (Ideal.mul_mem_mul hseJ heS)) (Ideal.mul_mem_mul he1 hse1)
  refine ⟨fun j i ↦ e * A i j + star e * (if i = j then 1 else 0), fun i i' ↦ ?_⟩
  have hterm (j : ι) :
      (e * A i j + star e * (if i = j then 1 else 0)) *
          star (e * A i' j + star e * (if i' = j then 1 else 0)) =
        (e * star e) * (A i j * star (A i' j) +
          (if i = j then (1 : 𝓞 L) else 0) * (if i' = j then 1 else 0)) +
        e ^ 2 * (A i j * (if i' = j then 1 else 0)) +
        star e ^ 2 * ((if i = j then 1 else 0) * star (A i' j)) := by
    simp only [star_add, star_mul', star_star, apply_ite star, star_one, star_zero]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : ∑ j : ι, A i j * (if i' = j then (1 : 𝓞 L) else 0) = A i i' := by
    simp [mul_ite]
  have hsum2 : ∑ j : ι, (if i = j then (1 : 𝓞 L) else 0) * star (A i' j) = A i i' := by
    have hsym : star (A i' i) = A i i' := congrFun (congrFun hA i) i'
    simp [ite_mul, hsym]
  rw [hsum1, hsum2]
  have hcomb : (e * star e) *
        (∑ j : ι, (A i j * star (A i' j) +
          (if i = j then (1 : 𝓞 L) else 0) * (if i' = j then 1 else 0))) +
      e ^ 2 * A i i' + star e ^ 2 * A i i' - A i i' =
      (e * star e) * (∑ j : ι, (A i j * star (A i' j) +
          (if i = j then (1 : 𝓞 L) else 0) * (if i' = j then 1 else 0))) +
      (e ^ 2 + star e ^ 2 - 1) * A i i' := by ring
  rw [hcomb]
  exact add_mem (Ideal.mul_mem_right _ _ h_prod1) (Ideal.mul_mem_right _ _ h_prod2)

/-- Helper: `starIdeal` respects powers of ideals. -/
lemma starIdeal_pow (I : Ideal (𝓞 L)) (k : ℕ) : starIdeal (I ^ k) = (starIdeal I) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ, starIdeal_mul, ih]

/-- **Split-ideal rank-1 decomposition modulo `c²`:**
If `Ideal.span {c} = I * starIdeal I` with `I ⊔ starIdeal I = ⊤`, then every Hermitian matrix
`A : Matrix ι ι (𝓞 L)` is congruent modulo `c²` to a sum of `n` rank-1 Hermitian matrices over
`𝓞 L`. -/
theorem exists_split_rankOne_mod_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Ideal (𝓞 L)} (hcop : I ⊔ starIdeal I = ⊤) {c : 𝓞 L}
    (hc : Ideal.span {c} = I * starIdeal I) {A : Matrix ι ι (𝓞 L)} (hA : Aᴴ = A) :
    ∃ z : ι → ι → 𝓞 L,
      ∀ i i' : ι, c ^ 2 ∣ (∑ j : ι, z j i * star (z j i')) - A i i' := by
  have hcop2 : I ^ 2 ⊔ starIdeal (I ^ 2) = ⊤ := by
    rw [starIdeal_pow]
    have h1 : IsCoprime I (starIdeal I) := Ideal.isCoprime_iff_sup_eq.mpr hcop
    exact Ideal.isCoprime_iff_sup_eq.mp (h1.pow (m := 2) (n := 2))
  obtain ⟨z, hz⟩ := exists_split_rankOne_mod_ideal hcop2 hA
  refine ⟨z, fun i i' ↦ ?_⟩
  have hmem := hz i i'
  have hprod : I ^ 2 * starIdeal (I ^ 2) = Ideal.span {c ^ 2} := by
    rw [starIdeal_pow, ← mul_pow, ← hc, Ideal.span_singleton_pow]
  rw [hprod, Ideal.mem_span_singleton] at hmem
  exact hmem

omit [NumberField L] [IsCMField L] [Field E] [NumberField E] [IsCMField E] [Algebra L E] in
/-- For every odd prime `p` and exponent `m`, `-1` is a sum of two squares modulo `p ^ m`. -/
lemma exists_neg_one_sq_add_sq_zmod {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (m : ℕ) :
    ∃ a b : ℤ, ((p : ℤ) ^ m) ∣ a ^ 2 + b ^ 2 + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hex_one : ∃ a b : ℤ, (p : ℤ) ∣ a ^ 2 + b ^ 2 + 1 := by
    let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
    let T : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p ↦ -1 - y ^ 2)
    have h0S : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
    have hfib_sum :
        p = ∑ z ∈ S, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z).card := by
      have hc := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S)
        (f := fun x : ZMod p ↦ x ^ 2) fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
      simpa [ZMod.card] using hc
    have hfib0 : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = 0).card = 1 := by
      have hset : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = 0) = {0} := by
        ext x; simp
      rw [hset, Finset.card_singleton]
    have hfib_le (z : ZMod p) : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z).card ≤ 2 := by
      by_cases hne : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀_eq : x₀ ^ 2 = z := (Finset.mem_filter.mp hx₀).2
        have hsub : (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z) ⊆ ({x₀, -x₀} : Finset (ZMod p)) := by
          intro x hx
          have hx_eq : (x - x₀) * (x + x₀) = 0 := by
            linear_combination (Finset.mem_filter.mp hx).2 - hx₀_eq
          rcases mul_eq_zero.mp hx_eq with h | h
          · simp [sub_eq_zero.mp h]
          · simp [add_eq_zero_iff_eq_neg.mp h]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le 2
    have h_card_S : p < 2 * S.card := by
      have hsplit := hfib_sum
      rw [← Finset.add_sum_erase S _ h0S, hfib0] at hsplit
      have hle_sum : ∑ z ∈ S.erase 0, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z).card ≤
          2 * (S.erase 0).card := by
        calc ∑ z ∈ S.erase 0, (Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = z).card
            ≤ ∑ _z ∈ S.erase 0, 2 := Finset.sum_le_sum fun z _ ↦ hfib_le z
          _ = 2 * (S.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0S⟩
      have herase : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0S
      omega
    have hT_eq : T = S.image (fun z : ZMod p ↦ -1 - z) := by
      ext z; simp [T, S, eq_comm]
    have hT_inj : Function.Injective (fun z : ZMod p ↦ -1 - z) := fun a b h ↦ by
      linear_combination -h
    have hT_card : T.card = S.card := by rw [hT_eq, Finset.card_image_of_injective S hT_inj]
    have hnot_disj : ¬ Disjoint S T := by
      intro hdisj
      have hle : (S ∪ T).card ≤ p := by
        simpa [ZMod.card] using Finset.card_le_univ (S ∪ T)
      rw [Finset.card_union_of_disjoint hdisj, hT_card] at hle
      omega
    obtain ⟨z, hzS, hzT⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hzS
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hzT
    refine ⟨(x.val : ℤ), (y.val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
    simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
    linear_combination -hy
  have hensel (k : ℕ) {x y : ℤ} (hpow : (p : ℤ) ^ (k + 1) ∣ x ^ 2 + y ^ 2 + 1)
      (hx_ndvd : ¬ (p : ℤ) ∣ x) :
      ∃ x' : ℤ, (p : ℤ) ^ (k + 2) ∣ x' ^ 2 + y ^ 2 + 1 := by
    have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun h ↦
      hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h))
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
    have h2x_ndvd : ¬ (p : ℤ) ∣ 2 * x := fun h ↦ (hpZ.dvd_or_dvd h).elim h2_ndvd hx_ndvd
    have hcop : IsCoprime (2 * x) (p : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
      ((hp.coprime_iff_not_dvd.mpr fun h ↦ h2x_ndvd (Int.natCast_dvd.mpr h)).symm)
    obtain ⟨t, r, htr⟩ := hcop
    obtain ⟨c, hc⟩ := hpow
    refine ⟨x - (p : ℤ) ^ (k + 1) * (c * t), ⟨c * r + (p : ℤ) ^ k * (c * t) ^ 2, ?_⟩⟩
    have hid : (x - (p : ℤ) ^ (k + 1) * (c * t)) ^ 2 + y ^ 2 + 1 =
        (x ^ 2 + y ^ 2 + 1) - (p : ℤ) ^ (k + 1) * c * (2 * x * t) +
          (p : ℤ) ^ (2 * (k + 1)) * (c * t) ^ 2 := by ring
    rw [hid, hc]
    have htr' : 1 - 2 * x * t = (p : ℤ) * r := by linarith [htr]
    calc (p : ℤ) ^ (k + 1) * c - (p : ℤ) ^ (k + 1) * c * (2 * x * t) +
          (p : ℤ) ^ (2 * (k + 1)) * (c * t) ^ 2
        = (p : ℤ) ^ (k + 1) * c * (1 - 2 * x * t) + (p : ℤ) ^ (2 * (k + 1)) * (c * t) ^ 2 := by ring
      _ = (p : ℤ) ^ (k + 1) * c * ((p : ℤ) * r) + (p : ℤ) ^ (2 * (k + 1)) * (c * t) ^ 2 := by
          rw [htr']
      _ = (p : ℤ) ^ (k + 2) * (c * r + (p : ℤ) ^ k * (c * t) ^ 2) := by
          rw [show k + 2 = k + 1 + 1 by ring, show 2 * (k + 1) = (k + 1 + 1) + k by ring,
            pow_add, pow_add]
          ring
  cases m with
  | zero => exact ⟨0, 0, by norm_num⟩
  | succ k =>
    induction k with
    | zero => simpa using hex_one
    | succ k ih =>
      obtain ⟨a, b, hab⟩ := ih
      by_cases ha : (p : ℤ) ∣ a
      · have hb : ¬ (p : ℤ) ∣ b := by
          intro hb
          have hp_dvd : (p : ℤ) ∣ a ^ 2 + b ^ 2 + 1 :=
            dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hab
          have hp_ab : (p : ℤ) ∣ a ^ 2 + b ^ 2 := dvd_add (dvd_pow ha two_ne_zero) (dvd_pow hb two_ne_zero)
          have hp1 : (p : ℤ) ∣ 1 := by
            have := dvd_sub hp_dvd hp_ab
            simpa using this
          exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
        obtain ⟨b', hb'⟩ := hensel k (by simpa only [add_comm (a ^ 2)] using hab) hb
        exact ⟨a, b', by simpa only [add_comm (b' ^ 2)] using hb'⟩
      · obtain ⟨a', ha'⟩ := hensel k hab ha
        exact ⟨a', b, ha'⟩

omit [Field E] [NumberField E] [IsCMField E] [Algebra L E] in
/-- **Self-conjugate local `5n` rank-1 decomposition:**
for a self-conjugate prime `𝔓` of `𝓞 L` (`starIdeal 𝔓 = 𝔓`) lying above an odd prime `p`,
every Hermitian `n × n` matrix `A` over `𝓞 L` is congruent modulo `𝔓 ^ m` to a sum of at most
`5 * n` rank-1 Hermitian matrices over `𝓞 L`. -/
theorem exists_hermitian_sum_rankOne_mod_selfPrimePow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (𝔓 : New.FinPlace L) (hself : starIdeal 𝔓.asIdeal = 𝔓.asIdeal)
    {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hp_mem : (p : 𝓞 L) ∈ 𝔓.asIdeal)
    (m : ℕ) {A : Matrix ι ι (𝓞 L)} (hA : Aᴴ = A) :
    ∃ z : Fin (5 * Fintype.card ι) → ι → 𝓞 L,
      ∀ i i' : ι, (∑ k : Fin (5 * Fintype.card ι), z k i * star (z k i')) - A i i' ∈
        𝔓.asIdeal ^ m := by
  classical
  cases m with
  | zero =>
    exact ⟨0, fun i i' ↦ by simp⟩
  | succ m =>
    let n : ℕ := Fintype.card ι
    let eι : ι ≃ Fin n := Fintype.equivFin ι
    let I_m : Ideal (𝓞 L) := 𝔓.asIdeal ^ (m + 1)
    let mk := Ideal.Quotient.mk I_m
    let Q := 𝓞 L ⧸ I_m
    have hI_star : starIdeal I_m = I_m := by dsimp only [I_m]; rw [starIdeal_pow, hself]
    let starHom : 𝓞 L →+* 𝓞 L :=
      { toFun := star
        map_one' := star_one _
        map_mul' := fun a b ↦ by rw [star_mul', mul_comm]
        map_zero' := star_zero _
        map_add' := star_add }
    let starQ : Q →+* Q :=
      Ideal.Quotient.lift I_m (mk.comp starHom) fun a ha ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        have hmem : a ∈ starIdeal I_m := hI_star.symm ▸ ha
        exact (mem_starIdeal (I := I_m) (x := a)).mp hmem
    have hstarQ_mk (x : 𝓞 L) : starQ (mk x) = mk (star x) := rfl
    have hstarQ_starQ (q : Q) : starQ (starQ q) = q := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hstarQ_mk, hstarQ_mk, star_star]
    have hstarQ_int (z : ℤ) : starQ (z : Q) = (z : Q) := map_intCast starQ z
    have hmk_isUnit {x : 𝓞 L} (hx : x ∉ 𝔓.asIdeal) : IsUnit (mk x) := by
      have hsup : Ideal.span {x} ⊔ 𝔓.asIdeal = ⊤ := by
        by_contra hnt
        have hle : Ideal.span {x} ≤ 𝔓.asIdeal :=
          le_sup_left.trans_eq (𝔓.isMaximal.eq_of_le hnt le_sup_right).symm
        exact hx (hle (Ideal.subset_span (Set.mem_singleton x)))
      have hcop : IsCoprime (Ideal.span {x}) I_m :=
        (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow_right
      have h1 : (1 : 𝓞 L) ∈ Ideal.span {x} ⊔ I_m := by
        rw [Ideal.isCoprime_iff_sup_eq.mp hcop]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine isUnit_iff_exists_inv.mpr ⟨mk q, ?_⟩
      rw [← map_mul, ← map_one mk, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hdiff : x * q - 1 = -b := by linear_combination hab
      rw [hdiff]
      exact I_m.neg_mem hb
    have h2_notMem : (2 : 𝓞 L) ∉ 𝔓.asIdeal := by
      intro h2
      obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr
        ((hp.coprime_iff_not_dvd.mpr fun h ↦
          hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).symm)
      have h1 : (1 : 𝓞 L) = (u : 𝓞 L) * (2 : 𝓞 L) + (v : 𝓞 L) * (p : 𝓞 L) := by
        have := congrArg (algebraMap ℤ (𝓞 L)) huv
        simpa using this.symm
      exact 𝔓.isMaximal.ne_top ((Ideal.eq_top_iff_one 𝔓.asIdeal).mpr (h1 ▸
        add_mem (Ideal.mul_mem_left _ _ h2) (Ideal.mul_mem_left _ _ hp_mem)))
    obtain ⟨u2, hu2⟩ := hmk_isUnit h2_notMem
    let two_inv : Q := (u2⁻¹ : Qˣ).val
    have htwo_inv : (2 : Q) * two_inv = 1 := by
      have : (2 : Q) = mk 2 := rfl
      rw [this, ← hu2]
      exact u2.mul_inv
    have htwo_inv_star : starQ two_inv = two_inv := by
      calc starQ two_inv = starQ two_inv * ((2 : Q) * two_inv) := by rw [htwo_inv, mul_one]
        _ = (starQ two_inv * starQ (2 : Q)) * two_inv := by
            rw [show starQ (2 : Q) = (2 : Q) from map_ofNat starQ 2]; ring
        _ = starQ (two_inv * (2 : Q)) * two_inv := by rw [map_mul]
        _ = two_inv := by rw [mul_comm two_inv 2, htwo_inv, map_one, one_mul]
    obtain ⟨a_sq, b_sq, h_sq⟩ := exists_neg_one_sq_add_sq_zmod hp hp_odd (m + 1)
    have h_sq_Q : (a_sq : Q) ^ 2 + (b_sq : Q) ^ 2 = -1 := by
      obtain ⟨c, hc⟩ := h_sq
      have hpm : ((p : ℤ) ^ (m + 1) : 𝓞 L) ∈ I_m := by
        rw [show ((p : ℤ) ^ (m + 1) : 𝓞 L) = (p : 𝓞 L) ^ (m + 1) by push_cast; rfl]
        exact Ideal.pow_mem_pow hp_mem _
      have h0 : mk ((a_sq : 𝓞 L) ^ 2 + (b_sq : 𝓞 L) ^ 2 + 1) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have heq : (a_sq : 𝓞 L) ^ 2 + (b_sq : 𝓞 L) ^ 2 + 1 = ((p : ℤ) ^ (m + 1) : 𝓞 L) * (c : 𝓞 L) := by
          exact_mod_cast hc
        rw [heq]
        exact Ideal.mul_mem_right _ I_m hpm
      simp only [map_add, map_pow, map_intCast, map_one] at h0
      linear_combination h0
    have hind : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) Q),
        (∀ i j, starQ (M j i) = M i j) →
        ∃ w : Fin (5 * k) → Fin k → Q,
          ∀ i j, M i j = ∑ t : Fin (5 * k), w t i * starQ (w t j) := by
      intro k
      induction k with
      | zero =>
        intro M _
        exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
      | succ k ih =>
        intro M hM
        let a₀ : Q := M 0 0
        have ha₀_star : starQ a₀ = a₀ := hM 0 0
        obtain ⟨x₀, hx₀_mk⟩ := Ideal.Quotient.mk_surjective a₀
        let c₀ : Q := if x₀ ∈ 𝔓.asIdeal then 1 else 0
        let a' : Q := a₀ + c₀
        have hc₀_star : starQ c₀ = c₀ := by dsimp only [c₀]; split_ifs <;> simp
        have ha'_star : starQ a' = a' := by dsimp only [a']; rw [map_add, ha₀_star, hc₀_star]
        have ha'_unit : IsUnit a' := by
          have hmk_x₀ : mk x₀ = a₀ := hx₀_mk
          by_cases hx₀ : x₀ ∈ 𝔓.asIdeal
          · have hx₀1 : x₀ + 1 ∉ 𝔓.asIdeal := fun h1 ↦
              𝔓.isMaximal.ne_top ((Ideal.eq_top_iff_one 𝔓.asIdeal).mpr (by simpa using sub_mem h1 hx₀))
            have ha'_eq : a' = mk (x₀ + 1) := by
              dsimp only [a', c₀]; split_ifs; rw [map_add, map_one, hmk_x₀]
            rw [ha'_eq]
            exact hmk_isUnit hx₀1
          · have ha'_eq : a' = mk x₀ := by
              dsimp only [a', c₀]; split_ifs; rw [add_zero, hmk_x₀]
            rw [ha'_eq]
            exact hmk_isUnit hx₀
        obtain ⟨u, hu⟩ := ha'_unit
        let u_inv : Q := (u⁻¹ : Qˣ).val
        have hu_inv : u_inv * a' = 1 := by
          rw [← hu]
          exact u.inv_mul
        have hu_inv_star : starQ u_inv = u_inv := by
          calc starQ u_inv = starQ u_inv * (u_inv * a') := by rw [hu_inv, mul_one]
            _ = starQ (u_inv * a') * u_inv := by rw [map_mul, ha'_star]; ring
            _ = u_inv := by rw [hu_inv, map_one, one_mul]
        let v : Fin (k + 1) → Q := Fin.cons a' fun i ↦ M i.succ 0
        let B : Matrix (Fin k) (Fin k) Q := Matrix.of fun i j ↦
          M i.succ j.succ - u_inv * (M i.succ 0 * starQ (M j.succ 0))
        have hB : ∀ i j, starQ (B j i) = B i j := fun i j ↦ by
          dsimp only [B]
          rw [Matrix.of_apply, Matrix.of_apply, map_sub, map_mul, hu_inv_star, map_mul, hstarQ_starQ,
            hM i.succ j.succ]
          ring
        obtain ⟨w_sub, hw_sub⟩ := ih B hB
        let x₁ : Q := (u_inv + 1) * two_inv
        let x₂ : Q := (u_inv - 1) * two_inv
        have hx₁_star : starQ x₁ = x₁ := by
          simp [x₁, hu_inv_star, htwo_inv_star]
        have hx₂_star : starQ x₂ = x₂ := by
          simp [x₂, hu_inv_star, htwo_inv_star]
        have hu_decomp : x₁ ^ 2 + ((a_sq : Q) ^ 2 + (b_sq : Q) ^ 2) * x₂ ^ 2 = u_inv := by
          rw [h_sq_Q]
          calc x₁ ^ 2 + (-1) * x₂ ^ 2 = ((u_inv + 1) ^ 2 - (u_inv - 1) ^ 2) * two_inv ^ 2 := by
                dsimp only [x₁, x₂]; ring
            _ = u_inv * ((2 : Q) * two_inv) ^ 2 := by ring
            _ = u_inv := by rw [htwo_inv, one_pow, mul_one]
        let d₁ : Q := if x₀ ∈ 𝔓.asIdeal then (a_sq : Q) else 0
        let d₂ : Q := if x₀ ∈ 𝔓.asIdeal then (b_sq : Q) else 0
        have hd₁_star : starQ d₁ = d₁ := by dsimp only [d₁]; split_ifs <;> simp [hstarQ_int]
        have hd₂_star : starQ d₂ = d₂ := by dsimp only [d₂]; split_ifs <;> simp [hstarQ_int]
        have hd_sq : d₁ ^ 2 + d₂ ^ 2 = -c₀ := by
          dsimp only [d₁, d₂, c₀]
          split_ifs
          · exact h_sq_Q
          · ring
        let e₀ : Fin (k + 1) → Q := Fin.cons 1 fun _ ↦ 0
        let fiveVec : Fin 5 → Fin (k + 1) → Q := fun t i ↦
          match t with
          | ⟨0, _⟩ => x₁ * v i
          | ⟨1, _⟩ => (a_sq : Q) * x₂ * v i
          | ⟨2, _⟩ => (b_sq : Q) * x₂ * v i
          | ⟨3, _⟩ => d₁ * e₀ i
          | ⟨4, _⟩ => d₂ * e₀ i
        let subVec : Fin (5 * k) → Fin (k + 1) → Q := fun t ↦ Fin.cons 0 (w_sub t)
        let e5 : Fin (5 * (k + 1)) ≃ Fin (5 * k + 5) := finCongr (Nat.mul_succ 5 k)
        let outVec : Fin (5 * (k + 1)) → Fin (k + 1) → Q := fun t ↦ Fin.append subVec fiveVec (e5 t)
        refine ⟨outVec, fun i j ↦ ?_⟩
        rw [Fintype.sum_equiv e5 (fun t ↦ outVec t i * starQ (outVec t j))
          (fun t ↦ Fin.append subVec fiveVec t i * starQ (Fin.append subVec fiveVec t j)) (fun _ ↦ rfl),
          Fin.sum_univ_add]
        have h_sub_sum :
            ∑ t : Fin (5 * k), (Fin.append subVec fiveVec (Fin.castAdd 5 t) i) *
                starQ (Fin.append subVec fiveVec (Fin.castAdd 5 t) j) =
              ∑ t : Fin (5 * k), subVec t i * starQ (subVec t j) :=
          Finset.sum_congr rfl fun t _ ↦ by simp [Fin.append_left]
        have h_five_sum :
            ∑ t : Fin 5, (Fin.append subVec fiveVec (Fin.natAdd (5 * k) t) i) *
                starQ (Fin.append subVec fiveVec (Fin.natAdd (5 * k) t) j) =
              u_inv * (v i * starQ (v j)) - c₀ * (e₀ i * starQ (e₀ j)) := by
          have h5eq :
              ∑ t : Fin 5, (Fin.append subVec fiveVec (Fin.natAdd (5 * k) t) i) *
                  starQ (Fin.append subVec fiveVec (Fin.natAdd (5 * k) t) j) =
                ∑ t : Fin 5, fiveVec t i * starQ (fiveVec t j) :=
            Finset.sum_congr rfl fun t _ ↦ by simp [Fin.append_right]
          rw [h5eq, Fin.sum_univ_five]
          dsimp only [fiveVec]
          simp only [map_mul, hstarQ_int, hx₁_star, hx₂_star, hd₁_star, hd₂_star]
          have hsum_coef :
              x₁ * v i * (x₁ * starQ (v j)) +
                (a_sq : Q) * x₂ * v i * ((a_sq : Q) * x₂ * starQ (v j)) +
                (b_sq : Q) * x₂ * v i * ((b_sq : Q) * x₂ * starQ (v j)) +
                d₁ * e₀ i * (d₁ * starQ (e₀ j)) +
                d₂ * e₀ i * (d₂ * starQ (e₀ j)) =
              (x₁ ^ 2 + ((a_sq : Q) ^ 2 + (b_sq : Q) ^ 2) * x₂ ^ 2) * (v i * starQ (v j)) +
                (d₁ ^ 2 + d₂ ^ 2) * (e₀ i * starQ (e₀ j)) := by ring
          rw [hsum_coef, hu_decomp, hd_sq]
          ring
        rw [h_sub_sum, h_five_sum]
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · have hsub0 : ∑ t : Fin (5 * k), subVec t 0 * starQ (subVec t 0) = 0 := by
            simp [subVec]
          rw [hsub0, zero_add]
          simp only [v, e₀, Fin.cons_zero, ha'_star, map_one, mul_one]
          calc M 0 0 = a' - c₀ := by dsimp only [a', a₀]; ring
            _ = (u_inv * a') * a' - c₀ := by rw [hu_inv, one_mul]
            _ = u_inv * (a' * a') - c₀ := by ring
        · have hsub0 : ∑ t : Fin (5 * k), subVec t 0 * starQ (subVec t j'.succ) = 0 := by
            simp [subVec]
          rw [hsub0, zero_add]
          simp only [v, e₀, Fin.cons_zero, Fin.cons_succ, map_zero, mul_zero, sub_zero]
          calc M 0 j'.succ = starQ (M j'.succ 0) := (hM 0 j'.succ).symm
            _ = (u_inv * a') * starQ (M j'.succ 0) := by rw [hu_inv, one_mul]
            _ = u_inv * (a' * starQ (M j'.succ 0)) := by ring
        · have hsub0 : ∑ t : Fin (5 * k), subVec t i'.succ * starQ (subVec t 0) = 0 := by
            simp [subVec]
          rw [hsub0, zero_add]
          simp only [v, e₀, Fin.cons_zero, Fin.cons_succ, ha'_star, map_one, zero_mul, mul_zero,
            sub_zero]
          calc M i'.succ 0 = (u_inv * a') * M i'.succ 0 := by rw [hu_inv, one_mul]
            _ = u_inv * (M i'.succ 0 * a') := by ring
        · have hsubB : ∑ t : Fin (5 * k), subVec t i'.succ * starQ (subVec t j'.succ) = B i' j' := by
            simp only [subVec, Fin.cons_succ]
            exact (hw_sub i' j').symm
          rw [hsubB]
          simp only [B, Matrix.of_apply, v, e₀, Fin.cons_succ, map_zero, zero_mul]
          ring
    let MQ : Matrix (Fin n) (Fin n) Q := Matrix.of fun i j ↦ mk (A (eι.symm i) (eι.symm j))
    have hMQ : ∀ i j, starQ (MQ j i) = MQ i j := fun i j ↦ by
      simp only [MQ, Matrix.of_apply, hstarQ_mk]
      exact congrArg mk (congrFun (congrFun hA (eι.symm i)) (eι.symm j))
    obtain ⟨wQ, hwQ⟩ := hind n MQ hMQ
    choose z hz using fun (t : Fin (5 * n)) (i : ι) ↦ Ideal.Quotient.mk_surjective (wQ t (eι i))
    refine ⟨z, fun i i' ↦ ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
    have hsum : ∑ k : Fin (5 * n), mk (z k i * star (z k i')) = mk (A i i') := by
      have hterm (k : Fin (5 * n)) :
          mk (z k i * star (z k i')) = wQ k (eι i) * starQ (wQ k (eι i')) := by
        rw [map_mul, hz k i, ← hstarQ_mk, hz k i']
      simp_rw [hterm, ← hwQ (eι i) (eι i')]
      simp [MQ]
    change ∑ k : Fin (5 * n), mk (z k i * star (z k i')) - mk (A i i') = 0
    rw [hsum, sub_self]

/-- Canonical finite set of prime ideals of `𝓞 L` dividing an integer `D : ℕ`. -/
def oddPrimeIdealsFinset (L : Type) [Field L] [NumberField L] [IsCMField L] (D : ℕ) :
    Finset (Ideal (𝓞 L)) :=
  open Classical in
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(D : 𝓞 L)})).toFinset

/-- Constant multiplier `5 * |{𝔓 ∣ D_bad}| + 1` in `K_loc = mixedRankOneFactor L D_bad * n`
for mixed `(D_bad * c_split)^2` local rank-1 decompositions (`Odd D_bad`). -/
def mixedRankOneFactor (L : Type) [Field L] [NumberField L] [IsCMField L] (D_bad : ℕ) : ℕ :=
  5 * (oddPrimeIdealsFinset L D_bad).card + 1

omit [Field E] [NumberField E] [IsCMField E] [Algebra L E] in
lemma mixedRankOneFactor_pos (D_bad : ℕ) : 0 < mixedRankOneFactor L D_bad :=
  Nat.succ_pos _

omit [NumberField L] [IsCMField L] [Field E] [NumberField E] [IsCMField E] [Algebra L E] in
private lemma exists_prime_nat_dvd_and_mem_ideal (P : Ideal (𝓞 L)) (hP : P.IsPrime) (hP_top : P ≠ ⊤) :
    ∀ n : ℕ, n ≠ 0 → (n : 𝓞 L) ∈ P → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p : 𝓞 L) ∈ P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hmem
    by_cases hn1 : n = 1
    · subst hn1
      exfalso
      exact hP_top ((Ideal.eq_top_iff_one P).mpr (by simpa using hmem))
    · let p := n.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨k, hk⟩ := hp_dvd
      have hk0 : k ≠ 0 := fun h0 ↦ hn0 (by rw [hk, h0, mul_zero])
      have hk_lt : k < n := by
        calc k = 1 * k := (one_mul k).symm
          _ < p * k := Nat.mul_lt_mul_of_pos_right hp_prime.one_lt (Nat.pos_of_ne_zero hk0)
          _ = n := hk.symm
      have hmul_mem : (p : 𝓞 L) * (k : 𝓞 L) ∈ P := by
        simpa [hk, Nat.cast_mul] using hmem
      rcases hP.mem_or_mem hmul_mem with hp_mem | hk_mem
      · exact ⟨p, hp_prime, ⟨k, hk⟩, hp_mem⟩
      · obtain ⟨q, hq_prime, hq_dvd, hq_mem⟩ := ih k hk_lt hk0 hk_mem
        exact ⟨q, hq_prime, hq_dvd.trans ⟨p, by rw [hk, mul_comm]⟩, hq_mem⟩

omit [Field E] [NumberField E] [IsCMField E] [Algebra L E] in
/-- **Rank-1 decomposition modulo `(D_bad : 𝓞 L) ^ 2` in `O_D(n)` terms (`Odd D_bad`):**
uses `5n` terms at self-conjugate primes and `n` terms at split conjugate pairs over odd primes
`p ∣ D_bad`, combined by CRT (`≤ (5 * |oddPrimeIdealsFinset L D_bad|) * n` terms total). -/
theorem exists_rankOne_mod_oddNat_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D_bad : ℕ} (hodd : Odd D_bad) {A : Matrix ι ι (𝓞 L)} (hA : Aᴴ = A) :
    ∃ z : Fin (5 * (oddPrimeIdealsFinset L D_bad).card * Fintype.card ι) → ι → 𝓞 L,
      ∀ i i' : ι,
        (D_bad : 𝓞 L) ^ 2 ∣
          (∑ k : Fin (5 * (oddPrimeIdealsFinset L D_bad).card * Fintype.card ι),
              z k i * star (z k i')) - A i i' := by
  classical
  have hD0 : D_bad ≠ 0 := by rintro rfl; simp at hodd
  have hD_cast_ne : (D_bad : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr hD0
  have hspan_nz : (Ideal.span {(D_bad : 𝓞 L)} : Ideal (𝓞 L)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hD_cast_ne
  let fac : Finset (Ideal (𝓞 L)) := oddPrimeIdealsFinset L D_bad
  have hfac_mem_iff {Q : Ideal (𝓞 L)} :
      Q ∈ fac ↔ Q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(D_bad : 𝓞 L)}) := by
    dsimp only [fac, oddPrimeIdealsFinset]
    exact Multiset.mem_toFinset
  have hfac_prime (P : Ideal (𝓞 L)) (hP : P ∈ fac) : P.IsPrime ∧ P ≠ ⊥ := by
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P (hfac_mem_iff.mp hP)
    exact ⟨Ideal.isPrime_of_prime hp, fun hbot ↦ hp.ne_zero (by rw [Ideal.zero_eq_bot]; exact hbot)⟩
  let S_D : Finset (New.FinPlace L) :=
    fac.attach.image fun P ↦ ⟨P.1, (hfac_prime P.1 P.2).1, (hfac_prime P.1 P.2).2⟩
  have hSD_card : S_D.card ≤ fac.card := by
    calc S_D.card ≤ fac.attach.card := Finset.card_image_le
      _ = fac.card := Finset.card_attach
  have hSD_iff (𝔓 : New.FinPlace L) : 𝔓 ∈ S_D ↔ (D_bad : 𝓞 L) ∈ 𝔓.asIdeal := by
    constructor
    · intro hmem
      simp only [S_D, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨P, hP, hPeq⟩ := hmem
      have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (hfac_mem_iff.mp hP)
      have hP_eq : 𝔓.asIdeal = P := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hPeq.symm
      exact hP_eq ▸ Ideal.dvd_span_singleton.mp hdvd
    · intro hmem
      have hdvd : 𝔓.asIdeal ∣ Ideal.span {(D_bad : 𝓞 L)} := Ideal.dvd_span_singleton.mpr hmem
      obtain ⟨Q, hQ_mem, hQ_ass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hspan_nz 𝔓.prime.irreducible hdvd
      have hQw : Q = 𝔓.asIdeal := associated_iff_eq.mp hQ_ass.symm
      simp only [S_D, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨Q, hfac_mem_iff.mpr hQ_mem, IsDedekindDomain.HeightOneSpectrum.ext hQw⟩
  have hstarIdeal_isPrime (I : Ideal (𝓞 L)) (hI : I.IsPrime) : (starIdeal I).IsPrime := by
    constructor
    · intro htop
      apply hI.ne_top
      rw [Ideal.eq_top_iff_one] at htop ⊢
      simpa [mem_starIdeal] using htop
    · intro a b hab
      rw [mem_starIdeal, star_mul'] at hab
      rcases hI.mem_or_mem hab with ha | hb
      · exact Or.inl (mem_starIdeal.mpr ha)
      · exact Or.inr (mem_starIdeal.mpr hb)
  let starPlace (𝔓 : New.FinPlace L) : New.FinPlace L :=
    ⟨starIdeal 𝔓.asIdeal, hstarIdeal_isPrime 𝔓.asIdeal 𝔓.isPrime, fun hbot ↦ 𝔓.ne_bot (by
      rw [← starIdeal_starIdeal 𝔓.asIdeal, hbot]; ext x; simp)⟩
  have hstar_invol (𝔓 : New.FinPlace L) : starPlace (starPlace 𝔓) = 𝔓 :=
    IsDedekindDomain.HeightOneSpectrum.ext (starIdeal_starIdeal 𝔓.asIdeal)
  have hstar_mem_SD {𝔓 : New.FinPlace L} (h𝔓 : 𝔓 ∈ S_D) : starPlace 𝔓 ∈ S_D := by
    rw [hSD_iff] at h𝔓 ⊢
    change (D_bad : 𝓞 L) ∈ starIdeal 𝔓.asIdeal
    rw [mem_starIdeal, star_natCast]
    exact h𝔓
  let eS : S_D ≃ Fin S_D.card := Fintype.equivFinOfCardEq (Fintype.card_coe S_D)
  let isRep (𝔓 : S_D) : Prop := eS 𝔓 ≤ eS ⟨starPlace 𝔓.1, hstar_mem_SD 𝔓.2⟩
  let S_rep : Finset S_D := Finset.univ.filter isRep
  let m_exp (𝔓 : New.FinPlace L) : ℕ :=
    2 * multiplicity 𝔓.asIdeal (Ideal.span {(D_bad : 𝓞 L)})
  let J (𝔓 : S_D) : Ideal (𝓞 L) :=
    if starPlace 𝔓.1 = 𝔓.1 then 𝔓.1.asIdeal ^ m_exp 𝔓.1
    else 𝔓.1.asIdeal ^ m_exp 𝔓.1 * starIdeal (𝔓.1.asIdeal ^ m_exp 𝔓.1)
  have hJ_ne_bot (𝔓 : S_D) : J 𝔓 ≠ ⊥ := by
    dsimp only [J]
    split_ifs
    · exact pow_ne_zero _ 𝔓.1.ne_bot
    · have h1 : 𝔓.1.asIdeal ^ m_exp 𝔓.1 ≠ ⊥ := pow_ne_zero _ 𝔓.1.ne_bot
      have h2 : starIdeal (𝔓.1.asIdeal ^ m_exp 𝔓.1) ≠ ⊥ := fun hbot ↦ h1 (by
        rw [← starIdeal_starIdeal (𝔓.1.asIdeal ^ m_exp 𝔓.1), hbot]; ext x; simp)
      exact mul_ne_zero h1 h2
  have hJ_star (𝔓 : S_D) : starIdeal (J 𝔓) = J 𝔓 := by
    dsimp only [J]
    split_ifs with hs
    · have hs' : starIdeal 𝔓.1.asIdeal = 𝔓.1.asIdeal :=
        congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hs
      rw [starIdeal_pow, hs']
    · rw [starIdeal_mul, starIdeal_starIdeal, mul_comm]
  have hcop_places {w₁ w₂ : New.FinPlace L} (hne : w₁ ≠ w₂) :
      IsCoprime w₁.asIdeal w₂.asIdeal := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hnt
    exact hne (IsDedekindDomain.HeightOneSpectrum.ext
      ((w₁.isMaximal.eq_of_le hnt le_sup_left).trans (w₂.isMaximal.eq_of_le hnt le_sup_right).symm))
  have hpair_rep : Pairwise (Function.onFun IsCoprime fun 𝔓 : S_rep ↦ J 𝔓.1) := by
    intro 𝔓₁ 𝔓₂ hne
    have hneS : 𝔓₁.1 ≠ 𝔓₂.1 := fun h ↦ hne (Subtype.ext h)
    have hne1 : 𝔓₁.1.1 ≠ 𝔓₂.1.1 := fun h ↦ hneS (Subtype.ext h)
    have hne2 : 𝔓₁.1.1 ≠ starPlace 𝔓₂.1.1 := by
      intro h
      have h1 : eS 𝔓₁.1 ≤ eS ⟨starPlace 𝔓₁.1.1, hstar_mem_SD 𝔓₁.1.2⟩ := (Finset.mem_filter.mp 𝔓₁.2).2
      have h2 : eS 𝔓₂.1 ≤ eS ⟨starPlace 𝔓₂.1.1, hstar_mem_SD 𝔓₂.1.2⟩ := (Finset.mem_filter.mp 𝔓₂.2).2
      have hsp1 : (⟨starPlace 𝔓₁.1.1, hstar_mem_SD 𝔓₁.1.2⟩ : S_D) = 𝔓₂.1 :=
        Subtype.ext (by change starPlace 𝔓₁.1.1 = 𝔓₂.1.1; rw [h, hstar_invol])
      have hsp2 : (⟨starPlace 𝔓₂.1.1, hstar_mem_SD 𝔓₂.1.2⟩ : S_D) = 𝔓₁.1 :=
        Subtype.ext h.symm
      exact hneS (eS.injective (le_antisymm (h1.trans_eq (congrArg eS hsp1)) (h2.trans_eq (congrArg eS hsp2))))
    have hne3 : starPlace 𝔓₁.1.1 ≠ 𝔓₂.1.1 := fun h ↦ hne2 (by rw [← h, hstar_invol])
    have hne4 : starPlace 𝔓₁.1.1 ≠ starPlace 𝔓₂.1.1 := fun h ↦ hne1 (by
      have := congrArg starPlace h; simpa [hstar_invol] using this)
    have hcop_pow (w₁ w₂ : New.FinPlace L) (hw : w₁ ≠ w₂) (a b : ℕ) :
        IsCoprime (w₁.asIdeal ^ a) (w₂.asIdeal ^ b) :=
      ((hcop_places hw).pow_left).pow_right
    have hs_eq (w : New.FinPlace L) (a : ℕ) : starIdeal (w.asIdeal ^ a) = (starPlace w).asIdeal ^ a := by
      rw [starIdeal_pow]
    dsimp only [Function.onFun, J]
    split_ifs with hs₁ hs₂
    · exact hcop_pow _ _ hne1 _ _
    · rw [hs_eq]
      exact (hcop_pow _ _ hne1 _ _).mul_right (hcop_pow _ _ hne2 _ _)
    · rw [hs_eq]
      exact (hcop_pow _ _ hne1 _ _).mul_left (hcop_pow _ _ hne3 _ _)
    · rw [hs_eq, hs_eq]
      exact ((hcop_pow _ _ hne1 _ _).mul_right (hcop_pow _ _ hne2 _ _)).mul_left
        ((hcop_pow _ _ hne3 _ _).mul_right (hcop_pow _ _ hne4 _ _))
  by_cases hS_empty : S_D = ∅
  · refine ⟨0, fun i i' ↦ ?_⟩
    have hunit : IsUnit (D_bad : 𝓞 L) := by
      by_contra hnu
      have hnt : Ideal.span {(D_bad : 𝓞 L)} ≠ ⊤ := by
        rwa [ne_eq, Ideal.span_singleton_eq_top]
      obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hnt
      have hDM : (D_bad : 𝓞 L) ∈ M := hM_le (Ideal.subset_span (Set.mem_singleton _))
      have hM_ne : M ≠ ⊥ := fun hbot ↦ hD_cast_ne (by rw [hbot] at hDM; exact hDM)
      have hmem : (⟨M, hM_max.isPrime, hM_ne⟩ : New.FinPlace L) ∈ S_D := (hSD_iff _).mpr hDM
      rw [hS_empty] at hmem
      exact Finset.notMem_empty _ hmem
    exact (hunit.pow 2).dvd
  have hcrt (𝔓 : S_rep) : ∃ δ : 𝓞 L, δ - 1 ∈ J 𝔓.1 ∧
      ∀ 𝔓' : S_rep, 𝔓' ≠ 𝔓 → δ ∈ J 𝔓'.1 := by
    let equiv := Ideal.quotientInfRingEquivPiQuotient (fun 𝔓' : S_rep ↦ J 𝔓'.1) hpair_rep
    let target : (𝔓' : S_rep) → 𝓞 L ⧸ J 𝔓'.1 := fun 𝔓' ↦ if 𝔓' = 𝔓 then 1 else 0
    obtain ⟨δ, hδ⟩ := Ideal.Quotient.mk_surjective (equiv.symm target)
    refine ⟨δ, ?_, ?_⟩
    · have h1 := congrFun (equiv.apply_symm_apply target) 𝔓
      rw [← hδ] at h1
      change Ideal.Quotient.mk (J 𝔓.1) δ = target 𝔓 at h1
      dsimp only [target] at h1
      rw [ite_eq_left rfl, ← map_one (Ideal.Quotient.mk (J 𝔓.1)), Ideal.Quotient.eq] at h1
      exact h1
    · intro 𝔓' hne
      have h1 := congrFun (equiv.apply_symm_apply target) 𝔓'
      rw [← hδ] at h1
      change Ideal.Quotient.mk (J 𝔓'.1) δ = target 𝔓' at h1
      dsimp only [target] at h1
      rw [ite_eq_right hne, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
  choose δ hδ_one hδ_zero using hcrt
  let n : ℕ := Fintype.card ι
  let eι : ι ≃ Fin n := Fintype.equivFin ι
  have h_local_vec (𝔓 : S_rep) :
      ∃ z : Fin (5 * n) → ι → 𝓞 L,
        ∀ i i' : ι, (∑ k : Fin (5 * n), z k i * star (z k i')) - A i i' ∈ J 𝔓.1 := by
    by_cases hs : starPlace 𝔓.1.1 = 𝔓.1.1
    · have hD_mem : (D_bad : 𝓞 L) ∈ 𝔓.1.1.asIdeal := (hSD_iff 𝔓.1.1).mp 𝔓.1.2
      obtain ⟨p, hp_prime, hp_dvd, hp_mem⟩ :=
        exists_prime_nat_dvd_and_mem_ideal 𝔓.1.1.asIdeal 𝔓.1.1.isPrime 𝔓.1.1.isMaximal.ne_top
          D_bad hD0 hD_mem
      have hp_odd : p ≠ 2 := by
        rintro rfl
        obtain ⟨m, hm⟩ := hp_dvd
        obtain ⟨k, hk⟩ := hodd
        omega
      have hs' : starIdeal 𝔓.1.1.asIdeal = 𝔓.1.1.asIdeal :=
        congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hs
      obtain ⟨z, hz⟩ := exists_hermitian_sum_rankOne_mod_selfPrimePow 𝔓.1.1 hs' hp_prime hp_odd
        hp_mem (m_exp 𝔓.1.1) hA
      refine ⟨z, fun i i' ↦ ?_⟩
      simpa [J, hs] using hz i i'
    · have hcop_pow :
          𝔓.1.1.asIdeal ^ m_exp 𝔓.1.1 ⊔ starIdeal (𝔓.1.1.asIdeal ^ m_exp 𝔓.1.1) = ⊤ := by
        rw [starIdeal_pow, ← Ideal.isCoprime_iff_sup_eq]
        exact ((hcop_places (Ne.symm hs)).pow_left).pow_right
      obtain ⟨z0, hz0⟩ := exists_split_rankOne_mod_ideal hcop_pow hA
      let z : Fin (5 * n) → ι → 𝓞 L := fun k ↦
        if hk : k.1 < n then z0 (eι.symm ⟨k.1, hk⟩) else 0
      refine ⟨z, fun i i' ↦ ?_⟩
      have hsum : ∑ k : Fin (5 * n), z k i * star (z k i') =
          ∑ j : ι, z0 j i * star (z0 j i') := by
        have hlt : n ≤ 5 * n := Nat.le_mul_of_pos_left n (by norm_num)
        have hsplit : (5 * n) = n + (5 * n - n) := (Nat.add_sub_cancel' hlt).symm
        let e_cast : Fin (5 * n) ≃ Fin (n + (5 * n - n)) := finCongr hsplit
        let e5 : Fin (n + (5 * n - n)) ≃ Fin n ⊕ Fin (5 * n - n) := finSumFinEquiv.symm
        let g_sum : Fin (n + (5 * n - n)) → 𝓞 L := fun m ↦
          if hm : m.1 < n then z0 (eι.symm ⟨m.1, hm⟩) i * star (z0 (eι.symm ⟨m.1, hm⟩) i') else 0
        have heq_f : ∀ k : Fin (5 * n), z k i * star (z k i') = g_sum (e_cast k) := fun k ↦ by
          dsimp only [z, g_sum, e_cast]
          split_ifs with h1 h2 h2 <;> simp at h2 ⊢ <;> omega
        rw [Fintype.sum_equiv e_cast (fun k ↦ z k i * star (z k i')) g_sum heq_f,
          Fintype.sum_equiv e5 g_sum (fun s ↦ g_sum (e5.symm s)) fun s ↦ by simp,
          Fintype.sum_sum_type]
        have hright : ∑ b : Fin (5 * n - n), g_sum (e5.symm (Sum.inr b)) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            have hge : ¬ (n + b.1 < n) := by omega
            dsimp only [g_sum, e5]
            simp [hge]
        have hleft : ∑ a : Fin n, g_sum (e5.symm (Sum.inl a)) =
            ∑ j : ι, z0 j i * star (z0 j i') := by
          have h1 : ∀ a : Fin n, g_sum (e5.symm (Sum.inl a)) =
              z0 (eι.symm a) i * star (z0 (eι.symm a) i') := fun a ↦ by
            dsimp only [g_sum, e5]
            simp [a.isLt]
          simp_rw [h1]
          exact Fintype.sum_equiv eι.symm _ _ fun _ ↦ rfl
        rw [hleft, hright, add_zero]
      rw [hsum]
      simpa [J, hs] using hz0 i i'
  choose z_loc hz_loc using h_local_vec
  let z_prod : Fin fac.card × Fin (5 * n) → ι → 𝓞 L := fun p i ↦
    if hp : p.1.1 < S_D.card then
      let 𝔓 : S_D := eS.symm ⟨p.1.1, hp⟩
      if hrep : 𝔓 ∈ S_rep then δ ⟨𝔓, hrep⟩ * z_loc ⟨𝔓, hrep⟩ p.2 i else 0
    else 0
  let e_all : Fin (5 * fac.card * n) ≃ Fin fac.card × Fin (5 * n) :=
    (Equiv.cast (congrArg Fin (by ring : 5 * fac.card * n = fac.card * (5 * n)))).trans
      finProdFinEquiv.symm
  let z_out : Fin (5 * fac.card * n) → ι → 𝓞 L := fun k ↦ z_prod (e_all k)
  refine ⟨z_out, fun i i' ↦ ?_⟩
  have hsum_all :
      (∑ k : Fin (5 * fac.card * n), z_out k i * star (z_out k i')) =
        ∑ 𝔓 : S_rep, (δ 𝔓 * star (δ 𝔓)) *
          ∑ k : Fin (5 * n), z_loc 𝔓 k i * star (z_loc 𝔓 k i') := by
    rw [Fintype.sum_equiv e_all (fun k ↦ z_out k i * star (z_out k i'))
      (fun p ↦ z_prod p i * star (z_prod p i')) (fun _ ↦ rfl), Fintype.sum_prod_type]
    let f_rep : S_rep → 𝓞 L := fun 𝔓 ↦
      (δ 𝔓 * star (δ 𝔓)) * ∑ k : Fin (5 * n), z_loc 𝔓 k i * star (z_loc 𝔓 k i')
    let g_fac : Fin fac.card → 𝓞 L := fun j ↦ ∑ k : Fin (5 * n), z_prod (j, k) i * star (z_prod (j, k) i')
    have h_inj : ∀ j : Fin fac.card,
        g_fac j = if hj : j.1 < S_D.card then
          if hrep : eS.symm ⟨j.1, hj⟩ ∈ S_rep then f_rep ⟨eS.symm ⟨j.1, hj⟩, hrep⟩ else 0 else 0 := by
      intro j
      dsimp only [g_fac, z_prod, f_rep]
      split_ifs with hj hrep
      · simp_rw [star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · simp
      · simp
    change ∑ j : Fin fac.card, g_fac j = _
    rw [Finset.sum_congr rfl fun j _ ↦ h_inj j]
    have hsplit_sum :
        (∑ j : Fin fac.card,
          if hj : j.1 < S_D.card then
            if hrep : eS.symm ⟨j.1, hj⟩ ∈ S_rep then f_rep ⟨eS.symm ⟨j.1, hj⟩, hrep⟩ else 0
          else 0) =
          ∑ k : Fin S_D.card,
            if hrep : eS.symm k ∈ S_rep then f_rep ⟨eS.symm k, hrep⟩ else 0 := by
      let F_nat : ℕ → 𝓞 L := fun m ↦
        if hm : m < S_D.card then
          if hrep : eS.symm ⟨m, hm⟩ ∈ S_rep then f_rep ⟨eS.symm ⟨m, hm⟩, hrep⟩ else 0
        else 0
      change ∑ j : Fin fac.card, F_nat j.1 = ∑ k : Fin S_D.card,
        if hrep : eS.symm k ∈ S_rep then f_rep ⟨eS.symm k, hrep⟩ else 0
      rw [Fin.sum_univ_eq_sum_range,
        ← Finset.sum_subset (Finset.range_mono hSD_card) fun m _ hm ↦ by
          have hge : ¬ (m < S_D.card) := by
            simp only [Finset.mem_range] at hm; exact hm
          simp [F_nat, hge],
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [F_nat, k.isLt]
    rw [hsplit_sum, Fintype.sum_equiv eS.symm
      (fun k ↦ if hrep : eS.symm k ∈ S_rep then f_rep ⟨eS.symm k, hrep⟩ else 0)
      (fun 𝔓 ↦ if hrep : 𝔓 ∈ S_rep then f_rep ⟨𝔓, hrep⟩ else 0) (fun _ ↦ rfl)]
    calc (∑ x : S_D, if hrep : x ∈ S_rep then f_rep ⟨x, hrep⟩ else 0)
        = ∑ x ∈ S_rep, if hrep : x ∈ S_rep then f_rep ⟨x, hrep⟩ else 0 :=
            (Finset.sum_subset (Finset.subset_univ S_rep) fun x _ hx ↦ by simp [hx]).symm
      _ = ∑ x ∈ S_rep.attach, f_rep x := by
            rw [← Finset.sum_attach S_rep fun x ↦ if hrep : x ∈ S_rep then f_rep ⟨x, hrep⟩ else 0]
            refine Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
      _ = ∑ 𝔓 : S_rep, f_rep 𝔓 := rfl
  rw [hsum_all]
  let y_diff : 𝓞 L := (∑ 𝔓 : S_rep, (δ 𝔓 * star (δ 𝔓)) *
    ∑ k : Fin (5 * n), z_loc 𝔓 k i * star (z_loc 𝔓 k i')) - A i i'
  change (D_bad : 𝓞 L) ^ 2 ∣ y_diff
  have hmem_rep (𝔓₀ : S_rep) : y_diff ∈ J 𝔓₀.1 := by
    let term (𝔓 : S_rep) : 𝓞 L :=
      (δ 𝔓 * star (δ 𝔓)) * ∑ k : Fin (5 * n), z_loc 𝔓 k i * star (z_loc 𝔓 k i')
    dsimp only [y_diff]
    rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ 𝔓₀)]
    have hother : ∑ 𝔓 ∈ Finset.univ.erase 𝔓₀, term 𝔓 ∈ J 𝔓₀.1 := by
      refine Ideal.sum_mem _ fun 𝔓 h𝔓 ↦ ?_
      have hne : 𝔓₀ ≠ 𝔓 := (Finset.ne_of_mem_erase h𝔓).symm
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hδ_zero 𝔓 𝔓₀ hne))
    have hself_term : term 𝔓₀ - A i i' ∈ J 𝔓₀.1 := by
      have h1 : δ 𝔓₀ * star (δ 𝔓₀) - 1 ∈ J 𝔓₀.1 := by
        have h1a : δ 𝔓₀ - 1 ∈ J 𝔓₀.1 := hδ_one 𝔓₀
        have h1b : star (δ 𝔓₀) - 1 ∈ J 𝔓₀.1 := by
          have : star (δ 𝔓₀) - 1 = star (δ 𝔓₀ - 1) := by simp
          rw [this, ← hJ_star 𝔓₀.1]
          exact (mem_starIdeal (I := J 𝔓₀.1) (x := star (δ 𝔓₀ - 1))).mpr (by simpa using h1a)
        have hident : δ 𝔓₀ * star (δ 𝔓₀) - 1 =
            (δ 𝔓₀ - 1) * star (δ 𝔓₀) + (star (δ 𝔓₀) - 1) := by ring
        rw [hident]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1a) h1b
      have hloc_diff : (∑ k : Fin (5 * n), z_loc 𝔓₀ k i * star (z_loc 𝔓₀ k i')) - A i i' ∈
          J 𝔓₀.1 := hz_loc 𝔓₀ i i'
      have hident : term 𝔓₀ - A i i' =
          (δ 𝔓₀ * star (δ 𝔓₀)) *
            ((∑ k : Fin (5 * n), z_loc 𝔓₀ k i * star (z_loc 𝔓₀ k i')) - A i i') +
          (δ 𝔓₀ * star (δ 𝔓₀) - 1) * A i i' := by
        dsimp only [term]; ring
      rw [hident]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hloc_diff) (Ideal.mul_mem_right _ _ h1)
    have hre : term 𝔓₀ + (∑ 𝔓 ∈ Finset.univ.erase 𝔓₀, term 𝔓) - A i i' =
        (term 𝔓₀ - A i i') + ∑ 𝔓 ∈ Finset.univ.erase 𝔓₀, term 𝔓 := by ring
    rw [hre]
    exact Ideal.add_mem _ hself_term hother
  by_cases hy0 : y_diff = 0
  · rw [hy0]; exact dvd_zero _
  have hmem_w (w : New.FinPlace L) (hw_SD : w ∈ S_D) : y_diff ∈ w.asIdeal ^ m_exp w := by
    by_cases hw_rep : (⟨w, hw_SD⟩ : S_D) ∈ S_rep
    · have hle : J ⟨w, hw_SD⟩ ≤ w.asIdeal ^ m_exp w := by
        dsimp only [J]
        split_ifs
        · exact le_rfl
        · exact Ideal.mul_le_left
      exact hle (hmem_rep ⟨⟨w, hw_SD⟩, hw_rep⟩)
    · have hsw_SD : starPlace w ∈ S_D := hstar_mem_SD hw_SD
      have hnot : ¬ (eS ⟨w, hw_SD⟩ ≤ eS ⟨starPlace w, hsw_SD⟩) := fun hle ↦
        hw_rep (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hlt : eS ⟨starPlace w, hsw_SD⟩ < eS ⟨w, hw_SD⟩ := lt_of_not_ge hnot
      have hsw_ne : starPlace (starPlace w) ≠ starPlace w := by
        rw [hstar_invol]
        intro heq
        have heq' : (⟨starPlace w, hsw_SD⟩ : S_D) = ⟨w, hw_SD⟩ := Subtype.ext heq.symm
        exact hlt.ne (congrArg eS heq')
      have hsw_rep : (⟨starPlace w, hsw_SD⟩ : S_D) ∈ S_rep := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change eS ⟨starPlace w, hsw_SD⟩ ≤ eS ⟨starPlace (starPlace w), hstar_mem_SD hsw_SD⟩
        have hst_eq : (⟨starPlace (starPlace w), hstar_mem_SD hsw_SD⟩ : S_D) = ⟨w, hw_SD⟩ :=
          Subtype.ext (hstar_invol w)
        rw [hst_eq]
        exact hlt.le
      have hm_eq : m_exp (starPlace w) = m_exp w := by
        have hfin_w : FiniteMultiplicity w.asIdeal (Ideal.span {(D_bad : 𝓞 L)}) :=
          FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime w.ne_bot w.isPrime) hspan_nz
        have hfin_sw : FiniteMultiplicity (starPlace w).asIdeal (Ideal.span {(D_bad : 𝓞 L)}) :=
          FiniteMultiplicity.of_prime_left
            (Ideal.prime_of_isPrime (starPlace w).ne_bot (starPlace w).isPrime) hspan_nz
        have hdvd_iff (k : ℕ) : (starPlace w).asIdeal ^ k ∣ Ideal.span {(D_bad : 𝓞 L)} ↔
            w.asIdeal ^ k ∣ Ideal.span {(D_bad : 𝓞 L)} := by
          simp only [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
          constructor
          · intro hk
            have hmem : star (D_bad : 𝓞 L) ∈ w.asIdeal ^ k := by
              have h1 : (D_bad : 𝓞 L) ∈ starIdeal (w.asIdeal ^ k) := by
                have hsw_pow : starIdeal (w.asIdeal ^ k) = (starPlace w).asIdeal ^ k := by
                  rw [starIdeal_pow]
                exact hsw_pow ▸ hk
              exact (mem_starIdeal (I := w.asIdeal ^ k) (x := (D_bad : 𝓞 L))).mp h1
            simpa using hmem
          · intro hk
            have hsw_pow : (starPlace w).asIdeal ^ k = starIdeal (w.asIdeal ^ k) := by
              rw [starIdeal_pow]
            rw [hsw_pow, mem_starIdeal, star_natCast]
            exact hk
        have heq_mult : multiplicity (starPlace w).asIdeal (Ideal.span {(D_bad : 𝓞 L)}) =
            multiplicity w.asIdeal (Ideal.span {(D_bad : 𝓞 L)}) :=
          le_antisymm
            (hfin_w.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).1 (pow_multiplicity_dvd _ _)))
            (hfin_sw.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).2 (pow_multiplicity_dvd _ _)))
        dsimp only [m_exp]; rw [heq_mult]
      have hle : J ⟨starPlace w, hsw_SD⟩ ≤ w.asIdeal ^ m_exp w := by
        dsimp only [J]
        rw [ite_eq_right hsw_ne, hm_eq]
        have hst_pow : starIdeal ((starPlace w).asIdeal ^ m_exp w) = w.asIdeal ^ m_exp w := by
          rw [starIdeal_pow]
          exact congrArg (· ^ m_exp w)
            (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (hstar_invol w))
        rw [hst_pow]
        exact Ideal.mul_le_right
      exact hle (hmem_rep ⟨⟨starPlace w, hsw_SD⟩, hsw_rep⟩)
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  have hL0 : (Ideal.span {(D_bad : 𝓞 L) ^ 2} : Ideal (𝓞 L)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 hD_cast_ne
  have hy_span0 : (Ideal.span {y_diff} : Ideal (𝓞 L)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hy0
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hL0 hy_span0,
    Multiset.le_iff_count]
  intro P
  by_cases hP_mem : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(D_bad : 𝓞 L) ^ 2})
  · have hP : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
    have hP_ne : P ≠ ⊥ := fun hbot ↦ hP.ne_zero (by rw [Ideal.zero_eq_bot]; exact hbot)
    have hP_isPrime : P.IsPrime := Ideal.isPrime_of_prime hP
    let w : New.FinPlace L := ⟨P, hP_isPrime, hP_ne⟩
    have hP_dvd_sq : P ∣ Ideal.span {(D_bad : 𝓞 L)} ^ 2 :=
      Ideal.span_singleton_pow (D_bad : 𝓞 L) 2 ▸
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem
    have hP_dvd_D : P ∣ Ideal.span {(D_bad : 𝓞 L)} := hP.dvd_of_dvd_pow hP_dvd_sq
    have hw_SD : w ∈ S_D := (hSD_iff w).mpr (Ideal.dvd_span_singleton.mp hP_dvd_D)
    have hcnt (K : Ideal (𝓞 L)) :
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors K) = multiplicity P K := by
      have h1 := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hP.irreducible (b := K)
      have hnorm : normalize P = P := associated_iff_eq.mp (normalize_associated P)
      rw [hnorm] at h1
      exact h1.symm
    rw [hcnt, hcnt]
    have hmult_L : multiplicity P (Ideal.span {(D_bad : 𝓞 L) ^ 2}) = m_exp w := by
      rw [← Ideal.span_singleton_pow, multiplicity_pow hP]
    rw [hmult_L]
    have hP_pow_dvd : P ^ m_exp w ∣ Ideal.span {y_diff} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (P ^ m_exp w)).mpr (hmem_w w hw_SD))
    have hfin_y : FiniteMultiplicity P (Ideal.span {y_diff}) :=
      FiniteMultiplicity.of_prime_left hP hy_span0
    exact hfin_y.pow_dvd_iff_le_multiplicity.1 hP_pow_dvd
  · rw [Multiset.count_eq_zero.mpr hP_mem]
    exact Nat.zero_le _

omit [Field E] [NumberField E] [IsCMField E] [Algebra L E] in
/-- **Mixed rank-1 decomposition modulo `(D_bad * c_split) ^ 2`:**
combines `exists_rankOne_mod_oddNat_sq` (at odd `D_bad`) and `exists_split_rankOne_mod_sq`
(at split `c_split`) via 2-element CRT when `IsCoprime (D_bad : 𝓞 L) c_split`, yielding at most
`mixedRankOneFactor L D_bad * Fintype.card ι` rank-1 Hermitian matrices over `𝓞 L`. -/
theorem exists_mixed_rankOne_mod_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D_bad : ℕ} (hodd : Odd D_bad)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c_split : 𝓞 L} (hc_ideal : Ideal.span {c_split} = I_split * starIdeal I_split)
    (hcop_D : IsCoprime (D_bad : 𝓞 L) c_split)
    {A : Matrix ι ι (𝓞 L)} (hA : Aᴴ = A) :
    ∃ z : Fin (mixedRankOneFactor L D_bad * Fintype.card ι) → ι → 𝓞 L,
      ∀ i i' : ι, ((D_bad : 𝓞 L) * c_split) ^ 2 ∣
        (∑ k : Fin (mixedRankOneFactor L D_bad * Fintype.card ι),
            z k i * star (z k i')) - A i i' := by
  classical
  obtain ⟨z_D, hz_D⟩ := exists_rankOne_mod_oddNat_sq hodd hA
  obtain ⟨z_c, hz_c⟩ := exists_split_rankOne_mod_sq hcop hc_ideal hA
  have hcop2 : IsCoprime ((D_bad : 𝓞 L) ^ 2) (c_split ^ 2) := (hcop_D.pow_left).pow_right
  obtain ⟨u, v, huv⟩ := hcop2
  let α : 𝓞 L := v * c_split ^ 2
  let β : 𝓞 L := u * (D_bad : 𝓞 L) ^ 2
  have hαβ : α + β = 1 := by linear_combination huv
  have hα_c : c_split ^ 2 ∣ α := ⟨v, by dsimp only [α]; ring⟩
  have hβ_D : (D_bad : 𝓞 L) ^ 2 ∣ β := ⟨u, by dsimp only [β]; ring⟩
  have hα_D1 : (D_bad : 𝓞 L) ^ 2 ∣ α - 1 := ⟨-u, by dsimp only [α]; linear_combination huv⟩
  have hβ_c1 : c_split ^ 2 ∣ β - 1 := ⟨-v, by dsimp only [β]; linear_combination huv⟩
  have hα_c : α ∈ Ideal.span {c_split ^ 2} := Ideal.mem_span_singleton.mpr ⟨v, by dsimp only [α]; ring⟩
  have hβ_D : β ∈ Ideal.span {(D_bad : 𝓞 L) ^ 2} :=
    Ideal.mem_span_singleton.mpr ⟨u, by dsimp only [β]; ring⟩
  have hα_D1 : α - 1 ∈ Ideal.span {(D_bad : 𝓞 L) ^ 2} :=
    Ideal.mem_span_singleton.mpr ⟨-u, by dsimp only [α]; linear_combination huv⟩
  have hβ_c1 : β - 1 ∈ Ideal.span {c_split ^ 2} :=
    Ideal.mem_span_singleton.mpr ⟨-v, by dsimp only [β]; linear_combination huv⟩
  have hstar_c_ideal : starIdeal (Ideal.span {c_split ^ 2}) = Ideal.span {c_split ^ 2} := by
    rw [← Ideal.span_singleton_pow, starIdeal_pow, hc_ideal, starIdeal_mul,
      starIdeal_starIdeal, mul_comm]
  have hstar_D_ideal : starIdeal (Ideal.span {(D_bad : 𝓞 L) ^ 2}) =
      Ideal.span {(D_bad : 𝓞 L) ^ 2} := by
    rw [← Ideal.span_singleton_pow, starIdeal_pow]
    congr 1
    ext x
    rw [mem_starIdeal, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨star q, ?_⟩
      have h1 := congrArg star hq
      simpa using h1
    · rintro ⟨q, hq⟩
      refine ⟨star q, ?_⟩
      have h1 := congrArg star hq
      simpa using h1
  have star_mem_of_eq {I : Ideal (𝓞 L)} (hI : starIdeal I = I) {x : 𝓞 L} (hx : x ∈ I) :
      star x ∈ I := by
    rw [← hI, mem_starIdeal, star_star]; exact hx
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let n := Fintype.card ι
  let k_D := 5 * (oddPrimeIdealsFinset L D_bad).card * n
  let hdim : mixedRankOneFactor L D_bad * n = k_D + n := by
    dsimp only [mixedRankOneFactor, k_D]
    ring
  let z_pair : Fin (k_D + n) → ι → 𝓞 L := Fin.append (fun k ↦ α • z_D k) fun j ↦ β • z_c (eι j)
  let e_cast : Fin (mixedRankOneFactor L D_bad * n) ≃ Fin (k_D + n) :=
    (Equiv.cast (congrArg Fin hdim))
  let z_out : Fin (mixedRankOneFactor L D_bad * n) → ι → 𝓞 L := fun k ↦ z_pair (e_cast k)
  refine ⟨z_out, fun i i' ↦ ?_⟩
  have hsum :
      (∑ k : Fin (mixedRankOneFactor L D_bad * n), z_out k i * star (z_out k i')) =
        (α * star α) * (∑ k : Fin k_D, z_D k i * star (z_D k i')) +
          (β * star β) * (∑ j : ι, z_c j i * star (z_c j i')) := by
    rw [Fintype.sum_equiv e_cast (fun k ↦ z_out k i * star (z_out k i'))
      (fun k ↦ z_pair k i * star (z_pair k i')) (fun _ ↦ rfl), Fin.sum_univ_add]
    have h1 : (∑ k : Fin k_D, z_pair (Fin.castAdd n k) i * star (z_pair (Fin.castAdd n k) i')) =
        (α * star α) * ∑ k : Fin k_D, z_D k i * star (z_D k i') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [z_pair, Fin.append_left, smul_eq_mul, star_mul']; ring
    have h2 : (∑ j : Fin n, z_pair (Fin.natAdd k_D j) i * star (z_pair (Fin.natAdd k_D j) i')) =
        (β * star β) * ∑ j : ι, z_c j i * star (z_c j i') := by
      have h2' : (∑ j : Fin n, z_pair (Fin.natAdd k_D j) i * star (z_pair (Fin.natAdd k_D j) i')) =
          (β * star β) * ∑ j : Fin n, z_c (eι j) i * star (z_c (eι j) i') := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [z_pair, Fin.append_right, smul_eq_mul, star_mul']; ring
      rw [h2', Fintype.sum_equiv eι _ (fun j ↦ z_c j i * star (z_c j i')) fun _ ↦ rfl]
    rw [h1, h2]
  rw [hsum]
  have hdvd_D : (D_bad : 𝓞 L) ^ 2 ∣
      ((α * star α) * (∑ k : Fin k_D, z_D k i * star (z_D k i')) +
        (β * star β) * (∑ j : ι, z_c j i * star (z_c j i')) - A i i') := by
    rw [← Ideal.mem_span_singleton]
    have h_diff :
        (α * star α) * (∑ k : Fin k_D, z_D k i * star (z_D k i')) +
          (β * star β) * (∑ j : ι, z_c j i * star (z_c j i')) - A i i' =
        (α * star α) * ((∑ k : Fin k_D, z_D k i * star (z_D k i')) - A i i') +
          ((α - 1) * star α + (star α - 1)) * A i i' +
          (β * star β) * (∑ j : ι, z_c j i * star (z_c j i')) := by ring
    rw [h_diff]
    have h1 : (∑ k : Fin k_D, z_D k i * star (z_D k i')) - A i i' ∈ Ideal.span {(D_bad : 𝓞 L) ^ 2} :=
      Ideal.mem_span_singleton.mpr (hz_D i i')
    have h2 : star α - 1 ∈ Ideal.span {(D_bad : 𝓞 L) ^ 2} := by
      have : star α - 1 = star (α - 1) := by simp
      exact this ▸ star_mem_of_eq hstar_D_ideal hα_D1
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1)
      (Ideal.mul_mem_right _ _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hα_D1) h2)))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hβ_D))
  have hdvd_c : c_split ^ 2 ∣
      ((α * star α) * (∑ k : Fin k_D, z_D k i * star (z_D k i')) +
        (β * star β) * (∑ j : ι, z_c j i * star (z_c j i')) - A i i') := by
    rw [← Ideal.mem_span_singleton]
    have h_diff :
        (α * star α) * (∑ k : Fin k_D, z_D k i * star (z_D k i')) +
          (β * star β) * (∑ j : ι, z_c j i * star (z_c j i')) - A i i' =
        (β * star β) * ((∑ j : ι, z_c j i * star (z_c j i')) - A i i') +
          ((β - 1) * star β + (star β - 1)) * A i i' +
          (α * star α) * (∑ k : Fin k_D, z_D k i * star (z_D k i')) := by ring
    rw [h_diff]
    have h1 : (∑ j : ι, z_c j i * star (z_c j i')) - A i i' ∈ Ideal.span {c_split ^ 2} :=
      Ideal.mem_span_singleton.mpr (hz_c i i')
    have h2 : star β - 1 ∈ Ideal.span {c_split ^ 2} := by
      have : star β - 1 = star (β - 1) := by simp
      exact this ▸ star_mem_of_eq hstar_c_ideal hβ_c1
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1)
      (Ideal.mul_mem_right _ _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hβ_c1) h2)))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hα_c))
  rw [mul_pow]
  obtain ⟨qD, hqD⟩ := hdvd_D
  obtain ⟨qc, hqc⟩ := hdvd_c
  refine ⟨u * qc + v * qD, ?_⟩
  linear_combination (D_bad : 𝓞 L) ^ 2 * u * hqc + c_split ^ 2 * v * hqD -
    ((α * star α) * (∑ k : Fin k_D, z_D k i * star (z_D k i')) +
      (β * star β) * (∑ j : ι, z_c j i * star (z_c j i')) - A i i') * huv

/-- **Bounded representative modulo a nonzero element `d ∈ 𝓞 L`:**
Every `x ∈ 𝓞 L` is congruent modulo `d` to an `x' ∈ 𝓞 L` whose embeddings at every `φ` are
bounded by `ρ_L * ‖embOL T_L φ d‖` (independent of `x`!). -/
lemma exists_mod_rep_bounded (T_L : CMTypeDatum L) {d : 𝓞 L} (hd : d ≠ 0) :
    ∃ ρ_L : ℝ, 0 < ρ_L ∧
      ∀ x : 𝓞 L, ∃ x' : 𝓞 L, d ∣ x' - x ∧
        ∀ φ : InfinitePlace L, ‖embOL T_L φ x'‖ ≤ ρ_L * ‖embOL T_L φ d‖ := by
  obtain ⟨ρ_L, hρ_pos, hcov⟩ := exists_cmLattice_coveringRadius T_L
  refine ⟨ρ_L, hρ_pos, fun x ↦ ?_⟩
  obtain ⟨q, hq⟩ := hcov (fun φ ↦ embOL T_L φ x / embOL T_L φ d)
  refine ⟨x - q * d, ⟨-q, by ring⟩, fun φ ↦ ?_⟩
  have hdφ : embOL T_L φ d ≠ 0 := by
    change T_L.Φ φ (algebraMap (𝓞 L) L d) ≠ 0
    rw [← map_zero (T_L.Φ φ)]
    exact (T_L.Φ φ).injective.ne (RingOfIntegers.coe_ne_zero_iff.mpr hd)
  have heq : embOL T_L φ (x - q * d) =
      -(embOL T_L φ d) * (embOL T_L φ q - embOL T_L φ x / embOL T_L φ d) := by
    rw [map_sub, map_mul]
    field_simp [hdφ]
    ring
  rw [heq, norm_mul, norm_neg, mul_comm]
  exact mul_le_mul_of_nonneg_right (hq φ) (norm_nonneg _)

/-- Congruence representative modulo `d ≠ 0` bounded explicitly by `coveringRadiusBound T_L`. -/
lemma exists_mod_rep_coveringRadius (T_L : CMTypeDatum L) {d : 𝓞 L} (hd : d ≠ 0) (x : 𝓞 L) :
    ∃ x' : 𝓞 L, d ∣ x' - x ∧
      ∀ φ : InfinitePlace L, ‖embOL T_L φ x'‖ ≤ coveringRadiusBound T_L * ‖embOL T_L φ d‖ := by
  obtain ⟨q, hq⟩ := (exists_cmLattice_coveringRadius T_L).choose_spec.2
    (fun φ ↦ embOL T_L φ x / embOL T_L φ d)
  refine ⟨x - q * d, ⟨-q, by ring⟩, fun φ ↦ ?_⟩
  have hdφ : embOL T_L φ d ≠ 0 := by
    change T_L.Φ φ (algebraMap (𝓞 L) L d) ≠ 0
    rw [← map_zero (T_L.Φ φ)]
    exact (T_L.Φ φ).injective.ne (RingOfIntegers.coe_ne_zero_iff.mpr hd)
  have heq : embOL T_L φ (x - q * d) =
      -(embOL T_L φ d) * (embOL T_L φ q - embOL T_L φ x / embOL T_L φ d) := by
    rw [map_sub, map_mul]
    field_simp [hdφ]
    ring
  rw [heq, norm_mul, norm_neg, mul_comm]
  exact mul_le_mul_of_nonneg_right (hq φ) (norm_nonneg _)

/-- **Unimodular Hermitian `𝓞 L`-lattice:**
`Λ ⊆ E` equals its `traceHerm L E`-dual over `𝓞 L`. -/
def IsOLUnimodular (Λ : Submodule (𝓞 L) E) : Prop :=
  ∀ v : E, v ∈ Λ ↔ ∀ x ∈ Λ, IsIntegral ℤ (traceHerm L E x v)

omit [IsCMField L] in
/-- **Fractional-ideal unimodularity criterion:**
If a fractional ideal `Λ` of `E` satisfies `Λ * starFractionalIdeal Λ = (𝔇_{E/L})⁻¹`, then `Λ`
(viewed as an `𝓞 L`-submodule of `E`) is `IsOLUnimodular`. -/
theorem isOLUnimodular_of_mul_star_eq_inv_different
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (hself : (Λ : FractionalIdeal (𝓞 E)⁰ E) * starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) =
      ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹) :
    IsOLUnimodular ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) := by
  have h1ne : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := one_ne_zero
  have hdiff_dual : ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ =
      FractionalIdeal.dual (𝓞 L) L (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [coeIdeal_differentIdeal (𝓞 L) L E (𝓞 E), inv_inv]
  have hmem_dual_iff (z : E) :
      z ∈ ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ ↔
        ∀ y : 𝓞 E, IsIntegral ℤ (Algebra.trace L E ((y : E) * z)) := by
    rw [hdiff_dual, FractionalIdeal.mem_dual h1ne]
    constructor
    · intro hz y
      have h := hz (y : E) ((FractionalIdeal.mem_one_iff (𝓞 E)⁰).mpr ⟨y, rfl⟩)
      rw [Algebra.traceForm_apply, mul_comm] at h
      obtain ⟨a, ha⟩ := h
      rw [← ha]
      exact a.isIntegral_coe
    · intro hz a ha
      obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mp ha
      rw [Algebra.traceForm_apply, mul_comm]
      exact ⟨⟨_, hz y⟩, rfl⟩
  have hΛ_ne : (Λ : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := Units.ne_zero Λ
  have hstar_eq : starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) =
      (Λ : FractionalIdeal (𝓞 E)⁰ E)⁻¹ *
        ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
    rw [← hself, ← mul_assoc, inv_mul_cancel₀ hΛ_ne, one_mul]
  intro v
  change v ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E) ↔
    ∀ x ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E), IsIntegral ℤ (traceHerm L E x v)
  constructor
  · intro hv x hx
    have hsv : star v ∈ starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) :=
      mem_starFractionalIdeal.mpr (by simpa using hv)
    have hprod : x * star v ∈ ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
      rw [← hself]
      exact FractionalIdeal.mul_mem_mul hx hsv
    have h1 := (hmem_dual_iff (x * star v)).mp hprod 1
    simpa [traceHerm] using h1
  · intro hv
    have hsv : star v ∈ starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [hstar_eq]
      have hmul_le : (Λ : FractionalIdeal (𝓞 E)⁰ E) *
            FractionalIdeal.spanSingleton (𝓞 E)⁰ (star v) ≤
          ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
        refine FractionalIdeal.mul_le.mpr fun x hx z hz ↦ ?_
        obtain ⟨y, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 E)⁰).mp hz
        have hmem_z : x * (y • star v) ∈
            ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
          rw [hmem_dual_iff]
          intro a
          have hax : ((a * y : 𝓞 E) : E) * x ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E) := by
            simpa [Algebra.smul_def] using
              (Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.smul_mem (a * y) hx
          have htr := hv _ hax
          simpa [traceHerm, Algebra.smul_def, map_mul, mul_assoc, mul_left_comm, mul_comm] using htr
        exact hmem_z
      have hle : FractionalIdeal.spanSingleton (𝓞 E)⁰ (star v) ≤
          (Λ : FractionalIdeal (𝓞 E)⁰ E)⁻¹ *
            ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
        calc FractionalIdeal.spanSingleton (𝓞 E)⁰ (star v)
            = (Λ : FractionalIdeal (𝓞 E)⁰ E)⁻¹ *
                ((Λ : FractionalIdeal (𝓞 E)⁰ E) *
                  FractionalIdeal.spanSingleton (𝓞 E)⁰ (star v)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hΛ_ne, one_mul]
          _ ≤ (Λ : FractionalIdeal (𝓞 E)⁰ E)⁻¹ *
                ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ :=
              FractionalIdeal.mul_le.mpr fun a ha b hb ↦
                FractionalIdeal.mul_mem_mul ha (hmul_le hb)
      exact hle (FractionalIdeal.mem_spanSingleton_self _ _)
    simpa [mem_starFractionalIdeal] using hsv

/-- Integral Gram matrix `(⟨traceHerm L E (b i) (b j), ...⟩)` in `Matrix ι ι (𝓞 L)` for a basis
`b` inside a unimodular `𝓞 L`-lattice `Λ`. -/
def gramIntMatrix {ι : Type*} {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ) : Matrix ι ι (𝓞 L) :=
  Matrix.of fun i j ↦ ⟨traceHerm L E (b i) (b j), (huni (b j)).mp (hb j) (b i) (hb i)⟩

lemma gramIntMatrix_isHermitian {ι : Type*} {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ) :
    (gramIntMatrix huni b hb)ᴴ = gramIntMatrix huni b hb := by
  apply Matrix.ext; intro i j
  apply RingOfIntegers.coe_injective
  change ((star (gramIntMatrix huni b hb j i) : 𝓞 L) : L) = traceHerm L E (b i) (b j)
  rw [coe_star_ringOfIntegers]
  exact traceHerm_star_symm (b j) (b i)

/-- Hermitian seed Gram sum `H_U = ∑ u ∈ U, y(u) y(u)ᴴ` in `Matrix ι ι (𝓞 L)`. -/
def H_seeds {ι : Type*} {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ) : Matrix ι ι (𝓞 L) :=
  ∑ u ∈ U.attach, Matrix.of fun i j ↦
    let yi : 𝓞 L := ⟨dualCoord L E b u.1 i, (huni u.1).mp (hU u.1 u.2) (b i) (hb i)⟩
    let yj : 𝓞 L := ⟨dualCoord L E b u.1 j, (huni u.1).mp (hU u.1 u.2) (b j) (hb j)⟩
    yi * star yj

omit [IsCMField L] in
/-- **Non-degenerate `traceHerm`-dual basis** of any `L`-basis `b` of `E`:
`traceHerm L E (b i) (b_dual j) = if i = j then 1 else 0`. -/
lemma exists_traceHerm_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι L E) :
    ∃ b_dual : ι → E, ∀ i j : ι, traceHerm L E (b i) (b_dual j) = if i = j then 1 else 0 := by
  let B : LinearMap.BilinForm L E := Algebra.traceForm L E
  have hnd : B.Nondegenerate := traceForm_nondegenerate L E
  let d : Module.Basis ι L E := B.dualBasis hnd b
  refine ⟨fun j ↦ star (d j), fun i j ↦ ?_⟩
  rw [traceHerm, star_star]
  change B (b i) (d j) = if i = j then 1 else 0
  rw [show B (b i) (d j) = B (d j) (b i) from by simp [B, Algebra.traceForm_apply, mul_comm]]
  have h := B.apply_dualBasis_left hnd b j i
  simpa [d, eq_comm] using h

omit [IsCMField L] [IsCMField E] in
/-- **Simultaneous local basis of an `𝓞 L`-lattice `Λ` modulo any nonzero `c ∈ 𝓞 L`:**
If `b` is an `L`-basis of `E` inside `Λ` with `c • Λ ≤ span (𝓞 L) (range b)`, then there exist
an `L`-basis `e` of `E` inside `Λ` and an element `s ∈ 𝓞 L` coprime to `c` such that
`s • Λ ≤ span (𝓞 L) (range e)`. -/
theorem exists_local_basis_mod_ideal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Submodule (𝓞 L) E} (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b)) :
    ∃ (e : Module.Basis ι L E) (s : 𝓞 L),
      (∀ i, e i ∈ Λ) ∧ IsCoprime s c ∧ ∀ v ∈ Λ, s • v ∈ Submodule.span (𝓞 L) (Set.range e) := by
  classical
  -- Trivial case: `c` is a unit, so `Λ = span (𝓞 L) (range b)` and `e = b`, `s = 1` works!
  by_cases hcu : IsUnit c
  · refine ⟨b, 1, hb, isCoprime_one_left, fun v hv ↦ ?_⟩
    rw [one_smul]
    obtain ⟨u, rfl⟩ := hcu
    have h1 := hc_mem v hv
    have h2 : (u⁻¹ : (𝓞 L)ˣ) • ((u : 𝓞 L) • v) ∈ Submodule.span (𝓞 L) (Set.range b) :=
      Submodule.smul_mem _ (u⁻¹ : (𝓞 L)ˣ).val h1
    simpa [Units.smul_def] using h2
  -- Step 1: `Λ` is finitely generated over `𝓞 L` (since `c • Λ ≤ span (𝓞 L) (range b)`).
  have hΛ_fg : Λ.FG := by
    let Λb : Submodule (𝓞 L) E := Submodule.span (𝓞 L) (Set.range b)
    have hΛb_fg : Λb.FG := ⟨Finset.univ.image b, by simp [Λb]⟩
    have : Module.Finite (𝓞 L) Λb := Module.Finite.iff_fg.mpr hΛb_fg
    have : IsNoetherian (𝓞 L) Λb := isNoetherian_of_isNoetherianRing_of_finite (𝓞 L) Λb
    let f : Λ →ₗ[𝓞 L] Λb :=
      { toFun := fun v ↦ ⟨c • v.1, hc_mem v.1 v.2⟩
        map_add' := fun x y ↦ Subtype.ext (smul_add c x.1 y.1)
        map_smul' := fun a x ↦ Subtype.ext (smul_comm c a x.1) }
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      apply Subtype.ext
      have h1 : c • x.1 = c • y.1 := congrArg Subtype.val hxy
      have hcL : (c : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hc0
      have h2 : (c : L) • x.1 = (c : L) • y.1 := by
        simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E] using h1
      exact smul_right_injective E hcL h2
    have hrange_fg : (LinearMap.range f).FG := IsNoetherian.noetherian (LinearMap.range f)
    have htop_fg : (⊤ : Submodule (𝓞 L) Λ).FG := by
      let e_iso : Λ ≃ₗ[𝓞 L] LinearMap.range f := LinearEquiv.ofInjective f hf_inj
      have h1 : (⊤ : Submodule (𝓞 L) (LinearMap.range f)).FG :=
        (Submodule.fg_top (LinearMap.range f)).mpr hrange_fg
      simpa using h1.map e_iso.symm.toLinearMap
    simpa using htop_fg.map Λ.subtype
  obtain ⟨S_gen, hS_gen⟩ := hΛ_fg
  have hS_sub : ∀ g ∈ S_gen, g ∈ Λ := fun g hg ↦ hS_gen ▸ Submodule.subset_span hg
  -- Step 2: Finite nonempty set `S_c` of height-1 primes dividing `c`.
  have hspan_ne_bot : Ideal.span {c} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hc0
  have hspan_ne_top : Ideal.span {c} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top]; exact hcu
  let fac : Finset (Ideal (𝓞 L)) :=
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c})).toFinset
  have hfac_prime (P : Ideal (𝓞 L)) (hP : P ∈ fac) : P.IsPrime ∧ P ≠ ⊥ := by
    have hmem : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {c}) :=
      Multiset.mem_toFinset.mp hP
    have hirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem
    have hp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hmem
    refine ⟨Ideal.isPrime_of_prime hp, ?_⟩
    intro hbot
    exact hp.ne_zero (by rw [Ideal.zero_eq_bot]; exact hbot)
  let S_c : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :=
    fac.attach.image fun P ↦ ⟨P.1, (hfac_prime P.1 P.2).1, (hfac_prime P.1 P.2).2⟩
  have hSc_iff (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
      𝔓 ∈ S_c ↔ c ∈ 𝔓.asIdeal := by
    constructor
    · intro hmem
      simp only [S_c, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨P, hP, hPeq⟩ := hmem
      have hdvd : P ∣ Ideal.span {c} :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hP)
      have hP_eq : 𝔓.asIdeal = P := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hPeq.symm
      rw [hP_eq]
      exact Ideal.dvd_span_singleton.mp hdvd
    · intro hcP
      have hdvd : 𝔓.asIdeal ∣ Ideal.span {c} := Ideal.dvd_span_singleton.mpr hcP
      have hspan_nz : (Ideal.span {c} : Ideal (𝓞 L)) ≠ 0 := by
        rwa [Ideal.zero_eq_bot]
      obtain ⟨Q, hQ_mem, hQ_ass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hspan_nz 𝔓.prime.irreducible hdvd
      have hQP : Q = 𝔓.asIdeal := associated_iff_eq.mp hQ_ass.symm
      simp only [S_c, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨Q, Multiset.mem_toFinset.mpr hQ_mem, IsDedekindDomain.HeightOneSpectrum.ext hQP⟩
  have hSc_nonempty : S_c.Nonempty := by
    obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal (Ideal.span {c}) hspan_ne_top
    have hcM : c ∈ M := hM_le (Ideal.subset_span (Set.mem_singleton c))
    have hM_ne : M ≠ ⊥ := fun hbot ↦ hc0 (by rw [hbot] at hcM; exact hcM)
    let 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨M, hM_max.isPrime, hM_ne⟩
    exact ⟨𝔓, (hSc_iff 𝔓).mpr hcM⟩
  -- Step 3: For each `𝔓 ∈ S_c`, construct an `R_𝔓`-basis `x_𝔓 : ι → E` of `M_𝔓` inside `Λ`.
  have h_local (𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)) :
      ∃ x : ι → E, (∀ j, x j ∈ Λ) ∧
        let R := 𝔓.valuationSubringAtPrime L
        let : Algebra R E := ((algebraMap L E).comp R.subtype).toAlgebra
        Submodule.span R (Set.range x) = Submodule.span R (Λ : Set E) ∧
        LinearIndependent R x := by
    let R := 𝔓.valuationSubringAtPrime L
    let : Algebra R E := ((algebraMap L E).comp R.subtype).toAlgebra
    have h_tower_RL : IsScalarTower R L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h_tower_OR : IsScalarTower (𝓞 L) R E :=
      IsScalarTower.of_algebraMap_eq fun a ↦ IsScalarTower.algebraMap_apply (𝓞 L) L E a
    have h_dvr : IsDiscreteValuationRing R :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L) 𝔓.ne_bot R
    let M : Submodule R E := Submodule.span R (Λ : Set E)
    have hM_eq_S : M = Submodule.span R (S_gen : Set E) := by
      refine le_antisymm ?_ (Submodule.span_mono (fun g hg ↦ hS_sub g hg))
      rw [Submodule.span_le]
      intro v hv
      rw [← hS_gen] at hv
      refine Submodule.span_induction (fun g hg ↦ Submodule.subset_span hg) (zero_mem _)
        (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun a w _ hw ↦ ?_) hv
      have hsmul : a • w = (algebraMap (𝓞 L) R a) • w := by
        rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 L) R E]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hw
    have : Module.Finite R M := Module.Finite.iff_fg.mpr ⟨S_gen, hM_eq_S.symm⟩
    have hR_inj : Function.Injective (algebraMap R E) :=
      (algebraMap L E).injective.comp Subtype.val_injective
    have : Module.IsTorsionFree R M := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro r v hrv
      have h1 : (algebraMap R E r) * v.1 = 0 := by
        simpa [Algebra.smul_def] using congrArg Subtype.val hrv
      rcases mul_eq_zero.mp h1 with hr0 | hv0
      · left; exact hR_inj (by simpa using hr0)
      · right; exact Subtype.ext hv0
    have : Module.Free R M := Module.free_of_finite_type_torsion_free'
    let u0 := Module.Free.chooseBasis R M
    let idx := Module.Free.ChooseBasisIndex R M
    -- `u0` is an `L`-basis of `E`, so `card idx = card ι`.
    have hu0_linL : LinearIndependent L (fun k : idx ↦ (u0 k : E)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hex (k : idx) : ∃ (num den : R), den ≠ 0 ∧ (den : L) * g k = (num : L) := by
        obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective (A := R) (g k)
        have hden0 : (den : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
        have hdenL : ((den : R) : L) ≠ 0 := by
          intro h0; exact hden0 (Subtype.ext h0)
        refine ⟨num, den, hden0, ?_⟩
        rw [← hdiv]
        change ((den : R) : L) * ((num : L) / ((den : R) : L)) = (num : L)
        exact mul_div_cancel₀ _ hdenL
      choose num den hden0 hden_eq using hex
      let D : R := ∏ k : idx, den k
      have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden0 k
      have hD_prod (k : idx) : ∃ r : R, (D : L) * g k = (r : L) := by
        obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem den (Finset.mem_univ k)
        refine ⟨m * num k, ?_⟩
        have hD_eq : D = m * den k := hm.trans (mul_comm _ _)
        have hDL : (D : L) = (m : L) * (den k : L) := by rw [hD_eq]; rfl
        rw [hDL, mul_assoc, hden_eq k]
        rfl
      choose r hr using hD_prod
      have hsum0 : ∑ k : idx, r k • u0 k = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        have hDhg := congrArg ((D : L) • ·) hg
        rw [smul_zero, Finset.smul_sum] at hDhg
        rw [← hDhg]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [SetLike.val_smul, smul_smul, hr k]
        exact (IsScalarTower.algebraMap_smul L (r k) (u0 k : E)).symm
      have hr0 : ∀ k : idx, r k = 0 := Fintype.linearIndependent_iff.mp u0.linearIndependent r hsum0
      intro k
      have h1 : (D : L) * g k = 0 := by rw [hr k, hr0 k]; rfl
      have hDL0 : (D : L) ≠ 0 := fun h0 ↦ hD0 (Subtype.ext h0)
      exact (mul_eq_zero.mp h1).resolve_left hDL0
    have hu0_spanL : Submodule.span L (Set.range fun k : idx ↦ (u0 k : E)) = ⊤ := by
      rw [← top_le_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hbi : b i ∈ M := Submodule.subset_span (hb i)
      have hrepr := congrArg Subtype.val (u0.sum_repr ⟨b i, hbi⟩)
      rw [Submodule.coe_sum] at hrepr
      dsimp only at hrepr
      rw [← hrepr]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [SetLike.val_smul, ← IsScalarTower.algebraMap_smul L (u0.repr ⟨b i, hbi⟩ k) (u0 k : E)]
      exact Submodule.smul_mem _ (algebraMap R L (u0.repr ⟨b i, hbi⟩ k))
        (Submodule.subset_span ⟨k, rfl⟩)
    have hcard_eq : Fintype.card idx = Fintype.card ι := by
      let buL : Module.Basis idx L E := Module.Basis.mk hu0_linL hu0_spanL.ge
      rw [← Module.finrank_eq_card_basis buL, Module.finrank_eq_card_basis b]
    let e_idx : ι ≃ idx := Fintype.equivOfCardEq hcard_eq.symm
    let u : Module.Basis ι R M := u0.reindex e_idx.symm
    -- Clear denominators of each `u j ∈ M = span R (S_gen)` using `s_j ∈ 𝓞 L \ 𝔓`.
    have hclear (j : ι) : ∃ d : 𝓞 L, d ∉ 𝔓.asIdeal ∧ d • (u j : E) ∈ Λ := by
      have huj : (u j : E) ∈ Submodule.span R (S_gen : Set E) := hM_eq_S ▸ (u j).2
      rw [Submodule.mem_span_finset] at huj
      obtain ⟨f, hf_supp, hf_eq⟩ := huj
      have hfrac (g : E) : ∃ (a d : 𝓞 L), d ∉ 𝔓.asIdeal ∧
          (f g : L) * algebraMap (𝓞 L) L d = algebraMap (𝓞 L) L a := by
        obtain ⟨⟨a, d, hd⟩, hmk⟩ := IsLocalization.mk'_surjective 𝔓.asIdeal.primeCompl (f g)
        dsimp only at hmk
        refine ⟨a, d, hd, ?_⟩
        have h1 : f g * algebraMap (𝓞 L) R d = algebraMap (𝓞 L) R a := by
          rw [← hmk, IsLocalization.mk'_spec]
        exact congrArg (fun z : R ↦ (z : L)) h1
      choose a d hd_not hfd using hfrac
      let D : 𝓞 L := ∏ g ∈ S_gen, d g
      have hD_not : D ∉ 𝔓.asIdeal := by
        intro hmem
        have hprod : ∏ g ∈ S_gen, d g ∈ 𝔓.asIdeal := hmem
        obtain ⟨g, _, hdg⟩ := (𝔓.isPrime.prod_mem_iff).mp hprod
        exact hd_not g hdg
      refine ⟨D, hD_not, ?_⟩
      rw [← hf_eq, Finset.smul_sum]
      refine Submodule.sum_mem _ fun g hg ↦ ?_
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d hg
      have hsmul : D • (f g • g) = (m * a g) • g := by
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        change algebraMap (𝓞 L) E D * (algebraMap L E (f g : L) * g) =
          algebraMap (𝓞 L) E (m * a g) * g
        rw [IsScalarTower.algebraMap_apply (𝓞 L) L E, IsScalarTower.algebraMap_apply (𝓞 L) L E,
          ← mul_assoc, ← map_mul]
        congr 2
        have hDL : algebraMap (𝓞 L) L D = algebraMap (𝓞 L) L m * algebraMap (𝓞 L) L (d g) := by
          rw [show D = m * d g from hm.trans (mul_comm _ _), map_mul]
        rw [hDL, mul_assoc, mul_comm (algebraMap (𝓞 L) L (d g)), hfd g, map_mul]
      rw [hsmul]
      exact Λ.smul_mem _ (hS_sub g hg)
    choose d hd_not hd_mem using hclear
    let x : ι → E := fun j ↦ d j • (u j : E)
    have hunit (j : ι) : IsUnit (algebraMap (𝓞 L) R (d j)) :=
      IsLocalization.map_units (S := R) (⟨d j, hd_not j⟩ : 𝔓.asIdeal.primeCompl)
    have hx_eq (j : ι) : x j = (algebraMap (𝓞 L) R (d j)) • (u j : E) := by
      dsimp only [x]
      rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 L) R E]
    have hx_span : Submodule.span R (Set.range x) = M := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact Submodule.subset_span (hd_mem j)
      · intro v hv
        have hrepr := congrArg Subtype.val (u.sum_repr ⟨v, hv⟩)
        rw [Submodule.coe_sum] at hrepr
        dsimp only at hrepr
        rw [← hrepr]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [SetLike.val_smul]
        obtain ⟨uj, huj⟩ := hunit j
        have heq : (u.repr ⟨v, hv⟩ j) • (u j : E) =
            (u.repr ⟨v, hv⟩ j * (uj⁻¹ : Rˣ).val) • x j := by
          rw [hx_eq j, smul_smul, ← huj, mul_assoc, Units.inv_mul, mul_one]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx_lin : LinearIndependent R x := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : ∑ j : ι, (g j * algebraMap (𝓞 L) R (d j)) • u j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hg]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [SetLike.val_smul, hx_eq j, smul_smul]
      have h1 := Fintype.linearIndependent_iff.mp u.linearIndependent _ h0
      intro j
      exact ((hunit j).mul_left_eq_zero).mp (h1 j)
    exact ⟨x, hd_mem, hx_span, hx_lin⟩
  choose x_loc hx_mem hx_span hx_lin using h_local
  -- Step 4: CRT across `S_c` to glue the local bases into a single global basis `e_vec : ι → E` in `Λ`.
  have hpair : Pairwise (Function.onFun IsCoprime fun 𝔓 : S_c ↦ 𝔓.1.asIdeal) := by
    intro 𝔓₁ 𝔓₂ hne
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    have hne' : 𝔓₁.1.asIdeal ≠ 𝔓₂.1.asIdeal := fun h ↦
      hne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))
    by_contra hnt
    have h1 : 𝔓₁.1.asIdeal = 𝔓₁.1.asIdeal ⊔ 𝔓₂.1.asIdeal :=
      𝔓₁.1.isMaximal.eq_of_le hnt le_sup_left
    have h2 : 𝔓₂.1.asIdeal = 𝔓₁.1.asIdeal ⊔ 𝔓₂.1.asIdeal :=
      𝔓₂.1.isMaximal.eq_of_le hnt le_sup_right
    exact hne' (h1.trans h2.symm)
  have hcrt (𝔓 : S_c) : ∃ δ : 𝓞 L, δ - 1 ∈ 𝔓.1.asIdeal ∧
      ∀ 𝔓' : S_c, 𝔓' ≠ 𝔓 → δ ∈ 𝔓'.1.asIdeal := by
    let equiv := Ideal.quotientInfRingEquivPiQuotient (fun 𝔓' : S_c ↦ 𝔓'.1.asIdeal) hpair
    let target : (𝔓' : S_c) → (𝓞 L) ⧸ 𝔓'.1.asIdeal := fun 𝔓' ↦ if 𝔓' = 𝔓 then 1 else 0
    obtain ⟨δ, hδ⟩ := Ideal.Quotient.mk_surjective (equiv.symm target)
    refine ⟨δ, ?_, ?_⟩
    · have h1 := congrFun (equiv.apply_symm_apply target) 𝔓
      rw [← hδ] at h1
      change Ideal.Quotient.mk 𝔓.1.asIdeal δ = target 𝔓 at h1
      dsimp only [target] at h1
      rw [ite_eq_left rfl, ← map_one (Ideal.Quotient.mk 𝔓.1.asIdeal), Ideal.Quotient.eq] at h1
      exact h1
    · intro 𝔓' hne
      have h1 := congrFun (equiv.apply_symm_apply target) 𝔓'
      rw [← hδ] at h1
      change Ideal.Quotient.mk 𝔓'.1.asIdeal δ = target 𝔓' at h1
      dsimp only [target] at h1
      rw [ite_eq_right hne, Ideal.Quotient.eq_zero_iff_mem] at h1
      exact h1
  choose δ hδ_one hδ_zero using hcrt
  let e_vec : ι → E := fun j ↦ ∑ 𝔓 : S_c, δ 𝔓 • x_loc 𝔓.1 j
  have he_mem (j : ι) : e_vec j ∈ Λ :=
    Submodule.sum_mem _ fun 𝔓 _ ↦ Λ.smul_mem _ (hx_mem 𝔓.1 j)
  -- Step 5: At every `𝔓 ∈ S_c`, `e_vec` is an `R_𝔓`-basis of `M_𝔓` (via `det T ≡ 1 mod 𝔓`),
  -- hence `∃ s_𝔓 ∉ 𝔓.asIdeal` with `s_𝔓 • Λ ≤ span (𝓞 L) (range e_vec)`.
  have he_local_span (𝔓 : S_c) :
      let R := 𝔓.1.valuationSubringAtPrime L
      let : Algebra R E := ((algebraMap L E).comp R.subtype).toAlgebra
      Submodule.span R (Set.range e_vec) = Submodule.span R (Λ : Set E) := by
    let R := 𝔓.1.valuationSubringAtPrime L
    let : Algebra R E := ((algebraMap L E).comp R.subtype).toAlgebra
    have h_tower_OR : IsScalarTower (𝓞 L) R E :=
      IsScalarTower.of_algebraMap_eq fun a ↦ IsScalarTower.algebraMap_apply (𝓞 L) L E a
    let M : Submodule R E := Submodule.span R (Λ : Set E)
    have hlin_sub : LinearIndependent R (fun j : ι ↦ (⟨x_loc 𝔓.1 j, Submodule.subset_span (hx_mem 𝔓.1 j)⟩ : M)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      exact Fintype.linearIndependent_iff.mp (hx_lin 𝔓.1) g (by simpa using congrArg Subtype.val hg)
    have hspan_sub : ⊤ ≤ Submodule.span R (Set.range fun j : ι ↦
        (⟨x_loc 𝔓.1 j, Submodule.subset_span (hx_mem 𝔓.1 j)⟩ : M)) := by
      rintro ⟨v, hv⟩ _
      have hv' : v ∈ Submodule.span R (Set.range (x_loc 𝔓.1)) := (hx_span 𝔓.1).symm ▸ hv
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv'
      obtain ⟨c, hc⟩ := hv'
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      exact ⟨c, Subtype.ext (by simpa [Finsupp.sum] using hc)⟩
    let bx : Module.Basis ι R M := Module.Basis.mk hlin_sub hspan_sub
    let T : Matrix ι ι R := Matrix.of fun i j ↦
      bx.repr ⟨e_vec j, Submodule.subset_span (he_mem j)⟩ i
    -- Every `a ∈ 𝔓.1.asIdeal` maps into `IsLocalRing.maximalIdeal R`.
    have hmem_max {a : 𝓞 L} (ha : a ∈ 𝔓.1.asIdeal) :
        algebraMap (𝓞 L) R a ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      have hval : 𝔓.1.valuation L (algebraMap (𝓞 L) L a) < 1 := by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem 𝔓.1 a).mpr ha
      have hval_inv : 𝔓.1.valuation L ((u⁻¹ : Rˣ).val : L) ≤ 1 := by
        have hmem : ((u⁻¹ : Rˣ).val : L) ∈ 𝔓.1.valuationSubringAtPrime L := (u⁻¹ : Rˣ).val.2
        rwa [𝔓.1.valuationSubringAtPrime_eq_valuationSubring] at hmem
      have hprod : 𝔓.1.valuation L (algebraMap (𝓞 L) L a * ((u⁻¹ : Rˣ).val : L)) < 1 := by
        calc 𝔓.1.valuation L (algebraMap (𝓞 L) L a * ((u⁻¹ : Rˣ).val : L))
            = 𝔓.1.valuation L (algebraMap (𝓞 L) L a) * 𝔓.1.valuation L ((u⁻¹ : Rˣ).val : L) :=
              map_mul _ _ _
          _ ≤ 𝔓.1.valuation L (algebraMap (𝓞 L) L a) * 1 := by gcongr
          _ = 𝔓.1.valuation L (algebraMap (𝓞 L) L a) := mul_one _
          _ < 1 := hval
      have hprod1 : algebraMap (𝓞 L) L a * ((u⁻¹ : Rˣ).val : L) = 1 := by
        have hmul1 : algebraMap (𝓞 L) R a * (u⁻¹ : Rˣ).val = 1 := by
          rw [← hu_eq]; exact u.mul_inv
        exact congrArg (fun z : R ↦ (z : L)) hmul1
      rw [hprod1, map_one] at hprod
      exact lt_irrefl 1 hprod
    -- Modulo `maximalIdeal R`, `T = 1`!
    let res := IsLocalRing.residue R
    have hT_res : T.map res = 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply, T, Matrix.of_apply]
      have hdiff : (⟨e_vec j, Submodule.subset_span (he_mem j)⟩ : M) - bx j =
          (algebraMap (𝓞 L) R (δ 𝔓 - 1)) • bx j +
            ∑ 𝔓' ∈ Finset.univ.erase 𝔓,
              (algebraMap (𝓞 L) R (δ 𝔓')) •
                (⟨x_loc 𝔓'.1 j, Submodule.subset_span (hx_mem 𝔓'.1 j)⟩ : M) := by
        apply Subtype.ext
        rw [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]
        simp only [SetLike.val_smul, bx, Module.Basis.mk_apply]
        dsimp only [e_vec]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 𝔓)]
        have h1 : ∀ (a : 𝓞 L) (w : E), (algebraMap (𝓞 L) R a) • w = a • w := fun a w ↦ by
          rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 L) R E]
        simp_rw [h1]
        rw [sub_smul, one_smul]
        abel
      have hsum_apply : ∀ (s : Finset S_c) (f : S_c → ι →₀ R) (k : ι),
          (∑ x ∈ s, f x) k = ∑ x ∈ s, f x k := fun s f k ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      have hrepr_diff := congrArg (fun m : M ↦ res (bx.repr m i)) hdiff
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, map_sub,
        map_add, Finsupp.coe_add, Pi.add_apply, map_add,
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
        map_sum, hsum_apply, map_sum,
        Module.Basis.repr_self, Finsupp.single_apply] at hrepr_diff
      have hres1 : res (algebraMap (𝓞 L) R (δ 𝔓 - 1)) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr (hmem_max (hδ_one 𝔓))
      have hres2 (𝔓' : S_c) (h𝔓' : 𝔓' ∈ Finset.univ.erase 𝔓) :
          res (algebraMap (𝓞 L) R (δ 𝔓')) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr
          (hmem_max (hδ_zero 𝔓' 𝔓 (Finset.ne_of_mem_erase h𝔓').symm))
      rw [hres1, zero_mul, zero_add] at hrepr_diff
      have hsum0 : ∑ 𝔓' ∈ Finset.univ.erase 𝔓,
          res (((bx.repr ((algebraMap (𝓞 L) R (δ 𝔓')) •
            (⟨x_loc 𝔓'.1 j, Submodule.subset_span (hx_mem 𝔓'.1 j)⟩ : M))) i)) = 0 :=
        Finset.sum_eq_zero fun 𝔓' h𝔓' ↦ by
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
            hres2 𝔓' h𝔓', zero_mul]
      rw [hsum0, sub_eq_zero] at hrepr_diff
      simpa [eq_comm, apply_ite res] using hrepr_diff
    have hdet_unit : IsUnit T.det := by
      by_contra hnu
      have hmem : T.det ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.mem_maximalIdeal T.det).mpr hnu
      have h0 : res T.det = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
      have h1 : res T.det = 1 := by
        have hm := res.map_det T
        change res T.det = (T.map res).det at hm
        rw [hm, hT_res, Matrix.det_one]
      exact one_ne_zero (h1.symm.trans h0)
    -- Therefore every `bx k` is an `R`-combination of `e_vec`!
    obtain ⟨u_det, hu_det⟩ := hdet_unit
    let Tinv : Matrix ι ι R := (u_det⁻¹ : Rˣ).val • T.adjugate
    have hT_Tinv : T * Tinv = 1 := by
      dsimp only [Tinv]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← hu_det, Units.inv_mul, one_smul]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact Submodule.subset_span (he_mem j)
    · rw [← hx_span 𝔓.1, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hcomb : x_loc 𝔓.1 k = ∑ j : ι, Tinv j k • e_vec j := by
        have he_exp (j : ι) : e_vec j = ∑ i : ι, T i j • x_loc 𝔓.1 i := by
          have h := congrArg Subtype.val (bx.sum_repr ⟨e_vec j, Submodule.subset_span (he_mem j)⟩)
          rw [Submodule.coe_sum] at h
          simpa only [SetLike.val_smul, bx, Module.Basis.mk_apply, T, Matrix.of_apply] using h.symm
        calc x_loc 𝔓.1 k
            = ∑ i : ι, (1 : Matrix ι ι R) i k • x_loc 𝔓.1 i := by
                have h0 : ∀ x : E, (0 : R) • x = 0 := fun x ↦ by
                  rw [Algebra.smul_def, map_zero, zero_mul]
                simp [Matrix.one_apply, h0]
          _ = ∑ i : ι, (∑ j : ι, T i j * Tinv j k) • x_loc 𝔓.1 i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hij := congrFun (congrFun hT_Tinv i) k
              rw [Matrix.mul_apply] at hij
              rw [hij]
          _ = ∑ j : ι, Tinv j k • (∑ i : ι, T i j • x_loc 𝔓.1 i) := by
              simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm (Tinv _ _)]
              exact Finset.sum_comm
          _ = ∑ j : ι, Tinv j k • e_vec j := Finset.sum_congr rfl fun j _ ↦ by rw [← he_exp j]
      rw [hcomb]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Step 6: `e_vec` is an `L`-basis of `E`!
  have he_spanL : Submodule.span L (Set.range e_vec) = ⊤ := by
    obtain ⟨𝔓₀, h𝔓₀⟩ := hSc_nonempty
    let R := 𝔓₀.valuationSubringAtPrime L
    let : Algebra R E := ((algebraMap L E).comp R.subtype).toAlgebra
    rw [← top_le_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hbi : b i ∈ Submodule.span R (Set.range e_vec) := by
      rw [he_local_span ⟨𝔓₀, h𝔓₀⟩]
      exact Submodule.subset_span (hb i)
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hbi
    obtain ⟨f, hf⟩ := hbi
    rw [← hf, Finsupp.sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hsm : f j • e_vec j = ((f j : R) : L) • e_vec j := by
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    rw [hsm]
    exact Submodule.smul_mem _ ((f j : R) : L) (Submodule.subset_span ⟨j, rfl⟩)
  have hcard_e : Fintype.card ι = Module.finrank L E := (Module.finrank_eq_card_basis b).symm
  let e : Module.Basis ι L E :=
    Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank he_spanL.ge hcard_e)
      he_spanL.ge
  have he_apply (j : ι) : e j = e_vec j := Module.Basis.mk_apply _ _ j
  -- Step 7: Colon ideal `I_col := (span (𝓞 L) (range e) : Λ)` is coprime to `Ideal.span {c}`!
  let I_col : Ideal (𝓞 L) := Submodule.colon (Submodule.span (𝓞 L) (Set.range e)) (Λ : Set E)
  have hI_col_notMem (𝔓 : S_c) : ¬ (I_col ≤ 𝔓.1.asIdeal) := by
    let R := 𝔓.1.valuationSubringAtPrime L
    let : Algebra R E := ((algebraMap L E).comp R.subtype).toAlgebra
    have hclear_g (g : E) (hg : g ∈ S_gen) :
        ∃ d : 𝓞 L, d ∉ 𝔓.1.asIdeal ∧ d • g ∈ Submodule.span (𝓞 L) (Set.range e) := by
      have hgM : g ∈ Submodule.span R (Set.range e_vec) := by
        rw [he_local_span 𝔓]
        exact Submodule.subset_span (hS_sub g hg)
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hgM
      obtain ⟨f, hf⟩ := hgM
      have hfrac (j : ι) : ∃ (a d : 𝓞 L), d ∉ 𝔓.1.asIdeal ∧
          (f j : L) * algebraMap (𝓞 L) L d = algebraMap (𝓞 L) L a := by
        obtain ⟨⟨a, d, hd⟩, hmk⟩ := IsLocalization.mk'_surjective 𝔓.1.asIdeal.primeCompl (f j)
        dsimp only at hmk
        refine ⟨a, d, hd, ?_⟩
        have h1 : f j * algebraMap (𝓞 L) R d = algebraMap (𝓞 L) R a := by
          rw [← hmk, IsLocalization.mk'_spec]
        exact congrArg (fun z : R ↦ (z : L)) h1
      choose a d hd_not hfd using hfrac
      let D : 𝓞 L := ∏ j : ι, d j
      have hD_not : D ∉ 𝔓.1.asIdeal := by
        intro hmem
        obtain ⟨j, _, hdj⟩ := (𝔓.1.isPrime.prod_mem_iff).mp hmem
        exact hd_not j hdj
      refine ⟨D, hD_not, ?_⟩
      rw [← hf, Finsupp.sum_fintype f (fun j a ↦ a • e_vec j)
        (fun j ↦ by rw [Algebra.smul_def, map_zero, zero_mul]), Finset.smul_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
      have hsmul : D • (f j • e_vec j) = (m * a j) • e j := by
        rw [he_apply j, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        change algebraMap (𝓞 L) E D * (algebraMap L E (f j : L) * e_vec j) =
          algebraMap (𝓞 L) E (m * a j) * e_vec j
        rw [IsScalarTower.algebraMap_apply (𝓞 L) L E, IsScalarTower.algebraMap_apply (𝓞 L) L E,
          ← mul_assoc, ← map_mul]
        congr 2
        have hDL : algebraMap (𝓞 L) L D = algebraMap (𝓞 L) L m * algebraMap (𝓞 L) L (d j) := by
          rw [show D = m * d j from hm.trans (mul_comm _ _), map_mul]
        rw [hDL, mul_assoc, mul_comm (algebraMap (𝓞 L) L (d j)), hfd j, map_mul]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    choose dg hdg_not hdg_mem using fun g : S_gen ↦ hclear_g g.1 g.2
    let sP : 𝓞 L := ∏ g : S_gen, dg g
    have hsP_not : sP ∉ 𝔓.1.asIdeal := by
      intro hmem
      obtain ⟨g, _, hdg⟩ := (𝔓.1.isPrime.prod_mem_iff).mp hmem
      exact hdg_not g hdg
    have hsP_mem : sP ∈ I_col := by
      rw [Submodule.mem_colon]
      intro v hv
      rw [← hS_gen] at hv
      refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [smul_add]; exact add_mem h1 h2)
        (fun a w _ hw ↦ by rw [smul_comm]; exact Submodule.smul_mem _ _ hw) hv
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem dg (Finset.mem_univ (⟨g, hg⟩ : S_gen))
      have : sP • g = m • (dg ⟨g, hg⟩ • g) := by
        rw [show sP = m * dg ⟨g, hg⟩ from hm.trans (mul_comm _ _), mul_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (hdg_mem ⟨g, hg⟩)
    intro hle
    exact hsP_not (hle hsP_mem)
  have hsup_top : I_col ⊔ Ideal.span {c} = ⊤ := by
    by_contra hnt
    obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hnt
    have hcM : c ∈ M := hM_le (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton c)))
    have hM_ne : M ≠ ⊥ := fun hbot ↦ hc0 (by rw [hbot] at hcM; exact hcM)
    let 𝔓 : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨M, hM_max.isPrime, hM_ne⟩
    have h𝔓_mem : 𝔓 ∈ S_c := (hSc_iff 𝔓).mpr hcM
    exact hI_col_notMem ⟨𝔓, h𝔓_mem⟩ (le_sup_left.trans hM_le)
  have h1 : (1 : 𝓞 L) ∈ I_col ⊔ Ideal.span {c} := by rw [hsup_top]; exact Submodule.mem_top
  obtain ⟨s, hs_col, x, hx_c, hsx⟩ := Submodule.mem_sup.mp h1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx_c
  refine ⟨e, s, fun j ↦ he_apply j ▸ he_mem j, ⟨1, r, by linear_combination hsx⟩, ?_⟩
  exact Submodule.mem_colon.mp hs_col

private theorem exists_local_exact_vectors_of_mod_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T_L : CMTypeDatum L) {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ) (K_loc : ℕ)
    (hmod_sq : ∀ A : Matrix ι ι (𝓞 L), Aᴴ = A →
      ∃ z : Fin K_loc → ι → 𝓞 L,
        ∀ i i' : ι, c ^ 2 ∣ (∑ k : Fin K_loc, z k i * star (z k i')) - A i i') :
    let G_int : Matrix ι ι (𝓞 L) :=
      Matrix.of fun i j ↦ ⟨traceHerm L E (b i) (b j), (huni (b j)).mp (hb j) (b i) (hb i)⟩
    let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
      ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
    let H_U : Matrix ι ι (𝓞 L) :=
      ∑ u ∈ U.attach, Matrix.of fun i j ↦
        y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) j)
    ∃ B_loc : ℝ, 0 < B_loc ∧
      ∀ ℓ : ℕ, ∃ (v : Fin K_loc → E) (hv : ∀ j, v j ∈ Λ),
        (∀ i i' : ι, c ^ 2 ∣
          (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
            ∑ j : Fin K_loc, y_int (v j) (hv j) i * star (y_int (v j) (hv j) i')) ∧
        (∀ (j : Fin K_loc) (φ : InfinitePlace L) (i : ι), ‖embOL T_L φ (y_int (v j) (hv j) i)‖ ≤ B_loc) := by
  classical
  intro G_int y_int H_U
  by_cases hcu : IsUnit c
  · refine ⟨1, by positivity, fun _ ↦ ⟨fun _ ↦ 0, fun _ ↦ Λ.zero_mem, fun i i' ↦
      (hcu.pow 2).dvd, fun j φ i ↦ ?_⟩⟩
    have h0 : y_int 0 Λ.zero_mem i = 0 := by
      apply RingOfIntegers.coe_injective
      change traceHerm L E (b i) 0 = 0
      simp [traceHerm]
    rw [h0, map_zero, norm_zero]
    linarith
  obtain ⟨e, s, he_mem, hs_cop, hs_mem⟩ := exists_local_basis_mod_ideal b hb hc0 hc_mem
  have hs0 : s ≠ 0 := by
    intro h0
    obtain ⟨u1, u2, hu⟩ := hs_cop
    rw [h0, mul_zero, zero_add] at hu
    exact hcu ⟨⟨c, u2, by rw [mul_comm]; exact hu, hu⟩, rfl⟩
  have hstar_s_cop : IsCoprime (star s) (c ^ 2) := by
    obtain ⟨u1, u2, hu⟩ := hs_cop
    have h1 : IsCoprime (star s) c :=
      ⟨star u1, star u2, by
        have hst := congrArg star hu
        rw [star_add, star_mul', star_mul', star_one, hc_star] at hst
        linear_combination hst⟩
    exact h1.pow_right (n := 2)
  obtain ⟨t, r_c, hts⟩ := hstar_s_cop
  have hdvd_ts : c ^ 2 ∣ t * star s - 1 := ⟨-r_c, by linear_combination hts⟩
  have hdvd_sts : c ^ 2 ∣ star t * s - 1 := by
    obtain ⟨q, hq⟩ := hdvd_ts
    refine ⟨star q, ?_⟩
    have hst := congrArg star hq
    rw [star_sub, star_mul', star_star, star_one, star_mul', star_pow, hc_star] at hst
    linear_combination hst
  have hP_ex (k : ι) : ∃ row : ι → 𝓞 L, s • b k = ∑ l : ι, row l • e l := by
    have hmem := hs_mem (b k) (hb k)
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    exact ⟨fun l ↦ f l, by rw [← hf, Finsupp.sum_fintype f (fun l a ↦ a • e l) (fun _ ↦ zero_smul _ _)]⟩
  choose P hP using hP_ex
  let q_int (u : E) (hu : u ∈ Λ) (l : ι) : 𝓞 L :=
    ⟨traceHerm L E (e l) u, (huni u).mp hu (e l) (he_mem l)⟩
  let H_e : Matrix ι ι (𝓞 L) :=
    Matrix.of fun l m ↦ ⟨traceHerm L E (e l) (e m), (huni (e m)).mp (he_mem m) (e l) (he_mem l)⟩
  have hHe_herm : H_eᴴ = H_e := by
    apply Matrix.ext; intro l m
    apply RingOfIntegers.coe_injective
    change ((star (H_e m l) : 𝓞 L) : L) = traceHerm L E (e l) (e m)
    rw [coe_star_ringOfIntegers]
    exact traceHerm_star_symm (e m) (e l)
  have hsy (u : E) (hu : u ∈ Λ) (i : ι) :
      s * y_int u hu i = ∑ l : ι, P i l * q_int u hu l := by
    apply RingOfIntegers.coe_injective
    change (s : L) * traceHerm L E (b i) u =
      algebraMap (𝓞 L) L (∑ l : ι, P i l * q_int u hu l)
    rw [map_sum]
    have hcoe : ∑ l : ι, algebraMap (𝓞 L) L (P i l * q_int u hu l) =
        ∑ l : ι, (P i l : L) * traceHerm L E (e l) u :=
      Finset.sum_congr rfl fun l _ ↦ by rw [map_mul]; rfl
    rw [hcoe, ← traceHerm_smul_left]
    have hsb : (s : L) • b i = ∑ l : ι, (P i l : L) • e l := by
      simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E] using hP i
    rw [hsb]
    change Algebra.trace L E ((∑ l : ι, (P i l : L) • e l) * star u) = _
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, traceHerm]
  have hsG (i i' : ι) :
      (s * star s) * G_int i i' = ∑ l : ι, ∑ m : ι, P i l * H_e l m * star (P i' m) := by
    apply RingOfIntegers.coe_injective
    have hcoe_lhs : algebraMap (𝓞 L) L ((s * star s) * G_int i i') =
        (s : L) * (star (s : L) * traceHerm L E (b i) (b i')) := by
      rw [map_mul, map_mul, mul_assoc]
      change (s : L) * (((star s : 𝓞 L) : L) * traceHerm L E (b i) (b i')) = _
      rw [coe_star_ringOfIntegers]
    have hcoe_rhs : algebraMap (𝓞 L) L (∑ l : ι, ∑ m : ι, P i l * H_e l m * star (P i' m)) =
        ∑ l : ι, ∑ m : ι, (P i l : L) * (traceHerm L E (e l) (e m) * star (P i' m : L)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, map_mul, mul_assoc]
      change (P i l : L) * (traceHerm L E (e l) (e m) * ((star (P i' m) : 𝓞 L) : L)) = _
      rw [coe_star_ringOfIntegers]
    rw [hcoe_lhs, hcoe_rhs, ← traceHerm_smul_right, ← traceHerm_smul_left]
    have hsb (k : ι) : (s : L) • b k = ∑ l : ι, (P k l : L) • e l := by
      simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E] using hP k
    rw [hsb i, hsb i']
    change Algebra.trace L E ((∑ l : ι, (P i l : L) • e l) * star (∑ m : ι, (P i' m : L) • e m)) = _
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [star_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change traceHerm L E ((P i l : L) • e l) ((P i' m : L) • e m) = _
    rw [traceHerm_smul_left, traceHerm_smul_right]
    ring
  obtain ⟨e_dual, he_dual⟩ := exists_traceHerm_dualBasis e
  have hstar_s_dual_mem (j : ι) : star s • e_dual j ∈ Λ := by
    rw [huni]
    intro x hx
    have hsx := hs_mem x hx
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hsx
    obtain ⟨a, ha⟩ := hsx
    have htr : traceHerm L E x (star s • e_dual j) = (a j : L) := by
      change traceHerm L E x (((star s : 𝓞 L) : L) • e_dual j) = _
      rw [traceHerm_smul_right, coe_star_ringOfIntegers, star_star, ← traceHerm_smul_left]
      have hsxL : (s : L) • x = ∑ l : ι, (a l : L) • e l := by
        have hsum := ha
        rw [Finsupp.sum_fintype a (fun l c ↦ c • e l) (fun _ ↦ zero_smul _ _)] at hsum
        simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E] using hsum.symm
      rw [hsxL]
      change Algebra.trace L E ((∑ l : ι, (a l : L) • e l) * star (e_dual j)) = _
      rw [Finset.sum_mul, map_sum]
      have hterm (l : ι) : Algebra.trace L E (((a l : L) • e l) * star (e_dual j)) =
          (a l : L) * (if l = j then 1 else 0) := by
        rw [smul_mul_assoc, map_smul, smul_eq_mul]
        exact congrArg ((a l : L) * ·) (he_dual l j)
      rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
      simp
    rw [htr]
    exact (a j).isIntegral_coe
  let f : ι → E := fun j ↦ t • (star s • e_dual j)
  have hf_mem (j : ι) : f j ∈ Λ := Λ.smul_mem t (hstar_s_dual_mem j)
  have hy_f (j i : ι) : y_int (f j) (hf_mem j) i = star t * P i j := by
    apply mul_left_cancel₀ hs0
    apply RingOfIntegers.coe_injective
    have hcoe_lhs : algebraMap (𝓞 L) L (s * y_int (f j) (hf_mem j) i) =
        traceHerm L E ((s : L) • b i) (f j) := by
      change (s : L) * traceHerm L E (b i) (f j) = _
      rw [traceHerm_smul_left]
    rw [hcoe_lhs]
    have hsb : (s : L) • b i = ∑ l : ι, (P i l : L) • e l := by
      simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E] using hP i
    rw [hsb]
    change Algebra.trace L E ((∑ l : ι, (P i l : L) • e l) * star (f j)) = _
    rw [Finset.sum_mul, map_sum]
    have hterm (l : ι) : Algebra.trace L E (((P i l : L) • e l) * star (f j)) =
        (P i l : L) * (star (t : L) * ((s : L) * (if l = j then 1 else 0))) := by
      change traceHerm L E ((P i l : L) • e l) ((t : L) • (((star s : 𝓞 L) : L) • e_dual j)) = _
      rw [traceHerm_smul_left, traceHerm_smul_right, traceHerm_smul_right,
        coe_star_ringOfIntegers, star_star, he_dual l j]
    simp_rw [hterm]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, map_mul]
    change (P i j : L) * (star (t : L) * (s : L)) = (s : L) * (((star t : 𝓞 L) : L) * (P i j : L))
    rw [coe_star_ringOfIntegers]
    ring
  obtain ⟨ρ_L, hρ_pos, hmod⟩ := exists_mod_rep_bounded T_L (pow_ne_zero 2 hc0)
  let M_P : ℝ := 1 + ∑ φ : InfinitePlace L, ∑ i : ι, ∑ l : ι,
    ‖embOL T_L φ (star t * P i l)‖ * (ρ_L * ‖embOL T_L φ (c ^ 2)‖)
  refine ⟨M_P, by positivity, fun ℓ ↦ ?_⟩
  let A : Matrix ι ι (𝓞 L) :=
    (ℓ : 𝓞 L) • H_e - ∑ u ∈ U.attach, Matrix.of fun l m ↦
      q_int u.1 (hU u.1 u.2) l * star (q_int u.1 (hU u.1 u.2) m)
  have hA_herm : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    congr 1
    · apply Matrix.ext; intro l m
      simp only [Matrix.smul_apply, smul_eq_mul, star_natCast]
      exact congrArg ((ℓ : 𝓞 L) * ·) (congrFun (congrFun hHe_herm l) m)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      apply Matrix.ext; intro l m
      simp [mul_comm]
  obtain ⟨z0, hz0⟩ := hmod_sq A hA_herm
  choose z hz_dvd hz_bound using fun (p : Fin K_loc × ι) ↦ hmod (z0 p.1 p.2)
  let v : Fin K_loc → E := fun j ↦ ∑ l : ι, star (z (j, l)) • f l
  have hv_mem (j : Fin K_loc) : v j ∈ Λ := Submodule.sum_mem _ fun l _ ↦ Λ.smul_mem _ (hf_mem l)
  have hy_v (j : Fin K_loc) (i : ι) :
      y_int (v j) (hv_mem j) i = ∑ l : ι, z (j, l) * (star t * P i l) := by
    apply RingOfIntegers.coe_injective
    have hcoe_rhs : algebraMap (𝓞 L) L (∑ l : ι, z (j, l) * (star t * P i l)) =
        ∑ l : ι, (z (j, l) : L) * (y_int (f l) (hf_mem l) i : L) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, hy_f l i]
    rw [hcoe_rhs]
    change traceHerm L E (b i) (∑ l : ι, ((star (z (j, l)) : 𝓞 L) : L) • f l) = _
    rw [traceHerm, star_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change traceHerm L E (b i) (((star (z (j, l)) : 𝓞 L) : L) • f l) = _
    rw [traceHerm_smul_right, coe_star_ringOfIntegers, star_star]
    rfl
  refine ⟨v, hv_mem, fun i i' ↦ ?_, fun j φ i ↦ ?_⟩
  · have htarget : (s * star s) * ((ℓ : 𝓞 L) * G_int i i' - H_U i i') =
        ∑ l : ι, ∑ m : ι, P i l * A l m * star (P i' m) := by
      rw [mul_sub, mul_left_comm _ (ℓ : 𝓞 L), hsG i i']
      have hsHU : (s * star s) * H_U i i' =
          ∑ l : ι, ∑ m : ι, P i l *
            (∑ u ∈ U.attach, q_int u.1 (hU u.1 u.2) l * star (q_int u.1 (hU u.1 u.2) m)) *
            star (P i' m) := by
        simp only [H_U, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
        have hstep (u : {x // x ∈ U}) :
            (s * star s) * (y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) i')) =
              ∑ l : ι, ∑ m : ι, P i l *
                (q_int u.1 (hU u.1 u.2) l * star (q_int u.1 (hU u.1 u.2) m)) *
                star (P i' m) := by
          have hmul : (s * star s) * (y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) i')) =
              (s * y_int u.1 (hU u.1 u.2) i) * star (s * y_int u.1 (hU u.1 u.2) i') := by
            rw [star_mul']; ring
          rw [hmul, hsy u.1 (hU u.1 u.2) i, hsy u.1 (hU u.1 u.2) i', star_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [star_mul']; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsHU, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        smul_eq_mul]
      ring
    have htarget2 : ((star t * s) * (t * star s)) * ((ℓ : 𝓞 L) * G_int i i' - H_U i i') =
        ∑ l : ι, ∑ m : ι, (star t * P i l) * A l m * star (star t * P i' m) := by
      have h1 : ((star t * s) * (t * star s)) * ((ℓ : 𝓞 L) * G_int i i' - H_U i i') =
          (star t * t) * ((s * star s) * ((ℓ : 𝓞 L) * G_int i i' - H_U i i')) := by ring
      rw [h1, htarget, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_mul', star_star]; ring
    have hv_sum : ∑ j : Fin K_loc, y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i') =
        ∑ l : ι, ∑ m : ι, (star t * P i l) * (∑ j : Fin K_loc, z (j, l) * star (z (j, m))) *
          star (star t * P i' m) := by
      simp_rw [hy_v]
      have hstep (j : Fin K_loc) :
          (∑ l : ι, z (j, l) * (star t * P i l)) *
              star (∑ m : ι, z (j, m) * (star t * P i' m)) =
            ∑ l : ι, ∑ m : ι, (star t * P i l) * (z (j, l) * star (z (j, m))) *
              star (star t * P i' m) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [star_mul']; ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hdvd_unit : c ^ 2 ∣ ((star t * s) * (t * star s) - 1) := by
      have : (star t * s) * (t * star s) - 1 =
          (star t * s - 1) * (t * star s) + (t * star s - 1) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_left hdvd_sts _) hdvd_ts
    have hdvd_z (l m : ι) : c ^ 2 ∣ (∑ j : Fin K_loc, z (j, l) * star (z (j, m))) - A l m := by
      have h1 : (∑ j : Fin K_loc, z (j, l) * star (z (j, m))) - A l m =
          (∑ j : Fin K_loc, (z (j, l) * star (z (j, m)) - z0 j l * star (z0 j m))) +
          ((∑ j : Fin K_loc, z0 j l * star (z0 j m)) - A l m) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [h1]
      refine dvd_add (Finset.dvd_sum fun j _ ↦ ?_) (hz0 l m)
      have hdiff : z (j, l) * star (z (j, m)) - z0 j l * star (z0 j m) =
          (z (j, l) - z0 j l) * star (z (j, m)) + z0 j l * star (z (j, m) - z0 j m) := by
        rw [star_sub]; ring
      rw [hdiff]
      have hstar_dvd : c ^ 2 ∣ star (z (j, m) - z0 j m) := by
        obtain ⟨q, hq⟩ := hz_dvd (j, m)
        refine ⟨star q, ?_⟩
        have := congrArg star hq
        simp only [star_mul', star_pow, hc_star] at this
        linear_combination this
      exact dvd_add (dvd_mul_of_dvd_left (hz_dvd (j, l)) _) (dvd_mul_of_dvd_right hstar_dvd _)
    have hsplit : (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
          ∑ j : Fin K_loc, y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i') =
        -(((star t * s) * (t * star s) - 1) * ((ℓ : 𝓞 L) * G_int i i' - H_U i i')) -
          ∑ l : ι, ∑ m : ι, (star t * P i l) *
            ((∑ j : Fin K_loc, z (j, l) * star (z (j, m))) - A l m) * star (star t * P i' m) := by
      have hsub_sum : ∑ l : ι, ∑ m : ι, (star t * P i l) *
            ((∑ j : Fin K_loc, z (j, l) * star (z (j, m))) - A l m) * star (star t * P i' m) =
          (∑ j : Fin K_loc, y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i')) -
            ((star t * s) * (t * star s)) * ((ℓ : 𝓞 L) * G_int i i' - H_U i i') := by
        rw [hv_sum, htarget2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hsub_sum]
      ring
    rw [hsplit]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left hdvd_unit _))
      (Finset.dvd_sum fun l _ ↦ Finset.dvd_sum fun m _ ↦
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hdvd_z l m) _) _)
  · rw [hy_v, map_sum]
    calc ‖∑ l : ι, embOL T_L φ (z (j, l) * (star t * P i l))‖
        ≤ ∑ l : ι, ‖embOL T_L φ (z (j, l) * (star t * P i l))‖ := norm_sum_le _ _
      _ ≤ ∑ l : ι, ‖embOL T_L φ (star t * P i l)‖ * (ρ_L * ‖embOL T_L φ (c ^ 2)‖) :=
          Finset.sum_le_sum fun l _ ↦ by
            rw [map_mul, norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (hz_bound (j, l) φ) (norm_nonneg _)
      _ ≤ ∑ i' : ι, ∑ l : ι, ‖embOL T_L φ (star t * P i' l)‖ * (ρ_L * ‖embOL T_L φ (c ^ 2)‖) :=
          Finset.single_le_sum (f := fun i' ↦ ∑ l : ι, ‖embOL T_L φ (star t * P i' l)‖ *
            (ρ_L * ‖embOL T_L φ (c ^ 2)‖)) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.mem_univ i)
      _ ≤ ∑ φ' : InfinitePlace L, ∑ i' : ι, ∑ l : ι,
            ‖embOL T_L φ' (star t * P i' l)‖ * (ρ_L * ‖embOL T_L φ' (c ^ 2)‖) :=
          Finset.single_le_sum (f := fun φ' ↦ ∑ i' : ι, ∑ l : ι,
            ‖embOL T_L φ' (star t * P i' l)‖ * (ρ_L * ‖embOL T_L φ' (c ^ 2)‖))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
            (Finset.mem_univ φ)
      _ ≤ M_P := by dsimp only [M_P]; linarith

/-- **Local exactness modulo `c²` inside a unimodular lattice `Λ`:**
Given a unimodular `𝓞 L`-lattice `Λ` with free sublattice `span (𝓞 L) (range b) ≤ Λ ≤ c⁻¹ • ...`,
where `Ideal.span {c} = I_split * starIdeal I_split` (`I_split ⊔ starIdeal I_split = ⊤`,
`star c = c`, `c ≠ 0`), and any finite seed set `U ⊆ Λ`, there exists a uniform bound `B_loc > 0`
(independent of `ℓ`!) such that for every `ℓ : ℕ`, there exist `v : ι → E` inside `Λ` whose dual
coordinates satisfy:
1. `c ^ 2 ∣ (ℓ • G_int - H_U - ∑ j, y(v j) y(v j)ᴴ) i i'` for all `i, i' : ι`, and
2. `‖embOL T_L φ (y(v j) i)‖ ≤ B_loc` for all `j, φ, i`. -/
theorem exists_local_exact_vectors_in_lattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T_L : CMTypeDatum L)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ) :
    let G_int : Matrix ι ι (𝓞 L) :=
      Matrix.of fun i j ↦ ⟨traceHerm L E (b i) (b j), (huni (b j)).mp (hb j) (b i) (hb i)⟩
    let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
      ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
    let H_U : Matrix ι ι (𝓞 L) :=
      ∑ u ∈ U.attach, Matrix.of fun i j ↦
        y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) j)
    ∃ B_loc : ℝ, 0 < B_loc ∧
      ∀ ℓ : ℕ, ∃ (v : ι → E) (hv : ∀ j, v j ∈ Λ),
        (∀ i i' : ι, c ^ 2 ∣
          (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
            ∑ j : ι, y_int (v j) (hv j) i * star (y_int (v j) (hv j) i')) ∧
        (∀ (j : ι) (φ : InfinitePlace L) (i : ι), ‖embOL T_L φ (y_int (v j) (hv j) i)‖ ≤ B_loc) := by
  classical
  let eι := Fintype.equivFin ι
  obtain ⟨B_loc, hB_pos, hloc⟩ := exists_local_exact_vectors_of_mod_sq T_L hc0 hc_star huni b hb
    hc_mem U hU (Fintype.card ι) fun A hA ↦ by
      obtain ⟨z, hz⟩ := exists_split_rankOne_mod_sq hcop hc_ideal hA
      exact ⟨fun k ↦ z (eι.symm k), fun i i' ↦ by
        simpa only [Fintype.sum_equiv eι.symm (fun k ↦ z (eι.symm k) i * star (z (eι.symm k) i'))
          (fun j ↦ z j i * star (z j i')) (fun _ ↦ rfl)] using hz i i'⟩
  refine ⟨B_loc, hB_pos, fun ℓ ↦ ?_⟩
  obtain ⟨v', hv', hdvd, hbd⟩ := hloc ℓ
  let y_v (k : Fin (Fintype.card ι)) (r : ι) : 𝓞 L :=
    ⟨dualCoord L E b (v' k) r, (huni (v' k)).mp (hv' k) (b r) (hb r)⟩
  refine ⟨fun j ↦ v' (eι j), fun j ↦ hv' (eι j), fun i i' ↦ ?_, fun j φ i ↦ hbd (eι j) φ i⟩
  have hsum_eq :
      (∑ j : ι, y_v (eι j) i * star (y_v (eι j) i')) =
        ∑ k : Fin (Fintype.card ι), y_v k i * star (y_v k i') :=
    Fintype.sum_equiv eι (fun j ↦ y_v (eι j) i * star (y_v (eι j) i'))
      (fun k ↦ y_v k i * star (y_v k i')) (fun _ ↦ rfl)
  change c ^ 2 ∣
    (ℓ : 𝓞 L) * gramIntMatrix huni b hb i i' - H_seeds huni b hb U hU i i' -
      ∑ j : ι, y_v (eι j) i * star (y_v (eι j) i')
  rw [hsum_eq]
  exact hdvd i i'

/-- Shared lattice-membership helper: if `b_dual` is `traceHerm`-dual to `b` and `c • Λ ≤ span b`
with `star c = c`, then `∑ j, star (c * r j) • b_dual j ∈ Λ`. -/
lemma dualBasis_c_mul_sum_mem_lattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : 𝓞 L} (hc_star : star c = c) {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) {b_dual : ι → E}
    (hb_dual : ∀ i j : ι, traceHerm L E (b i) (b_dual j) = if i = j then 1 else 0)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (r : ι → 𝓞 L) :
    (∑ j : ι, ((star (c * r j) : 𝓞 L) : L) • b_dual j) ∈ Λ := by
  rw [huni]
  intro x hx
  have hcx := hc_mem x hx
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hcx
  obtain ⟨a, ha⟩ := hcx
  have htr :
      traceHerm L E x (∑ j : ι, ((star (c * r j) : 𝓞 L) : L) • b_dual j) =
        ((∑ j : ι, a j * r j : 𝓞 L) : L) := by
    have hpull :
        ∑ j : ι, ((star (c * r j) : 𝓞 L) : L) • b_dual j =
          (c : L) • ∑ j : ι, ((star (r j) : 𝓞 L) : L) • b_dual j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul', hc_star, smul_smul]
      exact congrArg (· • b_dual j) (map_mul (algebraMap (𝓞 L) L) c (star (r j)))
    rw [hpull, traceHerm_smul_right,
      show star (c : L) = (c : L) from by rw [← coe_star_ringOfIntegers, hc_star],
      ← traceHerm_smul_left]
    have hcxL : (c : L) • x = ∑ i : ι, (a i : L) • b i := by
      rw [Finsupp.sum_fintype a (fun i s ↦ s • b i) (fun _ ↦ zero_smul _ _)] at ha
      simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E] using ha.symm
    rw [hcxL]
    change Algebra.trace L E ((∑ i : ι, (a i : L) • b i) *
      star (∑ j : ι, ((star (r j) : 𝓞 L) : L) • b_dual j)) = _
    rw [Finset.sum_mul, map_sum]
    have hcoe : ((∑ j : ι, a j * r j : 𝓞 L) : L) = ∑ i : ι, (a i : L) * (r i : L) := by
      change algebraMap (𝓞 L) L _ = _; rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_mul _ _ _
    rw [hcoe]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_sum, Finset.mul_sum, map_sum]
    have hterm (j : ι) : Algebra.trace L E (((a i : L) • b i) *
          star (((star (r j) : 𝓞 L) : L) • b_dual j)) =
        (a i : L) * ((r j : L) * (if i = j then 1 else 0)) := by
      change traceHerm L E ((a i : L) • b i) (((star (r j) : 𝓞 L) : L) • b_dual j) = _
      rw [traceHerm_smul_left, traceHerm_smul_right, coe_star_ringOfIntegers, star_star,
        hb_dual i j]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    simp
  rw [htr]
  exact (∑ j : ι, a j * r j).isIntegral_coe

/-- Shared `traceHerm` dual-coordinate identity for `∑ j, star (r j) • b_dual j`. -/
lemma traceHerm_basis_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι L E) {b_dual : ι → E}
    (hb_dual : ∀ i j : ι, traceHerm L E (b i) (b_dual j) = if i = j then 1 else 0)
    (r : ι → 𝓞 L) (i : ι) :
    traceHerm L E (b i) (∑ j : ι, ((star (r j) : 𝓞 L) : L) • b_dual j) = (r i : L) := by
  rw [traceHerm, star_sum, Finset.mul_sum, map_sum]
  have hterm (j : ι) :
      Algebra.trace L E (b i * star (((star (r j) : 𝓞 L) : L) • b_dual j)) =
        (r j : L) * (if i = j then 1 else 0) := by
    change traceHerm L E (b i) (((star (r j) : 𝓞 L) : L) • b_dual j) = _
    rw [traceHerm_smul_right, coe_star_ringOfIntegers, star_star, hb_dual i j]
  simp_rw [hterm]
  simp

private theorem exists_local_exact_vectors_of_mod_sq_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T_L : CMTypeDatum L) {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ) (K_loc : ℕ)
    (hmod_sq : ∀ A : Matrix ι ι (𝓞 L), Aᴴ = A →
      ∃ z : Fin K_loc → ι → 𝓞 L,
        ∀ i i' : ι, c ^ 2 ∣ (∑ k : Fin K_loc, z k i * star (z k i')) - A i i') :
    let G_int : Matrix ι ι (𝓞 L) :=
      Matrix.of fun i j ↦ ⟨traceHerm L E (b i) (b j), (huni (b j)).mp (hb j) (b i) (hb i)⟩
    let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
      ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
    let H_U : Matrix ι ι (𝓞 L) :=
      ∑ u ∈ U.attach, Matrix.of fun i j ↦
        y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) j)
    let c2_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : InfinitePlace L ↦
      ‖embOL T_L φ c‖ ^ 2
    let B_loc : ℝ := 1 + coveringRadiusBound T_L * c2_max
    ∀ ℓ : ℕ, ∃ (v : Fin K_loc → E) (hv : ∀ j, v j ∈ Λ),
      (∀ i i' : ι, c ^ 2 ∣
        (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
          ∑ j : Fin K_loc, y_int (v j) (hv j) i * star (y_int (v j) (hv j) i')) ∧
      (∀ (j : Fin K_loc) (φ : InfinitePlace L) (i : ι),
        ‖embOL T_L φ (y_int (v j) (hv j) i)‖ ≤ B_loc) := by
  classical
  intro G_int y_int H_U c2_max B_loc ℓ
  obtain ⟨_, _, hloc0⟩ :=
    exists_local_exact_vectors_of_mod_sq T_L hc0 hc_star huni b hb hc_mem U hU K_loc hmod_sq
  obtain ⟨v₀, hv₀_mem, hv₀_dvd, _⟩ := hloc0 ℓ
  obtain ⟨b_dual, hb_dual⟩ := exists_traceHerm_dualBasis b
  choose y_new hy_dvd hy_bound using fun p : Fin K_loc × ι ↦
    exists_mod_rep_coveringRadius T_L (pow_ne_zero 2 hc0) (y_int (v₀ p.1) (hv₀_mem p.1) p.2)
  choose q hq using fun p : Fin K_loc × ι ↦ hy_dvd p
  let v : Fin K_loc → E := fun j ↦ v₀ j + ∑ i : ι, ((star (c ^ 2 * q (j, i)) : 𝓞 L) : L) • b_dual i
  have hv_mem (j : Fin K_loc) : v j ∈ Λ := by
    refine Λ.add_mem (hv₀_mem j) ?_
    simpa only [sq, mul_assoc] using
      dualBasis_c_mul_sum_mem_lattice hc_star huni b hb_dual hc_mem fun i ↦ c * q (j, i)
  have hy_v (j : Fin K_loc) (i : ι) : y_int (v j) (hv_mem j) i = y_new (j, i) := by
    apply RingOfIntegers.coe_injective
    change traceHerm L E (b i) (v j) = (y_new (j, i) : L)
    dsimp only [v]
    rw [traceHerm_add_right, traceHerm_basis_sum_dualBasis b hb_dual (fun k ↦ c ^ 2 * q (j, k)) i]
    have hq_eq : y_new (j, i) = y_int (v₀ j) (hv₀_mem j) i + c ^ 2 * q (j, i) := by
      have h := congrArg (· + y_int (v₀ j) (hv₀_mem j) i) (hq (j, i))
      linear_combination h
    change (y_int (v₀ j) (hv₀_mem j) i : L) + ((c ^ 2 * q (j, i) : 𝓞 L) : L) =
      (y_new (j, i) : L)
    rw [← map_add (algebraMap (𝓞 L) L), ← hq_eq]
  refine ⟨v, hv_mem, fun i i' ↦ ?_, fun j φ i ↦ ?_⟩
  · have hdiff_sum :
        (∑ j : Fin K_loc, y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i')) -
          ∑ j : Fin K_loc, y_int (v₀ j) (hv₀_mem j) i * star (y_int (v₀ j) (hv₀_mem j) i') =
        ∑ j : Fin K_loc, (y_new (j, i) * star (y_new (j, i')) -
          y_int (v₀ j) (hv₀_mem j) i * star (y_int (v₀ j) (hv₀_mem j) i')) := by
      simp_rw [hy_v, Finset.sum_sub_distrib]
    have hdvd_diff : c ^ 2 ∣
        (∑ j : Fin K_loc, y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i')) -
          ∑ j : Fin K_loc, y_int (v₀ j) (hv₀_mem j) i * star (y_int (v₀ j) (hv₀_mem j) i') := by
      rw [hdiff_sum]
      refine Finset.dvd_sum fun j _ ↦ ?_
      have hdiff : y_new (j, i) * star (y_new (j, i')) -
            y_int (v₀ j) (hv₀_mem j) i * star (y_int (v₀ j) (hv₀_mem j) i') =
          (y_new (j, i) - y_int (v₀ j) (hv₀_mem j) i) * star (y_new (j, i')) +
            y_int (v₀ j) (hv₀_mem j) i * star (y_new (j, i') - y_int (v₀ j) (hv₀_mem j) i') := by
        rw [star_sub]; ring
      rw [hdiff]
      have hstar_dvd : c ^ 2 ∣ star (y_new (j, i') - y_int (v₀ j) (hv₀_mem j) i') := by
        refine ⟨star (q (j, i')), ?_⟩
        have h1 := congrArg star (hq (j, i'))
        simp only [star_mul', star_pow, hc_star] at h1
        linear_combination h1
      exact dvd_add (dvd_mul_of_dvd_left (hy_dvd (j, i)) _) (dvd_mul_of_dvd_right hstar_dvd _)
    have hrew : (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
          ∑ j : Fin K_loc, y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i') =
        ((ℓ : 𝓞 L) * G_int i i' - H_U i i' -
          ∑ j : Fin K_loc, y_int (v₀ j) (hv₀_mem j) i * star (y_int (v₀ j) (hv₀_mem j) i')) -
        ((∑ j : Fin K_loc, y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i')) -
          ∑ j : Fin K_loc, y_int (v₀ j) (hv₀_mem j) i * star (y_int (v₀ j) (hv₀_mem j) i')) := by ring
    rw [hrew]
    exact dvd_sub (hv₀_dvd i i') hdvd_diff
  · rw [hy_v j i]
    have h1 := hy_bound (j, i) φ
    have h2 : ‖embOL T_L φ (c ^ 2)‖ ≤ c2_max := by
      rw [map_pow, norm_pow]
      exact Finset.le_sup' (f := fun ψ : InfinitePlace L ↦ ‖embOL T_L ψ c‖ ^ 2) (Finset.mem_univ φ)
    have h3 : coveringRadiusBound T_L * ‖embOL T_L φ (c ^ 2)‖ ≤ coveringRadiusBound T_L * c2_max :=
      mul_le_mul_of_nonneg_left h2 (coveringRadiusBound_pos T_L).le
    dsimp only [B_loc]
    linarith

/-- **Explicit `(T_L, c)`-bounded local exactness modulo `c²`:**
Shifts the vectors from `exists_local_exact_vectors_in_lattice` modulo `c²` along `b_dual` so their
`b`-dual coordinates satisfy `‖embOL T_L φ (y_int (v j) i)‖ ≤ 1 + coveringRadiusBound T_L * c2_max`
(completely independent of `ℓ`, `b`, `U`, `s`, `P`, and `t`!). -/
theorem exists_local_exact_vectors_in_lattice_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T_L : CMTypeDatum L)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ) :
    let G_int : Matrix ι ι (𝓞 L) :=
      Matrix.of fun i j ↦ ⟨traceHerm L E (b i) (b j), (huni (b j)).mp (hb j) (b i) (hb i)⟩
    let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
      ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
    let H_U : Matrix ι ι (𝓞 L) :=
      ∑ u ∈ U.attach, Matrix.of fun i j ↦
        y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) j)
    let c2_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : InfinitePlace L ↦
      ‖embOL T_L φ c‖ ^ 2
    let B_loc : ℝ := 1 + coveringRadiusBound T_L * c2_max
    ∀ ℓ : ℕ, ∃ (v : ι → E) (hv : ∀ j, v j ∈ Λ),
      (∀ i i' : ι, c ^ 2 ∣
        (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
          ∑ j : ι, y_int (v j) (hv j) i * star (y_int (v j) (hv j) i')) ∧
      (∀ (j : ι) (φ : InfinitePlace L) (i : ι), ‖embOL T_L φ (y_int (v j) (hv j) i)‖ ≤ B_loc) := by
  classical
  intro G_int y_int H_U c2_max B_loc ℓ
  let eι := Fintype.equivFin ι
  obtain ⟨v', hv', hdvd, hbd⟩ := exists_local_exact_vectors_of_mod_sq_bounded T_L hc0 hc_star huni b
    hb hc_mem U hU (Fintype.card ι) (fun A hA ↦ by
      obtain ⟨z, hz⟩ := exists_split_rankOne_mod_sq hcop hc_ideal hA
      exact ⟨fun k ↦ z (eι.symm k), fun i i' ↦ by
        simpa only [Fintype.sum_equiv eι.symm (fun k ↦ z (eι.symm k) i * star (z (eι.symm k) i'))
          (fun j ↦ z j i * star (z j i')) (fun _ ↦ rfl)] using hz i i'⟩) ℓ
  refine ⟨fun j ↦ v' (eι j), fun j ↦ hv' (eι j), fun i i' ↦ ?_, fun j φ i ↦ hbd (eι j) φ i⟩
  simpa only [Fintype.sum_equiv eι
    (fun j ↦ y_int (v' (eι j)) (hv' (eι j)) i * star (y_int (v' (eι j)) (hv' (eι j)) i'))
    (fun k ↦ y_int (v' k) (hv' k) i * star (y_int (v' k) (hv' k) i'))
    (fun _ ↦ rfl)] using hdvd i i'

/-- **Explicit bounded local exactness modulo `(D_bad * c_split) ^ 2`:**
uses `mixedRankOneFactor L D_bad * n` vectors inside `Λ` when `Odd D_bad`, `c_split` is split,
and `IsCoprime (D_bad : 𝓞 L) c_split`. -/
theorem exists_local_exact_vectors_in_lattice_mixed_bounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T_L : CMTypeDatum L) {D_bad : ℕ} (hodd : Odd D_bad)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c_split : 𝓞 L} (hc0 : c_split ≠ 0) (hc_star : star c_split = c_split)
    (hc_ideal : Ideal.span {c_split} = I_split * starIdeal I_split)
    (hcop_D : IsCoprime (D_bad : 𝓞 L) c_split)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, ((D_bad : 𝓞 L) * c_split) • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ) :
    let c : 𝓞 L := (D_bad : 𝓞 L) * c_split
    let G_int : Matrix ι ι (𝓞 L) := gramIntMatrix huni b hb
    let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
      ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
    let H_U : Matrix ι ι (𝓞 L) := H_seeds huni b hb U hU
    let c2_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : InfinitePlace L ↦
      ‖embOL T_L φ c‖ ^ 2
    let B_loc : ℝ := 1 + coveringRadiusBound T_L * c2_max
    ∀ ℓ : ℕ, ∃ (v : Fin (mixedRankOneFactor L D_bad * Fintype.card ι) → E)
        (hv : ∀ j, v j ∈ Λ),
      (∀ i i' : ι, c ^ 2 ∣
        (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
          ∑ j : Fin (mixedRankOneFactor L D_bad * Fintype.card ι),
            y_int (v j) (hv j) i * star (y_int (v j) (hv j) i')) ∧
      (∀ (j : Fin (mixedRankOneFactor L D_bad * Fintype.card ι)) (φ : InfinitePlace L) (i : ι),
        ‖embOL T_L φ (y_int (v j) (hv j) i)‖ ≤ B_loc) := by
  have hD0 : (D_bad : 𝓞 L) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    rintro rfl
    simp at hodd
  have hc_all0 : (D_bad : 𝓞 L) * c_split ≠ 0 := mul_ne_zero hD0 hc0
  have hc_all_star : star ((D_bad : 𝓞 L) * c_split) = (D_bad : 𝓞 L) * c_split := by
    rw [star_mul', star_natCast, hc_star, mul_comm]
  exact exists_local_exact_vectors_of_mod_sq_bounded T_L hc_all0 hc_all_star huni b hb hc_mem
    U hU (mixedRankOneFactor L D_bad * Fintype.card ι)
    (fun A hA ↦ exists_mixed_rankOne_mod_sq hodd hcop hc_ideal hcop_D hA)

/-- **Global bounded generating seeds for `Λ` over `𝓞 L`:**
Produces `e_new : ι → E` inside `Λ` whose `b`-dual coordinates are bounded by
`1 + coveringRadiusBound T_L * c2_max` and such that `span (𝓞 L) (range b ∪ range e_new) = Λ`. -/
theorem exists_global_generating_seeds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T_L : CMTypeDatum L) {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b)) :
    let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
      ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
    let c2_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : InfinitePlace L ↦
      ‖embOL T_L φ c‖ ^ 2
    ∃ (e_new : ι → E) (he_mem : ∀ j, e_new j ∈ Λ),
      Submodule.span (𝓞 L) (Set.range b ∪ Set.range e_new) = Λ ∧
      ∀ (j : ι) (φ : InfinitePlace L) (i : ι),
        ‖embOL T_L φ (y_int (e_new j) (he_mem j) i)‖ ≤ 1 + coveringRadiusBound T_L * c2_max := by
  classical
  intro y_int c2_max
  obtain ⟨e, s, he_mem, hs_cop, hs_mem⟩ := exists_local_basis_mod_ideal b hb hc0 hc_mem
  obtain ⟨b_dual, hb_dual⟩ := exists_traceHerm_dualBasis b
  choose y_new hy_dvd hy_bound using fun p : ι × ι ↦
    exists_mod_rep_coveringRadius T_L (pow_ne_zero 2 hc0) (y_int (e p.1) (he_mem p.1) p.2)
  choose q hq using fun p : ι × ι ↦ hy_dvd p
  let w : ι → E := fun j ↦ ∑ i : ι, ((star (c * q (j, i)) : 𝓞 L) : L) • b_dual i
  have hw_mem (j : ι) : w j ∈ Λ :=
    dualBasis_c_mul_sum_mem_lattice hc_star huni b hb_dual hc_mem (fun i ↦ q (j, i))
  let e_new : ι → E := fun j ↦ e j + ∑ i : ι, ((star (c ^ 2 * q (j, i)) : 𝓞 L) : L) • b_dual i
  have hdiff_eq (j : ι) :
      ∑ i : ι, ((star (c ^ 2 * q (j, i)) : 𝓞 L) : L) • b_dual i = c • w j := by
    dsimp only [w]
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E, ← Algebra.smul_def,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hstar : star (c ^ 2 * q (j, i)) = c * star (c * q (j, i)) := by
      rw [sq, mul_assoc, star_mul', hc_star]
    calc ((star (c ^ 2 * q (j, i)) : 𝓞 L) : L)
        = ((c * star (c * q (j, i)) : 𝓞 L) : L) := congrArg (algebraMap (𝓞 L) L) hstar
      _ = (c : L) * ((star (c * q (j, i)) : 𝓞 L) : L) := map_mul _ _ _
  have he_new_mem (j : ι) : e_new j ∈ Λ := by
    refine Λ.add_mem (he_mem j) ?_
    rw [hdiff_eq j]
    exact Λ.smul_mem c (hw_mem j)
  refine ⟨e_new, he_new_mem, ?_, fun j φ i ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact hb i
      · exact he_new_mem j
    · intro v hv
      have hb_le : Submodule.span (𝓞 L) (Set.range b) ≤
          Submodule.span (𝓞 L) (Set.range b ∪ Set.range e_new) :=
        Submodule.span_mono Set.subset_union_left
      have he_le : Submodule.span (𝓞 L) (Set.range e) ≤
          Submodule.span (𝓞 L) (Set.range b ∪ Set.range e_new) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hsub : e_new j - e j ∈ Submodule.span (𝓞 L) (Set.range b) := by
          have : e_new j - e j = c • w j := by
            simp only [e_new, add_sub_cancel_left]
            exact hdiff_eq j
          rw [this]
          exact hc_mem (w j) (hw_mem j)
        have he_new_in : e_new j ∈ Submodule.span (𝓞 L) (Set.range b ∪ Set.range e_new) :=
          Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)
        simpa using Submodule.sub_mem _ he_new_in (hb_le hsub)
      obtain ⟨u₁, u₂, hu⟩ := hs_cop
      have h1 : v = u₁ • (s • v) + u₂ • (c • v) := by
        calc v = (1 : 𝓞 L) • v := (one_smul _ _).symm
          _ = (u₁ * s + u₂ * c) • v := by rw [hu]
          _ = u₁ • (s • v) + u₂ • (c • v) := by rw [add_smul, mul_smul, mul_smul]
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ u₁ (he_le (hs_mem v hv)))
        (Submodule.smul_mem _ u₂ (hb_le (hc_mem v hv)))
  · have hy_eq : y_int (e_new j) (he_new_mem j) i = y_new (j, i) := by
      apply RingOfIntegers.coe_injective
      change traceHerm L E (b i) (e_new j) = (y_new (j, i) : L)
      dsimp only [e_new]
      rw [traceHerm_add_right, traceHerm_basis_sum_dualBasis b hb_dual (fun k ↦ c ^ 2 * q (j, k)) i]
      have hq_eq : y_new (j, i) = y_int (e j) (he_mem j) i + c ^ 2 * q (j, i) := by
        have h := congrArg (· + y_int (e j) (he_mem j) i) (hq (j, i))
        linear_combination h
      change (y_int (e j) (he_mem j) i : L) + ((c ^ 2 * q (j, i) : 𝓞 L) : L) = (y_new (j, i) : L)
      rw [← map_add (algebraMap (𝓞 L) L), ← hq_eq]
    rw [hy_eq]
    have h1 := hy_bound (j, i) φ
    have h2 : ‖embOL T_L φ (c ^ 2)‖ ≤ c2_max := by
      rw [map_pow, norm_pow]
      exact Finset.le_sup' (f := fun ψ : InfinitePlace L ↦ ‖embOL T_L ψ c‖ ^ 2) (Finset.mem_univ φ)
    have h3 : coveringRadiusBound T_L * ‖embOL T_L φ (c ^ 2)‖ ≤ coveringRadiusBound T_L * c2_max :=
      mul_le_mul_of_nonneg_left h2 (coveringRadiusBound_pos T_L).le
    linarith

end LocalExactness

section UnitLinearForms

variable {E : Type} [Field E] [NumberField E]

/-- The `p`-adic weight embedding `E →+* ℂ_[p]` sending `y ↦ ιₚ (star (T_E.Φ τ y))`,
matching `New.weightEmbedding`. -/
def weightEmbeddingOf (T_E : CMTypeDatum E) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (τ : InfinitePlace E) : E →+* ℂ_[p] :=
  New.ιₚ.comp (ComplexEmbedding.conjugate (T_E.Φ τ))

omit [NumberField E] in
@[simp]
lemma weightEmbeddingOf_apply (T_E : CMTypeDatum E) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (τ : InfinitePlace E) (y : E) :
    weightEmbeddingOf T_E τ y = New.ιₚ (star (T_E.Φ τ y)) := rfl

omit [NumberField E] in
/-- Helper: `y ∈ I → y ^ k ∈ I ^ k` for fractional ideals. -/
private lemma pow_mem_pow_fractionalIdeal {I : FractionalIdeal (𝓞 E)⁰ E} {y : E} (hy : y ∈ I)
    (k : ℕ) : y ^ k ∈ I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mpr ⟨1, map_one _⟩
  | succ k ih => rw [pow_succ, pow_succ]; exact FractionalIdeal.mul_mem_mul ih hy

/-- Principal generator `lam0 ∈ Eˣ` of `Λ ^ h_E` (where `h_E = |Cl(E)|`), used to define the
canonical global per-place scale `ρ_τ`. -/
lemma exists_pow_classNumber_principal (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    ∃ lam0 : Eˣ,
      ((Λ ^ Fintype.card (ClassGroup (𝓞 E)) : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
        FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (lam0 : E) := by
  have h1 : ClassGroup.mk E (Λ ^ Fintype.card (ClassGroup (𝓞 E))) = 1 := by
    rw [map_pow, pow_card_eq_one]
  rw [ClassGroup.mk_eq_one_iff (R := 𝓞 E) (K := E)] at h1
  obtain ⟨a, ha⟩ := h1
  have ha_eq : ((Λ ^ Fintype.card (ClassGroup (𝓞 E)) : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
      FractionalIdeal (𝓞 E)⁰ E) = FractionalIdeal.spanSingleton (𝓞 E)⁰ a := by
    ext x
    have hx := congrArg (x ∈ ·) ha
    simp only [FractionalIdeal.mem_coeToSubmodule, Submodule.mem_span_singleton,
      FractionalIdeal.mem_spanSingleton] at hx ⊢
    exact eq_iff_iff.mp hx
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha_eq
    exact Units.ne_zero _ ha_eq
  exact ⟨Units.mk0 a ha0, ha_eq⟩

/-- The chosen principal generator `lam0 ∈ Eˣ` of `Λ ^ |Cl(E)|`. -/
def idealPowerGen (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) : Eˣ :=
  (exists_pow_classNumber_principal Λ).choose

lemma idealPowerGen_spec (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
    ((Λ ^ Fintype.card (ClassGroup (𝓞 E)) : (FractionalIdeal (𝓞 E)⁰ E)ˣ) :
      FractionalIdeal (𝓞 E)⁰ E) =
    FractionalIdeal.spanSingleton (𝓞 E)⁰ (idealPowerGen Λ : E) :=
  (exists_pow_classNumber_principal Λ).choose_spec

/-- **Global per-place scale `ρ_τ`:**
Defined once globally (independent of `p` and `ιₚ`) as an `h_E`-th root of
`(conj (T_E.Φ τ lam0))⁻¹`, where `Λ^{h_E} = (lam0)`. -/
def perPlaceScale (T_E : CMTypeDatum E) (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (τ : InfinitePlace E) : ℂ :=
  Complex.exp (Complex.log ((star (T_E.Φ τ (idealPowerGen Λ : E)))⁻¹) /
    (Fintype.card (ClassGroup (𝓞 E)) : ℂ))

lemma perPlaceScale_pow_classNumber (T_E : CMTypeDatum E) (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (τ : InfinitePlace E) :
    perPlaceScale T_E Λ τ ^ Fintype.card (ClassGroup (𝓞 E)) =
      (star (T_E.Φ τ (idealPowerGen Λ : E)))⁻¹ := by
  have hh_ne : (Fintype.card (ClassGroup (𝓞 E)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  have hphi_ne : T_E.Φ τ (idealPowerGen Λ : E) ≠ 0 := by
    rw [← map_zero (T_E.Φ τ)]
    exact (T_E.Φ τ).injective.ne (idealPowerGen Λ).ne_zero
  have hgen_ne : (star (T_E.Φ τ (idealPowerGen Λ : E)))⁻¹ ≠ 0 :=
    inv_ne_zero (star_ne_zero.mpr hphi_ne)
  rw [perPlaceScale, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hh_ne, Complex.exp_log hgen_ne]

/-- **`HasUnitLinearForm` over `𝓞 L`:**
`y ∈ E` satisfies `HasUnitLinearFormOL T_E Λ p y` at `[New.PadicPlace p]` if
`‖ιₚ (ρ_τ · conj (T_E.Φ τ y))‖ = 1` for every `τ : InfinitePlace E`. -/
def HasUnitLinearFormOL (T_E : CMTypeDatum E) (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (y : E) : Prop :=
  ∀ τ : InfinitePlace E, ‖New.ιₚ (perPlaceScale T_E Λ τ * star (T_E.Φ τ y))‖ = 1

/-- Key power identity: `‖ιₚ (ρ_τ * star (Φ_τ y))‖ ^ h_E = ‖weightEmbeddingOf T_E τ (lam0⁻¹ * y^h_E)‖`. -/
lemma norm_perPlaceScale_mul_conj_pow (T_E : CMTypeDatum E) (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace E) (y : E) :
    ‖New.ιₚ (perPlaceScale T_E Λ τ * star (T_E.Φ τ y))‖ ^ Fintype.card (ClassGroup (𝓞 E)) =
      ‖weightEmbeddingOf T_E τ ((idealPowerGen Λ : E)⁻¹ * y ^ Fintype.card (ClassGroup (𝓞 E)))‖ := by
  rw [← norm_pow, ← map_pow, mul_pow, perPlaceScale_pow_classNumber]
  simp only [weightEmbeddingOf_apply, map_mul, map_inv₀, map_pow]

/-- **`p`-integrality of pulled-back linear forms:**
Every vector `y ∈ Λ` satisfies `‖ιₚ (ρ_τ · conj (T_E.Φ τ y))‖ ≤ 1` for EVERY prime `p`,
EVERY `ιₚ`, and EVERY `τ : InfinitePlace E`. -/
theorem norm_perPlaceScale_mul_conj_le_one (T_E : CMTypeDatum E) (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    {p : ℕ} [Fact p.Prime] [New.PadicPlace p] (τ : InfinitePlace E) {y : E}
    (hy : y ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E)) :
    ‖New.ιₚ (perPlaceScale T_E Λ τ * star (T_E.Φ τ y))‖ ≤ 1 := by
  set h := Fintype.card (ClassGroup (𝓞 E))
  have hh_pos : 0 < h := Fintype.card_pos
  have hyh : y ^ h ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (idealPowerGen Λ : E) := by
    rw [← idealPowerGen_spec Λ, Units.val_pow_eq_pow_val]
    exact pow_mem_pow_fractionalIdeal hy h
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 E)⁰).mp hyh
  have hratio : (idealPowerGen Λ : E)⁻¹ * y ^ h = (a : E) := by
    have hgen_ne : (idealPowerGen Λ : E) ≠ 0 := (idealPowerGen Λ).ne_zero
    rw [← ha]
    change (idealPowerGen Λ : E)⁻¹ * ((a : E) * (idealPowerGen Λ : E)) = (a : E)
    field_simp [hgen_ne]
  have hpow_le : ‖New.ιₚ (perPlaceScale T_E Λ τ * star (T_E.Φ τ y))‖ ^ h ≤ 1 := by
    rw [norm_perPlaceScale_mul_conj_pow, hratio]
    have heq := New.isEquiv_placeOfEmb (weightEmbeddingOf T_E τ)
    have hle : (New.placeOfEmb (weightEmbeddingOf T_E τ)).valuation E (a : E) ≤ 1 :=
      (New.placeOfEmb (weightEmbeddingOf T_E τ)).valuation_le_one a
    have h1 : ‖weightEmbeddingOf T_E τ (a : E)‖₊ ≤ 1 := heq.le_one_iff_le_one.mpr hle
    exact_mod_cast h1
  by_contra hgt
  push Not at hgt
  have hgt_pow : (1 : ℝ) < ‖New.ιₚ (perPlaceScale T_E Λ τ * star (T_E.Φ τ y))‖ ^ h :=
    one_lt_pow₀ hgt hh_pos.ne'
  linarith

/-- **Valuation characterization of `HasUnitLinearFormOL`:**
`HasUnitLinearFormOL T_E Λ p y` holds iff at every `τ : InfinitePlace E`, letting
`w = placeOfEmb (weightEmbeddingOf T_E τ)`, we have `w.valuation E (lam0⁻¹ * y ^ h_E) = 1`. -/
theorem hasUnitLinearFormOL_iff_valuation_eq (T_E : CMTypeDatum E)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {p : ℕ} [Fact p.Prime] [New.PadicPlace p] (y : E) :
    HasUnitLinearFormOL T_E Λ p y ↔
      ∀ τ : InfinitePlace E,
        (New.placeOfEmb (weightEmbeddingOf T_E τ)).valuation E
          ((idealPowerGen Λ : E)⁻¹ * y ^ Fintype.card (ClassGroup (𝓞 E))) = 1 := by
  set h := Fintype.card (ClassGroup (𝓞 E))
  have hh_ne : h ≠ 0 := Fintype.card_pos.ne'
  refine forall_congr' fun τ ↦ ?_
  have h1 : ‖New.ιₚ (perPlaceScale T_E Λ τ * star (T_E.Φ τ y))‖ = 1 ↔
      ‖New.ιₚ (perPlaceScale T_E Λ τ * star (T_E.Φ τ y))‖ ^ h = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hh_ne).symm
  rw [h1, norm_perPlaceScale_mul_conj_pow]
  have heq : ‖weightEmbeddingOf T_E τ ((idealPowerGen Λ : E)⁻¹ * y ^ h)‖₊ = 1 ↔
      (New.placeOfEmb (weightEmbeddingOf T_E τ)).valuation E
        ((idealPowerGen Λ : E)⁻¹ * y ^ h) = 1 :=
    (New.isEquiv_placeOfEmb (weightEmbeddingOf T_E τ)).eq_one_iff_eq_one
  rw [← coe_nnNorm, NNReal.coe_eq_one]
  exact heq

/-- **Sufficient ideal condition for `HasUnitLinearFormOL` at ALL `p`-adic places simultaneously:**
If `Λ * 𝔔 = (y)` for an integral ideal `𝔔` coprime to every prime `w ∣ p` of `E`, then `y ∈ Λ`
and `HasUnitLinearFormOL T_E Λ p y` holds for EVERY `[New.PadicPlace p]`. -/
lemma hasUnitLinearFormOL_of_mul_coprime_ideal (T_E : CMTypeDatum E)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {p : ℕ} [Fact p.Prime]
    {𝔔 : Ideal (𝓞 E)} (h𝔔_cop : ∀ w : New.FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → ¬ (𝔔 ≤ w.asIdeal))
    {y : E}
    (hprod : (Λ : FractionalIdeal (𝓞 E)⁰ E) * (𝔔 : FractionalIdeal (𝓞 E)⁰ E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ y) :
    y ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E) ∧
      ∀ [New.PadicPlace p], HasUnitLinearFormOL T_E Λ p y := by
  have hy_mem : y ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E) := by
    have hle : FractionalIdeal.spanSingleton (𝓞 E)⁰ y ≤ (Λ : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [← hprod]
      calc (Λ : FractionalIdeal (𝓞 E)⁰ E) * (𝔔 : FractionalIdeal (𝓞 E)⁰ E)
          ≤ (Λ : FractionalIdeal (𝓞 E)⁰ E) * 1 :=
            FractionalIdeal.mul_le.mpr fun a ha b hb ↦
              FractionalIdeal.mul_mem_mul ha (FractionalIdeal.coeIdeal_le_one (I := 𝔔) hb)
        _ = (Λ : FractionalIdeal (𝓞 E)⁰ E) := mul_one _
    exact hle (FractionalIdeal.mem_spanSingleton_self (𝓞 E)⁰ y)
  refine ⟨hy_mem, ?_⟩
  intro _
  rw [hasUnitLinearFormOL_iff_valuation_eq]
  intro τ
  set w := New.placeOfEmb (weightEmbeddingOf T_E τ)
  set h := Fintype.card (ClassGroup (𝓞 E))
  have hpw : (p : 𝓞 E) ∈ w.asIdeal := New.natCast_mem_placeOfEmb (weightEmbeddingOf T_E τ)
  have hnotle : ¬ (𝔔 ≤ w.asIdeal) := h𝔔_cop w hpw
  obtain ⟨q, hq𝔔, hqw⟩ : ∃ q ∈ 𝔔, q ∉ w.asIdeal := IsConcreteLE.not_le_iff_exists.mp hnotle
  -- From `Λ * 𝔔 = (y)`, taking `h`-th powers gives `(lam0) * 𝔔^h = (y^h)`.
  have hpow_eq : FractionalIdeal.spanSingleton (𝓞 E)⁰ (idealPowerGen Λ : E) *
      ((𝔔 : FractionalIdeal (𝓞 E)⁰ E) ^ h) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (y ^ h) := by
    rw [← idealPowerGen_spec Λ, Units.val_pow_eq_pow_val, ← mul_pow, hprod, map_pow]
  -- Upper bound `w.valuation E (lam0⁻¹ * y^h) ≤ 1` since `y ∈ Λ`.
  have hle1 : w.valuation E ((idealPowerGen Λ : E)⁻¹ * y ^ h) ≤ 1 := by
    have hyh : y ^ h ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (idealPowerGen Λ : E) := by
      rw [← idealPowerGen_spec Λ, Units.val_pow_eq_pow_val]
      exact pow_mem_pow_fractionalIdeal hy_mem h
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 E)⁰).mp hyh
    have hgen_ne : (idealPowerGen Λ : E) ≠ 0 := (idealPowerGen Λ).ne_zero
    have hrat : (idealPowerGen Λ : E)⁻¹ * y ^ h = (a : E) := by
      rw [← ha]; change (idealPowerGen Λ : E)⁻¹ * ((a : E) * (idealPowerGen Λ : E)) = (a : E)
      field_simp [hgen_ne]
    rw [hrat]
    exact w.valuation_le_one a
  -- Lower bound `1 ≤ w.valuation E (lam0⁻¹ * y^h)` via `q^h * lam0 ∈ (y^h)`.
  have hge1 : 1 ≤ w.valuation E ((idealPowerGen Λ : E)⁻¹ * y ^ h) := by
    have hq_coe : (q : E) ∈ (𝔔 : FractionalIdeal (𝓞 E)⁰ E) :=
      (FractionalIdeal.mem_coeIdeal (𝓞 E)⁰).mpr ⟨q, hq𝔔, rfl⟩
    have hqh_mem : (q : E) ^ h ∈ (𝔔 : FractionalIdeal (𝓞 E)⁰ E) ^ h :=
      pow_mem_pow_fractionalIdeal hq_coe h
    have hlam_mem : (idealPowerGen Λ : E) ∈
        FractionalIdeal.spanSingleton (𝓞 E)⁰ (idealPowerGen Λ : E) :=
      FractionalIdeal.mem_spanSingleton_self (𝓞 E)⁰ (idealPowerGen Λ : E)
    have hq_mem : (q : E) ^ h * (idealPowerGen Λ : E) ∈
        FractionalIdeal.spanSingleton (𝓞 E)⁰ (y ^ h) := by
      rw [← hpow_eq, mul_comm ((q : E) ^ h)]
      exact FractionalIdeal.mul_mem_mul hlam_mem hqh_mem
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 E)⁰).mp hq_mem
    have hgen_ne : (idealPowerGen Λ : E) ≠ 0 := (idealPowerGen Λ).ne_zero
    have heq : (q : E) ^ h = (b : E) * ((idealPowerGen Λ : E)⁻¹ * y ^ h) := by
      have hb' : (b : E) * y ^ h = (q : E) ^ h * (idealPowerGen Λ : E) := hb
      calc (q : E) ^ h = ((q : E) ^ h * (idealPowerGen Λ : E)) * (idealPowerGen Λ : E)⁻¹ := by
              field_simp [hgen_ne]
        _ = ((b : E) * y ^ h) * (idealPowerGen Λ : E)⁻¹ := by rw [← hb']
        _ = (b : E) * ((idealPowerGen Λ : E)⁻¹ * y ^ h) := by ring
    have hwq : w.valuation E ((q : E) ^ h) = 1 := by
      rw [map_pow, show (q : E) = algebraMap (𝓞 E) E q from rfl,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff).mpr hqw, one_pow]
    have hwb : w.valuation E (b : E) ≤ 1 := w.valuation_le_one b
    rw [heq, map_mul] at hwq
    calc (1 : WithZero (Multiplicative ℤ))
        = w.valuation E (b : E) * w.valuation E ((idealPowerGen Λ : E)⁻¹ * y ^ h) := hwq.symm
      _ ≤ 1 * w.valuation E ((idealPowerGen Λ : E)⁻¹ * y ^ h) := by gcongr
      _ = w.valuation E ((idealPowerGen Λ : E)⁻¹ * y ^ h) := one_mul _
  exact le_antisymm hle1 hge1

/-- **Universal finite seed set `U ⊂ Λ` covering ALL primes `p` and ALL `p`-adic places `ιₚ`:**
For every fractional ideal `Λ` of `E` containing `𝓞 E` (`1 ≤ Λ`), there exists a finite set
`U : Finset E` contained in `Λ` such that for EVERY prime `p` and EVERY `[New.PadicPlace p]`,
some `u ∈ U` satisfies `HasUnitLinearFormOL T_E Λ p u`. -/
theorem exists_universal_unitLinearForm_seeds (T_E : CMTypeDatum E)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (h1 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≤ Λ) :
    ∃ U : Finset E, (∀ u ∈ U, u ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E)) ∧
      ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p], ∃ u ∈ U, HasUnitLinearFormOL T_E Λ p u := by
  classical
  -- Step 1: Write `idealPowerGen Λ = a / b` (`a, b ∈ 𝓞 E \ {0}`); every prime `p` outside
  -- `(absNorm (a) * absNorm (b)).primeFactors` has `w.valuation E λ₀ = 1` for all `w ∣ p`,
  -- so `1 ∈ Λ` satisfies `HasUnitLinearFormOL T_E Λ p 1`!
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (idealPowerGen Λ : E)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_div] at hab
    exact (idealPowerGen Λ).ne_zero hab.symm
  have ha_ne : Ideal.span {a} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha0
  have hb_ne : Ideal.span {b} ≠ ⊥ := by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hb0
  let N_bad : ℕ := Ideal.absNorm (Ideal.span {a}) * Ideal.absNorm (Ideal.span {b})
  have hN_bad_ne : N_bad ≠ 0 :=
    mul_ne_zero ((Ideal.absNorm_ne_zero_iff _).mpr (Ideal.finiteQuotientOfFreeOfNeBot _ ha_ne))
      ((Ideal.absNorm_ne_zero_iff _).mpr (Ideal.finiteQuotientOfFreeOfNeBot _ hb_ne))
  let S_bad : Finset ℕ := N_bad.primeFactors
  have h1_good (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (hp_not : p ∉ S_bad) :
      HasUnitLinearFormOL T_E Λ p 1 := by
    rw [hasUnitLinearFormOL_iff_valuation_eq]
    intro τ
    set w := New.placeOfEmb (weightEmbeddingOf T_E τ)
    have hpw : (p : 𝓞 E) ∈ w.asIdeal := New.natCast_mem_placeOfEmb (weightEmbeddingOf T_E τ)
    have hnot_a : a ∉ w.asIdeal := by
      intro hmem
      have hna : (Ideal.absNorm (Ideal.span {a}) : 𝓞 E) ∈ w.asIdeal :=
        (Ideal.span_singleton_le_iff_mem _).mpr hmem (Ideal.absNorm_mem (Ideal.span {a}))
      have hp_dvd : p ∣ Ideal.absNorm (Ideal.span {a}) :=
        (New.FinPlace.natCast_mem_iff_dvd w hpw).mp hna
      exact hp_not (Nat.mem_primeFactors.mpr ⟨Fact.out, dvd_mul_of_dvd_left hp_dvd _, hN_bad_ne⟩)
    have hnot_b : b ∉ w.asIdeal := by
      intro hmem
      have hnb : (Ideal.absNorm (Ideal.span {b}) : 𝓞 E) ∈ w.asIdeal :=
        (Ideal.span_singleton_le_iff_mem _).mpr hmem (Ideal.absNorm_mem (Ideal.span {b}))
      have hp_dvd : p ∣ Ideal.absNorm (Ideal.span {b}) :=
        (New.FinPlace.natCast_mem_iff_dvd w hpw).mp hnb
      exact hp_not (Nat.mem_primeFactors.mpr ⟨Fact.out, dvd_mul_of_dvd_right hp_dvd _, hN_bad_ne⟩)
    have hwa : w.valuation E (algebraMap (𝓞 E) E a) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact hnot_a
    have hwb : w.valuation E (algebraMap (𝓞 E) E b) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
      exact hnot_b
    rw [one_pow, mul_one, map_inv₀, ← hab, map_div₀, hwa, hwb, div_one, inv_one]
  -- Step 2: For each `p ∈ S_bad`, use `exists_prime_in_rayClass_notMem (Modulus.one E)` to pick
  -- a prime `𝔔_p` coprime to `p` in class `[Λ]⁻¹`, yielding `u_p ∈ Λ` with `Λ * 𝔔_p = (u_p)`.
  have hbad_vec (p : ℕ) (hp : p ∈ S_bad) :
      ∃ u : E, u ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E) ∧
        ∀ [Fact p.Prime] [New.PadicPlace p], HasUnitLinearFormOL T_E Λ p u := by
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_ne_bot : Ideal.span {(p : 𝓞 E)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hp_prime.ne_zero
    let fac_p : Finset (Ideal (𝓞 E)) :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 E)})).toFinset
    have hfac_p (P : Ideal (𝓞 E)) (hP : P ∈ fac_p) : P.IsPrime ∧ P ≠ ⊥ := by
      have hmem := Multiset.mem_toFinset.mp hP
      have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P hmem
      exact ⟨Ideal.isPrime_of_prime hpr, fun hbot ↦ hpr.ne_zero (by rw [Ideal.zero_eq_bot]; exact hbot)⟩
    let Sp : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :=
      fac_p.attach.image fun P ↦ ⟨P.1, (hfac_p P.1 P.2).1, (hfac_p P.1 P.2).2⟩
    have hSp_mem (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (hpw : (p : 𝓞 E) ∈ w.asIdeal) :
        w ∈ Sp := by
      have hdvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 E)} := Ideal.dvd_span_singleton.mpr hpw
      have hnz : (Ideal.span {(p : 𝓞 E)} : Ideal (𝓞 E)) ≠ 0 := by rwa [Ideal.zero_eq_bot]
      obtain ⟨Q, hQ_mem, hQ_ass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hnz w.prime.irreducible hdvd
      have hQw : Q = w.asIdeal := associated_iff_eq.mp hQ_ass.symm
      simp only [Sp, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨Q, Multiset.mem_toFinset.mpr hQ_mem, IsDedekindDomain.HeightOneSpectrum.ext hQw⟩
    let c_target : TauCeti.GlobalNumberFields.RayClassGroup (TauCeti.GlobalNumberFields.Modulus.one E) :=
      TauCeti.GlobalNumberFields.oneEquivClassGroup.symm (ClassGroup.mk E Λ)⁻¹
    obtain ⟨𝔔, hcop, h𝔔_notSp, -, h𝔔_cls⟩ :=
      exists_prime_in_rayClass_notMem (TauCeti.GlobalNumberFields.Modulus.one E) c_target Sp
    have hcls_eq : ClassGroup.mk E Λ *
        ClassGroup.mk E (FractionalIdeal.mk0 E
          ⟨𝔔.asIdeal, by rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact 𝔔.ne_bot⟩) = 1 := by
      have h1 := congrArg TauCeti.GlobalNumberFields.oneEquivClassGroup h𝔔_cls
      rw [TauCeti.GlobalNumberFields.oneEquivClassGroup_idealClass,
        MulEquiv.apply_symm_apply] at h1
      rw [← ClassGroup.mk_mk0 E] at h1
      have hmk_eq : ClassGroup.mk E (FractionalIdeal.mk0 E
          ⟨𝔔.asIdeal, by rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot]; exact 𝔔.ne_bot⟩) =
          (ClassGroup.mk E Λ)⁻¹ := by
        convert h1 using 2
        exact congrArg (FractionalIdeal.mk0 E)
          (Subtype.ext (TauCeti.GlobalNumberFields.integralIdealsPrimeToOneEquiv_apply_coe
            ⟨𝔔.asIdeal, hcop⟩).symm)
      rw [hmk_eq, mul_inv_cancel]
    rw [← map_mul, ClassGroup.mk_eq_one_iff (R := 𝓞 E) (K := E)] at hcls_eq
    obtain ⟨u, hu⟩ := hcls_eq
    have hprod : (Λ : FractionalIdeal (𝓞 E)⁰ E) * (𝔔.asIdeal : FractionalIdeal (𝓞 E)⁰ E) =
        FractionalIdeal.spanSingleton (𝓞 E)⁰ u := by
      ext x
      have hx := congrArg (x ∈ ·) hu
      simp only [Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeToSubmodule,
        Submodule.mem_span_singleton, FractionalIdeal.mem_spanSingleton] at hx ⊢
      exact eq_iff_iff.mp hx
    have h𝔔_cop : ∀ w : New.FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → ¬ (𝔔.asIdeal ≤ w.asIdeal) := by
      intro w hpw hle
      have hEq : 𝔔 = w := IsDedekindDomain.HeightOneSpectrum.ext
        (𝔔.isMaximal.eq_of_le w.isPrime.ne_top hle)
      exact h𝔔_notSp (hEq ▸ hSp_mem w hpw)
    obtain ⟨hu_mem, hu_unit⟩ := hasUnitLinearFormOL_of_mul_coprime_ideal T_E Λ h𝔔_cop hprod
    refine ⟨u, hu_mem, ?_⟩
    intro _ _
    exact hu_unit
  choose u_bad hu_bad_mem hu_bad_unit using fun p : S_bad ↦ hbad_vec p.1 p.2
  let U : Finset E := insert (1 : E) (Finset.univ.image u_bad)
  refine ⟨U, fun u hu ↦ ?_, fun p _ _ ↦ ?_⟩
  · simp only [U, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hu
    rcases hu with rfl | ⟨q, rfl⟩
    · exact h1 ((FractionalIdeal.mem_one_iff (𝓞 E)⁰).mpr ⟨1, map_one _⟩)
    · exact hu_bad_mem q
  · by_cases hp : p ∈ S_bad
    · exact ⟨u_bad ⟨p, hp⟩,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩),
        hu_bad_unit ⟨p, hp⟩⟩
    · exact ⟨1, Finset.mem_insert_self 1 _, h1_good p hp⟩

end UnitLinearForms

/-! ## Section 4: Main Tight-Frame Existence Theorems -/

section MainTheorems

variable {L E : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E] [Algebra L E]

/-- **Rayleigh-quotient eigenvalue bounds for Hermitian matrices:**
If `H` is Hermitian with eigenvalues in `[a, b]`, then every unit vector `u` (`∑ i, ‖u i‖^2 = 1`)
satisfies `a ≤ (star u ⬝ᵥ H *ᵥ u).re ≤ b`. -/
private lemma rayleigh_bounds_of_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {a b : ℝ}
    (heig : ∀ r, a ≤ hH.eigenvalues r ∧ hH.eigenvalues r ≤ b)
    (u : ι → ℂ) (hu : ∑ i : ι, ‖u i‖ ^ 2 = 1) :
    a ≤ (star u ⬝ᵥ H *ᵥ u).re ∧ (star u ⬝ᵥ H *ᵥ u).re ≤ b := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let w : ι → ℂ := Uᴴ *ᵥ u
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_unit' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hw_norm : ∑ r : ι, ‖w r‖ ^ 2 = 1 := by
    have h1 : (star w ⬝ᵥ w).re = (star u ⬝ᵥ u).re := by
      have hdot : star w ⬝ᵥ w = star u ⬝ᵥ u := by
        dsimp only [w]
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.conjTranspose_conjTranspose, hU_unit', Matrix.vecMul_one]
      rw [hdot]
    have hre (v : ι → ℂ) : (star v ⬝ᵥ v).re = ∑ i : ι, ‖v i‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [← hre w, h1, hre u, hu]
  have hray : (star u ⬝ᵥ H *ᵥ u).re = ∑ r : ι, hH.eigenvalues r * ‖w r‖ ^ 2 := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hH_eq : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := hspec
    have hdot : star u ⬝ᵥ H *ᵥ u =
        star w ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) *ᵥ w := by
      conv_lhs => rw [hH_eq]
      dsimp only [w]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    rw [hdot, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    rw [show star (w r) * ((hH.eigenvalues r : ℂ) * w r) =
        (hH.eigenvalues r : ℂ) * (w r * star (w r)) by ring,
      Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hray]
  constructor
  · calc a = a * ∑ r : ι, ‖w r‖ ^ 2 := by rw [hw_norm, mul_one]
      _ = ∑ r : ι, a * ‖w r‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ r : ι, hH.eigenvalues r * ‖w r‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (heig r).1 (sq_nonneg _)
  · calc ∑ r : ι, hH.eigenvalues r * ‖w r‖ ^ 2
        ≤ ∑ r : ι, b * ‖w r‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (heig r).2 (sq_nonneg _)
      _ = b * ∑ r : ι, ‖w r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = b := by rw [hw_norm, mul_one]

/-- Entrywise bound on a Hermitian quadratic form: if `∀ i j, ‖H i j‖ ≤ M`, then
`|(star u ⬝ᵥ H *ᵥ u).re| ≤ n * M` for every unit vector `u`. -/
private lemma abs_rayleigh_le_of_entry_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {M : ℝ} (hM : 0 ≤ M) (hH : ∀ i j, ‖H i j‖ ≤ M)
    (u : ι → ℂ) (hu : ∑ i : ι, ‖u i‖ ^ 2 = 1) :
    |(star u ⬝ᵥ H *ᵥ u).re| ≤ (Fintype.card ι : ℝ) * M := by
  have h1 : |(star u ⬝ᵥ H *ᵥ u).re| ≤ ‖star u ⬝ᵥ H *ᵥ u‖ := Complex.abs_re_le_norm _
  have h2 : ‖star u ⬝ᵥ H *ᵥ u‖ ≤ M * (∑ i : ι, ‖u i‖) ^ 2 := by
    rw [dotProduct]
    calc ‖∑ i : ι, star (u i) * (H *ᵥ u) i‖
        ≤ ∑ i : ι, ‖star (u i) * (H *ᵥ u) i‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, ‖u i‖ * (M * ∑ j : ι, ‖u j‖) := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul, norm_star]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [Matrix.mulVec, dotProduct]
          calc ‖∑ j : ι, H i j * u j‖
              ≤ ∑ j : ι, ‖H i j * u j‖ := norm_sum_le _ _
            _ ≤ ∑ j : ι, M * ‖u j‖ := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hH i j) (norm_nonneg _)
            _ = M * ∑ j : ι, ‖u j‖ := (Finset.mul_sum _ _ _).symm
      _ = M * (∑ i : ι, ‖u i‖) ^ 2 := by
          rw [← Finset.sum_mul, sq]; ring
  have hcs : (∑ i : ι, ‖u i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖u i‖ ^ 2 := by
    simpa [one_mul, one_pow] using
      sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ ‖u i‖)
  rw [hu, mul_one] at hcs
  exact h1.trans (h2.trans (by nlinarith))

/-- Norm-squared of an eigenvector from `Matrix.IsHermitian.eigenvectorBasis` is `1`. -/
private lemma sum_sq_norm_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ι) :
    ∑ i : ι, ‖(hH.eigenvectorBasis r).ofLp i‖ ^ 2 = 1 := by
  have h1 : ‖hH.eigenvectorBasis r‖ = 1 := hH.eigenvectorBasis.orthonormal.1 r
  have h2 : ‖hH.eigenvectorBasis r‖ ^ 2 = ∑ i : ι, ‖(hH.eigenvectorBasis r).ofLp i‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis r)
  rw [← h2, h1, one_pow]

/-- **Integral tight frames, base step:**
For EVERY CM extension `E / L`, induced CM type `IsInducedCMType T_L T_E`, and `c₀ ∈ 𝓞 L` with
`c₀ + star c₀ = 1`, there exists an integral `𝓞 L`-tight frame `w : Fin K → E` (`∀ m, IsIntegral ℤ (w m)`)
of positive bound `M₀ > 0` (without assuming unimodularity!). -/
theorem exists_isOLTightFrame_integral {T_L : CMTypeDatum L} {T_E : CMTypeDatum E}
    (hind : IsInducedCMType T_L T_E) {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1) :
    ∃ (M₀ K : ℕ) (w : Fin K → E),
      0 < M₀ ∧
      IsOLTightFrame T_E ((1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L))
        w 1 M₀ := by
  classical
  -- Step 1: Pick an `L`-basis `b` of `E` inside `𝓞 E`.
  let b0 := Module.Free.chooseBasis L E
  let ι := Module.Free.ChooseBasisIndex L E
  have hscale (i : ι) : ∃ N : ℕ, 0 < N ∧ IsIntegral ℤ ((N : E) * b0 i) :=
    exists_pos_nat_mul_isIntegral (b0 i)
  choose Ni hNi_pos hNi_int using hscale
  let b : Module.Basis ι L E := b0.unitsSMul fun i ↦ Units.mk0 (Ni i : L) (Nat.cast_ne_zero.mpr (hNi_pos i).ne')
  have hb_int (i : ι) : IsIntegral ℤ (b i) := by
    have : b i = (Ni i : E) * b0 i := by
      simp [b, Module.Basis.unitsSMul_apply, Algebra.smul_def]
    rw [this]
    exact hNi_int i
  -- Step 2: Integral Gram matrix `G₀_int : Matrix ι ι (𝓞 L)` and adjugate `H₀ := q • G₀_int.adjugate`.
  let G₀_int : Matrix ι ι (𝓞 L) :=
    Matrix.of fun i j ↦ ⟨traceHerm L E (b i) (b j), traceHerm_mem_ringOfIntegers (hb_int i) (hb_int j)⟩
  have hG₀_herm : G₀_intᴴ = G₀_int := by
    apply Matrix.ext; intro i j
    apply RingOfIntegers.coe_injective
    change ((star (G₀_int j i) : 𝓞 L) : L) = traceHerm L E (b i) (b j)
    rw [coe_star_ringOfIntegers]
    exact traceHerm_star_symm (b j) (b i)
  have hG₀_map (φ : InfinitePlace L) :
      G₀_int.map (embOL T_L φ) = (gramMatrix L E b).map (T_L.Φ φ) := by
    ext i j; rfl
  have hG₀_pos (φ : InfinitePlace L) : (G₀_int.map (embOL T_L φ)).PosDef := by
    rw [hG₀_map φ]; exact phi_gramMatrix_posDef hind b φ
  have hdet_ne : G₀_int.det ≠ 0 := by
    obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
    intro h0
    have hpos := (hG₀_pos φ).det_pos
    have hmap : (G₀_int.map (embOL T_L φ)).det = embOL T_L φ G₀_int.det :=
      ((embOL T_L φ).map_det G₀_int).symm
    rw [hmap, h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdet_star : star G₀_int.det = G₀_int.det := by
    rw [← Matrix.det_conjTranspose, hG₀_herm]
  have hspan_ne : Ideal.span {G₀_int.det} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hdet_ne
  let D₀ : ℕ := Ideal.absNorm (Ideal.span {G₀_int.det})
  have hD₀_pos : 0 < D₀ :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff _).mpr (Ideal.finiteQuotientOfFreeOfNeBot _ hspan_ne))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {G₀_int.det}))
  have hq_star : star q = q := by
    apply mul_left_cancel₀ hdet_ne
    have h1 := congrArg star hq
    rw [star_natCast, star_mul', hdet_star] at h1
    linear_combination hq - h1
  let H₀ : Matrix ι ι (𝓞 L) := q • G₀_int.adjugate
  have hH₀_herm : H₀ᴴ = H₀ := by
    apply Matrix.ext; intro i j
    simp only [H₀, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul', hq_star]
    congr 1
    have hadj : G₀_int.adjugateᴴ = G₀_int.adjugate := by
      rw [Matrix.adjugate_conjTranspose, hG₀_herm]
    exact congrFun (congrFun hadj i) j
  have hG₀H₀ : G₀_int * H₀ = (D₀ : 𝓞 L) • (1 : Matrix ι ι (𝓞 L)) := by
    dsimp only [H₀]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm q, ← hq]
  have hH₀G₀ : H₀ * G₀_int = (D₀ : 𝓞 L) • (1 : Matrix ι ι (𝓞 L)) := by
    dsimp only [H₀]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm q, ← hq]
  -- Step 3: `H₀_φ` is positive definite at every `φ`!
  have hH₀_pos (φ : InfinitePlace L) : (H₀.map (embOL T_L φ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_map_embOL T_L φ hH₀_herm, fun v hv ↦ ?_⟩
    have hD₀C : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀_pos
    have hD₀_ne : (D₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
    have hGH_φ : G₀_int.map (embOL T_L φ) * H₀.map (embOL T_L φ) = (D₀ : ℂ) • 1 := by
      have h1 : (G₀_int * H₀).map (embOL T_L φ) = G₀_int.map (embOL T_L φ) * H₀.map (embOL T_L φ) := by
        ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
      rw [← h1, hG₀H₀]
      ext i j; by_cases h : i = j <;> simp [h]
    let w : ι → ℂ := (H₀.map (embOL T_L φ)) *ᵥ v
    have hGw : (G₀_int.map (embOL T_L φ)) *ᵥ w = (D₀ : ℂ) • v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hGH_φ, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, Matrix.mulVec_zero] at hGw
      exact hv ((smul_eq_zero.mp hGw.symm).resolve_left hD₀_ne)
    have hdot_eq : star v ⬝ᵥ (H₀.map (embOL T_L φ)) *ᵥ v =
        ((D₀ : ℂ)⁻¹) * (star w ⬝ᵥ (G₀_int.map (embOL T_L φ)) *ᵥ w) := by
      have h1 : (D₀ : ℂ) * (star v ⬝ᵥ w) = star w ⬝ᵥ (G₀_int.map (embOL T_L φ)) *ᵥ w := by
        calc (D₀ : ℂ) * (star v ⬝ᵥ w)
            = star ((D₀ : ℂ) • v) ⬝ᵥ w := by
              rw [star_smul, Complex.star_def, Complex.conj_natCast, smul_dotProduct, smul_eq_mul]
          _ = star ((G₀_int.map (embOL T_L φ)) *ᵥ w) ⬝ᵥ w := by rw [hGw]
          _ = star w ⬝ᵥ (G₀_int.map (embOL T_L φ)) *ᵥ w := by
              rw [Matrix.star_mulVec, (hG₀_pos φ).isHermitian.eq, ← Matrix.dotProduct_mulVec]
      change star v ⬝ᵥ w = _
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hD₀_ne, one_mul]
    have hpos_w := (Matrix.posDef_iff_dotProduct_mulVec.mp (hG₀_pos φ)).2 hw_ne
    rw [hdot_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simpa [Complex.lt_def, Complex.mul_re, Complex.mul_im] using
      ⟨mul_pos (inv_pos.mpr hD₀C) (Complex.lt_def.mp hpos_w).1,
        Or.inr (Complex.lt_def.mp hpos_w).2.symm⟩
  -- Step 4: Scale `H₀` by a large positive integer `k` so `exists_hermitian_sum_rankOne_over_OL` applies!
  obtain ⟨C_L, hCL_pos, hdecomp⟩ := exists_hermitian_sum_rankOne_over_OL T_L hc₀
  have hne_pair : (Finset.univ : Finset (InfinitePlace L × ι)).Nonempty := by
    obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
    have hne_ι : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      have h0 : Module.finrank L E = 0 := by rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero]
      exact Module.finrank_pos.ne' h0
    obtain ⟨r⟩ := hne_ι
    exact ⟨(φ, r), Finset.mem_univ _⟩
  let η_min : ℝ := Finset.univ.inf' hne_pair fun p : InfinitePlace L × ι ↦
    (isHermitian_map_embOL T_L p.1 hH₀_herm).eigenvalues p.2
  let η_max : ℝ := Finset.univ.sup' hne_pair fun p : InfinitePlace L × ι ↦
    (isHermitian_map_embOL T_L p.1 hH₀_herm).eigenvalues p.2
  have hη_min_pos : 0 < η_min := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact (hH₀_pos p.1).eigenvalues_pos p.2
  have hη_bounds (φ : InfinitePlace L) (r : ι) :
      η_min ≤ (isHermitian_map_embOL T_L φ hH₀_herm).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ hH₀_herm).eigenvalues r ≤ η_max :=
    ⟨Finset.inf'_le (f := fun p : InfinitePlace L × ι ↦
        (isHermitian_map_embOL T_L p.1 hH₀_herm).eigenvalues p.2) (Finset.mem_univ (φ, r)),
      Finset.le_sup' (f := fun p : InfinitePlace L × ι ↦
        (isHermitian_map_embOL T_L p.1 hH₀_herm).eigenvalues p.2) (Finset.mem_univ (φ, r))⟩
  have hη_max_pos : 0 < η_max := by
    obtain ⟨p, _⟩ := hne_pair
    exact lt_of_lt_of_le hη_min_pos ((hη_bounds p.1 p.2).1.trans (hη_bounds p.1 p.2).2)
  set n : ℕ := Fintype.card ι
  -- Choose `k : ℕ` large enough that `C_L * (1 + n^2 * √(k * η_max) + n^2) ≤ k * η_min`.
  let A_lin : ℝ := C_L * (1 + (n : ℝ) ^ 2)
  let B_sqrt : ℝ := C_L * (n : ℝ) ^ 2 * Real.sqrt η_max
  let k : ℕ := max 1 (⌈(2 * A_lin / η_min) + (2 * B_sqrt / η_min) ^ 2⌉₊ + 1)
  have hk_pos : 0 < k := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk_real : (2 * A_lin / η_min) + (2 * B_sqrt / η_min) ^ 2 ≤ (k : ℝ) := by
    have h1 : ⌈(2 * A_lin / η_min) + (2 * B_sqrt / η_min) ^ 2⌉₊ ≤ k :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let G_scaled : Matrix ι ι (𝓞 L) := (k : 𝓞 L) • H₀
  have hGs_herm : G_scaledᴴ = G_scaled := by
    simp only [G_scaled, Matrix.conjTranspose_smul, star_natCast, hH₀_herm]
  have hGs_eig (φ : InfinitePlace L) (r : ι) :
      (k : ℝ) * η_min ≤ (isHermitian_map_embOL T_L φ hGs_herm).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ hGs_herm).eigenvalues r ≤ (k : ℝ) * η_max := by
    have hG_eq : G_scaled.map (embOL T_L φ) = ((k : ℝ) : ℂ) • H₀.map (embOL T_L φ) := by
      ext i j; simp [G_scaled, Matrix.smul_apply]
    let u := ((isHermitian_map_embOL T_L φ hGs_herm).eigenvectorBasis r).ofLp
    have hu : ∑ i : ι, ‖u i‖ ^ 2 = 1 := sum_sq_norm_eigenvectorBasis _ r
    have hray := (isHermitian_map_embOL T_L φ hGs_herm).eigenvalues_eq r
    have hray_rhs : (star u ⬝ᵥ (G_scaled.map (embOL T_L φ)) *ᵥ u).re =
        (k : ℝ) * (star u ⬝ᵥ (H₀.map (embOL T_L φ)) *ᵥ u).re := by
      rw [hG_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [RCLike.re_to_complex] at hray
    change (isHermitian_map_embOL T_L φ hGs_herm).eigenvalues r =
      (star u ⬝ᵥ (G_scaled.map (embOL T_L φ)) *ᵥ u).re at hray
    rw [hray, hray_rhs]
    have hrb := rayleigh_bounds_of_eigenvalues (isHermitian_map_embOL T_L φ hH₀_herm)
      (hη_bounds φ) u hu
    exact ⟨mul_le_mul_of_nonneg_left hrb.1 (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left hrb.2 (Nat.cast_nonneg k)⟩
  have hGs_large : C_L * (1 + (n : ℝ) ^ 2 * Real.sqrt ((k : ℝ) * η_max) + (n : ℝ) ^ 2) ≤
      (k : ℝ) * η_min := by
    have hk_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hA_nn : 0 ≤ A_lin := by positivity
    have hB_nn : 0 ≤ B_sqrt := by positivity
    have hpart1 : A_lin ≤ (k : ℝ) * η_min / 2 := by
      have h1 : 2 * A_lin / η_min ≤ (k : ℝ) := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hk_real
      rw [div_le_iff₀ hη_min_pos] at h1
      linarith
    have hpart2 : B_sqrt * Real.sqrt (k : ℝ) ≤ (k : ℝ) * η_min / 2 := by
      have h1 : (2 * B_sqrt / η_min) ^ 2 ≤ (k : ℝ) :=
        le_trans (le_add_of_nonneg_left (by positivity)) hk_real
      have h2 : 2 * B_sqrt / η_min ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * B_sqrt / η_min)]
        exact Real.sqrt_le_sqrt h1
      have h3 : 2 * B_sqrt ≤ Real.sqrt (k : ℝ) * η_min := (div_le_iff₀ hη_min_pos).mp h2
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (k : ℝ))
      have hsq : Real.sqrt (k : ℝ) * η_min * Real.sqrt (k : ℝ) = (k : ℝ) * η_min := by
        rw [mul_right_comm, Real.mul_self_sqrt hk_R.le]
      linarith
    rw [Real.sqrt_mul hk_R.le]
    have hLHS : C_L * (1 + (n : ℝ) ^ 2 * (Real.sqrt (k : ℝ) * Real.sqrt η_max) + (n : ℝ) ^ 2) =
        A_lin + B_sqrt * Real.sqrt (k : ℝ) := by
      dsimp only [A_lin, B_sqrt]; ring
    linarith
  obtain ⟨K, α, hα⟩ := hdecomp G_scaled hGs_herm ((k : ℝ) * η_min) ((k : ℝ) * η_max)
    (by positivity) hGs_eig hGs_large
  -- Step 5: Define `w m := ∑ j, star (α m j) • b j ∈ 𝓞 E` and verify `IsOLTightFrame` of bound `k * D₀`!
  let w : Fin K → E := fun m ↦ ∑ j : ι, (star (α m j) : L) • b j
  have hw_mem (m : Fin K) :
      w m ∈ (1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L) := by
    change w m ∈ (1 : FractionalIdeal (𝓞 E)⁰ E)
    rw [FractionalIdeal.mem_one_iff]
    have hint : IsIntegral ℤ (w m) := by
      refine IsIntegral.sum _ fun j _ ↦ ?_
      rw [Algebra.smul_def]
      exact ((star (α m j)).isIntegral_coe.algebraMap).mul (hb_int j)
    exact ⟨⟨w m, hint⟩, rfl⟩
  refine ⟨k * D₀, K, w, Nat.mul_pos hk_pos hD₀_pos,
    (isOLTightFrame_iff_gram hind b hw_mem 1 (k * D₀)).mpr fun i j ↦ ?_⟩
  have hdual (m : Fin K) (r : ι) :
      dualCoord L E b (w m) r = ∑ l : ι, (α m l : L) * gramMatrix L E b r l := by
    dsimp only [dualCoord, w]
    rw [traceHerm, star_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change traceHerm L E (b r) (((star (α m l) : 𝓞 L) : L) • b l) = _
    rw [traceHerm_smul_right, coe_star_ringOfIntegers, star_star]
    rfl
  simp only [Pi.one_apply, Nat.cast_one, one_mul, hdual]
  have hsum_α (l₁ l₂ : ι) :
      ∑ m : Fin K, (α m l₁ : L) * star (α m l₂ : L) = ((G_scaled l₁ l₂ : 𝓞 L) : L) := by
    have h1 := congrArg (fun x : 𝓞 L ↦ (x : L)) (hα l₁ l₂).symm
    change algebraMap (𝓞 L) L (∑ m : Fin K, α m l₁ * star (α m l₂)) = _ at h1
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul]
    change (α m l₁ : L) * star (α m l₂ : L) = (α m l₁ : L) * ((star (α m l₂) : 𝓞 L) : L)
    rw [coe_star_ringOfIntegers]
  calc ∑ m : Fin K, (∑ l₁ : ι, (α m l₁ : L) * gramMatrix L E b i l₁) *
          star (∑ l₂ : ι, (α m l₂ : L) * gramMatrix L E b j l₂)
      = ∑ l₁ : ι, ∑ l₂ : ι, gramMatrix L E b i l₁ *
          (∑ m : Fin K, (α m l₁ : L) * star (α m l₂ : L)) * star (gramMatrix L E b j l₂) := by
        have hstep (m : Fin K) :
            (∑ l₁ : ι, (α m l₁ : L) * gramMatrix L E b i l₁) *
                star (∑ l₂ : ι, (α m l₂ : L) * gramMatrix L E b j l₂) =
              ∑ l₁ : ι, ∑ l₂ : ι, gramMatrix L E b i l₁ *
                ((α m l₁ : L) * star (α m l₂ : L)) * star (gramMatrix L E b j l₂) := by
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
          rw [star_mul']; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ l₂ : ι, (∑ l₁ : ι, gramMatrix L E b i l₁ * (G_scaled l₁ l₂ : L)) *
          star (gramMatrix L E b j l₂) := by
        simp_rw [hsum_α]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
        rw [Finset.sum_mul]
    _ = ∑ l₂ : ι, ((k * D₀ : ℕ) : L) * (if i = l₂ then 1 else 0) * gramMatrix L E b l₂ j := by
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
        have hmul_eq : ∑ l₁ : ι, gramMatrix L E b i l₁ * (G_scaled l₁ l₂ : L) =
            ((k * D₀ : ℕ) : L) * (if i = l₂ then 1 else 0) := by
          have h1 : (G₀_int * G_scaled) i l₂ = ((k * D₀ : ℕ) : 𝓞 L) * (if i = l₂ then 1 else 0) := by
            have hmat : G₀_int * G_scaled = ((k * D₀ : ℕ) : 𝓞 L) • 1 := by
              dsimp only [G_scaled]
              rw [Matrix.mul_smul, hG₀H₀, smul_smul, Nat.cast_mul]
            rw [hmat]
            simp [Matrix.one_apply]
          have h2 := congrArg (algebraMap (𝓞 L) L) h1
          rw [Matrix.mul_apply, map_sum, map_mul, map_natCast,
            apply_ite (algebraMap (𝓞 L) L), map_one, map_zero] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [map_mul]
          rfl
        have hsym : star (gramMatrix L E b j l₂) = gramMatrix L E b l₂ j :=
          congrFun (congrFun (gramMatrix_isHermitian b) l₂) j
        rw [hmul_eq, hsym]
    _ = ((k * D₀ : ℕ) : L) * gramMatrix L E b i j := by
        simp [mul_ite]

omit [NumberField E] [IsCMField E] in
/-- **Integral tight frames, tower form:**
For a tower `L ⊆ L₀ ⊆ E` of CM fields with induced CM types `T_L → T_L₀ → T_E` and `c₀ + star c₀ = 1`,
there exists a fixed constant `M₀ > 0` depending ONLY on `(L, L₀, T_L, T_L₀, c₀)` such that for
EVERY `T > 0` and every primitive `T`-th root of unity `ζ ∈ 𝓞 E` generating `E` over `L₀`, there
exists an integral `𝓞 L`-tight frame in `𝓞 E` of bound `M₀ * T`. -/
theorem exists_isOLTightFrame_integral_tower {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
    [Algebra L L₀] [Algebra L₀ E] [IsScalarTower L L₀ E]
    {T_L : CMTypeDatum L} {T_L₀ : CMTypeDatum L₀} {T_E : CMTypeDatum E}
    (hind₁ : IsInducedCMType T_L T_L₀) (hind₂ : IsInducedCMType T_L₀ T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {T : ℕ} (hT : 0 < T) {ζ : E} (hζ : IsPrimitiveRoot ζ T)
    (hgen : ∀ σ τ : InfinitePlace E,
      σ.comap (algebraMap L₀ E) = τ.comap (algebraMap L₀ E) → T_E.Φ σ ζ = T_E.Φ τ ζ → σ = τ) :
    ∃ (M₀ K : ℕ) (w : Fin K × Fin T → E),
      0 < M₀ ∧
      IsOLTightFrame T_E ((1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L))
        w 1 (M₀ * T) := by
  obtain ⟨M₀, K, w₀, hM₀, hw₀⟩ := exists_isOLTightFrame_integral hind₁ hc₀
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral hT
  have hmem (i : Fin K) (j : Fin T) :
      algebraMap L₀ E (w₀ i) * ζ ^ j.val ∈
        (1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L) := by
    change algebraMap L₀ E (w₀ i) * ζ ^ j.val ∈ (1 : FractionalIdeal (𝓞 E)⁰ E)
    rw [FractionalIdeal.mem_one_iff (𝓞 E)⁰]
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 L₀)⁰).mp (hw₀.mem_lattice i)
    have hint : IsIntegral ℤ (algebraMap L₀ E (w₀ i) * ζ ^ j.val) := by
      rw [← ha]
      exact (a.isIntegral_coe.algebraMap).mul (hζ_int.pow j.val)
    exact ⟨⟨_, hint⟩, rfl⟩
  exact ⟨M₀, K, _, hM₀, hw₀.mul_primitiveRoot_pow hind₂ hT hζ hgen hmem⟩

/-- Explicit threshold formula `L₀` parameterized by local multiplier `K_loc_mult ≥ 0`
(`K_loc ≤ K_loc_mult * n`). -/
def effectiveFrameThresholdWithMult (T_L : CMTypeDatum L) {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    (n : ℕ) (K_loc_mult c2_min c2_max lam_m lam_p M_HU_bound : ℝ) : ℕ :=
  let C_L := rankOneConeConst T_L hc₀
  let B_loc := 1 + coveringRadiusBound T_L * c2_max
  let M_err := (n : ℝ) * (M_HU_bound + K_loc_mult * (n : ℝ) * B_loc ^ 2)
  let α_min := lam_m / (2 * c2_max)
  let α_max := 2 * lam_p / c2_min
  let A_lin := C_L * (1 + (n : ℝ) ^ 2)
  let B_sqrt := C_L * (n : ℝ) ^ 2 * Real.sqrt α_max
  max (⌈2 * M_err / lam_m⌉₊ + 1)
    (max (⌈M_err / lam_p⌉₊ + 1) (⌈2 * A_lin / α_min + (2 * B_sqrt / α_min) ^ 2⌉₊ + 1))

/-- Explicit threshold formula `L₀` from `(T_L, c₀, n, c2_min, c2_max, lam_m, lam_p, M_HU_bound)`
for `exists_isOLTightFrame_with_seeds_effective`. -/
def effectiveFrameThreshold (T_L : CMTypeDatum L) {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    (n : ℕ) (c2_min c2_max lam_m lam_p M_HU_bound : ℝ) : ℕ :=
  let C_L := rankOneConeConst T_L hc₀
  let B_loc := 1 + coveringRadiusBound T_L * c2_max
  let M_err := (n : ℝ) * (M_HU_bound + (n : ℝ) * B_loc ^ 2)
  let α_min := lam_m / (2 * c2_max)
  let α_max := 2 * lam_p / c2_min
  let A_lin := C_L * (1 + (n : ℝ) ^ 2)
  let B_sqrt := C_L * (n : ℝ) ^ 2 * Real.sqrt α_max
  max (⌈2 * M_err / lam_m⌉₊ + 1)
    (max (⌈M_err / lam_p⌉₊ + 1) (⌈2 * A_lin / α_min + (2 * B_sqrt / α_min) ^ 2⌉₊ + 1))

/-- Explicit mixed-modulus threshold formula `L₀` for `(D_bad * c_split)^2` (`Odd D_bad`). -/
def effectiveFrameThresholdMixed (T_L : CMTypeDatum L) {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    (n D_bad : ℕ) (c2_min c2_max lam_m lam_p M_HU_bound : ℝ) : ℕ :=
  effectiveFrameThresholdWithMult T_L hc₀ n (mixedRankOneFactor L D_bad : ℝ)
    c2_min c2_max lam_m lam_p M_HU_bound

private theorem exists_isOLTightFrame_of_local_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ)
    (K_loc : ℕ) (K_loc_mult : ℝ)
    (hK_le : (K_loc : ℝ) ≤ K_loc_mult * (Fintype.card ι : ℝ))
    (hloc :
      let G_int : Matrix ι ι (𝓞 L) := gramIntMatrix huni b hb
      let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
        ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
      let H_U : Matrix ι ι (𝓞 L) := H_seeds huni b hb U hU
      let c2_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : InfinitePlace L ↦
        ‖embOL T_L φ c‖ ^ 2
      let B_loc : ℝ := 1 + coveringRadiusBound T_L * c2_max
      ∀ ℓ : ℕ, ∃ (v : Fin K_loc → E) (hv : ∀ j, v j ∈ Λ),
        (∀ i i' : ι, c ^ 2 ∣
          (ℓ : 𝓞 L) * G_int i i' - H_U i i' -
            ∑ j : Fin K_loc, y_int (v j) (hv j) i * star (y_int (v j) (hv j) i')) ∧
        (∀ (j : Fin K_loc) (φ : InfinitePlace L) (i : ι),
          ‖embOL T_L φ (y_int (v j) (hv j) i)‖ ≤ B_loc))
    (c2_min c2_max lam_m lam_p M_HU_bound : ℝ)
    (hc2_min_pos : 0 < c2_min)
    (hc2_bounds : ∀ φ : InfinitePlace L, c2_min ≤ ‖embOL T_L φ c‖ ^ 2 ∧ ‖embOL T_L φ c‖ ^ 2 ≤ c2_max)
    (hlam_m_pos : 0 < lam_m)
    (hlam_bounds : ∀ (φ : InfinitePlace L) (r : ι),
      lam_m ≤ (isHermitian_map_embOL T_L φ (gramIntMatrix_isHermitian huni b hb)).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ (gramIntMatrix_isHermitian huni b hb)).eigenvalues r ≤ lam_p)
    (hM_HU :
      (∑ φ : InfinitePlace L, ∑ i : ι, ∑ j : ι, ‖embOL T_L φ (H_seeds huni b hb U hU i j)‖) ≤
        M_HU_bound) :
    ∀ ℓ : ℕ, effectiveFrameThresholdWithMult T_L hc₀ (Fintype.card ι) K_loc_mult
        c2_min c2_max lam_m lam_p M_HU_bound ≤ ℓ →
      ∃ (K : ℕ) (w : Fin K → E),
        IsOLTightFrame T_E Λ w 1 ℓ ∧ ∀ u ∈ U, ∃ m : Fin K, w m = u := by
  classical
  let G_int : Matrix ι ι (𝓞 L) := gramIntMatrix huni b hb
  let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
    ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
  let H_U : Matrix ι ι (𝓞 L) := H_seeds huni b hb U hU
  have hG_herm : G_intᴴ = G_int := gramIntMatrix_isHermitian huni b hb
  have hHU_herm : H_Uᴴ = H_U := by
    apply Matrix.ext; intro i j
    simp only [H_U, H_seeds, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.of_apply,
      star_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change star (y_int u.1 (hU u.1 u.2) j * star (y_int u.1 (hU u.1 u.2) i)) =
      y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) j)
    rw [star_mul', star_star, mul_comm]
  dsimp only at hloc
  obtain ⟨b_dual, hb_dual⟩ := exists_traceHerm_dualBasis b
  have hne_pair : (Finset.univ : Finset (InfinitePlace L × ι)).Nonempty := by
    obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
    have hne_ι : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      have h0 : Module.finrank L E = 0 := by rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero]
      exact Module.finrank_pos.ne' h0
    obtain ⟨r⟩ := hne_ι
    exact ⟨(φ, r), Finset.mem_univ _⟩
  have hlam_m_le_p : lam_m ≤ lam_p := by
    obtain ⟨p, _⟩ := hne_pair
    exact (hlam_bounds p.1 p.2).1.trans (hlam_bounds p.1 p.2).2
  have hlam_p_pos : 0 < lam_p := lt_of_lt_of_le hlam_m_pos hlam_m_le_p
  have hc_real (φ : InfinitePlace L) : embOL T_L φ (c ^ 2) = ((‖embOL T_L φ c‖ ^ 2 : ℝ) : ℂ) := by
    have hstar_c : star (embOL T_L φ c) = embOL T_L φ c := by
      change star (T_L.Φ φ (c : L)) = T_L.Φ φ (c : L)
      rw [← T_L.map_star, ← coe_star_ringOfIntegers, hc_star]
    rw [sq, map_mul]
    conv_lhs => rhs; rw [← hstar_c]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc_norm_pos (φ : InfinitePlace L) : 0 < ‖embOL T_L φ c‖ ^ 2 :=
    lt_of_lt_of_le hc2_min_pos (hc2_bounds φ).1
  let c2_max_act : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : InfinitePlace L ↦ ‖embOL T_L φ c‖ ^ 2
  have hc2_max_le : c2_max_act ≤ c2_max :=
    Finset.sup'_le Finset.univ_nonempty _ fun φ _ ↦ (hc2_bounds φ).2
  have hc2_max_pos : 0 < c2_max := by
    obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
    exact lt_of_lt_of_le hc2_min_pos ((hc2_bounds φ).1.trans (hc2_bounds φ).2)
  set n : ℕ := Fintype.card ι
  let B_loc_act : ℝ := 1 + coveringRadiusBound T_L * c2_max_act
  let B_loc : ℝ := 1 + coveringRadiusBound T_L * c2_max
  have hBloc_act_pos : 0 < B_loc_act := by
    have h1 := coveringRadiusBound_pos T_L
    have h2 : 0 ≤ c2_max_act := by
      obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
      exact le_trans (hc_norm_pos φ).le (Finset.le_sup' (f := fun ψ : InfinitePlace L ↦ ‖embOL T_L ψ c‖ ^ 2) (Finset.mem_univ φ))
    positivity
  have hBloc_le : B_loc_act ≤ B_loc := by
    dsimp only [B_loc_act, B_loc]
    have := (coveringRadiusBound_pos T_L).le
    gcongr
  let M_HU_act : ℝ := ∑ φ : InfinitePlace L, ∑ i : ι, ∑ j : ι, ‖embOL T_L φ (H_U i j)‖
  have hMHU_act_le : M_HU_act ≤ M_HU_bound := hM_HU
  have hMHU_nn : 0 ≤ M_HU_bound := le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hMHU_act_le
  have hK_mult_nn : 0 ≤ K_loc_mult := by
    have hK_nn : (0 : ℝ) ≤ (K_loc : ℝ) := Nat.cast_nonneg _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hn0 : 0 < n := by
        obtain ⟨⟨φ, r⟩, -⟩ := hne_pair
        exact Fintype.card_pos_iff.mpr ⟨r⟩
      exact Nat.cast_pos.mpr hn0
    nlinarith [mul_le_mul_of_nonneg_left hK_le (inv_pos.mpr hn_pos).le]
  let M_err : ℝ := (n : ℝ) * (M_HU_bound + K_loc_mult * (n : ℝ) * B_loc ^ 2)
  have hMerr_nn : 0 ≤ M_err := by positivity
  let C_L : ℝ := rankOneConeConst T_L hc₀
  have hCL_pos : 0 < C_L := rankOneConeConst_pos T_L hc₀
  let α_min : ℝ := lam_m / (2 * c2_max)
  let α_max : ℝ := 2 * lam_p / c2_min
  have hα_min_pos : 0 < α_min := by positivity
  have hα_max_pos : 0 < α_max := by positivity
  let A_lin : ℝ := C_L * (1 + (n : ℝ) ^ 2)
  let B_sqrt : ℝ := C_L * (n : ℝ) ^ 2 * Real.sqrt α_max
  intro ℓ hℓ
  change max (⌈2 * M_err / lam_m⌉₊ + 1)
    (max (⌈M_err / lam_p⌉₊ + 1) (⌈2 * A_lin / α_min + (2 * B_sqrt / α_min) ^ 2⌉₊ + 1)) ≤ ℓ at hℓ
  have hℓ_R1 : 2 * M_err / lam_m ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hℓ)))
  have hℓ_R2 : M_err / lam_p ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_trans (Nat.le_succ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hℓ))))
  have hℓ_R3 : 2 * A_lin / α_min + (2 * B_sqrt / α_min) ^ 2 ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_trans (Nat.le_succ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hℓ))))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have h1 : 1 ≤ effectiveFrameThresholdWithMult T_L hc₀ n K_loc_mult
        c2_min c2_max lam_m lam_p M_HU_bound :=
      le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (h1.trans hℓ)
  obtain ⟨v, hv_mem, hv_dvd, hv_bound⟩ := hloc ℓ
  let H_loc : Matrix ι ι (𝓞 L) :=
    ∑ j : Fin K_loc, Matrix.of fun i i' ↦ y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i')
  have hHloc_herm : H_locᴴ = H_loc := by
    simp only [H_loc, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext i i'; simp [mul_comm]
  have hquot (i i' : ι) : ∃ g : 𝓞 L,
      (ℓ : 𝓞 L) * G_int i i' - H_U i i' - H_loc i i' = c ^ 2 * g := by
    have hd : c ^ 2 ∣ (ℓ : 𝓞 L) * G_int i i' - H_U i i' - H_loc i i' := by
      simpa only [G_int, gramIntMatrix, H_U, H_seeds, H_loc, y_int,
        Matrix.sum_apply, Matrix.of_apply] using hv_dvd i i'
    exact hd
  choose G₁_fun hG₁_eq using hquot
  let G₁ : Matrix ι ι (𝓞 L) := Matrix.of G₁_fun
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  have hG₁_herm : G₁ᴴ = G₁ := by
    apply Matrix.ext; intro i i'
    apply mul_left_cancel₀ hc2_ne
    have h1 := congrArg star (hG₁_eq i' i)
    simp only [star_sub, star_mul', star_natCast, star_pow, hc_star] at h1
    have hGs : star (G_int i' i) = G_int i i' := congrFun (congrFun hG_herm i) i'
    have hHs : star (H_U i' i) = H_U i i' := congrFun (congrFun hHU_herm i) i'
    have hLs : star (H_loc i' i) = H_loc i i' := congrFun (congrFun hHloc_herm i) i'
    rw [hGs, hHs, hLs] at h1
    change c ^ 2 * star (G₁_fun i' i) = c ^ 2 * G₁_fun i i'
    rw [← hG₁_eq i i']
    linear_combination -h1
  have hG₁_eig (φ : InfinitePlace L) (r : ι) :
      (ℓ : ℝ) * α_min ≤ (isHermitian_map_embOL T_L φ hG₁_herm).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ hG₁_herm).eigenvalues r ≤ (ℓ : ℝ) * α_max := by
    let u := ((isHermitian_map_embOL T_L φ hG₁_herm).eigenvectorBasis r).ofLp
    have hu : ∑ i : ι, ‖u i‖ ^ 2 = 1 := sum_sq_norm_eigenvectorBasis _ r
    have hray := (isHermitian_map_embOL T_L φ hG₁_herm).eigenvalues_eq r
    rw [RCLike.re_to_complex] at hray
    have hmat_eq : ((‖embOL T_L φ c‖ ^ 2 : ℝ) : ℂ) • G₁.map (embOL T_L φ) =
        ((ℓ : ℝ) : ℂ) • G_int.map (embOL T_L φ) - (H_U + H_loc).map (embOL T_L φ) := by
      ext i i'
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.add_apply,
        smul_eq_mul, ← hc_real φ, map_add]
      have heq := congrArg (embOL T_L φ) (hG₁_eq i i')
      simp only [map_sub, map_mul, map_natCast] at heq
      change embOL T_L φ (c ^ 2) * embOL T_L φ (G₁_fun i i') = _
      rw [← heq, Complex.ofReal_natCast]
      ring
    have hquad : ‖embOL T_L φ c‖ ^ 2 * (star u ⬝ᵥ G₁.map (embOL T_L φ) *ᵥ u).re =
        (ℓ : ℝ) * (star u ⬝ᵥ G_int.map (embOL T_L φ) *ᵥ u).re -
          (star u ⬝ᵥ (H_U + H_loc).map (embOL T_L φ) *ᵥ u).re := by
      have h1 := congrArg (fun M' : Matrix ι ι ℂ ↦ (star u ⬝ᵥ M' *ᵥ u).re) hmat_eq
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at h1
      exact h1
    have hG_rb := rayleigh_bounds_of_eigenvalues (isHermitian_map_embOL T_L φ hG_herm)
      (hlam_bounds φ) u hu
    have herr_entry (i i' : ι) : ‖((H_U + H_loc).map (embOL T_L φ)) i i'‖ ≤
        M_HU_bound + K_loc_mult * (n : ℝ) * B_loc ^ 2 := by
      simp only [Matrix.map_apply, Matrix.add_apply, map_add]
      have h1 : ‖embOL T_L φ (H_U i i')‖ ≤ M_HU_bound := by
        have ha : ‖embOL T_L φ (H_U i i')‖ ≤ ∑ j : ι, ‖embOL T_L φ (H_U i j)‖ :=
          Finset.single_le_sum (f := fun j ↦ ‖embOL T_L φ (H_U i j)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i')
        have hb' : ∑ j : ι, ‖embOL T_L φ (H_U i j)‖ ≤
            ∑ k : ι, ∑ j : ι, ‖embOL T_L φ (H_U k j)‖ :=
          Finset.single_le_sum (f := fun k ↦ ∑ j : ι, ‖embOL T_L φ (H_U k j)‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
        have hc' : ∑ k : ι, ∑ j : ι, ‖embOL T_L φ (H_U k j)‖ ≤ M_HU_act :=
          Finset.single_le_sum (f := fun φ' ↦ ∑ k : ι, ∑ j : ι, ‖embOL T_L φ' (H_U k j)‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ φ)
        linarith
      have h2 : ‖embOL T_L φ (H_loc i i')‖ ≤ K_loc_mult * (n : ℝ) * B_loc ^ 2 := by
        simp only [H_loc, Matrix.sum_apply, Matrix.of_apply, map_sum]
        calc ‖∑ j : Fin K_loc, embOL T_L φ (y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i'))‖
            ≤ ∑ j : Fin K_loc, ‖embOL T_L φ (y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i'))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _j : Fin K_loc, B_loc ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [map_mul, norm_mul, sq]
              have hst : ‖embOL T_L φ (star (y_int (v j) (hv_mem j) i'))‖ =
                  ‖embOL T_L φ (y_int (v j) (hv_mem j) i')‖ := by
                change ‖T_L.Φ φ ((star (y_int (v j) (hv_mem j) i') : 𝓞 L) : L)‖ = _
                rw [coe_star_ringOfIntegers, T_L.map_star, norm_star]; rfl
              rw [hst]
              have hbi := (hv_bound j φ i).trans hBloc_le
              have hbi' := (hv_bound j φ i').trans hBloc_le
              exact mul_le_mul hbi hbi' (norm_nonneg _) (lt_of_lt_of_le hBloc_act_pos hBloc_le).le
          _ = (K_loc : ℝ) * B_loc ^ 2 := by simp
          _ ≤ (K_loc_mult * (n : ℝ)) * B_loc ^ 2 :=
              mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have herr_abs : |(star u ⬝ᵥ (H_U + H_loc).map (embOL T_L φ) *ᵥ u).re| ≤ M_err :=
      abs_rayleigh_le_of_entry_bound (by positivity) herr_entry u hu
    have ⟨herr_lo, herr_hi⟩ := abs_le.mp herr_abs
    have hM1 : M_err ≤ (ℓ : ℝ) * lam_m / 2 := by
      have := (div_le_iff₀ hlam_m_pos).mp hℓ_R1; linarith
    have hM2 : M_err ≤ (ℓ : ℝ) * lam_p := (div_le_iff₀ hlam_p_pos).mp hℓ_R2
    have hnum_lo : (ℓ : ℝ) * lam_m / 2 ≤
        ‖embOL T_L φ c‖ ^ 2 * (star u ⬝ᵥ G₁.map (embOL T_L φ) *ᵥ u).re := by
      have := mul_le_mul_of_nonneg_left hG_rb.1 hℓ_pos.le
      linarith
    have hnum_hi : ‖embOL T_L φ c‖ ^ 2 * (star u ⬝ᵥ G₁.map (embOL T_L φ) *ᵥ u).re ≤
        2 * (ℓ : ℝ) * lam_p := by
      have := mul_le_mul_of_nonneg_left hG_rb.2 hℓ_pos.le
      linarith
    rw [hray]
    constructor
    · have h1 : (ℓ : ℝ) * α_min * ‖embOL T_L φ c‖ ^ 2 ≤ (ℓ : ℝ) * lam_m / 2 := by
        dsimp only [α_min]
        have hle := (hc2_bounds φ).2
        have hratio : ‖embOL T_L φ c‖ ^ 2 / c2_max ≤ 1 := (div_le_one hc2_max_pos).mpr hle
        calc (ℓ : ℝ) * (lam_m / (2 * c2_max)) * ‖embOL T_L φ c‖ ^ 2
            = ((ℓ : ℝ) * lam_m / 2) * (‖embOL T_L φ c‖ ^ 2 / c2_max) := by ring
          _ ≤ ((ℓ : ℝ) * lam_m / 2) * 1 :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (ℓ : ℝ) * lam_m / 2 := mul_one _
      nlinarith [hc_norm_pos φ]
    · have h1 : 2 * (ℓ : ℝ) * lam_p ≤ (ℓ : ℝ) * α_max * ‖embOL T_L φ c‖ ^ 2 := by
        dsimp only [α_max]
        have hle := (hc2_bounds φ).1
        have hratio : 1 ≤ ‖embOL T_L φ c‖ ^ 2 / c2_min := (one_le_div hc2_min_pos).mpr hle
        calc 2 * (ℓ : ℝ) * lam_p
            = (2 * (ℓ : ℝ) * lam_p) * 1 := (mul_one _).symm
          _ ≤ (2 * (ℓ : ℝ) * lam_p) * (‖embOL T_L φ c‖ ^ 2 / c2_min) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = (ℓ : ℝ) * (2 * lam_p / c2_min) * ‖embOL T_L φ c‖ ^ 2 := by ring
      nlinarith [hc_norm_pos φ]
  have hG₁_large : C_L * (1 + (n : ℝ) ^ 2 * Real.sqrt ((ℓ : ℝ) * α_max) + (n : ℝ) ^ 2) ≤
      (ℓ : ℝ) * α_min := by
    have hA_nn : 0 ≤ A_lin := by positivity
    have hB_nn : 0 ≤ B_sqrt := by positivity
    have hpart1 : A_lin ≤ (ℓ : ℝ) * α_min / 2 := by
      have h1 : 2 * A_lin / α_min ≤ (ℓ : ℝ) := le_trans (le_add_of_nonneg_right (sq_nonneg _)) hℓ_R3
      rw [div_le_iff₀ hα_min_pos] at h1; linarith
    have hpart2 : B_sqrt * Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) * α_min / 2 := by
      have h1 : (2 * B_sqrt / α_min) ^ 2 ≤ (ℓ : ℝ) :=
        le_trans (le_add_of_nonneg_left (by positivity)) hℓ_R3
      have h2 : 2 * B_sqrt / α_min ≤ Real.sqrt (ℓ : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * B_sqrt / α_min)]
        exact Real.sqrt_le_sqrt h1
      have h3 : 2 * B_sqrt ≤ Real.sqrt (ℓ : ℝ) * α_min := (div_le_iff₀ hα_min_pos).mp h2
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (ℓ : ℝ))
      have hsq : Real.sqrt (ℓ : ℝ) * α_min * Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) * α_min := by
        rw [mul_right_comm, Real.mul_self_sqrt hℓ_pos.le]
      linarith
    rw [Real.sqrt_mul hℓ_pos.le]
    have hLHS : C_L * (1 + (n : ℝ) ^ 2 * (Real.sqrt (ℓ : ℝ) * Real.sqrt α_max) + (n : ℝ) ^ 2) =
        A_lin + B_sqrt * Real.sqrt (ℓ : ℝ) := by dsimp only [A_lin, B_sqrt]; ring
    linarith
  obtain ⟨K₁, z, hz⟩ := exists_hermitian_sum_rankOne_over_OL_spec T_L hc₀ G₁ hG₁_herm
    ((ℓ : ℝ) * α_min) ((ℓ : ℝ) * α_max) (by positivity) hG₁_eig hG₁_large
  let w_rem : Fin K₁ → E := fun m ↦ ∑ j : ι, ((star (c * z m j) : 𝓞 L) : L) • b_dual j
  have hw_rem_mem (m : Fin K₁) : w_rem m ∈ Λ :=
    dualBasis_c_mul_sum_mem_lattice hc_star huni b hb_dual hc_mem (z m)
  have hy_wrem (m : Fin K₁) (i : ι) : dualCoord L E b (w_rem m) i = (c : L) * (z m i : L) := by
    dsimp only [dualCoord, w_rem]
    rw [traceHerm_basis_sum_dualBasis b hb_dual (fun j ↦ c * z m j) i]
    exact map_mul (algebraMap (𝓞 L) L) c (z m i)
  let eU : Fin U.card ≃ {u // u ∈ U} := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let K : ℕ := U.card + K_loc + K₁
  let idxEquiv : Fin K ≃ ({u // u ∈ U} ⊕ Fin K_loc) ⊕ Fin K₁ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr
      (finSumFinEquiv.symm.trans (Equiv.sumCongr eU (Equiv.refl _))) (Equiv.refl _))
  let w_raw : ({u // u ∈ U} ⊕ Fin K_loc) ⊕ Fin K₁ → E :=
    Sum.elim (Sum.elim (fun u ↦ u.1) v) w_rem
  let w : Fin K → E := w_raw ∘ idxEquiv
  have hw_mem (m : Fin K) : w m ∈ Λ := by
    dsimp only [w, Function.comp_apply, w_raw]
    rcases idxEquiv m with (u | j) | k
    · exact hU u.1 u.2
    · exact hv_mem j
    · exact hw_rem_mem k
  refine ⟨K, w, (isOLTightFrame_iff_gram hind b hw_mem 1 ℓ).mpr fun i i' ↦ ?_, fun u hu ↦ ?_⟩
  · simp only [Pi.one_apply, Nat.cast_one, one_mul]
    rw [Fintype.sum_equiv idxEquiv
      (fun m ↦ dualCoord L E b (w m) i * star (dualCoord L E b (w m) i'))
      (fun x ↦ dualCoord L E b (w_raw x) i * star (dualCoord L E b (w_raw x) i'))
      (fun _ ↦ rfl)]
    simp only [Fintype.sum_sum_type, w_raw, Sum.elim_inl, Sum.elim_inr]
    have hsum_U : ∑ u : {x // x ∈ U}, dualCoord L E b u.1 i * star (dualCoord L E b u.1 i') =
        (H_U i i' : L) := by
      have h1 : (H_U i i' : L) = algebraMap (𝓞 L) L (∑ u ∈ U.attach,
          y_int u.1 (hU u.1 u.2) i * star (y_int u.1 (hU u.1 u.2) i')) := by
        change algebraMap (𝓞 L) L ((H_seeds huni b hb U hU) i i') = _
        simp only [H_seeds, Matrix.sum_apply, Matrix.of_apply]
        rfl
      rw [h1, map_sum, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_mul]
      change _ = _ * ((star (y_int u.1 (hU u.1 u.2) i') : 𝓞 L) : L)
      rw [coe_star_ringOfIntegers]; rfl
    have hsum_v : ∑ j : Fin K_loc, dualCoord L E b (v j) i * star (dualCoord L E b (v j) i') =
        (H_loc i i' : L) := by
      have h1 : (H_loc i i' : L) = algebraMap (𝓞 L) L (∑ j : Fin K_loc,
          y_int (v j) (hv_mem j) i * star (y_int (v j) (hv_mem j) i')) := by
        simp [H_loc, Matrix.sum_apply]
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul]
      change _ = _ * ((star (y_int (v j) (hv_mem j) i') : 𝓞 L) : L)
      rw [coe_star_ringOfIntegers]; rfl
    have hsum_rem : ∑ k : Fin K₁, dualCoord L E b (w_rem k) i * star (dualCoord L E b (w_rem k) i') =
        ((c ^ 2 * G₁_fun i i' : 𝓞 L) : L) := by
      simp_rw [hy_wrem]
      have hstar_c : star (c : L) = (c : L) := by rw [← coe_star_ringOfIntegers, hc_star]
      have h1 : ∑ k : Fin K₁, ((c : L) * (z k i : L)) * star ((c : L) * (z k i' : L)) =
          ((c : L) ^ 2) * ∑ k : Fin K₁, (z k i : L) * star (z k i' : L) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul', hstar_c, sq]; ring
      rw [h1]
      have h2 := congrArg (fun x : 𝓞 L ↦ (x : L)) (hz i i')
      change (G₁_fun i i' : L) = algebraMap (𝓞 L) L (∑ k : Fin K₁, z k i * star (z k i')) at h2
      rw [map_sum] at h2
      have h3 : ∑ k : Fin K₁, (z k i : L) * star (z k i' : L) = (G₁_fun i i' : L) := by
        rw [h2]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul]
        change _ = _ * ((star (z k i') : 𝓞 L) : L)
        rw [coe_star_ringOfIntegers]
      rw [h3]
      change _ = algebraMap (𝓞 L) L (c ^ 2 * G₁_fun i i')
      rw [map_mul, map_pow]
    rw [hsum_U, hsum_v, hsum_rem]
    have heq := congrArg (fun x : 𝓞 L ↦ (x : L)) (hG₁_eq i i')
    change ((ℓ : 𝓞 L) * G_int i i' : L) - (H_U i i' : L) - (H_loc i i' : L) =
      ((c ^ 2 * G₁_fun i i' : 𝓞 L) : L) at heq
    have hG_coe : ((ℓ : 𝓞 L) * G_int i i' : L) = (ℓ : L) * gramMatrix L E b i i' := by
      change algebraMap (𝓞 L) L ((ℓ : 𝓞 L) * G_int i i') = _
      rw [map_mul, map_natCast]; rfl
    rw [hG_coe] at heq
    linear_combination -heq
  · refine ⟨idxEquiv.symm (Sum.inl (Sum.inl ⟨u, hu⟩)), ?_⟩
    simp [w, w_raw]

/-- **Effective tight frames, explicit threshold from bounds:**
Given explicit positive bounds `[c2_min, c2_max]` on `‖embOL T_L φ c‖^2`, `[lam_m, lam_p]` on the
eigenvalues of `gramIntMatrix huni b hb`, and `M_HU_bound` on `∑ φ i j, ‖embOL T_L φ (H_U i j)‖`,
EVERY `ℓ ≥ effectiveFrameThreshold ...` admits an `IsOLTightFrame T_E Λ w 1 ℓ` containing every
`u ∈ U`. -/
theorem exists_isOLTightFrame_with_seeds_effective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ)
    (c2_min c2_max lam_m lam_p M_HU_bound : ℝ)
    (hc2_min_pos : 0 < c2_min)
    (hc2_bounds : ∀ φ : InfinitePlace L, c2_min ≤ ‖embOL T_L φ c‖ ^ 2 ∧ ‖embOL T_L φ c‖ ^ 2 ≤ c2_max)
    (hlam_m_pos : 0 < lam_m)
    (hlam_bounds : ∀ (φ : InfinitePlace L) (r : ι),
      lam_m ≤ (isHermitian_map_embOL T_L φ (gramIntMatrix_isHermitian huni b hb)).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ (gramIntMatrix_isHermitian huni b hb)).eigenvalues r ≤ lam_p)
    (hM_HU :
      (∑ φ : InfinitePlace L, ∑ i : ι, ∑ j : ι, ‖embOL T_L φ (H_seeds huni b hb U hU i j)‖) ≤
        M_HU_bound) :
    ∀ ℓ : ℕ, effectiveFrameThreshold T_L hc₀ (Fintype.card ι) c2_min c2_max lam_m lam_p M_HU_bound ≤ ℓ →
      ∃ (K : ℕ) (w : Fin K → E),
        IsOLTightFrame T_E Λ w 1 ℓ ∧ ∀ u ∈ U, ∃ m : Fin K, w m = u := by
  classical
  let eι := Fintype.equivFin ι
  have hloc := exists_local_exact_vectors_in_lattice_bounded T_L hcop hc0 hc_star hc_ideal huni b
    hb hc_mem U hU
  have hmain := exists_isOLTightFrame_of_local_exact hind hc₀ hc0 hc_star huni b hb hc_mem U hU
    (Fintype.card ι) 1 (by rw [one_mul]) (fun ℓ ↦ by
      obtain ⟨v, hv, hdvd, hbd⟩ := hloc ℓ
      let y_v (j : ι) (r : ι) : 𝓞 L := ⟨dualCoord L E b (v j) r, (huni (v j)).mp (hv j) (b r) (hb r)⟩
      refine ⟨fun k ↦ v (eι.symm k), fun k ↦ hv (eι.symm k), fun i i' ↦ ?_,
        fun k φ i ↦ hbd (eι.symm k) φ i⟩
      have hsum_eq :
          (∑ k : Fin (Fintype.card ι), y_v (eι.symm k) i * star (y_v (eι.symm k) i')) =
            ∑ j : ι, y_v j i * star (y_v j i') :=
        Fintype.sum_equiv eι.symm (fun k ↦ y_v (eι.symm k) i * star (y_v (eι.symm k) i'))
          (fun j ↦ y_v j i * star (y_v j i')) (fun _ ↦ rfl)
      change c ^ 2 ∣
        (ℓ : 𝓞 L) * gramIntMatrix huni b hb i i' - H_seeds huni b hb U hU i i' -
          ∑ k : Fin (Fintype.card ι), y_v (eι.symm k) i * star (y_v (eι.symm k) i')
      rw [hsum_eq]
      exact hdvd i i')
    c2_min c2_max lam_m lam_p M_HU_bound hc2_min_pos hc2_bounds hlam_m_pos hlam_bounds hM_HU
  intro ℓ hℓ
  refine hmain ℓ ?_
  simpa only [effectiveFrameThreshold, effectiveFrameThresholdWithMult, one_mul] using hℓ

/-- **Effective Theorem 4.1(1) for mixed `(D_bad * c_split)` index (`Odd D_bad`):**
EVERY `ℓ ≥ effectiveFrameThresholdMixed ...` admits an `IsOLTightFrame T_E Λ w 1 ℓ` containing
every `u ∈ U`. -/
theorem exists_isOLTightFrame_with_seeds_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {D_bad : ℕ} (hodd : Odd D_bad)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c_split : 𝓞 L} (hc0 : c_split ≠ 0) (hc_star : star c_split = c_split)
    (hc_ideal : Ideal.span {c_split} = I_split * starIdeal I_split)
    (hcop_D : IsCoprime (D_bad : 𝓞 L) c_split)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, ((D_bad : 𝓞 L) * c_split) • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ)
    (c2_min c2_max lam_m lam_p M_HU_bound : ℝ)
    (hc2_min_pos : 0 < c2_min)
    (hc2_bounds : ∀ φ : InfinitePlace L,
      c2_min ≤ ‖embOL T_L φ ((D_bad : 𝓞 L) * c_split)‖ ^ 2 ∧
      ‖embOL T_L φ ((D_bad : 𝓞 L) * c_split)‖ ^ 2 ≤ c2_max)
    (hlam_m_pos : 0 < lam_m)
    (hlam_bounds : ∀ (φ : InfinitePlace L) (r : ι),
      lam_m ≤ (isHermitian_map_embOL T_L φ (gramIntMatrix_isHermitian huni b hb)).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ (gramIntMatrix_isHermitian huni b hb)).eigenvalues r ≤ lam_p)
    (hM_HU :
      (∑ φ : InfinitePlace L, ∑ i : ι, ∑ j : ι, ‖embOL T_L φ (H_seeds huni b hb U hU i j)‖) ≤
        M_HU_bound) :
    ∀ ℓ : ℕ, effectiveFrameThresholdMixed T_L hc₀ (Fintype.card ι) D_bad
        c2_min c2_max lam_m lam_p M_HU_bound ≤ ℓ →
      ∃ (K : ℕ) (w : Fin K → E),
        IsOLTightFrame T_E Λ w 1 ℓ ∧ ∀ u ∈ U, ∃ m : Fin K, w m = u := by
  have hD0 : (D_bad : 𝓞 L) ≠ 0 := by
    rw [Nat.cast_ne_zero]; rintro rfl; simp at hodd
  have hc_all0 : (D_bad : 𝓞 L) * c_split ≠ 0 := mul_ne_zero hD0 hc0
  have hc_all_star : star ((D_bad : 𝓞 L) * c_split) = (D_bad : 𝓞 L) * c_split := by
    rw [star_mul', star_natCast, hc_star, mul_comm]
  exact exists_isOLTightFrame_of_local_exact hind hc₀ hc_all0 hc_all_star huni b hb hc_mem U hU
    (mixedRankOneFactor L D_bad * Fintype.card ι) (mixedRankOneFactor L D_bad : ℝ)
    (by push_cast; exact le_rfl)
    (exists_local_exact_vectors_in_lattice_mixed_bounded T_L hodd hcop hc0 hc_star hc_ideal hcop_D
      huni b hb hc_mem U hU)
    c2_min c2_max lam_m lam_p M_HU_bound hc2_min_pos hc2_bounds hlam_m_pos hlam_bounds hM_HU

/-- **Tight frames, general seed form:**
For a unimodular Hermitian `𝓞 L`-lattice `Λ ⊆ E` with free sublattice `b` (`c • Λ ≤ span b`)
where `(c) = I_split * starIdeal I_split` (`I_split ⊔ starIdeal I_split = ⊤`, `star c = c`,
`c ≠ 0`), `c₀ + star c₀ = 1`, and ANY finite seed set `U ⊆ Λ`, there exists a threshold `L₀ : ℕ`
such that for EVERY `ℓ ≥ L₀`, there is an `IsOLTightFrame T_E Λ w 1 ℓ` containing every `u ∈ U`. -/
theorem exists_isOLTightFrame_with_seeds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    {Λ : Submodule (𝓞 L) E} (huni : IsOLUnimodular Λ)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ Λ)
    (hc_mem : ∀ v ∈ Λ, c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ Λ) :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      ∃ (K : ℕ) (w : Fin K → E),
        IsOLTightFrame T_E Λ w 1 ℓ ∧ ∀ u ∈ U, ∃ m : Fin K, w m = u := by
  classical
  let G_int : Matrix ι ι (𝓞 L) := gramIntMatrix huni b hb
  let y_int : ∀ v ∈ Λ, ι → 𝓞 L := fun v hv k ↦
    ⟨dualCoord L E b v k, (huni v).mp hv (b k) (hb k)⟩
  let H_U : Matrix ι ι (𝓞 L) := H_seeds huni b hb U hU
  have hG_herm : G_intᴴ = G_int := gramIntMatrix_isHermitian huni b hb
  have hne_pair : (Finset.univ : Finset (InfinitePlace L × ι)).Nonempty := by
    obtain ⟨φ⟩ : Nonempty (InfinitePlace L) := inferInstance
    have hne_ι : Nonempty ι := by
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      have h0 : Module.finrank L E = 0 := by rw [Module.finrank_eq_card_basis b, Fintype.card_eq_zero]
      exact Module.finrank_pos.ne' h0
    obtain ⟨r⟩ := hne_ι
    exact ⟨(φ, r), Finset.mem_univ _⟩
  have hG_pos (φ : InfinitePlace L) : (G_int.map (embOL T_L φ)).PosDef := by
    have : G_int.map (embOL T_L φ) = (gramMatrix L E b).map (T_L.Φ φ) := by ext i j; rfl
    rw [this]; exact phi_gramMatrix_posDef hind b φ
  let lam_minus : ℝ := Finset.univ.inf' hne_pair fun p : InfinitePlace L × ι ↦
    (isHermitian_map_embOL T_L p.1 hG_herm).eigenvalues p.2
  let lam_plus : ℝ := Finset.univ.sup' hne_pair fun p : InfinitePlace L × ι ↦
    (isHermitian_map_embOL T_L p.1 hG_herm).eigenvalues p.2
  have hlam_m_pos : 0 < lam_minus := by
    rw [Finset.lt_inf'_iff]; intro p _; exact (hG_pos p.1).eigenvalues_pos p.2
  have hlam_bounds (φ : InfinitePlace L) (r : ι) :
      lam_minus ≤ (isHermitian_map_embOL T_L φ hG_herm).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ hG_herm).eigenvalues r ≤ lam_plus :=
    ⟨Finset.inf'_le (f := fun p : InfinitePlace L × ι ↦
        (isHermitian_map_embOL T_L p.1 hG_herm).eigenvalues p.2) (Finset.mem_univ (φ, r)),
      Finset.le_sup' (f := fun p : InfinitePlace L × ι ↦
        (isHermitian_map_embOL T_L p.1 hG_herm).eigenvalues p.2) (Finset.mem_univ (φ, r))⟩
  have hc_norm_pos (φ : InfinitePlace L) : 0 < ‖embOL T_L φ c‖ ^ 2 := by
    have hne : embOL T_L φ c ≠ 0 := by
      change T_L.Φ φ (algebraMap (𝓞 L) L c) ≠ 0
      rw [← map_zero (T_L.Φ φ)]
      exact (T_L.Φ φ).injective.ne (RingOfIntegers.coe_ne_zero_iff.mpr hc0)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  let c2_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun φ : InfinitePlace L ↦ ‖embOL T_L φ c‖ ^ 2
  let c2_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun φ : InfinitePlace L ↦ ‖embOL T_L φ c‖ ^ 2
  have hc2_min_pos : 0 < c2_min := by
    rw [Finset.lt_inf'_iff]; intro φ _; exact hc_norm_pos φ
  have hc2_bounds (φ : InfinitePlace L) :
      c2_min ≤ ‖embOL T_L φ c‖ ^ 2 ∧ ‖embOL T_L φ c‖ ^ 2 ≤ c2_max :=
    ⟨Finset.inf'_le (f := fun φ : InfinitePlace L ↦ ‖embOL T_L φ c‖ ^ 2) (Finset.mem_univ φ),
      Finset.le_sup' (f := fun φ : InfinitePlace L ↦ ‖embOL T_L φ c‖ ^ 2) (Finset.mem_univ φ)⟩
  let M_HU : ℝ := ∑ φ : InfinitePlace L, ∑ i : ι, ∑ j : ι, ‖embOL T_L φ (H_U i j)‖
  exact ⟨effectiveFrameThreshold T_L hc₀ (Fintype.card ι) c2_min c2_max lam_minus lam_plus M_HU,
    exists_isOLTightFrame_with_seeds_effective hind hc₀ hcop hc0 hc_star hc_ideal huni b hb hc_mem
      U hU c2_min c2_max lam_minus lam_plus M_HU hc2_min_pos hc2_bounds hlam_m_pos hlam_bounds
      le_rfl⟩

/-- **Unramified `fiberSpan` from any generating family and unit-linear-form vector:**
At any prime `p` coprime to `differentIdeal (𝓞 L) (𝓞 E)` (i.e. `∀ w | p, ¬ differentIdeal ≤ w`),
if `w : I → E` generates `Λ` over `𝓞 L` and `u_p ∈ Λ` satisfies `HasUnitLinearFormOL T_E Λ p u_p`,
then on every `φ : InfinitePlace L`-fiber `{τ // τ.comap = φ}`, integral (`‖·‖ ≤ 1`) `ℂ_[p]`-linear
combinations of `(w i)` recover the coordinate basis `(if τ = τ' then 1 else 0)`. -/
theorem fiberSpan_of_generating_unramified
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (hdiff_cop : ∀ w : New.FinPlace E, (p : 𝓞 E) ∈ w.asIdeal →
      ¬ (differentIdeal (𝓞 L) (𝓞 E) ≤ w.asIdeal))
    {u_p : E} (hu_mem : u_p ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hu_unit : HasUnitLinearFormOL T_E Λ p u_p)
    {I : Type*} [Fintype I] (w : I → E)
    (hw_span : (Λ : Set E) ⊆ Submodule.span (𝓞 L) (Set.range w))
    (φ : InfinitePlace L) :
    ∃ a : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} → I → ℂ_[p],
      (∀ τ i, ‖a τ i‖ ≤ 1) ∧
      ∀ τ τ' : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ},
        ∑ i : I, a τ i * New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i))) =
          if τ = τ' then 1 else 0 := by
  classical
  -- Step 1: Pick an integral `L`-basis `b_O` of `E` inside `𝓞 E` and `d_O ≠ 0 ∈ 𝓞 L` with `d_O • 𝓞 E ≤ span b_O`.
  let b0 := Module.Free.chooseBasis L E
  let ι := Module.Free.ChooseBasisIndex L E
  choose Ni hNi_pos hNi_int using fun i : ι ↦ exists_pos_nat_mul_isIntegral (b0 i)
  let b_O : Module.Basis ι L E := b0.unitsSMul fun i ↦
    Units.mk0 (Ni i : L) (Nat.cast_ne_zero.mpr (hNi_pos i).ne')
  have hb_int (i : ι) : IsIntegral ℤ (b_O i) := by
    have : b_O i = (Ni i : E) * b0 i := by
      simp [b_O, Module.Basis.unitsSMul_apply, Algebra.smul_def]
    rw [this]; exact hNi_int i
  let T_O : Matrix ι ι (𝓞 L) := Matrix.of fun i j ↦
    ⟨Algebra.trace L E (b_O i * b_O j),
      isIntegral_trans (A := 𝓞 L) _
        (Algebra.isIntegral_trace (R := 𝓞 L) (L := L) (F := E) ((hb_int i).mul (hb_int j)).tower_top)⟩
  let d_O : 𝓞 L := T_O.det
  have hd_O_ne : d_O ≠ 0 := by
    intro h0
    have hdet : Algebra.discr L b_O = 0 := by
      have h1 : ((algebraMap (𝓞 L) L).mapMatrix T_O).det = 0 := by
        rw [← RingHom.map_det, show T_O.det = d_O from rfl, h0, map_zero]
      rwa [show ((algebraMap (𝓞 L) L).mapMatrix T_O) = Algebra.traceMatrix L b_O from rfl,
        ← Algebra.discr_def] at h1
    exact Algebra.discr_not_zero_of_basis L b_O hdet
  let Λ_O : Submodule (𝓞 L) E :=
    (1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)
  have hb_mem_O (i : ι) : b_O i ∈ Λ_O :=
    (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mpr ⟨⟨b_O i, hb_int i⟩, rfl⟩
  have hc_O_mem (v : E) (hv : v ∈ Λ_O) :
      (d_O * (p : 𝓞 L)) • v ∈ Submodule.span (𝓞 L) (Set.range b_O) := by
    obtain ⟨v₀, hv₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mp hv
    have hv_int : IsIntegral ℤ v := hv₀ ▸ v₀.isIntegral_coe
    let c : ι → L := b_O.repr v
    let y : ι → 𝓞 L := fun i ↦
      ⟨Algebra.trace L E (b_O i * v),
        isIntegral_trans (A := 𝓞 L) _
          (Algebra.isIntegral_trace (R := 𝓞 L) (L := L) (F := E) ((hb_int i).mul hv_int).tower_top)⟩
    have hy_eq : (T_O.map (algebraMap (𝓞 L) L)) *ᵥ c = fun i ↦ (y i : L) := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      change _ = Algebra.trace L E (b_O i * v)
      conv_rhs => rw [← b_O.sum_repr v]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change algebraMap (𝓞 L) L (T_O i j) * c j = Algebra.trace L E (b_O i * (c j • b_O j))
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm (c j)]
      rfl
    have hTM : T_O.adjugate.map (algebraMap (𝓞 L) L) * T_O.map (algebraMap (𝓞 L) L) =
        (d_O : L) • (1 : Matrix ι ι L) := by
      ext a b'
      simp only [Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      have hadj := congrArg (algebraMap (𝓞 L) L) (congrFun (congrFun (Matrix.adjugate_mul T_O) a) b')
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        map_sum, map_mul, apply_ite (algebraMap (𝓞 L) L), d_O] using hadj
    have hmul : ((d_O : 𝓞 L) : L) • c =
        (T_O.adjugate.map (algebraMap (𝓞 L) L)) *ᵥ fun i ↦ (y i : L) := by
      rw [← hy_eq, Matrix.mulVec_mulVec, hTM, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hd_smul : d_O • v = ∑ k : ι, (∑ i : ι, T_O.adjugate k i * y i) • b_O k := by
      conv_lhs => rw [← b_O.sum_repr v, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := congrFun hmul k
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hk
      have lhs_eq : d_O • (b_O.repr v k • b_O k) = ((d_O : L) * c k) • b_O k := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E, ← Algebra.smul_def,
          smul_smul]
      have rhs_eq : (∑ i : ι, T_O.adjugate k i * y i) • b_O k =
          (algebraMap (𝓞 L) L (∑ i : ι, T_O.adjugate k i * y i)) • b_O k := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E, ← Algebra.smul_def]
      rw [lhs_eq, hk, rhs_eq]
      congr 1
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_mul _ _ _).symm
    rw [mul_comm d_O, mul_smul, hd_smul]
    exact Submodule.smul_mem _ (p : 𝓞 L) (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  -- Step 2: `exists_local_basis_mod_ideal` gives `e` inside `𝓞 E` and `s_L` coprime to `p` with `s_L • 𝓞 E ≤ span e`.
  obtain ⟨e, s_L, he_mem, hs_cop_prod, hs_mem⟩ :=
    exists_local_basis_mod_ideal b_O hb_mem_O
      (mul_ne_zero hd_O_ne (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hc_O_mem
  have hs_cop : IsCoprime s_L (p : 𝓞 L) := hs_cop_prod.of_mul_right_right
  have he_int (j : ι) : IsIntegral ℤ (e j) := by
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mp (he_mem j)
    exact hz ▸ z.isIntegral_coe
  -- Step 3: Pick `δ ∈ differentIdeal (𝓞 L) (𝓞 E)` and `q_E ∈ 𝓞 E` with `δ + p * q_E = 1`.
  have hsup_top : differentIdeal (𝓞 L) (𝓞 E) ⊔ Ideal.span {(p : 𝓞 E)} = ⊤ := by
    by_contra hnt
    obtain ⟨M, hM_max, hM_le⟩ := Ideal.exists_le_maximal _ hnt
    have hpM : (p : 𝓞 E) ∈ M := hM_le (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
    have hM_ne : M ≠ ⊥ := fun hbot ↦ hp.out.ne_zero (by rw [hbot] at hpM; exact Nat.cast_eq_zero.mp hpM)
    exact hdiff_cop ⟨M, hM_max.isPrime, hM_ne⟩ hpM (le_sup_left.trans hM_le)
  have h1_sup : (1 : 𝓞 E) ∈ differentIdeal (𝓞 L) (𝓞 E) ⊔ Ideal.span {(p : 𝓞 E)} := by
    rw [hsup_top]; exact Submodule.mem_top
  obtain ⟨δ, hδ_mem, y_p, hy_p, hδy⟩ := Submodule.mem_sup.mp h1_sup
  obtain ⟨q_E, rfl⟩ := Ideal.mem_span_singleton.mp hy_p
  have hδ_eq : δ + (p : 𝓞 E) * q_E = 1 := by linear_combination hδy
  -- Step 4: Dual basis `d` of `e` satisfies `x_j := δ * (s_L • d j) ∈ 𝓞 E`!
  let B_tr : LinearMap.BilinForm L E := Algebra.traceForm L E
  have hnd : B_tr.Nondegenerate := traceForm_nondegenerate L E
  let d : Module.Basis ι L E := B_tr.dualBasis hnd e
  have he_d (i j : ι) : Algebra.trace L E (e i * d j) = if i = j then 1 else 0 := by
    rw [mul_comm, ← Algebra.traceForm_apply]
    change B_tr (d j) (e i) = _
    simpa [eq_comm] using B_tr.apply_dualBasis_left hnd e j i
  have hsd_mem_dual (j : ι) :
      (s_L : L) • d j ∈ FractionalIdeal.dual (𝓞 L) L (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    intro y hy
    have hsy := hs_mem y hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hsy
    obtain ⟨a, ha⟩ := hsy
    have hsy_L : (s_L : L) • y = ∑ i : ι, (a i : L) • e i := by
      rw [Finsupp.sum_fintype a (fun i r ↦ r • e i) (fun _ ↦ zero_smul _ _)] at ha
      simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E] using ha.symm
    have htr : Algebra.traceForm L E ((s_L : L) • d j) y = (a j : L) := by
      rw [Algebra.traceForm_apply, mul_comm ((s_L : L) • d j) y, Algebra.smul_def, ← mul_assoc,
        show y * algebraMap L E (s_L : L) = (s_L : L) • y by rw [Algebra.smul_def, mul_comm],
        hsy_L, Finset.sum_mul, map_sum]
      have hterm (i : ι) : Algebra.trace L E ((a i : L) • e i * d j) =
          (a i : L) * (if i = j then 1 else 0) := by
        rw [smul_mul_assoc, map_smul, smul_eq_mul, he_d i j]
      simp_rw [hterm]
      simp
    rw [htr]
    exact ⟨a j, rfl⟩
  have hdiff_mul :
      (differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) *
        FractionalIdeal.dual (𝓞 L) L (1 : FractionalIdeal (𝓞 E)⁰ E) = 1 := by
    rw [coeIdeal_differentIdeal (𝓞 L) L E (𝓞 E),
      inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero (𝓞 L) L one_ne_zero)]
  have hx_mem (j : ι) : (δ : E) * ((s_L : L) • d j) ∈ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [← hdiff_mul]
    exact FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_coeIdeal (𝓞 E)⁰).mpr ⟨δ, hδ_mem, rfl⟩) (hsd_mem_dual j)
  choose x_O hx_O using fun j : ι ↦ (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mp (hx_mem j)
  -- Step 5: Fiberwise trace-duality `∑ j, Φ_τ (d j) * Φ_τ' (e j) = if τ = τ' then 1 else 0`.
  have h_dual_fib (τ τ' : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ}) :
      ∑ j : ι, T_E.Φ τ.1 (d j) * T_E.Φ τ'.1 (e j) = if τ = τ' then 1 else 0 := by
    have hcard : Fintype.card ι =
        Fintype.card {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} := by
      rw [← Module.finrank_eq_card_basis e, ← hind.card_fiber_eq_finrank φ,
        ← Fintype.card_coe (IsInducedCMType.fiber L E φ)]
      exact Fintype.card_congr
        (Equiv.subtypeEquivRight fun τ ↦ IsInducedCMType.mem_fiber (L := L) (E := E) (τ := τ) (φ := φ))
    let e_fib : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} ≃ ι :=
      Fintype.equivOfCardEq hcard.symm
    let A : Matrix ι ι ℂ := Matrix.of fun i k ↦ T_E.Φ (e_fib.symm k).1 (e i)
    let B : Matrix ι ι ℂ := Matrix.of fun k j ↦ T_E.Φ (e_fib.symm k).1 (d j)
    have hAB : A * B = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, A, B]
      have h1 : ∑ k : ι, T_E.Φ (e_fib.symm k).1 (e i) * T_E.Φ (e_fib.symm k).1 (d j) =
          ∑ x : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ},
            T_E.Φ x.1 (e i * d j) := by
        rw [Fintype.sum_equiv e_fib.symm
          (fun k ↦ T_E.Φ (e_fib.symm k).1 (e i) * T_E.Φ (e_fib.symm k).1 (d j))
          (fun x ↦ T_E.Φ x.1 (e i * d j)) (fun _ ↦ (map_mul _ _ _).symm)]
      have h1' : ∑ x : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ},
            T_E.Φ x.1 (e i * d j) =
          ∑ x ∈ IsInducedCMType.fiber L E φ, T_E.Φ x (e i * d j) := by
        symm
        exact Finset.sum_subtype (IsInducedCMType.fiber L E φ)
          (fun τ ↦ IsInducedCMType.mem_fiber (L := L) (E := E) (τ := τ) (φ := φ))
          (fun τ ↦ T_E.Φ τ (e i * d j))
      rw [h1, h1', ← hind.phi_trace_eq_sum_fiber φ (e i * d j), he_d i j]
      split_ifs <;> simp
    have hA_unit : IsUnit A.det :=
      isUnit_of_dvd_one ⟨B.det, by rw [← Matrix.det_mul, hAB, Matrix.det_one]⟩
    have hBA : B * A = 1 := by
      rw [← Matrix.inv_eq_right_inv hAB, Matrix.nonsing_inv_mul A hA_unit]
    have h1 := congrFun (congrFun hBA (e_fib τ)) (e_fib τ')
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, B, A,
      Equiv.symm_apply_apply, e_fib.apply_eq_iff_eq] at h1
    exact h1
  -- Step 6: Expand `e j * u_p ∈ Λ` in terms of `w` over `𝓞 L`.
  have heu_span (j : ι) : ∃ c_j : I → 𝓞 L, e j * u_p = ∑ i : I, c_j i • w i := by
    let e_O : 𝓞 E := ⟨e j, he_int j⟩
    have hmem_L : e j * u_p ∈ (Λ : Set E) := by
      change (e_O : E) * u_p ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E)
      exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_one_iff (𝓞 E)⁰).mpr ⟨e_O, rfl⟩) hu_mem |>
        fun h ↦ by simpa [one_mul] using h
    have hsp := hw_span hmem_L
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hsp
    obtain ⟨f, hf⟩ := hsp
    exact ⟨fun i ↦ f i, by rw [← hf, Finsupp.sum_fintype f (fun i a ↦ a • w i) (fun _ ↦ zero_smul _ _)]⟩
  choose c_fib hc_fib using heu_span
  -- Step 7: Show `‖λ_τ‖ = 1`, `‖z_τ‖ = 1`, and define integral coefficients `a τ i`.
  let lam : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} → ℂ_[p] := fun τ ↦
    New.ιₚ (perPlaceScale T_E Λ τ.1 * star (T_E.Φ τ.1 u_p))
  have hlam_norm (τ : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ}) : ‖lam τ‖ = 1 :=
    hu_unit τ.1
  let z_scale : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} → ℂ_[p] := fun τ ↦
    New.ιₚ (star (T_E.Φ τ.1 (δ : E) * T_L.Φ φ (s_L : L)))
  have h_norm_int_le (τ : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ}) (y : 𝓞 E) :
      ‖New.ιₚ (star (T_E.Φ τ.1 (y : E)))‖ ≤ 1 := by
    let ψ := weightEmbeddingOf T_E τ.1
    change ‖ψ (y : E)‖ ≤ 1
    exact_mod_cast (New.isEquiv_placeOfEmb ψ).le_one_iff_le_one.mpr
      ((New.placeOfEmb ψ).valuation_le_one y)
  have h_norm_p_lt (τ : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ}) :
      ‖(p : ℂ_[p])‖ < 1 := by
    let ψ := weightEmbeddingOf T_E τ.1
    have hpw : (p : 𝓞 E) ∈ (New.placeOfEmb ψ).asIdeal := New.natCast_mem_placeOfEmb ψ
    have hlt := (New.isEquiv_placeOfEmb ψ).lt_one_iff_lt_one.mpr
      ((IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (New.placeOfEmb ψ) (p : 𝓞 E)).2
        hpw)
    have heq : ψ ((p : 𝓞 E) : E) = (p : ℂ_[p]) := by simp [ψ]
    simpa [heq] using (show (‖ψ ((p : 𝓞 E) : E)‖₊ : ℝ) < 1 from hlt)
  have hΦ_coe (τ : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ}) (x : 𝓞 L) :
      T_L.Φ φ (x : L) = T_E.Φ τ.1 ((algebraMap (𝓞 L) (𝓞 E) x : 𝓞 E) : E) := by
    have h := hind.apply τ.1 (x : L)
    rw [τ.2] at h
    exact h.symm
  have hz_norm (τ : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ}) : ‖z_scale τ‖ = 1 := by
    have hδ_norm : ‖New.ιₚ (star (T_E.Φ τ.1 (δ : E)))‖ = 1 := by
      let u1 : ℂ_[p] := New.ιₚ (star (T_E.Φ τ.1 (δ : E)))
      let q1 : ℂ_[p] := (p : ℂ_[p]) * New.ιₚ (star (T_E.Φ τ.1 (q_E : E)))
      have h1 : u1 + q1 = 1 := by
        have h' := congrArg (fun x : 𝓞 E ↦ New.ιₚ (star (T_E.Φ τ.1 (x : E)))) hδ_eq
        simpa [u1, q1] using h'
      have hq1_lt : ‖q1‖ < 1 := by
        calc ‖q1‖ = ‖(p : ℂ_[p])‖ * ‖New.ιₚ (star (T_E.Φ τ.1 (q_E : E)))‖ := norm_mul _ _
          _ ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (h_norm_int_le τ q_E) (norm_nonneg _)
          _ = ‖(p : ℂ_[p])‖ := mul_one _
          _ < 1 := h_norm_p_lt τ
      have hsub : u1 = 1 + (-q1) := by linear_combination h1
      have hne : ‖(1 : ℂ_[p])‖ ≠ ‖-q1‖ := by
        rw [norm_one, norm_neg]; exact hq1_lt.ne'
      change ‖u1‖ = 1
      rw [hsub, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
        norm_one, norm_neg, max_eq_left hq1_lt.le]
    have hs_norm : ‖New.ιₚ (star (T_L.Φ φ (s_L : L)))‖ = 1 := by
      have hle1 : ‖New.ιₚ (star (T_L.Φ φ (s_L : L)))‖ ≤ 1 := by
        rw [hΦ_coe τ s_L]
        exact h_norm_int_le τ (algebraMap (𝓞 L) (𝓞 E) s_L)
      obtain ⟨u₁, u₂, hu⟩ := hs_cop
      have h1 : New.ιₚ (star (T_L.Φ φ (u₁ : L))) * New.ιₚ (star (T_L.Φ φ (s_L : L))) +
          (p : ℂ_[p]) * New.ιₚ (star (T_L.Φ φ (u₂ : L))) = 1 := by
        have h' := congrArg (fun x : 𝓞 L ↦ New.ιₚ (star (T_L.Φ φ (x : L)))) hu
        simp only [map_add, map_mul, map_natCast, star_add, star_mul', star_natCast, map_one,
          star_one] at h'
        calc New.ιₚ (star (T_L.Φ φ (u₁ : L))) * New.ιₚ (star (T_L.Φ φ (s_L : L))) +
              (p : ℂ_[p]) * New.ιₚ (star (T_L.Φ φ (u₂ : L)))
            = New.ιₚ (star (T_L.Φ φ ((algebraMap (𝓞 L) L) u₁))) *
                  New.ιₚ (star (T_L.Φ φ ((algebraMap (𝓞 L) L) s_L))) +
                New.ιₚ (star (T_L.Φ φ ((algebraMap (𝓞 L) L) u₂))) * (p : ℂ_[p]) := by
              rw [mul_comm (p : ℂ_[p])]
          _ = 1 := h'
      have hu1_le : ‖New.ιₚ (star (T_L.Φ φ (u₁ : L)))‖ ≤ 1 := by
        rw [hΦ_coe τ u₁]; exact h_norm_int_le τ (algebraMap (𝓞 L) (𝓞 E) u₁)
      have hu2_le : ‖New.ιₚ (star (T_L.Φ φ (u₂ : L)))‖ ≤ 1 := by
        rw [hΦ_coe τ u₂]; exact h_norm_int_le τ (algebraMap (𝓞 L) (𝓞 E) u₂)
      by_contra hne
      have hlt : ‖New.ιₚ (star (T_L.Φ φ (s_L : L)))‖ < 1 := lt_of_le_of_ne hle1 hne
      have ht1 : ‖New.ιₚ (star (T_L.Φ φ (u₁ : L))) * New.ιₚ (star (T_L.Φ φ (s_L : L)))‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu1_le).trans_lt hlt
      have ht2 : ‖(p : ℂ_[p]) * New.ιₚ (star (T_L.Φ φ (u₂ : L)))‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hu2_le).trans_lt (h_norm_p_lt τ)
      have hsum_lt : ‖(1 : ℂ_[p])‖ < 1 := by
        rw [← h1]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ht1 ht2)
      rw [norm_one] at hsum_lt
      exact lt_irrefl 1 hsum_lt
    dsimp only [z_scale]
    rw [star_mul', map_mul, norm_mul, hs_norm, hδ_norm, mul_one]
  let a : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} → I → ℂ_[p] := fun τ i ↦
    (lam τ * z_scale τ)⁻¹ *
      ∑ j : ι, New.ιₚ (star (T_E.Φ τ.1 (x_O j : E))) * New.ιₚ (star (T_L.Φ φ (c_fib j i : L)))
  refine ⟨a, fun τ i ↦ ?_, fun τ τ' ↦ ?_⟩
  · have hinv_norm : ‖(lam τ * z_scale τ)⁻¹‖ = 1 := by
      rw [norm_inv, norm_mul, hlam_norm τ, hz_norm τ, mul_one, inv_one]
    have hsum_le :
        ‖∑ j : ι, New.ιₚ (star (T_E.Φ τ.1 (x_O j : E))) * New.ιₚ (star (T_L.Φ φ (c_fib j i : L)))‖ ≤ 1 := by
      have hterm_le (j : ι) :
          ‖New.ιₚ (star (T_E.Φ τ.1 (x_O j : E))) * New.ιₚ (star (T_L.Φ φ (c_fib j i : L)))‖ ≤ 1 := by
        have h1 := h_norm_int_le τ (x_O j)
        have h2 : ‖New.ιₚ (star (T_L.Φ φ (c_fib j i : L)))‖ ≤ 1 := by
          rw [hΦ_coe τ (c_fib j i)]
          exact h_norm_int_le τ (algebraMap (𝓞 L) (𝓞 E) (c_fib j i))
        rw [norm_mul]
        calc ‖New.ιₚ (star (T_E.Φ τ.1 (x_O j : E)))‖ * ‖New.ιₚ (star (T_L.Φ φ (c_fib j i : L)))‖
            ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      clear hlam_norm hz_norm a
      induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hterm_le j) ih)
    dsimp only [a]
    rw [norm_mul, hinv_norm, one_mul]
    exact hsum_le
  · have h_expand (j : ι) :
        ∑ i : I, New.ιₚ (star (T_L.Φ φ (c_fib j i : L))) *
            New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i))) =
          lam τ' * New.ιₚ (star (T_E.Φ τ'.1 (e j))) := by
      have h1 := congrArg (fun x : E ↦
        New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 x))) (hc_fib j)
      simp only [map_sum, Algebra.smul_def, IsScalarTower.algebraMap_apply (𝓞 L) L E,
        map_mul, star_sum, star_mul', Finset.mul_sum, hind.apply, τ'.2] at h1
      calc ∑ i : I, New.ιₚ (star (T_L.Φ φ (c_fib j i : L))) *
              New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i)))
          = ∑ i : I, New.ιₚ (perPlaceScale T_E Λ τ'.1) *
              (New.ιₚ (star (T_L.Φ φ ((algebraMap (𝓞 L) L) (c_fib j i)))) *
                New.ιₚ (star (T_E.Φ τ'.1 (w i)))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_mul]; ring
        _ = New.ιₚ (perPlaceScale T_E Λ τ'.1) *
              (New.ιₚ (star (T_E.Φ τ'.1 (e j))) * New.ιₚ (star (T_E.Φ τ'.1 u_p))) := h1.symm
        _ = lam τ' * New.ιₚ (star (T_E.Φ τ'.1 (e j))) := by
            dsimp only [lam]; rw [map_mul]; ring
    calc ∑ i : I, a τ i * New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i)))
        = (lam τ * z_scale τ)⁻¹ *
            ∑ j : ι, New.ιₚ (star (T_E.Φ τ.1 (x_O j : E))) *
              ∑ i : I, New.ιₚ (star (T_L.Φ φ (c_fib j i : L))) *
                New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i))) := by
            dsimp only [a]
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = (lam τ * z_scale τ)⁻¹ * (lam τ' * z_scale τ) *
            New.ιₚ (star (∑ j : ι, T_E.Φ τ.1 (d j) * T_E.Φ τ'.1 (e j))) := by
            simp_rw [h_expand]
            have hx_eq (j : ι) :
                New.ιₚ (star (T_E.Φ τ.1 (x_O j : E))) =
                  z_scale τ * New.ιₚ (star (T_E.Φ τ.1 (d j))) := by
              have hx_O' : ((x_O j : 𝓞 E) : E) = (δ : E) * ((s_L : L) • d j) := hx_O j
              have hsL : T_E.Φ τ.1 (algebraMap L E (s_L : L)) = T_L.Φ φ (s_L : L) := by
                rw [hind.apply τ.1 (s_L : L), τ.2]
              rw [hx_O', Algebra.smul_def, ← mul_assoc,
                map_mul (T_E.Φ τ.1) ((δ : E) * algebraMap L E (s_L : L)) (d j),
                map_mul (T_E.Φ τ.1) (δ : E) (algebraMap L E (s_L : L)), hsL]
              dsimp only [z_scale]
              rw [star_mul', map_mul]
            simp_rw [hx_eq, star_sum, star_mul', map_sum, map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (lam τ * z_scale τ)⁻¹ * (lam τ' * z_scale τ) * (if τ = τ' then 1 else 0) := by
            rw [h_dual_fib τ τ']
            split_ifs <;> simp
      _ = if τ = τ' then 1 else 0 := by
            by_cases hτ : τ = τ'
            · subst hτ
              have hne : lam τ * z_scale τ ≠ 0 := by
                intro h0
                have := congrArg norm h0
                rw [norm_mul, hlam_norm τ, hz_norm τ, norm_zero] at this
                norm_num at this
              rw [ite_eq_left rfl, mul_one, inv_mul_cancel₀ hne]
            · simp [hτ]

/-- **Tight frames, full unit-linear-form version:**
For any fractional ideal `Λ` of `E` satisfying `1 ≤ Λ` and `Λ * star Λ = (𝔇_{E/L})⁻¹` (hence
unimodular) with split-index free sublattice `b` (`c • Λ ≤ span b`, `(c) = I_split * star I_split`),
there exists `L₀ : ℕ` such that for EVERY `ℓ ≥ L₀`, there is an `IsOLTightFrame` of bound `ℓ` in
`Λ` containing a vector satisfying `HasUnitLinearFormOL T_E Λ p` for EVERY prime `p` and EVERY
`[New.PadicPlace p]`! -/
theorem exists_isOLTightFrame_with_unitLinearForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (h1 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≤ Λ)
    (hself : (Λ : FractionalIdeal (𝓞 E)⁰ E) * starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) =
      ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hc_mem : ∀ v ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E),
      c • v ∈ Submodule.span (𝓞 L) (Set.range b)) :
    ∃ L₀ : ℕ, ∀ ℓ : ℕ, L₀ ≤ ℓ →
      ∃ (K : ℕ) (w : Fin K → E),
        IsOLTightFrame T_E ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L))
          w 1 ℓ ∧
        ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
          ∃ m : Fin K, HasUnitLinearFormOL T_E Λ p (w m) := by
  obtain ⟨U, hU_mem, hU_unit⟩ := exists_universal_unitLinearForm_seeds T_E Λ h1
  have huni := isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself
  obtain ⟨L₀, hL₀⟩ := exists_isOLTightFrame_with_seeds hind hc₀ hcop hc0 hc_star hc_ideal
    huni b hb hc_mem U hU_mem
  refine ⟨L₀, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨K, w, hw_frame, hw_seeds⟩ := hL₀ ℓ hℓ
  refine ⟨K, w, hw_frame, fun p _ _ ↦ ?_⟩
  obtain ⟨u, huU, hu_unit⟩ := hU_unit p
  obtain ⟨m, rfl⟩ := hw_seeds u huU
  exact ⟨m, hu_unit⟩

/-- **Tight frames with Frobenius-coin multiplicity floor:**
Under the hypotheses of `exists_isOLTightFrame_with_unitLinearForm`, there exists a threshold
`M_min : ℕ` (with `M_min = ℓ₁ * (ℓ₁ + 1)`) such that for EVERY multiplicity floor `R : ℕ` and EVERY
bound `M ≥ ℓ₁ * (ℓ₁ + 1) + R * (2 * ℓ₁ + 1)`, there is an `IsOLTightFrame` of bound `M` in `Λ`
whose multiplicities are all `≥ R` and which contains a vector satisfying
`HasUnitLinearFormOL T_E Λ p` for EVERY prime `p` and EVERY `[New.PadicPlace p]`. -/
theorem exists_isOLTightFrame_with_multiplicity_floor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (h1 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≤ Λ)
    (hself : (Λ : FractionalIdeal (𝓞 E)⁰ E) * starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) =
      ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hc_mem : ∀ v ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E),
      c • v ∈ Submodule.span (𝓞 L) (Set.range b)) :
    ∃ ℓ₁ : ℕ, 0 < ℓ₁ ∧
      ∀ (M R : ℕ), ℓ₁ * (ℓ₁ + 1) + R * (ℓ₁ + (ℓ₁ + 1)) ≤ M →
        ∃ (I : Type) (_ : Fintype I) (w : I → E) (m : I → ℕ),
          IsOLTightFrame T_E
            ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w m M ∧
          (∀ i : I, R ≤ m i) ∧
          ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            ∃ i : I, HasUnitLinearFormOL T_E Λ p (w i) := by
  obtain ⟨L₀, hL₀⟩ := exists_isOLTightFrame_with_unitLinearForm hind hc₀ hcop hc0 hc_star hc_ideal
    Λ h1 hself b hb hc_mem
  let ℓ₁ : ℕ := max L₀ 1
  have hℓ₁_pos : 0 < ℓ₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  obtain ⟨K₁, w₁, hw₁, hu₁⟩ := hL₀ ℓ₁ (le_max_left _ _)
  obtain ⟨K₂, w₂, hw₂, -⟩ := hL₀ (ℓ₁ + 1) ((le_max_left _ _).trans (Nat.le_succ _))
  refine ⟨ℓ₁, hℓ₁_pos, fun M R hMR ↦ ?_⟩
  have hcop_1 : ℓ₁.Coprime (ℓ₁ + 1) := by simp
  obtain ⟨m, hm_frame, hm_R⟩ := IsOLTightFrame.of_coprime hw₁ hw₂ hcop_1 hMR
  refine ⟨Fin K₁ ⊕ Fin K₂, inferInstance, Sum.elim w₁ w₂, m, hm_frame, hm_R, fun p _ _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hu₁ p
  exact ⟨Sum.inl i, hi⟩

private theorem exists_isOLTightFrame_with_multiplicity_floor_of_seeds
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hU_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ u ∈ U, HasUnitLinearFormOL T_E Λ p u)
    (hU_span : (Λ : Set E) ⊆ Submodule.span (𝓞 L) (U : Set E))
    (L₀ : ℕ)
    (hL₀ : ∀ ℓ : ℕ, L₀ ≤ ℓ →
      ∃ (K : ℕ) (w : Fin K → E),
        IsOLTightFrame T_E ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L))
          w 1 ℓ ∧ ∀ u ∈ U, ∃ m : Fin K, w m = u) :
    let ℓ₁ : ℕ := max L₀ 1
    0 < ℓ₁ ∧
      ∀ (M R : ℕ), ℓ₁ * (ℓ₁ + 1) + R * (ℓ₁ + (ℓ₁ + 1)) ≤ M →
        ∃ (I : Type) (_ : Fintype I) (w : I → E) (m : I → ℕ),
          IsOLTightFrame T_E
            ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w m M ∧
          (∀ i : I, R ≤ m i) ∧
          (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            ∃ i : I, HasUnitLinearFormOL T_E Λ p (w i)) ∧
          (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            (∀ w_p : New.FinPlace E, (p : 𝓞 E) ∈ w_p.asIdeal →
              ¬ (differentIdeal (𝓞 L) (𝓞 E) ≤ w_p.asIdeal)) →
            ∀ φ : InfinitePlace L,
              ∃ a : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} → I → ℂ_[p],
                (∀ τ i, ‖a τ i‖ ≤ 1) ∧
                ∀ τ τ' : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ},
                  ∑ i : I, a τ i * New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i))) =
                    if τ = τ' then 1 else 0) := by
  intro ℓ₁
  have hℓ₁_pos : 0 < ℓ₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  obtain ⟨K₁, w₁, hw₁, hs₁⟩ := hL₀ ℓ₁ (le_max_left _ _)
  obtain ⟨K₂, w₂, hw₂, -⟩ := hL₀ (ℓ₁ + 1) ((le_max_left _ _).trans (Nat.le_succ _))
  refine ⟨hℓ₁_pos, fun M R hMR ↦ ?_⟩
  have hcop_1 : ℓ₁.Coprime (ℓ₁ + 1) := by simp
  obtain ⟨m, hm_frame, hm_R⟩ := IsOLTightFrame.of_coprime hw₁ hw₂ hcop_1 hMR
  let I := Fin K₁ ⊕ Fin K₂
  let w : I → E := Sum.elim w₁ w₂
  have hw_span : (Λ : Set E) ⊆ Submodule.span (𝓞 L) (Set.range w) := by
    refine hU_span.trans (Submodule.span_mono fun u hu ↦ ?_)
    obtain ⟨k, rfl⟩ := hs₁ u hu
    exact ⟨Sum.inl k, rfl⟩
  refine ⟨I, inferInstance, w, m, hm_frame, hm_R, fun p _ _ ↦ ?_, fun p _ _ hcop_diff φ ↦ ?_⟩
  · obtain ⟨u, huU, hu_unit⟩ := hU_unit p
    obtain ⟨k, rfl⟩ := hs₁ u huU
    exact ⟨Sum.inl k, hu_unit⟩
  · obtain ⟨u_p, huU, hu_unit⟩ := hU_unit p
    exact fiberSpan_of_generating_unramified hind Λ hcop_diff (hU u_p huU) hu_unit w hw_span φ

/-- **Effective Theorem 4.1(1) companion (`(R1)` + Frobenius floor + unramified `fiberSpan`):**
Given explicit bounds `(c2_min, c2_max, lam_m, lam_p, M_HU_bound)` and finite seed set `U ⊆ Λ`
containing both universal `HasUnitLinearFormOL` seeds and an `𝓞 L`-generating set of `Λ`, takes
`ℓ₁ = max (effectiveFrameThreshold ...) 1` explicitly and produces for every `M R` with
`ℓ₁ * (ℓ₁ + 1) + R * (2 * ℓ₁ + 1) ≤ M` an `IsOLTightFrame` of bound `M` with multiplicities `≥ R`,
unit linear forms at all primes `p`, and unramified `fiberSpan` at every prime coprime to
`differentIdeal (𝓞 L) (𝓞 E)`. -/
theorem exists_isOLTightFrame_with_multiplicity_floor_effective
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (hself : (Λ : FractionalIdeal (𝓞 E)⁰ E) * starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) =
      ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hc_mem : ∀ v ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E),
      c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hU_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ u ∈ U, HasUnitLinearFormOL T_E Λ p u)
    (hU_span : (Λ : Set E) ⊆ Submodule.span (𝓞 L) (U : Set E))
    (c2_min c2_max lam_m lam_p M_HU_bound : ℝ)
    (hc2_min_pos : 0 < c2_min)
    (hc2_bounds : ∀ φ : InfinitePlace L, c2_min ≤ ‖embOL T_L φ c‖ ^ 2 ∧ ‖embOL T_L φ c‖ ^ 2 ≤ c2_max)
    (hlam_m_pos : 0 < lam_m)
    (hlam_bounds : ∀ (φ : InfinitePlace L) (r : ι),
      lam_m ≤ (isHermitian_map_embOL T_L φ
        (gramIntMatrix_isHermitian (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb)).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ
        (gramIntMatrix_isHermitian (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb)).eigenvalues r ≤ lam_p)
    (hM_HU :
      (∑ φ : InfinitePlace L, ∑ i : ι, ∑ j : ι,
        ‖embOL T_L φ
          (H_seeds (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb U hU i j)‖) ≤
        M_HU_bound) :
    let ℓ₁ : ℕ :=
      max (effectiveFrameThreshold T_L hc₀ (Fintype.card ι) c2_min c2_max lam_m lam_p M_HU_bound) 1
    0 < ℓ₁ ∧
      ∀ (M R : ℕ), ℓ₁ * (ℓ₁ + 1) + R * (ℓ₁ + (ℓ₁ + 1)) ≤ M →
        ∃ (I : Type) (_ : Fintype I) (w : I → E) (m : I → ℕ),
          IsOLTightFrame T_E
            ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w m M ∧
          (∀ i : I, R ≤ m i) ∧
          (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            ∃ i : I, HasUnitLinearFormOL T_E Λ p (w i)) ∧
          (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            (∀ w_p : New.FinPlace E, (p : 𝓞 E) ∈ w_p.asIdeal →
              ¬ (differentIdeal (𝓞 L) (𝓞 E) ≤ w_p.asIdeal)) →
            ∀ φ : InfinitePlace L,
              ∃ a : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} → I → ℂ_[p],
                (∀ τ i, ‖a τ i‖ ≤ 1) ∧
                ∀ τ τ' : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ},
                  ∑ i : I, a τ i * New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i))) =
                    if τ = τ' then 1 else 0) :=
  exists_isOLTightFrame_with_multiplicity_floor_of_seeds hind Λ U hU hU_unit hU_span
    (effectiveFrameThreshold T_L hc₀ (Fintype.card ι) c2_min c2_max lam_m lam_p M_HU_bound)
    (exists_isOLTightFrame_with_seeds_effective hind hc₀ hcop hc0 hc_star hc_ideal
      (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb hc_mem U hU
      c2_min c2_max lam_m lam_p M_HU_bound hc2_min_pos hc2_bounds hlam_m_pos hlam_bounds hM_HU)

/-- **Effective tight frames, mixed-modulus companion:**
for `Odd D_bad` and `IsCoprime (D_bad : 𝓞 L) c_split`, takes
`ℓ₁ = max (effectiveFrameThresholdMixed ... D_bad ...) 1` explicitly (`K_loc ≤ mixedRankOneFactor L D_bad * n`)
and produces tight frames of bound `M` with multiplicities `≥ R`, unit linear forms at all primes,
and unramified `fiberSpan`. -/
theorem exists_isOLTightFrame_with_multiplicity_floor_mixed
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {D_bad : ℕ} (hodd : Odd D_bad)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c_split : 𝓞 L} (hc0 : c_split ≠ 0) (hc_star : star c_split = c_split)
    (hc_ideal : Ideal.span {c_split} = I_split * starIdeal I_split)
    (hcop_D : IsCoprime (D_bad : 𝓞 L) c_split)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (hself : (Λ : FractionalIdeal (𝓞 E)⁰ E) * starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) =
      ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹)
    (b : Module.Basis ι L E) (hb : ∀ i, b i ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hc_mem : ∀ v ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E),
      ((D_bad : 𝓞 L) * c_split) • v ∈ Submodule.span (𝓞 L) (Set.range b))
    (U : Finset E) (hU : ∀ u ∈ U, u ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hU_unit : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ u ∈ U, HasUnitLinearFormOL T_E Λ p u)
    (hU_span : (Λ : Set E) ⊆ Submodule.span (𝓞 L) (U : Set E))
    (c2_min c2_max lam_m lam_p M_HU_bound : ℝ)
    (hc2_min_pos : 0 < c2_min)
    (hc2_bounds : ∀ φ : InfinitePlace L,
      c2_min ≤ ‖embOL T_L φ ((D_bad : 𝓞 L) * c_split)‖ ^ 2 ∧
      ‖embOL T_L φ ((D_bad : 𝓞 L) * c_split)‖ ^ 2 ≤ c2_max)
    (hlam_m_pos : 0 < lam_m)
    (hlam_bounds : ∀ (φ : InfinitePlace L) (r : ι),
      lam_m ≤ (isHermitian_map_embOL T_L φ
        (gramIntMatrix_isHermitian (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb)).eigenvalues r ∧
      (isHermitian_map_embOL T_L φ
        (gramIntMatrix_isHermitian (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb)).eigenvalues r ≤ lam_p)
    (hM_HU :
      (∑ φ : InfinitePlace L, ∑ i : ι, ∑ j : ι,
        ‖embOL T_L φ
          (H_seeds (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb U hU i j)‖) ≤
        M_HU_bound) :
    let ℓ₁ : ℕ :=
      max (effectiveFrameThresholdMixed T_L hc₀ (Fintype.card ι) D_bad
        c2_min c2_max lam_m lam_p M_HU_bound) 1
    0 < ℓ₁ ∧
      ∀ (M R : ℕ), ℓ₁ * (ℓ₁ + 1) + R * (ℓ₁ + (ℓ₁ + 1)) ≤ M →
        ∃ (I : Type) (_ : Fintype I) (w : I → E) (m : I → ℕ),
          IsOLTightFrame T_E
            ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w m M ∧
          (∀ i : I, R ≤ m i) ∧
          (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            ∃ i : I, HasUnitLinearFormOL T_E Λ p (w i)) ∧
          (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            (∀ w_p : New.FinPlace E, (p : 𝓞 E) ∈ w_p.asIdeal →
              ¬ (differentIdeal (𝓞 L) (𝓞 E) ≤ w_p.asIdeal)) →
            ∀ φ : InfinitePlace L,
              ∃ a : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ} → I → ℂ_[p],
                (∀ τ i, ‖a τ i‖ ≤ 1) ∧
                ∀ τ τ' : {τ : InfinitePlace E // τ.comap (algebraMap L E) = φ},
                  ∑ i : I, a τ i * New.ιₚ (perPlaceScale T_E Λ τ'.1 * star (T_E.Φ τ'.1 (w i))) =
                    if τ = τ' then 1 else 0) :=
  exists_isOLTightFrame_with_multiplicity_floor_of_seeds hind Λ U hU hU_unit hU_span
    (effectiveFrameThresholdMixed T_L hc₀ (Fintype.card ι) D_bad c2_min c2_max lam_m lam_p M_HU_bound)
    (exists_isOLTightFrame_with_seeds_mixed hind hc₀ hodd hcop hc0 hc_star hc_ideal hcop_D
      (isOLUnimodular_of_mul_star_eq_inv_different (L := L) Λ hself) b hb hc_mem U hU
      c2_min c2_max lam_m lam_p M_HU_bound hc2_min_pos hc2_bounds hlam_m_pos hlam_bounds hM_HU)

end MainTheorems

end New.Tower
