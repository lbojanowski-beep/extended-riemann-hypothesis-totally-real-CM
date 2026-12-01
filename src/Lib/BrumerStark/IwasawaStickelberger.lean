module

public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormSubgroup
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
public import Lib.Base
public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import Lib.LFunctions.Hecke

import Lib.DeligneRibet.Bridge
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# CM Quadratic Hecke Characters and Critical Hecke Values

Canonical arithmetic objects in `Lib.Iwasawa`, built from Mathlib and TauCeti:
* `primesDividing`, `abGaloisGroupS`: the primes above `p` and the abelianized Galois group
  `G_{K,S}^{ab}`.
* `exists_intCast_eq_of_forall_prime_norm_padic_le_one`, `abs_smoothingFactor_le`: local-global
  `ℚ ∩ ⋂_ℓ ℤ_ℓ = ℤ` integrality and Euler factor bounds.
* `cmQuadChar`: the canonical quadratic Hecke character of `E / E⁺` for any CM number field `E`,
  via `TauCeti.ClassFieldTheory.ideleClassArtinMap`.
* `localEulerCoeff`, `localEulerSign`, `sDepletedHeckeL`, `HeckeFunctionalEqBoundAt`: canonical
  critical `S`-depleted Hecke L-values built from `New.Tower.heckeLContinued`, and
  `deligneRibet1980_smoothed_integrality`.
-/

@[expose] public section

noncomputable section

namespace Lib.Iwasawa

open Complex IsDedekindDomain NumberField
open scoped BigOperators NumberField Polynomial PowerSeries

/-! ### Primes above `p`, abelian Galois groups and Krull continuity -/

section PrimesAndGaloisGroups

open TauCeti.RestrictedRamification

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

/-- Maximal abelian extension Galois group `abGaloisGroupS K S := G_{K, S}^{ab}` for
Deligne–Ribet. -/
abbrev abGaloisGroupS (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) : Type _ :=
  TopologicalAbelianization (galoisGroupS K (AlgebraicClosure K) (S : Set _))

end PrimesAndGaloisGroups

/-! ### Local-global integrality: `ℚ ∩ ⋂_ℓ ℤ_ℓ = ℤ` and smoothing bounds -/

/-- A rational number `q` whose `ℓ`-adic norm in `ℚ_[ℓ]` is at most `1` at every prime `ℓ` is an
integer. -/
theorem exists_intCast_eq_of_forall_prime_norm_padic_le_one {q : ℚ}
    (hq : ∀ ℓ : ℕ, [Fact ℓ.Prime] → ‖(q : ℚ_[ℓ])‖ ≤ 1) : ∃ m : ℤ, (m : ℚ) = q := by
  rcases eq_or_ne q.den 1 with hden | hden
  · exact ⟨q.num, Rat.ext rfl (by simp [hden])⟩
  exfalso
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hden
  have : Fact p.Prime := ⟨hp⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Rat.zero_den] at hden
    exact hden rfl
  have hle : (padicValRat p q : ℤ) < 0 := by
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hnum_not_dvd : ¬ (p : ℤ) ∣ q.num := fun h ↦ by
      have hp_div : p ∣ q.num.natAbs := Int.natCast_dvd.mp h
      exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hpdvd hp_div)
    have hnum_val : multiplicity (p : ℤ) q.num = 0 :=
      multiplicity_eq_zero_of_not_dvd hnum_not_dvd
    have hden_pos : 1 ≤ multiplicity p q.den :=
      one_le_multiplicity_of_dvd q.den_nz hpdvd
    rw [padicValRat.multiplicity_sub_multiplicity, hnum_val]
    omega
  have hnot : ¬ ‖(q : ℚ_[p])‖ ≤ 1 := by
    have h := Padic.norm_ratCast_le_zpow_neg_iff (p := p) (q := q) (N := 0)
    simp only [neg_zero, zpow_zero] at h
    rw [h]
    push Not
    exact ⟨hq_ne, hle⟩
  exact hnot (hq p)

/-- Bound the `log₂` of each Euler smoothing factor `|1 - s · Nq^n| ≤ 1 + q^(n * [k:ℚ])`. -/
theorem abs_smoothingFactor_le {k : Type} [Field k] [NumberField k]
    {q : HeightOneSpectrum (𝓞 k)} {p_rat : ℕ} (hp_ne : p_rat ≠ 0)
    (hp_dvd : (p_rat : 𝓞 k) ∈ q.asIdeal) {s : ℤ} (hs : s = -1 ∨ s = 0 ∨ s = 1) (n : ℕ) :
    |(1 : ℝ) - (s : ℝ) * (Ideal.absNorm q.asIdeal : ℝ) ^ n| ≤
      (1 + (p_rat : ℝ) ^ (Module.finrank ℚ k * n)) := by
  have hnorm_le : Ideal.absNorm q.asIdeal ≤ p_rat ^ Module.finrank ℚ k := by
    have hsp_ne : Ideal.span {(p_rat : 𝓞 k)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
      exact hp_ne
    have hle : Ideal.span {(p_rat : 𝓞 k)} ≤ q.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr hp_dvd
    calc Ideal.absNorm q.asIdeal
        ≤ Ideal.absNorm (Ideal.span {(p_rat : 𝓞 k)}) :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hsp_ne))
            (Ideal.absNorm_dvd_absNorm_of_le hle)
      _ = p_rat ^ Module.finrank ℚ k := by
          rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hnorm_real : (Ideal.absNorm q.asIdeal : ℝ) ≤ (p_rat : ℝ) ^ Module.finrank ℚ k := by
    exact_mod_cast hnorm_le
  have hs_abs : |(s : ℝ)| ≤ 1 := by rcases hs with rfl | rfl | rfl <;> norm_num
  calc |(1 : ℝ) - (s : ℝ) * (Ideal.absNorm q.asIdeal : ℝ) ^ n|
      ≤ |(1 : ℝ)| + |(s : ℝ) * (Ideal.absNorm q.asIdeal : ℝ) ^ n| := abs_sub (1 : ℝ) _
    _ = 1 + |(s : ℝ)| * (Ideal.absNorm q.asIdeal : ℝ) ^ n := by
        rw [abs_one, abs_mul, abs_pow, Nat.abs_cast]
    _ ≤ 1 + 1 * ((p_rat : ℝ) ^ Module.finrank ℚ k) ^ n := by gcongr
    _ = 1 + (p_rat : ℝ) ^ (Module.finrank ℚ k * n) := by rw [one_mul, ← pow_mul]

/-! ### Canonical Quadratic Hecke Characters (`cmQuadChar`) -/

section QuadraticHeckeChars

open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

open Classical in
/-- Unique nontrivial `{±1}`-character on a group of cardinality `2`. -/
def quadSignHom {G : Type*} [Group G] (hcard : Nat.card G = 2) : G →* ℂˣ :=
  letI : Nonempty G := ⟨1⟩
  have htwo : ∃! y : G, y ≠ 1 := (Nat.card_eq_two_iff' (1 : G)).mp hcard
  have huniq : ∃ x : G, x ≠ 1 ∧ ∀ y : G, y = 1 ∨ y = x := by
    obtain ⟨x, hx, hxu⟩ := htwo
    exact ⟨x, hx, fun y ↦ if hy : y = 1 then Or.inl hy else Or.inr (hxu y hy)⟩
  have hsq : ∀ {a : G}, a ≠ 1 → a * a = 1 := fun {a} ha ↦ by
    obtain ⟨x, _, hall⟩ := huniq
    have hax : a = x := (hall a).resolve_left ha
    subst hax
    rcases hall (a * a) with h1 | hmul
    · exact h1
    · exact False.elim (ha (by simpa using hmul))
  have hne : ∀ {a b : G}, a ≠ 1 → b ≠ 1 → a = b := fun {a b} ha hb ↦ by
    obtain ⟨x, _, hall⟩ := huniq
    exact ((hall a).resolve_left ha).trans ((hall b).resolve_left hb).symm
  { toFun := fun g ↦ if g = 1 then 1 else -1
    map_one' := ite_eq_left rfl
    map_mul' := fun a b ↦ by
      by_cases ha : a = 1 <;> by_cases hb : b = 1
      · subst ha; subst hb; simp
      · subst ha; simp [hb]
      · subst hb; simp [ha]
      · have hab : a = b := hne ha hb
        subst hab
        simp [hsq ha, ha] }

private theorem quadSignHom_apply_of_ne_one {G : Type*} [Group G] (hcard : Nat.card G = 2)
    {g : G} (hg : g ≠ 1) : quadSignHom hcard g = -1 := by
  classical
  change (if g = 1 then (1 : ℂˣ) else -1) = -1
  exact ite_eq_right hg

theorem isAbelianGalois_of_finrank_two (A B : Type) [Field A] [Field B] [Algebra A B]
    [IsGalois A B] (h2 : Module.finrank A B = 2) : IsAbelianGalois A B := by
  have : FiniteDimensional A B := FiniteDimensional.of_finrank_eq_succ (n := 1) h2
  have hcard : Nat.card (B ≃ₐ[A] B) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (B ≃ₐ[A] B) := isCyclic_of_prime_card hcard
  have hcomm : IsMulCommutative (B ≃ₐ[A] B) :=
    letI : IsCyclic (B ≃ₐ[A] B) := hcyc
    ⟨⟨fun a b ↦ IsCyclic.commGroup.mul_comm a b⟩⟩
  exact IsAbelianGalois.mk

theorem continuous_ideleClassArtinMap (A B : Type) [Field A] [NumberField A] [Field B]
    [NumberField B] [Algebra A B] [IsAbelianGalois A B] :
    Continuous (ideleClassArtinMap A B) := by
  have : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite ℚ A B
  rw [continuous_discrete_rng]
  intro σ
  rw [isOpen_iff_mem_nhds]
  intro c hc
  have hopen : IsOpen ((ideleClassArtinMap A B).ker : Set (IdeleClassGroup (𝓞 A) A)) := by
    rw [ker_ideleClassArtinMap]
    exact isOpen_range_ideleClassNormMap A B
  have hopen_coset : IsOpen ((fun x : IdeleClassGroup (𝓞 A) A ↦ c⁻¹ * x) ⁻¹'
      ((ideleClassArtinMap A B).ker : Set (IdeleClassGroup (𝓞 A) A))) :=
    hopen.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (IsOpen.mem_nhds hopen_coset (by simp)) ?_
  intro x hx
  rw [Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one] at hx
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← hx]
  exact hc

/-- Generic quadratic Hecke character attached to any quadratic Galois extension `B / A` of number
fields (`ker = N_{B/A}(C_B)`). -/
noncomputable def quadHeckeChar (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] [IsGalois A B] (h2 : Module.finrank A B = 2) :
    NumberField.HeckeCharacter (𝓞 A) A :=
  letI : IsAbelianGalois A B := isAbelianGalois_of_finrank_two A B h2
  let hcard : Nat.card (B ≃ₐ[A] B) = 2 := by
    have : FiniteDimensional A B := FiniteDimensional.of_finrank_eq_succ (n := 1) h2
    rw [IsGalois.card_aut_eq_finrank, h2]
  { toFun := fun c ↦ ((quadSignHom hcard (ideleClassArtinMap A B c) : ℂˣ) : ℂ)
    map_one' := by simp
    map_mul' := fun x y ↦ by simp [map_mul]
    continuous_toFun :=
      (Units.continuous_val.comp continuous_of_discreteTopology).comp
        (continuous_ideleClassArtinMap A B) }

theorem quadHeckeChar_apply_eq_one_or_neg_one {A B : Type} [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B] [IsGalois A B] (h2 : Module.finrank A B = 2)
    (c : IdeleClassGroup (𝓞 A) A) :
    quadHeckeChar A B h2 c = 1 ∨ quadHeckeChar A B h2 c = -1 := by
  classical
  have : IsAbelianGalois A B := isAbelianGalois_of_finrank_two A B h2
  let hcard : Nat.card (B ≃ₐ[A] B) = 2 := by
    have : FiniteDimensional A B := FiniteDimensional.of_finrank_eq_succ (n := 1) h2
    rw [IsGalois.card_aut_eq_finrank, h2]
  change ((quadSignHom hcard (ideleClassArtinMap A B c) : ℂˣ) : ℂ) = 1 ∨
    ((quadSignHom hcard (ideleClassArtinMap A B c) : ℂˣ) : ℂ) = -1
  by_cases h : ideleClassArtinMap A B c = 1
  · left; simp [quadSignHom, h]
  · right; simp [quadSignHom, h]

theorem quadHeckeChar_sq_eq_one {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] [IsGalois A B] (h2 : Module.finrank A B = 2) (c : IdeleClassGroup (𝓞 A) A) :
    quadHeckeChar A B h2 c ^ 2 = 1 := by
  rcases quadHeckeChar_apply_eq_one_or_neg_one h2 c with h | h <;> simp [h]

theorem quadHeckeChar_isUnramifiedAt_of_isUnramifiedIn {A B : Type} [Field A] [NumberField A]
    [Field B] [NumberField B] [Algebra A B] [IsGalois A B] (h2 : Module.finrank A B = 2)
    (v : HeightOneSpectrum (𝓞 A)) (hv : Algebra.IsUnramifiedIn (𝓞 B) v.asIdeal) :
    (quadHeckeChar A B h2).IsUnramifiedAt v := by
  let : IsAbelianGalois A B := isAbelianGalois_of_finrank_two A B h2
  rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]
  intro u
  have hu_unit : IsUnit ((u : v.adicCompletionIntegers A) : v.adicCompletion A) :=
    IsUnit.map (v.adicCompletionIntegers A).subtype u.isUnit
  have hu_val : Valued.v ((u : v.adicCompletionIntegers A) : v.adicCompletion A) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
  have hu_valu : ValuativeRel.valuation (v.adicCompletion A) (hu_unit.unit : v.adicCompletion A) = 1 := by
    have heqv : (Valued.v : Valuation (v.adicCompletion A) (WithZero (Multiplicative ℤ))).IsEquiv
        (ValuativeRel.valuation (v.adicCompletion A)) :=
      ValuativeRel.isEquiv _ _
    have hle1 : ValuativeRel.valuation (v.adicCompletion A) (hu_unit.unit : v.adicCompletion A) ≤ 1 := by
      have h := (heqv (hu_unit.unit : v.adicCompletion A) 1).mp
      rw [map_one, map_one] at h
      exact h hu_val.le
    have hge1 : 1 ≤ ValuativeRel.valuation (v.adicCompletion A) (hu_unit.unit : v.adicCompletion A) := by
      have h := (heqv 1 (hu_unit.unit : v.adicCompletion A)).mp
      rw [map_one, map_one] at h
      exact h hu_val.ge
    exact le_antisymm hle1 hge1
  have hu_norm : normalizedValuation (v.adicCompletion A) hu_unit.unit = 1 :=
    (TauCeti.normalizedValuation_eq_one_iff hu_unit.unit).mpr hu_valu
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 A) (𝓞 B) v
  have hw_lies : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
  have hw_unr : Algebra.IsUnramifiedAt (𝓞 A) w.asIdeal := hv w.asIdeal w.isPrime hw_lies
  have hart_loc : localArtinAt A B v hu_unit.unit = 1 :=
    localArtinAt_eq_one_of_normalizedValuation_eq_one v w hu_norm
  have hart_glob : ideleClassArtinMap A B
      (IdeleClassGroup.ofAdicCompletion (𝓞 A) A v hu_unit.unit) = 1 := by
    refine Group.Abelianization.of_injective ?_
    have h1 := of_ideleClassArtinMap A B IsSepClosed.lift
      (IdeleClassGroup.ofAdicCompletion (𝓞 A) A v hu_unit.unit)
    rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul] at h1
    rw [IdeleClassGroup.ofAdicCompletion_apply, h1, hart_loc, map_one]
  change (NumberField.HeckeCharacter.restrict (quadHeckeChar A B h2) v)
      (hu_unit.unit : v.adicCompletion A) = 1
  rw [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  dsimp only [MonoidHom.comp_apply, MonoidHom.coe_toHomUnits, quadHeckeChar,
    ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hart_glob, map_one, Units.val_one]

/-- Canonical CM quadratic Hecke character `χ_{E/E⁺}` on `IdeleClassGroup (𝓞 E⁺) E⁺` via global
class field theory (`ideleClassArtinMap E⁺ E`). -/
noncomputable def cmQuadChar (E : Type) [Field E] [NumberField E] [IsCMField E] :
    NumberField.HeckeCharacter (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E) :=
  quadHeckeChar (maximalRealSubfield E) E
    (Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E)

theorem cmQuadChar_sq_eq_one (E : Type) [Field E] [NumberField E] [IsCMField E]
    (c : IdeleClassGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    cmQuadChar E c ^ 2 = 1 :=
  quadHeckeChar_sq_eq_one _ c

theorem cmQuadChar_pow_sq_eq_one (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (c : IdeleClassGroup (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)) :
    (cmQuadChar E ^ n) c ^ 2 = 1 := by
  rw [ContinuousMonoidHom.pow_apply, ← pow_mul, mul_comm, pow_mul, cmQuadChar_sq_eq_one, one_pow]

theorem cmQuadChar_pow_isFiniteOrder (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) :
    HeckeCharacterIsFiniteOrder (cmQuadChar E ^ n) :=
  ⟨2, by decide, cmQuadChar_pow_sq_eq_one E n⟩

theorem cmQuadChar_ofCompletion_neg_one (E : Type) [Field E] [NumberField E] [IsCMField E]
    (v : InfinitePlace (maximalRealSubfield E)) :
    cmQuadChar E (IdeleClassGroup.ofCompletion (𝓞 (maximalRealSubfield E))
      (maximalRealSubfield E) v (-1)) = -1 := by
  let EPlus := maximalRealSubfield E
  let : IsAbelianGalois EPlus E :=
    isAbelianGalois_of_finrank_two EPlus E (Algebra.IsQuadraticExtension.finrank_eq_two EPlus E)
  let w : InfinitePlace E := (IsCMField.equivInfinitePlace E).symm v
  have hw_lies : w.LiesOver v :=
    ⟨by ext x; exact IsCMField.equivInfinitePlace_symm_apply (K := E) v x⟩
  have hv_eq : w.comap (algebraMap EPlus E) = v := (IsCMField.equivInfinitePlace E).apply_symm_apply v
  have hw_ram : w.IsRamified EPlus :=
    InfinitePlace.isRamified_iff.mpr
      ⟨IsTotallyComplex.isComplex w, hv_eq ▸ IsTotallyReal.isReal v⟩
  have hart : ideleClassArtinMap EPlus E (IdeleClassGroup.ofCompletion (𝓞 EPlus) EPlus v (-1)) =
      TauCeti.NumberField.complexConjugationAt EPlus w hw_ram := by
    apply Group.Abelianization.of_injective
    have h1 := of_ideleClassArtinMap EPlus E IsSepClosed.lift
      (IdeleClassGroup.ofCompletion (𝓞 EPlus) EPlus v (-1))
    rw [IdeleClassGroup.ofCompletion_apply, globalArtinMap_infiniteLocal, toMul_ofMul] at h1
    rw [IdeleClassGroup.ofCompletion_apply, h1]
    exact infiniteLocalArtinAt_eq_complexConjugationAt v w hw_ram (by simp)
  have hne1 := TauCeti.NumberField.complexConjugationAt_ne_one EPlus w hw_ram
  dsimp only [cmQuadChar, quadHeckeChar, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [hart, quadSignHom_apply_of_ne_one _ hne1, Units.val_neg, Units.val_one]

theorem cmQuadChar_isUnramifiedAt_of_isUnramifiedIn (E : Type) [Field E] [NumberField E]
    [IsCMField E] (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) :
    (cmQuadChar E).IsUnramifiedAt v :=
  quadHeckeChar_isUnramifiedAt_of_isUnramifiedIn _ v hv

end QuadraticHeckeChars

/-! ### Canonical Critical Hecke Euler Factors and `(S, T)`-Smoothed `L`-Values -/

section HeckeCriticalValues

open Classical in
/-- Canonical local Euler coefficient `a_v(χ) ∈ ℂ`: `χ.localValue v` when `χ` is unramified at `v`,
and `0` otherwise. -/
def localEulerCoeff {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) : ℂ :=
  if χ.IsUnramifiedAt v then χ.localValue v else 0

open Classical in
/-- Canonical integer Euler sign `s_v(χ) ∈ {-1, 0, 1}` for quadratic characters. -/
def localEulerSign {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  if χ.IsUnramifiedAt v then (if χ.localValue v = 1 then 1 else -1) else 0

theorem localEulerSign_mem {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (v : HeightOneSpectrum (𝓞 K)) :
    localEulerSign χ v = -1 ∨ localEulerSign χ v = 0 ∨ localEulerSign χ v = 1 := by
  classical
  dsimp only [localEulerSign]
  split_ifs <;> simp

theorem localEulerSign_coe_eq_of_sq_eq_one {K : Type} [Field K] [NumberField K]
    {χ : NumberField.HeckeCharacter (𝓞 K) K} (hsq : ∀ c, χ c ^ 2 = 1)
    (v : HeightOneSpectrum (𝓞 K)) :
    (localEulerSign χ v : ℂ) = localEulerCoeff χ v := by
  classical
  dsimp only [localEulerSign, localEulerCoeff]
  by_cases hu : χ.IsUnramifiedAt v
  · rw [ite_eq_left hu, ite_eq_left hu]
    obtain ⟨π, hπ⟩ := (Valued.v : Valuation (v.adicCompletion K)
      (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
    have hπ0 : (π : v.adicCompletion K) ≠ 0 := by
      intro h0
      have hvp := hπ.val_pos
      simp [h0] at hvp
    have hval_sq : χ.localValue v ^ 2 = 1 := by
      rw [hu.localValue_eq (π : v.adicCompletion K) hπ]
      change (χ.restrict v) ((hπ0.isUnit.unit : (v.adicCompletion K)ˣ) : v.adicCompletion K) ^ 2 = 1
      rw [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
      exact hsq _
    rcases sq_eq_one_iff.mp hval_sq with h1 | hneg1
    · simp [h1]
    · have hne1 : χ.localValue v ≠ 1 := by rw [hneg1]; norm_num
      rw [ite_eq_right hne1, hneg1]
      norm_num
  · simp [hu]

/-- Canonical `S`-depleted Hecke L-function `L_S(s, χ) = L(s, χ) ∏_{v ∈ S} (1 - χ(v) Nv^{-s})`
defined using `New.Tower.heckeLContinued`. -/
def sDepletedHeckeL {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (s : ℂ) : ℂ :=
  New.Tower.heckeLContinued χ hfin s *
    ∏ v ∈ S, (1 - localEulerCoeff χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))

theorem sDepletedHeckeL_at_one_sub {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    {n : ℕ} (hn : 1 ≤ n) :
    sDepletedHeckeL S χ hfin (1 - (n : ℤ) : ℂ) =
      New.Tower.heckeLContinued χ hfin (1 - (n : ℤ) : ℂ) *
        ∏ v ∈ S, (1 - localEulerCoeff χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (n - 1)) := by
  dsimp only [sDepletedHeckeL]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hexp : (-(1 - (n : ℤ) : ℂ)) = ((n - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [hexp, Complex.cpow_natCast]

/-- Classical functional equation size bound at `s = 1 - n` (`n ≥ 2`), specialized
to everywhere-unramified quadratic characters `χ` (such as `cmQuadChar E` under `hunram2`; omits
the conductor factor `N(𝔣_χ)^n`): `L(1 - n, χ) ≠ 0` and
`‖L(1 - n, χ)‖ ≤ |d_K|^n · ((n - 1)! · 2)^[K : ℚ]`. -/
def HeckeFunctionalEqBoundAt (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (n : ℕ) : Prop :=
  New.Tower.heckeLContinued χ hfin (1 - (n : ℤ) : ℂ) ≠ 0 ∧
    ‖New.Tower.heckeLContinued χ hfin (1 - (n : ℤ) : ℂ)‖ ≤
      ((NumberField.discr K).natAbs : ℝ) ^ n *
        (((n.pred.factorial : ℝ) * 2) ^ Module.finrank ℚ K)

open Classical in
/-- Unconditional Deligne–Ribet `(S, T)`-smoothed rationality and `ℓ`-adic integrality of
`sDepletedHeckeL S χ hfin (1 - n)` (`n ≥ 2`) for every finite-order quadratic Hecke character `χ`
unramified outside `S` over any totally real number field `K`. -/
theorem deligneRibet1980_smoothed_integrality (K : Type) [Field K] [NumberField K]
    [IsTotallyReal K]
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (hunram : ∀ v ∉ S, χ.IsUnramifiedAt v) (hquad : ∀ c, χ c ^ 2 = 1)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ L_S : ℚ,
      (L_S : ℂ) = sDepletedHeckeL S χ hfin (1 - (n : ℤ) : ℂ) ∧
      ∀ q ∈ T, ∀ p_rat : ℕ, p_rat.Prime → (p_rat : 𝓞 K) ∈ q.asIdeal →
        (∀ v ∈ S, ¬ ((p_rat : 𝓞 K) ∈ v.asIdeal)) →
        ∀ ℓ : ℕ, [Fact ℓ.Prime] → ℓ ≠ p_rat →
          ‖((1 - (localEulerSign χ q : ℚ) * (Ideal.absNorm q.asIdeal : ℚ) ^ n) *
            L_S : ℚ_[ℓ])‖ ≤ 1 := by
  obtain ⟨L_S, hLS, h_int⟩ :=
    Lib.DeligneRibet.heckeSDepleted_smoothed_integrality S T χ hfin hunram hquad n hn
  refine ⟨L_S, ?_, ?_⟩
  · refine hLS.trans ?_
    simp only [sDepletedHeckeL, localEulerCoeff]
  · intro q hq p_rat hp_rat hqp hS_p ℓ hfact_ℓ hℓ_ne
    have hq_int := h_int q hq p_rat hp_rat hqp hS_p ℓ hℓ_ne
    have hsign : (localEulerSign χ q : ℚ) =
        if χ.IsUnramifiedAt q then (if χ.localValue q = 1 then (1 : ℚ) else -1) else 0 := by
      dsimp only [localEulerSign]
      split_ifs <;> norm_num
    rw [hsign]
    simpa only [Rat.cast_one] using hq_int

end HeckeCriticalValues

end Lib.Iwasawa
