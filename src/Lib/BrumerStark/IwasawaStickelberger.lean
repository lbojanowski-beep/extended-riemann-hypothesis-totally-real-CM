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
public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Basic
public import TauCeti.NumberTheory.Cyclotomic.Stickelberger.Smoothing
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.Basic
public import TauCeti.NumberTheory.Padics.Measure.CharacterIntegral
public import TauCeti.RingTheory.Iwasawa.Pseudomeasure
public import Lib.Base
public import Lib.BrumerStark.LambdaModule
public import Lib.LFunctions.ClassField
public import Lib.LFunctions.Hecke

import Lib.DeligneRibet.Bridge
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.Padics.Measure.FiniteAlgebra
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Stickelberger Elements, CM Quadratic Hecke Characters, and Deligne–Ribet Pseudomeasures

Constructs canonical arithmetic objects in `Lib.Iwasawa` using Mathlib and TauCeti:
* `exists_intCast_eq_of_forall_prime_norm_padic_le_one`, `padicValNat_two_le_log2`,
  `abs_smoothingFactor_le`: local-global `ℚ ∩ ⋂_ℓ ℤ_ℓ = ℤ` integrality and Euler factor bounds.
* `cmQuadChar`: the canonical quadratic Hecke character of `E / E⁺` for any CM number field `E`,
  via `TauCeti.ClassFieldTheory.ideleClassArtinMap`.
* `cmQuadCharOfI`: the canonical totally odd quadratic Hecke character of `K(i) / K` for any
  totally real number field `K`.
* `localEulerCoeff`, `localEulerSign`, `sDepletedHeckeL`, `stSmoothedHeckeL`,
  `HeckeFunctionalEqBoundAt`: canonical critical `S`-depleted and `(S, T)`-smoothed Hecke
  L-values built from `New.Tower.heckeLContinued`.
* `drMeasureAlg`, `drTotalQuot`, `drPseudomeasures`, `drClearedPowerSeries`,
  `IsDeligneRibetInterpolation`: canonical Deligne–Ribet pseudomeasures in
  `TauCeti.Iwasawa.pseudomeasures` over `D(G_{K,S}^{ab}, ℤ_[2])`.
* `Atsuta2019Rel`, `Wiles1990Rel`, `AbelianBaseDescentBridge`: canonical `Prop` formulations of
  Atsuta (2019) `Thm 1.1` = `Thm 2.9`, Wiles (1990) `Thm 6.2`, and the `BS2_lead` Step 4–5
  base-descent bound.
-/

@[expose] public section

noncomputable section

namespace Lib.Iwasawa

open Complex IsDedekindDomain NumberField
open scoped BigOperators NumberField Polynomial PowerSeries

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

/-- For any nonzero integer `m`, `padicValNat 2 m.natAbs ≤ Nat.log2 m.natAbs`. -/
theorem padicValNat_two_le_log2 {m : ℤ} (hm : m ≠ 0) :
    padicValNat 2 m.natAbs ≤ Nat.log2 m.natAbs := by
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hdvd : 2 ^ padicValNat 2 m.natAbs ∣ m.natAbs := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd 2 m.natAbs
  have hle : 2 ^ padicValNat 2 m.natAbs ≤ m.natAbs := Nat.le_of_dvd hm_pos hdvd
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_pow (b := 2) (by decide) (padicValNat 2 m.natAbs)).symm.trans_le
    (Nat.log_mono_right hle)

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

/-! ### Cyclotomic `K = ℚ` Stickelberger unit test -/

/-- At rational level `m ≥ 2`, `(b - [b]) θ_m` is integral (`TauCeti.smoothedStickelberger`) and
evaluating `θ_m` at any nontrivial Dirichlet character `χ` recovers `B_{1, χ⁻¹}`. -/
example (m : ℕ) [NeZero m] (b : ℕ) (hb : b.Coprime m)
    {χ : DirichletCharacter ℚ m} (hχ : χ ≠ 1) :
    TauCeti.smoothedStickelberger m b ∈ TauCeti.stickelbergerIdeal m ∧
      MonoidAlgebra.lift ℚ ℚ (ZMod m)ˣ ((χ : ZMod m →* ℚ).comp (Units.coeHom (ZMod m)))
        (TauCeti.stickelberger m) = χ⁻¹.generalizedBernoulli 1 :=
  ⟨TauCeti.smoothedStickelberger_mem_stickelbergerIdeal hb,
    TauCeti.lift_stickelberger_eq_generalizedBernoulli m hχ⟩

/-! ### Canonical Quadratic Hecke Characters (`cmQuadChar` & `cmQuadCharOfI`) -/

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

theorem cmQuadChar_isFiniteOrder (E : Type) [Field E] [NumberField E] [IsCMField E] :
    HeckeCharacterIsFiniteOrder (cmQuadChar E) :=
  ⟨2, by decide, cmQuadChar_sq_eq_one E⟩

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

theorem cmQuadChar_pow_totallyEvenOrOdd (E : Type) [Field E] [NumberField E] [IsCMField E]
    (n : ℕ) : HeckeCharacterIsTotallyEvenOrOdd (cmQuadChar E ^ n) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    intro v
    rw [ContinuousMonoidHom.pow_apply, ← two_mul, pow_mul, cmQuadChar_sq_eq_one, one_pow]
  · right
    intro v
    rw [ContinuousMonoidHom.pow_apply, pow_add, pow_one, pow_mul, cmQuadChar_sq_eq_one, one_pow,
      one_mul, cmQuadChar_ofCompletion_neg_one]

theorem cmQuadChar_isUnramifiedAt_of_isUnramifiedIn (E : Type) [Field E] [NumberField E]
    [IsCMField E] (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal) :
    (cmQuadChar E).IsUnramifiedAt v :=
  quadHeckeChar_isUnramifiedAt_of_isUnramifiedIn _ v hv

/-- Canonical `4`-th cyclotomic extension `K(i)` inside `AlgebraicClosure K` for totally real `K`. -/
noncomputable def imagQuadField (K : Type) [Field K] [NumberField K] :
    IntermediateField K (AlgebraicClosure K) :=
  cycPowSubfield K (AlgebraicClosure K) 2 2

theorem finrank_imagQuadField (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    Module.finrank K (imagQuadField K) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) 4
  have hL_eq : imagQuadField K = IntermediateField.adjoin K {ζ} := by
    refine le_antisymm ?_ ?_
    · rw [imagQuadField, cycPowSubfield, IntermediateField.adjoin_le_iff]
      intro z hz
      have hz4 : z ^ 4 = 1 := by simpa using hz
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz4
      exact pow_mem (IntermediateField.subset_adjoin K _ rfl) i
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin K _ (by simpa using hζ.pow_eq_one)
  have hζ2_ne : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hζ2 : ζ ^ 2 = -1 := by
    have h4 : (ζ ^ 2) ^ 2 = 1 := by simpa [← pow_mul] using hζ.pow_eq_one
    exact (sq_eq_one_iff.mp h4).resolve_left hζ2_ne
  have hζ_not_mem : ζ ∉ (algebraMap K (AlgebraicClosure K)).range := by
    rintro ⟨r, hr⟩
    let w : InfinitePlace K := Classical.choice inferInstance
    let φ : AlgebraicClosure K →+* ℂ :=
      let : Algebra K ℂ := w.embedding.toAlgebra
      (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom
    have hφr : φ (algebraMap K (AlgebraicClosure K) r) = w.embedding r := by
      let : Algebra K ℂ := w.embedding.toAlgebra
      exact IsAlgClosed.lift.commutes r
    have hwR : w.IsReal := IsTotallyReal.isReal w
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff] at hwR
    have hconj : star (w.embedding r) = w.embedding r := by
      rw [RCLike.star_def, ← ComplexEmbedding.conjugate_coe_eq]
      exact RingHom.congr_fun hwR r
    have him0 : (w.embedding r).im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hsq_neg1 : (w.embedding r) ^ 2 = -1 := by
      rw [← hφr, hr, ← map_pow, hζ2, map_neg, map_one]
    have hre := congrArg Complex.re hsq_neg1
    rw [sq, Complex.mul_re, him0, mul_zero, sub_zero, Complex.neg_re, Complex.one_re] at hre
    nlinarith [mul_self_nonneg (w.embedding r).re]
  have hdvd : minpoly K ζ ∣ Polynomial.X ^ 2 + 1 := by
    refine minpoly.dvd K ζ ?_
    simp [hζ2]
  have hdeg_le : (minpoly K ζ).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hdvd (by
      intro h0
      have := congrArg (Polynomial.eval (0 : K)) h0
      simp at this)).trans (by simp)
  have hdeg_ge : 2 ≤ (minpoly K ζ).natDegree := by
    by_contra hlt
    have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) ζ)
    have hdeg1 : (minpoly K ζ).natDegree = 1 := by omega
    have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) ζ)
    have hc := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have hcoeff1 : (minpoly K ζ).coeff 1 = 1 := by
      rw [← hdeg1, ← Polynomial.leadingCoeff]
      exact hmon.leadingCoeff
    rw [hcoeff1, Polynomial.C_1, one_mul] at hc
    have hroot : Polynomial.aeval ζ (minpoly K ζ) = 0 := minpoly.aeval K ζ
    rw [hc] at hroot
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    exact hζ_not_mem ⟨-(minpoly K ζ).coeff 0,
      by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hroot).symm⟩
  have hdeg : (minpoly K ζ).natDegree = 2 := le_antisymm hdeg_le hdeg_ge
  rw [hL_eq, IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) ζ), hdeg]

theorem isGalois_imagQuadField (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    IsGalois K (imagQuadField K) := by
  have : Normal K (imagQuadField K) := by
    refine IntermediateField.normal_iff_forall_map_le'.2 fun σ ↦ ?_
    rw [imagQuadField, cycPowSubfield, IntermediateField.map_le_iff_le_comap,
      IntermediateField.adjoin_le_iff]
    intro z hz
    change σ z ∈ IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ 2 ^ 2 = 1}
    exact IntermediateField.subset_adjoin K _ (by
      change (σ z) ^ 2 ^ 2 = 1
      rw [← map_pow, hz, map_one])
  exact IsGalois.mk

/-- Canonical totally odd quadratic Hecke character `ω_K` of `K(i) / K` unramified outside `2` for
any totally real number field `K`. -/
noncomputable def cmQuadCharOfI (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    NumberField.HeckeCharacter (𝓞 K) K :=
  letI : FiniteDimensional K (imagQuadField K) :=
    FiniteDimensional.of_finrank_eq_succ (n := 1) (finrank_imagQuadField K)
  letI : NumberField (imagQuadField K) := NumberField.of_module_finite K _
  letI : IsGalois K (imagQuadField K) := isGalois_imagQuadField K
  quadHeckeChar K (imagQuadField K) (finrank_imagQuadField K)

theorem cmQuadCharOfI_sq_eq_one (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (c : IdeleClassGroup (𝓞 K) K) : cmQuadCharOfI K c ^ 2 = 1 :=
  letI : FiniteDimensional K (imagQuadField K) :=
    FiniteDimensional.of_finrank_eq_succ (n := 1) (finrank_imagQuadField K)
  letI : NumberField (imagQuadField K) := NumberField.of_module_finite K _
  letI : IsGalois K (imagQuadField K) := isGalois_imagQuadField K
  quadHeckeChar_sq_eq_one (finrank_imagQuadField K) c

theorem cmQuadCharOfI_isUnramifiedAt_of_two_notMem (K : Type) [Field K] [NumberField K]
    [IsTotallyReal K] (v : HeightOneSpectrum (𝓞 K)) (hv : (2 : 𝓞 K) ∉ v.asIdeal) :
    (cmQuadCharOfI K).IsUnramifiedAt v := by
  let : FiniteDimensional K (imagQuadField K) :=
    FiniteDimensional.of_finrank_eq_succ (n := 1) (finrank_imagQuadField K)
  let : NumberField (imagQuadField K) := NumberField.of_module_finite K _
  let : IsGalois K (imagQuadField K) := isGalois_imagQuadField K
  refine quadHeckeChar_isUnramifiedAt_of_isUnramifiedIn (finrank_imagQuadField K) v fun Q _ _ ↦ ?_
  have hcyc : IsCyclotomicExtension {4} K (imagQuadField K) := by
    rw [IsCyclotomicExtension.iff_singleton (n := 4) (A := K) (B := imagQuadField K)]
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) 4
    let ζL : imagQuadField K := ⟨ζ, IntermediateField.subset_adjoin K _ (by simpa using hζ.pow_eq_one)⟩
    have hζL : IsPrimitiveRoot ζL 4 := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    refine ⟨⟨ζL, hζL⟩, fun x ↦ ?_⟩
    change x ∈ Algebra.adjoin K {b : imagQuadField K | b ^ 4 = 1}
    have hx_alg : (x : AlgebraicClosure K) ∈ Algebra.adjoin K {ζ : AlgebraicClosure K | ζ ^ 4 = 1} := by
      have hxL : (x : AlgebraicClosure K) ∈
          (IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ 4 = 1}).toSubalgebra := by
        change (x : AlgebraicClosure K) ∈ IntermediateField.adjoin K {ζ : AlgebraicClosure K | ζ ^ 4 = 1}
        simpa [imagQuadField, cycPowSubfield] using x.2
      rwa [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        fun _ _ ↦ Algebra.IsAlgebraic.isAlgebraic _] at hxL
    have hsub_map : Algebra.adjoin K {ζ : AlgebraicClosure K | ζ ^ 4 = 1} =
        (Algebra.adjoin K {b : imagQuadField K | b ^ 4 = 1}).map (imagQuadField K).val := by
      rw [AlgHom.map_adjoin]
      congr 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_image, IntermediateField.coe_val]
      constructor
      · intro hy
        exact ⟨⟨y, IntermediateField.subset_adjoin K _ (by simpa using hy)⟩,
          Subtype.ext (by simp [hy]), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact congrArg Subtype.val hw
    rw [hsub_map, Subalgebra.mem_map] at hx_alg
    obtain ⟨y, hy, hyx⟩ := hx_alg
    obtain rfl : y = x := Subtype.ext hyx
    exact hy
  have h4_not : ((4 : ℕ) : 𝓞 K) ∉ v.asIdeal := by
    rw [show (4 : ℕ) = 2 * 2 by decide, Nat.cast_mul]
    intro hmem
    exact hv (Ideal.IsPrime.mem_or_mem v.isPrime hmem |>.elim id id)
  exact IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem (imagQuadField K) 4 h4_not Q

private theorem fixingOpenNormalSubgroup_eq_of_algEquiv {A B₁ B₂ : Type} [Field A] [NumberField A]
    [Field B₁] [NumberField B₁] [Algebra A B₁] [IsGalois A B₁]
    [Field B₂] [NumberField B₂] [Algebra A B₂] [IsGalois A B₂] (e : B₁ ≃ₐ[A] B₂) :
    TauCeti.fixingOpenNormalSubgroup A B₁ = TauCeti.fixingOpenNormalSubgroup A B₂ := by
  let ι₂ : B₂ →ₐ[A] SeparableClosure A := IsSepClosed.lift
  let ι₁ : B₁ →ₐ[A] SeparableClosure A := IsSepClosed.lift
  let ψ₁ : B₁ →ₐ[A] SeparableClosure A := ι₂.comp e.toAlgHom
  have hmem : ∀ (φ ψ : B₁ →ₐ[A] SeparableClosure A), φ.fieldRange ≤ ψ.fieldRange := by
    intro φ ψ z hz
    obtain ⟨x, hx⟩ := hz
    subst hx
    let P := minpoly A x
    have hx_int : IsIntegral A x := Algebra.IsIntegral.isIntegral x
    have hsplit : (P.map (algebraMap A B₁)).Splits := @Normal.splits A B₁ _ _ _ IsGalois.to_normal x
    have hroot : Polynomial.IsRoot (P.map (algebraMap A (SeparableClosure A))) (φ x) := by
      rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map]
      change Polynomial.aeval (φ x) P = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hprod : (P.map (algebraMap A B₁)).map ψ.toRingHom =
        P.map (algebraMap A (SeparableClosure A)) := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun r ↦ ψ.commutes r
    have hmem_roots : φ x ∈ (P.map (algebraMap A (SeparableClosure A))).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx_int))).mpr hroot
    rw [← hprod, hsplit.roots_map ψ.toRingHom, Multiset.mem_map] at hmem_roots
    obtain ⟨y, _, hy⟩ := hmem_roots
    exact ⟨y, hy⟩
  have hr1 : ι₁.fieldRange = ψ₁.fieldRange := le_antisymm (hmem ι₁ ψ₁) (hmem ψ₁ ι₁)
  have hr2 : ψ₁.fieldRange = ι₂.fieldRange := by
    ext z
    simp only [ψ₁, AlgHom.mem_fieldRange, AlgHom.coe_comp, Function.comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨y, hy⟩ ↦ ⟨e.symm y, by simpa using hy⟩⟩
  exact OpenNormalSubgroup.toSubgroup_injective <| by
    change (TauCeti.fixingOpenNormalSubgroup A B₁).toSubgroup =
      (TauCeti.fixingOpenNormalSubgroup A B₂).toSubgroup
    rw [TauCeti.fixingOpenNormalSubgroup_toSubgroup ι₁,
      TauCeti.fixingOpenNormalSubgroup_toSubgroup ι₂, hr1, hr2]

theorem cmQuadChar_isUnramifiedAt_of_two_notMem_of_hasRoot4 (E : Type) [Field E] [NumberField E]
    [IsCMField E] (hiE : ∃ iE : E, iE ^ 2 = -1)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : (2 : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal) :
    (cmQuadChar E).IsUnramifiedAt v := by
  let EPlus := maximalRealSubfield E
  obtain ⟨iE, hiE2⟩ := hiE
  let : IsAbelianGalois EPlus E :=
    isAbelianGalois_of_finrank_two EPlus E (Algebra.IsQuadraticExtension.finrank_eq_two EPlus E)
  let : FiniteDimensional EPlus (imagQuadField EPlus) :=
    FiniteDimensional.of_finrank_eq_succ (n := 1) (finrank_imagQuadField EPlus)
  let : NumberField (imagQuadField EPlus) := NumberField.of_module_finite EPlus _
  let : IsGalois EPlus (imagQuadField EPlus) := isGalois_imagQuadField EPlus
  let : IsAbelianGalois EPlus (imagQuadField EPlus) :=
    isAbelianGalois_of_finrank_two EPlus (imagQuadField EPlus) (finrank_imagQuadField EPlus)
  let e_alg : AlgebraicClosure EPlus →ₐ[EPlus] AlgebraicClosure E := IsAlgClosed.lift
  have hiE_alg : (algebraMap E (AlgebraicClosure E) iE) ^ 2 = -1 := by
    rw [← map_pow, hiE2, map_neg, map_one]
  let φ : imagQuadField EPlus →ₐ[EPlus] AlgebraicClosure E :=
    e_alg.comp (imagQuadField EPlus).val
  have hmemE : ∀ x : imagQuadField EPlus, ∃ y : E,
      algebraMap E (AlgebraicClosure E) y = φ x := by
    let S_sub : IntermediateField EPlus (AlgebraicClosure EPlus) :=
      { carrier := {z | ∃ y : E, algebraMap E (AlgebraicClosure E) y = e_alg z}
        mul_mem' := by rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a * b, by simp [ha, hb]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := by rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨a + b, by simp [ha, hb]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun r ↦
          ⟨algebraMap EPlus E r, by
            rw [e_alg.commutes]
            exact (IsScalarTower.algebraMap_apply EPlus E (AlgebraicClosure E) r).symm⟩
        inv_mem' := by rintro _ ⟨a, ha⟩; exact ⟨a⁻¹, by simp [ha]⟩ }
    have hle : imagQuadField EPlus ≤ S_sub := by
      rw [imagQuadField, cycPowSubfield, IntermediateField.adjoin_le_iff]
      intro z hz
      have hz4 : (e_alg z) ^ 4 = 1 := by
        have hz4' : z ^ 4 = 1 := by simpa using hz
        rw [← map_pow, hz4', map_one]
      have hsq : ((e_alg z) ^ 2) ^ 2 = 1 := by simpa [← pow_mul] using hz4
      rcases sq_eq_one_iff.mp hsq with h1 | hneg1
      · rcases sq_eq_one_iff.mp h1 with h1' | hneg1'
        · exact ⟨1, by simp [h1']⟩
        · exact ⟨-1, by simp [hneg1']⟩
      · have hprod : (e_alg z - algebraMap E (AlgebraicClosure E) iE) *
            (e_alg z + algebraMap E (AlgebraicClosure E) iE) = 0 := by
          calc (e_alg z - algebraMap E (AlgebraicClosure E) iE) *
                (e_alg z + algebraMap E (AlgebraicClosure E) iE)
              = (e_alg z) ^ 2 - (algebraMap E (AlgebraicClosure E) iE) ^ 2 := by ring
            _ = (-1) - (-1) := by rw [hneg1, hiE_alg]
            _ = 0 := sub_self _
        rcases mul_eq_zero.mp hprod with h | h
        · exact ⟨iE, (sub_eq_zero.mp h).symm⟩
        · exact ⟨-iE, by simp [add_eq_zero_iff_eq_neg.mp h]⟩
    exact fun x ↦ hle x.2
  choose toFunE htoFunE using hmemE
  let fHom : imagQuadField EPlus →ₐ[EPlus] E :=
    { toFun := toFunE
      map_one' := (algebraMap E (AlgebraicClosure E)).injective (by simp [htoFunE])
      map_mul' := fun x y ↦ (algebraMap E (AlgebraicClosure E)).injective (by simp [htoFunE])
      map_zero' := (algebraMap E (AlgebraicClosure E)).injective (by simp [htoFunE])
      map_add' := fun x y ↦ (algebraMap E (AlgebraicClosure E)).injective (by simp [htoFunE])
      commutes' := fun r ↦ (algebraMap E (AlgebraicClosure E)).injective (by
        rw [htoFunE]
        exact (e_alg.commutes r).trans
          (IsScalarTower.algebraMap_apply EPlus E (AlgebraicClosure E) r).symm) }
  have hf_inj : Function.Injective fHom := fHom.injective
  have hf_surj : Function.Surjective fHom := by
    have heq : Module.finrank EPlus (imagQuadField EPlus) = Module.finrank EPlus E := by
      rw [finrank_imagQuadField, Algebra.IsQuadraticExtension.finrank_eq_two]
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      ((LinearEquiv.ofInjective fHom.toLinearMap hf_inj).finrank_eq.symm.trans heq))
  let e : imagQuadField EPlus ≃ₐ[EPlus] E := AlgEquiv.ofBijective fHom ⟨hf_inj, hf_surj⟩
  have hker_eq : (ideleClassArtinMap EPlus (imagQuadField EPlus)).ker =
      (ideleClassArtinMap EPlus E).ker := by
    rw [ker_ideleClassArtinMap, ker_ideleClassArtinMap,
      ← globalNormSubgroup_fixingOpenNormalSubgroup (K := EPlus) (imagQuadField EPlus),
      ← globalNormSubgroup_fixingOpenNormalSubgroup (K := EPlus) E,
      fixingOpenNormalSubgroup_eq_of_algEquiv e]
  have hcm_eq : cmQuadChar E = cmQuadCharOfI EPlus := by
    ext c
    by_cases hc : c ∈ (ideleClassArtinMap EPlus E).ker
    · have hc' : c ∈ (ideleClassArtinMap EPlus (imagQuadField EPlus)).ker := hker_eq ▸ hc
      rw [MonoidHom.mem_ker] at hc hc'
      change quadHeckeChar EPlus E _ c = quadHeckeChar EPlus (imagQuadField EPlus) _ c
      dsimp only [quadHeckeChar, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hc, hc', map_one, map_one]
    · have hc' : c ∉ (ideleClassArtinMap EPlus (imagQuadField EPlus)).ker := hker_eq ▸ hc
      rw [MonoidHom.mem_ker] at hc hc'
      change quadHeckeChar EPlus E _ c = quadHeckeChar EPlus (imagQuadField EPlus) _ c
      dsimp only [quadHeckeChar, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [quadSignHom_apply_of_ne_one _ hc, quadSignHom_apply_of_ne_one _ hc']
  rw [hcm_eq]
  exact cmQuadCharOfI_isUnramifiedAt_of_two_notMem EPlus v hv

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

/-- Canonical `(S, T)`-smoothed Hecke L-function
`L_{S, T}(s, χ) = L_S(s, χ) ∏_{q ∈ T} (1 - χ(q) Nq^{1 - s})`. -/
def stSmoothedHeckeL {K : Type} [Field K] [NumberField K]
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (s : ℂ) : ℂ :=
  sDepletedHeckeL S χ hfin s *
    ∏ q ∈ T, (1 - localEulerCoeff χ q * (Ideal.absNorm q.asIdeal : ℂ) ^ (1 - s))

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

theorem sDepletedHeckeL_ne_zero_of_heckeLContinued_ne_zero {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hfin : HeckeCharacterIsFiniteOrder χ)
    (hsq : ∀ c, χ c ^ 2 = 1) {n : ℕ} (hn : 2 ≤ n)
    (hL : New.Tower.heckeLContinued χ hfin (1 - (n : ℤ) : ℂ) ≠ 0) :
    sDepletedHeckeL S χ hfin (1 - (n : ℤ) : ℂ) ≠ 0 := by
  rw [sDepletedHeckeL_at_one_sub S χ hfin (by omega)]
  refine mul_ne_zero hL (Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_)
  rw [← localEulerSign_coe_eq_of_sq_eq_one hsq v]
  have hnorm_pos : 1 < Ideal.absNorm v.asIdeal := by
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top
    omega
  have hpow_ge : (2 : ℤ) ≤ (Ideal.absNorm v.asIdeal : ℤ) ^ (n - 1) := by
    have h2 : (2 : ℤ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast hnorm_pos
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ (Ideal.absNorm v.asIdeal : ℤ) ^ 1 := by gcongr
      _ ≤ (Ideal.absNorm v.asIdeal : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hZ : (1 - localEulerSign χ v * (Ideal.absNorm v.asIdeal : ℤ) ^ (n - 1)) ≠ 0 := by
    rcases localEulerSign_mem χ v with h | h | h <;> simp [h] <;> omega
  intro hC
  exact hZ (Int.cast_injective (α := ℂ) (by push_cast; exact hC))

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

/-! ### Canonical Deligne–Ribet Pseudomeasures & Cleared Power Series -/

section DeligneRibetPseudomeasures

open TauCeti TauCeti.Iwasawa TauCeti.RestrictedRamification
open scoped AbstractMeasure

instance instCompactSpaceAbGaloisGroupS (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CompactSpace (abGaloisGroupS K S) :=
  Quotient.compactSpace

instance instT2SpaceAbGaloisGroupS (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    T2Space (abGaloisGroupS K S) :=
  haveI : IsClosed ((commutator (galoisGroupS K (AlgebraicClosure K) (S : Set _))).topologicalClosure :
      Set (galoisGroupS K (AlgebraicClosure K) (S : Set _))) :=
    Subgroup.isClosed_topologicalClosure _
  inferInstance

instance instLocallyCompactSpaceAbGaloisGroupS (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (abGaloisGroupS K S) :=
  haveI : WeaklyLocallyCompactSpace (abGaloisGroupS K S) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  haveI : R1Space (abGaloisGroupS K S) := T2Space.r1Space
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Measure algebra `D(G_{K,S}^{ab}, ℤ_[p])` for Deligne–Ribet `p`-adic L-functions. -/
abbrev drMeasureAlg (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ) [Fact p.Prime] : Type _ :=
  D(abGaloisGroupS K S, ℤ_[p])

/-- Total quotient ring `Q(D(G_{K,S}^{ab}, ℤ_[p]))`. -/
abbrev drTotalQuot (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ) [Fact p.Prime] : Type _ :=
  Localization (nonZeroDivisors (drMeasureAlg K S p))

instance instFaithfulSMulDrTotalQuot (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ) [Fact p.Prime] :
    FaithfulSMul (drMeasureAlg K S p) (drTotalQuot K S p) :=
  ⟨fun h ↦ IsLocalization.injective (drTotalQuot K S p) le_rfl
    (by simpa [Algebra.smul_def, mul_one] using h 1)⟩

/-- Canonical `TauCeti.Iwasawa.pseudomeasures` submodule on `G_{K,S}^{ab}` with `ℤ_[p]`
coefficients. -/
abbrev drPseudomeasures (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ) [Fact p.Prime] :=
  TauCeti.Iwasawa.pseudomeasures
    (AbstractMeasure.diracHom (G := abGaloisGroupS K S) (R := ℤ_[p])) (drTotalQuot K S p)

noncomputable def abGalSLiftToAbelian {K A : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) [Group A] [IsMulCommutative A] [TopologicalSpace A]
    [T2Space A] (hom : galoisGroupS K (AlgebraicClosure K) (S : Set _) →ₜ* A) :
    abGaloisGroupS K S →ₜ* A :=
  let hker_closed : IsClosed (hom.toMonoidHom.ker :
      Set (galoisGroupS K (AlgebraicClosure K) (S : Set _))) :=
    isClosed_singleton.preimage hom.continuous
  let ker_le : (commutator (galoisGroupS K (AlgebraicClosure K) (S : Set _))).topologicalClosure ≤
      hom.toMonoidHom.ker :=
    (commutator (galoisGroupS K (AlgebraicClosure K) (S : Set _))).topologicalClosure_minimal (by
      change ⁅(⊤ : Subgroup (galoisGroupS K (AlgebraicClosure K) (S : Set _))), ⊤⁆ ≤
        hom.toMonoidHom.ker
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact (IsMulCommutative.is_comm (M := A)).comm _ _)
      hker_closed
  let φ : abGaloisGroupS K S →* A := QuotientGroup.lift _ hom.toMonoidHom ker_le
  { toFun := φ
    map_one' := φ.map_one
    map_mul' := φ.map_mul
    continuous_toFun := by
      rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
      exact hom.continuous }

/-- Full `p`-adic cyclotomic character on `abGaloisGroupS K S` (via `cyclotomicCharacter` on `K_S`). -/
noncomputable def abGalS_cycCharacter (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (p : ℕ) [Fact p.Prime] :
    abGaloisGroupS K S →ₜ* ℤ_[p]ˣ :=
  let M_S := maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)
  let hom : galoisGroupS K (AlgebraicClosure K) (S : Set _) →ₜ* ℤ_[p]ˣ :=
    ⟨(cyclotomicCharacter M_S p).comp (MulSemiringAction.toRingAut Gal(M_S / K) M_S),
      cyclotomicCharacter.continuous p K M_S⟩
  abGalSLiftToAbelian S hom

/-- Continuous restriction homomorphism `abGaloisGroupS K S →ₜ* (L ≃ₐ[K] L)` for any finite abelian
subextension `L ≤ K_S`. -/
noncomputable def abGalS_resToSub (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)) :
    abGaloisGroupS K S →ₜ* (L ≃ₐ[K] L) :=
  let M_S := maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _)
  let L_S : IntermediateField K M_S := L.restrict hL
  let eL : L_S ≃ₐ[K] L := (IntermediateField.restrictAlgEquiv hL).symm
  haveI : Normal K L_S := Normal.of_algEquiv eL.symm
  haveI : IsGalois K L_S := IsGalois.mk
  haveI : T2Space (L ≃ₐ[K] L) := krullTopology_t2
  let toL : galoisGroupS K (AlgebraicClosure K) (S : Set _) →ₜ* (L ≃ₐ[K] L) :=
    ⟨(AlgEquiv.autCongr eL).toMonoidHom.comp (AlgEquiv.restrictNormalHom L_S),
      (continuous_autCongr_krull eL).comp (InfiniteGalois.restrictNormalHom_continuous L_S)⟩
  abGalSLiftToAbelian S toL

/-- Finite-order Hecke character of `K` associated to `ψ : Gal(L / K) →* ℂˣ` via global Artin
reciprocity `ideleClassArtinMap K L`. -/
noncomputable def galHeckeCharOfAbSub (K : Type) [Field K] [NumberField K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (ψ : (L ≃ₐ[K] L) →* ℂˣ) : NumberField.HeckeCharacter (𝓞 K) K :=
  haveI : NumberField L := NumberField.of_module_finite K L
  { toFun := fun c ↦ ((ψ (TauCeti.ClassFieldTheory.ideleClassArtinMap K L c) : ℂˣ) : ℂ)
    map_one' := by simp
    map_mul' := fun x y ↦ by simp
    continuous_toFun :=
      (Units.continuous_val.comp continuous_of_discreteTopology).comp
        (continuous_ideleClassArtinMap K L) }

open Classical in
/-- Evaluates a measure `μ : drMeasureAlg K S 2` against `ψ · κ_cyc^n` in an arbitrary
`ℤ_[2]`-algebra `A`, where `ψ : Gal(L/K) →* Aˣ` is pulled back along `abGalS_resToSub`. -/
noncomputable def abGalS_evalMeasureFinChar (K : Type) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _))
    (A : Type*) [CommRing A] [Algebra ℤ_[2] A] (ψ : (L ≃ₐ[K] L) →* Aˣ) (n : ℕ)
    (μ : drMeasureAlg K S 2) : A :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let res := abGalS_resToSub K S L hL
  let κ := abGalS_cycCharacter K S 2
  ∑ σ : L ≃ₐ[K] L,
    (ψ σ : A) * algebraMap ℤ_[2] A (μ
      { toFun := fun g ↦ if res g = σ then ((κ g : ℤ_[2]) ^ n) else 0
        continuous_toFun := by
          rw [continuous_iff_continuousAt]
          intro g
          by_cases hg : res g = σ
          · have hev : ∀ᶠ x in nhds g,
                (if res x = σ then ((κ x : ℤ_[2]) ^ n) else 0) = ((κ x : ℤ_[2]) ^ n) :=
              Filter.mem_of_superset ((isOpen_discrete {σ}).preimage res.continuous |>.mem_nhds hg)
                fun x hx ↦ ite_eq_left hx
            exact ((Units.continuous_val.comp κ.continuous).pow n).continuousAt.congr
              (hev.mono fun _ h ↦ h.symm)
          · have hev : ∀ᶠ x in nhds g,
                (if res x = σ then ((κ x : ℤ_[2]) ^ n) else 0) = 0 :=
              Filter.mem_of_superset
                ((isClosed_discrete {σ}).isOpen_compl.preimage res.continuous |>.mem_nhds hg)
                fun x hx ↦ ite_eq_right hx
            exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm) })

theorem ringHom_injective_of_charZero_numberField {C_f O : Type*}
    [Field C_f] [NumberField C_f] [CommRing O] [IsDomain O] [CharZero O]
    (ι : 𝓞 C_f →+* O) : Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  let I : Ideal (𝓞 C_f) := Ideal.span {x}
  have hI0 : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hx0
  have hnorm0 : Ideal.absNorm I ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hI0
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  have hzero : (Ideal.absNorm I : O) = 0 := by
    calc (Ideal.absNorm I : O) = ι ((Ideal.absNorm I : ℕ) : 𝓞 C_f) := (map_natCast ι _).symm
      _ = ι (x * y) := by rw [hy]
      _ = ι x * ι y := map_mul ι x y
      _ = 0 := by rw [hx, zero_mul]
  exact hnorm0 (Nat.cast_eq_zero.mp hzero)

/-- Canonical Deligne–Ribet `2`-adic `L`-function interpolation predicate (`DR80` Thm `(0.4)`,
`(0.5)`, Main Thm `(8.2)`): `Φ : drPseudomeasures K S 2` interpolates `(ε · κ^n)` to
`L_S(1 - n, ε)` for every finite abelian extension `L ≤ K_S`, every finite-order character
`ψ : Gal(L / K) →* (𝓞 C_f)ˣ`, and every critical integer `n ≥ 1`. -/
def IsDeligneRibetInterpolation (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Φ : drPseudomeasures K S 2) : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] [IsAbelianGalois K L]
    (hL : L ≤ maxUnramifiedOutside K (AlgebraicClosure K) (S : Set _))
    (C_f : Type) [Field C_f] [NumberField C_f]
    (ψ : (L ≃ₐ[K] L) →* (𝓞 C_f)ˣ) (n : ℕ), 1 ≤ n →
    ∀ (O : Type) [CommRing O] [New.PadicIntegerRing O 2]
      (ι_p : 𝓞 C_f →+* O) (ι_C : C_f →+* ℂ),
      let emb_C : (𝓞 C_f)ˣ →* ℂˣ :=
        Units.map (ι_C.comp (algebraMap (𝓞 C_f) C_f)).toMonoidHom
      let ε_C := galHeckeCharOfAbSub K L (emb_C.comp ψ)
      have hfin : HeckeCharacterIsFiniteOrder ε_C :=
        ⟨Nat.card (L ≃ₐ[K] L), Nat.card_pos, fun c ↦ by
          have : NumberField L := NumberField.of_module_finite K L
          change (ι_C (algebraMap (𝓞 C_f) C_f
              (ψ (TauCeti.ClassFieldTheory.ideleClassArtinMap K L c) : 𝓞 C_f))) ^
            Nat.card (L ≃ₐ[K] L) = 1
          rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one',
            map_one, Units.val_one, map_one, map_one]⟩
      let ι_p_frac : C_f →+* FractionRing O :=
        IsFractionRing.lift (A := 𝓞 C_f) (K := C_f) (L := FractionRing O)
          (g := (algebraMap O (FractionRing O)).comp ι_p)
          ((IsFractionRing.injective O (FractionRing O)).comp
            (ringHom_injective_of_charZero_numberField ι_p))
      ∃ val : C_f, ι_C val = sDepletedHeckeL S ε_C hfin (1 - (n : ℤ) : ℂ) ∧
        ∀ c : abGaloisGroupS K S,
          algebraMap O (FractionRing O)
            (abGalS_evalMeasureFinChar K S L hL O ((Units.map ι_p.toMonoidHom).comp ψ) n
              (TauCeti.Iwasawa.numerator
                (AbstractMeasure.diracHom (G := abGaloisGroupS K S) (R := ℤ_[2]))
                (drTotalQuot K S 2) c Φ)) =
            (algebraMap O (FractionRing O) (ι_p (ψ (abGalS_resToSub K S L hL c))) *
              algebraMap ℤ_[2] (FractionRing O) ((abGalS_cycCharacter K S 2 c : ℤ_[2]) ^ n) - 1) *
            ι_p_frac val

open Classical in
/-- Project the cleared measure `(δ(c₀) - 1) · Φ` onto the `σ`-slice of
`ℤ_[2][[cycZpGal k 2]]` for `σ : K ≃ₐ[k] K`. -/
noncomputable def drClearedMeasureSlice (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsAbelianGalois k K]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K 2)
    (hram : primesDividing k 2 ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S)
    (σ : K ≃ₐ[k] K) (Φ : drPseudomeasures k S 2) :
    TauCeti.completedGroupAlgebra ℤ_[2] (cycZpGal k 2) :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : T2Space (K ≃ₐ[k] K) := krullTopology_t2
  haveI : CompactSpace (K ≃ₐ[k] K) := inferInstance
  haveI : LocallyCompactSpace (K ≃ₐ[k] K) :=
    haveI : WeaklyLocallyCompactSpace (K ≃ₐ[k] K) :=
      ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
    haveI : R1Space (K ≃ₐ[k] K) := T2Space.r1Space
    WeaklyLocallyCompactSpace.locallyCompactSpace
  haveI : T2Space (cycZpGal k 2) := krullTopology_t2
  haveI : CompactSpace (cycZpGal k 2) := inferInstance
  haveI : LocallyCompactSpace (cycZpGal k 2) :=
    haveI : WeaklyLocallyCompactSpace (cycZpGal k 2) :=
      ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
    haveI : R1Space (cycZpGal k 2) := T2Space.r1Space
    WeaklyLocallyCompactSpace.locallyCompactSpace
  let c₀ := clearingElem k K 2 S hdisj hram
  let μ₀ : drMeasureAlg k S 2 :=
    TauCeti.Iwasawa.numerator (AbstractMeasure.diracHom (G := abGaloisGroupS k S) (R := ℤ_[2]))
      (drTotalQuot k S 2) c₀ Φ
  let μ_prod : D((K ≃ₐ[k] K) × cycZpGal k 2, ℤ_[2]) :=
    (abGaloisGroupS_projProd k K 2 S hdisj hram).mapAlgHom μ₀
  let pU (U : OpenNormalSubgroup (cycZpGal k 2)) :
      ((K ≃ₐ[k] K) × cycZpGal k 2) →ₜ* ((K ≃ₐ[k] K) × (cycZpGal k 2 ⧸ U.toSubgroup)) :=
    (ContinuousMonoidHom.id (K ≃ₐ[k] K)).prodMap U.toSubgroup.quotientMkContinuousMonoidHom
  let sliceAddHom (U : OpenNormalSubgroup (cycZpGal k 2)) :
      MonoidAlgebra ℤ_[2] ((K ≃ₐ[k] K) × (cycZpGal k 2 ⧸ U.toSubgroup)) →+
        MonoidAlgebra ℤ_[2] (cycZpGal k 2 ⧸ U.toSubgroup) :=
    { toFun := fun x ↦ x.coeff.sum fun p r ↦ if p.1 = σ then MonoidAlgebra.single p.2 r else 0
      map_zero' := by simp
      map_add' := fun a b ↦ by
        simp only [MonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ ↦ by simp)
          (fun _ _ _ ↦ by split_ifs <;> simp [MonoidAlgebra.single_add]) }
  let sliceU (U : OpenNormalSubgroup (cycZpGal k 2)) :
      MonoidAlgebra ℤ_[2] (cycZpGal k 2 ⧸ U.toSubgroup) :=
    sliceAddHom U ((pU U).finiteProjectionAlgHom μ_prod)
  TauCeti.completedGroupAlgebra.mk ℤ_[2] (cycZpGal k 2) sliceU fun U V hUV ↦ by
    let fUV : cycZpGal k 2 ⧸ U.toSubgroup →* cycZpGal k 2 ⧸ V.toSubgroup :=
      QuotientGroup.mapOfLE hUV
    have hcomp_c : ((pU V : C((K ≃ₐ[k] K) × cycZpGal k 2,
          (K ≃ₐ[k] K) × (cycZpGal k 2 ⧸ V.toSubgroup))) =
        (⟨Prod.map id fUV, continuous_of_discreteTopology⟩ :
          C((K ≃ₐ[k] K) × (cycZpGal k 2 ⧸ U.toSubgroup),
            (K ≃ₐ[k] K) × (cycZpGal k 2 ⧸ V.toSubgroup))).comp (pU U)) := by
      ext ⟨a, b⟩ <;> simp [pU, fUV]
    have hproj_eq : (pU V).finiteProjectionAlgHom μ_prod =
        MonoidAlgebra.mapDomain (Prod.map id fUV) ((pU U).finiteProjectionAlgHom μ_prod) := by
      apply MonoidAlgebra.coeff_injective
      rw [MonoidAlgebra.coeff_mapDomain, ContinuousMonoidHom.finiteProjectionAlgHom_apply,
        ContinuousMonoidHom.finiteProjectionAlgHom_apply, MonoidAlgebra.coeff_ofCoeff,
        MonoidAlgebra.coeff_ofCoeff, hcomp_c, AbstractMeasure.finiteProjection_comp]
      rfl
    change MonoidAlgebra.mapDomain fUV (sliceAddHom U ((pU U).finiteProjectionAlgHom μ_prod)) =
      sliceAddHom V ((pU V).finiteProjectionAlgHom μ_prod)
    rw [hproj_eq]
    induction ((pU U).finiteProjectionAlgHom μ_prod) using MonoidAlgebra.induction_linear with
    | zero => simp [map_zero]
    | add x y ihx ihy => simp only [map_add, MonoidAlgebra.mapDomain_add, ihx, ihy]
    | single p r =>
      rcases p with ⟨τ, q⟩
      change MonoidAlgebra.mapDomain fUV
          ((MonoidAlgebra.single (τ, q) r).coeff.sum fun p₀ r₀ ↦
            if p₀.1 = σ then MonoidAlgebra.single p₀.2 r₀ else 0) =
        ((MonoidAlgebra.mapDomain (Prod.map id fUV) (MonoidAlgebra.single (τ, q) r)).coeff.sum
          fun p₀ r₀ ↦ if p₀.1 = σ then MonoidAlgebra.single p₀.2 r₀ else 0)
      rw [MonoidAlgebra.mapDomain_single]
      by_cases hτ : τ = σ
      · subst hτ
        simp [MonoidAlgebra.coeff_single, MonoidAlgebra.mapDomain_single]
      · simp [MonoidAlgebra.coeff_single, hτ]

/-- Cleared Deligne–Ribet `χ`-branch power series `g_{Φ, χ} ∈ O⟦X⟧`, obtained by evaluating the
`χ`-projection of `(δ(c₀) - 1) · Φ` along `cycPowerSeriesCoord k 2 : ℤ_[2]⟦X⟧ ≃ₐ ℤ_[2][[Γ_k]]`. -/
noncomputable def drClearedPowerSeries (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] [IsAbelianGalois k K]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K 2)
    (hram : primesDividing k 2 ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S)
    (O : Type) [CommRing O] [New.PadicIntegerRing O 2]
    (Φ : drPseudomeasures k S 2) (χ : (K ≃ₐ[k] K) →* Oˣ) : O⟦X⟧ :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  baseChangePowerSeriesEquiv O 2
    (∑ σ : K ≃ₐ[k] K,
      (χ σ : O) ⊗ₜ[ℤ_[2]]
        (cycPowerSeriesCoord k 2).symm (drClearedMeasureSlice k K S hdisj hram σ Φ))

open Classical in
/-- Canonical **Atsuta (2019)** `2`-adic Iwasawa Main Conjecture relation (`Thm 1.1` = `Thm 2.9` +
`Conj. 2.6` + `Rmk 2.7` in *J. Number Theory* 204): over `O⟦X⟧`, clearing the denominator `2^[k:ℚ]`
(and `X` when `χ ≠ 1`) identifies `charIdeal O⟦X⟧ M_χ` with `Ideal.span {drClearedPowerSeries ...}`. -/
def Atsuta2019Rel (k K : Type) [Field k] [NumberField k] [IsTotallyReal k]
    [Field K] [NumberField K] [IsTotallyReal K] [Algebra k K] [IsAbelianGalois k K]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K 2)
    (hram : primesDividing k 2 ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S)
    (O : Type) [CommRing O] [New.PadicIntegerRing O 2]
    (Φ : drPseudomeasures k S 2) (χ : (K ≃ₐ[k] K) →* Oˣ) : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let d := Module.finrank ℚ k
  let M_χ := isotypicQuotient O 2 (ramifiedProPGalModExtAction k K 2 S hdisj) χ
  let g_Φ := drClearedPowerSeries k K S hdisj hram O Φ χ
  if χ = 1 then
    Ideal.span {(2 : O⟦X⟧) ^ d} * TauCeti.Iwasawa.charIdeal O⟦X⟧ M_χ = Ideal.span {g_Φ}
  else
    Ideal.span {(2 : O⟦X⟧) ^ d * (PowerSeries.X : O⟦X⟧)} *
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M_χ = Ideal.span {g_Φ}

/-- Base-changed Kummer power-series involution `O⟦X⟧ ≃ₐ[O] O⟦X⟧` sending `1 + X ↦ u • (1 + X)⁻¹`. -/
noncomputable def kummerPowerSeriesBaseChange (O : Type) [CommRing O]
    [New.PadicIntegerRing O 2] (u : ℤ_[2]ˣ) : O⟦X⟧ ≃ₐ[O] O⟦X⟧ :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let σ : ℤ_[2]⟦X⟧ ≃ₐ[ℤ_[2]] ℤ_[2]⟦X⟧ :=
    kummerPowerSeriesEquiv u (two_dvd_sub_one_of_unit u)
  let e_ten_hom : TensorProduct ℤ_[2] O ℤ_[2]⟦X⟧ →ₐ[O] TensorProduct ℤ_[2] O ℤ_[2]⟦X⟧ :=
    { toFun := Algebra.TensorProduct.map (AlgHom.id ℤ_[2] O) σ.toAlgHom
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun o ↦ by
        change Algebra.TensorProduct.map (AlgHom.id ℤ_[2] O) σ.toAlgHom (o ⊗ₜ[ℤ_[2]] (1 : ℤ_[2]⟦X⟧)) =
          o ⊗ₜ[ℤ_[2]] (1 : ℤ_[2]⟦X⟧)
        simp }
  let e_ten_inv : TensorProduct ℤ_[2] O ℤ_[2]⟦X⟧ →ₐ[O] TensorProduct ℤ_[2] O ℤ_[2]⟦X⟧ :=
    { toFun := Algebra.TensorProduct.map (AlgHom.id ℤ_[2] O) σ.symm.toAlgHom
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun o ↦ by
        change Algebra.TensorProduct.map (AlgHom.id ℤ_[2] O) σ.symm.toAlgHom
            (o ⊗ₜ[ℤ_[2]] (1 : ℤ_[2]⟦X⟧)) = o ⊗ₜ[ℤ_[2]] (1 : ℤ_[2]⟦X⟧)
        simp }
  let e_ten : TensorProduct ℤ_[2] O ℤ_[2]⟦X⟧ ≃ₐ[O] TensorProduct ℤ_[2] O ℤ_[2]⟦X⟧ :=
    AlgEquiv.ofAlgHom e_ten_hom e_ten_inv
      (AlgHom.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul o g => simp [e_ten_hom, e_ten_inv]
        | add x y hx hy =>
          rw [AlgHom.comp_apply, map_add, map_add, ← AlgHom.comp_apply, hx,
            ← AlgHom.comp_apply, hy, map_add])
      (AlgHom.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul o g => simp [e_ten_hom, e_ten_inv]
        | add x y hx hy =>
          rw [AlgHom.comp_apply, map_add, map_add, ← AlgHom.comp_apply, hx,
            ← AlgHom.comp_apply, hy, map_add])
  (baseChangePowerSeriesEquiv O 2).symm.trans (e_ten.trans (baseChangePowerSeriesEquiv O 2))

/-- Canonical complex conjugation automorphism in `K ≃ₐ[k] K` when `[k : ℚ] = 1` and `K` is CM. -/
noncomputable def complexConjRes (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsCMField K] (hk : Module.finrank ℚ k = 1) : K ≃ₐ[k] K :=
  let c := NumberField.IsCMField.complexConj K
  let f : ℚ →ₗ[ℚ] k := Algebra.linearMap ℚ k
  have hsurj : Function.Surjective f :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      ((LinearEquiv.ofInjective f (algebraMap ℚ k).injective).finrank_eq.symm.trans
        (by rw [Module.finrank_self, hk])))
  { c.toRingEquiv with
    commutes' := fun r ↦ by
      obtain ⟨q, rfl⟩ := hsurj r
      change c (algebraMap k K (algebraMap ℚ k q)) = algebraMap k K (algebraMap ℚ k q)
      rw [← IsScalarTower.algebraMap_apply ℚ k K]
      change c (q : K) = (q : K)
      rw [map_ratCast] }

open Classical in
/-- Quadratic `ω`-character on `Gal(K/k)` recording the sign of `σ(i)` when `i^2 = -1` in `K`. -/
noncomputable def quadCharAtI (k K : Type) [Field k] [Field K] [CharZero K] [Algebra k K]
    (hiK : ∃ iK : K, iK ^ 2 = -1) (O : Type) [CommRing O] [New.PadicIntegerRing O 2] :
    (K ≃ₐ[k] K) →* Oˣ :=
  let iK := hiK.choose
  have hi2 : iK ^ 2 = -1 := hiK.choose_spec
  have hpm : ∀ σ : K ≃ₐ[k] K, σ iK = iK ∨ σ iK = -iK := fun σ ↦ by
    have hmul : (σ iK - iK) * (σ iK + iK) = 0 := by
      calc (σ iK - iK) * (σ iK + iK) = (σ iK) ^ 2 - iK ^ 2 := by ring
        _ = σ (iK ^ 2) - iK ^ 2 := by rw [map_pow]
        _ = (-1) - (-1) := by rw [hi2, map_neg, map_one]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hne_neg : iK ≠ -iK := fun h ↦ by
    have h0 : (2 : K) * iK = 0 := by
      calc (2 : K) * iK = iK - (-iK) := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp h0 with h2 | hi0
    · exact (by norm_num : (2 : K) ≠ 0) h2
    · rw [hi0, zero_pow two_ne_zero] at hi2
      exact (by norm_num : (0 : K) ≠ -1) hi2
  { toFun := fun σ ↦ if σ iK = iK then 1 else -1
    map_one' := by simp
    map_mul' := fun σ τ ↦ by
      rcases hpm σ with hσ | hσ <;> rcases hpm τ with hτ | hτ
      · have hcomp : (σ * τ) iK = iK := by rw [AlgEquiv.mul_apply, hτ, hσ]
        simp [hσ, hτ, hcomp]
      · have hcomp : (σ * τ) iK = -iK := by rw [AlgEquiv.mul_apply, hτ, map_neg, hσ]
        simp [hσ, hτ, hcomp, hne_neg.symm]
      · have hcomp : (σ * τ) iK = -iK := by rw [AlgEquiv.mul_apply, hτ, hσ]
        simp [hσ, hτ, hcomp, hne_neg.symm]
      · have hcomp : (σ * τ) iK = iK := by rw [AlgEquiv.mul_apply, hτ, map_neg, hσ, neg_neg]
        simp [hσ, hτ, hcomp, hne_neg.symm] }

theorem quadCharAtI_complexConjRes (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsCMField K] (hk : Module.finrank ℚ k = 1) (hiK : ∃ iK : K, iK ^ 2 = -1)
    (O : Type) [CommRing O] [New.PadicIntegerRing O 2] :
    quadCharAtI k K hiK O (complexConjRes k K hk) = -1 := by
  classical
  let iK := hiK.choose
  have hi2 : iK ^ 2 = -1 := hiK.choose_spec
  let φ : K →+* ℂ := Classical.choice inferInstance
  have hsqC : (φ iK) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
  have hre : (φ iK).re = 0 := by
    have hmul : (φ iK - Complex.I) * (φ iK + Complex.I) = 0 := by
      calc (φ iK - Complex.I) * (φ iK + Complex.I) = (φ iK) ^ 2 - Complex.I ^ 2 := by ring
        _ = (-1) - (-1) := by rw [hsqC, Complex.I_sq]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hmul with h | h
    · rw [sub_eq_zero.mp h, Complex.I_re]
    · rw [eq_neg_of_add_eq_zero_left h, Complex.neg_re, Complex.I_re, neg_zero]
  have hconj_eq : complexConjRes k K hk iK = -iK := by
    apply φ.injective
    have h1 : φ (complexConjRes k K hk iK) = (starRingEnd ℂ) (φ iK) :=
      NumberField.IsCMField.complexEmbedding_complexConj K φ iK
    have h2 : (starRingEnd ℂ) (φ iK) = -φ iK := by
      apply Complex.ext
      · simp [hre]
      · simp
    rw [h1, h2, map_neg]
  have hne : iK ≠ -iK := fun h ↦ by
    have h0 : (2 : K) * iK = 0 := by
      calc (2 : K) * iK = iK - (-iK) := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp h0 with h2 | hi0
    · exact (by norm_num : (2 : K) ≠ 0) h2
    · rw [hi0, zero_pow two_ne_zero] at hi2
      exact (by norm_num : (0 : K) ≠ -1) hi2
  dsimp only [quadCharAtI, MonoidHom.coe_mk, OneHom.coe_mk]
  change (if complexConjRes k K hk iK = iK then (1 : Oˣ) else -1) = -1
  exact ite_eq_right (hconj_eq ▸ hne.symm)

open Classical in
/-- Canonical **Wiles (1990)** `2`-adic Iwasawa Main Conjecture relation over `k ≃ ℚ` (`Thm 6.2`
p. 517 combined with the `S`-ramified `∞`-unramified formulation `Thm 1.3` p. 496 in
*Ann. of Math.* **131**): for totally real abelian `K / k` with `K ∩ k_∞ = k`, finite
`S ⊇ S_2(k) ∪ ram(K / k)`, and `O`-valued even character `χ` of `Gal(K / k)`, equates the
distinguished parts (up to powers of `2`) of `charIdeal O⟦X⟧ (𝔛_{K_∞, S}^χ)` (times `X` when
`χ ≠ 1`) and `drClearedPowerSeries ... O Φ χ`. -/
def Wiles1990Rel (k K : Type) [Field k] [NumberField k] [IsTotallyReal k]
    [Field K] [NumberField K] [IsTotallyReal K] [Algebra k K] [IsAbelianGalois k K]
    (S : Finset (HeightOneSpectrum (𝓞 k))) (hdisj : AreDisjointCyc k K 2)
    (hram : primesDividing k 2 ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S)
    (O : Type) [CommRing O] [New.PadicIntegerRing O 2]
    (Φ : drPseudomeasures k S 2) (χ : (K ≃ₐ[k] K) →* Oˣ) : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M_χ := isotypicQuotient O 2 (ramifiedProPGalModExtAction k K 2 S hdisj) χ
  let g_Φ := drClearedPowerSeries k K S hdisj hram O Φ χ
  if χ = 1 then
    ∃ a b : ℕ,
      Ideal.span {(2 : O⟦X⟧) ^ a} * TauCeti.Iwasawa.charIdeal O⟦X⟧ M_χ =
        Ideal.span {(2 : O⟦X⟧) ^ b} * Ideal.span {g_Φ}
  else
    ∃ a b : ℕ,
      Ideal.span {(2 : O⟦X⟧) ^ a * (PowerSeries.X : O⟦X⟧)} *
          TauCeti.Iwasawa.charIdeal O⟦X⟧ M_χ =
        Ideal.span {(2 : O⟦X⟧) ^ b} * Ideal.span {g_Φ}

/-- Canonical `BS2_lead` Steps 4.2–5 Galois–Iwasawa base-descent bridge reducing the evaluation
of `(charPoly (KummerTwist (ramifiedProPGalMod E⁺ 2 S') (cycGenVal E 2))).eval ((cycGenVal E 2)⁻¹ ^ e - 1)`
to `Wiles1990Rel` (when `[k : ℚ] = 1`) or `Atsuta2019Rel` + `LeopoldtAt k 2` + `DR80` (when
`1 < [k : ℚ]`), together with `μ_2(E) = 0`. -/
def AbelianBaseDescentBridge (k E : Type) [Field k] [NumberField k] [IsTotallyReal k]
    [Field E] [New.CMFieldWithRoot5040 E]
    [Algebra k (maximalRealSubfield E)] [IsAbelianGalois k (maximalRealSubfield E)]
    (S : Finset (HeightOneSpectrum (𝓞 k)))
    (S' : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) : Prop :=
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let EPlus := maximalRealSubfield E
  primesDividing k 2 ⊆ S →
  TauCeti.NumberField.ramifiedSupport k EPlus ⊆ S →
  S' = primesAboveFinset k EPlus S →
  TauCeti.Iwasawa.muInvariant ℤ_[2] (unramIwasawaMod E 2) = 0 →
  ((hk_rat : Module.finrank ℚ k = 1) →
      (∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] [Algebra k K]
          [IsAbelianGalois k K] (hdisj : AreDisjointCyc k K 2)
          (hram : primesDividing k 2 ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S),
        ∃ Φ : drPseudomeasures k S 2,
          IsDeligneRibetInterpolation k S Φ ∧
          ∀ (O : Type) [CommRing O] [New.PadicIntegerRing O 2]
            (χ : (K ≃ₐ[k] K) →* Oˣ),
            Wiles1990Rel k K S hdisj hram O Φ χ) →
      ∀ e : ℕ, 1 ≤ e →
        let a : ℤ_[2] := ((cycGenVal E 2)⁻¹ : ℤ_[2]ˣ).val ^ e - 1
        have hfin : HeckeCharacterIsFiniteOrder (cmQuadChar E ^ (e + 1)) :=
          cmQuadChar_pow_isFiniteOrder E (e + 1)
        (TauCeti.Iwasawa.charPoly ℤ_[2]
          (KummerTwist (ramifiedProPGalMod EPlus 2 S') (cycGenVal E 2))).eval a ≠ 0 ∧
        (∀ L_S : ℚ,
          (L_S : ℂ) = sDepletedHeckeL S' (cmQuadChar E ^ (e + 1)) hfin (1 - (e + 1 : ℤ) : ℂ) →
          ((IsDiscreteValuationRing.addVal ℤ_[2]
            ((TauCeti.Iwasawa.charPoly ℤ_[2]
              (KummerTwist (ramifiedProPGalMod EPlus 2 S') (cycGenVal E 2))).eval a)).toNat : ℤ) ≤
            ((cycK0 E 2 + (e + 1).log2 : ℕ) : ℤ) - (Module.finrank ℚ EPlus : ℤ) +
              padicValRat 2 L_S)) ∧
   (1 < Module.finrank ℚ k →
      LeopoldtAt k 2 →
      (∃ Φ : drPseudomeasures k S 2,
        IsDeligneRibetInterpolation k S Φ ∧
        ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] [Algebra k K]
          [IsAbelianGalois k K] (hdisj : AreDisjointCyc k K 2)
          (hram : primesDividing k 2 ⊆ S ∧ TauCeti.NumberField.ramifiedSupport k K ⊆ S)
          (_hmuK : TauCeti.Iwasawa.muInvariant ℤ_[2] (ramifiedProPGalModExt k K 2 S hdisj) = 0)
          (O : Type) [CommRing O] [New.PadicIntegerRing O 2] (χ : (K ≃ₐ[k] K) →* Oˣ),
          Atsuta2019Rel k K S hdisj hram O Φ χ) →
      ∀ e : ℕ, 1 ≤ e →
        let a : ℤ_[2] := ((cycGenVal E 2)⁻¹ : ℤ_[2]ˣ).val ^ e - 1
        have hfin : HeckeCharacterIsFiniteOrder (cmQuadChar E ^ (e + 1)) :=
          cmQuadChar_pow_isFiniteOrder E (e + 1)
        (TauCeti.Iwasawa.charPoly ℤ_[2]
          (KummerTwist (ramifiedProPGalMod EPlus 2 S') (cycGenVal E 2))).eval a ≠ 0 ∧
        (∀ L_S : ℚ,
          (L_S : ℂ) = sDepletedHeckeL S' (cmQuadChar E ^ (e + 1)) hfin (1 - (e + 1 : ℤ) : ℂ) →
          ((IsDiscreteValuationRing.addVal ℤ_[2]
            ((TauCeti.Iwasawa.charPoly ℤ_[2]
              (KummerTwist (ramifiedProPGalMod EPlus 2 S') (cycGenVal E 2))).eval a)).toNat : ℤ) ≤
            ((cycK0 E 2 + (e + 1).log2 : ℕ) : ℤ) - (Module.finrank ℚ EPlus : ℤ) +
              padicValRat 2 L_S))

end DeligneRibetPseudomeasures

end Lib.Iwasawa