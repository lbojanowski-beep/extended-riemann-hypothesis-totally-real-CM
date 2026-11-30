module

public import Lib.LFunctions.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.RealParity

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped NumberField

namespace New.Tower

/-- Every value of a finite-order Mathlib Hecke character has complex norm `1`. -/
theorem norm_eq_one_of_isFiniteOrder {K : Type} [Field K] [NumberField K]
    {χ : NumberField.HeckeCharacter (𝓞 K) K} (hχ : HeckeCharacterIsFiniteOrder χ)
    (c : IdeleClassGroup (𝓞 K) K) : ‖χ c‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ := hχ
  have h1 : ‖χ c‖ ^ n = 1 := by
    rw [← norm_pow, hpow c, norm_one]
  rcases lt_trichotomy ‖χ c‖ 1 with hlt | heq | hgt
  · exact absurd h1 (ne_of_lt (pow_lt_one₀ (norm_nonneg _) hlt hn.ne'))
  · exact heq
  · exact absurd h1 (ne_of_gt (one_lt_pow₀ hgt hn.ne'))

/-- Every value of a finite-order Mathlib Hecke character is nonzero. -/
theorem ne_zero_of_isFiniteOrder {K : Type} [Field K] [NumberField K]
    {χ : NumberField.HeckeCharacter (𝓞 K) K} (hχ : HeckeCharacterIsFiniteOrder χ)
    (c : IdeleClassGroup (𝓞 K) K) : χ c ≠ 0 := by
  intro h0
  have := norm_eq_one_of_isFiniteOrder hχ c
  rw [h0, norm_zero] at this
  norm_num at this

/-- Lift a finite-order Mathlib `NumberField.HeckeCharacter (𝓞 K) K` (`IdeleClassGroup →ₜ* ℂ`)
to a `TauCeti.GlobalNumberFields.HeckeCharacter K` (`IdeleClassGroup →ₜ* ℂˣ`). -/
def toTauCetiHecke {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    TauCeti.GlobalNumberFields.HeckeCharacter K where
  toFun c := Units.mk0 (χ c) (ne_zero_of_isFiniteOrder hχ c)
  map_one' := Units.ext χ.map_one
  map_mul' x y := Units.ext (χ.map_mul x y)
  continuous_toFun := by
    rw [Units.continuous_iff]
    refine ⟨χ.continuous, ?_⟩
    exact Continuous.inv₀ (f := fun c ↦ χ c) χ.continuous (ne_zero_of_isFiniteOrder hχ)

@[simp]
theorem coe_toTauCetiHecke_apply {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (c : IdeleClassGroup (𝓞 K) K) :
    ((toTauCetiHecke χ hχ c : ℂˣ) : ℂ) = χ c :=
  rfl

theorem toTauCetiHecke_eq_one_iff {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    toTauCetiHecke χ hχ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    ext c
    have hc := congrArg (fun ψ : TauCeti.GlobalNumberFields.HeckeCharacter K ↦ ((ψ c : ℂˣ) : ℂ)) h
    simpa using hc
  · intro h
    ext c
    simp [h]

theorem isFiniteOrder_toTauCetiHecke {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    (toTauCetiHecke χ hχ).IsFiniteOrder := by
  rw [TauCeti.GlobalNumberFields.HeckeCharacter.isFiniteOrder_iff]
  obtain ⟨n, hn, hpow⟩ := hχ
  refine ⟨n, hn, fun c ↦ Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact hpow c

/-- At any real place `w`, `χ_w(-1) = 1` iff the TauCeti real parity at `w` is `0`. -/
theorem apply_ofCompletion_neg_one_eq_one_iff_realParity {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    χ (IdeleClassGroup.ofCompletion (𝓞 K) K w.val (-1)) = 1 ↔
      (toTauCetiHecke χ hχ).infinityType.realParity w = 0 := by
  rw [← TauCeti.GlobalNumberFields.HeckeCharacter.infiniteComponent_neg_one_eq_one_iff,
    TauCeti.GlobalNumberFields.HeckeCharacter.infiniteComponent_apply, ← Units.val_eq_one,
    coe_toTauCetiHecke_apply]

/-- At any real place `w`, `χ_w(-1) = -1` iff the TauCeti real parity at `w` is `1`. -/
theorem apply_ofCompletion_neg_one_eq_neg_one_iff_realParity {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (w : {w : InfinitePlace K // w.IsReal}) :
    χ (IdeleClassGroup.ofCompletion (𝓞 K) K w.val (-1)) = -1 ↔
      (toTauCetiHecke χ hχ).infinityType.realParity w = 1 := by
  have hcoe :=
    TauCeti.GlobalNumberFields.HeckeCharacter.coe_infiniteComponent_neg_one (toTauCetiHecke χ hχ) w
  rw [TauCeti.GlobalNumberFields.HeckeCharacter.infiniteComponent_apply,
    coe_toTauCetiHecke_apply] at hcoe
  rw [hcoe]
  generalize (toTauCetiHecke χ hχ).infinityType.realParity w = ε
  fin_cases ε
  · change (-1 : ℂ) ^ (0 : ZMod 2).val = -1 ↔ (0 : ZMod 2) = 1
    simp only [ZMod.val_zero, pow_zero]
    constructor
    · intro h; norm_num at h
    · intro h; exact absurd h (by decide)
  · change (-1 : ℂ) ^ (1 : ZMod 2).val = -1 ↔ (1 : ZMod 2) = 1
    simp only [ZMod.val_one, pow_one]

/-- For a totally real field `F`, `HeckeCharacterIsTotallyEvenOrOdd χ` is equivalent to the TauCeti
real parity of `toTauCetiHecke χ hχ` being constant (`0` everywhere or `1` everywhere). -/
theorem isTotallyEvenOrOdd_iff_realParity {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ) :
    HeckeCharacterIsTotallyEvenOrOdd χ ↔
      (∀ w : {w : InfinitePlace F // w.IsReal},
        (toTauCetiHecke χ hχ).infinityType.realParity w = 0) ∨
      (∀ w : {w : InfinitePlace F // w.IsReal},
        (toTauCetiHecke χ hχ).infinityType.realParity w = 1) := by
  unfold HeckeCharacterIsTotallyEvenOrOdd
  constructor
  · rintro (heven | hodd)
    · exact Or.inl fun w ↦
        (apply_ofCompletion_neg_one_eq_one_iff_realParity χ hχ w).mp (heven w.val)
    · exact Or.inr fun w ↦
        (apply_ofCompletion_neg_one_eq_neg_one_iff_realParity χ hχ w).mp (hodd w.val)
  · rintro (h0 | h1)
    · exact Or.inl fun v ↦
        (apply_ofCompletion_neg_one_eq_one_iff_realParity χ hχ
          ⟨v, NumberField.IsTotallyReal.isReal v⟩).mpr (h0 ⟨v, NumberField.IsTotallyReal.isReal v⟩)
    · exact Or.inr fun v ↦
        (apply_ofCompletion_neg_one_eq_neg_one_iff_realParity χ hχ
          ⟨v, NumberField.IsTotallyReal.isReal v⟩).mpr (h1 ⟨v, NumberField.IsTotallyReal.isReal v⟩)

/-- Sanity check at `F = ℚ`: every finite-order Hecke character of `ℚ` is totally even or totally
odd (since `ℚ` has a unique infinite place and `χ_∞(-1)^2 = 1`). -/
theorem isTotallyEvenOrOdd_rat (χ : NumberField.HeckeCharacter (𝓞 ℚ) ℚ)
    (hχ : HeckeCharacterIsFiniteOrder χ) : HeckeCharacterIsTotallyEvenOrOdd χ := by
  rw [isTotallyEvenOrOdd_iff_realParity χ hχ]
  have hsub : Subsingleton {w : InfinitePlace ℚ // w.IsReal} :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  obtain ⟨w₀⟩ : Nonempty {w : InfinitePlace ℚ // w.IsReal} :=
    ⟨⟨Classical.choice inferInstance, NumberField.IsTotallyReal.isReal _⟩⟩
  have hε := (toTauCetiHecke χ hχ).infinityType.realParity w₀
  rcases (show (toTauCetiHecke χ hχ).infinityType.realParity w₀ = 0 ∨
      (toTauCetiHecke χ hχ).infinityType.realParity w₀ = 1 by
    generalize (toTauCetiHecke χ hχ).infinityType.realParity w₀ = e
    fin_cases e
    · exact Or.inl rfl
    · exact Or.inr rfl) with h0 | h1
  · exact Or.inl fun w ↦ by rw [Subsingleton.elim w w₀, h0]
  · exact Or.inr fun w ↦ by rw [Subsingleton.elim w w₀, h1]

end New.Tower
