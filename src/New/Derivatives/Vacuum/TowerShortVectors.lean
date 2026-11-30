module

public import Lib.CM.TightFrames

/-!
# Short-vector `𝓞 L`-tight frames with coprime lengths and multiplicity floor

This module extends `New.Derivatives.Vacuum.ShortVectors` to CM towers `E / L`, wrapping
the tight-frame engine in `Lib.CM.TightFrames`.

## Key generalizations over the `ℚ` case

1. **`6 ∣ q₁` coprime-length selection:** consecutive integers `L₀, L₀ + 1`
   need NOT both be coprime to `q₁` when `6 ∣ q₁`. Instead we pick
   `ℓ₁ := L₀ + ((1 - L₀ % q₁) % q₁) ≡ 1 [MOD q₁]` and `ℓ₂ := ℓ₁ + q₁ ≡ 1 [MOD q₁]`, giving
   `Nat.Coprime ℓ₁ ℓ₂`, `Nat.Coprime ℓ₁ q₁`, and `Nat.Coprime ℓ₂ q₁` identically, with both frames
   coming from `exists_isOLTightFrame_with_unitLinearForm`, keeping
   `exists_isOLTightFrame_integral_tower` solely for `IntegralVacuum.lean`.
2. **Multiplicity floor `12 * f * b + m_*`:**
   `exists_isOLTightFrame_with_w1_floor` delivers a tight frame of any target bound
   `M ≥ ℓ₁ * ℓ₂ + (12 * f * b + m_*) * (ℓ₁ + ℓ₂)` with every multiplicity `≥ 12 * f * b + m_*`
   AND a universal `HasUnitLinearFormOL` vector for every prime `p` and `p`-adic place `ιₚ`.

## Main definitions and results

* `New.Tower.exists_isOLTightFrame_coprime_mod`: pair of unit-multiplicity `𝓞 L`-tight frames of
  coprime lengths `ℓ₁, ℓ₂ ≡ 1 [MOD q₁]` containing universal `HasUnitLinearFormOL` vectors.
* `New.Tower.exists_isOLTightFrame_of_coprime`: Frobenius-coin combination of any two coprime-length
  `𝓞 L`-tight frames with arbitrary multiplicity floor `R`, preserving `HasUnitLinearFormOL`.
* `New.Tower.exists_isOLTightFrame_with_w1_floor`: specialized to the floor
  `R = 12 * f * b + m_*`.
* `New.Tower.exists_isOLTightFrame_integral_for_vacuum`: integral tight frame
  packaged for `IntegralVacuum.lean`.

## Relation to the literature

Extends `New.Derivatives.Vacuum.ShortVectors` to arbitrary-degree CM towers `E / L`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open NumberField Ideal FractionalIdeal Module Submodule Finset
open scoped nonZeroDivisors

section ShortVectors

variable {L E : Type} [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E] [Algebra L E]

/-- Elementary arithmetic: for any `L₀ : ℕ` and `q₁ ≥ 1`, there exist `ℓ₁, ℓ₂` with
`L₀ ≤ ℓ₁ < ℓ₂ ≤ L₀ + 2 * q₁ + 1`, `ℓ₁ ≡ 1 [MOD q₁]`, `ℓ₂ = ℓ₁ + q₁`, `Nat.Coprime ℓ₁ ℓ₂`,
`Nat.Coprime ℓ₁ q₁`, and `Nat.Coprime ℓ₂ q₁`. -/
lemma exists_coprime_pair_modEq_one (L₀ q₁ : ℕ) (hq₁ : 0 < q₁) :
    ∃ ℓ₁ ℓ₂ : ℕ,
      L₀ ≤ ℓ₁ ∧ ℓ₁ < ℓ₂ ∧ ℓ₂ ≤ L₀ + 2 * q₁ + 1 ∧
      ℓ₁ ≡ 1 [MOD q₁] ∧ ℓ₂ = ℓ₁ + q₁ ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧ Nat.Coprime ℓ₁ q₁ ∧ Nat.Coprime ℓ₂ q₁ := by
  let k : ℕ := L₀ / q₁ + 1
  let ℓ₁ : ℕ := k * q₁ + 1
  let ℓ₂ : ℕ := ℓ₁ + q₁
  have hL₀_le : L₀ ≤ ℓ₁ := by
    have hdiv := Nat.lt_div_mul_add (a := L₀) (b := q₁) hq₁
    dsimp only [ℓ₁, k]
    nlinarith
  have hℓ₂_le : ℓ₂ ≤ L₀ + 2 * q₁ + 1 := by
    have hmul : (L₀ / q₁) * q₁ ≤ L₀ := Nat.div_mul_le_self L₀ q₁
    dsimp only [ℓ₂, ℓ₁, k]
    nlinarith
  have hmod1 : ℓ₁ ≡ 1 [MOD q₁] := by
    change (k * q₁ + 1) % q₁ = 1 % q₁
    simp [Nat.add_mod]
  have hcop1 : Nat.Coprime ℓ₁ q₁ := by
    rw [Nat.coprime_comm]
    simp [ℓ₁, Nat.add_comm]
  have hcop2 : Nat.Coprime ℓ₂ q₁ := by
    dsimp only [ℓ₂]
    rwa [Nat.coprime_add_self_left]
  have hcop12 : Nat.Coprime ℓ₁ ℓ₂ := by
    dsimp only [ℓ₂]
    rw [Nat.add_comm]
    exact Nat.coprime_add_self_right.2 hcop1
  refine ⟨ℓ₁, ℓ₂, hL₀_le, by omega, hℓ₂_le, hmod1, rfl, hcop12, hcop1, hcop2⟩

/-- **Coprime-length pair of `𝓞 L`-tight frames (replacing the `ℚ` version in
`ShortVectors.lean`):**
Given `q₁ > 0` and the unimodular split-index hypotheses of
`exists_isOLTightFrame_with_unitLinearForm`, there exist two
unit-multiplicity `𝓞 L`-tight frames `w₁, w₂` in `Λ` of lengths `ℓ₁, ℓ₂` satisfying
`ℓ₁ ≡ 1 [MOD q₁]`, `ℓ₂ = ℓ₁ + q₁`, `Nat.Coprime ℓ₁ ℓ₂`, `Nat.Coprime ℓ₁ q₁`, `Nat.Coprime ℓ₂ q₁`,
each containing a vector satisfying `HasUnitLinearFormOL T_E Λ p` for EVERY prime `p` and EVERY
`[New.PadicPlace p]`. -/
theorem exists_isOLTightFrame_coprime_mod {ι : Type*} [Fintype ι] [DecidableEq ι]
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
      c • v ∈ Submodule.span (𝓞 L) (Set.range b))
    {q₁ : ℕ} (hq₁ : 0 < q₁) :
    ∃ (ℓ₁ ℓ₂ K₁ K₂ : ℕ) (w₁ : Fin K₁ → E) (w₂ : Fin K₂ → E),
      0 < ℓ₁ ∧ ℓ₁ < ℓ₂ ∧ ℓ₁ ≡ 1 [MOD q₁] ∧ ℓ₂ = ℓ₁ + q₁ ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧ Nat.Coprime ℓ₁ q₁ ∧ Nat.Coprime ℓ₂ q₁ ∧
      IsOLTightFrame T_E ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L))
        w₁ 1 ℓ₁ ∧
      IsOLTightFrame T_E ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L))
        w₂ 1 ℓ₂ ∧
      (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
        ∃ i : Fin K₁, HasUnitLinearFormOL T_E Λ p (w₁ i)) ∧
      (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
        ∃ j : Fin K₂, HasUnitLinearFormOL T_E Λ p (w₂ j)) := by
  obtain ⟨L₀, hL₀⟩ := exists_isOLTightFrame_with_unitLinearForm hind hc₀ hcop hc0 hc_star hc_ideal
    Λ h1 hself b hb hc_mem
  obtain ⟨ℓ₁, ℓ₂, hL₀_le, hlt, -, hmod1, hℓ₂, hcop12, hcop1, hcop2⟩ :=
    exists_coprime_pair_modEq_one (max L₀ 1) q₁ hq₁
  have hℓ₁_pos : 0 < ℓ₁ := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right L₀ 1)) hL₀_le
  have hL₀_ℓ₁ : L₀ ≤ ℓ₁ := (le_max_left L₀ 1).trans hL₀_le
  obtain ⟨K₁, w₁, hw₁, hu₁⟩ := hL₀ ℓ₁ hL₀_ℓ₁
  obtain ⟨K₂, w₂, hw₂, hu₂⟩ := hL₀ ℓ₂ (hL₀_ℓ₁.trans hlt.le)
  exact ⟨ℓ₁, ℓ₂, K₁, K₂, w₁, w₂, hℓ₁_pos, hlt, hmod1, hℓ₂, hcop12, hcop1, hcop2, hw₁, hw₂, hu₁, hu₂⟩

omit [NumberField L] [IsCMField L] [IsCMField E] in
/-- **Frobenius-coin combination of any two coprime-length `𝓞 L`-tight frames (`ShortVectors.lean:639`):**
combines `w₁` (length `ℓ₁`) and `w₂` (length `ℓ₂`, `Nat.Coprime ℓ₁ ℓ₂`) into a tight frame of any
bound `M ≥ ℓ₁ * ℓ₂ + R * (ℓ₁ + ℓ₂)` with every multiplicity `≥ R`, preserving universal
`HasUnitLinearFormOL` vectors. -/
theorem exists_isOLTightFrame_of_coprime {T_E : CMTypeDatum E}
    {Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ} {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
    {w₁ : I₁ → E} {w₂ : I₂ → E} {ℓ₁ ℓ₂ M R : ℕ}
    (hw₁ : IsOLTightFrame T_E
      ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w₁ 1 ℓ₁)
    (hw₂ : IsOLTightFrame T_E
      ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w₂ 1 ℓ₂)
    (hu₁ : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
      ∃ i : I₁, HasUnitLinearFormOL T_E Λ p (w₁ i))
    (hcop : Nat.Coprime ℓ₁ ℓ₂)
    (hM : ℓ₁ * ℓ₂ + R * (ℓ₁ + ℓ₂) ≤ M) :
    ∃ m : I₁ ⊕ I₂ → ℕ,
      IsOLTightFrame T_E
        ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L))
        (Sum.elim w₁ w₂) m M ∧
      (∀ i : I₁ ⊕ I₂, R ≤ m i) ∧
      (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
        ∃ i : I₁ ⊕ I₂, HasUnitLinearFormOL T_E Λ p (Sum.elim w₁ w₂ i)) := by
  obtain ⟨m, hm_frame, hm_R⟩ := IsOLTightFrame.of_coprime hw₁ hw₂ hcop hM
  refine ⟨m, hm_frame, hm_R, fun p _ _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hu₁ p
  exact ⟨Sum.inl i, hi⟩

/-- **Multiplicity-floor tight frame:**
Delivers a threshold `(ℓ₁, ℓ₂)` (with `ℓ₁ ≡ 1 [MOD q₁]`, `ℓ₂ = ℓ₁ + q₁`, `Nat.Coprime ℓ₁ ℓ₂`)
such that for EVERY `b, m_* : ℕ` and EVERY bound
`M ≥ ℓ₁ * ℓ₂ + (12 * f * b + m_*) * (ℓ₁ + ℓ₂)` (where `f = Fintype.card (InfinitePlace E)`),
there is an `𝓞 L`-tight frame `(w, m)` of bound `M` in `Λ` with **multiplicity floor
`∀ i, 12 * f * b + m_* ≤ m i`** and universal `HasUnitLinearFormOL` at every `(p, ιₚ)`. -/
theorem exists_isOLTightFrame_with_w1_floor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (hind : IsInducedCMType T_L T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {I_split : Ideal (𝓞 L)} (hcop : I_split ⊔ starIdeal I_split = ⊤)
    {c : 𝓞 L} (hc0 : c ≠ 0) (hc_star : star c = c)
    (hc_ideal : Ideal.span {c} = I_split * starIdeal I_split)
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ)
    (h1 : (1 : FractionalIdeal (𝓞 E)⁰ E) ≤ Λ)
    (hself : (Λ : FractionalIdeal (𝓞 E)⁰ E) * starFractionalIdeal (Λ : FractionalIdeal (𝓞 E)⁰ E) =
      ((differentIdeal (𝓞 L) (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹)
    (b_basis : Module.Basis ι L E) (hb : ∀ i, b_basis i ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (hc_mem : ∀ v ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E),
      c • v ∈ Submodule.span (𝓞 L) (Set.range b_basis))
    {q₁ : ℕ} (hq₁ : 0 < q₁) :
    ∃ ℓ₁ ℓ₂ : ℕ, 0 < ℓ₁ ∧ ℓ₁ < ℓ₂ ∧ ℓ₁ ≡ 1 [MOD q₁] ∧ ℓ₂ = ℓ₁ + q₁ ∧
      Nat.Coprime ℓ₁ ℓ₂ ∧ Nat.Coprime ℓ₁ q₁ ∧
      ∀ (M b mStar : ℕ),
        let R := 12 * Fintype.card (InfinitePlace E) * b + mStar
        ℓ₁ * ℓ₂ + R * (ℓ₁ + ℓ₂) ≤ M →
        ∃ (I : Type) (_ : Fintype I) (w : I → E) (m : I → ℕ),
          IsOLTightFrame T_E
            ((Λ : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w m M ∧
          (∀ i : I, R ≤ m i) ∧
          (∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p],
            ∃ i : I, HasUnitLinearFormOL T_E Λ p (w i)) := by
  obtain ⟨ℓ₁, ℓ₂, K₁, K₂, w₁, w₂, hℓ₁_pos, hlt, hmod1, hℓ₂, hcop12, hcop1, -, hw₁, hw₂, hu₁, -⟩ :=
    exists_isOLTightFrame_coprime_mod hind hc₀ hcop hc0 hc_star hc_ideal Λ h1 hself
      b_basis hb hc_mem hq₁
  refine ⟨ℓ₁, ℓ₂, hℓ₁_pos, hlt, hmod1, hℓ₂, hcop12, hcop1, fun M b mStar hM ↦ ?_⟩
  obtain ⟨m, hm_frame, hm_R, hm_unit⟩ :=
    exists_isOLTightFrame_of_coprime hw₁ hw₂ hu₁ hcop12 hM
  exact ⟨Fin K₁ ⊕ Fin K₂, inferInstance, Sum.elim w₁ w₂, m, hm_frame, hm_R, hm_unit⟩

omit [NumberField E] [IsCMField E] in
/-- Re-export of integral tight frames in `𝓞 E` for `IntegralVacuum.lean`:
given `E / L₀ / L` with induced CM types, `c₀ ∈ 𝓞 L` (`c₀ + c̄₀ = 1`), and a primitive `T`-th root
of unity `ζ ∈ E` separating each `L₀`-fiber of infinite places of `E`, produces a unit-multiplicity
integral `𝓞 L`-tight frame in `𝓞 E` of bound `M₀ * T` (`O(T)` growth in the tower degree!). -/
theorem exists_isOLTightFrame_integral_for_vacuum
    {E₀ : Type} [Field E₀] [NumberField E₀] [IsCMField E₀]
    [Algebra L E₀] [Algebra E₀ E] [IsScalarTower L E₀ E]
    {T_L : CMTypeDatum L} {T₀ : CMTypeDatum E₀} {T_E : CMTypeDatum E}
    (hind₀ : IsInducedCMType T_L T₀) (hind_step : IsInducedCMType T₀ T_E)
    {c₀ : 𝓞 L} (hc₀ : c₀ + star c₀ = 1)
    {T : ℕ} (hT : 0 < T) {ζ : E} (hζ : IsPrimitiveRoot ζ T)
    (hgen : ∀ σ τ : InfinitePlace E,
      σ.comap (algebraMap E₀ E) = τ.comap (algebraMap E₀ E) → T_E.Φ σ ζ = T_E.Φ τ ζ → σ = τ) :
    ∃ (M₀ : ℕ) (I : Type) (_ : Fintype I) (w : I → E),
      0 < M₀ ∧
      IsOLTightFrame T_E
        ((1 : FractionalIdeal (𝓞 E)⁰ E).coeToSubmodule.restrictScalars (𝓞 L)) w 1 (M₀ * T) := by
  obtain ⟨M₀, K, w, hM₀, hw⟩ :=
    exists_isOLTightFrame_integral_tower hind₀ hind_step hc₀ hT hζ hgen
  exact ⟨M₀, Fin K × Fin T, inferInstance, w, hM₀, hw⟩

end ShortVectors

end New.Tower
