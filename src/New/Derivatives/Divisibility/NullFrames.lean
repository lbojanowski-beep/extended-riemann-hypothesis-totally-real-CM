module

public import Lib.General.Algebra.AdicCompletion
import TauCeti.NumberTheory.ThetaLift.Direction.FiniteValuation
import TauCeti.NumberTheory.ThetaLift.Direction.NormBudget

/-!
# The change of directions

This file gives matrices over the integers of `ℂ_p`, one for each place and height, that change
given directions. For a divisor `π` of `p`, the pairings `∑ β_a ^ p ^ e * β'_a` of new directions at
a place and at its partner become divisible by `π`, apart from the exempt pairs of heights, which
involve a marked place. The valuations of the determinants, one for each column, add up to at most
the deduction: `v(π)` times the sum of the numbers `New.deductionTerm`.

## Main definitions and results

* `New.deductionTerm`: the term of the deduction for a place, a partner and an exponent `e`.
* `New.IsExemptPair`: exempt pairs of heights for a set of marked places.
* `New.newDirection`, `New.exists_newDirection_dvd`: integral changes of direction at each place
  and height that make the pairings that are not exempt divisible by `π`, and whose determinants
  cost at most the deduction.

Notions from other files:
* `New.valRingCp p`: the integers of `ℂ_p`.
-/

@[expose] public section

section NullFrames

open Finset Matrix

/-- The term of the deduction, in units of `v(π)`, for a place `σ`, a partner `σ'` and an exponent
`e`, when `κ σ h` is the number of columns of height `h` at `σ`, counted only for `h < n'`, and
`ev` is the set of marked places. Let `t σ` be the number of columns of height one (`0` if `σ` is
marked), `r σ` the number of columns of height other than one, and `B σ` the sum of their heights,
that is, their number of boxes. The term is the real number
`min (t σ / p ^ e) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e) (B σ')`. -/
noncomputable def New.deductionTerm {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 ∧ σ ∉ ev then κ σ h else 0
  let r (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 then 0 else κ σ h
  let B (σ : Φ) : ℕ := ∑ h ∈ range n', h * if h = 1 then 0 else κ σ h
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

/-- The pair of heights `h` at the place `σ` and `h'` at the place `σ'` is exempt for the set `ev`
of marked places: `h = 1`, and either `σ` is marked or `h' = 1` and `σ'` is marked. -/
def New.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

/-- Coordinate `a` of the new direction `k` for the place `τ` and the height `h`: the combination
`∑ k' : Fin h, g τ h k k' * y τ a k'` of the given directions `y τ · k'`. -/
def New.newDirection {Φ n R : Type} [CommRing R] (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)
    (y : Φ → n → ℕ → R) (τ : Φ) (h : ℕ) (k : Fin h) (a : n) : R :=
  g τ h k ⬝ᵥ fun k' : Fin h ↦ y τ a k'

/-- **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let
`y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. There are square matrices `g τ h`,
one for each place and height, such that the new directions `newDirection g y τ h k a = ∑ k' : Fin
h, g τ h k k' * y τ a k'` have two properties. First, for `e ∈ S`, the pairing
`∑ a, β a ^ p ^ e * β' a` of a new direction `β` of height `h` at `τ` with a new direction `β'` of
height `h'` at the partner `pr e τ` is divisible by `π`, unless the pair of heights is exempt.
Second, the determinants of the `g τ h`, one for each of the `κ τ h` columns of height `h < N`, have
total valuation at most `v(π)` times the sum of `deductionTerm` over `e ∈ S` and places `τ`. -/
lemma New.exists_newDirection_dvd {p : ℕ} [Fact p.Prime] {Φ n : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype n] {π : valRingCp p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  let v := NormedField.valuation (K := ℂ_[p])
  let equiv : valRingCp p ≃+* v.valuationSubring :=
    ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let ι := {h : Fin N // (h : ℕ) ≠ 1}
  let height (i : ι) : ℕ := i.1
  let mark (τ : Φ) : Bool := decide (τ ∈ marked)
  let a (τ : Φ) : Option ι → ℕ
    | none => if 1 < N then κ τ 1 else 0
    | some i => κ τ i.1
  let Y (τ : Φ) (h : Option ι) :
      (Fin (h.elim 1 height) → v.valuationSubring) →ₗ[v.valuationSubring] (n → v.valuationSubring) :=
    { toFun := fun x u ↦ x ⬝ᵥ fun k' ↦ equiv (y τ u k')
      map_add' := fun _ _ ↦ funext fun _ ↦ add_dotProduct ..
      map_smul' := fun _ _ ↦ funext fun _ ↦ smul_dotProduct .. }
  have hπ' : equiv π ∣ (p : v.valuationSubring) := by simpa using map_dvd equiv hπ
  obtain ⟨g₀, hg_pair, hg_det⟩ :=
    Valuation.exists_direction_matrices_with_frobenius_norm_budget v Fact.out hπ' S pr mark a Y
  let g (τ : Φ) (h : ℕ) : Matrix (Fin h) (Fin h) (valRingCp p) :=
    if hlt : h < N then
      if h1 : h = 1 then h1 ▸ (g₀ τ none).map equiv.symm
      else (g₀ τ (some ⟨⟨h, hlt⟩, h1⟩)).map equiv.symm
    else 0
  have h_pair_opt {e : ℕ} (he : e ∈ S) (τ : Φ) (ih ih' : Option ι)
      (h_not : ¬TauCeti.DirectionPairExempt (mark τ) (mark (pr e τ)) ih ih')
      (k : Fin (ih.elim 1 height)) (k' : Fin (ih'.elim 1 height)) :
      π ∣ ∑ u : n, equiv.symm (Y τ ih (g₀ τ ih k) u) ^ p ^ e *
        equiv.symm (Y (pr e τ) ih' (g₀ (pr e τ) ih' k') u) := by
    simpa [dotProduct, map_sum, map_mul, map_pow] using
      map_dvd equiv.symm (hg_pair e he τ ih ih' h_not k k')
  have h_dir_one (τ : Φ) (hN : 1 < N) (k : Fin 1) (u : n) :
      newDirection g y τ 1 k u = equiv.symm (Y τ none (g₀ τ none k) u) := by
    change (g τ 1 k) ⬝ᵥ (fun k' : Fin 1 ↦ y τ u k') =
      equiv.symm ((g₀ τ none k) ⬝ᵥ fun k' : Fin 1 ↦ equiv (y τ u k'))
    simp only [g, hN, ↓reduceDIte, dotProduct, map_sum, map_mul, RingEquiv.symm_apply_apply]
    rfl
  have h_dir_ne (τ : Φ) {h : ℕ} (hlt : h < N) (h1 : h ≠ 1) (k : Fin h) (u : n) :
      newDirection g y τ h k u =
        equiv.symm (Y τ (some ⟨⟨h, hlt⟩, h1⟩) (g₀ τ (some ⟨⟨h, hlt⟩, h1⟩) k) u) := by
    change (g τ h k) ⬝ᵥ (fun k' : Fin h ↦ y τ u k') =
      equiv.symm ((g₀ τ (some ⟨⟨h, hlt⟩, h1⟩) k) ⬝ᵥ fun k' : Fin h ↦ equiv (y τ u k'))
    simp [g, hlt, h1, dotProduct, map_sum, map_mul]
    rfl
  refine ⟨g, fun e he τ h k h' k' not_exempt ↦ ?_, ?_⟩
  · by_cases hlt : h < N
    · by_cases hlt' : h' < N
      · by_cases h1 : h = 1 <;> by_cases h1' : h' = 1
        · subst h1; subst h1'
          simp_rw [h_dir_one τ hlt, h_dir_one (pr e τ) hlt']
          exact h_pair_opt he τ none none (by simpa [mark, IsExemptPair] using not_exempt) k k'
        · subst h1
          simp_rw [h_dir_one τ hlt, h_dir_ne (pr e τ) hlt' h1']
          exact h_pair_opt he τ none (some ⟨⟨h', hlt'⟩, h1'⟩)
            (by simp [mark, IsExemptPair] at not_exempt ⊢; exact not_exempt.1) k k'
        · subst h1'
          simp_rw [h_dir_ne τ hlt h1, h_dir_one (pr e τ) hlt']
          exact h_pair_opt he τ (some ⟨⟨h, hlt⟩, h1⟩) none (by simp) k k'
        · simp_rw [h_dir_ne τ hlt h1, h_dir_ne (pr e τ) hlt' h1']
          exact h_pair_opt he τ (some ⟨⟨h, hlt⟩, h1⟩) (some ⟨⟨h', hlt'⟩, h1'⟩) (by simp) k k'
      · simp [g, hlt', newDirection, dotProduct]
    · simp [g, hlt, newDirection, dotProduct, zero_pow (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
  · let Sne : Finset (Fin N) := univ.filter fun h : Fin N ↦ (h : ℕ) ≠ 1
    have h_t (τ : Φ) : (if mark τ then (0 : ℝ) else (a τ none : ℝ)) =
        ((∑ h ∈ range N, if h = 1 ∧ τ ∉ marked then κ τ h else 0 : ℕ) : ℝ) := by
      by_cases hN : 1 < N <;> by_cases hτ : τ ∈ marked <;> simp [a, mark, hN, hτ]
    have h_r (τ : Φ) : (∑ i : ι, (a τ (some i) : ℝ)) =
        ((∑ h ∈ range N, if h = 1 then 0 else κ τ h : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, Finset.sum_range,
        ← Finset.sum_subtype Sne (by simp [Sne]) (fun h : Fin N ↦ κ τ h), Finset.sum_filter]
      exact congrArg Nat.cast (sum_congr rfl fun h _ ↦ by by_cases h1 : (h : ℕ) = 1 <;> simp [h1])
    have h_B (τ : Φ) : (∑ i : ι, (a τ (some i) : ℝ) * height i) =
        ((∑ h ∈ range N, h * if h = 1 then 0 else κ τ h : ℕ) : ℝ) := by
      simp_rw [← Nat.cast_mul, ← Nat.cast_sum]
      rw [Finset.sum_range,
        ← Finset.sum_subtype Sne (by simp [Sne]) (fun h : Fin N ↦ κ τ h * h), Finset.sum_filter]
      exact congrArg Nat.cast
        (sum_congr rfl fun h _ ↦ by by_cases h1 : (h : ℕ) = 1 <;> simp [h1, mul_comm])
    have h_ded (σ σ' : Φ) (e : ℕ) :
        (TauCeti.directionDeductionCost height (a σ) (a σ') (p ^ e) (mark σ) (mark σ') : ℝ) /
            (p ^ e : ℕ) = deductionTerm p κ N marked σ σ' e := by
      rw [TauCeti.directionDeductionCost_div, deductionTerm]
      simp only [h_t, h_r, h_B, Nat.cast_pow]
    have h_det_eq (τ : Φ) :
        ∏ h : Option ι, ‖((g₀ τ h).det : ℂ_[p])‖ ^ a τ h =
          ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
      have h_some : ∏ i : ι, ‖((g₀ τ (some i)).det : ℂ_[p])‖ ^ a τ (some i) =
          ∏ h ∈ Sne, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
        rw [Finset.prod_subtype Sne (p := fun h : Fin N ↦ (h : ℕ) ≠ 1) (by simp [Sne])
          (fun h : Fin N ↦ ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h)]
        refine prod_congr rfl fun i _ ↦ ?_
        have hdet : ((g τ i.1).det : ℂ_[p]) = ((g₀ τ (some i)).det : ℂ_[p]) := by
          simp only [g, i.1.isLt, i.2, ↓reduceDIte]
          exact congrArg (fun x : valRingCp p ↦ (x : ℂ_[p]))
            (RingHom.map_det equiv.symm.toRingHom (g₀ τ (some i))).symm
        rw [hdet]
      rw [Fintype.prod_option, h_some]
      by_cases hN : 1 < N
      · have hdet1 : ((g τ 1).det : ℂ_[p]) = ((g₀ τ none).det : ℂ_[p]) := by
          simp only [g, hN, ↓reduceDIte]
          exact congrArg (fun x : valRingCp p ↦ (x : ℂ_[p]))
            (RingHom.map_det equiv.symm.toRingHom (g₀ τ none)).symm
        have h_filt : Sne = univ.erase ⟨1, hN⟩ := by
          ext h; simp [Sne, Fin.ext_iff]
        rw [h_filt, ← hdet1, show a τ none = κ τ 1 from ite_eq_left hN,
          ← Finset.mul_prod_erase univ (fun h : Fin N ↦ ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h)
            (mem_univ ⟨1, hN⟩)]
      · have h_filt : Sne = univ := by
          ext h; simp only [Sne, mem_filter, mem_univ, true_and, iff_true]; omega
        simp [a, hN, h_filt]
    calc ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e
        = (v (equiv π : ℂ_[p]) : ℝ) ^ ∑ e ∈ S, ∑ τ : Φ,
            (TauCeti.directionDeductionCost height (a τ) (a (pr e τ)) (p ^ e)
              (mark τ) (mark (pr e τ)) : ℝ) / (p ^ e : ℕ) := by
          simp only [h_ded]; rfl
      _ ≤ (v ((∏ τ : Φ, ∏ h : Option ι, (g₀ τ h).det ^ a τ h : v.valuationSubring) : ℂ_[p]) : ℝ) :=
          hg_det
      _ = ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
          change (v (v.valuationSubring.subtype (∏ τ : Φ, ∏ h : Option ι, (g₀ τ h).det ^ a τ h)) : ℝ) = _
          simp only [map_prod, map_pow, NNReal.coe_prod, NNReal.coe_pow,
            ValuationSubring.subtype_apply, ← h_det_eq]
          rfl

end NullFrames
