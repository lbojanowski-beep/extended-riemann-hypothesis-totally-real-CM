module

public import New.Reduction.Lattices.AvgTwistedLattice
import Lib.PadicComparison.Descent.TestCategory

/-!
# Averaged comparison step: gain divisors, averaged Theorem C, and Theorem 5.1

This file formalizes the abstract comparison layer of `H1 §§4–5` on top of
`New.Reduction.Lattices.AvgHeights` (`I0`) and `New.Reduction.Lattices.AvgTwistedLattice` (`I1`):

* `New.GainDivisor`: a finite-level rational gain divisor `𝔤 = (𝔤_l)` supported on a finite set
  `S₀` of primes, with degree `𝔤.degree = ∑_{l ∈ S₀} avgOver k (𝔤_l) * log l` and local scaling
  `𝔤.scale ι = l ^ (𝔤_l(ι))` (`H1 §4.2`). No global generator `c_B` is needed.
* `New.avgIndexLe_of_gainDivisor`, `New.avgIndexLe_of_colengthDvd_gainDivisor`: passing from
  carrying `l ^ (-𝔤_l(ι)) • y` to an averaged index bound `δ₀ - n · deg 𝔤` (`H1 Proposition 4.3`).
* `New.avg_long_forms_with_completion_cost`, `New.avg_long_forms`: abstract `(C)^av` from
  `TwistedLattice.covolume_add_index_nonneg_avg` plus auxiliary-form completion inputs
  (`H1 Proposition 5.2`).
* `New.AvgComparisonInputs`, `New.AvgComparisonInputs.main_inequality`: abstract averaged
  comparison theorem (`H1 Theorem 5.1`), reusable with `ι`-dependent gains and `σ`-dependent sizes.

## Relation to the literature

Replacing the rational normalization `c_B` by a local divisor twists the integral target lattice
into a metrized Arakelov line bundle `𝒪(𝔤)` of normalized degree `deg 𝔤`, avoiding unit-lattice
balancing over number fields of growing degree. Related work: Bost, *Algebraic leaves of algebraic
foliations over number fields*, 2001; Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps
global*, 2006.
-/

@[expose] public section

noncomputable section

namespace New

open Finset Module Real Submodule IntermediateField Padic PadicAlgCl

/-! ### Gain divisors and Proposition 4.3 (H1 §4) -/

/-- A **gain divisor** (H1 §4.2): a finite-level family of rational functions
`val l : (level →ₐ[ℚ] PadicAlgCl l) → ℚ`, supported on a finite set `support` of primes. -/
structure GainDivisor where
  /-- The number field `k ⊆ ℂ` of level. -/
  level : IntermediateField ℚ ℂ
  [finiteDimensional : FiniteDimensional ℚ level]
  /-- The finite support `S₀` of primes outside which `val` vanishes. -/
  support : Finset Nat.Primes
  /-- The rational gain exponent `𝔤_l(j)` at prime `l` and embedding `j : k →ₐ[ℚ] ℚ̄_l`. -/
  val : ∀ l : Nat.Primes, (level →ₐ[ℚ] PadicAlgCl l) → ℚ
  /-- `val l` vanishes for primes `l ∉ support`. -/
  val_eq_zero : ∀ l : Nat.Primes, l ∉ support → ∀ j, val l j = 0

attribute [instance] GainDivisor.finiteDimensional

namespace GainDivisor

/-- The trivial (zero) gain divisor of level `ℚ` (`⊥`) and empty support. -/
def zero : GainDivisor where
  level := ⊥
  support := ∅
  val _ _ := 0
  val_eq_zero _ _ _ := rfl

/-- The degree `deg 𝔤 = ∑_{l ∈ S₀} M_l(𝔤_l) * log l` of a gain divisor (H1 §4.2). -/
def degree (𝔤 : GainDivisor) : ℝ :=
  ∑ l ∈ 𝔤.support, avgOver 𝔤.level (fun j ↦ (𝔤.val l j : ℝ)) * log (l : ℕ)

@[simp]
lemma degree_zero : zero.degree = 0 := by simp [zero, degree]

/-- For any finite set `T` containing `𝔤.support`, the sum over `T` equals `𝔤.degree`. -/
lemma sum_avgOver_eq_degree (𝔤 : GainDivisor) {T : Finset Nat.Primes} (hT : 𝔤.support ⊆ T) :
    ∑ l ∈ T, avgOver 𝔤.level (fun j ↦ (𝔤.val l j : ℝ)) * log (l : ℕ) = 𝔤.degree := by
  refine (sum_subset hT fun l _ hl ↦ ?_).symm
  have hzero : (fun j ↦ (𝔤.val l j : ℝ)) = 0 := funext fun j ↦ by simp [𝔤.val_eq_zero l hl j]
  rw [hzero, avgOver_zero, zero_mul]

/-- The local real scaling `l ^ (𝔤_l(ι))` embedded in `ℂ` (H1 §4.2). -/
def scale (𝔤 : GainDivisor) (ι : PrimePadicIso) : ℂ :=
  (((ι.prime : ℕ) : ℝ) ^ (𝔤.val ι.toPrimes (restrictTo 𝔤.level ι.iso) : ℝ) : ℝ)

@[simp]
lemma scale_zero (ι : PrimePadicIso) : zero.scale ι = 1 := by simp [zero, scale]

lemma scale_ne_zero (𝔤 : GainDivisor) (ι : PrimePadicIso) : 𝔤.scale ι ≠ 0 := by
  have hpos : (0 : ℝ) < (ι.prime : ℕ) := mod_cast (Fact.out : ι.prime.Prime).pos
  exact Complex.ofReal_ne_zero.2 (rpow_pos_of_pos hpos _).ne'

/-- The `l`-adic norm of the positive real root `l ^ r` (`r ∈ ℚ`) under any `ι : ℂ ≃+* ℚ̄_l` is
`l ^ (-r)` (H1 §4.2). -/
lemma norm_iso_rpow_rat (ι : PrimePadicIso) (r : ℚ) :
    ‖ι.iso ((((ι.prime : ℕ) : ℝ) ^ (r : ℝ) : ℝ) : ℂ)‖ =
      ((ι.prime : ℕ) : ℝ) ^ (-(r : ℝ)) := by
  set l : ℕ := (ι.prime : ℕ)
  have hl_pos : (0 : ℝ) < l := mod_cast (Fact.out : ι.prime.Prime).pos
  have h_exp : (r : ℝ) * r.den = r.num := mod_cast r.mul_den_eq_num
  have h_pow : ((((l : ℝ) ^ (r : ℝ) : ℝ) : ℂ)) ^ r.den = (l : ℂ) ^ r.num := by
    simp [← Complex.ofReal_pow, ← rpow_mul_natCast, h_exp]
  have h_norm_l : ‖(l : PadicAlgCl l)‖ = (l : ℝ)⁻¹ := by
    have h1 : ‖(l : PadicAlgCl l)‖ = ‖(l : ℚ_[l])‖ := mod_cast PadicAlgCl.norm_extends l l
    rw [h1, Padic.norm_p]
  have h_lhs_pow : ‖ι.iso ((((l : ℝ) ^ (r : ℝ) : ℝ) : ℂ))‖ ^ r.den =
      ((l : ℝ) ^ (-(r : ℝ))) ^ r.den := by
    rw [← norm_pow, ← map_pow, h_pow, map_zpow₀, map_natCast, norm_zpow, h_norm_l,
      inv_zpow', ← rpow_intCast, ← rpow_natCast, ← rpow_mul hl_pos.le]
    congr 1
    push_cast
    linarith [h_exp]
  exact pow_left_inj₀ (norm_nonneg _) (by positivity) r.den_nz |>.1 h_lhs_pow

/-- At every `ι ∣ l`, `‖ι (𝔤.scale ι)‖ = l ^ (-𝔤_l(ι))`. -/
lemma norm_iso_scale (𝔤 : GainDivisor) (ι : PrimePadicIso) :
    ‖ι.iso (𝔤.scale ι)‖ =
      ((ι.prime : ℕ) : ℝ) ^ (-(𝔤.val ι.toPrimes (restrictTo 𝔤.level ι.iso) : ℝ)) :=
  norm_iso_rpow_rat ι _

end GainDivisor

section Prop43

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] [Fintype S] [DecidableEq S]

/-- **H1 Proposition 4.3 (normalisation by a gain divisor).** If at every `ι ∣ l` some complex
matrix `m` carries `(𝔤.scale ι)⁻¹ • y` into `L.integralVectors ι` with finite-level loss `e l`,
and `∑_{l ∈ T} avgOver k (e l) * log l ≤ δ₀` for `T ⊇ T₀`, then
`L.AvgIndexLe y (δ₀ - #S · 𝔤.degree)`. -/
theorem avgIndexLe_of_gainDivisor {L : TwistedLattice V T} {y : S → V}
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {e : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ} {T₀ : Finset Nat.Primes} {δ₀ : ℝ}
    (𝔤 : GainDivisor)
    (he_sum : ∀ T : Finset Nat.Primes, T₀ ⊆ T →
      ∑ l ∈ T, avgOver k (e l) * log (l : ℕ) ≤ δ₀)
    (h_carries : ∀ ι : PrimePadicIso, ∃ m : Matrix S S ℂ,
      TwistedLattice.CarriesC ι m (fun i ↦ (𝔤.scale ι)⁻¹ • y i)
        (L.integralVectors ι) (e ι.toPrimes (restrictTo k ι.iso))) :
    L.AvgIndexLe y (δ₀ - Fintype.card S * 𝔤.degree) := by
  let K : IntermediateField ℚ ℂ := k ⊔ 𝔤.level
  let i₁ : k →ₐ[ℚ] K := inclusion le_sup_left
  let i₂ : 𝔤.level →ₐ[ℚ] K := inclusion le_sup_right
  refine ⟨K, inferInstance,
    fun l j ↦ e l (j.comp i₁) + Fintype.card S * -(𝔤.val l (j.comp i₂) : ℝ),
    T₀ ∪ 𝔤.support, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h_carries ι
    have hnorm := (𝔤.norm_iso_scale ι).le
    rw [restrictTo_eq_comp_inclusion le_sup_left] at hm
    rw [restrictTo_eq_comp_inclusion le_sup_right] at hnorm
    exact ⟨(𝔤.scale ι)⁻¹ • m, hm.of_inv_smul (𝔤.scale_ne_zero ι) hnorm⟩
  · have h_fin : ∑ l ∈ T, avgOver K
          (fun j ↦ e l (j.comp i₁) + Fintype.card S * -(𝔤.val l (j.comp i₂) : ℝ)) * log (l : ℕ) =
        ∑ l ∈ T, avgOver k (e l) * log (l : ℕ) -
          Fintype.card S * ∑ l ∈ T, avgOver 𝔤.level (fun j ↦ (𝔤.val l j : ℝ)) * log (l : ℕ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [avgOver_add, avgOver_smul, avgOver_neg, avgOver_comp_restrict le_sup_left,
        avgOver_comp_restrict (k := 𝔤.level) (k' := K) le_sup_right (fun j ↦ (𝔤.val l j : ℝ))]
      ring
    rw [h_fin, 𝔤.sum_avgOver_eq_degree (subset_union_right.trans hT)]
    linarith [he_sum T (subset_union_left.trans hT)]

/-- Colength form of H1 Proposition 4.3 (used directly for `(A-b)^av` in M6): if at every `ι ∣ l`
the scaled family `(𝔤.scale ι)⁻¹ • y` lies in an `𝒪_ι`-submodule `M` of colength dividing `l ^ j`
with `j ≤ e l (restrictTo k ι.iso)`, then `L.AvgIndexLe y (δ₀ - n · 𝔤.degree)`. -/
theorem avgIndexLe_of_colengthDvd_gainDivisor {L : TwistedLattice V T} {n : ℕ} {y : Fin n → V}
    {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {e : ∀ l : Nat.Primes, (k →ₐ[ℚ] PadicAlgCl l) → ℝ} {T₀ : Finset Nat.Primes} {δ₀ : ℝ}
    (𝔤 : GainDivisor)
    (he_sum : ∀ T : Finset Nat.Primes, T₀ ⊆ T →
      ∑ l ∈ T, avgOver k (e l) * log (l : ℕ) ≤ δ₀)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      (j : ℝ) ≤ e ι.toPrimes (restrictTo k ι.iso) ∧
      (∀ i : Fin n, (𝔤.scale ι)⁻¹ • y i ∈ M) ∧
      ColengthDvd M (L.integralVectors ι) ((ι.prime : ℕ) ^ j)) :
    L.AvgIndexLe y (δ₀ - n * 𝔤.degree) := by
  have hb_sum : ∀ T : Finset Nat.Primes, 𝔤.support ⊆ T →
      ∑ l ∈ T, avgOver 𝔤.level (fun j ↦ -(𝔤.val l j : ℝ)) * log (l : ℕ) ≤ -𝔤.degree := by
    intro T hT
    have h_eq : ∑ l ∈ T, avgOver 𝔤.level (fun j ↦ -(𝔤.val l j : ℝ)) * log (l : ℕ) =
        -∑ l ∈ T, avgOver 𝔤.level (fun j ↦ (𝔤.val l j : ℝ)) * log (l : ℕ) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [avgOver_neg, neg_mul]
    rw [h_eq, 𝔤.sum_avgOver_eq_degree hT]
  have h := TwistedLattice.avgIndexLe_of_colengthDvd_smul (L := L)
    (k := k) (k' := 𝔤.level) (e := e) (b := fun l j ↦ -(𝔤.val l j : ℝ))
    (T₀ := T₀) (T₀' := 𝔤.support) (δ := δ₀) (δ' := -𝔤.degree)
    he_sum hb_sum 𝔤.scale_ne_zero (fun ι ↦ (𝔤.norm_iso_scale ι).le) h_local
  simpa [sub_eq_add_neg, mul_neg] using h

end Prop43

/-! ### Abstract `(C)^av` from Theorem 2.6 and completion inputs (H1 Proposition 5.2) -/

section Prop52

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]

/-- **H1 Proposition 5.2 (with explicit completion cost).** Given a spanning set `S_aux` of
auxiliary vectors with clearing scalars `γ ι`, archimedean bound `bShort`, denominator height
`bDenom`, and averaged inverse-volume height `d * (b + loss - main)` (input `(★L)`), every
independent family `y : Fin n → V` with covolume function `c` and averaged index `δ` satisfies
`d * (main - loss - b) ≤ avgOver k c + 2 * δ + (d - n) * (bShort + bDenom)`. -/
theorem avg_long_forms_with_completion_cost {L : TwistedLattice V T}
    (h_inj : Function.Injective (L.lift 1))
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {S_aux : Set V} (h_aux_span : span ℂ S_aux = ⊤)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    {bShort bDenom b loss main : ℝ}
    (h_aux_int : ∀ z ∈ S_aux, ∀ ι : PrimePadicIso, γ ι • L.lift (θ ι) z ∈ L.lattice (θ ι) ι)
    (h_aux_conj : ∀ z ∈ S_aux, ∀ ι : PrimePadicIso,
      γ ι • L.lift (θ ι) z ∈ L.lattice (θ ι) ι.conj)
    (h_aux_short : ∀ z ∈ S_aux, ∀ σ : ℂ ≃+* ℂ, L.normSqAt z σ ≤ exp bShort)
    (hγ : AvgHeightLe bDenom fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹)
    (hZ : AvgHeightLe (finrank ℂ V * (b + loss - main))
      fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι))
    {n : ℕ} {y : Fin n → V} {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {c : (k →ₐ[ℚ] ℂ) → ℝ} {δ : ℝ}
    (hy : LinearIndependent ℂ y) (hc : L.CovFn y k c) (hδ : L.AvgIndexLe y δ) :
    finrank ℂ V * (main - loss - b) ≤
      avgOver k c + 2 * δ + ((finrank ℂ V : ℝ) - n) * (bShort + bDenom) := by
  obtain ⟨n', z, hz, h_completed_indep, h_completed_card⟩ :=
    exists_extend_basis_of_span_eq_top hy h_aux_span
  have h_product_formula :
      0 ≤ avgOver k c + 2 * δ + n' * (avgOver k (fun _ ↦ bShort) + bDenom) +
        finrank ℂ V * (b + loss - main) :=
    TwistedLattice.covolume_add_index_nonneg_avg h_inj h_completed_indep h_completed_card hθ
      h_volume_ne hc hδ hγ_ne
      (fun ι i ↦ h_aux_int (z i) (hz i) ι)
      (fun ι i ↦ h_aux_conj (z i) (hz i) ι)
      (fun i σ ↦ h_aux_short (z i) (hz i) σ)
      hγ hZ
  rw [avgOver_const] at h_product_formula
  have h_dim : (finrank ℂ V : ℝ) = n + n' := mod_cast h_completed_card
  have h_missing : (n' : ℝ) = (finrank ℂ V : ℝ) - n := by linarith
  rw [h_missing] at h_product_formula
  linarith

/-- **H1 Proposition 5.2 (`(C)^av` from Theorem 2.6 and completion bounds).** Absorbs the
completion cost `≤ d * b` and `b ≤ loss` into `3 * loss`, yielding
`d * (main - 3 * loss) ≤ avgOver k c + 2 * δ`. -/
theorem avg_long_forms {L : TwistedLattice V T}
    (h_inj : Function.Injective (L.lift 1))
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {S_aux : Set V} (h_aux_span : span ℂ S_aux = ⊤)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    {bShort bDenom b loss main : ℝ}
    (h_aux_int : ∀ z ∈ S_aux, ∀ ι : PrimePadicIso, γ ι • L.lift (θ ι) z ∈ L.lattice (θ ι) ι)
    (h_aux_conj : ∀ z ∈ S_aux, ∀ ι : PrimePadicIso,
      γ ι • L.lift (θ ι) z ∈ L.lattice (θ ι) ι.conj)
    (h_aux_short : ∀ z ∈ S_aux, ∀ σ : ℂ ≃+* ℂ, L.normSqAt z σ ≤ exp bShort)
    (hγ : AvgHeightLe bDenom fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹)
    (hZ : AvgHeightLe (finrank ℂ V * (b + loss - main))
      fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι))
    {n : ℕ} {y : Fin n → V} {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {c : (k →ₐ[ℚ] ℂ) → ℝ} {δ : ℝ}
    (hy : LinearIndependent ℂ y) (hc : L.CovFn y k c) (hδ : L.AvgIndexLe y δ)
    (h_completion : ((finrank ℂ V : ℝ) - n) * (bShort + bDenom) ≤ finrank ℂ V * b)
    (hb_le_loss : b ≤ loss) :
    finrank ℂ V * (main - 3 * loss) ≤ avgOver k c + 2 * δ := by
  have h_long := avg_long_forms_with_completion_cost h_inj hθ h_volume_ne h_aux_span hγ_ne
    h_aux_int h_aux_conj h_aux_short hγ hZ hy hc hδ
  have h_b : (finrank ℂ V : ℝ) * b ≤ finrank ℂ V * loss :=
    mul_le_mul_of_nonneg_left hb_le_loss (Nat.cast_nonneg _)
  linarith

end Prop52

/-! ### Averaged comparison theorem (H1 Theorem 5.1) -/

/-- Partitioning a finite family `y : S → V` across sets `A s` (`s ∈ t`) when every `n`-element
subfamily in `A s` has averaged index at most `δ₀ - n * g` gives averaged index at most
`#t * δ₀ - #S * g` (H1 Theorem 5.1, Step 3). -/
lemma avgIndexLe_card_mul_sub {V T S κ : Type} [AddCommGroup V] [Module ℂ V] [One T]
    [Fintype S] [DecidableEq S] {L : TwistedLattice V T} {y : S → V} {δ₀ g : ℝ}
    {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) →
      L.AvgIndexLe z (δ₀ - n * g))
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.AvgIndexLe y (#t * δ₀ - Fintype.card S * g) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    refine ⟨⊥, inferInstance, fun _ _ ↦ 0, ∅, fun ι ↦ ⟨1, by simp, isEmptyElim⟩, ?_⟩
    simp [Fintype.card_eq_zero]
  | cons s t hs ih =>
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have h_mem : L.AvgIndexLe (fun i : {i : S // p i} ↦ y i)
        (δ₀ - Fintype.card {i : S // p i} * g) :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.AvgIndexLe (fun i : {i : S // ¬p i} ↦ y i)
        (#t * δ₀ - Fintype.card {i : S // ¬p i} * g) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, p] using hy i
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    have h_card : (Fintype.card {i : S // p i} : ℝ) + Fintype.card {i : S // ¬p i} =
        Fintype.card S := by
      have h := Fintype.card_congr (Equiv.sumCompl p)
      rw [Fintype.card_sum] at h
      exact_mod_cast h
    have h_bound :
        (δ₀ - Fintype.card {i : S // p i} * g) + (#t * δ₀ - Fintype.card {i : S // ¬p i} * g) =
          #(cons s t hs) * δ₀ - Fintype.card S * g := by
      rw [card_cons, Nat.cast_succ]
      linear_combination -g * h_card
    rw [← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p), ← h_bound]
    exact h_mem.sumElim h_rest

/-- Abstract inputs for the **averaged comparison theorem** (H1 §5.1, Theorem 5.1). Bundles
`(A-a)^av`, `(A-b)^av`, `(B)`, `(C)^av`, `(P)`, and `(S)` over an arbitrary source space, finite
set of translates, twisted lattice target, finite-level size function `sizeFn`, and gain divisor
`gain`. Reusable both over `ℚ` (with constant sizes and trivial gain divisor) and for CM towers (with
`σ`-dependent sizes and `ι`-dependent gain divisors). -/
structure AvgComparisonInputs where
  /-- Source complex vector space (e.g. `D.ramifiedSourceForms`). -/
  Source : Type
  [addCommGroupSource : AddCommGroup Source]
  [moduleSource : Module ℂ Source]
  /-- Target complex vector space (e.g. `D.targetForms`). -/
  Target : Type
  [addCommGroupTarget : AddCommGroup Target]
  [moduleTarget : Module ℂ Target]
  [finiteTarget : Module.Finite ℂ Target]
  /-- Twist index type of the target lattice. -/
  Twist : Type
  [oneTwist : One Twist]
  /-- Index type for translates (e.g. `D.chosenGL`). -/
  Translate : Type
  /-- The target twisted lattice. -/
  L : TwistedLattice Target Twist
  /-- Integral source vectors (e.g. `D.integralRamified`). -/
  integralSrc : Set Source
  /-- The family of linear maps `𝔭 s : Source → Target` indexed by translates. -/
  map : Translate → (Source →ₗ[ℂ] Target)
  /-- The chosen finite set of translates from Theorem B. -/
  t : Finset Translate
  /-- Main amount, total remainder, per-dimension loss unit, index-per-dim budget, number of lifts,
  final upper budget, and missing-dimension share (`4 / b²`). -/
  main : ℝ
  rem : ℝ
  loss : ℝ
  ipd : ℝ
  m : ℝ
  budget : ℝ
  share : ℝ
  /-- Un-normalised per-translate index bound `δ₀` before subtracting `n_s · deg 𝔤`. -/
  indexPerTranslate : ℝ
  /-- Number field of level for the archimedean size function `𝔄`. -/
  sizeLevel : IntermediateField ℚ ℂ
  [finiteDimensionalSize : FiniteDimensional ℚ sizeLevel]
  /-- Finite-level archimedean size function `𝔄` (H1 `(A-a)^av`). -/
  sizeFn : (sizeLevel →ₐ[ℚ] ℂ) → ℝ
  /-- Gain divisor `𝔤` (H1 §4.2). -/
  gain : GainDivisor
  /-- Positive target dimension `d > 0`. -/
  h_dim_pos : 0 < finrank ℂ Target
  /-- `(A-a)^av` (spanning): short integral source vectors span the source. -/
  h_short_span :
    span ℂ {φ ∈ integralSrc | ∀ s ∈ t, ∀ σ : ℂ ≃+* ℂ,
      L.normSqAt (map s φ) σ ≤ exp (sizeFn (restrictTo sizeLevel σ))} = ⊤
  /-- `(A-a)^av` (`★U`): `M_∞(𝔄) - 2 deg 𝔤 ≤ main - m * rem + loss`. -/
  h_size_avg : avgOver sizeLevel sizeFn - 2 * gain.degree ≤ main - m * rem + loss
  /-- `(A-b)^av` (index): every `n`-vector family in `map s '' integralSrc` (`s ∈ t`) has averaged
  index at most `indexPerTranslate - n * gain.degree`. -/
  h_index : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → Target),
    (∀ i : Fin n, z i ∈ map s '' integralSrc) →
    L.AvgIndexLe z (indexPerTranslate - n * gain.degree)
  /-- `(B)` (translate budget): `#t * indexPerTranslate ≤ d * ipd`. -/
  h_translate_budget : #t * indexPerTranslate ≤ finrank ℂ Target * ipd
  /-- `(B)` (spanning dimension): `(1 - share) * d ≤ dim (⨆ s ∈ t, range (map s))`. -/
  h_span_dim : (1 - share) * finrank ℂ Target ≤ finrank ℂ ↥(⨆ s ∈ t, (map s).range)
  /-- `(C)^av` (long forms): every near-full-rank independent family satisfies
  `d * (main - 3 * loss) ≤ M_∞(c) + 2 δ`. -/
  h_long_forms :
    ∀ (n : ℕ) (y : Fin n → Target) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k]
      (c : (k →ₐ[ℚ] ℂ) → ℝ) (δ : ℝ),
      LinearIndependent ℂ y → (1 - share) * finrank ℂ Target ≤ n →
      L.CovFn y k c → L.AvgIndexLe y δ →
      finrank ℂ Target * (main - 3 * loss) ≤ avgOver k c + 2 * δ
  /-- `(P)` (sign): `0 ≤ main + loss`. -/
  h_sign : 0 ≤ main + loss
  /-- `(S)` (share bound): `share ≤ 1 / 2`. -/
  h_share : share ≤ 2⁻¹
  /-- `(S)` (error budget): `|2 * (4 * loss + 2 * ipd)| ≤ budget`. -/
  h_budget : |2 * (4 * loss + 2 * ipd)| ≤ budget

attribute [instance] AvgComparisonInputs.addCommGroupSource AvgComparisonInputs.moduleSource
  AvgComparisonInputs.addCommGroupTarget AvgComparisonInputs.moduleTarget
  AvgComparisonInputs.finiteTarget AvgComparisonInputs.oneTwist
  AvgComparisonInputs.finiteDimensionalSize

/-- **Averaged comparison theorem** (H1 Theorem 5.1): `(A-a)^av`, `(A-b)^av`, `(B)`, `(C)^av`,
`(P)`, and `(S)` imply `m * rem ≤ budget`. -/
theorem AvgComparisonInputs.main_inequality (I : AvgComparisonInputs) :
    I.m * I.rem ≤ I.budget := by
  let d : ℕ := finrank ℂ I.Target
  let short : Set I.Source :=
    {φ ∈ I.integralSrc | ∀ s ∈ I.t, ∀ σ : ℂ ≃+* ℂ,
      I.L.normSqAt (I.map s φ) σ ≤ exp (I.sizeFn (restrictTo I.sizeLevel σ))}
  -- Step 1: choose a basis `y₁, …, yₙ` of the span of the images of short source forms.
  obtain ⟨n, y, h_indep, h_near_full, h_image_short⟩ :
      ∃ (n : ℕ) (y : Fin n → I.Target),
        LinearIndependent ℂ y ∧ (1 - I.share) * d ≤ n ∧
        ∀ i : Fin n, ∃ s ∈ I.t, y i ∈ I.map s '' short := by
    let images : Set I.Target := ⋃ s ∈ I.t, I.map s '' short
    have h_short : span ℂ short = ⊤ := I.h_short_span
    have span_eq : span ℂ images = ⨆ s ∈ I.t, (I.map s).range := by
      simp only [images, span_iUnion₂, span_image, h_short, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rw [span_eq]; exact I.h_span_dim, fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ d := by simpa [d] using h_indep.fintype_card_le_finrank
  -- Step 2: covolume bound via Hadamard at each `σ`.
  have h_cov : I.L.CovFn y I.sizeLevel (fun j ↦ (n : ℝ) * I.sizeFn j) := by
    refine TwistedLattice.covFn_of_normSqAt_le_const fun i σ ↦ ?_
    obtain ⟨s, hs, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := h_image_short i
    rw [← hφ_eq]
    exact hφ_short s hs σ
  -- Step 3: index bound sorted by translates, with `-n · deg 𝔤` from the gain divisor.
  have h_idx : I.L.AvgIndexLe y (d * I.ipd - n * I.gain.degree) := by
    have hy_int (i : Fin n) : ∃ s ∈ I.t, y i ∈ I.map s '' I.integralSrc := by
      obtain ⟨s, hs, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := h_image_short i
      exact ⟨s, hs, φ, hφ_int, hφ_eq⟩
    have h_raw := avgIndexLe_card_mul_sub I.t I.h_index hy_int
    rw [Fintype.card_fin] at h_raw
    exact h_raw.mono (by linarith [I.h_translate_budget])
  -- Steps 4–5: combine the upper bound `(★U)` (cancelling `2 n deg 𝔤`) with the lower bound `(C)^av`.
  have h_lower :
      d * (I.main - 3 * I.loss) ≤
        avgOver I.sizeLevel (fun j ↦ (n : ℝ) * I.sizeFn j) +
          2 * (d * I.ipd - n * I.gain.degree) :=
    I.h_long_forms n y I.sizeLevel (fun j ↦ (n : ℝ) * I.sizeFn j)
      (d * I.ipd - n * I.gain.degree) h_indep h_near_full h_cov h_idx
  rw [avgOver_smul] at h_lower
  have h_upper :
      (n : ℝ) * (avgOver I.sizeLevel I.sizeFn - 2 * I.gain.degree) ≤
        (n : ℝ) * (I.main - I.m * I.rem + I.loss) :=
    mul_le_mul_of_nonneg_left I.h_size_avg (Nat.cast_nonneg n)
  -- Step 6: cancel `main` using `(P)` and `n ≤ d`.
  have h_main_cmp : (n : ℝ) * (I.main + I.loss) ≤ d * (I.main + I.loss) :=
    mul_le_mul_of_nonneg_right hn_le I.h_sign
  let totalErr : ℝ := 4 * I.loss + 2 * I.ipd
  have h_cancelled : (n : ℝ) * (I.m * I.rem) ≤ d * totalErr := by
    simp only [totalErr]
    linarith only [h_lower, h_upper, h_main_cmp]
  -- Step 7: divide by `n ≥ d / 2 > 0` and apply `(S)`.
  have h_half : (d : ℝ) ≤ n * 2 := by
    calc (d : ℝ) = (1 - 2⁻¹) * d * 2 := by ring
      _ ≤ (1 - I.share) * d * 2 := by grw [I.h_share]
      _ ≤ n * 2 := by grw [h_near_full]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 I.h_dim_pos).trans_le h_half) zero_le_two
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc (n : ℝ) * (I.m * I.rem) ≤ d * |totalErr| := by
        grw [h_cancelled, ← le_abs_self]
    _ ≤ n * 2 * |totalErr| := by grw [h_half]
    _ = n * |2 * totalErr| := by rw [abs_mul, Nat.abs_ofNat, mul_assoc]
    _ ≤ n * I.budget := by grw [I.h_budget]

end New

end
