module

public import TauCeti.RingTheory.MvPolynomial.JetPairing
public import Lib.CM.TightFrames
public import Lib.Weil.Construction.ThetaJets
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.Derivatives.FormalGroup.Resolution
public import New.Derivatives.Vacuum.Scale

/-!
# Per-place Taylor-series rescaling (`jetSeriesVec`), multihomogeneous jets, and `p`-adic forms

This module extends `New.Derivatives.Vacuum.Scale` to the CM tower setting where
the Taylor-series scale `a : InfinitePlace E → ℂ` varies with the infinite place `τ ∈ Φ_E`.

## Main definitions and results

* `New.Tower.IsMultiHomogeneous`: multihomogeneity of a polynomial `Q : MvPolynomial (Φ × X) R` of
  per-place degree `d : Φ → ℕ` (`∀ α ∈ Q.support, ∀ τ, ∑ x, α (τ, x) = d τ`), with closure lemmas
  (`zero`, `one`, `C`, `X`, `add`, `smul`, `mul`, `prod`, `isHomogeneous_sum`).
* `New.Tower.jet_rescale_vec`: per-place variable scaling multiplies `jetPairing Q F` by `∏ τ, a τ ^ d τ`.
* `New.Tower.jetSeriesVec`: per-place scaled Taylor series
  `MvPowerSeries.rescale (fun p ↦ a p.1) (V.jetSeries 1 f)`, together with `jetSeriesVec_const`,
  `jetSeriesVec_mul_eq_rescale`, `constantCoeff_jetSeriesVec`, `jet_jetSeriesVec_eq_theta`, and
  `jet_jetSeriesVec_of_isMultiHomogeneous`.
* `New.Tower.boxesAt`, `New.Tower.sum_boxesAt_eq_boxes`, `New.Tower.aeval_smul_vec_X_schur`,
  `New.Tower.schurJet_jetSeriesVec_eq_smul`: per-place Schur box count `∑_{h < |n'|} h * κ τ h` and
  per-place scaling `∏ τ, a τ ^ boxesAt κ τ (card n')` of `schurJet`.
* `New.Tower.norm_perPlaceScale_mul_daggerForms_le_one` and
  `New.Tower.norm_neron_mul_perPlaceScale_mul_daggerForms_le_one`: `p`-adic integrality of the
  per-place scaled linear forms `ιₚ (ρ_τ) · daggerForms u j (τ, i)` (and Néron-matrix-scaled
  variants).

## Relation to the literature

Extends `New.Derivatives.Vacuum.Scale` from scalar rescaling to per-place rescaling `a : Φ_E → ℂ`.
-/

@[expose] public section

open MvPolynomial (jetPairing jetPairing_eq_sum jetPairing_monomial jetPairing_mul_X
  map_jetPairing)

noncomputable section

namespace New.Tower

open NumberField MvPolynomial Finset Fintype Matrix
open scoped ComplexConjugate nonZeroDivisors

/-! ## Section 1: Multihomogeneous polynomials and per-place jet rescaling -/

section MultiHomogeneous

variable {Φ X R : Type} [Fintype X] [CommRing R]

/-- A polynomial `Q : MvPolynomial (Φ × X) R` is **multihomogeneous** of per-place degree
`d : Φ → ℕ` if every monomial `α ∈ Q.support` has total degree `d τ` in the `τ`-block variables
`{(τ, x) | x : X}`. -/
def IsMultiHomogeneous (Q : MvPolynomial (Φ × X) R) (d : Φ → ℕ) : Prop :=
  ∀ α ∈ Q.support, ∀ τ : Φ, ∑ x : X, α (τ, x) = d τ

lemma isMultiHomogeneous_zero (d : Φ → ℕ) : IsMultiHomogeneous (0 : MvPolynomial (Φ × X) R) d := by
  intro α hα
  simp at hα

lemma isMultiHomogeneous_C (r : R) : IsMultiHomogeneous (C r : MvPolynomial (Φ × X) R) 0 := by
  classical
  intro α hα τ
  have h0 : α = 0 := by
    by_contra hne
    have : (C r : MvPolynomial (Φ × X) R).coeff α = 0 := by
      rw [coeff_C, ite_eq_right_iff]
      exact fun h ↦ absurd h.symm hne
    exact MvPolynomial.mem_support_iff.1 hα this
  simp [h0]

lemma isMultiHomogeneous_one : IsMultiHomogeneous (1 : MvPolynomial (Φ × X) R) 0 := by
  simpa using isMultiHomogeneous_C (Φ := Φ) (X := X) (1 : R)

lemma isMultiHomogeneous_X [DecidableEq Φ] (p : Φ × X) :
    IsMultiHomogeneous (MvPolynomial.X p : MvPolynomial (Φ × X) R)
      (fun τ ↦ if τ = p.1 then 1 else 0) := by
  classical
  intro α hα τ
  have h1 : α = Finsupp.single p 1 := by
    by_contra hne
    have : (MvPolynomial.X p : MvPolynomial (Φ × X) R).coeff α = 0 := by
      rw [MvPolynomial.coeff_X, ite_eq_right_iff]
      exact fun h ↦ absurd h.symm hne
    exact MvPolynomial.mem_support_iff.1 hα this
  subst h1
  by_cases hτ : τ = p.1
  · subst hτ
    have : (∑ x : X, Finsupp.single p (1 : ℕ) (p.1, x)) =
        ∑ x : X, if x = p.2 then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x = p.2
      · subst hx; simp
      · have hne : p ≠ (p.1, x) := fun h ↦ hx (congrArg Prod.snd h).symm
        simp [hne, hx]
    simp [this]
  · simp only [hτ, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : p ≠ (τ, x) := fun h ↦ hτ (congrArg Prod.fst h).symm
    simp [hne]

lemma isMultiHomogeneous_add {P Q : MvPolynomial (Φ × X) R} {d : Φ → ℕ}
    (hP : IsMultiHomogeneous P d) (hQ : IsMultiHomogeneous Q d) :
    IsMultiHomogeneous (P + Q) d := by
  classical
  intro α hα τ
  rcases Finset.mem_union.1 (MvPolynomial.support_add hα) with h | h
  · exact hP α h τ
  · exact hQ α h τ

lemma isMultiHomogeneous_smul {P : MvPolynomial (Φ × X) R} {d : Φ → ℕ}
    (r : R) (hP : IsMultiHomogeneous P d) : IsMultiHomogeneous (r • P) d := by
  intro α hα τ
  exact hP α (MvPolynomial.support_smul hα) τ

lemma isMultiHomogeneous_mul {P Q : MvPolynomial (Φ × X) R} {d₁ d₂ : Φ → ℕ}
    (hP : IsMultiHomogeneous P d₁) (hQ : IsMultiHomogeneous Q d₂) :
    IsMultiHomogeneous (P * Q) (d₁ + d₂) := by
  classical
  intro α hα τ
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q hα)
  simp [Finset.sum_add_distrib, hP β hβ τ, hQ γ hγ τ]

lemma isMultiHomogeneous_prod {ι : Type*} (s : Finset ι)
    {P : ι → MvPolynomial (Φ × X) R} {d : ι → Φ → ℕ}
    (hP : ∀ i ∈ s, IsMultiHomogeneous (P i) (d i)) :
    IsMultiHomogeneous (∏ i ∈ s, P i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiHomogeneous_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact isMultiHomogeneous_mul (hP i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))

/-- Every multihomogeneous polynomial of degree `d : Φ → ℕ` is homogeneous of total degree
`∑ τ, d τ`. -/
lemma IsMultiHomogeneous.isHomogeneous_sum [Fintype Φ] {Q : MvPolynomial (Φ × X) R} {d : Φ → ℕ}
    (hQ : IsMultiHomogeneous Q d) : Q.IsHomogeneous (∑ τ : Φ, d τ) := by
  intro α hα
  have hmem : α ∈ Q.support := MvPolynomial.mem_support_iff.2 hα
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun τ _ ↦ hQ α hmem τ

/-- **Per-place jet rescaling:**
scaling each block `{(τ, x) | x : X}` of variables by `a τ` multiplies `jetPairing Q F` by
`∏ τ, a τ ^ d τ` for any multihomogeneous `Q` of per-place degree `d`. -/
lemma jet_rescale_vec [Fintype Φ] {Q : MvPolynomial (Φ × X) R} {d : Φ → ℕ}
    (hQ : IsMultiHomogeneous Q d) (a : Φ → R) (F : MvPowerSeries (Φ × X) R) :
    jetPairing Q (MvPowerSeries.rescale (fun p : Φ × X ↦ a p.1) F) =
      (∏ τ : Φ, a τ ^ d τ) * jetPairing Q F := by
  rw [jetPairing_eq_sum, jetPairing_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp only [MvPowerSeries.coeff_rescale]
  have hprod : α.prod (fun (p : Φ × X) k ↦ a p.1 ^ k) = ∏ τ : Φ, a τ ^ d τ := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum, hQ α hα τ]
  rw [hprod]
  ring

end MultiHomogeneous

/-! ## Section 2: Per-place scaled Taylor series `jetSeriesVec` and `schurJet` -/

section JetSeriesVec

variable {E n n' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} (V : Space E n s)

/-- The Taylor series of `f : 𝒮 V` with variables in block `(τ, ·)` scaled by `a τ`, defined as
`MvPowerSeries.rescale (fun p ↦ a p.1)` applied to `V.jetSeries 1 f`. -/
def jetSeriesVec (a : InfinitePlace E → ℂ) :
    𝒮 V →ₗ[ℂ] MvPowerSeries (InfinitePlace E × n) ℂ where
  toFun f := MvPowerSeries.rescale (fun p : InfinitePlace E × n ↦ a p.1) (V.jetSeries 1 f)
  map_add' f g := by rw [map_add, map_add]
  map_smul' c f := by
    ext α
    simp only [map_smul, MvPowerSeries.coeff_rescale, RingHom.id_apply, smul_eq_mul]
    ring

lemma jetSeriesVec_apply (a : InfinitePlace E → ℂ) (f : 𝒮 V) :
    jetSeriesVec V a f =
      MvPowerSeries.rescale (fun p : InfinitePlace E × n ↦ a p.1) (V.jetSeries 1 f) :=
  rfl

/-- Constant per-place scale `fun _ ↦ c` recovers the scalar `V.jetSeries c`. -/
@[simp]
lemma jetSeriesVec_const (c : ℂ) (f : 𝒮 V) :
    jetSeriesVec V (fun _ ↦ c) f = V.jetSeries c f := by
  ext α
  change MvPowerSeries.coeff α (jetSeriesVec V (fun _ ↦ c) f) = MvPowerSeries.coeff α (V.jetSeries c f)
  rw [jetSeriesVec_apply, MvPowerSeries.coeff_rescale]
  simp only [Space.jetSeries_apply, MvPowerSeries.coeff_apply, Finsupp.prod,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply, one_pow]
  ring

/-- Multiplying the per-place scale `a` pointwise by `c` rescales `jetSeriesVec V a f` by `c`. -/
lemma jetSeriesVec_mul_eq_rescale (c a : InfinitePlace E → ℂ) (f : 𝒮 V) :
    jetSeriesVec V (fun τ ↦ c τ * a τ) f =
      MvPowerSeries.rescale (fun p : InfinitePlace E × n ↦ c p.1) (jetSeriesVec V a f) := by
  ext α
  rw [jetSeriesVec_apply, jetSeriesVec_apply, MvPowerSeries.coeff_rescale,
    MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_rescale]
  have hmul : α.prod (fun (p : InfinitePlace E × n) k ↦ (c p.1 * a p.1) ^ k) =
      α.prod (fun p k ↦ c p.1 ^ k) * α.prod (fun p k ↦ a p.1 ^ k) := by
    simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib]
  rw [hmul]
  ring

@[simp]
lemma constantCoeff_jetSeriesVec (a : InfinitePlace E → ℂ) (f : 𝒮 V) :
    (jetSeriesVec V a f).constantCoeff = V.θ (V.projReal f) := by
  rw [jetSeriesVec_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_rescale]
  simp [Space.constantCoeff_jetSeries]

/-- Jet of `jetSeriesVec V a f` along any polynomial `P`: scales `X (τ, i)` by `a τ`. -/
@[simp]
lemma jet_jetSeriesVec_eq_theta (a : InfinitePlace E → ℂ) (f : 𝒮 V)
    (P : MvPolynomial (InfinitePlace E × n) ℂ) :
    jetPairing P (jetSeriesVec V a f) =
      V.θ (V.integrated
        (Fock.polyVector (realSigns E s) (aeval (fun p : InfinitePlace E × n ↦ a p.1 • X p) P)) f) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
    have h_fact : (∏ x ∈ d.support, ((d x).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun _ _ ↦ by exact_mod_cast Nat.factorial_ne_zero _
    rw [jetSeriesVec_apply, jetPairing_monomial, MvPowerSeries.coeff_rescale]
    simp [Space.jetSeries_apply, aeval_monomial, Finsupp.prod, algebraMap_eq, smul_pow, C_mul',
      prod_smul, MvPowerSeries.coeff_apply, field]
  | add P Q hP hQ => simp [hP, hQ]

/-- **Per-place homogeneous jet formula:**
for a multihomogeneous polynomial `Q` of per-place degree `d : InfinitePlace E → ℕ`,
`jetPairing Q (jetSeriesVec V a f) = (∏ τ, a τ ^ d τ) * V.θ (V.integrated (polyVector _ Q) f)`. -/
lemma jet_jetSeriesVec_of_isMultiHomogeneous
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {d : InfinitePlace E → ℕ}
    (hQ : IsMultiHomogeneous Q d) (a : InfinitePlace E → ℂ) (f : 𝒮 V) :
    jetPairing Q (jetSeriesVec V a f) =
      (∏ τ : InfinitePlace E, a τ ^ d τ) *
        V.θ (V.integrated (Fock.polyVector (realSigns E s) Q) f) := by
  rw [jetSeriesVec_apply, jet_rescale_vec hQ, Space.jet_jetSeries_eq_theta]
  simp only [one_smul, aeval_X_left_apply]

/-- Number of boxes at a single infinite place `τ` in columns of height below `N`. -/
abbrev boxesAt {Φ : Type} (κ : Φ → ℕ → ℕ) (τ : Φ) (N : ℕ) : ℕ :=
  ∑ h ∈ Finset.range N, h * κ τ h

lemma sum_boxesAt_eq_boxes {Φ : Type} [Fintype Φ] (κ : Φ → ℕ → ℕ) (N : ℕ) :
    ∑ τ : Φ, boxesAt κ τ N = boxes κ N := rfl

/-- Per-place scaling of the variable matrices in `schur κ`: scaling `X (τ, b, a)` by `t τ`
multiplies each entry of `schur κ` by `∏ τ, t τ ^ boxesAt κ τ (card n')`. -/
lemma aeval_smul_vec_X_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (t : Φ → ℂ)
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    aeval (R := ℂ) (fun x : Φ × n' × n ↦ t x.1 • X (R := ℂ) x)
        (schur κ (fun τ : Φ ↦ Matrix.of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i) =
      (∏ τ : Φ, t τ ^ boxesAt κ τ (card n')) •
        schur κ (fun τ : Φ ↦ Matrix.of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i := by
  let R : Type := MvPolynomial (Φ × n' × n) ℂ
  have h_smul : schur κ (fun τ ↦ (C (t τ) : R) • Matrix.of fun (b : n') (a : n) ↦ (X (τ, b, a) : R)) =
      (∏ τ : Φ, (C (t τ) : R) ^ boxesAt κ τ (card n')) •
        schur κ fun τ ↦ Matrix.of fun b a ↦ (X (τ, b, a) : R) := by
    simpa [boxesAt, rankAt] using schur_smul h_fits (fun τ ↦ (C (t τ) : R))
      (fun τ ↦ Matrix.of fun (b : n') (a : n) ↦ (X (τ, b, a) : R))
  have hmap : (∏ τ : Φ, (C (t τ) : R) ^ boxesAt κ τ (card n')) =
      C (∏ τ : Φ, t τ ^ boxesAt κ τ (card n')) := by
    simp [map_prod, map_pow]
  rw [hmap] at h_smul
  simpa [map_schur h_fits, ← C_mul', smul_of, Pi.smul_def] using congrFun₂ h_smul i' i

/-- **Per-place Schur jet scaling:**
for `IsLiftWeight n n' κ eb e`,
`schurJet κ (jetSeriesVec _ a f) = (∏ τ, a τ ^ boxesAt κ τ (card n')) • schurJet κ (jetSeries _ 1 f)`. -/
lemma schurJet_jetSeriesVec_eq_smul {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) (a : InfinitePlace E → ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    schurJet κ (jetSeriesVec ((stdSpace E n).hom (stdSpace E n')) a f) =
      (∏ τ : InfinitePlace E, a τ ^ boxesAt κ τ (card n')) •
        schurJet κ (Space.jetSeries ((stdSpace E n).hom (stdSpace E n')) 1 f) := by
  ext i' i
  simp [schurJet, jet_jetSeriesVec_eq_theta, aeval_smul_vec_X_schur hκ.1 a, aeval_X_left_apply]

end JetSeriesVec

/-! ## Section 3: Per-place `p`-adic integrality of scaled linear forms -/

section PadicForms

variable {E n J : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- **Per-place `p`-adic integrality:**
For an invertible fractional ideal `Λ` of `E` and any family `u : J → n → E` whose coordinates
`u j i` lie in `Λ`, the per-place scaled linear-form coefficient
`ιₚ (perPlaceScale (CMTypeDatum.ofClass E) Λ τ) * daggerForms u j (τ, i)` has `p`-adic norm at
most `1`. -/
lemma norm_perPlaceScale_mul_daggerForms_le_one
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {u : J → n → E} {j : J}
    (hu : ∀ i : n, u j i ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    (x : InfinitePlace E × n) :
    ‖ιₚ (perPlaceScale (CMTypeDatum.ofClass E) Λ x.1) * daggerForms u j x‖ ≤ 1 := by
  have hdag : daggerForms u j x = ιₚ (starRingEnd ℂ (Φ x.1 (u j x.2))) := by
    simp [daggerForms, dagger]
  rw [hdag, ← map_mul]
  exact norm_perPlaceScale_mul_conj_le_one (CMTypeDatum.ofClass E) Λ x.1 (hu x.2)

/-- **Néron-matrix variant:**
Multiplying further by a `p`-adically integral Néron matrix entry `N_entry` (`‖ιₚ N_entry‖ ≤ 1`)
preserves `p`-adic integrality `‖ιₚ (N_entry * ρ_τ) * daggerForms u j (τ, i)‖ ≤ 1`. -/
lemma norm_neron_mul_perPlaceScale_mul_daggerForms_le_one
    (Λ : (FractionalIdeal (𝓞 E)⁰ E)ˣ) {u : J → n → E} {j : J}
    (hu : ∀ i : n, u j i ∈ (Λ : FractionalIdeal (𝓞 E)⁰ E))
    {N_entry : ℂ} (hN : ‖ιₚ N_entry‖ ≤ 1)
    (x : InfinitePlace E × n) :
    ‖ιₚ (N_entry * perPlaceScale (CMTypeDatum.ofClass E) Λ x.1) * daggerForms u j x‖ ≤ 1 := by
  rw [map_mul, mul_assoc, norm_mul]
  have h2 := norm_perPlaceScale_mul_daggerForms_le_one Λ hu x
  calc ‖ιₚ N_entry‖ * ‖ιₚ (perPlaceScale (CMTypeDatum.ofClass E) Λ x.1) * daggerForms u j x‖
      ≤ ‖ιₚ N_entry‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖ιₚ N_entry‖ := mul_one _
    _ ≤ 1 := hN

end PadicForms

end New.Tower
