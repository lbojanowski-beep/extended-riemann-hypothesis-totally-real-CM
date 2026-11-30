module

public import Mathlib
public import New.Analytic.Defs
public import New.Reduction.Lattices.AvgHeights
public import Lib.ClassField.Places.ValuationSubrings

/-!
# `CommGroup`-Free Fibre Combinatorics, `p`-adic Means, and the Key Identity for the Tower

This file formalizes the algebraic and analytic core of the key identity for the tower without assuming any
`CommGroup` structure on the infinite places `Φ` of `E = L · M'(ζ_{q₁})` (allowing arbitrary
non-Galois totally real or CM base fields `M' ⊇ F`).

## Main definitions and results

* `New.Tower.PlaceFibres`: `CommGroup`-free fibre structure `res : Φ → BaseM` with conjugation
  `conjM`, distinguished embedding `ν₀`, uniform fibre cardinality (`f = #Φ_a · #BaseM`), and
  `bPlaces ⊆ cPlaces`.
* `New.Tower.PlaceFibres.card_filter_partner_mem_bPlaces`,
  `New.Tower.PlaceFibres.card_filter_crossing_partner_mem_bPlaces`: per-`ι` partner hit count.
* `New.Tower.PlaceFibres.partner_maps_aPlaces_to_aPlaces`,
  `New.Tower.PlaceFibres.partner_maps_cPlaces_to_cPlaces`: Case (ii) invariance when
  `F_ι(ν₀) = conjM ν₀` (collisions and near pairs).
* `New.Tower.PlaceFibres.sum_aPlaces_posPart_eq`: pointwise fixed-`ι` weight-shift
  decomposition.
* `New.Tower.card_algHom_placeOfEmb_eq`: for ANY number field `K` (not necessarily Galois),
  rational prime `p`, and prime `P ∣ p` of `𝓞 K`, the number of embeddings `K →ₐ[ℚ] ℚ̄_p`
  inducing `P` is `e(P/ℤ) · f(P/ℤ)` (H1 Lemma 1.2(b)).
* `New.Tower.avgOver_placeOfEmb_eq_sum_primesOver`,
  `New.Tower.avgOver_placeOfEmb_unramified`: exact evaluation of `New.avgOver` for functions
  factoring through `New.placeOfEmb`.
* `New.Tower.hitWeight`, `New.Tower.hitWeight_prime_pow`,
  `New.Tower.crossWeight_prime_pow`, `New.Tower.avgOver_hit_eq_hitWeight`,
  `New.Tower.avgOver_hitIndicator_eq_hitWeight`, `New.Tower.avgOver_cross_eq_crossWeight`:
  prime-power evaluations and unramified `p`-adic means matching `New.Analytic.Defs`.
* `New.Tower.sum_hitWeight_mul_posPart`, `New.Tower.sum_crossWeight_mul_posPart`:
  truncated Riesz sums expressed through `New.Tower.Rhit` and `New.Tower.Roff`.
* `New.Tower.key_identity_tower`, `New.Tower.key_identity_tower_of_sum`,
  `New.Tower.key_identity_g1`: the general key identity for the tower and its `F = ℚ` specialization.

## Relation to the literature

Replaces the group-based partner counting and rational prime-sum algebra of
`New.Reduction.PrimeSums` with `CommGroup`-free A-torsor fibre combinatorics and `p`-adic means
over `New.avgOver`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open Finset NumberField

/-! ## Section 1: `CommGroup`-free fibre combinatorics -/

/-- Abstract `CommGroup`-free fibre structure for the infinite places `Φ` of `E` over the base
embeddings `BaseM = Hom(M'', ℂ)` of a CM subfield `M''`.

No group structure on `Φ` is assumed: the only fibre-size hypothesis is `card_fiber_eq` (which
holds whenever every fibre is a torsor for the cyclotomic Galois group `A = Gal(N/M'')`). -/
structure PlaceFibres (Φ BaseM : Type*) [Fintype Φ] [DecidableEq Φ]
    [Fintype BaseM] [DecidableEq BaseM] where
  /-- Restriction of a place of `E` to a base embedding of `M''`. -/
  res : Φ → BaseM
  /-- Complex conjugation on `BaseM`. -/
  conjM : BaseM → BaseM
  /-- Complex conjugation is an involution on `BaseM`. -/
  conjM_involutive : Function.Involutive conjM
  /-- Distinguished base embedding `ν₀'' : M'' ↪ ℂ`. -/
  ν₀ : BaseM
  /-- `M''` is CM: `conjM ν₀ ≠ ν₀`. -/
  conjM_ν₀_ne : conjM ν₀ ≠ ν₀
  /-- Sparse subset of `b`-places, contained in the conjugate fibre `res⁻¹({conjM ν₀})`. -/
  bPlaces : Finset Φ
  /-- Every `b`-place restricts to `conjM ν₀`. -/
  res_of_mem_bPlaces : ∀ ν ∈ bPlaces, res ν = conjM ν₀
  /-- All fibres of `res` have the same cardinality as the `a`-fibre `res⁻¹({ν₀})`. -/
  card_fiber_eq : ∀ m : BaseM, (univ.filter fun ν : Φ ↦ res ν = m).card =
    (univ.filter fun ν : Φ ↦ res ν = ν₀).card

namespace PlaceFibres

variable {Φ BaseM : Type*} [Fintype Φ] [DecidableEq Φ] [Fintype BaseM] [DecidableEq BaseM]
  (S : PlaceFibres Φ BaseM)

/-- The `a`-places: places restricting to `ν₀`. -/
def aPlaces : Finset Φ := univ.filter fun ν ↦ S.res ν = S.ν₀

/-- The `c`-places: places restricting to `conjM ν₀`. -/
def cPlaces : Finset Φ := univ.filter fun ν ↦ S.res ν = S.conjM S.ν₀

@[simp]
lemma mem_aPlaces {ν : Φ} : ν ∈ S.aPlaces ↔ S.res ν = S.ν₀ := by
  simp [aPlaces]

@[simp]
lemma mem_cPlaces {ν : Φ} : ν ∈ S.cPlaces ↔ S.res ν = S.conjM S.ν₀ := by
  simp [cPlaces]

lemma bPlaces_subset_cPlaces : S.bPlaces ⊆ S.cPlaces := fun ν hν ↦
  S.mem_cPlaces.2 (S.res_of_mem_bPlaces ν hν)

lemma aPlaces_disjoint_bPlaces : Disjoint S.aPlaces S.bPlaces := by
  rw [Finset.disjoint_left]
  intro ν hνa hνb
  exact S.conjM_ν₀_ne ((S.res_of_mem_bPlaces ν hνb).symm.trans (S.mem_aPlaces.1 hνa))

/-- **Total place count**: `f = #Φ_a · #BaseM` (replaces `f = #aPlaces · φ(q₀)` by
`f = #Φ_a · [M'' : ℚ]`). -/
lemma card_eq_card_aPlaces_mul :
    Fintype.card Φ = S.aPlaces.card * Fintype.card BaseM := by
  have hfib : (univ : Finset Φ).card =
      ∑ m : BaseM, (univ.filter fun ν : Φ ↦ S.res ν = m).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := S.res)
      (s := (univ : Finset Φ)) (t := (univ : Finset BaseM)) (fun _ _ ↦ mem_univ _))
  rw [← Finset.card_univ, hfib]
  calc ∑ m : BaseM, (univ.filter fun ν : Φ ↦ S.res ν = m).card
      = ∑ _m : BaseM, S.aPlaces.card := Finset.sum_congr rfl fun m _ ↦ S.card_fiber_eq m
    _ = Fintype.card BaseM * S.aPlaces.card := by simp
    _ = S.aPlaces.card * Fintype.card BaseM := Nat.mul_comm _ _

/-- **Per-`ι` partner hit count**: for any partner permutation
`partner : Equiv.Perm Φ` covering `conjM ∘ F` on `BaseM`,
`#{ν ∈ aPlaces | partner ν ∈ bPlaces} = if F ν₀ = ν₀ then #bPlaces else 0`. -/
lemma card_filter_partner_mem_bPlaces (partner : Equiv.Perm Φ) (F : Equiv.Perm BaseM)
    (h_compat : ∀ ν : Φ, S.res (partner ν) = S.conjM (F (S.res ν))) :
    (S.aPlaces.filter fun ν ↦ partner ν ∈ S.bPlaces).card =
      if F S.ν₀ = S.ν₀ then S.bPlaces.card else 0 := by
  split_ifs with hF
  · refine Finset.card_bij (fun ν _ ↦ partner ν)
      (fun ν hν ↦ (mem_filter.1 hν).2)
      (fun _ _ _ _ h ↦ partner.injective h) ?_
    intro ω hω
    refine ⟨partner.symm ω, mem_filter.2 ⟨S.mem_aPlaces.2 ?_, by simpa using hω⟩, by simp⟩
    have h1 : S.conjM (F (S.res (partner.symm ω))) = S.conjM S.ν₀ := by
      rw [← h_compat (partner.symm ω), Equiv.apply_symm_apply, S.res_of_mem_bPlaces ω hω]
    exact F.injective ((S.conjM_involutive.injective h1).trans hF.symm)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ν hν hmem
    have h1 : S.conjM (F S.ν₀) = S.conjM S.ν₀ := by
      calc S.conjM (F S.ν₀)
          = S.conjM (F (S.res ν)) := by rw [S.mem_aPlaces.1 hν]
        _ = S.res (partner ν) := (h_compat ν).symm
        _ = S.conjM S.ν₀ := S.res_of_mem_bPlaces (partner ν) hmem
    exact hF (S.conjM_involutive.injective h1)

/-- **Per-`ι` partner hit count with shared crossing predicate**. -/
lemma card_filter_crossing_partner_mem_bPlaces (partner : Equiv.Perm Φ) (F : Equiv.Perm BaseM)
    (h_compat : ∀ ν : Φ, S.res (partner ν) = S.conjM (F (S.res ν)))
    (crossing : Prop) [Decidable crossing] :
    (S.aPlaces.filter fun ν ↦ crossing ∧ partner ν ∈ S.bPlaces).card =
      if F S.ν₀ = S.ν₀ ∧ crossing then S.bPlaces.card else 0 := by
  by_cases hc : crossing
  · simp only [hc, true_and, and_true]
    exact S.card_filter_partner_mem_bPlaces partner F h_compat
  · simp [hc]

/-- When `F ν₀ = ν₀`, `partner` maps `aPlaces` bijectively onto `cPlaces`. -/
lemma partner_maps_aPlaces_to_cPlaces (partner : Equiv.Perm Φ) (F : Equiv.Perm BaseM)
    (h_compat : ∀ ν : Φ, S.res (partner ν) = S.conjM (F (S.res ν)))
    (hF : F S.ν₀ = S.ν₀) (ν : Φ) :
    ν ∈ S.aPlaces ↔ partner ν ∈ S.cPlaces := by
  rw [S.mem_aPlaces, S.mem_cPlaces, h_compat]
  constructor
  · intro h
    rw [h, hF]
  · intro h
    exact F.injective ((S.conjM_involutive.injective h).trans hF.symm)

/-- **Case (ii) invariance on `aPlaces`**: when `F ν₀ = conjM ν₀`,
`partner` preserves `aPlaces`. -/
lemma partner_maps_aPlaces_to_aPlaces (partner : Equiv.Perm Φ) (F : Equiv.Perm BaseM)
    (h_compat : ∀ ν : Φ, S.res (partner ν) = S.conjM (F (S.res ν)))
    (hF : F S.ν₀ = S.conjM S.ν₀) (ν : Φ) :
    ν ∈ S.aPlaces ↔ partner ν ∈ S.aPlaces := by
  simp only [S.mem_aPlaces, h_compat]
  constructor
  · intro h
    rw [h, hF, S.conjM_involutive]
  · intro h
    have h1 : F (S.res ν) = S.conjM S.ν₀ := by
      have := congrArg S.conjM h
      rwa [S.conjM_involutive] at this
    exact F.injective (h1.trans hF.symm)

/-- **Case (ii) invariance on `cPlaces`**: when `F (conjM ν₀) = ν₀` (equivalently `F ν₀ = conjM ν₀`
when `conjM` commutes with `F`), `partner` preserves `cPlaces`. -/
lemma partner_maps_cPlaces_to_cPlaces (partner : Equiv.Perm Φ) (F : Equiv.Perm BaseM)
    (h_compat : ∀ ν : Φ, S.res (partner ν) = S.conjM (F (S.res ν)))
    (hF : F (S.conjM S.ν₀) = S.ν₀) (ν : Φ) :
    ν ∈ S.cPlaces ↔ partner ν ∈ S.cPlaces := by
  simp only [S.mem_cPlaces, h_compat]
  constructor
  · intro h
    rw [h, hF]
  · intro h
    exact F.injective ((S.conjM_involutive.injective h).trans hF.symm)

/-- **Pointwise fixed-`ι` weight-shift decomposition**:
at a fixed `(n, ι)` with partner permutation `partner` covering `conjM ∘ F` and shared crossing
predicate `crossing`, the `a`-place sum splits into the off-`a`-place baseline plus the `b`-place
hit shift. -/
lemma sum_aPlaces_posPart_eq (partner : Equiv.Perm Φ) (F : Equiv.Perm BaseM)
    (h_compat : ∀ ν : Φ, S.res (partner ν) = S.conjM (F (S.res ν)))
    (crossing : Prop) [Decidable crossing] (A x x₁ n : ℝ) :
    ∑ ν ∈ S.aPlaces,
        (if crossing then max (A / n - if partner ν ∈ S.bPlaces then A / x else A / x₁) 0 else 0) =
      (if crossing then (S.aPlaces.card : ℝ) * max (A / n - A / x₁) 0 else 0) +
      (if F S.ν₀ = S.ν₀ ∧ crossing then
        (S.bPlaces.card : ℝ) * (max (A / n - A / x) 0 - max (A / n - A / x₁) 0) else 0) := by
  by_cases hc : crossing
  · simp only [hc, ↓reduceIte, and_true]
    have hsplit : ∀ ν : Φ,
        max (A / n - if partner ν ∈ S.bPlaces then A / x else A / x₁) 0 =
          max (A / n - A / x₁) 0 +
          if partner ν ∈ S.bPlaces then
            (max (A / n - A / x) 0 - max (A / n - A / x₁) 0) else 0 := by
      intro ν
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [S.card_filter_partner_mem_bPlaces partner F h_compat]
    split_ifs <;> simp
  · simp [hc]

/-- **Archimedean log-weight sum** (`PrimeSums.lean:156` analogue): for weights equal to `A / x`
on `bPlaces` and `A / x₁` off `bPlaces`,
`∑ ν : Φ, log (weight ν) = f * (log A - log x₁) - #bPlaces * (log x - log x₁)`. -/
lemma sum_log_weight {A x x₁ : ℝ} (hA : 0 < A) (hx : 0 < x) (hx₁ : 0 < x₁) :
    ∑ ν : Φ, Real.log (if ν ∈ S.bPlaces then A / x else A / x₁) =
      (Fintype.card Φ : ℝ) * (Real.log A - Real.log x₁) -
        (S.bPlaces.card : ℝ) * (Real.log x - Real.log x₁) := by
  have hterm : ∀ ν : Φ,
      Real.log (if ν ∈ S.bPlaces then A / x else A / x₁) =
        (Real.log A - Real.log x₁) - if ν ∈ S.bPlaces then Real.log x - Real.log x₁ else 0 := by
    intro ν
    split_ifs
    · rw [Real.log_div hA.ne' hx.ne']
      ring
    · rw [Real.log_div hA.ne' hx₁.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Main prime-sum algebraic identity** (`PrimeSums.lean:168` analogue with `[M'' : ℚ]` in place
of `φ(q₀)`). -/
lemma card_aPlaces_mul_mainPrimeSum {A x x₁ c_off : ℝ} (hA : 0 < A) (hx : 0 < x) (hx₁ : 0 < x₁)
    (ha : 0 < S.aPlaces.card) (hM : 0 < Fintype.card BaseM) :
    (S.aPlaces.card : ℝ) * (A * (Real.log A -
        (∑ ν : Φ, Real.log (if ν ∈ S.bPlaces then A / x else A / x₁)) / (Fintype.card Φ : ℝ) +
        c_off)) =
      A * ((S.aPlaces.card : ℝ) * (Real.log x₁ + c_off) +
        (S.bPlaces.card : ℝ) * ((Real.log x - Real.log x₁) / (Fintype.card BaseM : ℝ))) := by
  rw [S.sum_log_weight hA hx hx₁, S.card_eq_card_aPlaces_mul, Nat.cast_mul]
  have ha_ne : (S.aPlaces.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hM_ne : (Fintype.card BaseM : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  field_simp [ha_ne, hM_ne]
  ring

end PlaceFibres

/-! ## Section 2: `placeOfEmb` fibre cardinality and `avgOver` over primes (H1 Lemma 1.2(b)) -/

section PlaceOfEmbCard

open IntermediateField

/-- Helper: `(Ideal.span {(p : ℤ)}).primesOver (𝓞 K)` is finite for any number field `K` and
prime `p`. -/
lemma finite_primesOver_span_prime (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).Finite := by
  refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K)
    (Ideal.absNorm (Ideal.span {(p : 𝓞 K)}))).subset ?_
  rintro Q ⟨_, hQlo⟩
  have hp_mem : (p : 𝓞 K) ∈ Q := by
    have h1 : (p : ℤ) ∈ Ideal.under ℤ Q := by
      rw [← hQlo.over]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ Q at h1
    simpa using h1
  have hle : Ideal.span {(p : 𝓞 K)} ≤ Q := (Ideal.span_singleton_le_iff_mem Q).2 hp_mem
  have hdvd : Ideal.absNorm Q ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    map_dvd Ideal.absNorm (Ideal.dvd_iff_le.2 hle)
  have hne : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hp.ne_zero
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd

/-- Helper: for any `p : ℕ` with `p.Prime`, `Ideal.span {(p : ℤ)}` is maximal. -/
lemma isMaximal_span_prime_int {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible

/-- Helper: for any embedding `j : K →ₐ[ℚ] PadicAlgCl p`, `(placeOfEmb j.toRingHom).asIdeal` lies
in `(Ideal.span {(p : ℤ)}).primesOver (𝓞 K)`. -/
lemma placeOfEmb_mem_primesOver {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (j : K →ₐ[ℚ] PadicAlgCl p) :
    (New.placeOfEmb j.toRingHom).asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  refine ⟨(New.placeOfEmb j.toRingHom).isPrime, ⟨?_⟩⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := isMaximal_span_prime_int hp.out
  have hle : Ideal.span {(p : ℤ)} ≤ Ideal.under ℤ (New.placeOfEmb j.toRingHom).asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
    simp
  have hne : Ideal.under ℤ (New.placeOfEmb j.toRingHom).asIdeal ≠ ⊤ :=
    (Ideal.IsPrime.under ℤ (New.placeOfEmb j.toRingHom).asIdeal).ne_top
  exact hmax.eq_of_le hne hle

/-- Helper: precomposing `j : L →ₐ[ℚ] PadicAlgCl p` with `σ : Gal(L/ℚ)` pulls back
`(placeOfEmb j).asIdeal` along `galRestrict ℤ ℚ L (𝓞 L) σ`. -/
lemma placeOfEmb_comp_gal_eq_comap {L : Type*} [Field L] [NumberField L]
    (p : ℕ) [Fact p.Prime] (j : L →ₐ[ℚ] PadicAlgCl p) (σ : L ≃ₐ[ℚ] L) :
    (New.placeOfEmb (j.comp σ.toAlgHom).toRingHom).asIdeal =
      Ideal.comap (galRestrict ℤ ℚ L (𝓞 L) σ) (New.placeOfEmb j.toRingHom).asIdeal := by
  ext x
  rw [Ideal.mem_comap, New.mem_placeOfEmb, New.mem_placeOfEmb]
  change ‖j (σ (x : L))‖ < 1 ↔ ‖j ((galRestrict ℤ ℚ L (𝓞 L) σ x : 𝓞 L) : L)‖ < 1
  have hcoe : ((galRestrict ℤ ℚ L (𝓞 L) σ x : 𝓞 L) : L) = σ (x : L) :=
    algebraMap_galRestrict_apply ℤ σ x
  rw [hcoe]

/-- **Galois case of H1 Lemma 1.2(b)**: for a Galois number field `L / ℚ`, prime `p`, and
`P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)`, exactly `e(P/ℤ) * f(P/ℤ)` embeddings
`L →ₐ[ℚ] PadicAlgCl p` induce `P`. -/
lemma card_algHom_placeOfEmb_eq_of_isGalois
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : ℕ) [hp : Fact p.Prime] [Fintype (L →ₐ[ℚ] PadicAlgCl p)]
    {P : Ideal (𝓞 L)} (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) :
    (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
      (New.placeOfEmb j.toRingHom).asIdeal = P).card =
      P.ramificationIdx ℤ * P.inertiaDeg ℤ := by
  classical
  have : (Ideal.span {(p : ℤ)}).IsPrime := (isMaximal_span_prime_int hp.out).isPrime
  have hfin_over := finite_primesOver_span_prime L hp.out
  let _ : Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) := hfin_over.fintype
  -- Every two primes `Q₁, Q₂` above `(p)` have equal `placeOfEmb`-fibre cardinalities.
  have hfib_eq : ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
      (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
        (New.placeOfEmb j.toRingHom).asIdeal = Q.1).card =
      (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
        (New.placeOfEmb j.toRingHom).asIdeal = P).card := by
    intro Q
    obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq ℤ ℚ L (𝓞 L) hP Q.2
    refine Finset.card_bij (fun j _ ↦ j.comp σ.symm.toAlgHom) ?_ ?_ ?_
    · intro j hj
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, ?_⟩
      have hcomp := placeOfEmb_comp_gal_eq_comap p (j.comp σ.symm.toAlgHom) σ
      have hcancel : (j.comp σ.symm.toAlgHom).comp σ.toAlgHom = j := by
        ext x; simp
      rw [hcancel, hj.2] at hcomp
      have hcomap_inj : Function.Injective (Ideal.comap (galRestrict ℤ ℚ L (𝓞 L) σ)) := by
        intro I₁ I₂ hI
        ext y
        have hy := SetLike.ext_iff.1 hI ((galRestrict ℤ ℚ L (𝓞 L) σ).symm y)
        simpa [Ideal.mem_comap] using hy
      exact hcomap_inj (hcomp.symm.trans hσ.symm)
    · intro j₁ _ j₂ _ hEq
      ext x
      have hx := AlgHom.congr_fun hEq (σ x)
      simpa using hx
    · intro j hj
      rw [mem_filter] at hj
      refine ⟨j.comp σ.toAlgHom, mem_filter.2 ⟨mem_univ _, ?_⟩, by ext x; simp⟩
      rw [placeOfEmb_comp_gal_eq_comap, hj.2, hσ]
  -- Every prime `Q` above `(p)` has the same `e` and `f` as `P`.
  have hef_eq : ∀ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
      Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ = P.ramificationIdx ℤ * P.inertiaDeg ℤ := by
    intro Q
    have : P.IsPrime := hP.1
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
    have : Q.1.IsPrime := Q.2.1
    have : Q.1.LiesOver (Ideal.span {(p : ℤ)}) := Q.2.2
    rw [Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) Q.1 P Gal(L/ℚ),
      Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) Q.1 P Gal(L/ℚ)]
  -- Sum fibre cardinalities over all primes above `(p)`.
  have hsum_emb :
      Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) *
        (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
          (New.placeOfEmb j.toRingHom).asIdeal = P).card =
      Module.finrank ℚ L := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun j : L →ₐ[ℚ] PadicAlgCl p ↦
        (⟨(New.placeOfEmb j.toRingHom).asIdeal, placeOfEmb_mem_primesOver p j⟩ :
          (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)))
      (s := (univ : Finset (L →ₐ[ℚ] PadicAlgCl p)))
      (t := (univ : Finset ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 L))))
      (fun _ _ ↦ mem_univ _)
    have hcard_L : (univ : Finset (L →ₐ[ℚ] PadicAlgCl p)).card = Module.finrank ℚ L := by
      rw [Finset.card_univ]
      convert AlgHom.card ℚ L (PadicAlgCl p)
    rw [hcard_L] at hpart
    rw [hpart]
    calc Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) *
          (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
            (New.placeOfEmb j.toRingHom).asIdeal = P).card
        = ∑ _Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
            (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
              (New.placeOfEmb j.toRingHom).asIdeal = P).card := by simp
      _ = ∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
            (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
              (⟨(New.placeOfEmb j.toRingHom).asIdeal, placeOfEmb_mem_primesOver p j⟩ :
                (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) = Q).card := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          rw [← hfib_eq Q]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
  -- Sum `e_Q * f_Q` over all primes above `(p)`.
  have hsum_ef :
      Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) *
        (P.ramificationIdx ℤ * P.inertiaDeg ℤ) =
      Module.finrank ℚ L := by
    calc Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) *
          (P.ramificationIdx ℤ * P.inertiaDeg ℤ)
        = ∑ _Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
            (P.ramificationIdx ℤ * P.inertiaDeg ℤ) := by simp
      _ = ∑ Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L),
            Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ :=
          Finset.sum_congr rfl fun Q _ ↦ (hef_eq Q).symm
      _ = Module.finrank ℤ (𝓞 L) :=
          Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 L)
      _ = Module.finrank ℚ L := NumberField.RingOfIntegers.rank L
  have hpos : 0 < Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)) :=
    Fintype.card_pos_iff.2 ⟨⟨P, hP⟩⟩
  exact Nat.eq_of_mul_eq_mul_left hpos (hsum_emb.trans hsum_ef.symm)

/-- **H1 Lemma 1.2(b) (general, non-Galois number fields)**: for ANY number field `K`, rational
prime `p`, and prime `P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)`, the number of `ℚ`-embeddings
`K →ₐ[ℚ] PadicAlgCl p` inducing `P` is `P.ramificationIdx ℤ * P.inertiaDeg ℤ`. -/
lemma card_algHom_placeOfEmb_eq
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] [Fintype (K →ₐ[ℚ] PadicAlgCl p)]
    {P : Ideal (𝓞 K)} (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    (Finset.univ.filter fun j : K →ₐ[ℚ] PadicAlgCl p ↦
      (New.placeOfEmb j.toRingHom).asIdeal = P).card =
      P.ramificationIdx ℤ * P.inertiaDeg ℤ := by
  classical
  -- Pass to the normal closure `L` of `K` inside `AlgebraicClosure ℚ`.
  let L : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have hfinL : FiniteDimensional ℚ L := inferInstance
  have hnormL : Normal ℚ L := inferInstance
  let _ : NumberField L := { to_finiteDimensional := hfinL }
  let _ : IsGalois ℚ L := { to_isSeparable := inferInstance, to_normal := hnormL }
  let e : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ekL : K →ₐ[ℚ] L :=
    e.codRestrict L.toSubalgebra fun x ↦
      show e x ∈ ⨆ f : K →ₐ[ℚ] AlgebraicClosure ℚ, f.fieldRange from
        le_iSup (fun f : K →ₐ[ℚ] AlgebraicClosure ℚ ↦ f.fieldRange) e ⟨x, rfl⟩
  let _ : Algebra K L := ekL.toRingHom.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' ekL.comp_algebraMap.symm
  have : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  let _ : Fintype (L →ₐ[ℚ] PadicAlgCl p) := Fintype.ofFinite _
  -- Restriction along `ekL` has uniform fibre size `[L : K]`.
  have h_ext_card (j₀ : K →ₐ[ℚ] PadicAlgCl p) :
      (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦ j.comp ekL = j₀).card =
        Module.finrank K L := by
    let _ : Algebra K (PadicAlgCl p) := j₀.toRingHom.toAlgebra
    have : IsScalarTower ℚ K (PadicAlgCl p) :=
      IsScalarTower.of_algebraMap_eq' j₀.comp_algebraMap.symm
    let eqv : {j : L →ₐ[ℚ] PadicAlgCl p // j.comp ekL = j₀} ≃ (L →ₐ[K] PadicAlgCl p) :=
      { toFun := fun ⟨j, hj⟩ ↦
          { toRingHom := j.toRingHom
            commutes' := fun x ↦ AlgHom.congr_fun hj x }
        invFun := fun f ↦ ⟨f.restrictScalars ℚ, AlgHom.ext fun x ↦ f.commutes x⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
        right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
    calc (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦ j.comp ekL = j₀).card
        = Fintype.card {j : L →ₐ[ℚ] PadicAlgCl p // j.comp ekL = j₀} :=
          (Fintype.card_subtype _).symm
      _ = Nat.card {j : L →ₐ[ℚ] PadicAlgCl p // j.comp ekL = j₀} :=
          Nat.card_eq_fintype_card.symm
      _ = Nat.card (L →ₐ[K] PadicAlgCl p) := Nat.card_congr eqv
      _ = Module.finrank K L := by rw [Nat.card_eq_fintype_card, AlgHom.card]
  -- `placeOfEmb (j.comp ekL)` is the contraction `Ideal.under (𝓞 K)` of `placeOfEmb j`.
  have h_under (j : L →ₐ[ℚ] PadicAlgCl p) :
      (New.placeOfEmb (j.comp ekL).toRingHom).asIdeal =
        Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal := by
    ext x
    rw [Ideal.mem_under, New.mem_placeOfEmb, New.mem_placeOfEmb]
    rfl
  -- Count embeddings `j : L →ₐ[ℚ] PadicAlgCl p` whose induced prime contracts to `P` in two ways.
  have h_lhs :
      (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
        Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal = P).card =
      Module.finrank K L *
        (Finset.univ.filter fun j₀ : K →ₐ[ℚ] PadicAlgCl p ↦
          (New.placeOfEmb j₀.toRingHom).asIdeal = P).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun j : L →ₐ[ℚ] PadicAlgCl p ↦ j.comp ekL)
      (s := Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
        Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal = P)
      (t := Finset.univ.filter fun j₀ : K →ₐ[ℚ] PadicAlgCl p ↦
        (New.placeOfEmb j₀.toRingHom).asIdeal = P)
      (fun j hj ↦ mem_filter.2 ⟨mem_univ _, by rw [h_under j]; exact (mem_filter.1 hj).2⟩)
    rw [hpart]
    calc ∑ j₀ ∈ Finset.univ.filter (fun j₀ : K →ₐ[ℚ] PadicAlgCl p ↦
            (New.placeOfEmb j₀.toRingHom).asIdeal = P),
            ((Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
              Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal = P).filter
              fun j ↦ j.comp ekL = j₀).card
        = ∑ j₀ ∈ Finset.univ.filter (fun j₀ : K →ₐ[ℚ] PadicAlgCl p ↦
            (New.placeOfEmb j₀.toRingHom).asIdeal = P),
            Module.finrank K L := by
          refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
          rw [← h_ext_card j₀]
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h ↦ h.2
          · intro hcomp
            refine ⟨?_, hcomp⟩
            rw [← h_under j, hcomp]
            exact (mem_filter.1 hj₀).2
      _ = (Finset.univ.filter fun j₀ : K →ₐ[ℚ] PadicAlgCl p ↦
            (New.placeOfEmb j₀.toRingHom).asIdeal = P).card * Module.finrank K L := by simp
      _ = Module.finrank K L *
            (Finset.univ.filter fun j₀ : K →ₐ[ℚ] PadicAlgCl p ↦
              (New.placeOfEmb j₀.toRingHom).asIdeal = P).card := Nat.mul_comm _ _
  -- Group the same set of `L`-embeddings by their induced prime `Q ∈ P.primesOver (𝓞 L)`.
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hfin_P : (P.primesOver (𝓞 L)).Finite := by
    refine (finite_primesOver_span_prime L hp.out).subset ?_
    rintro Q ⟨hQp, hQlo⟩
    have : Q.IsPrime := hQp
    have : Q.LiesOver P := hQlo
    exact ⟨hQp, Ideal.LiesOver.trans Q P (Ideal.span {(p : ℤ)})⟩
  let _ : Fintype ↑(P.primesOver (𝓞 L)) := hfin_P.fintype
  have h_rhs :
      (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
        Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal = P).card =
      Module.finrank K L * (P.ramificationIdx ℤ * P.inertiaDeg ℤ) := by
    have hmem_P (j : L →ₐ[ℚ] PadicAlgCl p)
        (hj : Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal = P) :
        (New.placeOfEmb j.toRingHom).asIdeal ∈ P.primesOver (𝓞 L) :=
      ⟨(New.placeOfEmb j.toRingHom).isPrime, ⟨hj.symm⟩⟩
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun j : L →ₐ[ℚ] PadicAlgCl p ↦ (New.placeOfEmb j.toRingHom).asIdeal)
      (s := Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
        Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal = P)
      (t := hfin_P.toFinset)
      (fun j hj ↦ hfin_P.mem_toFinset.2 (hmem_P j (mem_filter.1 hj).2))
    rw [hpart]
    calc ∑ Q ∈ hfin_P.toFinset,
            ((Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
              Ideal.under (𝓞 K) (New.placeOfEmb j.toRingHom).asIdeal = P).filter
              fun j ↦ (New.placeOfEmb j.toRingHom).asIdeal = Q).card
        = ∑ Q ∈ hfin_P.toFinset,
            (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
              (New.placeOfEmb j.toRingHom).asIdeal = Q).card := by
          refine Finset.sum_congr rfl fun Q hQ ↦ ?_
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h ↦ h.2
          · intro hEq
            refine ⟨?_, hEq⟩
            rw [hEq]
            exact (hfin_P.mem_toFinset.1 hQ).2.over.symm
      _ = ∑ Q : P.primesOver (𝓞 L),
            (Finset.univ.filter fun j : L →ₐ[ℚ] PadicAlgCl p ↦
              (New.placeOfEmb j.toRingHom).asIdeal = Q.1).card :=
          Finset.sum_subtype hfin_P.toFinset (fun _ ↦ hfin_P.mem_toFinset) _
      _ = ∑ Q : P.primesOver (𝓞 L),
            Q.1.ramificationIdx ℤ * Q.1.inertiaDeg ℤ := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have : Q.1.IsPrime := Q.2.1
          have : Q.1.LiesOver P := Q.2.2
          have hQp : Q.1 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) :=
            ⟨Q.2.1, Ideal.LiesOver.trans Q.1 P (Ideal.span {(p : ℤ)})⟩
          exact card_algHom_placeOfEmb_eq_of_isGalois L p hQp
      _ = ∑ Q : P.primesOver (𝓞 L),
            (P.ramificationIdx ℤ * Q.1.ramificationIdx (𝓞 K)) *
              (P.inertiaDeg ℤ * Q.1.inertiaDeg (𝓞 K)) := by
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have : Q.1.LiesOver P := Q.2.2
          rw [Ideal.ramificationIdx_tower P Q.1, Ideal.inertiaDeg_tower P Q.1]
      _ = (P.ramificationIdx ℤ * P.inertiaDeg ℤ) *
            ∑ Q : P.primesOver (𝓞 L), Q.1.ramificationIdx (𝓞 K) * Q.1.inertiaDeg (𝓞 K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          ring
      _ = (P.ramificationIdx ℤ * P.inertiaDeg ℤ) * Module.finrank (𝓞 K) (𝓞 L) := by
          rw [Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L)]
      _ = Module.finrank K L * (P.ramificationIdx ℤ * P.inertiaDeg ℤ) := by
          rw [← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h_lhs.symm.trans h_rhs)

/-- **Exact `avgOver` formula for `placeOfEmb`-dependent functions** (H1 Lemma 1.2(b)):
for any finite-dimensional subfield `k ⊆ ℂ` (equipped with `[NumberField k]`), prime `p`, and
function `g : Ideal (𝓞 k) → ℝ`,
`avgOver k (g ∘ placeOfEmb) = [k : ℚ]⁻¹ * ∑_{P ∣ p} (e_P · f_P) · g(P)`. -/
lemma avgOver_placeOfEmb_eq_sum_primesOver
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (p : ℕ) [hp : Fact p.Prime]
    (g : Ideal (𝓞 k) → ℝ)
    [Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 k))] :
    New.avgOver k (fun j : k →ₐ[ℚ] PadicAlgCl p ↦ g (New.placeOfEmb j.toRingHom).asIdeal) =
      (Module.finrank ℚ k : ℝ)⁻¹ *
        ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 k),
          ((P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ : ℕ) : ℝ) * g P.1 := by
  classical
  let _ : Fintype (k →ₐ[ℚ] PadicAlgCl p) := Fintype.ofFinite _
  rw [New.avgOver_eq_sum]
  have hcard : Fintype.card (k →ₐ[ℚ] PadicAlgCl p) = Module.finrank ℚ k := by
    convert AlgHom.card ℚ k (PadicAlgCl p)
  rw [hcard]
  congr 1
  have hpart := Finset.sum_fiberwise_of_maps_to
    (g := fun j : k →ₐ[ℚ] PadicAlgCl p ↦
      (⟨(New.placeOfEmb j.toRingHom).asIdeal, placeOfEmb_mem_primesOver p j⟩ :
        (Ideal.span {(p : ℤ)}).primesOver (𝓞 k)))
    (s := (univ : Finset (k →ₐ[ℚ] PadicAlgCl p)))
    (t := (univ : Finset ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 k))))
    (f := fun j : k →ₐ[ℚ] PadicAlgCl p ↦ g (New.placeOfEmb j.toRingHom).asIdeal)
    (fun _ _ ↦ mem_univ _)
  rw [← hpart]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hconst :
      ∑ j ∈ Finset.univ.filter (fun j : k →ₐ[ℚ] PadicAlgCl p ↦
          (⟨(New.placeOfEmb j.toRingHom).asIdeal, placeOfEmb_mem_primesOver p j⟩ :
            (Ideal.span {(p : ℤ)}).primesOver (𝓞 k)) = P),
          g (New.placeOfEmb j.toRingHom).asIdeal =
      ∑ j ∈ Finset.univ.filter (fun j : k →ₐ[ℚ] PadicAlgCl p ↦
          (New.placeOfEmb j.toRingHom).asIdeal = P.1),
          g P.1 := by
    refine Finset.sum_congr ?_ fun j hj ↦ ?_
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
    · rw [← (Finset.mem_filter.1 hj).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_algHom_placeOfEmb_eq k p P.2]

/-- **Unramified specialization of `avgOver_placeOfEmb_eq_sum_primesOver`**: when `p` is unramified
in `k` (`e(P/ℤ) = 1` for all `P ∣ p`), the weights are simply `f(P/ℤ) / [k : ℚ]`. -/
lemma avgOver_placeOfEmb_unramified
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (p : ℕ) [Fact p.Prime]
    (hunr : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 k), P.ramificationIdx ℤ = 1)
    (g : Ideal (𝓞 k) → ℝ)
    [Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 k))] :
    New.avgOver k (fun j : k →ₐ[ℚ] PadicAlgCl p ↦ g (New.placeOfEmb j.toRingHom).asIdeal) =
      (Module.finrank ℚ k : ℝ)⁻¹ *
        ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 k),
          (P.1.inertiaDeg ℤ : ℝ) * g P.1 := by
  rw [avgOver_placeOfEmb_eq_sum_primesOver]
  congr 1
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [hunr P.1 P.2, one_mul]

end PlaceOfEmbCard

/-! ## Section 3: `hitWeight`, prime-power evaluations, and unramified means -/

section PrimeWeights

/-- Every maximal ideal `P` of `𝓞 K` lies over `(p)` for some rational prime `p`. -/
private lemma exists_prime_liesOver_of_isMaximal (K : Type) [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : P.IsMaximal) :
    ∃ p : ℕ, p.Prime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hPne : P ≠ ⊥ := isMaximal_ne_bot K hP
  have hP_under_prime : (Ideal.under ℤ P).IsPrime := Ideal.IsPrime.under ℤ P
  have hP_under_ne : Ideal.under ℤ P ≠ ⊥ := by
    intro hbot
    have hnorm_ne : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.2 hPne
    have hmem : (Ideal.absNorm P : 𝓞 K) ∈ P := Ideal.absNorm_mem P
    have hmem_int : (Ideal.absNorm P : ℤ) ∈ Ideal.under ℤ P := by
      change algebraMap ℤ (𝓞 K) (Ideal.absNorm P : ℤ) ∈ P
      simpa using hmem
    rw [hbot, Ideal.mem_bot] at hmem_int
    exact hnorm_ne (Int.natCast_eq_zero.1 hmem_int)
  obtain ⟨p_int, hp_span⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ P)
  change Ideal.under ℤ P = Ideal.span {p_int} at hp_span
  have hp_int_prime : Prime p_int := by
    have hne : p_int ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_zero] at hp_span
      exact hP_under_ne hp_span
    have hsp_prime : (Ideal.span {p_int}).IsPrime := hp_span ▸ hP_under_prime
    exact (Ideal.span_singleton_prime hne).1 hsp_prime
  refine ⟨p_int.natAbs, Int.prime_iff_natAbs_prime.1 hp_int_prime, ⟨?_⟩⟩
  rw [hp_span]
  exact (Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs p_int)).symm

/-- Normalized hit weight `w_hit(n) = (1/[M : ℚ]) * ∑_{N𝔞 = n} Λ_M(𝔞) (1 - η_δ(N_{M/F} 𝔞))`. -/
noncomputable def hitWeight (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) (n : ℕ) : ℝ :=
  (Module.finrank ℚ M : ℝ)⁻¹ *
    ∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
      idealVonMangoldt M I * (1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ))

/-- Prime-power evaluation of any `idealVonMangoldt`-weighted ideal sum at `n = p ^ e` (`e ≥ 1`). -/
lemma sum_idealVonMangoldt_mul_prime_pow (K : Type) [Field K] [NumberField K]
    (g : Ideal (𝓞 K) → ℝ) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    [Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))] :
    ∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e),
        idealVonMangoldt K I * g I =
      ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        if P.1.inertiaDeg ℤ ∣ e then
          (P.1.inertiaDeg ℤ : ℝ) * Real.log p * g (P.1 ^ (e / P.1.inertiaDeg ℤ))
        else 0 := by
  classical
  have hfin : {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) (p ^ e)).subset fun _ h ↦ h.2
  rw [show (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e),
        idealVonMangoldt K I * g I) =
      ∑ᶠ I ∈ {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ Ideal.absNorm I = p ^ e},
        idealVonMangoldt K I * g I from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hmax_p : (Ideal.span {(p : ℤ)}).IsMaximal := isMaximal_span_prime_int hp
  -- Restrict LHS to prime-power ideals `S`.
  set S := hfin.toFinset.filter (fun I ↦ ∃ (P : Ideal (𝓞 K)) (k : ℕ),
    P.IsMaximal ∧ 0 < k ∧ I = P ^ k)
  have hLHS : ∑ I ∈ hfin.toFinset, idealVonMangoldt K I * g I =
      ∑ I ∈ S, idealVonMangoldt K I * g I := by
    rw [Finset.sum_filter_of_ne]
    intro I _ hne
    by_contra hnot
    apply hne
    rw [show idealVonMangoldt K I = 0 by unfold idealVonMangoldt; exact dite_eq_right hnot, zero_mul]
  rw [hLHS, ← Finset.sum_filter]
  -- Bijection between `{P ∈ primesOver | f_P ∣ e}` and `S` via `P ↦ P ^ (e / f_P)`.
  refine (Finset.sum_bij
    (fun (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) _ ↦ P.1 ^ (e / P.1.inertiaDeg ℤ))
    ?_ ?_ ?_ ?_).symm
  · intro P hP
    have hdvd : P.1.inertiaDeg ℤ ∣ e := (mem_filter.1 hP).2
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    have hP_max : P.1.IsMaximal := Ideal.isMaximal_of_mem_primesOver P.2
    have hf_pos : 0 < P.1.inertiaDeg ℤ := Ideal.inertiaDeg_pos P.1 ℤ
    have hk_pos : 0 < e / P.1.inertiaDeg ℤ := Nat.div_pos (Nat.le_of_dvd he hdvd) hf_pos
    have hnorm : Ideal.absNorm (P.1 ^ (e / P.1.inertiaDeg ℤ)) = p ^ e := by
      rw [map_pow, ← Ideal.pow_inertiaDeg p P.1, ← pow_mul, Nat.mul_div_cancel' hdvd]
    exact mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨pow_ne_zero _ (isMaximal_ne_bot K hP_max), hnorm⟩,
      ⟨P.1, e / P.1.inertiaDeg ℤ, hP_max, hk_pos, rfl⟩⟩
  · intro P₁ hP₁ P₂ hP₂ hEq
    have hdvd₁ : P₁.1.inertiaDeg ℤ ∣ e := (mem_filter.1 hP₁).2
    have hdvd₂ : P₂.1.inertiaDeg ℤ ∣ e := (mem_filter.1 hP₂).2
    have : P₁.1.IsPrime := P₁.2.1
    have : P₁.1.LiesOver (Ideal.span {(p : ℤ)}) := P₁.2.2
    have : P₂.1.IsPrime := P₂.2.1
    have : P₂.1.LiesOver (Ideal.span {(p : ℤ)}) := P₂.2.2
    have hP₁_max : P₁.1.IsMaximal := Ideal.isMaximal_of_mem_primesOver P₁.2
    have hP₂_max : P₂.1.IsMaximal := Ideal.isMaximal_of_mem_primesOver P₂.2
    have hk₁ : 0 < e / P₁.1.inertiaDeg ℤ :=
      Nat.div_pos (Nat.le_of_dvd he hdvd₁) (Ideal.inertiaDeg_pos P₁.1 ℤ)
    have hk₂ : 0 < e / P₂.1.inertiaDeg ℤ :=
      Nat.div_pos (Nat.le_of_dvd he hdvd₂) (Ideal.inertiaDeg_pos P₂.1 ℤ)
    have hle : P₁.1 ≤ P₂.1 :=
      hP₂_max.isPrime.le_of_pow_le (hEq ▸ Ideal.pow_le_self hk₂.ne')
    exact Subtype.ext (hP₁_max.eq_of_le hP₂_max.ne_top hle)
  · intro I hI
    obtain ⟨hImem, P, k, hP_max, hk, rfl⟩ := mem_filter.1 hI
    have hInorm : Ideal.absNorm (P ^ k) = p ^ e := (hfin.mem_toFinset.1 hImem).2
    obtain ⟨q, hq_prime, hP_over⟩ := exists_prime_liesOver_of_isMaximal K hP_max
    have : P.LiesOver (Ideal.span {(q : ℤ)}) := hP_over
    have hqp : q = p := by
      have hpow : q ^ (P.inertiaDeg ℤ * k) = p ^ e := by
        rw [← hInorm, map_pow, ← Ideal.pow_inertiaDeg q P, ← pow_mul]
      have hq_dvd : q ∣ p ^ e := by
        rw [← hpow]
        exact dvd_pow_self q (Nat.mul_pos (Ideal.inertiaDeg_pos P ℤ) hk).ne'
      exact (Nat.prime_dvd_prime_iff_eq hq_prime hp).1 (hq_prime.dvd_of_dvd_pow hq_dvd)
    rw [hqp] at hP_over
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP_over
    have hpow : p ^ (P.inertiaDeg ℤ * k) = p ^ e := by
      rw [← hInorm, map_pow, ← Ideal.pow_inertiaDeg p P, ← pow_mul]
    have hmul : P.inertiaDeg ℤ * k = e := Nat.pow_right_injective hp.one_lt hpow
    have hdvd : P.inertiaDeg ℤ ∣ e := ⟨k, hmul.symm⟩
    have hk_eq : e / P.inertiaDeg ℤ = k := by
      rw [← hmul, Nat.mul_div_cancel_left k (Ideal.inertiaDeg_pos P ℤ)]
    exact ⟨⟨P, hP_max.isPrime, hP_over⟩, mem_filter.2 ⟨mem_univ _, hdvd⟩, by rw [hk_eq]⟩
  · intro P hP
    have hdvd : P.1.inertiaDeg ℤ ∣ e := (mem_filter.1 hP).2
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    have hP_max : P.1.IsMaximal := Ideal.isMaximal_of_mem_primesOver P.2
    have hk : 0 < e / P.1.inertiaDeg ℤ :=
      Nat.div_pos (Nat.le_of_dvd he hdvd) (Ideal.inertiaDeg_pos P.1 ℤ)
    rw [idealVonMangoldt_prime_pow K hP_max hk, ← Ideal.pow_inertiaDeg p P.1, Nat.cast_pow,
      Real.log_pow]

/-- Exact prime-power expansion of `hitWeight F M δ (p ^ e)`. -/
lemma hitWeight_prime_pow (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    [Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 M))] :
    hitWeight F M δ (p ^ e) =
      (Module.finrank ℚ M : ℝ)⁻¹ *
        ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
          if P.1.inertiaDeg ℤ ∣ e then
            (P.1.inertiaDeg ℤ : ℝ) * Real.log p *
              (1 - (quadChar δ (Ideal.relNorm (𝓞 F) (P.1 ^ (e / P.1.inertiaDeg ℤ))) : ℝ))
          else 0 := by
  unfold hitWeight
  rw [sum_idealVonMangoldt_mul_prime_pow M
    (fun I ↦ 1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) hp he]

/-- Exact prime-power expansion of `New.Tower.crossWeight F δ (p ^ e)`. -/
lemma crossWeight_prime_pow (F : Type) [Field F] [NumberField F]
    (δ : 𝓞 F) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    [Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 F))] :
    crossWeight F δ (p ^ e) =
      Real.log p -
        (Module.finrank ℚ F : ℝ)⁻¹ *
          ∑ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
            if P.1.inertiaDeg ℤ ∣ e then
              (P.1.inertiaDeg ℤ : ℝ) * Real.log p *
                (quadChar δ (P.1 ^ (e / P.1.inertiaDeg ℤ)) : ℝ)
            else 0 := by
  unfold crossWeight
  rw [ArithmeticFunction.vonMangoldt_apply_pow he.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp,
    sum_idealVonMangoldt_mul_prime_pow F (fun I ↦ (quadChar δ I : ℝ)) hp he]

/-- **`avgOver` evaluation of the hit weight**: for a subfield
`kM ⊆ ℂ` over `F` and a prime `p` unramified in `kM`, the `p`-adic mean `avgOver kM` of the
per-embedding hit weight equals `hitWeight F kM δ (p ^ e)`. -/
lemma avgOver_hit_eq_hitWeight (F : Type) [Field F] [NumberField F]
    (kM : IntermediateField ℚ ℂ) [NumberField kM] [Algebra F kM]
    (δ : 𝓞 F) (p : ℕ) [hp : Fact p.Prime] {e : ℕ} (he : 0 < e)
    (hunr : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 kM), P.ramificationIdx ℤ = 1) :
    New.avgOver kM (fun j : kM →ₐ[ℚ] PadicAlgCl p ↦
      let P := (New.placeOfEmb j.toRingHom).asIdeal
      if P.inertiaDeg ℤ ∣ e then
        Real.log p * (1 - (quadChar δ (Ideal.relNorm (𝓞 F) (P ^ (e / P.inertiaDeg ℤ))) : ℝ))
      else 0) =
      hitWeight F kM δ (p ^ e) := by
  classical
  let _ : Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 kM)) :=
    (finite_primesOver_span_prime kM hp.out).fintype
  let g : Ideal (𝓞 kM) → ℝ := fun P ↦
    if P.inertiaDeg ℤ ∣ e then
      Real.log p * (1 - (quadChar δ (Ideal.relNorm (𝓞 F) (P ^ (e / P.inertiaDeg ℤ))) : ℝ))
    else 0
  change New.avgOver kM (fun j : kM →ₐ[ℚ] PadicAlgCl p ↦
    g (New.placeOfEmb j.toRingHom).asIdeal) = hitWeight F kM δ (p ^ e)
  rw [avgOver_placeOfEmb_unramified kM p hunr g, hitWeight_prime_pow F kM δ hp.out he]
  congr 1
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  dsimp only [g]
  split_ifs <;> ring

/-- **Indicator form for the hit weight**: when `η_δ` is nonzero (`±1`) on all
relative norms of primes above `p` (i.e. `p ∤ N(δ)`), the `p`-adic mean of
`2 * log p * 1[f_P ∣ e ∧ η_δ(N_{kM/F}(P^{e/f_P})) = -1]` equals `hitWeight F kM δ (p ^ e)`. -/
lemma avgOver_hitIndicator_eq_hitWeight (F : Type) [Field F] [NumberField F]
    (kM : IntermediateField ℚ ℂ) [NumberField kM] [Algebra F kM]
    (δ : 𝓞 F) (p : ℕ) [hp : Fact p.Prime] {e : ℕ} (he : 0 < e)
    (hunr : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 kM), P.ramificationIdx ℤ = 1)
    (hη_ne : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 kM),
      P.inertiaDeg ℤ ∣ e → quadChar δ (Ideal.relNorm (𝓞 F) (P ^ (e / P.inertiaDeg ℤ))) ≠ 0) :
    New.avgOver kM (fun j : kM →ₐ[ℚ] PadicAlgCl p ↦
      let P := (New.placeOfEmb j.toRingHom).asIdeal
      if P.inertiaDeg ℤ ∣ e ∧
          quadChar δ (Ideal.relNorm (𝓞 F) (P ^ (e / P.inertiaDeg ℤ))) = -1 then
        2 * Real.log p
      else 0) =
      hitWeight F kM δ (p ^ e) := by
  classical
  rw [← avgOver_hit_eq_hitWeight F kM δ p he hunr]
  congr 1
  funext j
  set P := (New.placeOfEmb j.toRingHom).asIdeal
  have hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 kM) := placeOfEmb_mem_primesOver p j
  by_cases hdvd : P.inertiaDeg ℤ ∣ e
  · have hne := hη_ne P hP hdvd
    rcases quadChar_mem δ (Ideal.relNorm (𝓞 F) (P ^ (e / P.inertiaDeg ℤ))) with h0 | h1 | hm1
    · exact absurd h0 hne
    · simp only [hdvd, h1, true_and, Int.cast_one, sub_self, mul_zero]
      norm_num
    · simp only [hdvd, hm1, and_self, ↓reduceIte, Int.cast_neg, Int.cast_one]
      ring
  · simp [hdvd]

/-- **`avgOver` evaluation of the crossing weight**: for a subfield
`kF ⊆ ℂ` and a prime `p` unramified in `kF`, the `p`-adic mean `avgOver kF` of the conditional
crossing weight equals `New.Tower.crossWeight kF δ (p ^ e)`. -/
lemma avgOver_cross_eq_crossWeight
    (kF : IntermediateField ℚ ℂ) [NumberField kF]
    (δ : 𝓞 kF) (p : ℕ) [hp : Fact p.Prime] {e : ℕ} (he : 0 < e)
    (hunr : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 kF), P.ramificationIdx ℤ = 1) :
    New.avgOver kF (fun j : kF →ₐ[ℚ] PadicAlgCl p ↦
      let P := (New.placeOfEmb j.toRingHom).asIdeal
      Real.log p * (1 - if P.inertiaDeg ℤ ∣ e then
        (quadChar δ (P ^ (e / P.inertiaDeg ℤ)) : ℝ) else 0)) =
      crossWeight kF δ (p ^ e) := by
  classical
  let _ : Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 kF)) :=
    (finite_primesOver_span_prime kF hp.out).fintype
  let g : Ideal (𝓞 kF) → ℝ := fun P ↦
    -(if P.inertiaDeg ℤ ∣ e then
      Real.log p * (quadChar δ (P ^ (e / P.inertiaDeg ℤ)) : ℝ) else 0)
  have hsplit : (fun j : kF →ₐ[ℚ] PadicAlgCl p ↦
      let P := (New.placeOfEmb j.toRingHom).asIdeal
      Real.log p * (1 - if P.inertiaDeg ℤ ∣ e then
        (quadChar δ (P ^ (e / P.inertiaDeg ℤ)) : ℝ) else 0)) =
      (fun j : kF →ₐ[ℚ] PadicAlgCl p ↦
        Real.log p + g (New.placeOfEmb j.toRingHom).asIdeal) := by
    funext j
    dsimp only [g]
    split_ifs <;> ring
  rw [hsplit, New.avgOver_add, New.avgOver_const (k := kF),
    avgOver_placeOfEmb_unramified kF p hunr g, crossWeight_prime_pow kF δ hp.out he]
  rw [sub_eq_add_neg]
  congr 1
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  dsimp only [g]
  split_ifs <;> ring

/-- Grouping `hitSum F M δ z` by absolute norm recovers the truncated `hitWeight` sum. -/
lemma sum_hitWeight_eq_inv_finrank_mul_hitSum
    (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    (δ : 𝓞 F) {z : ℝ} (hz : 0 < z) :
    ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, hitWeight F M δ n * (1 / (n : ℝ) - 1 / z) =
      (Module.finrank ℚ M : ℝ)⁻¹ * hitSum F M δ z := by
  classical
  have hfin_le := finite_idealsNormLe M z
  unfold hitSum hitWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin_le]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hmaps : ∀ I ∈ hfin_le.toFinset, Ideal.absNorm I ∈ Finset.Icc 1 ⌊z⌋₊ := by
    intro I hI
    obtain ⟨hI_ne, hI_le⟩ := hfin_le.mem_toFinset.1 hI
    have hpos : 1 ≤ Ideal.absNorm I :=
      Nat.one_le_iff_ne_zero.2 ((Ideal.absNorm_eq_zero_iff).not.2 hI_ne)
    exact Finset.mem_Icc.2 ⟨hpos, Nat.le_floor hI_le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hfin_n : {I : Ideal (𝓞 M) | I ≠ ⊥ ∧ Ideal.absNorm I = n}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 M) n).subset fun _ h ↦ h.2
  rw [show (∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
        idealVonMangoldt M I * (1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ))) =
      ∑ᶠ I ∈ {I : Ideal (𝓞 M) | I ≠ ⊥ ∧ Ideal.absNorm I = n},
        idealVonMangoldt M I * (1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin_n, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun I hI ↦ ?_
  · ext I
    rw [Finset.mem_filter, hfin_le.mem_toFinset, hfin_n.mem_toFinset]
    change (I ≠ ⊥ ∧ Ideal.absNorm I = n) ↔ (I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ z) ∧ Ideal.absNorm I = n
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rw [h2]
      exact (Nat.cast_le.2 (Finset.mem_Icc.1 hn).2).trans (Nat.floor_le hz.le)
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rw [(Finset.mem_filter.1 hI).2, mul_assoc]

/-- General truncation helper: for any weight `w : ℕ → ℝ`, `0 ≤ A`, `0 < z`, and `⌊z⌋₊ ≤ N`,
`∑ n ∈ Icc 1 N, w n * max (A / n - A / z) 0 = A * ∑ n ∈ Icc 1 ⌊z⌋₊, w n * (1 / n - 1 / z)`. -/
lemma sum_mul_max_sub_zero_eq (w : ℕ → ℝ) {A z : ℝ} (hA : 0 ≤ A) (hz : 0 < z)
    {N : ℕ} (hN : ⌊z⌋₊ ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, w n * max (A / (n : ℝ) - A / z) 0 =
      A * ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, w n * (1 / (n : ℝ) - 1 / z) := by
  have hsub : Finset.Icc 1 ⌊z⌋₊ ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hN
  rw [← Finset.sum_subset hsub]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, hn_le⟩ := Finset.mem_Icc.1 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le hn1)
    have hnz : (n : ℝ) ≤ z := (Nat.cast_le.2 hn_le).trans (Nat.floor_le hz.le)
    have hdiff_nonneg : 0 ≤ 1 / (n : ℝ) - 1 / z :=
      sub_nonneg.2 (one_div_le_one_div_of_le hn_pos hnz)
    have hEq : A / (n : ℝ) - A / z = A * (1 / (n : ℝ) - 1 / z) := by ring
    rw [hEq, max_eq_left (mul_nonneg hA hdiff_nonneg)]
    ring
  · intro n hn hnot
    have hn_gt : ⌊z⌋₊ < n := by
      have hn1 := (Finset.mem_Icc.1 hn).1
      by_contra hle
      exact hnot (Finset.mem_Icc.2 ⟨hn1, not_lt.1 hle⟩)
    have hz_lt : z < (n : ℝ) := (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast hn_gt)
    have hdiff_nonpos : A / (n : ℝ) - A / z ≤ 0 := by
      have h1 : 1 / (n : ℝ) - 1 / z ≤ 0 :=
        sub_nonpos.2 (one_div_le_one_div_of_le hz hz_lt.le)
      have hEq : A / (n : ℝ) - A / z = A * (1 / (n : ℝ) - 1 / z) := by ring
      rw [hEq]
      exact mul_nonpos_of_nonneg_of_nonpos hA h1
    rw [max_eq_right hdiff_nonpos, mul_zero]

/-- **Truncated `hitWeight` Riesz sum in terms of `New.Tower.Rhit`**:
`∑ n ∈ Icc 1 N, hitWeight F M δ n * (A / n - A / z)⁺ = A * ((Rhit z + log z + hitConst) / [M : ℚ])`. -/
lemma sum_hitWeight_mul_posPart
    (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    (δ : 𝓞 F) {A z : ℝ} (hA : 0 ≤ A) (hz : 0 < z) {N : ℕ} (hN : ⌊z⌋₊ ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, hitWeight F M δ n * max (A / (n : ℝ) - A / z) 0 =
      A * ((Rhit F M δ z + Real.log z + hitConst F M δ) / (Module.finrank ℚ M : ℝ)) := by
  rw [sum_mul_max_sub_zero_eq _ hA hz hN, sum_hitWeight_eq_inv_finrank_mul_hitSum F M δ hz]
  unfold Rhit
  ring

/-- **Truncated `crossWeight` Riesz sum in terms of `New.Tower.Roff`**:
`∑ n ∈ Icc 1 N, crossWeight F δ n * (A / n - A / z)⁺ = A * (Roff z + log z + crossConst)`. -/
lemma sum_crossWeight_mul_posPart
    (F : Type) [Field F] [NumberField F]
    (δ : 𝓞 F) {A z : ℝ} (hA : 0 ≤ A) (hz : 0 < z) {N : ℕ} (hN : ⌊z⌋₊ ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, crossWeight F δ n * max (A / (n : ℝ) - A / z) 0 =
      A * (Roff F δ z + Real.log z + crossConst F δ) := by
  rw [sum_mul_max_sub_zero_eq _ hA hz hN]
  change A * crossSum F δ z = A * (Roff F δ z + Real.log z + crossConst F δ)
  unfold Roff
  ring

end PrimeWeights

/-! ## Section 4: The Key Identity for the Tower -/

section KeyIdentity

variable {Φ BaseM : Type*} [Fintype Φ] [DecidableEq Φ] [Fintype BaseM] [DecidableEq BaseM]

/-- The main prime sum `s_main = A * (log A - f⁻¹ ∑_ν log κ(ν) + c_off)` for the tower. -/
noncomputable def towerMainPrimeSum (S : PlaceFibres Φ BaseM)
    (F : Type) [Field F] [NumberField F] (δ : 𝓞 F) (A x x₁ : ℝ) : ℝ :=
  A * (Real.log A -
    (∑ ν : Φ, Real.log (if ν ∈ S.bPlaces then A / x else A / x₁)) / (Fintype.card Φ : ℝ) +
    crossConst F δ)

/-- The `n`-th term of the averaged `a`-place prime sum:
`#Φ_a · w_cross(n) · (A/n - A/x₁)⁺ + #Φ_b · w_hit(n) · ((A/n - A/x)⁺ - (A/n - A/x₁)⁺)`. -/
noncomputable def averagedPrimeSumTerm (S : PlaceFibres Φ BaseM)
    (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    (δ : 𝓞 F) (A x x₁ : ℝ) (n : ℕ) : ℝ :=
  (S.aPlaces.card : ℝ) * (crossWeight F δ n * max (A / (n : ℝ) - A / x₁) 0) +
  (S.bPlaces.card : ℝ) *
    (hitWeight F M δ n * max (A / (n : ℝ) - A / x) 0 -
      hitWeight F M δ n * max (A / (n : ℝ) - A / x₁) 0)

/-- **The Key Identity for the Tower**:
For any `PlaceFibres` over a CM base field `M` (`#BaseM = [M : ℚ]`) over a totally real field `F`,
all logarithmic main terms and asymptotic constants `hitConst` / `crossConst` cancel identically,
leaving
$$\operatorname{rem} = A \cdot \left( \#\Phi_b \cdot \frac{R_{M,\delta}(x) - R_{M,\delta}(x_1)}{[M:\mathbb{Q}]}
  + \#\Phi_a \cdot R_{\mathrm{off}}(x_1) \right).$$ -/
theorem key_identity_tower (S : PlaceFibres Φ BaseM)
    (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    (δ : 𝓞 F) {A x x₁ : ℝ} (hA : 0 < A) (hx : 0 < x) (hx₁ : 0 < x₁)
    {N : ℕ} (hNx : ⌊x⌋₊ ≤ N) (hNx₁ : ⌊x₁⌋₊ ≤ N)
    (ha : 0 < S.aPlaces.card) (hdeg : Fintype.card BaseM = Module.finrank ℚ M) :
    (∑ n ∈ Finset.Icc 1 N, averagedPrimeSumTerm S F M δ A x x₁ n) -
        (S.aPlaces.card : ℝ) * towerMainPrimeSum S F δ A x x₁ =
      A * ((S.bPlaces.card : ℝ) * ((Rhit F M δ x - Rhit F M δ x₁) / (Module.finrank ℚ M : ℝ)) +
        (S.aPlaces.card : ℝ) * Roff F δ x₁) := by
  have hM_pos : 0 < Fintype.card BaseM := by
    rw [hdeg]
    exact Module.finrank_pos
  have h_sum_term :
      ∑ n ∈ Finset.Icc 1 N, averagedPrimeSumTerm S F M δ A x x₁ n =
        (S.aPlaces.card : ℝ) * (A * (Roff F δ x₁ + Real.log x₁ + crossConst F δ)) +
        (S.bPlaces.card : ℝ) *
          (A * ((Rhit F M δ x + Real.log x + hitConst F M δ) / (Module.finrank ℚ M : ℝ)) -
            A * ((Rhit F M δ x₁ + Real.log x₁ + hitConst F M δ) / (Module.finrank ℚ M : ℝ))) := by
    unfold averagedPrimeSumTerm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_crossWeight_mul_posPart F δ hA.le hx₁ hNx₁,
      sum_hitWeight_mul_posPart F M δ hA.le hx hNx,
      sum_hitWeight_mul_posPart F M δ hA.le hx₁ hNx₁]
  have h_main :
      (S.aPlaces.card : ℝ) * towerMainPrimeSum S F δ A x x₁ =
        A * ((S.aPlaces.card : ℝ) * (Real.log x₁ + crossConst F δ) +
          (S.bPlaces.card : ℝ) * ((Real.log x - Real.log x₁) / (Module.finrank ℚ M : ℝ))) := by
    unfold towerMainPrimeSum
    rw [S.card_aPlaces_mul_mainPrimeSum hA hx hx₁ ha hM_pos, hdeg]
  rw [h_sum_term, h_main]
  ring

/-- **Remainder-sum form of the key identity**: if `s_fin_avg : Φ → ℝ` is any averaged local prime
sum whose sum over `S.aPlaces` equals `∑ n ∈ Icc 1 N, averagedPrimeSumTerm S F M δ A x x₁ n`, then
`∑ ν ∈ S.aPlaces, (s_fin_avg ν - towerMainPrimeSum ...) = A * (#Φ_b · (Rhit x - Rhit x₁)/[M:ℚ] + #Φ_a · Roff x₁)`. -/
theorem key_identity_tower_of_sum (S : PlaceFibres Φ BaseM)
    (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    (δ : 𝓞 F) {A x x₁ : ℝ} (hA : 0 < A) (hx : 0 < x) (hx₁ : 0 < x₁)
    {N : ℕ} (hNx : ⌊x⌋₊ ≤ N) (hNx₁ : ⌊x₁⌋₊ ≤ N)
    (ha : 0 < S.aPlaces.card) (hdeg : Fintype.card BaseM = Module.finrank ℚ M)
    (s_fin_avg : Φ → ℝ)
    (hs : ∑ ν ∈ S.aPlaces, s_fin_avg ν =
      ∑ n ∈ Finset.Icc 1 N, averagedPrimeSumTerm S F M δ A x x₁ n) :
    ∑ ν ∈ S.aPlaces, (s_fin_avg ν - towerMainPrimeSum S F δ A x x₁) =
      A * ((S.bPlaces.card : ℝ) * ((Rhit F M δ x - Rhit F M δ x₁) / (Module.finrank ℚ M : ℝ)) +
        (S.aPlaces.card : ℝ) * Roff F δ x₁) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hs]
  exact key_identity_tower S F M δ hA hx hx₁ hNx hNx₁ ha hdeg

/-- **Rational base specialization (`F = ℚ`)**: specializes
`key_identity_tower` to the rational base field `F = ℚ` and an arbitrary (possibly non-Galois)
CM field `M`. -/
theorem key_identity_g1 (S : PlaceFibres Φ BaseM)
    (M : Type) [Field M] [NumberField M]
    (δ : 𝓞 ℚ) {A x x₁ : ℝ} (hA : 0 < A) (hx : 0 < x) (hx₁ : 0 < x₁)
    {N : ℕ} (hNx : ⌊x⌋₊ ≤ N) (hNx₁ : ⌊x₁⌋₊ ≤ N)
    (ha : 0 < S.aPlaces.card) (hdeg : Fintype.card BaseM = Module.finrank ℚ M) :
    (∑ n ∈ Finset.Icc 1 N, averagedPrimeSumTerm S ℚ M δ A x x₁ n) -
        (S.aPlaces.card : ℝ) * towerMainPrimeSum S ℚ δ A x x₁ =
      A * ((S.bPlaces.card : ℝ) * ((Rhit ℚ M δ x - Rhit ℚ M δ x₁) / (Module.finrank ℚ M : ℝ)) +
        (S.aPlaces.card : ℝ) * Roff ℚ δ x₁) :=
  key_identity_tower S ℚ M δ hA hx hx₁ hNx hNx₁ ha hdeg

end KeyIdentity

end New.Tower

end
