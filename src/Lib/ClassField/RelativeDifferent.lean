module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import TauCeti.RingTheory.DedekindDomain.Different.Derivative

/-!
# Relative differents of composita and the relative-different generator

Let `E / E₀` be an extension of number fields and let `M` be a number field mapping into `E`
whose image, together with `E₀`, generates `E`. Fix `α ∈ 𝓞 M` whose image generates `E` over `E₀`
and an integer polynomial `p` vanishing at `α`. We put

  `n₀ := |N_{M/ℚ}(p'(α))|`,

so that `n₀ = |disc p|` when `p = minpoly ℤ α` and `M = ℚ(α)`.

## Main results

* `Lib.RelativeDifferent.aeval_derivative_mem_differentIdeal`: `p'(α) ∈ 𝔇_{E/E₀}` for any
  `p ∈ ℤ[X]` with `p(α) = 0`, whenever `α` generates `E` over `E₀`.
* `Lib.RelativeDifferent.natAbs_intNorm_mem_differentIdeal`: `n₀ ∈ 𝔇_{E/E₀}`.
* `Lib.RelativeDifferent.mul_mem_differentIdeal_int`: if `n ∈ 𝔇_{E/E₀}` and
  `δ ∈ 𝔇_{E₀/ℤ}`, then `n · δ ∈ 𝔇_{E/ℤ}` (giving the purely imaginary element
  `ϖ = n₀ · δ_{E₀}` of the different `𝔇(E/ℚ)`).

The composite field may have a base `F₀` over which `𝓞 M` is not free; no freeness, linear
disjointness or ramification hypothesis is used.
-/

@[expose] public section

noncomputable section

open Polynomial NumberField

namespace Lib.RelativeDifferent

section Generic

variable {E₀ E : Type*} [Field E₀] [NumberField E₀] [Field E] [NumberField E] [Algebra E₀ E]

/-- **Derivative membership in the relative different.** If `α ∈ 𝓞 E` generates `E` over `E₀`
and `p ∈ ℤ[X]` vanishes at
`α`, then `p'(α)` lies in the relative different `𝔇_{E/E₀}`. -/
theorem aeval_derivative_mem_differentIdeal {α : 𝓞 E}
    (hα : Algebra.adjoin E₀ {algebraMap (𝓞 E) E α} = ⊤) {p : ℤ[X]} (hp : aeval α p = 0) :
    aeval α (derivative p) ∈ differentIdeal (𝓞 E₀) (𝓞 E) := by
  have hp' : aeval α (p.map (algebraMap ℤ (𝓞 E₀))) = 0 := by
    rw [aeval_map_algebraMap]
    exact hp
  have h := TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero
    (A := 𝓞 E₀) (K := E₀) (L := E) (B := 𝓞 E) hα hp'
  rwa [derivative_map, aeval_map_algebraMap] at h

variable {M : Type*} [Field M] [NumberField M] [Algebra M E]

/-- The integer `n₀ = |N_{M/ℚ}(p'(α))|` attached to `α ∈ 𝓞 M` and `p ∈ ℤ[X]`. -/
def normDerivative (α : 𝓞 M) (p : ℤ[X]) : ℕ :=
  (Algebra.intNorm ℤ (𝓞 M) (aeval α (derivative p))).natAbs

/-- `p'(α)` divides `n₀ = |N_{M/ℚ}(p'(α))|` in `𝓞 M`. -/
theorem aeval_derivative_dvd_normDerivative (α : 𝓞 M) (p : ℤ[X]) :
    aeval α (derivative p) ∣ ((normDerivative α p : ℕ) : 𝓞 M) := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 M) (aeval α (derivative p))
  rw [normDerivative]
  rcases Int.natAbs_eq (Algebra.intNorm ℤ (𝓞 M) (aeval α (derivative p))) with he | he
  · have : ((Algebra.intNorm ℤ (𝓞 M) (aeval α (derivative p))).natAbs : 𝓞 M) =
        algebraMap ℤ (𝓞 M) (Algebra.intNorm ℤ (𝓞 M) (aeval α (derivative p))) := by
      conv_rhs => rw [he]
      simp
    rw [this]
    exact h
  · have : ((Algebra.intNorm ℤ (𝓞 M) (aeval α (derivative p))).natAbs : 𝓞 M) =
        -algebraMap ℤ (𝓞 M) (Algebra.intNorm ℤ (𝓞 M) (aeval α (derivative p))) := by
      conv_rhs => rw [he]
      simp
    rw [this]
    exact (dvd_neg).mpr h

/-- **Element-discriminant membership in the relative different.** If `α ∈ 𝓞 M` maps to a
generator of `E` over `E₀` and `p ∈ ℤ[X]`
vanishes at `α`, then `n₀ = |N_{M/ℚ}(p'(α))|` lies in the relative different `𝔇_{E/E₀}`. -/
theorem natAbs_intNorm_mem_differentIdeal {α : 𝓞 M}
    (hα : Algebra.adjoin E₀ {algebraMap M E (α : M)} = ⊤) {p : ℤ[X]} (hp : aeval α p = 0) :
    ((normDerivative α p : ℕ) : 𝓞 E) ∈ differentIdeal (𝓞 E₀) (𝓞 E) := by
  let ι : 𝓞 M →+* 𝓞 E := RingOfIntegers.mapRingHom (algebraMap M E)
  have hι : algebraMap (𝓞 E) E (ι α) = algebraMap M E (α : M) := rfl
  have hιaeval : ∀ q : ℤ[X], aeval (ι α) q = ι (aeval α q) := fun q ↦
    Polynomial.aeval_algHom_apply ι.toIntAlgHom α q
  have hpα : aeval (ι α) p = 0 := by
    rw [hιaeval, hp, map_zero]
  have hmem := aeval_derivative_mem_differentIdeal (E₀ := E₀) (α := ι α) (by rw [hι]; exact hα) hpα
  obtain ⟨c, hc⟩ := aeval_derivative_dvd_normDerivative α p
  have hmap : ((normDerivative α p : ℕ) : 𝓞 E) = aeval (ι α) (derivative p) * ι c := by
    have := congrArg ι hc
    rw [map_natCast, map_mul] at this
    rw [this, hιaeval]
  rw [hmap]
  exact Ideal.mul_mem_right _ _ hmem

/-- `n₀ = |N_{M/ℚ}(p'(α))|` is positive whenever `p'(α) ≠ 0`. -/
theorem normDerivative_pos {α : 𝓞 M} {p : ℤ[X]} (h : aeval α (derivative p) ≠ 0) :
    0 < normDerivative α p := by
  rw [normDerivative, Int.natAbs_pos]
  exact (Algebra.intNorm_ne_zero).mpr h

/-- **The canonical `n₀`** (`ParametersCore.n₀`): for `p = minpoly ℤ α`,
`n₀ = |N_{M/ℚ}(f'(α))|` lies in `𝔇_{E/E₀}` as soon as `α` generates `E` over `E₀`. -/
theorem normDerivative_minpoly_mem_differentIdeal {α : 𝓞 M}
    (hα : Algebra.adjoin E₀ {algebraMap M E (α : M)} = ⊤) :
    ((normDerivative α (minpoly ℤ α) : ℕ) : 𝓞 E) ∈ differentIdeal (𝓞 E₀) (𝓞 E) :=
  natAbs_intNorm_mem_differentIdeal hα (minpoly.aeval ℤ α)

/-- The canonical `n₀ = |N_{M/ℚ}(f'(α))|`, `f = minpoly ℤ α`, is positive (characteristic `0`). -/
theorem normDerivative_minpoly_pos (α : 𝓞 M) : 0 < normDerivative α (minpoly ℤ α) := by
  apply normDerivative_pos
  have hint : IsIntegral ℤ α := Algebra.IsIntegral.isIntegral α
  have hmin : minpoly ℚ (algebraMap (𝓞 M) M α) = (minpoly ℤ α).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions ℚ M hint
  have hsep : (minpoly ℚ (algebraMap (𝓞 M) M α)).Separable :=
    Algebra.IsSeparable.isSeparable ℚ (algebraMap (𝓞 M) M α)
  have hne := hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ (algebraMap (𝓞 M) M α))
  rw [hmin, derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply] at hne
  intro h0
  apply hne
  rw [h0, map_zero]

end Generic

section Tower

variable {E₀ E : Type*} [Field E₀] [NumberField E₀] [Field E] [NumberField E] [Algebra E₀ E]

/-- **Relative-different product.** If `n ∈ 𝔇_{E/E₀}` and `δ ∈ 𝔇_{E₀/ℤ}`, then `n · δ ∈ 𝔇_{E/ℤ}`. -/
theorem mul_mem_differentIdeal_int {n : 𝓞 E} (hn : n ∈ differentIdeal (𝓞 E₀) (𝓞 E))
    {δ : 𝓞 E₀} (hδ : δ ∈ differentIdeal ℤ (𝓞 E₀)) :
    n * algebraMap (𝓞 E₀) (𝓞 E) δ ∈ differentIdeal ℤ (𝓞 E) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 E₀) (𝓞 E)]
  exact Ideal.mul_mem_mul hn (Ideal.mem_map_of_mem _ hδ)

/-- **Different exponent bound.** If `n ∈ 𝔇_{E/E₀}` and `m ∈ 𝔇_{E₀/ℤ}` are rational integers,
then `𝔇_{E/ℤ} ∣ (n m)`. At a prime `w ∣ p` of `E` this reads `v_w(𝔇_{E/ℤ}) ≤ e_w (v_p(n) + v_p(m))`,
i.e. `D_w / e_w ≤ v_p(n₀) + v_p(m)` with `m` the cyclotomic part. -/
theorem differentIdeal_int_dvd_span_natCast_mul {n m : ℕ}
    (hn : (n : 𝓞 E) ∈ differentIdeal (𝓞 E₀) (𝓞 E)) (hm : (m : 𝓞 E₀) ∈ differentIdeal ℤ (𝓞 E₀)) :
    differentIdeal ℤ (𝓞 E) ∣ Ideal.span {((n * m : ℕ) : 𝓞 E)} := by
  rw [Ideal.dvd_span_singleton]
  have h := mul_mem_differentIdeal_int hn hm
  simpa [Nat.cast_mul, map_natCast] using h

end Tower

section Splitting

variable {R : Type*} [CommRing R] [StarRing R]

/-- **Splitting criterion for `E / E⁺`.** If `β + β̄ = 1` and `β β̄ ∈ 𝔓` for a prime `𝔓`, then
exactly one of `β, β̄` lies in `𝔓`; in particular some `z ∈ 𝔓` has `z̄ ∉ 𝔓`, so `𝔓` is not stable
under complex conjugation. With `β = (1 + √-d)/2` (`β β̄ = (d + 1)/4`) this is the splitting of
`E / E⁺` above every `p ∣ (d + 1)/4`, in particular above every `p ∣ q₀`. -/
theorem exists_mem_star_notMem {P : Ideal R} [hP : P.IsPrime] {β : R}
    (hsum : β + star β = 1) (hprod : β * star β ∈ P) :
    ∃ z ∈ P, star z ∉ P := by
  rcases hP.mem_or_mem hprod with h | h
  · refine ⟨β, h, fun h' ↦ hP.ne_top ?_⟩
    rw [Ideal.eq_top_iff_one, ← hsum]
    exact P.add_mem h h'
  · refine ⟨star β, h, fun h' ↦ hP.ne_top ?_⟩
    rw [Ideal.eq_top_iff_one, ← hsum]
    rw [star_star] at h'
    exact P.add_mem h' h

/-- A prime `𝔓` containing an element `z` with `z̄ ∉ 𝔓` is not fixed by conjugation. -/
theorem map_star_ne_of_mem_star_notMem {P : Ideal R} {z : R} (hz : z ∈ P) (hz' : star z ∉ P) :
    P.comap (starRingEnd R) ≠ P := by
  intro h
  apply hz'
  have hz2 : z ∈ P.comap (starRingEnd R) := by rw [h]; exact hz
  exact Ideal.mem_comap.mp hz2

end Splitting

end Lib.RelativeDifferent

namespace Lib.RelativeDifferent

open RelativeDifferent

/-- The element discriminant `|N_{L/ℚ}(f'(α))| = |disc (minpoly ℤ α)|` (when `L = ℚ(α)`) of an
algebraic integer `α ∈ 𝓞 L`. This gives `FieldData.n₀` for `α ∈ 𝓞 M'`. -/
def elementDiscr {L : Type*} [Field L] [NumberField L] (α : 𝓞 L) : ℕ :=
  normDerivative α (minpoly ℤ α)

theorem elementDiscr_pos {L : Type*} [Field L] [NumberField L] (α : 𝓞 L) : 0 < elementDiscr α :=
  normDerivative_minpoly_pos α

/-- If `α ∈ 𝓞 L` maps to a generator of `B` over `A` (e.g. `B = A ⊔ ℚ⟮α⟯`), then
`elementDiscr α ∈ 𝔇_{B/A}`. Applies to `(E₀, E)`, `(F₁, N)` and `(F₀, M'')`. -/
theorem natCast_elementDiscr_mem_differentIdeal {L A B : Type*} [Field L] [NumberField L]
    [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B] [Algebra L B] {α : 𝓞 L}
    (hα : Algebra.adjoin A {algebraMap L B (α : L)} = ⊤) :
    ((elementDiscr α : ℕ) : 𝓞 B) ∈ differentIdeal (𝓞 A) (𝓞 B) :=
  normDerivative_minpoly_mem_differentIdeal hα

end Lib.RelativeDifferent
