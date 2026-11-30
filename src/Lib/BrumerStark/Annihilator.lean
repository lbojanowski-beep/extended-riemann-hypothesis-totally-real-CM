module

public import Lib.LFunctions.Basic
public import Lib.LFunctions.Continuation

/-!
# Stickelberger annihilators

`New.Tower.IsStickelbergerAnnihilator p₁ p₂ Θ` says that `Θ ∈ ℤ[Gal(H/F)]` interpolates the
`(S₂, T)`-smoothed Hecke L-values at `s = 0` of the characters of `Gal(H/F)`, where `S₂` is the set
of primes above `2` and `T` the set of primes above the odd primes `p₁, p₂`.

## Main definitions

* `New.Tower.galoisActClassGroup`: the action of a field automorphism on the class group.
* `New.Tower.IsStickelbergerAnnihilator`: the interpolation property of the smoothed Stickelberger
  element.
-/

@[expose] public section

open NumberField Complex

namespace New.Tower

/-- The Galois action of a field automorphism `σ : H ≃+* H` on `ClassGroup (𝓞 H)`. -/
noncomputable def galoisActClassGroup {H : Type} [Field H] [NumberField H] (σ : H ≃+* H) :
    ClassGroup (𝓞 H) →* ClassGroup (𝓞 H) :=
  ClassGroup.map (NumberField.RingOfIntegers.mapRingEquiv σ).toRingHom
    (NumberField.RingOfIntegers.mapRingEquiv σ).injective

/-- The `(S₂, T)`-smoothed partial-zeta L-function value at `0` for a character `ψ` of `Gal(H/F)`
on a CM extension `H / F` unramified outside `2`, with smoothing primes `T` above distinct odd
rational primes `p₁ ≠ p₂`: `Θ ∈ ℤ[Gal(H/F)]` interpolates the `(S₂, T)`-depleted L-values at `0`
via the Galois-character Hecke L-series. -/
def IsStickelbergerAnnihilator {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (p₁ p₂ : ℕ) (Θ : MonoidAlgebra ℤ (H ≃ₐ[F] H)) : Prop :=
  open Classical in
  ∀ (ψ : (H ≃ₐ[F] H) →* ℂˣ) (χ : NumberField.HeckeCharacter (𝓞 F) F),
    HeckeCharacterIsFiniteOrder χ →
    (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      (2 : 𝓞 F) ∉ v.asIdeal → χ.IsUnramifiedAt v) →
    (∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
      (w : IsDedekindDomain.HeightOneSpectrum (𝓞 H)) (σ : H ≃ₐ[F] H),
      (2 : 𝓞 F) ∉ v.asIdeal → w.asIdeal.LiesOver v.asIdeal →
      (∀ x : 𝓞 H, NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x -
        x ^ Ideal.absNorm v.asIdeal ∈ w.asIdeal) →
      χ.localValue v = (ψ σ⁻¹ : ℂ)) →
    (∑ σ : H ≃ₐ[F] H, (Θ.coeff σ : ℂ) * (ψ σ : ℂ)) =
      continuedLSeries χ.LFunction 0 *
        (∏ v ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F)
            (Ideal.absNorm (Ideal.span {(2 : 𝓞 F)}))).toFinset.filter
            (fun P : Ideal (𝓞 F) ↦ P.IsMaximal ∧ (2 : 𝓞 F) ∈ P),
          ((1 : ℂ) - if hP : v.IsPrime ∧ v ≠ ⊥ then
            let hv : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨v, hP.1, hP.2⟩
            if χ.IsUnramifiedAt hv then χ.localValue hv else 0 else 0)) *
        (∏ v ∈ (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F)
            (Ideal.absNorm (Ideal.span {((p₁ * p₂ : ℕ) : 𝓞 F)}))).toFinset.filter
            (fun P : Ideal (𝓞 F) ↦ P.IsMaximal ∧ (((p₁ : 𝓞 F) ∈ P) ∨ ((p₂ : 𝓞 F) ∈ P))),
          ((1 : ℂ) - (Ideal.absNorm v : ℂ) *
            if hP : v.IsPrime ∧ v ≠ ⊥ then
              let hv : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨v, hP.1, hP.2⟩
              if χ.IsUnramifiedAt hv then χ.localValue hv else 0 else 0))

end New.Tower
