module

public import Lib.BrumerStark.AxiomDefs
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Unramified.Locus

/-!
# Unformalized results

The two results from the literature that are used but not formalized, stated as axioms. They are
the only axioms of the project besides the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`). The objects in their statements (`IsSmoothedLValueAtZero`,
`galoisActClassGroup`, `cmConjAut`, `minusGroupRing`, `MemFittingIdealZero`, `RayClassMonoid`,
`rayClassMonoidAut`, and `rayDualModule`) are defined in `Lib.BrumerStark.AxiomDefs`.
`Lib.BrumerStark.AxiomDefs` imports only Mathlib, and `Lib.Unformalized` imports only
`Lib.BrumerStark.AxiomDefs` and Mathlib, so the entire trust boundary depends transitively on
Mathlib alone (zero `TauCeti` imports, zero other project files).

* `Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary`: the Brumer–Stark conjecture
  over `ℤ` (Dasgupta, Kakde, Silliman and Wang, `arXiv:2310.16399v1`, Theorem 1.1, eq. (3)) in its
  class-group form, on the `2`-primary part of `Cl(H)`, for `2`-power extensions unramified outside
  `2`.
* `Lib.Unformalized.stickelberger_mem_fittingIdeal`: the strong Brumer–Stark conjecture away from
  `2`, proved by Dasgupta and Kakde (*Ann. of Math.* **197** (2023), Theorem 1.3, eq. (6)).

In both, the Stickelberger element is pinned down by its character values
`∑_σ Θ_sharp(σ) χ(σ) = L_{S,{q}}(χ, 0)` for all `χ`, i.e. `Θ_sharp = Θ_{S,{q}}^#`, where
`Θ_{S,T}` is defined by `χ(Θ_{S,T}) = L_{S,T}(χ⁻¹, 0)` (Dasgupta–Kakde, §1) and `#` is the
involution `σ ↦ σ⁻¹` of `ℤ[G]`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Lib.BrumerStark
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.Unformalized

/-- **The Brumer–Stark conjecture over `ℤ`, class-group form, on the `2`-primary part, for
`2`-extensions unramified outside `2`** (Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark conjecture
over `ℤ`*, `arXiv:2310.16399v1`, Theorem 1.1, eq. (3)).

Let `F` be totally real, `H / F` a finite abelian CM extension whose Galois group `G` is a
`2`-group, `S` a finite set of finite primes of `F` (the finite primes of `S_paper ⊇ S_∞ ∪ S_ram`),
all above `2`, containing every prime ramified in `H / F`, and `q ∉ S` a prime of residue
characteristic `> [F : ℚ] + 1` (the Deligne–Ribet condition on `T = {q}` of Theorem 1.1). Let
`Θ_sharp ∈ ℤ[G]` satisfy `∑_σ Θ_sharp(σ) χ(σ) = L_{S,{q}}(χ, 0)` for every `χ : G →* ℂˣ`. Then
`Θ_{S,{q}} = ∑_σ Θ_sharp(σ) σ⁻¹` annihilates the `2`-primary part of the class group `Cl(H)`:
`∏_σ (σ⁻¹ x) ^ Θ_sharp(σ) = 1` for every `x ∈ Cl(H)` of `2`-power order.

This is a corollary of Theorem 1.1, eq. (3): every ideal class contains an unramified prime `𝔓` of
degree one over `F` outside `S ∪ {q}` (Chebotarev), so it splits completely in `H`, and eq. (3)
together with `Θ_sharp = Θ_{S,{q}}^#` gives `Θ_sharp(σ) = ord_{σ⁻¹ 𝔓}(u)` for the Brumer–Stark
unit `u`, i.e. `∏_σ (σ⁻¹ 𝔓) ^ Θ_sharp(σ) = (u)` is principal. Stated here only in the restricted
case actually used (`G` a `2`-group, `S` above `2`, and `x` in the `2`-primary part of `Cl(H)`; the
prime-to-`2` part is already Dasgupta–Kakde, *Ann. of Math.* **197** (2023), Theorem 1.2). -/
axiom stickelberger_annihilates_classGroup_twoPrimary
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (hG_two : IsPGroup 2 (H ≃ₐ[F] H))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_two : ∀ v ∈ S, (2 : 𝓞 F) ∈ v.asIdeal)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (q : HeightOneSpectrum (𝓞 F)) (hqS : q ∉ S)
    (hq_DR : ∃ r : ℕ, r.Prime ∧ (r : 𝓞 F) ∈ q.asIdeal ∧ Module.finrank ℚ F + 1 < r)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
      IsSmoothedLValueAtZero F H S q χ (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)))
    (x : ClassGroup (𝓞 H)) (hx_two : ∃ k : ℕ, x ^ (2 ^ k) = 1) :
    ∏ σ : H ≃ₐ[F] H, galoisActClassGroup σ⁻¹ x ^ Θ_sharp.coeff σ = 1

/-- **The strong Brumer–Stark conjecture away from `2`** (Dasgupta–Kakde, *On the Brumer–Stark
conjecture*, *Ann. of Math.* **197** (2023), 289–388, Theorem 1.3, eq. (6)).

Let `F` be totally real, `H / F` a finite abelian CM extension with Galois group `G` and complex
conjugation `c`, `S` a finite set of finite primes of `F` (the finite primes of
`S_paper ⊇ S_∞ ∪ S_ram`) containing every prime ramified in `H / F`, and `q ∉ S` a prime of residue
characteristic `> [F : ℚ] + 1`. As noted in Dasgupta–Kakde §1 immediately after condition (1):
"If `T` contains two primes of different residue characteristic, or one prime of residue
characteristic larger than `[F : ℚ] + 1`, then this condition automatically holds." Hence `T = {q}`
satisfies condition (1). Moreover, since `q ∉ S ⊇ S_ram` and `H` is totally complex, the ideal
`q 𝓞_H = ∏_{Q ∣ q} Q` is squarefree (`e = 1`) and `H` has no real places, so `RayClassMonoid F H q`
is canonically Dasgupta–Kakde's ray class group `Cl^{q}(H)`.

Let `Θ_sharp ∈ ℤ[G]` satisfy `∑_σ Θ_sharp(σ) χ(σ) = L_{S,{q}}(χ, 0)` for every `χ : G →* ℂˣ`, so
`Θ_sharp = Θ_{S,{q}}^#`. Then the image of `Θ_sharp` in `R = ℤ[1/2][G] / (1 + c)` lies in the
zeroth Fitting ideal `Fitt_R(R ⊗_{ℤ[G]} Cl^{q}(H)^∨)` (`MemFittingIdealZero`), where
`Cl^{q}(H)^∨ = Hom(Cl^{q}(H), ℚ/ℤ)` has the contragredient action `(σ f)(x) = f(σ⁻¹ x)`. Since
Fitting ideals commute with base change, this is eq. (6) over `ℤ[1/2][G] / (1 + c) = ℤ[G]⁻[1/2]`. -/
axiom stickelberger_mem_fittingIdeal
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (q : HeightOneSpectrum (𝓞 F)) (hqS : q ∉ S)
    (hq_DR : ∃ r : ℕ, r.Prime ∧ (r : 𝓞 F) ∈ q.asIdeal ∧ Module.finrank ℚ F + 1 < r)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
      IsSmoothedLValueAtZero F H S q χ (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ))) :
    let G := H ≃ₐ[F] H
    letI : CommGroup G := inferInstance
    let c := cmConjAut F H
    let R := minusGroupRing (Localization.Away (2 : ℤ)) G c
    let V := rayDualModule F H q
    MemFittingIdealZero R (R ⊗[MonoidAlgebra ℤ G] V) (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp)

end Lib.Unformalized
