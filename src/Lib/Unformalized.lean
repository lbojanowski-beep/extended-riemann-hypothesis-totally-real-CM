module

public import Lib.BrumerStark.Stickelberger

/-!
# Unformalized results

The two results from the literature that are used but not formalized, stated as axioms. They are
the only axioms of the project besides the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`). The objects in their statements (the smoothed L-values
`smoothedHeckeLZero`, smooth primes `IsSmoothPrime`, the minus group ring `minusGroupRing` and the
dual ray class module `rayDualModule`) are defined in `Lib.BrumerStark.Stickelberger`.

* `Lib.Unformalized.exists_brumerStark_unit`: the Brumer–Stark conjecture over `ℤ`, proved by
  Dasgupta, Kakde, Silliman and Wang (`arXiv:2310.16399v1`, Theorem 1.1, eq. (3)).
* `Lib.Unformalized.stickelberger_mem_fittingIdeal`: the strong Brumer–Stark conjecture away from
  `2`, proved by Dasgupta and Kakde (*Ann. of Math.* **197** (2023), Theorem 1.3, eq. (6)).
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields Lib.BrumerStark
open scoped NumberField MonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.Unformalized

/-- **The Brumer–Stark conjecture over `ℤ`** (Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark
conjecture over `ℤ`*, `arXiv:2310.16399v1`, Theorem 1.1, eq. (3)).
For any totally real number field `F`, any finite abelian CM extension `H / F`, any nonempty
finite set `S` of finite places of `F` containing all finite places ramified in `H / F`, any
prime `q ∉ S` satisfying the Deligne–Ribet `T`-condition (residue characteristic `> [F : ℚ] + 1`),
any prime `p ∉ S` (`p ≠ q`) splitting completely in `H / F`, and any prime `P` of `H` lying above
`p`, there exists a Brumer–Stark `p`-unit `u ∈ Hˣ` such that:
1. `u` is a local unit at every finite place `w` of `H` not lying above `p`,
2. `‖φ(u)‖ = 1` for every complex embedding `φ : H →+* ℂ`,
3. for every character `χ : Gal(H/F) →* ℂˣ`,
   `∑_{σ ∈ Gal(H/F)} χ(σ) · ord_{σ⁻¹ P}(u) = L_{S,{q}}(χ, 0)`,
4. `u ≡ 1` modulo every prime `w` of `H` lying above `q`. -/
axiom exists_brumerStark_unit
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ne : S.Nonempty)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (q : HeightOneSpectrum (𝓞 F)) (hqS : q ∉ S)
    (hq_DR : ∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal → Module.finrank ℚ F + 1 < r)
    (p : HeightOneSpectrum (𝓞 F)) (hpS : p ∉ S) (hpq : p ≠ q)
    (P : HeightOneSpectrum (𝓞 H)) (hP : P.under (𝓞 F) = p)
    (hP_split : ∀ σ : H ≃ₐ[F] H, actPlace σ P = P → σ = 1) :
    ∃ u : Hˣ,
      (∀ w : HeightOneSpectrum (𝓞 H), w.under (𝓞 F) ≠ p → w.valuation H (u : H) = 1) ∧
      (∀ φ : H →+* ℂ, ‖φ (u : H)‖ = 1) ∧
      (∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
        (∑ σ : H ≃ₐ[F] H, (χ σ : ℂ) * ((placeOrd (actPlace σ⁻¹ P) u : ℤ) : ℂ)) =
          smoothedHeckeLZero F H S q χ) ∧
      (∀ w : HeightOneSpectrum (𝓞 H), w.under (𝓞 F) = q → w.valuation H ((u : H) - 1) < 1)

/-- **The strong Brumer–Stark conjecture away from `2`** (Dasgupta–Kakde, *On the Brumer–Stark
conjecture*, *Ann. of Math.* **197** (2023), 289–388, Theorem 1.3, eq. (6)).
For any totally real number field `F`, any finite abelian CM extension `H / F`, any nonempty
finite set `S` of finite places of `F` containing all finite places ramified in `H / F`, any
smooth prime `q ∉ S` (`(𝓞 H)ˣ_tors ∩ U_q = {1}`), and the (uniquely determined) integral
Stickelberger element `Θ_sharp ∈ ℤ[Gal(H/F)]` satisfying
`∑_{σ ∈ Gal(H/F)} Θ_sharp(σ) · χ(σ) = L_{S,{q}}(χ, 0)` for all `χ : Gal(H/F) →* ℂˣ`,
the image of `Θ_sharp` in `R = ℤ[1/2][Gal(H/F)] / (1 + c)` belongs to the zeroth Fitting ideal
`Fitt_R(R ⊗_{ℤ[Gal(H/F)]} Cl^{q}(H)^∨)` (with contragredient `Gal(H/F)`-action). -/
axiom stickelberger_mem_fittingIdeal
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS_ne : S.Nonempty)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (q : HeightOneSpectrum (𝓞 F)) (hqS : q ∉ S) (hq_smooth : IsSmoothPrime F H q)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : ∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
      (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedHeckeLZero F H S q χ) :
    let G := H ≃ₐ[F] H
    letI : CommGroup G := inferInstance
    let c := cmConjAut F H
    let R := minusGroupRing (Localization.Away (2 : ℤ)) G c
    letI : Algebra (MonoidAlgebra ℤ G) R := minusGroupRingAlgebra (Localization.Away (2 : ℤ)) G c
    let V := rayDualModule F H q
    minusGroupRingMap (Localization.Away (2 : ℤ)) G c Θ_sharp ∈
      TauCeti.fittingIdeal R (TensorProduct (MonoidAlgebra ℤ G) R V) 0

end Lib.Unformalized
