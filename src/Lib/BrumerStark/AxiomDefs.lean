module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Definitions in the statements of the axioms

The objects that occur in the statements of the two axioms of `Lib.Unformalized`, kept in a small
file that imports **only Mathlib** (no `TauCeti`, no other project files), so that a reader can
audit the entire trust boundary against Mathlib alone.

* `Lib.BrumerStark.IsSmoothedLValueAtZero F H S q χ z`: `z = L_{S,{q}}(χ, 0)`, the
  `S`-depleted, `{q}`-smoothed Artin `L`-value of `χ : Gal(H/F) →* ℂˣ` at `s = 0`: the
  continuation to `ℂ ∖ {1}` of the Euler product over the primes `v ∉ S` (with arithmetic
  Frobenius `σ(x) ≡ x^{Nv} (mod Q)`), times the smoothing factor `1 - χ(Frob_q) Nq`.
* `Lib.BrumerStark.galoisActClassGroup`: the action of `Gal(H/F)` on `Cl(H)`,
  `[𝔞] ↦ [σ(𝔞)]` (Mathlib `ClassGroup.mulEquiv`).
* `Lib.BrumerStark.cmConjAut`: the complex conjugation of a CM extension `H` of a totally real `F`.
* `Lib.BrumerStark.minusGroupRing`: the minus group ring `K[G] / (1 + c)`.
* `Lib.BrumerStark.MemFittingIdealZero`: membership in the zeroth Fitting ideal `Fitt_0^R(M)` via
  determinants of `n × n` relation matrices of a finite presentation `(Fin n → R) →ₗ[R] M`.
* `Lib.BrumerStark.RayClassMonoid`, `Lib.BrumerStark.rayClassMonoidAut`,
  `Lib.BrumerStark.rayDualModule`: the ray class monoid (group) `Cl^{q}(H)` modulo `q 𝓞_H`
  (trivial infinite part), the covariant `Gal(H/F)`-action `[J] ↦ [σ(J)]`, and its contragredient
  Pontryagin dual `Cl^{q}(H)^∨ = Hom(Cl^{q}(H), ℚ/ℤ)` as a `ℤ[Gal(H/F)]`-module.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra

namespace Lib.BrumerStark

/-! ### Smoothed `L`-values at `s = 0` -/

/-- `IsSmoothedLValueAtZero F H S q χ z` says `z = L_{S,{q}}(χ, 0)` for a character
`χ : Gal(H/F) →* ℂˣ` (Dasgupta–Kakde–Silliman–Wang, `arXiv:2310.16399v1`, eqs. (1)–(2); Dasgupta–
Kakde, *Ann. of Math.* **197** (2023), §1). There are `frob : HeightOneSpectrum (𝓞 F) → Gal(H/F)`
and `L : ℂ → ℂ` such that:
* `frob v` is an arithmetic Frobenius (`σ(x) ≡ x^{Nv} (mod Q)`) at every prime `Q` of `H` above
  every `v ∉ S`;
* for `Re s > 1`, `L s` is the Euler product `∏_{v ∉ S} (1 - χ(frob v) Nv^{-s})⁻¹`;
* `L` is complex differentiable on `ℂ ∖ {1}`;
* `z = L 0 · (1 - χ(frob q) Nq)`.

When `S` contains the primes ramified in `H / F` and `q ∉ S`, `frob v` is unique for `v ∉ S`, and
`L` is unique on `ℂ ∖ {1}` by the identity theorem, so `z` is determined by `(S, q, χ)`. -/
def IsSmoothedLValueAtZero (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (S : Finset (HeightOneSpectrum (𝓞 F))) (q : HeightOneSpectrum (𝓞 F))
    (χ : (H ≃ₐ[F] H) →* ℂˣ) (z : ℂ) : Prop :=
  ∃ (frob : HeightOneSpectrum (𝓞 F) → (H ≃ₐ[F] H)) (L : ℂ → ℂ),
    (∀ v ∉ S, ∀ (Q : Ideal (𝓞 H)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ x : 𝓞 H,
      RingOfIntegers.mapRingEquiv (frob v).toRingEquiv x - x ^ Ideal.absNorm v.asIdeal ∈ Q) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S} ↦
      (1 - (χ (frob v.1) : ℂ) * (Ideal.absNorm v.1.asIdeal : ℂ) ^ (-s))⁻¹) (L s)) ∧
    DifferentiableOn ℂ L ({1}ᶜ : Set ℂ) ∧
    z = L 0 * (1 - (χ (frob q) : ℂ) * (Ideal.absNorm q.asIdeal : ℂ))

/-! ### Galois action on the class group, complex conjugation, and the minus group ring -/

/-- The action of `σ : Gal(H/F)` on the class group `Cl(H)`: `[𝔞] ↦ [σ(𝔞)]`. -/
def galoisActClassGroup {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (σ : H ≃ₐ[F] H) : ClassGroup (𝓞 H) →* ClassGroup (𝓞 H) :=
  (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMonoidHom

/-- For a totally real field `F` and a CM extension `H / F`, the unique complex conjugation of `H`
viewed as an `F`-algebra automorphism `H ≃ₐ[F] H`. -/
def cmConjAut (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] : H ≃ₐ[F] H :=
  { (NumberField.IsCMField.complexConj H).toRingEquiv with
    commutes' := fun x ↦ by
      refine NumberField.canonicalEmbedding_injective H (funext fun φ ↦ ?_)
      change φ (NumberField.IsCMField.complexConj H (algebraMap F H x)) = φ (algebraMap F H x)
      rw [NumberField.IsCMField.complexEmbedding_complexConj]
      exact RingHom.congr_fun
        (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F H))) x }

@[simp]
theorem cmConjAut_apply (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] (x : H) :
    cmConjAut F H x = star x := rfl

@[simp]
theorem cmConjAut_mul_self (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] :
    cmConjAut F H * cmConjAut F H = 1 :=
  AlgEquiv.ext (NumberField.IsCMField.complexConj_apply_apply (K := H))

/-- The minus group ring `K[G] / (1 + c)` for a commutative ring `K`, finite abelian group `G`,
and element `c ∈ G`. -/
abbrev minusGroupRing (K G : Type*) [CommRing K] [CommGroup G] (c : G) : Type _ :=
  MonoidAlgebra K G ⧸
    Ideal.span {MonoidAlgebra.single (1 : G) (1 : K) + MonoidAlgebra.single c (1 : K)}

/-! ### Zeroth Fitting ideal membership -/

/-- `MemFittingIdealZero R M x` means `x` lies in the zeroth Fitting ideal `Fitt_0^R(M)`:
there is a finite presentation `f : (Fin n → R) →ₗ[R] M` (a surjective `R`-linear map) such
that `x` lies in the ideal of `R` generated by the determinants of `n × n` matrices over `R`
whose rows lie in `ker f`.

Surjectivity of `f` forces `M` to be finitely generated; by Fitting's theorem the ideal of `n × n`
relation determinants is independent of the chosen finite presentation (so `∃` and `∀` presentations
agree), and `det Aᵀ = det A` makes rows vs. columns immaterial. Equivalence in both directions with
`TauCeti.fittingIdeal R M 0` is proved in `Lib.BrumerStark.memFittingIdealZero_iff`. -/
def MemFittingIdealZero (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) : Prop :=
  ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f ∧
    x ∈ Ideal.span {r : R | ∃ (A : Matrix (Fin n) (Fin n) R),
      (∀ i, A i ∈ LinearMap.ker f) ∧ A.det = r}

/-! ### Ray class monoid modulo `q 𝓞_H`, covariant `Gal(H/F)`-action, and contragredient dual -/

/-- The ideal `q 𝓞_H` of `𝓞 H` extended from a finite prime `q` of `F`. -/
def rayIdeal (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) : Ideal (𝓞 H) :=
  Ideal.map (algebraMap (𝓞 F) (𝓞 H)) q.asIdeal

/-- The submonoid of integral ideals of `H` coprime to `q 𝓞_H`. Since `q` is a prime of `𝓞 F`
and `𝓞 H / 𝓞 F` is integral, `q 𝓞_H ≠ ⊤`, so `J ⊔ q 𝓞_H = ⊤` automatically forces `J ≠ ⊥`. -/
def integralIdealsPrimeToRay (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Submonoid (Ideal (𝓞 H)) where
  carrier := {J | J ⊔ rayIdeal F H q = ⊤}
  one_mem' := by simp [Ideal.one_eq_top]
  mul_mem' {I J} hI hJ := by
    change I ⊔ rayIdeal F H q = ⊤ at hI
    change J ⊔ rayIdeal F H q = ⊤ at hJ
    change I * J ⊔ rayIdeal F H q = ⊤
    rw [← Ideal.isCoprime_iff_sup_eq] at hI hJ ⊢
    exact hI.mul_left hJ

private lemma mul_sub_one_mem {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b - 1 ∈ I) : a * b - 1 ∈ I := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact I.add_mem (I.mul_mem_left a hb) ha

/-- The ray-class congruence modulo `q 𝓞_H` on integral ideals of `H` coprime to `q 𝓞_H`:
`J₁ ~ J₂` iff `(a) · J₁ = (b) · J₂` for some `a, b ∈ 1 + q 𝓞_H`.

Because `q 𝓞_H ≠ ⊤`, `a - 1 ∈ q 𝓞_H` automatically forces `a ≠ 0` and `(a) ⊔ q 𝓞_H = ⊤`; by the
Chinese Remainder Theorem, writing a principal fractional ideal `α ≡ 1 (mod q 𝓞_H)` as `α = a / b`
with `a, b ∈ 1 + q 𝓞_H` shows this agrees with the usual quotient `I^{q 𝓞_H} / P_{q 𝓞_H, 1}`. -/
def rayClassCon (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) : Con (integralIdealsPrimeToRay F H q) where
  r J₁ J₂ := ∃ a b : 𝓞 H, a - 1 ∈ rayIdeal F H q ∧ b - 1 ∈ rayIdeal F H q ∧
    Ideal.span {a} * J₁.1 = Ideal.span {b} * J₂.1
  iseqv :=
    { refl := fun _ ↦ ⟨1, 1, by simp, by simp, rfl⟩
      symm := fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.symm⟩
      trans := fun ⟨a₁, b₁, ha₁, hb₁, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, h₂⟩ ↦
        ⟨a₂ * a₁, b₁ * b₂, by exact mul_sub_one_mem ha₂ ha₁, by exact mul_sub_one_mem hb₁ hb₂,
          by
            rw [← Ideal.span_singleton_mul_span_singleton,
              ← Ideal.span_singleton_mul_span_singleton, mul_assoc, h₁, mul_left_comm, h₂,
              mul_assoc]⟩ }
  mul' := fun ⟨a₁, b₁, ha₁, hb₁, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, h₂⟩ ↦
    ⟨a₁ * a₂, b₁ * b₂, by exact mul_sub_one_mem ha₁ ha₂, by exact mul_sub_one_mem hb₁ hb₂,
      by
        change Ideal.span {a₁ * a₂} * (_ * _) = Ideal.span {b₁ * b₂} * (_ * _)
        rw [← Ideal.span_singleton_mul_span_singleton,
          ← Ideal.span_singleton_mul_span_singleton, mul_mul_mul_comm, h₁, h₂,
          mul_mul_mul_comm]⟩

/-- The ray class monoid modulo `q 𝓞_H` (with trivial infinite part), constructed directly as a
`Con` quotient of integral ideals so that `AxiomDefs` needs only Mathlib. Every element is in fact
invertible, so `RayClassMonoid F H q` is a finite abelian group — canonically isomorphic to
`TauCeti`'s `RayClassGroup (smoothingModulus F H q)` via `rayClassMonoidEquivRayClassGroup` in
`Lib.BrumerStark.Stickelberger` — and hence its monoid homomorphisms into `ℚ/ℤ` are exactly its
group characters. When `q` is unramified in `H / F` and `H` is CM (totally complex),
`q 𝓞_H = ∏_{Q ∣ q} Q` is squarefree and `H` has no real places, so `RayClassMonoid F H q` is
canonically Dasgupta–Kakde's `Cl^{q}(H)`. -/
abbrev RayClassMonoid (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Type _ :=
  (rayClassCon F H q).Quotient

private theorem map_ringOfIntegers_rayIdeal {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom (rayIdeal F H q) =
      rayIdeal F H q := by
  rw [rayIdeal, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x ↦ Subtype.ext (σ.commutes (x : F))

/-- Covariant action of `σ : H ≃ₐ[F] H` on integral ideals of `H` coprime to `q 𝓞_H`. -/
def mapIntegralIdealsPrimeToRay {F H : Type} [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    integralIdealsPrimeToRay F H q →* integralIdealsPrimeToRay F H q where
  toFun I :=
    let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
    ⟨Ideal.map eO.toRingHom I.1, by
      have hI : I.1 ⊔ rayIdeal F H q = ⊤ := I.2
      change Ideal.map eO.toRingHom I.1 ⊔ rayIdeal F H q = ⊤
      rw [← map_ringOfIntegers_rayIdeal q σ, ← Ideal.map_sup, hI, Ideal.map_top]⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top])
  map_mul' I J := Subtype.ext (Ideal.map_mul _ _ _)

/-- Covariant action of `σ : H ≃ₐ[F] H` on `RayClassMonoid F H q`, sending `[J]` to `[σ(J)]`. -/
def rayClassMonoidAut {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H) :
    RayClassMonoid F H q →* RayClassMonoid F H q :=
  let eO := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  (rayClassCon F H q).lift ((rayClassCon F H q).mk'.comp (mapIntegralIdealsPrimeToRay q σ))
    fun {J₁ J₂} ⟨a, b, ha, hb, h⟩ ↦ (rayClassCon F H q).eq.mpr
      ⟨eO a, eO b,
        by
          rw [← map_one eO, ← map_sub, ← map_ringOfIntegers_rayIdeal q σ]
          exact Ideal.mem_map_of_mem eO.toRingHom ha,
        by
          rw [← map_one eO, ← map_sub, ← map_ringOfIntegers_rayIdeal q σ]
          exact Ideal.mem_map_of_mem eO.toRingHom hb,
        by
          change Ideal.span {eO.toRingHom a} * Ideal.map eO.toRingHom J₁.1 =
            Ideal.span {eO.toRingHom b} * Ideal.map eO.toRingHom J₂.1
          rw [← Set.image_singleton, ← Ideal.map_span, ← Set.image_singleton, ← Ideal.map_span,
            ← Ideal.map_mul, ← Ideal.map_mul, h]⟩

@[simp]
theorem rayClassMonoidAut_mk {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H)
    (I : integralIdealsPrimeToRay F H q) :
    rayClassMonoidAut q σ ((rayClassCon F H q).mk' I) =
      (rayClassCon F H q).mk' (mapIntegralIdealsPrimeToRay q σ I) :=
  Con.lift_mk' _ I

theorem rayClassMonoidAut_one {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) :
    rayClassMonoidAut q (1 : H ≃ₐ[F] H) = MonoidHom.id _ :=
  Con.hom_ext <| MonoidHom.ext fun J ↦ by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, rayClassMonoidAut_mk]
    congr 1
    apply Subtype.ext
    change Ideal.map (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom J.1 = J.1
    rw [show (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom =
        RingHom.id (𝓞 H) from RingHom.ext fun _ ↦ Subtype.ext rfl, Ideal.map_id]

theorem rayClassMonoidAut_mul {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) (σ τ : H ≃ₐ[F] H) :
    rayClassMonoidAut q (σ * τ) = (rayClassMonoidAut q σ).comp (rayClassMonoidAut q τ) :=
  Con.hom_ext <| MonoidHom.ext fun J ↦ by
    simp only [MonoidHom.comp_apply, rayClassMonoidAut_mk]
    congr 1
    apply Subtype.ext
    change Ideal.map _ J.1 = Ideal.map _ (Ideal.map _ J.1)
    rw [Ideal.map_map]
    congr 1

/-- Contragredient `Gal(H/F)`-representation on the Pontryagin dual
`Additive (RayClassMonoid F H q) →+ AddCircle (1 : ℚ)`: `(σ • f)(x) = f(σ⁻¹ • x)`. -/
def rayDualRep (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (q : HeightOneSpectrum (𝓞 F)) :
    Representation ℤ (H ≃ₐ[F] H)
      (Additive (RayClassMonoid F H q) →+ AddCircle (1 : ℚ)) where
  toFun σ :=
    (AddMonoidHom.mk'
      (fun f : Additive (RayClassMonoid F H q) →+ AddCircle (1 : ℚ) ↦
        f.comp (rayClassMonoidAut q σ⁻¹).toAdditive)
      (fun _ _ ↦ rfl)).toIntLinearMap
  map_one' := by
    apply LinearMap.ext; intro f; apply AddMonoidHom.ext; intro x
    show f (Additive.ofMul (rayClassMonoidAut q (1 : H ≃ₐ[F] H)⁻¹ (Additive.toMul x))) = f x
    rw [inv_one, rayClassMonoidAut_one, MonoidHom.id_apply]
    rfl
  map_mul' σ τ := by
    apply LinearMap.ext; intro f; apply AddMonoidHom.ext; intro x
    show f (Additive.ofMul (rayClassMonoidAut q (σ * τ)⁻¹ (Additive.toMul x))) =
      f (Additive.ofMul (rayClassMonoidAut q τ⁻¹ (rayClassMonoidAut q σ⁻¹ (Additive.toMul x))))
    rw [mul_inv_rev, rayClassMonoidAut_mul, MonoidHom.comp_apply]

/-- The contragredient Pontryagin dual `Cl^{q}(H)^∨` as a `ℤ[Gal(H/F)]`-module. -/
abbrev rayDualModule (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (q : HeightOneSpectrum (𝓞 F)) : Type _ :=
  (rayDualRep F H q).asModule

end Lib.BrumerStark
