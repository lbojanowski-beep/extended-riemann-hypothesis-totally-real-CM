module

public import TauCeti.RingTheory.MvPolynomial.JetPairing
import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.NumberTheory.Padics.Complex.Basic
public import New.Derivatives.Field.GeneralWeilData
public import Lib.CM.ConjugateCurve
public import Lib.ClassField.Places.ValuationSubrings
public import Lib.General.Algebra.IntegralPowerSeries
public import Lib.Weil.Construction.ThetaDictionary
import Lib.Adelic.Adeles.StrongApproximation
public import Lib.CM.ChowlaSelberg -- shake: keep (needed public by an exposed definition)
import Lib.CM.Integrality.TorsionValues
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.Cohomology.Etale.Basic
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Weil.Construction.FourierInversion

/-!
# Scale of theta Taylor series, tight frames, jet series along lines

Let `P` be parameters, `d = P.d` and `K = ℚ(i√d)`. The file fixes the scale at which Taylor series
of theta functions are taken, and it builds theta functions from tight frames. For a space `V` with
all signs `1` and `f` in `New.Space.finitePart`, the function `New.Space.entireTheta f` is entire on
`ℂ^(places × n)`. A tight frame of length `M` is a finite family of vectors `y` of the lattice `𝔞₀`,
counted with multiplicities, such that `∑ y, (y† z) y = M z` for all `z` in `ℂ^places`, where `y`
stands for the vector of its images `τ y` under the CM type and `y† z = ∑ τ, conj (τ y) * z τ`.

## Main definitions and results

* `New.Parameters.areaScale` is `√(2π / √d)`, and `New.Parameters.periodFactor` is `vacuumRoot`
  divided by the unit of `New.CMLattice.chowla_selberg`.
* `New.Parameters.jetScale`: the scale `periodFactor * areaScale / cmPeriod`.
* `New.Parameters.isTightFrame_pow`: the powers of a primitive `q₁`-th root of unity are a tight
  frame of length `q₁`.
* `New.Space.taylor_line_eq_subst_jetSeries`: the Taylor series of `z ↦ entireTheta f (a • z)` on
  the line spanned by a vector `v` is the restriction of `jetSeries V a f`.
* `New.Parameters.IsResolutionProduct`: the theta functions of the rational translates of a vector
  are products of translated entire functions of linear forms; `IsResolutionProduct.theta_translate`
  and `IsResolutionProduct.jetSeries_translate` give their theta values and Taylor series.
* `New.Parameters.exists_isResolutionProduct_of_isTightFrame`: a product of monomial sections,
  pulled back along a tight frame, is the theta function of a vector with integral values.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`. The CM field `E = P.E s` is generated over `K` by a primitive `q₁`-th root
  of unity `ζ`, `q₁ = P.q₁ s`, and `Φ τ : E →+* ℂ` is the embedding of its CM type at the infinite
  place `τ`.
* `New.finiteImage`: for a family `γ` in `E`, the finite adeles `α⁻¹ γ k`, with `α = P.α s` the
  idele of the fractional ideal `𝔞₀`; so `finiteImage id y ∈ Ô E` says that `y` lies in
  `𝔞₀ = E ∩ α Ô`.
* `New.PadicPlace`: a `p`-adic place of `ℂ`, that is, a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`.
* `New.Space.entireTheta`: for `f` in the space `𝒮 V` of a hermitian space `V`, the function
  `y ↦ θ(ϱ(y) f) exp(|y|²/2)` of a real vector `y` in Fock coordinates, with `θ` the theta
  functional `V.θ` and `ϱ` the Heisenberg representation `V.ϱ`.
* `finVec x`: the adelic vector with finite part `α x` and real part zero. So
  `V.ϱ (finVec (finiteImage γ)) f` is the translate of `f` by the finite image of `γ`.
* `New.CMLattice`: a lattice `C.Λ` in `ℂ`, stable under the integers of `K`, with a marked point of
  order two. Its hermitian form is `C.hermitianForm l z = (π / A) * conj l * z`, with `A = C.area`
  the area of a period parallelogram, and `C.twistedTranslate m l g` is the translate
  `z ↦ g (z + l)` times the Gaussian factor of the form `m • C.hermitianForm`. A section of degree
  `m` is multiplied by `C.multiplier l ^ m` under this translation for `l` in `C.Λ`, where
  `C.multiplier l` is a number of absolute value one.
* `pullForm φ B`: the pull-back `(u, v) ↦ B (φ u) (φ v)` of a form along a linear map `φ`.
* `New.Space.jetSeries`: the series whose coefficient of `z ^ k` is `a ^ |k| / k!` times the theta
  functional of `v ⊗ f`, where `v` is the Fock vector of the monomial `z ^ k`.

## Relation to the literature

A product of monomial sections of a CM curve, pulled back along a tight frame at scale `a / δ̄`, for
an integer `δ` of `K` and a point `a` of the lattice of the curve, is the theta function of a vector
of the finite part, by Fourier inversion. The theta value and the jet series of each rational
translate are the products of those of the translated sections. The values of the vector are
products of torsion values of monomials, so they are integral at every `p`-adic place. Eutactic
stars (sets of vectors that form a tight frame), the isogeny formula for theta functions and
integrality via torsion values are known from the literature. Related work: Conway–Sloane,
Low-dimensional lattices V, 1989; Finis, Divisibility of anticyclotomic L-functions and theta
functions with CM, 2006; Mumford, On the equations defining abelian varieties I, 1966.
-/

@[expose] public section

open MvPolynomial (jetPairing jetPairing_eq_sum jetPairing_monomial jetPairing_mul_X
  map_jetPairing)
open New New.IsTightFrame New.Space

noncomputable section

/-! ## The CM curve and the constants fixing the scale -/

section PeriodDefs

open Real NeZero

namespace New.General.Parameters

variable (P : Parameters) (s : ℕ)

/-- The curve `𝓔 = ℂ / Ω₀ 𝓞_K`: a chosen CM lattice that is a complex multiple of `𝓞_K`.
See `latticeModule_cmCurve`. -/
def cmCurve : CMLattice P.d :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose

/-- The period of `K`: a nonzero complex number `Ω₀`, fixed once, such that the lattice of `cmCurve`
is `Ω₀ 𝓞_K`. See `latticeModule_cmCurve`. -/
def cmPeriod : ℂˣ :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose

variable {P} in
/-- The lattice of the CM curve `cmCurve` is `Ω₀ 𝓞_K`, the multiple by `Ω₀` of the unit ideal of
`K = ℚ(i√d)`. -/
lemma latticeModule_cmCurve :
    P.cmCurve.latticeModule = QuadField.scaledIdeal P.d (P.cmPeriod, 1) :=
  (QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (d := P.d) 1).choose_spec.choose_spec

/-- The number `u` chosen in the Chowla–Selberg formula `CMLattice.chowla_selberg` for
`cmCurve`. See `norm_iota_chowlaSelbergUnit` and `area_mul_norm_chowlaSelbergUnit_sq`. -/
def chowlaSelbergUnit : ℂ := P.cmCurve.chowla_selberg.choose

lemma norm_iota_chowlaSelbergUnit (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ P.chowlaSelbergUnit‖ = 1 :=
  P.cmCurve.chowla_selberg.choose_spec.1 p

/-- The Chowla–Selberg formula for the conjugates of `cmCurve`: for every automorphism `σ` of `ℂ`
over `K`, the area of the lattice conjugate by `σ`, times `‖σ u‖²` for `u = chowlaSelbergUnit`, is
`π exp(c) 2π / √d`, where `c = chowlaSelbergConst d = γ - Re L'/L(1, χ_K)`. -/
lemma area_mul_norm_chowlaSelbergUnit_sq (σ : Gal(ℂ/P.K)) :
    (P.cmCurve.galConjugate σ).area * ‖σ P.chowlaSelbergUnit‖ ^ 2 =
      π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d) :=
  P.cmCurve.chowla_selberg.choose_spec.2 σ

/-- The number `√(2π / √d)`, as a unit of `ℂ`. -/
def areaScale : ℂˣ := Units.mk0 √(2 * π / √P.d) (by simp [pi_nonneg, ne])

/-- The quotient of `vacuumRoot` by `chowlaSelbergUnit`. Here `vacuumRoot` is `(chiFin α)⁻¹ ^ (1/f)`
with the principal branch of the complex power, `f` is the number of infinite places of `E`, and
`chiFin` is the character `x ↦ υ(x) |x| ^ (-1/2)` of the finite ideles, `υ` the splitting character
of the Weil data. The denominator is a unit at every `p`-adic place of `ℂ`, so the two numbers have
the same absolute value there. -/
def periodFactor : ℂ := P.vacuumRoot s / P.chowlaSelbergUnit

/-- The number `periodFactor * √(2π / √d) / Ω₀`. Taylor series of theta functions are taken at
multiples of this scale. -/
def jetScale : ℂ := P.periodFactor s * P.areaScale / P.cmPeriod

end New.General.Parameters

end PeriodDefs

/-!
## The lattice `𝔞₀` and the powers of `ζ`

The ideal `𝔞₀ conj 𝔞₀` is the inverse different of `E / K`. In comments `α` is the idele of `𝔞₀`,
and `P'(ζ)` is `relDifferentGen`, the value at `ζ` of the derivative of the `q₁`-th cyclotomic
polynomial, which generates the different.
-/

section TightFrameExists

open Finset ComplexConjugate NumberField

namespace New.General

/-- Taking each vector of a tight frame `k` times as often multiplies its length by `k`. -/
lemma _root_.New.IsTightFrame.mul_left_general {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I] {w : I → E}
    {m : I → ℕ} {M : ℕ} (h_frame : IsTightFrame w m M) (k : ℕ) :
    IsTightFrame w (fun i : I ↦ k * m i) (k * M) := by
  refine ⟨h_frame.finiteImage_mem, fun σ τ ↦ ?_⟩
  simp only [Nat.cast_mul, mul_assoc, ← mul_sum, h_frame.sum_mul_conj, mul_ite, mul_zero]

namespace Parameters

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [ι : PadicPlace p]

/-- The finite image of `x` in `E` is the adele `α⁻¹ x`, with `α = P.α s` the idele of `𝔞₀`. -/
lemma finiteImage_id_eq_inv_alpha_mul (x : P.E s) :
    finiteImage id x = (P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x := rfl

omit [PadicPlace p] in
/-- If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` lies over `𝔇(E/K)`
(`𝔇(E/K) ≤ (P'(ζ))`), then the trace of `z` from `E` to `K` is an integer of `K`. -/
lemma exists_coe_eq_trace_of_isIntegral {z : P.E s}
    (hz : IsIntegral ℤ (z * (P.relDifferentGen s).val)) :
    ∃ c : 𝓞 P.K, (c : P.K) = Algebra.trace P.K (P.E s) z := by
  have hD_bot : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≠ ⊥ := differentIdeal_ne_bot
  have h_le : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ Ideal.span {P.relDifferentGen s} :=
    P.differentIdeal_K_E_le_span_relDifferentGen
  have h_dvd : Ideal.span {P.relDifferentGen s} ∣ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) :=
    Ideal.dvd_iff_le.2 h_le
  have hz_Ô : algebraMap (P.E s) (𝔸f (P.E s)) (z * (P.relDifferentGen s).val) ∈ Ô (P.E s) :=
    algebraMap_mem_Ô.2 hz
  refine exists_coe_eq_trace_of_mul_diffKIdele_mem (mem_Ô.2 fun w ↦ ?_)
  have h_mult : multiplicity w.asIdeal (Ideal.span {P.relDifferentGen s}) ≤
      multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) :=
    (Ideal.finiteMultiplicity w.isPrime.ne_top hD_bot).pow_dvd_iff_le_multiplicity.1
      ((pow_multiplicity_dvd _ _).trans h_dvd)
  have hv_rel : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val w) =
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.span {P.relDifferentGen s}) : ℤ)) := by
    have hv1 : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val w) =
        w.valuation (P.E s) (P.relDifferentGen s).val := by simp
    rw [hv1, NumberField.RingOfIntegers.coe_eq_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      w.intValuation_eq_exp_neg_multiplicity
        (fun h ↦ P.relDifferentGen_ne_zero s (congrArg Subtype.val h))]
  have hv_le : Valued.v ((P.diffKIdele s).val w) ≤
      Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val w) := by
    rw [v_diffKIdele_apply, hv_rel, WithZero.exp_le_exp]
    omega
  calc Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) z * (P.diffKIdele s).val) w)
      = Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) z w) * Valued.v ((P.diffKIdele s).val w) := by
          rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul]
    _ ≤ Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) z w) *
          Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (P.relDifferentGen s).val w) :=
          mul_le_mul' le_rfl hv_le
    _ = Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (z * (P.relDifferentGen s).val) w) := by
          rw [map_mul, IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul]
    _ ≤ 1 := mem_Ô.1 hz_Ô w

omit [PadicPlace p] in
/-- Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles
`finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E`
of integral adeles. Then the hermitian product `∑ τ, Φ τ x * conj (Φ τ y)` lies in `quadInt d`, the
ring of integers of `K` inside `ℂ`. -/
lemma sum_mul_conj_mem_quadInt {x y : P.E s} (hx : finiteImage id x ∈ Ô (P.E s))
    (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ y) ∈ quadInt P.d := by
  have h_mem : algebraMap (P.E s) (𝔸f (P.E s)) (x * star y) * (P.diffKIdele s).val ∈ Ô (P.E s) := by
    simpa [map_mul, star_algebraMap_finAdele] using
      mul_star_mul_diffKIdele_mem (P := P) (s := s)
        (x := algebraMap (P.E s) (𝔸f (P.E s)) x)
        (y := algebraMap (P.E s) (𝔸f (P.E s)) y)
        (by simpa [finiteImage_id_eq_inv_alpha_mul] using hx)
        (by simpa [finiteImage_id_eq_inv_alpha_mul] using hy)
  obtain ⟨c, hc⟩ := exists_coe_eq_trace_of_mul_diffKIdele_mem h_mem
  exact ⟨c, show ((c : P.K) : ℂ) = _ by simp [hc, coe_trace_eq_sum]⟩

open scoped Classical in
omit [PadicPlace p] in
/-- The image of the local idele `α` of `𝔞₀` under the extension of an embedding `φ : E →+* ℂ_[p]`
to the finite adeles: it is `(adeleExtension φ diffKIdele)⁻¹` if the prime of `E` induced by `φ`
divides `betaKInE = (1 + √-d) / 2`, and `1` otherwise. -/
lemma adeleExtension_alpha (φ : P.E s →+* ℂ_[p]) :
    New.adeleExtension φ (P.α s).val =
      (if P.betaKInE s ∈ (placeOfEmb φ).asIdeal then
        (New.adeleExtension φ (P.diffKIdele s).val)⁻¹ else 1) := by
  let e : ℂ_[p] := New.adeleExtension φ (idem {w | P.betaKInE s ∈ w.asIdeal})
  have h_inv : New.adeleExtension φ (P.diffKIdele s)⁻¹.val =
      (New.adeleExtension φ (P.diffKIdele s).val)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h_expand : New.adeleExtension φ (P.α s).val =
      e * (New.adeleExtension φ (P.diffKIdele s).val)⁻¹ + (1 - e) := by
    change New.adeleExtension φ (idem {w | P.betaKInE s ∈ w.asIdeal} * (P.diffKIdele s)⁻¹.val +
        (1 - idem {w | P.betaKInE s ∈ w.asIdeal})) = _
    rw [map_add, map_mul, map_sub, map_one, h_inv]
  rw [h_expand]
  split_ifs with h_mem <;> simp [e, New.adeleExtension, h_mem]

private lemma normal_E_aux (P : Parameters) (s : ℕ) : Normal ℚ (P.E s) := by
  have : Normal ℚ P.K := IsGalois.to_normal
  have : Normal ℚ P.M' := P.isGalois_M'.to_normal
  have : Normal ℚ (P.F₁ s) := IsGalois.to_normal
  have : Normal ℚ (P.N_field s) := IntermediateField.normal_sup (F := ℚ) (K := ℂ) P.M' (P.F₁ s)
  exact IntermediateField.normal_sup (F := ℚ) (K := ℂ) P.K (P.N_field s)

private lemma exists_galEquiv_phi_eq (u τ : P.Φ s) :
    ∃ σ : P.E s ≃ₐ[P.K] P.E s, ∀ x : P.E s, Φ u x = Φ τ (σ x) := by
  have : Normal ℚ (P.E_field s) := normal_E_aux P s
  let liftHom (v : P.Φ s) : P.E s →ₐ[P.K] P.E s :=
    { toRingHom := (P.phiAlgHom s v).toRingHom.codRestrict (P.E_field s).toSubring fun x ↦ by
        have hmem : ((P.phiAlgHom s v).restrictScalars ℚ) x ∈
            IntermediateField.normalClosure ℚ (P.E_field s) ℂ :=
          AlgHom.fieldRange_le_normalClosure (K := P.E_field s)
            ((P.phiAlgHom s v).restrictScalars ℚ) ⟨x, rfl⟩
        rwa [IntermediateField.normalClosure_of_normal (P.E_field s)] at hmem
      commutes' := fun x ↦ Subtype.ext (P.phi_algebraMap s v x) }
  let liftEquiv (v : P.Φ s) : P.E s ≃ₐ[P.K] P.E s :=
    AlgEquiv.ofBijective (liftHom v)
      ⟨(liftHom v).injective,
        (LinearMap.injective_iff_surjective (f := (liftHom v).toLinearMap)).1 (liftHom v).injective⟩
  let σ : P.E s ≃ₐ[P.K] P.E s := (liftEquiv u).trans (liftEquiv τ).symm
  refine ⟨σ, fun x ↦ ?_⟩
  have h1 : ((liftEquiv τ (σ x) : P.E s) : ℂ) = ((liftEquiv u x : P.E s) : ℂ) := by
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  exact (show ((liftEquiv u x : P.E s) : ℂ) = Φ u x from rfl) ▸
    (show ((liftEquiv τ (σ x) : P.E s) : ℂ) = Φ τ (σ x) from rfl) ▸ h1.symm

private lemma coe_gal_eq (g : P.E s ≃ₐ[P.K] P.E s) (a : 𝓞 (P.E s)) :
    ((galRestrict (𝓞 P.K) P.K (P.E s) (𝓞 (P.E s)) g a : 𝓞 (P.E s)) : P.E s) = g (a : P.E s) := by
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap]
  exact algebraMap_galRestrict_apply (𝓞 P.K) g a

private lemma coe_gal_symm_eq (g : P.E s ≃ₐ[P.K] P.E s) (a : 𝓞 (P.E s)) :
    (((galRestrict (𝓞 P.K) P.K (P.E s) (𝓞 (P.E s)) g).symm a : 𝓞 (P.E s)) : P.E s) =
      g.symm (a : P.E s) := by
  apply g.injective
  rw [← coe_gal_eq g, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

private lemma mem_differentIdeal_K_E_galEquiv (σ : P.E s ≃ₐ[P.K] P.E s) (x : 𝓞 (P.E s)) :
    galRestrict (𝓞 P.K) P.K (P.E s) (𝓞 (P.E s)) σ x ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ↔
      x ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
  let σ₀ := galRestrict (𝓞 P.K) P.K (P.E s) (𝓞 (P.E s)) σ
  have h_comm (g : P.E s ≃ₐ[P.K] P.E s) :
      (algebraMap P.K (P.E s)).comp (RingEquiv.refl P.K : P.K ≃+* P.K).toRingHom =
        g.toRingEquiv.toRingHom.comp (algebraMap P.K (P.E s)) :=
    RingHom.ext fun k ↦ (g.commutes k).symm
  have htr_mem (g : P.E s ≃ₐ[P.K] P.E s) {y : P.E s}
      (hy : y ∈ Submodule.traceDual (𝓞 P.K) P.K (1 : Submodule (𝓞 (P.E s)) (P.E s))) :
      g y ∈ Submodule.traceDual (𝓞 P.K) P.K (1 : Submodule (𝓞 (P.E s)) (P.E s)) := by
    rw [Submodule.mem_traceDual_iff_isIntegral] at hy ⊢
    intro u hu
    obtain ⟨v, rfl⟩ := Submodule.mem_one.1 hu
    let v' : 𝓞 (P.E s) := (galRestrict (𝓞 P.K) P.K (P.E s) (𝓞 (P.E s)) g).symm v
    have hv' : ((v' : 𝓞 (P.E s)) : P.E s) ∈ (1 : Submodule (𝓞 (P.E s)) (P.E s)) :=
      Submodule.mem_one.2 ⟨v', rfl⟩
    have h_int := hy ((v' : 𝓞 (P.E s)) : P.E s) hv'
    rw [Algebra.traceForm_apply] at h_int ⊢
    have h_eq : Algebra.trace P.K (P.E s) (g y * ((v : 𝓞 (P.E s)) : P.E s)) =
        Algebra.trace P.K (P.E s) (y * ((v' : 𝓞 (P.E s)) : P.E s)) := by
      have hg_v' : g ((v' : 𝓞 (P.E s)) : P.E s) = (v : 𝓞 (P.E s)) := by
        rw [coe_gal_symm_eq g v, AlgEquiv.apply_symm_apply]
      rw [← hg_v', ← map_mul]
      exact (Algebra.trace_eq_of_equiv_equiv (RingEquiv.refl P.K) g.toRingEquiv (h_comm g) _).symm
    rwa [h_eq]
  have _ : IsScalarTower (𝓞 P.K) P.K (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (𝓞 P.K) (𝓞 (P.E s)) (P.E s) := IsScalarTower.of_algebraMap_eq' rfl
  have hcoe (a : 𝓞 (P.E s)) : a ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ↔
      (a : P.E s) ∈ IsLocalization.coeSubmodule (P.E s) (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) :=
    ⟨fun h ↦ (IsLocalization.mem_coeSubmodule (P.E s) _).2 ⟨a, h, rfl⟩,
     fun h ↦ by
       obtain ⟨b, hb, hba⟩ := (IsLocalization.mem_coeSubmodule (P.E s) _).1 h
       exact NumberField.RingOfIntegers.coe_injective hba ▸ hb⟩
  rw [hcoe, hcoe, _root_.coeSubmodule_differentIdeal (𝓞 P.K) P.K,
    Submodule.mem_div_iff_forall_mul_mem, Submodule.mem_div_iff_forall_mul_mem]
  have hσ_coe : ((σ₀ x : 𝓞 (P.E s)) : P.E s) = σ (x : P.E s) := coe_gal_eq σ x
  constructor
  · intro h y hy
    have h1 := h (σ y) (htr_mem σ hy)
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 h1
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hb
    refine Submodule.mem_one.2 ⟨σ₀.symm b, ?_⟩
    change ((σ₀.symm b : 𝓞 (P.E s)) : P.E s) = (x : P.E s) * y
    rw [coe_gal_symm_eq σ b, hb, hσ_coe, map_mul, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply]
  · intro h y hy
    have h1 := h (σ.symm y) (htr_mem σ.symm hy)
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 h1
    rw [← NumberField.RingOfIntegers.coe_eq_algebraMap] at hb
    refine Submodule.mem_one.2 ⟨σ₀ b, ?_⟩
    change ((σ₀ b : 𝓞 (P.E s)) : P.E s) = ((σ₀ x : 𝓞 (P.E s)) : P.E s) * y
    rw [coe_gal_eq σ b, hb, map_mul, AlgEquiv.apply_symm_apply, hσ_coe]

omit [PadicPlace p] in
private lemma norm_adeleExtension_diffKIdele_eq_of_not_mem_mul (φ : P.E s →+* ℂ_[p])
    (d : 𝓞 (P.E s)) (hd_mem : d ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)))
    (hd_not : d ∉ (placeOfEmb φ).asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s))) :
    ‖New.adeleExtension φ (P.diffKIdele s).val‖ = ‖φ (d : P.E s)‖ := by
  let w : FinPlace (P.E s) := placeOfEmb φ
  have hd_ne : d ≠ 0 := fun h0 ↦ hd_not (by simp [h0])
  have h_span_ne : Ideal.span {d} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hd_ne
  obtain ⟨K, hK⟩ := Ideal.dvd_span_singleton.2 hd_mem
  have hK_not_dvd : ¬ w.asIdeal ∣ K := by
    intro ⟨L, hL⟩
    apply hd_not
    have h_le : Ideal.span {d} ≤ w.asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
      rw [hK, hL, mul_left_comm]
      exact Ideal.mul_mono_right Ideal.mul_le_left
    exact h_le (Ideal.subset_span (Set.mem_singleton d))
  have hfin : FiniteMultiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s)) * K) :=
    Ideal.finiteMultiplicity w.isPrime.ne_top (hK ▸ h_span_ne)
  have hmult : multiplicity w.asIdeal (Ideal.span {d}) =
      multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) := by
    have h_eq0 : multiplicity w.asIdeal K = 0 := multiplicity_eq_zero_of_not_dvd hK_not_dvd
    rw [hK, multiplicity_mul w.prime hfin, h_eq0, add_zero]
  have hv_d : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (d : P.E s) w) =
      WithZero.exp (-(multiplicity w.asIdeal (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℤ)) := by
    have hv1 : Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (d : P.E s) w) =
        w.valuation (P.E s) (d : P.E s) := by simp
    rw [hv1, NumberField.RingOfIntegers.coe_eq_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      w.intValuation_eq_exp_neg_multiplicity hd_ne, hmult]
  have hv_eq : Valued.v ((P.diffKIdele s).val w) =
      Valued.v (algebraMap (P.E s) (𝔸f (P.E s)) (d : P.E s) w) := by
    rw [v_diffKIdele_apply, hv_d]
  have hnorm := (norm_adeleExtension_eq_iff (σ := φ)
    (algebraMap (P.E s) (𝔸f (P.E s)) (d : P.E s))).2 hv_eq
  simpa [New.adeleExtension_algebraMap] using hnorm

/-- At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `vacuumRoot` is inverse to that of the
finite idele `α = P.α s` of the Weil data at the place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`, for
every `τ` in the CM type. -/
lemma norm_iota_vacuumRoot (τ : P.Φ s) :
    ‖ιₚ (P.vacuumRoot s)‖ = ‖New.adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  have h_norm_alpha_eq (u : P.Φ s) :
      ‖New.adeleExtension (weightEmbedding ιₚ u) (P.α s).val‖ =
        ‖New.adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ := by
    let φu := weightEmbedding ιₚ u
    let φτ := weightEmbedding ιₚ τ
    have h_fixed (v : P.Φ s) : Φ v (P.betaKInE s).val = quadGen P.d := P.phi_algebraMap s v _
    have h_beta_val (v : P.Φ s) :
        weightEmbedding ιₚ v (P.betaKInE s).val = ιₚ (conj (quadGen P.d)) := by
      have h_star : Φ v (starRingEnd (P.E s) (P.betaKInE s).val) =
          conj (Φ v (P.betaKInE s).val) := by
        change Φ v (star _) = star (Φ v _)
        exact map_star_complex (Φ v) _
      change ιₚ (Φ v (starRingEnd (P.E s) (P.betaKInE s).val)) = _
      rw [h_star, h_fixed]
    have h_beta_iff : P.betaKInE s ∈ (placeOfEmb φu).asIdeal ↔
        P.betaKInE s ∈ (placeOfEmb φτ).asIdeal := by
      rw [mem_placeOfEmb, mem_placeOfEmb]
      change ‖weightEmbedding ιₚ u (P.betaKInE s).val‖ < 1 ↔
        ‖weightEmbedding ιₚ τ (P.betaKInE s).val‖ < 1
      rw [h_beta_val u, h_beta_val τ]
    rw [adeleExtension_alpha φu, adeleExtension_alpha φτ, h_beta_iff]
    split_ifs with h_mem
    · rw [norm_inv, norm_inv]
      congr 1
      obtain ⟨σ, hσ⟩ := exists_galEquiv_phi_eq u τ
      let σ₀ := galRestrict (𝓞 P.K) P.K (P.E s) (𝓞 (P.E s)) σ
      have hφ_comp (x : P.E s) : φu x = φτ (σ x) := by
        have h_star (v : P.Φ s) (y : P.E s) : Φ v (starRingEnd (P.E s) y) = conj (Φ v y) := by
          change Φ v (star y) = star (Φ v y)
          exact map_star_complex (Φ v) y
        simp only [φu, φτ, weightEmbedding, RingHom.comp_apply, h_star, hσ x]
      have h_place (x : 𝓞 (P.E s)) :
          x ∈ (placeOfEmb φu).asIdeal ↔ σ₀ x ∈ (placeOfEmb φτ).asIdeal := by
        rw [mem_placeOfEmb, mem_placeOfEmb]
        change ‖φu (x : P.E s)‖ < 1 ↔ ‖φτ ((σ₀ x : 𝓞 (P.E s)) : P.E s)‖ < 1
        rw [coe_gal_eq σ x, hφ_comp]
      have h_diff_ne : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≠ ⊥ := differentIdeal_ne_bot
      obtain ⟨d, hd_mem, hd_not⟩ :
          ∃ d ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)),
            d ∉ (placeOfEmb φτ).asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
        by_contra! hle
        have heq : (placeOfEmb φτ).asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
            differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := le_antisymm Ideal.mul_le_right hle
        have h1 : (placeOfEmb φτ).asIdeal = 1 := (mul_eq_right₀ h_diff_ne).1 heq
        exact (placeOfEmb φτ).isPrime.ne_top (h1 ▸ Ideal.one_eq_top)
      let d' : 𝓞 (P.E s) := σ₀.symm d
      have hd'_mem : d' ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
        rw [← mem_differentIdeal_K_E_galEquiv σ d']
        simpa [d', σ₀] using hd_mem
      have hd'_not : d' ∉ (placeOfEmb φu).asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
        intro hmem
        apply hd_not
        have him : σ₀ d' ∈ Ideal.map σ₀.toRingHom
            ((placeOfEmb φu).asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s))) :=
          Ideal.mem_map_of_mem _ hmem
        have hmap_sub : Ideal.map σ₀.toRingHom
            ((placeOfEmb φu).asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s))) ≤
            (placeOfEmb φτ).asIdeal * differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
          rw [Ideal.map_mul]
          refine Ideal.mul_mono ?_ ?_
          · rw [Ideal.map_le_iff_le_comap]
            intro x hx
            exact (h_place x).1 hx
          · rw [Ideal.map_le_iff_le_comap]
            intro x hx
            exact (mem_differentIdeal_K_E_galEquiv σ x).2 hx
        exact hmap_sub (by simpa [d', σ₀] using him)
      have hτ := norm_adeleExtension_diffKIdele_eq_of_not_mem_mul φτ d hd_mem hd_not
      have hu := norm_adeleExtension_diffKIdele_eq_of_not_mem_mul φu d' hd'_mem hd'_not
      have hd_coe : φu (d' : P.E s) = φτ (d : P.E s) := by
        rw [hφ_comp, ← coe_gal_eq σ d']
        simp [d', σ₀]
      rw [hu, hτ, hd_coe]
    · rfl
  have h_chi : ‖ιₚ (chiFin (P.α s))‖ =
      ‖New.adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖ ^ Fintype.card (P.Φ s) := by
    simp only [WeilData.norm_map_chiFin, h_norm_alpha_eq, prod_const, card_univ]
  have h_pow : ‖ιₚ (P.vacuumRoot s)‖ ^ Fintype.card (P.Φ s) = ‖ιₚ (chiFin (P.α s))‖⁻¹ := by
    rw [← norm_pow, ← map_pow, vacuumRoot_pow_numInfPlaces, map_inv₀, norm_inv]
  rw [h_chi, ← inv_pow] at h_pow
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) Fintype.card_ne_zero).1 h_pow

/-- At a `p`-adic place `ιₚ` of `ℂ`, the absolute value of `periodFactor` equals that of
`vacuumRoot`. It is the inverse of the absolute value of the idele `P.α s` of the Weil data at the
place of `weightEmbedding ιₚ τ : y ↦ ιₚ (τ ȳ)`. -/
lemma norm_iota_periodFactor (τ : P.Φ s) :
    ‖ιₚ (P.periodFactor s)‖ = ‖adeleExtension (weightEmbedding ιₚ τ) (P.α s).val‖⁻¹ := by
  rw [periodFactor, map_div₀, norm_div, norm_iota_chowlaSelbergUnit, div_one,
    norm_iota_vacuumRoot τ]

/-- For `y` in `𝔞₀` (that is, `α⁻¹ y` is an integral adele) the coefficients
`periodFactor * conj (τ y)` of the linear form `z ↦ periodFactor * y† z` are integral at the
`p`-adic place `ιₚ` of `ℂ`. -/
lemma norm_periodFactor_mul_conj_le_one {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s))
    (τ : P.Φ s) : ‖ιₚ (P.periodFactor s * conj (Φ τ y))‖ ≤ 1 := by
  -- The left side is the absolute value of `α⁻¹ y` at the place of `weightEmbedding ιₚ τ`.
  simpa [finiteImage_id_eq_inv_alpha_mul, norm_iota_periodFactor τ, starRingEnd_apply y] using
    norm_adeleExtension_le_one (weightEmbedding ιₚ τ) hy

variable (P s) in
/-- If the prime `p` does not divide `q₁ = P.q₁ s`, then `periodFactor` is a unit at the `p`-adic
place `ιₚ` of `ℂ`. -/
lemma norm_iota_periodFactor_eq_one (hp : ¬p ∣ P.q₁ s) : ‖ιₚ (P.periodFactor s)‖ = 1 := by
  let φ := weightEmbedding ιₚ (P.tautPlace s)
  have h_not_n₀ : ¬p ∣ P.n₀ := fun h_dvd ↦
    hp ((P.toFieldData.dvd_q₀_of_dvd_n₀ Fact.out h_dvd).mul_right (towerDeg s))
  have hq : ‖((P.n₀ * P.q₁ s : ℕ) : ℂ_[p])‖ = 1 :=
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2
      (mt (Fact.out : p.Prime).dvd_mul.mp (not_or.mpr ⟨h_not_n₀, hp⟩))).norm_natCast_eq_one ℂ_[p]
  have h_le : ‖adeleExtension φ (P.α s).val‖ ≤ 1 := by
    simpa only [map_mul, map_natCast, norm_mul, hq, one_mul] using
      norm_adeleExtension_le_one φ (n₀_mul_q₁_mul_alpha_mem (P := P) (s := s))
  have h_inv : ‖adeleExtension φ (P.α s).val‖⁻¹ ≤ 1 := by
    simpa only [map_units_inv, norm_inv] using
      norm_adeleExtension_le_one φ (inv_alpha_mem (P := P) (s := s))
  rw [norm_iota_periodFactor (P.tautPlace s)]
  exact h_inv.antisymm ((one_le_inv₀ (norm_pos_iff.mpr ((P.α s).isUnit.map _).ne_zero)).2 h_le)

/-- The integers of `P.E s` have integral finite image: for `a` in the ring of integers `𝓞 (P.E s)`,
the finite adele `α⁻¹ a` (`finiteImage id a`) lies in `Ô (P.E s)`. -/
lemma finiteImage_coe_mem (a : 𝓞 (P.E s)) : finiteImage id (a : P.E s) ∈ Ô (P.E s) := by
  rw [finiteImage_id_eq_inv_alpha_mul]
  exact mul_mem inv_alpha_mem (algebraMap_mem_Ô.2 a.isIntegral_coe)

/-! ### Elementary integral tight frame in `𝓞 E` via `ℚ`-`LDLᵀ` on `𝓞 M''` tensored with `ζ ^ j` -/

/-- Every symmetric positive-definite rational matrix `A ∈ Sym_d(ℚ)` decomposes as
`A = ∑ k : Fin d, q k • (u k) (u k)ᵀ` with `0 < q k` and `u k : Fin d → ℚ`. -/
private lemma exists_rat_symm_posDef_decomp : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℚ),
    A.transpose = A →
    (∀ x : Fin d → ℚ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * A i j * x j) →
    ∃ (q : Fin d → ℚ) (u : Fin d → Fin d → ℚ),
      (∀ k, 0 < q k) ∧ ∀ i j, A i j = ∑ k : Fin d, q k * u k i * u k j
  | 0, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0⟩
  | d + 1, A, hsymm, hpos => by
    have hA00 : 0 < A 0 0 := by
      have h := hpos (Pi.single 0 1) (by
        intro h0
        have := congrFun h0 0
        simp at this)
      simpa [Pi.single_apply] using h
    let u0 : Fin (d + 1) → ℚ := fun i ↦ A i 0 / A 0 0
    let B : Matrix (Fin d) (Fin d) ℚ :=
      Matrix.of fun i j ↦ A i.succ j.succ - A 0 0 * u0 i.succ * u0 j.succ
    have hBsymm : B.transpose = B := by
      ext i j
      have h1 : A j.succ i.succ = A i.succ j.succ := congrFun (congrFun hsymm i.succ) j.succ
      simp only [Matrix.transpose_apply, B, Matrix.of_apply, h1]
      ring
    have hBpos : ∀ y : Fin d → ℚ, y ≠ 0 → 0 < ∑ i, ∑ j, y i * B i j * y j := by
      intro y hy
      let x : Fin (d + 1) → ℚ := Fin.cons (-∑ j : Fin d, u0 j.succ * y j) y
      have hx : x ≠ 0 := by
        intro h0
        apply hy
        ext j
        simpa [x] using congrFun h0 j.succ
      have hA_symm_0 (j : Fin d) : A 0 j.succ = A j.succ 0 :=
        congrFun (congrFun hsymm j.succ) 0
      have h_eq : ∑ i : Fin d, ∑ j : Fin d, y i * B i j * y j =
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), x i * A i j * x j := by
        simp only [Fin.sum_univ_succ, x, Fin.cons_zero, Fin.cons_succ, B, Matrix.of_apply,
          hA_symm_0, u0]
        have hA00_ne : A 0 0 ≠ 0 := hA00.ne'
        set S : ℚ := ∑ j : Fin d, A j.succ 0 / A 0 0 * y j
        have hS1 : ∑ j : Fin d, -S * A j.succ 0 * y j = -A 0 0 * S ^ 2 := by
          have : ∑ j : Fin d, -S * A j.succ 0 * y j = (-S * A 0 0) * S := by
            simp only [S, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [hA00_ne]
          linarith
        have hS2 : ∑ i : Fin d, y i * A i.succ 0 * -S = -A 0 0 * S ^ 2 := by
          have : ∑ i : Fin d, y i * A i.succ 0 * -S = (-S * A 0 0) * S := by
            simp only [S, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hA00_ne]
          linarith
        have hS3 : ∑ i : Fin d, ∑ j : Fin d,
            y i * (A 0 0 * (A i.succ 0 / A 0 0) * (A j.succ 0 / A 0 0)) * y j = A 0 0 * S ^ 2 := by
          have : ∑ i : Fin d, ∑ j : Fin d,
              y i * (A 0 0 * (A i.succ 0 / A 0 0) * (A j.succ 0 / A 0 0)) * y j =
              A 0 0 * (∑ i : Fin d, A i.succ 0 / A 0 0 * y i) *
                (∑ j : Fin d, A j.succ 0 / A 0 0 * y j) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [this, sq, mul_assoc]
        have hsplit : ∑ i : Fin d, ∑ j : Fin d,
            y i * (A i.succ j.succ - A 0 0 * (A i.succ 0 / A 0 0) * (A j.succ 0 / A 0 0)) * y j =
            (∑ i : Fin d, ∑ j : Fin d, y i * A i.succ j.succ * y j) - A 0 0 * S ^ 2 := by
          rw [← hS3, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hsplit2 : ∑ i : Fin d, (y i * A i.succ 0 * -S + ∑ j : Fin d, y i * A i.succ j.succ * y j) =
            (∑ i : Fin d, y i * A i.succ 0 * -S) +
              ∑ i : Fin d, ∑ j : Fin d, y i * A i.succ j.succ * y j := Finset.sum_add_distrib
        rw [hsplit, hsplit2, hS1, hS2]
        ring
      rw [h_eq]
      exact hpos x hx
    obtain ⟨q', u', hq', hB⟩ := exists_rat_symm_posDef_decomp d B hBsymm hBpos
    refine ⟨Fin.cons (A 0 0) q', Fin.cons u0 (fun k ↦ Fin.cons 0 (u' k)), ?_, ?_⟩
    · intro k
      refine Fin.cases hA00 hq' k
    · intro i j
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [u0, hA00.ne']
      · have h0j : A 0 j'.succ = A j'.succ 0 := congrFun (congrFun hsymm j'.succ) 0
        simp [u0, h0j, mul_div_cancel₀ _ hA00.ne']
      · simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, Finset.sum_const_zero, add_zero, u0]
        rw [div_self hA00.ne', mul_one, mul_div_cancel₀ _ hA00.ne']
      · simp only [Fin.cons_zero, Fin.cons_succ]
        have hBij := hB i' j'
        simp only [B, Matrix.of_apply] at hBij
        linarith

open Classical in
/-- There exists an integral tight frame of `P.M''` over `ℚ`: a positive integer `M₀`, integers
`w₀ : Fin P.degM'' → 𝓞 P.M''`, and multiplicities `c₀ : Fin P.degM'' → ℕ` such that
`∑ k, c₀ k * m'(w₀ k) * conj (n'(w₀ k)) = if m' = n' then M₀ else 0` for all `m', n' : M'' →ₐ[ℚ] ℂ`. -/
lemma exists_integral_tightFrame_M'' (P : Parameters) :
    ∃ (M₀ : ℕ) (w₀ : Fin P.degM'' → 𝓞 P.M'') (c₀ : Fin P.degM'' → ℕ),
      0 < M₀ ∧
      ∀ m' n' : P.M'' →ₐ[ℚ] ℂ,
        ∑ k : Fin P.degM'', (c₀ k : ℂ) * m' (w₀ k) * conj (n' (w₀ k)) =
          if m' = n' then (M₀ : ℂ) else 0 := by
  classical
  set d : ℕ := P.degM''
  let bInt : Module.Basis (Fin d) ℤ (𝓞 P.M'') :=
    (NumberField.RingOfIntegers.basis P.M'').reindex
      (Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis P.M''),
          NumberField.RingOfIntegers.rank]; rfl))
  let bQ : Module.Basis (Fin d) ℚ P.M'' := bInt.ofIsLocalizedModule ℚ (nonZeroDivisors ℤ)
    (IsScalarTower.toAlgHom ℤ (𝓞 P.M'') P.M'').toLinearMap
  have hbQ_apply (i : Fin d) : bQ i = (bInt i : P.M'') := by
    simp [bQ]
  -- Define the rational trace Gram matrix `H_{i j} = Tr_{M''/ℚ}(b i * star (b j))`.
  let H : Matrix (Fin d) (Fin d) ℚ :=
    Matrix.of fun i j ↦ Algebra.trace ℚ P.M'' (bQ i * star (bQ j))
  -- Identify `H` embedded in `ℂ` with `Aᴴ * A`, where `A_{m', i} = m'(b i)`.
  let eM : (P.M'' →ₐ[ℚ] ℂ) ≃ Fin d :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card ℚ P.M'' ℂ]; rfl)
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a i ↦ (eM.symm a) (bQ i)
  have hH_eq (i j : Fin d) : (H i j : ℂ) = (A.conjTranspose * A) j i := by
    simp only [H, Matrix.of_apply]
    have htr : ((Algebra.trace ℚ P.M'' (bQ i * star (bQ j)) : ℚ) : ℂ) =
        ∑ m' : P.M'' →ₐ[ℚ] ℂ, m' (bQ i * star (bQ j)) := by
      simpa using _root_.trace_eq_sum_embeddings (K := ℚ) (L := P.M'') ℂ
        (x := bQ i * star (bQ j))
    rw [htr, ← eM.symm.sum_comp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, map_mul, Complex.star_def, mul_comm]
    congr 1
    exact map_star_complex (eM.symm a).toRingHom (bQ j)
  have hH_symm : H.transpose = H := by
    ext i j
    apply Rat.cast_injective (α := ℂ)
    simp only [Matrix.transpose_apply, hH_eq]
    have hconj : conj ((A.conjTranspose * A) i j) = (A.conjTranspose * A) j i := by
      have := congrFun (congrFun (Matrix.conjTranspose_mul A.conjTranspose A) j) i
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    rw [← hH_eq j i]
    have hreal : conj ((H j i : ℚ) : ℂ) = (H j i : ℚ) := Complex.conj_ofReal _
    rw [← hreal, hH_eq j i, hconj]
  have hH_pos : ∀ x : Fin d → ℚ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * H i j * x j := by
    intro x hx
    have hsum_ne : ∑ i : Fin d, x i • bQ i ≠ 0 := by
      intro h0
      apply hx
      ext i
      have := (linearIndependent_iff'.1 bQ.linearIndependent) Finset.univ x h0 i (Finset.mem_univ i)
      exact this
    have hcast : ((∑ i, ∑ j, x i * H i j * x j : ℚ) : ℂ) =
        ∑ a : Fin d, (((‖(eM.symm a) (∑ i, x i • bQ i)‖ ^ 2 : ℝ) : ℂ)) := by
      push_cast
      simp_rw [hH_eq, Matrix.mul_apply]
      calc ∑ i : Fin d, ∑ j : Fin d,
            (x i : ℂ) * (∑ a : Fin d, A.conjTranspose j a * A a i) * (x j : ℂ)
          = ∑ a : Fin d, (∑ i : Fin d, (x i : ℂ) * A a i) *
              (∑ j : Fin d, (x j : ℂ) * A.conjTranspose j a) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ a : Fin d, ((‖(eM.symm a) (∑ i, x i • bQ i)‖ : ℂ) ^ 2) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have h1 : (eM.symm a) (∑ i, x i • bQ i) = ∑ i : Fin d, (x i : ℂ) * A a i := by
              simp [A, map_sum, Algebra.smul_def]
            have h2 : conj ((eM.symm a) (∑ i, x i • bQ i)) =
                ∑ j : Fin d, (x j : ℂ) * A.conjTranspose j a := by
              rw [h1, map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [A, Matrix.conjTranspose_apply, Complex.star_def]
            rw [← h1, ← h2, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hre : ((∑ i, ∑ j, x i * H i j * x j : ℚ) : ℝ) =
        ∑ a : Fin d, ‖(eM.symm a) (∑ i, x i • bQ i)‖ ^ 2 := by
      have h1 := congrArg Complex.re hcast
      rw [Complex.ratCast_re, Complex.re_sum] at h1
      simpa only [Complex.ofReal_re] using h1
    have hpos_real : (0 : ℝ) < ((∑ i, ∑ j, x i * H i j * x j : ℚ) : ℝ) := by
      rw [hre]
      have ha0 : ∃ a : Fin d, (0 : ℝ) < ‖(eM.symm a) (∑ i, x i • bQ i)‖ ^ 2 := by
        have hd_pos : 0 < d := NeZero.pos _
        refine ⟨⟨0, hd_pos⟩, sq_pos_of_pos (norm_pos_iff.2 ?_)⟩
        exact (map_ne_zero_iff (eM.symm ⟨0, hd_pos⟩) (eM.symm ⟨0, hd_pos⟩).injective).2 hsum_ne
      obtain ⟨a0, ha0⟩ := ha0
      exact Finset.sum_pos' (fun a _ ↦ sq_nonneg _) ⟨a0, Finset.mem_univ a0, ha0⟩
    exact_mod_cast hpos_real
  -- `H` is invertible over `ℚ` (since `H x = 0 → xᵀ H x = 0 → x = 0`), and `H⁻¹` is symm pos-def.
  have hH_det : H.det ≠ 0 := by
    intro hdet0
    obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have h0 : ∑ i, ∑ j, x i * H i j * x j = 0 := by
      have h1 : ∀ i, ∑ j, H i j * x j = 0 := fun i ↦ congrFun hx0 i
      calc ∑ i, ∑ j, x i * H i j * x j
          = ∑ i, x i * (∑ j, H i j * x j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by simp [h1]
    exact (hH_pos x hx_ne).ne' h0
  let G : Matrix (Fin d) (Fin d) ℚ := H⁻¹
  have hHG : H * G = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.2 hH_det)
  have hGH : G * H = 1 := Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.2 hH_det)
  have hG_symm : G.transpose = G := by
    rw [Matrix.transpose_nonsing_inv, hH_symm]
  have hG_pos : ∀ x : Fin d → ℚ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * G i j * x j := by
    intro x hx
    let y := G.mulVec x
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      have : H.mulVec y = x := by rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
      rw [hy0, Matrix.mulVec_zero] at this
      exact this.symm
    have h_eq : ∑ i, ∑ j, x i * G i j * x j = ∑ i, ∑ j, y i * H i j * y j := by
      have hHy : H.mulVec y = x := by rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
      have hG_eq : ∀ i, ∑ j, G i j * x j = y i := fun _ ↦ rfl
      calc ∑ i, ∑ j, x i * G i j * x j
          = ∑ i, x i * y i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← hG_eq i, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i, (∑ j, H i j * y j) * y i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← congrFun hHy i]; rfl
        _ = ∑ i, ∑ j, y i * H i j * y j := by
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h_eq]
    exact hH_pos y hy
  obtain ⟨q, u, hq_pos, hG_decomp⟩ := exists_rat_symm_posDef_decomp d G hG_symm hG_pos
  -- Clear denominators of `q k` and `u k i` by `D₁` and `D₂`.
  let D₁ : ℕ := ∏ k : Fin d, (q k).den
  let D₂ : ℕ := ∏ p : Fin d × Fin d, (u p.1 p.2).den
  have hD₁_pos : 0 < D₁ := Finset.prod_pos fun k _ ↦ (q k).pos
  have hD₂_pos : 0 < D₂ := Finset.prod_pos fun p _ ↦ (u p.1 p.2).pos
  let M₀ : ℕ := D₁ * D₂ ^ 2
  have hM₀_pos : 0 < M₀ := Nat.mul_pos hD₁_pos (pow_pos hD₂_pos 2)
  have hq_nat (k : Fin d) : ∃ ck : ℕ, (ck : ℚ) = (D₁ : ℚ) * q k := by
    have hnum_pos : 0 < (q k).num := Rat.num_pos.2 (hq_pos k)
    refine ⟨(q k).num.toNat * ∏ j ∈ Finset.univ.erase k, (q j).den, ?_⟩
    have hD₁_fac : (D₁ : ℚ) = (∏ j ∈ Finset.univ.erase k, (q j).den : ℕ) * (q k).den := by
      exact_mod_cast (Finset.prod_erase_mul Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ k)).symm
    rw [hD₁_fac, Nat.cast_mul, mul_assoc, mul_comm ((q k).den : ℚ), Rat.mul_den_eq_num]
    have htoNat : ((q k).num.toNat : ℚ) = ((q k).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    rw [htoNat, mul_comm]
  choose c₀ hc₀ using hq_nat
  have hu_int (k i : Fin d) : ∃ vki : ℤ, (vki : ℚ) = (D₂ : ℚ) * u k i := by
    refine ⟨(u k i).num * (∏ p ∈ Finset.univ.erase (k, i), (u p.1 p.2).den : ℕ), ?_⟩
    have hD₂_fac : (D₂ : ℚ) = (∏ p ∈ Finset.univ.erase (k, i), (u p.1 p.2).den : ℕ) * (u k i).den := by
      exact_mod_cast (Finset.prod_erase_mul Finset.univ (fun p : Fin d × Fin d ↦ (u p.1 p.2).den)
        (Finset.mem_univ (k, i))).symm
    rw [hD₂_fac, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_comm ((u k i).den : ℚ),
      Rat.mul_den_eq_num, mul_comm]
  choose v hv using hu_int
  let w₀ : Fin d → 𝓞 P.M'' := fun k ↦ ∑ i : Fin d, (v k i) • bInt i
  refine ⟨M₀, w₀, c₀, hM₀_pos, fun m' n' ↦ ?_⟩
  -- Compute `A * G_ℂ * Aᴴ = I_d` from `Aᴴ * A = H_ℂ`.
  have hHC : H.map (Rat.castHom ℂ) = A.conjTranspose * A := by
    ext j i
    rw [Matrix.map_apply]
    change (H j i : ℂ) = _
    have hs : H j i = H i j := congrFun (congrFun hH_symm i) j
    rw [hs, hH_eq i j]
  have hGC : G.map (Rat.castHom ℂ) * (A.conjTranspose * A) = 1 := by
    rw [← hHC, ← Matrix.map_mul, hGH, Matrix.map_one _ (map_zero _) (map_one _)]
  have hA_det : IsUnit A.det := by
    have hmul : A.det * ((G.map (Rat.castHom ℂ)).det * A.conjTranspose.det) = 1 := by
      have h1 : (G.map (Rat.castHom ℂ)).det * (A.conjTranspose.det * A.det) = 1 := by
        simpa [Matrix.det_mul, mul_assoc] using congrArg Matrix.det hGC
      linear_combination h1
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hmul)
  have hAGA : A * G.map (Rat.castHom ℂ) * A.conjTranspose = 1 := by
    have h1 : A.conjTranspose * A * G.map (Rat.castHom ℂ) = 1 := by
      rw [← hHC, ← Matrix.map_mul, hHG, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2 : A.conjTranspose * (A * G.map (Rat.castHom ℂ) * A.conjTranspose) = A.conjTranspose * 1 := by
      rw [mul_one, ← mul_assoc, ← mul_assoc, h1, one_mul]
    have hA_ct_unit : IsUnit A.conjTranspose :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by
        rw [Matrix.det_conjTranspose]
        exact hA_det.map (starRingEnd ℂ))
    exact hA_ct_unit.mul_left_cancel h2
  have h_decomp_C (i j : Fin d) :
      ∑ k : Fin d, (c₀ k : ℂ) * (v k i : ℂ) * (v k j : ℂ) = (M₀ : ℂ) * (G i j : ℂ) := by
    have hQ : ∑ k : Fin d, (c₀ k : ℚ) * (v k i : ℚ) * (v k j : ℚ) = (M₀ : ℚ) * G i j := by
      simp_rw [hc₀, hv, hG_decomp i j, M₀, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact_mod_cast hQ
  calc ∑ k : Fin d, (c₀ k : ℂ) * m' (w₀ k) * conj (n' (w₀ k))
      = ∑ i : Fin d, ∑ j : Fin d,
          m' (bQ i) * (∑ k : Fin d, (c₀ k : ℂ) * (v k i : ℂ) * (v k j : ℂ)) * conj (n' (bQ j)) := by
        have hw_apply (φ : P.M'' →ₐ[ℚ] ℂ) (k : Fin d) :
            φ (w₀ k) = ∑ i : Fin d, (v k i : ℂ) * φ (bQ i) := by
          simp [w₀, hbQ_apply, map_sum, zsmul_eq_mul]
        simp_rw [hw_apply, map_sum, map_mul, map_intCast, Finset.mul_sum, Finset.sum_mul]
        conv_lhs =>
          arg 2; ext k
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (M₀ : ℂ) * (A * G.map (Rat.castHom ℂ) * A.conjTranspose) (eM m') (eM n') := by
        simp_rw [h_decomp_C, Matrix.mul_apply, A, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.map_apply, Rat.coe_castHom, Equiv.symm_apply_apply, Complex.star_def,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = if m' = n' then (M₀ : ℂ) else 0 := by
        rw [hAGA, Matrix.one_apply]
        by_cases h : m' = n' <;> simp [h]

/-- Chosen frame bound `M₀ > 0` for the integral tight frame of `P.M''` over `ℚ`. -/
def baseFrameBound (P : Parameters) : ℕ := P.exists_integral_tightFrame_M''.choose

/-- Chosen integral frame vectors in `𝓞 P.M''`. -/
def baseFrameVec (P : Parameters) : Fin P.degM'' → 𝓞 P.M'' :=
  P.exists_integral_tightFrame_M''.choose_spec.choose

/-- Chosen multiplicities for the integral tight frame of `P.M''`. -/
def baseFrameMult (P : Parameters) : Fin P.degM'' → ℕ :=
  P.exists_integral_tightFrame_M''.choose_spec.choose_spec.choose

lemma baseFrameBound_pos (P : Parameters) : 0 < P.baseFrameBound :=
  P.exists_integral_tightFrame_M''.choose_spec.choose_spec.choose_spec.1

instance (P : Parameters) : NeZero P.baseFrameBound := ⟨P.baseFrameBound_pos.ne'⟩

open Classical in
lemma sum_baseFrame_mul_conj (P : Parameters) (m' n' : P.M'' →ₐ[ℚ] ℂ) :
    ∑ k : Fin P.degM'', (P.baseFrameMult k : ℂ) * m' (P.baseFrameVec k) *
        conj (n' (P.baseFrameVec k)) =
      if m' = n' then (P.baseFrameBound : ℂ) else 0 :=
  P.exists_integral_tightFrame_M''.choose_spec.choose_spec.choose_spec.2 m' n'

/-- The elementary integral tight frame of `P.E s`: `baseFrameVec k * ζ ^ j`. -/
def integralFrameVec (P : Parameters) (s : ℕ) (idx : Fin P.degM'' × Fin (towerDeg s)) : P.E s :=
  algebraMap P.M'' (P.E s) (P.baseFrameVec idx.1) * P.ζ s ^ idx.2.val

/-- Multiplicities for `P.integralFrameVec s`. -/
def integralFrameMult (P : Parameters) (s : ℕ) (idx : Fin P.degM'' × Fin (towerDeg s)) : ℕ :=
  P.baseFrameMult idx.1

/-- Frame bound `M₀ * towerDeg s` of `P.integralFrameVec s`. -/
def integralFrameBound (P : Parameters) (s : ℕ) : ℕ := P.baseFrameBound * towerDeg s

instance (P : Parameters) (s : ℕ) : NeZero (P.integralFrameBound s) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩

/-- The tensor product `baseFrameVec ⊗ {ζ ^ j : j < towerDeg s}` is an integral tight frame of
`P.E s` of bound `M₀ * towerDeg s`. -/
lemma isTightFrame_integralFrame (P : Parameters) (s : ℕ) :
    IsTightFrame (P.integralFrameVec s) (P.integralFrameMult s) (P.integralFrameBound s) := by
  refine ⟨fun idx ↦ finiteImage_coe_mem
      (algebraMap (𝓞 P.M'') (𝓞 (P.E s)) (P.baseFrameVec idx.1) * P.zetaInt s ^ idx.2.val),
    fun σ τ ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  have hfactor : ∑ k : Fin P.degM'', ∑ j : Fin (towerDeg s),
      (P.integralFrameMult s (k, j) : ℂ) * Φ σ (P.integralFrameVec s (k, j)) *
        conj (Φ τ (P.integralFrameVec s (k, j))) =
      (∑ k : Fin P.degM'', (P.baseFrameMult k : ℂ) * P.resM'' s σ (P.baseFrameVec k) *
        conj (P.resM'' s τ (P.baseFrameVec k))) *
      (∑ j : Fin (towerDeg s), (Φ σ (P.ζ s) * conj (Φ τ (P.ζ s))) ^ j.val) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [integralFrameMult, integralFrameVec, map_mul, map_pow, mul_pow, resM''_apply]
    ring
  simp_rw [← mul_assoc]
  rw [hfactor, P.sum_baseFrame_mul_conj]
  by_cases hm : P.resM'' s σ = P.resM'' s τ
  · rw [ite_eq_left hm]
    let γ : ℂ := Φ σ (P.ζ s) * conj (Φ τ (P.ζ s))
    have hγ_pow : γ ^ towerDeg s = 1 := by
      have hζ₀ : zetaℂ P.q₀ = zetaℂ (P.q₁ s) ^ towerDeg s := by
        have hq₀ : (P.q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
        have ht : (towerDeg s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
        simp only [zetaℂ, ← Complex.exp_natCast_mul]
        congr 1; push_cast; field_simp [hq₀, ht]
      let z₀ : P.M'' := ⟨zetaℂ P.q₀, P.F₀_le_M'' (zetaℂ_mem_cycloField_ℂ P.q₀)⟩
      have hz₀_eq : algebraMap P.M'' (P.E s) z₀ = P.ζ s ^ towerDeg s := Subtype.ext hζ₀
      have hprim : IsPrimitiveRoot (Φ τ (P.ζ s) ^ towerDeg s) P.q₀ := by
        rw [← map_pow, ← hz₀_eq]
        exact ((isPrimitiveRoot_zetaℂ_in P.q₀).map_of_injective
          (IntermediateField.inclusion P.F₀_le_M'').injective).map_of_injective
            (P.resM'' s τ).injective
      have h_eq_pow : Φ σ (P.ζ s) ^ towerDeg s = Φ τ (P.ζ s) ^ towerDeg s := by
        rw [← map_pow, ← map_pow, ← hz₀_eq]
        exact AlgHom.congr_fun hm z₀
      dsimp only [γ]
      rw [mul_pow, h_eq_pow, ← map_pow (starRingEnd ℂ), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hprim.norm'_eq_one (NeZero.ne _), one_pow, Complex.ofReal_one]
    by_cases hστ : σ = τ
    · subst hστ
      have hγ1 : γ = 1 := by
        have hprim : IsPrimitiveRoot (Φ σ (P.ζ s)) (P.q₁ s) :=
          isPrimitiveRoot_zeta.map_of_injective (Φ σ).injective
        dsimp only [γ]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hprim.norm'_eq_one (NeZero.ne _),
          one_pow, Complex.ofReal_one]
      simp [γ, hγ1, integralFrameBound]
    · rw [ite_eq_right hστ]
      have hγ_ne : γ ≠ 1 := by
        intro h1
        apply hστ
        have hprimτ : IsPrimitiveRoot (Φ τ (P.ζ s)) (P.q₁ s) :=
          isPrimitiveRoot_zeta.map_of_injective (Φ τ).injective
        have hinv : conj (Φ τ (P.ζ s)) = (Φ τ (P.ζ s))⁻¹ :=
          (Complex.inv_eq_conj (hprimτ.norm'_eq_one (NeZero.ne _))).symm
        have hphi_eq : Φ σ (P.ζ s) = Φ τ (P.ζ s) :=
          (mul_inv_eq_one₀ (hprimτ.ne_zero (NeZero.ne _))).1 (hinv ▸ h1)
        have hc : P.resCyclo s σ = P.resCyclo s τ := by
          rw [P.resCyclo_eq_iff, hphi_eq, ← P.phi_zeta_eq_pow_resCyclo s τ]
        exact P.eq_of_resM''_eq_of_resCyclo_eq s hm hc
      have hgeom : ∑ j : Fin (towerDeg s), γ ^ j.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hγ_ne, hγ_pow, sub_self, zero_div]
      rw [hgeom, mul_zero]
  · have hστ : σ ≠ τ := fun h ↦ hm (by rw [h])
    simp [hm, hστ]

/-- The integral tight frame repeated `k` times, with frame bound `k * P.integralFrameBound s`. -/
lemma isTightFrame_integralFrame_mul (P : Parameters) (s k : ℕ) :
    IsTightFrame (P.integralFrameVec s) (fun idx ↦ k * P.integralFrameMult s idx)
      (k * P.integralFrameBound s) :=
  (P.isTightFrame_integralFrame s).mul_left_general k

end Parameters

end New.General

end TightFrameExists

/-!
## Jet series as Taylor series along lines

`New.taylorAtZero g` is the Taylor series at `0` of `g : ℂ → ℂ`, and `New.linearSeries μ` is the
linear form `∑ p, μ p * X p`. The space `V.finitePart` is spanned by the translates of the vacuum
under the finite Heisenberg operators.
-/

namespace New.General.Space

open MvPowerSeries MeasureTheory _root_.New.Fock NormedSpace Finset

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  {V : Space E n 1}

open NumberField (InfinitePlace)

/-- Differentiation under the integral: for `f` in the Schwartz space `𝒮 V` of the hermitian space
`V : Space E n 1` over the CM field `E` and a continuous conjugate-linear form `L`, the `k`-th
derivative at `0` of `t ↦ ∫ exp (t * L w) * g w` is `∫ L w ^ k * g w`. Here `g w` is the Gaussian
`realVac w = exp (-|w|² / 2)` times the value of `f` at `realVec w`. The vector `realVec w` is the
adelic vector with finite part zero whose real part is `w` with its coordinates at `τ` multiplied by
`(2π Im τ(ȷ))^(-1/2)`, where `ȷ` is the element `j` of the Weil data. `normalizedVolume` is Lebesgue
measure divided by `π` to the number of coordinates. -/
lemma _root_.New.Space.iteratedDeriv_integral_exp_mul_realVac_general (f : 𝒮 V) (L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ)
    (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ ∫ w : InfinitePlace E × n → ℂ,
        exp (t * L w) * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n)) 0 =
      ∫ w : InfinitePlace E × n → ℂ,
        L w ^ k * (realVac w * f (realVec w)) ∂normalizedVolume (InfinitePlace E × n) := by
  -- Expand the exponential under the integral to get a power series in `t`.
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  let I (t : ℂ) : ℂ := ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop [realVac]
  have h_sum (t : ℂ) : HasSum (fun j : ℕ ↦
      ∫ w, (t * L w) ^ j / j.factorial * g w ∂normalizedVolume (InfinitePlace E × n)) (I t) := by
    -- Dominated convergence: the bounds sum to a multiple of `exp (‖t‖ * ‖L‖ * ‖w‖) * ‖realVac w‖`.
    refine hasSum_integral_of_dominated_convergence
      (fun j w ↦ (‖t‖ * (‖L‖ * ‖w‖)) ^ j / j.factorial * (‖realVac w‖ * (‖V.θ‖ * ‖f‖)))
      (fun j ↦ ((((continuous_const.mul L.continuous).pow j).div_const _).mul
        hg_cont).aestronglyMeasurable)
      (fun j ↦ .of_forall fun w ↦ ?_) ?_ ?_
      (.of_forall fun w ↦ (expSeries_div_hasSum_exp (t * L w)).mul_right (g w))
    · simp only [g, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      grw [L.le_opNorm w, norm_apply_le]
    · simp [Summable.mul_right, expSeries_div_summable]
    · simpa [tsum_mul_right, exp_eq_tsum_div, Real.exp_eq_exp_ℝ, mul_assoc] using
        (integrable_exp_mul_realVac (‖t‖ * ‖L‖)).mul_const (‖V.θ‖ * ‖f‖)
  obtain ⟨r, hr⟩ : HasFPowerSeriesAt I (.ofScalars ℂ fun j : ℕ ↦
      (∫ w, L w ^ j * g w ∂normalizedVolume (InfinitePlace E × n)) / j.factorial) 0 :=
    hasFPowerSeriesAt_iff.2 <| .of_forall fun t ↦ by
      rw [zero_add]
      refine (h_sum t).congr_fun fun j ↦ ?_
      have h_eq : (fun w ↦ (t * L w) ^ j / j.factorial * g w) =
          fun w ↦ (t ^ j / j.factorial) * (L w ^ j * g w) := by
        ext w
        rw [mul_pow]
        ring
      rw [h_eq, integral_const_mul, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
      ring
  change iteratedDeriv k I 0 = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n)
  simpa [iteratedDeriv, mul_div_cancel₀, k.factorial_ne_zero] using (hr.factorial_smul 1 k).symm

variable {f : 𝒮 V}

/-- Let `V` be a hermitian space with all signs `1` and let `f` lie in `V.finitePart`, the span of
the translates of the vacuum under the finite Heisenberg operators. Then the Taylor series at `0` of
`t ↦ entireTheta f (a • t • v)` is obtained by substituting `v p * X` for the variable with index
`p` in `V.jetSeries a f`. Here `entireTheta f` is the function `y ↦ θ(ϱ(y) f) exp(|y|²/2)` of a real
vector `y`, where `ϱ(y) f` is the translate of `f` by `y` and `θ = V.θ` is the theta functional, a
linear form on `𝒮 V`. `V.jetSeries a f` is the series whose coefficient of `z ^ k` is `a ^ |k| / k!`
times the value of `θ` at `f` tensored at the real places with the polynomial `z ^ k`, seen as a
vector of the Fock model (the Fock vector of `z ^ k`). Here `|k| = ∑ p, k p` and
`k! = ∏ p, (k p)!`. -/
lemma _root_.New.Space.taylor_line_eq_subst_jetSeries_general (hf : f ∈ V.finitePart) (a : ℂ)
    (v : InfinitePlace E × n → ℂ) :
    taylorAtZero (fun t : ℂ ↦ entireTheta f (a • t • v)) =
      (V.jetSeries a f).subst fun p : InfinitePlace E × n ↦ linearSeries fun _ : Unit ↦ v p := by
  -- On the line, `entireTheta f` is `t ↦ ∫ exp (t * L w) * g w` for a conjugate-linear form `L`.
  -- Its derivatives at `0` are `∫ L w ^ k * g w`, and these are jets of `V.jetSeries a f`.
  ext k
  let L : (InfinitePlace E × n → ℂ) →L⋆[ℂ] ℂ := a • ∑ p, innerSLFlip ℂ (v p) ∘SL .proj p
  have hL (w : InfinitePlace E × n → ℂ) : L w = a * ∑ p, v p * star (w p) := by
    simp [L]
  let g (w : InfinitePlace E × n → ℂ) : ℂ := realVac w * f (realVec w)
  have h_line (t : ℂ) : entireTheta f (a • t • v) =
      ∫ w, exp (t * L w) * g w ∂normalizedVolume (InfinitePlace E × n) := by
    rw [entireTheta_eq_integral rfl (projReal_eq_self_of_mem_finitePart hf)]
    congr 1; ext w
    rw [hL, Complex.exp_eq_exp_ℂ]
    congr 2
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, RCLike.star_def]
    ring
  let T : PowerSeries ℂ := (V.jetSeries a f).subst fun p ↦ linearSeries fun _ ↦ v p
  have h_jet : k.factorial * PowerSeries.coeff k T =
      ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := calc
    _ = jetPairing (.X () ^ k) T := by
      simp [MvPolynomial.X_pow_eq_monomial, jetPairing_monomial, PowerSeries.coeff]
    _ = jetPairing ((∑ p, v p • .X p) ^ k) (V.jetSeries a f) :=
      (jet_subst_linearSeries (.replicateCol Unit v) _ _).trans <|
        congrArg (fun Q ↦ jetPairing Q (V.jetSeries a f)) (by
          simp only [linSubst, map_pow, MvPolynomial.aeval_X, Matrix.replicateCol_apply])
    _ = ∫ w, L w ^ k * g w ∂normalizedVolume (InfinitePlace E × n) := by
      -- The jet along a polynomial `Q` is `∫ Q (a • conj w) * g w`.
      rw [jet_jetSeries_eq_theta, theta_integrated]
      congr 1; ext w
      rw [polyVector_apply, mul_assoc]
      congr 1
      rw [hL, map_pow, map_pow]
      congr 1
      rw [map_sum, map_sum, mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, MvPolynomial.eval_C,
        MvPolynomial.eval_X, holomorphicCoord_eq, realSigns, Pi.one_apply, ↓reduceIte,
        Pi.star_apply]
      ring
  rw [taylorAtZero, PowerSeries.coeff_mk, funext h_line, iteratedDeriv_integral_exp_mul_realVac_general,
    ← h_jet, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]

/-- For `V : Space E n 1` (all signs `1`), `f` in `V.finitePart` and `a ≠ 0`: if `V.jetSeries a f`,
the Taylor series at `0` of `z ↦ V.entireTheta f (a • z)`, vanishes, then `f = 0`. -/
lemma _root_.New.Space.eq_zero_of_jetSeries_eq_zero_general (hf : f ∈ V.finitePart) {a : ℂ} (ha : a ≠ 0)
    (h_jet : V.jetSeries a f = 0) : f = 0 := by
  -- On each line through `0` the entire function `entireTheta f` has Taylor series `0`, so it
  -- vanishes; and `f` is determined by its values at the vectors `realVec y`.
  refine eq_zero_of_apply_realVec_eq_zero fun y ↦ ?_
  have h_taylor : taylorAtZero (fun t : ℂ ↦ entireTheta f (a • t • y)) = taylorAtZero 0 := by
    rw [taylor_line_eq_subst_jetSeries_general hf a y, h_jet,
      ← coe_substAlgHom (hasSubst_of_constantCoeff_zero (by simp [linearSeries])), map_zero]
    exact PowerSeries.ext fun k ↦ by simp [taylorAtZero]
  have h_line : (fun t : ℂ ↦ entireTheta f (a • t • y)) = 0 :=
    eq_of_taylorAtZero_eq (by fun_prop (disch := simp [hf])) differentiable_zero h_taylor
  -- The point `a⁻¹` of the line is `y`.
  have h0 := congrFun h_line a⁻¹
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul, Pi.zero_apply, entireTheta, div_eq_zero_iff] at h0
  exact h0.resolve_right (Complex.exp_ne_zero _)

/-- The Taylor series at `0` of a finite product of entire functions `x ↦ G i (c i * x)` is the
product of the Taylor series of the `G i`, with `c i • X` substituted for the variable. -/
lemma _root_.New.General.taylorAtZero_prod_comp_mul {I : Type*} {G : I → ℂ → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i)) (c : I → ℂ) (t : Finset I) :
    taylorAtZero (fun x : ℂ ↦ ∏ i ∈ t, G i (c i * x)) =
      ∏ i ∈ t, (taylorAtZero (G i)).subst (c i • (PowerSeries.X : PowerSeries ℂ)) := by
  induction t using cons_induction with
  | empty => simp
  | cons j t hj ih =>
    simp (disch := fun_prop) [ih, taylorAtZero_comp_mul, PowerSeries.rescale_eq_subst]

/-- Two power series over `ℂ` in finitely many variables are equal if their restrictions
`rename (fun _ ↦ ()) (rescale v S)` to the line spanned by `v` agree for every vector `v`. -/
lemma _root_.New.General.mvPowerSeries_eq_of_forall_line {σ : Type*} [Fintype σ] {S T : MvPowerSeries σ ℂ}
    (h_line : ∀ v : σ → ℂ, rename (fun _ : σ ↦ ()) (rescale v S) =
      rename (fun _ : σ ↦ ()) (rescale v T)) : S = T := by
  -- The homogeneous component of degree `|α|`, evaluated at `v`, is a coefficient of the
  -- restriction to the line; a polynomial over `ℂ` is determined by its values.
  classical
  ext α
  let deg : (σ →₀ ℕ) → Unit →₀ ℕ := Finsupp.mapDomain fun _ ↦ ()
  -- The exponents of the same total degree as `α`.
  let A : Finset (σ →₀ ℕ) :=
    (Filter.TendstoCofinite.finite_preimage_singleton deg (deg α)).toFinset
  have hα : α ∈ A := by simp [A]
  have h_eval (v : σ → ℂ) (U : MvPowerSeries σ ℂ) : (U.truncFinset ℂ A).eval v =
      (rename (fun _ : σ ↦ ()) (rescale v U)).coeff (deg α) := by
    simp only [truncFinset, LinearMap.coe_mk, AddHom.coe_mk, map_sum, coeff_rename]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.eval_monomial, coeff_rescale, mul_comm]
  have h_trunc : S.truncFinset ℂ A = T.truncFinset ℂ A :=
    MvPolynomial.funext fun v ↦ by rw [h_eval, h_eval, h_line]
  rw [← coeff_truncFinset_of_mem S hα, ← coeff_truncFinset_of_mem T hα, h_trunc]

lemma _root_.New.Space.entireTheta_zero_general {ε : n → ℤˣ} {V : Space E n ε} (f : 𝒮 V) : entireTheta f 0 = V.θ f := by
  rw [entireTheta, map_zero, ← theta_apply, realVac, star_zero, zero_dotProduct, neg_zero,
    zero_div, Complex.exp_zero, div_one]

/-- Let `V` have all signs `1`, so that `xᴴJx` is the identity at the infinite places. Let `f` lie
in `V.finitePart`, the span of the translates of the vacuum under the finite Heisenberg operators.
Suppose that `entireTheta f (c • z) = ∏ i, G i (μ i ⬝ᵥ z)` for all `z`, with every `G i` entire.
Then `V.jetSeries c f` is the product of the Taylor series of the `G i`, evaluated at the linear
forms `linearSeries (μ i) = ∑ p, μ i p * X p`. -/
lemma _root_.New.Space.jetSeries_eq_prod_of_entireTheta_smul_general (hf : f ∈ V.finitePart) {I : Type*} [Fintype I]
    {G : I → ℂ → ℂ} {c : ℂ} {μ : I → InfinitePlace E × n → ℂ}
    (hG : ∀ i : I, Differentiable ℂ (G i))
    (h_prod : ∀ z : InfinitePlace E × n → ℂ, entireTheta f (c • z) = ∏ i : I, G i (μ i ⬝ᵥ z)) :
    V.jetSeries c f = ∏ i : I, (taylorAtZero (G i)).subst (linearSeries (μ i)) := by
  -- Two series agree if their restrictions to all lines through `0` agree. On the line spanned
  -- by `v` both sides are the Taylor series of `x ↦ ∏ i, G i (μ i ⬝ᵥ v * x)`.
  refine mvPowerSeries_eq_of_forall_line fun v ↦ ?_
  let line : MvPowerSeries (InfinitePlace E × n) ℂ →+* PowerSeries ℂ :=
    (rename fun _ ↦ ()).toRingHom.comp (rescale v)
  have hv : HasSubst (v • (X : InfinitePlace E × n → MvPowerSeries _ ℂ)) :=
    hasSubst_of_constantCoeff_zero fun p ↦ by
      rw [Pi.smul_apply', constantCoeff_smul, constantCoeff_X, smul_zero]
  have hX : HasSubst ((X : Unit → PowerSeries ℂ) ∘ fun _ : InfinitePlace E × n ↦ ()) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have hXv : HasSubst fun p : InfinitePlace E × n ↦ v p • (PowerSeries.X : PowerSeries ℂ) :=
    hasSubst_of_constantCoeff_zero fun p ↦ by
      rw [constantCoeff_smul, PowerSeries.X, constantCoeff_X, smul_zero]
  have h_line (U : MvPowerSeries (InfinitePlace E × n) ℂ) :
      line U = U.subst fun p ↦ v p • (PowerSeries.X : PowerSeries ℂ) := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_eq_subst,
      rescale_eq_subst, subst_comp_subst_apply hv hX]
    congr 1; ext p
    rw [Pi.smul_apply', subst_smul hX, subst_X hX]
    rfl
  -- Restricting to the line turns the linear form `μ i` into `(μ i ⬝ᵥ v) • X`.
  have h_factor (i : I) : line ((taylorAtZero (G i)).subst (linearSeries (μ i))) =
      (taylorAtZero (G i)).subst ((μ i ⬝ᵥ v) • (PowerSeries.X : PowerSeries ℂ)) := by
    have h_form : line (linearSeries (μ i)) = (μ i ⬝ᵥ v) • PowerSeries.X := by
      rw [h_line, linearSeries, ← coe_substAlgHom hXv, map_sum]
      simp only [map_smul, coe_substAlgHom, subst_X hXv, smul_smul, ← sum_smul, dotProduct]
    rw [← h_form, h_line, h_line]
    exact subst_comp_subst_apply
      (hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries (μ i)) hXv _
  calc line (V.jetSeries c f)
    _ = taylorAtZero fun t : ℂ ↦ entireTheta f (c • t • v) := by
      rw [h_line, taylor_line_eq_subst_jetSeries_general hf]
      congr 1; ext p
      simp only [linearSeries, Fintype.sum_unique, PowerSeries.X]
    _ = taylorAtZero fun x : ℂ ↦ ∏ i, G i (μ i ⬝ᵥ v * x) := by
      simp only [h_prod, dotProduct_smul, smul_eq_mul, mul_comm]
    _ = line (∏ i, (taylorAtZero (G i)).subst (linearSeries (μ i))) := by
      rw [taylorAtZero_prod_comp_mul hG, map_prod]
      simp only [h_factor]

end New.General.Space

/-!
## Vectors built from sections along a tight frame

Fourier inversion turns a product of monomial sections into the theta function of a vector.
-/

namespace New.General.Parameters

open NumberField Complex Finset _root_.New.Space _root_.New.General.Space _root_.New.CMLattice ComplexConjugate Fintype _root_.New.stdLattice _root_.New.QuadField
  _root_.New.WeilData Pointwise

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The period `cmPeriod` lies in the lattice `cmPeriod 𝓞_K` of the curve `cmCurve`. -/
lemma cmPeriod_mem_cmCurve_lattice : (P.cmPeriod : ℂ) ∈ P.cmCurve.Λ :=
  latticeModule_cmCurve.ge (mem_scaledIdeal.2
    ⟨1, (FractionalIdeal.mem_one_iff _).2 ⟨1, map_one _⟩, by rw [OneMemClass.coe_one, mul_one]⟩)

/-- The values of the character `selfDualAddChar` of the finite adeles have finite order, so their
images under a multiplicative map `ι` to a normed field have norm one. -/
@[simp] lemma norm_map_selfDualAddChar {F R : Type*} [NormedField R] [FunLike F ℂ R]
    [MonoidHomClass F ℂ R] (ι : F) (z : 𝔸f (P.E s)) : ‖ι (selfDualAddChar (P.E s) z)‖ = 1 :=
  ((ι : ℂ →* R).isOfFinOrder (isOfFinOrder_ψf _)).norm_eq_one

section FrameProduct

variable {V : Space (P.E s) n ε} {I : Type}

/-- The point `-b ⟨γ k, w j⟩` of `ℂ` for `i = (j, k)`, where
`⟨x, y⟩ = ∑ τ, Φ τ x * conj (Φ τ y)` is the sum over the CM type. -/
def resolutionShift (b : ℂ) (w : I → P.E s) (γ : n → P.E s) (i : I × n) : ℂ :=
  b * -∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1))

/-- The coefficients of the linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for
`i = (j, k)`. -/
def resolutionFormCoeff (a : ℂ) (w : I → P.E s) (i : I × n) (y : InfinitePlace (P.E s) × n) : ℂ :=
  if y.2 = i.2 then a * conj (Φ y.1 (w i.1)) else 0

/-- The linear form `z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)` for `i = (j, k)`. -/
def resolutionLinearForm (a : ℂ) (w : I → P.E s) (i : I × n) :
    (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
  ∑ τ : InfinitePlace (P.E s), (a * conj (Φ τ (w i.1))) • .proj (τ, i.2)

lemma resolutionLinearForm_apply_eq_dotProduct (a : ℂ) (w : I → P.E s) (i : I × n)
    (z : InfinitePlace (P.E s) × n → ℂ) :
      resolutionLinearForm a w i z = resolutionFormCoeff a w i ⬝ᵥ z := by
  simp [resolutionLinearForm, resolutionFormCoeff, dotProduct, sum_prod_type]

/-- For `i = (j, k)` the linear form `resolutionLinearForm a w i` is
`z ↦ a * ∑ τ, conj (Φ τ (w j)) * z (τ, k)`. The vector `realImage γ` is the image of `γ` at the
infinite places in Fock coordinates; its entry at `(τ, k)` is `P.areaScale * Φ τ (γ k)`, with
`P.areaScale = √(2π / √d)`. At this vector the form with `a = b / P.areaScale` takes the value
`b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`. -/
lemma resolutionLinearForm_realImage {P : Parameters} {s : ℕ} {n I : Type} (b : ℂ) (w : I → P.E s)
    (γ : n → P.E s) (i : I × n) :
    resolutionLinearForm (b / P.areaScale) w i (realImage γ) =
      b * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
  have h_coord (τ : InfinitePlace (P.E s)) : realImage γ (τ, i.2) = P.areaScale * Φ τ (γ i.2) := by
    have h_im : (Φ τ (j : P.E s)).im = (√(P.d : ℝ))⁻¹ := by
      rw [phi_weilData_j τ, Complex.div_ofReal_im, Complex.I_im, one_div]
    rw [realImage_apply, val_scaleIdele_fst, h_im, ← div_eq_mul_inv, div_inv_eq_mul, mul_comm]
    rfl
  simp only [resolutionLinearForm, _root_.sum_apply, mul_sum]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h_coord]
  have h_ne : (P.areaScale : ℂ) ≠ 0 := P.areaScale.ne_zero
  field_simp

/-- Let `x`, `y` in `P.E s` have integral finite images `α⁻¹ x`, `α⁻¹ y` (`finiteImage id`). Then
multiplying `a ∈ C.Λ` by `x† y = ∑ τ, Φ τ y * conj (Φ τ x)` gives an element of the CM lattice
`C.Λ`. -/
lemma mul_sum_mul_conj_mem_lattice {C : CMLattice P.d} {a : ℂ} {x y : P.E s} (ha : a ∈ C.Λ)
    (hy : finiteImage id y ∈ Ô (P.E s)) (hx : finiteImage id x ∈ Ô (P.E s)) :
    a * ∑ τ : InfinitePlace (P.E s), Φ τ y * conj (Φ τ x) ∈ C.Λ := by
  rw [mul_comm]
  exact C.mul_mem_of_quadInt (sum_mul_conj_mem_quadInt hy hx) ha

/-- `F` is the product of the functions `f i` along the vectors `w` at scale `b`: for a rational
vector `γ`, the theta function of `V.ϱ (finVec (finiteImage γ)) F`, the translate of `F` by the
finite image of `γ`, is the product of the twisted translates of the `f i`, each evaluated at a
linear form. The factor `i = (j, k)` is translated by `resolutionShift b w γ i` in degree `m j`:
`C.twistedTranslate m l g` is `z ↦ g (z + l)` times a Gaussian factor. -/
structure IsResolutionProduct [Fintype I] (V : Space (P.E s) n ε) (C : CMLattice P.d) (b : ℂ)
    (w : I → P.E s) (m : I → ℕ) (f : I × n → ℂ → ℂ) (F : 𝒮 V) : Prop where
  /-- `F` lies in the finite part of `V`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The factors are entire. -/
  differentiable (i : I × n) : Differentiable ℂ (f i)
  /-- The product formula; `P.areaScale = √(2π / √d)`. -/
  entireTheta_translate (γ : n → P.E s) (z : InfinitePlace (P.E s) × n → ℂ) :
    entireTheta (V.ϱ (finVec (finiteImage γ)) F) z =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
        (resolutionLinearForm (b / P.areaScale) w i z)

variable [Fintype I]

/-- The theta value of the translate of a resolution product `F` by the finite image of a rational
vector `γ` is the product of the values at `0` of the translated factors. -/
lemma IsResolutionProduct.theta_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ}
    {f : I × n → ℂ → ℂ} {F : 𝒮 V} (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) :
    V.θ (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i) 0 := by
  simpa only [entireTheta_zero_general, map_zero] using hF.entireTheta_translate γ 0

/-- Let `V` be a standard space, `C` a lattice in `ℂ` with complex multiplication by the integers of
`K`, and `F` the resolution product of the entire functions `f i`: for every rational vector `γ`,
the function `entireTheta F'` of the translate `F' = V.ϱ (finVec (finiteImage γ)) F` is the product
over `i = (j, k)` of the functions `C.twistedTranslate (m j) l (f i)`, with
`l = -b * ∑ τ, Φ τ (γ k) * conj (Φ τ (w j))`, each at the linear form `z ↦ b / P.areaScale * ∑ τ,
conj (Φ τ (w j)) * z (τ, k)`. Here `C.twistedTranslate n l g` is `z ↦ exp (-n * π * (z * conj
l + |l|² / 2) / C.area) * g (z + l)`. Then `V.jetSeries c F'`, the Taylor series at `0` of
`z ↦ entireTheta F' (c • z)`, is the product of the Taylor series of these translated functions,
each evaluated at the linear form `b / P.areaScale * c * ∑ τ, conj (Φ τ (w j)) * X (τ, k)`. -/
lemma IsResolutionProduct.jetSeries_translate {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {f : I × n → ℂ → ℂ} {F : 𝒮 V} [hV : V.IsStd]
    (hF : IsResolutionProduct V C b w m f F) (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ i : I × n, (taylorAtZero (C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i))).subst
        (linearSeries (resolutionFormCoeff (b / P.areaScale * c) w i)) := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_prod (z : InfinitePlace (P.E s) × n → ℂ) :
      entireTheta (V.ϱ (finVec (finiteImage γ)) F) (c • z) =
        ∏ i : I × n, C.twistedTranslate (m i.1) (resolutionShift b w γ i) (f i)
          (resolutionFormCoeff (b / P.areaScale * c) w i ⬝ᵥ z) := by
    rw [hF.entireTheta_translate]
    refine prod_congr rfl fun i _ ↦ congrArg _ ?_
    rw [map_smul, smul_eq_mul, resolutionLinearForm_apply_eq_dotProduct, dotProduct, dotProduct,
      mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [resolutionFormCoeff]
    split_ifs <;> ring
  have hf : ∀ i : I × n, Differentiable ℂ (f i) := hF.differentiable
  exact jetSeries_eq_prod_of_entireTheta_smul_general (rho_finVec_mem_finitePart _ hF.mem_finitePart)
    (fun i ↦ by fun_prop) h_prod

/-- Let `δ δ̄ = N ≠ 0` for an integer `δ` of `K`, and let `b δ̄` lie in the lattice `C.Λ`. Let each
finite adele `finiteImage w j = α⁻¹ w j`, with `α = P.α s`, lie in the ring `Ô E` of integral adeles
of `E = P.E s`; that is, `w j` lies in `𝔞₀ = E ∩ α Ô`. Suppose that `F` is the resolution product of
the monomial sections `θ ^ r * (σ ^ 2) ^ t * G ^ u` of `C` with exponents `x i = (r, t, u)`, of
degree `r + 2 t + 3 u = m i.1`: the theta function of each rational translate of `F` is the product
of twisted translates of these sections, evaluated at linear forms. Here `θ` is the theta function
and `σ` the sigma function of `C`, and `G = translatedYThetaCube` is the entire function that equals
`C.translatedY * θ ^ 3` away from the poles of `C.translatedY`. Then the value of `F` at `finVec y`,
the adelic vector with finite part `α y` and real part zero, is integral at the `p`-adic place
`ιₚ : ℂ →+* ℂ_[p]`. -/
lemma IsResolutionProduct.norm_iota_apply_le_one {C : CMLattice P.d} {b : ℂ} {w : I → P.E s}
    {m : I → ℕ} {F : 𝒮 V} {x : I × n → ℕ × ℕ × ℕ} {δ : 𝓞 P.K} {N : ℕ}
    (hF : IsResolutionProduct V C b w m (fun i : I × n ↦ C.monomialSection (x i)) F) (hN_ne : N ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) (hw : ∀ j : I, finiteImage w j ∈ Ô (P.E s))
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1) (hbδ_mem : b * conj (δ : ℂ) ∈ C.Λ)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec y))‖ ≤ 1 := by
  -- The value of `F` at `y` is the theta value of a translate, and `y` acts on `F` as the finite
  -- image of some rational `γ` does.
  obtain ⟨γ, -, hγ : V.ϱ (finVec (finiteImage γ)) F = V.ϱ (finVec y) F⟩ :=
    exists_finiteImage_approx hF.mem_finitePart y
  have h_value : F (finVec y) = ∏ i : I × n,
      C.twistedTranslate (m i.1) (resolutionShift b w γ i) (C.monomialSection (x i)) 0 := by
    rw [← theta_rho, ← hγ, hF.theta_translate γ]
  -- Clear the denominators of the whole finite vector at once. Then `N * L` times
  -- each shift is a period.
  obtain ⟨L, hL, hLγ⟩ := exists_forall_mul_mem_Ô (finiteImage γ)
  rw [h_value, map_prod, norm_prod]
  refine prod_le_one₀ (by simp) fun i _ ↦ ?_
  have h_integral : finiteImage id (L * γ i.2) ∈ Ô (P.E s) := by
    simpa [finiteImage, mul_left_comm] using hLγ i.2
  let t : ℂ := ∑ τ : InfinitePlace (P.E s), Φ τ (L * γ i.2) * conj (Φ τ (w i.1))
  have h_period : b * conj (δ : ℂ) * t ∈ C.Λ :=
    mul_sum_mul_conj_mem_lattice hbδ_mem h_integral (hw i.1)
  have h_torsion : (N * L : ℕ) * resolutionShift b w γ i ∈ C.Λ := by
    rw [show (N * L : ℕ) * resolutionShift b w γ i = δ * -(b * conj (δ : ℂ) * t) by
      simp only [t, resolutionShift, Nat.cast_mul, ← hN, map_mul, map_natCast]
      rw [mul_neg, mul_neg, mul_neg, mul_sum, mul_sum, mul_sum, mul_sum]
      exact congrArg Neg.neg (sum_congr rfl fun τ _ ↦ by ring)]
    exact C.mul_mem_of_quadInt ⟨δ, rfl⟩ (neg_mem h_period)
  rw [← hx]
  exact C.hasIntegralValues_monomialSection (x i) _ ⟨N * L, mul_ne_zero hN_ne hL, h_torsion⟩

variable {C : CMLattice P.d} {b : ℂ} {w : I → P.E s} {m : I → ℕ} {f : I × n → ℂ → ℂ}

omit [DecidableEq n] in
/-- Let `w` be a tight frame of length `M` with multiplicities `m`: each `α⁻¹ * w j` is integral,
where `α = P.α s` is the finite idele of the Weil data, and `∑ j, m j * Φ σ (w j) * conj (Φ τ (w
j)) = M δ_{σ τ}`, where `Φ` is the CM type. Let the area `C.area` of a period parallelogram of `C`
be `|b|² M √d / 2`, with `d = P.d`. The forms `m j • C.hermitianForm`, where
`C.hermitianForm l z = (π / C.area) * conj l * z`, pulled back (`pullForm`) along the linear forms
of the frame at scale `b / P.areaScale`, sum to the standard hermitian form. -/
lemma sum_pullForm_resolutionLinearForm_apply {M : ℕ} (hw : IsTightFrame w m M)
    (h_area : C.area = ‖b‖ ^ 2 * M * √P.d / 2) (u v : InfinitePlace (P.E s) × n → ℂ) :
    (∑ i : I × n, pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u
      v =
      star u ⬝ᵥ v := by
  obtain ⟨hb, hM, hd⟩ : b ≠ 0 ∧ M ≠ 0 ∧ P.d ≠ 0 := by
    simpa [h_area, and_assoc] using (area_pos C.periodPair).ne'
  -- The area of `C` fixes the scale: the pull-back of `C.hermitianForm` carries the factor `1 / M`.
  have h_as_sq : (P.areaScale : ℂ) * conj (P.areaScale : ℂ) = 2 * Real.pi / √(P.d : ℝ) := by
    change (√(2 * Real.pi / √(P.d : ℝ)) : ℂ) * conj (√(2 * Real.pi / √(P.d : ℝ)) : ℂ) = _
    rw [conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_div, ofReal_mul,
      ofReal_ofNat]
  have h_scale : Real.pi / C.area * (b / P.areaScale * conj (b / P.areaScale)) = (M : ℂ)⁻¹ := by
    rw [map_div₀, div_mul_div_comm, h_as_sq, h_area, mul_conj']
    push_cast
    have h_pi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h_sqd : (√(P.d : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)))
    have h_nb : (‖b‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hb)
    have h_M' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    field_simp
  have h_term (j : I) (k : n) :
      pullForm (resolutionLinearForm (b / P.areaScale) w (j, k)) (m j • C.hermitianForm) u v =
        ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M * (m j * (Φ τ (w j) * conj (Φ σ (w j)))) := by
    have h_eval (z : InfinitePlace (P.E s) × n → ℂ) :
        resolutionLinearForm (b / P.areaScale) w (j, k) z =
          ∑ σ, b / P.areaScale * conj (Φ σ (w j)) * z (σ, k) := by
      simp only [resolutionLinearForm, _root_.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [pullForm_apply_apply, _root_.smul_apply, _root_.smul_apply, nsmul_eq_mul,
      hermitianForm_apply, h_eval, h_eval, map_sum, sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    simp only [map_mul, starRingEnd_self_apply]
    rw [div_eq_mul_inv _ (M : ℂ), ← h_scale]
    ring
  -- Multiply the frame identity at `(τ, σ)` by `conj (u (τ, k)) * v (σ, k) / M` and sum.
  calc (∑ i : I × n,
      pullForm (resolutionLinearForm (b / P.areaScale) w i) (m i.1 • C.hermitianForm)) u v
    _ = ∑ k : n, ∑ j : I,
        pullForm (resolutionLinearForm (b / P.areaScale) w (j, k)) (m j • C.hermitianForm) u v := by
      simp only [_root_.sum_apply, sum_prod_type_right]
    _ = ∑ k, ∑ σ, ∑ τ, conj (u (τ, k)) * v (σ, k) / M *
        ∑ j, m j * (Φ τ (w j) * conj (Φ σ (w j))) := by
      refine sum_congr rfl fun k _ ↦ ?_
      simp_rw [h_term]
      rw [sum_comm]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [mul_sum]
    _ = star u ⬝ᵥ v := by
      simp only [hw.sum_mul_conj, mul_ite, mul_zero, Fintype.sum_ite_eq',
        div_mul_cancel₀ _ ((Nat.cast_ne_zero (R := ℂ)).2 hM), dotProduct, sum_prod_type_right,
        Pi.star_apply, RCLike.star_def]

omit [DecidableEq n] in
/-- Let each `f i` be a section of degree `m i.1` of `C`: twisted translation
`C.twistedTranslate (m i.1) l` by a period `l` multiplies it by `C.multiplier l ^ m i.1`. Suppose
that the linear forms `A i` take `u` to periods, and let `B` be the sum of the pull-backs
(`pullForm`) of the forms `m i.1 • C.hermitianForm` along the `A i`. Then the normalized translation
by `u` fixes the product of the `f i ∘ A i`. -/
lemma normalizedShift_prod_comp_of_mem_lattice
    (hf : ∀ (i : I × n), ∀ l ∈ C.Λ, C.twistedTranslate (m i.1) l (f i) =
      C.multiplier l ^ m i.1 • f i)
    (A : I × n → (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ) {u : InfinitePlace (P.E s) × n → ℂ}
    (hu : ∀ i : I × n, A i u ∈ C.Λ) :
    ThetaTori.normalizedShift (∑ i : I × n, pullForm (A i) (m i.1 • C.hermitianForm))
      (conj (quadGen P.d) • 1) u (∏ i : I × n, f i ∘ A i) = ∏ i : I × n, f i ∘ A i := by
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  let χ : ℂ := ThetaTori.canonicalMultiplier B (conj (quadGen P.d) • 1) u
  -- The multipliers of the factors multiply to the canonical multiplier of `B`.
  have hχ : ∏ i, C.multiplier (A i u) ^ m i.1 = χ := by
    have h_term (i : I × n) : C.multiplier (A i u) ^ m i.1 =
        Complex.exp ((m i.1 : ℂ) * (Real.pi * Complex.I *
          C.hermitianForm.riemannForm (conj (quadGen P.d) • A i u) (A i u))) := by
      rw [C.multiplier_eq_canonicalMultiplier (hu i), ThetaTori.canonicalMultiplier,
        ← Complex.exp_natCast_mul]
      rfl
    have h_riem : B.riemannForm ((conj (quadGen P.d) • (1 : _ →L[ℂ] _)) u) u =
        ∑ i, (m i.1 : ℝ) *
          C.hermitianForm.riemannForm (conj (quadGen P.d) • A i u) (A i u) := by
      dsimp only [B]
      rw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [riemannForm_pullForm, RealComplexForm.riemannForm.map_nsmul,
        LinearMap.smul_apply, LinearMap.smul_apply, nsmul_eq_mul,
        _root_.smul_apply, one_apply_eq_self, map_smul]
    rw [prod_congr rfl fun i _ ↦ h_term i, ← Complex.exp_sum]
    dsimp only [χ, ThetaTori.canonicalMultiplier]
    rw [h_riem]
    congr 1
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  have h_shift : B.thetaShift u (∏ i, f i ∘ A i) = χ • ∏ i, f i ∘ A i := by
    ext z
    rw [thetaShift_prod, Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, ← hχ,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, Function.comp_apply]
    exact congrFun (hf i (A i u) (hu i)) (A i z)
  change χ⁻¹ • B.thetaShift u (∏ i, f i ∘ A i) = _
  rw [h_shift, inv_smul_smul₀ (show χ ≠ 0 from exp_ne_zero _)]

end FrameProduct

/-- Let `V` be a standard space (signs `1`, point the identity). Let `δ δ̄ = N ≠ 0` for an integer
`δ` of `K`, and let `w` be a tight frame of length `M` with multiplicities `m`. Let
`x i = (r, t, u)` be exponents of degree `r + 2 t + 3 u = m i.1` (`monomialDeg`). Let `C` be a CM
lattice of area `|a|² M √d / (2 N)` that contains `a`. The monomial section of `x i` is
`θ ^ r * (σ ^ 2) ^ t * G ^ u`, with `θ` the theta function and `σ` the sigma function of `C`. Here
`G = translatedYThetaCube` is the entire function equal to `C.translatedY * θ ^ 3` away from poles.

There is a vector `F` that is the resolution product of these sections along `w` at scale `a / δ̄`.
That is, for every rational vector `γ`, the theta function of the translate of `F` by the finite
image of `γ` is the product of twisted translates of the sections, evaluated at the linear forms of
the frame. The values of `F` at finite adelic vectors are integral at every `p`-adic place `ιₚ` of
`ℂ`. Let `entireTheta F` be the theta function of `F`, as an entire function on `ℂ^(Φ × n)`. It is a
theta function for the lattice `δ̄ 𝔞₀ⁿ`. That is, it is entire and fixed by the translations
`signedShift γ` (the translation by `γ` times its sign `± 1`) along the lattice. -/
lemma exists_isResolutionProduct_of_isTightFrame (V : Space (P.E s) n ε) [hV : V.IsStd] {M N : ℕ}
    {I : Type} [Fintype I] {w : I → P.E s} {m : I → ℕ} (δ : 𝓞 P.K) (hN_ne : N ≠ 0)
    (hN : δ * conj (δ : ℂ) = N) (hw : IsTightFrame w m M) (x : I × n → ℕ × ℕ × ℕ)
    (hx : ∀ i : I × n, CMLattice.monomialDeg (x i) = m i.1)
    ⦃C : CMLattice P.d⦄ ⦃a : ℂ⦄ (ha : a ∈ C.Λ) (h_area : C.area = ‖a‖ ^ 2 / N * M * √P.d / 2) :
    ∃ F : 𝒮 V,
      IsResolutionProduct V C (a / conj (δ : ℂ)) w m (fun i : I × n ↦ C.monomialSection (x i)) F ∧
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)), ‖ιₚ (F (finVec y))‖ ≤ 1) ∧
      IsThetaFunction (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n)
        (entireTheta F) := by
  -- The product `S` of the monomial sections, pulled back along the linear forms `A i`, is fixed
  -- by the signed translations along `δ̄ 𝔞₀ⁿ`, so by Fourier inversion it is `entireTheta F` for a
  -- vector `F`. Values of `F` are products of torsion values of monomials, which are integral.
  generalize hb : a / conj (δ : ℂ) = b
  have hδ : conj (δ : ℂ) ≠ 0 := right_ne_zero_of_mul (hN.trans_ne (Nat.cast_ne_zero.2 hN_ne))
  obtain rfl : a = b * conj (δ : ℂ) := (div_eq_iff hδ).1 hb
  obtain rfl : ε = 1 := hV.signs_eq_one
  let A (i : I × n) : (InfinitePlace (P.E s) × n → ℂ) →L[ℂ] ℂ :=
    resolutionLinearForm (b / P.areaScale) w i
  let B : RealComplexForm (InfinitePlace (P.E s) × n → ℂ) :=
    ∑ i, pullForm (A i) (m i.1 • C.hermitianForm)
  -- Isometry: the frame is tight of length `M`, and the area of `C` fixes the scale.
  have hB (u v : InfinitePlace (P.E s) × n → ℂ) : B u v = star u ⬝ᵥ v := by
    have h_norm : ‖(δ : ℂ)‖ ^ 2 = N := by exact_mod_cast (mul_conj' (δ : ℂ)).symm.trans hN
    refine sum_pullForm_resolutionLinearForm_apply hw ?_ u v
    rw [h_area, norm_mul, norm_conj, mul_pow, h_norm, mul_div_cancel_right₀ _ (mod_cast hN_ne)]
  let S : (InfinitePlace (P.E s) × n → ℂ) → ℂ := ∏ i, C.monomialSection (x i) ∘ A i
  have h_shift (i : I × n) (l : ℂ) (hl : l ∈ C.Λ) :
      C.twistedTranslate (m i.1) l (C.monomialSection (x i)) =
        C.multiplier l ^ m i.1 • C.monomialSection (x i) := by
    rw [← hx]
    exact thetaShift_of_mem (C.monomialSection_mem (x i)) hl
  have hS_diff : Differentiable ℂ S := by
    have hS : S = fun z ↦ ∏ i, C.monomialSection (x i) (A i z) := by
      ext z
      simp [S]
    rw [hS]
    fun_prop
  -- The forms `A i` take the real image of `δ̄ 𝔞₀ⁿ` to periods.
  have h_period (γ : n → P.E s) (hγ : γ ∈ idealLattice (P.E s) n) (i : I × n) :
      A i (realImage (star (algebraMap P.K (P.E s) δ) • γ)) ∈ C.Λ := by
    have h_eq : A i (realImage (star (algebraMap P.K (P.E s) δ) • γ)) =
        b * conj (δ : ℂ) * ∑ τ : InfinitePlace (P.E s), Φ τ (γ i.2) * conj (Φ τ (w i.1)) := by
      rw [resolutionLinearForm_realImage, mul_assoc]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, map_mul, ← map_star_CM, P.phi_algebraMap s τ,
        coe_star_eq_conj, mul_assoc]
    rw [h_eq]
    exact mul_sum_mul_conj_mem_lattice ha (hγ i.2) (hw.finiteImage_mem i.1)
  have hS_theta :
      IsThetaFunction (star (algebraMap P.K (P.E s) δ) • idealLattice (P.E s) n) S := by
    have h_form : fockForm (InfinitePlace (P.E s) × n) = B :=
      ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ (hB u v).symm
    refine ⟨hS_diff, ?_⟩
    rintro - ⟨γ, hγ, rfl⟩
    have h_traceOne (v : P.Φ s) : Φ v (WeilData.traceOne : P.E s) = quadGen P.d := by
      rw [P.traceOne_eq_betaKInE]
      exact P.phi_algebraMap s v _
    rw [← normalizedShift_realImage (b := conj (quadGen P.d) • 1) (fun u x ↦ by
      rw [h_traceOne, _root_.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul]),
      h_form]
    exact normalizedShift_prod_comp_of_mem_lattice h_shift A (h_period γ hγ)
  have hN_E : algebraMap P.K (P.E s) δ * star (algebraMap P.K (P.E s) δ) = N :=
    (Φ (P.tautPlace s)).injective <| by
      rw [map_mul, ← map_star_CM, P.phi_algebraMap s (P.tautPlace s),
        P.phi_algebraMap s (P.tautPlace s), coe_star_eq_conj,
        map_natCast]
      exact hN
  obtain ⟨F, hF, hΘ⟩ : ∃ F ∈ V.finitePart, entireTheta F = S :=
    V.exists_entireTheta_eq_of_isThetaFunction (coe_mem_Ô (algebraMap _ _ δ)) hN_ne hN_E hS_theta
  -- Translation by the finite image of `γ` shifts the factor `i` of `entireTheta F` by
  -- `-A i (realImage γ)`.
  have h_prod : IsResolutionProduct V C b w m (fun i ↦ C.monomialSection (x i)) F := by
    refine ⟨hF, fun i ↦ C.differentiable_monomialSection (x i), fun γ z ↦ ?_⟩
    rw [entireTheta_translate_finiteImage γ V hB, hΘ, thetaShift_prod, Finset.prod_apply]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Function.comp_apply, map_neg, resolutionLinearForm_realImage, ← mul_neg]
    rfl
  have h_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : n → 𝔸f (P.E s)) :
      ‖ιₚ (F (finVec y))‖ ≤ 1 :=
    h_prod.norm_iota_apply_le_one hN_ne hN hw.finiteImage_mem hx ha y
  refine ⟨F, h_prod, h_int, ?_⟩
  rw [hΘ]
  exact hS_theta

end New.General.Parameters

end
