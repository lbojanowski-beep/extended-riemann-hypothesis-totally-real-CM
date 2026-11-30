module

import Mathlib.Tactic.PNatToNat
import TauCeti.Analysis.Normed.Ring.Ultra
public import New.Derivatives.Vacuum.GeneralTightFrames
public import Lib.CM.ExplicitBounds
import Lib.Adelic.Adeles.StrongApproximation
import Lib.CM.ChowlaSelberg
import Lib.CM.FiniteLattices
import Lib.Cohomology.Etale.Basic
import Lib.Weil.Construction.CanonicalTheta
import Lib.Weil.Construction.FourierInversion

/-!
# The integral vacuum θ°: integrality and bounds of its values, standard data at p

Fix the parameters `P`, the field `E = P.E s` and a hermitian space `V` of rank `n` over it. The
integral vacuum θ° = `New.Parameters.intVacuum` is the vacuum scaled by `vacuumScale ^ n`. The
factor `New.Parameters.vacuumScale` is provided by
`New.Parameters.exists_mul_vacElem_integral_bounded` for the standard space of rank one. To obtain
it, a multiple of the vacuum is written as a sum of translates of one vector. For a standard space,
the values of θ° at the points `New.finVec x` are integral at every prime, have bounded conjugates,
and are not all zero. A vector `f` is read as the function `f y = θ(ϱ(y) f)` of adelic vectors `y`.

## Main definitions and results

* `New.Parameters.IsThetaProduct`, `New.Parameters.exists_isThetaProduct`: a vector whose theta
  function is the product of theta functions of a CM lattice along the resolution of powers of `ζ`,
  that is, along the vectors `ζᵏ / q₁`, `k < q₁`, which form a tight frame of `E` over `K`.
* `New.Parameters.standardData V δ`: the module of standard data at a prime `p`. Its scalars are the
  complex numbers that the `p`-adic place sends to integers, and it is spanned by the translates
  `V.finHeisenbergOp x θ°`, for the `x` with `δ x` integral above `p`.
* `New.Parameters.norm_intVacuum_le_one`: the values of θ° at the points `New.finVec x` are integral
  at every prime.
* `New.Parameters.norm_ringEquiv_intVacuum_le`: their conjugates under the automorphisms of `ℂ` are
  bounded; `New.Parameters.norm_gal_intVacuum_le` is the case of automorphisms over `K`.
* `New.Parameters.norm_dataInner_self_le`: a bound for `f` at these points bounds its squared norm
  `New.Space.dataInner f f`, the mean of `|f y| ^ 2` over adelic vectors modulo rational ones.
* `New.Parameters.exists_isJetConjugate_translates`: the conjugates of the jets of the translates of
  one vector that generates the finite part.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `New.Parameters.E`: The field E = K(ζ) obtained from K = ℚ(√-d) by adjoining a primitive root of
  unity ζ of order `P.q₁ s`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.Space.vacElem`: The vacuum: the product of the Gaussian and a twisted indicator of a lattice,
  as an element of 𝒮(V).
* `New.Space.IsStd`: The space `V` is standard: all its signs are `+1` and its point is the identity
  matrix.
-/

@[expose] public section
open New.Space

noncomputable section

namespace New.General.Parameters
open New

/-! ## The integral vacuum in rank one -/

section RankOne

open Real NeZero _root_.New.Space _root_.New.General.Space _root_.New.CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

/-- Explicit torsion bound: for the CM lattice `cmCurve` (`Ω₀ 𝓞_K`, `Ω₀ = cmPeriod`), every
automorphism `σ ∈ Gal(ℂ/K)`, and every `x ∈ K`, the conjugate of the normalized torsion value at
`x * cmPeriod` has modulus at most `exp (CMLattice.vacuumBoundConst P.d)`, where
`CMLattice.vacuumBoundConst d = 3 + Nat.sqrt d`. -/
lemma norm_gal_torsion_value_le (P : Parameters) (σ : Gal(ℂ/K P)) (x : K P) :
    ‖σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ 0)‖ ≤
      Real.exp (CMLattice.vacuumBoundConst P.d) :=
  P.cmCurve.norm_gal_twistedTranslate_theta_zero_le_exp_vacuumBoundConst
    latticeModule_cmCurve σ x

/-- Let `E` be a CM field with Weil data (the element `ȷ`, the idele `α` and the splitting character
that define the Weil representation), let `V` be standard and let `δ` be integral (in the finite
adelic integers `Ô E`) with `δ δ̄ = N ≠ 0`. Suppose that the theta functional `V.θ` takes the value
`1` at `F` and that `entireTheta F` is a theta function for `δ̄ 𝔞₀ⁿ`, that is, an entire function
fixed by the signed translations along `δ̄ 𝔞₀ⁿ`. Here `idealLattice E n = 𝔞₀ⁿ` is the lattice of
the rational vectors `γ` with `α⁻¹ γ` integral at all finite places. Then a nonzero multiple of the
vacuum is a sum of `N ^ (f n)` translates `finHeisenbergOp (a j) (ϱ(finVec b) F)`. Here `f` is the
number of infinite places, `n` the rank, `ϱ` the action of adelic vectors, and `finHeisenbergOp x`
is `ϱ(finVec x)` times the scalar `stdLattice.semichar x`. -/
lemma exists_smul_vac_eq_sum {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space E n ε} [V.IsStd] {δ : E} {N : ℕ}
    (hδ : ↑δ ∈ Ô E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) {F : 𝒮 V}
    (hF : IsThetaFunction (star δ • idealLattice E n) (entireTheta F)) (hθ : V.θ F = 1) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f E) (b : n → 𝔸f E),
      card Γ = N ^ card (NumberField.InfinitePlace E × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) := by
  obtain ⟨Y, Γ, _, _, y, γ, c, -, -, h_card, h_average, h_inversion⟩ :=
    V.exists_fourier_coefficients hδ hN_ne hN hF
  -- `h_average`: each `c i • vacElem` is a sum of translates of `F`; `h_inversion`: `F` times a
  -- power of `N` is the combination of translates of the vacuum with the coefficients `c i`.
  -- As `θ F = 1`, some Fourier coefficient is nonzero.
  obtain ⟨i, hi⟩ : ∃ i : Y, c i ≠ 0 := by
    by_contra! h_zero
    simpa [h_zero, hθ, hN_ne] using (congrArg V.θ h_inversion).symm
  exact ⟨c i, hi, Γ, inferInstance, _, _, h_card, h_average i⟩

/-- The coordinate `-u† y ∈ K` of `y ∈ E` along the vector `u = integralFrameVec s k / B` of the
integral tight frame of `E`, that is minus the trace from `E` to `K` of `y * star (u_k)`, divided
by `B = P.integralFrameBound s`. -/
noncomputable def zetaCoord (P : Parameters) (s : ℕ)
    (k : Fin P.degM'' × Fin (towerDeg s)) (y : P.E s) : K P :=
  -Algebra.trace P.K (P.E s) (y * star (P.integralFrameVec s k)) / P.integralFrameBound s

/-- The coordinate along a vector of the frame commutes with multiplication by elements of `K`. -/
lemma zetaCoord_smul {P : Parameters} {s : ℕ} (k : Fin P.degM'' × Fin (towerDeg s)) (a : K P)
    (y : P.E s) :
    P.zetaCoord s k (a • y) = a * P.zetaCoord s k y := by
  simp [zetaCoord, mul_div_assoc']

section ThetaProduct

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ}

/-- The twisted translate of the theta function of the CM lattice `C` by `Ω` times the coordinate
of `y ∈ E` along the `k`-th vector of `P.integralFrameVec s`. -/
def zetaCoordThetaTranslate (C : CMLattice P.d) (Ω : ℂˣ)
    (k : Fin P.degM'' × Fin (towerDeg s)) (y : P.E s) : ℂ → ℂ :=
  C.twistedTranslate 1 (P.zetaCoord s k y * Ω) C.θ

/-- The linear form along the `k`-th vector of `P.integralFrameVec s` in the coordinate `j`, for the
period `Ω` and the scale `c`. -/
def zetaLinearSeries [DecidableEq n] (Ω : ℂˣ) (c : ℂ)
    (k : Fin P.degM'' × Fin (towerDeg s)) (j : n) :
    MvPowerSeries (NumberField.InfinitePlace (P.E s) × n) ℂ :=
  linearSeries fun y : NumberField.InfinitePlace (P.E s) × n ↦ if y.2 = j then
    Ω.val / P.integralFrameBound s / P.areaScale * c *
      starRingEnd ℂ (Φ y.1 (P.integralFrameVec s k)) else 0

/-- The vector `F` is the product of copies of the theta function of `C` along the integral tight
frame `P.integralFrameVec s` of `E = P.E s`, with multiplicities `B * integralFrameMult s k`
(`B = P.integralFrameBound s`), in every coordinate. -/
structure IsThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) (C : CMLattice P.d) (Ω : ℂˣ)
    (e : ℕ+) (F : 𝒮 V) : Prop where
  /-- The vector lies in the finite part, the span of the translates of the vacuum by the operators
  `finHeisenbergOp`. -/
  mem_finitePart : F ∈ V.finitePart
  /-- The theta value of the translate by a rational vector `γ` is a product of values at `0` of
  twisted translates of the theta function of `C`. -/
  theta_translate (γ : n → P.E s) : V.θ (V.ϱ (finVec (finiteImage γ)) F) =
    ∏ k : Fin P.degM'' × Fin (towerDeg s), ∏ j : n,
      zetaCoordThetaTranslate C Ω k (γ j) 0 ^ (P.integralFrameBound s * P.integralFrameMult s k)
  /-- The series of jets `jetSeries c` of that translate is a product of Taylor series
  `taylorAtZero` at `0` of functions of one variable, each composed with a linear form. -/
  jetSeries_translate (γ : n → P.E s) (c : ℂ) :
    V.jetSeries c (V.ϱ (finVec (finiteImage γ)) F) =
      ∏ k : Fin P.degM'' × Fin (towerDeg s), ∏ j : n,
        (taylorAtZero (zetaCoordThetaTranslate C Ω k (γ j))).subst (zetaLinearSeries Ω c k j) ^
          (P.integralFrameBound s * P.integralFrameMult s k)
  /-- The values at finite points are integral at every prime `p`, for every `p`-adic place of `ℂ`
  (a ring homomorphism `ιₚ` from `ℂ` to `ℂ_[p]`). -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : n → 𝔸f (P.E s)) : ‖ιₚ (F (finVec x))‖ ≤ 1
  /-- The theta function of the vector is a theta function for `B * e * 𝔞₀ⁿ`. -/
  isThetaFunction :
    IsThetaFunction (star (P.integralFrameBound s * e : P.E s) • idealLattice (P.E s) n)
      (entireTheta F)

/-- The theta functional takes the value `1` at a theta product. -/
lemma IsThetaProduct.theta_eq_one [DecidableEq n] {V : Space (P.E s) n ε} {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} {F : 𝒮 V} (hF : IsThetaProduct V C Ω e F) : V.θ F = 1 := by
  have h0 := hF.theta_translate 0
  have h_fin0 : finVec (finiteImage (0 : n → P.E s)) = 0 := by
    rw [map_zero]
    ext i : 1
    exact Prod.ext rfl (mul_zero _)
  rw [h_fin0, Heisenberg.Rep.rho_zero_apply] at h0
  rw [h0]
  refine Finset.prod_eq_one fun k _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  have h_coord0 : P.zetaCoord s k 0 = 0 := by
    rw [zetaCoord, zero_mul, map_zero, neg_zero, zero_div]
  rw [Pi.zero_apply, zetaCoordThetaTranslate, h_coord0, ZeroMemClass.coe_zero, zero_mul,
    CMLattice.twistedTranslate, one_smul, thetaShift_zero, C.theta_zero, one_pow]

/-- Let `V` be standard and let `C` be a CM lattice of area `|Ω|² √d / 2` that contains a multiple
`Ω e`. Then `V` has a theta product for `C`, `Ω` and `e`. -/
lemma exists_isThetaProduct [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] {C : CMLattice P.d}
    {Ω : ℂˣ} {e : ℕ+} (he : Ω.val * e ∈ C.Λ) (h_area : C.area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ∃ F : 𝒮 V, IsThetaProduct V C Ω e F := by
  set B : ℕ := P.integralFrameBound s
  let δ : NumberField.RingOfIntegers P.K := B * e
  have hδ_coe : (δ : ℂ) = (B : ℂ) * (e : ℂ) := by
    dsimp only [δ]
    push_cast
    rfl
  have hN : (δ : ℂ) * starRingEnd ℂ δ = (((B * e) ^ 2 : ℕ) : ℂ) := by
    rw [hδ_coe, map_mul, map_natCast, map_natCast]
    push_cast
    ring
  have h_area' : C.area =
      ‖Ω.val * e‖ ^ 2 / (((B * e) ^ 2 : ℕ) : ℝ) * (B * B : ℕ) * √P.d / 2 := by
    rw [h_area, norm_mul, Complex.norm_natCast, mul_pow, Nat.cast_pow, Nat.cast_mul B e,
      Nat.cast_mul B B, mul_pow]
    have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne _)
    have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 e.ne_zero
    field_simp
  obtain ⟨F, hF, h_int, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame V δ
    (ne ((B * e) ^ 2)) hN (P.isTightFrame_integralFrame_mul s B).repeat_vectors
    (fun _ ↦ (1, 0, 0)) (fun _ ↦ rfl) he h_area'
  have h_scale : Ω.val * e / starRingEnd ℂ δ = Ω.val / B := by
    rw [hδ_coe, map_mul, map_natCast, map_natCast,
      mul_div_mul_right _ _ (Nat.cast_ne_zero.2 e.ne_zero)]
  have h_coord (k : Fin P.degM'' × Fin (towerDeg s)) (y : P.E s) :
      Ω.val / B * -∑ τ, Φ τ y * starRingEnd ℂ (Φ τ (P.integralFrameVec s k)) =
        P.zetaCoord s k y * Ω := by
    have h_sum : (Algebra.trace P.K (P.E s) (y * star (P.integralFrameVec s k)) : ℂ) =
        ∑ τ : NumberField.InfinitePlace (P.E s),
          Φ τ y * starRingEnd ℂ (Φ τ (P.integralFrameVec s k)) := by
      rw [coe_trace_eq_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_mul, map_star_complex, ← starRingEnd_apply]
    change _ = algebraMap P.K ℂ (P.zetaCoord s k y) * Ω
    rw [zetaCoord, map_div₀ (algebraMap P.K ℂ), (algebraMap P.K ℂ).map_neg,
      map_natCast (algebraMap P.K ℂ)]
    change _ = -(Algebra.trace P.K (P.E s) (y * star (P.integralFrameVec s k)) : ℂ) / B * Ω
    rw [h_sum]
    ring
  have h_mon : C.monomialSection (1, 0, 0) = C.θ := by
    ext z
    simp only [monomialSection, Pi.mul_apply, pow_one, pow_zero, Pi.one_apply, mul_one]
  have hδ_E : algebraMap P.K (P.E s) δ = (B * e : P.E s) := by
    dsimp only [δ]
    push_cast
    rfl
  refine ⟨F, hF.mem_finitePart, fun γ ↦ ?_, fun γ c ↦ ?_, h_int, by rwa [hδ_E] at h_periods⟩
  all_goals
    first
    | rw [hF.theta_translate γ]
    | rw [hF.jetSeries_translate γ c]
    rw [Fintype.prod_prod_type, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦
      (Finset.prod_congr rfl fun m _ ↦ ?_).trans
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [Pi.one_apply, h_mon, resolutionShift, h_scale, h_coord]
    rfl

/-- A standard space has a theta product of level one for the lattice `cmPeriod 𝓞_K` of
`cmCurve`. -/
lemma exists_isThetaProduct_cmCurve [DecidableEq n] (V : Space (P.E s) n ε) [V.IsStd] :
    ∃ F : 𝒮 V, IsThetaProduct V P.cmCurve P.cmPeriod 1 F :=
  exists_isThetaProduct V (by simpa using cmPeriod_mem_cmCurve_lattice)
    (by simp [QuadField.area_eq_of_eq_scaledIdeal latticeModule_cmCurve])

/-- In a standard space of rank `n`, a nonzero multiple of the vacuum is a sum of
`(B ^ 2) ^ (f n)` translates of a theta product `F` of level one, where `B = P.integralFrameBound s`. -/
lemma IsThetaProduct.exists_smul_vacElem_eq_sum [DecidableEq n] {V : Space (P.E s) n ε} [V.IsStd]
    {C : CMLattice P.d} {Ω : ℂˣ} {F : 𝒮 V} (hF : IsThetaProduct V C Ω 1 F) :
    ∃ c ≠ (0 : ℂ), ∃ (Γ : Type) (_ : Fintype Γ) (a : Γ → n → 𝔸f (P.E s)) (b : n → 𝔸f (P.E s)),
      card Γ = (P.integralFrameBound s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × n) ∧
      c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F) :=
  exists_smul_vac_eq_sum (δ := (P.integralFrameBound s * (1 : ℕ+) : P.E s)) (by simp)
    (ne (P.integralFrameBound s ^ 2)) (by simp [sq]) hF.isThetaFunction hF.theta_eq_one

end ThetaProduct

/-- With `f` the number of infinite places of `E = P.E s`, `B = P.integralFrameBound s`, and
`q₁ = P.q₁ s`, one has `(B ^ 2) ^ f ≤ exp ((2 * baseFrameBound * degM'') * q₁ ^ 2)`. -/
lemma sq_integralFrameBound_pow_card_infinitePlace_le (P : Parameters) (s : ℕ) :
    (((P.integralFrameBound s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ) ≤
      rexp ((2 * P.baseFrameBound * P.degM'' : ℕ) * (P.q₁ s : ℝ) ^ 2) := by
  have ht_le : towerDeg s ≤ P.q₁ s := Nat.le_mul_of_pos_left _ (NeZero.pos P.q₀)
  have hB_le : P.integralFrameBound s ≤ P.baseFrameBound * P.q₁ s :=
    Nat.mul_le_mul_left _ ht_le
  have hf_le : card (NumberField.InfinitePlace (P.E s) × Unit) ≤ P.degM'' * P.q₁ s := by
    rw [card_prod, card_unit, mul_one, ← Core.numInfPlaces, P.numInfPlaces_E s, mul_comm]
    exact Nat.mul_le_mul_left _ ht_le
  have h_exp : (P.baseFrameBound * P.q₁ s : ℝ) ≤ rexp (P.baseFrameBound * P.q₁ s) := by
    linarith [add_one_le_exp (P.baseFrameBound * P.q₁ s : ℝ)]
  calc (((P.integralFrameBound s ^ 2) ^ card (NumberField.InfinitePlace (P.E s) × Unit) : ℕ) : ℝ)
      = ((P.integralFrameBound s : ℝ) ^ (2 * card (NumberField.InfinitePlace (P.E s) × Unit))) := by
        rw [← pow_mul, Nat.cast_pow]
    _ ≤ ((P.baseFrameBound * P.q₁ s : ℕ) : ℝ) ^ (2 * (P.degM'' * P.q₁ s)) := by
        have h1 : (P.integralFrameBound s : ℝ) ≤ ((P.baseFrameBound * P.q₁ s : ℕ) : ℝ) :=
          Nat.cast_le.2 hB_le
        have h2 : 2 * card (NumberField.InfinitePlace (P.E s) × Unit) ≤ 2 * (P.degM'' * P.q₁ s) :=
          Nat.mul_le_mul_left 2 hf_le
        have h1_ge : (1 : ℝ) ≤ ((P.baseFrameBound * P.q₁ s : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos P.baseFrameBound_pos (NeZero.pos (P.q₁ s))
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _).trans (pow_le_pow_right₀ h1_ge h2)
    _ ≤ rexp (P.baseFrameBound * P.q₁ s) ^ (2 * (P.degM'' * P.q₁ s)) := by
        rw [Nat.cast_mul]
        exact pow_le_pow_left₀ (by positivity) h_exp _
    _ = rexp ((2 * P.baseFrameBound * P.degM'' : ℕ) * (P.q₁ s : ℝ) ^ 2) := by
        rw [← exp_natCast_mul]
        congr 1; push_cast; ring

/-- Explicit natural-number constant `C` in the bound `exp (C q₁²)` for the conjugates of the
values of the integral vacuum of rank one, given directly by `CMLattice.frameVacuumBoundConst`
(no `Classical.choose`). -/
def vacuumBoundConst (P : Parameters) : ℕ :=
  CMLattice.frameVacuumBoundConst P.d P.baseFrameBound P.degM''
    (∑ k : Fin P.degM'', P.baseFrameMult k)

/-- Explicit `O((1 + √d) * baseFrameBound * (degM'' + ∑ baseFrameMult))` upper bound on
`P.vacuumBoundConst`, directly from `Lib.CM.ExplicitBounds.frameVacuumBoundConst_le`. -/
lemma vacuumBoundConst_le_explicit (P : Parameters) :
    (P.vacuumBoundConst : ℝ) ≤
      2 * (P.baseFrameBound : ℝ) * P.degM'' +
        2 * (1 + √P.d) * (P.baseFrameBound : ℝ) *
          ((∑ k : Fin P.degM'', P.baseFrameMult k : ℕ) : ℝ) :=
  CMLattice.frameVacuumBoundConst_le P.d P.baseFrameBound P.degM''
    (∑ k : Fin P.degM'', P.baseFrameMult k)

/-- The integral vacuum in rank one: a nonzero multiple of the vacuum has values at the finite
points `finVec x` that are integral (`ιₚ` is the map to the `p`-adic complex numbers) and whose
conjugates over `K` have modulus at most `exp (P.vacuumBoundConst * q₁²)`. -/
lemma exists_mul_vacElem_integral_bounded (P : Parameters) (s : ℕ) : ∃ c ≠ (0 : ℂ),
    -- (a) the values are integral
    (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)),
      ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1) ∧
    -- (b) their conjugates are bounded
    ∀ (σ : Gal(ℂ/K P)) (x : Unit → 𝔸f (P.E s)),
      ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
        rexp (P.vacuumBoundConst * P.q₁ s ^ 2) := by
  let S_mult : ℕ := ∑ k : Fin P.degM'', P.baseFrameMult k
  set B : ℕ := P.integralFrameBound s
  let V : Space (P.E s) Unit 1 := stdSpace (P.E s) Unit
  obtain ⟨F, hF : IsThetaProduct V P.cmCurve P.cmPeriod 1 F⟩ := exists_isThetaProduct_cmCurve V
  obtain ⟨c, hc_ne, Γ, _, a, b, h_card, hc⟩ := hF.exists_smul_vacElem_eq_sum
  have h_sum_exp : ∑ k : Fin P.degM'' × Fin (towerDeg s), B * P.integralFrameMult s k ≤
      P.baseFrameBound * S_mult * P.q₁ s ^ 2 := by
    have h_eq : ∑ k : Fin P.degM'' × Fin (towerDeg s), B * P.integralFrameMult s k =
        P.baseFrameBound * S_mult * towerDeg s ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [integralFrameMult, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, B, integralFrameBound, S_mult]
      ring
    rw [h_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (NeZero.pos P.q₀)) 2)
  have h_value (σ : Gal(ℂ/K P)) (z : Unit → 𝔸f (P.E s)) :
      ‖σ (F (finVec z))‖ ≤
        rexp (CMLattice.vacuumBoundConst P.d) ^ (P.baseFrameBound * S_mult * P.q₁ s ^ 2) := by
    obtain ⟨γ, hγ⟩ : ∃ γ : Unit → P.E s, ratShift γ (entireTheta F) 0 = F (finVec z) :=
      (V.range_apply_finVec_eq_range_ratShift_entireTheta hF.mem_finitePart).le ⟨z, rfl⟩
    have h_theta : F (finVec z) = V.θ (V.ϱ (finVec (finiteImage (-γ))) F) := by
      rw [← entireTheta_zero_general, V.entireTheta_rho, neg_neg, hγ]
    calc ‖σ (F (finVec z))‖
      _ = ∏ k : Fin P.degM'' × Fin (towerDeg s),
            ‖σ (zetaCoordThetaTranslate P.cmCurve P.cmPeriod k (-γ ()) 0)‖ ^
              (B * P.integralFrameMult s k) := by
        rw [h_theta, hF.theta_translate, map_prod, norm_prod]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [Fintype.prod_unique, map_pow, norm_pow]
        rfl
      _ ≤ ∏ k : Fin P.degM'' × Fin (towerDeg s),
            rexp (CMLattice.vacuumBoundConst P.d) ^ (B * P.integralFrameMult s k) := by
        gcongr with k
        exact P.norm_gal_torsion_value_le σ _
      _ = rexp (CMLattice.vacuumBoundConst P.d) ^
            (∑ k : Fin P.degM'' × Fin (towerDeg s), B * P.integralFrameMult s k) := by
        rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ rexp (CMLattice.vacuumBoundConst P.d) ^ (P.baseFrameBound * S_mult * P.q₁ s ^ 2) :=
        pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) h_sum_exp
  refine ⟨c, hc_ne, fun p _ _ x ↦ ?_, fun σ x ↦ ?_⟩
  · exact V.norm_mul_vacElem_le_one_of_eq_sum (hF.norm_le_one p) hc x
  · calc ‖σ (c * V.vacElem (finVec x))‖
      _ ≤ ∑ k : Γ, ‖σ (F (finVec (x + (a k + b))))‖ := by
        rw [← V.smul_apply, hc, ← theta_rho]
        simp only [map_sum, theta_rho]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦
          V.norm_map_finHeisenbergOp_rho_finVec_apply σ (a k) b x F)
      _ ≤ card Γ *
            rexp (CMLattice.vacuumBoundConst P.d) ^ (P.baseFrameBound * S_mult * P.q₁ s ^ 2) :=
        (sum_le_sum fun k _ ↦ h_value σ _).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      _ ≤ rexp ((2 * P.baseFrameBound * P.degM'' : ℕ) * (P.q₁ s : ℝ) ^ 2) *
            rexp (CMLattice.vacuumBoundConst P.d) ^ (P.baseFrameBound * S_mult * P.q₁ s ^ 2) := by
        grw [h_card, sq_integralFrameBound_pow_card_infinitePlace_le P s]
      _ = rexp ((P.vacuumBoundConst : ℝ) * P.q₁ s ^ 2) := by
        rw [← exp_natCast_mul, ← exp_add]
        exact congrArg rexp (by
          simp only [vacuumBoundConst, CMLattice.frameVacuumBoundConst, S_mult]
          push_cast
          ring)

end RankOne

/-!
## The integral vacuum θ° and the module of standard data at p

These are the data to which the integrality of jets (`New.Parameters.norm_jet_jetSeries_le_one`)
applies.
-/

section StandardDataDefs

open NumberField Valued Submodule Fintype

/-- The scalar `c` normalises the vacuum of the standard space of rank one: it is nonzero, and the
values of `c • vacElem` at finite points are integral with bounded conjugates. -/
structure IsVacuumScale (P : Parameters) (s : ℕ) (c : ℂ) : Prop where
  /-- The scalar is nonzero. -/
  ne_zero : c ≠ 0
  /-- The values of `c • vacElem` are integral at every prime. -/
  norm_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (x : Unit → 𝔸f (P.E s)) :
    ‖ιₚ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤ 1
  /-- Their conjugates over `K` have norm at most `exp (C * q₁ ^ 2)`, where `C` is
  `vacuumBoundConst`. -/
  norm_gal_le (σ : Gal(ℂ/P.K)) (x : Unit → 𝔸f (P.E s)) :
    ‖σ (c * (stdSpace (P.E s) Unit).vacElem (finVec x))‖ ≤
      Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2)

/-- The nonzero number by which the vacuum of rank one is multiplied to have integral values with
bounded conjugates, chosen from `exists_mul_vacElem_integral_bounded`. -/
def vacuumScale (P : Parameters) (s : ℕ) : ℂ :=
  (P.exists_mul_vacElem_integral_bounded s).choose

theorem isVacuumScale_vacuumScale (P : Parameters) (s : ℕ) :
    P.IsVacuumScale s (P.vacuumScale s) := by
  obtain ⟨h_ne, h_int, h_conj⟩ := (P.exists_mul_vacElem_integral_bounded s).choose_spec
  exact ⟨h_ne, h_int, h_conj⟩

variable {P : Parameters} {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  (V : Space (P.E s) n ε)

/-- The integral vacuum: the vacuum of a space of rank `n` times `vacuumScale ^ n`. -/
def intVacuum : 𝒮 V := P.vacuumScale s ^ card n • V.vacElem

/-- The additive subgroup of vectors `x` of finite adeles that are integral after multiplication by
`δ`: all coordinates of `δ x` are integral at the places of `E` in `S`. Here `evalAt w` is the
component at the place `w`, and `v` is the valuation of the completion at `w`. -/
def integralAfter (δ : 𝓞 P.K) (S : FinPlace (P.E s) → Prop) : AddSubgroup (n → 𝔸f (P.E s)) where
  carrier := {x : n → 𝔸f (P.E s) | ∀ (i : n) (w : FinPlace (P.E s)), S w →
    v (evalAt w (algebraMap P.K (P.E s) δ * x i)) ≤ 1}
  zero_mem' i w _ := by
    rw [Pi.zero_apply, mul_zero, (evalAt w).map_zero, v.map_zero]
    exact zero_le
  add_mem' hx hy i w hw := by
    rw [Pi.add_apply, mul_add, (evalAt w).map_add]
    exact v.map_add_le (hx i w hw) (hy i w hw)
  neg_mem' hx i w hw := by
    rw [Pi.neg_apply, mul_neg, (evalAt w).map_neg, Valuation.map_neg]
    exact hx i w hw

/-- Standard data at `p`: the span over the ring `embValRing` (the complex numbers that the
`p`-adic place sends to integers) of the translates of the integral vacuum by the points that `δ`
makes integral above `p`. -/
def standardData {p : ℕ} [Fact p.Prime] [PadicPlace p] (δ : 𝓞 P.K) : Submodule embValRing (𝒮 V) :=
  span embValRing {V.finHeisenbergOp x (intVacuum V) | x ∈ integralAfter δ fun w ↦ ↑p ∈ w.asIdeal}

end StandardDataDefs

/-!
## Integrality, bounds and nonvanishing of the values of θ°

The point `New.finVec x` has finite part a fixed multiple of `x` and archimedean part zero.

`Gal(ℂ/K)` is the group of automorphisms of `ℂ` over `K = ℚ(√-d)`.
-/

section IntegralVacuum

open Fintype _root_.New.Space _root_.New.General.Space

@[simp] lemma vacuumScale_ne_zero (P : Parameters) (s : ℕ) : vacuumScale P s ≠ 0 :=
  (P.isVacuumScale_vacuumScale s).ne_zero

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {V : Space (P.E s) n ε} [V.IsStd]

/-- At a finite point `finVec x`, the integral vacuum of a standard space is the product over the
coordinates `x i` of the values of the scaled vacuum of rank one. -/
lemma intVacuum_finVec_eq_prod {x : n → 𝔸f (P.E s)} : intVacuum V (finVec x) =
    ∏ i : n, P.vacuumScale s * (stdSpace (P.E s) Unit).vacElem (finVec fun _ : Unit ↦ x i) := by
  have hx : (signedSpace (P.E s) ε).x = 1 := by
    simp only [signedSpace, IsStd.signs_eq_one V, Pi.one_apply, ↓reduceIte]
    exact map_one diagGL
  have hV : ∀ y : n → P.E s, V.vecAtPoint y = (signedSpace (P.E s) ε).vecAtPoint y := fun y ↦ by
    rw [vecAtPoint, vecAtPoint, IsStd.point_eq_one, hx]
  have h1 : ∀ y : Unit → P.E s,
      (stdSpace (P.E s) Unit).vecAtPoint y = (signedSpace (P.E s) 1).vecAtPoint y := fun _ ↦ rfl
  rw [intVacuum, Space.smul_apply, V.vacElem_apply_eq_prod_lineTheta hV,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(stdSpace (P.E s) Unit).vacElem_apply_eq_prod_lineTheta h1, Fintype.prod_unique,
    IsStd.signs_eq_one V]
  rfl

/-- The values of the integral vacuum of rank `n` at the points `finVec x`, with archimedean part
zero, are integral at every prime. -/
lemma norm_intVacuum_le_one {x : n → 𝔸f (P.E s)} {p : ℕ} [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (intVacuum V (finVec x))‖ ≤ 1 := by
  rw [intVacuum_finVec_eq_prod, map_prod, norm_prod]
  exact Finset.prod_le_one₀ (by simp) fun _ _ ↦ (P.isVacuumScale_vacuumScale s).norm_le_one p _

/-- The conjugates over `K` of the values of the integral vacuum of rank `n` have modulus at most
`exp (C q₁² n)`, with the constant `C = vacuumBoundConst` of the case of rank one. -/
lemma norm_gal_intVacuum_le {x : n → 𝔸f (P.E s)} (σ : Gal(ℂ/K P)) :
    ‖σ (intVacuum V (finVec x))‖ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card n := by
  rw [intVacuum_finVec_eq_prod, map_prod, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exact (P.isVacuumScale_vacuumScale s).norm_gal_le σ _

open NumberField InfinitePlace in
/-- Every automorphism of `ℂ` has the same absolute values as some automorphism over the
imaginary quadratic field `K`. -/
lemma exists_algEquiv_norm_eq (P : Parameters) (σ : ℂ ≃+* ℂ) :
    ∃ σ' : Gal(ℂ/P.K), ∀ z : ℂ, ‖σ z‖ = ‖σ' z‖ := by
  -- The field `P.K` has one infinite place: on it, `σ` or its complex conjugate is the inclusion.
  let φ : P.K →+* ℂ := RingHom.domRestrict (σ : ℂ →+* ℂ) P.K
  obtain h_fix | h_conj : φ = P.K.subtype ∨ ComplexEmbedding.conjugate φ = P.K.subtype :=
    mk_eq_iff.1 (Subsingleton.elim _ _)
  · exact ⟨.ofRingEquiv (f := σ) (RingHom.congr_fun h_fix), fun _ ↦ rfl⟩
  · exact ⟨.ofRingEquiv (f := σ.trans starRingAut) (RingHom.congr_fun h_conj),
      fun z ↦ (norm_star (σ z)).symm⟩

/-- All conjugates `σ (intVacuum V (finVec x))` under automorphisms `σ` of `ℂ` of the values at
`finVec x` of the integral vacuum of the standard space `V` of rank `card n` have modulus at most
`exp (C q₁²) ^ card n`. Here `q₁ = P.q₁ s` and `C = vacuumBoundConst` is the constant of the case of
rank one. -/
lemma norm_ringEquiv_intVacuum_le {x : n → 𝔸f (P.E s)} (σ : ℂ ≃+* ℂ) :
    ‖σ (intVacuum V (finVec x))‖ ≤ Real.exp (P.vacuumBoundConst * P.q₁ s ^ 2) ^ card n := by
  obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
  exact (hσ' _).trans_le (norm_gal_intVacuum_le σ')

/-- Let a vector `f` of a standard space be read as the function `f y = θ(ϱ(y) f)` of an adelic
vector `y`, with `θ` the theta functional. If `|f|` is at most `M` at all points `finVec x`, whose
archimedean part is zero, then `dataInner f f`, the mean of `|f|²`, has modulus at most `M ^ 2`. -/
lemma norm_dataInner_self_le {f : 𝒮 V} {M : ℝ}
    (h_bound : ∀ x : n → 𝔸f (P.E s), ‖f (finVec x)‖ ≤ M) :
    ‖V.dataInner f f‖ ≤ M ^ 2 := by
  -- `dataInner f f` is the mean of `|f| ^ 2`. By continuity it is enough to bound `f` at points
  -- whose archimedean part is rational. Translating by a rational vector changes `f` by a factor
  -- of norm one (`apply_vecAtPoint_add`) and moves such a point to one with archimedean part zero.
  suffices h_pointwise : ∀ y : n → 𝔸 (P.E s), ‖f y * starRingEnd ℂ (f y)‖ ≤ M ^ 2 by
    rw [V.dataInner_eq_quotMean]
    exact norm_quotMean_le _ h_pointwise
  have hf : Continuous fun y : n → 𝔸 (P.E s) ↦ f y :=
    continuous_eval.comp (continuous_const.prodMk continuous_id)
  refine isClosed_property (.piMap fun _ ↦ denseRange_Φ.prodMap denseRange_id)
    (isClosed_le ((hf.mul (Complex.continuous_conj.comp hf)).norm) continuous_const)
    fun (p : n → P.E s × 𝔸f (P.E s)) ↦ ?_
  let γ (i : n) : P.E s := -(p i).1
  let x : n → 𝔸f (P.E s) := finCoord fun i ↦ (0, (γ i : 𝔸f (P.E s)) + (p i).2)
  have h_point : V.vecAtPoint γ + Pi.map (fun _ ↦ Prod.map (RingHom.pi Φ) id) p = finVec x := by
    have hvec : V.vecAtPoint γ = toAdele ∘ γ := by
      simp only [vecAtPoint, IsStd.point_eq_one, inv_one, Units.val_one,
        LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.one_mulVec]
      rfl
    rw [hvec]
    ext i : 1
    refine Prod.ext ?_ ?_
    · change RingHom.pi Φ (-(p i).1) + RingHom.pi Φ (p i).1 = 0
      rw [map_neg (RingHom.pi (Φ (E := P.E s))), neg_add_cancel]
    · change (algebraMap (P.E s) (𝔸f (P.E s)) (γ i) + (p i).2) =
        (WeilData.α (E := P.E s)).val * ((WeilData.α (E := P.E s))⁻¹.val *
          (algebraMap (P.E s) (𝔸f (P.E s)) (γ i) + (p i).2))
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [← V.apply_vecAtPoint_add _ γ, h_point, norm_mul, (starRingEnd ℂ).map_mul, norm_mul,
    norm_mul, Complex.norm_conj, Complex.norm_conj, Heisenberg.norm_eq_one, one_mul, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h_bound x) 2

/-- For a standard space `V`, there is a finite adelic vector `x` such that the integral vacuum
`intVacuum V` is nonzero at the point `finVec x`. -/
lemma exists_intVacuum_ne_zero : ∃ x : n → 𝔸f (P.E s), intVacuum V (finVec x) ≠ 0 := by
  -- Otherwise the vacuum vanishes at all points `finVec x`, and `norm_dataInner_self_le` with
  -- `M = 0` contradicts its norm being `1`.
  by_contra! h_zero
  have h_le : ‖V.dataInner V.vacElem V.vacElem‖ ≤ 0 ^ 2 :=
    norm_dataInner_self_le fun x ↦ by simpa [intVacuum] using h_zero x
  norm_num [V.dataInner_vacElem_vacElem] at h_le

end IntegralVacuum

/-!
## Conjugates of the jets of the translates of one vector

The product of copies of the theta function along the vectors `ζᵏ / q₁` (the resolution of powers
of `ζ`) also serves to compute the action of the automorphisms of `ℂ` over `K` on jets.
-/

section ConjugateTranslates

open Real NeZero _root_.New.Space _root_.New.General.Space _root_.New.CMLattice Finset Submodule MvPowerSeries Fintype Set Notation Pointwise

/-- The number `bigOmega P s`, which is `exp (chowlaSelbergConst d) * 2π / rootDiscr E`, is
positive. Here `chowlaSelbergConst d` is `γ - Re L'/L(1, χ_K)`, with `γ` Euler's constant. -/
lemma bigOmega_pos {P : Parameters} {s : ℕ} : 0 < bigOmega P s := by
  simp [bigOmega, rootDiscr_pos, pi_pos, exp_pos]

/-- The scale `jetScale = periodFactor * areaScale / cmPeriod`, at which the Taylor series of theta
functions are taken, is nonzero. -/
@[simp] lemma jetScale_ne_zero {P : Parameters} {s : ℕ} : jetScale P s ≠ 0 := by
  -- `periodFactor` is the quotient of `vacuumRoot` by the unit `chowlaSelbergUnit` of the formula
  -- of Chowla and Selberg, and both are nonzero by their norms.
  have h_root : P.vacuumRoot s ≠ 0 := fun h_zero ↦ by
    have h := P.norm_gal_vacuumRoot s 1
    rw [h_zero, map_zero (1 : Gal(ℂ/K P)), norm_zero, zero_pow two_ne_zero] at h
    exact (div_pos (rootDiscr_pos _)
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (ne _))))).ne h
  have h_unit : P.chowlaSelbergUnit ≠ 0 := fun h_zero ↦ by
    have h := P.area_mul_norm_chowlaSelbergUnit_sq 1
    rw [h_zero, map_zero (1 : Gal(ℂ/K P)), norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact (mul_pos (mul_pos pi_pos (exp_pos _)) (div_pos (mul_pos two_pos pi_pos)
      (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (ne _)))))).ne h
  exact div_ne_zero (mul_ne_zero (div_ne_zero h_root h_unit) P.areaScale.ne_zero)
    P.cmPeriod.ne_zero

/-- Let `cmCurve` be the CM lattice `cmPeriod 𝓞_K` and `galConjugate σ` its conjugate by `σ`, with
`E = P.E s`, `K = K P` and `d = P.d`. If the period parallelogram of the conjugate lattice has the
area `|Ω|² √d / 2`, then the scale `σ periodFactor / Ω * areaScale` has the squared norm
`(bigOmega P s)⁻¹`. Here `bigOmega P s` is `exp (γ - Re L'/L(1, χ_K)) * 2π / rootDiscr E`, with `γ`
Euler's constant and `rootDiscr E` the root discriminant of `E`. Here `areaScale` is `√(2π / √d)`
and `periodFactor` is `vacuumRoot / chowlaSelbergUnit`. The denominator is the number chosen in the
formula of Chowla and Selberg for `cmCurve`. -/
lemma norm_gal_periodFactor_div_mul_areaScale_sq (P : Parameters) (s : ℕ) {σ : Gal(ℂ/K P)} {Ω : ℂˣ}
    (h_area : (P.cmCurve.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √P.d / 2) :
    ‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2 = (P.bigOmega s)⁻¹ := by
  -- Divide `‖σ vacuumRoot‖ ^ 2 * π = rootDiscr E / √d * π` by the formula of Chowla and Selberg.
  calc ‖σ (P.periodFactor s) / Ω * P.areaScale‖ ^ 2
    _ = ‖σ (P.vacuumRoot s)‖ ^ 2 * π /
          ((P.cmCurve.galConjugate σ).area * ‖σ P.chowlaSelbergUnit‖ ^ 2) := by
      have h_as_sq : ‖(P.areaScale : ℂ)‖ ^ 2 = 2 * π / √P.d := by
        change ‖(√(2 * π / √P.d) : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
      rw [h_area, periodFactor, map_div₀, norm_mul, norm_div, norm_div, mul_pow, div_pow, div_pow,
        h_as_sq, div_div, div_mul_div_comm, div_mul_eq_mul_div, div_div_eq_mul_div]
      congr 1 <;> ring
    _ = NumberField.rootDiscr (P.E s) / √P.d * π /
          (π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d)) := by
      rw [P.norm_gal_vacuumRoot s σ, P.area_mul_norm_chowlaSelbergUnit_sq σ]
    _ = (P.bigOmega s)⁻¹ := by
      rw [bigOmega]
      field [ne]

section FixedSpace

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] {ε : n → ℤˣ} [DecidableEq n]

/-- Let `V` be a space and `F` a vector of `𝒮 V`. Suppose `c • vacElem`, with `c ≠ 0`, is a sum of
translates `finHeisenbergOp (a j) (ϱ(finVec b) F)`. Then the finite part `finitePart` (the span of
the vectors `finHeisenbergOp z vacElem`) is contained in the span of the translates `ϱ(finVec x) F`
over all finite adelic vectors `x`. -/
lemma finitePart_le_span_translates {V : Space (P.E s) n ε} {F : 𝒮 V} {c : ℂ} (hc_ne : c ≠ 0)
    {Γ : Type} [Fintype Γ] {a : Γ → n → 𝔸f (P.E s)} {b : n → 𝔸f (P.E s)}
    (hc : c • V.vacElem = ∑ j : Γ, V.finHeisenbergOp (a j) (V.ϱ (finVec b) F)) :
    V.finitePart ≤ span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) := by
  rw [finitePart, span_le, range_subset_iff]
  intro z
  rw [(eq_inv_smul_iff₀ hc_ne).2 hc, map_smul, map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  simp only [finHeisenbergOp, _root_.smul_apply, map_smul, rho_finVec_rho_finVec,
    smul_smul]
  exact Submodule.smul_mem _ _ (subset_span (mem_range_self _))

/-- The series `zetaLinearSeries Ω c k j` is the linear form `Ω / q₁ / areaScale * c * ∑ w, conj (Φ
w ζᵏ) * z (w, j)` in the variables `z`, the sum being over the infinite places `w` of `E = P.E s`.
Here `ζ` is the root of unity that generates `E` over `K`, and `Φ w` is the complex embedding chosen
at `w`. An automorphism `σ` of `ℂ` over `K`, applied to the coefficients, takes this form for the
period `cmPeriod` and the scale `jetScale` to that for the period `Ω` and the scale
`σ periodFactor / Ω * areaScale`, up to the permutation `placePerm s σ` of the infinite places
induced by `σ`. Here `q₁` is the order of `ζ`, `areaScale = √(2π / √d)`,
`periodFactor = vacuumRoot / chowlaSelbergUnit` and
`jetScale = periodFactor * areaScale / cmPeriod`. -/
lemma map_zetaLinearSeries (σ : Gal(ℂ/K P)) (Ω : ℂˣ)
    (k : Fin P.degM'' × Fin (towerDeg s)) (j : n) :
    (zetaLinearSeries P.cmPeriod (P.jetScale s) k j).map (σ : ℂ →+* ℂ) =
      (zetaLinearSeries Ω (σ (P.periodFactor s) / Ω * P.areaScale) k j).rename
        (Prod.map (placePerm s σ).symm id) := by
  have h_left :
      P.cmPeriod.val / P.integralFrameBound s / P.areaScale * P.jetScale s =
        P.periodFactor s / P.integralFrameBound s := by
    rw [jetScale]
    have h1 : (P.cmPeriod : ℂ) ≠ 0 := P.cmPeriod.ne_zero
    have h2 : (P.areaScale : ℂ) ≠ 0 := P.areaScale.ne_zero
    field_simp
  have h_right :
      Ω.val / P.integralFrameBound s / P.areaScale * (σ (P.periodFactor s) / Ω * P.areaScale) =
        σ (P.periodFactor s) / P.integralFrameBound s := by
    have h1 : (Ω : ℂ) ≠ 0 := Ω.ne_zero
    have h2 : (P.areaScale : ℂ) ≠ 0 := P.areaScale.ne_zero
    field_simp
  simp only [zetaLinearSeries, h_left, h_right, linearSeries, map_sum, smul_eq_C_mul, map_mul,
    map_C, map_X, rename_C, rename_X]
  exact Fintype.sum_equiv ((placePerm s σ).prodCongr 1) _ _ fun ⟨w, i⟩ ↦ by
    rw [Equiv.prodCongr_apply, Prod.map_apply, Prod.map_apply, Equiv.Perm.one_apply, id_eq,
      Equiv.symm_apply_apply]
    split_ifs
    · rw [(σ : ℂ →+* ℂ).map_mul, map_div₀ (σ : ℂ →+* ℂ), map_natCast (σ : ℂ →+* ℂ),
        starRingEnd_apply, starRingEnd_apply, ← map_star_complex, ← map_star_complex]
      change C (σ (P.periodFactor s) / P.integralFrameBound s *
        σ (Φ w (star (P.integralFrameVec s k)))) * X (w, i) = _
      rw [apply_Phi_eq_Phi_placePerm]
    · rw [(σ : ℂ →+* ℂ).map_zero]

lemma exists_rational_translate_eq {V : Space (P.E s) n ε} {F : 𝒮 V} (hF_mem : F ∈ V.finitePart)
    {β : 𝔸f P.K} {U : P.K → Set (𝔸f P.K)}
    (hU : ∀ x : P.K, U x ∈ nhds (β * algebraMap P.K (𝔸f P.K) x)) (γ : n → P.E s) :
    ∃ a : P.K, V.ϱ (finVec (finAdeleIncl P.K (P.E s) β • finiteImage γ)) F =
        V.ϱ (finVec (finiteImage (a • γ))) F ∧
      ∀ (k : Fin P.degM'' × Fin (towerDeg s)) (i : n),
        algebraMap P.K (𝔸f P.K) (a * P.zetaCoord s k (γ i)) ∈ U (P.zetaCoord s k (γ i)) := by
  have h_lc : IsLocallyConstant
      fun β' : 𝔸f P.K ↦ V.ϱ (finVec (finAdeleIncl P.K (P.E s) β' • finiteImage γ)) F :=
    (isLocallyConstant_rho_finVec hF_mem).comp_continuous
      ((continuous_adeleMap (f := algebraMap P.K (P.E s))).smul continuous_const)
  have h_coord : ∀ᶠ β' in nhds β, ∀ (k : Fin P.degM'' × Fin (towerDeg s)) (i : n),
      β' * algebraMap P.K (𝔸f P.K) (P.zetaCoord s k (γ i)) ∈ U (P.zetaCoord s k (γ i)) :=
    Filter.eventually_all.2 fun k ↦ Filter.eventually_all.2 fun i ↦
      (continuous_mul_const _).continuousAt.preimage_mem_nhds (hU _)
  obtain ⟨a, ha_translate, ha_coord⟩ :=
    denseRange_algebraMap_finAdele.mem_nhds ((h_lc.eventually_eq β).and h_coord)
  refine ⟨a, ?_, by simpa only [map_mul] using ha_coord⟩
  rw [← ha_translate, adeleMap_algebraMap, algebraMap_smul, ← map_smul, algebraMap_smul]

lemma IsThetaProduct.isJetConjugate_of_map_taylorAtZero_eq {V : Space (P.E s) n ε}
    {σ : Gal(ℂ/K P)} {Ω : ℂˣ} {e e' : ℕ+} {F F' : 𝒮 V}
    (hF : IsThetaProduct V P.cmCurve P.cmPeriod e F)
    (hF' : IsThetaProduct V (P.cmCurve.galConjugate σ) Ω e' F') {γ γ' : n → P.E s}
    (h_series : ∀ (k : Fin P.degM'' × Fin (towerDeg s)) (j : n),
      MvPowerSeries.map (σ : ℂ →+* ℂ) (taylorAtZero
        (zetaCoordThetaTranslate P.cmCurve P.cmPeriod k (γ j))) =
        taylorAtZero (zetaCoordThetaTranslate (P.cmCurve.galConjugate σ) Ω k (γ' j))) :
    IsJetConjugate σ (placePerm s σ) (P.jetScale s) (σ (P.periodFactor s) / Ω * P.areaScale)
      (V.ϱ (finVec (finiteImage γ)) F) (V.ϱ (finVec (finiteImage γ')) F') := by
  simp only [IsJetConjugate, hF.jetSeries_translate, hF'.jetSeries_translate, map_prod, map_pow]
  refine prod_congr rfl fun k _ ↦ prod_congr rfl fun j _ ↦
    congrArg (· ^ (P.integralFrameBound s * P.integralFrameMult s k)) ?_
  have h_subst (Ω' : ℂˣ) (c : ℂ) : HasSubst fun _ : Unit ↦ zetaLinearSeries (s := s) Ω' c k j :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_linearSeries _
  rw [PowerSeries.subst, PowerSeries.subst, map_subst (h_subst _ _), h_series]
  simp only [map_zetaLinearSeries σ Ω k j, rename_eq_subst]
  rw [subst_comp_subst_apply (h_subst _ _)
    (hasSubst_of_constantCoeff_zero (a := X ∘ Prod.map (placePerm s σ).symm id) fun _ ↦
      constantCoeff_X _)]

end FixedSpace

/-- For each automorphism `σ` of `ℂ` over `K` there is a finite adele `B σ` of `E` such that every
standard space `V` has a vector `F` of the finite part with `θ F = 1`, whose translates
`ϱ(finVec x) F` span the finite part, and, for each `σ`, a vector `F'` of the finite part and a
scale `t` with `|t|² = 1 / bigOmega` such that `σ` takes the jets of the translate of `F` by `x`, at
the scale `jetScale`, to those of the translate of `F'` by `B σ • x` at the scale `t`, with the
infinite places permuted by `σ`. Here `θ` is the theta functional of `V`, `finVec x` is the adelic
vector with finite part a fixed multiple of `x` and archimedean part zero, and `jetScale` and
`bigOmega` are the scale and the period constant attached to `P` and `s`. -/
lemma exists_isJetConjugate_translates (P : Parameters) (s : ℕ) :
    ∃ B : Gal(ℂ/K P) → 𝔸f (P.E s),
    ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (P.E s) n ε) [V.IsStd],
      ∃ F ∈ V.finitePart, V.θ F = 1 ∧
        V.finitePart ≤ span ℂ (Set.range fun x : n → 𝔸f (P.E s) ↦ V.ϱ (finVec x) F) ∧
        ∀ σ : Gal(ℂ/K P), ∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
          ∀ x : n → 𝔸f (P.E s), IsJetConjugate σ (placePerm s σ) (P.jetScale s) t
            (V.ϱ (finVec x) F) (V.ϱ (finVec (B σ • x)) F') := by
  -- Complex multiplication gives, for each `σ`, a number `Ω σ` with a multiple `Ω σ * e` in the
  -- conjugate lattice and an adele `β σ`: for `x'` in a neighbourhood `U σ x` of `β σ * x`, `σ`
  -- maps the Taylor series of `θ` translated by `x cmPeriod` to that of its conjugate translated by
  -- `x' * Ω σ`. The vectors `F`, `F'` are the theta products for the two lattices.
  let C (σ : Gal(ℂ/K P)) : CMLattice P.d := P.cmCurve.galConjugate σ
  have h_cm (σ : Gal(ℂ/K P)) : ∃ (Ω : ℂˣ) (β : 𝔸f P.K),
      (C σ).area = ‖Ω.val‖ ^ 2 * √P.d / 2 ∧ (∃ e : ℕ+, Ω.val * e ∈ (C σ).latticeModule) ∧
      ∀ x : P.K, ∃ U ∈ nhds (β * x), ∀ x' : P.K, ↑x' ∈ U →
        taylorVia σ (P.cmCurve.twistedTranslate 1 (x * P.cmPeriod) P.cmCurve.θ) =
          taylorAtZero ((C σ).twistedTranslate 1 (x' * Ω) (C σ).θ) := by
    obtain ⟨Ω, β, h_area, h_multiple, h_translate⟩ :=
      complex_multiplication_theta P.cmCurve σ latticeModule_cmCurve
    exact ⟨Ω, β, h_area, h_multiple, h_translate⟩
  choose Ω β h_area h_multiple U hU h_translate using h_cm
  refine ⟨fun σ ↦ finAdeleIncl P.K (P.E s) (β σ), fun {n _ _ ε} V _ ↦ ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : 𝒮 V, IsThetaProduct V P.cmCurve P.cmPeriod 1 F :=
    exists_isThetaProduct_cmCurve V
  refine ⟨F, hF.mem_finitePart, hF.theta_eq_one, ?_, fun σ ↦ ?_⟩
  · -- The vacuum is a combination of translates of `F`, and so are its translates.
    obtain ⟨c, hc_ne, Γ, _, a, b, -, hc⟩ := hF.exists_smul_vacElem_eq_sum
    exact finitePart_le_span_translates hc_ne hc
  obtain ⟨e, he⟩ := h_multiple σ
  obtain ⟨F', hF'⟩ : ∃ F' : 𝒮 V, IsThetaProduct V (C σ) (Ω σ) e F' :=
    exists_isThetaProduct V he (h_area σ)
  let B : 𝔸f (P.E s) := finAdeleIncl P.K (P.E s) (β σ)
  let t : ℂ := σ (P.periodFactor s) / Ω σ * P.areaScale
  refine ⟨t, F', hF'.mem_finitePart, P.norm_gal_periodFactor_div_mul_areaScale_sq s (h_area σ),
    fun y ↦ ?_⟩
  -- Both sides are locally constant in `y` and the rational points are dense, so let `y` be a
  -- rational point `γ`.
  have h_lc : IsLocallyConstant
      fun y : n → 𝔸f (P.E s) ↦ (V.ϱ (finVec y) F, V.ϱ (finVec (B • y)) F') :=
    (isLocallyConstant_rho_finVec hF.mem_finitePart).prodMk
      ((isLocallyConstant_rho_finVec hF'.mem_finitePart).comp_continuous (continuous_const_smul B))
  refine denseRange_finiteImage.induction_on y
    ⟨h_lc {f | ¬IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f.1 f.2}⟩ fun γ ↦ ?_
  -- Take `x₀ ∈ K` so near to `β σ` that translating `F'` by `B γ` or by `x₀ γ` is the same, and
  -- that `x₀ * x` lies in `U σ x` for each coordinate `x` of `γ`.
  obtain ⟨x₀, h_rational, h_coord⟩ : ∃ x₀ : P.K,
      V.ϱ (finVec (B • finiteImage γ)) F' = V.ϱ (finVec (finiteImage (x₀ • γ))) F' ∧
      ∀ (k : Fin P.degM'' × Fin (towerDeg s)) (i : n),
        ↑(x₀ * P.zetaCoord s k (γ i)) ∈ U σ (P.zetaCoord s k (γ i)) :=
    exists_rational_translate_eq hF'.mem_finitePart (hU σ) γ
  -- Both translates are now rational, and their factors correspond by complex multiplication.
  suffices IsJetConjugate σ (placePerm s σ) (P.jetScale s) t (V.ϱ (finVec (finiteImage γ)) F)
    (V.ϱ (finVec (finiteImage (x₀ • γ))) F') by rwa [h_rational]
  refine hF.isJetConjugate_of_map_taylorAtZero_eq hF' fun k j ↦ ?_
  rw [zetaCoordThetaTranslate, zetaCoordThetaTranslate, Pi.smul_apply, zetaCoord_smul]
  exact h_translate σ _ _ (h_coord k j)

end ConjugateTranslates

end New.General.Parameters

end
