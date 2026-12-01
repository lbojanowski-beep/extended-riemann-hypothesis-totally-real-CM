module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion
import TauCeti.Analysis.Complex.AppellHumbert.LatticeSigma
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
public import Lib.General.Analysis.MeanValueAndTaylor
public import Lib.General.NumberTheory.ImaginaryQuadraticField
public import Lib.Shimura.ComplexTheta.AppellHumbertData

/-!
# Sigma and Weierstrass functions, lattice invariants and lattices with complex multiplication

Let `L` be a period pair with lattice Λ, Weierstrass function ℘ and invariants g₂, g₃. The sigma
function `PeriodPair.σ` is the reduced sigma function of `L`, an odd theta function for the form
H(l, z) = (π/A)·l̄·z, where A is the area of Λ; it differs from the classical Weierstrass sigma
function by a factor exp(cz²).

## Main definitions and results

* `New.IsAppellHumbert.finrank_thetaSpace_nsmul`: the theta functions for `(m H, χ^m)` have
  dimension `m`.
* `PeriodPair.σ`, `New.sigma_add_mul_sigma_sub`: for u and v outside Λ,
  σ(u + v)σ(u − v) = (℘(v) − ℘(u))σ(u)²σ(v)².
* `PeriodPair.exists_weierstrassP_eq_of_cubic`: every point of `y² = 4x³ - g₂x - g₃` is
  `(℘ z, ℘' z)`.
* `New.sigma_two_mul`: the duplication formula `σ(2z) = -℘'(z) σ(z)⁴`.
* `New.CMLattice d`: a lattice `Λ` with a point `t` of order two such that `℘''(t) = 2` and a
  square root `a₁` of `12 ℘(t)`. For `d ≠ 0` the lattice is also stable under multiplication by
  `New.quadInt d`, and neither `ω t` nor `ω̄ t` lies in it, where `ω = New.quadGen d`.
* `New.exists_lattice_eq_mul_tau`: every lattice is a(ℤτ + ℤ) with τ in the upper half plane.
* `New.g₂_pow_three_sub_g₃_sq_eq_discriminant`: g₂³ − 27 g₃² of that lattice in terms of Δ(τ).

Notions from other files:
* `New.RealComplexForm.thetaSpace` Λ B χ: the entire f with f(z + l) = χ(l)·exp(B(l, z) + B(l,
  l)/2)·f(z) for l ∈ Λ. A `New.ThetaTori.LatticeForm Λ` is a form B that carries Λ in its type.
* `New.RealComplexForm.riemannForm`: the Riemann form of B, E(u, v) = Im(B(u, v) − B(v, u))/(2π).
* `New.IsAppellHumbert`: Appell–Humbert data: Re B is symmetric, and on Λ one has |χ| = 1 and
  χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)).

## Relation to the literature

Known result: Sigma and theta functions of a lattice, their addition and doubling formulas, and
uniformisation. Here sigma is Tau Ceti's reduced sigma function `PeriodPair.reducedSigma`, and the
origin is moved to a point of order two. Uniformisation comes from the vanishing of
modular forms of negative weight. Source: J. Silverman, The Arithmetic of Elliptic Curves, VI, and
Advanced Topics (1994), I.5; A. Weil, Elliptic Functions according to Eisenstein and Kronecker
(1976); for uniformisation, A. Sutherland, 18.783 Lecture 15 (2023), Cor. 15.12.
-/

public section

/-- The sigma function of `L`: the reduced sigma function of `L`, an odd theta function for
`L.hermitianForm` and the multiplier `New.sigmaSign L`, with derivative `1` at `0`. -/
noncomputable def PeriodPair.σ (L : PeriodPair) : ℂ → ℂ :=
  L.reducedSigma

end

@[expose] public section

noncomputable section

/-!
## The sigma function of a lattice and its addition formula
-/

section SigmaFunction

open Complex ComplexConjugate Module Basis PeriodPair Submodule New AddSubgroup Set IsAppellHumbert

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

/-- Two entire functions `f` and `g` that agree off the translate `-t + L.lattice` of the lattice
of `L` agree everywhere. -/
lemma PeriodPair.eq_of_eq_off_lattice (t : ℂ) (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : ∀ z : ℂ, z + t ∉ L.lattice → f z = g z) :
    ∀ z : ℂ, f z = g z := by
  -- The exceptional set is countable, so its complement is dense; the set where `f = g` is closed.
  have h_dense : Dense (range fun l : L.lattice ↦ (l : ℂ) - t)ᶜ :=
    (countable_range _).dense_compl ℝ
  exact congrFun <| hf_diff.continuous.ext_on h_dense hg_diff.continuous fun z hz ↦
    h_eq z fun h_mem ↦ hz ⟨⟨z + t, h_mem⟩, add_sub_cancel_right z t⟩

/-- The area of the period parallelogram spanned by `ω₁` and `ω₂`. -/
def PeriodPair.area : ℝ := |(conj L.ω₁ * L.ω₂).im|

/-- The hermitian form (l, z) ↦ (π/A)·l̄·z on ℂ, A the area of the lattice of L, as a map
real-linear in l and complex-linear in z. -/
def PeriodPair.hermitianForm : ThetaTori.LatticeForm L.lattice :=
  (Real.pi / L.area) • (ContinuousLinearMap.mul ℂ ℂ).restrictScalars ℝ ∘L conjCLE

/-- Multiplication by a maps the lattice of L into that of M, and a·ā·area(L) = N·area(M). For a ≠ 0
this says that multiplication by a is an isogeny of degree N from L to M. -/
@[simp] def PeriodPair.IsIsogeny (M : PeriodPair) (a : ℂ) (N : ℕ) : Prop :=
  (∀ x ∈ L.lattice, a * x ∈ M.lattice) ∧ a * conj a * L.area = N * M.area

namespace New

private lemma area_eq_covolume (L : PeriodPair) : L.area = ZLattice.covolume L.lattice := by
  rw [ZLattice.covolume_eq_abs_im L.lattice L.latticeBasis, PeriodPair.latticeBasis_zero,
    PeriodPair.latticeBasis_one, PeriodPair.area]

/-- The fundamental period parallelogram area `L.area` of a lattice is strictly positive. -/
@[simp]
lemma area_pos : 0 < L.area :=
  area_eq_covolume L ▸ ZLattice.covolume_pos L.lattice

/-- The degree of a lattice endomorphism is the squared absolute value of its multiplier. -/
lemma _root_.PeriodPair.IsIsogeny.mul_conj_eq {L : PeriodPair} {a : ℂ} {N : ℕ}
    (h : L.IsIsogeny L a N) : a * conj a = N :=
  mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (area_pos L).ne') h.2

open scoped Classical in
/-- The multiplier of the sigma function: `1` on twice the lattice, `-1` elsewhere. -/
def sigmaSign (w : ℂ) : ℂ := if w / 2 ∈ L.lattice then 1 else -1

@[simp] lemma hermitianForm_apply (l z : ℂ) :
    L.hermitianForm l z = Real.pi / L.area * (z * conj l) := by
  simp [hermitianForm, field]

/-- The Riemann form of the hermitian form (π/A)·l̄z of a period lattice of area A takes (u, v)
to Im(ūv)/A. -/
lemma riemannForm_hermitianForm (u v : ℂ) :
    L.hermitianForm.riemannForm u v = (conj u * v).im / L.area := by
  have im_sub : (L.hermitianForm u v - L.hermitianForm v u).im =
      2 * Real.pi * ((conj u * v).im / L.area) := by simp; ring
  simp only [riemannForm, AddMonoidHom.mk'_apply, LinearMap.mk₂_apply, im_sub]
  field

variable {L}

open scoped Classical in
/-- The form H(l, z) = (π/A)·l̄·z and the multiplier `New.sigmaSign` are Appell–Humbert data
for the lattice. -/
instance isAppellHumbert_hermitianForm : IsAppellHumbert L.hermitianForm (sigmaSign L) where
  re_symm u v := by simp [field]
  norm_eq_one l _ := by simp [sigmaSign, apply_ite]
  semicharacter l hl m hm := by
    have h := congrArg ((↑) : Circle → ℂ)
      ((ZLattice.sigmaSignData L.lattice).semichar_add_eq_circleExp_mul ⟨l, hl⟩ ⟨m, hm⟩)
    have hsign (x : L.lattice) : (ZLattice.sigmaSign L.lattice x : ℂ) = sigmaSign L x := by
      rw [ZLattice.coe_sigmaSign, sigmaSign]
    have hE : (ZLattice.sigmaSignData L.lattice).riemannForm l m =
        L.hermitianForm.riemannForm m l := by
      rw [ZLattice.riemannForm_sigmaSignData_apply, riemannForm_hermitianForm, area_eq_covolume,
        mul_comm]
    simp only [ZLattice.semichar_sigmaSignData, Circle.coe_mul, Circle.coe_exp, hsign,
      Submodule.coe_add, hE, ofReal_mul] at h
    rw [h, mul_right_comm (Real.pi : ℂ)]
    ring

/-- If multiplication by the complex number a maps the lattice of L into the lattice of M, then
a·ā·area(L) = N·area(M) for some natural number N. -/
lemma exists_isIsogeny_of_mul_mem_lattice {M : PeriodPair} {a : ℂ}
    (ha : ∀ x ∈ L.lattice, a * x ∈ M.lattice) : ∃ N : ℕ, L.IsIsogeny M a N := by
  obtain ⟨N, hN⟩ := ZLattice.exists_isIsogeny L.lattice (L' := M.lattice) (a := a) <| by
    rintro _ ⟨x, hx, rfl⟩
    exact ha x hx
  refine ⟨N, ha, ?_⟩
  rw [mul_conj', area_eq_covolume, area_eq_covolume]
  exact_mod_cast hN.norm_sq_mul_covolume

/-- The Riemann form `E` of `L.hermitianForm` is positive: `E(u, iu) > 0` for every `u ≠ 0`. -/
instance : IsPosRiemann L.hermitianForm := ⟨by simp [← normSq_apply, riemannForm_hermitianForm]⟩

/-- For Appell–Humbert data `(H, χ)` with `H = L.hermitianForm` and `m ≠ 0`, the theta functions
for `(m H, χ ^ m)` form a space of dimension `m`.

This is Frobenius's dimension formula for theta functions, in one variable. -/
lemma IsAppellHumbert.finrank_thetaSpace_nsmul [h : IsAppellHumbert L.hermitianForm χ] [NeZero m] :
    finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) = m := by
  let χ' : L.lattice → Circle := fun l ↦ ⟨χ l, mem_sphere_zero_iff_norm.mpr (h.norm_eq_one l l.2)⟩
  have hχ' : ZLattice.IsAppellHumbertMultiplier L.lattice χ' := by
    intro l m' n hn
    have hE : L.hermitianForm.riemannForm m' l = n := by
      rw [← hn, ZLattice.im_hermitianForm, riemannForm_hermitianForm, area_eq_covolume, mul_comm]
    have hsemi := h.semicharacter l l.2 m' m'.2
    rw [hE, ofReal_intCast, mul_comm (_ * I), exp_intCast_mul, exp_pi_mul_I] at hsemi
    change χ (l + m' : ℂ) = (-1 : ℂ) ^ n * χ l * χ m'
    rw [hsemi]
    ring
  have h_eq : (m • L.hermitianForm).thetaSpace (χ ^ m) =
      (m • ZLattice.appellHumbertData L.lattice χ' hχ').thetaSpace := by
    have h_exp (l z : ℂ) : (m • L.hermitianForm) l z + (m • L.hermitianForm) l l / 2 =
        m * Real.pi * (z * conj l + ‖l‖ ^ 2 / 2) / ZLattice.covolume L.lattice := by
      simp [area_eq_covolume, mul_conj']
      ring
    ext f
    rw [ZLattice.mem_thetaSpace_nsmul_appellHumbertData_iff]
    exact and_congr_right fun _ ↦
      ⟨fun hf l z ↦ by simpa only [χ', Pi.pow_apply, h_exp] using hf l l.2 z,
       fun hf l hl z ↦ by simpa only [χ', Pi.pow_apply, h_exp] using hf ⟨l, hl⟩ z⟩
  rw [h_eq]
  exact ZLattice.finrank_thetaSpace_nsmul_appellHumbertData hχ' (NeZero.ne m)

lemma sigma_mem_thetaSpace : L.σ ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by
  refine ⟨L.differentiable_reducedSigma, fun l hl z ↦ ?_⟩
  have h := (TauCeti.AppellHumbertData.mem_thetaSpace_iff _).mp
    L.reducedSigma_mem_thetaSpace_sigmaSignData |>.2 ⟨l, hl⟩ z
  rw [ZLattice.factor_sigmaSignData, ZLattice.coe_sigmaSign, ← area_eq_covolume] at h
  refine h.trans ?_
  congr 3
  rw [hermitianForm_apply, hermitianForm_apply, mul_conj']
  ring

@[fun_prop]
lemma differentiable_sigma : Differentiable ℂ L.σ := L.differentiable_reducedSigma

@[simp]
lemma sigma_neg (z : ℂ) : L.σ (-z) = -L.σ z := L.reducedSigma_neg z

@[simp] lemma sigma_apply_zero : L.σ 0 = 0 := L.reducedSigma_zero

@[simp] lemma deriv_sigma_zero : deriv L.σ 0 = 1 := L.deriv_reducedSigma_zero

/-- The sigma function `L.σ` of `L` vanishes at `z` if and only if `z` lies in the period lattice of
`L`. -/
@[simp] lemma sigma_eq_zero_iff {z : ℂ} : L.σ z = 0 ↔ z ∈ L.lattice :=
  L.reducedSigma_eq_zero_iff

/-- At every point `z` of the period lattice of `L`, the derivative of the sigma function `L.σ` is
non-zero, so the zeros of `L.σ` are simple. -/
lemma deriv_sigma_ne_zero {z : ℂ} (hz : z ∈ L.lattice) : deriv L.σ z ≠ 0 :=
  ZLattice.deriv_ne_zero_of_mem_thetaSpace
    (ZLattice.sigmaSignData_def L.lattice ▸ L.reducedSigma_mem_thetaSpace_sigmaSignData)
    (fun h ↦ by simpa [h] using L.deriv_reducedSigma_zero) L.reducedSigma_zero hz

/-- The addition formula of the sigma function: for `u` and `v` off the lattice,
`σ (u + v) σ (u - v) = (℘ v - ℘ u) σ(u)² σ(v)²`. -/
lemma sigma_add_mul_sigma_sub {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    L.σ (u + v) * L.σ (u - v) = (℘[L] v - ℘[L] u) * (L.σ u ^ 2 * L.σ v ^ 2) := by
  rw [PeriodPair.σ, L.reducedSigma_add_mul_reducedSigma_sub hu hv]
  ring

end New

end SigmaFunction

/-!
## Points of the Weierstrass cubic and derivatives of ℘

* `New.deriv_derivWeierstrassP`: `℘'' = 6 ℘² - g₂/2` off the lattice.
-/

section WeierstrassP

open PeriodPair Set Submodule New IsAppellHumbert

/-- Every complex solution (x, y) of y² = 4x³ − g₂x − g₃ is (℘(z), ℘′(z)) for some z outside the
lattice of L. -/
lemma PeriodPair.exists_weierstrassP_eq_of_cubic (L : PeriodPair) (x y : ℂ)
    (h_cubic : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  obtain ⟨z, hz, h_wp⟩ := L.exists_weierstrassP_eq x
  have h_sq : ℘'[L] z ^ 2 = y ^ 2 := by rw [L.derivWeierstrassP_sq z hz, h_wp, h_cubic]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_sq with h_pos | h_neg
  · exact ⟨z, hz, h_wp, h_pos⟩
  · exact ⟨-z, by simpa, by simpa, by simp [h_neg]⟩

@[fun_prop]
lemma New.analyticAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

@[fun_prop]
lemma New.analyticAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

/-- Duplication formula for the sigma function σ of L: for z outside the lattice,
σ(2z) = −℘′(z)·σ(z)⁴. -/
lemma New.sigma_two_mul (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.σ (2 * z) = -℘'[L] z * L.σ z ^ 4 := by
  have _ := hz
  exact L.reducedSigma_two_mul z

/-! The zeros of the Weierstrass derivative are the points whose double lies in the lattice,
by `PeriodPair.derivWeierstrassP_eq_zero_iff`. -/

/-- The second derivative of the Weierstrass function ℘ of L: for z outside the lattice,
℘′′(z) = 6℘(z)² − g₂/2. -/
lemma New.deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 :=
  L.deriv_derivWeierstrassP hz

end WeierstrassP

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

section CMLatticeDefs

open Complex PeriodPair ComplexConjugate NumberField

namespace New

/-! ### Taylor series -/

/-- The Taylor series of f at 0 with the ring homomorphism ι : ℂ → K applied to its
coefficients. -/
abbrev taylorVia {K : Type*} [Semiring K] (ι : ℂ →+* K) (f : ℂ → ℂ) : PowerSeries K :=
  (taylorAtZero f).map ι

/-! ### Lattices with complex multiplication -/

/-- A lattice `Λ` with a point `t` of order two modulo `Λ`, scaled so that `℘''(t) = 2`, and a
square root `a₁` of `12 ℘(t)`. If `d ≠ 0`, then moreover `Λ` is stable under the ring of integers of
`ℚ(√-d)`, and neither `ω t` nor `ω̄ t` lies in `Λ`, where `ω = (1 + √-d) / 2`. For `d = 0` these two
conditions are void. -/
structure CMLattice (d : ℕ) extends periodPair : PeriodPair where
  /-- The point `t`, of order two modulo the lattice. -/
  t : ℂ
  /-- A square root of `12 ℘(t)`. -/
  a₁ : ℂ
  /-- The scaling of the lattice: `g₂ = 12 ℘(t)² - 4`, which says `℘''(t) = 2` because
  `℘'' = 6 ℘² - g₂ / 2` off the lattice. -/
  g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4
  /-- If `d ≠ 0`, the lattice is stable under the ring of integers of `ℚ(√-d)`. -/
  mul_mem_of_quadInt [NeZero d] {a : ℂ} :
      a ∈ quadInt d → ∀ ⦃x : ℂ⦄, x ∈ periodPair.lattice → a * x ∈ periodPair.lattice
  /-- `2 t` lies in the lattice. -/
  two_t_mem : t + t ∈ periodPair.lattice
  /-- `t` does not lie in the lattice. -/
  t_notMem : t ∉ periodPair.lattice
  /-- If `d ≠ 0`, neither `ω t` nor `ω̄ t` lies in the lattice, where `ω = (1 + √-d) / 2`. -/
  quadGen_mul_t_notMem [NeZero d] :
      quadGen d * t ∉ periodPair.lattice ∧ conj (quadGen d) * t ∉ periodPair.lattice
  /-- `a₁² = 12 ℘(t)`. -/
  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) (m : ℕ)

/-! ### Sections and the functions θ, x, y -/

/-- The period lattice Λ ⊂ ℂ of `C`. -/
abbrev Λ : Submodule ℤ ℂ := C.lattice

/-- The twisted translation T of degree m by the point y, for the form mH with
H = `C.hermitianForm`: (T f)(z) = exp(−mπ(zȳ + |y|²/2)/A)·f(z + y), A the area of Λ. -/
abbrev twistedTranslate (y : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := (m • C.hermitianForm).thetaShift y f

/-- The multiplier χ : l ↦ ±exp(2πi E(l,t)), with sign + exactly when l/2 ∈ Λ, and E the Riemann
form of H = `C.hermitianForm`. -/
def multiplier (l : ℂ) : ℂ := sigmaSign C.periodPair l * C.hermitianForm.riemannPhase l C.t

/-- The sections of degree m: theta functions for the lattice Λ with hermitian form mH and
multiplier χ^m. -/
abbrev sections : Submodule ℂ (ℂ → ℂ) := (m • C.hermitianForm).thetaSpace (C.multiplier ^ m)

/-- The function z ↦ (T_tσ)(z)/(T_tσ)(0): the twisted translate of the sigma function by the
2-torsion point t, normalised to 1 at 0. -/
def θ (z : ℂ) : ℂ := C.twistedTranslate 1 C.t C.σ z / C.twistedTranslate 1 C.t C.σ 0

/-- The function x(z) = ℘(z + t) − ℘(t) for the lattice Λ and its 2-torsion point t. -/
def translatedX (z : ℂ) : ℂ := ℘[C.periodPair] (z + C.t) - ℘[C.periodPair] C.t

/-- The function y(z) = ½(℘′(z + t) − a₁x(z)), where x(z) = ℘(z + t) − ℘(t). -/
def translatedY (z : ℂ) : ℂ := (℘'[C.periodPair] (z + C.t) - C.a₁ * C.translatedX z) / 2

/-- The entire function G = σ·(σ′θ − σ·(θ′ + ½a₁θ)), written as a pointwise product of functions. It
equals yθ³ off t + Λ, with y = `C.translatedY`. -/
def translatedYThetaCube : ℂ → ℂ := C.σ * (deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ))

/-- The Weierstrass derivative vanishes at the distinguished point of order two. -/
lemma derivWeierstrassP_t_eq_zero : ℘'[C.periodPair] C.t = 0 :=
  (C.periodPair.derivWeierstrassP_eq_zero_iff C.t).2 (by simpa [two_mul] using C.two_t_mem)

/-- The function `y = C.translatedY`, given by `y(z) = ½(℘′(z + t) − a₁(℘(z + t) − ℘(t)))`, vanishes
at `0`, since `℘'` vanishes at the point `t` of order two. -/
@[simp]
lemma translatedY_zero : C.translatedY 0 = 0 := by
  simp [translatedY, translatedX, C.derivWeierstrassP_t_eq_zero]

end CMLattice

end New

end CMLatticeDefs

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants

* `New.weierstrass_disc_ne_zero`: g₂³ − 27 g₃² ≠ 0, because Δ has no zero.
-/

section LatticeInvariants

open UpperHalfPlane ModularForm PeriodPair Real Complex

namespace New

/-- The area of the period parallelogram is |ω₂|²·|Im(ω₁/ω₂)|. -/
lemma area_eq_norm_sq_mul_abs_im (L : PeriodPair) :
    L.area = ‖L.ω₂‖ ^ 2 * |(L.ω₁ * L.ω₂⁻¹).im| := by
  have hω₂ : normSq L.ω₂ ≠ 0 := normSq_eq_zero.not.2 (L.indep.ne_zero 1)
  have h_im : -((starRingEnd ℂ) L.ω₁ * L.ω₂).im = normSq L.ω₂ * (L.ω₁ * L.ω₂⁻¹).im := by
    simp only [mul_im, conj_re, conj_im, inv_re, inv_im]
    field
  rw [area, ← abs_neg, h_im, abs_mul, abs_of_nonneg (normSq_nonneg L.ω₂), normSq_eq_norm_sq]

/-- Every period lattice is a(ℤτ + ℤ) with a ≠ 0 and τ in the upper half plane: e enumerates it by
(m, n) ↦ a(mτ + n). The area of its period parallelogram (`PeriodPair.area`) is then |a|² Im τ. -/
lemma exists_lattice_eq_mul_tau (L : PeriodPair) :
    ∃ (a : ℂ) (τ : ℍ) (e : ℤ × ℤ ≃ L.lattice),
      (∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) ∧
      a ≠ 0 ∧
      L.area = ‖a‖ ^ 2 * τ.im := by
  have hω₂ : L.ω₂ ≠ 0 := L.indep.ne_zero 1
  -- Take `a = ω₂` and `τ = k ω₁ / ω₂`, the sign `k` chosen to make the imaginary part positive.
  obtain ⟨k, hk⟩ : ∃ k : ℤˣ, |(L.ω₁ * L.ω₂⁻¹).im| = ((k : ℤˣ) * L.ω₁ * L.ω₂⁻¹).im := by
    obtain h_pos | h_neg := abs_choice (L.ω₁ * L.ω₂⁻¹).im
    · exact ⟨1, by simpa using h_pos⟩
    · exact ⟨-1, by simpa [add_comm] using h_neg⟩
  let ratio : ℂ := (k : ℤˣ) * L.ω₁ * L.ω₂⁻¹
  have h_area : L.area = ‖L.ω₂‖ ^ 2 * ratio.im := by rw [area_eq_norm_sq_mul_abs_im, hk]
  have h_im : 0 < ratio.im :=
    pos_of_mul_pos_right ((area_pos L).trans_eq h_area) (sq_nonneg ‖L.ω₂‖)
  let e : ℤ × ℤ ≃ L.lattice := (k.mulLeft.prodCongr 1).trans L.latticeEquivProd.symm.toEquiv
  refine ⟨L.ω₂, ⟨ratio, h_im⟩, e, fun p ↦ ?_, hω₂, h_area⟩
  calc (e p : ℂ) = (k : ℤˣ) * p.1 * L.ω₁ + p.2 * L.ω₂ := by simp [e, latticeEquiv_symm_apply]
    _ = L.ω₂ * (p.1 * ratio + p.2) := by simp [ratio, field]

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₂³ − 27 g₃² = (2π/a)¹² Δ(τ), where Δ
is the modular discriminant. -/
lemma g₂_pow_three_sub_g₃_sq_eq_discriminant {L : PeriodPair} {a : ℂ} {τ : ℍ}
    {e : ℤ × ℤ ≃ L.lattice} (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (2 * π / a) ^ 12 * discriminant τ := by
  have ha : a ≠ 0 := by
    rintro rfl
    have h0 : L.ω₁ = 0 := by simpa using h_enum (e.symm ⟨L.ω₁, L.ω₁_mem_lattice⟩)
    exact L.indep.ne_zero 0 h0
  let c : ℂˣ := Units.mk0 a ha
  have hlat : L.lattice = (c • τ.periodPair).lattice := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, hp⟩ := e.surjective ⟨z, hz⟩
      have hzp : z = (c : ℂ) * (p.1 * τ + p.2) := by simpa [c, hp] using h_enum p
      rw [hzp, PeriodPair.mul_mem_lattice_smul_iff]
      exact τ.intCast_mul_add_intCast_mem_lattice_periodPair p.1 p.2
    · intro hz
      rw [PeriodPair.lattice_smul, Submodule.mem_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨m, n, rfl⟩ := mem_lattice.1 hw
      simpa [c, h_enum (m, n)] using (e (m, n)).property
  calc L.g₂ ^ 3 - 27 * L.g₃ ^ 2
    _ = L.weierstrassCurve.Δ := L.weierstrassCurve_Δ.symm
    _ = (a ^ 12)⁻¹ * τ.periodPair.weierstrassCurve.Δ := by
          rw [PeriodPair.weierstrassCurve_eq_smul_of_lattice_eq hlat,
            WeierstrassCurve.variableChange_Δ]
          simp [c]
    _ = (2 * π / a) ^ 12 * discriminant τ := by
          rw [UpperHalfPlane.weierstrassCurve_Δ_periodPair]
          ring

lemma weierstrass_disc_ne_zero (L : PeriodPair) : g₂ L ^ 3 - 27 * g₃ L ^ 2 ≠ 0 :=
  L.weierstrassCurve_Δ ▸ L.weierstrassCurve_Δ_ne_zero

end New

end LatticeInvariants

end
