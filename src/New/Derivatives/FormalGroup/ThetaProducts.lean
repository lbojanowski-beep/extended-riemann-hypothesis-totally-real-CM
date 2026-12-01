module

public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.NumberTheory.Padics.Coupling.NormalForm
import TauCeti.NumberTheory.Padics.Coupling.Resolution
import TauCeti.NumberTheory.Padics.Coupling.Scale
import TauCeti.RingTheory.PowerSeries.Rescale
public import New.Derivatives.Divisibility.NormalForm
public import New.Derivatives.FormalGroup.Resolution
public import New.Derivatives.Vacuum.GeneralTightFrames
public import Lib.CM.FormalGroup.PrimeNotation
import New.Derivatives.FormalGroup.Exponent

/-!
# The normal form of theta products at non-split primes

The file treats products of theta functions at a prime `p` that is not split in `K = ℚ(√-d)`. Here
`θ` is the theta function of the CM curve, `y` the parameter `C.translatedY` of the curve, composed
with the forms `u† z`, and `E` is `K` with a root of unity adjoined.

The vectors `u` of `Eⁿ` form a resolution of the identity and are integral above `p`. The partner of
an infinite place `τ` of `E` is `-p ^ e τ`, and `Γ_e` is the coupling of the places with their
partners. Congruences modulo `π_p` between powers at a place and conjugation at its partner lead to
a normal form for `∏ θ(u_j† z) ^ m j` times an integral series in the `y(u† z)`.

## Main definitions and results

* `New.Parameters.norm_pow_succ_div_mul_piPrimeInt`: `‖c_ϖ π_p‖ = p ^ (-1 / (p - 1))`.
* `New.Parameters.exists_hasNormalForm`: at a non-split prime `p`, for a resolution of the identity
  by vectors `u` integral above `p`, the product `∏ θ(u_j† z) ^ m j` times an integral series in the
  `y(u† z)` has the normal form.

Notions from other files:
* `New.piPrime`, `New.piPrimeInt`: the number `π_p`, which is `√-d` if `p = d` and `p` otherwise, in
  `ℂ` and in the valuation ring (through the embedding `ιₚ : ℂ → ℂ_p`).
* `New.chiK`, `New.partnerExponents`: the character `χ_K`, with `χ_K(p) ≠ 1` at non-split `p`, and
  the set `I_p°` of exponents `e`: the odd ones if `p` is inert, all if `p = d`, none if `p` splits.
* `New.IsResolution`: the vectors `u` with multiplicities `m` satisfy `z = ∑ m j (u_j† z) u_j`,
  where `u† z = ∑ conj (τ(u_c)) z_(τ,c)`.
* `New.coupling`, `New.HasNormalForm`: `Γ_e = ∑ z_(τ,c) ^ p ^ e * z_(τ',c)` with `τ'` the partner
  of `τ`, and `F(ϖ z) = W exp (c_ϖ ∑ λ_{e j} Γ_e ^ p ^ j)` with `W` integral.
-/

@[expose] public section

open MvPolynomial (jetPairing jetPairing_eq_sum jetPairing_monomial jetPairing_mul_X
  map_jetPairing)
open New New.CMLattice

/-! ## Substitution of a linear form -/

section LinearForm

open Finset MvPowerSeries Nat Finsupp

namespace New.General

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X]

open MvPolynomial

/-- The coefficient of `z ^ D` in `g(∑ c_x z_x)` is `c ^ D g⁽ⁿ⁾(0) / D!` with `n = |D|`, where
`c ^ D = ∏ c_x ^ D_x`, `D! = ∏ D_x!` and `g⁽ⁿ⁾(0)` is `n!` times the `n`-th coefficient of `g`. -/
@[simp] lemma coeff_subst_linearSeries {D : X →₀ ℕ} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    (g.subst (linearSeries c)).coeff D =
      (∏ x : X, c x ^ D x) * (D.degree ! * g.coeff D.degree) / ∏ x : X, ((D x)! : ℂ_[p]) := by
  -- Apply the chain rule to the jet along the monomial `z ^ D`, and evaluate both jets.
  have h_monomial : linSubst (fun _ : Unit ↦ c) (monomial D 1) =
      (∏ x : X, c x ^ D x) • MvPolynomial.X () ^ D.degree := by
    simp only [linSubst, aeval_monomial]
    simp [prod_fintype, smul_pow, prod_smul, prod_pow_eq_pow_sum, degree_eq_sum]
  have h_chain : jetPairing (monomial D 1) (g.subst (linearSeries c)) =
      jetPairing (linSubst (fun _ : Unit ↦ c) (monomial D 1)) g :=
    jet_subst_linearSeries (fun _ : Unit ↦ c) (monomial D 1) g
  rw [h_monomial, X_pow_eq_monomial, map_smul, LinearMap.smul_apply, jetPairing_monomial,
    jetPairing_monomial] at h_chain
  rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun x _ ↦ mod_cast factorial_ne_zero (D x)), mul_comm]
  simpa [prod_fintype, PowerSeries.coeff] using h_chain

/-- Scaling all variables of `g(∑ c_x z_x)` by `a` is scaling the variable of `g` by `a`. -/
@[simp] lemma rescale_subst_linearSeries {a : ℂ_[p]} (c : X → ℂ_[p]) (g : PowerSeries ℂ_[p]) :
    rescale (fun _ : X ↦ a) (g.subst (linearSeries c)) = (g.rescale a).subst (linearSeries c) := by
  ext D
  simp [coeff_subst_linearSeries, prod_pow_eq_pow_sum, degree_eq_sum, field]

end New.General

end LinearForm

/-!
## Partners of places and couplings

The congruence for powers at partners compares two ring maps on generators of `𝓞 E`. It turns the
identity `∑ m_j τ(u_{j,c}) (u_j† z) = z_(τ,c)` into the congruence for the coupling.
-/

section Partner

open MvPowerSeries ComplexConjugate NumberField Finset

namespace New.General

/-- An element of the valuation ring of `ℂ_p` is divisible by `π_p` (`√-d` if `p = d`, else `p`)
exactly when its norm is at most that of `π_p`. -/
lemma piPrimeInt_dvd_iff {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]
    {x : valRingCp p} : piPrimeInt d ∣ x ↔ ‖(x : ℂ_[p])‖ ≤ ‖ιₚ (piPrime d p)‖ :=
  valRingCp.dvd_iff_norm_le

namespace Parameters

/-- Let `p` be non-split in `K = ℚ(√-d)` (`χ_K(p) ≠ 1`) and let `ϖ` have valuation
`ρ_p = varpiValuation P.d p`, which is `1 / (p² - 1)` if `p` is inert and `1 / (2 p - 2)` if
`p = d`. Then `c_ϖ π_p` has valuation `1 / (p - 1)`, where `c_ϖ = ϖ ^ (p + 1) / p` and `π_p` is
`√-d` if `p = d` and `p` otherwise. -/
lemma norm_pow_succ_div_mul_piPrimeInt (P : Parameters) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hp : chiK P.d p ≠ 1) {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ = p ^ (-varpiValuation P.d p)) :
    ‖ϖ ^ (p + 1) / p * (piPrimeInt P.d : valRingCp p)‖ = p ^ (-(1 / (p - 1)) : ℝ) := by
  rw [one_div]
  obtain ⟨rfl, -⟩ | ⟨h_ne, h_split | h_inert⟩ := chiK_cases P.d p
  · rw [varpiValuation_self, show (2 * (P.d : ℝ) - 2) = 2 * ((P.d : ℝ) - 1) by ring] at hϖ
    exact TauCeti.norm_pow_succ_div_mul_eq_rpow_of_norm_eq_rpow_neg_half hϖ
      (by rw [norm_piPrimeInt, piPrimeValuation_self])
  · exact absurd h_split hp
  · rw [varpiValuation_of_inert h_inert] at hϖ
    have hπ : ((piPrimeInt P.d : valRingCp p) : ℂ_[p]) = (p : ℂ_[p]) := by
      simp [piPrimeInt, piPrime, h_ne]
    rw [hπ]
    exact TauCeti.norm_pow_succ_div_mul_prime_eq_rpow hϖ

/-- Let `E = P.E s`, `e ∈ partnerExponents P.d p`, and `τ : P.Φ s`. Then
`conj (τ(y)) ^ p ^ e ≡ partner(τ)(y)` modulo `π_p` for `y` in `E` integral at all primes above `p`. -/
lemma norm_conj_pow_sub_partner_le {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] {e : ℕ}
    (he : e ∈ partnerExponents P.d p) (τ : P.Φ s) {y : P.E s} (hy : IsIntegralAbove p y) :
    ‖ιₚ (conj (Φ τ y)) ^ p ^ e - ιₚ (Φ (P.partner s p e τ) y)‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  -- Write `y = α / N` with `N` prime to `p`, use the congruence for `conj α`, and cancel the unit
  -- `N ^ p ^ e ≡ N`.
  obtain ⟨N, hN, h_integral⟩ := isIntegralAbove_iff_exists_coprime_denominator.mp hy
  let α : 𝓞 (P.E s) := ⟨(N : P.E s) * y, h_integral⟩
  have hα : N * y = (α : P.E s) := rfl
  let a : valRingCp p := ⟨ιₚ (conj (Φ τ y)), hy.norm_conj_le_one _⟩
  let b : valRingCp p := ⟨ιₚ (Φ (P.partner s p e τ) y), hy.norm_le_one (ιₚ.comp _)⟩
  have h_int : piPrimeInt P.d ∣ (N * a) ^ p ^ e - N * b := by
    simpa [piPrimeInt_dvd_iff, a, b, ← hα, coe_star_ringOfIntegers, map_star_complex] using
      norm_pow_sub_conj_partner_le he τ (star α)
  have h_fermat : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e - N := by
    have h_mod : (p : ℤ) ∣ (N : ℤ) ^ p ^ e - N :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp [ZMod.pow_card_pow])
    exact (piPrimeInt_dvd_natCast P.d).trans
      (mod_cast map_dvd (Int.castRingHom (valRingCp p)) h_mod)
  have h_unit : IsUnit ((N : valRingCp p) ^ p ^ e) :=
    (isUnit_integer_iff_norm_eq_one.2 (hN.norm_natCast_eq_one ℂ_[p])).pow _
  have h_mul : piPrimeInt P.d ∣ (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) := by
    have h_split : (N : valRingCp p) ^ p ^ e * (a ^ p ^ e - b) =
        (N * a) ^ p ^ e - N * b - (N ^ p ^ e - N) * b := by ring
    rw [h_split]
    exact h_int.sub (h_fermat.mul_right b)
  exact (piPrimeInt_dvd_iff (x := a ^ p ^ e - b)).1 (h_unit.dvd_mul_left.1 h_mul)

/-- For vectors `u_j` over `E = P.E s` integral above `p`, the linear forms `u_j† z`, whose
coefficient at `z_(τ,c)` is `conj (τ(u_{j,c}))` read in `ℂ_p` through the embedding `ιₚ` of `ℂ`,
have integral coefficients. -/
lemma norm_daggerForms_le_one (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n J : Type} {u : J → n → P.E s}
    (hu : ∀ (j : J) (i : n), IsIntegralAbove p (u j i)) (j : J) (x : P.Φ s × n) :
    ‖(daggerForms u j x : ℂ_[p])‖ ≤ 1 :=
  (hu j x.2).norm_conj_le_one _

end Parameters

end New.General

end Partner

/-!
## The normal form of products of theta functions

Each theta factor at `ϖ z` is an integral series times `exp (c_ϖ Ξ(u† z))`. Modulo `π_p` the
`p`-th power is additive, so the exponents add up to a combination of powers of the couplings.
-/

section NormalForm

open MvPowerSeries WithPiTopology

namespace New.General
variable {p : ℕ} [Fact p.Prime]

/-- Let `Ξ` be a series in one variable congruent to `∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j` modulo `π`,
the sum over `e ∈ S` and `j` with `λ_{e j} = l e j`, and let `partner e` be a self-map of `Φ`.
If series `L_i` without constant term satisfy
`∑ m_i (L_i ^ p ^ e * L_i) ^ p ^ j ≡ Γ_e ^ p ^ j` modulo `π` for all `e ∈ S` and `j`, then the
`Ξ(L_i)`, each taken `m_i` times, add up to `couplingSum S partner l` modulo `π`. -/
private lemma dvd_sum_subst_sub_couplingSum {Φ n J : Type} [Fintype Φ] [Fintype n] [Fintype J]
    {S : Set ℕ} {partner : ℕ → Φ → Φ} {l : ℕ → ℕ → valRingCp p} {π : valRingCp p}
    {Ξ : PowerSeries (valRingCp p)}
    (hΞ : C π ∣ Ξ -
      ∑' x : S × ℕ, l x.1 x.2 • (PowerSeries.X ^ p ^ (x.1 : ℕ) * PowerSeries.X) ^ p ^ x.2)
    {L : J → MvPowerSeries (Φ × n) (valRingCp p)} (hL : ∀ i : J, constantCoeff (L i) = 0)
    {m : J → ℕ}
    (hΓ : ∀ e ∈ S, ∀ j : ℕ, C π ∣
      ∑ i : J, (m i : MvPowerSeries (Φ × n) (valRingCp p)) * (L i ^ p ^ e * L i) ^ p ^ j -
        MvPowerSeries.coupling p partner e ^ p ^ j) :
    C π ∣ ∑ i : J, m i • Ξ.subst (L i) - MvPowerSeries.couplingSum p S partner l := by
  have h_subst (i : J) : PowerSeries.HasSubst (L i) := .of_constantCoeff_zero (hL i)
  set T : PowerSeries (valRingCp p) :=
    ∑' x : S × ℕ, l x.1 x.2 • (PowerSeries.X ^ p ^ (x.1 : ℕ) * PowerSeries.X) ^ p ^ x.2
  have h_replace (i : J) : C π ∣ Ξ.subst (L i) - T.subst (L i) := by
    obtain ⟨G, hG⟩ : C π ∣ Ξ - T := hΞ
    exact ⟨PowerSeries.subst (L i) G, by rw [← PowerSeries.subst_sub (h_subst i), hG,
      ← smul_eq_C_mul, ← smul_eq_C_mul, PowerSeries.subst_smul (h_subst i)]⟩
  have h_sum (i : J) :
      HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (L i ^ p ^ (x.1 : ℕ) * L i) ^ p ^ x.2)
        (T.subst (L i)) := by
    have h_cont : Continuous (PowerSeries.substAlgHom (R := valRingCp p) (h_subst i)) := by
      rw [PowerSeries.coe_substAlgHom]
      exact continuous_subst_of_constantCoeff_eq_zero fun _ ↦ hL i
    rw [← PowerSeries.coe_substAlgHom (h_subst i)]
    simpa only [Function.comp_def, map_smul, map_pow, map_mul, PowerSeries.substAlgHom_X] using
      (summable_smul_X_pow_mul_X_pow S l).hasSum.map _ h_cont
  have h_tsum_congr : C π ∣ ∑ i, m i * T.subst (L i) - MvPowerSeries.couplingSum p S partner l := by
    refine C_dvd_of_hasSum ((hasSum_sum fun i _ ↦ (h_sum i).mul_left _).sub
      (MvPowerSeries.hasSum_couplingSum (Fact.out : p.Prime).one_lt)) ?_
    rintro ⟨⟨e, he⟩, j⟩
    simp only [smul_eq_C_mul, mul_left_comm _ (C (l e j)), ← Finset.mul_sum, ← mul_sub]
    exact (hΓ e he j).mul_left _
  have h_sum_replace : C π ∣
      ∑ i, (m i : MvPowerSeries (Φ × n) (valRingCp p)) * (Ξ.subst (L i) - T.subst (L i)) :=
    Finset.dvd_sum fun i _ ↦ (h_replace i).mul_left _
  simpa only [nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_add_sub_cancel] using
    h_sum_replace.add h_tsum_congr

/-- For a linear form `L = ∑ ν_x z_x` with integral coefficients, `g(L)` at `ϖ z` is the series
`g(ϖ t)` at `t = L`. -/
lemma rescale_subst_linearSeries_coe {X : Type} [Fintype X] (ϖ : ℂ_[p]) (g : PowerSeries ℂ_[p])
    (ν : X → valRingCp p) :
    (g.subst (linearSeries fun x : X ↦ (ν x : ℂ_[p]))).rescale (fun _ : X ↦ ϖ) =
      (g.rescale ϖ).subst (seriesToCp (linearSeries ν)) := by
  rw [rescale_subst_linearSeries]
  simp [linearSeries]

/-- The inclusion `seriesToCp` of integral series commutes with substituting a series `L` without
constant term into a series `G` in one variable. -/
lemma seriesToCp_subst {X : Type} {L : MvPowerSeries X (valRingCp p)} (hL : constantCoeff L = 0)
    (G : PowerSeries (valRingCp p)) :
    seriesToCp (G.subst L) = PowerSeries.subst (seriesToCp L) (seriesToCp G) :=
  PowerSeries.map_subst (.of_constantCoeff_zero hL) G

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p] {I X : Type} [Fintype I]
  [Fintype X] {μ : I → X → valRingCp p} {ϖ : ℂ_[p]}

/-- Let `d ≡ 7 mod 8` be prime, `C` a lattice with complex multiplication by the integers of
`ℚ(√-d)` and a point `t` of order two with `a₁² = 12 ℘(t)`, and `y` the Taylor series at `0`, read
in `ℂ_p` by `ιₚ`, of `C.translatedY z = (℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`. Let `μ_i` be
integral linear forms and `v(ϖ) ≥ ρ_p = varpiValuation d p`. Then a series `H` in
`C.multiSeriesRing`, the ring of integral series in the `y(μ_i z)`, is integral at `ϖ z`: `H(ϖ z)`
is in the range of `seriesToCp`, the inclusion of series over the integers of `ℂ_p`. -/
lemma _root_.New.CMLattice.rescale_mem_range_of_mem_multiSeriesRing [PrimeSevenModEight d]
    (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing fun (i : I) (x : X) ↦ (μ i x : ℂ_[p])) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  -- `y(ϖ w) = Y(w)` with `Y` integral, so `G(y(μ z))` at `ϖ z` is `G(Y(μ z))`.
  obtain ⟨G, rfl⟩ := hH
  obtain ⟨Y, hY⟩ : PowerSeries.rescale ϖ (taylorVia ιₚ C.translatedY) ∈ seriesToCp.range :=
    C.rescale_mem_range_seriesToCp hϖ C.isSeriesGenerator_translatedY.generator_mem
  have hY_zero : constantCoeff Y = 0 := by simpa using congrArg constantCoeff hY
  let Z (i : I) : MvPowerSeries X (valRingCp p) := PowerSeries.subst (linearSeries (μ i)) Y
  have hZ (i : I) : seriesToCp (Z i) = rescale (fun _ ↦ ϖ)
      ((taylorVia ιₚ C.translatedY).subst (linearSeries fun x ↦ (μ i x : ℂ_[p]))) := by
    rw [rescale_subst_linearSeries_coe, ← hY, seriesToCp_subst (constantCoeff_linearSeries _)]
  have h_subst : HasSubst Z := hasSubst_of_constantCoeff_zero fun i ↦
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries _) Y hY_zero
  refine ⟨G.subst Z, ?_⟩
  -- Scaling is a substitution, and substitutions compose.
  simp only [map_subst h_subst, hZ, rescale_eq_subst]
  rw [← subst_comp_subst_apply (C.hasSubst_translatedY_subst _) (HasSubst.smul_X _)]
  simp [Function.comp_def]

end CMLattice

namespace Parameters

/-- Let `E = P.E s` be `K = ℚ(√-d)` with a root of unity of order `q₁ = P.q₁ s` adjoined, `p` a
prime not split in `K` (`chiK P.d p ≠ 1`), `I_p° = partnerExponents P.d p`, and for an infinite
place `τ` of `E` let its partner `τ' = -p ^ e τ` be the product of `τ` with the class of `-p ^ e` in
the group `Gal(E/K) = (ℤ/q₁)ˣ` of places. There are `ϖ` of valuation `ρ_p = varpiValuation P.d p`
and integers `λ_{e j}` of `ℂ_p`, with the `λ_{e 0}` for odd `e` units if `p` is inert, such that the
following holds. Take any resolution of the identity by vectors `u_j` of `Eⁿ`, taken `m_j` times and
integral above `p`. Then the product `∏ θ(u_j† z) ^ m_j` times an integral series in the `y(u_j† z)`
has the normal form. -/
lemma exists_hasNormalForm (P : Parameters) (s : ℕ) [PadicPlace p] (hp : chiK P.d p ≠ 1) :
    ∃ (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p),
    ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
    (chiK P.d p = -1 → ∀ e : ℕ, Odd e → IsUnit (l e 0)) ∧
    ∀ {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] (u : J → n → P.E s) (m : J → ℕ),
      IsResolution u m → (∀ (j : J) (i : n), IsIntegralAbove p (u j i)) →
        ∀ H ∈ P.cmCurve.multiSeriesRing (daggerForms u),
          HasNormalForm (partnerExponents P.d p) (fun e τ ↦ P.partner s p e τ) ϖ l
            (P.cmCurve.thetaProd (daggerForms u) m * H) := by
  classical
  -- On one curve: `θ(ϖ z) = W exp (c_ϖ Ξ)` with `Ξ ≡ ∑ λ_{e j} (z ^ p ^ e * z) ^ p ^ j`.
  obtain ⟨ϖ, Ξ, W, l, hϖ, hΞ_zero, h_theta, hΞ, h_unit⟩ := P.cmCurve.exists_exponent_tsum hp
  refine ⟨ϖ, l, hϖ, h_unit, ?_⟩
  intro n J _ _ _ u m h_res hu H hH
  let μ (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨daggerForms u j x, P.norm_daggerForms_le_one s hu j x⟩
  let ν (j : J) (x : P.Φ s × n) : valRingCp p :=
    ⟨ιₚ (Φ x.1 (u j x.2)), (hu j x.2).norm_le_one (ιₚ.comp _)⟩
  have hL_eq (j : J) : seriesToCp (linearSeries (μ j)) = linearSeries (daggerForms u j) := by
    simp [linearSeries, μ]
  have h_res' (x y : P.Φ s × n) :
      piPrimeInt P.d ∣ (∑ j : J, (m j : valRingCp p) * ν j x * μ j y) - if x = y then 1 else 0 := by
    have h_eq : (∑ j : J, (m j : valRingCp p) * ν j x * μ j y) = if x = y then 1 else 0 := by
      apply Subtype.ext
      simpa [μ, ν, daggerForms, map_sum, map_mul, mul_assoc, apply_ite ιₚ,
        apply_ite Subtype.val] using congrArg ιₚ (h_res x y)
    simp [h_eq]
  have h_congr : C (piPrimeInt P.d) ∣ ∑ j : J, m j • Ξ.subst (linearSeries (μ j)) -
      MvPowerSeries.couplingSum p (partnerExponents P.d p) (fun e τ ↦ P.partner s p e τ) l := by
    refine dvd_sum_subst_sub_couplingSum hΞ (fun j ↦ constantCoeff_linearSeries _) fun e he j ↦ ?_
    simpa only [linearSeries, smul_eq_C_mul] using MvPowerSeries.C_dvd_sum_sub_coupling_pow
      (Fact.out : p.Prime) (piPrimeInt_dvd_natCast P.d) (pr := fun e τ ↦ P.partner s p e τ)
      (e := e) j h_res' fun i x ↦ by
        rw [piPrimeInt_dvd_iff, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow]
        exact norm_conj_pow_sub_partner_le he x.1 (hu i x.2)
  have h_map_sum : seriesToCp (MvPowerSeries.couplingSum p (partnerExponents P.d p)
      (fun e τ ↦ P.partner s p e τ) l : MvPowerSeries (P.Φ s × n) (valRingCp p)) =
      MvPowerSeries.couplingSum p (partnerExponents P.d p) (fun e τ ↦ P.partner s p e τ)
        (fun e j ↦ (l e j : ℂ_[p])) := by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    ext d
    rw [coeff_map, MvPowerSeries.coeff_couplingSum hp1, MvPowerSeries.coeff_couplingSum hp1,
      map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_smul, coeff_smul, map_mul, ← coeff_map, map_pow, MvPowerSeries.map_coupling]
    rfl
  obtain ⟨V, hV⟩ : H.rescale (fun _ : P.Φ s × n ↦ ϖ) ∈ seriesToCp.range :=
    P.cmCurve.rescale_mem_range_of_mem_multiSeriesRing (μ := μ) hϖ.le hH
  have hG_ker : (seriesToCp Ξ : PowerSeries ℂ_[p]) ∈
      RingHom.ker (PowerSeries.constantCoeff : PowerSeries ℂ_[p] →+* ℂ_[p]) := by
    rw [RingHom.mem_ker]
    simpa only [PowerSeries.constantCoeff_eq, constantCoeff_map, map_zero] using
      congrArg (valRingCp p).subtype hΞ_zero
  have h_mv := MvPowerSeries.HasNormalForm.mul_prod_subst_pow_of_norm_coeff_sub_le
    (p := p) (S := partnerExponents P.d p) (pr := fun e τ ↦ P.partner s p e τ)
    (l := fun e j ↦ (l e j : ℂ_[p])) (s := Finset.univ) (m := m) (r := ‖(piPrimeInt P.d : ℂ_[p])‖)
    (H := H) (L := fun j ↦ linearSeries (daggerForms u j)) (W := seriesToCp W)
    (G := ⟨seriesToCp Ξ, hG_ker⟩) h_theta (fun n ↦ (PowerSeries.coeff n W).property)
    (fun j _ d hd ↦ by
      change coeff d (linearSeries (daggerForms u j)) ≠ 0 at hd
      rw [linearSeries, map_sum] at hd
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [coeff_smul, coeff_X] at hx
      split_ifs at hx with h <;> simp [h] at hx ⊢)
    (fun j _ d ↦ by rw [← hL_eq j, coeff_map]; exact (coeff d (linearSeries (μ j))).property)
    (fun d ↦ by rw [← hV, coeff_map]; exact (coeff d V).property)
    (by simpa only [norm_mul, one_div] using (P.norm_pow_succ_div_mul_piPrimeInt hp hϖ).le)
    fun d ↦ by
      have h_sub_eq :
          (∑ j : J, m j • PowerSeries.subst (linearSeries (daggerForms u j)) (seriesToCp Ξ)) -
            MvPowerSeries.couplingSum p (partnerExponents P.d p) (fun e τ ↦ P.partner s p e τ)
              (fun e j ↦ (l e j : ℂ_[p])) =
          seriesToCp ((∑ j : J, m j • Ξ.subst (linearSeries (μ j))) -
            MvPowerSeries.couplingSum p (partnerExponents P.d p) (fun e τ ↦ P.partner s p e τ) l) := by
        rw [map_sub, map_sum, h_map_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_nsmul, seriesToCp_subst (constantCoeff_linearSeries _), hL_eq j]
      obtain ⟨Q, hQ⟩ := h_congr
      rw [h_sub_eq, hQ, map_mul, map_C, coeff_C_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (coeff d Q).property
  obtain ⟨W', hW'_int, hW'⟩ := MvPowerSeries.hasNormalForm_iff.1 h_mv
  refine ⟨fun d ↦ ⟨coeff d W', hW'_int d⟩, ?_⟩
  rw [mul_comm, ← thetaProd, ← h_map_sum,
    show MvPowerSeries.couplingSum p (partnerExponents P.d p) (fun e τ ↦ P.partner s p e τ) l =
      couplingSum (partnerExponents P.d p) (fun e τ ↦ P.partner s p e τ) l by
      simp only [couplingSum, MvPowerSeries.couplingSum_def, coupling,
        MvPowerSeries.coupling_def]] at hW'
  exact hW'

end Parameters

end New.General

end NormalForm
