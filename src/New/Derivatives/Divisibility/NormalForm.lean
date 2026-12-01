module

import TauCeti.NumberTheory.Padics.Coupling.Derivative
import TauCeti.NumberTheory.Padics.Coupling.NormalForm
import TauCeti.RingTheory.MvPowerSeries.Dvd
public import Lib.General.Algebra.IntegralPowerSeries

/-!
# Couplings and the normal form

* `New.coupling`, `New.couplingSum`, `New.HasNormalForm`: the couplings `Γ_e` and the normal form
  `F(ϖ z) = W exp (c_ϖ Ξ)` with `W` integral, `c_ϖ = ϖ ^ (p + 1) / p` and
  `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, for any rule that assigns partners to places.
* `New.HasNormalForm.rescale`: the normal form is kept, with other numbers `λ_{e j}`, under
  `z ↦ α z` with `α` integral.
* `New.HasNormalForm.norm_coeff_subst_le_one`: if `F` has the normal form and `Z` is integral
  without constant term, then `F(ϖ Z)` is integral in degrees at most `B` if the couplings `Γ_e(Z)`
  with `e ∈ S`, `e ≤ log_p B` are divisible by some `π` with `‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`.
* `New.residue_coeff_pderiv_couplingSum`,
  `New.exists_eq_single_of_residue_coeff_pderiv_ne_zero`: the derivatives of `Ξ` modulo the maximal
  ideal, if `0 ∉ S`. They are not needed for the divisibility bound, only for its sharpness.

## Notation

* `valRingCp p` is the valuation ring `𝒪` of `ℂ_[p]`; a series over it is called integral.
* `seriesToCp W` is the series `W` over `𝒪`, seen as a series over `ℂ_[p]`.
* `expSubst g` is the series `exp g`, for `g` without constant term.
* The variables `z_x` are indexed by pairs `x = (τ, i)` in `Φ × c`, for finite types `Φ` and `c`;
  the elements `τ` of `Φ` are called places.
-/

@[expose] public section

open MvPowerSeries WithPiTopology IsLocalRing

namespace New

variable {p : ℕ} [Fact p.Prime] {Φ c : Type} [Fintype Φ] [Fintype c]

/-- The coupling `Γ_e = ∑ z_(τ,i) ^ p ^ e * z_(τ',i)`, summed over all `(τ, i) : Φ × c`, where
`τ' = pr e τ` is the partner of `τ`. -/
noncomputable def coupling (pr : ℕ → Φ → Φ) (e : ℕ) : MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑ x : Φ × c, X x ^ p ^ e * X (pr e x.1, x.2)

/-- The series `Ξ = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`, where `λ_{e j} = l e j` and `Γ_e` is the
coupling for the partner rule `pr`. -/
noncomputable def couplingSum (S : Set ℕ) (pr : ℕ → Φ → Φ) (l : ℕ → ℕ → valRingCp p) :
    MvPowerSeries (Φ × c) (valRingCp p) :=
  ∑' x : S × ℕ, l x.1 x.2 • coupling pr x.1 ^ p ^ x.2

/-- `F` has the normal form with the given numbers `ϖ` and `λ_{e j} = l e j`:
`F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W` integral and
`c_ϖ = ϖ ^ (p + 1) / p`. -/
def HasNormalForm (S : Set ℕ) (pr : ℕ → Φ → Φ) (ϖ : ℂ_[p]) (l : ℕ → ℕ → valRingCp p)
    (F : MvPowerSeries (Φ × c) ℂ_[p]) : Prop :=
  ∃ W : MvPowerSeries (Φ × c) (valRingCp p),
    F.rescale (fun _ : Φ × c ↦ ϖ) =
      seriesToCp W * expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum S pr l))

variable {S : Set ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]} {l : ℕ → ℕ → valRingCp p}
  {F : MvPowerSeries (Φ × c) ℂ_[p]}

private lemma coupling_eq (e : ℕ) :
    (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)) = MvPowerSeries.coupling p pr e :=
  (MvPowerSeries.coupling_def p pr e).symm

private lemma couplingSum_eq :
    (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) =
      MvPowerSeries.couplingSum p S pr l := by
  simp only [couplingSum, MvPowerSeries.couplingSum_def, coupling_eq]

private lemma seriesToCp_couplingSum :
    seriesToCp (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) =
      MvPowerSeries.couplingSum p S pr (fun e j ↦ (l e j : ℂ_[p])) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  ext d
  classical
  rw [couplingSum_eq, coeff_map, MvPowerSeries.coeff_couplingSum hp,
    MvPowerSeries.coeff_couplingSum hp, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_smul, coeff_smul, map_mul, ← coeff_map, map_pow, MvPowerSeries.map_coupling]
  rfl

private lemma hasNormalForm_iff_mv :
    HasNormalForm S pr ϖ l F ↔
      MvPowerSeries.HasNormalForm p S pr ϖ (fun e j ↦ (l e j : ℂ_[p])) F := by
  rw [HasNormalForm, MvPowerSeries.hasNormalForm_iff, seriesToCp_couplingSum]
  refine ⟨fun ⟨W, hW⟩ ↦ ⟨seriesToCp W, fun d ↦ (coeff d W).property, hW⟩, ?_⟩
  rintro ⟨W, hW_int, hW⟩
  exact ⟨fun d ↦ ⟨coeff d W, hW_int d⟩, hW⟩

/-- The coupling after a substitution: `Γ_e(Z) = ∑ Z_(τ,i) ^ p ^ e * Z_(pr e τ, i)`. -/
lemma subst_coupling {τ : Type} {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : HasSubst Z)
    (e : ℕ) : (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z =
      ∑ x : Φ × c, Z x ^ p ^ e * Z (pr e x.1, x.2) := by
  rw [coupling_eq, MvPowerSeries.subst_coupling hZ e]

/-- The series `couplingSum S pr l = ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j` has no constant term. -/
lemma constantCoeff_couplingSum :
    constantCoeff (couplingSum S pr l : MvPowerSeries (Φ × c) (valRingCp p)) = 0 := by
  rw [couplingSum_eq]
  exact MvPowerSeries.constantCoeff_couplingSum (Fact.out : p.Prime).one_lt

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)` with `W`
integral. Then, for integral `α`, the series `F(α z)` has the normal form with the same `ϖ` and with
`λ_{e j}` multiplied by `α ^ ((p ^ e + 1) p ^ j)`. -/
lemma HasNormalForm.rescale (hF : HasNormalForm S pr ϖ l F) (α : valRingCp p) :
    HasNormalForm S pr ϖ (fun e j : ℕ ↦ α ^ ((p ^ e + 1) * p ^ j) * l e j)
      (F.rescale fun _ : Φ × c ↦ (α : ℂ_[p])) := by
  rw [hasNormalForm_iff_mv] at hF ⊢
  simpa only [Subring.coe_mul, SubmonoidClass.coe_pow] using
    hF.rescale (Fact.out : p.Prime).one_lt α.property

/-- Let `F` have the normal form `F(ϖ z) = W exp (c_ϖ ∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j)`. Let
`‖c_ϖ π‖ ≤ p ^ (-1 / (p - 1))`, and let the series `Z_x` be integral without constant term, with `π`
dividing `Γ_e(Z)` for all `e ∈ S` with `e ≤ log_p B`. Then the coefficients of `F(ϖ Z)` in degrees
at most `B` have norm at most `1`. -/
lemma HasNormalForm.norm_coeff_subst_le_one (hF : HasNormalForm S pr ϖ l F) {π : valRingCp p}
    (hπ : ‖ϖ ^ (p + 1) / p * π‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {τ : Type}
    {Z : Φ × c → MvPowerSeries τ (valRingCp p)} (hZ : ∀ x : Φ × c, constantCoeff (Z x) = 0) {B : ℕ}
    (hΓ : ∀ e ∈ S, e ≤ p.log B →
      C π ∣ (coupling pr e : MvPowerSeries (Φ × c) (valRingCp p)).subst Z)
    {m : τ →₀ ℕ} (hm : m.degree ≤ B) :
    ‖coeff m (F.subst fun x : Φ × c ↦ ϖ • seriesToCp (Z x))‖ ≤ 1 := by
  rw [hasNormalForm_iff_mv] at hF
  refine hF.norm_coeff_subst_le_one (Z := fun x ↦ seriesToCp (Z x))
    (fun e j ↦ (l e j).property) (norm_nonneg _) π.property
    (by simpa only [norm_mul, one_div] using hπ) (fun x d ↦ (coeff d (Z x)).property)
    (fun x ↦ by simp [hZ x]) (fun e he hle d _ ↦ ?_) hm
  have hsub : (MvPowerSeries.coupling p pr e : MvPowerSeries (Φ × c) ℂ_[p]).subst
      (fun x ↦ seriesToCp (Z x)) = seriesToCp ((coupling (p := p) pr e).subst Z) := by
    rw [coupling_eq, map_subst (hasSubst_of_constantCoeff_zero hZ), MvPowerSeries.map_coupling]
  rw [hsub, coeff_map]
  exact valRingCp.dvd_iff_norm_le.1 ((C_dvd_iff_dvd_coeff _ _).1 (hΓ e he hle) d)

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. Let `0 ∉ S` and
`e ∈ S`, and let `y = (pr e τ, i)` be the partner of `x = (τ, i)` for `e`. Modulo the maximal ideal
of `valRingCp p`, the coefficient of the one monomial `z_x ^ p ^ e` in `∂Ξ / ∂z_y` is `λ_{e 0}`. -/
lemma residue_coeff_pderiv_couplingSum (hS : 0 ∉ S) {e : ℕ} (he : e ∈ S) (x : Φ × c) :
    residue (valRingCp p)
        (coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l))) =
      residue (valRingCp p) (l e 0) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hle := MvPowerSeries.norm_coeff_pderiv_couplingSum_sub_le_of_mem (K := ℂ_[p]) (pr := pr)
    hp hS (fun a b ↦ (l a b).property) he x
  rw [← seriesToCp_couplingSum, ← map_pderiv, coeff_map] at hle
  have hlt : ‖((coeff (.single x (p ^ e)) (pderiv (pr e x.1, x.2) (couplingSum S pr l)) -
      l e 0 : valRingCp p) : ℂ_[p])‖ < 1 :=
    hle.trans_lt (by rw [norm_p_eq_inv]; exact inv_lt_one_of_one_lt₀ (mod_cast hp))
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    isUnit_integer_iff_norm_eq_one]
  exact hlt.ne

/-- Let `Ξ = couplingSum S pr l` be the series `∑_{e ∈ S} ∑_j λ_{e j} Γ_e ^ p ^ j`. If `0 ∉ S`, then
modulo the maximal ideal of `𝒪 = valRingCp p` the series `∂Ξ / ∂z_y` has only monomials
`z_x ^ p ^ e` with `e ∈ S` and `y = (pr e τ, i)` the partner of `x = (τ, i)` for `e`. -/
lemma exists_eq_single_of_residue_coeff_pderiv_ne_zero (hS : 0 ∉ S) {y : Φ × c} {d : Φ × c →₀ ℕ}
    (h_ne : residue (valRingCp p) (coeff d (pderiv y (couplingSum S pr l))) ≠ 0) :
    ∃ e ∈ S, ∃ x : Φ × c, (pr e x.1, x.2) = y ∧ d = .single x (p ^ e) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hunit : ‖((coeff d (pderiv y (couplingSum S pr l)) : valRingCp p) : ℂ_[p])‖ = 1 :=
    isUnit_integer_iff_norm_eq_one.1 ((residue_ne_zero_iff_isUnit _).1 h_ne)
  refine MvPowerSeries.exists_eq_single_of_norm_lt_norm_coeff_pderiv (K := ℂ_[p]) hp hS
    (fun a b ↦ (l a b).property) ?_
  rw [← seriesToCp_couplingSum, ← map_pderiv, coeff_map, Subring.coe_subtype, hunit, norm_p_eq_inv]
  exact inv_lt_one_of_one_lt₀ (mod_cast hp)

end New
