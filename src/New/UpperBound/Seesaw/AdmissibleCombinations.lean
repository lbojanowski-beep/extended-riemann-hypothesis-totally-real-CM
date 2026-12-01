module

import Mathlib.Algebra.Ring.IsFormallyReal
public import Lib.General.LinearAlgebra.TensorChains
public import Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Lib.Weil.DualPair.Defs
public import Lib.Weil.Periods.Grading
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.General.LinearAlgebra.HermiteForm
import Lib.Weil.DualPair.WeilAction

/-!
# Integrality away from q and admissible combinations of translates

This file provides tools for the computations at the finite places of the seesaw, over the
namespace `New.Seesaw`; the versions over `New.Tower.Seesaw`, together with graded lattices, are in
`New.UpperBound.Seesaw.GeneralAdmissibleCombinations`. Integrality lemmas handle numbers integral
away from `q` and `l`-adic units. `New.Seesaw.IsAdmissibleCombination v A n d p B z` says that
`z = ∑ r(x) v(x)` with `r` finitely supported in `A`, denominator `d` away from `n`, and size `B`
when `p` holds. The values of the operators `V.schrodingerOp` attached to functions modulo `𝔪` are
such combinations of translates.

## Main definitions and results

* `New.Seesaw.integralAway`, `New.Seesaw.IsAdmissibleCoeffs`: complex numbers integral away from
  `n`, and finite families of coefficients with bounded denominator and, on demand, bounded size.
* `New.Seesaw.weightedTranslations`, `New.Seesaw.translations`: finite adelic vectors with given
  denominators away from `q`. They index the translates that may occur in a combination.
* `New.Seesaw.IsAdmissibleCombination.bind`: substitution; denominators and sizes multiply. The
  rules for scalars and linear maps follow from it.
* `New.Seesaw.isAdmissibleCombination_schrodingerOp`: the values of `V.schrodingerOp` are
  admissible combinations of translates.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.finMultiplier`: for g in the finite adelic unitary group `New.Gf`,
  Δ_f(g) = υ(det u)|det u|^(−1/2), with υ the splitting character of the Weil data and u a chosen
  invertible matrix with uÔⁿ = Ôⁿ ∩ g⁻¹Ôⁿ.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Admissible coefficients and translations

Valuations `v` are multiplicative: `v x ≤ 1` means integral, and `exp (-1)` is the value at a
uniformiser.
-/

section LatticeAndTorsionDefs

open Matrix Valued

namespace New

variable {E R X' ι : Type*} [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] {ε : ι → ℤˣ} {s : ℕ} {N : E} [CommRing R] [StarRing R] {V : Space E ι ε}

namespace Seesaw

/-- The subring of complex numbers whose image under every ring homomorphism `ℂ → ℂ_l` is
integral (has norm at most `1`), for every prime `l` coprime to `n`. -/
def integralAway (n : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∀ (l : ℕ) [Fact l.Prime], l.Coprime n → ∀ ι : ℂ →+* ℂ_[l], ‖ι z‖ ≤ 1}
  mul_mem' hx hy l _ hl ι := by
    simpa only [map_mul, norm_mul] using
      (mul_le_of_le_one_left (norm_nonneg _) (hx l hl ι)).trans (hy l hl ι)
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, norm_one, le_refl, implies_true]
  add_mem' hx hy l _ hl ι := by
    grw [map_add, IsUltrametricDist.norm_add_le_max, hx l hl ι, hy l hl ι, max_self]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, norm_zero, zero_le_one, implies_true]
  neg_mem' := by simp only [Set.mem_ofPred_eq, map_neg, norm_neg, imp_self, implies_true]

/-- The conditions on finitely supported coefficients `r`: the support lies in `A`, each `d * r x`
is integral away from `n` (`New.Seesaw.integralAway`) and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for
all automorphisms `σ` of `ℂ`. -/
structure IsAdmissibleCoeffs {X : Type*} (A : Set X) (n d : ℕ) (p : Prop) (B : ℝ) (r : X →₀ ℂ) :
    Prop where
  /-- The points with a nonzero coefficient lie in `A`. -/
  support_subset : ∀ x ∈ r.support, x ∈ A
  /-- Every coefficient, multiplied by `d`, is integral away from `n`. -/
  integral (x : X) : d * r x ∈ integralAway n
  /-- If `p` holds, then for every field automorphism `σ` of `ℂ` the sum of the absolute values of
  the `σ`-conjugates of the coefficients is at most `B`. -/
  sum_norm_le : p → ∀ σ : ℂ ≃+* ℂ, r.sum (fun (_ : X) (c : ℂ) ↦ ‖σ c‖) ≤ B

section

variable {E : Type*} [Field E] [NumberField E]

/-- The group of finite adelic vectors `x` such that `d i * x i` is integral at every place `w` not
dividing `q`, for every index `i`. There is no condition at the places dividing `q`. -/
def weightedTranslations (q : ℕ) (d : ι → 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedIntegralBox (fun w ↦ ↑q ∉ w.asIdeal) d

/-- The group of finite adelic vectors `x` indexed by `ι` such that `d * x i` is integral at every
place `w` not dividing `q`, for every index `i`. -/
abbrev translations (ι : Type*) (q : ℕ) (d : 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedTranslations (E := E) q fun _ : ι ↦ d

end

end Seesaw

end New

end LatticeAndTorsionDefs

/-! ## Integrality away from q and above a prime l -/

namespace New

variable {E : Type} [Field E] [CMType E] {q l c d k : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  [Fact l.Prime]

/-- For natural numbers `c`, `d`, `q` and `k`: if `c` divides `d * q ^ k`, then the complex number
`d / c` lies in `integralAway q`. -/
lemma Seesaw.div_mem_integralAway (h_dvd : c ∣ d * q ^ k) : (d / c : ℂ) ∈ integralAway q := by
  -- If `d * q ^ k = c * m` then `‖d‖ = ‖c‖ * ‖m‖` in `ℂ_[l]`, since `q` is a unit at `l`.
  -- So `‖d / c‖` is `‖m‖ ≤ 1`, or `0` if `c = 0`.
  obtain ⟨m, hm⟩ := h_dvd
  intro l _ hl ι
  have h_norm : ‖(d : ℂ_[l])‖ = ‖(c : ℂ_[l])‖ * ‖(m : ℂ_[l])‖ := by
    simpa only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hl.norm_natCast_eq_one,
      one_pow, mul_one] using congrArg (fun a : ℕ ↦ ‖(a : ℂ_[l])‖) hm
  by_cases hc : c = 0
  · simp only [hc, Nat.cast_zero, div_zero, map_zero, norm_zero, zero_le_one]
  · simp only [map_div₀, map_natCast, norm_div, h_norm, ne_eq, norm_eq_zero,
      Nat.cast_eq_zero, hc, not_false_eq_true, mul_div_cancel_left₀,
      IsUltrametricDist.norm_natCast_le_one]

/-- Let `E` be a CM field with Weil data, of which only the splitting character `υ` (a Hecke
character of `E`) is used. For `g` in the finite adelic unitary group `New.Gf E n` of matrices
indexed by `n`, the multiplier `New.finMultiplier g` is `υ(det u) |det u|^(-1/2)`, where `u` is a
chosen invertible finite adelic matrix with `u Ôⁿ = Ôⁿ ∩ g⁻¹ Ôⁿ`. If `g` and `g⁻¹` are integral at
the places above the prime `l`, its image under every ring homomorphism `ι : ℂ → ℂ_l` has norm
`1`. -/
lemma Parameters.norm_finMultiplier_eq_one {ι : ℂ →+* ℂ_[l]} {g : Gf E n} [WeilData E]
    (hg : g ∈ integralAbove n l) : ‖ι (finMultiplier g)‖ = 1 := by
  -- The factor is the value of the algebraic character `υ |·|^(-1/2)` at `det u`, with `u` the
  -- saturating matrix chosen by `saturatingElem`, so it is enough that `det u` is a unit above `l`.
  -- At such a place `g` is integral, so `1` is saturating as well, and `det u` has the valuation
  -- of `det 1` (`IsSaturating.v_det_saturatingElem`).
  rw [finMultiplier, glMultiplier, ← WeilData.chiFinAlgebraic_apply]
  refine WeilData.chiFinAlgebraic.norm_padic_eq_one _ ι fun w hw ↦ ?_
  have h_one : IsSaturating (LocInt w).matrix (g.atPlace w) 1 :=
    .of_mem (mem_subring_matrix_iff.2 (mem_intGL.1 (hg w hw)).1)
  simpa only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one, Matrix.det_one,
    map_one] using IsSaturating.v_det_saturatingElem (b := g.val) h_one

/-- Let the automorphic character `a` of the norm-one adeles have weight `e` (its exponents at the
infinite places) and tame part `ψ` (its characters of the residue fields), and let the finite adelic
unitary point `g` be integral above `l`. Then the value of `a` at `New.detFin s g`, the determinant
of `(1, g)` in the unitary group of signature `s`, has norm `1` under every ring homomorphism
`ι : ℂ → ℂ_l`. -/
lemma AutChar.HasWeight.norm_apply_detFin_eq_one {ι : ℂ →+* ℂ_[l]} {g : Gf E n} {a : AutChar E}
    {e : NumberField.InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {s : n → ℤˣ} [ha : a.HasWeight e ψ] (hg : g ∈ integralAbove n l) :
    ‖ι (a.val (detFin s g))‖ = 1 := by
  -- By `norm_padic_eq_prod` the norm is a product of powers of the norms of `det g` at primes above
  -- `l`, where `det g` is a unit.
  have h_unit (τ : NumberField.InfinitePlace E) :
      ‖adeleExtension (ι.comp (Φ τ)) (detFin s g).val.2‖ = 1 := by
    let w : FinPlace E := placeOfEmb (ι.comp (Φ τ))
    have h_val : Valued.v ((detFin s g).val.2 w) = Valued.v ((1 : 𝔸f E) w) := by
      simp only [↓det_atPlace, mem_intGL_iff_det.1 (hg w (natCast_mem_placeOfEmb _)),
        IsDedekindDomain.FiniteAdeleRing.one_apply, map_one]
    simpa only [↓G.det_snd, map_one, norm_one] using (norm_adeleExtension_eq_iff _ 1).2 h_val
  simp only [ha.norm_padic_eq_prod ι (detFin s g) (by simp only [↓det_fst, Pi.one_apply,
      OneMemClass.coe_one, Units.val_one, Matrix.det_one, funext_iff, implies_true]),
    h_unit, one_zpow, Finset.prod_const_one]

end New

/-!
## Admissible combinations of vectors and their calculus

* `New.Seesaw.IsAdmissibleCombination.normUnit_smul`: clearing the denominator by rescaling.
-/

section AdmissibleComb

open Finsupp Function

variable {α α' Z Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']
  (v : α → Z)

/-- The statement that `z = ∑ r x • v x` for some finitely supported `r` with support in `A`,
denominator `d` away from `n` and, if `p` holds, size at most `B`
(`New.Seesaw.IsAdmissibleCoeffs`). -/
def New.Seesaw.IsAdmissibleCombination (A : Set α) (n d : ℕ) (p : Prop) (B : ℝ) (z : Z) : Prop :=
  ∃ r : α →₀ ℂ, IsAdmissibleCoeffs A n d p B r ∧ z = r.sum fun (x : α) (c : ℂ) ↦ c • v x

namespace New.Seesaw.IsAdmissibleCombination

variable {v} {A : Set α} {A' : Set α'} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}

open scoped Classical in
/-- A finite sum `∑ i ∈ s, c i • v i` is an admissible combination over `s`, with denominator `d`
away from `n` and size `B` under `p`, if each `d * c i` is integral at the primes coprime to `n`
and, if `p` holds, `∑ i ∈ s, ‖σ (c i)‖ ≤ B` for all automorphisms `σ` of `ℂ`. -/
lemma of_sum {s : Finset α} {c : α → ℂ} (hc : ∀ i ∈ s, (d : ℂ) * c i ∈ integralAway n)
    (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B) :
    IsAdmissibleCombination v s n d p B (∑ i ∈ s, c i • v i) := by
  refine ⟨indicator s fun i _ ↦ c i, ⟨support_indicator_subset _ _, fun x ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ s
    · simp only [indicator_apply, hx, ↓reduceDIte, hc]
    · simp only [indicator_apply, hx, ↓reduceDIte, mul_zero, zero_mem]
  · exact (sum_indicator_index (h := fun _ x ↦ ‖σ x‖) _
      (fun _ _ ↦ by rw [map_zero, norm_zero])).trans_le (hB hp σ)
  · exact (sum_indicator_index (h := fun _ a ↦ a • v _) _ (fun _ _ ↦ zero_smul ℂ _)).symm

/-- A single term `c • v x` with `x ∈ A` is an admissible combination of size `1` if `d · c` is
integral away from `n` and, under `p`, all conjugates `σ c` have absolute value at most `1`. -/
lemma smul_single {c : ℂ} {x : α} (hx : x ∈ A) (hc_int : (d : ℂ) * c ∈ integralAway n)
    (hc_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleCombination v A n d p 1 (c • v x) := by
  classical
  refine ⟨.single x c, ⟨fun y hy ↦ ?_, fun y ↦ ?_, ?_⟩, ?_⟩
  · rwa [Finset.mem_singleton.1 (support_single_subset hy)]
  · by_cases hy : x = y
    · simp only [hy, single_eq_same, hc_int]
    · simp only [ne_eq, hy, not_false_eq_true, single_eq_of_ne', mul_zero, zero_mem]
  · simpa only [map_zero, norm_zero, sum_single_index] using hc_size
  · simp only [sum_single_index, zero_smul]

/-- Each vector `v x` with `x ∈ A` is an admissible combination of size `1`, for any
denominator `d`. -/
lemma single (x : α) (hx : x ∈ A) : IsAdmissibleCombination v A n d p 1 (v x) := by
  have hc_int : (d : ℂ) * 1 ∈ integralAway n := by
    rw [mul_one]
    exact fun l _ _ ι ↦ by rw [map_natCast]; exact IsUltrametricDist.norm_natCast_le_one _ d
  simpa only [one_smul] using smul_single (v := v) (c := 1) hx hc_int
    (by simp only [map_one, norm_one, le_refl, implies_true])

/-- Substitution. Fix a natural number `n` and a proposition `p`. A vector is an admissible
combination of the `v x`, `x ∈ A`, with denominator `d` and size `B` if it is a finite sum
`∑ r x • v x` over points of `A` in which each `d * r x` is integral at the primes coprime to `n`
and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for all automorphisms `σ` of `ℂ`. Let `z` be such a
combination, and let each `v x`, `x ∈ A`, be an admissible combination of the `v' y`, `y ∈ A'`, with
denominator `d'` and size `B'`. Then `z` is an admissible combination of the `v' y`, `y ∈ A'`, with
any denominator `e` divisible by `d d'` and any size `C` that is at least `B |B'|` if `p` holds. -/
lemma bind {v' : α' → Z} {e : ℕ} {C : ℝ} (hz : IsAdmissibleCombination v A n d p B z) (d' : ℕ)
    (B' : ℝ) (hv : ∀ x ∈ A, IsAdmissibleCombination v' A' n d' p B' (v x)) (hd : d * d' ∣ e)
    (hB : p → B * |B'| ≤ C) : IsAdmissibleCombination v' A' n e p C z := by
  classical
  -- If `z = ∑ c x • v x` and `v x = ∑ r x y • v' y`, take the coefficients `∑ c x • r x`.
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := hd
  have h_coeffs : ∀ x ∈ c.support, ∃ r : α' →₀ ℂ, IsAdmissibleCoeffs A' n d' p B' r ∧
      v x = linearCombination ℂ v' r := fun x hx ↦ hv x (hc.support_subset x hx)
  choose! r hr hv_eq using h_coeffs
  let t : α' →₀ ℂ := ∑ x ∈ c.support, c x • r x
  refine ⟨t, ⟨fun y hy ↦ ?_, fun y ↦ ?_, fun hp σ ↦ ?_⟩, ?_⟩
  · -- A point `y` of the support lies in the support of some `r x`, so `y ∈ A'`.
    obtain ⟨x, hx, hy_mem⟩ := mem_support_finsetSum y hy
    exact (hr x hx).support_subset y (support_smul hy_mem)
  · have h_eq : ↑(d * d' * k) * t y = ∑ x ∈ c.support, k * (d * c x * (d' * r x y)) := by
      simp only [mul_assoc, Nat.cast_mul, coe_finsetSum, coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, t]
    rw [h_eq]
    exact sum_mem fun x hx ↦
      mul_mem (natCast_mem _ k) (mul_mem (hc.integral x) ((hr x hx).integral y))
  · -- Triangle inequality, then the size bounds of the `r x` and of `c`.
    let T : Finset α' := t.support
    have h_size (x : α) (hx : x ∈ c.support) : ∑ y ∈ T, ‖σ (r x y)‖ ≤ |B'| := by
      grw [← le_abs_self, ← (hr x hx).sum_norm_le hp σ, ← Finset.sum_filter_ne_zero, sum]
      gcongr
      simp only [ne_eq, norm_eq_zero, EmbeddingLike.map_eq_zero_iff, Finset.subset_iff,
        Finset.mem_filter, mem_support_iff, and_imp, imp_self, implies_true]
    calc ∑ y ∈ T, ‖σ (t y)‖
      _ ≤ ∑ y ∈ T, ∑ x ∈ c.support, ‖σ (c x)‖ * ‖σ (r x y)‖ :=
        T.sum_le_sum fun y _ ↦ by
          simpa only [coe_finsetSum, coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            map_sum, map_mul, Complex.norm_mul, t] using
            norm_sum_le c.support fun x ↦ σ (c x * r x y)
      _ = ∑ x ∈ c.support, ‖σ (c x)‖ * ∑ y ∈ T, ‖σ (r x y)‖ := by
        simp only [T.sum_comm, Finset.mul_sum]
      _ ≤ ∑ x ∈ c.support, ‖σ (c x)‖ * |B'| := Finset.sum_le_sum fun x hx ↦ by grw [h_size x hx]
      _ ≤ C := by grw [← Finset.sum_mul, ← hB hp, ← hc.sum_norm_le hp σ, sum]
  · calc c.sum (fun x a ↦ a • v x)
      _ = ∑ x ∈ c.support, c x • linearCombination ℂ v' (r x) :=
        Finset.sum_congr rfl fun x hx ↦ congrArg (c x • ·) (hv_eq x hx)
      _ = t.sum fun y a ↦ a • v' y := by simp only [← linearCombination_apply, t, map_sum, map_smul]

/-- Substitution without loss: if each `v x`, `x ∈ A`, is an admissible combination of the `v' y`,
`y ∈ A'`, with denominator `1` and size `1`, then an admissible combination of the `v x` is one of
the `v' y`, with the same denominator and size. -/
lemma bind_one {v' : α' → Z} (hz : IsAdmissibleCombination v A n d p B z)
    (hv : ∀ x ∈ A, IsAdmissibleCombination v' A' n 1 p 1 (v x)) :
    IsAdmissibleCombination v' A' n d p B z :=
  hz.bind 1 1 hv (by simp only [mul_one, dvd_refl])
    (fun _ ↦ by simp only [abs_one, mul_one, le_rfl])

/-- A linear map `L` sends an admissible combination of the `v x` to one of the `L (v x)`, with the
same coefficients. -/
lemma map (hz : IsAdmissibleCombination v A n d p B z) (L : Z →ₗ[ℂ] Z') :
    IsAdmissibleCombination (L ∘ v) A n d p B (L z) := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, by simp only [sum, map_sum, map_smul, comp_apply]⟩

/-- Admissible combinations are stable under a scalar `c` that is integral away from `n` and, if
`p` holds, has all conjugates `σ c` of absolute value at most `1`. -/
lemma smul (hz : IsAdmissibleCombination v A n d p B z) {c : ℂ} (hc_int : c ∈ integralAway n)
    (hc_size : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleCombination v A n d p B (c • z) :=
  (hz.map (LinearMap.lsmul ℂ Z c)).bind_one fun _ hx ↦
    smul_single hx (by simpa only [Nat.cast_one, one_mul] using hc_int) hc_size

/-- Admissible combinations are stable under a scalar that is `0` or a root of unity. -/
lemma smul_of_eq_zero_or_isOfFinOrder (hz : IsAdmissibleCombination v A n d p B z) {ζ : ℂ}
    (hζ : ζ = 0 ∨ IsOfFinOrder ζ) : IsAdmissibleCombination v A n d p B (ζ • z) := by
  obtain rfl | hζ := hζ
  · exact hz.smul (zero_mem _) (by simp only [map_zero, norm_zero, zero_le_one, implies_true])
  · -- Every ring homomorphism sends a root of unity to a root of unity, which has norm `1`.
    exact hz.smul (fun l _ _ ι ↦ (ι.toMonoidHom.isOfFinOrder hζ).norm_eq_one.le)
      fun _ σ ↦ (σ.toMonoidHom.isOfFinOrder hζ).norm_eq_one.le

/-- If each `v x`, `x ∈ A`, is a root of unity times some `v' y`, `y ∈ A'`, then an admissible
combination of the `v x` is one of the `v' y`, with the same denominator and size. -/
lemma of_eq_isOfFinOrder_smul {v' : α' → Z} (hz : IsAdmissibleCombination v A n d p B z)
    (hv : ∀ x ∈ A, ∃ ζ : ℂ, IsOfFinOrder ζ ∧ ∃ y ∈ A', v x = ζ • v' y) :
    IsAdmissibleCombination v' A' n d p B z := by
  refine hz.bind_one fun x hx ↦ ?_
  obtain ⟨ζ, hζ, y, hy, hxy⟩ := hv x hx
  simpa only [hxy] using (single y hy).smul_of_eq_zero_or_isOfFinOrder (.inr hζ)

/-- Let `z` be an admissible combination of the `v x`, `x ∈ A`, with denominator `d` away from `n`,
and let `l` be a prime coprime to `n`. Then `d z` lies in every module `M` that contains these `v x`
over `New.embValRing`, the ring of complex numbers whose image under the chosen homomorphism
`ιₚ : ℂ → ℂ_l` is integral. -/
lemma smul_mem (hz : IsAdmissibleCombination v A n d p B z) {l : ℕ} [Fact l.Prime] [PadicPlace l]
    (hl : l.Coprime n) {M : Submodule embValRing Z} (hv : ∀ x ∈ A, v x ∈ M) : (d : ℂ) • z ∈ M := by
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [smul_sum, smul_smul]
  exact sum_mem fun x hx ↦
    M.smul_mem ⟨d * r x, hr.integral x l hl ιₚ⟩ (hv x (hr.support_subset x hx))

end New.Seesaw.IsAdmissibleCombination

end AdmissibleComb

/-!
## Values of `schrodingerOp` as admissible combinations

By finite Fourier inversion, the operator attached to a function modulo `𝔪` sends a vector to an
admissible combination of translates.
-/

namespace New.Seesaw

open Ideal Fintype NumberField Modulus

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Let `𝔪` be a modulus of `E` (a nonzero ideal of `𝓞 E` prime to its conjugate) that divides
`g q`, for `g` in `𝓞 E` and a natural number `q`. Then the number of vectors over `𝓞 E / 𝔪` divides
a power of `q` times `N(g) ^ card n`, where `N(g)` is the absolute norm of the ideal `(g)`. -/
lemma card_residueRing_pi_dvd {g : 𝓞 E} {q : ℕ} (𝔪 : Modulus E) (hg : g * q ∈ 𝔪.ideal) :
    card (n → 𝔪.ResidueRing) ∣
      absNorm (span {g}) ^ card n * q ^ (Module.finrank ℤ (𝓞 E) * card n) := by
  have h_norm : absNorm (span {g * q}) = absNorm (span {g}) * q ^ Module.finrank ℤ (𝓞 E) := by
    rw [← span_singleton_mul_span_singleton, map_mul, absNorm_span_natCast]
  have h_card : card 𝔪.ResidueRing = absNorm 𝔪.ideal := by
    simp only [absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [card_fun, h_card, pow_mul, ← mul_pow, ← h_norm]
  exact pow_dvd_pow_of_dvd (map_dvd absNorm (dvd_span_singleton.2 hg)) (card n)

omit [Fintype n] [DecidableEq n] in
/-- Let `𝔪` be a modulus of the CM field `E`, with `𝔪.places` the primes dividing it,
`𝔪.reduction : Ô → 𝓞 E / 𝔪` the reduction of integral finite adeles and `𝔪.generator` a chosen
finite idele generating its kernel. Divide a vector `z` of integral finite adeles by `𝔪.generator`,
set the components outside `𝔪.places` to `0` (multiplication by the idempotent `idem 𝔪.places`), and
apply complex conjugation `star`. If `d q ≡ 0` modulo `𝔪`, the result times `star d` is integral at
all places not dividing `q`. -/
lemma star_idem_smul_mem_translations {q : ℕ} (𝔪 : Modulus E) {d : Ô E}
    (hd : 𝔪.reduction (d * q) = 0) (z : n → Ô E) :
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z : n → 𝔸f E) ∈
      translations n q (star (d : 𝔸f E)) := by
  intro i w hw
  have h_dq : (↑𝔪.generator⁻¹ : 𝔸f E) * (d * q) ∈ Ô E := by
    simpa only [MulMemClass.coe_mul, SubringClass.coe_natCast] using
      (𝔪.reduction_eq_zero_iff_generator_inv_mul_mem (d * q)).1 hd
  -- Let `t` be `star d` times the entry. Then `q t` is the conjugate of an integral adele, and
  -- `q` is a unit at `w`.
  let t : 𝔸f E := star (d : 𝔸f E) * star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (z i : 𝔸f E)))
  have h_eq : q * t = star (idem 𝔪.places * (↑𝔪.generator⁻¹ * (d * q) * (z i : 𝔸f E))) := by
    simp only [t, star_mul', star_natCast]
    ring
  have h_int : q * t ∈ Ô E := by
    simpa only [h_eq] using star_mem_Ô (mul_mem (idem_mem_Ô _) (mul_mem h_dq (z i).property))
  have h_unit : Valued.v ((q : 𝔸f E) w) = 1 :=
    by simpa only [finAdele_natCast_apply, map_natCast] using v_algebraMap_eq_one hw
  calc Valued.v (t w) = Valued.v ((q : 𝔸f E) w * t w) := by rw [map_mul, h_unit, one_mul]
    _ ≤ 1 := mem_Ô.1 h_int w

/-- Let `E` be a CM field with Weil data (the choices that fix the Weil representation), `V` a
hermitian space over `E` with coordinates `n` and signs `s`, and `𝒮 V` the space of its Weil
representation, on which a finite adelic vector `y` acts by the Heisenberg operator
`finHeisenbergOp y`. Let the modulus `𝔪` divide `g q` and `d q`. Let `v` be the image of `u` under
`projOn 𝔪.places`, the mean of the `finHeisenbergOp y` over the integral `y` supported at the primes
dividing `𝔪` and their conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral
away from `q`, read on finite adelic vectors by `liftFn`. The operator `V.schrodingerOp` attached to
it sends `u` to a finite sum `∑ r y • finHeisenbergOp y v` over vectors `y` with `star d • y`
integral away from `q`. Each `N(g) ^ card n * r y` is integral away from `q`, with `N(g)` the
absolute norm of `(g)`. If under the proposition `p` all `∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms
`σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp_of_reduction {g : 𝓞 E} {q : ℕ} [WeilData E]
    {s : n → ℤˣ} (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop}
    {B : ℝ} {u v : 𝒮 V} (hg : g * q ∈ 𝔪.ideal)
    (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) {d : Ô E} (hd : 𝔪.reduction (d * q) = 0) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (d : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
  -- Expand `Ψ` in indicators of points. The vector `δ a` given by the indicator of `a` is a mean
  -- of roots of unity times translates of `v` (`schrodingerOp_single_eq_mean_translate_projOn`).
  obtain ⟨z, hz⟩ : ∃ z : (n → 𝔪.ResidueRing) → n → Ô E, ∀ b, 𝔪.reduction ∘ z b = b :=
    𝔪.reduction_surjective.comp_left.hasRightInverse
  have h_root (c : 𝔪.ResidueRing) : IsOfFinOrder (𝔪.primAddChar c) := by
    obtain ⟨x, rfl⟩ := 𝔪.reduction_surjective c
    simpa only [primAddChar_reduction, stdLattice.selfDualAddChar_apply] using isOfFinOrder_ψf _
  let δ (a : n → 𝔪.ResidueRing) : 𝒮 V := V.schrodingerOp 𝔪.places (𝔪.liftFn (Pi.single a 1)) u
  let y (b : n → 𝔪.ResidueRing) : n → 𝔸f E :=
    star (idem 𝔪.places • (↑𝔪.generator⁻¹ : 𝔸f E) • (↑) ∘ z b)
  have hy (b : n → 𝔪.ResidueRing) : y b ∈ translations n q (star (d : 𝔸f E)) :=
    star_idem_smul_mem_translations 𝔪 hd (z b)
  let c : ℂ := (card (n → 𝔪.ResidueRing) : ℂ)⁻¹
  have hc_int : ↑(absNorm (span {g}) ^ card n) * c ∈ integralAway q :=
    div_mem_integralAway (card_residueRing_pi_dvd 𝔪 hg)
  have h_point (a : n → 𝔪.ResidueRing) :
      IsAdmissibleCombination (fun y ↦ V.finHeisenbergOp y v) (translations n q (star (d : 𝔸f E))) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
    let w (b : n → 𝔪.ResidueRing) : 𝒮 V := 𝔪.primAddChar (-a ⬝ᵥ b) • V.finHeisenbergOp (y b) v
    have h_mean : δ a = ∑ b : n → 𝔪.ResidueRing, c • w b := by
      simp only [δ, c, w, y, 𝔪.schrodingerOp_single_eq_mean_translate_projOn V u a hz, huv]
    have h_comb : IsAdmissibleCombination w (Finset.univ : Finset (n → 𝔪.ResidueRing)) q
        (absNorm (span {g}) ^ card n) p 1 (δ a) := by
      simpa only [h_mean] using .of_sum (fun _ _ ↦ hc_int) (by
        simp only [card_pi, Finset.prod_const, Finset.card_univ, Nat.cast_pow, map_inv₀,
          map_pow, map_natCast, norm_inv, norm_pow, RCLike.norm_natCast, Finset.sum_const,
          nsmul_eq_mul, ne_eq, pow_eq_zero_iff', Nat.cast_eq_zero, card_ne_zero, false_and,
          not_false_eq_true, mul_inv_cancel₀, le_refl, implies_true, c])
    exact h_comb.of_eq_isOfFinOrder_smul fun b _ ↦
      ⟨𝔪.primAddChar (-a ⬝ᵥ b), h_root _, y b, hy b, rfl⟩
  have h_sum : V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u = ∑ a : n → 𝔪.ResidueRing, Ψ a • δ a := by
    conv_lhs => rw [pi_eq_sum_univ' Ψ]
    simp only [map_sum, map_smul, sum_apply, smul_apply, δ]
  have h_comb : IsAdmissibleCombination δ (Finset.univ : Finset (n → 𝔪.ResidueRing)) q 1 p B
      (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) := by
    simpa only [h_sum] using .of_sum
      (fun a _ ↦ by rw [Nat.cast_one, one_mul]; exact hΨ_int a) hΨ_size
  exact h_comb.bind _ 1 (fun a _ ↦ h_point a) (by simp only [one_mul, dvd_refl])
    (fun _ ↦ by simp only [abs_one, mul_one, le_rfl])

/-- The case `d = g` of `isAdmissibleCombination_schrodingerOp_of_reduction`. Let `V` be a hermitian
space over the CM field `E`, `u` a vector of its Weil representation `𝒮 V`, and `𝔪` a modulus that
divides `g q`. Let `v` be the mean `projOn 𝔪.places u` of the Heisenberg translates
`finHeisenbergOp y u` over the integral `y` supported at the primes dividing `𝔪` and their
conjugates. Let `Ψ` be a function on vectors modulo `𝔪` with values integral away from `q`. The
operator `V.schrodingerOp` attached to `Ψ` sends `u` to a finite sum `∑ r y • finHeisenbergOp y v`
over vectors `y` with `star g • y` integral away from `q`, and each `N(g) ^ card n * r y` is
integral away from `q`, with `N(g)` the absolute norm of `(g)`. If under the proposition `p` all
`∑ ‖σ (Ψ x)‖ ≤ B`, for the automorphisms `σ` of `ℂ`, then under `p` all `∑ ‖σ (r y)‖ ≤ B`. -/
lemma isAdmissibleCombination_schrodingerOp {g : 𝓞 E} {q : ℕ} [WeilData E] {s : n → ℤˣ}
    (V : Space E n s) (𝔪 : Modulus E) {Ψ : (n → 𝔪.ResidueRing) → ℂ} {p : Prop} {B : ℝ} {u v : 𝒮 V}
    (hg : g * q ∈ 𝔪.ideal) (hΨ_int : ∀ x : n → 𝔪.ResidueRing, Ψ x ∈ integralAway q)
    (hΨ_size : p → ∀ σ : ℂ ≃+* ℂ, ∑ x : n → 𝔪.ResidueRing, ‖σ (Ψ x)‖ ≤ B)
    (huv : V.projOn 𝔪.places u = v) :
    IsAdmissibleCombination (fun y : n → 𝔸f E ↦ V.finHeisenbergOp y v)
      (translations n q (star (algebraMap (𝓞 E) (Ô E) g : 𝔸f E))) q
      (absNorm (span {g}) ^ card n) p B (V.schrodingerOp 𝔪.places (𝔪.liftFn Ψ) u) :=
  isAdmissibleCombination_schrodingerOp_of_reduction V 𝔪 hg hΨ_int hΨ_size huv
    (by simpa only [map_mul, reduction_algebraMap, map_natCast] using Quotient.eq_zero_iff_mem.2 hg)

end New.Seesaw

end
