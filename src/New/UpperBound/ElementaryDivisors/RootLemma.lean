module

import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.RootSL
public import New.UpperBound.ElementaryDivisors.TwistingData

/-!
# Gauss filtrations, Stepanov's count and the root lemma

The group GL_k(W) acts on polynomials over R in variables x_{b,s} (b < k, s ∈ ℤ/N) through a
`New.FrobeniusCycle`: a power P of a prime p, ring maps ι_s : W → R with ι_{s+1} ≡ ι_s^P mod p,
and w in R with w² = p. The indices s ∈ ℤ/N are called letters and are alternately even and odd.
This file shows which monomials can carry the least w-adic order plus weight among all translates
of a polynomial, delegating the filtration, `SL₂` subgroup, and Stepanov root-lemma machinery to
`TauCeti.RingTheory.MvPolynomial.GaussFiltration`,
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.RootSL`, and
`TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma`.

* `New.IsRealFiltration`, `New.adicFiltration`, `New.gaussFiltration`: multiplicative filtrations
  indexed by ℝ, the w-adic one, and the Gauss filtration on polynomials with weighted variables.
* `New.rootSL`: the group `SL₂(W)` placed in two rows and columns of `GL_k(W)`.
* `New.FrobeniusCycle.defect_nonpos_of_extreme_term`,
  `New.FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three`,
  `New.FrobeniusCycle.weight_defectWeight_nonpos_of_least`: the root lemma and its consequences for
  weights along a root `(a, a')`.

## Relation to the literature

Related work: Ghate–Jana, Modular representations of GL2(F_q) using calculus, 2025;
Imai–Koskivirta, Automorphic vector bundles on the stack of G-zips, 2021; Bombieri, Counting
points on curves over finite fields, Sém. Bourbaki 430, 1973.
-/

@[expose] public section

namespace New

/-! ### Filtrations and Gauss weights -/

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  /-- The filtration is decreasing: `F t ≤ F s` for `s ≤ t`. -/
  antitone : Antitone F

open MvPolynomial Matrix Finsupp SetLike Nat IsRealFiltration AddSubgroup

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- For a ring element `w` and real `t`, the additive subgroup of elements divisible by `w` to the
power `max(⌈t⌉, 0)`. -/
@[simp] def adicFiltration (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp only [Set.mem_ofPred_eq, dvd_zero]
  neg_mem' := by simp only [Set.mem_ofPred_eq, dvd_neg, imp_self, implies_true]

/-- Membership in the adic filtration: `x ∈ adicFiltration w t` if and only if `w ^ ⌈t⌉₊ ∣ x`. -/
lemma mem_adicFiltration_iff {w : R} {t : ℝ} {x : R} : x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x :=
  Iff.rfl

private lemma adicFiltration_eq (w : R) : adicFiltration w = TauCeti.adicFiltration w :=
  funext fun _ ↦ AddSubgroup.ext fun _ ↦ TauCeti.mem_adicFiltration_iff.symm

instance (w : R) : IsRealFiltration (adicFiltration w) :=
  { (adicFiltration_eq w).symm ▸ TauCeti.adicFiltration.gradedMonoid w with
    antitone := (adicFiltration_eq w).symm ▸ TauCeti.antitone_adicFiltration w }

/-- The Gauss filtration: for subgroups `F t` of `R` and weights `c` of the variables, the additive
group of polynomials whose coefficient at each `x ^ α` lies in `F (t - c · α)`. -/
def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] using
      add_mem (hf α) (hg α)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, zero_mem, implies_true]
  neg_mem' := by
    simp only [Set.mem_ofPred_eq, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
      Pi.neg_apply, neg_mem_iff, imp_self, implies_true]

private lemma gaussFiltration_eq (F : ℝ → AddSubgroup R) (c : σ → ℝ) :
    gaussFiltration F c = TauCeti.gaussFiltration F c :=
  funext fun _ ↦ AddSubgroup.ext fun _ ↦ TauCeti.mem_gaussFiltration_iff.symm

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

/-- Membership criterion for the Gauss filtration on multivariate polynomials. -/
lemma mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) := Iff.rfl

lemma mem_adicFiltration_of_nonpos {x : R} (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t :=
  congrFun (adicFiltration_eq w) t ▸ TauCeti.mem_adicFiltration_of_nonpos h_nonpos

/-- The term `x * X ^ α` lies in the level `t` of the Gauss filtration if `x` lies in
`F (t - c · α)`. -/
lemma monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t :=
  congrFun (gaussFiltration_eq F c) t ▸ TauCeti.monomial_mem_gaussFiltration hx

lemma C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t :=
  congrFun (gaussFiltration_eq F c) t ▸ TauCeti.C_mem_gaussFiltration hx

instance {σ R : Type} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ} [IsRealFiltration F] :
    IsRealFiltration (gaussFiltration F c) :=
  { (gaussFiltration_eq F c).symm ▸ TauCeti.gaussFiltration.gradedMonoid with
    antitone := (gaussFiltration_eq F c).symm ▸ TauCeti.antitone_gaussFiltration antitone }

/-- Substitution respects weights. Let `G` be a filtration of the `R`-algebra `A` such that the
algebra map sends `F t` into `G t`, and let `f` lie in the level `t` of the Gauss filtration for
`F` and the weights `c` of the variables. Let `χ`, `ψ` be substitutions with `χ X_i` in `G (c i)`
and `ψ X_i - χ X_i` in `G (c i + 1 / 20)`. Then `ψ f` lies in `G t` and `ψ f - χ f` in
`G (t + 1 / 20)`. -/
lemma algHom_sub_mem_of_mem_gaussFiltration (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + 20⁻¹) :=
  TauCeti.algHom_sub_mem_of_mem_gaussFiltration χ G antitone
    (congrFun (gaussFiltration_eq F c) t ▸ hf) hχ ψ (by positivity) hψ hF

end Filtration

/-! ### One root and one letter -/

section Root

variable {k : ℕ} {W : Type} [CommRing W] {a a' : Fin k}

/-- The group `SL₂(W)` placed in the rows and columns `a`, `a'` of `GL_k(W)`: the matrices of
determinant `1` that agree with the identity matrix at `(i, j)` unless both `i` and `j` are among
`a`, `a'`. It is trivial for `a = a'`. -/
def rootSL (W : Type) [CommRing W] (a a' : Fin k) : Subgroup (GL (Fin k) W) :=
  TauCeti.rootSL W a a'

lemma rootSL_le_levi {τ : Fin k → ℕ} (hτ : τ a = τ a') : rootSL W a a' ≤ levi W τ :=
  fun _ hg i j hij ↦ ((TauCeti.mem_rootSL_iff.1 hg).1 i j (by grind)).trans
    (one_apply_ne (ne_of_apply_ne τ hij))

end Root

/-! ### The root lemma and its consequences -/

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [NeZero N] [CommRing W] [IsLocalRing W]

private lemma FrobeniusCycle.polyAction_eq_twistedAction (T : FrobeniusCycle N W R)
    (g : GL (Fin k) W) : T.polyAction g = T.toTauCeti.twistedAction g := by
  refine algHom_ext fun ⟨c, s⟩ ↦ ?_
  rw [polyAction_X, TauCeti.FrobeniusCycle.twistedAction_X]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_eq_C_mul]
  cases hs : T.isEven s <;> simp [letterMatrix_apply, hs]

/-- The root lemma. Let `T` be a Frobenius cycle: ring maps `ι_s : W → R` for the letters `s ∈ ℤ/N`,
alternately even and odd, with `ι_{s+1} ≡ ι_s ^ P` modulo a prime `p`, where `P = T.P` is a power of
`p` and `W` has `q = P ^ N` residue classes, and a square root `w = T.sqrtPrime` of `p` in `R`.

In the letter `s` let `Y_s = T.rootVar a a' s` be the variable `(a', s)` for even and
`(a, s)` for odd `s`, and let `X_s = T.rootVar a' a s` be the other of the two. Let the weights `c`
of the variables rise from `X_s` to `Y_s` by amounts in `[1 / 2, 1]`. Suppose that in all translates
of `f` by `SL₂(W)` in the rows and columns `a`, `a'` each term has `w`-adic order plus weight at
least `l + c · α`, and that `w ^ (l + 1)` does not divide the coefficient of `x ^ α` in `f`. Then
the defect of `α` at the letter `i` is at most `0`.

These bounds along the roots are Pieri's inequalities for the exponent of a term that is least among
all translates. -/
theorem FrobeniusCycle.defect_nonpos_of_extreme_term (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) {c : Fin k × ZMod N → ℝ}
    (hc : ∀ s : ZMod N, c (T.rootVar a a' s) - c (T.rootVar a' a s) ∈ Set.Icc 2⁻¹ 1)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) : weight (T.defectWeight i a a') α ≤ 0 := by
  have ha : a ≠ a' := by
    rintro rfl
    have h_lower := (hc i).1
    norm_num at h_lower
  rw [T.defectWeight_eq_tauCeti ha i, ← TauCeti.FrobeniusCycle.coe_defect]
  refine T.toTauCeti.defect_nonpos_of_extreme_term i (c := c) (fun s ↦ ?_) (fun g hg ↦ ?_) h_not_dvd
  · simpa only [rootVar, TauCeti.FrobeniusCycle.posIndex_eq_ite,
      TauCeti.FrobeniusCycle.negIndex_eq_ite] using hc s
  · rw [← T.polyAction_eq_twistedAction, ← adicFiltration_eq, ← gaussFiltration_eq]
    exact h_least g hg

/-- The translate of a polynomial `f` by `g` in `GL_k(W)` has total degree at most that of `f`. -/
lemma FrobeniusCycle.totalDegree_polyAction_le (T : FrobeniusCycle N W R) (g : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) : (T.polyAction g f).totalDegree ≤ f.totalDegree := by
  rw [T.polyAction_eq_twistedAction g]
  exact T.toTauCeti.totalDegree_twistedAction_le g f

/-- For the variable weights `fun x ↦ depth x - T.defectWeight i a a' x / 3`, the weight of `α` is
`weight depth α` minus a third of `weight (T.defectWeight i a a') α`. -/
lemma FrobeniusCycle.weight_sub_defectWeight_div_three (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (depth : Fin k × ZMod N → ℝ) (α : Fin k × ZMod N →₀ ℕ) :
    weight (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) α =
      weight depth α - weight (T.defectWeight i a a') α / 3 := by
  simp only [weight_eq_sum, nsmul_eq_mul, mul_sub, mul_div, Finset.sum_sub_distrib,
    ← Finset.sum_div]

/-- A large defect forces a divisible coefficient. In each letter `s ∈ ℤ/N` let
`Y_s = T.rootVar a a' s` be the variable `(a', s)` for even and `(a, s)` for odd `s`, and
`X_s = T.rootVar a' a s` the other of the two. Let `depth` be weights of the variables that rise by
`1` from `X_s` to `Y_s` in each letter. If in all translates of `f` by `SL₂(W)` in the rows and
columns `a`, `a'` each term has order for `w = T.sqrtPrime` plus depth at least `v₀`, then each term
of `f` has order plus depth at least `v₀` plus a third of its defect at the letter `i` along the
root `(a, a')`. -/
theorem FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three (T : FrobeniusCycle N W R)
    {a a' : Fin k} (i : ZMod N) {depth : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, depth (T.rootVar a a' s) - depth (T.rootVar a' a s) = 1)
    {v₀ : ℝ} {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : ∀ g ∈ rootSL W a a', T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) depth
      v₀) :
    f ∈ gaussFiltration (adicFiltration T.sqrtPrime)
      (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) v₀ := by
  have ha : a ≠ a' := by
    rintro rfl
    simpa using h_step i
  rw [T.defectWeight_eq_tauCeti ha i, gaussFiltration_eq, adicFiltration_eq]
  refine T.toTauCeti.mem_gaussFiltration_sub_defect_div_three i (fun s ↦ ?_) fun g hg ↦ ?_
  · simpa only [rootVar, TauCeti.FrobeniusCycle.posIndex_eq_ite,
      TauCeti.FrobeniusCycle.negIndex_eq_ite] using h_step s
  · rw [← T.polyAction_eq_twistedAction, ← adicFiltration_eq, ← gaussFiltration_eq]
    exact hf g hg

/-- The root lemma for weights that rise by `1`, over a field of characteristic `T.p`.
Let `height` be weights of the variables that rise by `1` from `X_s = T.rootVar a' a s` to
`Y_s = T.rootVar a a' s` in each letter `s ∈ ℤ/N`; these are the variables with index `a`, `a'` for
even `s` and in reverse order for odd `s`. A term of `f` whose height is least among the terms of
all translates of `f` by `SL₂(W)` in the rows and columns `a`, `a'` has defect at most `0`. -/
lemma FrobeniusCycle.weight_defectWeight_nonpos_of_least {a a' : Fin k} {K : Type} [Field K]
    (T : FrobeniusCycle N W K) [CharP K T.p] (i : ZMod N)
    {height : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, height (T.rootVar a a' s) - height (T.rootVar a' a s) = 1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α))
    (hα : f.coeff α ≠ 0) : weight (T.defectWeight i a a') α ≤ 0 := by
  have w_zero : T.sqrtPrime = 0 := (pow_eq_zero_iff two_ne_zero).1
    (T.sqrtPrime_sq.trans (CharP.cast_eq_zero K _))
  exact T.defect_nonpos_of_extreme_term i (c := height) (l := 0) (fun s ↦ by norm_num [h_step])
    (by simpa only [cast_zero, zero_add] using h_least)
    (by simpa only [w_zero, zero_add, pow_one, zero_dvd_iff, ne_eq] using hα)

end New
