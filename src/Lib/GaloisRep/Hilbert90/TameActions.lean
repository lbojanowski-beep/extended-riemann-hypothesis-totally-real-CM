module

import Mathlib.Algebra.Divisibility.Prod
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.Hilbert90.Profinite
public import Lib.GaloisRep.BaseChange.Defs
import Lib.Adelic.Adeles.AdditiveCharacter

/-!
# Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings

This file gives versions of Hilbert's theorem 90, with congruence conditions, for a ring
endomorphism `σ` of finite order of a finite, Artinian or profinite ring. It proves Hilbert 90 for
`GL n` and for units at level `m`, and the surjectivity of the norm onto fixed units `≡ 1 mod m`.
`New.IsTameAtLevel σ p m` means: `σ ^ p = 1` with `0 < p`, `σ m = m`, some element has trace `1`
modulo `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not containing `m`.
`New.IsProfiniteRing R` means: every sequence `x` has a unique `L` with `x N ≡ L` modulo each
natural number `M ≠ 0`, for `N` in a set of the hyperfilter.
`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` of `δ` in a monoid.

## Main definitions and results

* `New.IsTameAtLevel.hilbert90_gl`, `New.IsTameAtLevel.hilbert90_unit`: a cocycle `≡ 1 mod m` is a
  coboundary of an element `≡ 1 mod m`, for `GL n` and for units.
* `New.IsTameAtLevel.exists_prod_range_pow_apply_eq`: a fixed unit `≡ 1 mod m` is the norm of a unit
  `≡ 1 mod m`.

## Relation to the literature

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence level.
This is done over Artinian, finite or profinite rings, where the action need only be free away from
an invariant element m and have an element of trace one modulo m. Cocycles, coboundaries and units
are congruent to 1 modulo m. Source: A. Speiser 1919;
J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison, A. Rosenberg,
Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the norm on O[γ],
P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Lemma 2.2.
-/

@[expose] public section

section TameDescent

open Matrix Finset Filter Subgroup Nat Function Ideal Quotient MulEquiv Algebra

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

/-! ### The five conditions of a tame action -/

lemma IsTameAtLevel.apply_eq_self (h_tame : IsTameAtLevel σ p m) : σ m = m := h_tame.1

/-- For a tame action at level `m`, some `e` has trace `∑ i < p, (σ ^ i) e` congruent to `1`
modulo `m`. -/
lemma IsTameAtLevel.exists_dvd_sum_sub_one (h_tame : IsTameAtLevel σ p m) :
    ∃ e : R, m ∣ ∑ i ∈ range p, (σ ^ i) e - 1 :=
  let ⟨_, h_trace, _⟩ := h_tame; h_trace

lemma IsTameAtLevel.pow_eq_one (h_tame : IsTameAtLevel σ p m) : σ ^ p = 1 :=
  let ⟨_, _, h_pow, _⟩ := h_tame; h_pow

lemma IsTameAtLevel.pos (h_tame : IsTameAtLevel σ p m) : 0 < p :=
  let ⟨_, _, _, hp, _⟩ := h_tame; hp

/-- No inertia away from the level: if `0 < i < p` and `σ ^ i` is the identity modulo a prime `P`,
then `m ∈ P`. -/
lemma IsTameAtLevel.mem_of_forall_sub_mem (h_tame : IsTameAtLevel σ p m) {i : ℕ}
    (hi : i ∈ Set.Ioo 0 p) (P : Ideal R) [P.IsPrime] (h_triv : ∀ y : R, (σ ^ i) y - y ∈ P) :
    m ∈ P :=
  let ⟨_, _, _, _, h_inertia⟩ := h_tame; h_inertia i hi P h_triv

private lemma IsTameAtLevel.toTauCeti (h_tame : IsTameAtLevel σ p m) :
    TauCeti.TameHilbert90.IsTameAtLevel σ p m :=
  ⟨h_tame.apply_eq_self, h_tame.exists_dvd_sum_sub_one, h_tame.pow_eq_one, h_tame.pos,
    fun _ hi P _ h_triv ↦ h_tame.mem_of_forall_sub_mem hi P h_triv⟩

private lemma IsTameAtLevel.ofTauCeti (h_tame : TauCeti.TameHilbert90.IsTameAtLevel σ p m) :
    IsTameAtLevel σ p m :=
  ⟨h_tame.map_level, h_tame.exists_dvd_sum_range_pow_sub_one, h_tame.pow_eq_one, h_tame.pos,
    fun _ hi P _ h_triv ↦ h_tame.mem_of_forall_sub_mem hi P h_triv⟩

private lemma twistedNorm_eq_monoidHom {M : Type*} [Monoid M] (τ : M →* M) (k : ℕ) (δ : M) :
    twistedNorm τ k δ = MonoidHom.twistedNorm τ k δ := by
  induction k with
  | zero => simp [twistedNorm]
  | succ k ih => rw [twistedNorm_succ', MonoidHom.twistedNorm_succ, ih]

/-! ### Norms, traces and examples of tame actions -/

/-- If `τ` sends each `a i` to `a (i + 1)` and `a p = a 0`, then `τ` fixes the product of the
`a i` with `i < p`. -/
@[to_additive fixed_sum /-- If `τ` sends each `a i` to `a (i + 1)` and `a p = a 0`, then `τ` fixes
the sum of the `a i` with `i < p`. -/]
lemma map_prod_range_eq_self_of_periodic {M : Type*} [CommMonoid M] (τ : M →* M) (a : ℕ → M)
    (h_period : a p = a 0) (h_succ : ∀ i : ℕ, a (i + 1) = τ (a i)) :
    τ (∏ i ∈ range p, a i) = ∏ i ∈ range p, a i := by
  -- `τ` shifts the factors cyclically.
  cases p with
  | zero => simp
  | succ p =>
    calc
      τ (∏ i ∈ range (p + 1), a i) = ∏ i ∈ range (p + 1), a (i + 1) := by
        simp only [map_prod, h_succ]
      _ = (∏ i ∈ range p, a (i + 1)) * a (p + 1) := prod_range_succ _ p
      _ = ∏ i ∈ range (p + 1), a i := by rw [h_period, prod_range_succ']

/-- For a ring endomorphism `σ` of `R`, an element `m` and `p : ℕ`, the `p`-th iterate of
`y ↦ m * σ y` sends `x` to the norm `∏ i < p, (σ ^ i) m` times `(σ ^ p) x`. -/
lemma iterate_mul_apply :
    ∀ x : R, (fun y : R ↦ m * σ y)^[p] x = (∏ i ∈ range p, (σ ^ i) m) * (σ ^ p) x := by
  -- one more step multiplies by `m` and shifts every factor of the norm by `σ`
  induction p with
  | zero => simp
  | succ p ih =>
    intro x
    rw [iterate_succ_apply', ih, map_mul, map_prod, prod_range_succ', pow_zero, RingHom.coe_one,
      id_eq]
    simp only [RingHom.coe_pow, iterate_succ_apply']
    ring

/-- If Gal(L/K) is finite, every K-automorphism σ of the field L is tame (`New.IsTameAtLevel`) at
level 1, with exponent the order of σ. -/
lemma isTameAtLevel_gal {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K))
    [Finite Gal(L/K)] :
    IsTameAtLevel (R := L) σ (orderOf σ) 1 :=
  IsTameAtLevel.ofTauCeti (σ.isTameAtLevel_orderOf (isOfFinOrder_of_finite σ))

lemma isTameAtLevel_one : IsTameAtLevel 1 1 m :=
  IsTameAtLevel.ofTauCeti (TauCeti.TameHilbert90.isTameAtLevel_id m)

/-- If a ring endomorphism `σ` of a commutative ring `R` has `σ ^ 2 = 1`, some `x - σ x` is a unit,
and `σ m = m`, then `σ` acts tamely (`New.IsTameAtLevel`) at level `m` with exponent `2`. -/
lemma IsTameAtLevel.of_sq_eq_one_of_isUnit_sub (hσ : σ ^ 2 = 1) (hx : IsUnit (x - σ x))
    (hm : σ m = m) :
    IsTameAtLevel σ 2 m :=
  IsTameAtLevel.ofTauCeti (TauCeti.TameHilbert90.IsTameAtLevel.of_sq_eq_one_of_isUnit_sub hσ hx hm)

lemma isFixedPt_prod_range_pow_apply (hσ : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) :=
  map_prod_range_eq_self_of_periodic (σ : R →* R) (fun i ↦ (σ ^ i) x) (by rw [hσ, pow_zero])
    fun i ↦ by simp [iterate_succ_apply', -iterate_succ]

/-! ### Profinite rings -/

/-- The ring of integral finite adeles of a number field E satisfies the profiniteness condition
`New.IsProfiniteRing`. -/
lemma isProfiniteRing_intAdeles {E : Type*} [Field E] [NumberField E] : IsProfiniteRing (Ô E) := by
  -- `Ô E` is compact Hausdorff, so `x` has a unique limit along `hyperfilter ℕ`; the sets
  -- `M • Ô E`, `M ≠ 0`, are a basis of neighbourhoods of `0`, so this is the limit in
  -- `IsProfiniteRing`.
  intro x
  have h_compact : CompactSpace (Ô E) := isCompact_iff_compactSpace.mp isCompact_Ô
  have h_basis :
      (nhds (0 : 𝔸f E)).HasBasis (fun M : ℕ ↦ M ≠ 0) fun M : ℕ ↦ (fun y : 𝔸f E ↦ M • y) '' Ô E :=
    ⟨fun U ↦ by aesop (add simp mem_nhds_zero_finAdele_iff)⟩
  have key (L : Ô E) :
      (∀ M : ℕ, M ≠ 0 → ∀ᶠ N : ℕ in hyperfilter ℕ, (M : Ô E) ∣ x N - L) ↔
        ((hyperfilter ℕ).map x).lim = L := by
    -- the limit along the ultrafilter is a limit in the sense of `Tendsto` in `𝔸f E`
    rw [Ultrafilter.lim_eq_iff_le_nhds, Ultrafilter.coe_map]
    change _ ↔ Tendsto x (hyperfilter ℕ) (nhds L)
    rw [tendsto_subtype_rng, ← tendsto_sub_nhds_zero_iff, h_basis.tendsto_right_iff]
    simp [dvd_def, Subtype.ext_iff, eq_comm]
  simpa only [key] using existsUnique_eq'

/-- An additive map preserves eventual congruence to a fixed value modulo a natural number. -/
private lemma eventually_natCast_dvd_map_sub {α : Type*} {l : Filter α} (f : R →+ B)
    {u : α → R} {x : R} {M : ℕ} (h : ∀ᶠ i in l, (M : R) ∣ u i - x) :
    ∀ᶠ i in l, (M : B) ∣ f (u i) - f x := by
  filter_upwards [h] with i ⟨c, hc⟩
  exact ⟨f c, by simpa [← nsmul_eq_mul] using congrArg f hc⟩

/-- If `R` is profinite (`New.IsProfiniteRing`) and `B` is an additive retract of `R`, through
additive maps `i : B → R` and `r : R → B` with `r (i x) = x`, then `B` is profinite. -/
lemma IsProfiniteRing.of_retract (hR : IsProfiniteRing R) (i : B →+ R) (r : R →+ B)
    (hri : ∀ x : B, r (i x) = x) : IsProfiniteRing B := by
  intro x
  obtain ⟨L, hL, h_unique⟩ := hR (i ∘ x)
  refine ⟨r L, fun M hM ↦ ?_, fun y hy ↦ ?_⟩
  · simpa only [Function.comp_apply, hri] using eventually_natCast_dvd_map_sub r (hL M hM)
  · have hiy : i y = L := h_unique (i y) fun M hM ↦ eventually_natCast_dvd_map_sub i (hy M hM)
    rw [← hiy, hri]

omit [DecidableEq n] in
/-- If `R` is profinite (`New.IsProfiniteRing`), so is every ring `B` that is isomorphic as an
additive group to `n → R`, through `coords`, for a finite type `n`. -/
lemma IsProfiniteRing.of_addEquiv_pi (hR : IsProfiniteRing R) (coords : B ≃+ (n → R)) :
    IsProfiniteRing B := by
  -- `n → R` is profinite, with limits taken coordinatewise, and `B` is a retract of it.
  have h_pi : IsProfiniteRing (n → R) := by
    intro x
    -- `L k` is the limit of the `k`-th coordinates, and `hL` says that it is the only one
    obtain ⟨L, hL⟩ : ∃ L : n → R, ∀ (k : n) (L' : R),
        (∀ M : ℕ, M ≠ 0 → ∀ᶠ N : ℕ in hyperfilter ℕ, (M : R) ∣ x N k - L') ↔ L k = L' :=
      forall_existsUnique_iff.mp fun k ↦ hR fun N ↦ x N k
    refine ⟨L, fun M hM ↦ ?_, fun L' hL' ↦ ?_⟩
    · -- each coordinate converges, and `n` is finite
      filter_upwards [eventually_all.mpr fun k ↦ (hL k (L k)).mpr rfl M hM] with N hN
      exact pi_dvd_iff.mpr fun k ↦ by simpa using hN k
    · funext k
      refine ((hL k (L' k)).mp fun M hM ↦ ?_).symm
      exact (hL' M hM).mono fun N hN ↦ by simpa using pi_dvd_iff.mp hN k
  exact h_pi.of_retract coords.toAddMonoidHom coords.symm coords.left_inv

/-- If `R` is profinite (`New.IsProfiniteRing`) and `σ` is tame at level `0`, so that `σ ^ p = 1`
and some element of `R` has trace `1`, then the subring `σ.eqLocus 1` of elements fixed by `σ` is
profinite. -/
lemma IsProfiniteRing.eqLocus (hR : IsProfiniteRing R) (h_tame : IsTameAtLevel σ p 0) :
    IsProfiniteRing (σ.eqLocus 1) := by
  -- With `e` of trace one, `x ↦ ∑ i < p, σ^[i] (e * x)` is an additive retraction of `R` onto the
  -- fixed ring.
  obtain ⟨e, he⟩ := h_tame.exists_dvd_sum_sub_one
  have h_trace : ∑ i ∈ range p, σ^[i] e = 1 := by simpa [sub_eq_zero] using he
  have h_period (y : R) : σ^[p] y = y := by
    rw [← RingHom.coe_pow, h_tame.pow_eq_one, RingHom.coe_one, id_eq]
  have h_fixed (x : R) : IsFixedPt σ (∑ i ∈ range p, σ^[i] (e * x)) :=
    fixed_sum (σ : R →+ R) (fun i ↦ σ^[i] (e * x)) (h_period (e * x))
      fun i ↦ iterate_succ_apply' σ i (e * x)
  let retract : R →+ σ.eqLocus 1 :=
    .mk' (fun x ↦ ⟨∑ i ∈ range p, σ^[i] (e * x), h_fixed x⟩) fun x y ↦
      Subtype.ext (by simp [mul_add, sum_add_distrib])
  refine hR.of_retract (σ.eqLocus 1).subtype.toAddMonoidHom retract fun x ↦ Subtype.ext ?_
  -- for a fixed `x` the sum is the trace of `e` times `x`
  change ∑ i ∈ range p, σ^[i] (e * x) = x
  have hx_iter (i : ℕ) : σ^[i] (x : R) = x := iterate_fixed x.prop i
  simp only [iterate_map_mul, hx_iter, ← sum_mul, h_trace, one_mul]

/-! ### Descent at a prime and Hilbert 90 -/

/-- Tameness passes along a ring homomorphism `f : R →+* B` that intertwines `σ` with an
endomorphism `θ` of `B`, provided `θ ^ p = 1`; the level becomes `f m`. -/
lemma IsTameAtLevel.of_semiconj (h_tame : IsTameAtLevel σ p m) (f : R →+* B) (hf : Semiconj f σ θ)
    (hθ : θ ^ p = 1) : IsTameAtLevel θ p (f m) := by
  obtain ⟨e, he⟩ : ∃ e : R, m ∣ ∑ i ∈ range p, (σ ^ i) e - 1 := h_tame.exists_dvd_sum_sub_one
  -- `f` intertwines the powers of `σ` with those of `θ`
  have h_pow (i : ℕ) (y : R) : (θ ^ i) (f y) = f ((σ ^ i) y) := by
    rw [RingHom.coe_pow, RingHom.coe_pow, (hf.iterate_right i).eq]
  have h_trace : f m ∣ ∑ i ∈ range p, (θ ^ i) (f e) - 1 := by simpa [h_pow] using map_dvd f he
  refine ⟨IsFixedPt.map h_tame.apply_eq_self hf, ⟨f e, h_trace⟩, hθ, h_tame.pos,
    fun i hi P _ h_triv ↦ ?_⟩
  have h_comap (y : R) : (σ ^ i) y - y ∈ P.comap f := by simpa [h_pow] using h_triv (f y)
  exact h_tame.mem_of_forall_sub_mem hi (P.comap f) h_comap

/-- Galois descent at a prime. Let `σ` be tame at level `m`, meaning `σ m = m`, `σ ^ p = 1` with
`0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`. If `τ` is a `σ`-semilinear map on `V` with `τ^[p] = id`
and `P` is a prime not containing `m`, then some `r ∉ P` multiplies `V` into the span of the vectors
fixed by `τ`. -/
lemma IsTameAtLevel.exists_smul_mem_span_fixedPoints (h_tame : IsTameAtLevel σ p m)
    (τ : V →ₛₗ[σ] V) (hτ : ∀ v : V, τ^[p] v = v) (P : Ideal R) [hP : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v : V, r • v ∈ Submodule.span R (fixedPoints τ) :=
  h_tame.toTauCeti.exists_smul_mem_span_fixedPoints τ hτ P hm

/-- Hilbert 90 for `GL n` at level `m`. Let `R` be Artinian or profinite, and let `σ` be tame at
level `m`, meaning `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`,
and for `0 < i < p` every prime ideal modulo which `σ ^ i` is the identity contains `m`. If
`c = 1 + m • Y` is invertible with `c · σ c ⋯ σ^(p-1) c = 1` (`σ` applied entrywise), then
`c = k · (σ k)⁻¹`, written `c · σ k = k`, for an invertible `k = 1 + m • W`. -/
lemma IsTameAtLevel.hilbert90_gl (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R) {Y : Matrix n n R}
    (hY : c.val = 1 + m • Y) (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  rw [twistedNorm_eq_monoidHom] at hc
  rcases hR with hart | hR
  · obtain ⟨k, W, hk, hW⟩ := h_tame.toTauCeti.exists_mul_map_eq_of_twistedNorm_eq_one c hY hc
    exact ⟨k, W, by simpa using congrArg Units.val hk, hW⟩
  · have : TauCeti.IsProfiniteRing R := ⟨hR⟩
    obtain ⟨k, W, hk, hW⟩ :=
      h_tame.toTauCeti.exists_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing c hY hc
    exact ⟨k, W, by simpa using congrArg Units.val hk, hW⟩

/-- Hilbert 90 for units at level `m`: let the commutative ring `R` be Artinian or profinite
(`IsProfiniteRing`: every sequence has a unique limit along the hyperfilter for the topology of the
ideals `(M)`). Let `σ` be tame at level `m` (`IsTameAtLevel σ p m`: `σ m = m`, `0 < p`, `σ ^ p = 1`,
some `e` has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`). Then every unit `x ≡ 1 mod m` of norm
`x · σ x ⋯ σ^(p-1) x = 1` is `g / σ g`, i.e. `x * σ g = g`, for a unit `g ≡ 1 mod m`. -/
lemma IsTameAtLevel.hilbert90_unit (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (hx : IsUnit x) (hx_one : m ∣ x - 1)
    (hx_norm : ∏ i ∈ range p, (σ ^ i) x = 1) :
    ∃ g : Rˣ, m ∣ g - 1 ∧ x * σ g = g := by
  have hx_one' : m ∣ (hx.unit : R) - 1 := by simpa [hx.unit_spec] using hx_one
  have hx_norm' : ∏ i ∈ range p, (σ ^ i) (hx.unit : R) = 1 := by simpa [hx.unit_spec] using hx_norm
  rcases hR with hart | hR
  · obtain ⟨g, hg, hgx⟩ :=
      h_tame.toTauCeti.exists_mul_map_eq_of_prod_eq_one hx_one' hx_norm'
    exact ⟨g, hg, by simpa [hx.unit_spec] using congrArg Units.val hgx⟩
  · have : TauCeti.IsProfiniteRing R := ⟨hR⟩
    obtain ⟨g, hg, hgx⟩ :=
      h_tame.toTauCeti.exists_mul_map_eq_of_prod_eq_one_of_isProfiniteRing hx_one' hx_norm'
    exact ⟨g, hg, by simpa [hx.unit_spec] using congrArg Units.val hgx⟩

/-- Norms for a tame action at level `m`, meaning that `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e`
has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is
the identity contains `m`. If the commutative ring `R` is finite or profinite, every `σ`-fixed unit
`x ≡ 1 mod m` is the norm `z · σ z ⋯ σ^(p-1) z` of a unit `z` with `z ≡ 1` and `z⁻¹ ≡ 1 mod m`. -/
lemma IsTameAtLevel.exists_prod_range_pow_apply_eq (h_tame : IsTameAtLevel σ p m)
    (hR : Finite R ∨ IsProfiniteRing R) (hx : IsUnit x) (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  have hσx' : σ (hx.unit : R) = hx.unit := by simpa [hx.unit_spec] using hσx
  have hx_one' : m ∣ (hx.unit : R) - 1 := by simpa [hx.unit_spec] using hx_one
  rcases hR with hfin | hR
  · obtain ⟨z, hz, hz_inv, hz_norm⟩ :=
      h_tame.toTauCeti.exists_prod_range_pow_eq_of_finite hσx' hx_one'
    exact ⟨z, hz, hz_inv, by simpa [hx.unit_spec] using hz_norm⟩
  · have : TauCeti.IsProfiniteRing R := ⟨hR⟩
    obtain ⟨z, hz, hz_inv, hz_norm⟩ :=
      h_tame.toTauCeti.exists_prod_range_pow_eq_of_isProfiniteRing hσx' hx_one'
    exact ⟨z, hz, hz_inv, by simpa [hx.unit_spec] using hz_norm⟩

end New

end TameDescent
