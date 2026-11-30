module

public import Lib.LFunctions.Dedekind
public import Lib.LFunctions.Factorization
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.GroupTheory.ArtinCoefficient
public import TauCeti.NumberTheory.NumberField.FixedField
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.RingTheory.Frobenius

@[expose] public section

noncomputable section

/-!
# Artin's Dedekind Zeta Identity for Finite Galois Extensions

For any finite Galois extension `L / K` of number fields with Galois group `G = Gal(L/K)`,
this file establishes Artin's Dedekind zeta identity on `ℂ \ {1}` and its meromorphic order
consequence at every `s₀ : ℂ` (including `s₀ = 1`):

* `Lib.AramataBrauer.dedekindZetaC_pow_card_eq_prod`:
  `ζ_K(s)^|G| * ∏_D ζ_{L^D}(s)^{(-a_D)⁺} = ∏_D ζ_{L^D}(s)^{a_D⁺}` for `s ≠ 1`, where
  `a_D = D.artinCoeff * |D|`.
* `Lib.AramataBrauer.card_mul_ordZeta_eq_sum`:
  `|G| * ord_{s₀}(ζ_K) = ∑_D (D.artinCoeff * |D|) * ord_{s₀}(ζ_{L^D})` for every `s₀ : ℂ`.

The proof works uniformly at every finite place `v` of `K` (ramified or unramified) by
combining `TauCeti.sum_artinCoeff_mul_card_fixedBy`, an elementary Burnside counting lemma
for normal inertia actions on `I \ (G / D)`, and the cycle-length exponential identity for
finite permutations.
-/

open Complex NumberField IsDedekindDomain Filter Set IntermediateField
  TauCeti TauCeti.LFunctions
open scoped NumberField Topology BigOperators Pointwise

namespace Lib.AramataBrauer

/-! ### Part 1: Burnside counting for a normal subgroup acting on coset spaces -/

section OrbitCounting

variable {G : Type*} [Group G]

/-- Quotient of left cosets `G ⧸ D` by the left action of a subgroup `I ≤ G`. -/
abbrev CosetOrbits (I D : Subgroup G) : Type _ :=
  Quotient (MulAction.orbitRel I (G ⧸ D))

/-- Left action of `H` on `I`-orbits of `G ⧸ D` when `I` is normalized by `H`. -/
@[instance_reducible]
def cosetOrbitsMulAction (H I : Subgroup G) (hInorm : ∀ h ∈ H, ∀ τ ∈ I, h * τ * h⁻¹ ∈ I)
    (D : Subgroup G) : MulAction H (CosetOrbits I D) where
  smul h := Quotient.lift
    (fun t : G ⧸ D ↦ Quotient.mk (MulAction.orbitRel I (G ⧸ D)) ((h : G) • t))
    (fun t₁ t₂ ht ↦ by
      rcases ht with ⟨τ, rfl⟩
      apply Quotient.sound
      refine ⟨⟨(h : G) * (τ : G) * (h : G)⁻¹, hInorm h.1 h.2 τ.1 τ.2⟩, ?_⟩
      change ((h : G) * (τ : G) * (h : G)⁻¹) • ((h : G) • t₂) = (h : G) • ((τ : G) • t₂)
      rw [← mul_smul, ← mul_smul]
      congr 1
      group)
  one_smul x := Quotient.inductionOn x fun t ↦ by
    change Quotient.mk _ ((1 : G) • t) = Quotient.mk _ t
    rw [one_smul]
  mul_smul h₁ h₂ x := Quotient.inductionOn x fun t ↦ by
    change Quotient.mk _ (((h₁ : G) * (h₂ : G)) • t) = Quotient.mk _ ((h₁ : G) • ((h₂ : G) • t))
    rw [mul_smul]

@[simp]
lemma cosetOrbits_smul_mk (H I : Subgroup G) (hInorm : ∀ h ∈ H, ∀ τ ∈ I, h * τ * h⁻¹ ∈ I)
    (D : Subgroup G) (h : H) (t : G ⧸ D) :
    letI := cosetOrbitsMulAction H I hInorm D
    h • Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t =
      Quotient.mk (MulAction.orbitRel I (G ⧸ D)) ((h : G) • t) :=
  rfl

variable [Finite G]

/-- Burnside counting identity: for `I` normalized by `H` and any `h ∈ H`,
`|I| * |Fix_{I \ (G / D)}(h)| = ∑_{τ ∈ I} |Fix_{G / D}(τ * h)|`. -/
lemma card_mul_card_fixedBy_cosetOrbits (H I : Subgroup G)
    (hInorm : ∀ h ∈ H, ∀ τ ∈ I, h * τ * h⁻¹ ∈ I) (D : Subgroup G) (h : H) :
    letI := cosetOrbitsMulAction H I hInorm D
    letI := Fintype.ofFinite I
    (Nat.card I : ℤ) * (Nat.card (MulAction.fixedBy (CosetOrbits I D) h) : ℤ) =
      ∑ τ : I, (Nat.card (MulAction.fixedBy (G ⧸ D) ((τ : G) * (h : G))) : ℤ) := by
  classical
  let _ : MulAction H (CosetOrbits I D) := cosetOrbitsMulAction H I hInorm D
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (G ⧸ D) := Fintype.ofFinite (G ⧸ D)
  let _ : Fintype (CosetOrbits I D) := Fintype.ofFinite (CosetOrbits I D)
  have hrhs :
      (∑ τ : I, (Nat.card (MulAction.fixedBy (G ⧸ D) ((τ : G) * (h : G))) : ℤ)) =
        ∑ t : G ⧸ D, ∑ τ : I, if ((τ : G) * (h : G)) • t = t then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [MulAction.mem_fixedBy]
  rw [hrhs, ← Finset.sum_fiberwise_of_maps_to
    (g := Quotient.mk (MulAction.orbitRel I (G ⧸ D))) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have horbit_sum (c : CosetOrbits I D) :
      (∑ t ∈ Finset.univ.filter (fun t : G ⧸ D ↦ Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t = c),
          ∑ τ : I, if ((τ : G) * (h : G)) • t = t then (1 : ℤ) else 0) =
        if h • c = c then (Nat.card I : ℤ) else 0 := by
    refine Quotient.inductionOn c fun t₀ ↦ ?_
    by_cases hfix : h • Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t₀ =
        Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t₀
    · rw [ite_eq_left hfix]
      have hfib_eq : Finset.univ.filter (fun t : G ⧸ D ↦
          Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t =
            Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t₀) =
          Finset.univ.filter (fun t : G ⧸ D ↦ t ∈ MulAction.orbit I t₀) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
          MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      rw [hfib_eq]
      have hterm (t : G ⧸ D) (ht : t ∈ MulAction.orbit I t₀) :
          (∑ τ : I, if ((τ : G) * (h : G)) • t = t then (1 : ℤ) else 0) =
            (Nat.card (MulAction.stabilizer I t₀) : ℤ) := by
        have ht_mk : Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t =
            Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t₀ :=
          Quotient.sound ht
        have hht_rel : MulAction.orbitRel I (G ⧸ D) t ((h : G) • t) := by
          apply Quotient.exact
          rw [← cosetOrbits_smul_mk H I hInorm D h t, ht_mk, hfix]
        rcases hht_rel with ⟨τ₀, hτ₀⟩
        have hτ₀' : (τ₀ : G) • ((h : G) • t) = t := hτ₀
        have hτ₀_inv : (τ₀ : G)⁻¹ • t = (h : G) • t := by
          rw [inv_smul_eq_iff]
          exact hτ₀'.symm
        have hcard_t :
            (Finset.univ.filter (fun τ : I ↦ ((τ : G) * (h : G)) • t = t)).card =
              Nat.card (MulAction.stabilizer I t) := by
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨τ, hτ⟩ ↦ ⟨τ * τ₀⁻¹, by
                rw [MulAction.mem_stabilizer_iff]
                change ((τ * τ₀⁻¹ : I) : G) • t = t
                rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, hτ₀_inv, ← mul_smul]
                exact (Finset.mem_filter.mp hτ).2⟩
              invFun := fun ⟨s, hs⟩ ↦ ⟨s * τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [Subgroup.coe_mul, mul_assoc, mul_smul, mul_smul]
                rw [hτ₀']
                exact MulAction.mem_stabilizer_iff.mp hs⟩⟩
              left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right τ τ₀)
              right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (mul_inv_cancel_right s τ₀) }
        rcases ht with ⟨τ₁, rfl⟩
        have hstab_eq : Nat.card (MulAction.stabilizer I (τ₁ • t₀)) =
            Nat.card (MulAction.stabilizer I t₀) := by
          refine Nat.card_congr
            { toFun := fun ⟨s, hs⟩ ↦ ⟨τ₁⁻¹ * s * τ₁, by
                rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
                  MulAction.mem_stabilizer_iff.mp hs, inv_smul_smul]⟩
              invFun := fun ⟨s, hs⟩ ↦ ⟨τ₁ * s * τ₁⁻¹, by
                rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_smul,
                  MulAction.mem_stabilizer_iff.mp hs]⟩
              left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by group)
              right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (by group) }
        rw [Finset.sum_boole]
        exact_mod_cast hcard_t.trans hstab_eq
      rw [Finset.sum_congr rfl fun t ht ↦ hterm t (Finset.mem_filter.mp ht).2,
        Finset.sum_const, nsmul_eq_mul]
      have horb_card : (Finset.univ.filter (fun t : G ⧸ D ↦ t ∈ MulAction.orbit I t₀)).card =
          Nat.card (MulAction.orbit I t₀) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [horb_card, ← Nat.cast_mul,
        ← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup I t₀)]
    · rw [ite_eq_right hfix]
      refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [ite_eq_right]
      intro hEq
      have ht_mk : Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t =
          Quotient.mk (MulAction.orbitRel I (G ⧸ D)) t₀ :=
        (Finset.mem_filter.mp ht).2
      apply hfix
      rw [← ht_mk, cosetOrbits_smul_mk]
      have hrel : MulAction.orbitRel I (G ⧸ D) t ((h : G) • t) :=
        ⟨τ, by change (τ : G) • ((h : G) • t) = t; rwa [← mul_smul]⟩
      exact (Quotient.sound hrel).symm
  rw [Finset.sum_congr rfl fun c _ ↦ horbit_sum c, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Artin's fixed-point identity averaged over a normal subgroup `I ◁ H`:
`∑_D D.artinCoeff * |D| * |Fix_{I \ (G / D)}(h)| = |G|` for every `h ∈ H`. -/
lemma sum_artinCoeff_mul_card_fixedBy_cosetOrbits (H I : Subgroup G)
    (hInorm : ∀ h ∈ H, ∀ τ ∈ I, h * τ * h⁻¹ ∈ I) (h : H) :
    letI := Fintype.ofFinite (Subgroup G)
    ∑ D : Subgroup G,
      D.artinCoeff * (Nat.card D : ℤ) *
        (letI := cosetOrbitsMulAction H I hInorm D
         (Nat.card (MulAction.fixedBy (CosetOrbits I D) h) : ℤ)) =
      (Nat.card G : ℤ) := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : Fintype I := Fintype.ofFinite I
  have hIpos : (Nat.card I : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply mul_left_cancel₀ hIpos
  rw [Finset.mul_sum]
  have hstep (D : Subgroup G) :
      (Nat.card I : ℤ) * (D.artinCoeff * (Nat.card D : ℤ) *
        (letI := cosetOrbitsMulAction H I hInorm D
         (Nat.card (MulAction.fixedBy (CosetOrbits I D) h) : ℤ))) =
        ∑ τ : I, D.artinCoeff * (Nat.card D : ℤ) *
          (Nat.card (MulAction.fixedBy (G ⧸ D) ((τ : G) * (h : G))) : ℤ) := by
    rw [show (Nat.card I : ℤ) * (D.artinCoeff * (Nat.card D : ℤ) *
          (letI := cosetOrbitsMulAction H I hInorm D
           (Nat.card (MulAction.fixedBy (CosetOrbits I D) h) : ℤ))) =
        D.artinCoeff * (Nat.card D : ℤ) *
          ((Nat.card I : ℤ) *
            (letI := cosetOrbitsMulAction H I hInorm D
             (Nat.card (MulAction.fixedBy (CosetOrbits I D) h) : ℤ))) by ring,
      card_mul_card_fixedBy_cosetOrbits H I hInorm D h, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun D _ ↦ hstep D, Finset.sum_comm]
  have hinner (τ : I) :
      (∑ D : Subgroup G, D.artinCoeff * (Nat.card D : ℤ) *
          (Nat.card (MulAction.fixedBy (G ⧸ D) ((τ : G) * (h : G))) : ℤ)) =
        (Nat.card G : ℤ) := by
    rw [← finsum_eq_sum_of_fintype]
    exact TauCeti.sum_artinCoeff_mul_card_fixedBy ((τ : G) * (h : G))
  rw [Finset.sum_congr rfl fun τ _ ↦ hinner τ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card (α := I)]

end OrbitCounting

/-! ### Part 2: Finite permutation cycle-length exponential identity -/

section PermExponential

/-- Cycle decomposition of a finite permutation `π : Perm X`: the quotient of `X` by `⟨π⟩`. -/
abbrev PermOrbits {X : Type*} (π : Equiv.Perm X) : Type _ :=
  Quotient (MulAction.orbitRel (Subgroup.zpowers π) X)

/-- Length of a cycle `c : PermOrbits π`. -/
def permOrbitLen {X : Type*} [Fintype X] (π : Equiv.Perm X) (c : PermOrbits π) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x : X ↦
    Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) X) x = c)).card

lemma permOrbitLen_pos {X : Type*} [Fintype X] (π : Equiv.Perm X) (c : PermOrbits π) :
    0 < permOrbitLen π c := by
  classical
  refine Quotient.inductionOn c fun x ↦ ?_
  exact Finset.card_pos.mpr ⟨x, by simp⟩

lemma permOrbitLen_mk_eq_card_orbit {X : Type*} [Fintype X] (π : Equiv.Perm X) (x : X) :
    permOrbitLen π (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) X) x) =
      Nat.card (MulAction.orbit (Subgroup.zpowers π) x) := by
  classical
  rw [permOrbitLen, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff])

lemma perm_pow_apply_eq_iff_permOrbitLen_dvd {X : Type*} [Fintype X] (π : Equiv.Perm X)
    (x : X) (n : ℕ) :
    (π ^ n) x = x ↔
      permOrbitLen π (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) X) x) ∣ n := by
  let C := Subgroup.zpowers π
  let g : C := ⟨π, Subgroup.mem_zpowers π⟩
  let S := MulAction.stabilizer C x
  have hlen : permOrbitLen π (Quotient.mk (MulAction.orbitRel C X) x) = S.index := by
    rw [permOrbitLen_mk_eq_card_orbit,
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer C x)]
    rfl
  have hgen : Subgroup.zpowers (QuotientGroup.mk g : C ⧸ S) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
    rw [← QuotientGroup.mk_zpow]
    congr 1
  have hord : orderOf (QuotientGroup.mk g : C ⧸ S) = S.index := by
    rw [← Nat.card_zpowers, hgen, Subgroup.card_top]
    rfl
  rw [hlen, ← hord, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow,
    QuotientGroup.eq_one_iff, MulAction.mem_stabilizer_iff]
  rfl

lemma card_fixedBy_perm_pow {X : Type*} [Fintype X] (π : Equiv.Perm X) (n : ℕ) :
    (Nat.card (MulAction.fixedBy X (π ^ n)) : ℂ) =
      letI := Fintype.ofFinite (PermOrbits π)
      ∑ c : PermOrbits π, if permOrbitLen π c ∣ n then (permOrbitLen π c : ℂ) else 0 := by
  classical
  let _ : Fintype (PermOrbits π) := Fintype.ofFinite (PermOrbits π)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) X)) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have heach (x : X)
      (hx : x ∈ Finset.univ.filter (fun y : X ↦
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) X) y = c)) :
      (if x ∈ MulAction.fixedBy X (π ^ n) then (1 : ℂ) else 0) =
        if permOrbitLen π c ∣ n then (1 : ℂ) else 0 := by
    have hxc : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) X) x = c :=
      (Finset.mem_filter.mp hx).2
    simp only [MulAction.mem_fixedBy, Equiv.Perm.smul_def,
      perm_pow_apply_eq_iff_permOrbitLen_dvd π x n, hxc]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, ← permOrbitLen]
  split_ifs <;> simp

private lemma hasSum_dvd_mul_pow_div {f : ℕ} (hf : 0 < f) {T : ℂ} (hT : ‖T‖ < 1) :
    HasSum (fun n : ℕ ↦ (if f ∣ n then (f : ℂ) else 0) / (n : ℂ) * T ^ n)
      (-Complex.log (1 - T ^ f)) := by
  have hTf : ‖T ^ f‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg T) hT hf.ne'
  have hbase : HasSum (fun k : ℕ ↦ (T ^ f) ^ k / (k : ℂ)) (-Complex.log (1 - T ^ f)) :=
    Complex.hasSum_taylorSeries_neg_log hTf
  have hinj : Function.Injective (fun k : ℕ ↦ f * k) := fun a b h ↦ Nat.eq_of_mul_eq_mul_left hf h
  refine (hinj.hasSum_iff (f := fun n : ℕ ↦ (if f ∣ n then (f : ℂ) else 0) / (n : ℂ) * T ^ n)
    fun n hn ↦ ?_).mp ?_
  · have hndvd : ¬ f ∣ n := by
      intro ⟨k, hk⟩
      exact hn ⟨k, hk.symm⟩
    simp [hndvd]
  · convert hbase using 1
    funext k
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hfC : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
      have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      rw [Nat.cast_mul, pow_mul]
      field_simp [hfC, hkC]

/-- Cycle-length exponential identity: for any finite permutation `π` on `X` and `‖T‖ < 1`,
`exp (∑' n, |Fix(π^n)| / n * T^n) = ∏_{c ∈ Orbits(π)} (1 - T^{len c})⁻¹`. -/
lemma exp_tsum_card_fixedBy_eq_prod_inv {X : Type*} [Fintype X] (π : Equiv.Perm X)
    {T : ℂ} (hT : ‖T‖ < 1) :
    letI := Fintype.ofFinite (PermOrbits π)
    HasSum (fun n : ℕ ↦ (Nat.card (MulAction.fixedBy X (π ^ n)) : ℂ) / (n : ℂ) * T ^ n)
        (∑ c : PermOrbits π, -Complex.log (1 - T ^ permOrbitLen π c)) ∧
      Complex.exp (∑' n : ℕ, (Nat.card (MulAction.fixedBy X (π ^ n)) : ℂ) / (n : ℂ) * T ^ n) =
        ∏ c : PermOrbits π, (1 - T ^ permOrbitLen π c)⁻¹ := by
  classical
  let _ : Fintype (PermOrbits π) := Fintype.ofFinite (PermOrbits π)
  have hsum : HasSum (fun n : ℕ ↦ (Nat.card (MulAction.fixedBy X (π ^ n)) : ℂ) / (n : ℂ) * T ^ n)
      (∑ c : PermOrbits π, -Complex.log (1 - T ^ permOrbitLen π c)) := by
    have h := hasSum_sum (s := (Finset.univ : Finset (PermOrbits π))) fun c _ ↦
      hasSum_dvd_mul_pow_div (permOrbitLen_pos π c) hT
    convert h using 1
    funext n
    rw [card_fixedBy_perm_pow π n, Finset.sum_div, Finset.sum_mul]
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq, Complex.exp_sum]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hne : 1 - T ^ permOrbitLen π c ≠ 0 := by
    intro h0
    have h1 : T ^ permOrbitLen π c = 1 := (sub_eq_zero.mp h0).symm
    have hlt : ‖T ^ permOrbitLen π c‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg T) hT (permOrbitLen_pos π c).ne'
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [Complex.exp_neg, Complex.exp_log hne]

end PermExponential

/-! ### Part 3: Galois decomposition orbits and local Euler factor identity -/

section GaloisDecomposition

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- Inertia is normalized by the decomposition group. -/
private lemma inertia_conj_mem_of_mem_stabilizer (Q : Ideal (𝓞 L))
    {h : Gal(L/K)} (hh : h ∈ MulAction.stabilizer Gal(L/K) Q)
    {τ : Gal(L/K)} (hτ : τ ∈ Q.inertia Gal(L/K)) :
    h * τ * h⁻¹ ∈ Q.inertia Gal(L/K) := by
  rw [Ideal.mem_inertia] at hτ ⊢
  intro x
  have hmem : τ • (h⁻¹ • x) - h⁻¹ • x ∈ Q := hτ (h⁻¹ • x)
  have hsmul : h • (τ • (h⁻¹ • x) - h⁻¹ • x) ∈ h • Q :=
    Ideal.smul_mem_pointwise_smul h _ Q hmem
  rw [MulAction.mem_stabilizer_iff.mp hh] at hsmul
  simpa [smul_sub, mul_smul] using hsmul

/-- For a general finite Galois extension `L/K`, the decomposition group modulo inertia is
generated by an arithmetic Frobenius `σ` at `w₀`. -/
private lemma exists_inertia_mul_frob_zpow (v : HeightOneSpectrum (𝓞 K))
    (w₀ : HeightOneSpectrum (𝓞 L)) [w₀.asIdeal.LiesOver v.asIdeal]
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ w₀.asIdeal)
    {h : Gal(L/K)} (hh : h ∈ MulAction.stabilizer Gal(L/K) w₀.asIdeal) :
    ∃ (τ : Gal(L/K)) (_ : τ ∈ w₀.asIdeal.inertia Gal(L/K)) (k : ℤ), h = τ * σ ^ k := by
  classical
  let H := MulAction.stabilizer Gal(L/K) w₀.asIdeal
  let I := w₀.asIdeal.inertia Gal(L/K)
  let IH : Subgroup H := I.subgroupOf H
  have hInorm : IH.Normal := ⟨fun ⟨τ, hτH⟩ hτI ⟨g, hgH⟩ ↦
    inertia_conj_mem_of_mem_stabilizer w₀.asIdeal hgH hτI⟩
  have hσH : σ ∈ H := hσ.mem_stabilizer_of_isIntegral
  let Q := w₀.asIdeal
  let f := Q.inertiaDeg (𝓞 K)
  let q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K))
  have hunder : Q.under (𝓞 K) = v.asIdeal := (Ideal.over_def Q v.asIdeal).symm
  have : Q.IsMaximal := w₀.isMaximal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient w₀.ne_bot
  let _ : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) v.asIdeal := inferInstance
  have hq_eq : q = v.asIdeal.absNorm := by
    simp only [q, hunder, Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  have hq_gt : 1 < q := by
    rw [hq_eq]
    have h0 : v.asIdeal.absNorm ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : v.asIdeal.absNorm ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  have hcardQ : Fintype.card (𝓞 L ⧸ Q) = q ^ f := by
    rw [← Nat.card_eq_fintype_card]
    have hc := Ideal.cardQuot_pow_inertiaDeg v.asIdeal Q
    simpa only [Submodule.cardQuot_apply, q, hunder] using hc.symm
  have hf_pos : 0 < f := Ideal.inertiaDeg_pos Q (𝓞 K)
  have hmem_iff : ∀ n : ℕ, σ ^ n ∈ I ↔ f ∣ n := by
    intro n
    have hpow_iff : σ ^ n ∈ I ↔ ∀ y : 𝓞 L ⧸ Q, y ^ (q ^ n) = y := by
      constructor
      · intro hn y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hmk := hσ.mk_pow_smul n x
        have hsub : (σ ^ n) • x - x ∈ Q := Ideal.mem_inertia.mp hn x
        rw [← Ideal.Quotient.eq] at hsub
        exact hmk.symm.trans hsub
      · intro hall
        rw [Ideal.mem_inertia]
        intro x
        rw [← Ideal.Quotient.eq, hσ.mk_pow_smul n x]
        exact hall (Ideal.Quotient.mk Q x)
    rw [hpow_iff]
    clear hpow_iff
    constructor
    · intro hall
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 L ⧸ Q)ˣ)
      have hord_g : orderOf g = q ^ f - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, hcardQ]
      have hqn_ge : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
      have hqf_ge : 1 ≤ q ^ f := Nat.one_le_pow f q (by omega)
      have hgpow : g ^ (q ^ n - 1) = 1 := by
        apply Units.ext
        have hval := hall (g : 𝓞 L ⧸ Q)
        have hne : (g : 𝓞 L ⧸ Q) ≠ 0 := g.ne_zero
        have hmul : (g : 𝓞 L ⧸ Q) ^ (q ^ n - 1) * (g : 𝓞 L ⧸ Q) = 1 * (g : 𝓞 L ⧸ Q) := by
          rw [← pow_succ, Nat.sub_add_cancel hqn_ge, hval, one_mul]
        simpa [Units.val_pow_eq_pow_val] using mul_right_cancel₀ hne hmul
      have hdvd : q ^ f - 1 ∣ q ^ n - 1 := by
        rw [← hord_g]
        exact orderOf_dvd_of_pow_eq_one hgpow
      set r := n % f
      set d := n / f
      have hrlt : r < f := Nat.mod_lt n hf_pos
      have hn_eq : n = f * d + r := (Nat.div_add_mod n f).symm
      have hdvd_fd : q ^ f - 1 ∣ q ^ (f * d) - 1 := by
        rw [pow_mul]
        simpa using Nat.sub_dvd_pow_sub_pow (q ^ f) 1 d
      have hqr_ge : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
      have hsplit : q ^ n - 1 = q ^ r * (q ^ (f * d) - 1) + (q ^ r - 1) := by
        have h2 : 1 ≤ q ^ (f * d) := Nat.one_le_pow (f * d) q (by omega)
        zify [hqn_ge, hqr_ge, h2]
        rw [hn_eq, pow_add]
        ring
      have hdvd_r : q ^ f - 1 ∣ q ^ r - 1 := by
        rw [hsplit] at hdvd
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd_fd (q ^ r))).mp hdvd
      have hlt_r : q ^ r - 1 < q ^ f - 1 :=
        Nat.sub_lt_sub_right hqr_ge (Nat.pow_lt_pow_right hq_gt hrlt)
      have hr0 : q ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt_r
      have hqr1 : q ^ r = 1 := by omega
      have hr_zero : r = 0 := by
        by_contra hne
        have : q ^ 1 ≤ q ^ r := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hne)
        simp at this
        omega
      exact Nat.dvd_of_mod_eq_zero hr_zero
    · rintro ⟨m, rfl⟩ y
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.mul_succ, pow_add, pow_mul, ihm]
        have hcard : y ^ Fintype.card (𝓞 L ⧸ Q) = y := FiniteField.pow_card y
        rwa [hcardQ] at hcard
  let qbar : H ⧸ IH := QuotientGroup.mk ⟨σ, hσH⟩
  have hord : orderOf qbar = f := by
    have hqpow : ∀ n : ℕ, qbar ^ n = 1 ↔ f ∣ n := fun n ↦ by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      change σ ^ n ∈ I ↔ f ∣ n
      exact hmem_iff n
    exact (orderOf_eq_iff hf_pos).mpr ⟨(hqpow f).mpr dvd_rfl, fun m hmlt hmpos hp ↦
      Nat.not_dvd_of_pos_of_lt hmpos hmlt ((hqpow m).mp hp)⟩
  have hcard_quot : Nat.card (H ⧸ IH) = f := by
    have hstab := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/K)) v.asIdeal Q
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup IH
    have hIH_card : Nat.card IH = Nat.card I :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Ideal.inertia_le_stabilizer Q)).toEquiv
    rw [hIH_card] at hlag
    have hIpos : 0 < Nat.card I := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hIpos (by linarith [hlag, hstab])
  have htop : Subgroup.zpowers qbar = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zpowers, hord, hcard_quot]
  have hmem_z : (QuotientGroup.mk ⟨h, hh⟩ : H ⧸ IH) ∈ Subgroup.zpowers qbar := by
    rw [htop]; trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem_z
  have hquot_eq : (QuotientGroup.mk (⟨σ, hσH⟩ ^ k : H) : H ⧸ IH) = QuotientGroup.mk ⟨h, hh⟩ := by
    simpa [qbar] using hk
  have hdiff : (⟨σ, hσH⟩ ^ k : H)⁻¹ * ⟨h, hh⟩ ∈ IH := QuotientGroup.eq.mp hquot_eq
  have hτ_mem : h * (σ ^ k)⁻¹ ∈ I := by
    have h1 : (σ ^ k)⁻¹ * h ∈ I := hdiff
    have h2 : h * ((σ ^ k)⁻¹ * h) * h⁻¹ ∈ I :=
      inertia_conj_mem_of_mem_stabilizer w₀.asIdeal hh h1
    simpa [mul_assoc] using h2
  exact ⟨h * (σ ^ k)⁻¹, hτ_mem, k, by group⟩

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- Conjugating a prime ideal by `g : Gal(L/K)` conjugates its stabilizer. -/
private lemma stabilizer_smul_eq (Q : Ideal (𝓞 L)) (g : Gal(L/K)) :
    MulAction.stabilizer Gal(L/K) (g⁻¹ • Q) =
      (MulAction.stabilizer Gal(L/K) Q).map (MulAut.conj g⁻¹).toMonoidHom := by
  ext x
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro hx
    refine ⟨g * x * g⁻¹, ?_, by group⟩
    calc (g * x * g⁻¹) • Q = g • (x • (g⁻¹ • Q)) := by simp [mul_smul]
      _ = g • (g⁻¹ • Q) := by rw [hx]
      _ = Q := by simp [← mul_smul]
  · rintro ⟨y, hy, rfl⟩
    calc (g⁻¹ * y * g⁻¹⁻¹) • (g⁻¹ • Q) = g⁻¹ • (y • Q) := by simp [mul_smul]
      _ = g⁻¹ • Q := by rw [hy]

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- Conjugating a prime ideal by `g : Gal(L/K)` conjugates its inertia subgroup. -/
private lemma inertia_smul_eq (Q : Ideal (𝓞 L)) (g : Gal(L/K)) :
    (g⁻¹ • Q).inertia Gal(L/K) =
      (Q.inertia Gal(L/K)).map (MulAut.conj g⁻¹).toMonoidHom := by
  ext x
  simp only [Ideal.mem_inertia, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · intro hx
    refine ⟨g * x * g⁻¹, ?_, by group⟩
    intro y
    have hy := hx (g⁻¹ • y)
    have hsmul : g • (x • (g⁻¹ • y) - g⁻¹ • y) ∈ g • (g⁻¹ • Q) :=
      Ideal.smul_mem_pointwise_smul g _ _ hy
    simpa [smul_sub, mul_smul] using hsmul
  · rintro ⟨y, hy, rfl⟩ z
    have hz := hy (g • z)
    have hsmul : g⁻¹ • (y • (g • z) - g • z) ∈ g⁻¹ • Q :=
      Ideal.smul_mem_pointwise_smul g⁻¹ _ _ hz
    simpa [smul_sub, mul_smul] using hsmul

/-- For any subgroup `D ≤ Gal(L/K)`, the primes of `𝓞 (fixedField D)` lying over `v` are in
bijection with the cycles of Frobenius `π_D` on `I \ (G / D)`, with inertia degree equal to
cycle length. -/
private theorem exists_primesOver_equiv_permOrbits (v : HeightOneSpectrum (𝓞 K))
    (w₀ : HeightOneSpectrum (𝓞 L)) [w₀.asIdeal.LiesOver v.asIdeal]
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ w₀.asIdeal)
    (D : Subgroup Gal(L/K)) :
    let H := MulAction.stabilizer Gal(L/K) w₀.asIdeal
    let I := w₀.asIdeal.inertia Gal(L/K)
    let hInorm := fun _ hh _ hτ ↦ inertia_conj_mem_of_mem_stabilizer w₀.asIdeal hh hτ
    letI := cosetOrbitsMulAction H I hInorm D
    letI : Finite (CosetOrbits I D) := Finite.of_surjective _ Quotient.mk_surjective
    letI : Fintype (CosetOrbits I D) := Fintype.ofFinite _
    let π : Equiv.Perm (CosetOrbits I D) := MulAction.toPerm (⟨σ, hσ.mem_stabilizer_of_isIntegral⟩ : H)
    letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
    ∃ e : PermOrbits π ≃ {Q : Ideal (𝓞 (fixedField D)) //
        Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D))},
      ∀ c : PermOrbits π, (e c).1.inertiaDeg (𝓞 K) = permOrbitLen π c := by
  classical
  let H := MulAction.stabilizer Gal(L/K) w₀.asIdeal
  let I := w₀.asIdeal.inertia Gal(L/K)
  have hInorm : ∀ h ∈ H, ∀ τ ∈ I, h * τ * h⁻¹ ∈ I :=
    fun _ hh _ hτ ↦ inertia_conj_mem_of_mem_stabilizer w₀.asIdeal hh hτ
  let _ : MulAction H (CosetOrbits I D) := cosetOrbitsMulAction H I hInorm D
  let _ : Finite (CosetOrbits I D) := Finite.of_surjective _ Quotient.mk_surjective
  let _ : Fintype (CosetOrbits I D) := Fintype.ofFinite _
  let π : Equiv.Perm (CosetOrbits I D) :=
    MulAction.toPerm (⟨σ, hσ.mem_stabilizer_of_isIntegral⟩ : H)
  let E := fixedField D
  let _ : NumberField E := NumberField.of_intermediateField E
  have : IsGalois E L := IsGalois.of_fixed_field L D
  have hπ_zpow (k : ℤ) (t : Gal(L/K) ⧸ D) :
      (π ^ k) (Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) t) =
        Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) ((σ ^ k) • t) := by
    have h1 : (π ^ k) = MulAction.toPerm ((⟨σ, hσ.mem_stabilizer_of_isIntegral⟩ : H) ^ k) :=
      (map_zpow (MulAction.toPermHom H (CosetOrbits I D)) _ k).symm
    rw [h1, MulAction.toPerm_apply, cosetOrbits_smul_mk]
    rfl
  -- Helper: an element of `D` preserves contractions to `𝓞 E`.
  have hD_under (d : D) (P : Ideal (𝓞 L)) :
      ((d : Gal(L/K)) • P).under (𝓞 E) = P.under (𝓞 E) := by
    have hsm : (d : Gal(L/K)) • P = subgroupEquivAlgEquiv D d • P :=
      (Subgroup.subgroupEquivAlgEquiv_smul_ideal D d P).symm
    rw [hsm]
    ext x
    simp only [Ideal.mem_under]
    have hfix : subgroupEquivAlgEquiv D d • algebraMap (𝓞 E) (𝓞 L) x =
        algebraMap (𝓞 E) (𝓞 L) x := by
      apply NumberField.RingOfIntegers.ext
      change (subgroupEquivAlgEquiv D d) (x : L) = (x : L)
      exact (subgroupEquivAlgEquiv D d).commutes (x : E)
    constructor
    · intro hx
      have hx' := Ideal.smul_mem_pointwise_smul (subgroupEquivAlgEquiv D d)⁻¹ _ _ hx
      rw [inv_smul_smul] at hx'
      have hfix' : (subgroupEquivAlgEquiv D d)⁻¹ • algebraMap (𝓞 E) (𝓞 L) x =
          algebraMap (𝓞 E) (𝓞 L) x := by
        rw [inv_smul_eq_iff, hfix]
      rwa [hfix'] at hx'
    · intro hx
      rw [← hfix]
      exact Ideal.smul_mem_pointwise_smul _ _ _ hx
  -- Helper: `(g⁻¹ • w₀.asIdeal).under (𝓞 E)` lies over `v` in `𝓞 E`.
  have hmem_primes (g : Gal(L/K)) :
      (g⁻¹ • w₀.asIdeal).under (𝓞 E) ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E) := by
    rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot]
    have hp : (g⁻¹ • w₀.asIdeal).IsPrime := inferInstance
    have hlo : (g⁻¹ • w₀.asIdeal).LiesOver v.asIdeal := inferInstance
    refine ⟨Ideal.IsPrime.under (𝓞 E) _, ⟨?_⟩⟩
    rw [Ideal.under_under (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L) (g⁻¹ • w₀.asIdeal)]
    exact Ideal.over_def (g⁻¹ • w₀.asIdeal) v.asIdeal
  -- Helper: `H` fixes `w₀`, so `(h * g)⁻¹ • w₀ = g⁻¹ • w₀`.
  have hH_smul (h : H) (g : Gal(L/K)) :
      ((h : Gal(L/K)) * g)⁻¹ • w₀.asIdeal = g⁻¹ • w₀.asIdeal := by
    rw [mul_inv_rev, mul_smul, MulAction.mem_stabilizer_iff.mp (H.inv_mem h.property)]
  -- Step A: well-defined map `G ⧸ D → primesOverFinset`.
  let f₀ : Gal(L/K) ⧸ D →
      {Q : Ideal (𝓞 E) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E)} :=
    Quotient.lift (fun g : Gal(L/K) ↦ ⟨(g⁻¹ • w₀.asIdeal).under (𝓞 E), hmem_primes g⟩)
      (fun g₁ g₂ h12 ↦ by
        apply Subtype.ext
        dsimp only
        have hd : g₁⁻¹ * g₂ ∈ D := QuotientGroup.leftRel_apply.mp h12
        have hg2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
        rw [hg2, mul_inv_rev, mul_smul]
        exact (hD_under ⟨(g₁⁻¹ * g₂)⁻¹, D.inv_mem hd⟩ (g₁⁻¹ • w₀.asIdeal)).symm)
  -- Step B: descend `f₀` to `X = CosetOrbits I D`.
  let f₁ : CosetOrbits I D →
      {Q : Ideal (𝓞 E) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E)} :=
    Quotient.lift f₀ (fun t₁ t₂ ht ↦ by
      rcases ht with ⟨⟨τ, hτI⟩, rfl⟩
      refine Quotient.inductionOn t₂ fun g ↦ ?_
      apply Subtype.ext
      change ((((τ : Gal(L/K)) * g)⁻¹ • w₀.asIdeal).under (𝓞 E)) =
        (g⁻¹ • w₀.asIdeal).under (𝓞 E)
      rw [hH_smul ⟨τ, Ideal.inertia_le_stabilizer w₀.asIdeal hτI⟩ g])
  -- Step C: descend `f₁` to `PermOrbits π`.
  let f₂ : PermOrbits π →
      {Q : Ideal (𝓞 E) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E)} :=
    Quotient.lift f₁ (fun x₁ x₂ hx ↦ by
      rcases hx with ⟨⟨ρ, hρ⟩, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hρ
      refine Quotient.inductionOn x₂ fun t ↦ Quotient.inductionOn t fun g ↦ ?_
      apply Subtype.ext
      have hact : (⟨π ^ k, hρ⟩ : Subgroup.zpowers π) •
            Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) (QuotientGroup.mk g) =
          Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D))
            (QuotientGroup.mk (σ ^ k * g)) :=
        hπ_zpow k (QuotientGroup.mk g)
      dsimp only
      rw [hact]
      change ((σ ^ k * g)⁻¹ • w₀.asIdeal).under (𝓞 E) = (g⁻¹ • w₀.asIdeal).under (𝓞 E)
      rw [hH_smul ⟨σ ^ k, H.zpow_mem hσ.mem_stabilizer_of_isIntegral k⟩ g])
  -- Key characterization of `⟨π⟩`-orbits on `X`: they are precisely the `H`-orbits on `G ⧸ D`.
  have horb_iff (t₁ t₂ : Gal(L/K) ⧸ D) :
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (CosetOrbits I D))
          (Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) t₁) =
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (CosetOrbits I D))
          (Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) t₂) ↔
        ∃ h : H, (h : Gal(L/K)) • t₂ = t₁ := by
    rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨ρ, hρ⟩, hEq⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hρ
      change (π ^ k) (Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) t₂) =
        Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) t₁ at hEq
      rw [hπ_zpow k t₂, Quotient.eq] at hEq
      rcases hEq with ⟨⟨τ, hτI⟩, hτeq⟩
      refine ⟨⟨τ⁻¹ * σ ^ k, H.mul_mem (H.inv_mem (Ideal.inertia_le_stabilizer w₀.asIdeal hτI))
        (H.zpow_mem hσ.mem_stabilizer_of_isIntegral k)⟩, ?_⟩
      change (τ⁻¹ * σ ^ k) • t₂ = t₁
      rw [mul_smul, inv_smul_eq_iff]
      exact hτeq.symm
    · rintro ⟨⟨h, hh⟩, rfl⟩
      obtain ⟨τ, hτI, k, rfl⟩ := exists_inertia_mul_frob_zpow v w₀ hσ hh
      refine ⟨⟨π ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, ?_⟩
      change (π ^ k) (Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) t₂) =
        Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) ((τ * σ ^ k) • t₂)
      rw [hπ_zpow k t₂]
      apply Quotient.sound
      exact ⟨⟨τ⁻¹, I.inv_mem hτI⟩, by change τ⁻¹ • ((τ * σ ^ k) • t₂) = (σ ^ k) • t₂; simp [← mul_smul]⟩
  -- Prove `f₂` is bijective.
  have hf₂_bij : Function.Bijective f₂ := by
    constructor
    · intro c₁ c₂ hEq
      refine Quotient.inductionOn c₁ (fun x₁ ↦ Quotient.inductionOn c₂ (fun x₂ ↦
        Quotient.inductionOn x₁ (fun t₁ ↦ Quotient.inductionOn x₂ (fun t₂ ↦
          Quotient.inductionOn t₁ (fun g₁ ↦ Quotient.inductionOn t₂ (fun g₂ ↦ ?_)))))) hEq
      intro hEq
      have hQ : (g₁⁻¹ • w₀.asIdeal).under (𝓞 E) = (g₂⁻¹ • w₀.asIdeal).under (𝓞 E) :=
        congrArg Subtype.val hEq
      let Q := (g₂⁻¹ • w₀.asIdeal).under (𝓞 E)
      have : (g₁⁻¹ • w₀.asIdeal).IsPrime := inferInstance
      have : (g₂⁻¹ • w₀.asIdeal).IsPrime := inferInstance
      have : (g₁⁻¹ • w₀.asIdeal).LiesOver Q := ⟨hQ.symm⟩
      have : (g₂⁻¹ • w₀.asIdeal).LiesOver Q := ⟨rfl⟩
      obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup Q
        (g₁⁻¹ • w₀.asIdeal) (g₂⁻¹ • w₀.asIdeal) Gal(L/E)
      let d : D := (subgroupEquivAlgEquiv D).symm τ
      have hd_smul : (d : Gal(L/K)) • (g₁⁻¹ • w₀.asIdeal) = g₂⁻¹ • w₀.asIdeal := by
        rw [← Subgroup.subgroupEquivAlgEquiv_smul_ideal D d]
        simpa [d] using hτ
      have hh : g₂ * (d : Gal(L/K)) * g₁⁻¹ ∈ H := by
        rw [MulAction.mem_stabilizer_iff]
        calc (g₂ * (d : Gal(L/K)) * g₁⁻¹) • w₀.asIdeal
            = g₂ • ((d : Gal(L/K)) • (g₁⁻¹ • w₀.asIdeal)) := by simp [mul_smul]
          _ = g₂ • (g₂⁻¹ • w₀.asIdeal) := by rw [hd_smul]
          _ = w₀.asIdeal := by simp [← mul_smul]
      rw [horb_iff]
      refine ⟨⟨(g₂ * (d : Gal(L/K)) * g₁⁻¹)⁻¹, H.inv_mem hh⟩, ?_⟩
      change QuotientGroup.mk ((g₂ * (d : Gal(L/K)) * g₁⁻¹)⁻¹ * g₂) = QuotientGroup.mk g₁
      rw [QuotientGroup.eq]
      have heq_el : ((g₂ * (d : Gal(L/K)) * g₁⁻¹)⁻¹ * g₂)⁻¹ * g₁ = (d : Gal(L/K)) := by group
      rw [heq_el]
      exact d.property
    · rintro ⟨Q, hQ⟩
      have hQ' := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 E)).mp hQ
      have : Q.IsPrime := hQ'.1
      have : Q.LiesOver v.asIdeal := hQ'.2
      obtain ⟨⟨w, hwp, hwQ⟩⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 L)))
      have : w.IsPrime := hwp
      have : w.LiesOver Q := hwQ
      have : w.LiesOver v.asIdeal := Ideal.LiesOver.trans w Q v.asIdeal
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w Gal(L/K)
      refine ⟨Quotient.mk _ (Quotient.mk _ (QuotientGroup.mk g⁻¹)), Subtype.ext ?_⟩
      change ((g⁻¹)⁻¹ • w₀.asIdeal).under (𝓞 E) = Q
      rw [inv_inv, hg]
      exact (Ideal.over_def w Q).symm
  -- Build the equivalence and verify cycle length = `Q.inertiaDeg (𝓞 K)`.
  refine ⟨Equiv.ofBijective f₂ hf₂_bij, fun c ↦ ?_⟩
  refine Quotient.inductionOn c fun x ↦ Quotient.inductionOn x fun t ↦
    Quotient.inductionOn t fun g ↦ ?_
  let t₀ : Gal(L/K) ⧸ D := QuotientGroup.mk g
  let c₀ : PermOrbits π := Quotient.mk _ (Quotient.mk _ t₀)
  let w : Ideal (𝓞 L) := g⁻¹ • w₀.asIdeal
  let Q : Ideal (𝓞 E) := w.under (𝓞 E)
  have : w.IsPrime := inferInstance
  have : w.LiesOver v.asIdeal := inferInstance
  have : Q.IsPrime := Ideal.IsPrime.under (𝓞 E) w
  have : Q.LiesOver v.asIdeal := ⟨by
    rw [Ideal.under_under (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L) w]
    exact Ideal.over_def w v.asIdeal⟩
  have : w.LiesOver Q := ⟨rfl⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) v.asIdeal := inferInstance
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 E) (𝓞 L) Q :=
    Algebra.HasSeparableResidueFieldsAt.tower_top (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L)
      (p := v.asIdeal) (q := Q)
  -- Count `H`-orbit of `t₀` fiberwise over `I`-orbits in `c₀`.
  let _ : Fintype (Gal(L/K) ⧸ D) := Fintype.ofFinite _
  let S_pre : Finset (Gal(L/K) ⧸ D) :=
    Finset.univ.filter (fun u : Gal(L/K) ⧸ D ↦
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (CosetOrbits I D))
        (Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) u) = c₀)
  let S_orb : Finset (CosetOrbits I D) :=
    Finset.univ.filter (fun y : CosetOrbits I D ↦
      Quotient.mk (MulAction.orbitRel (Subgroup.zpowers π) (CosetOrbits I D)) y = c₀)
  have hS_pre_eq : S_pre.card = Nat.card (MulAction.orbit H t₀) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext u
    simp only [S_pre, Finset.mem_filter, Finset.mem_univ, true_and, c₀, horb_iff,
      MulAction.mem_orbit_iff, Subgroup.smul_def]
  have hfib_size (y : CosetOrbits I D) (hy : y ∈ S_orb) :
      (S_pre.filter (fun u ↦ Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) u = y)).card =
        Nat.card (MulAction.orbit I t₀) := by
    refine Quotient.inductionOn y (fun u₀ hy ↦ ?_) hy
    have hu₀ : ∃ h : H, (h : Gal(L/K)) • t₀ = u₀ := (horb_iff u₀ t₀).mp (Finset.mem_filter.mp hy).2
    rcases hu₀ with ⟨h, rfl⟩
    have hfilt : S_pre.filter (fun u ↦
        Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) u =
          Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) ((h : Gal(L/K)) • t₀)) =
        Finset.univ.filter (fun u ↦ u ∈ MulAction.orbit I ((h : Gal(L/K)) • t₀)) := by
      ext u
      simp only [S_pre, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
        MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨?_, h2⟩⟩
      have hmk : Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) u =
          Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)) ((h : Gal(L/K)) • t₀) :=
        Quotient.sound h2
      rw [hmk]
      exact (Finset.mem_filter.mp hy).2
    rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨u, hu⟩ ↦ ⟨(h : Gal(L/K))⁻¹ • u, by
          rcases hu with ⟨⟨τ, hτI⟩, rfl⟩
          have hτ_mem : (h : Gal(L/K))⁻¹ * τ * (h : Gal(L/K)) ∈ I := by
            simpa [inv_inv] using hInorm (h : Gal(L/K))⁻¹ (H.inv_mem h.property) τ hτI
          refine ⟨⟨(h : Gal(L/K))⁻¹ * τ * (h : Gal(L/K)), hτ_mem⟩, ?_⟩
          change ((h : Gal(L/K))⁻¹ * τ * (h : Gal(L/K))) • t₀ =
            (h : Gal(L/K))⁻¹ • (τ • ((h : Gal(L/K)) • t₀))
          simp [mul_smul]⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨(h : Gal(L/K)) • u, by
          rcases hu with ⟨⟨τ, hτI⟩, rfl⟩
          refine ⟨⟨(h : Gal(L/K)) * τ * (h : Gal(L/K))⁻¹, hInorm h.1 h.2 τ hτI⟩, ?_⟩
          change ((h : Gal(L/K)) * τ * (h : Gal(L/K))⁻¹) • ((h : Gal(L/K)) • t₀) =
            (h : Gal(L/K)) • (τ • t₀)
          rw [← mul_smul, ← mul_smul]; congr 1; group⟩
        left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by simp [← mul_smul])
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by simp [← mul_smul]) }
  have hcard_mul : Nat.card (MulAction.orbit H t₀) =
      permOrbitLen π c₀ * Nat.card (MulAction.orbit I t₀) := by
    rw [← hS_pre_eq,
      Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (MulAction.orbitRel I (Gal(L/K) ⧸ D)))
        (t := S_orb) (fun u hu ↦ by
          simp only [S_pre, S_orb, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu ⊢
          exact hu),
      Finset.sum_congr rfl hfib_size, Finset.sum_const, smul_eq_mul]
    rfl
  -- Identify `|stabilizer H t₀|` and `|stabilizer I t₀|` via `FixedField`.
  have hstabH_card : Nat.card (MulAction.stabilizer H t₀) =
      Nat.card (MulAction.stabilizer Gal(L/E) w) := by
    rw [Ideal.card_stabilizer_fixedField_eq_card_inf w D, stabilizer_smul_eq w₀.asIdeal g]
    refine Nat.card_congr
      { toFun := fun ⟨⟨h, hh⟩, hfix⟩ ↦ ⟨g⁻¹ * h * g, by
          refine ⟨Subgroup.mem_map.mpr ⟨h, hh, by simp⟩, ?_⟩
          have h1 : QuotientGroup.mk (h * g) = QuotientGroup.mk g := hfix
          have h2 : (h * g)⁻¹ * g ∈ D := QuotientGroup.eq.mp h1
          have h3 : g⁻¹ * h * g = ((h * g)⁻¹ * g)⁻¹ := by group
          rw [h3]
          exact D.inv_mem h2⟩
        invFun := fun ⟨x, hx1, hxD⟩ ↦ ⟨⟨g * x * g⁻¹, by
          rcases Subgroup.mem_map.mp hx1 with ⟨h, hh, hxh⟩
          have hEq : g * x * g⁻¹ = h := by
            rw [← hxh]; simp; group
          rwa [hEq]⟩, by
          change QuotientGroup.mk ((g * x * g⁻¹) * g) = QuotientGroup.mk g
          rw [QuotientGroup.eq]
          have hEq : ((g * x * g⁻¹) * g)⁻¹ * g = x⁻¹ := by group
          rw [hEq]
          exact D.inv_mem hxD⟩
        left_inv := fun ⟨⟨h, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group))
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (by group) }
  have hstabI_card : Nat.card (MulAction.stabilizer I t₀) =
      Nat.card (w.inertia Gal(L/E)) := by
    rw [Ideal.card_inertia_fixedField_eq_card_inf w D, inertia_smul_eq w₀.asIdeal g]
    refine Nat.card_congr
      { toFun := fun ⟨⟨τ, hτ⟩, hfix⟩ ↦ ⟨g⁻¹ * τ * g, by
          refine ⟨Subgroup.mem_map.mpr ⟨τ, hτ, by simp⟩, ?_⟩
          have h1 : QuotientGroup.mk (τ * g) = QuotientGroup.mk g := hfix
          have h2 : (τ * g)⁻¹ * g ∈ D := QuotientGroup.eq.mp h1
          have h3 : g⁻¹ * τ * g = ((τ * g)⁻¹ * g)⁻¹ := by group
          rw [h3]
          exact D.inv_mem h2⟩
        invFun := fun ⟨x, hx1, hxD⟩ ↦ ⟨⟨g * x * g⁻¹, by
          rcases Subgroup.mem_map.mp hx1 with ⟨τ, hτ, hxτ⟩
          have hEq : g * x * g⁻¹ = τ := by
            rw [← hxτ]; simp; group
          rwa [hEq]⟩, by
          change QuotientGroup.mk ((g * x * g⁻¹) * g) = QuotientGroup.mk g
          rw [QuotientGroup.eq]
          have hEq : ((g * x * g⁻¹) * g)⁻¹ * g = x⁻¹ := by group
          rw [hEq]
          exact D.inv_mem hxD⟩
        left_inv := fun ⟨⟨τ, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group))
        right_inv := fun ⟨x, _, _⟩ ↦ Subtype.ext (by group) }
  -- Combine orbit-stabilizer with `card_stabilizer_eq_card_inertia_mul_finrank` & `inertiaDeg_tower`.
  have hOS_H : Nat.card (MulAction.orbit H t₀) * Nat.card (MulAction.stabilizer H t₀) = Nat.card H := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H t₀)
  have hOS_I : Nat.card (MulAction.orbit I t₀) * Nat.card (MulAction.stabilizer I t₀) = Nat.card I := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup I t₀)
  have hH_deg : Nat.card H = Nat.card I * w.inertiaDeg (𝓞 K) := by
    rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/K)) v.asIdeal w₀.asIdeal,
      Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w Gal(L/K)]
  have hE_deg : Nat.card (MulAction.stabilizer H t₀) =
      Nat.card (MulAction.stabilizer I t₀) * w.inertiaDeg (𝓞 E) := by
    rw [hstabH_card, hstabI_card]
    exact Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/E)) Q w
  have htower : Q.inertiaDeg (𝓞 K) * w.inertiaDeg (𝓞 E) = w.inertiaDeg (𝓞 K) :=
    (Ideal.inertiaDeg_tower Q w).symm
  have hpos : 0 < Nat.card I * w.inertiaDeg (𝓞 E) :=
    Nat.mul_pos Nat.card_pos (Ideal.inertiaDeg_pos w (𝓞 E))
  have hkey : Q.inertiaDeg (𝓞 K) * (Nat.card I * w.inertiaDeg (𝓞 E)) =
      permOrbitLen π c₀ * (Nat.card I * w.inertiaDeg (𝓞 E)) := by
    calc Q.inertiaDeg (𝓞 K) * (Nat.card I * w.inertiaDeg (𝓞 E))
        = Nat.card I * (Q.inertiaDeg (𝓞 K) * w.inertiaDeg (𝓞 E)) := by ring
      _ = Nat.card H := by rw [htower, hH_deg]
      _ = Nat.card (MulAction.orbit H t₀) * Nat.card (MulAction.stabilizer H t₀) := hOS_H.symm
      _ = (permOrbitLen π c₀ * Nat.card (MulAction.orbit I t₀)) *
            (Nat.card (MulAction.stabilizer I t₀) * w.inertiaDeg (𝓞 E)) := by
          rw [hcard_mul, hE_deg]
      _ = permOrbitLen π c₀ *
            ((Nat.card (MulAction.orbit I t₀) * Nat.card (MulAction.stabilizer I t₀)) *
              w.inertiaDeg (𝓞 E)) := by ring
      _ = permOrbitLen π c₀ * (Nat.card I * w.inertiaDeg (𝓞 E)) := by rw [hOS_I]
  exact Nat.eq_of_mul_eq_mul_right hpos hkey

/-- Local Artin Euler-factor identity at every finite place `v` of `K` (ramified or unramified)
for `Re s > 1`. -/
private theorem local_artin_euler_identity (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    letI := Fintype.ofFinite (Subgroup Gal(L/K))
    ((1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) ^ Nat.card Gal(L/K) *
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)),
            (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) ^
          (-(D.artinCoeff * (Nat.card D : ℤ))).toNat) =
    ∏ D : Subgroup Gal(L/K),
      (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
       (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) ^
        (D.artinCoeff * (Nat.card D : ℤ)).toNat) := by
  classical
  let _ : Fintype (Subgroup Gal(L/K)) := Fintype.ofFinite _
  obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  let w₀ : HeightOneSpectrum (𝓞 L) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩
  have : w₀.asIdeal.LiesOver v.asIdeal := hQ₀lo
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K w₀.asIdeal w₀.ne_bot
  let H := MulAction.stabilizer Gal(L/K) w₀.asIdeal
  let I := w₀.asIdeal.inertia Gal(L/K)
  have hInorm : ∀ h ∈ H, ∀ τ ∈ I, h * τ * h⁻¹ ∈ I :=
    fun _ hh _ hτ ↦ inertia_conj_mem_of_mem_stabilizer w₀.asIdeal hh hτ
  let T : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  have hNv_gt : 1 < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  have hT_lt : ‖T‖ < 1 := by
    have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast (by omega : 0 < _)
    have hgt1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hNv_gt
    rw [show T = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ (-s) by simp [T],
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by linarith)
  have hpow_absNorm (E : Type) [Field E] [NumberField E] [Algebra K E]
      (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
      (Ideal.absNorm Q : ℂ) ^ (-s) = T ^ Q.inertiaDeg (𝓞 K) := by
    have hnorm : Ideal.absNorm Q = Ideal.absNorm v.asIdeal ^ Q.inertiaDeg (𝓞 K) :=
      (Ideal.absNorm_pow_inertiaDeg v.asIdeal Q).symm
    have ha : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := Nat.cast_nonneg _
    have hlog_im : (Complex.log (Ideal.absNorm v.asIdeal : ℂ) * (Q.inertiaDeg (𝓞 K) : ℂ)).im = 0 := by
      rw [show (Ideal.absNorm v.asIdeal : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_log ha,
        show (Q.inertiaDeg (𝓞 K) : ℂ) = ((Q.inertiaDeg (𝓞 K) : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [hnorm, Nat.cast_pow, ← Complex.cpow_natCast,
      ← Complex.cpow_mul (-s)
        (by rw [hlog_im]; linarith [Real.pi_pos])
        (by rw [hlog_im]; linarith [Real.pi_pos]),
      Complex.cpow_nat_mul]
  -- Express each `D`-factor as `exp (∑' n, |Fix(π_D^n)| / n * T^n)`.
  let π_of (D : Subgroup Gal(L/K)) : Equiv.Perm (CosetOrbits I D) :=
    letI := cosetOrbitsMulAction H I hInorm D
    MulAction.toPerm (⟨σ, hσ.mem_stabilizer_of_isIntegral⟩ : H)
  let S_of (D : Subgroup Gal(L/K)) : ℂ :=
    ∑' n : ℕ, (Nat.card (MulAction.fixedBy (CosetOrbits I D) (π_of D ^ n)) : ℂ) / (n : ℂ) * T ^ n
  have hD_hasSum (D : Subgroup Gal(L/K)) :
      Summable (fun n : ℕ ↦
        (Nat.card (MulAction.fixedBy (CosetOrbits I D) (π_of D ^ n)) : ℂ) / (n : ℂ) * T ^ n) ∧
      Complex.exp (S_of D) =
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) := by
    let _ : MulAction H (CosetOrbits I D) := cosetOrbitsMulAction H I hInorm D
    let _ : Finite (CosetOrbits I D) := Finite.of_surjective _ Quotient.mk_surjective
    let _ : Fintype (CosetOrbits I D) := Fintype.ofFinite _
    let _ : Fintype (PermOrbits (π_of D)) := Fintype.ofFinite _
    let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
    obtain ⟨hHS, hexp⟩ := exp_tsum_card_fixedBy_eq_prod_inv (π_of D) hT_lt
    obtain ⟨e, he⟩ := exists_primesOver_equiv_permOrbits v w₀ hσ D
    refine ⟨hHS.summable, ?_⟩
    rw [show S_of D = ∑' n : ℕ,
      (Nat.card (MulAction.fixedBy (CosetOrbits I D) (π_of D ^ n)) : ℂ) / (n : ℂ) * T ^ n from rfl,
      hexp]
    rw [Fintype.prod_equiv e _ (fun Q ↦ (1 - (Ideal.absNorm Q.1 : ℂ) ^ (-s))⁻¹) (fun c ↦ ?_)]
    · rw [Finset.univ_eq_attach]
      exact Finset.prod_attach (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)))
        (fun Q ↦ (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
    · have hQ := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 (fixedField D))).mp (e c).2
      have : (e c).1.IsPrime := hQ.1
      have : (e c).1.LiesOver v.asIdeal := hQ.2
      rw [hpow_absNorm (fixedField D) (e c).1, he c]
  -- Base factor `(1 - T)⁻¹ ^ |G|` as an exponential.
  have h1T_ne : 1 - T ≠ 0 := by
    intro h0
    have : ‖T‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have hbase_exp :
      ((1 - T)⁻¹) ^ Nat.card Gal(L/K) =
        Complex.exp ((Nat.card Gal(L/K) : ℂ) * ∑' n : ℕ, T ^ n / (n : ℂ)) := by
    rw [(Complex.hasSum_taylorSeries_neg_log hT_lt).tsum_eq,
      Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_log h1T_ne]
  -- Compare exponents using `sum_artinCoeff_mul_card_fixedBy_cosetOrbits`.
  have hexp_eq :
      (Nat.card Gal(L/K) : ℂ) * (∑' n : ℕ, T ^ n / (n : ℂ)) +
        ∑ D : Subgroup Gal(L/K),
          ((-(D.artinCoeff * (Nat.card D : ℤ))).toNat : ℂ) * S_of D =
      ∑ D : Subgroup Gal(L/K),
        (((D.artinCoeff * (Nat.card D : ℤ)).toNat : ℂ)) * S_of D := by
    have hdiff :
        ∑ D : Subgroup Gal(L/K), ((D.artinCoeff * (Nat.card D : ℤ) : ℤ) : ℂ) * S_of D =
          (Nat.card Gal(L/K) : ℂ) * ∑' n : ℕ, T ^ n / (n : ℂ) := by
      have htsum_sum :
          ∑ D : Subgroup Gal(L/K), ((D.artinCoeff * (Nat.card D : ℤ) : ℤ) : ℂ) * S_of D =
            ∑' n : ℕ, ∑ D : Subgroup Gal(L/K),
              ((D.artinCoeff * (Nat.card D : ℤ) : ℤ) : ℂ) *
                ((Nat.card (MulAction.fixedBy (CosetOrbits I D) (π_of D ^ n)) : ℂ) / (n : ℂ) *
                  T ^ n) := by
        simp_rw [S_of, ← tsum_mul_left]
        exact (Summable.tsum_finsetSum fun D _ ↦ (hD_hasSum D).1.mul_left _).symm
      rw [htsum_sum, ← tsum_mul_left]
      congr 1
      funext n
      have hterm :
          (∑ D : Subgroup Gal(L/K),
            ((D.artinCoeff * (Nat.card D : ℤ) : ℤ) : ℂ) *
              ((Nat.card (MulAction.fixedBy (CosetOrbits I D) (π_of D ^ n)) : ℂ) / (n : ℂ) *
                T ^ n)) =
          (∑ D : Subgroup Gal(L/K),
            ((D.artinCoeff * (Nat.card D : ℤ) *
              (Nat.card (MulAction.fixedBy (CosetOrbits I D) (π_of D ^ n)) : ℤ) : ℤ) : ℂ)) *
            (T ^ n / (n : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        push_cast
        ring
      rw [hterm, ← Int.cast_sum]
      have hfix_eq (D : Subgroup Gal(L/K)) :
          (Nat.card (MulAction.fixedBy (CosetOrbits I D) (π_of D ^ n)) : ℤ) =
            (letI := cosetOrbitsMulAction H I hInorm D
             (Nat.card (MulAction.fixedBy (CosetOrbits I D)
               ((⟨σ, hσ.mem_stabilizer_of_isIntegral⟩ : H) ^ n)) : ℤ)) := by
        let _ : MulAction H (CosetOrbits I D) := cosetOrbitsMulAction H I hInorm D
        congr 1
        refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
        have hpow : π_of D ^ n =
            MulAction.toPerm ((⟨σ, hσ.mem_stabilizer_of_isIntegral⟩ : H) ^ n) :=
          (map_pow (MulAction.toPermHom H (CosetOrbits I D)) _ n).symm
        simp only [MulAction.mem_fixedBy, hpow, Equiv.Perm.smul_def, MulAction.toPerm_apply]
      simp_rw [hfix_eq]
      rw [sum_artinCoeff_mul_card_fixedBy_cosetOrbits H I hInorm
        ((⟨σ, hσ.mem_stabilizer_of_isIntegral⟩ : H) ^ n)]
      push_cast
      ring
    have hsplit (D : Subgroup Gal(L/K)) :
        ((D.artinCoeff * (Nat.card D : ℤ) : ℤ) : ℂ) =
          (((D.artinCoeff * (Nat.card D : ℤ)).toNat : ℂ) -
            ((-(D.artinCoeff * (Nat.card D : ℤ))).toNat : ℂ)) := by
      have hz : (D.artinCoeff * (Nat.card D : ℤ)) =
          ((D.artinCoeff * (Nat.card D : ℤ)).toNat : ℤ) -
            ((-(D.artinCoeff * (Nat.card D : ℤ))).toNat : ℤ) := by
        omega
      exact_mod_cast hz
    have hsub :
        (∑ D : Subgroup Gal(L/K), ((D.artinCoeff * (Nat.card D : ℤ)).toNat : ℂ) * S_of D) -
          (∑ D : Subgroup Gal(L/K), ((-(D.artinCoeff * (Nat.card D : ℤ))).toNat : ℂ) * S_of D) =
        (Nat.card Gal(L/K) : ℂ) * ∑' n : ℕ, T ^ n / (n : ℂ) := by
      rw [← Finset.sum_sub_distrib, ← hdiff]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      rw [hsplit D, sub_mul]
    linear_combination -hsub
  -- Exponentiate `hexp_eq` and substitute `hD_hasSum` and `hbase_exp`.
  have hexp_both := congrArg Complex.exp hexp_eq
  rw [Complex.exp_add, Complex.exp_sum, Complex.exp_sum, ← hbase_exp] at hexp_both
  simp_rw [Complex.exp_natCast_mul] at hexp_both
  simpa only [(hD_hasSum _).2] using hexp_both

end GaloisDecomposition

/-! ### Part 4: Global Artin identity for `dedekindZeta`, `dedekindZetaC`, and `meromorphicOrderAt` -/

section GlobalIdentity

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- Global Euler product of `NumberField.dedekindZeta E s` grouped over primes of `K`. -/
private theorem hasProd_dedekindZeta_grouped (E : Type) [Field E] [NumberField E]
    [Algebra K E] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
        ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta E s) := by
  classical
  have hE_prod : HasProd (fun w : HeightOneSpectrum (𝓞 E) ↦
      (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta E s) := by
    have h := (1 : GroundTheory.Global.HeckeCharacter E).LFunction_hasProd_all hs
    rw [GroundTheory.Global.HeckeCharacter.LFunction_one] at h
    convert h using 1
    funext w
    rw [GroundTheory.Global.HeckeCharacter.coeff_one w.ne_bot, one_mul]
  let eSigma : (Σ v : HeightOneSpectrum (𝓞 K),
      {Q : Ideal (𝓞 E) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E)}) ≃
      HeightOneSpectrum (𝓞 E) :=
    { toFun := fun ⟨v, ⟨Q, hQ⟩⟩ ↦
        have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 E)).mp hQ
        have := h.1
        have := h.2
        ⟨Q, h.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
      invFun := fun w ↦
        let v : HeightOneSpectrum (𝓞 K) :=
          ⟨w.asIdeal.under (𝓞 K), Ideal.IsPrime.under (𝓞 K) w.asIdeal,
            Ideal.under_ne_bot (𝓞 K) w.ne_bot⟩
        ⟨v, ⟨w.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 E)).mpr
          ⟨w.isPrime, ⟨rfl⟩⟩⟩⟩
      left_inv := fun ⟨v, ⟨Q, hQ⟩⟩ ↦ by
        have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 E)).mp hQ
        have := h.1
        have := h.2
        have hv : (⟨Q.under (𝓞 K), Ideal.IsPrime.under (𝓞 K) Q,
            Ideal.under_ne_bot (𝓞 K) (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)⟩ :
            HeightOneSpectrum (𝓞 K)) = v :=
          HeightOneSpectrum.ext (Ideal.over_def Q v.asIdeal).symm
        refine Sigma.ext hv ?_
        exact (Subtype.heq_iff_coe_eq fun Q' ↦ by
          dsimp only; rw [(Ideal.over_def Q v.asIdeal).symm]).mpr rfl
      right_inv := fun w ↦ HeightOneSpectrum.ext rfl }
  refine (eSigma.hasProd_iff.mpr hE_prod).sigma fun v ↦ ?_
  have hprod_eq :
      (∏ c : {Q : Ideal (𝓞 E) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E)},
        (1 - (Ideal.absNorm (eSigma ⟨v, c⟩).asIdeal : ℂ) ^ (-s))⁻¹) =
      ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E),
        (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ := by
    have hfun : (fun c : {Q : Ideal (𝓞 E) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E)} ↦
        (1 - (Ideal.absNorm (eSigma ⟨v, c⟩).asIdeal : ℂ) ^ (-s))⁻¹) =
        fun c ↦ (1 - (Ideal.absNorm c.1 : ℂ) ^ (-s))⁻¹ := by
      funext ⟨Q, hQ⟩; rfl
    rw [hfun, Finset.univ_eq_attach]
    exact Finset.prod_attach (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E))
      (fun Q ↦ (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
  rw [← hprod_eq]
  exact hasProd_fintype _

/-- **Global Artin identity on `Re s > 1`:** for any finite Galois extension `L / K`,
`ζ_K(s)^|G| * ∏_D ζ_{L^D}(s)^{(-a_D)⁺} = ∏_D ζ_{L^D}(s)^{a_D⁺}` with `a_D = D.artinCoeff * |D|`. -/
theorem dedekindZeta_pow_card_eq_prod {s : ℂ} (hs : 1 < s.re) :
    letI := Fintype.ofFinite (Subgroup Gal(L/K))
    NumberField.dedekindZeta K s ^ Nat.card Gal(L/K) *
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         NumberField.dedekindZeta (fixedField D) s ^ (-(D.artinCoeff * (Nat.card D : ℤ))).toNat) =
    ∏ D : Subgroup Gal(L/K),
      (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
       NumberField.dedekindZeta (fixedField D) s ^ (D.artinCoeff * (Nat.card D : ℤ)).toNat) := by
  classical
  let _ : Fintype (Subgroup Gal(L/K)) := Fintype.ofFinite _
  have hK_prod : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ((1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) ^ Nat.card Gal(L/K))
      (NumberField.dedekindZeta K s ^ Nat.card Gal(L/K)) := by
    have h := (1 : GroundTheory.Global.HeckeCharacter K).LFunction_hasProd_all hs
    rw [GroundTheory.Global.HeckeCharacter.LFunction_one] at h
    have h1 : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
        (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta K s) := by
      convert h using 1
      funext v
      rw [GroundTheory.Global.HeckeCharacter.coeff_one v.ne_bot, one_mul]
    exact h1.pow (Nat.card Gal(L/K))
  have hneg_prod : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)),
            (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) ^
          (-(D.artinCoeff * (Nat.card D : ℤ))).toNat))
      (∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         NumberField.dedekindZeta (fixedField D) s ^ (-(D.artinCoeff * (Nat.card D : ℤ))).toNat)) :=
    hasProd_prod fun D _ ↦
      letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
      (hasProd_dedekindZeta_grouped K (fixedField D) hs).pow _
  have hpos_prod : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)),
            (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) ^
          (D.artinCoeff * (Nat.card D : ℤ)).toNat))
      (∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         NumberField.dedekindZeta (fixedField D) s ^ (D.artinCoeff * (Nat.card D : ℤ)).toNat)) :=
    hasProd_prod fun D _ ↦
      letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
      (hasProd_dedekindZeta_grouped K (fixedField D) hs).pow _
  have hLHS := hK_prod.mul hneg_prod
  have hfun : (fun v : HeightOneSpectrum (𝓞 K) ↦
      ((1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) ^ Nat.card Gal(L/K) *
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)),
            (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) ^
          (-(D.artinCoeff * (Nat.card D : ℤ))).toNat)) =
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        ∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           (∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 (fixedField D)),
              (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) ^
            (D.artinCoeff * (Nat.card D : ℤ)).toNat)) :=
    funext fun v ↦ local_artin_euler_identity v hs
  rw [hfun] at hLHS
  exact hLHS.unique hpos_prod

/-- **Global Artin identity on `ℂ \ {1}`** for the continued Dedekind zeta functions
`TauCeti.LFunctions.dedekindZetaC`. -/
theorem dedekindZetaC_pow_card_eq_prod {s : ℂ} (hs : s ≠ 1) :
    letI := Fintype.ofFinite (Subgroup Gal(L/K))
    TauCeti.LFunctions.dedekindZetaC K s ^ Nat.card Gal(L/K) *
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         TauCeti.LFunctions.dedekindZetaC (fixedField D) s ^
          (-(D.artinCoeff * (Nat.card D : ℤ))).toNat) =
    ∏ D : Subgroup Gal(L/K),
      (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
       TauCeti.LFunctions.dedekindZetaC (fixedField D) s ^
        (D.artinCoeff * (Nat.card D : ℤ)).toNat) := by
  classical
  let _ : Fintype (Subgroup Gal(L/K)) := Fintype.ofFinite _
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hz : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hLHS_diff : DifferentiableOn ℂ (fun z : ℂ ↦
      TauCeti.LFunctions.dedekindZetaC K z ^ Nat.card Gal(L/K) *
        ∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (-(D.artinCoeff * (Nat.card D : ℤ))).toNat)) ({1}ᶜ : Set ℂ) :=
    ((New.Tower.dedekindZeta_hasContinuation K).1.pow _).mul
      (DifferentiableOn.fun_finsetProd fun D _ ↦
        letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
        (New.Tower.dedekindZeta_hasContinuation (fixedField D)).1.pow _)
  have hRHS_diff : DifferentiableOn ℂ (fun z : ℂ ↦
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
          (D.artinCoeff * (Nat.card D : ℤ)).toNat)) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.fun_finsetProd fun D _ ↦
      letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
      (New.Tower.dedekindZeta_hasContinuation (fixedField D)).1.pow _
  have hgerm :
      (fun z : ℂ ↦
        TauCeti.LFunctions.dedekindZetaC K z ^ Nat.card Gal(L/K) *
          ∏ D : Subgroup Gal(L/K),
            (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
             TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
              (-(D.artinCoeff * (Nat.card D : ℤ))).toNat)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ ↦
        ∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (D.artinCoeff * (Nat.card D : ℤ)).toNat)) := by
    have hhp : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hhp.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz
    rw [(New.Tower.dedekindZeta_hasContinuation K).2 z hz]
    have hcongr_neg :
        (∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (-(D.artinCoeff * (Nat.card D : ℤ))).toNat)) =
        ∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           NumberField.dedekindZeta (fixedField D) z ^
            (-(D.artinCoeff * (Nat.card D : ℤ))).toNat) :=
      Finset.prod_congr rfl fun D _ ↦ by
        let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
        rw [(New.Tower.dedekindZeta_hasContinuation (fixedField D)).2 z hz]
    have hcongr_pos :
        (∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (D.artinCoeff * (Nat.card D : ℤ)).toNat)) =
        ∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           NumberField.dedekindZeta (fixedField D) z ^
            (D.artinCoeff * (Nat.card D : ℤ)).toNat) :=
      Finset.prod_congr rfl fun D _ ↦ by
        let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
        rw [(New.Tower.dedekindZeta_hasContinuation (fixedField D)).2 z hz]
    rw [hcongr_neg, hcongr_pos]
    exact dedekindZeta_pow_card_eq_prod K L hz
  exact (hLHS_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hRHS_diff.analyticOnNhd hopen) hconn hz hgerm (mem_compl_singleton_iff.mpr hs)

/-- Integer-valued meromorphic order of `TauCeti.LFunctions.dedekindZetaC E` at `s₀ : ℂ`. -/
def ordZeta (E : Type) [Field E] [NumberField E] (s₀ : ℂ) : ℤ :=
  (meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC E) s₀).untop
    (TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_ne_top E s₀)

lemma coe_ordZeta (E : Type) [Field E] [NumberField E] (s₀ : ℂ) :
    ((ordZeta E s₀ : ℤ) : WithTop ℤ) =
      meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC E) s₀ :=
  WithTop.coe_untop _ _

/-- **Artin's order identity at every `s₀ : ℂ` (including `s₀ = 1`):**
`|G| * ord_{s₀}(ζ_K) = ∑_D (D.artinCoeff * |D|) * ord_{s₀}(ζ_{L^D})`. -/
theorem card_mul_ordZeta_eq_sum (s₀ : ℂ) :
    letI := Fintype.ofFinite (Subgroup Gal(L/K))
    (Nat.card Gal(L/K) : ℤ) * ordZeta K s₀ =
      ∑ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         (D.artinCoeff * (Nat.card D : ℤ)) * ordZeta (fixedField D) s₀) := by
  classical
  let _ : Fintype (Subgroup Gal(L/K)) := Fintype.ofFinite _
  have hmem : ({1}ᶜ : Set ℂ) ∈ 𝓝[≠] s₀ := by
    by_cases hs : s₀ = 1
    · subst hs; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hs)
  have hcongr :
      ((TauCeti.LFunctions.dedekindZetaC K ^ Nat.card Gal(L/K)) *
        (fun z : ℂ ↦ ∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (-(D.artinCoeff * (Nat.card D : ℤ))).toNat))) =ᶠ[𝓝[≠] s₀]
      (fun z : ℂ ↦
        ∏ D : Subgroup Gal(L/K),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (D.artinCoeff * (Nat.card D : ℤ)).toNat)) := by
    filter_upwards [hmem] with z hz
    exact dedekindZetaC_pow_card_eq_prod K L (mem_compl_singleton_iff.mp hz)
  have hord := meromorphicOrderAt_congr hcongr
  have hM_K : MeromorphicAt (TauCeti.LFunctions.dedekindZetaC K) s₀ :=
    TauCeti.LFunctions.meromorphic_dedekindZetaC K s₀
  have hM_D (D : Subgroup Gal(L/K)) :
      letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
      MeromorphicAt (TauCeti.LFunctions.dedekindZetaC (fixedField D)) s₀ := by
    let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
    exact TauCeti.LFunctions.meromorphic_dedekindZetaC (fixedField D) s₀
  have hM_D_neg (D : Subgroup Gal(L/K)) :
      MeromorphicAt (fun z : ℂ ↦
        letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
        TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
          (-(D.artinCoeff * (Nat.card D : ℤ))).toNat) s₀ :=
    (hM_D D).pow _
  have hM_D_pos (D : Subgroup Gal(L/K)) :
      MeromorphicAt (fun z : ℂ ↦
        letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
        TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
          (D.artinCoeff * (Nat.card D : ℤ)).toNat) s₀ :=
    (hM_D D).pow _
  have hM_neg : MeromorphicAt (fun z : ℂ ↦
      ∏ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
          (-(D.artinCoeff * (Nat.card D : ℤ))).toNat)) s₀ :=
    MeromorphicAt.fun_prod fun D _ ↦ hM_D_neg D
  rw [meromorphicOrderAt_mul (hM_K.pow _) hM_neg,
    meromorphicOrderAt_pow hM_K,
    meromorphicOrderAt_fun_prod (fun D _ ↦ hM_D_neg D),
    meromorphicOrderAt_fun_prod (fun D _ ↦ hM_D_pos D)] at hord
  have hpow_neg (D : Subgroup Gal(L/K)) :
      meromorphicOrderAt (fun z : ℂ ↦
          letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
          TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (-(D.artinCoeff * (Nat.card D : ℤ))).toNat) s₀ =
        (((-(D.artinCoeff * (Nat.card D : ℤ))).toNat : ℤ) *
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           ordZeta (fixedField D) s₀) : ℤ) := by
    let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
    change meromorphicOrderAt
      (TauCeti.LFunctions.dedekindZetaC (fixedField D) ^
        (-(D.artinCoeff * (Nat.card D : ℤ))).toNat) s₀ = _
    rw [meromorphicOrderAt_pow (hM_D D), ← coe_ordZeta (fixedField D) s₀]
    rfl
  have hpow_pos (D : Subgroup Gal(L/K)) :
      meromorphicOrderAt (fun z : ℂ ↦
          letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
          TauCeti.LFunctions.dedekindZetaC (fixedField D) z ^
            (D.artinCoeff * (Nat.card D : ℤ)).toNat) s₀ =
        (((D.artinCoeff * (Nat.card D : ℤ)).toNat : ℤ) *
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           ordZeta (fixedField D) s₀) : ℤ) := by
    let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
    change meromorphicOrderAt
      (TauCeti.LFunctions.dedekindZetaC (fixedField D) ^
        (D.artinCoeff * (Nat.card D : ℤ)).toNat) s₀ = _
    rw [meromorphicOrderAt_pow (hM_D D), ← coe_ordZeta (fixedField D) s₀]
    rfl
  rw [← coe_ordZeta K s₀] at hord
  simp_rw [hpow_neg, hpow_pos] at hord
  rw [← WithTop.coe_sum, ← WithTop.coe_sum,
    show ((Nat.card Gal(L/K) : WithTop ℤ) * ((ordZeta K s₀ : ℤ) : WithTop ℤ)) =
      (((Nat.card Gal(L/K) : ℤ) * ordZeta K s₀ : ℤ) : WithTop ℤ) from rfl,
    ← WithTop.coe_add] at hord
  have hint := WithTop.coe_injective hord
  have hsplit (D : Subgroup Gal(L/K)) :
      D.artinCoeff * (Nat.card D : ℤ) =
        ((D.artinCoeff * (Nat.card D : ℤ)).toNat : ℤ) -
          ((-(D.artinCoeff * (Nat.card D : ℤ))).toNat : ℤ) := by omega
  have hsub :
      (∑ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         (D.artinCoeff * (Nat.card D : ℤ)) * ordZeta (fixedField D) s₀)) =
      (∑ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         ((D.artinCoeff * (Nat.card D : ℤ)).toNat : ℤ) * ordZeta (fixedField D) s₀)) -
      (∑ D : Subgroup Gal(L/K),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         ((-(D.artinCoeff * (Nat.card D : ℤ))).toNat : ℤ) * ordZeta (fixedField D) s₀)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
    conv_lhs => rw [hsplit D, sub_mul]
  linarith

end GlobalIdentity

end Lib.AramataBrauer
