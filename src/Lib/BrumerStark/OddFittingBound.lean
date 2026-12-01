module

public import Lib.Unformalized
public import Lib.BrumerStark.DeligneRibetPrime
public import Lib.BrumerStark.DetectingPoints
import Mathlib.RingTheory.Length
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.Module.ValuationRing
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Odd-Prime (`ℓ ≠ 2`) `shaOdd` Length Bound via `Lib.Unformalized.stickelberger_mem_fittingIdeal`

Proves `length_shaOdd_odd_le`: for every odd prime `ℓ`, every CM field `E` with
`[New.CMFieldWithRoot5040 E]`, every `e ≥ 1`, every universal `Y_e` from
`exists_universal_critVal_bound`, every `[New.PadicIntegerRing O ℓ]`, and every `ν : ℕ`,
```
Module.length O (New.Selmer.shaOdd ℓ E O e ν) ≤ IsDiscreteValuationRing.addVal O (Y_e : O)
```
with **no** rank factor `r_ℓ(E)` and **no** `HasEnoughRootsOfUnity O` hypothesis.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory New New.Selmer Lib.BrumerStark Lib.Iwasawa
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct

namespace Lib.BrumerStark

/-! ### Section 0: Minus-Group-Ring Local Algebra Instances & Basic Helpers -/

/-- Canonical quotient ring homomorphism `A[G] →+* minusGroupRing A G c`. -/
private abbrev minusGroupRingMk (A G : Type*) [CommRing A] [CommGroup G] (c : G) :
    MonoidAlgebra A G →+* minusGroupRing A G c :=
  Ideal.Quotient.mk _

local instance minusGroupRingSMulCommInst {K G : Type*} [CommRing K] [Algebra ℤ K]
    [CommGroup G] (c : G) :
    SMulCommClass (MonoidAlgebra ℤ G) K (minusGroupRing K G c) :=
  ⟨fun z r x ↦ by simp only [Algebra.smul_def]; ring⟩

private lemma single_one_mul_eq_smul {K G : Type*} [CommRing K] [CommGroup G]
    (r : K) (f : MonoidAlgebra K G) :
    MonoidAlgebra.single (1 : G) r * f = r • f := by
  ext g
  simp [MonoidAlgebra.coeff_single_mul_apply]

@[simp]
private lemma algebraMap_minusGroupRing_single {K G : Type*} [CommRing K] [Algebra ℤ K]
    [CommGroup G] (c : G) (σ : G) (r : ℤ) :
    algebraMap (MonoidAlgebra ℤ G) (minusGroupRing K G c) (MonoidAlgebra.single σ r) =
      minusGroupRingMk K G c (MonoidAlgebra.single σ (r : K)) := by
  change Ideal.Quotient.mk _
      (MonoidAlgebra.mapRingHom G (algebraMap ℤ K) (MonoidAlgebra.single σ r)) = _
  rw [MonoidAlgebra.mapRingHom_single, eq_intCast]

@[simp]
private lemma algebraMap_base_minusGroupRing {K G : Type*} [CommRing K] [CommGroup G] (c : G)
    (r : K) :
    algebraMap K (minusGroupRing K G c) r = minusGroupRingMk K G c (MonoidAlgebra.single 1 r) := by
  change Ideal.Quotient.mk _ (algebraMap K (MonoidAlgebra K G) r) = _
  rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

private lemma smul_minusGroupRing_eq_mul {K G : Type*} [CommRing K] [CommGroup G] (c : G)
    (r : K) (x : minusGroupRing K G c) :
    r • x = minusGroupRingMk K G c (MonoidAlgebra.single 1 r) * x := by
  rw [← algebraMap_base_minusGroupRing]
  exact Algebra.smul_def r x

/-! ### Section 1: DVR Fitting Ideals, `MemFittingIdealZero` Bridge, and Exact-Sequence Length Transfer -/

/-- `MemFittingIdealZero` is invariant under `R`-linear equivalences. -/
private theorem memFittingIdealZero_congr {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {x : R} (hx : MemFittingIdealZero R M x) :
    MemFittingIdealZero R M' x := by
  obtain ⟨n, f, hf, hx⟩ := hx
  refine ⟨n, e.toLinearMap.comp f, e.surjective.comp hf, ?_⟩
  have hker : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
    ext v
    simp
  rwa [hker]

/-- Pure-Mathlib `MemFittingIdealZero R M x` is equivalent in both directions to membership in
`TauCeti.fittingIdeal R M 0` for any finitely generated `R`-module `M`. -/
theorem memFittingIdealZero_iff {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x : R) :
    MemFittingIdealZero R M x ↔ x ∈ TauCeti.fittingIdeal R M 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · constructor
    · intro _; exact Subsingleton.elim x 0 ▸ zero_mem _
    · intro _
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      exact ⟨n, f, hf, Subsingleton.elim (0 : R) x ▸ zero_mem _⟩
  constructor
  · rintro ⟨n, f, hf, hx⟩
    rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hf, Module.finrank_fin_fun, Nat.sub_zero]
    refine Ideal.span_le.mpr ?_ hx
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.det_mem_minorsIdeal (N := LinearMap.ker f)
      (fun j : Fin n ↦ LinearMap.proj (R := R) j) (v := fun i : Fin n ↦ A i) hA
  · intro hx
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    refine ⟨n, f, hf, ?_⟩
    rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hf, Module.finrank_fin_fun, Nat.sub_zero] at hx
    refine (Submodule.minorsIdeal_le_iff.mpr ?_) hx
    intro g v hv
    have hfac : (Matrix.of fun i j ↦ g j (v i)) =
        (Matrix.of fun i k ↦ v i k) * (Matrix.of fun k j ↦ g j (Pi.single k 1)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply]
      conv_lhs => rw [show v i = ∑ k, v i k • Pi.single k (1 : R) by
        ext l; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul]
    rw [hfac, Matrix.det_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Matrix.of fun i k ↦ v i k, hv, rfl⟩)

/-- Pure-Mathlib `MemFittingIdealZero R M x` implies membership in `TauCeti.fittingIdeal R M 0`. -/
theorem mem_fittingIdeal_of_memFittingIdealZero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hx : MemFittingIdealZero R M x) :
    x ∈ TauCeti.fittingIdeal R M 0 :=
  (memFittingIdealZero_iff x).mp hx

/-- Over a discrete valuation ring `O`, every finitely generated torsion `O`-module `Q` has
principal zeroth Fitting ideal `Ideal.span {d}` (`d ≠ 0`) with `Module.length O Q = addVal O d`. -/
private lemma exists_fittingIdeal_span_and_length_eq_addVal
    {O Q : Type*} [CommRing O] [New.DVR O] [AddCommGroup Q] [Module O Q]
    [Module.Finite O Q] (hQ : Module.IsTorsion O Q) :
    ∃ d : O, d ≠ 0 ∧ TauCeti.fittingIdeal O Q 0 = Ideal.span {d} ∧
      Module.length O Q = IsDiscreteValuationRing.addVal O d := by
  classical
  have : Module.FinitePresentation O Q := Module.finitePresentation_of_finite O Q
  obtain ⟨n, x, hx_ne, ⟨e⟩⟩ :=
    TauCeti.exists_linearEquiv_pi_quotient_span_singleton_of_isTorsion (V := O) (M := Q) hQ
  refine ⟨∏ i : Fin n, x i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx_ne i, ?_, ?_⟩
  · rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_pi_zero]
    simp_rw [TauCeti.fittingIdeal_quotient_zero]
    rw [Ideal.prod_span_singleton]
  · rw [e.length_eq, Module.length_pi_of_fintype, New.addVal_prod]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact New.length_quot_span_eq_addVal

/-- If the image of `pO : O` in `S_b = O / (m)` lies in the extension of `Fitt₀(Q)` to `S_b`,
and `addVal O pO < addVal O m`, then `Module.length O Q ≤ addVal O pO`. -/
private lemma length_le_addVal_of_mem_map_fittingIdeal
    {O Q : Type*} [CommRing O] [New.DVR O] [AddCommGroup Q] [Module O Q]
    [Module.Finite O Q] (hQ : Module.IsTorsion O Q)
    {m pO : O}
    (hmem : Ideal.Quotient.mk (Ideal.span {m}) pO ∈
      Ideal.map (Ideal.Quotient.mk (Ideal.span {m})) (TauCeti.fittingIdeal O Q 0))
    (hlt : IsDiscreteValuationRing.addVal O pO < IsDiscreteValuationRing.addVal O m) :
    Module.length O Q ≤ IsDiscreteValuationRing.addVal O pO := by
  obtain ⟨d, -, hFitt, hlen⟩ := exists_fittingIdeal_span_and_length_eq_addVal hQ
  rw [hlen]
  rw [hFitt, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨r_bar, hr_bar⟩ := hmem
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r_bar
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr_bar
  obtain ⟨s, hs⟩ := hr_bar
  have hp_eq : pO = d * r + m * s := eq_add_of_sub_eq' hs
  have hle_ms : IsDiscreteValuationRing.addVal O m ≤ IsDiscreteValuationRing.addVal O (m * s) :=
    IsDiscreteValuationRing.addVal_le_iff_dvd.mpr (dvd_mul_right m s)
  have hmin : min (IsDiscreteValuationRing.addVal O (d * r))
      (IsDiscreteValuationRing.addVal O (m * s)) ≤ IsDiscreteValuationRing.addVal O pO := by
    rw [hp_eq]
    exact IsDiscreteValuationRing.addVal_add
  have hdr_le : IsDiscreteValuationRing.addVal O (d * r) ≤ IsDiscreteValuationRing.addVal O pO := by
    rcases le_total (IsDiscreteValuationRing.addVal O (d * r))
        (IsDiscreteValuationRing.addVal O (m * s)) with h | h
    · rwa [min_eq_left h] at hmin
    · rw [min_eq_right h] at hmin
      exact absurd (hle_ms.trans hmin) (not_le_of_gt hlt)
  exact (IsDiscreteValuationRing.addVal_le_iff_dvd.mpr (dvd_mul_right d r)).trans hdr_le

/-- For an endomorphism `T` of a finite-length `O`-module `N`, `length (ker T) = length (coker T)`. -/
private lemma length_ker_eq_length_coker
    {O N : Type*} [CommRing O] [AddCommGroup N] [Module O N]
    (hfin : Module.length O N ≠ ⊤) (T : N →ₗ[O] N) :
    Module.length O (LinearMap.ker T) = Module.length O (N ⧸ LinearMap.range T) := by
  have h1 : Module.length O N =
      Module.length O (LinearMap.ker T) + Module.length O (LinearMap.range T) :=
    Module.length_eq_add_of_exact (LinearMap.ker T).subtype T.rangeRestrict
      (Submodule.subtype_injective _) T.surjective_rangeRestrict
      (by rw [LinearMap.exact_iff, Submodule.range_subtype, LinearMap.ker_rangeRestrict])
  have h2 : Module.length O N =
      Module.length O (LinearMap.range T) + Module.length O (N ⧸ LinearMap.range T) :=
    Module.length_eq_add_of_exact (LinearMap.range T).subtype (LinearMap.range T).mkQ
      (Submodule.subtype_injective _) (LinearMap.range T).mkQ_surjective
      (LinearMap.exact_subtype_mkQ (LinearMap.range T))
  have hrange_fin : Module.length O (LinearMap.range T) ≠ ⊤ := fun htop ↦ by
    rw [htop, add_top] at h1
    exact hfin h1
  rw [add_comm] at h2
  exact WithTop.add_right_cancel hrange_fin (h1.symm.trans h2)

/-! ### Section 2: Minus-Group-Ring Homomorphisms and Base-Change Tensor Collapse -/

section TensorCollapse

variable {G : Type} [CommGroup G]
variable {O : Type} [CommRing O]

/-- Build a ring homomorphism `minusGroupRing A G c →+* S` from a ring hom `f : A →+* S` and a
group hom `ψ : G →* S` satisfying `ψ c = -1`. -/
private def minusGroupRingLift {A S : Type*} [CommRing A] [CommRing S]
    (c : G) (f : A →+* S) (ψ : G →* S) (hψc : ψ c = -1) :
    minusGroupRing A G c →+* S :=
  Ideal.Quotient.lift _ (MonoidAlgebra.liftNCRingHom f ψ fun _ _ ↦ Commute.all _ _) fun x hx ↦ by
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [map_mul, map_add]
    change (MonoidAlgebra.liftNC (f : A →+ S) ψ (MonoidAlgebra.single 1 1) +
        MonoidAlgebra.liftNC (f : A →+ S) ψ (MonoidAlgebra.single c 1)) * _ = 0
    rw [MonoidAlgebra.liftNC_single, MonoidAlgebra.liftNC_single]
    change (f 1 * ψ 1 + f 1 * ψ c) * _ = 0
    rw [map_one, map_one, one_mul, one_mul, hψc, add_neg_cancel, zero_mul]

@[simp]
private lemma minusGroupRingLift_mk_single {A S : Type*} [CommRing A] [CommRing S]
    (c : G) (f : A →+* S) (ψ : G →* S) (hψc : ψ c = -1) (σ : G) (a : A) :
    minusGroupRingLift c f ψ hψc (minusGroupRingMk A G c (MonoidAlgebra.single σ a)) =
      f a * ψ σ := by
  change MonoidAlgebra.liftNC (f : A →+ S) ψ (MonoidAlgebra.single σ a) = f a * ψ σ
  exact MonoidAlgebra.liftNC_single (f : A →+ S) ψ σ a

/-- Ring homomorphism `ℤ[1/2] →+* S` when `2` is a unit in `S`. -/
private def locAwayTwoLift {S : Type*} [CommRing S] (h2 : IsUnit (2 : S)) :
    Localization.Away (2 : ℤ) →+* S :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom S) (by simpa using h2)

@[simp]
private lemma locAwayTwoLift_algebraMap {S : Type*} [CommRing S] (h2 : IsUnit (2 : S)) (z : ℤ) :
    locAwayTwoLift h2 (algebraMap ℤ (Localization.Away (2 : ℤ)) z) = (z : S) :=
  IsLocalization.Away.lift_eq (2 : ℤ) (g := Int.castRingHom S) _ z

/-- Multiplication by `x : O_G⁻` as an `O`-linear endomorphism of `O_G⁻ ⊗[ℤ[G]] V`. -/
private def mulLeftOnTensor (c : G)
    {V : Type*} [AddCommGroup V] [Module (MonoidAlgebra ℤ G) V]
    (x : minusGroupRing O G c) :
    (minusGroupRing O G c ⊗[MonoidAlgebra ℤ G] V) →ₗ[O]
      (minusGroupRing O G c ⊗[MonoidAlgebra ℤ G] V) where
  toFun t := x • t
  map_add' _ _ := smul_add x _ _
  map_smul' r t := by
    change x • (r • t) = r • (x • t)
    exact (smul_comm r x t).symm

/-- **Base-change tensor collapse**:
`S_b ⊗[R] (R ⊗[ℤ[G]] V) ≃ₗ[S_b] S_b ⊗[O] (N ⧸ range T)` where `N = O_G⁻ ⊗[ℤ[G]] V` and
`T = ([g] - a) · id`. -/
private def baseChangeTensorEquiv
    (c g : G) (hgen : ∀ σ : G, ∃ (ε : Bool) (k : ℕ), σ = (if ε then c else 1) * g ^ k)
    (m a : O) (h2 : IsUnit (2 : QuotSpan m))
    (ψ : G →* QuotSpan m) (hψc : ψ c = -1)
    (hψg : ψ g = Ideal.Quotient.mk (Ideal.span {m}) a)
    (V : Type*) [AddCommGroup V] [Module (MonoidAlgebra ℤ G) V] :
    let R := minusGroupRing (Localization.Away (2 : ℤ)) G c
    let O_G := minusGroupRing O G c
    let S_b := QuotSpan m
    let β : R →+* S_b := minusGroupRingLift c (locAwayTwoLift h2) ψ hψc
    letI : Algebra R S_b := β.toAlgebra
    let N := O_G ⊗[MonoidAlgebra ℤ G] V
    let T : N →ₗ[O] N :=
      mulLeftOnTensor c (minusGroupRingMk O G c (MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 a))
    let Q := N ⧸ LinearMap.range T
    (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) ≃ₗ[S_b] (S_b ⊗[O] Q) := by
  intro R O_G S_b β N T Q
  letI : Algebra R S_b := β.toAlgebra
  letI : SMulCommClass R O S_b := ⟨fun r o s ↦ by simp only [Algebra.smul_def]; ring⟩
  let πO : O →+* S_b := Ideal.Quotient.mk (Ideal.span {m})
  let α : O_G →+* S_b := minusGroupRingLift c πO ψ hψc
  have hα_comp : ∀ z : MonoidAlgebra ℤ G,
      α (algebraMap (MonoidAlgebra ℤ G) O_G z) = β (algebraMap (MonoidAlgebra ℤ G) R z) := fun z ↦ by
    induction z using MonoidAlgebra.induction_on with
    | of σ =>
      rw [MonoidAlgebra.of_apply, algebraMap_minusGroupRing_single, algebraMap_minusGroupRing_single]
      dsimp only [α, β]
      rw [minusGroupRingLift_mk_single, minusGroupRingLift_mk_single, Int.cast_one, Int.cast_one,
        map_one, map_one]
    | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul r f hf =>
      rw [← single_one_mul_eq_smul, map_mul, map_mul, map_mul, map_mul, hf,
        algebraMap_minusGroupRing_single, algebraMap_minusGroupRing_single]
      congr 1
      dsimp only [α, β, πO]
      rw [minusGroupRingLift_mk_single, minusGroupRingLift_mk_single, map_one, mul_one, mul_one,
        map_intCast, map_intCast]
  have hα_single : ∀ (σ : G) (r : O),
      α (minusGroupRingMk O G c (MonoidAlgebra.single σ r)) = πO r * ψ σ :=
    fun σ r ↦ minusGroupRingLift_mk_single c πO ψ hψc σ r
  -- Key identity in `S_b ⊗[O] Q`: `1 ⊗ₜ mk (x ⊗ₜ v) = α x ⊗ₜ mk (1 ⊗ₜ v)`
  have hQ_g : ∀ (t : N),
      Submodule.Quotient.mk (p := LinearMap.range T)
        (minusGroupRingMk O G c (MonoidAlgebra.single g 1) • t) =
      a • Submodule.Quotient.mk (p := LinearMap.range T) t := fun t ↦ by
    rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨t, ?_⟩
    change (minusGroupRingMk O G c (MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 a)) • t = _
    rw [map_sub]
    exact (sub_smul (R := O_G) _ _ t).trans (by rw [← algebraMap_base_minusGroupRing, algebraMap_smul])
  have hQ_gpow : ∀ (k : ℕ) (t : N),
      Submodule.Quotient.mk (p := LinearMap.range T)
        (minusGroupRingMk O G c (MonoidAlgebra.single (g ^ k) 1) • t) =
      (a ^ k) • Submodule.Quotient.mk (p := LinearMap.range T) t := fun k ↦ by
    induction k with
    | zero =>
      intro t
      rw [pow_zero, pow_zero, one_smul]
      change Submodule.Quotient.mk ((1 : O_G) • t) = _
      rw [one_smul]
    | succ k ih =>
      intro t
      have hmul : minusGroupRingMk O G c (MonoidAlgebra.single (g ^ (k + 1)) (1 : O)) =
          minusGroupRingMk O G c (MonoidAlgebra.single g 1) *
            minusGroupRingMk O G c (MonoidAlgebra.single (g ^ k) 1) := by
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, pow_succ']
      rw [hmul, mul_smul, hQ_g, ih, ← mul_smul, pow_succ']
  have hQ_c : ∀ (t : N),
      Submodule.Quotient.mk (p := LinearMap.range T)
        (minusGroupRingMk O G c (MonoidAlgebra.single c 1) • t) =
      -(Submodule.Quotient.mk (p := LinearMap.range T) t) := fun t ↦ by
    have hc_eq : minusGroupRingMk O G c (MonoidAlgebra.single c (1 : O)) = -1 := by
      have h0 : minusGroupRingMk O G c (MonoidAlgebra.single 1 1 + MonoidAlgebra.single c 1) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
      rw [map_add] at h0
      have h1 : minusGroupRingMk O G c (MonoidAlgebra.single 1 (1 : O)) = 1 := rfl
      rw [h1] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rw [hc_eq, neg_one_smul O_G t, Submodule.Quotient.mk_neg]
  have hSQ_single : ∀ (σ : G) (v : V),
      (1 : S_b) ⊗ₜ[O] Submodule.Quotient.mk (p := LinearMap.range T)
        (minusGroupRingMk O G c (MonoidAlgebra.single σ 1) ⊗ₜ[MonoidAlgebra ℤ G] v) =
      (ψ σ) ⊗ₜ[O] Submodule.Quotient.mk (p := LinearMap.range T)
        ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v) := fun σ v ↦ by
    obtain ⟨ε, k, rfl⟩ := hgen σ
    have hsplit : minusGroupRingMk O G c (MonoidAlgebra.single ((if ε then c else 1) * g ^ k) (1 : O)) =
        minusGroupRingMk O G c (MonoidAlgebra.single (if ε then c else 1) 1) *
          minusGroupRingMk O G c (MonoidAlgebra.single (g ^ k) 1) := by
      rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
    have hsmul_t : minusGroupRingMk O G c (MonoidAlgebra.single ((if ε then c else 1) * g ^ k) 1)
          ⊗ₜ[MonoidAlgebra ℤ G] v =
        minusGroupRingMk O G c (MonoidAlgebra.single (if ε then c else 1) 1) •
          (minusGroupRingMk O G c (MonoidAlgebra.single (g ^ k) 1) •
            ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v)) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
        ← hsplit]
    rw [hsmul_t]
    cases ε with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_pow, hψg]
      change (1 : S_b) ⊗ₜ[O] Submodule.Quotient.mk ((1 : O_G) • _) = _
      rw [one_smul, hQ_gpow, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change (πO (a ^ k)) ⊗ₜ[O] _ = _
      rw [map_pow]
    | true =>
      simp only [↓reduceIte, map_mul, hψc, map_pow, hψg, neg_one_mul]
      rw [hQ_c, hQ_gpow, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul,
        ← TensorProduct.neg_tmul, Algebra.smul_def, mul_one]
      change (-(πO (a ^ k))) ⊗ₜ[O] _ = _
      rw [map_pow]
  have hSQ_elem : ∀ (x : O_G) (v : V),
      (1 : S_b) ⊗ₜ[O] Submodule.Quotient.mk (p := LinearMap.range T)
        (x ⊗ₜ[MonoidAlgebra ℤ G] v) =
      (α x) ⊗ₜ[O] Submodule.Quotient.mk (p := LinearMap.range T)
        ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v) := fun x v ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MonoidAlgebra.induction_on with
    | of σ =>
      rw [MonoidAlgebra.of_apply, hα_single, map_one, one_mul]
      exact hSQ_single σ v
    | add f₁ f₂ h₁ h₂ =>
      rw [map_add, TensorProduct.add_tmul, Submodule.Quotient.mk_add, TensorProduct.tmul_add,
        h₁, h₂, map_add, TensorProduct.add_tmul]
    | smul r f hf =>
      have hmul : minusGroupRingMk O G c (r • f) = r • minusGroupRingMk O G c f := by
        rw [← single_one_mul_eq_smul, map_mul, smul_minusGroupRing_eq_mul]
      rw [hmul, ← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul, TensorProduct.tmul_smul,
        hf, TensorProduct.smul_tmul', Algebra.smul_def (R := O)]
      congr 1
      rw [smul_minusGroupRing_eq_mul, map_mul, hα_single, map_one, mul_one]
      rfl
  -- Forward map `F : S_b ⊗[R] (R ⊗[ℤ[G]] V) →ₗ[S_b] S_b ⊗[O] Q`
  letI : Module (MonoidAlgebra ℤ G) (S_b ⊗[O] Q) :=
    Module.compHom _ (β.comp (algebraMap (MonoidAlgebra ℤ G) R))
  let F_RV_b : R →ₗ[MonoidAlgebra ℤ G] V →ₗ[MonoidAlgebra ℤ G] (S_b ⊗[O] Q) :=
    { toFun := fun r ↦
        { toFun := fun v ↦
            (β r) ⊗ₜ[O] Submodule.Quotient.mk (p := LinearMap.range T)
              ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v)
          map_add' := fun v₁ v₂ ↦ by
            rw [TensorProduct.tmul_add, Submodule.Quotient.mk_add, TensorProduct.tmul_add]
          map_smul' := fun z v ↦ by
            change (β r) ⊗ₜ[O] Submodule.Quotient.mk ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] (z • v)) =
              (β (algebraMap (MonoidAlgebra ℤ G) R z)) •
                ((β r) ⊗ₜ[O] Submodule.Quotient.mk ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v))
            have hz : (1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] (z • v) =
                (algebraMap (MonoidAlgebra ℤ G) O_G z) ⊗ₜ[MonoidAlgebra ℤ G] v := by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
            rw [hz, show (β r) ⊗ₜ[O] Submodule.Quotient.mk
                (algebraMap (MonoidAlgebra ℤ G) O_G z ⊗ₜ[MonoidAlgebra ℤ G] v) =
                (β r) • ((1 : S_b) ⊗ₜ[O] Submodule.Quotient.mk
                  (algebraMap (MonoidAlgebra ℤ G) O_G z ⊗ₜ[MonoidAlgebra ℤ G] v)) by
                  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
            rw [hSQ_elem, hα_comp, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
              smul_eq_mul, smul_eq_mul, mul_comm] }
      map_add' := fun r₁ r₂ ↦ by
        ext v; simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun z r ↦ by
        ext v
        change (β (algebraMap (MonoidAlgebra ℤ G) R z * r)) ⊗ₜ[O] _ =
          (β (algebraMap (MonoidAlgebra ℤ G) R z)) • ((β r) ⊗ₜ[O] _)
        rw [map_mul, TensorProduct.smul_tmul', smul_eq_mul] }
  let F_RV_add : (R ⊗[MonoidAlgebra ℤ G] V) →ₗ[MonoidAlgebra ℤ G] (S_b ⊗[O] Q) :=
    TensorProduct.lift F_RV_b
  let F_RV : (R ⊗[MonoidAlgebra ℤ G] V) →ₗ[R] (S_b ⊗[O] Q) :=
    { toFun := F_RV_add
      map_add' := F_RV_add.map_add
      map_smul' := fun r' t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r v =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change (β (r' * r)) ⊗ₜ[O] _ = r' • ((β r) ⊗ₜ[O] _)
          rw [map_mul, TensorProduct.smul_tmul', Algebra.smul_def]
          rfl
        | add t₁ t₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let F_b : S_b →ₗ[R] (R ⊗[MonoidAlgebra ℤ G] V) →ₗ[R] (S_b ⊗[O] Q) :=
    { toFun := fun s ↦
        { toFun := fun t ↦ s • F_RV t
          map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun r t ↦ by
            rw [map_smul]
            change s • (r • F_RV t) = r • (s • F_RV t)
            rw [← algebraMap_smul S_b r, ← algebraMap_smul S_b r, smul_smul, smul_smul, mul_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_smul]
      map_smul' := fun r s ↦ by
        ext t
        change (r • s) • F_RV t = r • (s • F_RV t)
        rw [smul_assoc] }
  let F_R : (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) →ₗ[R] (S_b ⊗[O] Q) :=
    TensorProduct.lift F_b
  let F : (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) →ₗ[S_b] (S_b ⊗[O] Q) :=
    { toFun := F_R
      map_add' := F_R.map_add
      map_smul' := fun s' u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul s t =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change (s' * s) • F_RV t = s' • (s • F_RV t)
          rw [mul_smul]
        | add u₁ u₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  -- Backward map `B : S_b ⊗[O] Q →ₗ[S_b] S_b ⊗[R] (R ⊗[ℤ[G]] V)`
  letI : Module (MonoidAlgebra ℤ G) (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) :=
    Module.compHom _ (β.comp (algebraMap (MonoidAlgebra ℤ G) R))
  let B_N_b : O_G →ₗ[MonoidAlgebra ℤ G] V →ₗ[MonoidAlgebra ℤ G]
      (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) :=
    { toFun := fun x ↦
        { toFun := fun v ↦ (α x) ⊗ₜ[R] ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v)
          map_add' := fun v₁ v₂ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
          map_smul' := fun z v ↦ by
            change (α x) ⊗ₜ[R] ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] (z • v)) =
              (β (algebraMap (MonoidAlgebra ℤ G) R z)) •
                ((α x) ⊗ₜ[R] ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v))
            have hz : (1 : R) ⊗ₜ[MonoidAlgebra ℤ G] (z • v) =
                (algebraMap (MonoidAlgebra ℤ G) R z) • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
                Algebra.smul_def, mul_one]
            rw [hz]
            exact TensorProduct.tmul_smul (R := R) (algebraMap (MonoidAlgebra ℤ G) R z) (α x)
              ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v) }
      map_add' := fun _ _ ↦ by ext; simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun z x ↦ by
        ext v
        change (α (algebraMap (MonoidAlgebra ℤ G) O_G z * x)) ⊗ₜ[R] _ =
          (β (algebraMap (MonoidAlgebra ℤ G) R z)) • ((α x) ⊗ₜ[R] _)
        rw [map_mul, hα_comp, TensorProduct.smul_tmul', smul_eq_mul] }
  let B_N_add := TensorProduct.lift B_N_b
  let B_N : N →ₗ[O] (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) :=
    { toFun := B_N_add
      map_add' := B_N_add.map_add
      map_smul' := fun r t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul x v =>
          rw [TensorProduct.smul_tmul', smul_minusGroupRing_eq_mul]
          change (α (minusGroupRingMk O G c (MonoidAlgebra.single 1 r) * x)) ⊗ₜ[R] _ =
            (πO r) • ((α x) ⊗ₜ[R] _)
          rw [map_mul, hα_single, map_one, mul_one, TensorProduct.smul_tmul', smul_eq_mul]
        | add t₁ t₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  have hB_ker : LinearMap.range T ≤ LinearMap.ker B_N := by
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    induction t using TensorProduct.inductionOn with
    | tmul x v =>
      change B_N ((minusGroupRingMk O G c (MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 a)) •
        (x ⊗ₜ[MonoidAlgebra ℤ G] v)) = 0
      rw [map_sub, TensorProduct.smul_tmul', smul_eq_mul, sub_mul, TensorProduct.sub_tmul, map_sub]
      change (α (minusGroupRingMk O G c (MonoidAlgebra.single g 1) * x)) ⊗ₜ[R] _ -
        (α (minusGroupRingMk O G c (MonoidAlgebra.single 1 a) * x)) ⊗ₜ[R] _ = 0
      rw [map_mul, map_mul, hα_single, hα_single, map_one, map_one, one_mul, mul_one, hψg,
        sub_self]
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  let B_Q : Q →ₗ[O] (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) :=
    Submodule.liftQ (LinearMap.range T) B_N hB_ker
  let B_b : S_b →ₗ[O] Q →ₗ[O] (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) :=
    { toFun := fun s ↦
        { toFun := fun q ↦ s • B_Q q
          map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun r q ↦ by
            rw [map_smul]
            change s • ((πO r) • B_Q q) = (πO r) • (s • B_Q q)
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_smul]
      map_smul' := fun r s ↦ LinearMap.ext fun q ↦ by
        change (πO r * s) • B_Q q = (πO r) • (s • B_Q q)
        rw [mul_smul] }
  let B_O := TensorProduct.lift B_b
  let B : (S_b ⊗[O] Q) →ₗ[S_b] (S_b ⊗[R] (R ⊗[MonoidAlgebra ℤ G] V)) :=
    { toFun := B_O
      map_add' := B_O.map_add
      map_smul' := fun s' u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul s q =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change (s' * s) • B_Q q = s' • (s • B_Q q)
          rw [mul_smul]
        | add u₁ u₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  refine LinearEquiv.ofLinearMap F B ?_ ?_
  · refine LinearMap.ext fun u ↦ ?_
    induction u using TensorProduct.inductionOn with
    | tmul s q =>
      refine Submodule.Quotient.induction_on _ q fun t ↦ ?_
      induction t using TensorProduct.inductionOn with
      | tmul x v =>
        change F (s • ((α x) ⊗ₜ[R] ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v))) =
          s ⊗ₜ[O] Submodule.Quotient.mk (x ⊗ₜ[MonoidAlgebra ℤ G] v)
        rw [map_smul]
        change s • ((α x) • ((β 1) ⊗ₜ[O] Submodule.Quotient.mk ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v))) = _
        rw [map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hSQ_elem x v,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add t₁ t₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.Quotient.mk_add,
          TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    | add u₁ u₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
  · refine LinearMap.ext fun u ↦ ?_
    induction u using TensorProduct.inductionOn with
    | tmul s t =>
      induction t using TensorProduct.inductionOn with
      | tmul r v =>
        change B (s • ((β r) ⊗ₜ[O] Submodule.Quotient.mk ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v))) =
          s ⊗ₜ[R] (r ⊗ₜ[MonoidAlgebra ℤ G] v)
        rw [map_smul]
        change s • ((β r) • ((α 1) ⊗ₜ[R] ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v))) = _
        rw [map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul',
          smul_eq_mul, mul_comm s (β r)]
        change (algebraMap R S_b r * s) ⊗ₜ[R] ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v) = _
        have h1 : (algebraMap R S_b r * s) ⊗ₜ[R] ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v) =
            s ⊗ₜ[R] (r • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v)) := by
          have h := TensorProduct.smul_tmul (R := R) r s ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v)
          rw [Algebra.smul_def] at h
          exact h
        rw [h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add t₁ t₂ h₁ h₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.tmul_add, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂]
    | add u₁ u₂ h₁ h₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]

end TensorCollapse

/-! ### Section 3: Unramified Artin Descent `shaOdd → Hom(Cl^q(H), O / ℓ^ν)` -/

/-- Action of `MonoidAlgebra.single σ 1` on `tauCetiRayDualModule F H q`. -/
private lemma rayDualModule_single_one_smul {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F))
    (v : tauCetiRayDualModule F H q) (σ : H ≃ₐ[F] H)
    (y : Additive (RayClassGroup (smoothingModulus F H q))) :
    (tauCetiRayDualRep F H q).asModuleEquiv ((MonoidAlgebra.single σ (1 : ℤ)) • v) y =
      (tauCetiRayDualRep F H q).asModuleEquiv v
        (Additive.ofMul (rayClassAut q σ⁻¹ (Additive.toMul y))) := by
  rw [Representation.asModuleEquiv_map_smul]
  change ((tauCetiRayDualRep F H q).asAlgebraHom (MonoidAlgebra.single σ (1 : ℤ))
    ((tauCetiRayDualRep F H q).asModuleEquiv v)) y = _
  simp [Representation.asAlgebraHom_single, tauCetiRayDualRep]

/-- Action of `MonoidAlgebra.single 1 n` on `tauCetiRayDualModule F H q` is `n • v`. -/
private lemma rayDualModule_single_int_smul {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] (q : HeightOneSpectrum (𝓞 F))
    (v : tauCetiRayDualModule F H q) (n : ℤ) :
    (MonoidAlgebra.single (1 : H ≃ₐ[F] H) n) • v = n • v := by
  apply (tauCetiRayDualRep F H q).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, map_zsmul]
  apply AddMonoidHom.ext; intro y
  change ((tauCetiRayDualRep F H q).asAlgebraHom (MonoidAlgebra.single 1 n)
    ((tauCetiRayDualRep F H q).asModuleEquiv v)) y = _
  rw [Representation.asAlgebraHom_single, map_one, LinearMap.smul_apply]
  rfl

/-- **Step 3–5 helper**: Given the uniform unramified descent layer `b` and a smoothing prime `q`,
produce an `O`-linear injection `φ : shaOdd ℓ E O e ν → Hom(Additive (Cl^q(H)), O/ℓ^ν)` that is
odd under `cmConjAut` and transforms by `a_O = κ(g₀)^e` under `g_H⁻¹`. -/
private lemma exists_rayClassHom_of_shaOdd
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2)
    (E : Type) [Field E] [CMFieldWithRoot5040 E]
    (O : Type) [CommRing O] [PadicIntegerRing O ℓ]
    {e ν b : ℕ} (he : 1 ≤ e) (g₀ : Gal(New.Ω/E))
    (q : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hdesc : ∀ z : shaOdd ℓ E O e ν,
      let f : Gal(New.Ω/layerField ℓ E b) → QuotSpan ((ℓ : O) ^ ν) :=
        fun x ↦ z.1 (layerGalRestrict ℓ b x) ()
      IsLocallyConstant f ∧
      (∀ x y, f (x * y) = f x + f y) ∧
      (∀ (w : FinPlace (layerField ℓ E b)) (A : ClosurePlace),
        IsPlaceOver A w → ∀ x ∈ inertiaGroup Gal(New.Ω/layerField ℓ E b) A, f x = 0) ∧
      (∀ (g : Gal(New.Ω/E)) (x : Gal(New.Ω/layerField ℓ E b)),
        f (conjInLayer ℓ b g x) = (cyclotomicInv ℓ E O g ^ e) • f x) ∧
      (∀ x : Gal(New.Ω/layerField ℓ E b), f (conjGalLayer ℓ b x) = -(f x))) :
    let F := maximalRealSubfield E
    let H := layerField ℓ E b
    let A_q := Additive (RayClassGroup (smoothingModulus F H q))
    let g_H : H ≃ₐ[F] H := layerRestrictE ℓ b g₀
    let c_H : H ≃ₐ[F] H := cmConjAut F H
    let a_O : O := algebraMap ℤ_[ℓ] O ((New.cyclotomicChar New.Ω ℓ g₀).val ^ e)
    ∃ φ : shaOdd ℓ E O e ν → (A_q →+ QuotSpan ((ℓ : O) ^ ν)),
      (∀ z₁ z₂ y, φ (z₁ + z₂) y = φ z₁ y + φ z₂ y) ∧
      (∀ (r : O) z y, φ (r • z) y = r • φ z y) ∧
      (∀ z y, φ z (Additive.ofMul (rayClassAut q c_H (Additive.toMul y))) = -(φ z y)) ∧
      (∀ z y, φ z (Additive.ofMul (rayClassAut q g_H⁻¹ (Additive.toMul y))) = a_O • φ z y) ∧
      (∀ z, (∀ y, φ z y = 0) → z = 0) := by
  classical
  let F := maximalRealSubfield E
  let H := layerField ℓ E b
  have : Finite (shaOdd ℓ E O e ν) := finite_shaOdd ℓ E O e ν
  let f_z : shaOdd ℓ E O e ν → Gal(New.Ω/H) → QuotSpan ((ℓ : O) ^ ν) :=
    fun z x ↦ z.1 (layerGalRestrict ℓ b x) ()
  have hlc_z : ∀ z, IsLocallyConstant (f_z z) := fun z ↦ (hdesc z).1
  have hmul_z : ∀ z x y, f_z z (x * y) = f_z z x + f_z z y := fun z x y ↦ (hdesc z).2.1 x y
  have hunr_z : ∀ z (w : FinPlace H) (A : ClosurePlace),
      IsPlaceOver A w → ∀ x ∈ inertiaGroup Gal(New.Ω/H) A, f_z z x = 0 :=
    fun z w A hA x hx ↦ (hdesc z).2.2.1 w A hA x hx
  have hconj_z : ∀ z (g : Gal(New.Ω/E)) (x : Gal(New.Ω/H)),
      f_z z (conjInLayer ℓ b g x) = (cyclotomicInv ℓ E O g ^ e) • f_z z x :=
    fun z g x ↦ (hdesc z).2.2.2.1 g x
  have hodd_z : ∀ z (x : Gal(New.Ω/H)), f_z z (conjGalLayer ℓ b x) = -(f_z z x) :=
    fun z x ↦ (hdesc z).2.2.2.2 x
  have hf_zero : ∀ z, f_z z 1 = 0 := fun z ↦ by
    have h1 := hmul_z z 1 1; rw [mul_one] at h1; exact left_eq_add.mp h1
  have hf_inv : ∀ z x, f_z z x⁻¹ = -(f_z z x) := fun z x ↦ by
    have h1 := hmul_z z x x⁻¹; rw [mul_inv_cancel, hf_zero z] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  let U : Subgroup Gal(New.Ω/H) :=
    { carrier := {x | ∀ z, f_z z x = 0}
      one_mem' := fun z ↦ hf_zero z
      mul_mem' := fun {x y} hx hy z ↦ by rw [hmul_z z x y, hx z, hy z, add_zero]
      inv_mem' := fun {x} hx z ↦ by rw [hf_inv z x, hx z, neg_zero] }
  have hU_normal : U.Normal := ⟨fun x hx y z ↦ by
    rw [hmul_z z (y * x) y⁻¹, hmul_z z y x, hx z, add_zero, hf_inv z y, add_neg_cancel]⟩
  have : Fact U.IsOpen := ⟨by
    have hEq : (U : Set Gal(New.Ω/H)) = ⋂ z : shaOdd ℓ E O e ν, {x | f_z z x = 0} := by
      ext x; simp [U]
    change IsOpen (U : Set Gal(New.Ω/H))
    rw [hEq]
    exact isOpen_iInter_of_finite fun z ↦ (hlc_z z).isOpen_fiber 0⟩
  let L : IntermediateField H New.Ω := New.fixedFieldOf U
  have hsmul_L : ∀ (g : Gal(New.Ω/H)) {y : New.Ω}, y ∈ L → g y ∈ L := fun g y hy ⟨u, hu⟩ ↦ by
    change u (g y) = g y
    have h := hy ⟨g⁻¹ * u * g, hU_normal.conj_mem' u hu g⟩
    change g⁻¹ (u (g y)) = y at h
    have h' : g (g.symm (u (g y))) = g y := congrArg g h
    rwa [g.apply_symm_apply] at h'
  have hL_gal : IsGalois H L :=
    { to_normal := IntermediateField.normal_iff_forall_map_le'.mpr
        ((New.toAlgAut_surjective Gal(New.Ω/H)).forall.mpr fun g ↦
          Set.image_subset_iff.mpr fun _ hx ↦ hsmul_L g hx) }
  have : IsAbelianGalois H L := by
    refine { toIsGalois := hL_gal, is_comm := ⟨fun τ₁ τ₂ ↦ ?_⟩ }
    let x₁ : Gal(New.Ω/H) := τ₁.liftNormal New.Ω
    let x₂ : Gal(New.Ω/H) := τ₂.liftNormal New.Ω
    ext y
    have hcomm2 : x₂⁻¹ * x₁⁻¹ * x₂ * x₁ ∈ U := fun z ↦ by
      rw [hmul_z, hmul_z, hmul_z, hf_inv, hf_inv]; abel
    have hfix2 : (x₂⁻¹ * x₁⁻¹ * x₂ * x₁) (y : New.Ω) = (y : New.Ω) := y.2 ⟨_, hcomm2⟩
    have hmul : (x₁ * x₂) (y : New.Ω) = (x₂ * x₁) (y : New.Ω) := by
      have h2 := congrArg (x₁ * x₂) hfix2
      have hgrp2 : x₁ * x₂ * (x₂⁻¹ * x₁⁻¹ * x₂ * x₁) = x₂ * x₁ := by group
      change (x₁ * x₂ * (x₂⁻¹ * x₁⁻¹ * x₂ * x₁)) (y : New.Ω) = (x₁ * x₂) (y : New.Ω) at h2
      rw [hgrp2] at h2
      exact h2.symm
    change ((τ₁ * τ₂) y : New.Ω) = ((τ₂ * τ₁) y : New.Ω)
    have hx₁ : ∀ u : L, x₁ (u : New.Ω) = (τ₁ u : New.Ω) := fun u ↦
      AlgEquiv.liftNormal_commutes τ₁ New.Ω u
    have hx₂ : ∀ u : L, x₂ (u : New.Ω) = (τ₂ u : New.Ω) := fun u ↦
      AlgEquiv.liftNormal_commutes τ₂ New.Ω u
    simpa only [AlgEquiv.mul_apply, hx₁, hx₂] using hmul
  have hunram_L : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 H) w.asIdeal := by
    intro w
    let w' : New.FinPlace L := w
    let A : New.ClosurePlace := New.placeOver w'
    have hAw : New.IsPlaceOver A w' := FinPlace.isPlaceOver_placeOver w'
    let v : New.FinPlace H := FinPlace.below H w'
    have hAv : New.IsPlaceOver A v := hAw.isPlaceOver_below (K := H)
    have hiner_le : inertiaGroup Gal(New.Ω/H) A ≤ U := fun x hx z ↦ hunr_z z v A hAv x hx
    exact Ideal.ramificationIdx_eq_one_iff.mp ((hAv.ramification_in_tower U hAw).2.1 hiner_le)
  let 𝔪_q := smoothingModulus F H q
  have hadm : IsAdmissibleModulus H L 𝔪_q := isAdmissibleModulus_smoothingModulus q hunram_L
  let g_H : H ≃ₐ[F] H := layerRestrictE ℓ b g₀
  let c_H : H ≃ₐ[F] H := cmConjAut F H
  have hU_conj_g : ∀ x ∈ U, conjInLayer ℓ b g₀ x ∈ U := fun x hx z ↦ by
    rw [hconj_z z g₀ x, hx z, smul_zero]
  have hU_conj_g_inv : ∀ x ∈ U, conjInLayer ℓ b g₀⁻¹ x ∈ U := fun x hx z ↦ by
    rw [hconj_z z g₀⁻¹ x, hx z, smul_zero]
  have hU_conj_c : ∀ x ∈ U, conjGalLayer ℓ b x ∈ U := fun x hx z ↦ by
    rw [hodd_z z x, hx z, neg_zero]
  have hg₀_mem_L : ∀ y : New.Ω, y ∈ L → g₀ y ∈ L := fun y hy ⟨x, hx⟩ ↦ by
    change x (g₀ y) = g₀ y
    have hrel : layerGalRestrict ℓ b x * g₀ = g₀ * layerGalRestrict ℓ b (conjInLayer ℓ b g₀⁻¹ x) := by
      rw [layerGalRestrict_conjInLayer]; group
    have hact : x (g₀ y) = g₀ ((conjInLayer ℓ b g₀⁻¹ x) y) := by
      change (layerGalRestrict ℓ b x * g₀) y = (g₀ * layerGalRestrict ℓ b (conjInLayer ℓ b g₀⁻¹ x)) y
      rw [hrel]
    have hfix : (conjInLayer ℓ b g₀⁻¹ x) y = y := hy ⟨_, hU_conj_g_inv x hx⟩
    rw [hact, hfix]
  have hg₀_inv_mem_L : ∀ y : New.Ω, y ∈ L → g₀⁻¹ y ∈ L := fun y hy ⟨x, hx⟩ ↦ by
    change x (g₀⁻¹ y) = g₀⁻¹ y
    have hrel : layerGalRestrict ℓ b x * g₀⁻¹ = g₀⁻¹ * layerGalRestrict ℓ b (conjInLayer ℓ b g₀ x) := by
      rw [layerGalRestrict_conjInLayer]; group
    have hact : x (g₀⁻¹ y) = g₀⁻¹ ((conjInLayer ℓ b g₀ x) y) := by
      change (layerGalRestrict ℓ b x * g₀⁻¹) y = (g₀⁻¹ * layerGalRestrict ℓ b (conjInLayer ℓ b g₀ x)) y
      rw [hrel]
    have hfix : (conjInLayer ℓ b g₀ x) y = y := hy ⟨_, hU_conj_g x hx⟩
    rw [hact, hfix]
  have hcm_mem_L : ∀ y : New.Ω, y ∈ L → cmConj y ∈ L := fun y hy ⟨x, hx⟩ ↦ by
    change x (cmConj y) = cmConj y
    have hact : x (cmConj y) = cmConj ((conjGalLayer ℓ b x) y) := by
      change (layerGalRestrict ℓ b x) (cmConj y) =
        cmConj ((layerGalRestrict ℓ b (conjGalLayer ℓ b x)) y)
      rw [layerGalRestrict_conjGalLayer]; simp [conjGal, cmConj_cmConj]
    have hfix : (conjGalLayer ℓ b x) y = y := hy ⟨_, hU_conj_c x hx⟩
    rw [hact, hfix]
  let g_L : L ≃ₐ[F] L :=
    { toFun := fun y ↦ ⟨g₀ y.1, hg₀_mem_L y.1 y.2⟩
      invFun := fun y ↦ ⟨g₀⁻¹ y.1, hg₀_inv_mem_L y.1 y.2⟩
      left_inv := fun y ↦ Subtype.ext (g₀.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (g₀.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul g₀ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add g₀ _ _)
      commutes' := fun a ↦ Subtype.ext (g₀.commutes (a : E)) }
  let c_L : L ≃ₐ[F] L :=
    { toFun := fun y ↦ ⟨cmConj y.1, hcm_mem_L y.1 y.2⟩
      invFun := fun y ↦ ⟨cmConj y.1, hcm_mem_L y.1 y.2⟩
      left_inv := fun y ↦ Subtype.ext (cmConj_cmConj y.1)
      right_inv := fun y ↦ Subtype.ext (cmConj_cmConj y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul cmConj _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add cmConj _ _)
      commutes' := fun a ↦ Subtype.ext (by
        change cmConj (algebraMap E New.Ω (algebraMap F E a)) =
          algebraMap E New.Ω (algebraMap F E a)
        rw [cmConj_algebraMap (E := E), star_algebraMap_maximalReal a]) }
  have hres_g : ∀ a : H, g_L (algebraMap H L a) = algebraMap H L (g_H a) := fun _ ↦ Subtype.ext rfl
  have hres_c : ∀ a : H, c_L (algebraMap H L a) = algebraMap H L (c_H a) := fun a ↦
    Subtype.ext (cmConj_algebraMap (E := H) a)
  have hf_eq_of_res_eq : ∀ (z : shaOdd ℓ E O e ν) (x₁ x₂ : Gal(New.Ω/H)),
      (∀ y : L, x₁ (y : New.Ω) = x₂ (y : New.Ω)) → f_z z x₁ = f_z z x₂ := by
    intro z x₁ x₂ heq
    have hdiff : x₁⁻¹ * x₂ ∈ U := by
      rw [← New.fixingSubgroup_fixedFieldOf (Γ := Gal(New.Ω/H)) (H := U),
        _root_.mem_fixingSubgroup_iff]
      intro a ha
      change x₁⁻¹ (x₂ a) = a
      rw [← heq ⟨a, ha⟩]
      exact x₁.symm_apply_apply a
    have h0 := hmul_z z x₁⁻¹ x₂
    rw [hdiff z, hf_inv z x₁] at h0
    exact neg_add_eq_zero.mp h0.symm
  let fL : shaOdd ℓ E O e ν → (L ≃ₐ[H] L) → QuotSpan ((ℓ : O) ^ ν) :=
    fun z τ ↦ f_z z (τ.liftNormal New.Ω)
  have hfL_mul : ∀ (z : shaOdd ℓ E O e ν) (τ₁ τ₂ : L ≃ₐ[H] L),
      fL z (τ₁ * τ₂) = fL z τ₁ + fL z τ₂ := fun z τ₁ τ₂ ↦ by
    rw [← hmul_z z]
    refine hf_eq_of_res_eq z _ _ fun y ↦ ?_
    have h12 := AlgEquiv.liftNormal_commutes (τ₁ * τ₂) New.Ω y
    have h1 := AlgEquiv.liftNormal_commutes τ₁ New.Ω (τ₂ y)
    have h2 := AlgEquiv.liftNormal_commutes τ₂ New.Ω y
    change ((τ₁ * τ₂).liftNormal New.Ω) (algebraMap L New.Ω y) =
      (τ₁.liftNormal New.Ω) ((τ₂.liftNormal New.Ω) (algebraMap L New.Ω y))
    rw [h12, h2, h1]; rfl
  have hfL_conj_g : ∀ (z : shaOdd ℓ E O e ν) (τ : L ≃ₐ[H] L),
      fL z (conjAutOverMid g_H g_L hres_g τ) = (cyclotomicInv ℓ E O g₀ ^ e) • fL z τ := fun z τ ↦ by
    rw [← hconj_z z g₀ (τ.liftNormal New.Ω)]
    refine hf_eq_of_res_eq z _ _ fun y ↦ ?_
    have h1 := AlgEquiv.liftNormal_commutes (conjAutOverMid g_H g_L hres_g τ) New.Ω y
    have h2 := AlgEquiv.liftNormal_commutes τ New.Ω (g_L⁻¹ y)
    change ((conjAutOverMid g_H g_L hres_g τ).liftNormal New.Ω) (algebraMap L New.Ω y) =
      (layerGalRestrict ℓ b (conjInLayer ℓ b g₀ (τ.liftNormal New.Ω))) (y : New.Ω)
    rw [h1, layerGalRestrict_conjInLayer]
    change g₀ ((τ (g_L⁻¹ y) : L) : New.Ω) =
      g₀ ((τ.liftNormal New.Ω) (algebraMap L New.Ω (g_L⁻¹ y)))
    rw [h2]; rfl
  have hfL_conj_c : ∀ (z : shaOdd ℓ E O e ν) (τ : L ≃ₐ[H] L),
      fL z (conjAutOverMid c_H c_L hres_c τ) = -(fL z τ) := fun z τ ↦ by
    rw [← hodd_z z (τ.liftNormal New.Ω)]
    refine hf_eq_of_res_eq z _ _ fun y ↦ ?_
    have h1 := AlgEquiv.liftNormal_commutes (conjAutOverMid c_H c_L hres_c τ) New.Ω y
    have h2 := AlgEquiv.liftNormal_commutes τ New.Ω (c_L⁻¹ y)
    change ((conjAutOverMid c_H c_L hres_c τ).liftNormal New.Ω) (algebraMap L New.Ω y) =
      (layerGalRestrict ℓ b (conjGalLayer ℓ b (τ.liftNormal New.Ω))) (y : New.Ω)
    rw [h1, layerGalRestrict_conjGalLayer]
    change cmConj ((τ (c_L⁻¹ y) : L) : New.Ω) =
      cmConj ((τ.liftNormal New.Ω) (algebraMap L New.Ω (c_L⁻¹ y)))
    rw [h2]; rfl
  let A_q := Additive (RayClassGroup 𝔪_q)
  let φ : shaOdd ℓ E O e ν → (A_q →+ QuotSpan ((ℓ : O) ^ ν)) := fun z ↦
    { toFun := fun y ↦ fL z (rayClassArtinMap 𝔪_q hadm (Additive.toMul y))
      map_zero' := by
        change fL z (rayClassArtinMap 𝔪_q hadm 1) = 0
        rw [map_one]
        refine (hf_eq_of_res_eq z _ 1 fun y ↦ ?_).trans (hf_zero z)
        exact AlgEquiv.liftNormal_commutes (1 : L ≃ₐ[H] L) New.Ω y
      map_add' := fun y₁ y₂ ↦ by
        change fL z (rayClassArtinMap 𝔪_q hadm (Additive.toMul y₁ * Additive.toMul y₂)) = _
        rw [map_mul, hfL_mul] }
  let a_O : O := algebraMap ℤ_[ℓ] O ((New.cyclotomicChar New.Ω ℓ g₀).val ^ e)
  have ha_inv : a_O * (cyclotomicInv ℓ E O g₀ ^ e) = 1 := by
    let uO : Oˣ := Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (New.cyclotomicChar New.Ω ℓ g₀)
    have h1 : a_O = (uO : O) ^ e := by
      dsimp only [a_O, uO]; rw [map_pow]; rfl
    have h2 : cyclotomicInv ℓ E O g₀ ^ e = ((uO⁻¹ : Oˣ) : O) ^ e := rfl
    rw [h1, h2, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  refine ⟨φ, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun z y ↦ ?_, fun z y ↦ ?_, fun z h0 ↦ ?_⟩
  · change fL z (rayClassArtinMap 𝔪_q hadm (rayClassAut q c_H (Additive.toMul y))) = _
    rw [rayClassArtinMap_rayClassAut q hadm c_H c_L hres_c, hfL_conj_c]; rfl
  · have hstep : φ z y = (cyclotomicInv ℓ E O g₀ ^ e) •
        φ z (Additive.ofMul (rayClassAut q g_H⁻¹ (Additive.toMul y))) := by
      have h1 : Additive.toMul y =
          rayClassAut q g_H (rayClassAut q g_H⁻¹ (Additive.toMul y)) := by
        rw [← MonoidHom.comp_apply, ← rayClassAut_mul, mul_inv_cancel, rayClassAut_one,
          MonoidHom.id_apply]
      conv_lhs =>
        change fL z (rayClassArtinMap 𝔪_q hadm (Additive.toMul y))
        rw [h1, rayClassArtinMap_rayClassAut q hadm g_H g_L hres_g, hfL_conj_g]
      rfl
    rw [hstep, ← mul_smul, ha_inv, one_smul]
  · apply Subtype.ext
    change z.1 = 0
    refine eq_zero_of_layer_eq_zero_of_odd ℓ hℓ_odd (b := b) he z.2 fun x ↦ ?_
    let τ : L ≃ₐ[H] L :=
      { toFun := fun u ↦ ⟨x u.1, hsmul_L x u.2⟩
        invFun := fun u ↦ ⟨x⁻¹ u.1, hsmul_L x⁻¹ u.2⟩
        left_inv := fun u ↦ Subtype.ext (x.symm_apply_apply u.1)
        right_inv := fun u ↦ Subtype.ext (x.apply_symm_apply u.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul x _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add x _ _)
        commutes' := fun a ↦ Subtype.ext (x.commutes a) }
    obtain ⟨c_ray, hc_ray⟩ := rayClassArtinMap_surjective hadm τ
    have hfx : f_z z x = fL z τ := hf_eq_of_res_eq z x (τ.liftNormal New.Ω) fun u ↦
      (AlgEquiv.liftNormal_commutes τ New.Ω u).symm
    rw [show z.1 (layerGalRestrict ℓ b x) () = f_z z x from rfl, hfx, ← hc_ray]
    exact h0 (Additive.ofMul c_ray)

/-! ### Section 4: Balanced Pairing on `O_G⁻ ⊗[ℤ[G]] V` and Injectivity into `ker T` -/

/-- **Balanced pairing on `N = O_G⁻ ⊗[ℤ[G]] V`**: for each `y ∈ Cl^q(H)` and `ℤ_[ℓ]`-basis
coordinate `k`, constructs an additive homomorphism `L_{y,k} : N →+ AddCircle (1 : ℚ)` evaluating
`[x] ⊗ₜ v ↦ ∑ σ, (toZModPow M (coord k (x.coeff σ))).val • proj_ℓ (v(σ⁻¹ y) - v(c σ⁻¹ y))`. -/
private lemma exists_balanced_pairing
    (ℓ : ℕ) [Fact ℓ.Prime]
    {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (q : HeightOneSpectrum (𝓞 F))
    (O : Type) [CommRing O] [PadicIntegerRing O ℓ]
    {ι : Type*} (bO : Module.Basis ι ℤ_[ℓ] O)
    (M : ℕ) [NeZero (ℓ ^ M)] (proj_ℓ : AddCircle (1 : ℚ) →+ AddCircle (1 : ℚ))
    (hproj_kill : ∀ (v : tauCetiRayDualModule F H q)
        (y : Additive (RayClassGroup (smoothingModulus F H q))),
      (ℓ ^ M) • proj_ℓ ((tauCetiRayDualRep F H q).asModuleEquiv v y) = 0)
    (y : Additive (RayClassGroup (smoothingModulus F H q))) (k : ι) :
    let G := H ≃ₐ[F] H
    let _ : CommGroup G := open scoped IsMulCommutative in inferInstance
    let c := cmConjAut F H
    let O_G := minusGroupRing O G c
    let V := tauCetiRayDualModule F H q
    let _ : Fintype G := Fintype.ofFinite G
    ∃ L_yk : (O_G ⊗[MonoidAlgebra ℤ G] V) →+ AddCircle (1 : ℚ),
      ∀ (x : MonoidAlgebra O G) (v : V),
        L_yk (minusGroupRingMk O G c x ⊗ₜ[MonoidAlgebra ℤ G] v) =
          ∑ σ : G, (PadicInt.toZModPow M (bO.coord k (x.coeff σ))).val •
            proj_ℓ ((tauCetiRayDualRep F H q).asModuleEquiv v
                (Additive.ofMul (rayClassAut q σ⁻¹ (Additive.toMul y))) -
              (tauCetiRayDualRep F H q).asModuleEquiv v
                (Additive.ofMul (rayClassAut q (c * σ⁻¹) (Additive.toMul y)))) := by
  classical
  let G := H ≃ₐ[F] H
  let _ : CommGroup G := open scoped IsMulCommutative in inferInstance
  let c := cmConjAut F H
  let O_G := minusGroupRing O G c
  let V := tauCetiRayDualModule F H q
  let _ : Fintype G := Fintype.ofFinite G
  let eV := (tauCetiRayDualRep F H q).asModuleEquiv
  have hc_sq : c * c = 1 := cmConjAut_mul_self F H
  let diff_v : V → G → AddCircle (1 : ℚ) := fun v σ ↦
    proj_ℓ (eV v (Additive.ofMul (rayClassAut q σ⁻¹ (Additive.toMul y))) -
      eV v (Additive.ofMul (rayClassAut q (c * σ⁻¹) (Additive.toMul y))))
  have hdiff_kill : ∀ (v : V) (σ : G), (ℓ ^ M) • diff_v v σ = 0 := fun v σ ↦ by
    dsimp only [diff_v]
    rw [map_sub, smul_sub, hproj_kill, hproj_kill, sub_self]
  have hdiff_c : ∀ (v : V) (σ : G), diff_v v (c * σ) = -(diff_v v σ) := fun v σ ↦ by
    dsimp only [diff_v]
    rw [← map_neg, neg_sub]
    congr 1
    have h1 : (c * σ)⁻¹ = c * σ⁻¹ := by
      rw [mul_inv_rev, mul_comm, show c⁻¹ = c from inv_eq_of_mul_eq_one_right hc_sq]
    rw [h1, ← mul_assoc, hc_sq, one_mul]
  have hdiff_smul : ∀ (v : V) (σ τ : G),
      diff_v ((MonoidAlgebra.single τ (1 : ℤ)) • v) σ = diff_v v (σ * τ) := fun v σ τ ↦ by
    dsimp only [diff_v]
    have hact : ∀ (ρ : G), eV ((MonoidAlgebra.single τ (1 : ℤ)) • v)
        (Additive.ofMul (rayClassAut q ρ (Additive.toMul y))) =
        eV v (Additive.ofMul (rayClassAut q (τ⁻¹ * ρ) (Additive.toMul y))) := fun ρ ↦ by
      rw [rayDualModule_single_one_smul]
      change eV v (Additive.ofMul (((rayClassAut q τ⁻¹).comp (rayClassAut q ρ)) (Additive.toMul y))) = _
      rw [← rayClassAut_mul]
    rw [hact, hact, mul_inv_rev, mul_comm τ⁻¹ σ⁻¹]
    congr 3
    rw [mul_left_comm, mul_comm τ⁻¹ σ⁻¹]
  have hmod_add : ∀ (a₁ a₂ : ℤ_[ℓ]) (w : AddCircle (1 : ℚ)), (ℓ ^ M) • w = 0 →
      (PadicInt.toZModPow M (a₁ + a₂)).val • w =
        (PadicInt.toZModPow M a₁).val • w + (PadicInt.toZModPow M a₂).val • w := fun a₁ a₂ w hw ↦ by
    rw [map_add, ← add_smul]
    have hmod : (PadicInt.toZModPow M a₁ + PadicInt.toZModPow M a₂).val ≡
        (PadicInt.toZModPow M a₁).val + (PadicInt.toZModPow M a₂).val [MOD ℓ ^ M] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod.symm
    have hZ : (((PadicInt.toZModPow M a₁ + PadicInt.toZModPow M a₂).val : ℤ) -
        (((PadicInt.toZModPow M a₁).val + (PadicInt.toZModPow M a₂).val : ℕ) : ℤ)) • w = 0 := by
      rw [ht, mul_comm, mul_smul, natCast_zsmul, hw, smul_zero]
    rw [sub_smul, natCast_zsmul, natCast_zsmul, sub_eq_zero] at hZ
    exact hZ
  let raw : MonoidAlgebra O G → V → AddCircle (1 : ℚ) := fun x v ↦
    ∑ σ : G, (PadicInt.toZModPow M (bO.coord k (x.coeff σ))).val • diff_v v σ
  have hraw_add : ∀ (x₁ x₂ : MonoidAlgebra O G) (v : V),
      raw (x₁ + x₂) v = raw x₁ v + raw x₂ v := fun x₁ x₂ v ↦ by
    dsimp only [raw]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, map_add]
    exact hmod_add _ _ _ (hdiff_kill v σ)
  have hraw_v_add : ∀ (x : MonoidAlgebra O G) (v₁ v₂ : V),
      raw x (v₁ + v₂) = raw x v₁ + raw x v₂ := fun x v₁ v₂ ↦ by
    dsimp only [raw]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hd : diff_v (v₁ + v₂) σ = diff_v v₁ σ + diff_v v₂ σ := by
      dsimp only [diff_v]
      rw [← map_add]
      congr 1
      simp only [map_add, AddMonoidHom.add_apply]
      abel
    rw [hd, smul_add]
  have hraw_kills_1c : ∀ (x : MonoidAlgebra O G) (v : V),
      x ∈ Ideal.span {MonoidAlgebra.single (1 : G) (1 : O) + MonoidAlgebra.single c 1} →
      raw x v = 0 := by
    intro x v hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y', rfl⟩ := hx
    have hcoeff : ∀ σ : G,
        ((MonoidAlgebra.single (1 : G) (1 : O) + MonoidAlgebra.single c 1) * y').coeff σ =
          y'.coeff σ + y'.coeff (c * σ) := fun σ ↦ by
      rw [add_mul, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_single_mul_apply,
        one_mul, one_mul, inv_one, one_mul,
        show c⁻¹ = c from inv_eq_of_mul_eq_one_right hc_sq]
    dsimp only [raw]
    have hsplit : ∑ σ : G, (PadicInt.toZModPow M
        (bO.coord k (((MonoidAlgebra.single 1 1 + MonoidAlgebra.single c 1) * y').coeff σ))).val •
        diff_v v σ =
      (∑ σ : G, (PadicInt.toZModPow M (bO.coord k (y'.coeff σ))).val • diff_v v σ) +
      (∑ σ : G, (PadicInt.toZModPow M (bO.coord k (y'.coeff (c * σ)))).val • diff_v v σ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [hcoeff σ, map_add]
      exact hmod_add _ _ _ (hdiff_kill v σ)
    rw [hsplit]
    have hreidx : (∑ σ : G, (PadicInt.toZModPow M (bO.coord k (y'.coeff (c * σ)))).val •
        diff_v v σ) =
      -(∑ σ : G, (PadicInt.toZModPow M (bO.coord k (y'.coeff σ))).val • diff_v v σ) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun σ ↦ ?_
      change _ = -((PadicInt.toZModPow M (bO.coord k (y'.coeff (c * σ)))).val •
        diff_v v (c * σ))
      rw [hdiff_c, smul_neg, neg_neg]
    rw [hreidx, add_neg_cancel]
  let gen1c : MonoidAlgebra O G :=
    MonoidAlgebra.single (1 : G) (1 : O) + MonoidAlgebra.single c 1
  let rawQ : O_G → V → AddCircle (1 : ℚ) := fun qx v ↦
    Quotient.liftOn' qx (fun x ↦ raw x v) fun x₁ x₂ hrel ↦ by
      have hmem : x₁ - x₂ ∈ Ideal.span {gen1c} := by
        simpa [gen1c, Submodule.quotientRel_def] using hrel
      have h0 := hraw_kills_1c (x₁ - x₂) v hmem
      have hsub : raw x₁ v = raw (x₁ - x₂) v + raw x₂ v := by
        rw [← hraw_add, sub_add_cancel]
      rw [hsub, h0, zero_add]
  have hrawQ_addL : ∀ (a₁ a₂ : O_G) (w : V), rawQ (a₁ + a₂) w = rawQ a₁ w + rawQ a₂ w :=
    fun a₁ a₂ w ↦ by
      obtain ⟨a₁', rfl⟩ := Ideal.Quotient.mk_surjective a₁
      obtain ⟨a₂', rfl⟩ := Ideal.Quotient.mk_surjective a₂
      exact hraw_add a₁' a₂' w
  have hrawQ_addR : ∀ (a : O_G) (w₁ w₂ : V), rawQ a (w₁ + w₂) = rawQ a w₁ + rawQ a w₂ :=
    fun a w₁ w₂ ↦ by
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hraw_v_add a' w₁ w₂
  have hrawQ_zsmulL : ∀ (m : ℤ) (a : O_G) (w : V), rawQ (m • a) w = m • rawQ a w := fun m a w ↦ by
    let homL : O_G →+ AddCircle (1 : ℚ) :=
      ⟨⟨fun u ↦ rawQ u w, by change raw 0 w = 0; simp [raw]⟩, fun u₁ u₂ ↦ hrawQ_addL u₁ u₂ w⟩
    exact map_zsmul homL m a
  have hrawQ_zsmulR : ∀ (m : ℤ) (a : O_G) (w : V), rawQ a (m • w) = m • rawQ a w := fun m a w ↦ by
    let homR : V →+ AddCircle (1 : ℚ) :=
      ⟨⟨fun u ↦ rawQ a u, by
          obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
          change raw a' 0 = 0; simp [raw, diff_v]⟩,
        fun u₁ u₂ ↦ hrawQ_addR a u₁ u₂⟩
    exact map_zsmul homR m w
  have hrawQ_bal : ∀ (qx : O_G) (z : MonoidAlgebra ℤ G) (v : V),
      rawQ (algebraMap (MonoidAlgebra ℤ G) O_G z * qx) v = rawQ qx (z • v) := by
    intro qx z v
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective qx
    induction z using MonoidAlgebra.induction_on with
    | of τ =>
      rw [MonoidAlgebra.of_apply, algebraMap_minusGroupRing_single, Int.cast_one]
      change raw (MonoidAlgebra.single τ (1 : O) * x) v =
        raw x ((MonoidAlgebra.single τ (1 : ℤ)) • v)
      dsimp only [raw]
      refine (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_).symm
      change (PadicInt.toZModPow M (bO.coord k (x.coeff σ))).val •
          diff_v ((MonoidAlgebra.single τ (1 : ℤ)) • v) σ =
        (PadicInt.toZModPow M (bO.coord k ((MonoidAlgebra.single τ (1 : O) * x).coeff (τ * σ)))).val •
          diff_v v (τ * σ)
      rw [hdiff_smul, mul_comm σ τ, MonoidAlgebra.coeff_single_mul_apply, one_mul,
        inv_mul_cancel_left]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, add_mul, add_smul, hrawQ_addL, h₁, h₂, hrawQ_addR]
    | smul n z hz =>
      rw [← single_one_mul_eq_smul, map_mul, mul_assoc, mul_smul, algebraMap_minusGroupRing_single,
        rayDualModule_single_int_smul, hrawQ_zsmulR, ← hz]
      have halg : minusGroupRingMk O G c (MonoidAlgebra.single 1 (n : O)) *
          (algebraMap (MonoidAlgebra ℤ G) O_G z * minusGroupRingMk O G c x) =
          n • (algebraMap (MonoidAlgebra ℤ G) O_G z * minusGroupRingMk O G c x) := by
        rw [zsmul_eq_mul, ← algebraMap_base_minusGroupRing, map_intCast]
      rw [halg, hrawQ_zsmulL]
  -- Regular `ℤ[G]`-module `P_reg = (G → AddCircle (1 : ℚ))` so `F_bal` is `ℤ[G]`-bilinear, then eval at `1`
  let regRep : Representation ℤ G (G → AddCircle (1 : ℚ)) :=
    { toFun := fun τ ↦
        { toFun := fun h σ ↦ h (σ * τ)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := LinearMap.ext fun h ↦ funext fun σ ↦ by simp
      map_mul' := fun τ₁ τ₂ ↦ LinearMap.ext fun h ↦ funext fun σ ↦ by
        simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc] }
  let P_reg := regRep.asModule
  let eP := regRep.asModuleEquiv
  let F_bal : O_G →ₗ[MonoidAlgebra ℤ G] V →ₗ[MonoidAlgebra ℤ G] P_reg :=
    { toFun := fun qx ↦
        { toFun := fun v ↦ eP.symm fun ρ ↦ rawQ qx ((MonoidAlgebra.single ρ (1 : ℤ)) • v)
          map_add' := fun v₁ v₂ ↦ by
            apply eP.injective
            rw [map_add, eP.apply_symm_apply, eP.apply_symm_apply, eP.apply_symm_apply]
            funext ρ
            rw [smul_add, hrawQ_addR]; rfl
          map_smul' := fun z v ↦ by
            induction z using MonoidAlgebra.induction_on with
            | of τ =>
              rw [MonoidAlgebra.of_apply]
              apply eP.injective
              rw [Representation.asModuleEquiv_map_smul, eP.apply_symm_apply, eP.apply_symm_apply]
              funext ρ
              change rawQ qx ((MonoidAlgebra.single ρ (1 : ℤ)) • ((MonoidAlgebra.single τ (1 : ℤ)) • v)) =
                (regRep.asAlgebraHom (MonoidAlgebra.single τ 1)
                  (fun r ↦ rawQ qx ((MonoidAlgebra.single r (1 : ℤ)) • v))) ρ
              rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
                Representation.asAlgebraHom_single]
              simp [regRep]
            | add z₁ z₂ h₁ h₂ =>
              simp only [RingHom.id_apply] at h₁ h₂ ⊢
              rw [add_smul, add_smul]
              apply eP.injective
              rw [map_add, eP.apply_symm_apply, ← h₁, ← h₂, eP.apply_symm_apply, eP.apply_symm_apply]
              funext ρ
              rw [smul_add, hrawQ_addR]; rfl
            | smul n z hz =>
              simp only [RingHom.id_apply] at hz ⊢
              rw [smul_assoc, smul_assoc]
              apply eP.injective
              rw [map_zsmul, eP.apply_symm_apply, ← hz, eP.apply_symm_apply]
              funext ρ
              rw [smul_comm, hrawQ_zsmulR]; rfl }
      map_add' := fun q₁ q₂ ↦ by
        refine LinearMap.ext fun v ↦ eP.injective ?_
        rw [LinearMap.add_apply, map_add]
        change eP (eP.symm fun ρ ↦ rawQ (q₁ + q₂) ((MonoidAlgebra.single ρ (1 : ℤ)) • v)) =
          eP (eP.symm fun ρ ↦ rawQ q₁ ((MonoidAlgebra.single ρ (1 : ℤ)) • v)) +
          eP (eP.symm fun ρ ↦ rawQ q₂ ((MonoidAlgebra.single ρ (1 : ℤ)) • v))
        rw [eP.apply_symm_apply, eP.apply_symm_apply, eP.apply_symm_apply]
        funext ρ
        exact hrawQ_addL q₁ q₂ _
      map_smul' := fun z qx ↦ by
        refine LinearMap.ext fun v ↦ eP.injective ?_
        change eP (eP.symm fun ρ ↦ rawQ (algebraMap (MonoidAlgebra ℤ G) O_G z * qx)
            ((MonoidAlgebra.single ρ (1 : ℤ)) • v)) =
          eP (z • eP.symm fun ρ ↦ rawQ qx ((MonoidAlgebra.single ρ (1 : ℤ)) • v))
        rw [eP.apply_symm_apply, Representation.asModuleEquiv_map_smul, eP.apply_symm_apply]
        funext ρ
        rw [hrawQ_bal]
        induction z using MonoidAlgebra.induction_on with
        | of τ =>
          rw [MonoidAlgebra.of_apply, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
            mul_comm τ ρ, Representation.asAlgebraHom_single]
          simp [regRep]
        | add z₁ z₂ h₁ h₂ =>
          rw [add_smul, hrawQ_addR, h₁, h₂, map_add]; rfl
        | smul n z hz =>
          rw [smul_assoc, hrawQ_zsmulR, hz, map_zsmul]; rfl }
  let eval1 : P_reg →+ AddCircle (1 : ℚ) :=
    { toFun := fun h ↦ eP h (1 : G)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  refine ⟨eval1.comp (TensorProduct.lift F_bal).toAddMonoidHom, fun x v ↦ ?_⟩
  change eP (eP.symm fun ρ ↦ rawQ (minusGroupRingMk O G c x)
      ((MonoidAlgebra.single ρ (1 : ℤ)) • v)) (1 : G) = _
  rw [eP.apply_symm_apply, rayDualModule_single_int_smul, one_zsmul]
  rfl

/-- **Step 7 helper**: Given `φ` from `exists_rayClassHom_of_shaOdd`, builds an injective
`O`-linear map `Φ : shaOdd ℓ E O e ν →ₗ[O] LinearMap.ker T`. -/
private lemma exists_inj_ker_T
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2)
    (E : Type) [Field E] [CMFieldWithRoot5040 E]
    (O : Type) [CommRing O] [PadicIntegerRing O ℓ]
    {e ν b : ℕ} (g₀ : Gal(New.Ω/E))
    (q : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (φ : shaOdd ℓ E O e ν →
      (Additive (RayClassGroup (smoothingModulus (maximalRealSubfield E) (layerField ℓ E b) q)) →+
        QuotSpan ((ℓ : O) ^ ν)))
    (hφ_add : ∀ z₁ z₂ y, φ (z₁ + z₂) y = φ z₁ y + φ z₂ y)
    (hφ_smul : ∀ (r : O) z y, φ (r • z) y = r • φ z y)
    (hφ_c : ∀ z y, φ z (Additive.ofMul (rayClassAut q
        (cmConjAut (maximalRealSubfield E) (layerField ℓ E b)) (Additive.toMul y))) = -(φ z y))
    (hφ_g_inv : ∀ z y, φ z (Additive.ofMul (rayClassAut q
        ((layerRestrictE ℓ b g₀)⁻¹) (Additive.toMul y))) =
      (algebraMap ℤ_[ℓ] O ((New.cyclotomicChar New.Ω ℓ g₀).val ^ e)) • φ z y)
    (hφ_inj : ∀ z, (∀ y, φ z y = 0) → z = 0) :
    let F := maximalRealSubfield E
    let H := layerField ℓ E b
    let G := H ≃ₐ[F] H
    let _ : CommGroup G := open scoped IsMulCommutative in inferInstance
    let c := cmConjAut F H
    let g_H := layerRestrictE ℓ b g₀
    let a_O : O := algebraMap ℤ_[ℓ] O ((New.cyclotomicChar New.Ω ℓ g₀).val ^ e)
    let N := minusGroupRing O G c ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModule F H q
    let T : N →ₗ[O] N :=
      mulLeftOnTensor c (minusGroupRingMk O G c (MonoidAlgebra.single g_H 1 - MonoidAlgebra.single 1 a_O))
    ∃ Φ : shaOdd ℓ E O e ν →ₗ[O] LinearMap.ker T, Function.Injective Φ := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let F := maximalRealSubfield E
  let H := layerField ℓ E b
  let G := H ≃ₐ[F] H
  let _ : CommGroup G := open scoped IsMulCommutative in inferInstance
  let c := cmConjAut F H
  let g_H := layerRestrictE ℓ b g₀
  let a_O : O := algebraMap ℤ_[ℓ] O ((New.cyclotomicChar New.Ω ℓ g₀).val ^ e)
  let O_G := minusGroupRing O G c
  let V := tauCetiRayDualModule F H q
  let eV := (tauCetiRayDualRep F H q).asModuleEquiv
  let A_q := Additive (RayClassGroup (smoothingModulus F H q))
  let N := O_G ⊗[MonoidAlgebra ℤ G] V
  let T : N →ₗ[O] N :=
    mulLeftOnTensor c (minusGroupRingMk O G c (MonoidAlgebra.single g_H 1 - MonoidAlgebra.single 1 a_O))
  have : Fintype A_q := Fintype.ofFinite A_q
  have : Fintype G := Fintype.ofFinite G
  let cardA : ℕ := Fintype.card A_q
  have hcardA_pos : 0 < cardA := Fintype.card_pos
  have hV_kill : ∀ v : V, cardA • v = 0 := fun v ↦ by
    apply eV.injective
    rw [map_nsmul, map_zero]
    apply AddMonoidHom.ext; intro y
    change cardA • eV v y = 0
    rw [← map_nsmul, card_nsmul_eq_zero, map_zero]
  let ι := Module.Free.ChooseBasisIndex ℤ_[ℓ] O
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ_[ℓ] O
  let bO : Module.Basis ι ℤ_[ℓ] O := Module.Free.chooseBasis ℤ_[ℓ] O
  have : NeZero (ℓ ^ ν) := ⟨pow_ne_zero ν hℓ.ne_zero⟩
  let coordQuot : ι → QuotSpan ((ℓ : O) ^ ν) →+ ZMod (ℓ ^ ν) := fun k ↦
    QuotientAddGroup.lift (Ideal.span {(ℓ : O) ^ ν}).toAddSubgroup
      ((PadicInt.toZModPow ν).toAddMonoidHom.comp (bO.coord k).toAddMonoidHom)
      (by
        intro x hx
        change x ∈ Ideal.span {(ℓ : O) ^ ν} at hx
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨r, rfl⟩ := hx
        change PadicInt.toZModPow ν (bO.coord k ((ℓ : O) ^ ν * r)) = 0
        have hsmul : (ℓ : O) ^ ν * r = ((ℓ : ℤ_[ℓ]) ^ ν) • r := by
          rw [Algebra.smul_def, map_pow, map_natCast]
        rw [hsmul, LinearMap.map_smul, smul_eq_mul, map_mul, map_pow, map_natCast,
          ← Nat.cast_pow, ZMod.natCast_self, zero_mul])
  let coordQZ : ι → QuotSpan ((ℓ : O) ^ ν) →+ AddCircle (1 : ℚ) := fun k ↦
    (ZMod.toRatAddCircle (ℓ ^ ν)).comp (coordQuot k)
  let vk : shaOdd ℓ E O e ν → ι → V := fun z k ↦ eV.symm ((coordQZ k).comp (φ z))
  have hvk_apply : ∀ (z : shaOdd ℓ E O e ν) (k : ι) (y : A_q),
      eV (vk z k) y = coordQZ k (φ z y) := fun z k y ↦ by
    dsimp only [vk]; rw [eV.apply_symm_apply]; rfl
  have hvk_kill : ∀ (z : shaOdd ℓ E O e ν) (k : ι), (ℓ ^ ν) • vk z k = 0 := fun z k ↦ by
    apply eV.injective
    rw [map_nsmul, map_zero]
    apply AddMonoidHom.ext; intro y
    change (ℓ ^ ν) • eV (vk z k) y = 0
    rw [hvk_apply]
    change (ℓ ^ ν) • ZMod.toRatAddCircle (ℓ ^ ν) (coordQuot k (φ z y)) = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  let Φ_fun : shaOdd ℓ E O e ν → N := fun z ↦
    ∑ k : ι, (minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k))) ⊗ₜ[MonoidAlgebra ℤ G] vk z k
  have htensor_toZMod : ∀ (t : ℤ_[ℓ]) (x : O_G) (v : V), (ℓ ^ ν) • v = 0 →
      (minusGroupRingMk O G c (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O t)) * x)
        ⊗ₜ[MonoidAlgebra ℤ G] v =
      x ⊗ₜ[MonoidAlgebra ℤ G] ((PadicInt.toZModPow ν t).val • v) := by
    intro t x v hv
    have hdiff_ker : PadicInt.toZModPow ν (t - ((PadicInt.toZModPow ν t).val : ℤ_[ℓ])) = 0 := by
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow ν).le hdiff_ker)
    have ht_eq : t = ((PadicInt.toZModPow ν t).val : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ ν * w :=
      eq_add_of_sub_eq' hw
    have hkill_w : (minusGroupRingMk O G c
        (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O ((ℓ : ℤ_[ℓ]) ^ ν * w))) * x)
        ⊗ₜ[MonoidAlgebra ℤ G] v = 0 := by
      have hsc : minusGroupRingMk O G c
          (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O ((ℓ : ℤ_[ℓ]) ^ ν * w))) * x =
          algebraMap (MonoidAlgebra ℤ G) O_G (MonoidAlgebra.single 1 ((ℓ ^ ν : ℕ) : ℤ)) *
            (minusGroupRingMk O G c (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O w)) * x) := by
        rw [← mul_assoc, algebraMap_minusGroupRing_single]
        congr 1
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, map_mul, map_pow, map_natCast]
        push_cast; rfl
      have htm : (algebraMap (MonoidAlgebra ℤ G) O_G (MonoidAlgebra.single (1 : G) ((ℓ ^ ν : ℕ) : ℤ)) *
          (minusGroupRingMk O G c (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O w)) * x))
            ⊗ₜ[MonoidAlgebra ℤ G] v =
          (minusGroupRingMk O G c (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O w)) * x)
            ⊗ₜ[MonoidAlgebra ℤ G] ((MonoidAlgebra.single (1 : G) ((ℓ ^ ν : ℕ) : ℤ)) • v) := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      rw [hsc, htm, rayDualModule_single_int_smul, natCast_zsmul, hv, TensorProduct.tmul_zero]
    conv_lhs => rw [ht_eq]
    rw [map_add, MonoidAlgebra.single_add, map_add, add_mul, TensorProduct.add_tmul,
      hkill_w, add_zero]
    have hsc2 : minusGroupRingMk O G c
        (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O ((PadicInt.toZModPow ν t).val : ℤ_[ℓ]))) * x =
        algebraMap (MonoidAlgebra ℤ G) O_G
          (MonoidAlgebra.single (1 : G) (((PadicInt.toZModPow ν t).val : ℕ) : ℤ)) * x := by
      rw [algebraMap_minusGroupRing_single]
      congr 2
      rw [map_natCast, Int.cast_natCast]
    have htm2 : (algebraMap (MonoidAlgebra ℤ G) O_G
          (MonoidAlgebra.single (1 : G) (((PadicInt.toZModPow ν t).val : ℕ) : ℤ)) * x)
            ⊗ₜ[MonoidAlgebra ℤ G] v =
        x ⊗ₜ[MonoidAlgebra ℤ G]
          ((MonoidAlgebra.single (1 : G) (((PadicInt.toZModPow ν t).val : ℕ) : ℤ)) • v) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    rw [hsc2, htm2, rayDualModule_single_int_smul, natCast_zsmul]
  have hcoord_smul : ∀ (r : O) (u : QuotSpan ((ℓ : O) ^ ν)) (k : ι),
      coordQZ k (r • u) =
        ∑ i : ι, (PadicInt.toZModPow ν (bO.coord k (r * bO i))).val • coordQZ i u := by
    intro r u k
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    change ZMod.toRatAddCircle (ℓ ^ ν) (PadicInt.toZModPow ν (bO.coord k (r * x))) =
      ∑ i : ι, (PadicInt.toZModPow ν (bO.coord k (r * bO i))).val •
        ZMod.toRatAddCircle (ℓ ^ ν) (PadicInt.toZModPow ν (bO.coord i x))
    have hx_sum : r * x = ∑ i : ι, (bO.coord i x) • (r * bO i) := by
      conv_lhs => rw [← bO.sum_repr x]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change r * (bO.coord i x • bO i) = bO.coord i x • (r * bO i)
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [hx_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, map_mul, ← map_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, mul_comm]
  have hΦ_smul : ∀ (r : O) (z : shaOdd ℓ E O e ν), Φ_fun (r • z) = r • Φ_fun z := by
    intro r z
    dsimp only [Φ_fun]
    have hvk_smul : ∀ k : ι, vk (r • z) k =
        ∑ i : ι, (PadicInt.toZModPow ν (bO.coord k (r * bO i))).val • vk z i := fun k ↦ by
      apply eV.injective
      rw [map_sum]
      apply AddMonoidHom.ext; intro y
      have hsum_eval : ∀ (s : Finset ι) (f : ι → A_q →+ AddCircle (1 : ℚ)),
          (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := fun s f ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidHom.add_apply, ih]
      rw [hvk_apply, hφ_smul, hcoord_smul, hsum_eval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_nsmul, AddMonoidHom.smul_apply, hvk_apply]
    simp_rw [hvk_smul, TensorProduct.tmul_sum]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ k : ι,
        (minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k))) ⊗ₜ[MonoidAlgebra ℤ G]
          ((PadicInt.toZModPow ν (bO.coord k (r * bO i))).val • vk z i) =
        (minusGroupRingMk O G c
          (MonoidAlgebra.single 1 (algebraMap ℤ_[ℓ] O (bO.coord k (r * bO i)) * bO k)))
          ⊗ₜ[MonoidAlgebra ℤ G] vk z i := fun k ↦ by
      rw [← htensor_toZMod (bO.coord k (r * bO i)) _ (vk z i) (hvk_kill z i),
        ← map_mul, MonoidAlgebra.single_mul_single, one_mul]
    simp_rw [hterm]
    rw [← TensorProduct.sum_tmul, ← map_sum]
    have hsin : ∑ k : ι, MonoidAlgebra.single (1 : G)
          (algebraMap ℤ_[ℓ] O (bO.coord k (r * bO i)) * bO k) =
        MonoidAlgebra.single (1 : G)
          (∑ k : ι, algebraMap ℤ_[ℓ] O (bO.coord k (r * bO i)) * bO k) := by
      have h : ∀ (s : Finset ι) (f : ι → O),
          ∑ k ∈ s, MonoidAlgebra.single (1 : G) (f k) = MonoidAlgebra.single (1 : G) (∑ k ∈ s, f k) :=
        fun s f ↦ by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, MonoidAlgebra.single_add]
      exact h Finset.univ _
    rw [hsin]
    have hsum_O : ∑ k : ι, algebraMap ℤ_[ℓ] O (bO.coord k (r * bO i)) * bO k = r * bO i := by
      simpa [Algebra.smul_def] using bO.sum_repr (r * bO i)
    rw [hsum_O, TensorProduct.smul_tmul', smul_minusGroupRing_eq_mul,
      ← map_mul, MonoidAlgebra.single_mul_single, one_mul]
  let Φ_N : shaOdd ℓ E O e ν →ₗ[O] N :=
    { toFun := Φ_fun
      map_add' := fun z₁ z₂ ↦ by
        dsimp only [Φ_fun]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← TensorProduct.tmul_add]
        congr 1
        apply eV.injective
        rw [map_add]
        apply AddMonoidHom.ext; intro y
        rw [AddMonoidHom.add_apply, hvk_apply, hvk_apply, hvk_apply, hφ_add, map_add]
      map_smul' := hΦ_smul }
  have hΦ_ker : ∀ z : shaOdd ℓ E O e ν, Φ_N z ∈ LinearMap.ker T := fun z ↦ by
    rw [LinearMap.mem_ker]
    have hsub : T (Φ_N z) =
        (∑ k : ι, (minusGroupRingMk O G c (MonoidAlgebra.single g_H 1) *
          minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k))) ⊗ₜ[MonoidAlgebra ℤ G] vk z k) -
        a_O • Φ_N z := by
      dsimp only [Φ_N, Φ_fun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (minusGroupRingMk O G c (MonoidAlgebra.single g_H 1 - MonoidAlgebra.single 1 a_O)) •
        (minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k)) ⊗ₜ[MonoidAlgebra ℤ G] vk z k) = _
      rw [map_sub, TensorProduct.smul_tmul', smul_eq_mul, sub_mul, TensorProduct.sub_tmul,
        TensorProduct.smul_tmul', smul_minusGroupRing_eq_mul]
    rw [hsub, sub_eq_zero]
    dsimp only [Φ_N, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hΦ_smul a_O z]
    dsimp only [Φ_fun]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let z_g : MonoidAlgebra ℤ G := MonoidAlgebra.single g_H (1 : ℤ)
    have hsc : minusGroupRingMk O G c (MonoidAlgebra.single g_H 1) *
        minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k)) =
        algebraMap (MonoidAlgebra ℤ G) O_G z_g *
          minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k)) := by
      dsimp only [z_g]; rw [algebraMap_minusGroupRing_single, Int.cast_one]
    have htm : (algebraMap (MonoidAlgebra ℤ G) O_G z_g *
          minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k))) ⊗ₜ[MonoidAlgebra ℤ G] vk z k =
        minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k)) ⊗ₜ[MonoidAlgebra ℤ G]
          (z_g • vk z k) := by
      have h := TensorProduct.smul_tmul (R := MonoidAlgebra ℤ G) z_g
        (minusGroupRingMk O G c (MonoidAlgebra.single 1 (bO k))) (vk z k)
      rw [Algebra.smul_def] at h
      exact h
    rw [hsc, htm]
    congr 1
    apply eV.injective
    apply AddMonoidHom.ext; intro y
    dsimp only [z_g]
    rw [rayDualModule_single_one_smul, hvk_apply, hvk_apply, hφ_g_inv, hφ_smul]
  refine ⟨Φ_N.codRestrict (LinearMap.ker T) hΦ_ker, ?_⟩
  -- Prove injectivity via `exists_balanced_pairing`
  let M : ℕ := multiplicity ℓ cardA
  let m' : ℕ := cardA / ℓ ^ M
  have hpow_dvd_cardA : ℓ ^ M ∣ cardA := pow_multiplicity_dvd ℓ cardA
  have hcardA_eq : ℓ ^ M * m' = cardA := Nat.mul_div_cancel' hpow_dvd_cardA
  have hm'_not_dvd : ¬ ℓ ∣ m' := fun h ↦ by
    have hdvd : ℓ ^ (M + 1) ∣ cardA := by
      rw [← hcardA_eq, pow_succ]; exact mul_dvd_mul_left (ℓ ^ M) h
    have hle := (multiplicity_dvd_iff_le hcardA_pos.ne').mp hdvd
    omega
  have hcop_Mm' : Nat.Coprime (ℓ ^ M) m' :=
    (hℓ.coprime_iff_not_dvd.mpr hm'_not_dvd).pow_left M
  have : NeZero (ℓ ^ M) := ⟨pow_ne_zero M hℓ.ne_zero⟩
  let u_inv : ℕ := (ZMod.unitOfCoprime m' hcop_Mm'.symm)⁻¹.val.val
  have hu_mod : u_inv * m' ≡ 1 [MOD ℓ ^ M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast
    have h1 : (u_inv : ZMod (ℓ ^ M)) = ((ZMod.unitOfCoprime m' hcop_Mm'.symm)⁻¹ : (ZMod (ℓ ^ M))ˣ) :=
      ZMod.natCast_zmod_val _
    rw [h1]
    exact congrArg Units.val (inv_mul_cancel (ZMod.unitOfCoprime m' hcop_Mm'.symm))
  let proj_ℓ : AddCircle (1 : ℚ) →+ AddCircle (1 : ℚ) :=
    (u_inv * m') • AddMonoidHom.id (AddCircle (1 : ℚ))
  have hproj_kill : ∀ (v : V) (y : A_q), (ℓ ^ M) • proj_ℓ (eV v y) = 0 := fun v y ↦ by
    change (ℓ ^ M) • ((u_inv * m') • eV v y) = 0
    rw [← mul_smul, show ℓ ^ M * (u_inv * m') = u_inv * cardA by rw [← hcardA_eq]; ring,
      mul_smul, ← map_nsmul, card_nsmul_eq_zero, map_zero, smul_zero]
  have hproj_fix : ∀ (w : AddCircle (1 : ℚ)), (ℓ ^ ν) • w = 0 → cardA • w = 0 → proj_ℓ w = w := fun w hν hA ↦ by
    have hgcd_dvd : Nat.gcd (ℓ ^ ν) cardA ∣ ℓ ^ M := by
      have h1 : Nat.gcd (ℓ ^ ν) cardA ∣ ℓ ^ ν := Nat.gcd_dvd_left _ _
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).mp h1
      have hj_dvd : ℓ ^ j ∣ cardA := hj ▸ Nat.gcd_dvd_right _ _
      have hj_le : j ≤ M := (multiplicity_dvd_iff_le hcardA_pos.ne').mp hj_dvd
      rw [hj]; exact Nat.pow_dvd_pow ℓ hj_le
    have hM_kill : (ℓ ^ M) • w = 0 := by
      have hbez := Nat.gcd_eq_gcd_ab (ℓ ^ ν) cardA
      have hgcd_kill : Nat.gcd (ℓ ^ ν) cardA • w = 0 := by
        have hZ : ((Nat.gcd (ℓ ^ ν) cardA : ℕ) : ℤ) • w = 0 := by
          rw [hbez, add_smul, mul_comm, mul_smul, mul_comm (cardA : ℤ), mul_smul,
            natCast_zsmul, hν, smul_zero, natCast_zsmul, hA, smul_zero, add_zero]
        rwa [natCast_zsmul] at hZ
      obtain ⟨r, hr⟩ := hgcd_dvd
      rw [hr, mul_comm, mul_smul, hgcd_kill, smul_zero]
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hu_mod.symm
    push_cast at ht
    have hZ : ((u_inv : ℤ) * (m' : ℤ) - 1) • w = 0 := by
      rw [ht, mul_comm, mul_smul, ← Nat.cast_pow, natCast_zsmul, hM_kill, smul_zero]
    rw [← Nat.cast_mul, sub_smul, one_smul, natCast_zsmul, sub_eq_zero] at hZ
    exact hZ
  intro z₁ z₂ h12
  suffices h0 : z₁ - z₂ = 0 from sub_eq_zero.mp h0
  let z := z₁ - z₂
  have hΦz : Φ_N z = 0 := by
    have : Φ_N.codRestrict (LinearMap.ker T) hΦ_ker z = 0 := by rw [map_sub, h12, sub_self]
    exact congrArg Subtype.val this
  refine hφ_inj z fun y ↦ ?_
  obtain ⟨x_O, hx_O⟩ := Ideal.Quotient.mk_surjective (φ z y)
  have hcoord_zero : ∀ k : ι, coordQuot k (φ z y) = 0 := fun k ↦ by
    obtain ⟨L_yk, hL_yk⟩ := exists_balanced_pairing ℓ q O bO M proj_ℓ hproj_kill y k
    have hLz0 : L_yk (Φ_N z) = 0 := by rw [hΦz, map_zero]
    have hL_eval : L_yk (Φ_N z) = 2 • eV (vk z k) y := by
      dsimp only [Φ_N, Φ_fun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum, Finset.sum_congr rfl fun i _ ↦ hL_yk (MonoidAlgebra.single 1 (bO i)) (vk z i)]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single (1 : G)]
        · have hck : bO.coord k ((MonoidAlgebra.single (1 : G) (bO k)).coeff 1) = 1 := by
            rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, bO.coord_apply, bO.repr_self,
              Finsupp.single_eq_same]
          have h1_val : (PadicInt.toZModPow M (1 : ℤ_[ℓ])).val •
              proj_ℓ (eV (vk z k) (Additive.ofMul (rayClassAut q (1 : G)⁻¹ (Additive.toMul y))) -
                eV (vk z k) (Additive.ofMul (rayClassAut q (c * (1 : G)⁻¹) (Additive.toMul y)))) =
              proj_ℓ (eV (vk z k) y -
                eV (vk z k) (Additive.ofMul (rayClassAut q c (Additive.toMul y)))) := by
            rw [inv_one, mul_one, rayClassAut_one, MonoidHom.id_apply,
              show Additive.ofMul (Additive.toMul y) = y from rfl, map_one]
            rcases eq_or_ne (ℓ ^ M) 1 with hM1 | hMne1
            · have hM0 : M = 0 := by
                by_contra hne; have := one_lt_pow₀ hℓ.one_lt hne; omega
              have hzero_p : proj_ℓ (eV (vk z k) y -
                  eV (vk z k) (Additive.ofMul (rayClassAut q c (Additive.toMul y)))) = 0 := by
                have h1 := hproj_kill (vk z k) y
                have h2 := hproj_kill (vk z k) (Additive.ofMul (rayClassAut q c (Additive.toMul y)))
                rw [hM0, pow_zero, one_smul] at h1 h2
                rw [map_sub, h1, h2, sub_self]
              rw [hzero_p, smul_zero]
            · have : Fact (1 < ℓ ^ M) :=
                ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne _, hMne1⟩⟩
              rw [ZMod.val_one, one_smul]
          rw [hck, h1_val]
          have hneg_c : eV (vk z k) (Additive.ofMul (rayClassAut q c (Additive.toMul y))) =
              -(eV (vk z k) y) := by
            rw [hvk_apply, hvk_apply, hφ_c, map_neg]
          rw [hneg_c, sub_neg_eq_add, ← two_smul ℕ]
          refine hproj_fix (2 • eV (vk z k) y) ?_ ?_
          · rw [smul_comm]
            have hν0 : (ℓ ^ ν) • eV (vk z k) y = 0 := by
              have h := congrArg (fun u ↦ eV u y) (hvk_kill z k)
              simpa [map_nsmul] using h
            rw [hν0, smul_zero]
          · rw [smul_comm]
            have hA0 : cardA • eV (vk z k) y = 0 := by
              have h := congrArg (fun u ↦ eV u y) (hV_kill (vk z k))
              simpa [map_nsmul] using h
            rw [hA0, smul_zero]
        · intro σ _ hσ1
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hσ1, map_zero, map_zero,
            ZMod.val_zero, zero_smul]
        · simp
      · intro i _ hik
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        by_cases hσ1 : σ = 1
        · subst hσ1
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, bO.coord_apply, bO.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hik), map_zero, ZMod.val_zero, zero_smul]
        · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hσ1, map_zero, map_zero,
            ZMod.val_zero, zero_smul]
      · simp
    have h2_kill : 2 • eV (vk z k) y = 0 := hL_eval.symm.trans hLz0
    have hν_kill : (ℓ ^ ν) • eV (vk z k) y = 0 := by
      have h := congrArg (fun u ↦ eV u y) (hvk_kill z k)
      simpa [map_nsmul] using h
    have hcop2 : Nat.Coprime 2 (ℓ ^ ν) :=
      (Nat.coprime_two_left.mpr ((Nat.Prime.eq_two_or_odd' hℓ).resolve_left hℓ_odd)).pow_right ν
    have hv0 : eV (vk z k) y = 0 := by
      have hbez := Nat.gcd_eq_gcd_ab 2 (ℓ ^ ν)
      rw [hcop2.gcd_eq_one] at hbez
      have hZ : ((1 : ℕ) : ℤ) • eV (vk z k) y = 0 := by
        rw [hbez, add_smul, mul_comm ((2 : ℕ) : ℤ), mul_smul, mul_comm ((ℓ ^ ν : ℕ) : ℤ), mul_smul,
          natCast_zsmul, h2_kill, smul_zero, natCast_zsmul, hν_kill, smul_zero, add_zero]
      simpa using hZ
    rw [hvk_apply] at hv0
    exact ZMod.toRatAddCircle_injective (ℓ ^ ν) (hv0.trans (map_zero _).symm)
  rw [← hx_O, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hdvd_coord : ∀ k : ι, ∃ w : ℤ_[ℓ], bO.coord k x_O = (ℓ : ℤ_[ℓ]) ^ ν * w := fun k ↦ by
    have hk0 : PadicInt.toZModPow ν (bO.coord k x_O) = 0 := by
      have := hcoord_zero k; rwa [← hx_O] at this
    exact Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow ν).le hk0)
  choose w hw using hdvd_coord
  refine ⟨∑ k : ι, algebraMap ℤ_[ℓ] O (w k) * bO k, ?_⟩
  conv_lhs => rw [← bO.sum_repr x_O]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← bO.coord_apply, Algebra.smul_def, hw k, map_mul, map_pow, map_natCast, mul_assoc]

/-! ### Section 5: Main Odd-Prime Bound (`length_shaOdd_odd_le`) -/

/-- For an odd prime `ℓ`, `2` is a unit in `O`. -/
private lemma isUnit_two_padicIntRing {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2)
    (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O] : IsUnit (2 : O) := by
  have hℓ : ℓ.Prime := Fact.out
  have h2Z : IsUnit ((2 : ℕ) : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (Nat.coprime_two_right.mpr ((Nat.Prime.eq_two_or_odd' hℓ).resolve_left hℓ_odd)))
  convert h2Z.map (algebraMap ℤ_[ℓ] O)
  exact (map_ofNat _ 2).symm

/-- **Main Odd-Prime (`ℓ ≠ 2`) `shaOdd` Length Bound**:
for any odd prime `ℓ`, CM number field `E` with `[CMFieldWithRoot5040 E]`, `e ≥ 1`, and universal
positive integer `Y_e` from `exists_universal_critVal_bound`, the `O`-length of
`shaOdd ℓ E O e ν` is at most `addVal O (Y_e : O)`. -/
theorem length_shaOdd_odd_le
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2)
    (E : Type) [Field E] [CMFieldWithRoot5040 E]
    (e : ℕ) (he : 1 ≤ e) {Y_e : ℕ} (hY_pos : 0 < Y_e)
    (hY : ∀ (b : ℕ) (g₀ : Gal(New.Ω/E)),
      (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀ →
      let F := maximalRealSubfield E
      let H := layerField ℓ E b
      let S := primesDividing F ℓ
      ∃ (q : HeightOneSpectrum (𝓞 F)) (p_q : ℕ)
        (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (P_e : ℚ),
        p_q.Prime ∧ (p_q : 𝓞 F) ∈ q.asIdeal ∧ Ideal.absNorm q.asIdeal = p_q ∧
        max ℓ (Module.finrank ℚ H + 1) < p_q ∧ q ∉ S ∧
        (∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
          (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedHeckeLZero F H S q χ) ∧
        P_e ≠ 0 ∧ ‖(P_e : ℚ_[ℓ])‖ ≤ 1 ∧
        padicValRat ℓ P_e ≤ (padicValNat ℓ Y_e : ℤ) ∧
        ‖(∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[ℓ]) *
            ((layerEpsChar ℓ b σ : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
            (((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e) - (P_e : ℚ_[ℓ])‖ ≤
          (ℓ : ℝ) ^ (-(b : ℤ)))
    (O : Type) [CommRing O] [New.PadicIntegerRing O ℓ] (ν : ℕ) :
    Module.length O (New.Selmer.shaOdd ℓ E O e ν) ≤ IsDiscreteValuationRing.addVal O (Y_e : O) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let F := maximalRealSubfield E
  let S := primesDividing F ℓ
  -- Step 1: Uniform layer `b ≥ max (padicValNat ℓ Y_e + 1) ν` via `exists_layer_unramified_descend`
  obtain ⟨b, hb_ge, hdesc⟩ :=
    exists_layer_unramified_descend ℓ E O e ν (padicValNat ℓ Y_e + 1) he
  have hb_Y : padicValNat ℓ Y_e + 1 ≤ b := (le_max_left _ _).trans hb_ge
  let H := layerField ℓ E b
  -- Step 2: Topological generator `g₀` and Chebotarev smoothing prime `(q, p_q, Θ_sharp, P_e)`
  obtain ⟨g₀, hg₀⟩ := exists_generator_cycChar ℓ E
  obtain ⟨q, p_q, Θ_sharp, P_e, hpq, hpq_mem, -, hpq_gt, hq_notS, hΘ,
    hPe_ne, hPe_int, hPe_val, hPe_cong⟩ := hY b g₀ hg₀
  have hq_DR : ∃ r : ℕ, r.Prime ∧ (r : 𝓞 F) ∈ q.asIdeal ∧ Module.finrank ℚ F + 1 < r :=
    ⟨p_q, hpq, hpq_mem, by
      have hfin_le : Module.finrank ℚ F ≤ Module.finrank ℚ H := by
        rw [← Module.finrank_mul_finrank ℚ F H]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      have hpq_H : Module.finrank ℚ H + 1 < p_q := lt_of_le_of_lt (le_max_right _ _) hpq_gt
      omega⟩
  -- Steps 3–5: Unramified Artin descent `φ`
  obtain ⟨φ, hφ_add, hφ_smul, hφ_c, hφ_g_inv, hφ_inj⟩ :=
    exists_rayClassHom_of_shaOdd ℓ hℓ_odd E O he g₀ q hdesc
  -- Step 6: Invoke `Lib.Unformalized.stickelberger_mem_fittingIdeal` and set up `N`, `T`, `Q`
  open scoped IsMulCommutative in
  have hE3_raw := Lib.Unformalized.stickelberger_mem_fittingIdeal F H S
    (fun v hv ↦ isUnramifiedIn_layerField ℓ b v hv) q hq_notS hq_DR Θ_sharp fun χ ↦ by
      rw [hΘ χ]
      exact isSmoothedLValueAtZero_smoothedHeckeLZero F H S q
        (fun v hv ↦ isUnramifiedIn_layerField ℓ b v hv) hq_notS χ
  let G := H ≃ₐ[F] H
  let _ : CommGroup G := open scoped IsMulCommutative in inferInstance
  let c := cmConjAut F H
  let g_H := layerRestrictE ℓ b g₀
  let a_O : O := algebraMap ℤ_[ℓ] O ((New.cyclotomicChar New.Ω ℓ g₀).val ^ e)
  let R := minusGroupRing (Localization.Away (2 : ℤ)) G c
  let O_G := minusGroupRing O G c
  let S_b := QuotSpan ((ℓ : O) ^ b)
  let V := tauCetiRayDualModule F H q
  let eV := (tauCetiRayDualRep F H q).asModuleEquiv
  let A_q := Additive (RayClassGroup (smoothingModulus F H q))
  let N := O_G ⊗[MonoidAlgebra ℤ G] V
  let T : N →ₗ[O] N :=
    mulLeftOnTensor c (minusGroupRingMk O G c (MonoidAlgebra.single g_H 1 - MonoidAlgebra.single 1 a_O))
  let Q := N ⧸ LinearMap.range T
  -- Step 7: Inject `shaOdd` into `ker T`
  obtain ⟨Φ, hΦ_inj⟩ := exists_inj_ker_T ℓ hℓ_odd E O g₀ q φ hφ_add hφ_smul hφ_c hφ_g_inv hφ_inj
  -- Finiteness, torsion, and finite length of `N` and `Q` over `O`
  have : Fintype V := Fintype.ofFinite V
  have : Fintype A_q := Fintype.ofFinite A_q
  let cardA : ℕ := Fintype.card A_q
  have hcardA_pos : 0 < cardA := Fintype.card_pos
  have hV_kill : ∀ v : V, cardA • v = 0 := fun v ↦ by
    apply eV.injective
    rw [map_nsmul, map_zero]
    apply AddMonoidHom.ext; intro y
    change cardA • eV v y = 0
    rw [← map_nsmul, card_nsmul_eq_zero, map_zero]
  have hN_kill : ∀ t : N, (cardA : O) • t = 0 := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul x v =>
      have h1 : (cardA : O) • (x ⊗ₜ[MonoidAlgebra ℤ G] v) =
          (x ⊗ₜ[MonoidAlgebra ℤ G] (cardA • v)) := by
        rw [TensorProduct.smul_tmul', smul_minusGroupRing_eq_mul]
        have hsc : minusGroupRingMk O G c (MonoidAlgebra.single 1 (cardA : O)) =
            algebraMap (MonoidAlgebra ℤ G) O_G (MonoidAlgebra.single (1 : G) (cardA : ℤ)) := by
          rw [algebraMap_minusGroupRing_single]; simp
        have htm : (algebraMap (MonoidAlgebra ℤ G) O_G (MonoidAlgebra.single (1 : G) (cardA : ℤ)) * x)
              ⊗ₜ[MonoidAlgebra ℤ G] v =
            x ⊗ₜ[MonoidAlgebra ℤ G] ((MonoidAlgebra.single (1 : G) (cardA : ℤ)) • v) := by
          rw [← TensorProduct.smul_tmul, Algebra.smul_def]
        rw [hsc, htm, rayDualModule_single_int_smul, natCast_zsmul]
      rw [h1, hV_kill v, TensorProduct.tmul_zero]
    | add t₁ t₂ h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]
  have hN_finite : Module.Finite O N := by
    let surj : (V → O) →ₗ[O] N :=
      { toFun := fun f ↦ ∑ v : V, (f v) • ((1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] v)
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r f ↦ by simp [Finset.smul_sum, mul_smul] }
    refine Module.Finite.of_surjective surj fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul x v =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction p using MonoidAlgebra.induction_on with
      | of σ =>
        rw [MonoidAlgebra.of_apply]
        let v' : V := (MonoidAlgebra.single σ (1 : ℤ)) • v
        refine ⟨Pi.single v' 1, ?_⟩
        dsimp only [surj, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single v']
        · rw [Pi.single_eq_same, one_smul]
          change (1 : O_G) ⊗ₜ[MonoidAlgebra ℤ G] ((MonoidAlgebra.single σ (1 : ℤ)) • v) = _
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            algebraMap_minusGroupRing_single, Int.cast_one]
        · intro w _ hw; rw [Pi.single_eq_of_ne hw, zero_smul]
        · exact fun h ↦ absurd (Finset.mem_univ v') h
      | add p₁ p₂ h₁ h₂ =>
        obtain ⟨f₁, hf₁⟩ := h₁
        obtain ⟨f₂, hf₂⟩ := h₂
        refine ⟨f₁ + f₂, ?_⟩
        rw [map_add, hf₁, hf₂, map_add, TensorProduct.add_tmul]
      | smul r p hp =>
        obtain ⟨f, hf⟩ := hp
        refine ⟨r • f, ?_⟩
        rw [map_smul, hf, TensorProduct.smul_tmul', smul_minusGroupRing_eq_mul,
          ← map_mul, single_one_mul_eq_smul]
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁
      obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩
  have hQ_finite : Module.Finite O Q := Module.Finite.of_surjective (LinearMap.range T).mkQ
    (LinearMap.range T).mkQ_surjective
  have hQ_tors : Module.IsTorsion O Q := fun q' ↦ by
    refine ⟨⟨(cardA : O), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hcardA_pos.ne')⟩, ?_⟩
    refine Submodule.Quotient.induction_on _ q' fun t ↦ ?_
    change Submodule.Quotient.mk ((cardA : O) • t) = 0
    rw [hN_kill t, Submodule.Quotient.mk_zero]
  have hN_len_ne_top : Module.length O N ≠ ⊤ := by
    have hN_tors : Module.IsTorsion O N := fun t ↦
      ⟨⟨(cardA : O), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hcardA_pos.ne')⟩,
        hN_kill t⟩
    obtain ⟨d, hd_ne, -, hlen⟩ := exists_fittingIdeal_span_and_length_eq_addVal hN_tors
    rw [hlen]
    exact mt IsDiscreteValuationRing.addVal_eq_top_iff.mp hd_ne
  -- Step 8: Build `ψ_G : G →* S_b` and apply `baseChangeTensorEquiv` + `TauCeti.fittingIdeal_baseChange`!
  let πO : O →+* S_b := Ideal.Quotient.mk (Ideal.span {(ℓ : O) ^ b})
  have h2_O : IsUnit (2 : O) := isUnit_two_padicIntRing hℓ_odd O
  have h2_Sb : IsUnit (2 : S_b) := by convert h2_O.map πO; exact (map_ofNat πO 2).symm
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b hℓ.ne_zero⟩
  let zmodToSb' : ZMod (ℓ ^ b) →+* S_b :=
    { toFun := fun x ↦ πO (x.val : O)
      map_one' := by
        rcases eq_or_ne (ℓ ^ b) 1 with h1 | hne1
        · have hb0 : b = 0 := by
            by_contra hbne; have := one_lt_pow₀ hℓ.one_lt hbne; omega
          have htop : Ideal.span {(ℓ : O) ^ b} = ⊤ := by simp [hb0]
          have : Subsingleton S_b := by
            dsimp only [S_b, QuotSpan]; rw [htop]; infer_instance
          exact Subsingleton.elim _ _
        · have : Fact (1 < ℓ ^ b) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne _, hne1⟩⟩
          simp [ZMod.val_one]
      map_mul' := fun x y ↦ by
        rw [← map_mul, ← Nat.cast_mul, Ideal.Quotient.eq]
        have hmod : (x * y).val ≡ x.val * y.val [MOD ℓ ^ b] := by
          rw [← ZMod.natCast_eq_natCast_iff]; simp
        obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod.symm
        rw [Ideal.mem_span_singleton]
        refine ⟨(t : O), ?_⟩
        have hO := congrArg (Int.cast : ℤ → O) ht
        push_cast at hO ⊢
        exact hO
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [← map_add, ← Nat.cast_add, Ideal.Quotient.eq]
        have hmod : (x + y).val ≡ x.val + y.val [MOD ℓ ^ b] := by
          rw [← ZMod.natCast_eq_natCast_iff]; simp
        obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod.symm
        rw [Ideal.mem_span_singleton]
        refine ⟨(t : O), ?_⟩
        have hO := congrArg (Int.cast : ℤ → O) ht
        push_cast at hO ⊢
        exact hO }
  let ψ_G : G →* S_b :=
    { toFun := fun σ ↦
        (πO ((layerEpsChar ℓ b σ : ℤ) : O)) ^ (e + 1) *
          (zmodToSb' (layerCycChar ℓ b σ : ZMod (ℓ ^ b))) ^ e
      map_one' := by simp
      map_mul' := fun σ₁ σ₂ ↦ by
        simp only [map_mul, Units.val_mul, Int.cast_mul, mul_pow]
        ring }
  have hψc : ψ_G c = -1 := by
    dsimp only [ψ_G, c, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [layerEpsChar_cmConjAut, layerCycChar_cmConjAut, Units.val_neg, Units.val_one,
      Units.val_neg, Units.val_one, map_neg, map_one]
    simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, ← pow_add]
    exact Odd.neg_one_pow ⟨e, by omega⟩
  have hψg : ψ_G g_H = πO a_O := by
    dsimp only [ψ_G, g_H, a_O, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [layerEpsChar_layerRestrictE, Units.val_one, Int.cast_one, map_one, one_pow, one_mul,
      layerCycChar_layerRestrictE, New.cyclotomicCharMod_prime_pow_eq]
    change (πO (((PadicInt.toZModPow b (New.cyclotomicChar New.Ω ℓ g₀).val).val : ℕ) : O)) ^ e =
      πO (algebraMap ℤ_[ℓ] O ((New.cyclotomicChar New.Ω ℓ g₀).val ^ e))
    rw [map_pow (algebraMap ℤ_[ℓ] O), map_pow πO]
    congr 1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hker : PadicInt.toZModPow b
        (((PadicInt.toZModPow b (New.cyclotomicChar New.Ω ℓ g₀).val).val : ℤ_[ℓ]) -
          (New.cyclotomicChar New.Ω ℓ g₀).val) = 0 := by
      rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow b).le hker)
    refine ⟨algebraMap ℤ_[ℓ] O w, ?_⟩
    have h1 := congrArg (algebraMap ℤ_[ℓ] O) hw
    rw [map_sub, map_natCast, map_mul, map_pow, map_natCast] at h1
    exact h1
  let β : R →+* S_b := minusGroupRingLift c (locAwayTwoLift h2_Sb) ψ_G hψc
  let _ : Algebra R S_b := β.toAlgebra
  have hgen : ∀ σ : G, ∃ (ε : Bool) (k : ℕ), σ = (if ε then c else 1) * g_H ^ k :=
    exists_cmConj_mul_pow_layerRestrictE ℓ b hg₀
  let e_tensor := baseChangeTensorEquiv c g_H hgen ((ℓ : O) ^ b) a_O h2_Sb ψ_G hψc hψg V
  have hRV_finite : Module.Finite R (R ⊗[MonoidAlgebra ℤ G] V) := by
    let surjR : (V → R) →ₗ[R] (R ⊗[MonoidAlgebra ℤ G] V) :=
      { toFun := fun f ↦ ∑ v : V, (f v) • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] v)
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r f ↦ by simp [Finset.smul_sum, mul_smul] }
    refine Module.Finite.of_surjective surjR fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul r v =>
      refine ⟨Pi.single v r, ?_⟩
      dsimp only [surjR, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single v]
      · rw [Pi.single_eq_same, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      · intro w _ hw
        rw [Pi.single_eq_of_ne hw, TensorProduct.smul_tmul', smul_eq_mul, zero_mul,
          TensorProduct.zero_tmul]
      · exact fun h ↦ absurd (Finset.mem_univ v) h
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨f₁, hf₁⟩ := h₁
      obtain ⟨f₂, hf₂⟩ := h₂
      exact ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩
  have hE3 : algebraMap (MonoidAlgebra ℤ G) R Θ_sharp ∈
      TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] V) 0 :=
    mem_fittingIdeal_of_memFittingIdealZero
      (memFittingIdealZero_congr
        (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
          (rayDualModuleEquivTauCeti F H q))
        hE3_raw)
  have hβ_mem : β (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp) ∈
      Ideal.map πO (TauCeti.fittingIdeal O Q 0) := by
    have h1 : β (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp) ∈
        Ideal.map (algebraMap R S_b) (TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ G] V) 0) :=
      Ideal.mem_map_of_mem β hE3
    rw [← TauCeti.fittingIdeal_baseChange (R ⊗[MonoidAlgebra ℤ G] V) S_b 0,
      TauCeti.fittingIdeal_congr e_tensor 0, TauCeti.fittingIdeal_baseChange Q S_b 0] at h1
    exact h1
  -- Identify `β(Θ_sharp) = πO P_e_O` using Deligne–Ribet mod-`ℓ^b` congruence `hPe_cong`
  let P_e_Zℓ : ℤ_[ℓ] := ⟨(P_e : ℚ_[ℓ]), hPe_int⟩
  let P_e_O : O := algebraMap ℤ_[ℓ] O P_e_Zℓ
  have hβ_eq : β (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp) = πO P_e_O := by
    let S_Zℓ : ℤ_[ℓ] := ∑ σ : G, (Θ_sharp.coeff σ : ℤ_[ℓ]) *
      ((layerEpsChar ℓ b σ : ℤ) : ℤ_[ℓ]) ^ (e + 1) *
      (((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val : ℕ) : ℤ_[ℓ]) ^ e
    have hβ_S : β (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp) =
        πO (algebraMap ℤ_[ℓ] O S_Zℓ) := by
      have hΘ_expand : Θ_sharp = ∑ σ : G, MonoidAlgebra.single σ (Θ_sharp.coeff σ) := by
        ext σ; simp [MonoidAlgebra.coeff_sum]
      conv_lhs => rw [hΘ_expand, map_sum, map_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [algebraMap_minusGroupRing_single, minusGroupRingLift_mk_single]
      have hloc : locAwayTwoLift h2_Sb ((Θ_sharp.coeff σ : ℤ) : Localization.Away (2 : ℤ)) =
          ((Θ_sharp.coeff σ : ℤ) : S_b) := by
        simp
      rw [hloc]
      dsimp only [ψ_G, zmodToSb', RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      simp only [map_mul, map_pow, map_intCast, map_natCast, mul_assoc]
    have hnorm_diff : ‖((S_Zℓ - P_e_Zℓ : ℤ_[ℓ]) : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(b : ℤ)) := by
      have hcoe : ((S_Zℓ - P_e_Zℓ : ℤ_[ℓ]) : ℚ_[ℓ]) =
          (∑ σ : G, (Θ_sharp.coeff σ : ℚ_[ℓ]) *
            ((layerEpsChar ℓ b σ : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
            (((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e) - (P_e : ℚ_[ℓ]) := by
        change PadicInt.Coe.ringHom (S_Zℓ - P_e_Zℓ) = _
        simp only [S_Zℓ, map_sub, map_sum, map_mul, map_pow, map_intCast, map_natCast]
        rfl
      rw [hcoe]
      exact hPe_cong
    have hcong_dvd : (ℓ : ℤ_[ℓ]) ^ b ∣ S_Zℓ - P_e_Zℓ := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]
      exact hnorm_diff
    rw [hβ_S, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    obtain ⟨w, hw⟩ := hcong_dvd
    refine ⟨algebraMap ℤ_[ℓ] O w, ?_⟩
    have h1 := congrArg (algebraMap ℤ_[ℓ] O) hw
    rw [map_sub, map_mul, map_pow, map_natCast] at h1
    exact h1
  rw [hβ_eq] at hβ_mem
  -- Step 9: Compare `addVal O P_e_O ≤ addVal O Y_e < addVal O (ℓ^b)` and conclude!
  have hPe_dvd_Y : P_e_Zℓ ∣ (Y_e : ℤ_[ℓ]) := by
    have hPe_neQ : (P_e : ℚ_[ℓ]) ≠ 0 := Rat.cast_ne_zero.mpr hPe_ne
    have hY_neQ : (Y_e : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hY_pos.ne'
    have hnorm_div : ‖(Y_e : ℚ_[ℓ]) / (P_e : ℚ_[ℓ])‖ ≤ 1 := by
      rw [norm_div, Padic.norm_eq_zpow_neg_valuation hY_neQ,
        Padic.norm_eq_zpow_neg_valuation hPe_neQ,
        Padic.valuation_natCast, Padic.valuation_ratCast,
        ← zpow_sub₀ (by exact_mod_cast hℓ.ne_zero : (ℓ : ℝ) ≠ 0), sub_neg_eq_add]
      have hmult : (multiplicity ℓ Y_e : ℤ) = (padicValNat ℓ Y_e : ℤ) := by
        rw [Nat.padicValNat_def]
      have hexp : -(multiplicity ℓ Y_e : ℤ) + padicValRat ℓ P_e ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by exact_mod_cast hℓ.one_lt.le) hexp
    refine ⟨⟨(Y_e : ℚ_[ℓ]) / (P_e : ℚ_[ℓ]), hnorm_div⟩, ?_⟩
    apply Subtype.ext
    change (Y_e : ℚ_[ℓ]) = (P_e : ℚ_[ℓ]) * ((Y_e : ℚ_[ℓ]) / (P_e : ℚ_[ℓ]))
    rw [mul_div_cancel₀ _ hPe_neQ]
  have haddVal_Pe_le_Y : IsDiscreteValuationRing.addVal O P_e_O ≤
      IsDiscreteValuationRing.addVal O (Y_e : O) := by
    refine IsDiscreteValuationRing.addVal_le_iff_dvd.mpr ?_
    simpa [P_e_O, map_natCast] using map_dvd (algebraMap ℤ_[ℓ] O) hPe_dvd_Y
  have haddVal_Y_lt_b : IsDiscreteValuationRing.addVal O (Y_e : O) <
      IsDiscreteValuationRing.addVal O ((ℓ : O) ^ b) := by
    have hℓ_addVal_pos : (0 : ℕ∞) < IsDiscreteValuationRing.addVal O (ℓ : O) := by
      have hℓ_not_unit : ¬ IsUnit (ℓ : O) := fun hu ↦ by
        let ι := Module.Free.ChooseBasisIndex ℤ_[ℓ] O
        have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ_[ℓ] O
        let bO : Module.Basis ι ℤ_[ℓ] O := Module.Free.chooseBasis ℤ_[ℓ] O
        obtain ⟨u, hu'⟩ := hu
        have hex : ∃ i : ι, bO.coord i 1 ≠ 0 := by
          by_contra hall0; push Not at hall0
          have h0 : (1 : O) = 0 := by
            rw [← bO.sum_repr (1 : O)]
            exact Finset.sum_eq_zero fun i _ ↦ by rw [← bO.coord_apply, hall0 i, zero_smul]
          exact one_ne_zero h0
        obtain ⟨i, hi⟩ := hex
        let k : ℕ := (bO.coord i 1).valuation + 1
        have h1_pow : (1 : O) = ((ℓ : ℤ_[ℓ]) ^ k) • (((u⁻¹ ^ k : Oˣ) : O)) := by
          rw [Algebra.smul_def, map_pow, map_natCast, ← hu', ← Units.val_pow_eq_pow_val,
            ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
        have hdvd : (ℓ : ℤ_[ℓ]) ^ k ∣ bO.coord i 1 := by
          have := congrArg (bO.coord i) h1_pow
          rw [LinearMap.map_smul, smul_eq_mul] at this
          exact ⟨bO.coord i ((u⁻¹ ^ k : Oˣ) : O), this⟩
        have hnorm := (PadicInt.norm_le_pow_iff_mem_span_pow (bO.coord i 1) k).mpr
          (Ideal.mem_span_singleton.mpr hdvd)
        have hle := (PadicInt.norm_le_pow_iff_le_valuation (bO.coord i 1) hi k).mp hnorm
        omega
      exact pos_iff_ne_zero.mpr (mt IsDiscreteValuationRing.addVal_eq_zero_iff.mp hℓ_not_unit)
    have hℓ_addVal_ne_top : IsDiscreteValuationRing.addVal O (ℓ : O) ≠ ⊤ :=
      mt IsDiscreteValuationRing.addVal_eq_top_iff.mp (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    have hY_val_eq : IsDiscreteValuationRing.addVal O (Y_e : O) =
        (padicValNat ℓ Y_e) • IsDiscreteValuationRing.addVal O (ℓ : O) := by
      let mY : ℕ := Y_e / ℓ ^ padicValNat ℓ Y_e
      have hY_fac : Y_e = ℓ ^ padicValNat ℓ Y_e * mY := by
        dsimp only [mY]
        rw [Nat.padicValNat_def]
        exact (Nat.mul_div_cancel' (pow_multiplicity_dvd ℓ Y_e)).symm
      have hmY_not_dvd : ¬ ℓ ∣ mY := fun h ↦ by
        have hdvd : ℓ ^ (padicValNat ℓ Y_e + 1) ∣ Y_e := by
          conv_rhs => rw [hY_fac]
          rw [pow_succ]
          exact mul_dvd_mul_left _ h
        have hle := (multiplicity_dvd_iff_le hY_pos.ne').mp hdvd
        rw [Nat.padicValNat_def] at hle
        omega
      have hmY_unitZ : IsUnit (mY : ℤ_[ℓ]) :=
        PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
          (hℓ.coprime_iff_not_dvd.mpr hmY_not_dvd))
      have hmY_unitO : IsUnit (mY : O) := by
        convert hmY_unitZ.map (algebraMap ℤ_[ℓ] O); simp
      conv_lhs => rw [hY_fac]
      rw [Nat.cast_mul, Nat.cast_pow, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_pow,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hmY_unitO, add_zero]
    rw [hY_val_eq, IsDiscreteValuationRing.addVal_pow]
    obtain ⟨v0, hv0⟩ := ENat.ne_top_iff_exists.mp hℓ_addVal_ne_top
    rw [← hv0] at hℓ_addVal_pos ⊢
    have hv0_pos : 0 < v0 := by exact_mod_cast hℓ_addVal_pos
    rw [nsmul_eq_mul, nsmul_eq_mul, ← ENat.natCast_mul, ← ENat.natCast_mul]
    exact_mod_cast Nat.mul_lt_mul_of_pos_right (by omega : padicValNat ℓ Y_e < b) hv0_pos
  have hlen_Q_le : Module.length O Q ≤ IsDiscreteValuationRing.addVal O P_e_O :=
    length_le_addVal_of_mem_map_fittingIdeal hQ_tors hβ_mem
      (lt_of_le_of_lt haddVal_Pe_le_Y haddVal_Y_lt_b)
  calc Module.length O (shaOdd ℓ E O e ν)
      ≤ Module.length O (LinearMap.ker T) := Module.length_le_of_injective Φ hΦ_inj
    _ = Module.length O Q := length_ker_eq_length_coker hN_len_ne_top T
    _ ≤ IsDiscreteValuationRing.addVal O P_e_O := hlen_Q_le
    _ ≤ IsDiscreteValuationRing.addVal O (Y_e : O) := haddVal_Pe_le_Y

end Lib.BrumerStark
