module

public import Lib.LFunctions.Dedekind
public import Lib.LFunctions.Hecke
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.Frobenius
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain Filter Set IntermediateField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.LFunctions
open scoped NumberField Topology BigOperators IsMulCommutative Pointwise nonZeroDivisors
  AdicCompletionExtension

namespace New.Tower

/-! ### Part 1: Finite abelian group local Euler polynomial identity -/

/-- Every finite abelian group `G` has a finite character group `G →* ℂˣ`. -/
instance instFintypeMonoidHomUnitsComplex {G : Type*} [CommGroup G]
    [Finite G] : Fintype (G →* ℂˣ) :=
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : Finite (G →* ℂˣ) :=
    Finite.of_equiv G (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.symm.toEquiv
  Fintype.ofFinite (G →* ℂˣ)

/-- Bijection between `Fin f` and `rootsOfUnity f ℂ` via `k ↦ exp (2πi k / f)`. -/
private def rootsOfUnityComplexEquiv {f : ℕ} (hf : 0 < f) : Fin f ≃ rootsOfUnity f ℂ :=
  have : NeZero f := ⟨hf.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * I / f)
  have hζ : IsPrimitiveRoot ζ f := Complex.isPrimitiveRoot_exp f hf.ne'
  have hζ_mem : ∀ k : Fin f, (Units.mk0 (ζ ^ k.val) (pow_ne_zero _ (hζ.ne_zero hf.ne'))) ∈
      rootsOfUnity f ℂ := fun k ↦ by
    rw [_root_.mem_rootsOfUnity]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← pow_mul, mul_comm k.val f, pow_mul, hζ.pow_eq_one, one_pow]
  Equiv.ofBijective
    (fun k ↦ ⟨Units.mk0 (ζ ^ k.val) (pow_ne_zero _ (hζ.ne_zero hf.ne')), hζ_mem k⟩)
    ⟨fun k₁ k₂ h ↦ by
      have hval : ζ ^ k₁.val = ζ ^ k₂.val :=
        congrArg (fun u : rootsOfUnity f ℂ ↦ ((u : ℂˣ) : ℂ)) h
      exact Fin.ext (hζ.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr k₁.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr k₂.isLt)) hval),
    fun ⟨u, hu⟩ ↦ by
      rw [_root_.mem_rootsOfUnity] at hu
      have hpow : ((u : ℂˣ) : ℂ) ^ f = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
      obtain ⟨k, hk, hkeq⟩ := hζ.eq_pow_of_pow_eq_one hpow
      exact ⟨⟨k, hk⟩, Subtype.ext (Units.ext hkeq)⟩⟩

private theorem prod_one_sub_rootsOfUnity_mul {f : ℕ} (hf : 0 < f) (T : ℂ) :
    let _ : Fintype (rootsOfUnity f ℂ) := Fintype.ofEquiv (Fin f) (rootsOfUnityComplexEquiv hf)
    ∏ u : rootsOfUnity f ℂ, (1 - ((u : ℂˣ) : ℂ) * T) = 1 - T ^ f := by
  intro _
  classical
  have : NeZero f := ⟨hf.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * I / f)
  have hζ : IsPrimitiveRoot ζ f := Complex.isPrimitiveRoot_exp f hf.ne'
  rw [← Fintype.prod_equiv (rootsOfUnityComplexEquiv hf)
    (fun k ↦ 1 - ζ ^ k.val * T) (fun u ↦ 1 - ((u : ℂˣ) : ℂ) * T) (fun _ ↦ rfl)]
  by_cases hT : T = 0
  · subst hT
    simp [zero_pow hf.ne']
  · let P : Polynomial ℂ := Polynomial.X ^ f - 1
    let Q : Polynomial ℂ := ∏ k : Fin f, (Polynomial.X - Polynomial.C (ζ ^ k.val))
    have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
    have hPmonic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hf.ne'
    have hQdeg : Q.natDegree = f := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hPdeg : P.natDegree = f := by
      simpa [P, map_one] using Polynomial.natDegree_X_pow_sub_C (n := f) (1 : ℂ)
    have hQdvdP : Q ∣ P := by
      refine Finset.prod_dvd_of_coprime ?_ fun k _ ↦ ?_
      · intro i _ j _ hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ ?_))
        exact hij (Fin.ext (hζ.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) h))
      · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
        rw [← pow_mul, mul_comm k.val f, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have hPQ : P = Q := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hQmonic hPmonic hQdvdP
      (by rw [hQdeg, hPdeg])
    have hev := congrArg (Polynomial.eval T⁻¹) hPQ.symm
    simp only [P, Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hev
    have hmul : (∏ _k : Fin f, T) * (∏ k : Fin f, (T⁻¹ - ζ ^ k.val)) = T ^ f * (T⁻¹ ^ f - 1) := by
      rw [← hev, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.prod_mul_distrib] at hmul
    have hLHS : ∏ k : Fin f, T * (T⁻¹ - ζ ^ k.val) = ∏ k : Fin f, (1 - ζ ^ k.val * T) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ hT, mul_comm T]
    have hRHS : T ^ f * (T⁻¹ ^ f - 1) = 1 - T ^ f := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hT, one_pow]
    rw [hLHS, hRHS] at hmul
    exact hmul

/-- For a finite abelian group `Q`, an element `x ∈ Q`, and any `T ∈ ℂ`,
`∏_{ψ : Q →* ℂˣ} (1 - ψ(x) T) = (1 - T^{ord(x)})^{|Q| / ord(x)}`. -/
private theorem prod_one_sub_char_eval_mul {Q : Type*} [CommGroup Q] [Fintype Q]
    (x : Q) (T : ℂ) :
    ∏ ψ : Q →* ℂˣ, (1 - (ψ x : ℂ) * T) = (1 - T ^ orderOf x) ^ (Fintype.card Q / orderOf x) := by
  classical
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let f := orderOf x
  have hf : 0 < f := orderOf_pos x
  have : NeZero f := ⟨hf.ne'⟩
  let _ : Fintype (rootsOfUnity f ℂ) := Fintype.ofEquiv (Fin f) (rootsOfUnityComplexEquiv hf)
  let ev : (Q →* ℂˣ) →* rootsOfUnity f ℂ :=
    { toFun := fun ψ ↦ ⟨ψ x, by
        rw [_root_.mem_rootsOfUnity, ← map_pow, pow_orderOf_eq_one, map_one]⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  have hev_surj : Function.Surjective ev := by
    intro ⟨u, hu⟩
    rw [_root_.mem_rootsOfUnity] at hu
    let p : Multiplicative ℤ →* Subgroup.zpowers x :=
      { toFun := fun k ↦ ⟨x ^ k.toAdd, Subgroup.mem_zpowers_iff.mpr ⟨k.toAdd, rfl⟩⟩
        map_one' := Subtype.ext (zpow_zero x)
        map_mul' := fun a b ↦ Subtype.ext (zpow_add x a.toAdd b.toAdd) }
    have hp_surj : Function.Surjective p := by
      rintro ⟨y, hy⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ⟨Multiplicative.ofAdd k, Subtype.ext rfl⟩
    let q : Multiplicative ℤ →* ℂˣ :=
      { toFun := fun k ↦ u ^ k.toAdd
        map_one' := zpow_zero u
        map_mul' := fun a b ↦ zpow_add u a.toAdd b.toAdd }
    have hker : p.ker ≤ q.ker := by
      intro k hk
      rw [MonoidHom.mem_ker] at hk ⊢
      have hxk : x ^ k.toAdd = 1 := congrArg Subtype.val hk
      obtain ⟨m, hm⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hxk
      show u ^ k.toAdd = 1
      rw [hm, zpow_mul, zpow_natCast, hu, one_zpow]
    let φ : Subgroup.zpowers x →* ℂˣ :=
      (QuotientGroup.lift p.ker q hker).comp
        (QuotientGroup.quotientKerEquivOfSurjective p hp_surj).symm.toMonoidHom
    have hφx : φ ⟨x, Subgroup.mem_zpowers x⟩ = u := by
      have h1 : (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x) = p (Multiplicative.ofAdd (1 : ℤ)) :=
        Subtype.ext (zpow_one x).symm
      rw [h1]
      change QuotientGroup.lift p.ker q hker
        ((QuotientGroup.quotientKerEquivOfSurjective p hp_surj).symm (p (Multiplicative.ofAdd (1 : ℤ)))) = u
      have h2 : (QuotientGroup.quotientKerEquivOfSurjective p hp_surj).symm
          (p (Multiplicative.ofAdd (1 : ℤ))) = QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ)) := by
        apply (QuotientGroup.quotientKerEquivOfSurjective p hp_surj).injective
        simp
      rw [h2]
      simp [q]
    obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective (G := Q) (M := ℂ) (Subgroup.zpowers x) φ
    refine ⟨ψ, Subtype.ext ?_⟩
    have := DFunLike.congr_fun hψ ⟨x, Subgroup.mem_zpowers x⟩
    simpa [ev, hφx] using this
  have hcard_roots : Fintype.card (rootsOfUnity f ℂ) = f := by
    rw [← Fintype.card_congr (rootsOfUnityComplexEquiv hf), Fintype.card_fin]
  have hcard_dual : Fintype.card (Q →* ℂˣ) = Fintype.card Q := by
    simpa only [Nat.card_eq_fintype_card] using
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ
  have hcard_ker : Fintype.card ev.ker = Fintype.card Q / f := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ev.ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_dual,
      Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective ev hev_surj).toEquiv,
      hcard_roots] at hmul
    exact Nat.eq_div_of_mul_eq_right hf.ne' hmul.symm
  have hfiber_card (u : rootsOfUnity f ℂ) :
      (Finset.univ.filter fun ψ : Q →* ℂˣ ↦ ev ψ = u).card = Fintype.card Q / f := by
    obtain ⟨ψ₀, rfl⟩ := hev_surj u
    rw [← hcard_ker, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨ψ, hψ⟩ ↦ ⟨ψ * ψ₀⁻¹, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hψ).2, mul_inv_cancel]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k * ψ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul]⟩⟩
        left_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext (inv_mul_cancel_right ψ ψ₀)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (mul_inv_cancel_right k ψ₀) }
  rw [← Finset.prod_fiberwise_of_maps_to (g := ev) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hinner : ∀ u : rootsOfUnity f ℂ,
      (∏ ψ ∈ Finset.univ.filter (fun ψ ↦ ev ψ = u), (1 - (ψ x : ℂ) * T)) =
        (1 - ((u : ℂˣ) : ℂ) * T) ^ (Fintype.card Q / f) := fun u ↦ by
    calc ∏ ψ ∈ Finset.univ.filter (fun ψ ↦ ev ψ = u), (1 - (ψ x : ℂ) * T)
        = ∏ _ψ ∈ Finset.univ.filter (fun ψ ↦ ev ψ = u), (1 - ((u : ℂˣ) : ℂ) * T) :=
          Finset.prod_congr rfl fun ψ hψ ↦ by
            have h := congrArg (fun w : rootsOfUnity f ℂ ↦ ((w : ℂˣ) : ℂ))
              (Finset.mem_filter.mp hψ).2
            simpa [ev] using congrArg (fun z : ℂ ↦ 1 - z * T) h
      _ = (1 - ((u : ℂˣ) : ℂ) * T) ^ (Finset.univ.filter (fun ψ : Q →* ℂˣ ↦ ev ψ = u)).card :=
          Finset.prod_const _
      _ = (1 - ((u : ℂˣ) : ℂ) * T) ^ (Fintype.card Q / f) := by rw [hfiber_card u]
  rw [Finset.prod_congr rfl fun u _ ↦ hinner u, Finset.prod_pow,
    prod_one_sub_rootsOfUnity_mul hf T]

/-! ### Part 2: Pulling back Galois characters to finite-order Hecke characters -/

/-- Pull back a Galois character `ρ : Gal(L/K) →* ℂˣ` of a finite abelian extension `L/K` along
the global Artin map `ideleClassArtinMap K L` to a continuous finite-order Mathlib Hecke character. -/
def galCharToHecke (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (ρ : Gal(L/K) →* ℂˣ) :
    NumberField.HeckeCharacter (𝓞 K) K where
  toFun c := (ρ (ideleClassArtinMap K L c) : ℂ)
  map_one' := by simp
  map_mul' x y := by simp
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun c ↦ ?_
    let N := (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range
    have hopen : IsOpen (N : Set (IdeleClassGroup (𝓞 K) K)) := isOpen_range_ideleClassNormMap K L
    have hU : IsOpen ((c * ·) '' (N : Set (IdeleClassGroup (𝓞 K) K))) :=
      (isOpenMap_mul_left c) _ hopen
    have hcU : c ∈ (c * ·) '' (N : Set (IdeleClassGroup (𝓞 K) K)) := ⟨1, N.one_mem, mul_one c⟩
    refine (continuousAt_const (y := (ρ (ideleClassArtinMap K L c) : ℂ))).congr ?_
    filter_upwards [hU.mem_nhds hcU] with y hy
    rcases hy with ⟨n, hn, rfl⟩
    have hn_ker : ideleClassArtinMap K L n = 1 := by
      rw [← MonoidHom.mem_ker, ker_ideleClassArtinMap]
      exact hn
    simp [map_mul, hn_ker]

@[simp]
theorem galCharToHecke_apply (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (ρ : Gal(L/K) →* ℂˣ) (c : IdeleClassGroup (𝓞 K) K) :
    galCharToHecke K L ρ c = (ρ (ideleClassArtinMap K L c) : ℂ) :=
  rfl

theorem galCharToHecke_isFiniteOrder (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsAbelianGalois K L] (ρ : Gal(L/K) →* ℂˣ) :
    HeckeCharacterIsFiniteOrder (galCharToHecke K L ρ) := by
  refine ⟨Nat.card Gal(L/K), Nat.card_pos, fun c ↦ ?_⟩
  rw [galCharToHecke_apply, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
    Units.val_one]

theorem galCharToHecke_one (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    galCharToHecke K L (1 : Gal(L/K) →* ℂˣ) = 1 := by
  ext c
  simp

theorem galCharToHecke_eq_one_iff (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (ρ : Gal(L/K) →* ℂˣ) :
    galCharToHecke K L ρ = 1 ↔ ρ = 1 := by
  constructor
  · intro h
    ext σ
    obtain ⟨c, rfl⟩ := ideleClassArtinMap_surjective K L σ
    have hc := DFunLike.congr_fun h c
    simpa using hc
  · rintro rfl
    exact galCharToHecke_one K L

/-! ### Part 3: Ramification, Frobenius order, and local Euler coefficient matching -/

/-- For a prime `w` of `L` above `v` of `K` and an arithmetic Frobenius `σ ∈ Gal(L/K)` at `w`,
the order of `σ mod I_w` in `Gal(L/K) / I_w` equals the residue degree `f(w | v)`. -/
private theorem orderOf_mk_inertia_eq_inertiaDeg {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    orderOf (QuotientGroup.mk σ : Gal(L/K) ⧸ w.asIdeal.inertia Gal(L/K)) =
      w.asIdeal.inertiaDeg (𝓞 K) := by
  classical
  let Q := w.asIdeal
  let I := Q.inertia Gal(L/K)
  let f := Q.inertiaDeg (𝓞 K)
  let q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K))
  have hunder : Q.under (𝓞 K) = v.asIdeal := (Ideal.over_def Q v.asIdeal).symm
  have : Q.IsMaximal := w.isMaximal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let _ : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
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
  have hqpow_iff : ∀ n : ℕ,
      (QuotientGroup.mk σ : Gal(L/K) ⧸ I) ^ n = 1 ↔ f ∣ n := fun n ↦ by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hmem_iff n
  exact orderOf_eq_iff hf_pos |>.mpr ⟨(hqpow_iff f).mpr dvd_rfl, fun m hmlt hmpos hpow ↦
    Nat.not_dvd_of_pos_of_lt hmpos hmlt ((hqpow_iff m).mp hpow)⟩

/-- Restriction of a Galois automorphism to an intermediate field preserves the arithmetic
Frobenius condition at the contracted prime. -/
private theorem isArithFrobAt_restrictNormalHom {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (E : IntermediateField K L) [IsAbelianGalois K E] (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom E σ) (w.asIdeal.under (𝓞 E)) := by
  intro x
  have hunder : (w.asIdeal.under (𝓞 E)).under (𝓞 K) = w.asIdeal.under (𝓞 K) :=
    Ideal.under_under (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L) w.asIdeal
  rw [hunder, Ideal.mem_under, map_sub, map_pow]
  have hsmul : algebraMap (𝓞 E) (𝓞 L) ((AlgEquiv.restrictNormalHom E σ) • x) =
      σ • (algebraMap (𝓞 E) (𝓞 L) x) := by
    apply Subtype.ext
    change ((AlgEquiv.restrictNormalHom E σ) (x : E) : L) = σ (x : L)
    exact AlgEquiv.restrictNormal_commutes σ E (x : E)
  change algebraMap (𝓞 E) (𝓞 L) ((AlgEquiv.restrictNormalHom E σ) • x) -
      (algebraMap (𝓞 E) (𝓞 L) x) ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) ∈ w.asIdeal
  rw [hsmul]
  exact hσ (algebraMap (𝓞 E) (𝓞 L) x)

/-- For `E = fixedField ρ.ker`, `E / K` is unramified at `w_E = w ∩ 𝓞 E` iff `I_w ≤ ρ.ker`. -/
private theorem isUnramifiedAt_fixedField_iff_inertia_le {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (ρ : Gal(L/K) →* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) (w.asIdeal.under (𝓞 (fixedField ρ.ker))) ↔
      w.asIdeal.inertia Gal(L/K) ≤ ρ.ker := by
  let E := fixedField ρ.ker
  have : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E L
  have : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  have : NumberField E := NumberField.of_intermediateField E
  let Q := w.asIdeal
  let QE := Q.under (𝓞 E)
  have : QE.IsPrime := Ideal.IsPrime.under (𝓞 E) Q
  have : QE.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under_under (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L) Q]
    exact Ideal.over_def Q v.asIdeal
  have : Q.LiesOver QE := ⟨rfl⟩
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) v.asIdeal := inferInstance
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 E) (𝓞 L) QE :=
    Algebra.HasSeparableResidueFieldsAt.tower_top (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L)
      (p := v.asIdeal) (q := QE)
  have htower : QE.ramificationIdx (𝓞 K) * Q.ramificationIdx (𝓞 E) = Q.ramificationIdx (𝓞 K) :=
    (Ideal.ramificationIdx_tower QE Q).symm
  have hcard_KL : Nat.card (Q.inertia Gal(L/K)) = Q.ramificationIdx (𝓞 K) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q Gal(L/K)]
  have hcard_EL : Nat.card (Q.inertia Gal(L/E)) = Q.ramificationIdx (𝓞 E) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn QE Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx QE Q Gal(L/E)]
  let emb : Gal(L/E) ≃* ρ.ker :=
    (IntermediateField.fixingSubgroupEquiv E).symm.trans
      (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField ρ.ker))
  have hemb_mem : ∀ τ : Gal(L/E), τ ∈ Q.inertia Gal(L/E) ↔ (emb τ : Gal(L/K)) ∈ Q.inertia Gal(L/K) := by
    intro τ
    simp only [Ideal.mem_inertia]
    refine forall_congr' fun x ↦ ?_
    have hsmul : τ • x = (emb τ : Gal(L/K)) • x := Subtype.ext rfl
    rw [hsmul]
  have hcard_inter : Nat.card (Q.inertia Gal(L/E)) =
      Nat.card ((Q.inertia Gal(L/K) ⊓ ρ.ker : Subgroup Gal(L/K))) := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨τ, hτ⟩ ↦ ⟨(emb τ : Gal(L/K)), (hemb_mem τ).mp hτ, (emb τ).property⟩
        invFun := fun ⟨σ, hσI, hσK⟩ ↦ ⟨emb.symm ⟨σ, hσK⟩, (hemb_mem _).mpr (by simpa using hσI)⟩
        left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨σ, _, _⟩ ↦ Subtype.ext (by simp) }
  have he_pos : 0 < Q.ramificationIdx (𝓞 E) := Ideal.ramificationIdx_pos (𝓞 E) Q
  rw [← Ideal.ramificationIdx_eq_one_iff]
  constructor
  · intro h1
    rw [h1, one_mul] at htower
    have hcard_eq : Nat.card ((Q.inertia Gal(L/K) ⊓ ρ.ker : Subgroup Gal(L/K))) =
        Nat.card (Q.inertia Gal(L/K)) := by
      rw [← hcard_inter, hcard_EL, htower, hcard_KL]
    have hle : Q.inertia Gal(L/K) ⊓ ρ.ker ≤ Q.inertia Gal(L/K) := inf_le_left
    have heq : Q.inertia Gal(L/K) ⊓ ρ.ker = Q.inertia Gal(L/K) :=
      Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge
    exact inf_eq_left.mp heq
  · intro hle
    have heq : Q.inertia Gal(L/K) ⊓ ρ.ker = Q.inertia Gal(L/K) := inf_eq_left.mpr hle
    have hram_eq : Q.ramificationIdx (𝓞 E) = Q.ramificationIdx (𝓞 K) := by
      rw [← hcard_EL, hcard_inter, heq, hcard_KL]
    rw [hram_eq] at htower
    exact Nat.eq_of_mul_eq_mul_right (hram_eq ▸ he_pos) (by simpa using htower)

/-- `galCharToHecke K L ρ` is unramified at `v` iff the inertia subgroup at `w ∣ v` lies in `ker ρ`. -/
private theorem galCharToHecke_isUnramifiedAt_iff {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (ρ : Gal(L/K) →* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    (galCharToHecke K L ρ).IsUnramifiedAt v ↔ w.asIdeal.inertia Gal(L/K) ≤ ρ.ker := by
  let E := fixedField ρ.ker
  have : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E L
  have : NumberField E := NumberField.of_intermediateField E
  let QE := w.asIdeal.under (𝓞 E)
  have : QE.IsPrime := Ideal.IsPrime.under (𝓞 E) w.asIdeal
  have : QE.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under_under (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L) w.asIdeal]
    exact Ideal.over_def w.asIdeal v.asIdeal
  let wE : HeightOneSpectrum (𝓞 E) := ⟨QE, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot QE⟩
  have : wE.asIdeal.LiesOver v.asIdeal := ‹QE.LiesOver v.asIdeal›
  have := HeightOneSpectrum.isAbelianGalois_adicCompletion v wE
  rw [← isUnramifiedAt_fixedField_iff_inertia_le ρ v w]
  have hcond_zero : (abelianConductor K E).exponent v = 0 ↔ Algebra.IsUnramifiedAt (𝓞 K) QE := by
    rw [exponent_abelianConductor v wE, TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff,
      TauCeti.isUnramified_iff_ramificationIndex_eq_one,
      HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]
  rw [← hcond_zero, ← Nat.le_zero, exponent_abelianConductor_le_iff,
    NumberField.HeckeCharacter.isUnramifiedAt_iff]
  constructor
  · intro hunr u hu
    rw [mem_range_ideleClassNormMap_fixedField_iff K L ρ.ker, MonoidHom.mem_ker]
    rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff] at hu
    have hu_mem : (u : v.adicCompletion K) ∈ v.adicCompletionIntegers K := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, hu]
    have hu_inv_mem : ((u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ v.adicCompletionIntegers K := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
    let u0 : (v.adicCompletionIntegers K)ˣ :=
      ⟨⟨u.1, hu_mem⟩, ⟨u.2, hu_inv_mem⟩, Subtype.ext u.3, Subtype.ext u.4⟩
    have h1 := hunr u0
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
      MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h1
    have hu_unit : IsUnit ((u0 : v.adicCompletionIntegers K) : v.adicCompletion K) :=
      IsUnit.map (v.adicCompletionIntegers K).subtype u0.isUnit
    rw [dite_eq_left hu_unit] at h1
    have hu_eq : hu_unit.unit = u := Units.ext rfl
    rw [hu_eq] at h1
    apply Units.ext
    simpa [galCharToHecke_apply, IdeleClassGroup.ofAdicCompletion_apply] using h1
  · intro hnorm u0
    have hu_unit : IsUnit ((u0 : v.adicCompletionIntegers K) : v.adicCompletion K) :=
      IsUnit.map (v.adicCompletionIntegers K).subtype u0.isUnit
    let u : (v.adicCompletion K)ˣ := hu_unit.unit
    have hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 := by
      rw [HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff]
      have hle1 : Valued.v (u : v.adicCompletion K) ≤ 1 := u0.1.2
      have hle2 : Valued.v ((u : v.adicCompletion K)⁻¹) ≤ 1 := by
        have hinv : (u : v.adicCompletion K)⁻¹ = ((u0.2 : v.adicCompletionIntegers K) : v.adicCompletion K) := by
          apply mul_left_cancel₀ u.ne_zero
          rw [mul_inv_cancel₀ u.ne_zero]
          have hval_inv : ((u0.1 : v.adicCompletionIntegers K) : v.adicCompletion K) *
              ((u0.2 : v.adicCompletionIntegers K) : v.adicCompletion K) = 1 := by
            rw [← Subring.coe_mul, u0.val_inv, Subring.coe_one]
          exact hval_inv.symm
        rw [hinv]
        exact u0.2.2
      rw [map_inv₀] at hle2
      have hge1 : 1 ≤ Valued.v (u : v.adicCompletion K) := by
        have hpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (u : v.adicCompletion K) :=
          pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr u.ne_zero)
        rwa [inv_le_one₀ hpos] at hle2
      exact le_antisymm hle1 hge1
    have hmem := hnorm u hu
    rw [mem_range_ideleClassNormMap_fixedField_iff K L ρ.ker, MonoidHom.mem_ker] at hmem
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
      MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [dite_eq_left hu_unit]
    change (ρ (ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u)) : ℂ) = 1
    rw [IdeleClassGroup.ofAdicCompletion_apply, hmem, Units.val_one]

open Classical in
/-- Exact local Euler coefficient of `galCharToHecke K L ρ` at `v` in terms of arithmetic Frobenius `σ`
at a prime `w` above `v`. -/
private theorem galCharToHecke_coeff_eq {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (ρ : Gal(L/K) →* ℂˣ) (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    {σ : Gal(L/K)} (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    (toAlpogeHecke (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)).coeff v.asIdeal =
      if w.asIdeal.inertia Gal(L/K) ≤ ρ.ker then (ρ σ : ℂ) else 0 := by
  rw [alpogeCoeff_asIdeal_eq, galCharToHecke_isUnramifiedAt_iff ρ v w]
  split_ifs with hI
  · have hunr : (galCharToHecke K L ρ).IsUnramifiedAt v :=
      (galCharToHecke_isUnramifiedAt_iff ρ v w).mpr hI
    let E := fixedField ρ.ker
    have : IsAbelianGalois K E := IsAbelianGalois.tower_bot K E L
    have : NumberField E := NumberField.of_intermediateField E
    let QE := w.asIdeal.under (𝓞 E)
    have : QE.IsPrime := Ideal.IsPrime.under (𝓞 E) w.asIdeal
    have : QE.LiesOver v.asIdeal := by
      constructor
      rw [Ideal.under_under (A := 𝓞 K) (B := 𝓞 E) (C := 𝓞 L) w.asIdeal]
      exact Ideal.over_def w.asIdeal v.asIdeal
    have : Algebra.IsUnramifiedAt (𝓞 K) QE :=
      (isUnramifiedAt_fixedField_iff_inertia_le ρ v w).mpr hI
    have hfrob1 : IsArithFrobAt (𝓞 K) (ideleClassArtinMap K E (primeIdeleClass K v)) QE :=
      ideleClassArtinMap_isArithFrobAt E v QE
    have hfrob2 : IsArithFrobAt (𝓞 K) (AlgEquiv.restrictNormalHom E σ) QE :=
      isArithFrobAt_restrictNormalHom E v w hσ
    have hArtE : ideleClassArtinMap K E (primeIdeleClass K v) = AlgEquiv.restrictNormalHom E σ :=
      NumberField.isArithFrobAt_eq_of_isUnramifiedAt hfrob1 hfrob2
    rw [← algEquivRestrictNormalHom_ideleClassArtinMap (L := L)] at hArtE
    have hdiff : ideleClassArtinMap K L (primeIdeleClass K v) * σ⁻¹ ∈ ρ.ker := by
      rw [← IntermediateField.fixingSubgroup_fixedField ρ.ker, ← IntermediateField.restrictNormalHom_ker,
        MonoidHom.mem_ker, map_mul, map_inv, hArtE, mul_inv_cancel]
    have hρ_eq : ρ (ideleClassArtinMap K L (primeIdeleClass K v)) = ρ σ := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hdiff
      exact hdiff
    obtain ⟨π, hπ_tc, hprime⟩ := exists_isUniformizer_primeIdeleClass_eq K v
    have hπ_val : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
      have h1 := TauCeti.normalizedValuationWithZero_coe (K := v.adicCompletion K) π
      rw [(TauCeti.isUniformizer_def π).mp hπ_tc] at h1
      rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at h1
      have h2 := congrArg Inv.inv h1
      simpa [inv_inv, WithZero.exp_eq_coe_ofAdd] using h2
    have hπ_uni : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).IsUniformizer
        (π : v.adicCompletion K) :=
      TauCeti.isUniformizer_adicCompletion_iff.mpr hπ_val
    rw [hunr.localValue_eq (π : v.adicCompletion K) hπ_uni]
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      MonoidHom.comp_apply, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [dite_eq_left π.isUnit]
    have hπ_eq : π.isUnit.unit = π := Units.ext rfl
    rw [hπ_eq]
    change (ρ (ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π)) : ℂ) = (ρ σ : ℂ)
    rw [← hprime, hρ_eq]
  · rfl

/-! ### Part 4: Local and global Euler product factorization -/

/-- Local Euler factor matching at every finite place `v` of `K` for a finite abelian extension `L/K`. -/
private theorem local_euler_factor_eq {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L), (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ =
      ∏ ρ : Gal(L/K) →* ℂˣ,
        (1 - (toAlpogeHecke (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)).coeff v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
  classical
  obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQ₀lo
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K w.asIdeal w.ne_bot
  let I := w.asIdeal.inertia Gal(L/K)
  let T : ℂ := (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
  let f : ℕ := w.asIdeal.inertiaDeg (𝓞 K)
  let r : ℕ := (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L)).card
  have hLHS : ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L),
      (1 - (Ideal.absNorm Q : ℂ) ^ (-s)) = (1 - T ^ f) ^ r := by
    calc ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L),
            (1 - (Ideal.absNorm Q : ℂ) ^ (-s))
        = ∏ _Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L), (1 - T ^ f) := by
          refine Finset.prod_congr rfl fun Q hQ ↦ ?_
          rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot] at hQ
          have : Q.IsPrime := hQ.1
          have : Q.LiesOver v.asIdeal := hQ.2
          have hfQ : Q.inertiaDeg (𝓞 K) = f :=
            Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal Q w.asIdeal Gal(L/K)
          have hnorm : Ideal.absNorm Q = Ideal.absNorm v.asIdeal ^ f := by
            rw [← hfQ, Ideal.absNorm_pow_inertiaDeg v.asIdeal Q]
          have ha : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := Nat.cast_nonneg _
          have hlog_im : (Complex.log (Ideal.absNorm v.asIdeal : ℂ) * (f : ℂ)).im = 0 := by
            rw [show (Ideal.absNorm v.asIdeal : ℂ) = ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) by norm_cast,
              ← Complex.ofReal_log ha, show (f : ℂ) = ((f : ℝ) : ℂ) by norm_cast,
              ← Complex.ofReal_mul, Complex.ofReal_im]
          have hpow : ((Ideal.absNorm v.asIdeal : ℂ) ^ f) ^ (-s) = T ^ f := by
            rw [← Complex.cpow_natCast,
              ← Complex.cpow_mul (-s)
                (by rw [hlog_im]; linarith [Real.pi_pos])
                (by rw [hlog_im]; linarith [Real.pi_pos]),
              Complex.cpow_nat_mul]
          rw [hnorm, Nat.cast_pow, hpow]
      _ = (1 - T ^ f) ^ r := Finset.prod_const _
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K) (𝓞 L) v.asIdeal := inferInstance
  have hfund : r * Nat.card I * f = Nat.card Gal(L/K) := by
    have h := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := Gal(L/K)) v.asIdeal w.asIdeal
    have hr : (v.asIdeal.primesOver (𝓞 L)).ncard = r := by
      rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot (𝓞 L), Set.ncard_coe_finset]
    simpa only [hr] using h
  have hquot_card : Fintype.card (Gal(L/K) ⧸ I) = r * f := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup I
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hfund
    have hIpos : 0 < Fintype.card I := Fintype.card_pos
    have hmul : Fintype.card (Gal(L/K) ⧸ I) * Fintype.card I = (r * f) * Fintype.card I := by
      linarith [hlag, hfund]
    exact Nat.eq_of_mul_eq_mul_right hIpos hmul
  have hdiv : Fintype.card (Gal(L/K) ⧸ I) / f = r := by
    rw [hquot_card, Nat.mul_div_cancel r (Ideal.inertiaDeg_pos w.asIdeal (𝓞 K))]
  have hRHS : ∏ ρ : Gal(L/K) →* ℂˣ,
      (1 - (toAlpogeHecke (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)).coeff v.asIdeal * T) =
      (1 - T ^ f) ^ r := by
    have hsimp : ∀ ρ : Gal(L/K) →* ℂˣ,
        1 - (toAlpogeHecke (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)).coeff v.asIdeal * T =
          if I ≤ ρ.ker then 1 - (ρ σ : ℂ) * T else 1 := fun ρ ↦ by
      rw [galCharToHecke_coeff_eq ρ v w hσ]
      split_ifs <;> simp
    simp_rw [hsimp, Finset.prod_ite, Finset.prod_const_one, mul_one]
    let e : ((Gal(L/K) ⧸ I) →* ℂˣ) ≃ {ρ : Gal(L/K) →* ℂˣ // I ≤ ρ.ker} :=
      { toFun := fun ψ ↦ ⟨ψ.comp (QuotientGroup.mk' I), fun g hg ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff g).mpr hg, map_one]⟩
        invFun := fun ⟨ρ, hρ⟩ ↦ QuotientGroup.lift I ρ hρ
        left_inv := fun ψ ↦ by ext g; rfl
        right_inv := fun ⟨ρ, _⟩ ↦ Subtype.ext (by ext g; rfl) }
    rw [Finset.prod_subtype (Finset.univ.filter fun ρ : Gal(L/K) →* ℂˣ ↦ I ≤ ρ.ker)
      (fun ρ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
    rw [← Fintype.prod_equiv e (fun ψ ↦ 1 - (ψ (QuotientGroup.mk σ) : ℂ) * T)
      (fun ρ ↦ 1 - (ρ.1 σ : ℂ) * T) (fun _ ↦ rfl)]
    rw [prod_one_sub_char_eval_mul (QuotientGroup.mk σ) T,
      orderOf_mk_inertia_eq_inertiaDeg v w hσ, hdiv]
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, hLHS, hRHS]

/-- **Global Euler product factorization** on the right half-plane `Re s > 1`:
for any finite abelian extension `L/K` of number fields,
`ζ_L(s) = ∏_{ρ : Gal(L/K) →* ℂˣ} L(s, χ_ρ)`. -/
theorem dedekindZeta_eq_prod_heckeLContinued (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏ ρ : Gal(L/K) →* ℂˣ,
        heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) s := by
  classical
  have hL_prod : HasProd (fun w : HeightOneSpectrum (𝓞 L) ↦
      (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta L s) := by
    have h := (1 : GroundTheory.Global.HeckeCharacter L).LFunction_hasProd_all hs
    rw [GroundTheory.Global.HeckeCharacter.LFunction_one] at h
    convert h using 1
    funext w
    rw [GroundTheory.Global.HeckeCharacter.coeff_one w.ne_bot, one_mul]
  let eSigma : (Σ v : HeightOneSpectrum (𝓞 K),
      {Q : Ideal (𝓞 L) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L)}) ≃
      HeightOneSpectrum (𝓞 L) :=
    { toFun := fun ⟨v, ⟨Q, hQ⟩⟩ ↦
        have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 L)).mp hQ
        have := h.1
        have := h.2
        ⟨Q, h.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
      invFun := fun w ↦
        let v : HeightOneSpectrum (𝓞 K) :=
          ⟨w.asIdeal.under (𝓞 K), Ideal.IsPrime.under (𝓞 K) w.asIdeal,
            Ideal.under_ne_bot (𝓞 K) w.ne_bot⟩
        ⟨v, ⟨w.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 L)).mpr
          ⟨w.isPrime, ⟨rfl⟩⟩⟩⟩
      left_inv := fun ⟨v, ⟨Q, hQ⟩⟩ ↦ by
        have h := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 L)).mp hQ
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
  have hLHS : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L),
        (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
      (NumberField.dedekindZeta L s) := by
    refine (eSigma.hasProd_iff.mpr hL_prod).sigma fun v ↦ ?_
    have hprod_eq :
        (∏ c : {Q : Ideal (𝓞 L) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L)},
          (1 - (Ideal.absNorm (eSigma ⟨v, c⟩).asIdeal : ℂ) ^ (-s))⁻¹) =
        ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L),
          (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹ := by
      have hfun : (fun c : {Q : Ideal (𝓞 L) // Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L)} ↦
          (1 - (Ideal.absNorm (eSigma ⟨v, c⟩).asIdeal : ℂ) ^ (-s))⁻¹) =
          fun c ↦ (1 - (Ideal.absNorm c.1 : ℂ) ^ (-s))⁻¹ := by
        funext ⟨Q, hQ⟩; rfl
      rw [hfun, Finset.univ_eq_attach]
      exact Finset.prod_attach (IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L))
        (fun Q ↦ (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹)
    rw [← hprod_eq]
    exact hasProd_fintype _
  have hRHS : HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ ρ : Gal(L/K) →* ℂˣ,
        (1 - (toAlpogeHecke (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)).coeff v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
      (∏ ρ : Gal(L/K) →* ℂˣ,
        heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) s) := by
    have h := hasProd_prod (s := (Finset.univ : Finset (Gal(L/K) →* ℂˣ))) fun ρ _ ↦ by
      have hp := (toAlpogeHecke (galCharToHecke K L ρ)
        (galCharToHecke_isFiniteOrder K L ρ)).LFunction_hasProd_all hs
      rwa [← (toAlpogeHecke (galCharToHecke K L ρ)
        (galCharToHecke_isFiniteOrder K L ρ)).continuedLFunction_eq hs] at hp
    exact h
  have heq_fun : (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ Q ∈ IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 L),
        (1 - (Ideal.absNorm Q : ℂ) ^ (-s))⁻¹) =
    (fun v : HeightOneSpectrum (𝓞 K) ↦
      ∏ ρ : Gal(L/K) →* ℂˣ,
        (1 - (toAlpogeHecke (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)).coeff v.asIdeal *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) :=
    funext fun v ↦ local_euler_factor_eq v s
  rw [heq_fun] at hLHS
  exact hLHS.unique hRHS

/-! ### Part 5: Analytic continuation, quotient factorization, and `order_dedekindZetaC_eq_sum` -/

/-- The trivial Hecke character's `heckeLContinued` agrees with `TauCeti.LFunctions.dedekindZetaC`
on `ℂ \ {1}`. -/
theorem heckeLContinued_one_eq_dedekindZetaC (K : Type) [Field K] [NumberField K]
    (h1 : HeckeCharacterIsFiniteOrder (1 : NumberField.HeckeCharacter (𝓞 K) K))
    {s : ℂ} (hs : s ≠ 1) :
    heckeLContinued (1 : NumberField.HeckeCharacter (𝓞 K) K) h1 s =
      TauCeti.LFunctions.dedekindZetaC K s := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hz : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hgerm : heckeLContinued (1 : NumberField.HeckeCharacter (𝓞 K) K) h1 =ᶠ[𝓝 (2 : ℂ)]
      TauCeti.LFunctions.dedekindZetaC K := by
    have hhp : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hhp.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz
    rw [heckeLContinued, (toAlpogeHecke 1 h1).continuedLFunction_eq hz, toAlpogeHecke_one,
      GroundTheory.Global.HeckeCharacter.LFunction_one,
      (dedekindZeta_hasContinuation K).2 z hz]
  exact ((heckeLContinued_differentiableOn 1 h1).analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    ((dedekindZeta_hasContinuation K).1.analyticOnNhd hopen) hconn hz hgerm
    (mem_compl_singleton_iff.mpr hs)

/-- **Analytic factorization on `ℂ \ {1}`:** for any finite abelian extension `L/K`,
`dedekindZetaC L s = ∏_{ρ : Gal(L/K) →* ℂˣ} heckeLContinued (galCharToHecke K L ρ) _ s` for all `s ≠ 1`. -/
theorem dedekindZetaC_eq_prod_heckeLContinued (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {s : ℂ} (hs : s ≠ 1) :
    TauCeti.LFunctions.dedekindZetaC L s =
      ∏ ρ : Gal(L/K) →* ℂˣ,
        heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) s := by
  classical
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hz : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hprod_diff : DifferentiableOn ℂ
      (fun z ↦ ∏ ρ : Gal(L/K) →* ℂˣ,
        heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) z)
      ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.fun_finsetProd fun ρ _ ↦
      heckeLContinued_differentiableOn (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)
  have hgerm : TauCeti.LFunctions.dedekindZetaC L =ᶠ[𝓝 (2 : ℂ)]
      (fun z ↦ ∏ ρ : Gal(L/K) →* ℂˣ,
        heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) z) := by
    have hhp : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hhp.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with z hz
    rw [(dedekindZeta_hasContinuation L).2 z hz]
    exact dedekindZeta_eq_prod_heckeLContinued K L hz
  exact ((dedekindZeta_hasContinuation L).1.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hprod_diff.analyticOnNhd hopen) hconn hz hgerm (mem_compl_singleton_iff.mpr hs)

/-- **Quotient factorization:** for any finite abelian extension `L/K`, `ζ_L / ζ_K` factors as
the finite product of the entire L-functions `L(s, χ_ρ)` over all nontrivial characters `ρ ≠ 1`. -/
theorem dedekindZetaC_eq_mul_prod_nontrivial (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, s ≠ 1 → TauCeti.LFunctions.dedekindZetaC L s =
        TauCeti.LFunctions.dedekindZetaC K s * g s) ∧
      (∀ s : ℂ, g s =
        ∏ ρ ∈ (Finset.univ : Finset (Gal(L/K) →* ℂˣ)).erase 1,
          heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) s) := by
  classical
  refine ⟨fun s ↦ ∏ ρ ∈ (Finset.univ : Finset (Gal(L/K) →* ℂˣ)).erase 1,
      heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) s, ?_, ?_,
    fun _ ↦ rfl⟩
  · exact Differentiable.fun_finsetProd fun ρ hρ ↦
      heckeLContinued_differentiable _ _ (by
        rw [Ne, galCharToHecke_eq_one_iff]
        exact (Finset.mem_erase.mp hρ).1)
  · intro s hs
    rw [dedekindZetaC_eq_prod_heckeLContinued K L hs,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(L/K) →* ℂˣ))]
    congr 1
    have h1 : galCharToHecke K L (1 : Gal(L/K) →* ℂˣ) = 1 := galCharToHecke_one K L
    have hfin1 : HeckeCharacterIsFiniteOrder (1 : NumberField.HeckeCharacter (𝓞 K) K) :=
      h1 ▸ galCharToHecke_isFiniteOrder K L 1
    have heq : heckeLContinued (galCharToHecke K L 1) (galCharToHecke_isFiniteOrder K L 1) s =
        heckeLContinued (1 : NumberField.HeckeCharacter (𝓞 K) K) hfin1 s := by
      congr 1
    rw [heq, heckeLContinued_one_eq_dedekindZetaC K hfin1 hs]

/-- Every `heckeLContinued χ hχ` (for finite-order `χ`) is meromorphic at every `s : ℂ`. -/
theorem meromorphicAt_heckeLContinued {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) (s : ℂ) :
    MeromorphicAt (heckeLContinued χ hχ) s := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    refine (TauCeti.LFunctions.meromorphic_dedekindZetaC K s).congr ?_
    have hmem : ({1}ᶜ : Set ℂ) ∈ 𝓝[≠] s := by
      by_cases hs : s = 1
      · subst hs; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hs)
    filter_upwards [hmem] with z hz
    exact (heckeLContinued_one_eq_dedekindZetaC K hχ (mem_compl_singleton_iff.mp hz)).symm
  · exact ((heckeLContinued_differentiable χ hχ hχ1).analyticAt s).meromorphicAt

/-- **I4 Export (`order_dedekindZetaC_eq_sum`):** For any finite abelian extension `L/K` of number
fields and every `s : ℂ`, the meromorphic order of `ζ_L` at `s` equals the sum of the meromorphic
orders of the continued Hecke L-functions `L(s, χ_ρ)` over `ρ : Gal(L/K) →* ℂˣ`. -/
theorem order_dedekindZetaC_eq_sum (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] (s : ℂ) :
    meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC L) s =
      ∑ ρ : Gal(L/K) →* ℂˣ,
        meromorphicOrderAt
          (heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)) s := by
  classical
  have hmem : ({1}ᶜ : Set ℂ) ∈ 𝓝[≠] s := by
    by_cases hs : s = 1
    · subst hs; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hs)
  have hcongr : TauCeti.LFunctions.dedekindZetaC L =ᶠ[𝓝[≠] s]
      (fun z ↦ ∏ ρ : Gal(L/K) →* ℂˣ,
        heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) z) := by
    filter_upwards [hmem] with z hz
    exact dedekindZetaC_eq_prod_heckeLContinued K L (mem_compl_singleton_iff.mp hz)
  rw [meromorphicOrderAt_congr hcongr]
  exact meromorphicOrderAt_fun_prod fun ρ _ ↦
    meromorphicAt_heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ) s

/-- Away from `s = 1`, `analyticOrderNatAt` of `dedekindZetaC L` equals the sum of
`analyticOrderNatAt` of `heckeLContinued (galCharToHecke K L ρ)`. -/
theorem analyticOrderNatAt_dedekindZetaC_eq_sum (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {s : ℂ} (hs : s ≠ 1) :
    analyticOrderNatAt (TauCeti.LFunctions.dedekindZetaC L) s =
      ∑ ρ : Gal(L/K) →* ℂˣ,
        analyticOrderNatAt
          (heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)) s := by
  classical
  have hord := order_dedekindZetaC_eq_sum K L s
  have hL_an : AnalyticAt ℂ (TauCeti.LFunctions.dedekindZetaC L) s :=
    TauCeti.LFunctions.analyticAt_dedekindZetaC L hs
  have hL_ne : meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC L) s ≠ ⊤ :=
    TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_ne_top L s
  have hρ_an : ∀ ρ : Gal(L/K) →* ℂˣ,
      AnalyticAt ℂ (heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)) s :=
    fun ρ ↦ (heckeLContinued_differentiableOn _ _).analyticAt
      (isOpen_compl_singleton.mem_nhds hs)
  have hρ_ne : ∀ ρ : Gal(L/K) →* ℂˣ,
      meromorphicOrderAt
        (heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)) s ≠ ⊤ := by
    intro ρ htop
    rw [WithTop.sum_eq_top.mpr ⟨ρ, Finset.mem_univ ρ, htop⟩] at hord
    exact hL_ne hord
  have hL_eq : meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC L) s =
      ((analyticOrderNatAt (TauCeti.LFunctions.dedekindZetaC L) s : ℤ) : WithTop ℤ) := by
    rw [hL_an.meromorphicOrderAt_eq]
    have hnat_ne : analyticOrderAt (TauCeti.LFunctions.dedekindZetaC L) s ≠ ⊤ := by
      intro h; rw [hL_an.meromorphicOrderAt_eq, h] at hL_ne; exact hL_ne rfl
    rw [← ENat.natCast_toNat hnat_ne]
    rfl
  have hρ_eq : ∀ ρ : Gal(L/K) →* ℂˣ,
      meromorphicOrderAt
        (heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)) s =
      ((analyticOrderNatAt
        (heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)) s : ℤ) :
        WithTop ℤ) := fun ρ ↦ by
    rw [(hρ_an ρ).meromorphicOrderAt_eq]
    have hnat_ne : analyticOrderAt
        (heckeLContinued (galCharToHecke K L ρ) (galCharToHecke_isFiniteOrder K L ρ)) s ≠ ⊤ := by
      intro h
      have hne := hρ_ne ρ
      rw [(hρ_an ρ).meromorphicOrderAt_eq, h] at hne
      exact hne rfl
    rw [← ENat.natCast_toNat hnat_ne]
    rfl
  rw [hL_eq] at hord
  simp_rw [hρ_eq] at hord
  rw [← WithTop.coe_sum] at hord
  exact_mod_cast WithTop.coe_injective hord

end New.Tower
