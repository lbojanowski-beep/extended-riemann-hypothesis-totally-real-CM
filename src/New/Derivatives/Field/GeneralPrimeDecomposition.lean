module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Basic
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import New.Reduction.Data.GeneralFieldsAndPlaces
public import New.Reduction.Lattices.AvgHeights
public import Lib.CM.FormalGroup.PrimeNotation
import Lib.ClassField.Places.ProfiniteGalois
public import Lib.ClassField.Places.ValuationSubrings
import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.BrumerStark.LayerFields
public import Lib.ClassField.RelativeDifferent

/-!
# Different, prime decomposition, and per-`ι` Frobenius of `E = K · M'(ζ_{q₁})`

Let `K = ℚ(√-d) ⊆ ℂ`, `M'' = M'(ζ_{q₀})`, `N = M'(ζ_{q₁})`, `E₀ = K(ζ_{q₁})`, and
`E = P.E s = K · N = M'' · E₀`, with `ζ` a primitive `q₁`-th root of unity.

The relative different `𝔇(M''/F₀)` need not be trivial. It contains the element discriminant
`n₀ = P.n₀` of the primitive element of `M'` (`Lib.RelativeDifferent.natCast_elementDiscr_mem_differentIdeal`), so
`n₀ ∈ 𝔇(E/E₀)` and `n₀ · q₁ · d ∈ 𝔇(E/ℚ)` (`conductor_mem_differentIdeal`). The purely imaginary
element `P.deltaE s = n₀ · δ_{E₀}` lies in `𝔇(E/ℚ)`, and the root discriminant of `E` lies between
the products of the absolute values of `δ_{E₀}` and of `n₀ · δ_{E₀}` (from the
relative-different construction).

Without assuming `E / ℚ` abelian or `CommGroup (P.Φ s)`, this file constructs for every prime
`p ∤ q₁` and `[PadicPlace p]` the arithmetic Frobenius `P.frobN s p ∈ Gal(P.N_gal s / ℚ)`, the
`ι`-dependent permutations `P.cF s p`, `P.cFM s p`, `P.F_M s p`, and `P.partner s p e`, and proves
the Frobenius congruence modulo `π_p`, the `CommGroup`-free orbit characterization of induced
primes above inert `p`, and the residue norm formula `w.q = p ^ lcm (minimalPeriod (cF) τ) 2`.
-/

@[expose] public section

noncomputable section

namespace New.General.Parameters
open New

/-!
## Action of automorphisms of `ℂ` over `K` on the infinite places of `E`
-/

/-- The raw action of `σ : Gal(ℂ/K)` on an infinite place `v : P.Φ s`. -/
def placePermFun {P : Parameters} (s : ℕ) (σ : Gal(ℂ/K P)) (v : P.Φ s) : P.Φ s :=
  NumberField.InfinitePlace.mk (RingHom.comp σ.toRingHom (Φ v))

private lemma phi_placePermFun {P : Parameters} {s : ℕ} (σ : Gal(ℂ/P.K)) (v : P.Φ s) (x : P.E s) :
    Φ (placePermFun s σ v) x = σ (Φ v x) := by
  let φ : P.E s →ₐ[P.K] ℂ := σ.toAlgHom.comp (P.phiAlgHom s v)
  have h_emb : P.phiAlgHom s (placePermFun s σ v) = φ :=
    P.algHom_eq_of_mk_eq s (mk_Φ (placePermFun s σ v))
  exact AlgHom.congr_fun h_emb x

/-- For an automorphism `σ` of `ℂ` over `K`, the permutation of the infinite places of `E = P.E s`
sending `v` to the place of `σ ∘ Φ v`. -/
noncomputable def placePerm {P : Parameters} (s : ℕ) (σ : Gal(ℂ/K P)) :
    Equiv.Perm (NumberField.InfinitePlace (P.E s)) where
  toFun := placePermFun s σ
  invFun := placePermFun s σ⁻¹
  left_inv v := by
    apply (P.equivKAlgHom s).injective
    apply AlgHom.ext
    intro x
    change Φ (placePermFun s σ⁻¹ (placePermFun s σ v)) x = Φ v x
    rw [phi_placePermFun, phi_placePermFun]
    exact σ.symm_apply_apply _
  right_inv v := by
    apply (P.equivKAlgHom s).injective
    apply AlgHom.ext
    intro x
    change Φ (placePermFun s σ (placePermFun s σ⁻¹ v)) x = Φ v x
    rw [phi_placePermFun, phi_placePermFun]
    exact σ.apply_symm_apply _

/-- An automorphism `σ` of `ℂ` over `K` carries the embedding `Φ v : E →+* ℂ` chosen at the infinite
place `v` of `E = P.E s` to the embedding chosen at the place `placePerm s σ v`. -/
lemma apply_Phi_eq_Phi_placePerm {P : Parameters} {s : ℕ} {σ : Gal(ℂ/P.K)}
    (v : NumberField.InfinitePlace (P.E s)) (x : P.E s) :
    σ (Φ v x) = Φ (placePerm (P := P) s σ v) x :=
  (phi_placePermFun σ v x).symm

/-!
## The different of `E` and an imaginary generator
-/

section Different

open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero _root_.New.QuadField algebraMap
open scoped nonZeroDivisors

variable {P : Parameters} {s : ℕ} {z : 𝓞 (E P s)}

/-! ### The integers `ζ`, `(1 + √-d) / 2` and `√-d` of `E`, and a root of unity of order `5040` -/

/-- The chosen primitive `q₁`-th root of unity as an element of `𝓞 E`. -/
abbrev zetaInt (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (isPrimitiveRoot_zeta (P := P) (s := s)).toInteger

@[simp]
lemma coe_zetaInt : P.zetaInt s = P.ζ s := rfl

lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.q₁ s) :=
  isPrimitiveRoot_zeta.toInteger_isPrimitiveRoot

/-- The chosen primitive `q₁`-th root of unity in `𝓞 E₀`. -/
abbrev zeta₀Int (P : Parameters) (s : ℕ) : 𝓞 (P.E₀ s) :=
  (isPrimitiveRoot_zeta₀ (P := P) (s := s)).toInteger

lemma isPrimitiveRoot_zeta₀Int : IsPrimitiveRoot (P.zeta₀Int s) (P.q₁ s) :=
  isPrimitiveRoot_zeta₀.toInteger_isPrimitiveRoot

/-- The number `β_K = (1 + √-d) / 2` as an integer of `E`. -/
abbrev betaKInE (P : Parameters) (s : ℕ) : 𝓞 (E P s) := betaK P.d

/-- The integer `√-d = 2 β_K - 1` of `K`, as an element of `𝓞 E`. -/
def sqrtNegDInE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  algebraMap (𝓞 (K P)) (𝓞 (E P s)) (sqrtNegDInt P.d)

/-- The element `√-d` of `𝓞 E` is the image in `E` of `sqrtNegD P.d`. -/
@[simp]
lemma coe_sqrtNegDInE :
    (P.sqrtNegDInE s).val = algebraMap (QuadField P.d) (P.E s) (sqrtNegD P.d) := by
  change algebraMap P.K (P.E s) (sqrtNegDInt P.d).val = algebraMap P.K (P.E s) (sqrtNegD P.d)
  simp [two_mul]

lemma star_sqrtNegDInE : star (P.sqrtNegDInE s) = -P.sqrtNegDInE s :=
  ext (by simp [← map_star_CM])

/-- The conjugate of `ζ ^ c` is its inverse in `𝓞 E`, for the root of unity `ζ = zetaInt`. -/
lemma star_zetaInt_pow_mul_zetaInt_pow_eq_one (c : ℕ) :
    star (P.zetaInt s) ^ c * P.zetaInt s ^ c = 1 :=
  ext (by simp [isPrimitiveRoot_zeta.ne_zero, ne])

lemma sqrtNegDInE_sq : P.sqrtNegDInE s ^ 2 = -P.d := by
  rw [sqrtNegDInE, ← map_pow, sqrtNegDInt_sq, map_neg, map_natCast]

lemma sqrtNegDInE_dvd_d : P.sqrtNegDInE s ∣ P.d :=
  ⟨-P.sqrtNegDInE s, by rw [mul_neg, ← sq, sqrtNegDInE_sq, neg_neg]⟩

/-- The different of `K`, extended to `𝓞 E`, is generated by `√-d`. -/
lemma map_differentIdeal_eq_span_sqrtNegDInE :
    (differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E s))) = span {P.sqrtNegDInE s} := by
  rw [(different_eq_span_and_adjoin_betaK P.d).1, map_span, Set.image_singleton, sqrtNegDInE]

/-- `β_K β̄_K = (d + 1) / 4` in `𝓞 E`, with `β̄_K = 1 - β_K`. -/
lemma betaKInE_mul_one_sub (P : Parameters) (s : ℕ) :
    betaKInE P s * (1 - P.betaKInE s) = (((P.d + 1) / 4 : ℕ) : 𝓞 (P.E s)) := by
  simpa using congrArg (algebraMap (𝓞 P.K) (𝓞 (P.E s))) (betaK_mul_one_sub P.d)

/-- `β_K + β̄_K = 1`: the complex conjugate of `β_K` in `𝓞 E` is `1 - β_K`. -/
lemma star_betaKInE (P : Parameters) (s : ℕ) : star (betaKInE P s) = 1 - P.betaKInE s := by
  have h_star : 2 * star (P.betaKInE s) - 1 = -(2 * P.betaKInE s - 1) := by
    simpa [sqrtNegDInE, map_ofNat] using star_sqrtNegDInE (P := P) (s := s)
  exact mul_left_cancel₀ two_ne_zero (by linear_combination h_star)

/-- The field `E` contains a primitive root of unity of order `5040`. -/
instance : HasPrimitiveRoot5040 (P.E s) where
  exists_primitive_root := by
    have h_three : 3 ∣ towerDeg s := (dvd_pow_self 3 (Nat.succ_ne_zero _)).mul_right _
    have h_dvd : 5040 ∣ P.q₁ s := .trans (by norm_num) (mul_dvd_mul P.dvd_q₀ h_three)
    exact ⟨P.ζ s ^ (P.q₁ s / 5040), isPrimitiveRoot_zeta.pow one_le (Nat.div_mul_cancel h_dvd).symm⟩

/-! ### Local dual bases of `𝓞 M''` over `𝓞 F₀` and unramifiedness of `E / E₀` and `N / F₁` -/

private lemma moduleIsTorsionFree_of_inj {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [IsDomain B] [Algebra A B] (hinj : Function.Injective (algebraMap A B)) :
    Module.IsTorsionFree A B where
  isSMulRegular r hr x y hxy := by
    have hr0 : algebraMap A B r ≠ 0 := (map_ne_zero_iff _ hinj).2 hr.ne_zero
    exact mul_left_cancel₀ hr0 (by simpa only [Algebra.smul_def] using hxy)

private lemma algebraMap_ringOfIntegers_injective {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] :
    Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
  fun _ _ h ↦ RingOfIntegers.coe_injective
    ((algebraMap K L).injective (congrArg Subtype.val h))

/-- If an element `n` of `𝓞 K` outside the prime `𝔭₀` lies in the relative different of `L/K`,
then there are integral `K`-bases `e, e_dual` of `L` in `𝓞 L` and `c ∈ 𝓞 K \ 𝔭₀` with
`Tr_{L/K}(e_dual i * e j) = c * δ_{i, j}`. -/
private lemma exists_local_dual_basis_of_mem_differentIdeal
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (n : 𝓞 K) (hn : algebraMap (𝓞 K) (𝓞 L) n ∈ differentIdeal (𝓞 K) (𝓞 L))
    (𝔭₀ : Ideal (𝓞 K)) [𝔭₀.IsPrime] (h𝔭₀ : 𝔭₀ ≠ ⊥) (hn𝔭 : n ∉ 𝔭₀) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (e e_dual : ι → 𝓞 L) (c : 𝓞 K),
      c ∉ 𝔭₀ ∧
      LinearIndependent K (fun i ↦ (e i : L)) ∧
      Fintype.card ι = Module.finrank K L ∧
      ∀ i j, Algebra.trace K L ((e_dual i : L) * (e j : L)) =
        if i = j then (c : K) else 0 := by
  classical
  have : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  have : Module.IsTorsionFree (𝓞 K) (𝓞 L) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  have : Module.Finite (𝓞 K) (𝓞 L) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 K) (𝓞 L)
  let R₀ := Localization.AtPrime 𝔭₀
  let M₀ := LocalizedModule 𝔭₀.primeCompl (𝓞 L)
  have hDVR : IsDiscreteValuationRing R₀ :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) h𝔭₀ R₀
  have : IsPrincipalIdealRing R₀ := hDVR.toIsPrincipalIdealRing
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := 𝓞 K) (M := 𝓞 L)
  have hO_reg : ∀ {a : 𝓞 K} {x y : 𝓞 L}, a ≠ 0 → a • x = a • y → x = y := fun ha hxy ↦
    mul_left_cancel₀
      ((map_ne_zero_iff (algebraMap (𝓞 K) (𝓞 L)) algebraMap_ringOfIntegers_injective).2 ha)
      (by simpa only [Algebra.smul_def] using hxy)
  have hne_of_mem : ∀ u : 𝔭₀.primeCompl, (u : 𝓞 K) ≠ 0 := fun u ↦
    nonZeroDivisors.ne_zero (𝔭₀.primeCompl_le_nonZeroDivisors u.2)
  have : Module.Finite R₀ M₀ := by
    refine Module.Finite.of_fg_top ⟨S.image fun a ↦ LocalizedModule.mk a 1, ?_⟩
    rw [_root_.eq_top_iff]
    intro x _
    clear ‹x ∈ ⊤›
    induction x using LocalizedModule.induction_on with | _ a u =>
    have ha : a ∈ Submodule.span (𝓞 K) (S : Set (𝓞 L)) := hS.symm ▸ Submodule.mem_top
    have ha1 : LocalizedModule.mk a (1 : 𝔭₀.primeCompl) ∈
        Submodule.span R₀ (S.image fun g ↦ LocalizedModule.mk g (1 : 𝔭₀.primeCompl) : Set M₀) := by
      induction ha using Submodule.span_induction with
      | mem g hg => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hg))
      | zero => simp
      | add x y _ _ hx hy =>
        have hadd : LocalizedModule.mk (x + y) (1 : 𝔭₀.primeCompl) =
            LocalizedModule.mk x 1 + LocalizedModule.mk y 1 := by simp
        rw [hadd]
        exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have hsm : LocalizedModule.mk (r • x) (1 : 𝔭₀.primeCompl) =
            Localization.mk r (1 : 𝔭₀.primeCompl) • LocalizedModule.mk x 1 := by
          rw [LocalizedModule.mk_smul_mk, one_mul]
        rw [hsm]
        exact Submodule.smul_mem _ _ hx
    have hmk : LocalizedModule.mk a u =
        Localization.mk (1 : 𝓞 K) u • LocalizedModule.mk a 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [hmk]
    exact Submodule.smul_mem _ _ ha1
  have : Module.IsTorsionFree R₀ M₀ :=
    ⟨fun r hr x y hxy ↦ by
      induction r using Localization.induction_on with | _ ru =>
      rcases ru with ⟨a, u⟩
      induction x using LocalizedModule.induction_on with | _ m s =>
      induction y using LocalizedModule.induction_on with | _ n t =>
      have ha : a ≠ 0 := fun h0 ↦ hr.ne_zero (by subst h0; simp [Localization.mk_zero])
      dsimp only at hxy
      rw [LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk, LocalizedModule.mk_eq] at hxy
      obtain ⟨w, hw⟩ := hxy
      rw [LocalizedModule.mk_eq]
      refine ⟨w, hO_reg ha (hO_reg (hne_of_mem u) ?_)⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, ← mul_smul] at hw ⊢
      have hl : (u : 𝓞 K) * a * (w : 𝓞 K) * (t : 𝓞 K) =
          (w : 𝓞 K) * ((u : 𝓞 K) * (t : 𝓞 K) * a) := by ring
      have hr' : (u : 𝓞 K) * (a * ((w : 𝓞 K) * (s : 𝓞 K))) =
          (w : 𝓞 K) * ((u : 𝓞 K) * (s : 𝓞 K) * a) := by ring
      rw [← mul_assoc, ← mul_assoc, hl, hr']
      exact hw⟩
  have : Module.Free R₀ M₀ := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex R₀ M₀
  let b₀ : Module.Basis ι R₀ M₀ := Module.Free.chooseBasis R₀ M₀
  have hex_b (i : ι) : ∃ (m : 𝓞 L) (u : 𝔭₀.primeCompl), b₀ i = LocalizedModule.mk m u :=
    LocalizedModule.induction_on (fun m u ↦ ⟨m, u, rfl⟩) (b₀ i)
  choose e_vec s_vec hs_vec using hex_b
  let s : 𝔭₀.primeCompl := ∏ i : ι, s_vec i
  let e : ι → 𝓞 L := fun i ↦ (∏ j ∈ Finset.univ.erase i, (s_vec j).1) • e_vec i
  have he_mk (i : ι) : LocalizedModule.mk (e i) (1 : 𝔭₀.primeCompl) =
      Localization.mk s.1 (1 : 𝔭₀.primeCompl) • b₀ i := by
    rw [hs_vec i, LocalizedModule.mk_smul_mk, one_mul, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    have hprod : (s_vec i).1 * (∏ j ∈ Finset.univ.erase i, (s_vec j).1) = s.1 := by
      rw [mul_comm]
      have hcoe : s.1 = ∏ j : ι, (s_vec j).1 := map_prod 𝔭₀.primeCompl.subtype s_vec Finset.univ
      rw [hcoe]
      exact Finset.prod_erase_mul Finset.univ (fun j ↦ (s_vec j).1) (Finset.mem_univ i)
    simp only [one_smul, e, Submonoid.smul_def, ← mul_smul, hprod]
  have hmk_sum : ∀ (u : Finset ι) (f : ι → 𝓞 K),
      LocalizedModule.mk (∑ j ∈ u, f j • e j) (1 : 𝔭₀.primeCompl) =
        ∑ j ∈ u, Localization.mk (f j * s.1) (1 : 𝔭₀.primeCompl) • b₀ j := by
    intro u f
    induction u using Finset.induction_on with
    | empty => simp
    | insert x u hxu ih =>
      rw [Finset.sum_insert hxu, Finset.sum_insert hxu, ← ih]
      have hadd : LocalizedModule.mk (f x • e x + ∑ j ∈ u, f j • e j) (1 : 𝔭₀.primeCompl) =
          LocalizedModule.mk (f x • e x) 1 + LocalizedModule.mk (∑ j ∈ u, f j • e j) 1 := by
        simp
      rw [hadd]
      congr 1
      have hmul : Localization.mk (f x * s.1) (1 : 𝔭₀.primeCompl) =
          Localization.mk (f x) 1 * Localization.mk s.1 1 := by
        rw [Localization.mk_mul, one_mul]
      rw [hmul, mul_smul, ← he_mk x, LocalizedModule.mk_smul_mk, one_mul]
  have hli_K : LinearIndependent K (fun i : ι ↦ (e i : L)) := by
    rw [linearIndependent_iff']
    intro u g hg i hi
    have hex_d (j : ι) : ∃ (a : 𝓞 K) (d : (𝓞 K)⁰), (d.1 : K) * g j = (a : K) := by
      obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (𝓞 K)⁰ (S := K) (g j)
      exact ⟨a, d, by rw [mul_comm]; exact hd⟩
    choose a_vec d_vec hd_vec using hex_d
    let d : (𝓞 K)⁰ := ∏ j ∈ u, d_vec j
    let a : ι → 𝓞 K := fun j ↦ (∏ k ∈ u.erase j, (d_vec k).1) * a_vec j
    have ha_eq (j : ι) (hj : j ∈ u) : (a j : K) = (d.1 : K) * g j := by
      have hprod : (∏ k ∈ u.erase j, (d_vec k).1) * (d_vec j).1 = d.1 := by
        have hcoe : d.1 = ∏ k ∈ u, (d_vec k).1 := map_prod (𝓞 K)⁰.subtype d_vec u
        rw [hcoe]
        exact Finset.prod_erase_mul u (fun k ↦ (d_vec k).1) hj
      rw [show (a j : K) = ((∏ k ∈ u.erase j, (d_vec k).1 : 𝓞 K) : K) * (a_vec j : K) from
          map_mul (algebraMap (𝓞 K) K) _ _,
        ← hd_vec j, ← mul_assoc,
        show ((∏ k ∈ u.erase j, (d_vec k).1 : 𝓞 K) : K) * ((d_vec j).1 : K) =
          (((∏ k ∈ u.erase j, (d_vec k).1) * (d_vec j).1 : 𝓞 K) : K) from
            (map_mul (algebraMap (𝓞 K) K) _ _).symm, hprod]
    have hsum_O : ∑ j ∈ u, a j • e j = 0 := by
      apply RingOfIntegers.coe_injective
      rw [map_sum, map_zero]
      have h1 : ∑ j ∈ u, algebraMap (𝓞 L) L (a j • e j) = (d.1 : K) • ∑ j ∈ u, g j • (e j : L) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Algebra.smul_def, map_mul, smul_smul, ← ha_eq j hj, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
          IsScalarTower.algebraMap_apply (𝓞 K) K L]
      rw [h1, hg, smul_zero]
    have hsum_M₀ : ∑ j ∈ u, Localization.mk (a j * s.1) (1 : 𝔭₀.primeCompl) • b₀ j = 0 := by
      rw [← hmk_sum, hsum_O]
      simp
    have hzero_i : Localization.mk (a i * s.1) (1 : 𝔭₀.primeCompl) = 0 :=
      (linearIndependent_iff'.1 b₀.linearIndependent) u
        (fun j ↦ Localization.mk (a j * s.1) 1) hsum_M₀ i hi
    rw [show (0 : R₀) = Localization.mk 0 1 from (Localization.mk_zero 1).symm,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hzero_i
    obtain ⟨w, hw⟩ := hzero_i
    simp only [OneMemClass.coe_one, one_mul, mul_zero] at hw
    have hai : a i = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left (hne_of_mem w))).resolve_right (hne_of_mem s)
    have hdg0 : (d.1 : K) * g i = 0 := by
      rw [← ha_eq i hi, hai]
      exact map_zero (algebraMap (𝓞 K) K)
    have hd_ne : (d.1 : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).2
        (nonZeroDivisors.ne_zero d.2)
    exact (mul_eq_zero.1 hdg0).resolve_left hd_ne
  have hex_repr_O (a : 𝓞 L) : ∃ (u : 𝔭₀.primeCompl) (v : ι → 𝓞 K),
      (u : 𝓞 K) • a = ∑ j : ι, v j • e j := by
    have hrepr := (b₀.sum_repr (LocalizedModule.mk a 1)).symm
    have hex_r (j : ι) : ∃ (num : 𝓞 K) (den : 𝔭₀.primeCompl),
        b₀.repr (LocalizedModule.mk a 1) j = Localization.mk num den :=
      Localization.induction_on (b₀.repr (LocalizedModule.mk a 1) j) (fun p ↦ ⟨p.1, p.2, rfl⟩)
    choose num den hden using hex_r
    let t : 𝔭₀.primeCompl := ∏ j : ι, den j
    let v : ι → 𝓞 K := fun j ↦ (∏ k ∈ Finset.univ.erase j, (den k).1) * num j
    have hv (j : ι) : Localization.mk (t.1 * s.1) (1 : 𝔭₀.primeCompl) •
        (b₀.repr (LocalizedModule.mk a 1) j • b₀ j) =
        Localization.mk (v j * s.1) (1 : 𝔭₀.primeCompl) • b₀ j := by
      rw [← mul_smul, hden j]
      congr 1
      have hprod : (∏ k ∈ Finset.univ.erase j, (den k).1) * (den j).1 = t.1 := by
        have hcoe : t.1 = ∏ k : ι, (den k).1 := map_prod 𝔭₀.primeCompl.subtype den Finset.univ
        rw [hcoe]
        exact Finset.prod_erase_mul Finset.univ (fun k ↦ (den k).1) (Finset.mem_univ j)
      rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, v]
      calc t.1 * s.1 * num j
          = ((∏ k ∈ Finset.univ.erase j, (den k).1) * (den j).1) * s.1 * num j := by rw [hprod]
        _ = (den j).1 * ((∏ k ∈ Finset.univ.erase j, (den k).1) * num j * s.1) := by ring
    have hmk_eq : LocalizedModule.mk ((t.1 * s.1) • a) (1 : 𝔭₀.primeCompl) =
        LocalizedModule.mk (∑ j : ι, v j • e j) 1 := by
      rw [hmk_sum]
      calc LocalizedModule.mk ((t.1 * s.1) • a) (1 : 𝔭₀.primeCompl)
          = Localization.mk (t.1 * s.1) 1 • LocalizedModule.mk a 1 := by
              rw [LocalizedModule.mk_smul_mk, one_mul]
        _ = ∑ j : ι, Localization.mk (t.1 * s.1) 1 • (b₀.repr (LocalizedModule.mk a 1) j • b₀ j) := by
              conv_lhs => rw [hrepr]
              rw [Finset.smul_sum]
        _ = ∑ j : ι, Localization.mk (v j * s.1) 1 • b₀ j :=
              Finset.sum_congr rfl fun j _ ↦ hv j
    rw [LocalizedModule.mk_eq] at hmk_eq
    obtain ⟨w, hw⟩ := hmk_eq
    refine ⟨w * (t * s), fun j ↦ w.1 * v j, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, ← mul_smul,
      Finset.smul_sum] at hw ⊢
    exact hw
  have hsp_K : Submodule.span K (Set.range (fun i : ι ↦ (e i : L))) = ⊤ := by
    rw [_root_.eq_top_iff]
    intro x _
    obtain ⟨⟨a, ⟨d, hd⟩⟩, hx⟩ :=
      IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 L) (𝓞 K)⁰) (S := L) x
    obtain ⟨d₀, hd₀, rfl⟩ := hd
    obtain ⟨u, v, huv⟩ := hex_repr_O a
    have hd₀_ne : (d₀ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).2
        (nonZeroDivisors.ne_zero hd₀)
    have hu_ne : (u.1 : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).2 (hne_of_mem u)
    have ha_eq : (a : L) = ∑ j : ι, ((u.1 : K)⁻¹ * (v j : K)) • (e j : L) := by
      have h1 : (u.1 : K) • (a : L) = ∑ j : ι, (v j : K) • (e j : L) := by
        have hcoe := congrArg (algebraMap (𝓞 L) L) huv
        rw [map_sum] at hcoe
        have hsm : ∀ (r : 𝓞 K) (y : 𝓞 L), algebraMap (𝓞 L) L (r • y) = (r : K) • (y : L) := fun r y ↦ by
          rw [Algebra.smul_def, map_mul, Algebra.smul_def,
            ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
            IsScalarTower.algebraMap_apply (𝓞 K) K L]
        simpa only [hsm] using hcoe
      rw [← inv_smul_smul₀ hu_ne (a : L), h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    have hx_eq : x = (d₀ : K)⁻¹ • (a : L) := by
      have h1 : (d₀ : K) • x = (a : L) := by
        rw [Algebra.smul_def, mul_comm]
        simpa [← IsScalarTower.algebraMap_apply] using hx
      rw [← h1, inv_smul_smul₀ hd₀_ne]
    rw [hx_eq, ha_eq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  let bF : Module.Basis ι K L := Module.Basis.mk hli_K hsp_K.ge
  have hbF_apply (i : ι) : bF i = (e i : L) := Module.Basis.mk_apply hli_K hsp_K.ge i
  have hcard : Fintype.card ι = Module.finrank K L := (Module.finrank_eq_card_basis bF).symm
  let bDual : Module.Basis ι K L := bF.traceDual
  choose u_gen v_gen huv_gen using fun g : S ↦ hex_repr_O g.1
  let c₀ : 𝔭₀.primeCompl := ∏ g : S, u_gen g
  let c : 𝔭₀.primeCompl := ⟨n, hn𝔭⟩ * c₀
  -- `n` lies in the different, so it multiplies the trace dual of `𝓞 L` into `𝓞 L`.
  have hn_mul_mem : ∀ x ∈ Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L),
      (n : K) • x ∈ (1 : Submodule (𝓞 L) L) := by
    intro x hx
    have hn_coe : (algebraMap (𝓞 K) (𝓞 L) n : L) ∈
        IsLocalization.coeSubmodule L (differentIdeal (𝓞 K) (𝓞 L)) :=
      (IsLocalization.mem_coeSubmodule L _).2 ⟨algebraMap (𝓞 K) (𝓞 L) n, hn, rfl⟩
    rw [coeSubmodule_differentIdeal (𝓞 K) K (𝓞 L), Submodule.mem_div_iff_forall_mul_mem] at hn_coe
    have hmul : (algebraMap (𝓞 K) (𝓞 L) n : L) * x ∈ (1 : Submodule (𝓞 L) L) := hn_coe x hx
    have hsmul : (n : K) • x = (algebraMap (𝓞 K) (𝓞 L) n : L) * x := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
        IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
    rwa [hsmul]
  have h_mem_one (i : ι) : ∃ di : 𝓞 L, (di : L) = (c.1 : K) • bDual i := by
    have hmem_td : (c₀.1 : K) • bDual i ∈
        Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L) := by
      rw [Submodule.mem_traceDual]
      intro y hy
      rw [Submodule.mem_one] at hy
      obtain ⟨a, rfl⟩ := hy
      have ha : a ∈ Submodule.span (𝓞 K) (S : Set (𝓞 L)) := hS.symm ▸ Submodule.mem_top
      induction ha using Submodule.span_induction with
      | mem g hg =>
        let gS : S := ⟨g, hg⟩
        refine ⟨(∏ h ∈ Finset.univ.erase gS, (u_gen h).1) * v_gen gS i, ?_⟩
        have hprod : (∏ h ∈ Finset.univ.erase gS, (u_gen h).1) * (u_gen gS).1 = c₀.1 := by
          have hcoe : c₀.1 = ∏ h : S, (u_gen h).1 := map_prod 𝔭₀.primeCompl.subtype u_gen Finset.univ
          rw [hcoe]
          exact Finset.prod_erase_mul Finset.univ (fun h ↦ (u_gen h).1) (Finset.mem_univ gS)
        have hg_eq : ((u_gen gS).1 : K) • (g : L) = ∑ j : ι, (v_gen gS j : K) • bF j := by
          have hcoe := congrArg (algebraMap (𝓞 L) L) (huv_gen gS)
          rw [map_sum] at hcoe
          have hsm : ∀ (r : 𝓞 K) (y : 𝓞 L), algebraMap (𝓞 L) L (r • y) = (r : K) • (y : L) := fun r y ↦ by
            rw [Algebra.smul_def, map_mul, Algebra.smul_def,
              ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
              IsScalarTower.algebraMap_apply (𝓞 K) K L]
          simpa only [hsm, hbF_apply] using hcoe
        have htr : Algebra.trace K L (((u_gen gS).1 : K) • (bDual i * (g : L))) = (v_gen gS i : K) := by
          rw [← mul_smul_comm, hg_eq, Finset.mul_sum, map_sum]
          simp_rw [mul_smul_comm, LinearMap.map_smul, bDual, Module.Basis.trace_traceDual_mul]
          simp
        rw [Algebra.traceForm_apply, smul_mul_assoc, ← hprod,
          show (((∏ h ∈ Finset.univ.erase gS, (u_gen h).1) * (u_gen gS).1 : 𝓞 K) : K) =
            ((∏ h ∈ Finset.univ.erase gS, (u_gen h).1 : 𝓞 K) : K) * ((u_gen gS).1 : K) from
              map_mul (algebraMap (𝓞 K) K) _ _,
          mul_smul, LinearMap.map_smul, smul_eq_mul,
          show Algebra.trace K L (((u_gen gS).1 : K) • (bDual i * (g : L))) = (v_gen gS i : K) from htr,
          map_mul]
      | zero => simp
      | add x y _ _ hx hy =>
        obtain ⟨cx, hcx⟩ := hx
        obtain ⟨cy, hcy⟩ := hy
        refine ⟨cx + cy, ?_⟩
        simp only [map_add, Algebra.traceForm_apply] at hcx hcy ⊢
        rw [hcx, hcy]
      | smul r x _ hx =>
        obtain ⟨cx, hcx⟩ := hx
        refine ⟨r * cx, ?_⟩
        rw [Algebra.traceForm_apply] at hcx ⊢
        rw [map_mul, hcx]
        have hsmul : algebraMap (𝓞 L) L (r • x) = (r : K) • algebraMap (𝓞 L) L x := by
          rw [Algebra.smul_def, map_mul, Algebra.smul_def,
            ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
            IsScalarTower.algebraMap_apply (𝓞 K) K L]
        rw [hsmul, mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
    have hmem_one : (c.1 : K) • bDual i ∈ (1 : Submodule (𝓞 L) L) := by
      have hc_eq : (c.1 : K) = (n : K) * (c₀.1 : K) := map_mul (algebraMap (𝓞 K) K) n c₀.1
      rw [hc_eq, mul_smul]
      exact hn_mul_mem _ hmem_td
    exact Submodule.mem_one.1 hmem_one
  choose e_dual he_dual using h_mem_one
  refine ⟨ι, inferInstance, inferInstance, e, e_dual, c.1, c.2, hli_K, hcard, fun i j ↦ ?_⟩
  rw [he_dual i, ← hbF_apply j, smul_mul_assoc, LinearMap.map_smul,
    Module.Basis.trace_traceDual_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, smul_eq_mul, mul_one]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), smul_zero]

/-! ### Unconditional (`n₀`) relative-different bounds via `Lib.RelativeDifferent` -/

/-- If `B ≤ A ⊔ M'` inside `ℂ`, the image of `P.primitiveElt ∈ 𝓞 M'` generates `B` over `A`. -/
private lemma adjoin_primitiveElt_eq_top {A B : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    [Algebra A B] [IsScalarTower ℚ A B] [Algebra P.M' B]
    (hA : ∀ x : A, (algebraMap A B x : ℂ) = x.1)
    (hM' : ∀ x : P.M', (algebraMap P.M' B x : ℂ) = x.1)
    (hsup : B ≤ A ⊔ P.M') :
    Algebra.adjoin A ({algebraMap P.M' B (P.primitiveElt : P.M')} : Set B) = ⊤ := by
  have : FiniteDimensional A B := FiniteDimensional.right ℚ A B
  have : Algebra.IsAlgebraic A B := Algebra.IsAlgebraic.of_finite A B
  have h_if : IntermediateField.adjoin A ({algebraMap P.M' B (P.primitiveElt : P.M')} : Set B) = ⊤ := by
    rw [_root_.eq_top_iff]
    intro y _
    let S : IntermediateField ℚ ℂ :=
      ((IntermediateField.adjoin A ({algebraMap P.M' B (P.primitiveElt : P.M')} : Set B)).restrictScalars ℚ).map
        B.val
    have hA_le : A ≤ S := fun a ha ↦
      ⟨algebraMap A B ⟨a, ha⟩, IntermediateField.algebraMap_mem _ (⟨a, ha⟩ : A), hA ⟨a, ha⟩⟩
    have hα_S : ((P.primitiveElt : P.M') : ℂ) ∈ S :=
      ⟨algebraMap P.M' B (P.primitiveElt : P.M'),
        IntermediateField.subset_adjoin A _ (Set.mem_singleton _), hM' (P.primitiveElt : P.M')⟩
    have hM'_le : P.M' ≤ S := by
      have htop : Algebra.adjoin ℚ ({(P.primitiveElt : P.M')} : Set P.M') ≤
          S.toSubalgebra.comap P.M'.val := by
        rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact hα_S
      rw [P.adjoin_primitiveElt] at htop
      intro x hx
      exact htop (x := ⟨x, hx⟩) trivial
    obtain ⟨z, hz, hzy⟩ := (hsup.trans (sup_le hA_le hM'_le)) y.2
    exact Subtype.ext hzy ▸ hz
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z), h_if]
  rfl

/-- Unconditional relative-different bound `P.n₀ ∈ 𝔇(E / E₀)`. -/
lemma natCast_n₀_mem_differentIdeal_E₀_E :
    ((P.n₀ : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s)) := by
  have hM'_E : P.M' ≤ P.E_field s := (le_sup_left : P.M' ≤ P.N_field s).trans (P.N_le_E s)
  let _ : Algebra P.M' (P.E s) := (IntermediateField.inclusion hM'_E).toAlgebra
  have hsup : P.E_field s ≤ P.E₀_field s ⊔ P.M' :=
    sup_le (le_trans le_sup_left le_sup_left)
      (sup_le le_sup_right (le_trans le_sup_right le_sup_left))
  exact Lib.RelativeDifferent.natCast_elementDiscr_mem_differentIdeal
    (P.adjoin_primitiveElt_eq_top (fun _ ↦ rfl) (fun _ ↦ rfl) hsup)

/-- Divisibility form of `natCast_n₀_mem_differentIdeal_E₀_E`: `𝔇(E / E₀) ∣ (n₀)`. -/
lemma differentIdeal_E₀_dvd_n₀ (P : Parameters) (s : ℕ) :
    differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s)) ∣ span {(P.n₀ : 𝓞 (P.E s))} :=
  Ideal.dvd_span_singleton.2 P.natCast_n₀_mem_differentIdeal_E₀_E

/-- Unconditional relative-different bound `P.n₀ ∈ 𝔇(M'' / F₀)`. -/
lemma natCast_n₀_mem_differentIdeal_F₀_M'' (P : Parameters) :
    ((P.n₀ : ℕ) : 𝓞 P.M'') ∈ differentIdeal (𝓞 P.F₀) (𝓞 P.M'') := by
  let _ : Algebra P.M' P.M'' := (IntermediateField.inclusion (le_sup_left : P.M' ≤ P.M'')).toAlgebra
  have hsup : P.M'' ≤ P.F₀ ⊔ P.M' := sup_le le_sup_right le_sup_left
  exact Lib.RelativeDifferent.natCast_elementDiscr_mem_differentIdeal
    (P.adjoin_primitiveElt_eq_top (fun _ ↦ rfl) (fun _ ↦ rfl) hsup)

/-- At every nonzero prime `𝔭₀` of `𝓞 F₀` not containing `n₀` (for instance above a prime `p ∤ q₀`)
there exist integral `F₀`-bases `e, e_dual` of `M''` in `𝓞 M''` and `c ∈ 𝓞 F₀ \ 𝔭₀` with
`Tr_{M''/F₀}(e_dual i * e j) = c * δ_{i, j}`; indeed `n₀ ∈ 𝔇(M''/F₀)`. -/
lemma exists_local_dual_basis_M'' (P : Parameters) (𝔭₀ : Ideal (𝓞 P.F₀))
    [𝔭₀.IsPrime] (h𝔭₀ : 𝔭₀ ≠ ⊥) (hn₀ : (P.n₀ : 𝓞 P.F₀) ∉ 𝔭₀) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (e e_dual : ι → 𝓞 P.M'') (c : 𝓞 P.F₀),
      c ∉ 𝔭₀ ∧
      LinearIndependent P.F₀ (fun i ↦ (e i : P.M'')) ∧
      Fintype.card ι = Module.finrank P.F₀ P.M'' ∧
      ∀ i j, Algebra.trace P.F₀ P.M'' ((e_dual i : P.M'') * (e j : P.M'')) =
        if i = j then (c : P.F₀) else 0 :=
  exists_local_dual_basis_of_mem_differentIdeal (P.n₀ : 𝓞 P.F₀)
    (by simpa [map_natCast] using P.natCast_n₀_mem_differentIdeal_F₀_M'') 𝔭₀ h𝔭₀ hn₀

section F1N

local instance : Algebra (P.F₁ s) (P.N s) := (IntermediateField.inclusion le_sup_right).toAlgebra
local instance : IsScalarTower ℚ (P.F₁ s) (P.N s) := IsScalarTower.of_algebraMap_eq' rfl

/-- Unconditional relative-different bound `P.n₀ ∈ 𝔇(N / F₁)`. -/
private lemma natCast_n₀_mem_differentIdeal_F₁_N :
    ((P.n₀ : ℕ) : 𝓞 (P.N s)) ∈ differentIdeal (𝓞 (P.F₁ s)) (𝓞 (P.N s)) := by
  let _ : Algebra P.M' (P.N s) := (IntermediateField.inclusion (le_sup_left : P.M' ≤ P.N_field s)).toAlgebra
  have hsup : P.N_field s ≤ P.F₁ s ⊔ P.M' := sup_le le_sup_right le_sup_left
  exact Lib.RelativeDifferent.natCast_elementDiscr_mem_differentIdeal
    (P.adjoin_primitiveElt_eq_top (fun _ ↦ rfl) (fun _ ↦ rfl) hsup)

/-- Unconditional bound `(𝔇(N / ℚ)) · 𝓞 E ∣ (n₀ · Φ'_{q₁}(ζ))`. -/
private lemma map_differentIdeal_N_dvd_span :
    (differentIdeal ℤ (𝓞 (P.N s))).map (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))) ∣
      span {(P.n₀ : 𝓞 (P.E s)) * (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.zetaInt s)} := by
  have : Module.IsTorsionFree (𝓞 (P.F₁ s)) (𝓞 (P.N s)) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  have : Module.Finite (𝓞 (P.F₁ s)) (𝓞 (P.N s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 (P.F₁ s)) (𝓞 (P.N s))
  let ζ_F₁ : P.F₁ s := ⟨zetaℂ (P.q₁ s), zetaℂ_mem_cycloField_ℂ (P.q₁ s)⟩
  have hζ_F₁ : IsPrimitiveRoot ζ_F₁ (P.q₁ s) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaℂ (P.q₁ s))
  have : IsCyclotomicExtension {P.q₁ s} ℚ (P.F₁ s) :=
    (isPrimitiveRoot_zetaℂ (P.q₁ s)).intermediateField_adjoin_isCyclotomicExtension _
  let g_F₁ : 𝓞 (P.F₁ s) := hζ_F₁.toInteger
  have h_diff_F₁ : differentIdeal ℤ (𝓞 (P.F₁ s)) =
      span {aeval g_F₁ (cyclotomic (P.q₁ s) ℤ).derivative} := by
    have h_cond := conductor_mul_differentIdeal ℤ ℚ (P.F₁ s) g_F₁ (adjoin_primitive_root_eq_top hζ_F₁)
    have h_minpoly : cyclotomic (P.q₁ s) ℤ = minpoly ℤ g_F₁ :=
      (cyclotomic_eq_minpoly hζ_F₁ one_le).trans (minpoly_coe g_F₁)
    rw [conductor_eq_top_of_adjoin_eq_top (Rat.adjoin_singleton_eq_top hζ_F₁), top_mul] at h_cond
    rw [h_cond, ← h_minpoly]
  have h_mem_N : ((P.n₀ : ℕ) : 𝓞 (P.N s)) *
      algebraMap (𝓞 (P.F₁ s)) (𝓞 (P.N s)) (aeval g_F₁ (cyclotomic (P.q₁ s) ℤ).derivative) ∈
      differentIdeal ℤ (𝓞 (P.N s)) :=
    Lib.RelativeDifferent.mul_mem_differentIdeal_int P.natCast_n₀_mem_differentIdeal_F₁_N
      (by rw [h_diff_F₁]; exact mem_span_singleton_self _)
  have h_img : (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))).comp (algebraMap (𝓞 (P.F₁ s)) (𝓞 (P.N s))) g_F₁ =
      P.zetaInt s := RingOfIntegers.ext rfl
  have h_map_elt : algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))
      (((P.n₀ : ℕ) : 𝓞 (P.N s)) *
        algebraMap (𝓞 (P.F₁ s)) (𝓞 (P.N s)) (aeval g_F₁ (cyclotomic (P.q₁ s) ℤ).derivative)) =
      (P.n₀ : 𝓞 (P.E s)) * (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.zetaInt s) := by
    rw [map_mul, map_natCast, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
      ← RingHom.comp_apply, h_img, ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
  rw [Ideal.dvd_span_singleton, ← h_map_elt]
  exact Ideal.mem_map_of_mem _ h_mem_N

end F1N

/-! ### The different of `E/K` at a primitive `q₁`-th root of unity -/

/-- The derivative of the cyclotomic polynomial of level `q₁`, evaluated at a primitive `q₁`-th
root of unity `z ∈ 𝓞 E`, divides `q₁` in `𝓞 E`. -/
lemma eval_derivative_cyclotomic_dvd_q₁ (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s := by
  set f : (𝓞 (P.E s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E s))
  have h_root : f.eval z = 0 := hz.isRoot_cyclotomic one_le
  obtain ⟨Q, hQ⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
  refine ⟨Q.eval z * z, ?_⟩
  calc (P.q₁ s : 𝓞 (P.E s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.E s))[X]).derivative.eval z * z := by
        simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, ne]
    _ = f.derivative.eval z * (Q.eval z * z) := by simp [hQ, h_root, mul_assoc]

/-- The different of `E₀ / K` is generated by `Φ_{q₁}'(z₀)` for any primitive `q₁`-th root of
unity `z₀ ∈ 𝓞 E₀`. -/
private lemma differentIdeal_E₀_eq_span_derivative_cyclotomic {z₀ : 𝓞 (P.E₀ s)}
    (hz₀ : IsPrimitiveRoot z₀ (P.q₁ s)) :
    differentIdeal (𝓞 P.K) (𝓞 (P.E₀ s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀} := by
  have hz_val : IsPrimitiveRoot z₀.val (P.q₁ s) := hz₀.map_of_injective coe_injective
  have : IsCyclotomicExtension {P.q₁ s} ℚ ℚ⟮z₀.val⟯ :=
    hz_val.intermediateField_adjoin_isCyclotomicExtension _
  have h_gen : IsPrimitiveRoot (AdjoinSimple.gen ℚ z₀.val) (P.q₁ s) :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 hz_val
  set g : 𝓞 ℚ⟮z₀.val⟯ := h_gen.toInteger
  have h_map_adjoin :
      (differentIdeal ℤ (𝓞 ℚ⟮z₀.val⟯)).map (algebraMap (𝓞 ℚ⟮z₀.val⟯) (𝓞 (P.E₀ s))) =
        span {(cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀} := by
    have h_cond : conductor ℤ g * differentIdeal ℤ (𝓞 ℚ⟮z₀.val⟯) =
        span {aeval g (minpoly ℤ g).derivative} :=
      conductor_mul_differentIdeal ℤ ℚ _ g (adjoin_primitive_root_eq_top h_gen)
    have h_minpoly : cyclotomic (P.q₁ s) ℤ = minpoly ℤ g :=
      (cyclotomic_eq_minpoly h_gen one_le).trans (minpoly_coe g)
    have h_image : algebraMap (𝓞 ℚ⟮z₀.val⟯) (𝓞 (P.E₀ s)) g = z₀ := rfl
    rw [conductor_eq_top_of_adjoin_eq_top (Rat.adjoin_singleton_eq_top h_gen), top_mul] at h_cond
    rw [h_cond, ← h_minpoly, map_span, Set.image_singleton, ← aeval_algebraMap_apply, h_image,
      ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
  have h_eval_dvd : (cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀ ∣ P.q₁ s := by
    set f : (𝓞 (P.E₀ s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))
    have h_root : f.eval z₀ = 0 := hz₀.isRoot_cyclotomic one_le
    obtain ⟨Q, hQ⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
    refine ⟨Q.eval z₀ * z₀, ?_⟩
    calc (P.q₁ s : 𝓞 (P.E₀ s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.E₀ s))[X]).derivative.eval z₀ * z₀ := by
          simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz₀.pow_eq_one, ne]
      _ = f.derivative.eval z₀ * (Q.eval z₀ * z₀) := by simp [hQ, h_root, mul_assoc]
  let sqd₀ : 𝓞 (P.E₀ s) := algebraMap (𝓞 P.K) (𝓞 (P.E₀ s)) (sqrtNegDInt P.d)
  have hsqd₀_dvd : sqd₀ ∣ P.d := by
    refine ⟨-sqd₀, ?_⟩
    rw [mul_neg, ← sq, ← map_pow, sqrtNegDInt_sq, map_neg, map_natCast, neg_neg]
  have h_map_K : (differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E₀ s))) = span {sqd₀} := by
    rw [(different_eq_span_and_adjoin_betaK P.d).1, map_span, Set.image_singleton]
  have h_coprime : IsCoprime sqd₀ ((cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀) :=
    (P.coprime_q₁_d s).symm.cast.mono hsqd₀_dvd h_eval_dvd
  have h_coprime_diff :
      IsCoprime ((differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E₀ s))))
        ((differentIdeal ℤ (𝓞 ℚ⟮z₀.val⟯)).map (algebraMap (𝓞 ℚ⟮z₀.val⟯) (𝓞 (P.E₀ s)))) := by
    rwa [h_map_K, h_map_adjoin, isCoprime_span_singleton_iff]
  have h_dvd : span {(cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀} ∣
      differentIdeal (𝓞 P.K) (𝓞 (P.E₀ s)) := by
    rw [← h_map_adjoin]
    exact IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ (𝓞 (P.E₀ s)) (𝓞 P.K)
      (𝓞 ℚ⟮z₀.val⟯) h_coprime_diff
  have h_root : aeval z₀ (cyclotomic (P.q₁ s) (𝓞 P.K)) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hz₀.isRoot_cyclotomic one_le
  have h_deriv : aeval z₀ (cyclotomic (P.q₁ s) (𝓞 P.K)).derivative =
      (cyclotomic (P.q₁ s) (𝓞 (P.E₀ s))).derivative.eval z₀ := by
    rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
  exact (differentIdeal_eq_span_of_dvd P.K (adjoin_primitive_root_eq_top hz_val) _ h_root h_deriv
    h_dvd).1

/-- The value at `ζ` of the derivative of the `q₁`-th cyclotomic polynomial, as an element of `𝓞 E`.
It generates the extension of `𝔇(E₀/K)` to `𝓞 E`. -/
abbrev relDifferentGen (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.zetaInt s)

lemma relDifferentGen_dvd_q₁ : P.relDifferentGen s ∣ P.q₁ s :=
  eval_derivative_cyclotomic_dvd_q₁ isPrimitiveRoot_zetaInt

@[simp↓]
lemma relDifferentGen_ne_zero (P : Parameters) (s : ℕ) : (relDifferentGen P s).val ≠ 0 :=
  coe_ne_zero_iff.2 (ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.2 (ne _)) relDifferentGen_dvd_q₁)

/-- For any primitive `q₁`-th root of unity `z ∈ 𝓞 E`, the extended different of `E₀/K` equals
`span {Φ'_{q₁}(z)}` (unconditional). -/
lemma map_differentIdeal_K_E₀_eq_span_derivative_cyclotomic (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (differentIdeal (𝓞 P.K) (𝓞 (P.E₀ s))).map (algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s))) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} := by
  have hz_fin : IsOfFinOrder z.val :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨P.q₁ s, NeZero.pos _, by exact_mod_cast hz.pow_eq_one⟩
  obtain ⟨k, -, hk⟩ := exists_zeta_pow_eq hz_fin
  let z₀ : 𝓞 (P.E₀ s) := P.zeta₀Int s ^ k
  have hz_eq : algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s)) z₀ = z := by
    have hmap : algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s)) (P.zeta₀Int s) = P.zetaInt s :=
      RingOfIntegers.ext rfl
    rw [show z₀ = P.zeta₀Int s ^ k from rfl, map_pow, hmap]
    exact RingOfIntegers.ext (by simpa using hk)
  have hz₀ : IsPrimitiveRoot z₀ (P.q₁ s) :=
    (IsPrimitiveRoot.map_iff_of_injective algebraMap_ringOfIntegers_injective).1 (hz_eq.symm ▸ hz)
  rw [P.differentIdeal_E₀_eq_span_derivative_cyclotomic hz₀, map_span, Set.image_singleton,
    ← eval_map_apply, ← derivative_map, map_cyclotomic, hz_eq]

/-- For every primitive `q₁`-th root of unity `z ∈ 𝓞 E`, `Φ'_{q₁}(z)` generates the same ideal of
`𝓞 E` as `P.relDifferentGen s` (unconditional). -/
lemma span_eval_derivative_cyclotomic_eq (hz : IsPrimitiveRoot z (P.q₁ s)) :
    span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} = span {P.relDifferentGen s} := by
  rw [← P.map_differentIdeal_K_E₀_eq_span_derivative_cyclotomic hz,
    P.map_differentIdeal_K_E₀_eq_span_derivative_cyclotomic isPrimitiveRoot_zetaInt]

/-- Unconditional tower factorization of `𝔇(E/K)`. -/
lemma differentIdeal_K_E_eq_span_relDifferentGen_mul :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
      span {P.relDifferentGen s} * differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s)) := by
  have : Module.IsTorsionFree (𝓞 P.K) (𝓞 (P.E s)) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  have : Module.IsTorsionFree (𝓞 (P.E₀ s)) (𝓞 (P.E s)) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  have : Module.Finite (𝓞 P.K) (𝓞 (P.E₀ s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 P.K) (𝓞 (P.E₀ s))
  have : Module.Finite (𝓞 P.K) (𝓞 (P.E s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 P.K) (𝓞 (P.E s))
  have : Module.Finite (𝓞 (P.E₀ s)) (𝓞 (P.E s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 (P.E₀ s)) (𝓞 (P.E s))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 P.K) (𝓞 (P.E₀ s)) (𝓞 (P.E s)),
    P.map_differentIdeal_K_E₀_eq_span_derivative_cyclotomic isPrimitiveRoot_zetaInt, mul_comm]

/-- `𝔇(E/K) ≤ span {P.relDifferentGen s}` unconditionally. -/
lemma differentIdeal_K_E_le_span_relDifferentGen :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ span {P.relDifferentGen s} := by
  rw [differentIdeal_K_E_eq_span_relDifferentGen_mul]
  exact Ideal.mul_le_left

/-- `n₀ · Φ'_{q₁}(ζ) ∈ 𝔇(E/K)` unconditionally. -/
lemma n₀_mul_relDifferentGen_mem_differentIdeal_K_E :
    (P.n₀ : 𝓞 (P.E s)) * P.relDifferentGen s ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
  rw [differentIdeal_K_E_eq_span_relDifferentGen_mul, mul_comm (P.n₀ : 𝓞 (P.E s))]
  exact Ideal.mul_mem_mul (mem_span_singleton_self _) P.natCast_n₀_mem_differentIdeal_E₀_E

/-- `n₀ · q₁ ∈ 𝔇(E/K)` unconditionally. -/
lemma n₀_mul_q₁_mem_differentIdeal_K_E :
    ((P.n₀ * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 P.K) (𝓞 (P.E s)) := by
  obtain ⟨c, hc⟩ := relDifferentGen_dvd_q₁ (P := P) (s := s)
  rw [Nat.cast_mul, hc, ← mul_assoc]
  exact Ideal.mul_mem_right c _ P.n₀_mul_relDifferentGen_mem_differentIdeal_K_E

/-- `n₀ · q₁ · d ∈ 𝔇(E/ℚ)` unconditionally. -/
lemma n₀_mul_conductor_mem_differentIdeal :
    ((P.n₀ * P.q₁ s * P.d : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.K),
    map_differentIdeal_eq_span_sqrtNegDInE, Nat.cast_mul]
  exact Ideal.mul_mem_mul P.n₀_mul_q₁_mem_differentIdeal_K_E
    (mem_span_singleton.2 sqrtNegDInE_dvd_d)

/-- The number `n₀ q₁ d` lies in the different of `E`; it is the `cyclotomicConductor` of the
data. -/
lemma conductor_mem_differentIdeal :
    ((P.n₀ * P.q₁ s * P.d : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s)) :=
  P.n₀_mul_conductor_mem_differentIdeal

/-- `𝓞 E = (𝓞 N)[β_K]` (from coprimality of `𝔇(N/ℚ)` and `𝔇(K/ℚ)`, unconditional). -/
lemma adjoin_N_betaKInE_eq_top : (𝓞 (P.N s))[P.betaKInE s] = ⊤ := by
  have : Module.IsTorsionFree (𝓞 (P.N s)) (𝓞 (P.E s)) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  have : Module.Finite (𝓞 (P.N s)) (𝓞 (P.E s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 (P.N s)) (𝓞 (P.E s))
  have hcop_n₀q₁ : IsCoprime ((P.n₀ : 𝓞 (P.E s)) * P.relDifferentGen s) (P.sqrtNegDInE s) := by
    have h := (P.coprime_n₀_d.mul_left (P.coprime_q₁_d s)).cast (R := 𝓞 (P.E s))
    rw [Nat.cast_mul] at h
    exact h.mono (mul_dvd_mul dvd_rfl relDifferentGen_dvd_q₁) sqrtNegDInE_dvd_d
  have h_cop : IsCoprime ((differentIdeal ℤ (𝓞 (P.N s))).map (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))))
      ((differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E s)))) := by
    rw [map_differentIdeal_eq_span_sqrtNegDInE, Ideal.isCoprime_iff_sup_eq, _root_.eq_top_iff]
    have htop : span {(P.n₀ : 𝓞 (P.E s)) * P.relDifferentGen s} ⊔ span {P.sqrtNegDInE s} = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 ((isCoprime_span_singleton_iff _ _).2 hcop_n₀q₁)
    rw [← htop]
    exact sup_le_sup_right (Ideal.le_of_dvd P.map_differentIdeal_N_dvd_span) _
  have h_dvd : span {P.sqrtNegDInE s} ∣ differentIdeal (𝓞 (P.N s)) (𝓞 (P.E s)) := by
    rw [← map_differentIdeal_eq_span_sqrtNegDInE]
    exact IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ (𝓞 (P.E s)) (𝓞 (P.N s))
      (𝓞 P.K) h_cop
  have h_gen : (P.N s)[(P.betaKInE s : P.E s)] = ⊤ := by
    rw [_root_.eq_top_iff]
    intro x _
    let S_sub : IntermediateField ℚ ℂ :=
      ((IntermediateField.adjoin (P.N s) ({(P.betaKInE s : P.E s)} : Set (P.E s))).restrictScalars ℚ).map
        (P.E_field s).val
    have hN_le : P.N_field s ≤ S_sub := fun a ha ↦
      ⟨algebraMap (P.N s) (P.E s) ⟨a, ha⟩, IntermediateField.algebraMap_mem _ (⟨a, ha⟩ : P.N s), rfl⟩
    have hK_le : P.K ≤ S_sub := by
      rw [Parameters.K, QuadField, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      have hsqd_mem : (P.sqrtNegDInE s : P.E s) ∈
          IntermediateField.adjoin (P.N s) ({(P.betaKInE s : P.E s)} : Set (P.E s)) := by
        have hβ : (P.betaKInE s : P.E s) ∈
            IntermediateField.adjoin (P.N s) ({(P.betaKInE s : P.E s)} : Set (P.E s)) :=
          IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
        have h2β : 2 * (P.betaKInE s : P.E s) - 1 = (P.sqrtNegDInE s : P.E s) := by
          have h1 : (2 : 𝓞 (P.E s)) * P.betaKInE s - 1 = P.sqrtNegDInE s := by
            change 2 * algebraMap (𝓞 P.K) (𝓞 (P.E s)) (betaK P.d) - 1 =
              algebraMap (𝓞 P.K) (𝓞 (P.E s)) (sqrtNegDInt P.d)
            rw [← map_ofNat (algebraMap (𝓞 P.K) (𝓞 (P.E s))) 2, ← map_mul,
              ← map_one (algebraMap (𝓞 P.K) (𝓞 (P.E s))), ← map_sub]
          simpa [map_sub, map_mul, map_ofNat, map_one] using
            congrArg (algebraMap (𝓞 (P.E s)) (P.E s)) h1
        rw [← h2β]
        exact sub_mem (mul_mem (ofNat_mem _ 2) hβ) (one_mem _)
      exact ⟨(P.sqrtNegDInE s : P.E s), hsqd_mem, by
        change ((P.sqrtNegDInE s).val : ℂ) = Complex.I * ↑√↑P.d
        rw [coe_sqrtNegDInE]
        exact QuadField.sqrtNegD_coe P.d⟩
    have hE_le : P.E_field s ≤ S_sub := sup_le hK_le hN_le
    obtain ⟨z, hz, hzx⟩ := hE_le x.2
    have hmem_adjoin : x ∈ IntermediateField.adjoin (P.N s) ({(P.betaKInE s : P.E s)} : Set (P.E s)) :=
      Subtype.ext hzx ▸ hz
    have : Algebra.IsAlgebraic (P.N s) (P.E s) := Algebra.IsAlgebraic.of_finite (P.N s) (P.E s)
    rwa [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y _ ↦ Algebra.IsAlgebraic.isAlgebraic y)]
  let f : (𝓞 (P.N s))[X] := X ^ 2 - X + C ((((P.d + 1) / 4 : ℕ) : 𝓞 (P.N s)))
  have h_root : aeval (P.betaKInE s) f = 0 := by
    have hmul := P.betaKInE_mul_one_sub s
    simp only [f, map_add, map_sub, map_pow, aeval_X, map_natCast]
    linear_combination -hmul
  have h_deriv : aeval (P.betaKInE s) f.derivative = P.sqrtNegDInE s := by
    simp only [f, derivative_add, derivative_X_pow, derivative_X, derivative_C,
      add_zero, map_sub, map_mul, aeval_C, aeval_X, map_one, Nat.reduceSub, pow_one]
    change 2 * algebraMap (𝓞 P.K) (𝓞 (P.E s)) (betaK P.d) - 1 =
      algebraMap (𝓞 P.K) (𝓞 (P.E s)) (sqrtNegDInt P.d)
    rw [← map_ofNat (algebraMap (𝓞 P.K) (𝓞 (P.E s))) 2, ← map_mul,
      ← map_one (algebraMap (𝓞 P.K) (𝓞 (P.E s))), ← map_sub]
  exact (differentIdeal_eq_span_of_dvd (P.N s) h_gen f h_root h_deriv h_dvd).2

/-- Two ring maps from `𝓞 E` agree if they agree on `𝓞 N` and at `betaKInE`. -/
lemma ringHom_ext_N_betaKInE {R : Type*} [CommRing R] {f g : 𝓞 (P.E s) →+* R}
    (h_N : f.comp (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))) =
      g.comp (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))))
    (h_beta : f (P.betaKInE s) = g (P.betaKInE s)) : f = g := by
  let _ : Algebra (𝓞 (P.N s)) R := (f.comp (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)))).toAlgebra
  let fA : 𝓞 (P.E s) →ₐ[𝓞 (P.N s)] R := { f with commutes' := fun _ ↦ rfl }
  let gA : 𝓞 (P.E s) →ₐ[𝓞 (P.N s)] R :=
    { g with commutes' := fun x ↦ (RingHom.congr_fun h_N x).symm }
  have hA : fA = gA :=
    AlgHom.ext_of_adjoin_eq_top (P.adjoin_N_betaKInE_eq_top) fun x hx ↦ by
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact h_beta
  exact RingHom.ext fun x ↦ AlgHom.congr_fun hA x

/-! ### The imaginary generator -/

/-- The generator `relDifferentGen` of the different of `E/K` is the product of `ζ - a`, where
`ζ = zetaInt` is the chosen primitive `q₁`-th root of unity in `𝓞 E` and `a` runs over the other
primitive `q₁`-th roots of unity. -/
lemma relDifferentGen_eq_prod_sub [DecidableEq (𝓞 (P.E s))] :
    P.relDifferentGen s =
      ∏ a ∈ (primitiveRoots (P.q₁ s) (𝓞 (P.E s))).erase (P.zetaInt s), (P.zetaInt s - a) := by
  rw [relDifferentGen, cyclotomic_eq_prod_X_sub_primitiveRoots isPrimitiveRoot_zetaInt,
    ← mul_prod_erase _ _ ((mem_primitiveRoots (pos _)).2 isPrimitiveRoot_zetaInt)]
  simp [eval_prod]

/-- For every primitive `q₁`-th root of unity `a` in `𝓞 E`, some `u` with `star u * u = 1` makes
`u * (ζ - a)` fixed by complex conjugation `star`. -/
lemma exists_unit_mul_zetaInt_sub_real {a : 𝓞 (P.E s)} (ha : IsPrimitiveRoot a (P.q₁ s)) :
    ∃ u : 𝓞 (P.E s), star u * u = 1 ∧ star (u * (P.zetaInt s - a)) = u * (P.zetaInt s - a) := by
  obtain ⟨l, -, hl, rfl⟩ := isPrimitiveRoot_zetaInt.isPrimitiveRoot_iff.1 ha
  obtain ⟨e, rfl⟩ : Odd l :=
    (hl.of_dvd_right ((dvd_pow_self 2 s.succ_ne_zero).trans two_pow_dvd_q₁)).odd_of_right
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 (P.E s), i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  set ξ : 𝓞 (P.E s) := P.zetaInt s
  have h_unit (n : ℕ) : star ξ ^ n * ξ ^ n = 1 := star_zetaInt_pow_mul_zetaInt_pow_eq_one n
  have h_factor : star ξ ^ (e + 1) * (ξ - ξ ^ (2 * e + 1)) = star ξ ^ e - ξ ^ e := by
    linear_combination star ξ ^ e * h_unit 1 - ξ ^ e * h_unit (e + 1)
  refine ⟨i * star ξ ^ (e + 1), ?_, ?_⟩
  · rw [star_mul', hi_star, star_pow, star_star]
    linear_combination -(star ξ ^ (e + 1) * ξ ^ (e + 1)) * hi_sq + h_unit (e + 1)
  · rw [mul_assoc, h_factor, star_mul', hi_star, star_sub, star_pow, star_pow, star_star]
    ring

/-- Some `c` in `𝓞 E` with `star c * c = 1` makes `c * relDifferentGen` fixed by `star`. -/
lemma exists_unit_mul_relDifferentGen_real :
    ∃ c : 𝓞 (P.E s), star c * c = 1 ∧ star (c * P.relDifferentGen s) = c * P.relDifferentGen s := by
  classical
  set S : Finset (𝓞 (P.E s)) := (primitiveRoots (P.q₁ s) (𝓞 (P.E s))).erase (P.zetaInt s)
  have h_factor : ∀ a ∈ S, ∃ u : 𝓞 (P.E s), star u * u = 1 ∧
      star (u * (P.zetaInt s - a)) = u * (P.zetaInt s - a) := fun a ha ↦
    exists_unit_mul_zetaInt_sub_real (isPrimitiveRoot_of_mem_primitiveRoots (mem_of_mem_erase ha))
  choose! u hu hu_real using h_factor
  refine ⟨∏ a ∈ S, u a, ?_, ?_⟩
  · rw [star_prod, ← prod_mul_distrib, prod_eq_one hu]
  · rw [relDifferentGen_eq_prod_sub, ← prod_mul_distrib, star_prod, prod_congr rfl hu_real]

/-- A chosen `c` in `𝓞 E` with `star c * c = 1` such that `c * relDifferentGen` is fixed by
`star`. -/
def differentGenPhase (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (exists_unit_mul_relDifferentGen_real (P := P) (s := s)).choose

lemma star_differentGenPhase_mul_self : star (P.differentGenPhase s) * P.differentGenPhase s = 1 :=
  exists_unit_mul_relDifferentGen_real.choose_spec.1

lemma star_differentGenPhase_mul_relDifferentGen :
    star (P.differentGenPhase s * P.relDifferentGen s) = P.differentGenPhase s * P.relDifferentGen
      s :=
  exists_unit_mul_relDifferentGen_real.choose_spec.2

lemma isUnit_differentGenPhase : IsUnit (P.differentGenPhase s) :=
  .of_mul_eq_one_right _ star_differentGenPhase_mul_self

/-- The purely imaginary generator `δ_{E₀} = c * relDifferentGen * √-d` in `𝓞 E` of the extended
different of the cyclotomic CM subfield `E₀ = K(ζ_{q₁})` (unconditional). -/
def deltaE₀ (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s)

lemma deltaE₀_def : P.deltaE₀ s = P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s) :=
  rfl

lemma star_deltaE₀ : star (P.deltaE₀ s) = -P.deltaE₀ s := by
  rw [deltaE₀_def, ← mul_assoc, star_mul', star_differentGenPhase_mul_relDifferentGen,
    star_sqrtNegDInE, mul_neg]

lemma deltaE₀_ne_zero (P : Parameters) (s : ℕ) : P.deltaE₀ s ≠ 0 := by
  rw [deltaE₀_def]
  have hsq : P.sqrtNegDInE s ≠ 0 := by
    intro h0
    have := P.sqrtNegDInE_sq (s := s)
    rw [h0, zero_pow two_ne_zero] at this
    exact (Nat.cast_ne_zero.2 P.d_prime.ne_zero) (neg_eq_zero.1 this.symm)
  exact mul_ne_zero isUnit_differentGenPhase.ne_zero
    (mul_ne_zero (coe_ne_zero_iff.1 (P.relDifferentGen_ne_zero s)) hsq)

/-- The extension of `𝔇(E₀/ℚ)` to `𝓞 E` is generated by `P.deltaE₀ s`. -/
lemma map_differentIdeal_E₀_eq_span (P : Parameters) (s : ℕ) :
    (differentIdeal ℤ (𝓞 (P.E₀ s))).map (algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s))) =
      span {P.deltaE₀ s} := by
  have : Module.IsTorsionFree (𝓞 P.K) (𝓞 (P.E₀ s)) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  have : Module.Finite (𝓞 P.K) (𝓞 (P.E₀ s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 P.K) (𝓞 (P.E₀ s))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.K) (𝓞 (P.E₀ s)),
    Ideal.map_mul, Ideal.map_map,
    show (algebraMap (𝓞 (P.E₀ s)) (𝓞 (P.E s))).comp (algebraMap (𝓞 P.K) (𝓞 (P.E₀ s))) =
      algebraMap (𝓞 P.K) (𝓞 (P.E s)) from RingHom.ext fun _ ↦ RingOfIntegers.ext rfl,
    P.map_differentIdeal_K_E₀_eq_span_derivative_cyclotomic isPrimitiveRoot_zetaInt,
    map_differentIdeal_eq_span_sqrtNegDInE, span_singleton_mul_span_singleton,
    deltaE₀_def, span_singleton_mul_left_unit isUnit_differentGenPhase]

/-- Unconditional tower factorization `𝔇(E/ℚ) = 𝔇(E/E₀) * span {P.deltaE₀ s}`. -/
lemma differentIdeal_Z_E_eq_span_deltaE₀_mul :
    differentIdeal ℤ (𝓞 (P.E s)) =
      differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s)) * span {P.deltaE₀ s} := by
  have : Module.IsTorsionFree (𝓞 (P.E₀ s)) (𝓞 (P.E s)) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  have : Module.Finite (𝓞 (P.E₀ s)) (𝓞 (P.E s)) :=
    Module.Finite.of_restrictScalars_finite ℤ (𝓞 (P.E₀ s)) (𝓞 (P.E s))
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (P.E₀ s)) (𝓞 (P.E s)),
    P.map_differentIdeal_E₀_eq_span s]

lemma norm_Φ_differentGenPhase (v : P.Φ s) : ‖Φ v (P.differentGenPhase s).val‖ = 1 := by
  have h_sq : ‖Φ v (P.differentGenPhase s).val‖ ^ 2 = 1 := by
    simpa [sq] using congrArg (fun x : 𝓞 (P.E s) ↦ ‖Φ v x.val‖) star_differentGenPhase_mul_self
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h_sq

lemma infinitePlace_apply_deltaE₀ (v : P.Φ s) :
    v (P.deltaE₀ s).val = v (P.relDifferentGen s).val * √P.d := by
  have apply_eq_norm (x : P.E s) : v x = ‖Φ v x‖ := by rw [← apply, mk_Φ]
  have h_sqrt : ‖Φ v (P.sqrtNegDInE s).val‖ = √P.d := by simp
  simp only [apply_eq_norm, deltaE₀_def, map_mul, norm_mul, norm_Φ_differentGenPhase, h_sqrt,
    one_mul]

/-- Purely imaginary multiple `ϖ = n₀ · δ_{E₀} ∈ 𝔇(E/ℚ)` of the different. -/
def imagDeltaE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (P.n₀ : 𝓞 (P.E s)) * P.deltaE₀ s

lemma imagDeltaE_def : P.imagDeltaE s = (P.n₀ : 𝓞 (P.E s)) * P.deltaE₀ s := rfl

lemma star_imagDeltaE : star (P.imagDeltaE s) = -P.imagDeltaE s := by
  rw [imagDeltaE_def, star_mul', star_natCast, star_deltaE₀, mul_neg]

lemma deltaE_ne_zero (P : Parameters) (s : ℕ) : P.imagDeltaE s ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne P.n₀)) (P.deltaE₀_ne_zero s)

lemma imagDeltaE_mem_differentIdeal (P : Parameters) (s : ℕ) :
    P.imagDeltaE s ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  rw [differentIdeal_Z_E_eq_span_deltaE₀_mul, imagDeltaE_def]
  exact Ideal.mul_mem_mul P.natCast_n₀_mem_differentIdeal_E₀_E (mem_span_singleton_self _)

lemma infinitePlace_apply_imagDeltaE (v : P.Φ s) :
    v (P.imagDeltaE s).val = (P.n₀ : ℝ) * v (P.deltaE₀ s).val := by
  have h_coe : (P.imagDeltaE s).val = (P.n₀ : P.E s) * (P.deltaE₀ s).val := by
    simp [imagDeltaE_def]
  rw [h_coe, map_mul]
  have h_nat : v (P.n₀ : P.E s) = (P.n₀ : ℝ) := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [h_nat]

/-- Excess-ideal factorization: `span {P.imagDeltaE s} = 𝔇(E/ℚ) * K` with `n₀ ∈ K`
(directly supplies `FillingData.uFin_dvd_cW` with `cW = P.n₀`). -/
lemma exists_excessIdeal (P : Parameters) (s : ℕ) :
    ∃ K : Ideal (𝓞 (P.E s)),
      span {P.imagDeltaE s} = differentIdeal ℤ (𝓞 (P.E s)) * K ∧
      (P.n₀ : 𝓞 (P.E s)) ∈ K := by
  obtain ⟨K, hK⟩ := P.differentIdeal_E₀_dvd_n₀ s
  refine ⟨K, ?_, ?_⟩
  · calc span {P.imagDeltaE s}
        = span {(P.n₀ : 𝓞 (P.E s))} * span {P.deltaE₀ s} := by
            rw [imagDeltaE_def, span_singleton_mul_span_singleton]
      _ = (differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s)) * K) * span {P.deltaE₀ s} := by rw [← hK]
      _ = (differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s)) * span {P.deltaE₀ s}) * K := by ring
      _ = differentIdeal ℤ (𝓞 (P.E s)) * K := by rw [← differentIdeal_Z_E_eq_span_deltaE₀_mul]
  · have hle : span {(P.n₀ : 𝓞 (P.E s))} ≤ K := hK ▸ Ideal.mul_le_right
    exact hle (mem_span_singleton_self _)

/-- Unconditional lower root-discriminant bound: `∏ v, |δ_{E₀}|_v ≤ rd_E ^ f`. -/
lemma prod_deltaE₀_le_rootDiscr_pow :
    ∏ v : P.Φ s, v (P.deltaE₀ s).val ≤ rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s) := by
  have h_absNorm_le : absNorm (span {P.deltaE₀ s}) ≤ (NumberField.discr (P.E s)).natAbs := by
    rw [← absNorm_differentIdeal (P.E s) (𝓞 (P.E s)), differentIdeal_Z_E_eq_span_deltaE₀_mul, map_mul]
    have hpos : 0 < absNorm (differentIdeal (𝓞 (P.E₀ s)) (𝓞 (P.E s))) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp differentIdeal_ne_bot)
    exact Nat.le_mul_of_pos_left _ hpos
  rw [← sq_le_sq₀ (prod_nonneg fun v _ ↦ apply_nonneg v _) (pow_pos (rootDiscr_pos _) _).le]
  calc (∏ v : P.Φ s, v (P.deltaE₀ s).val) ^ 2 = |(norm ℚ (P.deltaE₀ s).val : ℝ)| := by
        simpa [prod_pow] using prod_eq_abs_norm (P.deltaE₀ s).val
    _ ≤ |(NumberField.discr (P.E s) : ℝ)| := by
        simpa [← coe_norm_int] using (Nat.cast_le (α := ℝ)).2 h_absNorm_le
    _ = (rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s)) ^ 2 := by rw [abs_discr_eq_rootDiscr_pow]

/-- Unconditional upper root-discriminant bound: `rd_E ^ f ≤ ∏ v, |n₀ · δ_{E₀}|_v`. -/
lemma rootDiscr_pow_le_prod_deltaE :
    rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s) ≤ ∏ v : P.Φ s, v (P.imagDeltaE s).val := by
  have h_dvd : differentIdeal ℤ (𝓞 (P.E s)) ∣ span {P.imagDeltaE s} :=
    Ideal.dvd_span_singleton.2 (P.imagDeltaE_mem_differentIdeal s)
  have h_norm_dvd : (NumberField.discr (P.E s)).natAbs ∣ absNorm (span {P.imagDeltaE s}) := by
    rw [← absNorm_differentIdeal (P.E s) (𝓞 (P.E s))]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h_dvd)
  have h_pos : 0 < absNorm (span {P.imagDeltaE s}) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (Ideal.span_singleton_eq_bot.not.2 (P.deltaE_ne_zero s)))
  have h_le : (NumberField.discr (P.E s)).natAbs ≤ absNorm (span {P.imagDeltaE s}) :=
    Nat.le_of_dvd h_pos h_norm_dvd
  rw [← sq_le_sq₀ (pow_pos (rootDiscr_pos _) _).le (prod_nonneg fun v _ ↦ apply_nonneg v _)]
  calc (rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s)) ^ 2 = |(NumberField.discr (P.E s) : ℝ)| := by
        rw [abs_discr_eq_rootDiscr_pow]
    _ ≤ |(norm ℚ (P.imagDeltaE s).val : ℝ)| := by
        simpa [← coe_norm_int] using (Nat.cast_le (α := ℝ)).2 h_le
    _ = (∏ v : P.Φ s, v (P.imagDeltaE s).val) ^ 2 := by
        simpa [prod_pow] using (prod_eq_abs_norm (P.imagDeltaE s).val).symm

/-- The purely imaginary element `δ = n₀ · δ_{E₀}` of the different of `E`. -/
def deltaE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) := P.imagDeltaE s

lemma deltaE_def : P.deltaE s =
    (P.n₀ : 𝓞 (P.E s)) * (P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s)) :=
  rfl

lemma star_deltaE : star (P.deltaE s) = -P.deltaE s := P.star_imagDeltaE

lemma deltaE_mem_differentIdeal : P.deltaE s ∈ differentIdeal ℤ (𝓞 (P.E s)) :=
  P.imagDeltaE_mem_differentIdeal s

lemma infinitePlace_apply_deltaE (v : P.Φ s) :
    v (P.deltaE s).val = P.n₀ * (v (P.relDifferentGen s).val * √P.d) := by
  rw [deltaE, infinitePlace_apply_imagDeltaE, infinitePlace_apply_deltaE₀]

end Different

/-!
## Decomposition of rational primes in `E` and per-`ι` Frobenius on `N_gal`
-/

section Decomposition

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Quotient FiniteField Algebra CharP ZMod
  IsCyclotomicExtension
  NeZero _root_.New.QuadField Polynomial ComplexConjugate
open scoped Pointwise

attribute [local instance] Quotient.field ZMod.algebra

variable {P : Parameters} {s p : ℕ}

lemma ne_two_of_not_dvd_q₁ (hp_not_dvd : ¬p ∣ P.q₁ s) : p ≠ 2 := by
  rintro rfl
  exact hp_not_dvd ((dvd_pow_self 2 s.succ_ne_zero).trans two_pow_dvd_q₁)

lemma chiK_eq_one_of_modEq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) : chiK P.d p = 1 := by
  simp [(natCast_eq_natCast_iff p 1 P.d).2 hp_modEq.of_mul_left]

variable [hp : Fact p.Prime] {w : FinPlace (P.E s)}

lemma isCoprime_q₀_of_not_dvd (hp_not_dvd : ¬p ∣ P.q₁ s) : IsCoprime (p : ℤ) P.q₀ :=
  Nat.isCoprime_iff_coprime.2 <| hp.out.coprime_iff_not_dvd.2 fun h_dvd ↦
    hp_not_dvd (h_dvd.mul_right (towerDeg s))

lemma chiK_pow_eq_one_or_neg_one (hp_not_dvd : ¬p ∣ P.d) (n : ℕ) :
    chiK P.d p ^ n = 1 ∨ chiK P.d p ^ n = -1 := by
  rcases chiK_cases P.d p with ⟨h_eq, -⟩ | ⟨-, h_chi | h_chi⟩
  · exact absurd h_eq.dvd hp_not_dvd
  · simp [h_chi]
  · simpa [h_chi] using neg_one_pow_eq_or ℤ n

/-- Let `p ∤ q₁ d` be prime and `w` a place above `p`. Then `p` does not lie in `w ^ 2`. -/
lemma natCast_notMem_sq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := by
  have hp_not_dvd' : ¬p ∣ P.n₀ * P.q₁ s * P.d := by
    intro h
    rcases hp.out.dvd_mul.1 h with h1 | hd
    · rcases hp.out.dvd_mul.1 h1 with hn₀ | hq₁
      · exact hp_not_dvd (((P.toFieldData.dvd_q₀_of_dvd_n₀ hp.out hn₀).mul_right
          (towerDeg s)).mul_right P.d)
      · exact hp_not_dvd (hq₁.mul_right P.d)
    · exact hp_not_dvd (hd.mul_left (P.q₁ s))
  refine fun h_sq ↦ hp_not_dvd' ((w.natCast_mem_iff_dvd hp_mem).1 ?_)
  exact le_of_dvd (dvd_differentIdeal_of_mem_sq h_sq) n₀_mul_conductor_mem_differentIdeal

/-- Let `p ∤ q₁ d` be prime and `w` a finite place of `E` above `p`. Then `w.intValuation p = exp (-1)`. -/
lemma intValuation_natCast_eq_exp_neg_one (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    w.intValuation p = WithZero.exp (-1) := by
  have mult : multiplicity w.asIdeal (span {(p : 𝓞 (P.E s))}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using hp_mem)
      (by simpa using natCast_notMem_sq hp_mem hp_not_dvd)
  simp [intValuation_eq_exp_neg_multiplicity, ne, mult]

/-! ### Unramifiedness and splitting of `E / E⁺` -/

/-- `E / E⁺` is unramified at every finite place of `E⁺`. -/
lemma isUnramifiedIn_E_maximalReal (P : Parameters) (s : ℕ)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield (P.E s)))) :
    Algebra.IsUnramifiedIn (𝓞 (P.E s)) v.asIdeal :=
  Lib.BrumerStark.isUnramifiedIn_of_hasPrimitiveRoot5040 (P.E s) v

/-- Every finite place `w` of `E` above a prime `p ∣ q₀`
splits in `E / E⁺` (`star w ≠ w`). -/
lemma star_ne_self_of_dvd_q₀ (hp_dvd : p ∣ P.q₀) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    star w ≠ w := by
  have hp_div4 : p ∣ (P.d + 1) / 4 :=
    P.dvd_d_add_one_div_four_of_dvd_q₁ hp.out (hp_dvd.mul_right (towerDeg s))
  have hsum : P.betaKInE s + star (P.betaKInE s) = 1 := by
    rw [star_betaKInE]; ring
  have hprod : P.betaKInE s * star (P.betaKInE s) ∈ w.asIdeal := by
    rw [star_betaKInE, betaKInE_mul_one_sub]
    obtain ⟨m, hm⟩ := hp_div4
    rw [hm, Nat.cast_mul]
    exact w.asIdeal.mul_mem_right _ hp_mem
  obtain ⟨z, hz, hz'⟩ := Lib.RelativeDifferent.exists_mem_star_notMem hsum hprod
  intro hstar
  have hz_star : z ∈ (star w).asIdeal := hstar.symm ▸ hz
  exact hz' (mem_star_place.1 hz_star)

/-- Every finite place `w` of `E` above `d` splits in
`E / E⁺` (`star w ≠ w`). -/
lemma star_ne_self_of_dvd_d (P : Parameters) (s : ℕ) {w : FinPlace (P.E s)}
    (hd_mem : (P.d : 𝓞 (P.E s)) ∈ w.asIdeal) : star w ≠ w := by
  classical
  let ζ₀ : 𝓞 (P.E s) := P.zetaInt s ^ towerDeg s
  have hζ₀ : IsPrimitiveRoot ζ₀ P.q₀ :=
    isPrimitiveRoot_zetaInt.pow (NeZero.pos _) (mul_comm P.q₀ (towerDeg s))
  have hζ₀_mul_star : ζ₀ * star ζ₀ = 1 := by
    rw [mul_comm, star_pow]
    exact star_zetaInt_pow_mul_zetaInt_pow_eq_one (towerDeg s)
  have h_dvd_q₀ : ∀ k : ℕ, 0 < k → k < P.q₀ → 1 - ζ₀ ^ k ∣ (P.q₀ : 𝓞 (P.E s)) := by
    intro k hk0 hklt
    have hpoly : (X ^ P.q₀ - 1 : (𝓞 (P.E s))[X]) =
        ∏ j ∈ Finset.range P.q₀, (X - C (ζ₀ ^ j)) := by
      apply Polynomial.map_injective (algebraMap (𝓞 (P.E s)) (P.E s)) RingOfIntegers.coe_injective
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_prod]
      have hmap : ∀ j ∈ Finset.range P.q₀,
          (X - C (ζ₀ ^ j)).map (algebraMap (𝓞 (P.E s)) (P.E s)) =
            X - C ((ζ₀ : P.E s) ^ j) := fun j _ ↦ by
        simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [Finset.prod_congr rfl hmap]
      have hζ₀_E : IsPrimitiveRoot (ζ₀ : P.E s) P.q₀ :=
        hζ₀.map_of_injective RingOfIntegers.coe_injective
      have hmon_lhs : (X ^ P.q₀ - 1 : (P.E s)[X]).Monic :=
        Polynomial.monic_X_pow_sub_C 1 (NeZero.ne P.q₀)
      have hmon_rhs : (∏ j ∈ Finset.range P.q₀, (X - C ((ζ₀ : P.E s) ^ j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hdvd : (∏ j ∈ Finset.range P.q₀, (X - C ((ζ₀ : P.E s) ^ j))) ∣
          (X ^ P.q₀ - 1 : (P.E s)[X]) := by
        refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ ?_
        · intro a ha b hb hab
          refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.2 fun h ↦ ?_))
          exact hab (hζ₀_E.injOn_pow (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) h)
        · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
            pow_mul, hζ₀_E.pow_eq_one, one_pow, sub_self]
      have hdeg_lhs : (X ^ P.q₀ - 1 : (P.E s)[X]).natDegree = P.q₀ := by
        simpa using Polynomial.natDegree_X_pow_sub_C (n := P.q₀) (a := (1 : P.E s))
      have hdeg_rhs : (∏ j ∈ Finset.range P.q₀, (X - C ((ζ₀ : P.E s) ^ j))).natDegree = P.q₀ := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp_rw [Polynomial.natDegree_X_sub_C]
        simp
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_rhs hmon_lhs hdvd
        (by rw [hdeg_lhs, hdeg_rhs])
    have hfac : (X ^ P.q₀ - 1 : (𝓞 (P.E s))[X]) =
        (X - 1) * ∏ j ∈ (Finset.range P.q₀).erase 0, (X - C (ζ₀ ^ j)) := by
      rw [hpoly, ← Finset.mul_prod_erase (Finset.range P.q₀) _
        (Finset.mem_range.2 (NeZero.pos P.q₀)), pow_zero, map_one]
    have hq₀_eq : (P.q₀ : 𝓞 (P.E s)) = ∏ j ∈ (Finset.range P.q₀).erase 0, (1 - ζ₀ ^ j) := by
      have hderiv := congrArg (fun f : (𝓞 (P.E s))[X] ↦ f.derivative.eval 1) hfac
      simpa [derivative_mul, derivative_pow, eval_prod] using hderiv
    rw [hq₀_eq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hk0.ne', Finset.mem_range.2 hklt⟩)
  intro hstar
  have : Fact P.d.Prime := ⟨P.d_prime⟩
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) P.d := w.charP_quotient hd_mem
  have : Finite (𝓞 (P.E s) ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  have : Module.Finite (ZMod P.d) (𝓞 (P.E s) ⧸ w.asIdeal) := Module.Finite.of_finite
  let π : 𝓞 (P.E s) →+* 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  let f : (𝓞 (P.E s) ⧸ w.asIdeal) →+* (𝓞 (P.E s) ⧸ w.asIdeal) :=
    Ideal.Quotient.lift w.asIdeal (π.comp (starRingEnd (𝓞 (P.E s)))) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (mem_star_place.1 (hstar.symm ▸ ha))
  let x : 𝓞 (P.E s) ⧸ w.asIdeal := π ζ₀
  let y : 𝓞 (P.E s) ⧸ w.asIdeal := π (star ζ₀)
  have hx_int : IsIntegral (ZMod P.d) x := Algebra.IsIntegral.isIntegral x
  have hirr : Irreducible (minpoly (ZMod P.d) x) := minpoly.irreducible hx_int
  have hcomp : f.comp (algebraMap (ZMod P.d) (𝓞 (P.E s) ⧸ w.asIdeal)) =
      algebraMap (ZMod P.d) (𝓞 (P.E s) ⧸ w.asIdeal) := Subsingleton.elim _ _
  let fA : (𝓞 (P.E s) ⧸ w.asIdeal) →ₐ[ZMod P.d] (𝓞 (P.E s) ⧸ w.asIdeal) :=
    { f with commutes' := fun r ↦ RingHom.congr_fun hcomp r }
  have hy_root : aeval y (minpoly (ZMod P.d) x) = 0 := by
    have hfx : fA x = y := rfl
    rw [← hfx, aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨i, -, hi⟩ := exists_pow_card_pow_eq_of_root hirr (minpoly.aeval (ZMod P.d) x) hy_root
  rw [Nat.card_zmod] at hi
  have hpow_one : π (ζ₀ ^ (P.d ^ i + 1)) = 1 := by
    rw [pow_succ, map_mul, map_pow, hi, ← map_mul, mul_comm, hζ₀_mul_star, map_one]
  have hmem_w : 1 - ζ₀ ^ (P.d ^ i + 1) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hpow_one, sub_self]
  let r : ℕ := (P.d ^ i + 1) % P.q₀
  have hpow_mod : ζ₀ ^ (P.d ^ i + 1) = ζ₀ ^ r := by
    conv_lhs => rw [← Nat.div_add_mod (P.d ^ i + 1) P.q₀]
    rw [pow_add, pow_mul, hζ₀.pow_eq_one, one_pow, one_mul]
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hq₀_mem : (P.q₀ : 𝓞 (P.E s)) ∈ w.asIdeal :=
      mem_of_dvd w.asIdeal (h_dvd_q₀ r (Nat.pos_of_ne_zero hr_ne) (Nat.mod_lt _ (NeZero.pos P.q₀)))
        (hpow_mod ▸ hmem_w)
    have hd_dvd_q₀ : P.d ∣ P.q₀ := (w.natCast_mem_iff_dvd hd_mem).1 hq₀_mem
    have hcop : P.q₀.Coprime P.d := (P.coprime_q₁_d s).of_dvd_left (P.q₀.dvd_mul_right (towerDeg s))
    exact P.d_prime.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop.symm hd_dvd_q₀)
  have hdvd : P.q₀ ∣ P.d ^ i + 1 := Nat.dvd_of_mod_eq_zero hr_zero
  have hcast : ((P.d ^ i + 1 : ℕ) : ZMod P.q₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  push_cast at hcast
  exact P.d_pow_ne_neg_one i (eq_neg_of_add_eq_zero_left hcast)

@[local simp]
lemma not_dvd_q₁_mul_d_of_inert (h_inert : chiK P.d p = -1) : ¬p ∣ P.q₁ s * P.d := by
  refine hp.out.not_dvd_mul (fun hp_dvd_q₁ ↦ ?_) (fun hp_dvd_d ↦ ?_)
  · simp [P.chiK_eq_one_of_dvd hp.out hp_dvd_q₁] at h_inert
  · obtain rfl : p = P.d := (Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hp_dvd_d
    simp [natCast_self, MulChar.map_zero] at h_inert

@[local simp]
lemma not_dvd_q₁_mul_d_of_modEq_one (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d]) :
    ¬p ∣ P.q₁ s * P.d := fun h_dvd ↦ hp.out.not_dvd_one ((hp_modEq.dvd_iff h_dvd).1 dvd_rfl)

/-! ### Global conjugation and left action of `Gal(N_gal / ℚ)` on `P.Φ s` and `Hom(M'', ℂ)` -/

/-- Global complex conjugation on `P.N_gal s` as an element of `Gal(P.N_gal s / ℚ)`. -/
def conjN_gal (P : Parameters) (s : ℕ) : Gal(P.N_gal s / ℚ) :=
  (IsCMField.complexConj (P.N_gal s)).restrictScalars ℚ

@[simp]
lemma coe_conjN_gal (x : P.N_gal s) : (P.conjN_gal s x : ℂ) = star (x : ℂ) := by
  change (P.N_gal s).val.toRingHom (star x) = star ((P.N_gal s).val.toRingHom x)
  exact map_star_complex (P.N_gal s).val.toRingHom x

lemma conjN_gal_comm (σ : Gal(P.N_gal s / ℚ)) :
    P.conjN_gal s * σ = σ * P.conjN_gal s := by
  ext x
  change (P.conjN_gal s (σ x) : ℂ) = (σ (P.conjN_gal s x) : ℂ)
  rw [coe_conjN_gal]
  exact (map_star_complex ((P.N_gal s).val.toRingHom.comp σ.toRingHom) x).symm

lemma conjN_gal_sq : P.conjN_gal s ^ 2 = 1 := by
  ext x
  change (P.conjN_gal s (P.conjN_gal s x) : ℂ) = (x : ℂ)
  simp

private lemma exists_extend_algHom_complex {K₁ K₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K₂] (hle : K₁ ≤ K₂) (σ : K₁ →ₐ[ℚ] ℂ) :
    ∃ ψ : K₂ →ₐ[ℚ] ℂ, ∀ x : K₁, ψ ⟨x.1, hle x.2⟩ = σ x := by
  let _ : Algebra K₁ K₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower ℚ K₁ K₂ := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional K₁ K₂ := FiniteDimensional.right ℚ K₁ K₂
  have : Algebra.IsAlgebraic K₁ K₂ := Algebra.IsAlgebraic.of_finite K₁ K₂
  obtain ⟨ψ, hψ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := K₂) σ
  exact ⟨ψ, fun x ↦ AlgHom.congr_fun hψ x⟩

/-- Every `ℚ`-embedding `N →ₐ[ℚ] ℂ` lands inside `N_gal`. -/
def liftNToN_gal (ψ : P.N s →ₐ[ℚ] ℂ) : P.N s →ₐ[ℚ] P.N_gal s :=
  ψ.codRestrict (P.N_gal s).toSubalgebra fun x ↦ by
    rw [N_gal, _root_.normalClosure_def]
    exact (le_iSup (fun τ : P.N s →ₐ[ℚ] ℂ ↦ τ.fieldRange) ψ :
      ψ.fieldRange ≤ ⨆ τ : P.N s →ₐ[ℚ] ℂ, τ.fieldRange) ⟨x, rfl⟩

/-- Every `ℚ`-embedding `M'' →ₐ[ℚ] ℂ` lands inside `N_gal`. -/
def liftM''ToN_gal (ν : P.M'' →ₐ[ℚ] ℂ) : P.M'' →ₐ[ℚ] P.N_gal s :=
  ν.codRestrict (P.N_gal s).toSubalgebra fun x ↦ by
    obtain ⟨ψ, hψ⟩ := exists_extend_algHom_complex (P.M''_le_N s) ν
    rw [← hψ x, N_gal, _root_.normalClosure_def]
    exact (le_iSup (fun τ : P.N s →ₐ[ℚ] ℂ ↦ τ.fieldRange) ψ :
      ψ.fieldRange ≤ ⨆ τ : P.N s →ₐ[ℚ] ℂ, τ.fieldRange) ⟨⟨x.1, P.M''_le_N s x.2⟩, rfl⟩

@[simp]
lemma coe_liftNToN_gal (ψ : P.N s →ₐ[ℚ] ℂ) (x : P.N s) : (liftNToN_gal ψ x : ℂ) = ψ x := rfl

@[simp]
lemma coe_liftM''ToN_gal (ν : P.M'' →ₐ[ℚ] ℂ) (x : P.M'') :
    (liftM''ToN_gal (s := s) ν x : ℂ) = ν x := rfl

@[simp]
lemma resN_equivNAlgHom_symm (ψ : P.N s →ₐ[ℚ] ℂ) :
    P.resN s ((P.equivNAlgHom s).symm ψ) = ψ :=
  (P.equivNAlgHom s).apply_symm_apply ψ

private lemma liftNToN_gal_comp_act (σ : Gal(P.N_gal s / ℚ)) (ψ : P.N s →ₐ[ℚ] ℂ) (x : P.N s) :
    liftNToN_gal ((P.N_gal s).val.comp (σ.toAlgHom.comp (liftNToN_gal ψ))) x =
      σ (liftNToN_gal ψ x) :=
  Subtype.ext rfl

private lemma liftM''ToN_gal_comp_act (σ : Gal(P.N_gal s / ℚ)) (ν : P.M'' →ₐ[ℚ] ℂ) (x : P.M'') :
    liftM''ToN_gal (s := s) ((P.N_gal s).val.comp (σ.toAlgHom.comp (liftM''ToN_gal (s := s) ν))) x =
      σ (liftM''ToN_gal (s := s) ν x) :=
  Subtype.ext rfl

/-- Left action of `Gal(N_gal / ℚ)` on `Hom(N, ℂ)` transported to `P.Φ s`. -/
def actGalN (P : Parameters) (s : ℕ) : Gal(P.N_gal s / ℚ) →* Equiv.Perm (P.Φ s) where
  toFun σ :=
    { toFun := fun v ↦ (P.equivNAlgHom s).symm ((P.N_gal s).val.comp (σ.toAlgHom.comp (liftNToN_gal (P.resN s v))))
      invFun := fun v ↦ (P.equivNAlgHom s).symm ((P.N_gal s).val.comp (σ⁻¹.toAlgHom.comp (liftNToN_gal (P.resN s v))))
      left_inv := fun v ↦ by
        apply (P.equivNAlgHom s).injective
        rw [Equiv.apply_symm_apply]
        apply AlgHom.ext
        intro x
        change ((σ⁻¹ (liftNToN_gal (P.resN s ((P.equivNAlgHom s).symm _)) x) : P.N_gal s) : ℂ) = P.resN s v x
        rw [resN_equivNAlgHom_symm, liftNToN_gal_comp_act, ← AlgEquiv.mul_apply, inv_mul_cancel,
          AlgEquiv.one_apply, coe_liftNToN_gal]
      right_inv := fun v ↦ by
        apply (P.equivNAlgHom s).injective
        rw [Equiv.apply_symm_apply]
        apply AlgHom.ext
        intro x
        change ((σ (liftNToN_gal (P.resN s ((P.equivNAlgHom s).symm _)) x) : P.N_gal s) : ℂ) = P.resN s v x
        rw [resN_equivNAlgHom_symm, liftNToN_gal_comp_act, ← AlgEquiv.mul_apply, mul_inv_cancel,
          AlgEquiv.one_apply, coe_liftNToN_gal] }
  map_one' := Equiv.ext fun v ↦ by
    apply (P.equivNAlgHom s).injective
    dsimp only [Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
    rw [Equiv.apply_symm_apply]
    apply AlgHom.ext
    intro x
    change (((1 : Gal(P.N_gal s / ℚ)) (liftNToN_gal (P.resN s v) x) : P.N_gal s) : ℂ) = P.resN s v x
    rw [AlgEquiv.one_apply, coe_liftNToN_gal]
  map_mul' σ₁ σ₂ := Equiv.ext fun v ↦ by
    apply (P.equivNAlgHom s).injective
    dsimp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply AlgHom.ext
    intro x
    change (((σ₁ * σ₂) (liftNToN_gal (P.resN s v) x) : P.N_gal s) : ℂ) =
      ((σ₁ (liftNToN_gal (P.resN s ((P.equivNAlgHom s).symm _)) x) : P.N_gal s) : ℂ)
    rw [resN_equivNAlgHom_symm, liftNToN_gal_comp_act, AlgEquiv.mul_apply]

lemma resN_actGalN (σ : Gal(P.N_gal s / ℚ)) (v : P.Φ s) (x : P.N s) :
    P.resN s (P.actGalN s σ v) x = (σ (liftNToN_gal (P.resN s v) x) : ℂ) := by
  dsimp only [actGalN, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
  rw [resN_equivNAlgHom_symm]
  rfl

/-- Left action of `Gal(N_gal / ℚ)` on `Hom(M'', ℂ)`. -/
def actGalM'' (P : Parameters) (s : ℕ) : Gal(P.N_gal s / ℚ) →* Equiv.Perm (P.M'' →ₐ[ℚ] ℂ) where
  toFun σ :=
    { toFun := fun ν ↦ (P.N_gal s).val.comp (σ.toAlgHom.comp (liftM''ToN_gal (s := s) ν))
      invFun := fun ν ↦ (P.N_gal s).val.comp (σ⁻¹.toAlgHom.comp (liftM''ToN_gal (s := s) ν))
      left_inv := fun ν ↦ by
        apply AlgHom.ext
        intro x
        change ((σ⁻¹ (liftM''ToN_gal (s := s) _ x) : P.N_gal s) : ℂ) = ν x
        rw [liftM''ToN_gal_comp_act, ← AlgEquiv.mul_apply, inv_mul_cancel,
          AlgEquiv.one_apply, coe_liftM''ToN_gal]
      right_inv := fun ν ↦ by
        apply AlgHom.ext
        intro x
        change ((σ (liftM''ToN_gal (s := s) _ x) : P.N_gal s) : ℂ) = ν x
        rw [liftM''ToN_gal_comp_act, ← AlgEquiv.mul_apply, mul_inv_cancel,
          AlgEquiv.one_apply, coe_liftM''ToN_gal] }
  map_one' := Equiv.ext fun ν ↦ by
    apply AlgHom.ext
    intro x
    dsimp only [Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
    change (((1 : Gal(P.N_gal s / ℚ)) (liftM''ToN_gal (s := s) ν x) : P.N_gal s) : ℂ) = ν x
    rw [AlgEquiv.one_apply, coe_liftM''ToN_gal]
  map_mul' σ₁ σ₂ := Equiv.ext fun ν ↦ by
    apply AlgHom.ext
    intro x
    dsimp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
    change (((σ₁ * σ₂) (liftM''ToN_gal (s := s) ν x) : P.N_gal s) : ℂ) =
      ((σ₁ (liftM''ToN_gal (s := s) _ x) : P.N_gal s) : ℂ)
    rw [liftM''ToN_gal_comp_act, AlgEquiv.mul_apply]

lemma resM''_actGalN (σ : Gal(P.N_gal s / ℚ)) (v : P.Φ s) :
    P.resM'' s (P.actGalN s σ v) = P.actGalM'' s σ (P.resM'' s v) := by
  apply AlgHom.ext
  intro x
  have h1 : P.resM'' s (P.actGalN s σ v) x =
      P.resN s (P.actGalN s σ v) ⟨x.1, P.M''_le_N s x.2⟩ := rfl
  rw [h1, P.resN_actGalN]
  rfl

lemma actGalM''_conjN_gal (ν : P.M'' →ₐ[ℚ] ℂ) :
    P.actGalM'' s (P.conjN_gal s) ν = P.conjM'' ν := by
  ext x
  change (P.conjN_gal s (liftM''ToN_gal (s := s) ν x) : ℂ) = star (ν x)
  rw [coe_conjN_gal, coe_liftM''ToN_gal]

/-! ### Unramifiedness of `N_gal` and `E_gal` via inertia groups -/

/-- If `K₁ ≤ L` with `L/ℚ` finite Galois and `p` is unramified in `K₁` (`p ∉ (𝔓 ∩ 𝓞 K₁)^2`), then
every element of the inertia group of `𝔓` in `Gal(L/ℚ)` fixes `K₁` pointwise. -/
private lemma inertia_fixes_of_unramified {K₁ L : Type*}
    [Field K₁] [NumberField K₁] [Field L] [NumberField L] [IsGalois ℚ L]
    [Algebra K₁ L] [IsScalarTower ℚ K₁ L]
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (hp𝔓 : (p : 𝓞 L) ∈ 𝔓)
    (hunram : (p : 𝓞 K₁) ∉ (𝔓.under (𝓞 K₁)) ^ 2)
    {g : Gal(L / ℚ)} (hg : g ∈ 𝔓.inertia Gal(L / ℚ)) (x : K₁) :
    g (algebraMap K₁ L x) = algebraMap K₁ L x := by
  have : FiniteDimensional K₁ L := FiniteDimensional.right ℚ K₁ L
  have : IsGalois K₁ L := IsGalois.tower_top_of_isGalois ℚ K₁ L
  have : Module.Finite (𝓞 K₁) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K₁) (𝓞 L)
  have : Module.IsTorsionFree (𝓞 K₁) (𝓞 L) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_prime : pZ.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)
  have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal (by simp [pZ, hp.out.ne_zero])
  have hpZ_ne : pZ ≠ ⊥ := by simp [pZ, hp.out.ne_zero]
  have h𝔓_over_pZ : 𝔓.LiesOver pZ := by
    refine ⟨hpZ_max.eq_of_le (Ideal.IsPrime.under ℤ 𝔓).ne_top ?_⟩
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Ideal.mem_under ℤ 𝔓).2 (by simpa using hp𝔓)
  let 𝔭₁ : Ideal (𝓞 K₁) := 𝔓.under (𝓞 K₁)
  have : 𝔭₁.IsPrime := Ideal.IsPrime.under (𝓞 K₁) 𝔓
  have h𝔓_over_𝔭₁ : 𝔓.LiesOver 𝔭₁ := ⟨rfl⟩
  have h𝔭₁_over_pZ : 𝔭₁.LiesOver pZ := Ideal.LiesOver.tower_bot 𝔓 𝔭₁ pZ
  have h_e1 : 𝔭₁.ramificationIdx ℤ = 1 := by
    have hmap_ne : pZ.map (algebraMap ℤ (𝓞 K₁)) ≠ ⊥ :=
      Ideal.map_ne_bot_of_ne_bot hpZ_ne
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pZ 𝔭₁ hmap_ne]
    refine multiplicity_eq_of_dvd_of_not_dvd ?_ ?_
    · rw [pow_one, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
      exact h𝔭₁_over_pZ.over.le
    · rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      simpa [pZ, 𝔭₁] using hunram
  have h_tower : 𝔓.ramificationIdx ℤ = 𝔓.ramificationIdx (𝓞 K₁) := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K₁) (T := 𝓞 L) (q := 𝔭₁) (r := 𝔓)
    rw [h_e1, one_mul] at h
    exact h
  have h_card_Q : Nat.card (𝔓.inertia Gal(L / ℚ)) = 𝔓.ramificationIdx ℤ := by
    have : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 L) pZ := by
      have : Finite (ℤ ⧸ pZ) := by
        let e : (ℤ ⧸ pZ) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
        exact Finite.of_equiv (ZMod p) e.symm.toEquiv
      exact ⟨fun Q _ _ ↦ inferInstance⟩
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L / ℚ)) pZ 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx pZ 𝔓 Gal(L / ℚ)]
  have h_card_K₁ : Nat.card (𝔓.inertia Gal(L / K₁)) = 𝔓.ramificationIdx (𝓞 K₁) := by
    have : Algebra.HasSeparableResidueFieldsAt (𝓞 K₁) (𝓞 L) 𝔭₁ := by
      have h𝔭₁_ne : 𝔭₁ ≠ ⊥ := by
        intro hbot
        have hmem : (p : 𝓞 K₁) ∈ 𝔭₁ := (Ideal.mem_under (𝓞 K₁) 𝔓).2 (by simpa using hp𝔓)
        rw [hbot, Ideal.mem_bot] at hmem
        exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hmem
      have : Finite (𝓞 K₁ ⧸ 𝔭₁) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₁ h𝔭₁_ne
      exact ⟨fun Q _ _ ↦ inferInstance⟩
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L / K₁)) 𝔭₁ 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭₁ 𝔓 Gal(L / K₁)]
  let emb : 𝔓.inertia Gal(L / K₁) → 𝔓.inertia Gal(L / ℚ) := fun ⟨τ, hτ⟩ ↦
    ⟨τ.restrictScalars ℚ, hτ⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨τ₁, _⟩ ⟨τ₂, _⟩ h
    apply Subtype.ext
    apply AlgEquiv.ext
    intro y
    exact AlgEquiv.congr_fun (congrArg Subtype.val h) y
  have hemb_surj : Function.Surjective emb :=
    (hemb_inj.bijective_of_nat_card_le (by rw [h_card_Q, h_card_K₁, h_tower])).2
  obtain ⟨⟨τ, _⟩, hτ⟩ := hemb_surj ⟨g, hg⟩
  have hg_eq : g = τ.restrictScalars ℚ := (congrArg Subtype.val hτ).symm
  rw [hg_eq]
  exact τ.commutes x

private lemma fieldRange_M'_le_N_gal (σ : P.M' →ₐ[ℚ] ℂ) : σ.fieldRange ≤ P.N_gal s := by
  have hM'_N : P.M' ≤ P.N_field s := le_sup_left
  obtain ⟨ψ, hψ⟩ := exists_extend_algHom_complex hM'_N σ
  rintro _ ⟨a, rfl⟩
  change σ a ∈ P.N_gal s
  rw [← hψ a, N_gal, _root_.normalClosure_def]
  exact (le_iSup (fun τ : P.N s →ₐ[ℚ] ℂ ↦ τ.fieldRange) ψ :
    ψ.fieldRange ≤ ⨆ τ : P.N s →ₐ[ℚ] ℂ, τ.fieldRange) ⟨⟨a.1, hM'_N a.2⟩, rfl⟩

/-- If `p` does not divide `disc M'`, then `p` is unramified in `σ.fieldRange` for every
`σ : M' →ₐ[ℚ] ℂ`. -/
private lemma unramified_in_conjugate_M' {σ : P.M' →ₐ[ℚ] ℂ}
    [FiniteDimensional ℚ σ.fieldRange] [NumberField σ.fieldRange]
    [Algebra σ.fieldRange (P.N_gal s)]
    (hp_not_dvd : ¬p ∣ P.q₁ s) {𝔓 : Ideal (𝓞 (P.N_gal s))} [𝔓.IsPrime]
    (hp𝔓 : (p : 𝓞 (P.N_gal s)) ∈ 𝔓) :
    (p : 𝓞 σ.fieldRange) ∉ (𝔓.under (𝓞 σ.fieldRange)) ^ 2 := by
  intro hsq
  have hp_not_q₀ : ¬p ∣ P.q₀ := fun h ↦ hp_not_dvd (h.mul_right (towerDeg s))
  have hp_not_disc : ¬(p : ℤ) ∣ NumberField.discr P.M' := fun h ↦
    hp_not_q₀ (P.discM'_rad_dvd_q₀ p hp.out h)
  have hdisc_eq : NumberField.discr σ.fieldRange = NumberField.discr P.M' := by
    let e : P.M' ≃ₐ[ℚ] σ.fieldRange := AlgEquiv.ofInjectiveField σ
    exact (NumberField.discr_eq_discr_of_algEquiv (K := P.M') e).symm
  have h_dvd_diff : 𝔓.under (𝓞 σ.fieldRange) ∣ differentIdeal ℤ (𝓞 σ.fieldRange) :=
    dvd_differentIdeal_of_mem_sq hsq
  have h_dvd_norm : Ideal.absNorm (𝔓.under (𝓞 σ.fieldRange)) ∣
      (NumberField.discr σ.fieldRange).natAbs := by
    rw [← absNorm_differentIdeal σ.fieldRange (𝓞 σ.fieldRange)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h_dvd_diff)
  have h_p_dvd_absNorm : p ∣ Ideal.absNorm (𝔓.under (𝓞 σ.fieldRange)) := by
    have hmem : (p : 𝓞 σ.fieldRange) ∈ 𝔓.under (𝓞 σ.fieldRange) :=
      (Ideal.mem_under (𝓞 σ.fieldRange) 𝔓).2 (by simpa using hp𝔓)
    have h_ne : 𝔓.under (𝓞 σ.fieldRange) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hmem
    let w₁ : FinPlace σ.fieldRange := ⟨𝔓.under (𝓞 σ.fieldRange), Ideal.IsPrime.under _ 𝔓, h_ne⟩
    obtain ⟨f, hf, -⟩ := w₁.exists_q_eq_pow hmem
    have hf_pos : 0 < f := by
      by_contra h0
      have hf0 : f = 0 := by omega
      rw [hf0, pow_zero] at hf
      exact w₁.one_lt_q.ne hf.symm
    change p ∣ w₁.q
    rw [hf]
    exact dvd_pow_self p hf_pos.ne'
  have h_p_dvd_disc : (p : ℤ) ∣ NumberField.discr P.M' := by
    rw [← hdisc_eq]
    exact Int.natCast_dvd.2 (h_p_dvd_absNorm.trans h_dvd_norm)
  exact hp_not_disc h_p_dvd_disc

/-- If `p ∤ q₁`, then the inertia group of any prime `𝔓 ∣ p` of `𝓞 (P.N_gal s)` in
`Gal(P.N_gal s / ℚ)` is trivial. -/
lemma inertia_N_gal_eq_bot (hp_not_dvd : ¬p ∣ P.q₁ s) {𝔓 : Ideal (𝓞 (P.N_gal s))}
    [𝔓.IsPrime] (hp𝔓 : (p : 𝓞 (P.N_gal s)) ∈ 𝔓) :
    𝔓.inertia Gal(P.N_gal s / ℚ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  -- Show `g` fixes every `σ(M')` and `F₁ = ℚ(ζ_{q₁})`, which generate `N_gal`.
  have hN_gal_eq : P.N_gal s = P.M_gal ⊔ P.F₁ s := by
    have hM'_N : P.M' ≤ P.N_field s := le_sup_left
    have hF₁_N : P.F₁ s ≤ P.N_field s := le_sup_right
    have hMgal_sup : P.M_gal ≤ P.M_gal ⊔ P.F₁ s := le_sup_left
    have hF₁_sup : P.F₁ s ≤ P.M_gal ⊔ P.F₁ s := le_sup_right
    apply le_antisymm
    · rw [N_gal, _root_.normalClosure_def, iSup_le_iff]
      intro τ
      have hM : ∀ a : P.M', τ ⟨a.1, hM'_N a.2⟩ ∈ P.M_gal := fun a ↦ by
        rw [M_gal, _root_.normalClosure_def]
        exact (le_iSup (fun ρ : P.M' →ₐ[ℚ] ℂ ↦ ρ.fieldRange)
          (τ.comp (IntermediateField.inclusion hM'_N)) : _) ⟨a, rfl⟩
      have hF₁ : τ ⟨zetaℂ (P.q₁ s), hF₁_N (zetaℂ_mem_cycloField_ℂ _)⟩ ∈ P.F₁ s := by
        have hprim : IsPrimitiveRoot (τ ⟨zetaℂ (P.q₁ s), hF₁_N (zetaℂ_mem_cycloField_ℂ _)⟩) (P.q₁ s) :=
          ((isPrimitiveRoot_zetaℂ_in (P.q₁ s)).map_of_injective
            (IntermediateField.inclusion hF₁_N).injective).map_of_injective τ.injective
        obtain ⟨k, -, hk⟩ := (isPrimitiveRoot_zetaℂ (P.q₁ s)).eq_pow_of_pow_eq_one hprim.pow_eq_one
        rw [← hk]
        exact pow_mem (zetaℂ_mem_cycloField_ℂ (P.q₁ s)) k
      rintro _ ⟨x, rfl⟩
      let S : IntermediateField ℚ ℂ :=
        ((P.M_gal ⊔ P.F₁ s).comap τ).map (P.N_field s).val
      have hM_S : P.M' ≤ S := fun a ha ↦
        ⟨⟨a, hM'_N ha⟩, hMgal_sup (hM ⟨a, ha⟩), rfl⟩
      have hF_S : P.F₁ s ≤ S := by
        rw [F₁, ParametersCore.F₁, cycloField_ℂ, IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact ⟨⟨zetaℂ (P.q₁ s), hF₁_N (zetaℂ_mem_cycloField_ℂ _)⟩, hF₁_sup hF₁, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (sup_le hM_S hF_S) x.2
      exact Subtype.ext hyx ▸ hy
    · refine sup_le ?_ (hF₁_N.trans (IntermediateField.le_normalClosure (P.N_field s)))
      rw [M_gal, _root_.normalClosure_def, iSup_le_iff]
      exact fun σ ↦ P.fieldRange_M'_le_N_gal (s := s) σ
  let Fix : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ P.N_gal s, g ⟨z, hz⟩ = ⟨z, hz⟩}
      mul_mem' := by
        rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
        exact ⟨mul_mem ha hb, by
          change g (⟨a, ha⟩ * ⟨b, hb⟩) = ⟨a, ha⟩ * ⟨b, hb⟩
          rw [map_mul, hga, hgb]⟩
      one_mem' := ⟨one_mem _, by change g 1 = 1; simp⟩
      add_mem' := by
        rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
        exact ⟨add_mem ha hb, by
          change g (⟨a, ha⟩ + ⟨b, hb⟩) = ⟨a, ha⟩ + ⟨b, hb⟩
          rw [map_add, hga, hgb]⟩
      zero_mem' := ⟨zero_mem _, by change g 0 = 0; simp⟩
      inv_mem' := by
        rintro a ⟨ha, hga⟩
        exact ⟨inv_mem ha, by
          change g (⟨a, ha⟩⁻¹) = ⟨a, ha⟩⁻¹
          rw [map_inv₀, hga]⟩
      algebraMap_mem' := fun q ↦ ⟨IntermediateField.algebraMap_mem _ q, g.commutes q⟩ }
  have hM_fix : P.M_gal ≤ Fix := by
    rw [M_gal, _root_.normalClosure_def, iSup_le_iff]
    intro σ
    have : FiniteDimensional ℚ σ.fieldRange :=
      (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finiteDimensional
    have : NumberField σ.fieldRange := ⟨⟩
    have hle_σ : σ.fieldRange ≤ P.N_gal s :=
      le_trans (le_iSup (fun τ : P.M' →ₐ[ℚ] ℂ ↦ τ.fieldRange) σ)
        (hN_gal_eq ▸ le_sup_left)
    let _ : Algebra σ.fieldRange (P.N_gal s) := (IntermediateField.inclusion hle_σ).toAlgebra
    have : IsScalarTower ℚ σ.fieldRange (P.N_gal s) := IsScalarTower.of_algebraMap_eq' rfl
    intro z hz
    exact ⟨hle_σ hz, inertia_fixes_of_unramified hp𝔓
      (unramified_in_conjugate_M' hp_not_dvd hp𝔓) hg ⟨z, hz⟩⟩
  have hF₁_fix : P.F₁ s ≤ Fix := by
    have hle_F₁ : P.F₁ s ≤ P.N_gal s := hN_gal_eq ▸ le_sup_right
    let _ : Algebra (P.F₁ s) (P.N_gal s) := (IntermediateField.inclusion hle_F₁).toAlgebra
    have : IsScalarTower ℚ (P.F₁ s) (P.N_gal s) := IsScalarTower.of_algebraMap_eq' rfl
    have hunram_F₁ : (p : 𝓞 (P.F₁ s)) ∉ (𝔓.under (𝓞 (P.F₁ s))) ^ 2 := by
      intro hsq
      have h_dvd : 𝔓.under (𝓞 (P.F₁ s)) ∣ differentIdeal ℤ (𝓞 (P.F₁ s)) :=
        dvd_differentIdeal_of_mem_sq hsq
      have hq₁_mem : (P.q₁ s : 𝓞 (P.F₁ s)) ∈ differentIdeal ℤ (𝓞 (P.F₁ s)) := by
        let ζ_F₁ : P.F₁ s := ⟨zetaℂ (P.q₁ s), zetaℂ_mem_cycloField_ℂ (P.q₁ s)⟩
        have hζ_F₁ : IsPrimitiveRoot ζ_F₁ (P.q₁ s) :=
          IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaℂ (P.q₁ s))
        have : IsCyclotomicExtension {P.q₁ s} ℚ (P.F₁ s) :=
          (isPrimitiveRoot_zetaℂ (P.q₁ s)).intermediateField_adjoin_isCyclotomicExtension _
        let g_F₁ : 𝓞 (P.F₁ s) := hζ_F₁.toInteger
        have h_cond := conductor_mul_differentIdeal ℤ ℚ (P.F₁ s) g_F₁ (adjoin_primitive_root_eq_top hζ_F₁)
        have h_minpoly : cyclotomic (P.q₁ s) ℤ = minpoly ℤ g_F₁ :=
          (cyclotomic_eq_minpoly hζ_F₁ one_le).trans g_F₁.minpoly_coe
        rw [conductor_eq_top_of_adjoin_eq_top (Rat.adjoin_singleton_eq_top hζ_F₁), top_mul] at h_cond
        rw [h_cond, ← h_minpoly, Ideal.mem_span_singleton]
        have h_root : (cyclotomic (P.q₁ s) (𝓞 (P.F₁ s))).eval g_F₁ = 0 :=
          hζ_F₁.toInteger_isPrimitiveRoot.isRoot_cyclotomic one_le
        obtain ⟨Q, hQ⟩ : cyclotomic (P.q₁ s) (𝓞 (P.F₁ s)) ∣ X ^ P.q₁ s - 1 :=
          cyclotomic.dvd_X_pow_sub_one _ _
        refine ⟨Q.eval g_F₁ * g_F₁, ?_⟩
        rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
        have hg_pow : g_F₁ ^ P.q₁ s = 1 := hζ_F₁.toInteger_isPrimitiveRoot.pow_eq_one
        calc (P.q₁ s : 𝓞 (P.F₁ s)) =
              (X ^ P.q₁ s - 1 : (𝓞 (P.F₁ s))[X]).derivative.eval g_F₁ * g_F₁ := by
              simp [derivative_pow, mul_assoc, pow_sub_one_mul, hg_pow, ne]
          _ = (cyclotomic (P.q₁ s) (𝓞 (P.F₁ s))).derivative.eval g_F₁ * (Q.eval g_F₁ * g_F₁) := by
              simp [hQ, h_root, mul_assoc]
      have hq₁_in : (P.q₁ s : 𝓞 (P.F₁ s)) ∈ 𝔓.under (𝓞 (P.F₁ s)) :=
        Ideal.le_of_dvd h_dvd hq₁_mem
      have h_ne : 𝔓.under (𝓞 (P.F₁ s)) ≠ ⊥ := fun hbot ↦ by
        have hmem : (p : 𝓞 (P.F₁ s)) ∈ 𝔓.under (𝓞 (P.F₁ s)) :=
          (Ideal.mem_under (𝓞 (P.F₁ s)) 𝔓).2 (by simpa using hp𝔓)
        rw [hbot, Ideal.mem_bot] at hmem
        exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hmem
      let w₁ : FinPlace (P.F₁ s) := ⟨𝔓.under (𝓞 (P.F₁ s)), Ideal.IsPrime.under _ 𝔓, h_ne⟩
      exact hp_not_dvd ((w₁.natCast_mem_iff_dvd
        ((Ideal.mem_under (𝓞 (P.F₁ s)) 𝔓).2 (by simpa using hp𝔓))).1 hq₁_in)
    intro z hz
    exact ⟨hle_F₁ hz, inertia_fixes_of_unramified hp𝔓 hunram_F₁ hg ⟨z, hz⟩⟩
  ext x
  have hx : x.1 ∈ Fix := (hN_gal_eq ▸ sup_le hM_fix hF₁_fix) x.2
  exact congrArg Subtype.val hx.2

/-- Linear disjointness: `K ∩ N_gal = ⊥`. -/
lemma K_inf_N_gal_eq_bot : P.K ⊓ P.N_gal s = ⊥ := by
  have hq₀_half : cycloField_ℂ (P.q₀ / 2) ≤ P.F₁ s := by
    have : NeZero (P.q₀ / 2) := ⟨by
      have h16 : 16 ≤ P.q₀ :=
        Nat.le_of_dvd (NeZero.pos _) ((by norm_num : 16 ∣ 18480).trans P.dvd_q₀)
      omega⟩
    exact (cycloField_ℂ_le_of_dvd (Nat.div_dvd_of_dvd P.two_dvd_q₀)).trans (P.F₀_le_F₁ s)
  have hN_gal_le : P.N_gal s ≤ P.M_gal ⊔ P.F₁ s := by
    have hM'_N : P.M' ≤ P.N_field s := le_sup_left
    have hF₁_N : P.F₁ s ≤ P.N_field s := le_sup_right
    have hMgal_sup : P.M_gal ≤ P.M_gal ⊔ P.F₁ s := le_sup_left
    have hF₁_sup : P.F₁ s ≤ P.M_gal ⊔ P.F₁ s := le_sup_right
    rw [N_gal, _root_.normalClosure_def, iSup_le_iff]
    intro τ
    have hM : ∀ a : P.M', τ ⟨a.1, hM'_N a.2⟩ ∈ P.M_gal := fun a ↦ by
      rw [M_gal, _root_.normalClosure_def]
      exact (le_iSup (fun ρ : P.M' →ₐ[ℚ] ℂ ↦ ρ.fieldRange)
        (τ.comp (IntermediateField.inclusion hM'_N)) : _) ⟨a, rfl⟩
    have hF : τ ⟨zetaℂ (P.q₁ s), hF₁_N (zetaℂ_mem_cycloField_ℂ _)⟩ ∈ P.F₁ s := by
      have hprim : IsPrimitiveRoot (τ ⟨zetaℂ (P.q₁ s), hF₁_N (zetaℂ_mem_cycloField_ℂ _)⟩) (P.q₁ s) :=
        ((isPrimitiveRoot_zetaℂ_in (P.q₁ s)).map_of_injective
          (IntermediateField.inclusion hF₁_N).injective).map_of_injective τ.injective
      obtain ⟨k, -, hk⟩ := (isPrimitiveRoot_zetaℂ (P.q₁ s)).eq_pow_of_pow_eq_one hprim.pow_eq_one
      rw [← hk]
      exact pow_mem (zetaℂ_mem_cycloField_ℂ (P.q₁ s)) k
    let S : IntermediateField ℚ ℂ := ((P.M_gal ⊔ P.F₁ s).comap τ).map (P.N_field s).val
    have hM_S : P.M' ≤ S := fun a ha ↦ ⟨⟨a, hM'_N ha⟩, hMgal_sup (hM ⟨a, ha⟩), rfl⟩
    have hF_S : P.F₁ s ≤ S := by
      rw [F₁, ParametersCore.F₁, cycloField_ℂ, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨⟨zetaℂ (P.q₁ s), hF₁_N (zetaℂ_mem_cycloField_ℂ _)⟩, hF₁_sup hF, rfl⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (sup_le hM_S hF_S) x.2
    exact Subtype.ext hyx ▸ hy
  have : FiniteDimensional ℚ ↥(P.K ⊓ P.N_gal s) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion inf_le_left).toLinearMap
      (IntermediateField.inclusion inf_le_left).injective
  have : IsAbelianGalois ℚ ↥(P.K ⊓ P.N_gal s) :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion inf_le_left)
  have hleF₁ : P.K ⊓ P.N_gal s ≤ P.F₁ s :=
    abelianSubfield_sup_le (fun K₀ hfin hab hle ↦
      (P.abelianSubfield_le_cyclo K₀ hfin hab hle).trans hq₀_half) (inf_le_right.trans hN_gal_le)
  exact le_antisymm ((le_inf inf_le_left hleF₁).trans (P.K_inf_F₁_eq_bot s).le) bot_le

lemma E_gal_eq_K_sup_N_gal : P.E_gal s = P.K ⊔ P.N_gal s := by
  have hK_E : P.K ≤ P.E_field s := le_sup_left
  have hN_E : P.N_field s ≤ P.E_field s := le_sup_right
  have hK_sup : P.K ≤ P.K ⊔ P.N_gal s := le_sup_left
  have hNgal_sup : P.N_gal s ≤ P.K ⊔ P.N_gal s := le_sup_right
  apply le_antisymm
  · rw [E_gal, _root_.normalClosure_def, iSup_le_iff]
    intro τ
    let S : IntermediateField ℚ ℂ := ((P.K ⊔ P.N_gal s).comap τ).map (P.E_field s).val
    have hK_S : P.K ≤ S := by
      rw [Parameters.K, QuadField, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      have hsq : τ ⟨(sqrtNegD P.d : ℂ), hK_E (sqrtNegD P.d).2⟩ ^ 2 = -(P.d : ℂ) := by
        rw [← map_pow]
        have h1 : (⟨(sqrtNegD P.d : ℂ), hK_E (sqrtNegD P.d).2⟩ : P.E s) ^ 2 = -(P.d : P.E s) := by
          apply Subtype.ext
          change (sqrtNegD P.d : ℂ) ^ 2 = -(P.d : ℂ)
          simpa using congrArg Subtype.val (sqrtNegD_sq P.d)
        rw [h1, map_neg, map_natCast]
      have hfac : (τ ⟨(sqrtNegD P.d : ℂ), hK_E (sqrtNegD P.d).2⟩ - (sqrtNegD P.d : ℂ)) *
          (τ ⟨(sqrtNegD P.d : ℂ), hK_E (sqrtNegD P.d).2⟩ + (sqrtNegD P.d : ℂ)) = 0 := by
        have hsq0 : (sqrtNegD P.d : ℂ) ^ 2 = -(P.d : ℂ) := by
          simpa using congrArg Subtype.val (sqrtNegD_sq P.d)
        linear_combination hsq - hsq0
      have hmemK : τ ⟨(sqrtNegD P.d : ℂ), hK_E (sqrtNegD P.d).2⟩ ∈ P.K := by
        rcases mul_eq_zero.1 hfac with h | h
        · rw [sub_eq_zero.1 h]; exact (sqrtNegD P.d).2
        · rw [eq_neg_of_add_eq_zero_left h]; exact neg_mem (sqrtNegD P.d).2
      exact ⟨⟨(sqrtNegD P.d : ℂ), hK_E (sqrtNegD P.d).2⟩, hK_sup hmemK, rfl⟩
    have hN_S : P.N_field s ≤ S := fun a ha ↦ by
      refine ⟨⟨a, hN_E ha⟩, hNgal_sup ?_, rfl⟩
      rw [N_gal, _root_.normalClosure_def]
      exact (le_iSup (fun ρ : P.N s →ₐ[ℚ] ℂ ↦ ρ.fieldRange)
        (τ.comp (IntermediateField.inclusion hN_E)) : _) ⟨⟨a, ha⟩, rfl⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := (sup_le hK_S hN_S) x.2
    exact Subtype.ext hyx ▸ hy
  · refine sup_le (hK_E.trans (IntermediateField.le_normalClosure _)) ?_
    rw [N_gal, _root_.normalClosure_def, iSup_le_iff]
    intro σ
    obtain ⟨ψ, hψ⟩ := exists_extend_algHom_complex hN_E σ
    rintro _ ⟨a, rfl⟩
    change σ a ∈ P.E_gal s
    rw [← hψ a, E_gal, _root_.normalClosure_def]
    exact (le_iSup (fun τ : P.E s →ₐ[ℚ] ℂ ↦ τ.fieldRange) ψ : _) ⟨⟨a.1, hN_E a.2⟩, rfl⟩

/-- A prime `p ∤ q₁ d` does not divide `n₀ q₁ d` either, since the prime factors of `n₀` divide
`q₀`. -/
lemma not_dvd_n₀_mul_of_not_dvd (h : ¬p ∣ P.q₁ s * P.d) : ¬p ∣ P.n₀ * P.q₁ s * P.d := by
  intro h'
  rcases hp.out.dvd_mul.1 h' with h1 | hd
  · rcases hp.out.dvd_mul.1 h1 with hn₀ | hq₁
    · exact h (((P.toFieldData.dvd_q₀_of_dvd_n₀ hp.out hn₀).mul_right (towerDeg s)).mul_right _)
    · exact h (hq₁.mul_right _)
  · exact h (hd.mul_left _)

/-- If `p ∤ n₀ q₁ d`, then the inertia group of any prime `𝔓 ∣ p` of `𝓞 (P.E_gal s)` in
`Gal(P.E_gal s / ℚ)` is trivial. -/
lemma inertia_E_gal_eq_bot (hp_not_dvd : ¬p ∣ P.n₀ * P.q₁ s * P.d)
    {𝔓 : Ideal (𝓞 (P.E_gal s))} [𝔓.IsPrime] (hp𝔓 : (p : 𝓞 (P.E_gal s)) ∈ 𝔓) :
    𝔓.inertia Gal(P.E_gal s / ℚ) = ⊥ := by
  replace hp_not_dvd : ¬p ∣ P.q₁ s * P.d := fun h ↦ hp_not_dvd (by rw [mul_assoc]; exact h.mul_left _)
  obtain ⟨hq₁, hd⟩ : ¬p ∣ P.q₁ s ∧ ¬p ∣ P.d := by rwa [hp.out.dvd_mul, not_or] at hp_not_dvd
  have hK_le : P.K ≤ P.E_gal s := (le_sup_left : P.K ≤ P.E_field s).trans (IntermediateField.le_normalClosure _)
  have hN_le : P.N_gal s ≤ P.E_gal s := P.E_gal_eq_K_sup_N_gal ▸ le_sup_right
  let _ : Algebra P.K (P.E_gal s) := (IntermediateField.inclusion hK_le).toAlgebra
  have : IsScalarTower ℚ P.K (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra (P.N_gal s) (P.E_gal s) := (IntermediateField.inclusion hN_le).toAlgebra
  have : IsScalarTower ℚ (P.N_gal s) (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
  have hunram_K : (p : 𝓞 P.K) ∉ (𝔓.under (𝓞 P.K)) ^ 2 := by
    intro hsq
    have h_dvd : 𝔓.under (𝓞 P.K) ∣ differentIdeal ℤ (𝓞 P.K) := dvd_differentIdeal_of_mem_sq hsq
    have hd_mem : (P.d : 𝓞 P.K) ∈ 𝔓.under (𝓞 P.K) := by
      have h1 : differentIdeal ℤ (𝓞 P.K) = Ideal.span {sqrtNegDInt P.d} :=
        (different_eq_span_and_adjoin_betaK P.d).1
      rw [h1] at h_dvd
      refine Ideal.le_of_dvd h_dvd (Ideal.mem_span_singleton.2 ⟨-sqrtNegDInt P.d, ?_⟩)
      rw [mul_neg, ← sq, sqrtNegDInt_sq, neg_neg]
    have h_ne : 𝔓.under (𝓞 P.K) ≠ ⊥ := fun hbot ↦ by
      have hmem : (p : 𝓞 P.K) ∈ 𝔓.under (𝓞 P.K) := hp𝔓
      rw [hbot, Ideal.mem_bot] at hmem
      exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hmem
    let wK : FinPlace P.K := ⟨𝔓.under (𝓞 P.K), Ideal.IsPrime.under _ 𝔓, h_ne⟩
    exact hd ((wK.natCast_mem_iff_dvd hp𝔓).1 hd_mem)
  have hunram_N : (p : 𝓞 (P.N_gal s)) ∉ (𝔓.under (𝓞 (P.N_gal s))) ^ 2 := by
    let 𝔓N : Ideal (𝓞 (P.N_gal s)) := 𝔓.under (𝓞 (P.N_gal s))
    have : 𝔓N.IsPrime := Ideal.IsPrime.under _ 𝔓
    have hpN : (p : 𝓞 (P.N_gal s)) ∈ 𝔓N := hp𝔓
    have hbot := P.inertia_N_gal_eq_bot (s := s) hq₁ hpN
    let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpZ_prime : pZ.IsPrime :=
      (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)
    have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal (by simp [pZ, hp.out.ne_zero])
    have h𝔓N_over : 𝔓N.LiesOver pZ := by
      refine ⟨hpZ_max.eq_of_le (Ideal.IsPrime.under ℤ 𝔓N).ne_top ?_⟩
      rw [Ideal.span_singleton_le_iff_mem]
      exact (Ideal.mem_under ℤ 𝔓N).2 (by simpa using hpN)
    have : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 (P.N_gal s)) pZ := by
      have : Finite (ℤ ⧸ pZ) :=
        Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
      exact ⟨fun Q _ _ ↦ inferInstance⟩
    have he1 : 𝔓N.ramificationIdx ℤ = 1 := by
      have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(P.N_gal s / ℚ)) pZ 𝔓N
      rw [hbot, Nat.card_unique, Ideal.ramificationIdxIn_eq_ramificationIdx pZ 𝔓N Gal(P.N_gal s / ℚ)] at hc
      exact hc.symm
    intro hsq
    have hmap_ne : pZ.map (algebraMap ℤ (𝓞 (P.N_gal s))) ≠ ⊥ :=
      Ideal.map_ne_bot_of_ne_bot (by simp [pZ, hp.out.ne_zero])
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pZ 𝔓N hmap_ne] at he1
    have h2 : 2 ≤ multiplicity 𝔓N (pZ.map (algebraMap ℤ (𝓞 (P.N_gal s)))) := by
      have hfin : FiniteMultiplicity 𝔓N (pZ.map (algebraMap ℤ (𝓞 (P.N_gal s)))) :=
        Ideal.finiteMultiplicity (‹𝔓N.IsPrime›.ne_top) hmap_ne
      rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem]
      simpa [pZ] using hsq
    omega
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  let Fix : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ P.E_gal s, g ⟨z, hz⟩ = ⟨z, hz⟩}
      mul_mem' := by
        rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
        exact ⟨mul_mem ha hb, by
          change g (⟨a, ha⟩ * ⟨b, hb⟩) = ⟨a, ha⟩ * ⟨b, hb⟩
          rw [map_mul, hga, hgb]⟩
      one_mem' := ⟨one_mem _, by change g 1 = 1; simp⟩
      add_mem' := by
        rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
        exact ⟨add_mem ha hb, by
          change g (⟨a, ha⟩ + ⟨b, hb⟩) = ⟨a, ha⟩ + ⟨b, hb⟩
          rw [map_add, hga, hgb]⟩
      zero_mem' := ⟨zero_mem _, by change g 0 = 0; simp⟩
      inv_mem' := by
        rintro a ⟨ha, hga⟩
        exact ⟨inv_mem ha, by
          change g (⟨a, ha⟩⁻¹) = ⟨a, ha⟩⁻¹
          rw [map_inv₀, hga]⟩
      algebraMap_mem' := fun q ↦ ⟨IntermediateField.algebraMap_mem _ q, g.commutes q⟩ }
  have hK_fix : P.K ≤ Fix := fun z hz ↦
    ⟨hK_le hz, inertia_fixes_of_unramified hp𝔓 hunram_K hg ⟨z, hz⟩⟩
  have hN_fix : P.N_gal s ≤ Fix := fun z hz ↦
    ⟨hN_le hz, inertia_fixes_of_unramified hp𝔓 hunram_N hg ⟨z, hz⟩⟩
  ext x
  exact congrArg Subtype.val ((P.E_gal_eq_K_sup_N_gal ▸ sup_le hK_fix hN_fix) x.2).2

/-! ### Per-`ι` arithmetic Frobenius on `N_gal` and `E_gal` -/

/-- For any finite Galois `L/ℚ` with trivial inertia at `𝔓 ∣ p`, there exists a unique arithmetic
Frobenius `frob ∈ Gal(L/ℚ)` stabilizing `𝔓` with `frob • x ≡ x ^ p (mod 𝔓)`, and `stabilizer G 𝔓`
is generated by `frob`. -/
lemma exists_unique_frob_of_inertia_eq_bot {L : Type*} [Field L] [NumberField L]
    [IsGalois ℚ L] {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (hp𝔓 : (p : 𝓞 L) ∈ 𝔓)
    (hinert : 𝔓.inertia Gal(L / ℚ) = ⊥) :
    ∃ σ : Gal(L / ℚ),
      (σ ∈ MulAction.stabilizer Gal(L / ℚ) 𝔓 ∧
        (∀ x : 𝓞 L, σ • x - x ^ p ∈ 𝔓) ∧
        ∀ τ ∈ MulAction.stabilizer Gal(L / ℚ) 𝔓, ∃ n : ℕ, τ = σ ^ n) ∧
      ∀ σ' : Gal(L / ℚ), σ' ∈ MulAction.stabilizer Gal(L / ℚ) 𝔓 →
        (∀ x : 𝓞 L, σ' • x - x ^ p ∈ 𝔓) → σ' = σ := by
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_prime : pZ.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)
  have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal (by simp [pZ, hp.out.ne_zero])
  have h𝔓_over : 𝔓.LiesOver pZ := by
    refine ⟨hpZ_max.eq_of_le (Ideal.IsPrime.under ℤ 𝔓).ne_top ?_⟩
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Ideal.mem_under ℤ 𝔓).2 (by simpa using hp𝔓)
  have h𝔓_ne : 𝔓 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hp𝔓
    exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hp𝔓
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h𝔓_ne
  have : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 h𝔓_ne
  have : CharP (𝓞 L ⧸ 𝔓) p :=
    FinPlace.charP_quotient (⟨𝔓, inferInstance, h𝔓_ne⟩ : FinPlace L) hp𝔓
  let eZ : (ℤ ⧸ pZ) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
  have : CharP (ℤ ⧸ pZ) p := ⟨fun n ↦ by
    rw [← eZ.injective.eq_iff, map_natCast, map_zero, ZMod.natCast_eq_zero_iff]⟩
  let frobRes : Gal((𝓞 L ⧸ 𝔓) / (ℤ ⧸ pZ)) :=
    { toRingEquiv := RingEquiv.ofBijective (frobenius (𝓞 L ⧸ 𝔓) p)
        ⟨(frobenius (𝓞 L ⧸ 𝔓) p).injective,
          Finite.surjective_of_injective (frobenius (𝓞 L ⧸ 𝔓) p).injective⟩
      commutes' := fun a ↦ by
        change (algebraMap (ℤ ⧸ pZ) (𝓞 L ⧸ 𝔓) a) ^ p = algebraMap (ℤ ⧸ pZ) (𝓞 L ⧸ 𝔓) a
        rw [← map_pow]
        congr 1
        apply eZ.injective
        rw [map_pow]
        exact ZMod.pow_card (eZ a) }
  let φ := Ideal.Quotient.stabilizerHom 𝔓 pZ Gal(L / ℚ)
  have hφ_surj : Function.Surjective φ := Ideal.Quotient.stabilizerHom_surjective Gal(L / ℚ) pZ 𝔓
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom, Subgroup.eq_bot_iff_forall]
    intro ⟨g, hg⟩ hgi
    apply Subtype.ext
    have hg' : g ∈ 𝔓.inertia Gal(L / ℚ) := hgi
    rw [hinert, Subgroup.mem_bot] at hg'
    exact hg'
  obtain ⟨⟨σ, hσ_stab⟩, hσ_map⟩ := hφ_surj frobRes
  have hσ_cong : ∀ x : 𝓞 L, σ • x - x ^ p ∈ 𝔓 := fun x ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_pow]
    have h1 := AlgEquiv.congr_fun hσ_map (Ideal.Quotient.mk 𝔓 x)
    exact h1
  have hσ_gen : ∀ τ ∈ MulAction.stabilizer Gal(L / ℚ) 𝔓, ∃ n : ℕ, τ = σ ^ n := by
    intro τ hτ
    let _ : Algebra (ZMod p) (𝓞 L ⧸ 𝔓) :=
      ((algebraMap (ℤ ⧸ pZ) (𝓞 L ⧸ 𝔓)).comp eZ.symm.toRingHom).toAlgebra
    let τ_hom : (𝓞 L ⧸ 𝔓) →ₐ[ZMod p] (𝓞 L ⧸ 𝔓) :=
      { toRingHom := (φ ⟨τ, hτ⟩).toRingHom
        commutes' := fun r ↦ by
          change φ ⟨τ, hτ⟩ (algebraMap (ℤ ⧸ pZ) (𝓞 L ⧸ 𝔓) (eZ.symm r)) = _
          exact (φ ⟨τ, hτ⟩).commutes (eZ.symm r) }
    obtain ⟨⟨n, _⟩, hn⟩ := (bijective_frobeniusAlgHom_pow (ZMod p) (𝓞 L ⧸ 𝔓)).surjective τ_hom
    refine ⟨n, ?_⟩
    have hφ_eq : φ ⟨τ, hτ⟩ = φ (⟨σ, hσ_stab⟩ ^ n) := by
      rw [map_pow, hσ_map]
      ext z
      have h1 := AlgHom.congr_fun hn.symm z
      have hpow : ∀ k : ℕ, (frobRes ^ k) z = z ^ p ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ, pow_mul]
          rfl
      rw [hpow n]
      simpa [τ_hom, coe_frobeniusAlgHom] using h1
    exact congrArg Subtype.val (hφ_inj hφ_eq)
  refine ⟨σ, ⟨hσ_stab, hσ_cong, hσ_gen⟩, fun σ' hσ'_stab hσ'_cong ↦ ?_⟩
  have hφ_eq : φ ⟨σ', hσ'_stab⟩ = φ ⟨σ, hσ_stab⟩ := by
    rw [hσ_map]
    ext z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk 𝔓 (σ' • x) = Ideal.Quotient.mk 𝔓 x ^ p
    rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact hσ'_cong x
  exact congrArg Subtype.val (hφ_inj hφ_eq)

/-- The per-`ι` arithmetic Frobenius on `P.N_gal s` at `p` (defined to be `1` if `p ∣ P.q₁ s`). -/
def frobN (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] : Gal(P.N_gal s / ℚ) := by
  classical
  exact if hp_ndvd : ¬p ∣ P.q₁ s then
    (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom))
      (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)))).choose
  else 1

lemma frobN_mem_stabilizer [PadicPlace p] (hp_ndvd : ¬p ∣ P.q₁ s) :
    P.frobN s p ∈ MulAction.stabilizer Gal(P.N_gal s / ℚ)
      (placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)).asIdeal := by
  classical
  simp only [frobN, dite_eq_left hp_ndvd]
  exact (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom))
    (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)))).choose_spec.1.1

lemma frobN_sub_pow_mem [PadicPlace p] (hp_ndvd : ¬p ∣ P.q₁ s) (x : 𝓞 (P.N_gal s)) :
    P.frobN s p • x - x ^ p ∈ (placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)).asIdeal := by
  classical
  simp only [frobN, dite_eq_left hp_ndvd]
  exact (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom))
    (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)))).choose_spec.1.2.1 x

lemma frobN_pow_sub_pow_mem [PadicPlace p] (hp_ndvd : ¬p ∣ P.q₁ s) (e : ℕ) (x : 𝓞 (P.N_gal s)) :
    (P.frobN s p ^ e) • x - x ^ p ^ e ∈
      (placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)).asIdeal := by
  set 𝔓 := (placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)).asIdeal
  have hstab : P.frobN s p • 𝔓 = 𝔓 := P.frobN_mem_stabilizer hp_ndvd
  induction e with
  | zero => simp
  | succ k ih =>
    have h1 : P.frobN s p • ((P.frobN s p ^ k) • x - x ^ p ^ k) ∈ 𝔓 := by
      rw [← hstab]
      exact Ideal.smul_mem_pointwise_smul _ _ _ ih
    have h2 : P.frobN s p • (x ^ p ^ k) - (x ^ p ^ k) ^ p ∈ 𝔓 :=
      P.frobN_sub_pow_mem hp_ndvd (x ^ p ^ k)
    have hsum := Ideal.add_mem 𝔓 h1 h2
    rw [smul_sub, ← mul_smul, ← pow_succ', ← pow_mul, ← pow_succ] at hsum
    simpa [sub_add_sub_cancel] using hsum

lemma norm_frobN_pow_sub_pow_le [PadicPlace p] (hp_ndvd : ¬p ∣ P.q₁ s) (e : ℕ)
    (x : 𝓞 (P.N_gal s)) :
    ‖ιₚ ((P.frobN s p ^ e) x : ℂ) - ιₚ (x : ℂ) ^ p ^ e‖ ≤ ‖(p : ℂ_[p])‖ := by
  let wN : FinPlace (P.N_gal s) := placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)
  have hmem : (P.frobN s p ^ e) • x - x ^ p ^ e ∈ wN.asIdeal :=
    P.frobN_pow_sub_pow_mem hp_ndvd e x
  -- Since `p` is unramified in `N_gal`, `v_{wN}(p) = exp (-1)`.
  have h_unram : (p : 𝓞 (P.N_gal s)) ∉ wN.asIdeal ^ 2 := by
    let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpZ_prime : pZ.IsPrime :=
      (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)
    have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal (by simp [pZ, hp.out.ne_zero])
    have hpN : (p : 𝓞 (P.N_gal s)) ∈ wN.asIdeal := natCast_mem_placeOfEmb _
    have : wN.asIdeal.LiesOver pZ := by
      refine ⟨hpZ_max.eq_of_le (Ideal.IsPrime.under ℤ wN.asIdeal).ne_top ?_⟩
      rw [Ideal.span_singleton_le_iff_mem]
      exact (Ideal.mem_under ℤ wN.asIdeal).2 (by simpa using hpN)
    have : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 (P.N_gal s)) pZ := by
      have : Finite (ℤ ⧸ pZ) :=
        Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
      exact ⟨fun Q _ _ ↦ inferInstance⟩
    have he1 : wN.asIdeal.ramificationIdx ℤ = 1 := by
      have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(P.N_gal s / ℚ)) pZ wN.asIdeal
      rw [P.inertia_N_gal_eq_bot hp_ndvd hpN, Nat.card_unique,
        Ideal.ramificationIdxIn_eq_ramificationIdx pZ wN.asIdeal Gal(P.N_gal s / ℚ)] at hc
      exact hc.symm
    intro hsq
    have hmap_ne : pZ.map (algebraMap ℤ (𝓞 (P.N_gal s))) ≠ ⊥ :=
      Ideal.map_ne_bot_of_ne_bot (by simp [pZ, hp.out.ne_zero])
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity pZ wN.asIdeal hmap_ne] at he1
    have hfin : FiniteMultiplicity wN.asIdeal (pZ.map (algebraMap ℤ (𝓞 (P.N_gal s)))) :=
      Ideal.finiteMultiplicity wN.isPrime.ne_top hmap_ne
    have h2 : 2 ≤ multiplicity wN.asIdeal (pZ.map (algebraMap ℤ (𝓞 (P.N_gal s)))) := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem]
      simpa [pZ] using hsq
    omega
  have hval_p : wN.intValuation (p : 𝓞 (P.N_gal s)) = WithZero.exp (-1) := by
    have hmult : multiplicity wN.asIdeal (Ideal.span {(p : 𝓞 (P.N_gal s))}) = 1 :=
      multiplicity_eq_of_dvd_of_not_dvd
        (by rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
            exact natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom))
        (by rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact h_unram)
    simp [intValuation_eq_exp_neg_multiplicity, hp.out.ne_zero, hmult]
  have hval_le : wN.valuation (P.N_gal s) (((P.frobN s p ^ e) • x - x ^ p ^ e : 𝓞 (P.N_gal s)) : P.N_gal s) ≤
      wN.valuation (P.N_gal s) (p : P.N_gal s) := by
    rw [← map_natCast (algebraMap (𝓞 (P.N_gal s)) (P.N_gal s)), wN.valuation_of_algebraMap,
      wN.valuation_of_algebraMap, hval_p]
    exact (wN.intValuation_le_pow_iff_mem _ 1).2 (by simpa using hmem)
  have hnorm_le := (isEquiv_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom) _ _).2 hval_le
  have hcoe : (((P.frobN s p ^ e) • x : 𝓞 (P.N_gal s)) : P.N_gal s) = (P.frobN s p ^ e) x.1 := rfl
  have hnorm' : ‖ιₚ (((P.frobN s p ^ e) x.1 : P.N_gal s) : ℂ) - ιₚ (x : ℂ) ^ p ^ e‖ ≤ ‖(p : ℂ_[p])‖ := by
    have := NNReal.coe_le_coe.2 hnorm_le
    simpa [hcoe] using this
  exact hnorm'

/-! ### The `ι`-dependent permutations `F_M`, `cFM`, `cF`, and `partner` -/

/-- The `ι`-dependent Frobenius permutation `F_ι` on `Hom(M'', ℂ)`. -/
def F_M (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Equiv.Perm (P.M'' →ₐ[ℚ] ℂ) :=
  P.actGalM'' s (P.frobN s p)

/-- The `ι`-dependent permutation `c ∘ F_ι` on `Hom(M'', ℂ)`. -/
def cFM (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Equiv.Perm (P.M'' →ₐ[ℚ] ℂ) :=
  P.actGalM'' s (P.conjN_gal s * P.frobN s p)

/-- The `ι`-dependent permutation `c ∘ F_ι` on `P.Φ s`. -/
def cF (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Equiv.Perm (P.Φ s) :=
  P.actGalN s (P.conjN_gal s * P.frobN s p)

/-- The `ι`-dependent partner permutation `τ ↦ c ∘ F_ι ^ e (τ)` on `P.Φ s`. -/
def partner (P : Parameters) (s p e : ℕ) [Fact p.Prime] [PadicPlace p] :
    Equiv.Perm (P.Φ s) :=
  P.actGalN s (P.conjN_gal s * P.frobN s p ^ e)

lemma resM''_cF [PadicPlace p] (τ : P.Φ s) :
    P.resM'' s (P.cF s p τ) = P.cFM s p (P.resM'' s τ) :=
  P.resM''_actGalN (P.conjN_gal s * P.frobN s p) τ

lemma resM''_partner [PadicPlace p] (e : ℕ) (τ : P.Φ s) :
    P.resM'' s (P.partner s p e τ) = P.conjM'' ((P.F_M s p ^ e) (P.resM'' s τ)) := by
  rw [partner, P.resM''_actGalN, map_mul, map_pow, Equiv.Perm.mul_apply, P.actGalM''_conjN_gal]
  rfl

lemma conjM''_cFM [PadicPlace p] (ν : P.M'' →ₐ[ℚ] ℂ) :
    P.conjM'' (P.cFM s p ν) = P.cFM s p (P.conjM'' ν) := by
  rw [← P.actGalM''_conjN_gal (s := s), ← P.actGalM''_conjN_gal (s := s), cFM,
    ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul]
  congr 2
  rw [mul_assoc, P.conjN_gal_comm (P.frobN s p), ← mul_assoc]

lemma partner_eq_cF_pow_of_odd [PadicPlace p] {e : ℕ} (he : Odd e) :
    P.partner s p e = P.cF s p ^ e := by
  rw [partner, cF, ← map_pow]
  congr 1
  have hmul : (P.conjN_gal s * P.frobN s p) ^ e = P.conjN_gal s ^ e * P.frobN s p ^ e :=
    Commute.mul_pow (P.conjN_gal_comm (P.frobN s p)) e
  rw [hmul]
  obtain ⟨k, rfl⟩ := he
  rw [pow_add (P.conjN_gal s), pow_mul (P.conjN_gal s), P.conjN_gal_sq, one_pow, one_mul, pow_one]

lemma frobN_zeta [PadicPlace p] (hp_ndvd : ¬p ∣ P.q₁ s) (z : P.N_gal s)
    (hz : IsPrimitiveRoot z (P.q₁ s)) :
    P.frobN s p z = z ^ p := by
  let wN : FinPlace (P.N_gal s) := placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)
  have hcong : P.frobN s p • hz.toInteger - hz.toInteger ^ p ∈ wN.asIdeal :=
    P.frobN_sub_pow_mem hp_ndvd hz.toInteger
  have hfrob_prim : IsPrimitiveRoot (P.frobN s p z) (P.q₁ s) :=
    hz.map_of_injective (P.frobN s p).injective
  obtain ⟨k, hk_lt, hk⟩ := hz.eq_pow_of_pow_eq_one hfrob_prim.pow_eq_one
  have hp_mod : z ^ (p % P.q₁ s) = z ^ p := by
    conv_rhs => rw [← Nat.div_add_mod p (P.q₁ s), pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  let Q := 𝓞 (P.N_gal s) ⧸ wN.asIdeal
  let π : 𝓞 (P.N_gal s) →+* Q := Ideal.Quotient.mk wN.asIdeal
  have : CharP Q p := FinPlace.charP_quotient wN (natCast_mem_placeOfEmb _)
  have : NeZero (P.q₁ s : Q) := of_not_dvd Q hp_ndvd
  have hprim_Q : IsPrimitiveRoot (π hz.toInteger) (P.q₁ s) := isRoot_cyclotomic_iff.1 <| by
    simpa using (hz.toInteger_isPrimitiveRoot.isRoot_cyclotomic one_le).map (f := π)
  have hpi_eq : π hz.toInteger ^ k = π hz.toInteger ^ (p % P.q₁ s) := by
    have h1 : π (P.frobN s p • hz.toInteger) = π (hz.toInteger ^ p) :=
      sub_eq_zero.1 ((Ideal.Quotient.eq_zero_iff_mem).2 hcong)
    have h2 : P.frobN s p • hz.toInteger = hz.toInteger ^ k :=
      RingOfIntegers.ext (by change P.frobN s p z = z ^ k; exact hk.symm)
    have h3 : hz.toInteger ^ (p % P.q₁ s) = hz.toInteger ^ p :=
      RingOfIntegers.ext (by change z ^ (p % P.q₁ s) = z ^ p; exact hp_mod)
    rw [h2, ← h3, map_pow, map_pow] at h1
    exact h1
  have hk_eq : k = p % P.q₁ s :=
    hprim_Q.pow_inj hk_lt (Nat.mod_lt p (NeZero.pos _)) hpi_eq
  rw [← hk, hk_eq, hp_mod]

lemma resCyclo_cF [PadicPlace p] (hp_ndvd : ¬p ∣ P.q₁ s) (τ : P.Φ s) :
    (P.resCyclo s (P.cF s p τ) : ZMod (P.q₁ s)) = (-p : ℤ) * P.resCyclo s τ := by
  have hF₁_N : P.F₁ s ≤ P.N_field s := le_sup_right
  let zN : P.N s := ⟨zetaℂ (P.q₁ s), hF₁_N (zetaℂ_mem_cycloField_ℂ (P.q₁ s))⟩
  let zG : P.N_gal s := liftNToN_gal (P.resN s τ) zN
  have hzG_prim : IsPrimitiveRoot zG (P.q₁ s) := by
    have h1 : IsPrimitiveRoot zN (P.q₁ s) :=
      IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaℂ (P.q₁ s))
    exact h1.map_of_injective (liftNToN_gal (P.resN s τ)).injective
  have hphi_cF : Φ (P.cF s p τ) (P.ζ s) = star (Φ τ (P.ζ s) ^ p) := by
    change P.resN s (P.actGalN s (P.conjN_gal s * P.frobN s p) τ) zN = _
    rw [P.resN_actGalN, AlgEquiv.mul_apply, coe_conjN_gal, P.frobN_zeta hp_ndvd zG hzG_prim]
    rfl
  have hp_cop : p.Coprime (P.q₁ s) := hp.out.coprime_iff_not_dvd.2 hp_ndvd
  let u_p : (ZMod (P.q₁ s))ˣ := -((ZMod.isUnit_iff_coprime p (P.q₁ s)).2 hp_cop).unit
  have hu_p_val : (u_p : ZMod (P.q₁ s)) = (-p : ℤ) := by
    simp [u_p]
  suffices h : P.resCyclo s (P.cF s p τ) = u_p * P.resCyclo s τ by
    rw [h, Units.val_mul, hu_p_val]
  rw [P.resCyclo_eq_iff, hphi_cF, P.phi_zeta_eq_pow_resCyclo s τ, ← pow_mul]
  have hstar_zeta (n : ℕ) : star (zetaℂ (P.q₁ s) ^ n) = zetaℂ (P.q₁ s) ^ ((P.q₁ s - n % P.q₁ s) % P.q₁ s) := by
    have hprim := isPrimitiveRoot_zetaℂ (P.q₁ s)
    have hnorm : ‖zetaℂ (P.q₁ s)‖ = 1 := hprim.norm'_eq_one (NeZero.ne _)
    have hinv : star (zetaℂ (P.q₁ s)) = (zetaℂ (P.q₁ s))⁻¹ :=
      (Complex.inv_eq_conj hnorm).symm
    have hmod : zetaℂ (P.q₁ s) ^ (n % P.q₁ s) = zetaℂ (P.q₁ s) ^ n := by
      conv_rhs => rw [← Nat.div_add_mod n (P.q₁ s), pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
    rw [← hmod, star_pow, hinv]
    have hle : n % P.q₁ s ≤ P.q₁ s := (Nat.mod_lt n (NeZero.pos _)).le
    have hmul : zetaℂ (P.q₁ s) ^ (n % P.q₁ s) * zetaℂ (P.q₁ s) ^ (P.q₁ s - n % P.q₁ s) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, hprim.pow_eq_one]
    have hmod2 : zetaℂ (P.q₁ s) ^ ((P.q₁ s - n % P.q₁ s) % P.q₁ s) =
        zetaℂ (P.q₁ s) ^ (P.q₁ s - n % P.q₁ s) := by
      conv_rhs => rw [← Nat.div_add_mod (P.q₁ s - n % P.q₁ s) (P.q₁ s), pow_add, pow_mul,
        hprim.pow_eq_one, one_pow, one_mul]
    rw [hmod2]
    have hne : zetaℂ (P.q₁ s) ^ (n % P.q₁ s) ≠ 0 := pow_ne_zero _ (hprim.ne_zero (NeZero.ne _))
    apply mul_left_cancel₀ hne
    rw [hmul, ← mul_pow, mul_inv_cancel₀ (hprim.ne_zero (NeZero.ne _)), one_pow]
  rw [hstar_zeta]
  congr 1
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos (P.q₁ s)))]
  congr 1
  rw [Units.val_mul, hu_p_val]
  push_cast
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ (NeZero.pos _)).le, ZMod.natCast_self,
    zero_sub, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  ring

lemma resTwoPow_cF [PadicPlace p] (hp_ndvd : ¬p ∣ P.q₁ s) (τ : P.Φ s) :
    (P.resTwoPow s (P.cF s p τ) : ZMod (2 ^ (s + 1))) = (-p : ℤ) * P.resTwoPow s τ := by
  have h := congrArg (ZMod.castHom two_pow_dvd_q₁ (ZMod (2 ^ (s + 1)))) (P.resCyclo_cF hp_ndvd τ)
  simpa [resTwoPow, resCycloMod, ZMod.unitsMap, map_mul, map_intCast, map_neg] using h

/-! ### The Frobenius congruence modulo `π_p` (both inert `p` and `p = d`) -/

/-- For `e ∈ partnerExponents P.d p`, `τ(α) ^ p ^ e ≡ conj (partner(τ)(α)) (mod π_p)` for all
`α ∈ 𝓞 E`. -/
lemma norm_pow_sub_conj_partner_le [PadicPlace p] {e : ℕ}
    (he : e ∈ partnerExponents P.d p) (τ : P.Φ s) (α : 𝓞 (P.E s)) :
    ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (conj (Φ (P.partner s p e τ) α))‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
  have hp_ndvd : ¬p ∣ P.q₁ s := fun h_dvd ↦
    chiK_ne_one_of_mem_partnerExponents he (P.chiK_eq_one_of_dvd Fact.out h_dvd)
  let toValRing (v : P.Φ s) : 𝓞 (P.E s) →+* valRingCp p :=
    ((ιₚ.comp (Φ v)).comp (algebraMap (𝓞 (P.E s)) (P.E s))).codRestrict (valRingCp p)
      fun x ↦ (norm_ringOfIntegers_le (ιₚ.comp (Φ v)) x :)
  let modPi : valRingCp p →+* valRingCp p ⧸ Ideal.span {piPrimeInt P.d} :=
    Ideal.Quotient.mk (Ideal.span {piPrimeInt P.d})
  have h_mod_zero (x : valRingCp p) :
      modPi x = 0 ↔ ‖(x : ℂ_[p])‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
    rw [Ideal.Quotient.eq_zero_iff_dvd, valRingCp.dvd_iff_norm_le]
    rfl
  have : CharP (valRingCp p ⧸ Ideal.span {piPrimeInt P.d}) p := by
    refine ⟨fun n ↦ ?_⟩
    rw [← map_natCast modPi, h_mod_zero]
    change ‖(n : ℂ_[p])‖ ≤ ‖ιₚ (piPrime P.d p)‖ ↔ p ∣ n
    constructor
    · intro hle
      by_contra hndvd
      have hcop : p.Coprime n := hp.out.coprime_iff_not_dvd.2 hndvd
      have h1 : ‖(n : ℂ_[p])‖ = 1 := hcop.norm_natCast_eq_one ℂ_[p]
      rw [h1] at hle
      exact not_lt_of_ge hle (norm_piPrime_lt_one P.d)
    · rintro ⟨k, rfl⟩
      rw [Nat.cast_mul, norm_mul]
      have hp_le : ‖(p : ℂ_[p])‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
        simpa [coe_piPrimeInt] using valRingCp.dvd_iff_norm_le.1 (piPrimeInt_dvd_natCast (p := p) P.d)
      have hk_le : ‖(k : ℂ_[p])‖ ≤ 1 := by
        simpa using (mem_valRingCp.1 (natCast_mem (valRingCp p) k))
      exact (mul_le_of_le_one_right (norm_nonneg _) hk_le).trans hp_le
  have : ExpChar (valRingCp p ⧸ Ideal.span {piPrimeInt P.d}) p :=
    ExpChar.prime hp.out
  let f : 𝓞 (P.E s) →+* valRingCp p ⧸ Ideal.span {piPrimeInt P.d} :=
    (iterateFrobenius _ p e).comp (modPi.comp (toValRing τ))
  let g : 𝓞 (P.E s) →+* valRingCp p ⧸ Ideal.span {piPrimeInt P.d} :=
    (modPi.comp (toValRing (P.partner s p e τ))).comp (starRingEnd (𝓞 (P.E s)))
  have hfg : f = g := by
    refine P.ringHom_ext_N_betaKInE ?_ ?_
    · -- On `𝓞 N`: `Φ (partner τ) (star x) = (frobN ^ e) (Φ τ x) ≡ (Φ τ x) ^ p ^ e (mod p)`.
      ext x
      change modPi (toValRing τ (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) x)) ^ p ^ e =
        modPi (toValRing (P.partner s p e τ) (star (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) x)))
      rw [← sub_eq_zero, ← map_pow, ← map_sub, h_mod_zero]
      let xG : 𝓞 (P.N_gal s) :=
        ⟨liftNToN_gal (P.resN s τ) x.1,
          IsIntegral.map (liftNToN_gal (P.resN s τ)) x.2⟩
      have h_lhs : (toValRing τ (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) x) : ℂ_[p]) = ιₚ (xG : ℂ) := rfl
      have h_rhs : (toValRing (P.partner s p e τ)
          (star (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) x)) : ℂ_[p]) =
          ιₚ ((P.frobN s p ^ e) xG : ℂ) := by
        change ιₚ (Φ (P.partner s p e τ) (star (algebraMap (P.N s) (P.E s) x.1))) = _
        rw [map_star_complex]
        change ιₚ (star (P.resN s (P.actGalN s (P.conjN_gal s * P.frobN s p ^ e) τ) x.1)) = _
        rw [P.resN_actGalN, AlgEquiv.mul_apply, coe_conjN_gal, star_star]
        rfl
      change ‖(toValRing τ (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) x) : ℂ_[p]) ^ p ^ e -
        (toValRing (P.partner s p e τ)
          (star (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) x)) : ℂ_[p])‖ ≤ _
      rw [h_lhs, h_rhs, norm_sub_rev]
      have h_p_le : ‖(p : ℂ_[p])‖ ≤ ‖ιₚ (piPrime P.d p)‖ := by
        simpa [coe_piPrimeInt] using valRingCp.dvd_iff_norm_le.1 (piPrimeInt_dvd_natCast (p := p) P.d)
      exact (P.norm_frobN_pow_sub_pow_le hp_ndvd e xG).trans h_p_le
    · -- On `betaKInE`: both embeddings fix `K`.
      have h_beta_val :
          modPi (toValRing (P.partner s p e τ) (star (P.betaKInE s))) =
            modPi (toValRing τ (star (P.betaKInE s))) := by
        congr 1
        apply Subtype.ext
        change ιₚ (Φ (P.partner s p e τ) (star (P.betaKInE s : P.E s))) =
          ιₚ (Φ τ (star (P.betaKInE s : P.E s)))
        rw [map_star_complex, map_star_complex]
        change ιₚ (star (Φ (P.partner s p e τ) (algebraMap P.K (P.E s) (betaK P.d)))) =
          ιₚ (star (Φ τ (algebraMap P.K (P.E s) (betaK P.d))))
        simp
      change modPi (toValRing τ (P.betaKInE s)) ^ p ^ e =
        modPi (toValRing (P.partner s p e τ) (star (P.betaKInE s)))
      rw [h_beta_val, eq_comm]
      have h_char := eq_map_betaK_pow_iff (ne_two_of_not_dvd_q₁ hp_ndvd)
        ((modPi.comp (toValRing τ)).comp (algebraMap (𝓞 P.K) (𝓞 (P.E s)))) e
        (modPi (toValRing τ (star (P.betaKInE s))))
      change modPi (toValRing τ (star (P.betaKInE s))) =
        ((modPi.comp (toValRing τ)).comp (algebraMap (𝓞 P.K) (𝓞 (P.E s)))) (betaK P.d) ^ p ^ e
      rw [h_char]
      have h2_star : 2 * modPi (toValRing τ (star (P.betaKInE s))) - 1 =
          -modPi (toValRing τ (P.sqrtNegDInE s)) := by
        have h1 : (2 : 𝓞 (P.E s)) * star (P.betaKInE s) - 1 = -P.sqrtNegDInE s := by
          have := P.star_sqrtNegDInE (s := s)
          simpa [sqrtNegDInE, map_ofNat] using this
        have h2 := congrArg (modPi.comp (toValRing τ)) h1
        simpa [map_sub, map_mul, map_ofNat, map_one, map_neg] using h2
      have hsqd_eq : ((modPi.comp (toValRing τ)).comp (algebraMap (𝓞 P.K) (𝓞 (P.E s)))) (sqrtNegDInt P.d) =
          modPi (toValRing τ (P.sqrtNegDInE s)) := rfl
      rw [h2_star, hsqd_eq]
      obtain h_eq | ⟨h_inert, h_odd⟩ := mem_partnerExponents.1 he
      · have h_zero : modPi (toValRing τ (P.sqrtNegDInE s)) = 0 := by
          rw [h_mod_zero]
          change ‖ιₚ (Φ τ (P.sqrtNegDInE s).val)‖ ≤ _
          rw [coe_sqrtNegDInE, phi_algebraMap, QuadField.sqrtNegD_coe, piPrime, ite_eq_left h_eq]
        rw [h_zero, neg_zero, mul_zero]
      · rw [h_inert, Int.cast_neg, Int.cast_one, h_odd.neg_one_pow, neg_one_mul]
  have hα := RingHom.congr_fun hfg α
  change modPi (toValRing τ α) ^ p ^ e = modPi (toValRing (P.partner s p e τ) (star α)) at hα
  have h0 : modPi (toValRing τ α ^ p ^ e - toValRing (P.partner s p e τ) (star α)) = 0 := by
    rw [map_sub, map_pow, hα, sub_self]
  have hle := (h_mod_zero _).1 h0
  change ‖ιₚ (Φ τ α) ^ p ^ e - ιₚ (Φ (P.partner s p e τ) (star α : 𝓞 (P.E s)))‖ ≤ _ at hle
  rwa [coe_star_ringOfIntegers, map_star_complex] at hle

/-! ### Orbit characterization of induced primes and residue norm at inert primes -/

/-- For inert `p` (`chiK P.d p = -1`), `cF s p` conjugates the induced prime `placeOfEmb (ιₚ ∘ Φ τ)`. -/
lemma inducedPlace_cF_of_inert [PadicPlace p] (h_inert : chiK P.d p = -1) (τ : P.Φ s) :
    placeOfEmb (ιₚ.comp (Φ (P.cF s p τ))) = star (placeOfEmb (ιₚ.comp (Φ τ))) := by
  have he1 : 1 ∈ partnerExponents P.d p := mem_partnerExponents.2 (.inr ⟨h_inert, odd_one⟩)
  ext α
  rw [mem_placeOfEmb, mem_star_place, mem_placeOfEmb]
  have hcong := P.norm_pow_sub_conj_partner_le he1 τ (star α)
  rw [P.partner_eq_cF_pow_of_odd odd_one, pow_one, pow_one, coe_star_ringOfIntegers] at hcong
  have hpi_lt : ‖ιₚ (piPrime P.d p)‖ < 1 := by
    have hne : p ≠ P.d := by
      rintro rfl
      simp [natCast_self, MulChar.map_zero] at h_inert
    rw [piPrime, ite_eq_right hne, map_natCast]
    exact PadicComplex.norm_p_lt_one p
  have h1 : ‖ιₚ (Φ τ (star (α : P.E s))) ^ p - ιₚ (Φ (P.cF s p τ) (α : P.E s))‖ < 1 := by
    have hstar : conj (Φ (P.cF s p τ) (star (α : P.E s))) = Φ (P.cF s p τ) (α : P.E s) := by
      rw [map_star_complex]
      simp
    rw [← hstar]
    exact hcong.trans_lt hpi_lt
  have hiff : ‖ιₚ (Φ (P.cF s p τ) (α : P.E s))‖ < 1 ↔ ‖ιₚ (Φ τ (star (α : P.E s))) ^ p‖ < 1 := by
    constructor <;> intro hlt
    · have htri := IsUltrametricDist.norm_add_le_max
        (ιₚ (Φ τ (star (α : P.E s))) ^ p - ιₚ (Φ (P.cF s p τ) (α : P.E s)))
        (ιₚ (Φ (P.cF s p τ) (α : P.E s)))
      rw [sub_add_cancel] at htri
      exact htri.trans_lt (max_lt h1 hlt)
    · have htri := IsUltrametricDist.norm_add_le_max (ιₚ (Φ τ (star (α : P.E s))) ^ p)
        (-(ιₚ (Φ τ (star (α : P.E s))) ^ p - ιₚ (Φ (P.cF s p τ) (α : P.E s))))
      rw [norm_neg, neg_sub, add_sub_cancel] at htri
      exact htri.trans_lt (max_lt hlt h1)
  simp only [RingHom.comp_apply, coe_star_ringOfIntegers]
  rw [hiff, norm_pow]
  exact ⟨fun h ↦ by
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (one_le_pow₀ hge) h,
    fun h ↦ pow_lt_one₀ (norm_nonneg _) h hp.out.ne_zero⟩

lemma inducedPlace_cF_pow_of_inert [PadicPlace p] (h_inert : chiK P.d p = -1) (i : ℕ) (τ : P.Φ s) :
    placeOfEmb (ιₚ.comp (Φ ((P.cF s p ^ i) τ))) =
      if Even i then placeOfEmb (ιₚ.comp (Φ τ)) else star (placeOfEmb (ιₚ.comp (Φ τ))) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, P.inducedPlace_cF_of_inert h_inert, ih]
    by_cases hk : Even k
    · have hodd : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hodd]
    · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hev]

/-- For inert `p`, `frobE` on `E_gal = K ⊔ N_gal` restricts to `frobN` on `N_gal` and `star` on `K`. -/
private lemma exists_frobE_of_inert [PadicPlace p] (h_inert : chiK P.d p = -1) :
    ∃ σE : Gal(P.E_gal s / ℚ),
      σE ∈ MulAction.stabilizer Gal(P.E_gal s / ℚ)
        (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).asIdeal ∧
      (∀ τ ∈ MulAction.stabilizer Gal(P.E_gal s / ℚ)
        (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).asIdeal, ∃ n : ℕ, τ = σE ^ n) ∧
      (∀ x : P.N_gal s,
        (σE ⟨x.1, (P.E_gal_eq_K_sup_N_gal ▸ le_sup_right : P.N_gal s ≤ P.E_gal s) x.2⟩ : ℂ) = (P.frobN s p x : ℂ)) ∧
      (∀ x : P.K,
        (σE ⟨x.1, (P.E_gal_eq_K_sup_N_gal ▸ le_sup_left : P.K ≤ P.E_gal s) x.2⟩ : ℂ) = star (x : ℂ)) ∧
      (∀ x : 𝓞 (P.E_gal s),
        σE • x - x ^ p ∈ (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).asIdeal) := by
  have hp_ndvd : ¬p ∣ P.q₁ s * P.d := not_dvd_q₁_mul_d_of_inert h_inert
  have hq₁ : ¬p ∣ P.q₁ s := fun h ↦ hp_ndvd (h.mul_right P.d)
  have hd : ¬p ∣ P.d := fun h ↦ hp_ndvd (h.mul_left (P.q₁ s))
  let 𝔓E := (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).asIdeal
  obtain ⟨σE, ⟨hσE_stab, hσE_cong, hσE_gen⟩, -⟩ :=
    exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom))
      (P.inertia_E_gal_eq_bot (P.not_dvd_n₀_mul_of_not_dvd hp_ndvd) (natCast_mem_placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)))
  have hN_le : P.N_gal s ≤ P.E_gal s := P.E_gal_eq_K_sup_N_gal ▸ le_sup_right
  have hK_le : P.K ≤ P.E_gal s := P.E_gal_eq_K_sup_N_gal ▸ le_sup_left
  let _ : Algebra (P.N_gal s) (P.E_gal s) := (IntermediateField.inclusion hN_le).toAlgebra
  have : IsScalarTower ℚ (P.N_gal s) (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra P.K (P.E_gal s) := (IntermediateField.inclusion hK_le).toAlgebra
  have : IsScalarTower ℚ P.K (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
  let σN : Gal(P.N_gal s / ℚ) := AlgEquiv.restrictNormalHom (P.N_gal s) σE
  have hσN_eq : σN = P.frobN s p := by
    let 𝔓N := (placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)).asIdeal
    have h𝔓N_under : 𝔓N = 𝔓E.under (𝓞 (P.N_gal s)) := by
      ext x
      rw [Ideal.mem_under, mem_placeOfEmb, mem_placeOfEmb]
      rfl
    have hσN_stab : σN ∈ MulAction.stabilizer Gal(P.N_gal s / ℚ) 𝔓N := by
      change σN • 𝔓N = 𝔓N
      ext x
      have hcomm (y : 𝓞 (P.N_gal s)) : algebraMap (𝓞 (P.N_gal s)) (𝓞 (P.E_gal s)) (σN • y) =
          σE • algebraMap (𝓞 (P.N_gal s)) (𝓞 (P.E_gal s)) y := by
        apply RingOfIntegers.ext
        exact AlgEquiv.restrictNormal_commutes σE (P.N_gal s) y.1
      have hstabE : ∀ y : 𝓞 (P.E_gal s), σE • y ∈ 𝔓E ↔ y ∈ 𝔓E := fun y ↦ by
        have h1 : σE • 𝔓E = 𝔓E := hσE_stab
        conv_lhs => rw [← h1]
        exact Ideal.smul_mem_pointwise_smul_iff (a := σE)
      have hinv : σN⁻¹ • x ∈ 𝔓N ↔ x ∈ 𝔓N := by
        have h2 := hstabE (algebraMap (𝓞 (P.N_gal s)) (𝓞 (P.E_gal s)) (σN⁻¹ • x))
        rw [← hcomm (σN⁻¹ • x), smul_inv_smul] at h2
        simpa [h𝔓N_under, Ideal.mem_under] using h2.symm
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      exact hinv
    have hσN_cong : ∀ x : 𝓞 (P.N_gal s), σN • x - x ^ p ∈ 𝔓N := fun x ↦ by
      rw [h𝔓N_under, Ideal.mem_under]
      have hcomm : algebraMap (𝓞 (P.N_gal s)) (𝓞 (P.E_gal s)) (σN • x - x ^ p) =
          σE • algebraMap (𝓞 (P.N_gal s)) (𝓞 (P.E_gal s)) x -
            (algebraMap (𝓞 (P.N_gal s)) (𝓞 (P.E_gal s)) x) ^ p := by
        rw [map_sub, map_pow]
        congr 1
        apply RingOfIntegers.ext
        exact AlgEquiv.restrictNormal_commutes σE (P.N_gal s) x.1
      rw [hcomm]
      exact hσE_cong _
    classical
    simp only [frobN, dite_eq_left hq₁]
    exact (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom))
      (P.inertia_N_gal_eq_bot hq₁ (natCast_mem_placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom)))).choose_spec.2
        σN hσN_stab hσN_cong
  have hσE_N : ∀ x : P.N_gal s,
      (σE ⟨x.1, hN_le x.2⟩ : ℂ) = (P.frobN s p x : ℂ) := fun x ↦ by
    rw [← hσN_eq]
    exact congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σE (P.N_gal s) x).symm
  have hσE_K : ∀ x : P.K, (σE ⟨x.1, hK_le x.2⟩ : ℂ) = star (x : ℂ) := by
    let σK : Gal(P.K / ℚ) := AlgEquiv.restrictNormalHom P.K σE
    have hsqd : σK (sqrtNegD P.d) = -sqrtNegD P.d := by
      have hsq : (σK (sqrtNegD P.d)) ^ 2 = -(P.d : P.K) := by
        rw [← map_pow, sqrtNegD_sq, map_neg, map_natCast]
      have hfac : (σK (sqrtNegD P.d) - sqrtNegD P.d) * (σK (sqrtNegD P.d) + sqrtNegD P.d) = 0 := by
        linear_combination hsq - sqrtNegD_sq P.d
      rcases mul_eq_zero.1 hfac with h | h
      · exfalso
        have hfix : σK (sqrtNegD P.d) = sqrtNegD P.d := sub_eq_zero.1 h
        -- Modulo `𝔓E`, `σE(√-d) ≡ (√-d)^p ≡ (p/d) √-d = -√-d`, so `2 √-d ∈ 𝔓E`, impossible!
        let sqdE : 𝓞 (P.E_gal s) := algebraMap (𝓞 P.K) (𝓞 (P.E_gal s)) (sqrtNegDInt P.d)
        have h1 : σE • sqdE = sqdE := by
          apply RingOfIntegers.ext
          have hval : (sqrtNegDInt P.d : P.K) = sqrtNegD P.d := by
            apply Subtype.ext; simp [two_mul]
          change σE (algebraMap P.K (P.E_gal s) (sqrtNegDInt P.d : P.K)) =
            algebraMap P.K (P.E_gal s) (sqrtNegDInt P.d : P.K)
          rw [hval, ← AlgEquiv.restrictNormal_commutes σE P.K]
          exact congrArg (algebraMap P.K (P.E_gal s)) hfix
        have h2 : sqdE - sqdE ^ p ∈ 𝔓E := by
          have := hσE_cong sqdE
          rwa [h1] at this
        have h_ne : 𝔓E ≠ ⊥ := (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).ne_bot
        have : CharP (𝓞 (P.E_gal s) ⧸ 𝔓E) p :=
          FinPlace.charP_quotient (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)) (natCast_mem_placeOfEmb _)
        let π : 𝓞 (P.E_gal s) →+* 𝓞 (P.E_gal s) ⧸ 𝔓E := Ideal.Quotient.mk 𝔓E
        have h_pow : π sqdE ^ p = (chiK P.d p : 𝓞 (P.E_gal s) ⧸ 𝔓E) * π sqdE := by
          let φ₀ := π.comp (algebraMap (𝓞 P.K) (𝓞 (P.E_gal s)))
          change φ₀ (sqrtNegDInt P.d) ^ p = (chiK P.d p : 𝓞 (P.E_gal s) ⧸ 𝔓E) * φ₀ (sqrtNegDInt P.d)
          rw [chiK_eq_pow_of_sq_eq_neg (ne_two_of_not_dvd_q₁ hq₁) (map_sqrtNegDInt_sq φ₀),
            pow_sub_one_mul hp.out.ne_zero]
        have h_eq0 : π sqdE - π sqdE ^ p = 0 := by
          rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact h2
        rw [h_pow, h_inert, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add, ← two_mul] at h_eq0
        have h2_ne : (2 : 𝓞 (P.E_gal s) ⧸ 𝔓E) ≠ 0 := by
          intro h20
          have h2dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (𝓞 (P.E_gal s) ⧸ 𝔓E) p 2).1 (by simpa using h20)
          exact ne_two_of_not_dvd_q₁ hq₁ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2dvd)
        have hsqd0 : π sqdE = 0 := (mul_eq_zero.1 h_eq0).resolve_left h2_ne
        have hd_mem : (P.d : 𝓞 (P.E_gal s)) ∈ 𝔓E := by
          have : sqdE ∈ 𝔓E := Ideal.Quotient.eq_zero_iff_mem.1 hsqd0
          have hd_eq : (P.d : 𝓞 (P.E_gal s)) = -(sqdE ^ 2) := by
            dsimp only [sqdE]
            rw [← map_pow, sqrtNegDInt_sq, map_neg, map_natCast, neg_neg]
          rw [hd_eq, neg_mem_iff, sq]
          exact Ideal.mul_mem_right _ _ this
        exact hd (((placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).natCast_mem_iff_dvd
          (natCast_mem_placeOfEmb _)).1 hd_mem)
      · exact eq_neg_of_add_eq_zero_left h
    have hσK_star : σK = (IsCMField.complexConj P.K).restrictScalars ℚ := by
      let S : IntermediateField ℚ ℂ :=
        { carrier := {z : ℂ | ∃ hz : z ∈ P.K, σK ⟨z, hz⟩ = star ⟨z, hz⟩}
          mul_mem' := by
            rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
            exact ⟨mul_mem ha hb, by
              change σK (⟨a, ha⟩ * ⟨b, hb⟩) = star (⟨a, ha⟩ * ⟨b, hb⟩)
              rw [map_mul, star_mul', hga, hgb]⟩
          one_mem' := ⟨one_mem _, by change σK 1 = star (1 : P.K); simp⟩
          add_mem' := by
            rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
            exact ⟨add_mem ha hb, by
              change σK (⟨a, ha⟩ + ⟨b, hb⟩) = star (⟨a, ha⟩ + ⟨b, hb⟩)
              rw [map_add, star_add, hga, hgb]⟩
          zero_mem' := ⟨zero_mem _, by change σK 0 = star (0 : P.K); simp⟩
          inv_mem' := by
            rintro a ⟨ha, hga⟩
            exact ⟨inv_mem ha, by
              change σK (⟨a, ha⟩⁻¹) = star (⟨a, ha⟩⁻¹)
              rw [map_inv₀, star_inv₀, hga]⟩
          algebraMap_mem' := fun q ↦ ⟨IntermediateField.algebraMap_mem _ q, by
            change σK (algebraMap ℚ P.K q) = star (algebraMap ℚ P.K q)
            rw [σK.commutes]
            apply Subtype.ext
            have hst : ((star (algebraMap ℚ P.K q) : P.K) : ℂ) = star (algebraMap ℚ P.K q : ℂ) :=
              map_star_complex P.K.val.toRingHom _
            rw [hst]
            simp⟩ }
      have hS : P.K ≤ S := by
        rw [Parameters.K, QuadField, IntermediateField.adjoin_le_iff]
        rintro _ rfl
        refine ⟨(sqrtNegD P.d).2, ?_⟩
        change σK (sqrtNegD P.d) = star (sqrtNegD P.d)
        rw [hsqd]
        apply Subtype.ext
        simp [QuadField.sqrtNegD_coe]
      ext y
      exact congrArg Subtype.val (hS y.2).2
    intro x
    change (σE (algebraMap P.K (P.E_gal s) x) : ℂ) = star (x : ℂ)
    rw [← AlgEquiv.restrictNormal_commutes σE P.K x]
    change (σK x : ℂ) = star (x : ℂ)
    rw [hσK_star]
    exact map_star_complex P.K.val.toRingHom x
  exact ⟨σE, hσE_stab, hσE_gen, hσE_N, hσE_K, hσE_cong⟩

/-- Two places `σ, τ : P.Φ s` induce the same prime above inert `p` iff `σ = (cF ^ i) τ` for some
even `i`. -/
lemma inducedPlace_eq_iff [PadicPlace p] (h_inert : chiK P.d p = -1) (σ τ : P.Φ s) :
    placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) ↔
      ∃ i : ℕ, σ = (P.cF s p ^ i) τ ∧ Even i := by
  constructor
  · intro heq
    obtain ⟨σE, hσE_stab, hσE_gen, hσE_N, hσE_K, -⟩ := P.exists_frobE_of_inert h_inert
    -- Extend `Φ σ` and `Φ τ` to `gσ, gτ : Gal(E_gal / K)`.
    have hK_le : P.K ≤ P.E_gal s :=
      (le_sup_left : P.K ≤ P.E_field s).trans (IntermediateField.le_normalClosure _)
    let _ : Algebra P.K (P.E_gal s) := (IntermediateField.inclusion hK_le).toAlgebra
    have : IsScalarTower ℚ P.K (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower P.K (P.E s) (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
    have : FiniteDimensional P.K (P.E_gal s) := FiniteDimensional.right ℚ P.K (P.E_gal s)
    have : Normal P.K (P.E_gal s) := Normal.tower_top_of_normal ℚ P.K (P.E_gal s)
    have liftE (v : P.Φ s) : ∃ g : Gal(P.E_gal s / ℚ),
        (∀ x : P.E s, (g (algebraMap (P.E s) (P.E_gal s) x) : ℂ) = Φ v x) ∧
        ∀ x : P.K, (g ⟨x.1, hK_le x.2⟩ : ℂ) = (x : ℂ) := by
      let φ : P.E s →ₐ[P.K] P.E_gal s :=
        { toRingHom := (P.phiAlgHom s v).toRingHom.codRestrict (P.E_gal s).toSubring fun x ↦ by
            rw [E_gal, _root_.normalClosure_def]
            exact (le_iSup (fun ρ : P.E s →ₐ[ℚ] ℂ ↦ ρ.fieldRange)
              ((P.phiAlgHom s v).restrictScalars ℚ) : _) ⟨x, rfl⟩
          commutes' := fun x ↦ Subtype.ext (P.phi_algebraMap s v x) }
      let gK_hom : P.E_gal s →ₐ[P.K] P.E_gal s := φ.liftNormal (P.E_gal s)
      let gK : Gal(P.E_gal s / P.K) :=
        AlgEquiv.ofBijective gK_hom
          ⟨gK_hom.injective, (LinearMap.injective_iff_surjective (f := gK_hom.toLinearMap)).1 gK_hom.injective⟩
      refine ⟨gK.restrictScalars ℚ, fun x ↦ ?_, fun x ↦ ?_⟩
      · have h1 : gK_hom (algebraMap (P.E s) (P.E_gal s) x) = φ x :=
          φ.liftNormal_commutes (P.E_gal s) x
        exact congrArg Subtype.val h1
      · exact congrArg Subtype.val (gK.commutes x)
    obtain ⟨gσ, hgσ_E, hgσ_K⟩ := liftE σ
    obtain ⟨gτ, hgτ_E, hgτ_K⟩ := liftE τ
    -- `gσ⁻¹ • 𝔓E` and `gτ⁻¹ • 𝔓E` have the same restriction to `𝓞 E`.
    let 𝔓E : Ideal (𝓞 (P.E_gal s)) := (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).asIdeal
    have h_under_eq : (gσ⁻¹ • 𝔓E).under (𝓞 (P.E s)) = (gτ⁻¹ • 𝔓E).under (𝓞 (P.E s)) := by
      have h_eq_place (v : P.Φ s) (g : Gal(P.E_gal s / ℚ))
          (hg : ∀ x : P.E s, (g (algebraMap (P.E s) (P.E_gal s) x) : ℂ) = Φ v x) :
          (g⁻¹ • 𝔓E).under (𝓞 (P.E s)) = (placeOfEmb (ιₚ.comp (Φ v))).asIdeal := by
        ext x
        rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
        rw [mem_placeOfEmb, mem_placeOfEmb]
        change ‖ιₚ ((g (algebraMap (P.E s) (P.E_gal s) x.1) : P.E_gal s) : ℂ)‖ < 1 ↔
          ‖ιₚ (Φ v x.1)‖ < 1
        rw [hg x.1]
      rw [h_eq_place σ gσ hgσ_E, h_eq_place τ gτ hgτ_E, heq]
    -- By transitivity of `Gal(E_gal / E)` on primes above a prime of `E`, some `h ∈ Gal(E_gal / E)`
    -- sends `gσ⁻¹ • 𝔓E` to `gτ⁻¹ • 𝔓E`.
    have : FiniteDimensional (P.E s) (P.E_gal s) := FiniteDimensional.right ℚ (P.E s) (P.E_gal s)
    have : IsGalois (P.E s) (P.E_gal s) := IsGalois.tower_top_of_isGalois ℚ (P.E s) (P.E_gal s)
    have h_prime_σ : (gσ⁻¹ • 𝔓E).IsPrime :=
      (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).isPrime.smul gσ⁻¹
    have h_prime_τ : (gτ⁻¹ • 𝔓E).IsPrime :=
      (placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)).isPrime.smul gτ⁻¹
    obtain ⟨hE, hhE⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 (P.E s)) (𝓞 (P.E_gal s))
      Gal(P.E_gal s / P.E s) (gσ⁻¹ • 𝔓E) (gτ⁻¹ • 𝔓E) h_under_eq
    let h : Gal(P.E_gal s / ℚ) := hE.restrictScalars ℚ
    have h_stab : gτ * h * gσ⁻¹ ∈ MulAction.stabilizer Gal(P.E_gal s / ℚ) 𝔓E := by
      change (gτ * h * gσ⁻¹) • 𝔓E = 𝔓E
      rw [mul_smul, mul_smul]
      have hhE' : h • (gσ⁻¹ • 𝔓E) = gτ⁻¹ • 𝔓E := hhE.symm
      rw [hhE', smul_inv_smul]
    obtain ⟨n, hn⟩ := hσE_gen (gτ * h * gσ⁻¹) h_stab
    -- Since `gσ, gτ, h` all fix `K`, `σE ^ n` fixes `K`, so `n` is even.
    have hn_even : Even n := by
      have hfix_sqd : (σE ^ n) ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ =
          ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ := by
        rw [← hn]
        apply Subtype.ext
        change ((gτ (h (gσ⁻¹ ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩)) : P.E_gal s) : ℂ) = _
        have hgσ_inv : gσ⁻¹ ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ =
            ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ := by
          apply gσ.injective
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
          exact Subtype.ext (hgσ_K (sqrtNegD P.d)).symm
        have hh_fix : h ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ =
            ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ :=
          hE.commutes (algebraMap P.K (P.E s) (sqrtNegD P.d))
        rw [hgσ_inv, hh_fix]
        exact hgτ_K (sqrtNegD P.d)
      have hpow_K : ∀ k : ℕ, ((σE ^ k) ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ : ℂ) =
          (-1 : ℂ) ^ k * (sqrtNegD P.d : ℂ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', AlgEquiv.mul_apply]
          let xk : P.K := (-1 : P.K) ^ k * sqrtNegD P.d
          have hxk : (xk : ℂ) = (-1 : ℂ) ^ k * (sqrtNegD P.d : ℂ) := by
            simp [xk]
          have hmem : (σE ^ k) ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ =
              ⟨(xk : ℂ), hK_le xk.2⟩ :=
            Subtype.ext (ih.trans hxk.symm)
          rw [hmem, hσE_K xk, hxk]
          have hstar_sqd : star (sqrtNegD P.d : ℂ) = -(sqrtNegD P.d : ℂ) := by
            simp [QuadField.sqrtNegD_coe]
          rw [star_mul', hstar_sqd, pow_succ']
          rcases neg_one_pow_eq_or ℂ k with h1 | h1 <;> simp [h1]
      have h1 := congrArg Subtype.val hfix_sqd
      rw [hpow_K n] at h1
      have hsqd_ne : (sqrtNegD P.d : ℂ) ≠ 0 := by
        simp [QuadField.sqrtNegD_coe, NeZero.ne]
      have hneg : (-1 : ℂ) ^ n = 1 :=
        mul_right_cancel₀ hsqd_ne (by simpa using h1)
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at hneg
      norm_num at hneg
    -- Choose `i` even with `i ≡ -n (mod orderOf σE)`: since `orderOf σE` is even, take
    -- `i = orderOf σE * (n + 1) - n` (or `2 * orderOf (P.cF s p) * n` minus `n`!).
    let m := orderOf (P.cF s p)
    have hm_pos : 0 < m := orderOf_pos _
    let i : ℕ := 2 * m * n - n
    have hi_even : Even i := by
      obtain ⟨k, rfl⟩ := hn_even
      refine ⟨m * (k + k) - k, ?_⟩
      have hle : k ≤ m * (k + k) := by nlinarith
      have hle2 : k + k ≤ 2 * m * (k + k) := by nlinarith
      dsimp only [i]
      zify [hle, hle2]
      ring
    have hi_add : i + n = 2 * m * n := by
      have hle : n ≤ 2 * m * n := Nat.le_mul_of_pos_left n (by omega)
      exact Nat.sub_add_cancel hle
    refine ⟨i, ?_, hi_even⟩
    -- Compare `σ` and `(cF ^ i) τ` on `N`: `gτ * h = σE ^ n * gσ`, so `frobN ^ n (resN σ) = resN τ`.
    have hN_le : P.N_gal s ≤ P.E_gal s := P.E_gal_eq_K_sup_N_gal ▸ le_sup_right
    have h_frob_pow : ∀ k : ℕ, ∀ x : P.N_gal s,
        ((σE ^ k) ⟨x.1, hN_le x.2⟩ : ℂ) = ((P.frobN s p ^ k) x : ℂ) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
        have h1 : (σE ^ k) ⟨x.1, hN_le x.2⟩ = ⟨((P.frobN s p ^ k) x : ℂ), hN_le ((P.frobN s p ^ k) x).2⟩ :=
          Subtype.ext (ih x)
        rw [h1, hσE_N]
    have h_cF_n : (P.cF s p ^ n) σ = τ := by
      apply (P.equivNAlgHom s).injective
      apply AlgHom.ext
      intro x
      rw [cF, ← map_pow]
      change P.resN s (P.actGalN s ((P.conjN_gal s * P.frobN s p) ^ n) σ) x = P.resN s τ x
      have heven_conj : (P.conjN_gal s * P.frobN s p) ^ n = P.frobN s p ^ n := by
        rw [Commute.mul_pow (P.conjN_gal_comm _) n]
        obtain ⟨k, rfl⟩ := hn_even
        rw [← two_mul, pow_mul, P.conjN_gal_sq, one_pow, one_mul]
      rw [heven_conj, P.resN_actGalN, ← h_frob_pow n]
      have h_lhs : (⟨(liftNToN_gal (P.resN s σ) x : ℂ), hN_le (liftNToN_gal (P.resN s σ) x).2⟩ : P.E_gal s) =
          gσ (algebraMap (P.E s) (P.E_gal s) (algebraMap (P.N s) (P.E s) x)) :=
        Subtype.ext (hgσ_E (algebraMap (P.N s) (P.E s) x)).symm
      rw [h_lhs, ← AlgEquiv.mul_apply, ← hn]
      change ((gτ (h (gσ⁻¹ (gσ (algebraMap (P.E s) (P.E_gal s) (algebraMap (P.N s) (P.E s) x))))) :
        P.E_gal s) : ℂ) = P.resN s τ x
      rw [← AlgEquiv.mul_apply gσ⁻¹ gσ, inv_mul_cancel, AlgEquiv.one_apply]
      have hh : h (algebraMap (P.E s) (P.E_gal s) (algebraMap (P.N s) (P.E s) x)) =
          algebraMap (P.E s) (P.E_gal s) (algebraMap (P.N s) (P.E s) x) :=
        hE.commutes _
      rw [hh, hgτ_E]
      rfl
    calc σ = (P.cF s p ^ (2 * m * n)) σ := by
          rw [show 2 * m * n = m * (2 * n) by ring, pow_mul, pow_orderOf_eq_one, one_pow,
            Equiv.Perm.coe_one, id_eq]
      _ = (P.cF s p ^ (i + n)) σ := by rw [hi_add]
      _ = (P.cF s p ^ i) ((P.cF s p ^ n) σ) := by rw [pow_add, Equiv.Perm.mul_apply]
      _ = (P.cF s p ^ i) τ := by rw [h_cF_n]
  · rintro ⟨i, rfl, hi⟩
    rw [P.inducedPlace_cF_pow_of_inert h_inert i τ, ite_eq_left hi]

/-- Two places `σ, τ : P.Φ s` induce conjugate primes above inert `p` iff `σ = (cF ^ i) τ` for some
odd `i`. -/
lemma inducedPlace_eq_star_iff [PadicPlace p] (h_inert : chiK P.d p = -1) (σ τ : P.Φ s) :
    placeOfEmb (ιₚ.comp (Φ σ)) = star (placeOfEmb (ιₚ.comp (Φ τ))) ↔
      ∃ i : ℕ, σ = (P.cF s p ^ i) τ ∧ Odd i := by
  rw [← P.inducedPlace_cF_of_inert h_inert τ, P.inducedPlace_eq_iff h_inert σ (P.cF s p τ)]
  constructor
  · rintro ⟨j, rfl, hj⟩
    refine ⟨j + 1, ?_, hj.add_one⟩
    rw [pow_succ, Equiv.Perm.mul_apply]
  · rintro ⟨i, rfl, hi⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (Nat.sub_add_cancel hi.pos).symm⟩
    refine ⟨j, ?_, by simpa [Nat.odd_add_one] using hi⟩
    rw [pow_succ, Equiv.Perm.mul_apply]

/-- For inert `p` (`chiK P.d p = -1`) and `w = placeOfEmb (ιₚ ∘ Φ τ)`, the residue norm `w.q`
equals `p ^ lcm (minimalPeriod (cF s p) τ) 2`. -/
lemma q_eq_pow_minimalPeriod_of_inert [PadicPlace p] (h_inert : chiK P.d p = -1) (τ : P.Φ s) :
    (placeOfEmb (ιₚ.comp (Φ τ))).q = p ^ (Function.minimalPeriod (P.cF s p) τ).lcm 2 := by
  let w := placeOfEmb (ιₚ.comp (Φ τ))
  have hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := FinPlace.charP_quotient w hw
  let π : 𝓞 (P.E s) →+* 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  obtain ⟨f, hq, hf⟩ := w.exists_q_eq_pow hw
  have hp_ndvd : ¬p ∣ P.q₁ s * P.d := not_dvd_q₁_mul_d_of_inert h_inert
  have hq₁ : ¬p ∣ P.q₁ s := fun h ↦ hp_ndvd (h.mul_right P.d)
  have hd : ¬p ∣ P.d := fun h ↦ hp_ndvd (h.mul_left (P.q₁ s))
  obtain ⟨σE, hσE_stab, hσE_gen, hσE_N, hσE_K, hσE_cong⟩ := P.exists_frobE_of_inert (s := s) h_inert
  -- Show `(∀ x : 𝓞 E, π x ^ p ^ n = π x) ↔ lcm (minimalPeriod (cF s p) τ) 2 ∣ n`.
  have hiff (n : ℕ) : (∀ x : 𝓞 (P.E s), π x ^ p ^ n = π x) ↔
      (Function.minimalPeriod (P.cF s p) τ).lcm 2 ∣ n := by
    rw [Nat.lcm_dvd_iff, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
      Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    -- Lift `Φ τ` to `E_gal` to compare `π x ^ p ^ n` with `π (x)`.
    let 𝔓E : FinPlace (P.E_gal s) := placeOfEmb (ιₚ.comp (P.E_gal s).val.toRingHom)
    have hK_le : P.K ≤ P.E_gal s :=
      (le_sup_left : P.K ≤ P.E_field s).trans (IntermediateField.le_normalClosure _)
    let _ : Algebra P.K (P.E_gal s) := (IntermediateField.inclusion hK_le).toAlgebra
    have : IsScalarTower ℚ P.K (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower P.K (P.E s) (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
    have : FiniteDimensional P.K (P.E_gal s) := FiniteDimensional.right ℚ P.K (P.E_gal s)
    have : Normal P.K (P.E_gal s) := Normal.tower_top_of_normal ℚ P.K (P.E_gal s)
    let φ : P.E s →ₐ[P.K] P.E_gal s :=
      { toRingHom := (P.phiAlgHom s τ).toRingHom.codRestrict (P.E_gal s).toSubring fun x ↦ by
          rw [E_gal, _root_.normalClosure_def]
          exact (le_iSup (fun ρ : P.E s →ₐ[ℚ] ℂ ↦ ρ.fieldRange)
            ((P.phiAlgHom s τ).restrictScalars ℚ) : _) ⟨x, rfl⟩
        commutes' := fun x ↦ Subtype.ext (P.phi_algebraMap s τ x) }
    let φInt : 𝓞 (P.E s) →+* 𝓞 (P.E_gal s) := RingOfIntegers.mapRingHom φ.toRingHom
    have hφ_ker (x : 𝓞 (P.E s)) : φInt x ∈ 𝔓E.asIdeal ↔ x ∈ w.asIdeal := by
      rw [mem_placeOfEmb, mem_placeOfEmb]
      change ‖ιₚ ((φ x.1 : P.E_gal s) : ℂ)‖ < 1 ↔ ‖ιₚ (Φ τ x.1)‖ < 1
      rfl
    have h_frob_pow_E : ∀ k : ℕ, ∀ y : 𝓞 (P.E_gal s), (σE ^ k) • y - y ^ p ^ k ∈ 𝔓E.asIdeal := by
      intro k y
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : σE • ((σE ^ k) • y - y ^ p ^ k) ∈ 𝔓E.asIdeal := by
          have hst : σE • 𝔓E.asIdeal = 𝔓E.asIdeal := hσE_stab
          rw [← hst]
          exact Ideal.smul_mem_pointwise_smul _ _ _ ih
        have h2 : σE • (y ^ p ^ k) - (y ^ p ^ k) ^ p ∈ 𝔓E.asIdeal := hσE_cong (y ^ p ^ k)
        have hsum := Ideal.add_mem 𝔓E.asIdeal h1 h2
        rw [smul_sub, ← mul_smul, ← pow_succ', ← pow_mul, ← pow_succ] at hsum
        simpa [sub_add_sub_cancel] using hsum
    have h_pow_iff (x : 𝓞 (P.E s)) : π x ^ p ^ n = π x ↔ (σE ^ n) • φInt x - φInt x ∈ 𝔓E.asIdeal := by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← hφ_ker, map_sub,
        map_pow]
      have hcong := h_frob_pow_E n (φInt x)
      constructor <;> intro h
      · simpa [sub_add_sub_cancel] using Ideal.add_mem 𝔓E.asIdeal hcong h
      · simpa [sub_sub_sub_cancel_left] using Ideal.sub_mem 𝔓E.asIdeal h hcong
    constructor
    · intro hall
      -- First, `2 ∣ n` from `x = sqrtNegDInE`.
      have h2_dvd : 2 ∣ n := by
        have hsqd := (h_pow_iff (P.sqrtNegDInE s)).1 (hall (P.sqrtNegDInE s))
        have hpow_K : ∀ k : ℕ, ((σE ^ k) (φ (P.sqrtNegDInE s).val) : ℂ) =
            (-1 : ℂ) ^ k * (sqrtNegD P.d : ℂ) := by
          have hφ_sqd : φ (P.sqrtNegDInE s).val = ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ := by
            apply Subtype.ext
            change Φ τ (P.sqrtNegDInE s).val = (sqrtNegD P.d : ℂ)
            simp
          rw [hφ_sqd]
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', AlgEquiv.mul_apply]
            let xk : P.K := (-1 : P.K) ^ k * sqrtNegD P.d
            have hxk : (xk : ℂ) = (-1 : ℂ) ^ k * (sqrtNegD P.d : ℂ) := by simp [xk]
            have h1 : (σE ^ k) ⟨(sqrtNegD P.d : ℂ), hK_le (sqrtNegD P.d).2⟩ =
                ⟨(xk : ℂ), hK_le xk.2⟩ :=
              Subtype.ext (ih.trans hxk.symm)
            rw [h1, hσE_K xk, hxk, star_mul']
            have hs : star (sqrtNegD P.d : ℂ) = -(sqrtNegD P.d : ℂ) := by simp [QuadField.sqrtNegD_coe]
            rw [hs, pow_succ']
            rcases neg_one_pow_eq_or ℂ k with h | h <;> simp [h]
        by_contra hodd
        have hodd' : Odd n := Nat.not_even_iff_odd.1 (by rwa [even_iff_two_dvd])
        have hneg : (σE ^ n) • φInt (P.sqrtNegDInE s) = -φInt (P.sqrtNegDInE s) := by
          apply RingOfIntegers.ext
          apply Subtype.ext
          change ((σE ^ n) (φ (P.sqrtNegDInE s).val) : ℂ) = -(Φ τ (P.sqrtNegDInE s).val)
          rw [hpow_K n, hodd'.neg_one_pow]
          simp
        rw [hneg, sub_eq_add_neg, ← neg_add, Ideal.neg_mem_iff, ← two_mul] at hsqd
        rcases 𝔓E.isPrime.mem_or_mem hsqd with h2 | hs
        · exact ne_two_of_not_dvd_q₁ hq₁
            ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
              ((𝔓E.natCast_mem_iff_dvd (natCast_mem_placeOfEmb _)).1 h2))
        · have hd_mem : (P.d : 𝓞 (P.E_gal s)) ∈ 𝔓E.asIdeal := by
            have hsqE : P.sqrtNegDInE s ^ 2 = -(P.d : 𝓞 (P.E s)) := by
              rw [sqrtNegDInE, ← map_pow, sqrtNegDInt_sq, map_neg, map_natCast]
            have : (P.d : 𝓞 (P.E_gal s)) = -(φInt (P.sqrtNegDInE s) ^ 2) := by
              rw [← map_pow, hsqE, map_neg, map_natCast, neg_neg]
            rw [this, neg_mem_iff, sq]
            exact Ideal.mul_mem_right _ _ hs
          exact hd ((𝔓E.natCast_mem_iff_dvd (natCast_mem_placeOfEmb _)).1 hd_mem)
      refine ⟨?_, h2_dvd⟩
      -- Second, `(cF ^ n) τ = τ`! Since `2 ∣ n`, `σE ^ n` fixes `φ(E)` iff it lies in `Gal(E_gal / φ(E))`.
      -- Wait: `σE ^ n` acts trivially on `φ(𝓞 E) mod 𝔓E`, and `p` is unramified in `E_gal`!
      -- Use a primitive element `α ∈ 𝓞 (P.N s)` of `N / ℚ`? Even simpler: `φ(𝓞 N)` is a subring of
      -- `𝓞 (P.N_gal s)`, and `σE ^ n` restricts on `N_gal` to `frobN ^ n`!
      -- Show `frobN ^ n` fixes `φ(N)` pointwise!
      have hN_le : P.N_gal s ≤ P.E_gal s := P.E_gal_eq_K_sup_N_gal ▸ le_sup_right
      have h_frob_pow : ∀ k : ℕ, ∀ x : P.N_gal s,
          ((σE ^ k) ⟨x.1, hN_le x.2⟩ : ℂ) = ((P.frobN s p ^ k) x : ℂ) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
          have h1 : (σE ^ k) ⟨x.1, hN_le x.2⟩ =
              ⟨((P.frobN s p ^ k) x : ℂ), hN_le ((P.frobN s p ^ k) x).2⟩ :=
            Subtype.ext (ih x)
          rw [h1, hσE_N]
      -- In `E_gal`, `(σE ^ n) • y - y ∈ 𝔓E` for all `y ∈ φInt(𝓞 E)`.
      -- Let `K₁ := φ.fieldRange.restrictScalars ℚ ≤ P.E_gal s`; `p` is unramified in `K₁` (since `K₁ ≃ E`
      -- and `p ∤ q₁ d`), and `σE ^ n` acts trivially on `𝓞 K₁ / (𝔓E ∩ 𝓞 K₁)`!
      -- Actually: `σE ^ n` fixes `K₁` iff `K₁ ≤ fixedField ⟨σE ^ n⟩` iff the restriction of
      -- `stabilizerHom (σE ^ n)` to `𝓞 K₁ / 𝔭₁` is `1` — wait: `σE ^ n ∈ stabilizer 𝔓E` acts on
      -- `𝓞 K₁ / 𝔭₁` as `id`, so `σE ^ n` is in the kernel of `D(𝔓E) → Gal((𝓞 K₁ / 𝔭₁) / 𝔽_p)`?
      -- Wait: `K₁` might NOT be Galois over `ℚ`, so `σE ^ n` doesn't necessarily preserve `K₁`!
      -- Instead, check `e := [k_{𝔓E} : k_w]` directly via `f`!
      -- NO! We ALREADY have `f` = minimal `m > 0` with `π x ^ p ^ m = π x`, and we know for ANY `m`:
      -- `((cF ^ m) τ = τ ∧ Even m) → ∀ x, π x ^ p ^ m = π x`!
      -- Wait: for the converse (`∀ x, π x ^ p ^ n = π x → (cF ^ n) τ = τ`), take `g : Gal(E_gal / ℚ)`
      -- extending `φ`, and note `𝔓E` lies over `w' := 𝔓E.under (𝓞 K₁)`; `σE ^ n` acts trivially on
      -- `𝓞 K₁ / w'` DOES NOT alone force `σE ^ n` to fix `K₁` unless we count!
      -- COUNT! Let `D := stabilizer Gal(E_gal / ℚ) 𝔓E = ⟨σE⟩` (order `d_E = [k_{𝔓E} : 𝔽_p]`).
      -- Let `D_K₁ := stabilizer Gal(E_gal / K₁) 𝔓E = D ∩ Gal(E_gal / K₁)`!
      -- By `card_stabilizer_eq` (with `e = 1` since `p` is unramified in `E_gal`!):
      -- `|D| = [k_{𝔓E} : 𝔽_p]` and `|D_K₁| = [k_{𝔓E} : k_{w'}]`!
      -- Therefore `[D : D_K₁] = [k_{w'} : 𝔽_p] = [k_w : 𝔽_p] = f`!!
      -- Since `D = ⟨σE⟩` is cyclic, the UNIQUE subgroup of `D` of index `f` is `⟨σE ^ f⟩`!
      -- Therefore `D_K₁ = ⟨σE ^ f⟩`, i.e., `σE ^ k` fixes `K₁` iff `f ∣ k`!!
      -- Applying to `k = n` (since `f ∣ n` by `hf.2 hall`!): `σE ^ n ∈ D_K₁`, so `σE ^ n` FIXES `K₁ = φ(E)`!!
      let K₁ : IntermediateField ℚ ℂ := (φ.restrictScalars ℚ).fieldRange.map (P.E_gal s).val
      have hK₁_le : K₁ ≤ P.E_gal s := by
        rintro _ ⟨y, -, rfl⟩
        exact y.2
      let heK₁_hom : P.E s →ₐ[ℚ] K₁ :=
        ((P.E_gal s).val.comp (φ.restrictScalars ℚ)).codRestrict K₁.toSubalgebra fun y ↦
          ⟨φ y, ⟨y, rfl⟩, rfl⟩
      let heK₁ : P.E s ≃ₐ[ℚ] K₁ := AlgEquiv.ofBijective heK₁_hom ⟨heK₁_hom.injective, by
        rintro ⟨_, y, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, rfl⟩⟩
      have : FiniteDimensional ℚ K₁ := heK₁.toLinearEquiv.finiteDimensional
      have : NumberField K₁ := ⟨⟩
      let _ : Algebra K₁ (P.E_gal s) := (IntermediateField.inclusion hK₁_le).toAlgebra
      have : IsScalarTower ℚ K₁ (P.E_gal s) := IsScalarTower.of_algebraMap_eq' rfl
      have : FiniteDimensional K₁ (P.E_gal s) := FiniteDimensional.right ℚ K₁ (P.E_gal s)
      have : IsGalois K₁ (P.E_gal s) := IsGalois.tower_top_of_isGalois ℚ K₁ (P.E_gal s)
      let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
      have hpZ_prime : pZ.IsPrime :=
        (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)
      have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal (by simp [pZ, hp.out.ne_zero])
      have hpE : (p : 𝓞 (P.E_gal s)) ∈ 𝔓E.asIdeal := natCast_mem_placeOfEmb _
      have h𝔓E_over : 𝔓E.asIdeal.LiesOver pZ := by
        refine ⟨hpZ_max.eq_of_le (Ideal.IsPrime.under ℤ 𝔓E.asIdeal).ne_top ?_⟩
        rw [Ideal.span_singleton_le_iff_mem]
        exact (Ideal.mem_under ℤ 𝔓E.asIdeal).2 (by simpa using hpE)
      let 𝔭₁ : Ideal (𝓞 K₁) := 𝔓E.asIdeal.under (𝓞 K₁)
      have : 𝔭₁.IsPrime := Ideal.IsPrime.under _ 𝔓E.asIdeal
      have : 𝔓E.asIdeal.LiesOver 𝔭₁ := ⟨rfl⟩
      have : 𝔭₁.LiesOver pZ := Ideal.LiesOver.tower_bot 𝔓E.asIdeal 𝔭₁ pZ
      have h𝔭₁_ne : 𝔭₁ ≠ ⊥ := fun hb ↦ by
        have hm : (p : 𝓞 K₁) ∈ 𝔭₁ := (Ideal.mem_under (𝓞 K₁) 𝔓E.asIdeal).2 (by simpa using hpE)
        rw [hb, Ideal.mem_bot] at hm
        exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hm
      have hsep_Z : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 (P.E_gal s)) pZ := by
        have : Finite (ℤ ⧸ pZ) := Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
        exact ⟨fun Q _ _ ↦ inferInstance⟩
      have hsep_K₁ : Algebra.HasSeparableResidueFieldsAt (𝓞 K₁) (𝓞 (P.E_gal s)) 𝔭₁ := by
        have : Finite (𝓞 K₁ ⧸ 𝔭₁) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₁ h𝔭₁_ne
        exact ⟨fun Q _ _ ↦ inferInstance⟩
      -- Compute `|D|` and `|D_K₁|`: since `p` is unramified in `E_gal`, both ramification indices are `1`.
      have h_eE : 𝔓E.asIdeal.ramificationIdx ℤ = 1 := by
        have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(P.E_gal s / ℚ)) pZ 𝔓E.asIdeal
        rw [P.inertia_E_gal_eq_bot (P.not_dvd_n₀_mul_of_not_dvd hp_ndvd) hpE, Nat.card_unique,
          Ideal.ramificationIdxIn_eq_ramificationIdx pZ 𝔓E.asIdeal Gal(P.E_gal s / ℚ)] at hc
        exact hc.symm
      have h_eK₁ : 𝔓E.asIdeal.ramificationIdx (𝓞 K₁) = 1 := by
        have htw := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K₁) (T := 𝓞 (P.E_gal s)) 𝔭₁ 𝔓E.asIdeal
        rw [h_eE] at htw
        exact Nat.eq_one_of_mul_eq_one_left htw.symm
      have h_card_D : Nat.card (MulAction.stabilizer Gal(P.E_gal s / ℚ) 𝔓E.asIdeal) =
          𝔓E.asIdeal.inertiaDeg ℤ := by
        rw [Ideal.card_stabilizer_eq (G := Gal(P.E_gal s / ℚ)) pZ 𝔓E.asIdeal,
          Ideal.ramificationIdxIn_eq_ramificationIdx pZ 𝔓E.asIdeal Gal(P.E_gal s / ℚ),
          Ideal.inertiaDegIn_eq_inertiaDeg pZ 𝔓E.asIdeal Gal(P.E_gal s / ℚ), h_eE, one_mul]
      have h_card_DK₁ : Nat.card (MulAction.stabilizer Gal(P.E_gal s / K₁) 𝔓E.asIdeal) =
          𝔓E.asIdeal.inertiaDeg (𝓞 K₁) := by
        rw [Ideal.card_stabilizer_eq (G := Gal(P.E_gal s / K₁)) 𝔭₁ 𝔓E.asIdeal,
          Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭₁ 𝔓E.asIdeal Gal(P.E_gal s / K₁),
          Ideal.inertiaDegIn_eq_inertiaDeg 𝔭₁ 𝔓E.asIdeal Gal(P.E_gal s / K₁), h_eK₁, one_mul]
      have h_f_K₁ : 𝔭₁.inertiaDeg ℤ = f := by
        let w₁ : FinPlace K₁ := ⟨𝔭₁, inferInstance, h𝔭₁_ne⟩
        have hw₁_q : w₁.q = w.q := by
          let eO : 𝓞 (P.E s) ≃+* 𝓞 K₁ := RingOfIntegers.mapRingEquiv heK₁.toRingEquiv
          have h_im : w.asIdeal.map eO.toRingHom = 𝔭₁ := by
            ext y
            obtain ⟨x, rfl⟩ := eO.surjective y
            rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
            have hEq : algebraMap (𝓞 K₁) (𝓞 (P.E_gal s)) (eO x) = φInt x :=
              RingOfIntegers.ext (Subtype.ext rfl)
            rw [Ideal.mem_under, hEq, hφ_ker]
            exact ⟨fun ⟨x', hx', hxx'⟩ ↦ eO.injective hxx' ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
          have hqe : (𝓞 (P.E s) ⧸ w.asIdeal) ≃+* (𝓞 K₁ ⧸ 𝔭₁) :=
            Ideal.quotientEquiv w.asIdeal 𝔭₁ eO h_im.symm
          rw [FinPlace.q, FinPlace.q, Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
          exact (Nat.card_congr hqe.toEquiv).symm
        have hq₁_pow : w₁.q = p ^ 𝔭₁.inertiaDeg ℤ := (Ideal.pow_inertiaDeg p 𝔭₁).symm
        rw [hw₁_q, hq] at hq₁_pow
        exact (Nat.pow_right_injective hp.out.one_lt hq₁_pow).symm
      have h_tower_f : 𝔓E.asIdeal.inertiaDeg ℤ = f * 𝔓E.asIdeal.inertiaDeg (𝓞 K₁) := by
        rw [← h_f_K₁]
        exact Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K₁) (T := 𝓞 (P.E_gal s)) 𝔭₁ 𝔓E.asIdeal
      -- Order of `σE` is `|D| = f * |D_K₁|`, and `D_K₁ ↪ D` has image inside `⟨σE⟩`, hence
      -- every element of `D_K₁` is a power of `σE`, and the subgroup `D_K₁` has order `|D| / f`,
      -- which in a cyclic group of order `f * d` equals `⟨σE ^ f⟩`!
      have h_ord_σE : orderOf σE = 𝔓E.asIdeal.inertiaDeg ℤ := by
        have hcard_zpowers : Nat.card (Subgroup.zpowers σE) = orderOf σE := Nat.card_zpowers σE
        have h_eq_sub : Subgroup.zpowers σE = MulAction.stabilizer Gal(P.E_gal s / ℚ) 𝔓E.asIdeal := by
          apply le_antisymm
          · rw [Subgroup.zpowers_le]
            exact hσE_stab
          · intro τ hτ
            obtain ⟨k, rfl⟩ := hσE_gen τ hτ
            exact ⟨k, by simp⟩
        rw [← hcard_zpowers, h_eq_sub, h_card_D]
      -- The image of `D_K₁` inside `D` is a subgroup of `zpowers σE` of card `d₁ := inertiaDeg (𝓞 K₁)`.
      -- Since `σE` has order `f * d₁`, `⟨σE ^ f⟩` has order `d₁`, and every element of `D_K₁` has
      -- `x ^ d₁ = 1`, wait: `D_K₁` is contained in `{x ∈ ⟨σE⟩ : x ^ d₁ = 1} = ⟨σE ^ f⟩`, and they
      -- have the SAME finite cardinality `d₁`, so `σE ^ f ∈ D_K₁`!
      set d₁ : ℕ := 𝔓E.asIdeal.inertiaDeg (𝓞 K₁)
      have hd₁_pos : 0 < d₁ := Ideal.inertiaDeg_pos _ _
      have hf_pos : 0 < f := by
        by_contra h0
        have hf0 : f = 0 := by omega
        rw [hf0, pow_zero] at hq
        exact w.one_lt_q.ne hq.symm
      let toD : MulAction.stabilizer Gal(P.E_gal s / K₁) 𝔓E.asIdeal →*
          MulAction.stabilizer Gal(P.E_gal s / ℚ) 𝔓E.asIdeal :=
        { toFun := fun ⟨g, hg⟩ ↦ ⟨g.restrictScalars ℚ, hg⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have htoD_inj : Function.Injective toD := by
        rintro ⟨g₁, _⟩ ⟨g₂, _⟩ h
        apply Subtype.ext
        apply AlgEquiv.ext
        intro y
        exact AlgEquiv.congr_fun (congrArg Subtype.val h) y
      let H₁ : Subgroup (MulAction.stabilizer Gal(P.E_gal s / ℚ) 𝔓E.asIdeal) := toD.range
      let σD : MulAction.stabilizer Gal(P.E_gal s / ℚ) 𝔓E.asIdeal := ⟨σE, hσE_stab⟩
      have hH₁_le : H₁ ≤ Subgroup.zpowers (σD ^ f) := by
        rintro x ⟨y, rfl⟩
        obtain ⟨k, hk⟩ := hσE_gen (toD y).1 (toD y).2
        have hy_pow : y ^ d₁ = 1 := by
          let _ := Fintype.ofFinite (MulAction.stabilizer Gal(P.E_gal s / K₁) 𝔓E.asIdeal)
          rw [← h_card_DK₁, Nat.card_eq_fintype_card]
          exact pow_card_eq_one
        have hx_pow : σE ^ (k * d₁) = 1 := by
          have := congrArg (fun z ↦ (toD z).1) hy_pow
          rw [map_pow, map_one, Subtype.coe_mk] at this
          have h1 : (toD y).1 ^ d₁ = 1 := by simpa using this
          rwa [hk, ← pow_mul] at h1
        have h_dvd : f * d₁ ∣ k * d₁ := by
          rw [← h_tower_f, ← h_ord_σE]
          exact orderOf_dvd_of_pow_eq_one hx_pow
        have hf_dvd_k : f ∣ k := Nat.dvd_of_mul_dvd_mul_right hd₁_pos h_dvd
        obtain ⟨j, rfl⟩ := hf_dvd_k
        refine ⟨j, Subtype.ext ?_⟩
        change (σE ^ f) ^ (j : ℤ) = (toD y).1
        rw [zpow_natCast, ← pow_mul, ← hk]
      have hcard_H₁ : Nat.card H₁ = d₁ := by
        rw [← h_card_DK₁]
        exact (Nat.card_congr (Equiv.ofInjective toD htoD_inj)).symm
      have hcard_zpow : Nat.card (Subgroup.zpowers (σD ^ f)) = d₁ := by
        rw [Nat.card_zpowers]
        have hord_D : orderOf σD = f * d₁ := by
          rw [← h_tower_f, ← h_ord_σE]
          exact (orderOf_injective (Subgroup.subtype _) Subtype.val_injective σD).symm
        rw [orderOf_pow' σD hf_pos.ne', hord_D, Nat.gcd_eq_right (dvd_mul_right f d₁),
          Nat.mul_div_cancel_left d₁ hf_pos]
      have hH₁_eq : H₁ = Subgroup.zpowers (σD ^ f) := by
        refine le_antisymm hH₁_le fun x hx ↦ ?_
        have hbij : Function.Bijective (Subgroup.inclusion hH₁_le) :=
          (Subgroup.inclusion_injective hH₁_le).bijective_of_nat_card_le
            (by rw [hcard_H₁, hcard_zpow])
        obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
        have hy' : (y : MulAction.stabilizer Gal(P.E_gal s / ℚ) 𝔓E.asIdeal) = x := congrArg Subtype.val hy
        exact hy' ▸ y.2
      have hf_dvd_n : f ∣ n := (hf n).2 hall
      obtain ⟨j, rfl⟩ := hf_dvd_n
      have hσ_mem : σD ^ (f * j) ∈ H₁ := by
        rw [hH₁_eq, pow_mul]
        exact ⟨j, by simp⟩
      obtain ⟨⟨gK₁, _⟩, hgK₁⟩ := hσ_mem
      have hσ_eq_gK₁ : σE ^ (f * j) = gK₁.restrictScalars ℚ := (congrArg Subtype.val hgK₁).symm
      -- Therefore `σE ^ (f * j)` fixes `φ(N)` pointwise!
      apply (P.equivNAlgHom s).injective
      apply AlgHom.ext
      intro x
      rw [cF, ← map_pow]
      change P.resN s (P.actGalN s ((P.conjN_gal s * P.frobN s p) ^ (f * j)) τ) x = P.resN s τ x
      have heven_conj : (P.conjN_gal s * P.frobN s p) ^ (f * j) = P.frobN s p ^ (f * j) := by
        rw [Commute.mul_pow (P.conjN_gal_comm _) (f * j)]
        obtain ⟨k, hk⟩ := h2_dvd
        rw [hk, pow_mul, P.conjN_gal_sq, one_pow, one_mul]
      rw [heven_conj, P.resN_actGalN, ← h_frob_pow (f * j), hσ_eq_gK₁]
      have hx_in_K₁ : (liftNToN_gal (P.resN s τ) x : ℂ) ∈ K₁ :=
        ⟨φ (algebraMap (P.N s) (P.E s) x), ⟨algebraMap (P.N s) (P.E s) x, rfl⟩, rfl⟩
      have hfix := gK₁.commutes ⟨(liftNToN_gal (P.resN s τ) x : ℂ), hx_in_K₁⟩
      exact congrArg Subtype.val hfix
    · rintro ⟨hper, h2_dvd⟩ x
      rw [h_pow_iff x]
      -- Show `(σE ^ n) (φ x) = φ x`, so `(σE ^ n) • φInt x - φInt x = 0 ∈ 𝔓E`!
      have hfix_E : (σE ^ n) • φInt x = φInt x := by
        apply RingOfIntegers.ext
        suffices h_eq : ∀ y : P.E s, (σE ^ n) (φ y) = φ y from h_eq x.1
        intro y
        let S : IntermediateField ℚ ℂ :=
          { carrier := {z : ℂ | ∃ hz : z ∈ P.E_field s, (σE ^ n) (φ ⟨z, hz⟩) = φ ⟨z, hz⟩}
            mul_mem' := by
              rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
              exact ⟨mul_mem ha hb, by
                change (σE ^ n) (φ (⟨a, ha⟩ * ⟨b, hb⟩)) = φ (⟨a, ha⟩ * ⟨b, hb⟩)
                rw [map_mul, map_mul, hga, hgb]⟩
            one_mem' := ⟨one_mem _, by change (σE ^ n) (φ 1) = φ 1; simp⟩
            add_mem' := by
              rintro a b ⟨ha, hga⟩ ⟨hb, hgb⟩
              exact ⟨add_mem ha hb, by
                change (σE ^ n) (φ (⟨a, ha⟩ + ⟨b, hb⟩)) = φ (⟨a, ha⟩ + ⟨b, hb⟩)
                rw [map_add, map_add, hga, hgb]⟩
            zero_mem' := ⟨zero_mem _, by change (σE ^ n) (φ 0) = φ 0; simp⟩
            inv_mem' := by
              rintro a ⟨ha, hga⟩
              exact ⟨inv_mem ha, by
                change (σE ^ n) (φ (⟨a, ha⟩⁻¹)) = φ (⟨a, ha⟩⁻¹)
                rw [map_inv₀, map_inv₀, hga]⟩
            algebraMap_mem' := fun q ↦ ⟨IntermediateField.algebraMap_mem _ q, by
              change (σE ^ n) (φ (algebraMap ℚ (P.E s) q)) = φ (algebraMap ℚ (P.E s) q)
              simp⟩ }
        have hK_E : P.K ≤ P.E_field s := le_sup_left
        have hN_E : P.N_field s ≤ P.E_field s := le_sup_right
        have hN_le : P.N_gal s ≤ P.E_gal s := P.E_gal_eq_K_sup_N_gal ▸ le_sup_right
        have hK_S : P.K ≤ S := fun a ha ↦ by
          refine ⟨hK_E ha, ?_⟩
          have hφa : φ ⟨a, hK_E ha⟩ = ⟨a, hK_le ha⟩ := by
            apply Subtype.ext
            exact P.phi_algebraMap s τ ⟨a, ha⟩
          rw [hφa]
          obtain ⟨k, hk⟩ := h2_dvd
          rw [hk]
          have h2 : ∀ z : P.K, (σE ^ 2) ⟨z.1, hK_le z.2⟩ = ⟨z.1, hK_le z.2⟩ := fun z ↦ by
            rw [sq, AlgEquiv.mul_apply]
            have h1 : σE ⟨z.1, hK_le z.2⟩ = ⟨(star z : P.K).1, hK_le (star z).2⟩ := by
              apply Subtype.ext
              exact (hσE_K z).trans (map_star_complex P.K.val.toRingHom z).symm
            rw [h1]
            apply Subtype.ext
            rw [hσE_K (star z), show ((star z : P.K) : ℂ) = star (z : ℂ) from
              map_star_complex P.K.val.toRingHom z, star_star]
          clear hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.mul_succ, pow_add, AlgEquiv.mul_apply, h2 ⟨a, ha⟩, ih]
        have hN_S : P.N_field s ≤ S := fun a ha ↦ by
          refine ⟨hN_E ha, ?_⟩
          apply Subtype.ext
          have h_frob_pow : ∀ k : ℕ, ∀ z : P.N_gal s,
              ((σE ^ k) ⟨z.1, hN_le z.2⟩ : ℂ) = ((P.frobN s p ^ k) z : ℂ) := by
            intro k
            induction k with
            | zero => intro z; rfl
            | succ k ih =>
              intro z
              rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply]
              have h1 : (σE ^ k) ⟨z.1, hN_le z.2⟩ =
                  ⟨((P.frobN s p ^ k) z : ℂ), hN_le ((P.frobN s p ^ k) z).2⟩ :=
                Subtype.ext (ih z)
              rw [h1, hσE_N]
          let zN : P.N_gal s := liftNToN_gal (P.resN s τ) ⟨a, ha⟩
          have hφa : φ ⟨a, hN_E ha⟩ = ⟨zN.1, hN_le zN.2⟩ := Subtype.ext rfl
          rw [hφa, h_frob_pow n zN]
          have hper_res := congrArg (fun v ↦ P.resN s v ⟨a, ha⟩) hper
          have heven_conj : (P.conjN_gal s * P.frobN s p) ^ n = P.frobN s p ^ n := by
            rw [Commute.mul_pow (P.conjN_gal_comm _) n]
            obtain ⟨k, hk⟩ := h2_dvd
            rw [hk, pow_mul, P.conjN_gal_sq, one_pow, one_mul]
          change ((P.frobN s p ^ n) zN : ℂ) = P.resN s τ ⟨a, ha⟩
          rw [← hper_res, cF, ← map_pow]
          change ((P.frobN s p ^ n) zN : ℂ) =
            P.resN s (P.actGalN s ((P.conjN_gal s * P.frobN s p) ^ n) τ) ⟨a, ha⟩
          rw [heven_conj, P.resN_actGalN]
        exact (sup_le hK_S hN_S y.2).2
      rw [hfix_E, sub_self]
      exact Ideal.zero_mem _
  have hord : (Function.minimalPeriod (P.cF s p) τ).lcm 2 = f :=
    Nat.dvd_right_iff_eq.1 fun n ↦ by rw [hf n, hiff n]
  rw [hq, hord]

/-! ### Explicit-embedding (`OfEmb`) Frobenius and partner permutations for `avgOver` -/

lemma M''_le_N_gal (P : Parameters) (s : ℕ) : P.M'' ≤ P.N_gal s :=
  (P.M''_le_N s).trans (IntermediateField.le_normalClosure (P.N_field s))

lemma placeOfEmb_complexToCp_eq_restrictTo {k : IntermediateField ℚ ℂ} [NumberField k]
    {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) :
    placeOfEmb ((complexToCp ι).comp k.val.toRingHom) =
      placeOfEmb (restrictTo k ι).toRingHom := by
  ext x
  simp [mem_placeOfEmb, restrictTo_apply]

/-- The arithmetic Frobenius on `P.N_gal s` determined by an explicit embedding
`j : P.N_gal s →ₐ[ℚ] PadicAlgCl p` (defined to be `1` if `p ∣ P.q₁ s`). -/
def frobNOfEmb (P : Parameters) (s p : ℕ) [Fact p.Prime]
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) : Gal(P.N_gal s / ℚ) := by
  classical
  exact if hp_ndvd : ¬p ∣ P.q₁ s then
    (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb j.toRingHom)
      (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb j.toRingHom))).choose
  else 1

lemma frobNOfEmb_mem_stabilizer (hp_ndvd : ¬p ∣ P.q₁ s)
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) :
    P.frobNOfEmb s p j ∈ MulAction.stabilizer Gal(P.N_gal s / ℚ)
      (placeOfEmb j.toRingHom).asIdeal := by
  classical
  simp only [frobNOfEmb, dite_eq_left hp_ndvd]
  exact (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb j.toRingHom)
    (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb j.toRingHom))).choose_spec.1.1

lemma frobNOfEmb_sub_pow_mem (hp_ndvd : ¬p ∣ P.q₁ s)
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) (x : 𝓞 (P.N_gal s)) :
    P.frobNOfEmb s p j • x - x ^ p ∈ (placeOfEmb j.toRingHom).asIdeal := by
  classical
  simp only [frobNOfEmb, dite_eq_left hp_ndvd]
  exact (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb j.toRingHom)
    (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb j.toRingHom))).choose_spec.1.2.1 x

lemma frobNOfEmb_gen_stabilizer (hp_ndvd : ¬p ∣ P.q₁ s)
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) {τ : Gal(P.N_gal s / ℚ)}
    (hτ : τ ∈ MulAction.stabilizer Gal(P.N_gal s / ℚ) (placeOfEmb j.toRingHom).asIdeal) :
    ∃ n : ℕ, τ = P.frobNOfEmb s p j ^ n := by
  classical
  simp only [frobNOfEmb, dite_eq_left hp_ndvd]
  exact (exists_unique_frob_of_inertia_eq_bot (natCast_mem_placeOfEmb j.toRingHom)
    (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb j.toRingHom))).choose_spec.1.2.2 τ hτ

lemma frobN_eq_frobNOfEmb (ι : ℂ ≃+* PadicAlgCl p) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    P.frobN s p = P.frobNOfEmb s p (restrictTo (P.N_gal s) ι) := by
  classical
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  by_cases hp_ndvd : ¬p ∣ P.q₁ s
  · have hpl : placeOfEmb (ιₚ.comp (P.N_gal s).val.toRingHom) =
        placeOfEmb (restrictTo (P.N_gal s) ι).toRingHom :=
      placeOfEmb_complexToCp_eq_restrictTo ι
    have hspec := (exists_unique_frob_of_inertia_eq_bot
      (natCast_mem_placeOfEmb (restrictTo (P.N_gal s) ι).toRingHom)
      (P.inertia_N_gal_eq_bot hp_ndvd
        (natCast_mem_placeOfEmb (restrictTo (P.N_gal s) ι).toRingHom))).choose_spec.2
    rw [frobNOfEmb, dite_eq_left hp_ndvd]
    exact hspec (P.frobN s p) (hpl ▸ P.frobN_mem_stabilizer hp_ndvd)
      (fun x ↦ hpl ▸ P.frobN_sub_pow_mem hp_ndvd x)
  · simp [frobN, frobNOfEmb, hp_ndvd]

/-- The explicit-embedding Frobenius permutation `F_j` on `Hom(M'', ℂ)`. -/
def F_M_ofEmb (P : Parameters) (s p : ℕ) [Fact p.Prime]
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) : Equiv.Perm (P.M'' →ₐ[ℚ] ℂ) :=
  P.actGalM'' s (P.frobNOfEmb s p j)

/-- The explicit-embedding permutation `c ∘ F_j` on `Hom(M'', ℂ)`. -/
def cFM_ofEmb (P : Parameters) (s p : ℕ) [Fact p.Prime]
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) : Equiv.Perm (P.M'' →ₐ[ℚ] ℂ) :=
  P.actGalM'' s (P.conjN_gal s * P.frobNOfEmb s p j)

/-- The explicit-embedding permutation `c ∘ F_j` on `P.Φ s`. -/
def cF_ofEmb (P : Parameters) (s p : ℕ) [Fact p.Prime]
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) : Equiv.Perm (P.Φ s) :=
  P.actGalN s (P.conjN_gal s * P.frobNOfEmb s p j)

/-- The explicit-embedding partner permutation `τ ↦ c ∘ F_j ^ e (τ)` on `P.Φ s`. -/
def partnerOfEmb (P : Parameters) (s p e : ℕ) [Fact p.Prime]
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) : Equiv.Perm (P.Φ s) :=
  P.actGalN s (P.conjN_gal s * P.frobNOfEmb s p j ^ e)

lemma F_M_eq_F_M_ofEmb (ι : ℂ ≃+* PadicAlgCl p) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    P.F_M s p = P.F_M_ofEmb s p (restrictTo (P.N_gal s) ι) := by
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  simp only [F_M, F_M_ofEmb, P.frobN_eq_frobNOfEmb ι]

lemma cFM_eq_cFM_ofEmb (ι : ℂ ≃+* PadicAlgCl p) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    P.cFM s p = P.cFM_ofEmb s p (restrictTo (P.N_gal s) ι) := by
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  simp only [cFM, cFM_ofEmb, P.frobN_eq_frobNOfEmb ι]

lemma cF_eq_cF_ofEmb (ι : ℂ ≃+* PadicAlgCl p) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    P.cF s p = P.cF_ofEmb s p (restrictTo (P.N_gal s) ι) := by
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  simp only [cF, cF_ofEmb, P.frobN_eq_frobNOfEmb ι]

lemma partner_eq_partnerOfEmb (e : ℕ) (ι : ℂ ≃+* PadicAlgCl p) :
    let _ : PadicPlace p := ⟨complexToCp ι⟩
    P.partner s p e = P.partnerOfEmb s p e (restrictTo (P.N_gal s) ι) := by
  let _ : PadicPlace p := ⟨complexToCp ι⟩
  simp only [partner, partnerOfEmb, P.frobN_eq_frobNOfEmb ι]

lemma resM''_partnerOfEmb (e : ℕ) (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) (τ : P.Φ s) :
    P.resM'' s (P.partnerOfEmb s p e j τ) =
      P.conjM'' ((P.F_M_ofEmb s p j ^ e) (P.resM'' s τ)) := by
  rw [partnerOfEmb, P.resM''_actGalN, map_mul, map_pow, Equiv.Perm.mul_apply,
    P.actGalM''_conjN_gal]
  rfl

lemma frob_pow_fixes_subfield_iff_inertiaDeg_dvd
    {K₁ L : Type*} [Field K₁] [NumberField K₁] [Field L] [NumberField L] [IsGalois ℚ L]
    [Algebra K₁ L] [IsScalarTower ℚ K₁ L]
    {𝔓 : Ideal (𝓞 L)} [𝔓.IsPrime] (hp𝔓 : (p : 𝓞 L) ∈ 𝔓)
    (hinert : 𝔓.inertia Gal(L / ℚ) = ⊥)
    {σ : Gal(L / ℚ)} (hσ_stab : σ ∈ MulAction.stabilizer Gal(L / ℚ) 𝔓)
    (hσ_gen : ∀ τ ∈ MulAction.stabilizer Gal(L / ℚ) 𝔓, ∃ n : ℕ, τ = σ ^ n) (e : ℕ) :
    (∀ x : K₁, (σ ^ e) (algebraMap K₁ L x) = algebraMap K₁ L x) ↔
      (𝔓.under (𝓞 K₁)).inertiaDeg ℤ ∣ e := by
  have : FiniteDimensional K₁ L := FiniteDimensional.right ℚ K₁ L
  have : IsGalois K₁ L := IsGalois.tower_top_of_isGalois ℚ K₁ L
  have : Module.Finite (𝓞 K₁) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ (𝓞 K₁) (𝓞 L)
  have : Module.IsTorsionFree (𝓞 K₁) (𝓞 L) :=
    moduleIsTorsionFree_of_inj algebraMap_ringOfIntegers_injective
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_prime : pZ.IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp.out.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp.out)
  have hpZ_max : pZ.IsMaximal := hpZ_prime.isMaximal (by simp [pZ, hp.out.ne_zero])
  have h𝔓_over : 𝔓.LiesOver pZ := by
    refine ⟨hpZ_max.eq_of_le (Ideal.IsPrime.under ℤ 𝔓).ne_top ?_⟩
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Ideal.mem_under ℤ 𝔓).2 (by simpa using hp𝔓)
  let 𝔭₁ : Ideal (𝓞 K₁) := 𝔓.under (𝓞 K₁)
  have : 𝔭₁.IsPrime := Ideal.IsPrime.under _ 𝔓
  have : 𝔓.LiesOver 𝔭₁ := ⟨rfl⟩
  have : 𝔭₁.LiesOver pZ := Ideal.LiesOver.tower_bot 𝔓 𝔭₁ pZ
  have h𝔭₁_ne : 𝔭₁ ≠ ⊥ := fun hb ↦ by
    have hm : (p : 𝓞 K₁) ∈ 𝔭₁ := (Ideal.mem_under (𝓞 K₁) 𝔓).2 (by simpa using hp𝔓)
    rw [hb, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hm
  have : Algebra.HasSeparableResidueFieldsAt ℤ (𝓞 L) pZ := by
    have : Finite (ℤ ⧸ pZ) :=
      Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
    exact ⟨fun Q _ _ ↦ inferInstance⟩
  have : Algebra.HasSeparableResidueFieldsAt (𝓞 K₁) (𝓞 L) 𝔭₁ := by
    have : Finite (𝓞 K₁ ⧸ 𝔭₁) := Ideal.finiteQuotientOfFreeOfNeBot 𝔭₁ h𝔭₁_ne
    exact ⟨fun Q _ _ ↦ inferInstance⟩
  have h_eL : 𝔓.ramificationIdx ℤ = 1 := by
    have hc := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L / ℚ)) pZ 𝔓
    rw [hinert, Nat.card_unique, Ideal.ramificationIdxIn_eq_ramificationIdx pZ 𝔓 Gal(L / ℚ)] at hc
    exact hc.symm
  have h_eK₁ : 𝔓.ramificationIdx (𝓞 K₁) = 1 := by
    have htw := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K₁) (T := 𝓞 L) 𝔭₁ 𝔓
    rw [h_eL] at htw
    exact Nat.eq_one_of_mul_eq_one_left htw.symm
  have h_card_D : Nat.card (MulAction.stabilizer Gal(L / ℚ) 𝔓) = 𝔓.inertiaDeg ℤ := by
    rw [Ideal.card_stabilizer_eq (G := Gal(L / ℚ)) pZ 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx pZ 𝔓 Gal(L / ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg pZ 𝔓 Gal(L / ℚ), h_eL, one_mul]
  have h_card_DK₁ : Nat.card (MulAction.stabilizer Gal(L / K₁) 𝔓) = 𝔓.inertiaDeg (𝓞 K₁) := by
    rw [Ideal.card_stabilizer_eq (G := Gal(L / K₁)) 𝔭₁ 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭₁ 𝔓 Gal(L / K₁),
      Ideal.inertiaDegIn_eq_inertiaDeg 𝔭₁ 𝔓 Gal(L / K₁), h_eK₁, one_mul]
  set f₁ : ℕ := 𝔭₁.inertiaDeg ℤ
  set d₁ : ℕ := 𝔓.inertiaDeg (𝓞 K₁)
  have hf₁_pos : 0 < f₁ := Ideal.inertiaDeg_pos _ _
  have hd₁_pos : 0 < d₁ := Ideal.inertiaDeg_pos _ _
  have h_tower_f : 𝔓.inertiaDeg ℤ = f₁ * d₁ :=
    Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K₁) (T := 𝓞 L) 𝔭₁ 𝔓
  have h_ord_σ : orderOf σ = f₁ * d₁ := by
    have hcard_zpowers : Nat.card (Subgroup.zpowers σ) = orderOf σ := Nat.card_zpowers σ
    have h_eq_sub : Subgroup.zpowers σ = MulAction.stabilizer Gal(L / ℚ) 𝔓 := by
      apply le_antisymm
      · rw [Subgroup.zpowers_le]; exact hσ_stab
      · intro τ hτ
        obtain ⟨k, rfl⟩ := hσ_gen τ hτ
        exact ⟨k, by simp⟩
    rw [← hcard_zpowers, h_eq_sub, h_card_D, h_tower_f]
  let toD : MulAction.stabilizer Gal(L / K₁) 𝔓 →* MulAction.stabilizer Gal(L / ℚ) 𝔓 :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g.restrictScalars ℚ, hg⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have htoD_inj : Function.Injective toD := by
    rintro ⟨g₁, _⟩ ⟨g₂, _⟩ h
    apply Subtype.ext; ext y
    exact AlgEquiv.congr_fun (congrArg Subtype.val h) y
  let H₁ : Subgroup (MulAction.stabilizer Gal(L / ℚ) 𝔓) := toD.range
  let σD : MulAction.stabilizer Gal(L / ℚ) 𝔓 := ⟨σ, hσ_stab⟩
  have hord_D : orderOf σD = f₁ * d₁ := by
    rw [← h_ord_σ]
    exact (orderOf_injective (Subgroup.subtype _) Subtype.val_injective σD).symm
  have hH₁_le : H₁ ≤ Subgroup.zpowers (σD ^ f₁) := by
    rintro x ⟨y, rfl⟩
    obtain ⟨k, hk⟩ := hσ_gen (toD y).1 (toD y).2
    have hy_pow : y ^ d₁ = 1 := by
      let _ := Fintype.ofFinite (MulAction.stabilizer Gal(L / K₁) 𝔓)
      rw [← h_card_DK₁, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hx_pow : σ ^ (k * d₁) = 1 := by
      have h1 : (toD y).1 ^ d₁ = 1 := by
        have := congrArg (fun z ↦ (toD z).1) hy_pow
        simpa using this
      rwa [hk, ← pow_mul] at h1
    have hf₁_dvd_k : f₁ ∣ k :=
      Nat.dvd_of_mul_dvd_mul_right hd₁_pos (h_ord_σ ▸ orderOf_dvd_of_pow_eq_one hx_pow)
    obtain ⟨j, rfl⟩ := hf₁_dvd_k
    exact ⟨j, Subtype.ext (by simpa [σD, pow_mul] using hk.symm)⟩
  have hH₁_eq : H₁ = Subgroup.zpowers (σD ^ f₁) := by
    have hcard_H₁ : Nat.card H₁ = d₁ := by
      rw [← h_card_DK₁]
      exact (Nat.card_congr (Equiv.ofInjective toD htoD_inj)).symm
    have hcard_zpow : Nat.card (Subgroup.zpowers (σD ^ f₁)) = d₁ := by
      rw [Nat.card_zpowers, orderOf_pow' σD hf₁_pos.ne', hord_D,
        Nat.gcd_eq_right (dvd_mul_right f₁ d₁), Nat.mul_div_cancel_left d₁ hf₁_pos]
    refine le_antisymm hH₁_le fun x hx ↦ ?_
    have hbij : Function.Bijective (Subgroup.inclusion hH₁_le) :=
      (Subgroup.inclusion_injective hH₁_le).bijective_of_nat_card_le
        (by rw [hcard_H₁, hcard_zpow])
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
    have hy' : (y : MulAction.stabilizer Gal(L / ℚ) 𝔓) = x := congrArg Subtype.val hy
    exact hy' ▸ y.2
  constructor
  · intro hfix
    let gK₁ : Gal(L / K₁) := { (σ ^ e).toRingEquiv with commutes' := hfix }
    have hgK₁_stab : gK₁ ∈ MulAction.stabilizer Gal(L / K₁) 𝔓 := by
      have : σ ^ e ∈ MulAction.stabilizer Gal(L / ℚ) 𝔓 := pow_mem hσ_stab e
      exact this
    have hmem : σD ^ e ∈ H₁ := ⟨⟨gK₁, hgK₁_stab⟩, Subtype.ext rfl⟩
    rw [hH₁_eq] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hpow_z : σD ^ ((f₁ : ℤ) * k) = σD ^ (e : ℤ) := by
      simpa [zpow_mul, zpow_natCast] using hk
    have hmod : (e : ℤ) ≡ (f₁ : ℤ) * k [ZMOD (orderOf σD : ℤ)] :=
      zpow_eq_zpow_iff_modEq.1 hpow_z.symm
    have hzdvd : (f₁ : ℤ) ∣ (e : ℤ) := by
      obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 hmod
      have : (e : ℤ) = (f₁ : ℤ) * (k - d₁ * m) := by
        rw [hord_D, Nat.cast_mul] at hm
        linarith
      exact ⟨k - d₁ * m, this⟩
    exact Int.natCast_dvd_natCast.1 hzdvd
  · rintro ⟨j, rfl⟩ x
    have hmem : σD ^ (f₁ * j) ∈ H₁ := by
      rw [hH₁_eq, pow_mul]
      exact ⟨j, by simp⟩
    obtain ⟨⟨gK₁, _⟩, hgK₁⟩ := hmem
    have hσ_eq : σ ^ (f₁ * j) = gK₁.restrictScalars ℚ := (congrArg Subtype.val hgK₁).symm
    rw [hσ_eq]
    exact gK₁.commutes x

/-- For `p ∤ q₁` and `j : N_gal →ₐ[ℚ] ℚ̄_p`, the `e`-th power of `F_M_ofEmb s p j` fixes the
tautological embedding `P.ν₀''` iff the inertia degree of the prime of `M''` induced by `j`
divides `e`. -/
lemma F_M_ofEmb_pow_fix_iff_inertiaDeg_dvd (hp_ndvd : ¬p ∣ P.q₁ s)
    (j : P.N_gal s →ₐ[ℚ] PadicAlgCl p) (e : ℕ) :
    (P.F_M_ofEmb s p j ^ e) P.ν₀'' = P.ν₀'' ↔
      (placeOfEmb (j.comp (IntermediateField.inclusion (P.M''_le_N_gal s))).toRingHom).asIdeal.inertiaDeg ℤ ∣ e := by
  let _ : Algebra P.M'' (P.N_gal s) := (IntermediateField.inclusion (P.M''_le_N_gal s)).toAlgebra
  have : IsScalarTower ℚ P.M'' (P.N_gal s) := IsScalarTower.of_algebraMap_eq' rfl
  have hunder : (placeOfEmb (j.comp (IntermediateField.inclusion (P.M''_le_N_gal s))).toRingHom).asIdeal =
      (placeOfEmb j.toRingHom).asIdeal.under (𝓞 P.M'') := by
    ext x
    rw [Ideal.mem_under]
    simp only [mem_placeOfEmb, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]
    rfl
  rw [hunder, ← frob_pow_fixes_subfield_iff_inertiaDeg_dvd (K₁ := P.M'') (L := P.N_gal s)
    (natCast_mem_placeOfEmb j.toRingHom)
    (P.inertia_N_gal_eq_bot hp_ndvd (natCast_mem_placeOfEmb j.toRingHom))
    (P.frobNOfEmb_mem_stabilizer hp_ndvd j)
    (fun _ hτ ↦ P.frobNOfEmb_gen_stabilizer hp_ndvd j hτ) e]
  rw [F_M_ofEmb, ← map_pow]
  constructor
  · intro h x
    have hx := AlgHom.congr_fun h x
    have hlift : liftM''ToN_gal (s := s) P.ν₀'' x = algebraMap P.M'' (P.N_gal s) x := Subtype.ext rfl
    apply Subtype.ext
    change (((P.frobNOfEmb s p j ^ e) (algebraMap P.M'' (P.N_gal s) x) : P.N_gal s) : ℂ) = (x : ℂ)
    rw [← hlift]
    exact hx
  · intro h
    apply AlgHom.ext
    intro x
    have hlift : liftM''ToN_gal (s := s) P.ν₀'' x = algebraMap P.M'' (P.N_gal s) x := Subtype.ext rfl
    change (((P.frobNOfEmb s p j ^ e) (liftM''ToN_gal (s := s) P.ν₀'' x) : P.N_gal s) : ℂ) = (x : ℂ)
    rw [hlift]
    exact congrArg Subtype.val (h x)

end Decomposition

end New.General.Parameters

end