module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import New.Derivatives.Field.TowerPrimeDecomposition
public import Lib.CM.Polarization
public import Lib.CM.TightFrames
public import Lib.Weil.Construction.FiniteMultiplier
public import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Complete splitting, explicit tower Weil data, orbit-paired conjugates, and full-`Aut(ℂ)` `vacuumRoot`

This module extends `New.Derivatives.Field.WeilData` to CM towers `E / L / F` (totally real `F`,
CM `L`)
without `P.K`, without `p ≡ 1 [MOD q₁ * d]`, without `Gal(E/K)` transitivity, and without
restricting `vacuumRoot` conjugates to `Gal(ℂ/K)`.

## Main definitions and results

* `New.Tower.IsSplitCompletelyAt`: complete splitting of a rational prime `p` in `E` (`w.q = p` and
  `p ∉ w ^ 2` for every `w ∣ p`).
* `New.Tower.q_eq_of_isSplitCompletelyAt`, `New.Tower.star_ne_of_isSplitCompletelyAt`,
  `New.Tower.star_mem_iff_notMem_of_isSplitCompletelyAt`,
  `New.Tower.intValuation_eq_of_mul_star_of_isSplitCompletelyAt`,
  `New.Tower.card_primesOver_of_isSplitCompletelyAt`,
  `New.Tower.nonempty_infinitePlace_equiv_finPlace_of_isSplitCompletelyAt`:
  complete-splitting replacement for the `SplitPrimes` block over `ℚ`.
* `New.Tower.diagonalAtPlaces`, `New.Tower.exists_finIdele_with_valuations`,
  `New.Tower.exists_idele_generator_ideal`: diagonal ideles and local-uniformizer idele generators.
* `New.Tower.TowerDatum.prod_phi_eq_prod_phi_norm_L`: non-circular fiberwise norm formula
  `∏_{v ∈ Φ_E} T_E.Φ v y = ∏_{φ ∈ Φ_L} T_L.Φ φ (N_{E/L}(y))` (zero Galois assumption!).
* `New.Tower.TowerDatum.exists_unit_prod_phi_eq_one_and_mul_star_eq`,
  `New.Tower.TowerDatum.nonempty_splittingCharDatum`: unit condition and explicit splitting character
  on general CM towers `E / L`.
* `New.Tower.TowerDatum.exists_selfDual_alpha_of_fractionalIdeal`,
  `New.Tower.TowerDatum.buildWeilDatum`: explicit `WeilDatum E T_E` from a polarized fractional
  ideal `Λ = I / J`.
* `New.Tower.vacuumRoot`, `New.Tower.norm_map_chiFin_eq`, `New.Tower.finIdeleAbs_alpha_sq`,
  `New.Tower.norm_map_vacuumRoot_sq`: full-`Aut(ℂ)` conjugate modulus formula
  `‖σ (vacuumRoot E)‖ ^ 2 = rootDiscr E * |N_{E/ℚ}(j)| ^ (1 / (2f))` for EVERY `σ : ℂ ≃+* ℂ`.

## Relation to the literature

Extends `New.Derivatives.Field.WeilData` to arbitrary-degree CM towers `E / L`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open NumberField Ideal Finset Complex Algebra Valued IsDedekindDomain.HeightOneSpectrum
open scoped ComplexConjugate nonZeroDivisors

private lemma finiteMultiplicity_ideal {E : Type*} [Field E] [NumberField E]
    (w : FinPlace E) {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    FiniteMultiplicity w.asIdeal I := by
  refine ⟨Ideal.absNorm I, fun hdvd ↦ ?_⟩
  rcases hdvd with ⟨K, hK⟩
  have hK_ne : K ≠ ⊥ := right_ne_zero_of_mul (hK ▸ hI)
  have hK_pos : 1 ≤ Ideal.absNorm K :=
    Nat.one_le_iff_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.mp hK_ne)
  have hnorm : Ideal.absNorm I = w.q ^ (Ideal.absNorm I + 1) * Ideal.absNorm K := by
    conv_lhs => rw [hK]
    rw [map_mul, map_pow]
  have hle : w.q ^ (Ideal.absNorm I + 1) ≤ Ideal.absNorm I := by
    conv_rhs => rw [hnorm]
    exact Nat.le_mul_of_pos_right _ hK_pos
  have h2 : 2 ^ (Ideal.absNorm I + 1) ≤ w.q ^ (Ideal.absNorm I + 1) :=
    Nat.pow_le_pow_left (Nat.succ_le_of_lt w.one_lt_q) _
  have hlt : Ideal.absNorm I < 2 ^ (Ideal.absNorm I + 1) :=
    lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  omega

private lemma multiset_prod_eq_prod_toFinset_pow {α : Type*} [CommMonoid α] [DecidableEq α]
    (m : Multiset α) : m.prod = ∏ a ∈ m.toFinset, a ^ Multiset.count a m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by ext x; simp [ha]
      rw [Multiset.prod_cons, ih, hto, ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.2 ha),
        ← Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.2 ha), ← mul_assoc,
        ← pow_succ', Multiset.count_cons_self]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
    · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by ext x; simp
      rw [Multiset.prod_cons, ih, hto, Finset.prod_insert (by simpa using ha),
        Multiset.count_cons_self, Multiset.count_eq_zero.2 ha, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hne : x ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.1 hx)
      rw [Multiset.count_cons_of_ne hne]

/-! ## Section 1: Complete splitting replacement for `SplitPrimes` -/

section SplitCompletely

variable {E : Type*} [Field E] [NumberField E]

/-- A rational prime `p` **splits completely** in `E` if every finite place `w` of `E` above `p`
is unramified (`p ∉ w ^ 2`) and has residue norm `w.q = p`. -/
def IsSplitCompletelyAt (E : Type*) [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ w : FinPlace E, (p : 𝓞 E) ∈ w.asIdeal → w.q = p ∧ (p : 𝓞 E) ∉ w.asIdeal ^ 2

variable {p : ℕ} [hp : Fact p.Prime]

lemma q_eq_of_isSplitCompletelyAt (hsp : IsSplitCompletelyAt E p) {w : FinPlace E}
    (hw : (p : 𝓞 E) ∈ w.asIdeal) : w.q = p :=
  (hsp w hw).1

lemma natCast_notMem_sq_of_isSplitCompletelyAt (hsp : IsSplitCompletelyAt E p) {w : FinPlace E}
    (hw : (p : 𝓞 E) ∈ w.asIdeal) : (p : 𝓞 E) ∉ w.asIdeal ^ 2 :=
  (hsp w hw).2

lemma intValuation_natCast_of_isSplitCompletelyAt (hsp : IsSplitCompletelyAt E p) {w : FinPlace E}
    (hw : (p : 𝓞 E) ∈ w.asIdeal) : w.intValuation p = WithZero.exp (-1) := by
  have mult : multiplicity w.asIdeal (span {(p : 𝓞 E)}) = 1 :=
    multiplicity_eq_of_dvd_of_not_dvd (by simpa using hw)
      (by simpa using natCast_notMem_sq_of_isSplitCompletelyAt hsp hw)
  simp [intValuation_eq_exp_neg_multiplicity, hp.out.ne_zero, mult]

/-- If `E` is a CM field containing `i ∈ 𝓞 E` (`i * i = -1`, `star i = -i`) and `p` splits
completely in `E`, then NO prime `w` above `p` is fixed by complex conjugation (`star w ≠ w`). -/
lemma star_ne_of_isSplitCompletelyAt [IsCMField E]
    (hi : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i)
    (hsp : IsSplitCompletelyAt E p) {w : FinPlace E} (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    star w ≠ w := by
  obtain ⟨i, hi_sq, hi_star⟩ := hi
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    subst hp2
    have h2_eq : (2 : 𝓞 E) = i * (1 - i) ^ 2 := by
      have : (1 - i) ^ 2 = -2 * i := by linear_combination hi_sq
      rw [this]
      linear_combination 2 * hi_sq
    have h1i_sq : (1 - i) ^ 2 ∈ w.asIdeal := by
      have hmem : (-i) * (2 : 𝓞 E) ∈ w.asIdeal := w.asIdeal.mul_mem_left (-i) hw
      have hsimp : (-i) * (2 : 𝓞 E) = (1 - i) ^ 2 := by
        rw [h2_eq]
        linear_combination -(1 - i) ^ 2 * hi_sq
      rwa [hsimp] at hmem
    have h1i : 1 - i ∈ w.asIdeal := w.isPrime.mem_of_pow_mem 2 h1i_sq
    have h2_sq : (2 : 𝓞 E) ∈ w.asIdeal ^ 2 := by
      rw [h2_eq]
      exact (w.asIdeal ^ 2).mul_mem_left i (by rw [sq, sq]; exact Ideal.mul_mem_mul h1i h1i)
    exact (hsp w hw).2 h2_sq
  intro hstar
  have hmap : ∀ x : 𝓞 E, x ∈ w.asIdeal → star x ∈ w.asIdeal := fun x hx ↦ by
    have : x ∈ (star w).asIdeal := hstar.symm ▸ hx
    rwa [mem_star_place] at this
  let π : 𝓞 E →+* 𝓞 E ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  let f : (𝓞 E ⧸ w.asIdeal) →+* (𝓞 E ⧸ w.asIdeal) :=
    Ideal.Quotient.lift w.asIdeal (π.comp (starRingAut (R := 𝓞 E)).toRingHom) fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hmap x hx)
  have : CharP (𝓞 E ⧸ w.asIdeal) p := w.charP_quotient hw
  have hcard : Nat.card (𝓞 E ⧸ w.asIdeal) = p := by
    rw [← Ideal.absNorm_eq_natCard]
    exact (hsp w hw).1
  let g : ZMod p →+* 𝓞 E ⧸ w.asIdeal := ZMod.castHom dvd_rfl (𝓞 E ⧸ w.asIdeal)
  have hg_inj : Function.Injective g := RingHom.injective g
  have : Finite (𝓞 E ⧸ w.asIdeal) :=
    Nat.finite_of_card_ne_zero (hcard ▸ hp.out.ne_zero)
  let _ : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2
      ⟨hg_inj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  have hf_id : ∀ y : 𝓞 E ⧸ w.asIdeal, f y = y := by
    intro y
    obtain ⟨t, rfl⟩ := hg_bij.2 y
    exact RingHom.congr_fun (Subsingleton.elim (f.comp g) g) t
  have hstar_i : π (star i) = π i := hf_id (π i)
  have hneg2i : (-2 : 𝓞 E) * i ∈ w.asIdeal := by
    have hsub : star i - i ∈ w.asIdeal := Ideal.Quotient.eq.mp hstar_i
    rwa [hi_star, show -i - i = (-2 : 𝓞 E) * i by ring] at hsub
  have h2_mem : (2 : 𝓞 E) ∈ w.asIdeal := by
    have := w.asIdeal.mul_mem_right i hneg2i
    have hsimp : (-2 : 𝓞 E) * i * i = 2 := by linear_combination -2 * hi_sq
    rwa [hsimp] at this
  have h2_dvd : p ∣ 2 := (w.natCast_mem_iff_dvd hw).1 h2_mem
  exact hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2_dvd)

/-- If `a * star a = p * c` with `p ∤ c` and `p` splits completely in `E`, then for every place `w`
above `p`, `star w` divides `a` iff `w` does not divide `a`. -/
lemma star_mem_iff_notMem_of_isSplitCompletelyAt [IsCMField E]
    (hsp : IsSplitCompletelyAt E p) {a : 𝓞 E} {c : ℕ}
    (ha : a * star a = p * c) (hc : ¬p ∣ c) {w : FinPlace E} (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    a ∈ (star w).asIdeal ↔ a ∉ w.asIdeal := by
  have hc_not : (c : 𝓞 E) ∉ w.asIdeal := mt (w.natCast_mem_iff_dvd hw).1 hc
  constructor
  · intro hstar ha_mem
    have hmul : a * star a ∈ w.asIdeal ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul ha_mem (mem_star_place.1 hstar)
    rw [ha] at hmul
    have hv : w.intValuation ((p : 𝓞 E) * (c : 𝓞 E)) ≤ WithZero.exp (-2) := by
      have hdvd : w.asIdeal ^ 2 ∣ span {(p : 𝓞 E) * c} :=
        Ideal.dvd_iff_le.2 (Ideal.span_singleton_le_iff_mem _ |>.2 hmul)
      have hne : (p : 𝓞 E) * c ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero)
          (Nat.cast_ne_zero.2 fun h0 ↦ hc (h0 ▸ dvd_zero p))
      rw [w.intValuation_eq_exp_neg_multiplicity hne]
      have hfin := finiteMultiplicity_ideal w (mt Ideal.span_singleton_eq_bot.mp hne)
      have hle : (2 : ℕ) ≤ multiplicity w.asIdeal (span {(p : 𝓞 E) * c}) :=
        hfin.pow_dvd_iff_le_multiplicity.1 hdvd
      exact WithZero.exp_le_exp.2 (by omega)
    rw [map_mul, intValuation_natCast_of_isSplitCompletelyAt hsp hw,
      (w.intValuation_eq_one_iff.2 hc_not), mul_one] at hv
    have : (-1 : ℤ) ≤ -2 := WithZero.exp_le_exp.1 hv
    omega
  · intro ha_not
    have hprod : a * star a ∈ w.asIdeal := by
      rw [ha]
      exact w.asIdeal.mul_mem_right _ hw
    exact mem_star_place.2 ((w.isPrime.mem_or_mem hprod).resolve_left ha_not)

/-- If `a * star a = p * c` with `p ∤ c` and `p` splits completely in `E`, then `v_w(a) = exp(-1)`
whenever `a ∈ w.asIdeal` and `p ∈ w.asIdeal`. -/
lemma intValuation_eq_of_mul_star_of_isSplitCompletelyAt [IsCMField E]
    (hsp : IsSplitCompletelyAt E p) {a : 𝓞 E} {c : ℕ}
    (ha : a * star a = p * c) (hc : ¬p ∣ c) {w : FinPlace E}
    (hw : (p : 𝓞 E) ∈ w.asIdeal) (ha_mem : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by
  have hstar_not : star a ∉ w.asIdeal := by
    rw [← mem_star_place, star_mem_iff_notMem_of_isSplitCompletelyAt hsp ha hc hw]
    exact not_not.mpr ha_mem
  have hc_not : (c : 𝓞 E) ∉ w.asIdeal := mt (w.natCast_mem_iff_dvd hw).1 hc
  have hval_mul : w.intValuation (a * star a) = w.intValuation ((p : 𝓞 E) * c) :=
    congrArg w.intValuation ha
  rw [map_mul, map_mul, w.intValuation_eq_one_iff.2 hstar_not, mul_one,
    intValuation_natCast_of_isSplitCompletelyAt hsp hw,
    w.intValuation_eq_one_iff.2 hc_not, mul_one] at hval_mul
  exact hval_mul

/-- The number of finite places of `E` above a completely split prime `p` equals `[E : ℚ]`. -/
lemma card_primesOver_of_isSplitCompletelyAt (hsp : IsSplitCompletelyAt E p) :
    Nat.card {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal} = Module.finrank ℚ E := by
  classical
  have hp_ne : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hspan_ne : span {(p : 𝓞 E)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hp_ne
  let S : Finset (FinPlace E) :=
    (UniqueFactorizationMonoid.normalizedFactors (span {(p : 𝓞 E)})).toFinset.attach.map
      ⟨fun ⟨I, hI⟩ ↦
        ⟨I, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor I
          (Multiset.mem_toFinset.1 hI)),
          (UniqueFactorizationMonoid.prime_of_normalized_factor I
            (Multiset.mem_toFinset.1 hI)).ne_zero⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)⟩
  have hmem_S (w : FinPlace E) : w ∈ S ↔ (p : 𝓞 E) ∈ w.asIdeal := by
    simp only [S, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨I, hI, hwI⟩
      have hdvd : I ∣ span {(p : 𝓞 E)} :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hI)
      have hle : span {(p : 𝓞 E)} ≤ w.asIdeal := by
        rw [← hwI]
        exact Ideal.le_of_dvd hdvd
      exact hle (Ideal.subset_span (Set.mem_singleton _))
    · intro hw
      have hprime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
      have hdvd : w.asIdeal ∣ span {(p : 𝓞 E)} :=
        Ideal.dvd_iff_le.2 (Ideal.span_singleton_le_iff_mem _ |>.2 hw)
      obtain ⟨I, hI, hassoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hspan_ne hprime.irreducible hdvd
      refine ⟨I, Multiset.mem_toFinset.2 hI, ?_⟩
      ext1
      exact associated_iff_eq.mp hassoc.symm
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors (span {(p : 𝓞 E)})).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro I
    by_cases hI : I ∈ UniqueFactorizationMonoid.normalizedFactors (span {(p : 𝓞 E)})
    · have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor I hI
      let w : FinPlace E := ⟨I, Ideal.isPrime_of_prime hprime, hprime.ne_zero⟩
      have hw : (p : 𝓞 E) ∈ w.asIdeal := (hmem_S w).1 (by
        simp only [S, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨I, Multiset.mem_toFinset.2 hI, rfl⟩)
      have hmult : multiplicity w.asIdeal (span {(p : 𝓞 E)}) = 1 :=
        multiplicity_eq_of_dvd_of_not_dvd (by simpa using hw)
          (by simpa using natCast_notMem_sq_of_isSplitCompletelyAt hsp hw)
      have hcnt : Multiset.count I (UniqueFactorizationMonoid.normalizedFactors (span {(p : 𝓞 E)})) =
          multiplicity I (span {(p : 𝓞 E)}) := by
        have h1 : multiplicity I (span {(p : 𝓞 E)}) =
            Multiset.count (normalize I)
              (UniqueFactorizationMonoid.normalizedFactors (span {(p : 𝓞 E)})) :=
          UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible
        simpa [normalize_eq] using h1.symm
      rw [hcnt, show I = w.asIdeal from rfl, hmult]
    · simp [Multiset.count_eq_zero.mpr hI]
  have hprod : span {(p : 𝓞 E)} = ∏ w ∈ S, w.asIdeal := by
    have hfac := UniqueFactorizationMonoid.prod_normalizedFactors hspan_ne
    have hassoc := associated_iff_eq.mp hfac
    rw [← hassoc, multiset_prod_eq_prod_toFinset_pow]
    have hS_prod : ∏ w ∈ S, w.asIdeal =
        ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors (span {(p : 𝓞 E)})).toFinset, I := by
      simp only [S, Finset.prod_map]
      exact Finset.prod_attach _ id
    rw [hS_prod]
    refine Finset.prod_congr rfl fun I hI ↦ ?_
    have hc : Multiset.count I (UniqueFactorizationMonoid.normalizedFactors (span {(p : 𝓞 E)})) = 1 :=
      le_antisymm (Multiset.nodup_iff_count_le_one.1 hnodup I)
        (Multiset.count_pos.2 (Multiset.mem_toFinset.1 hI))
    rw [hc, pow_one]
  have hnorm_lhs : Ideal.absNorm (span {(p : 𝓞 E)}) = p ^ Module.finrank ℚ E := by
    have h1 : (Ideal.absNorm (span {(p : 𝓞 E)}) : ℤ) = |Algebra.norm ℤ (p : 𝓞 E)| := by
      rw [Ideal.absNorm_span_singleton, Int.natCast_natAbs]
    have h2 : Algebra.norm ℤ (p : 𝓞 E) = (p : ℤ) ^ Module.finrank ℤ (𝓞 E) := by
      have : (p : 𝓞 E) = algebraMap ℤ (𝓞 E) (p : ℤ) := by simp
      rw [this, Algebra.norm_algebraMap]
    have hrank : Module.finrank ℤ (𝓞 E) = Module.finrank ℚ E :=
      NumberField.RingOfIntegers.rank E
    rw [h2, hrank, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)] at h1
    exact_mod_cast h1
  have hnorm_rhs : Ideal.absNorm (∏ w ∈ S, w.asIdeal) = p ^ S.card := by
    rw [map_prod, Finset.prod_congr rfl fun w hw ↦ (hsp w ((hmem_S w).1 hw)).1,
      Finset.prod_const]
  have hcard_S : S.card = Module.finrank ℚ E :=
    Nat.pow_right_injective hp.out.two_le (show p ^ S.card = p ^ Module.finrank ℚ E by
      rw [← hnorm_rhs, ← hprod, hnorm_lhs])
  have hequiv : {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal} ≃ S :=
    Equiv.subtypeEquivRight fun w ↦ (hmem_S w).symm
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_S]

/-- **Complete-splitting bijection (replacing the `ℚ` version in `WeilData.lean`):**
If `E` is a CM field, `p` splits completely in `E`, and `a ∈ 𝓞 E` satisfies `a * star a = p * c`
with `p ∤ c`, then the finite places of `E` above `p` dividing `a` are in bijection with
`InfinitePlace E` (no Galois transitivity needed!). -/
lemma nonempty_infinitePlace_equiv_finPlace_of_isSplitCompletelyAt [IsCMField E]
    (hsp : IsSplitCompletelyAt E p) {a : 𝓞 E} {c : ℕ}
    (ha : a * star a = p * c) (hc : ¬p ∣ c) :
    Nonempty (InfinitePlace E ≃ {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal ∧ a ∈ w.asIdeal}) := by
  classical
  let P := {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal}
  let A := {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal ∧ a ∈ w.asIdeal}
  let B := {w : FinPlace E // (p : 𝓞 E) ∈ w.asIdeal ∧ a ∉ w.asIdeal}
  have hP_card : Nat.card P = 2 * Fintype.card (InfinitePlace E) := by
    rw [card_primesOver_of_isSplitCompletelyAt hsp, finrank_eq_two_mul_card_infinitePlace]
  have : Finite P := Nat.finite_of_card_ne_zero (by
    rw [hP_card]
    have : Nonempty (InfinitePlace E) := inferInstance
    exact mul_ne_zero two_ne_zero Fintype.card_ne_zero)
  let _ : Fintype P := Fintype.ofFinite P
  let eAB : A ≃ B :=
    { toFun := fun ⟨w, hw, haw⟩ ↦
        ⟨star w, mem_star_place.2 (by simpa using hw),
          fun hmem ↦ (star_mem_iff_notMem_of_isSplitCompletelyAt hsp ha hc hw).1 hmem haw⟩
      invFun := fun ⟨w, hw, haw⟩ ↦
        ⟨star w, mem_star_place.2 (by simpa using hw),
          (star_mem_iff_notMem_of_isSplitCompletelyAt hsp ha hc hw).2 haw⟩
      left_inv := fun ⟨w, _, _⟩ ↦ Subtype.ext (star_star w)
      right_inv := fun ⟨w, _, _⟩ ↦ Subtype.ext (star_star w) }
  let eSum : A ⊕ B ≃ P :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      invFun := fun x ↦ if h : a ∈ x.1.asIdeal then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr ⟨x.1, x.2, h⟩
      left_inv := by
        rintro (⟨w, hw, ha⟩ | ⟨w, hw, ha⟩) <;> simp [ha]
      right_inv := fun ⟨w, hw⟩ ↦ by by_cases h : a ∈ w.asIdeal <;> simp [h] }
  have : Finite A := Finite.of_injective (fun x : A ↦ (⟨x.1, x.2.1⟩ : P))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun p : P ↦ p.1) h))
  have : Finite B := Finite.of_equiv A eAB
  have h_sum_card : Nat.card A + Nat.card B = Nat.card P := by
    rw [← Nat.card_sum, Nat.card_congr eSum]
  have hA_eq_B : Nat.card A = Nat.card B := Nat.card_congr eAB
  have hA_card : Nat.card A = Fintype.card (InfinitePlace E) := by
    have h2 : 2 * Nat.card A = 2 * Fintype.card (InfinitePlace E) := by omega
    exact Nat.eq_of_mul_eq_mul_left two_pos h2
  let _ : Fintype A := Fintype.ofFinite A
  have hcard_fin : Fintype.card (InfinitePlace E) = Fintype.card A := by
    rw [← Nat.card_eq_fintype_card (α := A), hA_card]
  exact ⟨Fintype.equivOfCardEq hcard_fin⟩

end SplitCompletely

/-! ## Section 2: Diagonal finite ideles and idele generators of fractional ideals -/

section DiagonalAndIdeleGen

variable {E : Type*} [Field E] [NumberField E]

open scoped Classical in
/-- The finite idele of `E` equal to `algebraMap E (𝔸f E) y` on a set `S` of finite places and
to `1` outside `S`. -/
def diagonalAtPlaces (S : Set (FinPlace E)) {y : E} (hy : y ≠ 0) : (𝔸f E)ˣ :=
  Units.mk
    (idem S * algebraMap E (𝔸f E) y + idem Sᶜ)
    (idem S * algebraMap E (𝔸f E) y⁻¹ + idem Sᶜ)
    (by
      have hmul : algebraMap E (𝔸f E) y * algebraMap E (𝔸f E) y⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      have hdisj : idem S * idem Sᶜ = 0 := by
        ext w; by_cases hw : w ∈ S <;> simp [hw]
      have hsum : idem S + idem Sᶜ = 1 := by
        ext w; by_cases hw : w ∈ S <;> simp [hw]
      calc (idem S * algebraMap E (𝔸f E) y + idem Sᶜ) *
            (idem S * algebraMap E (𝔸f E) y⁻¹ + idem Sᶜ)
          = (idem S * idem S) * (algebraMap E (𝔸f E) y * algebraMap E (𝔸f E) y⁻¹) +
            (idem S * idem Sᶜ) * (algebraMap E (𝔸f E) y + algebraMap E (𝔸f E) y⁻¹) +
            (idem Sᶜ * idem Sᶜ) := by ring
        _ = idem S + idem Sᶜ := by
            rw [idem_mul_self, idem_mul_self, hmul, hdisj, mul_one, zero_mul, add_zero]
        _ = 1 := hsum)
    (by
      have hmul : algebraMap E (𝔸f E) y⁻¹ * algebraMap E (𝔸f E) y = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hy, map_one]
      have hdisj : idem S * idem Sᶜ = 0 := by
        ext w; by_cases hw : w ∈ S <;> simp [hw]
      have hsum : idem S + idem Sᶜ = 1 := by
        ext w; by_cases hw : w ∈ S <;> simp [hw]
      calc (idem S * algebraMap E (𝔸f E) y⁻¹ + idem Sᶜ) *
            (idem S * algebraMap E (𝔸f E) y + idem Sᶜ)
          = (idem S * idem S) * (algebraMap E (𝔸f E) y⁻¹ * algebraMap E (𝔸f E) y) +
            (idem S * idem Sᶜ) * (algebraMap E (𝔸f E) y⁻¹ + algebraMap E (𝔸f E) y) +
            (idem Sᶜ * idem Sᶜ) := by ring
        _ = idem S + idem Sᶜ := by
            rw [idem_mul_self, idem_mul_self, hmul, hdisj, mul_one, zero_mul, add_zero]
        _ = 1 := hsum)

lemma diagonalAtPlaces_apply_of_mem {S : Set (FinPlace E)} {y : E} (hy : y ≠ 0)
    {w : FinPlace E} (hw : w ∈ S) :
    (diagonalAtPlaces S hy).val w = algebraMap E (𝔸f E) y w := by
  simp [diagonalAtPlaces, hw]

lemma diagonalAtPlaces_apply_of_notMem {S : Set (FinPlace E)} {y : E} (hy : y ≠ 0)
    {w : FinPlace E} (hw : w ∉ S) :
    (diagonalAtPlaces S hy).val w = 1 := by
  simp [diagonalAtPlaces, hw]

open scoped Classical in
/-- Construct a finite idele with prescribed integer valuations `k : FinPlace E → ℤ` supported on a
finite set `S : Finset (FinPlace E)`. -/
lemma exists_finIdele_with_valuations (S : Finset (FinPlace E)) (k : FinPlace E → ℤ) :
    ∃ α : (𝔸f E)ˣ,
      ∀ w : FinPlace E, Valued.v (α.val w) =
        if w ∈ S then WithZero.exp (-(k w)) else 1 := by
  refine ⟨∏ u ∈ S, locIdele u (uniformizer u) ^ (k u), fun w ↦ ?_⟩
  have hval : Valued.v ((∏ u ∈ S, locIdele u (uniformizer u) ^ (k u)).val w) =
      ∏ u ∈ S, Valued.v (((locIdele u (uniformizer u) ^ (k u) : (𝔸f E)ˣ).val) w) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, IsDedekindDomain.FiniteAdeleRing.mul_apply,
        map_mul, ih]
  rw [hval]
  have hterm (u : FinPlace E) :
      Valued.v (((locIdele u (uniformizer u) ^ (k u) : (𝔸f E)ˣ).val) w) =
        if u = w then WithZero.exp (-(k u)) else 1 := by
    by_cases hu : u = w
    · subst hu
      rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), ← map_zpow, locIdele_apply_self,
        Units.val_zpow_eq_zpow_val, map_zpow₀, v_uniformizer, ← WithZero.exp_zsmul]
      simp
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hu), ← map_zpow,
        locIdele_apply_of_ne (Ne.symm hu) _, map_one]
  simp_rw [hterm]
  by_cases hw : w ∈ S <;> simp [hw]

/-- Every nonzero integral ideal `I : Ideal (𝓞 E)` admits a finite idele generator `α ∈ (𝔸f E)ˣ`
whose local valuation at every `w` is `exp (-multiplicity w.asIdeal I)`. -/
lemma exists_idele_generator_ideal {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    ∃ α : (𝔸f E)ˣ,
      ∀ w : FinPlace E, Valued.v (α.val w) =
        WithZero.exp (-(multiplicity w.asIdeal I : ℤ)) := by
  classical
  let S : Finset (FinPlace E) := (finite_factors hI).toFinset
  obtain ⟨α, hα⟩ := exists_finIdele_with_valuations S (fun w ↦ (multiplicity w.asIdeal I : ℤ))
  refine ⟨α, fun w ↦ ?_⟩
  rw [hα w]
  by_cases hw : w ∈ S
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    have hnot : ¬ w.asIdeal ∣ I := by
      simpa [S, Set.Finite.mem_toFinset] using hw
    have h0 : multiplicity w.asIdeal I = 0 := multiplicity_eq_zero_of_not_dvd hnot
    simp [h0]

end DiagonalAndIdeleGen

/-! ## Section 3: Non-circular fiberwise norm and splitting-character unit condition -/

namespace TowerDatum

variable {F L E : Type}
  [Field F] [NumberField F] [IsTotallyReal F]
  [Field L] [NumberField L] [IsCMField L]
  [Field E] [NumberField E] [IsCMField E]
  [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
  (W : TowerDatum F L E)

/-- **Non-circular fiberwise norm formula:**
For an induced CM type `IsInducedCMType T_L T_E`, the product of `T_E.Φ τ y` over all infinite
places `τ` of `E` equals `∏_{φ ∈ Φ_L} T_L.Φ φ (Algebra.norm L y)` with ZERO Galois assumptions. -/
lemma prod_phi_eq_prod_phi_norm_L (y : E) :
    ∏ τ : InfinitePlace E, W.T_E.Φ τ y =
      ∏ φ : InfinitePlace L, W.T_L.Φ φ (Algebra.norm L y) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun τ : InfinitePlace E ↦ τ.comap (algebraMap L E))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun φ _ ↦ ?_
  let _ : Algebra L ℂ := (W.T_L.Φ φ).toAlgebra
  have h_norm : W.T_L.Φ φ (Algebra.norm L y) = ∏ σ : E →ₐ[L] ℂ, σ y :=
    Algebra.norm_eq_prod_embeddings (K := L) (L := E) (E := ℂ) y
  rw [h_norm]
  let e := W.isInduced.fiberEquivAlgHom φ
  change ∏ τ ∈ IsInducedCMType.fiber L E φ, W.T_E.Φ τ y = _
  refine Finset.prod_bij (fun τ hτ ↦ e ⟨τ, IsInducedCMType.mem_fiber.1 hτ⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun τ₁ hτ₁ τ₂ hτ₂ h ↦ congrArg Subtype.val (e.injective h))
    (fun σ _ ↦ ⟨(e.symm σ).1, IsInducedCMType.mem_fiber.2 (e.symm σ).2, by simp⟩)
    (fun _ _ ↦ rfl)

/-- Whenever `N_{E/L}(ζ) = 1` and `N_{E/L}(ζ - 1) = 1`, every root of unity of `E` (being a power
of `ζ`) is `δ / star δ` for a unit `δ ∈ (𝓞 E)ˣ` with `∏_v T_E.Φ v δ = 1`. -/
lemma exists_unit_prod_phi_eq_one_and_mul_star_eq
    (hroots : ∀ y : E, IsOfFinOrder y → ∃ k : ℕ, W.ζ ^ k = y)
    (hnorm_ζ : Algebra.norm L W.ζ = 1)
    (hnorm_sub : Algebra.norm L (W.ζ - 1) = 1)
    (y : E) (hy : IsOfFinOrder y) :
    ∃ δ : (𝓞 E)ˣ, ∏ v : InfinitePlace E, W.T_E.Φ v (δ : E) = 1 ∧
      y * star (δ : E) = δ := by
  obtain ⟨k, rfl⟩ := hroots y hy
  obtain ⟨m, hm⟩ := W.four_dvd_q₁
  let η : 𝓞 E := W.zetaInt ^ m * (W.zetaInt - 1)
  have hη_val : (η : E) = W.ζ ^ m * (W.ζ - 1) := by
    simp [η]
  have hη_norm : Algebra.norm L (η : E) = 1 := by
    rw [hη_val, map_mul, map_pow, hnorm_ζ, one_pow, hnorm_sub, one_mul]
  have hη_norm_int : NumberField.RingOfIntegers.norm L η = 1 :=
    NumberField.RingOfIntegers.ext hη_norm
  have hη_unit : IsUnit η := (NumberField.RingOfIntegers.isUnit_norm L).1 (by simp [hη_norm_int])
  have hi_sq : W.ζ ^ m * W.ζ ^ m = -1 := by
    rw [← pow_add]
    have h4 : IsPrimitiveRoot (W.ζ ^ m) 4 := W.isPrimitiveRoot_ζ.pow W.q₁_pos (by omega)
    have h2 : IsPrimitiveRoot ((W.ζ ^ m) ^ 2) 2 := h4.pow (by norm_num) (by norm_num)
    simpa [sq, pow_add] using h2.eq_neg_one_of_two_right
  have hi_star : star (W.ζ ^ m) = -(W.ζ ^ m) := by
    rw [star_pow, W.star_ζ, inv_pow]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hi_sq)
  have hη_star : W.ζ * star (η : E) = (η : E) := by
    rw [hη_val, star_mul', hi_star, star_sub, star_one, W.star_ζ]
    linear_combination -W.ζ ^ m * mul_inv_cancel₀ (W.isPrimitiveRoot_ζ.ne_zero W.q₁_ne_zero)
  have hδ_val : ((hη_unit.unit ^ k : (𝓞 E)ˣ) : E) = (η : E) ^ k := by simp
  refine ⟨hη_unit.unit ^ k, ?_, by rw [hδ_val, star_pow, ← mul_pow, hη_star]⟩
  rw [W.prod_phi_eq_prod_phi_norm_L, hδ_val, map_pow, hη_norm, one_pow]
  simp

/-- From `exists_unit_prod_phi_eq_one_and_mul_star_eq` and `New.nonempty_splittingChar`, construct
an explicit `SplittingCharDatum E W.T_E`. -/
lemma nonempty_splittingCharDatum
    (hroots : ∀ y : E, IsOfFinOrder y → ∃ k : ℕ, W.ζ ^ k = y)
    (hnorm_ζ : Algebra.norm L W.ζ = 1)
    (hnorm_sub : Algebra.norm L (W.ζ - 1) = 1) :
    Nonempty (SplittingCharDatum E W.T_E) := by
  let _ : CMType E := W.T_E.toCMType
  have _ : HasPrimitiveRoot5040 E := W.hasPrimitiveRoot5040
  have hsc : Nonempty (SplittingChar E) :=
    New.nonempty_splittingChar
      (W.exists_unit_prod_phi_eq_one_and_mul_star_eq hroots hnorm_ζ hnorm_sub)
  let _ : SplittingChar E := hsc.some
  refine ⟨{
    υ := (SplittingChar.υ (E := E)).val
    υ_principal := (SplittingChar.υ (E := E)).property
    υ_unit := SplittingChar.υ_unit
    υ_star := SplittingChar.υ_star
    υ_inert := fun w hw ↦ New.Cohomology.upsilon_atUniformizer_eq_neg_one w hw
  }⟩

/-! ## Section 4: Explicit `WeilDatum E T_E` and orbit-paired conjugate family -/

/-- Build an explicit `WeilDatum E W.T_E` from a self-dual finite idele `α`, a splitting character
`S : SplittingCharDatum E W.T_E`, and a decoupled trace-one integer `c₀ ∈ 𝓞 L` (`c₀ + c̄₀ = 1`). -/
def buildWeilDatum (S : SplittingCharDatum E W.T_E) (α : (𝔸f E)ˣ)
    (h_self_dual : ∀ w : FinPlace E,
      Valued.v ((algebraMap E (𝔸f E) (algebraMap L E W.j_L) * α.val * star α.val) w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ))
    (c₀ : 𝓞 L) (hc₀ : c₀ + star c₀ = 1) :
    WeilDatum E W.T_E where
  hasRoot5040 := W.hasPrimitiveRoot5040
  splittingChar := S
  j := algebraMap L E W.j_L
  star_j := by rw [← map_star_CM, W.star_j_L, map_neg]
  im_pos w := by
    rw [W.isInduced.apply]
    exact W.im_pos_j_L (w.comap (algebraMap L E))
  α := α
  self_dual := h_self_dual
  traceOne := algebraMap L E (c₀ : L)
  isIntegral_traceOne := c₀.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ L E)
  traceOne_add_star := by
    rw [← map_star_CM, ← map_add]
    have h1 : (c₀ : L) + star (c₀ : L) = 1 := by
      have := congrArg (algebraMap (𝓞 L) L) hc₀
      simpa only [map_add, map_one, ← coe_star_ringOfIntegers] using this
    rw [h1, map_one]

/-- Every fractional ideal `Λ = I / J` (`I, J` nonzero integral ideals of `𝓞 E`) satisfying the
polarization identity `j_L · Λ · Λ̄ · 𝔇_{E/ℚ} = 1` admits a finite idele generator `α ∈ (𝔸f E)ˣ`
satisfying `WeilDatum.self_dual`. -/
lemma exists_selfDual_alpha_of_fractionalIdeal {I J : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hpol : FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap L E W.j_L) *
      ((I : FractionalIdeal (𝓞 E)⁰ E) * ((J : FractionalIdeal (𝓞 E)⁰ E))⁻¹) *
      starFractionalIdeal ((I : FractionalIdeal (𝓞 E)⁰ E) * ((J : FractionalIdeal (𝓞 E)⁰ E))⁻¹) *
      (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) = 1) :
    ∃ α : (𝔸f E)ˣ,
      (∀ w : FinPlace E, Valued.v (α.val w) =
        WithZero.exp ((multiplicity w.asIdeal J : ℤ) - (multiplicity w.asIdeal I : ℤ))) ∧
      (∀ w : FinPlace E,
        Valued.v ((algebraMap E (𝔸f E) (algebraMap L E W.j_L) * α.val * star α.val) w) =
          WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) := by
  obtain ⟨αI, hαI⟩ := exists_idele_generator_ideal hI
  obtain ⟨αJ, hαJ⟩ := exists_idele_generator_ideal hJ
  have hval_inv (u : FinPlace E) :
      Valued.v (αJ⁻¹.val u) = WithZero.exp (multiplicity u.asIdeal J : ℤ) := by
    have hmul : Valued.v (αJ.val u) * Valued.v (αJ⁻¹.val u) = 1 := by
      rw [← map_mul, ← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        show (1 : 𝔸f E) u = 1 from rfl, map_one]
    rw [hαJ u] at hmul
    have hinv : WithZero.exp (-(multiplicity u.asIdeal J : ℤ)) *
        WithZero.exp (multiplicity u.asIdeal J : ℤ) = 1 := by
      rw [← WithZero.exp_add]; simp
    exact mul_left_cancel₀ (WithZero.exp_ne_zero) (hmul.trans hinv.symm)
  have hv_α (u : FinPlace E) : Valued.v ((αI * αJ⁻¹).val u) =
      WithZero.exp ((multiplicity u.asIdeal J : ℤ) - (multiplicity u.asIdeal I : ℤ)) := by
    rw [Units.val_mul, IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, hαI u, hval_inv u, ← WithZero.exp_add]
    congr 1; omega
  refine ⟨αI * αJ⁻¹, hv_α, fun w ↦ ?_⟩
  have hstar_ne_bot (K : Ideal (𝓞 E)) (hK : K ≠ ⊥) : starIdeal K ≠ ⊥ := by
    intro h0
    apply hK
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hst : star x ∈ starIdeal K := mem_starIdeal.2 (by simpa using hx)
      rw [h0] at hst
      simpa using congrArg star (Ideal.mem_bot.1 hst)
    · rintro rfl; exact K.zero_mem
  have hj_inv : (algebraMap L E W.j_L)⁻¹ = (W.jLInvInt : E) := by
    rw [coe_jLInvInt, map_inv₀]
  have hj_E_ne : algebraMap L E W.j_L ≠ 0 := by
    rw [map_ne_zero_iff (algebraMap L E) (algebraMap L E).injective]
    exact W.j_L_ne_zero
  have h_clear : (I : FractionalIdeal (𝓞 E)⁰ E) *
      (starIdeal I : FractionalIdeal (𝓞 E)⁰ E) *
      (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) =
      (span {W.jLInvInt} : FractionalIdeal (𝓞 E)⁰ E) *
      (J : FractionalIdeal (𝓞 E)⁰ E) *
      (starIdeal J : FractionalIdeal (𝓞 E)⁰ E) := by
    have hJ_ne : (J : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by
      simpa [FractionalIdeal.coeIdeal_eq_zero] using hJ
    have hsJ_ne : (starIdeal J : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by
      simpa [FractionalIdeal.coeIdeal_eq_zero] using hstar_ne_bot J hJ
    have hj_ne : FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap L E W.j_L) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.2 hj_E_ne
    have hstar_mul :
        starFractionalIdeal ((I : FractionalIdeal (𝓞 E)⁰ E) *
          ((J : FractionalIdeal (𝓞 E)⁰ E))⁻¹) =
        (starIdeal I : FractionalIdeal (𝓞 E)⁰ E) *
          ((starIdeal J : FractionalIdeal (𝓞 E)⁰ E))⁻¹ := by
      rw [starFractionalIdeal_mul, starFractionalIdeal_inv,
        starFractionalIdeal_coeIdeal, starFractionalIdeal_coeIdeal]
    rw [hstar_mul] at hpol
    have hspan_inv : (FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap L E W.j_L))⁻¹ =
        (span {W.jLInvInt} : FractionalIdeal (𝓞 E)⁰ E) := by
      rw [FractionalIdeal.spanSingleton_inv, hj_inv, FractionalIdeal.coeIdeal_span_singleton]
    have hmul := congrArg (fun X : FractionalIdeal (𝓞 E)⁰ E ↦
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap L E W.j_L))⁻¹ *
      (J : FractionalIdeal (𝓞 E)⁰ E) * (starIdeal J : FractionalIdeal (𝓞 E)⁰ E) * X) hpol
    simp only [mul_one, hspan_inv] at hmul
    rw [← hmul]
    calc (I : FractionalIdeal (𝓞 E)⁰ E) * (starIdeal I : FractionalIdeal (𝓞 E)⁰ E) *
          (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)
        = ((span {W.jLInvInt} : FractionalIdeal (𝓞 E)⁰ E) *
            FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap L E W.j_L)) *
          ((J : FractionalIdeal (𝓞 E)⁰ E) * ((J : FractionalIdeal (𝓞 E)⁰ E))⁻¹) *
          ((starIdeal J : FractionalIdeal (𝓞 E)⁰ E) *
            ((starIdeal J : FractionalIdeal (𝓞 E)⁰ E))⁻¹) *
          ((I : FractionalIdeal (𝓞 E)⁰ E) * (starIdeal I : FractionalIdeal (𝓞 E)⁰ E) *
            (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) := by
            rw [← hspan_inv, inv_mul_cancel₀ hj_ne, mul_inv_cancel₀ hJ_ne,
              mul_inv_cancel₀ hsJ_ne, one_mul, one_mul, one_mul]
      _ = (span {W.jLInvInt} : FractionalIdeal (𝓞 E)⁰ E) * (J : FractionalIdeal (𝓞 E)⁰ E) *
          (starIdeal J : FractionalIdeal (𝓞 E)⁰ E) *
          (FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap L E W.j_L) *
            ((I : FractionalIdeal (𝓞 E)⁰ E) * ((J : FractionalIdeal (𝓞 E)⁰ E))⁻¹) *
            ((starIdeal I : FractionalIdeal (𝓞 E)⁰ E) *
              ((starIdeal J : FractionalIdeal (𝓞 E)⁰ E))⁻¹) *
            (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E)) := by ring
  have h_int_eq : I * starIdeal I * differentIdeal ℤ (𝓞 E) =
      span {W.jLInvInt} * J * starIdeal J := by
    apply FractionalIdeal.coeIdeal_injective (K := E)
    simpa only [FractionalIdeal.coeIdeal_mul] using h_clear
  have h_lhs_ne : I * starIdeal I * differentIdeal ℤ (𝓞 E) ≠ ⊥ :=
    mul_ne_zero (mul_ne_zero hI (hstar_ne_bot I hI))
      (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E))
  have h_rhs_ne : span {W.jLInvInt} * J * starIdeal J ≠ ⊥ := h_int_eq ▸ h_lhs_ne
  have hprime : Prime w.asIdeal := Ideal.prime_of_isPrime w.ne_bot w.isPrime
  have hmult_eq : multiplicity w.asIdeal I + multiplicity w.asIdeal (starIdeal I) +
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) =
      multiplicity w.asIdeal (span {W.jLInvInt}) + multiplicity w.asIdeal J +
      multiplicity w.asIdeal (starIdeal J) := by
    have h1 := congrArg (multiplicity w.asIdeal) h_int_eq
    rw [multiplicity_mul hprime (finiteMultiplicity_ideal w h_lhs_ne),
      multiplicity_mul hprime (finiteMultiplicity_ideal w (mul_ne_zero hI (hstar_ne_bot I hI))),
      multiplicity_mul hprime (finiteMultiplicity_ideal w h_rhs_ne),
      multiplicity_mul hprime (finiteMultiplicity_ideal w
        (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp W.jLInvInt_ne_zero) hJ))] at h1
    exact h1
  have hmult_star (K : Ideal (𝓞 E)) (hK : K ≠ ⊥) :
      multiplicity w.asIdeal (starIdeal K) = multiplicity (star w).asIdeal K := by
    have hfin1 := finiteMultiplicity_ideal w (hstar_ne_bot K hK)
    have hfin2 := finiteMultiplicity_ideal (star w) hK
    have hdvd_iff (n : ℕ) : w.asIdeal ^ n ∣ starIdeal K ↔ (star w).asIdeal ^ n ∣ K := by
      simp only [Ideal.dvd_iff_le]
      have hmap_w : (w.asIdeal ^ n).map (starRingAut (R := 𝓞 E) : 𝓞 E →+* 𝓞 E) =
          (star w).asIdeal ^ n := by
        rw [Ideal.map_pow]
        congr 1
        ext y
        change y ∈ starIdeal w.asIdeal ↔ y ∈ (star w).asIdeal
        rw [mem_starIdeal, mem_star_place]
      have hmap_sw : ((star w).asIdeal ^ n).map (starRingAut (R := 𝓞 E) : 𝓞 E →+* 𝓞 E) =
          w.asIdeal ^ n := by
        rw [Ideal.map_pow]
        congr 1
        ext y
        change y ∈ starIdeal (star w).asIdeal ↔ y ∈ w.asIdeal
        rw [mem_starIdeal, mem_star_place, star_star]
      constructor
      · intro hle x hx
        have h1 : star x ∈ w.asIdeal ^ n := hle (mem_starIdeal.2 (by simpa using hx))
        have h2 : star (star x) ∈ (star w).asIdeal ^ n := by
          rw [← hmap_w]
          exact Ideal.mem_map_of_mem _ h1
        simpa using h2
      · intro hle x hx
        have h1 : star x ∈ (star w).asIdeal ^ n := hle (mem_starIdeal.1 hx)
        have h2 : star (star x) ∈ w.asIdeal ^ n := by
          rw [← hmap_sw]
          exact Ideal.mem_map_of_mem _ h1
        simpa using h2
    exact le_antisymm
      (hfin2.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).1 (pow_multiplicity_dvd _ _)))
      (hfin1.pow_dvd_iff_le_multiplicity.1 ((hdvd_iff _).2 (pow_multiplicity_dvd _ _)))
  have hv_j : Valued.v (algebraMap E (𝔸f E) (algebraMap L E W.j_L) w) =
      WithZero.exp (multiplicity w.asIdeal (span {W.jLInvInt}) : ℤ) := by
    have hmul : Valued.v (algebraMap E (𝔸f E) (algebraMap L E W.j_L) w) *
        Valued.v (algebraMap E (𝔸f E) (W.jLInvInt : E) w) = 1 := by
      rw [← map_mul, ← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← map_mul, ← hj_inv, mul_inv_cancel₀ hj_E_ne,
        map_one, show (1 : 𝔸f E) w = 1 from rfl, map_one]
    have hv_int : Valued.v (algebraMap E (𝔸f E) (W.jLInvInt : E) w) =
        WithZero.exp (-(multiplicity w.asIdeal (span {W.jLInvInt}) : ℤ)) := by
      have h1 : Valued.v (algebraMap E (𝔸f E) (W.jLInvInt : E) w) = w.valuation E (W.jLInvInt : E) := by
        simp [coe_jLInvInt]
      rw [h1, show (W.jLInvInt : E) = algebraMap (𝓞 E) E W.jLInvInt from rfl,
        valuation_of_algebraMap, w.intValuation_eq_exp_neg_multiplicity W.jLInvInt_ne_zero]
    rw [hv_int] at hmul
    have hinv : WithZero.exp (multiplicity w.asIdeal (span {W.jLInvInt}) : ℤ) *
        WithZero.exp (-(multiplicity w.asIdeal (span {W.jLInvInt}) : ℤ)) = 1 := by
      rw [← WithZero.exp_add]; simp
    exact mul_right_cancel₀ WithZero.exp_ne_zero (hmul.trans hinv.symm)
  have hv_star : Valued.v ((star (αI * αJ⁻¹).val) w) =
      WithZero.exp ((multiplicity (star w).asIdeal J : ℤ) -
        (multiplicity (star w).asIdeal I : ℤ)) := by
    rw [show Valued.v ((star (αI * αJ⁻¹).val) w) = Valued.v ((αI * αJ⁻¹).val (star w)) by simp,
      hv_α (star w)]
  rw [IsDedekindDomain.FiniteAdeleRing.mul_apply, IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, map_mul, hv_j, hv_α w, hv_star,
    ← WithZero.exp_add, ← WithZero.exp_add]
  congr 1
  rw [hmult_star I hI, hmult_star J hJ] at hmult_eq
  omega

end TowerDatum

/-! ## Section 5: Full-`Aut(ℂ)` conjugate modulus of `vacuumRoot` -/

section VacuumRoot

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- **Full-`Aut(ℂ)` invariance of `‖σ (chiFin x)‖`:**
For EVERY `σ : ℂ ≃+* ℂ` (NOT restricted to `Gal(ℂ/K)`!) and every finite idele `x : (𝔸f E)ˣ`,
`‖σ (chiFin x)‖ = ‖chiFin x‖`. -/
lemma norm_map_chiFin_eq (σ : ℂ ≃+* ℂ) (x : (𝔸f E)ˣ) :
    ‖σ (chiFin x)‖ = ‖chiFin x‖ := by
  obtain ⟨k, hk_pos, y, -, hy⟩ := WeilData.exists_chiFin_pow_eq_prod x
  have h_sq_eq : ‖σ (chiFin x)‖ ^ (2 * k) = ‖chiFin x‖ ^ (2 * k) := by
    have hpow (τ : ℂ ≃+* ℂ) :
        ‖τ (chiFin x)‖ ^ (2 * k) = |(Algebra.norm ℚ (starRingEnd E y : E) : ℝ)| := by
      have h1 : ‖τ (chiFin x)‖ ^ (2 * k) = ‖τ (chiFin x ^ k)‖ ^ 2 := by
        rw [map_pow, norm_pow, ← pow_mul, mul_comm 2 k]
      rw [h1, hy, map_prod, norm_prod, ← Finset.prod_pow]
      have hprod : ∏ v : InfinitePlace E, ‖τ (Φ v (starRingEnd E y))‖ ^ 2 =
          ∏ ρ : E →+* ℂ, ‖ρ (starRingEnd E y)‖ := by
        rw [Variety.prod_embeddings_eq_prod_pairs]
        let e := CMTypeDatum.placeEquiv (E := E) τ
        rw [← Fintype.prod_equiv e (fun v ↦ ‖τ (Φ v (starRingEnd E y))‖ ^ 2)
          (fun w ↦ ‖Φ w (starRingEnd E y)‖ * ‖(star (Φ w)) (starRingEnd E y)‖) fun v ↦ ?_]
        have hmk : InfinitePlace.mk ((τ : ℂ →+* ℂ).comp (Φ v)) = e v := by
          rw [← CMTypeDatum.placeMap_mk, mk_Φ]
          rfl
        have hnorm_eq : ‖τ (Φ v (starRingEnd E y))‖ = ‖Φ (e v) (starRingEnd E y)‖ := by
          have h1' : InfinitePlace.mk ((τ : ℂ →+* ℂ).comp (Φ v)) (starRingEnd E y) =
              ‖τ (Φ v (starRingEnd E y))‖ := rfl
          have h2' : (e v) (starRingEnd E y) = ‖Φ (e v) (starRingEnd E y)‖ := by
            rw [← InfinitePlace.apply, mk_Φ]
          rw [← h1', hmk, h2']
        have hstar_norm : ‖(star (Φ (e v))) (starRingEnd E y)‖ = ‖Φ (e v) (starRingEnd E y)‖ := by
          simp
        rw [hnorm_eq, hstar_norm, sq]
      rw [hprod]
      have hnorm_Q : (Algebra.norm ℚ (starRingEnd E y : E) : ℂ) =
          ∏ ρ : E →+* ℂ, ρ (starRingEnd E y) := by
        have h1 := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := E) (E := ℂ) (starRingEnd E y)
        let eHom : (E →ₐ[ℚ] ℂ) ≃ (E →+* ℂ) :=
          { toFun := AlgHom.toRingHom
            invFun := RingHom.toRatAlgHom
            left_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl
            right_inv := fun _ ↦ RingHom.ext fun _ ↦ rfl }
        simpa using h1.trans (Fintype.prod_equiv eHom (fun σ ↦ σ (starRingEnd E y))
          (fun ρ ↦ ρ (starRingEnd E y)) (fun _ ↦ rfl))
      have hnorm_abs : |(Algebra.norm ℚ (starRingEnd E y : E) : ℝ)| =
          ‖(Algebra.norm ℚ (starRingEnd E y : E) : ℂ)‖ := by
        rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_abs, hnorm_Q, norm_prod]
    rw [hpow σ, ← hpow (RingEquiv.refl ℂ)]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega)).1 h_sq_eq

/-- A chosen `f`-th root of `(chiFin α)⁻¹` (`s₀` in `WeilData.lean`). -/
def vacuumRoot (E : Type) [Field E] [CMType E] [WeilData E] : ℂ :=
  ((chiFin (WeilData.α (E := E)))⁻¹) ^ ((Core.numInfPlaces E : ℂ)⁻¹)

lemma vacuumRoot_pow_numInfPlaces (E : Type) [Field E] [CMType E] [WeilData E] :
    vacuumRoot E ^ Core.numInfPlaces E = (chiFin (WeilData.α (E := E)))⁻¹ := by
  rw [vacuumRoot, Complex.cpow_nat_inv_pow _ Fintype.card_ne_zero]

/-- Exact finite-idele module of `WeilData.α`:
`finIdeleAbs α ^ 2 = |N_{E/ℚ}(j)| * |discr E|`. -/
lemma finIdeleAbs_alpha_sq :
    finIdeleAbs (WeilData.α (E := E)) ^ 2 =
      |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| * |(NumberField.discr E : ℝ)| := by
  classical
  let jU : Eˣ := Units.mk0 (WeilData.j (E := E)) WeilData.j_ne_zero
  let x : (𝔸f E)ˣ := principalIdele jU * WeilData.α * star WeilData.α
  have hx_lhs : finIdeleAbs x =
      |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)|⁻¹ * finIdeleAbs (WeilData.α (E := E)) ^ 2 := by
    have hstar : finIdeleAbs (star (WeilData.α (E := E))) = finIdeleAbs (WeilData.α (E := E)) := by
      change ideleAbs (finIdeleIncl (star (WeilData.α (E := E)))) = _
      have hfin : finIdeleIncl (star (WeilData.α (E := E))) =
          star (finIdeleIncl (WeilData.α (E := E))) := by
        ext1
        exact Prod.ext (by ext v; simp [finIdeleIncl]) (by rfl)
      rw [hfin, ideleAbs_star]
      rfl
    have habs : ((|(Algebra.norm ℚ (WeilData.j (E := E)))|⁻¹ : ℚ) : ℝ) =
        |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)|⁻¹ := by
      rw [Rat.cast_inv, Rat.cast_abs]
    simp only [x, map_mul, finIdeleAbs_principalIdele, jU, Units.val_mk0, hstar, sq, mul_assoc, habs]
  have hx_rhs : finIdeleAbs x = |(NumberField.discr E : ℝ)| := by
    rw [finIdeleAbs_apply]
    have hnorm_w (w : FinPlace E) :
        ‖x.val w‖ = (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ) := by
      have hx_ne : x.val w ≠ 0 := by
        intro h0
        have h1 : x.val w * x⁻¹.val w = 1 := by
          rw [← IsDedekindDomain.FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel]; rfl
        rw [h0, zero_mul] at h1
        exact zero_ne_one h1
      rw [norm_locField_eq_q_zpow hx_ne,
        show Valued.v (x.val w) =
          WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ) from
          WeilData.self_dual w,
        WithZero.log_exp]
    simp_rw [hnorm_w]
    have hD_ne : differentIdeal ℤ (𝓞 E) ≠ ⊥ := differentIdeal_ne_bot
    let S : Finset (FinPlace E) := (finite_factors hD_ne).toFinset
    have hsupp : Function.mulSupport
        (fun w : FinPlace E ↦ (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) ⊆
        (S : Set (FinPlace E)) := by
      intro w hw
      simp only [Function.mem_mulSupport] at hw
      simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset]
      by_contra hnot
      have h0 : multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) = 0 :=
        multiplicity_eq_zero_of_not_dvd hnot
      simp [h0] at hw
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    have hprod_nat : ∏ w ∈ S, w.q ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) =
        Ideal.absNorm (differentIdeal ℤ (𝓞 E)) := by
      have hfac : differentIdeal ℤ (𝓞 E) =
          ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) := by
        have hnf := associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hD_ne)
        conv_lhs => rw [← hnf, multiset_prod_eq_prod_toFinset_pow]
        let f : {I // I ∈ (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 E))).toFinset} →
            FinPlace E := fun ⟨I, hI⟩ ↦
          ⟨I, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor I
            (Multiset.mem_toFinset.1 hI)),
            (UniqueFactorizationMonoid.prime_of_normalized_factor I
              (Multiset.mem_toFinset.1 hI)).ne_zero⟩
        have hS_eq : S = (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 E))).toFinset.attach.map
            ⟨f, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg asIdeal h)⟩ := by
          ext w
          simp only [S, Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists, f]
          constructor
          · intro hdvd
            obtain ⟨I, hI, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
              hD_ne (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible hdvd
            exact ⟨I, Multiset.mem_toFinset.2 hI, by ext1; exact associated_iff_eq.mp hassoc.symm⟩
          · rintro ⟨I, hI, rfl⟩
            exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hI)
        rw [hS_eq, Finset.prod_map, ← Finset.prod_attach]
        refine Finset.prod_congr rfl fun ⟨I, hI⟩ _ ↦ ?_
        have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor I
          (Multiset.mem_toFinset.1 hI)
        have hmc : multiplicity I (differentIdeal ℤ (𝓞 E)) =
            Multiset.count (normalize I)
              (UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 E))) :=
          UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hprime.irreducible
        rw [normalize_eq] at hmc
        exact congrArg (I ^ ·) hmc.symm
      conv_rhs => rw [hfac, map_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [map_pow]
    have hcast : (∏ w ∈ S, (w.q : ℝ) ^ (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)) =
        ((∏ w ∈ S, w.q ^ multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℕ) : ℝ) := by
      simp [zpow_natCast]
    have hd : ((NumberField.discr E).natAbs : ℝ) = |(NumberField.discr E : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hcast, hprod_nat, NumberField.absNorm_differentIdeal E, hd]
  have hj_norm_ne : |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| ≠ 0 := by
    rw [abs_ne_zero, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff (R := ℚ)).2 WeilData.j_ne_zero
  have hcomb : |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)|⁻¹ *
      finIdeleAbs (WeilData.α (E := E)) ^ 2 = |(NumberField.discr E : ℝ)| :=
    hx_lhs.symm.trans hx_rhs
  have hmul := congrArg (|(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| * ·) hcomb
  simpa [mul_assoc, mul_inv_cancel_left₀ hj_norm_ne] using hmul

/-- **Full-`Aut(ℂ)` conjugate modulus of `vacuumRoot`:**
For EVERY `σ : ℂ ≃+* ℂ` (dropping `Gal(ℂ/K)` completely!),
`‖σ (vacuumRoot E)‖ ^ 2 = rootDiscr E * |N_{E/ℚ}(j)| ^ (1 / (2f))`. -/
lemma norm_map_vacuumRoot_sq (σ : ℂ ≃+* ℂ) :
    ‖σ (vacuumRoot E)‖ ^ 2 =
      rootDiscr E * |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| ^
        ((1 : ℝ) / (2 * Core.numInfPlaces E)) := by
  set f : ℕ := Core.numInfPlaces E with hf
  have hf_pos : 0 < f := by
    have : Nonempty (InfinitePlace E) := inferInstance
    exact Fintype.card_pos
  have hf_real : (0 : ℝ) < f := Nat.cast_pos.2 hf_pos
  have hj_pos : 0 < |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| := by
    rw [abs_pos, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff (R := ℚ)).2 WeilData.j_ne_zero
  have h_rd_pos : 0 < rootDiscr E := rootDiscr_pos E
  have h_rhs_nonneg : 0 ≤ rootDiscr E * |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| ^
      ((1 : ℝ) / (2 * (f : ℝ))) :=
    mul_nonneg h_rd_pos.le (Real.rpow_nonneg hj_pos.le _)
  rw [← pow_left_inj₀ (n := f) (sq_nonneg _) h_rhs_nonneg hf_pos.ne']
  have h_lhs : (‖σ (vacuumRoot E)‖ ^ 2) ^ f = finIdeleAbs (WeilData.α (E := E)) := by
    rw [pow_right_comm, ← norm_pow, ← map_pow, vacuumRoot_pow_numInfPlaces, map_inv₀,
      _root_.norm_inv, norm_map_chiFin_eq σ, inv_pow]
    simp [chiFin, chiAdelic, Circle.norm_coe, finIdeleAbs, ideleAbs_nonneg_and_ne_zero]
  rw [h_lhs]
  have hfin_nonneg : 0 ≤ finIdeleAbs (WeilData.α (E := E)) := ideleAbs_pos.le
  refine (pow_left_inj₀ hfin_nonneg (pow_nonneg h_rhs_nonneg f) two_ne_zero).1 ?_
  rw [finIdeleAbs_alpha_sq, abs_discr_eq_rootDiscr_pow, mul_pow, mul_pow]
  have hrpow : ((|(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| ^
      ((1 : ℝ) / (2 * (f : ℝ)))) ^ f) ^ 2 =
      |(Algebra.norm ℚ (WeilData.j (E := E)) : ℝ)| := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]
    have hexp : (1 : ℝ) / (2 * (f : ℝ)) * ((f * 2 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp [hf_real.ne']
    rw [hexp, Real.rpow_one]
  rw [hrpow, mul_comm]

end VacuumRoot

end New.Tower
