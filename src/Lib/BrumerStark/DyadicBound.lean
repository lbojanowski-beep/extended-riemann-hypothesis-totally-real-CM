module

public import Lib.Unformalized
public import Lib.BrumerStark.DeligneRibetPrime
public import Lib.BrumerStark.DetectingPoints
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Mathlib.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Dyadic (`ℓ = 2`) Length Bound for `shaOdd` via the Brumer–Stark Conjecture over `ℤ`

Consumes `Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary` (Brumer–Stark over
`ℤ` in class-group form on the `2`-primary part, Dasgupta–Kakde–Silliman–Wang),
`exists_universal_critVal_bound`
(`DeligneRibetPrime`), and `exists_detecting_points_dyadic` + `exists_layer_unramified_descend`
(`DetectingPoints`) to prove:

```lean
Module.length O (New.Selmer.shaOdd 2 E O e ν) ≤
  IsDiscreteValuationRing.addVal O
    ((2 ^ ((1 + padicValNat 2 Y_e) * (Nat.log2 (NumberField.classNumber E) + 3 * Module.finrank ℚ E)) : ℕ) : O)
```
for every CM number field `E` with `[New.CMFieldWithRoot5040 E]`, every `e ≥ 1`, every `ν`,
and every `[New.PadicIntegerRing O 2]`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  New New.Selmer New.OddPart New.QZ Lib.BrumerStark Lib.Iwasawa
open scoped NumberField MonoidAlgebra BigOperators Pointwise nonZeroDivisors

namespace Lib.BrumerStark

/-! ### Splitting place action and principal ideals from class-group annihilation -/

/-- Auxiliary: a degree-1 prime `P` of `H_b` (`P.q` prime) unramified over `F = E⁺` splits
completely in `H_b / F`, i.e., has trivial stabilizer under `actPlace`. -/
private lemma actPlace_eq_self_imp_one
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsGalois F H]
    (P : FinPlace H) (hPq_prime : P.q.Prime)
    (hunram : Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal)
    (σ : H ≃ₐ[F] H) (hfix : actPlace σ P = P) : σ = 1 := by
  let p : FinPlace F := P.below F
  have hP_lo : P.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have hf1 : P.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    have hpow : p.q ^ P.asIdeal.inertiaDeg (𝓞 F) = P.q :=
      p.asIdeal.absNorm_pow_inertiaDeg P.asIdeal
    rw [← hpow] at hPq_prime
    exact Nat.Prime.eq_one_of_pow hPq_prime
  have he1 : P.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr hunram
  have hcard_above : {u : FinPlace H | u.below F = p}.ncard = Module.finrank F H := by
    have hefg := P.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
    rw [he1, hf1, mul_one, mul_one] at hefg
    exact hefg
  have hact_eq_comap : ∀ τ : H ≃ₐ[F] H, actPlace τ P = P.comap (τ⁻¹ : H ≃ₐ[F] H) := fun τ ↦ by
    apply HeightOneSpectrum.ext
    rw [asIdeal_actPlace]
    change Ideal.map (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom P.asIdeal =
      Ideal.comap (RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv).toRingHom P.asIdeal
    ext x
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective
      (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom
      (RingOfIntegers.mapRingEquiv τ.toRingEquiv).surjective]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hinv : (RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv)
          ((RingOfIntegers.mapRingEquiv τ.toRingEquiv) y) = y := by
        apply Subtype.ext; change τ⁻¹ (τ (y : H)) = (y : H); exact τ.symm_apply_apply _
      change (RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv)
        ((RingOfIntegers.mapRingEquiv τ.toRingEquiv) y) ∈ P.asIdeal
      rwa [hinv]
    · intro hx
      refine ⟨(RingOfIntegers.mapRingEquiv τ⁻¹.toRingEquiv) x, hx, ?_⟩
      apply Subtype.ext; change τ (τ⁻¹ (x : H)) = (x : H); exact τ.apply_symm_apply _
  let orbit : (H ≃ₐ[F] H) → FinPlace H := fun τ ↦ P.comap τ
  have hle : Nat.card (H ≃ₐ[F] H) ≤ (Set.range orbit).ncard := by
    rw [IsGalois.card_aut_eq_finrank, ← hcard_above]
    refine Set.ncard_le_ncard (fun u hu ↦ ?_) (Set.toFinite _)
    exact FinPlace.exists_gal_comap_eq hu.symm
  have hinj : Function.Injective (Set.rangeFactorization orbit) :=
    (Set.rangeFactorization_surjective.bijective_of_nat_card_le hle).injective
  have hcomap_eq : orbit σ⁻¹ = orbit 1 := by
    dsimp only [orbit]
    rw [← hact_eq_comap σ, hfix]
    apply HeightOneSpectrum.ext
    change P.asIdeal = Ideal.comap (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom P.asIdeal
    have h1 : (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom = RingHom.id _ :=
      RingHom.ext fun _ ↦ Subtype.ext rfl
    rw [h1, Ideal.comap_id]
  have hinv1 : σ⁻¹ = 1 := hinj (Subtype.ext hcomap_eq)
  exact inv_eq_one.mp hinv1

/-- If `∏_σ (σ⁻¹ [P]) ^ n(σ) = 1` in `Cl(H)` and the primes `σ⁻¹ P` are pairwise distinct, then
`∏_σ (σ⁻¹ P) ^ n(σ) = (u)` for some `u ∈ Hˣ`: `ord_{σ⁻¹ P}(u) = n(σ)`, and `u` is a unit at every
other finite place. -/
private lemma exists_unit_of_prod_galoisActClassGroup_eq_one
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    (P : FinPlace H) (n : (H ≃ₐ[F] H) → ℤ)
    (hinj : Function.Injective fun σ : H ≃ₐ[F] H ↦ actPlace σ⁻¹ P)
    (hann : ∏ σ : H ≃ₐ[F] H, galoisActClassGroup σ⁻¹
        (ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩) ^ n σ =
          1) :
    ∃ u : Hˣ,
      (∀ w : FinPlace H, w ∉ Set.range (fun σ : H ≃ₐ[F] H ↦ actPlace σ⁻¹ P) →
        w.valuation H (u : H) = 1) ∧
      ∀ σ : H ≃ₐ[F] H, placeOrd (actPlace σ⁻¹ P) u = n σ := by
  classical
  let I : (H ≃ₐ[F] H) → (FractionalIdeal (𝓞 H)⁰ H)ˣ := fun σ ↦
    FractionalIdeal.mk0 H ⟨(actPlace σ⁻¹ P).asIdeal,
      mem_nonZeroDivisors_iff_ne_zero.mpr (actPlace σ⁻¹ P).ne_bot⟩
  let J : (FractionalIdeal (𝓞 H)⁰ H)ˣ := ∏ σ, I σ ^ n σ
  have hact : ∀ σ : H ≃ₐ[F] H, galoisActClassGroup σ⁻¹
      (ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩) =
        ClassGroup.mk H (I σ) := by
    intro σ
    rw [ClassGroup.mk_mk0]
    change ClassGroup.mulEquiv _ _ = _
    rw [ClassGroup.mulEquiv_mk0]
    congr 1
    exact Subtype.ext (asIdeal_actPlace σ⁻¹ P).symm
  have hJ : ClassGroup.mk H J = 1 := by
    simp only [J, map_prod, map_zpow, ← hact]
    exact hann
  obtain ⟨a, ha⟩ := (ClassGroup.mk_eq_one_iff.mp hJ).principal
  have hJa : (J : FractionalIdeal (𝓞 H)⁰ H) = FractionalIdeal.spanSingleton (𝓞 H)⁰ a := by
    rw [← FractionalIdeal.coeToSubmodule_inj, FractionalIdeal.coeToSubmodule_spanSingleton]
    exact ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hJa
    exact J.ne_zero hJa
  -- `count_w (u) = ∑_σ Θ(σ) count_w (σ⁻¹ P)`
  have hcount : ∀ w : FinPlace H, -WithZero.log (w.valuation H a) =
      ∑ σ : H ≃ₐ[F] H, n σ * if actPlace σ⁻¹ P = w then 1 else 0 := by
    intro w
    rw [← FractionalIdeal.count_spanSingleton_eq_neg_log_valuation H w a, ← hJa]
    simp only [J, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    rw [FractionalIdeal.count_prod H w Finset.univ _ fun σ _ ↦ zpow_ne_zero _ (I σ).ne_zero]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [FractionalIdeal.count_zpow, FractionalIdeal.coe_mk0, FractionalIdeal.count_maximal]
  have hval0 : ∀ w : FinPlace H, w.valuation H a ≠ 0 := fun w ↦
    (Valuation.ne_zero_iff _).mpr ha0
  refine ⟨Units.mk0 a ha0, fun w hw ↦ ?_, fun σ ↦ ?_⟩
  · have hzero : ∑ σ : H ≃ₐ[F] H, n σ * (if actPlace σ⁻¹ P = w then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ by
        simp only [show actPlace σ⁻¹ P ≠ w from fun h ↦ hw ⟨σ, h⟩, ↓reduceIte, mul_zero]
    have hlog : WithZero.log (w.valuation H a) = 0 := by
      have := hcount w
      rw [hzero] at this
      omega
    change w.valuation H a = 1
    rw [← WithZero.exp_log (hval0 w), hlog, WithZero.exp_zero]
  · change -WithZero.log ((actPlace σ⁻¹ P).valuation H a) = n σ
    rw [hcount, Finset.sum_eq_single σ (fun τ _ hτ ↦ by
        simp only [show actPlace τ⁻¹ P ≠ actPlace σ⁻¹ P from fun h ↦ hτ (hinj h), ↓reduceIte,
          mul_zero])
      (fun h ↦ absurd (Finset.mem_univ σ) h)]
    simp

/-- **Main Dyadic (`ℓ = 2`) Length Bound for `shaOdd`**:
for any CM number field `E` with `[CMFieldWithRoot5040 E]`, `e ≥ 1`, and universal integer `Y_e`
from `exists_universal_critVal_bound`, the `O`-length of `shaOdd 2 E O e ν` is at most
`addVal O (2 ^ ((1 + padicValNat 2 Y_e) * (Nat.log2 (classNumber E) + 3 * [E : ℚ])))`. -/
theorem length_shaOdd_dyadic_le
    (E : Type) [Field E] [CMFieldWithRoot5040 E]
    (e : ℕ) (he : 1 ≤ e) {Y_e : ℕ}
    (hY : ∀ (b : ℕ) (g₀ : Gal(New.Ω/E)),
      (cyclotomicChar New.Ω 2).IsGeneratorModKer g₀ →
      let F := maximalRealSubfield E
      let H := layerField 2 E b
      let S := primesDividing F 2
      ∃ (q : HeightOneSpectrum (𝓞 F)) (p_q : ℕ)
        (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (P_e : ℚ),
        p_q.Prime ∧ (p_q : 𝓞 F) ∈ q.asIdeal ∧ Ideal.absNorm q.asIdeal = p_q ∧
        max 2 (Module.finrank ℚ H + 1) < p_q ∧ q ∉ S ∧
        (∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
          (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedHeckeLZero F H S q χ) ∧
        P_e ≠ 0 ∧ ‖(P_e : ℚ_[2])‖ ≤ 1 ∧
        padicValRat 2 P_e ≤ (padicValNat 2 Y_e : ℤ) ∧
        ‖(∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[2]) *
            ((layerEpsChar 2 b σ : ℤ) : ℚ_[2]) ^ (e + 1) *
            (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : ℚ_[2]) ^ e) - (P_e : ℚ_[2])‖ ≤
          (2 : ℝ) ^ (-(b : ℤ)))
    (O : Type) [CommRing O] [PadicIntegerRing O 2] (ν : ℕ) :
    Module.length O (shaOdd 2 E O e ν) ≤
      IsDiscreteValuationRing.addVal O
        ((2 ^ ((1 + padicValNat 2 Y_e) *
          (Nat.log2 (classNumber E) + 3 * Module.finrank ℚ E)) : ℕ) : O) := by
  classical
  let F := maximalRealSubfield E
  obtain ⟨g₀, hg₀⟩ := exists_generator_cycChar 2 E
  -- Step 1: Uniform layer `b ≥ max (padicValNat 2 Y_e + 1) ν` on which every `z ∈ shaOdd` is
  -- everywhere unramified and equivariant
  obtain ⟨b, hb_ge, hdesc⟩ :=
    exists_layer_unramified_descend 2 E O e ν (padicValNat 2 Y_e + 1) he
  have hb_ν : ν ≤ b := (le_max_right _ _).trans hb_ge
  let H := layerField 2 E b
  let S := primesDividing F 2
  obtain ⟨q, p_q, Θ_sharp, P_e, hpq, hpq_mem, -, hpq_gt, hq_notS, hΘ, hPe_ne, hPe_int,
    hPe_val, hPe_cong⟩ := hY b g₀ hg₀
  have hS_two : ∀ v ∈ S, (2 : 𝓞 F) ∈ v.asIdeal := fun v hv ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [mem_primesDividing] at hv
    exact_mod_cast hv
  have hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal :=
    fun v hv ↦ isUnramifiedIn_layerField 2 b v hv
  -- `Gal(H_b / F)` embeds in `Gal(E / F) × (ℤ / 2 ^ b)ˣ`, so it is a `2`-group
  have hG_two : IsPGroup 2 (H ≃ₐ[F] H) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hb_pos : 0 < b := lt_of_lt_of_le (Nat.succ_pos _) ((le_max_left _ _).trans hb_ge)
    have hE2 : IsPGroup 2 (E ≃ₐ[F] E) := fun τ ↦ ⟨1, by
      rcases eq_one_or_complexConj τ with rfl | rfl
      · exact one_pow _
      · rw [pow_one]
        ext x
        exact star_star x⟩
    have hU2 : IsPGroup 2 (ZMod (2 ^ b))ˣ := IsPGroup.of_card (n := b - 1) (by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow Nat.prime_two hb_pos]
      simp)
    have hprod : IsPGroup 2 ((E ≃ₐ[F] E) × (ZMod (2 ^ b))ˣ) := fun g ↦ by
      obtain ⟨m, hm⟩ := hE2 g.1
      obtain ⟨n, hn⟩ := hU2 g.2
      refine ⟨m + n, Prod.ext ?_ ?_⟩
      · rw [Prod.pow_fst, pow_add, pow_mul, hm, one_pow]
        rfl
      · rw [Prod.pow_snd, pow_add, mul_comm, pow_mul, hn, one_pow]
        rfl
    exact hprod.of_injective ((layerRestrictToE 2 b).prod (layerCycChar 2 b))
      (layerRestrictToE_prod_layerCycChar_injective 2 b)
  -- `Θ_sharp` interpolates `L_{S,{q}}(χ, 0)` in the sense of `IsSmoothedLValueAtZero`
  have hΘ' : ∀ χ : (H ≃ₐ[F] H) →* ℂˣ, IsSmoothedLValueAtZero F H S q χ
      (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) := fun χ ↦ by
    rw [hΘ χ]
    exact isSmoothedLValueAtZero_smoothedHeckeLZero F H S q hS_ram hq_notS χ
  have hq_DR : ∃ r : ℕ, r.Prime ∧ (r : 𝓞 F) ∈ q.asIdeal ∧ Module.finrank ℚ F + 1 < r :=
    ⟨p_q, hpq, hpq_mem, by
      have hfin_le : Module.finrank ℚ F ≤ Module.finrank ℚ H := by
        rw [← Module.finrank_mul_finrank ℚ F H]
        exact Nat.le_mul_of_pos_right _ Module.finrank_pos
      have hpq_H : Module.finrank ℚ H + 1 < p_q := lt_of_le_of_lt (le_max_right _ _) hpq_gt
      omega⟩
  -- Convert `P_e` to `P_e_padic : ℤ_[2]` and show `P_e_padic ∣ 2 ^ (padicValNat 2 Y_e)`
  let P_e_padic : ℤ_[2] := ⟨(P_e : ℚ_[2]), hPe_int⟩
  have hPe_dvd_pow : P_e_padic ∣ (2 : ℤ_[2]) ^ (padicValNat 2 Y_e) := by
    have hPe_val_nonneg : 0 ≤ padicValRat 2 P_e := by
      have h := (Padic.norm_le_one_iff_val_nonneg (p := 2) (x := (P_e : ℚ_[2]))).mp hPe_int
      rwa [Padic.valuation_ratCast] at h
    let v : ℕ := (padicValRat 2 P_e).toNat
    have hv_eq : (v : ℤ) = padicValRat 2 P_e := Int.toNat_of_nonneg hPe_val_nonneg
    have hv_le : v ≤ padicValNat 2 Y_e := by omega
    have hPe_neQ : (P_e : ℚ_[2]) ≠ 0 := Rat.cast_ne_zero.mpr hPe_ne
    have hnorm_div : ‖((2 : ℚ_[2]) ^ (padicValNat 2 Y_e)) / (P_e : ℚ_[2])‖ ≤ 1 := by
      rw [norm_div, norm_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) from rfl,
        Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hPe_neQ,
        Padic.valuation_ratCast, ← hv_eq, Nat.cast_ofNat, ← zpow_neg_one, ← zpow_natCast,
        ← zpow_mul, neg_one_mul, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), sub_neg_eq_add]
      have hexp : -(padicValNat 2 Y_e : ℤ) + (v : ℤ) ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by norm_num) hexp
    refine ⟨⟨((2 : ℚ_[2]) ^ (padicValNat 2 Y_e)) / (P_e : ℚ_[2]), hnorm_div⟩, ?_⟩
    apply Subtype.ext
    change ((2 : ℚ_[2]) ^ (padicValNat 2 Y_e)) = (P_e : ℚ_[2]) * (((2 : ℚ_[2]) ^ (padicValNat 2 Y_e)) / (P_e : ℚ_[2]))
    rw [mul_div_cancel₀ _ hPe_neQ]
  -- Mod-`2^b` congruence in `ℤ_[2]`
  let S_theta_Z2 : ℤ_[2] :=
    ∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℤ_[2]) *
      ((layerEpsChar 2 b σ : ℤ) : ℤ_[2]) ^ (e + 1) *
      (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : ℤ_[2]) ^ e
  have hcong_dvd : (2 : ℤ_[2]) ^ b ∣ S_theta_Z2 - P_e_padic := by
    rw [← Ideal.mem_span_singleton, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_def]
    have hcoe : ((S_theta_Z2 - P_e_padic : ℤ_[2]) : ℚ_[2]) =
        (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[2]) *
          ((layerEpsChar 2 b σ : ℤ) : ℚ_[2]) ^ (e + 1) *
          (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : ℚ_[2]) ^ e) - (P_e : ℚ_[2]) := by
      change PadicInt.Coe.ringHom (S_theta_Z2 - P_e_padic) = _
      simp only [S_theta_Z2, map_sub, map_sum, map_mul, map_pow, map_intCast, map_natCast]
      rfl
    rw [hcoe]
    exact hPe_cong
  -- Step 2: Prove `2 ^ (1 + padicValNat 2 Y_e) • z = 0` for every `z ∈ shaOdd 2 E O e ν`
  have hkill_all : ∀ z ∈ shaOdd 2 E O e ν, 2 ^ (1 + padicValNat 2 Y_e) • z = 0 := by
    intro z hz
    obtain ⟨hlc_f, hmul_f, hunr_f, hconj_f, hodd_f⟩ := hdesc ⟨z, hz⟩
    dsimp only at hmul_f hunr_f hconj_f hodd_f
    let h_b : Gal(New.Ω/H) → QuotSpan ((2 : O) ^ ν) := fun x ↦ z (layerGalRestrict 2 b x) ()
    -- First show `2 ^ (padicValNat 2 Y_e) • h_b x = 0` for every `x : Gal(Ω/H)`
    have hkill_layer : ∀ x : Gal(New.Ω/H), ((2 : O) ^ (padicValNat 2 Y_e)) • h_b x = 0 := by
      intro x
      -- Show `algebraMap ℤ_[2] O P_e_padic • h_b x = 0` by testing against all `f : QuotSpan →+ QZ`
      have hPe_kill : (algebraMap ℤ_[2] O P_e_padic) • h_b x = 0 := by
        -- Apply `New.chebotarev` on `H` to `W := {g | h_b g = h_b x}` avoiding `{P | P.q ≤ max 2 p_q}`
        let W : Set Gal(New.Ω/H) := {g : Gal(New.Ω/H) | h_b g = h_b x}
        have hW_open : IsOpen W := hlc_f.isOpen_fiber (h_b x)
        let S_excl : Set (FinPlace H) := {P : FinPlace H | P.q ≤ max 2 p_q}
        have hS_fin : S_excl.Finite :=
          Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 H) (max 2 p_q)
        obtain ⟨P, hP_not, hPq_prime, A, hAP, s₀, hs₀W, hs₀_frob, -⟩ :=
          New.chebotarev hW_open ⟨x, rfl⟩ hS_fin
        have hPq_gt : max 2 p_q < P.q := by by_contra hle; push Not at hle; exact hP_not hle
        let p : HeightOneSpectrum (𝓞 F) := P.below F
        have hp_norm : Ideal.absNorm p.asIdeal = P.q := by
          have hpow : (Ideal.absNorm p.asIdeal) ^ P.asIdeal.inertiaDeg (𝓞 F) = P.q :=
            p.asIdeal.absNorm_pow_inertiaDeg P.asIdeal
          rw [← hpow] at hPq_prime ⊢
          rw [Nat.Prime.eq_one_of_pow hPq_prime, pow_one]
        have hp_notS : p ∉ S := by
          rw [mem_primesDividing]
          intro h2p
          have h2dvd : P.q ∣ 2 := by
            have hle : Ideal.span {(2 : 𝓞 F)} ≤ p.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr h2p
            have hd := Ideal.absNorm_dvd_absNorm_of_le hle
            rw [hp_norm, show (2 : 𝓞 F) = ((2 : ℕ) : 𝓞 F) from rfl, Ideal.absNorm_span_natCast] at hd
            exact hPq_prime.dvd_of_dvd_pow hd
          have h2eq := (Nat.prime_dvd_prime_iff_eq hPq_prime Nat.prime_two).mp h2dvd
          have : 2 < P.q := lt_of_le_of_lt (le_max_left _ _) hPq_gt
          omega
        have hP_unram : Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal :=
          isUnramifiedIn_layerField 2 b p hp_notS P.asIdeal P.isPrime ⟨rfl⟩
        have hP_split : ∀ σ : H ≃ₐ[F] H, actPlace σ P = P → σ = 1 :=
          actPlace_eq_self_imp_one P hPq_prime hP_unram
        let w : (H ≃ₐ[F] H) → FinPlace H := fun σ ↦ actPlace σ⁻¹ P
        have hw_inj : Function.Injective w := fun σ₁ σ₂ h12 ↦ by
          have hact : actPlace (σ₂ * σ₁⁻¹) P = P := by
            have h1 : actPlace σ₂ (actPlace σ₁⁻¹ P) = actPlace σ₂ (actPlace σ₂⁻¹ P) :=
              congrArg (actPlace σ₂) h12
            have hcomp : ∀ (τ₁ τ₂ : H ≃ₐ[F] H) (Q : FinPlace H),
                actPlace τ₁ (actPlace τ₂ Q) = actPlace (τ₁ * τ₂) Q := fun τ₁ τ₂ Q ↦ by
              apply HeightOneSpectrum.ext
              rw [asIdeal_actPlace, asIdeal_actPlace, asIdeal_actPlace, Ideal.map_map]
              congr 1
            rw [hcomp, hcomp, mul_inv_cancel] at h1
            have h1_id : actPlace (1 : H ≃ₐ[F] H) P = P := by
              apply HeightOneSpectrum.ext
              rw [asIdeal_actPlace]
              have hid : (RingOfIntegers.mapRingEquiv (1 : H ≃ₐ[F] H).toRingEquiv).toRingHom =
                  RingHom.id _ := RingHom.ext fun _ ↦ Subtype.ext rfl
              rw [hid, Ideal.map_id]
            rwa [h1_id] at h1
          exact (mul_inv_eq_one.mp (hP_split _ hact)).symm
        -- Split the order of the class `[P]` as `2 ^ k * m` with `m` odd; Brumer–Stark over `ℤ` for
        -- the `2`-primary class `[P] ^ m`
        -- (`Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary`) gives
        -- `∏_σ (σ⁻¹ P) ^ (m Θ_sharp(σ)) = (u)` with `u` a unit away from the `σ⁻¹ P`
        let cP : ClassGroup (𝓞 H) :=
          ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr P.ne_bot⟩
        obtain ⟨k, m, hm_odd, hordP⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos cP).ne'
        have hcP : (cP ^ m) ^ (2 ^ k) = 1 := by
          rw [← pow_mul, mul_comm, ← hordP, pow_orderOf_eq_one]
        have hann := Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary F H hG_two S
          hS_two hS_ram q hq_notS hq_DR Θ_sharp hΘ' (cP ^ m) ⟨k, hcP⟩
        obtain ⟨u, hu_unit, hord_eq⟩ := exists_unit_of_prod_galoisActClassGroup_eq_one P
          (fun σ ↦ (m : ℤ) * Θ_sharp.coeff σ) hw_inj
          (by simpa only [map_pow, zpow_mul, zpow_natCast] using hann)
        -- For each `σ : Gal(H/F)`, factor `σ = c^ε * (layerRestrictE 2 b g₀)^k` and build `(w σ, A_σ, s_σ)`
        choose ε_of k_of hfac_of using fun σ : H ≃ₐ[F] H ↦
          exists_cmConj_mul_pow_layerRestrictE 2 b hg₀ σ
        let liftQ : (H ≃ₐ[F] H) → Gal(New.Ω/ℚ) := fun σ ↦
          (if ε_of σ then cmConj else 1) * (g₀.restrictScalars ℚ) ^ (k_of σ)
        have hlift_H : ∀ (σ : H ≃ₐ[F] H) (y : H), liftQ σ (y : New.Ω) = (σ y : New.Ω) := fun σ y ↦ by
          have hpow_g : ∀ (n : ℕ) (z : H), ((g₀.restrictScalars ℚ) ^ n) (z : New.Ω) =
              (((layerRestrictE 2 b g₀) ^ n) z : New.Ω) := fun n ↦ by
            induction n with
            | zero => intro z; simp
            | succ n ih =>
              intro z
              rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
              rfl
          dsimp only [liftQ]
          conv_rhs => rw [hfac_of σ]
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hpow_g]
          split_ifs
          · rw [cmConjAut_apply]; exact cmConj_algebraMap (E := H) _
          · simp
        let A_of : (H ≃ₐ[F] H) → ClosurePlace := fun σ ↦ (liftQ σ)⁻¹ • A
        have hA_over : ∀ σ : H ≃ₐ[F] H, IsPlaceOver (A_of σ) (w σ) := fun σ a ↦ by
          dsimp only [A_of, w]
          have hsm : ((liftQ σ)⁻¹ • A).valuation (algebraMap H New.Ω a) =
              ((liftQ σ)⁻¹ • A).valuation ((liftQ σ)⁻¹ • ((liftQ σ) • algebraMap H New.Ω a)) := by
            rw [inv_smul_smul]
          rw [show ((liftQ σ)⁻¹ • A).valuation (algebraMap H New.Ω a) < 1 ↔
              A.valuation ((liftQ σ) • algebraMap H New.Ω a) < 1 by
            rw [hsm]; exact smul_apply_smul_lt_one_iff (liftQ σ)⁻¹]
          have hact_a : (liftQ σ) • algebraMap H New.Ω a =
              algebraMap H New.Ω (RingOfIntegers.mapRingEquiv σ.toRingEquiv a) :=
            hlift_H σ (a : H)
          rw [hact_a, hAP (RingOfIntegers.mapRingEquiv σ.toRingEquiv a), asIdeal_actPlace,
            Ideal.mem_map_iff_of_surjective
              (RingOfIntegers.mapRingEquiv σ⁻¹.toRingEquiv).toRingHom
              (RingOfIntegers.mapRingEquiv σ⁻¹.toRingEquiv).surjective]
          constructor
          · intro ha
            refine ⟨RingOfIntegers.mapRingEquiv σ.toRingEquiv a, ha, ?_⟩
            apply Subtype.ext; change σ⁻¹ (σ (a : H)) = (a : H); exact σ.symm_apply_apply _
          · rintro ⟨y, hy, rfl⟩
            have hinv : RingOfIntegers.mapRingEquiv σ.toRingEquiv
                (RingOfIntegers.mapRingEquiv σ⁻¹.toRingEquiv y) = y := by
              apply Subtype.ext; change σ (σ⁻¹ (y : H)) = (y : H); exact σ.apply_symm_apply _
            change RingOfIntegers.mapRingEquiv σ.toRingEquiv
              (RingOfIntegers.mapRingEquiv σ⁻¹.toRingEquiv y) ∈ P.asIdeal
            rwa [hinv]
        let s_of : (H ≃ₐ[F] H) → Gal(New.Ω/H) := fun σ ↦
          { (liftQ σ)⁻¹ * s₀.restrictScalars ℚ * liftQ σ with
            commutes' := fun y ↦ by
              change (liftQ σ)⁻¹ (s₀ (liftQ σ (y : New.Ω))) = (y : New.Ω)
              rw [hlift_H σ y]
              have hs_fix : s₀ ((σ y : H) : New.Ω) = ((σ y : H) : New.Ω) := s₀.commutes (σ y)
              rw [hs_fix, ← hlift_H σ y]
              exact (liftQ σ).symm_apply_apply _ }
        have hs_frob : ∀ σ : H ≃ₐ[F] H, IsFrob (A_of σ) (w σ).q (s_of σ) := fun σ ↦ by
          have hwq : (w σ).q = P.q := by
            dsimp only [w, FinPlace.q]
            rw [Ideal.absNorm_of_ne_bot (actPlace σ⁻¹ P).ne_bot,
              Ideal.absNorm_of_ne_bot P.ne_bot, asIdeal_actPlace]
            exact Nat.card_congr
              (Ideal.quotientEquiv P.asIdeal _ (RingOfIntegers.mapRingEquiv σ⁻¹.toRingEquiv) rfl).symm.toEquiv
          rw [hwq]
          have hs₀Q : IsFrob A P.q (s₀.restrictScalars ℚ) := hs₀_frob
          have h := hs₀Q.conj (liftQ σ)⁻¹
          rw [inv_inv] at h
          exact h
        -- Evaluate `h_b (s_of σ)` explicitly!
        have h_hb_s : ∀ σ : H ≃ₐ[F] H,
            h_b (s_of σ) =
              (((layerEpsChar 2 b σ : ℤ) : O) ^ (e + 1) *
                (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : O) ^ e) • h_b x := by
          intro σ
          have h_conj_pow : ∀ (n : ℕ) (y : Gal(New.Ω/H)),
              h_b (conjInLayer 2 b ((g₀⁻¹) ^ n) y) =
                ((algebraMap ℤ_[2] O (cyclotomicChar New.Ω 2 g₀).val) ^ (n * e)) • h_b y := by
            intro n y
            dsimp only [h_b]
            rw [hconj_f ((g₀⁻¹) ^ n) y]
            congr 1
            rw [map_pow, ← pow_mul, mul_comm n e]
            congr 1
          have hs_eq : s_of σ = conjInLayer 2 b ((g₀⁻¹) ^ (k_of σ))
              (if ε_of σ then conjGalLayer 2 b s₀ else s₀) := by
            apply layerGalRestrict_injective 2 b
            rw [layerGalRestrict_conjInLayer]
            apply AlgEquiv.ext; intro y
            change (liftQ σ)⁻¹ (s₀ (liftQ σ y)) = _
            dsimp only [liftQ]
            rw [mul_inv_rev, ← inv_pow]
            have hpow_inv : (g₀⁻¹ ^ k_of σ).restrictScalars ℚ = (g₀.restrictScalars ℚ)⁻¹ ^ k_of σ :=
              map_pow (AlgEquiv.restrictScalarsHom ℚ) g₀⁻¹ (k_of σ)
            have hpow_g : (g₀ ^ k_of σ).restrictScalars ℚ = (g₀.restrictScalars ℚ) ^ k_of σ :=
              map_pow (AlgEquiv.restrictScalarsHom ℚ) g₀ (k_of σ)
            split_ifs with hε
            · rw [layerGalRestrict_conjGalLayer]
              change ((g₀.restrictScalars ℚ)⁻¹ ^ k_of σ)
                (cmConj⁻¹ (s₀ (cmConj ((g₀.restrictScalars ℚ ^ k_of σ) y)))) = _
              have hcm_inv : cmConj⁻¹ = cmConj := inv_eq_of_mul_eq_one_left isComplexConj_cmConj.mul_self
              rw [hcm_inv, ← hpow_inv, ← hpow_g]
              simp [conjGal, inv_pow, layerGalRestrict_apply]
            · simp only [inv_one, one_mul, mul_one]
              change ((g₀.restrictScalars ℚ)⁻¹ ^ k_of σ)
                (s₀ ((g₀.restrictScalars ℚ ^ k_of σ) y)) = _
              rw [← hpow_inv, ← hpow_g]
              simp [inv_pow, layerGalRestrict_apply]
          rw [hs_eq, h_conj_pow]
          have h_eps_part : h_b (if ε_of σ then conjGalLayer 2 b s₀ else s₀) =
              ((if ε_of σ then (-1 : O) else 1)) • h_b x := by
            split_ifs
            · dsimp only [h_b]
              rw [hodd_f s₀]
              change -h_b s₀ = -1 • h_b x
              rw [hs₀W, neg_one_smul]
            · rw [hs₀W, one_smul]
          rw [h_eps_part, smul_smul]
          -- Match scalars modulo `(2 : O) ^ ν`!
          have hε_val : ((layerEpsChar 2 b σ : ℤ) : O) = if ε_of σ then (-1 : O) else 1 := by
            conv_lhs => rw [hfac_of σ]
            rw [map_mul, map_pow, layerEpsChar_layerRestrictE, one_pow, mul_one]
            by_cases hε : ε_of σ = true <;> simp [hε, layerEpsChar_cmConjAut]
          have hcyc_val : (layerCycChar 2 b σ : ZMod (2 ^ b)) =
              (if ε_of σ then (-1 : ZMod (2 ^ b)) else 1) *
                (New.cyclotomicCharMod New.Ω (2 ^ b) g₀ : ZMod (2 ^ b)) ^ (k_of σ) := by
            conv_lhs => rw [hfac_of σ]
            rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
              layerCycChar_layerRestrictE]
            by_cases hε : ε_of σ = true <;> simp [hε, layerCycChar_cmConjAut]
          have hsign_cancel :
              (((if ε_of σ then (-1 : O) else 1) ^ (e + 1)) *
                ((if ε_of σ then (-1 : O) else 1) ^ e)) =
              (if ε_of σ then (-1 : O) else 1) := by
            split_ifs <;> [rw [← pow_add, show e + 1 + e = 2 * e + 1 by omega, pow_add, pow_mul];
              simp]
            norm_num
          -- Show `((layerCycChar 2 b σ).val : O) - (if ε then -1 else 1) * (κ(g₀)^k : O)` is div by `2^b`
          have hmod_O : ((2 : O) ^ b) ∣
              (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : O) -
                (if ε_of σ then (-1 : O) else 1) *
                  (algebraMap ℤ_[2] O (cyclotomicChar New.Ω 2 g₀).val) ^ (k_of σ) := by
            have hZ2 : (2 : ℤ_[2]) ^ b ∣
                (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : ℤ_[2]) -
                  (if ε_of σ then (-1 : ℤ_[2]) else 1) *
                    (cyclotomicChar New.Ω 2 g₀).val ^ (k_of σ) := by
              rw [← Ideal.mem_span_singleton, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl,
                ← PadicInt.ker_toZModPow b, RingHom.mem_ker,
                map_sub, map_natCast, ZMod.natCast_zmod_val, map_mul, map_pow, hcyc_val]
              have h1 : PadicInt.toZModPow b (cyclotomicChar New.Ω 2 g₀).val =
                  (cyclotomicCharMod New.Ω (2 ^ b) g₀ : ZMod (2 ^ b)) := by
                rw [cyclotomicCharMod_prime_pow_eq]; rfl
              rw [h1]
              split_ifs <;> simp
            obtain ⟨t, ht⟩ := hZ2
            refine ⟨algebraMap ℤ_[2] O t, ?_⟩
            have hmap := congrArg (algebraMap ℤ_[2] O) ht
            split_ifs at hmap ⊢
            · rw [map_sub, map_natCast, map_mul, map_neg, map_one, map_pow, map_mul, map_pow,
                map_ofNat] at hmap
              exact hmap
            · rw [map_sub, map_natCast, map_mul, map_one, map_pow, map_mul, map_pow,
                map_ofNat] at hmap
              exact hmap
          have hmod_pow : ((2 : O) ^ ν) ∣
              (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : O) ^ e -
                ((if ε_of σ then (-1 : O) else 1) *
                  (algebraMap ℤ_[2] O (cyclotomicChar New.Ω 2 g₀).val) ^ (k_of σ)) ^ e := by
            have hd1 : ((2 : O) ^ ν) ∣ ((2 : O) ^ b) := pow_dvd_pow (2 : O) hb_ν
            exact (hd1.trans hmod_O).trans (sub_dvd_pow_sub_pow _ _ e)
          have hkill_diff :
              ((((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : O) ^ e -
                ((if ε_of σ then (-1 : O) else 1) *
                  (algebraMap ℤ_[2] O (cyclotomicChar New.Ω 2 g₀).val) ^ (k_of σ)) ^ e) • h_b x = 0 :=
            smul_quot_eq_zero_of_dvd hmod_pow (h_b x)
          have heq_smul : (((layerCycChar 2 b σ : ZMod (2 ^ b)).val : ℕ) : O) ^ e • h_b x =
              ((if ε_of σ then (-1 : O) else 1) ^ e *
                (algebraMap ℤ_[2] O (cyclotomicChar New.Ω 2 g₀).val) ^ (k_of σ * e)) • h_b x := by
            rw [← sub_eq_zero, ← sub_smul]
            simpa only [mul_pow, ← pow_mul] using hkill_diff
          conv_rhs => rw [hε_val, mul_smul, heq_smul, ← mul_smul, ← mul_assoc, hsign_cancel]
          rw [mul_comm]
        have hmPe_kill : (algebraMap ℤ_[2] O ((m : ℤ_[2]) * P_e_padic)) • h_b x = 0 := by
          refine eq_zero_of_forall_hom_eq_zero fun f ↦ ?_
          let χ : QZChar Gal(New.Ω/H) :=
            ⟨f ∘ h_b, (hlc_f.comp f).continuous, fun u v ↦ by
              dsimp only [Function.comp_apply, h_b]
              rw [hmul_f u v, map_add]
              rfl⟩
          -- Apply `New.sum_ord_smul_frob_eq_zero` to `u ∈ Hˣ` and `χ = f ∘ h_b`!
          have hχ_tors : 2 ^ ν • χ = 0 := by
            apply Subtype.ext; funext g
            change 2 ^ ν • f (h_b g) = 0
            rw [← map_nsmul, nsmul_quot_eq_zero dvd_rfl, map_zero]
          have hχ_art : QZChar.abelianLift χ (artinMap Gal(New.Ω/H) (principalIdele u)) = 1 :=
            abelianLift_artinMap_principalIdele_eq_one χ u fun c hc ↦
              (hc.false_of_isTotallyComplex (K := H)).elim
          have hχ_unram : ∀ σ : H ≃ₐ[F] H, inertiaGroup Gal(New.Ω/H) (A_of σ) ≤ QZChar.ker χ :=
            fun σ g hg ↦ by
              change f (h_b g) = 0
              dsimp only [h_b]
              rw [hunr_f (w σ) (A_of σ) (hA_over σ) g hg, map_zero]
          have hrec := sum_ord_smul_frob_eq_zero hχ_tors hχ_art hw_inj hA_over hs_frob hχ_unram
            fun v hv ↦ Or.inl (by
              have hu_v : Valued.v (ideleAt v (principalIdele u)).val = 1 := by
                simpa [ideleAt] using hu_unit v hv
              exact (New.IsPlaceOver.artinAt_units_trivial_iff_inertiaGroup_le
                (h := v.isPlaceOver_placeOver) χ).mpr
                (fun g hg ↦ by
                  change f (h_b g) = 0
                  dsimp only [h_b]
                  rw [hunr_f v (placeOver v) v.isPlaceOver_placeOver g hg, map_zero])
                _ hu_v)
          -- Rewrite `hrec` as `f (algebraMap ℤ_[2] O (m * S_theta_Z2) • h_b x) = 0`, then pass to
          -- `m * P_e_padic`
          have hrec_f : f ((algebraMap ℤ_[2] O ((m : ℤ_[2]) * S_theta_Z2)) • h_b x) = 0 := by
            rw [← hrec]
            have hsum_eq : (algebraMap ℤ_[2] O S_theta_Z2) • h_b x =
                ∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ) • h_b (s_of σ) := by
              dsimp only [S_theta_Z2]
              rw [map_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [h_hb_s σ, map_mul, map_mul, map_pow, map_pow, map_intCast, map_intCast, map_natCast,
                mul_assoc, mul_smul, Int.cast_smul_eq_zsmul]
            rw [map_mul, map_natCast, mul_smul, hsum_eq, Nat.cast_smul_eq_nsmul, ← natCast_zsmul,
              map_zsmul, map_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [map_zsmul, smul_smul]
            change ((m : ℤ) * Θ_sharp.coeff σ) • f (h_b (s_of σ)) =
              placeOrd (actPlace σ⁻¹ P) u • f (h_b (s_of σ))
            rw [hord_eq σ]
          have hdiff_kill : (algebraMap ℤ_[2] O ((m : ℤ_[2]) * S_theta_Z2) -
              algebraMap ℤ_[2] O ((m : ℤ_[2]) * P_e_padic)) • h_b x = 0 := by
            rw [← map_sub, ← mul_sub]
            have hdvd_O : ((2 : O) ^ ν) ∣
                algebraMap ℤ_[2] O ((m : ℤ_[2]) * (S_theta_Z2 - P_e_padic)) := by
              have h1 : ((2 : O) ^ ν) ∣ ((2 : O) ^ b) := pow_dvd_pow (2 : O) hb_ν
              have h2 := map_dvd (algebraMap ℤ_[2] O) (hcong_dvd.mul_left (m : ℤ_[2]))
              rw [map_pow, map_ofNat] at h2
              exact h1.trans h2
            exact smul_quot_eq_zero_of_dvd hdvd_O (h_b x)
          have hsmul_eq : (algebraMap ℤ_[2] O ((m : ℤ_[2]) * P_e_padic)) • h_b x =
              (algebraMap ℤ_[2] O ((m : ℤ_[2]) * S_theta_Z2)) • h_b x :=
            (sub_eq_zero.mp (by rw [← sub_smul]; exact hdiff_kill)).symm
          rw [hsmul_eq, hrec_f]
        -- `m` is odd and `2 ^ ν` kills `h_b x`, so `m` can be cancelled
        obtain ⟨α, β, hαβ⟩ : IsCoprime (m : ℤ) ((2 : ℤ) ^ ν) := by
          simpa using Nat.isCoprime_iff_coprime.mpr
            (Nat.Coprime.pow_right ν (Nat.coprime_two_right.mpr hm_odd))
        have hαβO : (α : O) * (m : O) + (β : O) * (2 : O) ^ ν = 1 := by
          have h := congrArg (Int.cast : ℤ → O) hαβ
          push_cast at h
          exact h
        have hy2 : (2 : O) ^ ν • ((algebraMap ℤ_[2] O P_e_padic) • h_b x) = 0 :=
          smul_quot_eq_zero_of_dvd dvd_rfl _
        have hym : (m : O) • ((algebraMap ℤ_[2] O P_e_padic) • h_b x) = 0 := by
          rw [← hmPe_kill, smul_smul, map_mul, map_natCast]
        calc (algebraMap ℤ_[2] O P_e_padic) • h_b x
            = ((α : O) * (m : O) + (β : O) * (2 : O) ^ ν) •
                ((algebraMap ℤ_[2] O P_e_padic) • h_b x) := by rw [hαβO, one_smul]
          _ = 0 := by rw [add_smul, mul_smul, mul_smul, hym, hy2, smul_zero, smul_zero, add_zero]
      obtain ⟨c, hc⟩ := hPe_dvd_pow
      have hmap_c := congrArg (algebraMap ℤ_[2] O) hc
      simp only [map_pow, map_ofNat, map_mul] at hmap_c
      rw [hmap_c, mul_comm, mul_smul, hPe_kill, smul_zero]
    -- Lift from `Gal(Ω/H)` to `Gal(Ω/E)` via `two_mul_smul_eq_zero_of_layer_ann`
    have h2kill := two_mul_smul_eq_zero_of_layer_ann 2 he hz hkill_layer
    rw [← pow_succ'] at h2kill
    rw [add_comm 1, ← Nat.cast_smul_eq_nsmul O]
    simpa using h2kill
  -- Step 3: Apply `OddPart.length_le_of_detecting_points` with `exists_detecting_points_dyadic`
  obtain ⟨s, hs_card, hs_detect⟩ := exists_detecting_points_dyadic E
  let M_exp : ℕ := 1 + padicValNat 2 Y_e
  have hlen := OddPart.length_le_of_detecting_points
    (Z := shaOdd 2 E O e ν)
    (n := fun _ : s ↦ 2 ^ M_exp)
    (q := fun i : s ↦ i.1)
    (LinearEquiv.funUnique Unit O (QuotSpan ((2 : O) ^ ν)))
    (fun z hz i ↦ congrFun (hkill_all z hz) i.1)
    (fun z hz h0 ↦ hs_detect z (mem_shaOdd.mp hz).2.2 fun g hg ↦ h0 ⟨g, hg⟩)
  refine hlen.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  exact IsDiscreteValuationRing.addVal_le_iff_dvd.mpr
    (Nat.cast_dvd_cast (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left M_exp hs_card)))

end Lib.BrumerStark
