module

public import Lib.BrumerStark.LayerFields
public import Lib.ClassField.Global.ExistenceTheorem
public import Lib.Cyclotomic.OddSha
public import Lib.GaloisRep.Main.SelmerModules
import Lib.ClassField.GaloisCohomology.TameSelmerCocycles
import Mathlib.Data.Nat.Log

/-!
# General Non-Abelian Detecting Points and Layer-Field Descent

Provides:
1. `New.General.exists_detecting_points_cocycles_general`: for ANY CM number field `E`
   and ANY prime `ℓ`, a finite detecting set `s : Finset Gal(New.Ω / E)` of size
   `≤ (ℓ - 1) + Nat.log2 (classNumber (E(μ_ℓ)) * ℓ ^ (3 * [E(μ_ℓ) : ℚ]))` detecting all
   `selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ n : O))`.
2. `Lib.BrumerStark.exists_detecting_points_dyadic`: sharpened `ℓ = 2` detecting set of size
   `≤ Nat.log2 (classNumber E) + 3 * [E : ℚ]` (using `K = E` directly).
3. `Lib.BrumerStark.finite_shaOdd`: unconditional finiteness of `shaOdd ℓ E O e ν`.
4. `Lib.BrumerStark.exists_layer_unramified_descend`: compactness descent showing there is ONE
   layer `b ≥ max b₀ ν` on which EVERY `z ∈ shaOdd ℓ E O e ν` (`e ≥ 1`) restricts to a locally
   constant, **everywhere-unramified**, `Gal(H_b / F)`-equivariant additive homomorphism
   `Gal(New.Ω / H_b) →+ QuotSpan (ℓ ^ ν : O)`.
5. `Lib.BrumerStark.two_mul_smul_eq_zero_of_layer_ann` and `eq_zero_of_layer_eq_zero_of_odd`:
   lifting annihilation / vanishing from `Gal(New.Ω / H_b)` back to `Gal(New.Ω / E)`.
-/

@[expose] public section

noncomputable section

open NumberField New New.Selmer New.OddPart
open scoped NumberField Matrix.Module Pointwise

namespace Lib.BrumerStark

/-! ### Part 1: Restriction `Gal(Ω/H_b) →* Gal(Ω/E)` and conjugations -/

/-- Canonical restriction embedding `Gal(Ω / layerField ℓ E b) →* Gal(Ω / E)`. -/
def layerGalRestrict (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E] (b : ℕ) :
    Gal(New.Ω/layerField ℓ E b) →* Gal(New.Ω/E) :=
  AlgEquiv.restrictScalarsHom E

lemma layerGalRestrict_apply (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E]
    (b : ℕ) (x : Gal(New.Ω/layerField ℓ E b)) (y : New.Ω) :
    layerGalRestrict ℓ b x y = x y := rfl

lemma layerGalRestrict_injective (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] (b : ℕ) :
    Function.Injective (layerGalRestrict ℓ (E := E) b) := fun _ _ h ↦
  AlgEquiv.ext fun y ↦ AlgEquiv.congr_fun h y

lemma continuous_layerGalRestrict (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] (b : ℕ) :
    Continuous (layerGalRestrict ℓ (E := E) b) :=
  continuous_of_equivariant_emb (1 : New.Ω →+* New.Ω) fun _ _ ↦ rfl

lemma mem_range_layerGalRestrict_iff (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] (b : ℕ) (g : Gal(New.Ω/E)) :
    g ∈ (layerGalRestrict ℓ (E := E) b).range ↔
      cyclotomicCharMod New.Ω (ℓ ^ b) g = 1 := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  constructor
  · rintro ⟨x, rfl⟩
    have h1 : (cyclotomicCharMod New.Ω (ℓ ^ b) (layerGalRestrict ℓ b x) : ZMod (ℓ ^ b)) =
        ((1 : ℕ) : ZMod (ℓ ^ b)) :=
      cyclotomicCharMod_eq_iff.mpr fun ζ hζ ↦ by
        have hmem : ζ ∈ layerField ℓ E b := IntermediateField.subset_adjoin E _ hζ
        have hfix : x ζ = ζ := x.commutes ⟨ζ, hmem⟩
        simpa [layerGalRestrict_apply] using hfix
    exact Units.ext (by simpa only [Units.val_one, Nat.cast_one] using h1)
  · intro hg
    let x : Gal(New.Ω/layerField ℓ E b) :=
      { g.toRingEquiv with
        commutes' := fun ⟨a, ha⟩ ↦ by
          change g a = a
          have hle : layerField ℓ E b ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
            rw [layerField, IntermediateField.adjoin_le_iff]
            intro ζ hζ
            rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
            rintro _ ⟨k, rfl⟩
            change (g ^ k) • ζ = ζ
            have h1 : g • ζ = ζ := by
              have hs := smul_eq_pow_cyclotomicCharMod (N := ℓ ^ b) g hζ
              rw [hg] at hs
              have : (1 : (ZMod (ℓ ^ b))ˣ).val = (1 : ZMod (ℓ ^ b)) := rfl
              rcases eq_or_ne (ℓ ^ b) 1 with h1' | hne1
              · have hζ1 : ζ = 1 := by simpa [h1'] using hζ
                simp [hζ1]
              · have : Fact (1 < ℓ ^ b) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne _, hne1⟩⟩
                simpa [this, ZMod.val_one] using hs
            have hpow : ∀ n : ℕ, (g ^ n) • ζ = ζ := fun n ↦ by
              induction n with
              | zero => simp
              | succ n ih => rw [pow_succ', mul_smul, ih, h1]
            have hinv : g⁻¹ • ζ = ζ := by
              calc g⁻¹ • ζ = g⁻¹ • (g • ζ) := by rw [h1]
                _ = ζ := inv_smul_smul g ζ
            cases k with
            | ofNat n => exact hpow n
            | negSucc n =>
              rw [zpow_negSucc]
              have hinv_pow : ∀ m : ℕ, (g ^ m)⁻¹ • ζ = ζ := fun m ↦ by
                induction m with
                | zero => simp
                | succ m ih => rw [pow_succ, mul_inv_rev, mul_smul, ih, hinv]
              exact hinv_pow (n + 1)
          exact hle ha ⟨g, Subgroup.mem_zpowers g⟩ }
    exact ⟨x, AlgEquiv.ext fun _ ↦ rfl⟩

lemma cyclotomicChar_conjGal (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] [IsCMField E] (g : Gal(New.Ω/E)) :
    cyclotomicChar New.Ω ℓ (conjGal g) = cyclotomicChar New.Ω ℓ g := by
  symm
  refine cyclotomicChar_eq_of_equivariant ℓ (j := cmConj.toRingHom) fun x ↦ ?_
  change cmConj (g x) = cmConj (g (cmConj (cmConj x)))
  rw [cmConj_cmConj]

lemma mem_range_conjInLayer (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] (b : ℕ) (g : Gal(New.Ω/E)) (x : Gal(New.Ω/layerField ℓ E b)) :
    g * layerGalRestrict ℓ b x * g⁻¹ ∈ (layerGalRestrict ℓ (E := E) b).range := by
  rw [mem_range_layerGalRestrict_iff]
  have hx : cyclotomicCharMod New.Ω (ℓ ^ b) (layerGalRestrict ℓ b x) = 1 :=
    (mem_range_layerGalRestrict_iff ℓ b _).mp ⟨x, rfl⟩
  rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]

/-- Conjugating `x ∈ Gal(Ω/H_b)` by `g ∈ Gal(Ω/E)` remains in `Gal(Ω/H_b)`. -/
def conjInLayer (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E] (b : ℕ)
    (g : Gal(New.Ω/E)) (x : Gal(New.Ω/layerField ℓ E b)) : Gal(New.Ω/layerField ℓ E b) :=
  (mem_range_conjInLayer ℓ b g x).choose

@[simp]
lemma layerGalRestrict_conjInLayer (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] (b : ℕ) (g : Gal(New.Ω/E)) (x : Gal(New.Ω/layerField ℓ E b)) :
    layerGalRestrict ℓ b (conjInLayer ℓ b g x) = g * layerGalRestrict ℓ b x * g⁻¹ :=
  (mem_range_conjInLayer ℓ b g x).choose_spec

lemma mem_range_conjGalLayer (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] [IsCMField E] (b : ℕ) (x : Gal(New.Ω/layerField ℓ E b)) :
    conjGal (layerGalRestrict ℓ b x) ∈ (layerGalRestrict ℓ (E := E) b).range := by
  rw [mem_range_layerGalRestrict_iff, cyclotomicCharMod_prime_pow_eq, MonoidHom.comp_apply,
    cyclotomicChar_conjGal, ← MonoidHom.comp_apply, ← cyclotomicCharMod_prime_pow_eq]
  exact (mem_range_layerGalRestrict_iff ℓ b _).mp ⟨x, rfl⟩

/-- Conjugating `x ∈ Gal(Ω/H_b)` by `New.cmConj` remains in `Gal(Ω/H_b)`. -/
def conjGalLayer (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    (b : ℕ) (x : Gal(New.Ω/layerField ℓ E b)) : Gal(New.Ω/layerField ℓ E b) :=
  (mem_range_conjGalLayer ℓ b x).choose

@[simp]
lemma layerGalRestrict_conjGalLayer (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E]
    [EmbeddedNumberField E] [IsCMField E] (b : ℕ) (x : Gal(New.Ω/layerField ℓ E b)) :
    layerGalRestrict ℓ b (conjGalLayer ℓ b x) = conjGal (layerGalRestrict ℓ b x) :=
  (mem_range_conjGalLayer ℓ b x).choose_spec

/-! ### Part 2: Triviality of `tateTwist` on `ℓ^r`-torsion over `ker (cyclotomicCharMod (ℓ^r))` -/

lemma tateTwist_smul_eq_self_of_cyclotomicCharMod_eq_one
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {B : Type*} [AddCommGroup B] [Module O B]
    {r e : ℕ} {g : Gal(New.Ω/E)} (hg : cyclotomicCharMod New.Ω (ℓ ^ r) g = 1)
    {y : Unit → B} (hy : ℓ ^ r • y = 0) :
    tateTwist ℓ E O e g • y = y := by
  have hg_inv : cyclotomicCharMod New.Ω (ℓ ^ r) g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  have hdvd1 : (ℓ : ℤ_[ℓ]) ^ r ∣ (cyclotomicChar New.Ω ℓ g⁻¹).val - 1 := by
    have h1 := (pow_dvd_cyclotomicChar_sub_iff (q := 1) r).mpr
      (by rw [hg_inv, Units.val_one, Nat.cast_one])
    rwa [Nat.cast_one] at h1
  have hdvd_pow : (ℓ : ℤ_[ℓ]) ^ r ∣ (cyclotomicChar New.Ω ℓ g⁻¹).val ^ e - 1 := by
    have hsub := sub_dvd_pow_sub_pow (cyclotomicChar New.Ω ℓ g⁻¹).val 1 e
    rw [one_pow] at hsub
    exact hdvd1.trans hsub
  obtain ⟨c, hc⟩ := hdvd_pow
  have hO : (cyclotomicInv ℓ E O g ^ e) - 1 = (ℓ : O) ^ r * algebraMap ℤ_[ℓ] O c := by
    have h1 := congrArg (algebraMap ℤ_[ℓ] O) hc
    simp only [map_sub, map_pow, map_one, map_mul, map_natCast] at h1
    have hinv_eq : cyclotomicInv ℓ E O g = algebraMap ℤ_[ℓ] O (cyclotomicChar New.Ω ℓ g⁻¹).val := by
      simp [cyclotomicInv, cyclotomicCharIn, map_inv]
    rw [hinv_eq]
    exact h1
  ext u
  change (Matrix.scalar Unit (cyclotomicInv ℓ E O g ^ e) • y) u = y u
  have hmat : (Matrix.scalar Unit (cyclotomicInv ℓ E O g ^ e) • y) u =
      (cyclotomicInv ℓ E O g ^ e) • y u := by simp
  rw [hmat, ← sub_eq_zero]
  conv_lhs => rhs; rw [← one_smul O (y u)]
  rw [← sub_smul, hO, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hyu : ℓ ^ r • y u = 0 := congrFun hy u
  rw [smul_comm, hyu, smul_zero]

/-! ### Part 3: General Detecting Points and Sharp Dyadic Detecting Points -/

/-- **General non-abelian cocycle detecting points**:
for ANY CM number field `E` and ANY prime `ℓ`, there is a finite set `s : Finset Gal(New.Ω / E)`
of size at most `(ℓ - 1) + Nat.log2 (classNumber (E(μ_ℓ)) * ℓ ^ (3 * [E(μ_ℓ) : ℚ]))` that detects
every `z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ n : O))`
uniformly across all `O`, `n`, and `e`. -/
theorem _root_.New.General.exists_detecting_points_cocycles_general
    (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    (ℓ : ℕ) [ThePrime ℓ] :
    ∃ s : Finset Gal(New.Ω/E),
      s.card ≤ (ℓ - 1) + Nat.log2 (classNumber (layerField ℓ E 1) *
        ℓ ^ (3 * Module.finrank ℚ (layerField ℓ E 1))) ∧
      ∀ {O : Type} [CommRing O] [PadicIntegerRing O ℓ] {n e : ℕ},
        ∀ z ∈ selmerModule (tateTwist ℓ E O e) (placesDividing E ℓ) ∅ (QuotSpan (ℓ ^ n : O)),
          (∀ g ∈ s, z g = 0) → z = 0 := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let K := layerField ℓ E 1
  let r : Gal(New.Ω/K) →* Gal(New.Ω/E) := layerGalRestrict ℓ 1
  let f : Gal(New.Ω/E) →* (ZMod ℓ)ˣ := cyclotomicCharMod New.Ω ℓ
  obtain ⟨ι, hι, b, m, hm, h_dvd, h_detect⟩ :=
    exists_detecting_points_hom Gal(New.Ω/K) (placesDividing K ℓ) ℓ
      (index_idelesPowAt_ne_zero_and_le ℓ (placesDividing K ℓ)).1
  refine ⟨Finset.image (Sum.elim (Function.invFun f) (r ∘ b)) Finset.univ, ?_, ?_⟩
  · -- Cardinality bound
    have hcard_idx : (idelesPowAt (placesDividing K ℓ) ℓ).index ≤
        ℓ ^ (3 * Module.finrank ℚ K) := by
      refine (index_idelesPowAt_ne_zero_and_le ℓ (placesDividing K ℓ)).2.trans ?_
      refine Nat.pow_le_pow_right hℓ.pos ?_
      have hnc := ncard_placesDividing_le_finrank K ℓ
      omega
    have hpow_le : 2 ^ Fintype.card ι ≤
        classNumber K * ℓ ^ (3 * Module.finrank ℚ K) := by
      calc 2 ^ Fintype.card ι
          ≤ ∏ i : ι, m i := Finset.pow_card_le_prod Finset.univ m 2 fun i _ ↦ hm i
        _ ≤ classNumber K * (idelesPowAt (placesDividing K ℓ) ℓ).index :=
            Nat.le_of_dvd (Nat.mul_pos (classNumber_pos K)
              (Nat.pos_of_ne_zero (index_idelesPowAt_ne_zero_and_le ℓ (placesDividing K ℓ)).1)) h_dvd
        _ ≤ classNumber K * ℓ ^ (3 * Module.finrank ℚ K) :=
            Nat.mul_le_mul_left _ hcard_idx
    have hι_le : Fintype.card ι ≤ Nat.log2 (classNumber K * ℓ ^ (3 * Module.finrank ℚ K)) :=
      (Nat.le_log2 (mul_ne_zero (classNumber_pos K).ne' (pow_ne_zero _ hℓ.ne_zero))).mpr hpow_le
    have hcard_units : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
    calc (Finset.image (Sum.elim (Function.invFun f) (r ∘ b)) Finset.univ).card
        ≤ (Finset.univ : Finset ((ZMod ℓ)ˣ ⊕ ι)).card := Finset.card_image_le
      _ = Fintype.card (ZMod ℓ)ˣ + Fintype.card ι := by simp
      _ ≤ (ℓ - 1) + Nat.log2 (classNumber K * ℓ ^ (3 * Module.finrank ℚ K)) := by omega
  · -- Detection by induction on `k` with `ℓ^k • z = 0`
    intro O _ _ n e z hz h_zero
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ℓ ^ k • z = 0 :=
      ⟨n, funext₂ fun g i ↦ nsmul_quot_eq_zero dvd_rfl (z g i)⟩
    induction k generalizing z with
    | zero => simpa using hk
    | succ k ih =>
      have h_kill : ℓ ^ k • ℓ • z = 0 := by rw [smul_smul, ← pow_succ, hk]
      have hℓz : ℓ • z = 0 :=
        ih _ (Submodule.smul_of_tower_mem _ ℓ hz) (fun g hg ↦ by simp [h_zero g hg]) h_kill
      obtain ⟨h_coc, h_unr, -, h_lc⟩ := mem_selmerModule_iff.mp hz
      have h_add : ∀ (x : Gal(New.Ω/K)) (g : Gal(New.Ω/E)), z (r x * g) = z (r x) + z g := by
        intro x g
        rw [h_coc]
        have hx1 : cyclotomicCharMod New.Ω (ℓ ^ 1) (r x) = 1 :=
          (mem_range_layerGalRestrict_iff ℓ 1 (r x)).mp ⟨x, rfl⟩
        have hy : ℓ ^ 1 • z g = 0 := by
          simpa only [pow_one, Pi.smul_apply, Pi.zero_apply] using congrFun hℓz g
        rw [tateTwist_smul_eq_self_of_cyclotomicCharMod_eq_one ℓ hx1 hy]
      have h_unr' : ∀ (v : FinPlace K), v ∉ placesDividing K ℓ →
          ∀ g : Gal(New.Ω/K), g ∈ inertiaGroup Gal(New.Ω/K) (placeOver v) → z (r g) = 0 := by
        intro v hv g hg
        have hv_over := v.isPlaceOver_placeOver
        let w : FinPlace E := v.below E
        have hw : IsPlaceOver (placeOver v) w := hv_over.isPlaceOver_below (K := E)
        have hw_notMem : w ∉ placesDividing E ℓ := fun h_mem ↦
          hv (hv_over.valuation_natCast_lt_one_iff.mp (hw.valuation_natCast_lt_one_iff.mpr h_mem))
        exact h_unr _ ⟨w, hw_notMem, _, hw, hg⟩
      have h_hom : IsUnramifiedTorsionHom (placesDividing K ℓ) ℓ (z ∘ r) :=
        { isLocallyConstant := h_lc.comp_continuous (continuous_layerGalRestrict ℓ 1)
          map_mul := fun x g ↦ h_add x (r g)
          nsmul_eq_zero := fun g ↦ congrFun hℓz (r g)
          unramified := h_unr' }
      have h_res : z ∘ r = 0 := (h_detect h_hom).2 fun i ↦ h_zero _ (by simp)
      ext1 g
      let c : Gal(New.Ω/E) := Function.invFun f (f g)
      have h_fc : f g = f c := (Function.invFun_eq ⟨g, rfl⟩).symm
      have hdiv : g * c⁻¹ ∈ r.range := by
        rw [mem_range_layerGalRestrict_iff]
        exact cyclotomicCharMod_eq_one_of_dvd (by rw [pow_one])
          (by change f (g * c⁻¹) = 1; rw [map_mul, map_inv, h_fc, mul_inv_cancel])
      obtain ⟨x, hx⟩ := hdiv
      have hz_x : z (r x) = 0 := congrFun h_res x
      have hz_c : z c = 0 := h_zero c (by simp [c])
      calc z g = z (r x * c) := by rw [hx, inv_mul_cancel_right]
        _ = z (r x) + z c := h_add x c
        _ = 0 := by rw [hz_x, hz_c, add_zero]

/-- Sharp `ℓ = 2` detecting points directly over `E` (size `≤ Nat.log2 (classNumber E) + 3 [E:ℚ]`),
avoiding any `E(μ_ℓ)` extension overhead. -/
theorem exists_detecting_points_dyadic
    (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E] :
    ∃ s : Finset Gal(New.Ω/E),
      s.card ≤ Nat.log2 (classNumber E) + 3 * Module.finrank ℚ E ∧
      ∀ {O : Type} [CommRing O] [PadicIntegerRing O 2] {n e : ℕ},
        ∀ z ∈ selmerModule (tateTwist 2 E O e) (placesDividing E 2) ∅ (QuotSpan (2 ^ n : O)),
          (∀ g ∈ s, z g = 0) → z = 0 := by
  classical
  let : ThePrime 2 := ⟨⟩
  obtain ⟨ι, hι, b, m, hm, h_dvd, h_detect⟩ :=
    exists_detecting_points_hom Gal(New.Ω/E) (placesDividing E 2) 2
      (index_idelesPowAt_ne_zero_and_le 2 (placesDividing E 2)).1
  refine ⟨Finset.univ.image b, ?_, ?_⟩
  · have hcard_idx : (idelesPowAt (placesDividing E 2) 2).index ≤
        2 ^ (3 * Module.finrank ℚ E) := by
      refine (index_idelesPowAt_ne_zero_and_le 2 (placesDividing E 2)).2.trans ?_
      refine Nat.pow_le_pow_right (by decide) ?_
      have hnc := ncard_placesDividing_le_finrank E 2
      omega
    have hpow_le : 2 ^ Fintype.card ι ≤ classNumber E * 2 ^ (3 * Module.finrank ℚ E) := by
      calc 2 ^ Fintype.card ι
          ≤ ∏ i : ι, m i := Finset.pow_card_le_prod Finset.univ m 2 fun i _ ↦ hm i
        _ ≤ classNumber E * (idelesPowAt (placesDividing E 2) 2).index :=
            Nat.le_of_dvd (Nat.mul_pos (classNumber_pos E)
              (Nat.pos_of_ne_zero (index_idelesPowAt_ne_zero_and_le 2 (placesDividing E 2)).1)) h_dvd
        _ ≤ classNumber E * 2 ^ (3 * Module.finrank ℚ E) :=
            Nat.mul_le_mul_left _ hcard_idx
    have hlog_le : Fintype.card ι ≤ Nat.log2 (classNumber E) + 3 * Module.finrank ℚ E := by
      have hcl_lt : classNumber E < 2 ^ (Nat.log2 (classNumber E) + 1) :=
        Nat.lt_log2_self.trans_le (by simp)
      have hlt : 2 ^ Fintype.card ι < 2 ^ (Nat.log2 (classNumber E) + 3 * Module.finrank ℚ E + 1) := by
        calc 2 ^ Fintype.card ι
            ≤ classNumber E * 2 ^ (3 * Module.finrank ℚ E) := hpow_le
          _ < 2 ^ (Nat.log2 (classNumber E) + 1) * 2 ^ (3 * Module.finrank ℚ E) :=
              Nat.mul_lt_mul_of_pos_right hcl_lt (pow_pos (by decide) _)
          _ = 2 ^ (Nat.log2 (classNumber E) + 3 * Module.finrank ℚ E + 1) := by
              rw [← pow_add]; congr 1; omega
      have := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
      omega
    exact Finset.card_image_le.trans (by simpa using hlog_le)
  · intro O _ _ n e z hz h_zero
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ k • z = 0 :=
      ⟨n, funext₂ fun g i ↦ nsmul_quot_eq_zero dvd_rfl (z g i)⟩
    induction k generalizing z with
    | zero => simpa using hk
    | succ k ih =>
      have h_kill : 2 ^ k • 2 • z = 0 := by rw [smul_smul, ← pow_succ, hk]
      have h2z : 2 • z = 0 :=
        ih _ (Submodule.smul_of_tower_mem _ 2 hz) (fun g hg ↦ by simp [h_zero g hg]) h_kill
      obtain ⟨h_coc, h_unr, -, h_lc⟩ := mem_selmerModule_iff.mp hz
      have h_hom : IsUnramifiedTorsionHom (placesDividing E 2) 2 z :=
        { isLocallyConstant := h_lc
          map_mul := fun x g ↦ by
            rw [h_coc]
            have hx1 : cyclotomicCharMod New.Ω (2 ^ 1) x = 1 :=
              cyclotomicCharMod_eq_one_of_dvd (by norm_num : 2 ^ 1 ∣ 2) (Subsingleton.elim _ _)
            have hy : 2 ^ 1 • z g = 0 := by
              simpa only [pow_one, Pi.smul_apply, Pi.zero_apply] using congrFun h2z g
            rw [tateTwist_smul_eq_self_of_cyclotomicCharMod_eq_one 2 hx1 hy]
          nsmul_eq_zero := fun g ↦ congrFun h2z g
          unramified := fun v hv g hg ↦ h_unr _ ⟨v, hv, _, v.isPlaceOver_placeOver, hg⟩ }
      exact (h_detect h_hom).2 fun i ↦ h_zero _ (Finset.mem_image_of_mem b (Finset.mem_univ i))

/-- Unconditional finiteness of `shaOdd ℓ E O e ν` for every prime `ℓ`, CM `E`, `O`, `e`, `ν`. -/
theorem finite_shaOdd (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E]
    [IsCMField E] (O : Type) [CommRing O] [PadicIntegerRing O ℓ] (e ν : ℕ) :
    Finite (shaOdd ℓ E O e ν) := by
  let : ThePrime ℓ := ⟨⟩
  obtain ⟨s, -, hdetect⟩ := New.General.exists_detecting_points_cocycles_general E ℓ
  have hℓO : ((ℓ : O) ^ ν) ≠ 0 := pow_ne_zero ν (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  have : NeZero ((ℓ : O) ^ ν) := ⟨hℓO⟩
  refine Finite.of_injective (f := fun z : shaOdd ℓ E O e ν ↦
      fun g : s ↦ z.1 g.1 ()) ?_
  intro z₁ z₂ h
  apply Subtype.ext
  have hdiff : z₁.1 - z₂.1 ∈ shaOdd ℓ E O e ν := Submodule.sub_mem _ z₁.2 z₂.2
  have h0 : z₁.1 - z₂.1 = 0 := hdetect (z₁.1 - z₂.1) (mem_shaOdd.mp hdiff).2.2 fun g hg ↦ by
    ext u
    have hu : u = () := rfl
    have hgu : z₁.1 g () = z₂.1 g () := congrFun h ⟨g, hg⟩
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, hu]
    exact hgu
  exact sub_eq_zero.mp h0

/-! ### Part 4: Uniform Everywhere-Unramified Descent to `layerField ℓ E b` -/

/-- Cocycle conjugation on `Gal(Ω/H_b)` for `b ≥ ν`: `z(g * r x * g⁻¹) = κ(g)^{-e} • z(r x)`. -/
lemma shaOdd_conj_layer (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {e ν b : ℕ} (hb : ν ≤ b)
    {z : Gal(New.Ω/E) → Unit → QuotSpan ((ℓ : O) ^ ν)}
    (hz : z ∈ shaOdd ℓ E O e ν) (g : Gal(New.Ω/E)) (x : Gal(New.Ω/layerField ℓ E b)) :
    z (layerGalRestrict ℓ b (conjInLayer ℓ b g x)) () =
      (cyclotomicInv ℓ E O g ^ e) • z (layerGalRestrict ℓ b x) () := by
  obtain ⟨-, -, hsel⟩ := mem_shaOdd.mp hz
  obtain ⟨h_coc, -, -, -⟩ := mem_selmerModule_iff.mp hsel
  have hx1 : cyclotomicCharMod New.Ω (ℓ ^ ν) (layerGalRestrict ℓ b x) = 1 := by
    have hxb : cyclotomicCharMod New.Ω (ℓ ^ b) (layerGalRestrict ℓ b x) = 1 :=
      (mem_range_layerGalRestrict_iff ℓ b _).mp ⟨x, rfl⟩
    exact cyclotomicCharMod_eq_one_of_dvd (Nat.pow_dvd_pow ℓ hb) hxb
  have h0 : z (g * g⁻¹) = 0 := by
    rw [mul_inv_cancel]
    have h1 := h_coc 1 1
    rw [mul_one, map_one, one_smul] at h1
    exact left_eq_add.mp h1
  have hinv : z g + tateTwist ℓ E O e g • z g⁻¹ = 0 := by rw [← h_coc g g⁻¹, h0]
  have hy_kill : ℓ ^ ν • z g⁻¹ = 0 := funext fun u ↦ nsmul_quot_eq_zero dvd_rfl (z g⁻¹ u)
  have htw_x : tateTwist ℓ E O e (layerGalRestrict ℓ b x) • z g⁻¹ = z g⁻¹ :=
    tateTwist_smul_eq_self_of_cyclotomicCharMod_eq_one ℓ hx1 hy_kill
  rw [layerGalRestrict_conjInLayer, mul_assoc, h_coc g (layerGalRestrict ℓ b x * g⁻¹),
    h_coc (layerGalRestrict ℓ b x) g⁻¹, htw_x, smul_add]
  have hsum : z g + (tateTwist ℓ E O e g • z (layerGalRestrict ℓ b x) +
      tateTwist ℓ E O e g • z g⁻¹) =
      tateTwist ℓ E O e g • z (layerGalRestrict ℓ b x) := by
    calc z g + (tateTwist ℓ E O e g • z (layerGalRestrict ℓ b x) + tateTwist ℓ E O e g • z g⁻¹)
        = (z g + tateTwist ℓ E O e g • z g⁻¹) + tateTwist ℓ E O e g • z (layerGalRestrict ℓ b x) := by abel
      _ = tateTwist ℓ E O e g • z (layerGalRestrict ℓ b x) := by rw [hinv, zero_add]
  rw [hsum]
  change (Matrix.scalar Unit (cyclotomicInv ℓ E O g ^ e) • z (layerGalRestrict ℓ b x)) () = _
  simp

/-- Uniform compactness descent: for `e ≥ 1` and any `b₀`, there exists ONE layer `b ≥ max b₀ ν`
such that EVERY `z ∈ shaOdd ℓ E O e ν` restricts to a locally constant, **everywhere-unramified**,
`Gal(H_b / F)`-equivariant additive homomorphism `Gal(Ω / layerField ℓ E b) →+ QuotSpan (ℓ ^ ν : O)`. -/
theorem exists_layer_unramified_descend
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    (O : Type) [CommRing O] [PadicIntegerRing O ℓ] (e ν b₀ : ℕ) (he : 1 ≤ e) :
    ∃ b : ℕ, max b₀ ν ≤ b ∧
      ∀ z : shaOdd ℓ E O e ν,
        let f : Gal(New.Ω/layerField ℓ E b) → QuotSpan ((ℓ : O) ^ ν) :=
          fun x ↦ z.1 (layerGalRestrict ℓ b x) ()
        IsLocallyConstant f ∧
        (∀ x y, f (x * y) = f x + f y) ∧
        (∀ (w : FinPlace (layerField ℓ E b)) (A : ClosurePlace), IsPlaceOver A w →
          ∀ x : Gal(New.Ω/layerField ℓ E b),
          x ∈ inertiaGroup Gal(New.Ω/layerField ℓ E b) A → f x = 0) ∧
        (∀ (g : Gal(New.Ω/E)) (x : Gal(New.Ω/layerField ℓ E b)),
          f (conjInLayer ℓ b g x) = (cyclotomicInv ℓ E O g ^ e) • f x) ∧
        (∀ x : Gal(New.Ω/layerField ℓ E b), f (conjGalLayer ℓ b x) = -(f x)) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have : Finite (shaOdd ℓ E O e ν) := finite_shaOdd ℓ E O e ν
  have : Fintype (shaOdd ℓ E O e ν) := Fintype.ofFinite (shaOdd ℓ E O e ν)
  -- Step 1: For each `z ∈ shaOdd` and `v ∈ placesDividing E ℓ`, compactness gives `b_{z,v}` such
  -- that `z` vanishes on `decompGroup Gal(Ω/E) (placeOver v) ∩ Gal(Ω/H_{b_{z,v}})`.
  have hcomp_one : ∀ (z : shaOdd ℓ E O e ν) (v : placesDividing E ℓ),
      ∃ b_zv : ℕ, ∀ y : Gal(New.Ω/E),
        y ∈ decompGroup Gal(New.Ω/E) (placeOver v.1) →
        cyclotomicCharMod New.Ω (ℓ ^ b_zv) y = 1 → z.1 y = 0 := by
    intro z v
    obtain ⟨hloc_z, -, hsel_z⟩ := mem_shaOdd.mp z.2
    obtain ⟨-, -, -, hlc_z⟩ := mem_selmerModule_iff.mp hsel_z
    by_contra hall
    push Not at hall
    let t : ℕ → Set Gal(New.Ω/E) := fun n ↦
      (decompGroup Gal(New.Ω/E) (placeOver v.1) : Set Gal(New.Ω/E)) ∩
        ((cyclotomicCharMod (Γ := Gal(New.Ω/E)) New.Ω (ℓ ^ n)).ker : Set Gal(New.Ω/E)) ∩
        {y : Gal(New.Ω/E) | z.1 y ≠ 0}
    have htd : ∀ n : ℕ, t (n + 1) ⊆ t n := fun n y ⟨⟨hd, hk⟩, hz0⟩ ↦
      ⟨⟨hd, cyclotomicCharMod_eq_one_of_dvd (Nat.pow_dvd_pow ℓ (Nat.le_succ n)) hk⟩, hz0⟩
    have htn : ∀ n : ℕ, (t n).Nonempty := fun n ↦ by
      obtain ⟨y, hy_d, hy_k, hy_nz⟩ := hall n
      exact ⟨y, ⟨hy_d, hy_k⟩, hy_nz⟩
    have htcl : ∀ n : ℕ, IsClosed (t n) := fun n ↦ by
      have h1 : IsClosed (decompGroup Gal(New.Ω/E) (placeOver v.1) : Set Gal(New.Ω/E)) :=
        isClosed_decompGroup
      have h2_open : IsOpen ((cyclotomicCharMod (Γ := Gal(New.Ω/E)) New.Ω (ℓ ^ n)).ker :
          Set Gal(New.Ω/E)) := Fact.out
      have h2 : IsClosed ((cyclotomicCharMod (Γ := Gal(New.Ω/E)) New.Ω (ℓ ^ n)).ker :
          Set Gal(New.Ω/E)) := Subgroup.isClosed_of_isOpen _ h2_open
      have h3 : IsClosed {y : Gal(New.Ω/E) | z.1 y ≠ 0} :=
        (hlc_z.isOpen_fiber 0).isClosed_compl
      exact (h1.inter h2).inter h3
    have ht0 : IsCompact (t 0) := (htcl 0).isCompact
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      t htd htn ht0 htcl
    have hy0 := Set.mem_iInter.mp hy 0
    have hyd : y ∈ decompGroup Gal(New.Ω/E) (placeOver v.1) := hy0.1.1
    have hynz : z.1 y ≠ 0 := hy0.2
    have hy_cyc : cyclotomicChar New.Ω ℓ y = 1 := by
      apply Units.ext
      refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
      have hyn : cyclotomicCharMod New.Ω (ℓ ^ n) y = 1 := (Set.mem_iInter.mp hy n).1.2
      have h1 := congrArg Units.val hyn
      rw [cyclotomicCharMod_prime_pow_eq] at h1
      simpa using h1
    have hv_val : (placeOver v.1).valuation (ℓ : New.Ω) < 1 :=
      v.1.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mpr v.2
    have hmem_loc : y ∈ shaLocalSet ℓ E e :=
      ⟨placeOver v.1, hv_val, by rw [ite_eq_right (by omega)]; exact ⟨hyd, hy_cyc⟩⟩
    exact hynz (hloc_z y hmem_loc)
  choose b_zv hb_zv using hcomp_one
  let b : ℕ := max (max b₀ ν) (Finset.univ.sup fun p : shaOdd ℓ E O e ν × placesDividing E ℓ ↦ b_zv p.1 p.2)
  have hb_ge : max b₀ ν ≤ b := le_max_left _ _
  have hb_ν : ν ≤ b := (le_max_right b₀ ν).trans hb_ge
  refine ⟨b, hb_ge, fun z ↦ ?_⟩
  obtain ⟨hloc_z, hodd_z, hsel_z⟩ := mem_shaOdd.mp z.2
  obtain ⟨h_coc, h_unr, -, h_lc⟩ := mem_selmerModule_iff.mp hsel_z
  have hlc_f : IsLocallyConstant (fun x : Gal(New.Ω/layerField ℓ E b) ↦ z.1 (layerGalRestrict ℓ b x) ()) :=
    (h_lc.comp_continuous (continuous_layerGalRestrict ℓ b)).comp (fun w ↦ w ())
  have hmul_f : ∀ x y : Gal(New.Ω/layerField ℓ E b),
      z.1 (layerGalRestrict ℓ b (x * y)) () =
        z.1 (layerGalRestrict ℓ b x) () + z.1 (layerGalRestrict ℓ b y) () := by
    intro x y
    rw [map_mul, h_coc]
    have hx1 : cyclotomicCharMod New.Ω (ℓ ^ ν) (layerGalRestrict ℓ b x) = 1 :=
      cyclotomicCharMod_eq_one_of_dvd (Nat.pow_dvd_pow ℓ hb_ν)
        ((mem_range_layerGalRestrict_iff ℓ b _).mp ⟨x, rfl⟩)
    have hy_kill : ℓ ^ ν • z.1 (layerGalRestrict ℓ b y) = 0 :=
      funext fun u ↦ nsmul_quot_eq_zero dvd_rfl _
    rw [tateTwist_smul_eq_self_of_cyclotomicCharMod_eq_one ℓ hx1 hy_kill]
    rfl
  have hunr_all : ∀ (w : FinPlace (layerField ℓ E b)) (A : ClosurePlace), IsPlaceOver A w →
      ∀ x : Gal(New.Ω/layerField ℓ E b),
      x ∈ inertiaGroup Gal(New.Ω/layerField ℓ E b) A → z.1 (layerGalRestrict ℓ b x) () = 0 := by
    intro w A hAw x hx
    let v : FinPlace E := w.below E
    have hv : IsPlaceOver A v := hAw.isPlaceOver_below (K := E)
    by_cases hv_mem : v ∈ placesDividing E ℓ
    · -- Place above `ℓ`: conjugate to `placeOver v`
      obtain ⟨g, hg⟩ := v.isPlaceOver_placeOver.exists_smul (Γ := Gal(New.Ω/E)) hv
      let y := conjInLayer ℓ b g⁻¹ x
      have hy_dec : layerGalRestrict ℓ b y ∈ decompGroup Gal(New.Ω/E) (placeOver v) := by
        rw [layerGalRestrict_conjInLayer]
        have hx_dec : layerGalRestrict ℓ b x ∈ decompGroup Gal(New.Ω/E) A := hx.mem_decompGroup
        have hc := conj_mem_decompGroup_smul (g := g⁻¹) hx_dec
        rw [← hg, ← mul_smul, inv_mul_cancel, one_smul] at hc
        exact hc
      have hy_cyc : cyclotomicCharMod New.Ω (ℓ ^ b_zv z ⟨v, hv_mem⟩) (layerGalRestrict ℓ b y) = 1 := by
        have hle : b_zv z ⟨v, hv_mem⟩ ≤ b :=
          le_max_of_le_right (Finset.le_sup (f := fun p : shaOdd ℓ E O e ν × placesDividing E ℓ ↦
            b_zv p.1 p.2) (Finset.mem_univ (z, ⟨v, hv_mem⟩)))
        exact cyclotomicCharMod_eq_one_of_dvd (Nat.pow_dvd_pow ℓ hle)
          ((mem_range_layerGalRestrict_iff ℓ b _).mp ⟨y, rfl⟩)
      have hy0 : z.1 (layerGalRestrict ℓ b y) = 0 := hb_zv z ⟨v, hv_mem⟩ _ hy_dec hy_cyc
      have hconj : conjInLayer ℓ b g y = x := by
        apply layerGalRestrict_injective ℓ b
        simp [y, mul_assoc]
      rw [← hconj, shaOdd_conj_layer ℓ hb_ν z.2 g y, hy0, Pi.zero_apply, smul_zero]
    · -- Place away from `ℓ`: `z` is already unramified outside `placesDividing E ℓ`
      have h0 : z.1 (layerGalRestrict ℓ b x) = 0 :=
        h_unr (layerGalRestrict ℓ b x) ⟨v, hv_mem, A, hv, hx⟩
      rw [h0]; rfl
  refine ⟨hlc_f, hmul_f, hunr_all, fun g x ↦ shaOdd_conj_layer ℓ hb_ν z.2 g x, fun x ↦ ?_⟩
  dsimp only
  rw [layerGalRestrict_conjGalLayer, hodd_z (by omega)]
  rfl

/-! ### Part 5: Lifting annihilation / vanishing from `Gal(Ω/H_b)` to `Gal(Ω/E)` -/

/-- If `c : O` kills the restriction of `z ∈ shaOdd ℓ E O e ν` (`e ≥ 1`) to `Gal(Ω/H_b)`, then
`2 * c` kills `z` on all of `Gal(Ω/E)`. -/
theorem two_mul_smul_eq_zero_of_layer_ann
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [EmbeddedNumberField E] [IsCMField E]
    {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {e ν b : ℕ} (he : 1 ≤ e)
    {z : Gal(New.Ω/E) → Unit → QuotSpan ((ℓ : O) ^ ν)} (hz : z ∈ shaOdd ℓ E O e ν)
    {c : O} (hc : ∀ x : Gal(New.Ω/layerField ℓ E b), c • z (layerGalRestrict ℓ b x) () = 0) :
    (2 * c) • z = 0 := by
  obtain ⟨-, hodd, hsel⟩ := mem_shaOdd.mp hz
  obtain ⟨h_coc, -, -, -⟩ := mem_selmerModule_iff.mp hsel
  ext g u
  have hmem : conjGal g * g⁻¹ ∈ (layerGalRestrict ℓ (E := E) b).range := by
    rw [mem_range_layerGalRestrict_iff, map_mul, map_inv, cyclotomicCharMod_prime_pow_eq,
      MonoidHom.comp_apply, cyclotomicChar_conjGal, ← MonoidHom.comp_apply,
      ← cyclotomicCharMod_prime_pow_eq, mul_inv_cancel]
  obtain ⟨x, hx⟩ := hmem
  have h0 : z (g * g⁻¹) = 0 := by
    rw [mul_inv_cancel]
    have h1 := h_coc 1 1
    rw [mul_one, map_one, one_smul] at h1
    exact left_eq_add.mp h1
  have hinv : tateTwist ℓ E O e g • z g⁻¹ = -z g := by
    have h1 : z g + tateTwist ℓ E O e g • z g⁻¹ = 0 := by rw [← h_coc g g⁻¹, h0]
    exact eq_neg_of_add_eq_zero_right h1
  have htw_eq : tateTwist ℓ E O e (conjGal g) = tateTwist ℓ E O e g := by
    simp [tateTwist, cyclotomicInv, cyclotomicCharIn, cyclotomicChar_conjGal]
  have hval : z (layerGalRestrict ℓ b x) = -(2 • z g) := by
    rw [hx, h_coc (conjGal g) g⁻¹, hodd (by omega) g, htw_eq, hinv, two_smul, neg_add]
  have hcz : c • z (layerGalRestrict ℓ b x) () = 0 := hc x
  rw [hval, Pi.neg_apply, Pi.smul_apply, smul_neg, neg_eq_zero] at hcz
  change (2 * c) • z g u = 0
  have hu : u = () := rfl
  rw [hu, mul_comm, mul_smul]
  simpa only [two_smul] using hcz

/-- For odd `ℓ`, `2` is a unit in `O`, so `z ∈ shaOdd ℓ E O e ν` (`e ≥ 1`) is uniquely determined
by its restriction to `Gal(Ω/H_b)`. -/
theorem eq_zero_of_layer_eq_zero_of_odd
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2) {E : Type} [Field E] [EmbeddedNumberField E]
    [IsCMField E] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] {e ν b : ℕ} (he : 1 ≤ e)
    {z : Gal(New.Ω/E) → Unit → QuotSpan ((ℓ : O) ^ ν)} (hz : z ∈ shaOdd ℓ E O e ν)
    (h0 : ∀ x : Gal(New.Ω/layerField ℓ E b), z (layerGalRestrict ℓ b x) () = 0) :
    z = 0 := by
  have hℓ : ℓ.Prime := Fact.out
  have h2z : (2 * (1 : O)) • z = 0 :=
    two_mul_smul_eq_zero_of_layer_ann ℓ he hz (c := 1) fun x ↦ by rw [one_smul, h0 x]
  rw [mul_one] at h2z
  have h2_unitZ : IsUnit ((2 : ℕ) : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (Nat.coprime_two_right.mpr ((Nat.Prime.eq_two_or_odd' hℓ).resolve_left hℓ_odd)))
  have h2_unit : IsUnit (2 : O) := by
    convert h2_unitZ.map (algebraMap ℤ_[ℓ] O)
    exact (map_ofNat _ 2).symm
  obtain ⟨u, hu⟩ := h2_unit
  calc z = (u⁻¹ : Oˣ) • ((u : O) • z) := by rw [Units.smul_def, ← mul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [hu, h2z, smul_zero]

end Lib.BrumerStark
