module

public import Lib.DeligneRibet.NotDvdAbsNorm
public import Lib.DeligneRibet.BlockDecomposition.ConeSeriesSpecialValueRational
public import Lib.DeligneRibet.BlockDecomposition.ConeZetaSpecialValueDenominatorBound
public import Lib.DeligneRibet.BlockDecomposition.RayClassPartialZetaIntegrality
public import Lib.DeligneRibet.GlobalProofs.ConeValuesNegativeIntegerRational
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Lib.DeligneRibet.GlobalProofs.RayClassGroupFiniteRepresentatives

/-!
# Shintani Abel-Value Congruence and Canonical `rayZetaVal`

Proves the key Abel-value congruence `abelValue_cong_zero` on Shintani cone evaluations,
defines the canonical rational ray-class partial-zeta value `rayZetaVal`, and proves its
ray-invariance `rayZetaVal_eq_of_rayRel`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain
open Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
  GlobalTheory.CompanionTheory.DegOneRay

namespace Lib.DeligneRibet.PadicLFunction

/-! ### Section 1: Finite-difference divisibility and simultaneous Shintani evaluation -/

lemma DL_sub {r : ℕ} (f g : (Fin r → ℕ) → ℂ) (cs : List (Fin r)) (m : Fin r → ℕ) :
    DL cs (fun x ↦ f x - g x) m = DL cs f m - DL cs g m := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    change DL cs (fun x ↦ f x - g x) (m + Pi.single c 1) - DL cs (fun x ↦ f x - g x) m =
      (DL cs f (m + Pi.single c 1) - DL cs f m) - (DL cs g (m + Pi.single c 1) - DL cs g m)
    rw [ih, ih]
    ring

lemma DL_const_mul {r : ℕ} (a : ℂ) (f : (Fin r → ℕ) → ℂ) (cs : List (Fin r)) (m : Fin r → ℕ) :
    DL cs (fun x ↦ a * f x) m = a * DL cs f m := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    change DL cs (fun x ↦ a * f x) (m + Pi.single c 1) - DL cs (fun x ↦ a * f x) m =
      a * (DL cs f (m + Pi.single c 1) - DL cs f m)
    rw [ih, ih]
    ring

lemma DL_int_mul_dvd {r : ℕ} (D : ℤ) (f : (Fin r → ℕ) → ℂ)
    (hf : ∀ m, ∃ z : ℤ, f m = ((D * z : ℤ) : ℂ)) (cs : List (Fin r)) (m : Fin r → ℕ) :
    ∃ z : ℤ, DL cs f m = ((D * z : ℤ) : ℂ) := by
  induction cs generalizing m with
  | nil => exact hf m
  | cons c cs ih =>
    obtain ⟨z₁, h₁⟩ := ih (m + Pi.single c 1)
    obtain ⟨z₂, h₂⟩ := ih m
    refine ⟨z₁ - z₂, ?_⟩
    change DL cs f (m + Pi.single c 1) - DL cs f m = ((D * (z₁ - z₂) : ℤ) : ℂ)
    rw [h₁, h₂]
    push_cast
    ring

/-- Simultaneous evaluation of a Shintani cone Abel continuation `T` at `s = 0` and `s = -p` using
a single finite-difference expansion `expansion_all_variables_int`, yielding a shared denominator
`l ^ K` and the exact congruence `(l : ℚ)^K * (q_p - c₀ * q_0) ≡ 0 (mod D)` whenever
`coneTerm a b (-p) m ≡ c₀ (mod D)` uniformly in `m`. -/
theorem abelValue_cong_zero (ι : Type) [Fintype ι] (r l : ℕ) (a : ι → Fin r → ℝ) (b : ι → ℝ)
    (w : (Fin r → ℕ) → ℚ) (hr : r ≤ Fintype.card ι) (hl : 0 < l)
    (ha : ∀ j i, 0 < a j i) (hb : ∀ j, 0 < b j) (hw : GoodWeight l w)
    (hz : ∀ m, ∃ z : ℤ, w m = z) (T : ℂ → ℂ) (hT : DifferentiableOn ℂ T {1}ᶜ)
    (hS : ∀ s : ℂ, 1 < s.re → HasSum (fun m ↦ (w m : ℂ) * coneTerm a b s m) (T s))
    (p : ℕ) (c₀ D : ℤ)
    (hp : ∀ m : Fin r → ℕ, ∃ z : ℤ, ∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p = (z : ℝ))
    (hcong : ∀ m : Fin r → ℕ, ∃ z : ℤ,
      ∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p - (c₀ : ℝ) = ((D * z : ℤ) : ℝ)) :
    ∃ (q₀ qₚ : ℚ) (K : ℕ) (z₀ zₚ z_diff : ℤ),
      T 0 = (q₀ : ℂ) ∧ T (-(p : ℂ)) = (qₚ : ℂ) ∧
      (l : ℚ) ^ K * q₀ = z₀ ∧ (l : ℚ) ^ K * qₚ = zₚ ∧
      (l : ℚ) ^ K * (qₚ - (c₀ : ℚ) * q₀) = (D * z_diff : ℤ) := by
  classical
  set N : ℕ := Fintype.card ι * (p + 1) + 2 with hN_def
  obtain ⟨Q, _, cs, u, K, hu, hcs, hK, hid⟩ :=
    Integral.expansion_all_variables_int r l N w hl hw hz
  set G : ℂ → ℂ := fun s ↦ ∑ q, ∑' m, (u q m : ℂ) * DL (cs q) (coneTerm a b s) m with hG_def
  have hG : DifferentiableOn ℂ G {s | -((p + 1 : ℕ) : ℝ) < s.re} := by
    refine DifferentiableOn.fun_sum fun q _ ↦ ?_
    exact differentiableOn_tsum_weighted_DL_halfplane ι r a b ha hb (p + 1) N (cs q) (u q)
      le_rfl (hu q) (hcs q)
  have hTG : ∀ s : ℂ, 1 < s.re → T s = G s := fun s hs ↦ by
    rw [← (hS s hs).tsum_eq]
    exact hid _ (coneTerm_summable ι r a b hr ha hb s hs)
  have hval_p : T (-(p : ℂ)) = G (-(p : ℂ)) :=
    eq_at_neg_of_eq_right (p + 1) p (Nat.lt_succ_self p) T G hT hG hTG
  have hval_0 : T 0 = G 0 := by
    have h0 := eq_at_neg_of_eq_right (p + 1) 0 (Nat.succ_pos p) T G hT hG hTG
    simpa only [Nat.cast_zero, neg_zero] using h0
  have hlQ : (l : ℚ) ^ K ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.mpr hl.ne')
  have hterm : ∀ q : Q, ∃ (r₀ rₚ : ℚ) (a₀ aₚ ad : ℤ),
      (∑' m, (u q m : ℂ) * DL (cs q) (coneTerm a b 0) m) = (r₀ : ℂ) ∧
      (∑' m, (u q m : ℂ) * DL (cs q) (coneTerm a b (-(p : ℂ))) m) = (rₚ : ℂ) ∧
      (l : ℚ) ^ K * r₀ = a₀ ∧ (l : ℚ) ^ K * rₚ = aₚ ∧
      (l : ℚ) ^ K * (rₚ - (c₀ : ℚ) * r₀) = (D * ad : ℤ) := by
    intro q
    by_cases hhigh : ∃ i : Fin r, (cs q).count i = N
    · obtain ⟨i, hi⟩ := hhigh
      have hlt_p : Fintype.card ι * p < N := by
        rw [hN_def, mul_add, mul_one]
        omega
      have hlt_0 : Fintype.card ι * 0 < N := by
        rw [mul_zero, hN_def]
        omega
      have h0_zero : ∀ m, DL (cs q) (coneTerm a b 0) m = 0 := fun m ↦ by
        have h := DL_coneTerm_neg_natCast_eq_zero ι r a b (cs q) i N 0 hi hlt_0 m
        simpa only [Nat.cast_zero, neg_zero] using h
      have hp_zero : ∀ m, DL (cs q) (coneTerm a b (-(p : ℂ))) m = 0 := fun m ↦
        DL_coneTerm_neg_natCast_eq_zero ι r a b (cs q) i N p hi hlt_p m
      refine ⟨0, 0, 0, 0, 0, ?_, ?_, by simp, by simp, by simp⟩
      · simp [h0_zero]
      · simp [hp_zero]
    · push Not at hhigh
      have hu_supp : ∀ m : Fin r → ℕ, m ≠ 0 → u q m = 0 := by
        intro m hm
        have hex : ∃ i : Fin r, m i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hm (funext hall)
        obtain ⟨i, hi⟩ := hex
        rcases hcs q i with hN | h0
        · exact absurd hN (hhigh i)
        · exact h0 m hi
      have htsum_eq : ∀ g : (Fin r → ℕ) → ℂ,
          (∑' m, (u q m : ℂ) * g m) = (u q 0 : ℂ) * g 0 := fun g ↦ by
        rw [tsum_eq_single (0 : Fin r → ℕ)]
        intro m hm
        rw [hu_supp m hm, Rat.cast_zero, zero_mul]
      obtain ⟨uZ, huZ⟩ := hK q 0
      have hcone0 : ∀ m, coneTerm a b 0 m = (1 : ℂ) := fun m ↦ by
        simp [coneTerm]
      obtain ⟨d₀, hd₀⟩ := DL_int_valued (coneTerm a b 0) (fun m ↦ ⟨1, by simp [hcone0 m]⟩) (cs q) 0
      obtain ⟨dₚ, hdₚ⟩ := DL_int_valued (coneTerm a b (-(p : ℂ))) (fun m ↦ by
        obtain ⟨z, hz'⟩ := hp m
        exact ⟨z, by rw [coneTerm_neg_nat, hz', Complex.ofReal_intCast]⟩) (cs q) 0
      have hdiff_pt : ∀ m, ∃ z : ℤ,
          coneTerm a b (-(p : ℂ)) m - (c₀ : ℂ) * coneTerm a b 0 m = ((D * z : ℤ) : ℂ) := by
        intro m
        obtain ⟨z, hz'⟩ := hcong m
        refine ⟨z, ?_⟩
        rw [coneTerm_neg_nat, hcone0 m, mul_one]
        have hC := congrArg (Complex.ofReal : ℝ → ℂ) hz'
        simpa only [Complex.ofReal_sub, Complex.ofReal_intCast] using hC
      obtain ⟨zd, hzd⟩ := DL_int_mul_dvd D
        (fun m ↦ coneTerm a b (-(p : ℂ)) m - (c₀ : ℂ) * coneTerm a b 0 m) hdiff_pt (cs q) 0
      rw [DL_sub, DL_const_mul, hdₚ, hd₀] at hzd
      have hd_rel : dₚ - c₀ * d₀ = D * zd := by
        exact_mod_cast hzd
      refine ⟨u q 0 * (d₀ : ℚ), u q 0 * (dₚ : ℚ), uZ * d₀, uZ * dₚ, uZ * zd, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htsum_eq, hd₀]
        push_cast
        rfl
      · rw [htsum_eq, hdₚ]
        push_cast
        rfl
      · rw [← mul_assoc, huZ]
        push_cast
        rfl
      · rw [← mul_assoc, huZ]
        push_cast
        rfl
      · calc (l : ℚ) ^ K * (u q 0 * (dₚ : ℚ) - (c₀ : ℚ) * (u q 0 * (d₀ : ℚ)))
            = ((l : ℚ) ^ K * u q 0) * ((dₚ - c₀ * d₀ : ℤ) : ℚ) := by push_cast; ring
          _ = (uZ : ℚ) * ((D * zd : ℤ) : ℚ) := by rw [huZ, hd_rel]
          _ = ((D * (uZ * zd) : ℤ) : ℚ) := by push_cast; ring
  choose r₀ rₚ a₀ aₚ ad hr₀ hrₚ ha₀ haₚ had using hterm
  refine ⟨∑ q, r₀ q, ∑ q, rₚ q, K, ∑ q, a₀ q, ∑ q, aₚ q, ∑ q, ad q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval_0, hG_def, Rat.cast_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hr₀ q
  · rw [hval_p, hG_def, Rat.cast_sum]
    exact Finset.sum_congr rfl fun q _ ↦ hrₚ q
  · rw [Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun q _ ↦ ha₀ q
  · rw [Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun q _ ↦ haₚ q
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun q _ ↦ had q

/-! ### Section 3: Canonical `rayZetaVal` and fiber compatibility -/

/-- Canonical meromorphic continuation of the partial zeta function of a ray class `(𝔣, 𝔞)`. -/
def canonicalRayZeta (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (𝔣 𝔞 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) : ℂ → ℂ :=
  let hfin := finRay F 𝔣 h𝔣
  let S := hfin.choose
  let hS := hfin.choose_spec
  let hex := exists_classZeta F 𝔣 h𝔣 S hS.1 hS.2.1 hS.2.2
  let Z := hex.choose
  let ha := hS.2.2 𝔞 h𝔞
  Z ⟨ha.choose, ha.choose_spec.1⟩

theorem isRayZeta_canonicalRayZeta (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (𝔣 𝔞 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) :
    IsRayZeta 𝔣 𝔞 (canonicalRayZeta F 𝔣 𝔞 h𝔣 h𝔞) := by
  unfold canonicalRayZeta
  set hfin := finRay F 𝔣 h𝔣
  set S := hfin.choose
  set hS := hfin.choose_spec
  set hex := exists_classZeta F 𝔣 h𝔣 S hS.1 hS.2.1 hS.2.2
  set Z := hex.choose
  set ha := hS.2.2 𝔞 h𝔞
  have hZ := (hex.choose_spec ⟨ha.choose, ha.choose_spec.1⟩).1
  refine ⟨hZ.1, fun s hs ↦ ?_⟩
  let e : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} ≃
      {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I ha.choose} :=
    { toFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 ha.choose_spec.2⟩
      invFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 (rayRel_symm ha.choose_spec.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.hasSum_iff (f := fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I ha.choose} ↦
    ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))).mpr (hZ.2 s hs)

theorem isRayZeta_eqOn {F : Type} [Field F] [NumberField F] {𝔣 𝔞 : Ideal (𝓞 F)}
    {Z₁ Z₂ : ℂ → ℂ} (h₁ : IsRayZeta 𝔣 𝔞 Z₁) (h₂ : IsRayZeta 𝔣 𝔞 Z₂) :
    Set.EqOn Z₁ Z₂ {1}ᶜ :=
  (isRayZeta_iff.mp h₁).eqOn (isRayZeta_iff.mp h₂)

/-- Canonical rational value `ζ_𝔣(𝔞, 1 - k) ∈ ℚ` for `k ≥ 1`. -/
def rayZetaVal (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (𝔣 𝔞 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) (k : ℕ) (hk : 1 ≤ k) : ℚ :=
  let hfin := finRay F 𝔣 h𝔣
  let S := hfin.choose
  let hS := hfin.choose_spec
  let hex := exists_classZeta F 𝔣 h𝔣 S hS.1 hS.2.1 hS.2.2
  let ha := hS.2.2 𝔞 h𝔞
  ((hex.choose_spec ⟨ha.choose, ha.choose_spec.1⟩).2 k hk).choose

theorem canonicalRayZeta_at_one_sub (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (𝔣 𝔞 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) (k : ℕ) (hk : 1 ≤ k) :
    canonicalRayZeta F 𝔣 𝔞 h𝔣 h𝔞 (1 - (k : ℂ)) = (rayZetaVal F 𝔣 𝔞 h𝔣 h𝔞 k hk : ℂ) := by
  unfold canonicalRayZeta rayZetaVal
  set hfin := finRay F 𝔣 h𝔣
  set S := hfin.choose
  set hS := hfin.choose_spec
  set hex := exists_classZeta F 𝔣 h𝔣 S hS.1 hS.2.1 hS.2.2
  set ha := hS.2.2 𝔞 h𝔞
  exact ((hex.choose_spec ⟨ha.choose, ha.choose_spec.1⟩).2 k hk).choose_spec

theorem isRayZeta_at_one_sub_eq_rayZetaVal {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {𝔣 𝔞 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞)
    {Z : ℂ → ℂ} (hZ : IsRayZeta 𝔣 𝔞 Z) {k : ℕ} (hk : 1 ≤ k) :
    Z (1 - (k : ℂ)) = (rayZetaVal F 𝔣 𝔞 h𝔣 h𝔞 k hk : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hmem : (1 - (k : ℂ)) ∈ ({1}ᶜ : Set ℂ) := by simpa using hk0
  rw [isRayZeta_eqOn hZ (isRayZeta_canonicalRayZeta F 𝔣 𝔞 h𝔣 h𝔞) hmem,
    canonicalRayZeta_at_one_sub]

theorem rayZetaVal_eq_of_rayRel {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {𝔣 𝔞 𝔞' : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) (h𝔞' : CoprimeTo F 𝔣 𝔞')
    (hrel : RayRel F 𝔣 𝔞 𝔞') {k : ℕ} (hk : 1 ≤ k) :
    rayZetaVal F 𝔣 𝔞 h𝔣 h𝔞 k hk = rayZetaVal F 𝔣 𝔞' h𝔣 h𝔞' k hk := by
  have hZ : IsRayZeta 𝔣 𝔞 (canonicalRayZeta F 𝔣 𝔞' h𝔣 h𝔞') := by
    have hZ' := isRayZeta_canonicalRayZeta F 𝔣 𝔞' h𝔣 h𝔞'
    refine ⟨hZ'.1, fun s hs ↦ ?_⟩
    let e : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} ≃
        {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞'} :=
      { toFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 hrel⟩
        invFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 (rayRel_symm hrel)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (e.hasSum_iff (f := fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞'} ↦
      ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))).mpr (hZ'.2 s hs)
  have h1 := isRayZeta_at_one_sub_eq_rayZetaVal h𝔣 h𝔞 hZ hk
  rw [canonicalRayZeta_at_one_sub] at h1
  exact_mod_cast h1.symm

end Lib.DeligneRibet.PadicLFunction
