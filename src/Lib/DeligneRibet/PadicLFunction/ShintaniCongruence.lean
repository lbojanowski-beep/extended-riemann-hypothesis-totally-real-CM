module

public import Lib.DeligneRibet.NotDvdAbsNorm
public import Lib.DeligneRibet.BlockDecomposition.ConeSeriesSpecialValueRational
public import Lib.DeligneRibet.BlockDecomposition.ConeZetaSpecialValueDenominatorBound
public import Lib.DeligneRibet.BlockDecomposition.RayClassPartialZetaIntegrality
public import Lib.DeligneRibet.GlobalProofs.ConeValuesNegativeIntegerRational
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Lib.DeligneRibet.GlobalProofs.RayClassGroupFiniteRepresentatives
import Lib.DeligneRibet.GlobalProofs.RayClassPrimeMultiplicationPermutation

/-!
# Shintani `2`-adic Congruence at Negative Integers

Proves the key Cassou-Noguès / Deligne–Ribet congruence on Shintani cone evaluations:
when a modulus `𝔣` is divisible by `2^M` (`𝔣 ≤ powMod F 2 M`) and `𝔠` is a degree-1 prime of
odd rational norm `l = N(𝔠) ≠ 2` coprime to `𝔣` avoiding the Shintani cone generators, the
smoothed partial-zeta values
`q_k = N(𝔠)^k · ζ_𝔣(τ(c), 1 - k) - ζ_𝔣(c, 1 - k)` (`k ≥ 1`)
are `2`-adic integers satisfying
`‖(q_k : ℚ_[2]) - (N(c) : ℚ_[2])^(k - 1) * (q_1 : ℚ_[2])‖ ≤ 2^(-M)`.

Also defines the canonical rational ray-class partial-zeta value `rayZetaVal` and proves its
ray-invariance and fiber-summation compatibility across dividing moduli with the same support.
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

/-! ### Section 2: `2`-adic congruence for smoothed ray-class partial zeta values -/

private lemma exists_pow_mul_sum_three {J : Type} (S : Finset J) (l : ℕ)
    (q₀ qₚ : J → ℚ) (c₀ : J → ℚ) (D : ℤ) (K : J → ℕ) (z₀ zₚ zd : J → ℤ)
    (h₀ : ∀ j, (l : ℚ) ^ K j * q₀ j = z₀ j)
    (hₚ : ∀ j, (l : ℚ) ^ K j * qₚ j = zₚ j)
    (hd : ∀ j, (l : ℚ) ^ K j * (qₚ j - c₀ j * q₀ j) = (D * zd j : ℤ)) :
    ∃ (K' : ℕ) (Z₀ Zₚ Zd : ℤ),
      (∀ j ∈ S, K j ≤ K') ∧
      (l : ℚ) ^ K' * (∑ j ∈ S, q₀ j) = Z₀ ∧
      (l : ℚ) ^ K' * (∑ j ∈ S, qₚ j) = Zₚ ∧
      (l : ℚ) ^ K' * (∑ j ∈ S, (qₚ j - c₀ j * q₀ j)) = (D * Zd : ℤ) := by
  let K' := ∑ j ∈ S, K j
  have hle_all : ∀ j ∈ S, K j ≤ K' := fun j hj ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
  refine ⟨K', ∑ j ∈ S, (l : ℤ) ^ (K' - K j) * z₀ j, ∑ j ∈ S, (l : ℤ) ^ (K' - K j) * zₚ j,
    ∑ j ∈ S, (l : ℤ) ^ (K' - K j) * zd j, hle_all, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : K j ≤ K' := hle_all j hj
    have h1 : (l : ℚ) ^ K' * q₀ j = (l : ℚ) ^ (K' - K j) * ((l : ℚ) ^ K j * q₀ j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [h1, h₀ j]
    push_cast
    rfl
  · rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : K j ≤ K' := hle_all j hj
    have h1 : (l : ℚ) ^ K' * qₚ j = (l : ℚ) ^ (K' - K j) * ((l : ℚ) ^ K j * qₚ j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [h1, hₚ j]
    push_cast
    rfl
  · rw [Finset.mul_sum, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : K j ≤ K' := hle_all j hj
    have h1 : (l : ℚ) ^ K' * (qₚ j - c₀ j * q₀ j) =
        (l : ℚ) ^ (K' - K j) * ((l : ℚ) ^ K j * (qₚ j - c₀ j * q₀ j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [h1, hd j]
    push_cast
    ring

private lemma padic_norm_le_two_pow_neg_of_mul_eq_dvd {q : ℚ} {D_nat M : ℕ} {z : ℤ}
    (hD_odd : ¬ 2 ∣ D_nat) (hD_ne : D_nat ≠ 0)
    (heq : (D_nat : ℚ) * q = ((2 : ℤ) ^ M * z : ℤ)) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ‖(q : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcast : (D_nat : ℚ_[2]) * (q : ℚ_[2]) = ((2 : ℚ_[2]) ^ M) * (z : ℚ_[2]) := by
    have h := congrArg (Rat.cast : ℚ → ℚ_[2]) heq
    push_cast at h
    exact h
  have hD_norm : ‖(D_nat : ℚ_[2])‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hD_ne)]
    have hv : (D_nat : ℚ_[2]).valuation = 0 := by
      rw [Padic.valuation_natCast, multiplicity_eq_zero_of_not_dvd hD_odd]
      rfl
    simp [hv]
  have h2_norm : ‖((2 : ℚ_[2]) ^ M)‖ = (2 : ℝ) ^ (-(M : ℤ)) := by
    rw [norm_pow, show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p, zpow_neg,
      zpow_natCast, inv_pow]
    norm_num
  have hz_norm : ‖(z : ℚ_[2])‖ ≤ 1 := Padic.norm_int_le_one z
  have hnorm_eq := congrArg norm hcast
  rw [norm_mul, norm_mul, hD_norm, one_mul, h2_norm] at hnorm_eq
  rw [hnorm_eq]
  exact mul_le_of_le_one_right (by positivity) hz_norm

/-- `2`-adic integrality and `mod 2^M` congruence between `T 0` and `T (1 - k)` for the
`𝔠`-smoothed partial zeta function `T` of a ray class `𝔞` mod `𝔣` when `𝔣 ≤ powMod F 2 M`,
`2 ≠ N(𝔠)`, and `2 ∤ N(𝔟)`. -/
theorem classTwist_value_cong (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (𝔣 𝔞 𝔟 𝔠 : Ideal (𝓞 F)) (M : ℕ) (h𝔣M : 𝔣 ≤ powMod F 2 M)
    (J : Type) [Fintype J] (r : J → ℕ) (y : J → 𝓞 F) (v : ∀ j, Fin (r j) → 𝓞 F)
    (hP : ClassParam 𝔣 𝔞 𝔟 r y v) (_h𝔠 : 𝔠.IsPrime) (hN : (Ideal.absNorm 𝔠).Prime)
    (h2N : 2 ≠ Ideal.absNorm 𝔠) (h2b : ¬ 2 ∣ Ideal.absNorm 𝔟)
    (hv : ∀ j i, v j i ∉ 𝔠 * 𝔟)
    (T : ℂ → ℂ) (hT : DifferentiableOn ℂ T {1}ᶜ)
    (hS : ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} ↦
        (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) (T s))
    (k : ℕ) (hk : 1 ≤ k) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ q₀ q_k : ℚ,
      T 0 = (q₀ : ℂ) ∧ T (1 - (k : ℂ)) = (q_k : ℂ) ∧
      ‖(q₀ : ℚ_[2])‖ ≤ 1 ∧ ‖(q_k : ℚ_[2])‖ ≤ 1 ∧
      ∀ I₀ : Ideal (𝓞 F), CoprimeTo F 𝔣 I₀ → RayRel F 𝔣 I₀ 𝔞 →
        ‖(q_k : ℚ_[2]) - ((Ideal.absNorm I₀ : ℚ_[2]) ^ (k - 1)) * (q₀ : ℚ_[2])‖ ≤
          (2 : ℝ) ^ (-(M : ℤ)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hb, hy, hvv, hr, e, he⟩ := hP
  let : Fintype (F →+* ℝ) := Fintype.ofEquiv (F →+* ℂ) (realEmbeddingsEquiv F).symm
  set l := Ideal.absNorm 𝔠 with hl_def
  have hl0 : 0 < l := hN.pos
  have hcard : Fintype.card (F →+* ℝ) = Module.finrank ℚ F := by
    rw [Fintype.card_congr (realEmbeddingsEquiv F)]
    convert NumberField.Embeddings.card F ℂ
  have hNb : Ideal.absNorm 𝔟 ≠ 0 := fun h ↦ hb (Ideal.absNorm_eq_zero_iff.mp h)
  have hNbC : ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNb
  have hw : ∀ j, GoodWeight l (coneWeight l (𝔠 * 𝔟) (y j) (v j)) := fun j ↦
    goodWeight_coneWeight hb hN (hy j).1 (fun i ↦ (hvv j i).1) (hv j)
  have hcont : ∀ j, ∃ Tj : ℂ → ℂ, Differentiable ℂ Tj ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun m ↦ (coneWeight l (𝔠 * 𝔟) (y j) (v j) m : ℂ) *
        coneTerm (fun (σ : F →+* ℝ) i ↦ σ ((v j i : 𝓞 F) : F))
          (fun (σ : F →+* ℝ) ↦ σ ((y j : 𝓞 F) : F)) s m) (Tj s)) := by
    intro j
    obtain ⟨Tj, hd, hs, -⟩ := abelContinuation (F →+* ℝ) (r j) l
      (fun (σ : F →+* ℝ) i ↦ σ ((v j i : 𝓞 F) : F))
      (fun (σ : F →+* ℝ) ↦ σ ((y j : 𝓞 F) : F))
      (coneWeight l (𝔠 * 𝔟) (y j) (v j)) (by rw [hcard]; exact hr j) hl0
      (fun σ i ↦ (hvv j i).2 σ) (fun σ ↦ (hy j).2 σ) (hw j)
    exact ⟨Tj, hd, hs⟩
  choose Tc hTcd hTcs using hcont
  have key : ∀ (s : ℂ) (p : (j : J) × (Fin (r j) → ℕ)),
      (classWeight l 𝔠 (e p).1 : ℂ) * ((Ideal.absNorm (e p).1 : ℕ) : ℂ) ^ (-s) =
        ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s * ((coneWeight l (𝔠 * 𝔟) (y p.1) (v p.1) p.2 : ℂ) *
          coneTerm (fun (σ : F →+* ℝ) i ↦ σ ((v p.1 i : 𝓞 F) : F))
            (fun (σ : F →+* ℝ) ↦ σ ((y p.1 : 𝓞 F) : F)) s p.2) := by
    rintro s ⟨j, m⟩
    dsimp only
    have hx : (e ⟨j, m⟩).1 * 𝔟 = Ideal.span {conePt (y j) (v j) m} := he ⟨j, m⟩
    have hwt : classWeight l 𝔠 (e ⟨j, m⟩).1 = coneWeight l (𝔠 * 𝔟) (y j) (v j) m := by
      unfold classWeight coneWeight
      rw [le_iff_mem_mul_of_span (𝔠 := 𝔠) hb hx]
    have hnorm : Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) =
        Ideal.absNorm (e ⟨j, m⟩).1 * Ideal.absNorm 𝔟 := by rw [← hx, map_mul]
    rw [hwt, coneTerm_eq_absNorm_cpow (hy j).2 (fun i ↦ (hvv j i).2) s m, hnorm, Nat.cast_mul,
      Complex.natCast_mul_cpow, mul_left_comm (((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s),
      mul_left_comm (((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s), ← Complex.cpow_add _ _ hNbC,
      add_neg_cancel, Complex.cpow_zero, mul_one]
  have hRs : ∀ s : ℂ, 1 < s.re → T s = ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s * ∑ j, Tc j s := by
    intro s hs
    have h1 := e.hasSum_iff.mpr (hS s hs)
    have h2 : HasSum (fun p : (j : J) × (Fin (r j) → ℕ) ↦ ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s *
        ((coneWeight l (𝔠 * 𝔟) (y p.1) (v p.1) p.2 : ℂ) *
          coneTerm (fun (σ : F →+* ℝ) i ↦ σ ((v p.1 i : 𝓞 F) : F))
            (fun (σ : F →+* ℝ) ↦ σ ((y p.1 : 𝓞 F) : F)) s p.2)) (T s) := by
      convert h1 using 1
      funext p
      exact (key s p).symm
    have h3 := h2.sigma (fun j ↦ (hTcs j s hs).mul_left (((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s))
    rw [Finset.mul_sum]
    exact h3.unique (hasSum_fintype _)
  have hRd : DifferentiableOn ℂ (fun s ↦ ((Ideal.absNorm 𝔟 : ℕ) : ℂ) ^ s * ∑ j, Tc j s) {1}ᶜ := by
    intro s _
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul
    · exact differentiableAt_id.const_cpow (Or.inl hNbC)
    · have hsd := DifferentiableAt.sum (u := Finset.univ) (fun j _ ↦ hTcd j s)
      have hfun : (fun t ↦ ∑ j, Tc j t) = ∑ j, Tc j := funext fun _ ↦ by simp [Finset.sum_apply]
      rw [hfun]
      exact hsd
  have heq := Integrality.eqOn_compl_one hT hRd hRs
  -- For each cone `j`, the norm at `m = 0` is `N(y j) = N(e ⟨j, 0⟩) * N(𝔟)`
  set p : ℕ := k - 1 with hp_def
  have hcone_prod : ∀ (j : J) (m : Fin (r j) → ℕ),
      (∏ σ : F →+* ℝ, (σ ((y j : 𝓞 F) : F) + ∑ i, σ ((v j i : 𝓞 F) : F) * (m i : ℝ)) ^ p) =
        ((Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) ^ p : ℕ) : ℝ) := fun j m ↦ by
    have h1 : ∏ σ : F →+* ℝ, (σ ((y j : 𝓞 F) : F) + ∑ i, σ ((v j i : 𝓞 F) : F) * (m i : ℝ)) =
        ((Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) : ℕ) : ℝ) := by
      rw [← prod_real_embeddings_eq_absNorm _ (totPos_conePt (hy j).2 (fun i ↦ (hvv j i).2) m)]
      exact Finset.prod_congr rfl fun σ _ ↦ (embedding_conePt σ (y j) (v j) m).symm
    rw [Finset.prod_pow, h1]
    push_cast
    rfl
  have hy0_eq : ∀ j : J, conePt (y j) (v j) 0 = y j := fun j ↦ by
    simp [conePt]
  have hmod_m : ∀ (j : J) (m : Fin (r j) → ℕ),
      Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) ^ p ≡
        Ideal.absNorm (Ideal.span {y j}) ^ p [MOD 2 ^ M] := by
    intro j m
    have hrel_jm : RayRel F 𝔣 (e ⟨j, m⟩).1 (e ⟨j, 0⟩).1 :=
      rayRel_trans (e ⟨j, m⟩).2.2 (rayRel_symm (e ⟨j, 0⟩).2.2)
    have hrel_2M : RayRel F (powMod F 2 M) (e ⟨j, m⟩).1 (e ⟨j, 0⟩).1 :=
      PositivityTheory.PfDRL.rayRel_mono h𝔣M hrel_jm
    have hnorm_mod : Ideal.absNorm (e ⟨j, m⟩).1 ≡ Ideal.absNorm (e ⟨j, 0⟩).1 [MOD 2 ^ M] :=
      PositivityTheory.PfDRL.absNorm_modEq F 2 M hrel_2M
    have hspan_m : Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) =
        Ideal.absNorm (e ⟨j, m⟩).1 * Ideal.absNorm 𝔟 := by
      unfold conePt
      rw [← he ⟨j, m⟩, map_mul]
    have hspan_0 : Ideal.absNorm (Ideal.span {y j}) =
        Ideal.absNorm (e ⟨j, 0⟩).1 * Ideal.absNorm 𝔟 := by
      have h0 := he ⟨j, 0⟩
      rw [show y j + ∑ i, ((0 : Fin (r j) → ℕ) i : 𝓞 F) * v j i = y j by simp] at h0
      rw [← h0, map_mul]
    rw [hspan_m, hspan_0]
    exact (hnorm_mod.mul_right (Ideal.absNorm 𝔟)).pow p
  have hcong_j : ∀ j : J, ∃ (r₀ rₚ : ℚ) (Kj : ℕ) (z₀ zₚ zd : ℤ),
      Tc j 0 = (r₀ : ℂ) ∧ Tc j (-(p : ℂ)) = (rₚ : ℂ) ∧
      (l : ℚ) ^ Kj * r₀ = z₀ ∧ (l : ℚ) ^ Kj * rₚ = zₚ ∧
      (l : ℚ) ^ Kj * (rₚ - ((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) * r₀) =
        (((2 : ℤ) ^ M * zd : ℤ) : ℚ) := by
    intro j
    obtain ⟨r₀, rₚ, Kj, z₀, zₚ, zd, h0, hp_v, hz₀, hzₚ, hzd⟩ :=
      abelValue_cong_zero (F →+* ℝ) (r j) l
        (fun (σ : F →+* ℝ) i ↦ σ ((v j i : 𝓞 F) : F))
        (fun (σ : F →+* ℝ) ↦ σ ((y j : 𝓞 F) : F))
        (coneWeight l (𝔠 * 𝔟) (y j) (v j)) (by rw [hcard]; exact hr j) hl0
        (fun σ i ↦ (hvv j i).2 σ) (fun σ ↦ (hy j).2 σ) (hw j)
        (fun m ↦ Integrality.coneWeight_int l _ _ _ m) (Tc j) (hTcd j).differentiableOn
        (hTcs j) p ((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℤ) ((2 : ℤ) ^ M)
        (fun m ↦ ⟨(Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) ^ p : ℕ), by
          rw [hcone_prod j m]; norm_cast⟩)
        (fun m ↦ by
          obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (hmod_m j m).symm
          refine ⟨t, ?_⟩
          rw [hcone_prod j m]
          have hR := congrArg (Int.cast : ℤ → ℝ) ht
          push_cast at hR ⊢
          linarith)
    exact ⟨r₀, rₚ, Kj, z₀, zₚ, zd, h0, hp_v, hz₀, hzₚ, by simpa using hzd⟩
  choose r₀ rₚ Kj z₀ zₚ zd hr₀ hrₚ hz₀ hzₚ hzd using hcong_j
  obtain ⟨K', Z₀, Zₚ, Zd, hK_le, hZ₀, hZₚ, hZd⟩ := exists_pow_mul_sum_three Finset.univ l r₀ rₚ
    (fun j ↦ ((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ)) ((2 : ℤ) ^ M) Kj z₀ zₚ zd
    hz₀ hzₚ hzd
  have h1k_ne : (1 - (k : ℂ)) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff, Ne, sub_eq_self]
    exact_mod_cast (by omega : k ≠ 0)
  have h0_mem : (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hs_eq : (1 - (k : ℂ)) = -(p : ℂ) := by
    rw [hp_def, Nat.cast_sub hk]
    push_cast
    ring
  let q₀ : ℚ := ∑ j : J, r₀ j
  let q_k : ℚ := ((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹ * ∑ j : J, rₚ j
  have hT0 : T 0 = (q₀ : ℂ) := by
    rw [heq h0_mem]
    dsimp only [q₀]
    rw [Complex.cpow_zero, one_mul, Rat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hr₀ j
  have hTk : T (1 - (k : ℂ)) = (q_k : ℂ) := by
    rw [heq h1k_ne, hs_eq]
    dsimp only [q_k]
    rw [Complex.cpow_neg, Complex.cpow_natCast, Rat.cast_mul, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hrₚ j
  have hl_odd : ¬ 2 ∣ l := fun h2l ↦ h2N ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hN).mp h2l)
  have h_lK_odd : ¬ 2 ∣ l ^ K' := fun h ↦ hl_odd (Nat.prime_two.dvd_of_dvd_pow h)
  have h_bp_odd : ¬ 2 ∣ Ideal.absNorm 𝔟 ^ p := fun h ↦ h2b (Nat.prime_two.dvd_of_dvd_pow h)
  have h_lK_ne : l ^ K' ≠ 0 := pow_ne_zero K' hl0.ne'
  have h_bp_ne : Ideal.absNorm 𝔟 ^ p ≠ 0 := pow_ne_zero p hNb
  have hq0_int : ‖(q₀ : ℚ_[2])‖ ≤ 1 := by
    have h := padic_norm_le_two_pow_neg_of_mul_eq_dvd (M := 0) (D_nat := l ^ K') (z := Z₀)
      h_lK_odd h_lK_ne (by simpa only [pow_zero, one_mul, Nat.cast_pow] using hZ₀)
    simpa only [Nat.cast_zero, neg_zero, zpow_zero] using h
  have hqk_int : ‖(q_k : ℚ_[2])‖ ≤ 1 := by
    have heq_k : ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) * q_k = ((2 : ℤ) ^ 0 * Zₚ : ℤ) := by
      dsimp only [q_k]
      have hbpQ : (Ideal.absNorm 𝔟 : ℚ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr hNb)
      calc ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) * (((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹ * ∑ j, rₚ j)
          = (l : ℚ) ^ K' * (((Ideal.absNorm 𝔟 : ℚ) ^ p * ((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹) * ∑ j, rₚ j) := by
              push_cast; ring
        _ = (l : ℚ) ^ K' * ∑ j, rₚ j := by rw [mul_inv_cancel₀ hbpQ, one_mul]
        _ = (Zₚ : ℚ) := hZₚ
        _ = ((2 : ℤ) ^ 0 * Zₚ : ℤ) := by simp
    have hodd : ¬ 2 ∣ (l ^ K' * Ideal.absNorm 𝔟 ^ p) := fun h ↦
      (Nat.prime_two.dvd_mul.mp h).elim h_lK_odd h_bp_odd
    have h := padic_norm_le_two_pow_neg_of_mul_eq_dvd (M := 0) hodd (mul_ne_zero h_lK_ne h_bp_ne)
      heq_k
    simpa only [Nat.cast_zero, neg_zero, zpow_zero] using h
  refine ⟨q₀, q_k, hT0, hTk, hq0_int, hqk_int, fun I₀ _ hI₀_rel ↦ ?_⟩
  -- For every `j`, `N(span {y j}) = N(e ⟨j, 0⟩) * N(𝔟) ≡ N(I₀) * N(𝔟) [MOD 2^M]`
  have hmod_I₀ : ∀ j : J,
      Ideal.absNorm (Ideal.span {y j}) ^ p ≡ (Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p [MOD 2 ^ M] := by
    intro j
    have hrel_j : RayRel F 𝔣 (e ⟨j, 0⟩).1 I₀ := rayRel_trans (e ⟨j, 0⟩).2.2 (rayRel_symm hI₀_rel)
    have hnorm_j : Ideal.absNorm (e ⟨j, 0⟩).1 ≡ Ideal.absNorm I₀ [MOD 2 ^ M] :=
      PositivityTheory.PfDRL.absNorm_modEq F 2 M (PositivityTheory.PfDRL.rayRel_mono h𝔣M hrel_j)
    have hspan_0 : Ideal.absNorm (Ideal.span {y j}) =
        Ideal.absNorm (e ⟨j, 0⟩).1 * Ideal.absNorm 𝔟 := by
      have h0 := he ⟨j, 0⟩
      rw [show y j + ∑ i, ((0 : Fin (r j) → ℕ) i : 𝓞 F) * v j i = y j by simp] at h0
      rw [← h0, map_mul]
    rw [hspan_0]
    exact (hnorm_j.mul_right (Ideal.absNorm 𝔟)).pow p
  have hterm_j : ∀ j : J, ∃ z' : ℤ,
      (l : ℚ) ^ K' * ((((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) -
        ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p : ℕ)) * r₀ j) = ((2 : ℤ) ^ M * z' : ℤ) := by
    intro j
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (hmod_I₀ j).symm
    have hle : Kj j ≤ K' := hK_le j (Finset.mem_univ j)
    refine ⟨t * (l : ℤ) ^ (K' - Kj j) * z₀ j, ?_⟩
    have htQ : (((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) -
        ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p : ℕ)) = ((2 : ℤ) ^ M : ℚ) * (t : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) ht
      push_cast at h ⊢
      linarith
    have hK_r : (l : ℚ) ^ K' * r₀ j = ((l : ℤ) ^ (K' - Kj j) * z₀ j : ℤ) := by
      have h1 : (l : ℚ) ^ K' * r₀ j = (l : ℚ) ^ (K' - Kj j) * ((l : ℚ) ^ Kj j * r₀ j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [h1, hz₀ j]
      push_cast
      rfl
    rw [htQ]
    calc (l : ℚ) ^ K' * (((2 : ℤ) ^ M : ℚ) * (t : ℚ) * r₀ j)
        = ((2 : ℤ) ^ M : ℚ) * (t : ℚ) * ((l : ℚ) ^ K' * r₀ j) := by ring
      _ = ((2 : ℤ) ^ M : ℚ) * (t : ℚ) * (((l : ℤ) ^ (K' - Kj j) * z₀ j : ℤ) : ℚ) := by rw [hK_r]
      _ = ((2 : ℤ) ^ M * (t * (l : ℤ) ^ (K' - Kj j) * z₀ j) : ℤ) := by push_cast; ring
  choose z_err hz_err using hterm_j
  have hbpQ : (Ideal.absNorm 𝔟 : ℚ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr hNb)
  have hdiff_eq :
      ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) *
        (q_k - ((Ideal.absNorm I₀ : ℚ) ^ p) * q₀) =
        ((2 : ℤ) ^ M * (Zd + ∑ j : J, z_err j) : ℤ) := by
    have hsplit :
        ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) * (q_k - ((Ideal.absNorm I₀ : ℚ) ^ p) * q₀) =
          (l : ℚ) ^ K' * (∑ j : J, (rₚ j - ((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) * r₀ j)) +
          ∑ j : J, (l : ℚ) ^ K' * ((((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) -
            ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p : ℕ)) * r₀ j) := by
      dsimp only [q_k, q₀]
      have h1 : ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) *
            (((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹ * ∑ j, rₚ j - (Ideal.absNorm I₀ : ℚ) ^ p * ∑ j, r₀ j) =
          (l : ℚ) ^ K' * (∑ j, rₚ j - ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟 : ℕ) : ℚ) ^ p * ∑ j, r₀ j) := by
        push_cast
        have : (Ideal.absNorm 𝔟 : ℚ) ^ p * ((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹ = 1 :=
          mul_inv_cancel₀ hbpQ
        calc (l : ℚ) ^ K' * (Ideal.absNorm 𝔟 : ℚ) ^ p *
              (((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹ * ∑ j, rₚ j - (Ideal.absNorm I₀ : ℚ) ^ p * ∑ j, r₀ j)
            = (l : ℚ) ^ K' * (((Ideal.absNorm 𝔟 : ℚ) ^ p * ((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹) * ∑ j, rₚ j -
                ((Ideal.absNorm I₀ : ℚ) * (Ideal.absNorm 𝔟 : ℚ)) ^ p * ∑ j, r₀ j) := by
                rw [mul_pow]; ring
          _ = (l : ℚ) ^ K' * (∑ j, rₚ j - ((Ideal.absNorm I₀ : ℚ) * (Ideal.absNorm 𝔟 : ℚ)) ^ p * ∑ j, r₀ j) := by
                rw [this, one_mul]
      rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hsplit, hZd]
    have hsum_err : ∑ j : J, (l : ℚ) ^ K' * ((((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) -
        ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p : ℕ)) * r₀ j) =
        ((2 : ℤ) ^ M * ∑ j : J, z_err j : ℤ) := by
      rw [Finset.mul_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hz_err j
    rw [hsum_err]
    push_cast
    ring
  have hodd : ¬ 2 ∣ (l ^ K' * Ideal.absNorm 𝔟 ^ p) := fun h ↦
    (Nat.prime_two.dvd_mul.mp h).elim h_lK_odd h_bp_odd
  have hnorm := padic_norm_le_two_pow_neg_of_mul_eq_dvd (M := M) hodd
    (mul_ne_zero h_lK_ne h_bp_ne) hdiff_eq
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using hnorm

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

/-- Fiber summation of `rayZetaVal`: if `𝔣 ≤ 𝔣'` have the same coprime ideals (`CoprimeTo 𝔣 ↔
CoprimeTo 𝔣'`), then `ζ_{𝔣'}(𝔞, 1 - k)` is the sum of `ζ_𝔣(b, 1 - k)` over all `𝔣`-ray classes `b`
lying over `𝔞` mod `𝔣'`. -/
theorem rayZetaVal_sum_fiber {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {𝔣 𝔣' 𝔞 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (h𝔣' : 𝔣' ≠ ⊥) (hle : 𝔣 ≤ 𝔣')
    (hcop : ∀ I : Ideal (𝓞 F), CoprimeTo F 𝔣 I ↔ CoprimeTo F 𝔣' I)
    (h𝔞 : CoprimeTo F 𝔣' 𝔞)
    (S : Finset (Ideal (𝓞 F))) (hSc : ∀ b ∈ S, CoprimeTo F 𝔣 b)
    (hSinj : ∀ b₁ ∈ S, ∀ b₂ ∈ S, RayRel F 𝔣 b₁ b₂ → b₁ = b₂)
    (hScov : ∀ I, CoprimeTo F 𝔣 I → ∃ b ∈ S, RayRel F 𝔣 I b)
    {k : ℕ} (hk : 1 ≤ k) :
    letI := Classical.decPred fun b : S ↦ RayRel F 𝔣' b.1 𝔞
    rayZetaVal F 𝔣' 𝔞 h𝔣' h𝔞 k hk =
      ∑ b : S, if RayRel F 𝔣' b.1 𝔞 then rayZetaVal F 𝔣 b.1 h𝔣 (hSc b.1 b.2) k hk else 0 := by
  classical
  let Z_sum : ℂ → ℂ := fun s ↦
    ∑ b : S, if RayRel F 𝔣' b.1 𝔞 then canonicalRayZeta F 𝔣 b.1 h𝔣 (hSc b.1 b.2) s else 0
  have hZ_sum : IsRayZeta 𝔣' 𝔞 Z_sum := by
    refine ⟨fun s hs ↦ DifferentiableWithinAt.fun_sum fun b _ ↦ ?_, fun s hs ↦ ?_⟩
    · split_ifs
      · exact (isRayZeta_canonicalRayZeta F 𝔣 b.1 h𝔣 (hSc b.1 b.2)).1 s hs
      · exact differentiableWithinAt_const 0
    · have hb_sum : ∀ b : S, HasSum
          (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣' I ∧ RayRel F 𝔣' I 𝔞} ↦
            if RayRel F 𝔣' b.1 𝔞 ∧ RayRel F 𝔣 I.1 b.1 then
              ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) else 0)
          (if RayRel F 𝔣' b.1 𝔞 then canonicalRayZeta F 𝔣 b.1 h𝔣 (hSc b.1 b.2) s else 0) := by
        intro b
        by_cases hb_rel : RayRel F 𝔣' b.1 𝔞
        · rw [ite_eq_left hb_rel]
          let ι : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I b.1} →
              {I : Ideal (𝓞 F) // CoprimeTo F 𝔣' I ∧ RayRel F 𝔣' I 𝔞} :=
            fun I ↦ ⟨I.1, (hcop I.1).mp I.2.1,
              rayRel_trans (PositivityTheory.PfDRL.rayRel_mono hle I.2.2) hb_rel⟩
          have hι_inj : Function.Injective ι := fun x y hxy ↦
            Subtype.ext (congrArg (fun z : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣' I ∧ RayRel F 𝔣' I 𝔞} ↦ z.1) hxy)
          rw [← hι_inj.hasSum_iff (f := fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣' I ∧ RayRel F 𝔣' I 𝔞} ↦
              if RayRel F 𝔣' b.1 𝔞 ∧ RayRel F 𝔣 I.1 b.1 then
                ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) else 0) (fun I hI ↦ by
              rw [ite_eq_right]
              rintro ⟨_, hIb⟩
              exact hI ⟨⟨I.1, (hcop I.1).mpr I.2.1, hIb⟩, rfl⟩)]
          have hcomp : (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I b.1} ↦
              if RayRel F 𝔣' b.1 𝔞 ∧ RayRel F 𝔣 (ι I).1 b.1 then
                ((Ideal.absNorm (ι I).1 : ℕ) : ℂ) ^ (-s) else 0) =
              fun I ↦ ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
            funext I
            exact ite_eq_left ⟨hb_rel, I.2.2⟩
          rw [Function.comp_def, hcomp]
          exact (isRayZeta_canonicalRayZeta F 𝔣 b.1 h𝔣 (hSc b.1 b.2)).2 s hs
        · rw [ite_eq_right hb_rel]
          have h0 : (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣' I ∧ RayRel F 𝔣' I 𝔞} ↦
              if RayRel F 𝔣' b.1 𝔞 ∧ RayRel F 𝔣 I.1 b.1 then
                ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) else 0) = fun _ ↦ 0 := by
            funext I
            exact ite_eq_right (fun h ↦ hb_rel h.1)
          rw [h0]
          exact hasSum_zero
      have htot := hasSum_sum (s := Finset.univ) fun b (_ : b ∈ (Finset.univ : Finset S)) ↦ hb_sum b
      have hpoint : (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣' I ∧ RayRel F 𝔣' I 𝔞} ↦
          ∑ b : S, if RayRel F 𝔣' b.1 𝔞 ∧ RayRel F 𝔣 I.1 b.1 then
            ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) else 0) =
          fun I ↦ ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
        funext I
        obtain ⟨b, hb, hIb⟩ := hScov I.1 ((hcop I.1).mpr I.2.1)
        have hb_rel : RayRel F 𝔣' b 𝔞 :=
          rayRel_trans (rayRel_symm (PositivityTheory.PfDRL.rayRel_mono hle hIb)) I.2.2
        rw [Finset.sum_eq_single (⟨b, hb⟩ : S)]
        · exact ite_eq_left ⟨hb_rel, hIb⟩
        · intro b' _ hb'
          rw [ite_eq_right]
          rintro ⟨_, hIb'⟩
          exact hb' (Subtype.ext (hSinj _ b'.2 _ hb (rayRel_trans (rayRel_symm hIb') hIb)))
        · simp
      rw [hpoint] at htot
      exact htot
  have heval := isRayZeta_at_one_sub_eq_rayZetaVal h𝔣' h𝔞 hZ_sum hk
  have hlhs : Z_sum (1 - (k : ℂ)) =
      ((∑ b : S, if RayRel F 𝔣' b.1 𝔞 then rayZetaVal F 𝔣 b.1 h𝔣 (hSc b.1 b.2) k hk else 0 : ℚ) : ℂ) := by
    dsimp only [Z_sum]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs
    · exact canonicalRayZeta_at_one_sub F 𝔣 b.1 h𝔣 (hSc b.1 b.2) k hk
    · simp
  rw [hlhs] at heval
  exact_mod_cast heval.symm

/-! ### Section 4: Uniform avoidance set for `2`-adic integrality and congruence -/

private lemma dvd_absNorm_of_natCast_mem {F : Type} [Field F] [NumberField F]
    {l : ℕ} (hl : l.Prime) {a : Ideal (𝓞 F)} (ha_p : a.IsPrime)
    (hlmem : (l : 𝓞 F) ∈ a) : l ∣ Ideal.absNorm a := by
  have : Fact l.Prime := ⟨hl⟩
  have hunder : (l : ℤ) ∈ a.under ℤ := by
    change algebraMap ℤ (𝓞 F) (l : ℤ) ∈ a
    simpa using hlmem
  have hle : Ideal.span {(l : ℤ)} ≤ a.under ℤ :=
    Ideal.span_singleton_le_iff_mem _ |>.mpr hunder
  have hlZ_ne : (l : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hl.ne_zero
  have hsp_prime : (Ideal.span {(l : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime hlZ_ne).mpr (Nat.prime_iff_prime_int.mp hl)
  have hsp_bot : (Ideal.span {(l : ℤ)} : Ideal ℤ) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hlZ_ne
  have hsp_max : (Ideal.span {(l : ℤ)} : Ideal ℤ).IsMaximal := hsp_prime.isMaximal hsp_bot
  have hprime_under : (a.under ℤ).IsPrime := Ideal.IsPrime.under ℤ a
  have heq : Ideal.span {(l : ℤ)} = a.under ℤ := hsp_max.eq_of_le hprime_under.ne_top hle
  have : a.LiesOver (Ideal.span {(l : ℤ)}) := ⟨heq⟩
  have ha_ne : a ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hsp_bot a
  have : a.IsMaximal := ha_p.isMaximal ha_ne
  have hinertia : Ideal.absNorm a = l ^ a.inertiaDeg ℤ := (Ideal.pow_inertiaDeg l a).symm
  have hd_pos : 0 < a.inertiaDeg ℤ := Ideal.inertiaDeg_pos a ℤ
  exact hinertia ▸ dvd_pow_self l hd_pos.ne'

private lemma not_mem_of_lt_absNorm_prime {F : Type} [Field F] [NumberField F]
    {l : ℕ} (hl : l.Prime) {a : Ideal (𝓞 F)} (ha_p : a.IsPrime)
    (ha_norm : (Ideal.absNorm a).Prime) (h_lt : l < Ideal.absNorm a) : (l : 𝓞 F) ∉ a := by
  intro hmem
  have hdvd := dvd_absNorm_of_natCast_mem hl ha_p hmem
  have hl_eq := (Nat.prime_dvd_prime_iff_eq hl ha_norm).mp hdvd
  omega

/-- For any modulus `𝔣` divisible by `2^M` (`𝔣 ≤ powMod F 2 M`) and ray-class representatives `S`,
there is a finite set `W` of nonzero integers of `F` such that for any degree-1 prime `𝔠` coprime
to `𝔣` of odd rational norm `N(𝔠) ≠ 2` avoiding `W`, and any `k ≥ 1`, the smoothed partial-zeta
values `q₁(c) = N(𝔠) · ζ_𝔣(τ c, 0) - ζ_𝔣(c, 0)` and
`q_k(c) = N(𝔠)^k · ζ_𝔣(τ c, 1 - k) - ζ_𝔣(c, 1 - k)`
are `2`-adic integers satisfying `q_k(c) ≡ N(c)^(k - 1) · q₁(c) (mod 2^M)`. -/
theorem exists_avoid_cong_prime_k {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (M : ℕ) (h𝔣M : 𝔣 ≤ powMod F 2 M)
    (S : Finset (Ideal (𝓞 F))) (hSc : ∀ a ∈ S, CoprimeTo F 𝔣 a)
    (hSinj : ∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b)
    (hScov : ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ W : Finset (𝓞 F), (∀ x ∈ W, x ≠ 0) ∧
      ∀ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime → 2 ≠ Ideal.absNorm 𝔠 →
        CoprimeTo F 𝔣 𝔠 → (∀ x ∈ W, x ∉ 𝔠) →
        ∃ τ : Equiv.Perm S, (∀ c, RayRel F 𝔣 (𝔠 * (τ c).1) c.1) ∧
          ∀ (k : ℕ) (hk : 1 ≤ k) (c : S),
            let q₁ : ℚ := (Ideal.absNorm 𝔠 : ℚ) * rayZetaVal F 𝔣 (τ c).1 h𝔣 (hSc _ (τ c).2) 1 le_rfl -
              rayZetaVal F 𝔣 c.1 h𝔣 (hSc _ c.2) 1 le_rfl
            let q_k : ℚ := (Ideal.absNorm 𝔠 : ℚ) ^ k * rayZetaVal F 𝔣 (τ c).1 h𝔣 (hSc _ (τ c).2) k hk -
              rayZetaVal F 𝔣 c.1 h𝔣 (hSc _ c.2) k hk
            ‖(q₁ : ℚ_[2])‖ ≤ 1 ∧ ‖(q_k : ℚ_[2])‖ ≤ 1 ∧
            ‖(q_k : ℚ_[2]) - ((Ideal.absNorm c.1 : ℚ_[2]) ^ (k - 1)) * (q₁ : ℚ_[2])‖ ≤
              (2 : ℝ) ^ (-(M : ℤ)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι, _, r, v, hdom⟩ := exists_coneDomain F 𝔣 h𝔣
  have h20 : (2 : 𝓞 F) ≠ 0 := by norm_num
  have h2_bot : (Ideal.span {(2 : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h20
  let 𝔣2 : Ideal (𝓞 F) := Ideal.span {(2 : 𝓞 F)} * 𝔣
  have h𝔣2 : 𝔣2 ≠ ⊥ := mul_ne_zero h2_bot h𝔣
  have hdat : ∀ c : S, ∃ (a' 𝔟 : Ideal (𝓞 F)) (J : Type) (_ : Fintype J)
      (r' : J → ℕ) (y : J → 𝓞 F) (v' : ∀ j, Fin (r' j) → 𝓞 F),
      RayRel F 𝔣 a' c.1 ∧ ClassParam 𝔣 a' 𝔟 r' y v' ∧ ¬ 2 ∣ Ideal.absNorm 𝔟 := by
    intro c
    obtain ⟨a', ha'p, ha'Np, ha'lt, ha'cop, ha'rel, -⟩ :=
      exists_degOne_prime_in_rayClass F 𝔣 c.1 h𝔣 (hSc c.1 c.2) ∅ 2
        fun _ h ↦ absurd h (Finset.notMem_empty _)
    have ha'2_not : (2 : 𝓞 F) ∉ a' :=
      not_mem_of_lt_absNorm_prime Nat.prime_two ha'p ha'Np ha'lt
    have ha'2_cop : a' ⊔ Ideal.span {(2 : 𝓞 F)} = ⊤ := by
      by_contra hne
      have heq := (ha'p.isMaximal ha'cop.1).eq_of_le hne le_sup_left
      exact ha'2_not (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have ha'cop_f2 : CoprimeTo F 𝔣2 a' :=
      ⟨ha'cop.1, Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr ha'2_cop).mul_right
          (Ideal.isCoprime_iff_sup_eq.mpr ha'cop.2))⟩
    obtain ⟨𝔟, x₀, hb, hx0, hx1, hxp, hab⟩ := exists_complement h𝔣2 ha'cop_f2
    obtain ⟨M_sc, w, hM_sc, hw⟩ := exists_scaled (𝔪 := 𝔟 * 𝔣) (mul_ne_zero hb.1 h𝔣) r v
    have hd := hdom.scale hM_sc (u := fun u i ↦ (w u i : F)) (fun u i ↦ (hw u i).2)
    obtain ⟨J, hJf, r', y, v', hP⟩ := classParam_of_scaled hb.1 hx0
      (Ideal.mul_le_right hx1) hxp hab hd
      (fun u i ↦ (Ideal.mul_le_left : 𝔟 * 𝔣 ≤ 𝔟) (hw u i).1)
      (fun u i ↦ (Ideal.mul_le_right : 𝔟 * 𝔣 ≤ 𝔣) (hw u i).1)
    have hb_2 : 𝔟 ⊔ Ideal.span {(2 : 𝓞 F)} = ⊤ :=
      top_le_iff.mp (hb.2.ge.trans (sup_le_sup_left Ideal.mul_le_left 𝔟))
    exact ⟨a', 𝔟, J, hJf, r', y, v', ha'rel, hP,
      PositivityTheory.PfDRL.not_dvd_absNorm Nat.prime_two hb_2⟩
  choose a' 𝔟 J hJf r' y v' hrel_a' hP hnd_b using hdat
  let W : Finset (𝓞 F) := Finset.univ.biUnion
    fun c : S ↦ (Finset.univ : Finset ((j : J c) × Fin (r' c j))).image fun p ↦ v' c p.1 p.2
  have hmemW : ∀ c j i, v' c j i ∈ W := fun c j i ↦
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨j, i⟩, Finset.mem_univ _, rfl⟩⟩
  refine ⟨W, fun x hx ↦ ?_, fun 𝔠 h𝔠p h𝔠N h2N h𝔠_cop hW ↦ ?_⟩
  · simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨c, p, rfl⟩ := hx
    exact fun h0 ↦ TotPos.ne_zero ((hP c).2.2.1 p.1 p.2).2 (by simp [h0])
  · obtain ⟨τ, hshift⟩ := shift_perm F 𝔣 𝔠 S h𝔠_cop.1 h𝔠_cop.2 hSc hSinj hScov
    have hτ : ∀ c : S, RayRel F 𝔣 (𝔠 * (τ c).1) c.1 := fun c ↦ by
      obtain ⟨e, he⟩ := hshift c
      have h0 := (e ⟨(τ c).1, hSc _ (τ c).2, rayRel_refl _⟩).2.1.2
      rw [he] at h0
      exact h0
    refine ⟨τ, hτ, fun k hk c ↦ ?_⟩
    have hN0 : ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h𝔠N.ne_zero
    have hd1 : Differentiable ℂ (fun s : ℂ ↦ ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s)) :=
      Differentiable.const_cpow differentiable_neg (Or.inl hN0)
    let Z : S → ℂ → ℂ := fun b ↦ canonicalRayZeta F 𝔣 b.1 h𝔣 (hSc b.1 b.2)
    have hZ : ∀ b : S, IsRayZeta 𝔣 b.1 (Z b) := fun b ↦
      isRayZeta_canonicalRayZeta F 𝔣 b.1 h𝔣 (hSc b.1 b.2)
    let Tc : ℂ → ℂ := fun s ↦
      ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * Z (τ c) s - Z c s
    have hdiff : DifferentiableOn ℂ Tc {1}ᶜ :=
      (((differentiableOn_const _).mul hd1.differentiableOn).mul (hZ (τ c)).1).sub (hZ c).1
    have hsum_c : ∀ s : ℂ, 1 < s.re → HasSum
        (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} ↦
          (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))
        (Tc s) := by
      intro s hs
      have hA := (hZ c).2 s hs
      have hB := (hZ (τ c)).2 s hs
      obtain ⟨e, he⟩ := hshift c
      let ι_c : {I : Ideal (𝓞 F) // (CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1) ∧ I ≤ 𝔠} →
          {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} := fun I ↦ ⟨I.1, I.2.1⟩
      have hι_inj : Function.Injective ι_c := fun x y hxy ↦
        Subtype.ext (congrArg (fun z : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} ↦ z.1) hxy)
      let f : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} → ℂ := fun I ↦
        if I.1 ≤ 𝔠 then ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) else 0
      have hf : HasSum f (((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * Z (τ c) s) := by
        rw [← (hι_inj.comp e.injective).hasSum_iff (f := f) fun I hI ↦ by
          by_cases hle : I.1 ≤ 𝔠
          · exfalso
            obtain ⟨J₀, hJ₀⟩ := e.surjective ⟨I.1, I.2, hle⟩
            exact hI ⟨J₀, Subtype.ext (congrArg Subtype.val (congrArg ι_c hJ₀))⟩
          · simp [f, hle]]
        have hcomp : f ∘ (ι_c ∘ e) = fun J₀ ↦
            ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * ((Ideal.absNorm J₀.1 : ℕ) : ℂ) ^ (-s) := by
          funext J₀
          simp only [Function.comp_apply, f, ι_c]
          rw [ite_eq_left (he J₀ ▸ (e J₀).2.2), he J₀, map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]
        rw [hcomp]
        exact hB.mul_left _
      have hC := (hf.mul_left ((Ideal.absNorm 𝔠 : ℕ) : ℂ)).sub hA
      have he2 : (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} ↦
          (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) =
          fun I ↦ ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * f I - ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
        funext I
        simp only [f, classWeight]
        split_ifs <;> push_cast <;> ring
      rw [he2, show Tc s =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * (((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-s) * Z (τ c) s) - Z c s by
        simp only [Tc]; ring]
      exact hC
    let e_ray : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I (a' c)} ≃
        {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1} :=
      { toFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 (hrel_a' c)⟩
        invFun := fun I ↦ ⟨I.1, I.2.1, rayRel_trans I.2.2 (rayRel_symm (hrel_a' c))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum_a' : ∀ s : ℂ, 1 < s.re → HasSum
        (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I (a' c)} ↦
          (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))
        (Tc s) := fun s hs ↦
      e_ray.hasSum_iff.mpr (hsum_c s hs)
    have hvin : ∀ j i, v' c j i ∉ 𝔠 * 𝔟 c := fun j i hmem ↦
      hW (v' c j i) (hmemW c j i) (Ideal.mul_le_left hmem)
    obtain ⟨q₀, q_k', hT0, hTk, hq0_le, hqk_le, hcong_c⟩ :=
      classTwist_value_cong F 𝔣 (a' c) (𝔟 c) 𝔠 M h𝔣M (J c) (r' c) (y c) (v' c)
        (hP c) h𝔠p h𝔠N h2N (hnd_b c) hvin Tc hdiff hsum_a' k hk
    have hq0_eq :
        (Ideal.absNorm 𝔠 : ℚ) * rayZetaVal F 𝔣 (τ c).1 h𝔣 (hSc _ (τ c).2) 1 le_rfl -
          rayZetaVal F 𝔣 c.1 h𝔣 (hSc _ c.2) 1 le_rfl = q₀ := by
      have h0 : Tc 0 = ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * Z (τ c) (1 - ((1 : ℕ) : ℂ)) - Z c (1 - ((1 : ℕ) : ℂ)) := by
        simp [Tc]
      rw [h0] at hT0
      dsimp only [Z] at hT0
      rw [canonicalRayZeta_at_one_sub, canonicalRayZeta_at_one_sub] at hT0
      exact_mod_cast hT0
    have hqk_eq :
        (Ideal.absNorm 𝔠 : ℚ) ^ k * rayZetaVal F 𝔣 (τ c).1 h𝔣 (hSc _ (τ c).2) k hk -
          rayZetaVal F 𝔣 c.1 h𝔣 (hSc _ c.2) k hk = q_k' := by
      have he : -(1 - (k : ℂ)) = ((k - 1 : ℕ) : ℂ) := by
        push_cast [Nat.cast_sub hk]
        ring
      have hpow : ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-(1 - (k : ℂ))) =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ k := by
        rw [he, Complex.cpow_natCast, ← pow_succ', Nat.sub_add_cancel hk]
      have h0 : Tc (1 - (k : ℂ)) =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ k * Z (τ c) (1 - (k : ℂ)) - Z c (1 - (k : ℂ)) := by
        simp only [Tc]
        rw [hpow]
      rw [h0] at hTk
      dsimp only [Z] at hTk
      rw [canonicalRayZeta_at_one_sub _ _ _ _ _ _ hk,
        canonicalRayZeta_at_one_sub _ _ _ _ _ _ hk] at hTk
      exact_mod_cast hTk
    dsimp only
    rw [hq0_eq, hqk_eq]
    exact ⟨hq0_le, hqk_le, hcong_c c.1 (hSc _ c.2) (rayRel_symm (hrel_a' c))⟩

end Lib.DeligneRibet.PadicLFunction
