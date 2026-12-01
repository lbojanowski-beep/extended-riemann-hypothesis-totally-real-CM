module

public import Lib.BrumerStark.LayerFields
public import Lib.ClassField.Global.Chebotarev
public import Lib.DeligneRibet.Bridge
public import Lib.DeligneRibet.PadicLFunction.GaloisRayBridge
public import Lib.DeligneRibet.PadicLFunction.ShintaniCongruence
public import Lib.BrumerStark.IwasawaStickelberger
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex

/-!
# Generalized `ℓ`-adic Deligne–Ribet Congruence, Integral `Θ_sharp`, and Universal `Y_e`

Provides the analytic and `ℓ`-adic Stickelberger inputs needed by both `DyadicBound` (`ℓ = 2`,
consuming `Lib.Unformalized.stickelberger_annihilates_classGroup_twoPrimary`) and
`OddFittingBound` (odd `ℓ`, consuming `Lib.Unformalized.stickelberger_mem_fittingIdeal`):

1. **Generalized `ℓ`-adic Shintani congruence:** `exists_avoid_cong_prime_k_prime` generalizes
   `Lib.DeligneRibet.PadicLFunction.exists_avoid_cong_prime_k` from `2` to any prime `ℓ`.
2. **Integral Stickelberger element `Θ_sharp ∈ ℤ[Gal(H_b / F)]` and Deligne–Ribet `(8.2)`
   congruence:** `exists_integral_stickelberger_and_cong` constructs, for any finite place `q` of
   `F` lying over a rational prime `p_q > max ℓ ([H_b : ℚ] + 1)`, the integral Stickelberger
   element `Θ_sharp` satisfying the Stickelberger interpolation identity `hΘ` and proves the
   mod-`ℓ^b`
   congruence relating `∑_σ Θ_sharp(σ) ε(σ)^(e+1) κ_b(σ)^e` to
   `P_e = (1 - ε(q)^(e+1) N(q)^(e+1)) L_{S_ℓ}(ε^(e+1), -e)`.
3. **Unconditional functional-equation bound:** `heckeFunctionalEqBoundAt_cmQuadChar_pow` proves
   `HeckeFunctionalEqBoundAt F (cmQuadChar E ^ n) _ n` for every `n ≥ 2` and CM `E` with
   `[New.HasPrimitiveRoot5040 E]`.
4. **Universal `b`- and `ℓ`-independent `Y_e` and Chebotarev prime choice:**
   `exists_universal_critVal_bound` packages ONE nonzero natural number `Y_e` with explicit
   `log Y_e` bound and, for every prime `ℓ` and layer `b`, a prime `q` of `F` with
   `p_q > max ℓ ([H_b : ℚ] + 1)` such that `0 ≤ padicValRat ℓ P_e ≤ padicValNat ℓ Y_e`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
  Lib.Iwasawa Lib.DeligneRibet Lib.DeligneRibet.PadicLFunction
  Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
  GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
  GlobalTheory.CompanionTheory.DegOneRay
open scoped NumberField MonoidAlgebra BigOperators nonZeroDivisors

namespace Lib.BrumerStark

private lemma norm_sum_le_of_forall_le {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ_[ℓ]) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a t)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma norm_sub_le_max_padic {ℓ : ℕ} [Fact ℓ.Prime] (a b : ℚ_[ℓ]) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

/-! ### Section 1: Generalized `ℓ`-adic Shintani congruence (`2 → ℓ`) -/

private lemma exists_pow_mul_sum_three_gen {J : Type} (S : Finset J) (l : ℕ)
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
    rw [h1, h₀ j]; push_cast; rfl
  · rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : K j ≤ K' := hle_all j hj
    have h1 : (l : ℚ) ^ K' * qₚ j = (l : ℚ) ^ (K' - K j) * ((l : ℚ) ^ K j * qₚ j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [h1, hₚ j]; push_cast; rfl
  · rw [Finset.mul_sum, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : K j ≤ K' := hle_all j hj
    have h1 : (l : ℚ) ^ K' * (qₚ j - c₀ j * q₀ j) =
        (l : ℚ) ^ (K' - K j) * ((l : ℚ) ^ K j * (qₚ j - c₀ j * q₀ j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [h1, hd j]; push_cast; ring

private lemma padic_norm_le_prime_pow_neg_of_mul_eq_dvd {ℓ : ℕ} [Fact ℓ.Prime]
    {q : ℚ} {D_nat M : ℕ} {z : ℤ}
    (hD_cop : ¬ ℓ ∣ D_nat) (hD_ne : D_nat ≠ 0)
    (heq : (D_nat : ℚ) * q = ((ℓ : ℤ) ^ M * z : ℤ)) :
    ‖(q : ℚ_[ℓ])‖ ≤ (ℓ : ℝ) ^ (-(M : ℤ)) := by
  have hcast : (D_nat : ℚ_[ℓ]) * (q : ℚ_[ℓ]) = ((ℓ : ℚ_[ℓ]) ^ M) * (z : ℚ_[ℓ]) := by
    have h := congrArg (Rat.cast : ℚ → ℚ_[ℓ]) heq
    push_cast at h
    exact h
  have hD_norm : ‖(D_nat : ℚ_[ℓ])‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hD_ne)]
    have hv : (D_nat : ℚ_[ℓ]).valuation = 0 := by
      rw [Padic.valuation_natCast, multiplicity_eq_zero_of_not_dvd hD_cop]
      rfl
    simp [hv]
  have hℓ_norm : ‖((ℓ : ℚ_[ℓ]) ^ M)‖ = (ℓ : ℝ) ^ (-(M : ℤ)) := by
    rw [norm_pow, Padic.norm_p, zpow_neg, zpow_natCast, inv_pow]
  have hz_norm : ‖(z : ℚ_[ℓ])‖ ≤ 1 := Padic.norm_int_le_one z
  have hnorm_eq := congrArg norm hcast
  rw [norm_mul, norm_mul, hD_norm, one_mul, hℓ_norm] at hnorm_eq
  rw [hnorm_eq]
  exact mul_le_of_le_one_right (by positivity) hz_norm

private lemma dvd_absNorm_of_natCast_mem_gen {F : Type} [Field F] [NumberField F]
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

private lemma not_mem_of_lt_absNorm_prime_gen {F : Type} [Field F] [NumberField F]
    {l : ℕ} (hl : l.Prime) {a : Ideal (𝓞 F)} (ha_p : a.IsPrime)
    (ha_norm : (Ideal.absNorm a).Prime) (h_lt : l < Ideal.absNorm a) : (l : 𝓞 F) ∉ a := by
  intro hmem
  have hdvd := dvd_absNorm_of_natCast_mem_gen hl ha_p hmem
  have hl_eq := (Nat.prime_dvd_prime_iff_eq hl ha_norm).mp hdvd
  omega

/-- `ℓ`-adic integrality and `mod ℓ^M` congruence between `T 0` and `T (1 - k)` for the
`𝔠`-smoothed partial zeta function `T` of a ray class `𝔞` mod `𝔣` when `𝔣 ≤ powMod F ℓ M`,
`ℓ ≠ N(𝔠)`, and `ℓ ∤ N(𝔟)`. -/
theorem classTwist_value_cong_prime (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (𝔣 𝔞 𝔟 𝔠 : Ideal (𝓞 F)) (M : ℕ) (h𝔣M : 𝔣 ≤ powMod F ℓ M)
    (J : Type) [Fintype J] (r : J → ℕ) (y : J → 𝓞 F) (v : ∀ j, Fin (r j) → 𝓞 F)
    (hP : ClassParam 𝔣 𝔞 𝔟 r y v) (_h𝔠 : 𝔠.IsPrime) (hN : (Ideal.absNorm 𝔠).Prime)
    (hℓN : ℓ ≠ Ideal.absNorm 𝔠) (hℓb : ¬ ℓ ∣ Ideal.absNorm 𝔟)
    (hv : ∀ j i, v j i ∉ 𝔠 * 𝔟)
    (T : ℂ → ℂ) (hT : DifferentiableOn ℂ T {1}ᶜ)
    (hS : ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} ↦
        (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) (T s))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ q₀ q_k : ℚ,
      T 0 = (q₀ : ℂ) ∧ T (1 - (k : ℂ)) = (q_k : ℂ) ∧
      ‖(q₀ : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(q_k : ℚ_[ℓ])‖ ≤ 1 ∧
      ∀ I₀ : Ideal (𝓞 F), CoprimeTo F 𝔣 I₀ → RayRel F 𝔣 I₀ 𝔞 →
        ‖(q_k : ℚ_[ℓ]) - ((Ideal.absNorm I₀ : ℚ_[ℓ]) ^ (k - 1)) * (q₀ : ℚ_[ℓ])‖ ≤
          (ℓ : ℝ) ^ (-(M : ℤ)) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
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
  set p : ℕ := k - 1 with hp_def
  have hcone_prod : ∀ (j : J) (m : Fin (r j) → ℕ),
      (∏ σ : F →+* ℝ, (σ ((y j : 𝓞 F) : F) + ∑ i, σ ((v j i : 𝓞 F) : F) * (m i : ℝ)) ^ p) =
        ((Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) ^ p : ℕ) : ℝ) := fun j m ↦ by
    have h1 : ∏ σ : F →+* ℝ, (σ ((y j : 𝓞 F) : F) + ∑ i, σ ((v j i : 𝓞 F) : F) * (m i : ℝ)) =
        ((Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) : ℕ) : ℝ) := by
      rw [← prod_real_embeddings_eq_absNorm _ (totPos_conePt (hy j).2 (fun i ↦ (hvv j i).2) m)]
      exact Finset.prod_congr rfl fun σ _ ↦ (embedding_conePt σ (y j) (v j) m).symm
    rw [Finset.prod_pow, h1]; push_cast; rfl
  have hmod_m : ∀ (j : J) (m : Fin (r j) → ℕ),
      Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) ^ p ≡
        Ideal.absNorm (Ideal.span {y j}) ^ p [MOD ℓ ^ M] := by
    intro j m
    have hrel_jm : RayRel F 𝔣 (e ⟨j, m⟩).1 (e ⟨j, 0⟩).1 :=
      rayRel_trans (e ⟨j, m⟩).2.2 (rayRel_symm (e ⟨j, 0⟩).2.2)
    have hrel_ℓM : RayRel F (powMod F ℓ M) (e ⟨j, m⟩).1 (e ⟨j, 0⟩).1 :=
      PositivityTheory.PfDRL.rayRel_mono h𝔣M hrel_jm
    have hnorm_mod : Ideal.absNorm (e ⟨j, m⟩).1 ≡ Ideal.absNorm (e ⟨j, 0⟩).1 [MOD ℓ ^ M] :=
      PositivityTheory.PfDRL.absNorm_modEq F ℓ M hrel_ℓM
    have hspan_m : Ideal.absNorm (Ideal.span {conePt (y j) (v j) m}) =
        Ideal.absNorm (e ⟨j, m⟩).1 * Ideal.absNorm 𝔟 := by
      unfold conePt; rw [← he ⟨j, m⟩, map_mul]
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
        (((ℓ : ℤ) ^ M * zd : ℤ) : ℚ) := by
    intro j
    obtain ⟨r₀, rₚ, Kj, z₀, zₚ, zd, h0, hp_v, hz₀, hzₚ, hzd⟩ :=
      abelValue_cong_zero (F →+* ℝ) (r j) l
        (fun (σ : F →+* ℝ) i ↦ σ ((v j i : 𝓞 F) : F))
        (fun (σ : F →+* ℝ) ↦ σ ((y j : 𝓞 F) : F))
        (coneWeight l (𝔠 * 𝔟) (y j) (v j)) (by rw [hcard]; exact hr j) hl0
        (fun σ i ↦ (hvv j i).2 σ) (fun σ ↦ (hy j).2 σ) (hw j)
        (fun m ↦ Integrality.coneWeight_int l _ _ _ m) (Tc j) (hTcd j).differentiableOn
        (hTcs j) p ((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℤ) ((ℓ : ℤ) ^ M)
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
  obtain ⟨K', Z₀, Zₚ, Zd, hK_le, hZ₀, hZₚ, hZd⟩ := exists_pow_mul_sum_three_gen Finset.univ l r₀ rₚ
    (fun j ↦ ((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ)) ((ℓ : ℤ) ^ M) Kj z₀ zₚ zd
    hz₀ hzₚ hzd
  have h1k_ne : (1 - (k : ℂ)) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff, Ne, sub_eq_self]
    exact_mod_cast (by omega : k ≠ 0)
  have h0_mem : (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hs_eq : (1 - (k : ℂ)) = -(p : ℂ) := by
    rw [hp_def, Nat.cast_sub hk]; push_cast; ring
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
  have hl_cop : ¬ ℓ ∣ l := fun hℓl ↦ hℓN ((Nat.prime_dvd_prime_iff_eq hℓ hN).mp hℓl)
  have h_lK_cop : ¬ ℓ ∣ l ^ K' := fun h ↦ hl_cop (hℓ.dvd_of_dvd_pow h)
  have h_bp_cop : ¬ ℓ ∣ Ideal.absNorm 𝔟 ^ p := fun h ↦ hℓb (hℓ.dvd_of_dvd_pow h)
  have h_lK_ne : l ^ K' ≠ 0 := pow_ne_zero K' hl0.ne'
  have h_bp_ne : Ideal.absNorm 𝔟 ^ p ≠ 0 := pow_ne_zero p hNb
  have hq0_int : ‖(q₀ : ℚ_[ℓ])‖ ≤ 1 := by
    have h := padic_norm_le_prime_pow_neg_of_mul_eq_dvd (ℓ := ℓ) (M := 0) (D_nat := l ^ K') (z := Z₀)
      h_lK_cop h_lK_ne (by simpa only [pow_zero, one_mul, Nat.cast_pow] using hZ₀)
    simpa only [Nat.cast_zero, neg_zero, zpow_zero] using h
  have hqk_int : ‖(q_k : ℚ_[ℓ])‖ ≤ 1 := by
    have heq_k : ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) * q_k = ((ℓ : ℤ) ^ 0 * Zₚ : ℤ) := by
      dsimp only [q_k]
      have hbpQ : (Ideal.absNorm 𝔟 : ℚ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr hNb)
      calc ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) * (((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹ * ∑ j, rₚ j)
          = (l : ℚ) ^ K' * (((Ideal.absNorm 𝔟 : ℚ) ^ p * ((Ideal.absNorm 𝔟 : ℚ) ^ p)⁻¹) * ∑ j, rₚ j) := by
              push_cast; ring
        _ = (l : ℚ) ^ K' * ∑ j, rₚ j := by rw [mul_inv_cancel₀ hbpQ, one_mul]
        _ = (Zₚ : ℚ) := hZₚ
        _ = ((ℓ : ℤ) ^ 0 * Zₚ : ℤ) := by simp
    have hcop : ¬ ℓ ∣ (l ^ K' * Ideal.absNorm 𝔟 ^ p) := fun h ↦
      (hℓ.dvd_mul.mp h).elim h_lK_cop h_bp_cop
    have h := padic_norm_le_prime_pow_neg_of_mul_eq_dvd (ℓ := ℓ) (M := 0) hcop
      (mul_ne_zero h_lK_ne h_bp_ne) heq_k
    simpa only [Nat.cast_zero, neg_zero, zpow_zero] using h
  refine ⟨q₀, q_k, hT0, hTk, hq0_int, hqk_int, fun I₀ _ hI₀_rel ↦ ?_⟩
  have hmod_I₀ : ∀ j : J,
      Ideal.absNorm (Ideal.span {y j}) ^ p ≡ (Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p [MOD ℓ ^ M] := by
    intro j
    have hrel_j : RayRel F 𝔣 (e ⟨j, 0⟩).1 I₀ := rayRel_trans (e ⟨j, 0⟩).2.2 (rayRel_symm hI₀_rel)
    have hnorm_j : Ideal.absNorm (e ⟨j, 0⟩).1 ≡ Ideal.absNorm I₀ [MOD ℓ ^ M] :=
      PositivityTheory.PfDRL.absNorm_modEq F ℓ M (PositivityTheory.PfDRL.rayRel_mono h𝔣M hrel_j)
    have hspan_0 : Ideal.absNorm (Ideal.span {y j}) =
        Ideal.absNorm (e ⟨j, 0⟩).1 * Ideal.absNorm 𝔟 := by
      have h0 := he ⟨j, 0⟩
      rw [show y j + ∑ i, ((0 : Fin (r j) → ℕ) i : 𝓞 F) * v j i = y j by simp] at h0
      rw [← h0, map_mul]
    rw [hspan_0]
    exact (hnorm_j.mul_right (Ideal.absNorm 𝔟)).pow p
  have hterm_j : ∀ j : J, ∃ z' : ℤ,
      (l : ℚ) ^ K' * ((((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) -
        ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p : ℕ)) * r₀ j) = ((ℓ : ℤ) ^ M * z' : ℤ) := by
    intro j
    obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (hmod_I₀ j).symm
    have hle : Kj j ≤ K' := hK_le j (Finset.mem_univ j)
    refine ⟨t * (l : ℤ) ^ (K' - Kj j) * z₀ j, ?_⟩
    have htQ : (((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) -
        ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p : ℕ)) = ((ℓ : ℤ) ^ M : ℚ) * (t : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) ht
      push_cast at h ⊢; linarith
    have hK_r : (l : ℚ) ^ K' * r₀ j = ((l : ℤ) ^ (K' - Kj j) * z₀ j : ℤ) := by
      have h1 : (l : ℚ) ^ K' * r₀ j = (l : ℚ) ^ (K' - Kj j) * ((l : ℚ) ^ Kj j * r₀ j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [h1, hz₀ j]; push_cast; rfl
    rw [htQ]
    calc (l : ℚ) ^ K' * (((ℓ : ℤ) ^ M : ℚ) * (t : ℚ) * r₀ j)
        = ((ℓ : ℤ) ^ M : ℚ) * (t : ℚ) * ((l : ℚ) ^ K' * r₀ j) := by ring
      _ = ((ℓ : ℤ) ^ M : ℚ) * (t : ℚ) * (((l : ℤ) ^ (K' - Kj j) * z₀ j : ℤ) : ℚ) := by rw [hK_r]
      _ = ((ℓ : ℤ) ^ M * (t * (l : ℤ) ^ (K' - Kj j) * z₀ j) : ℤ) := by push_cast; ring
  choose z_err hz_err using hterm_j
  have hbpQ : (Ideal.absNorm 𝔟 : ℚ) ^ p ≠ 0 := pow_ne_zero p (Nat.cast_ne_zero.mpr hNb)
  have hdiff_eq :
      ((l ^ K' * Ideal.absNorm 𝔟 ^ p : ℕ) : ℚ) *
        (q_k - ((Ideal.absNorm I₀ : ℚ) ^ p) * q₀) =
        ((ℓ : ℤ) ^ M * (Zd + ∑ j : J, z_err j) : ℤ) := by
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
      push_cast; ring
    rw [hsplit, hZd]
    have hsum_err : ∑ j : J, (l : ℚ) ^ K' * ((((Ideal.absNorm (Ideal.span {y j}) ^ p : ℕ) : ℚ) -
        ((Ideal.absNorm I₀ * Ideal.absNorm 𝔟) ^ p : ℕ)) * r₀ j) =
        ((ℓ : ℤ) ^ M * ∑ j : J, z_err j : ℤ) := by
      rw [Finset.mul_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hz_err j
    rw [hsum_err]; push_cast; ring
  have hcop : ¬ ℓ ∣ (l ^ K' * Ideal.absNorm 𝔟 ^ p) := fun h ↦
    (hℓ.dvd_mul.mp h).elim h_lK_cop h_bp_cop
  have hnorm := padic_norm_le_prime_pow_neg_of_mul_eq_dvd (ℓ := ℓ) (M := M) hcop
    (mul_ne_zero h_lK_ne h_bp_ne) hdiff_eq
  simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using hnorm

/-- Generalized `exists_avoid_cong_prime_k` for an arbitrary prime `ℓ`. -/
theorem exists_avoid_cong_prime_k_prime {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (𝔣 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (M : ℕ) (h𝔣M : 𝔣 ≤ powMod F ℓ M)
    (S : Finset (Ideal (𝓞 F))) (hSc : ∀ a ∈ S, CoprimeTo F 𝔣 a)
    (hSinj : ∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b)
    (hScov : ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a) :
    ∃ W : Finset (𝓞 F), (∀ x ∈ W, x ≠ 0) ∧
      ∀ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime → ℓ ≠ Ideal.absNorm 𝔠 →
        CoprimeTo F 𝔣 𝔠 → (∀ x ∈ W, x ∉ 𝔠) →
        ∃ τ : Equiv.Perm S, (∀ c, RayRel F 𝔣 (𝔠 * (τ c).1) c.1) ∧
          ∀ (k : ℕ) (hk : 1 ≤ k) (c : S),
            let q₁ : ℚ := (Ideal.absNorm 𝔠 : ℚ) * rayZetaVal F 𝔣 (τ c).1 h𝔣 (hSc _ (τ c).2) 1 le_rfl -
              rayZetaVal F 𝔣 c.1 h𝔣 (hSc _ c.2) 1 le_rfl
            let q_k : ℚ := (Ideal.absNorm 𝔠 : ℚ) ^ k * rayZetaVal F 𝔣 (τ c).1 h𝔣 (hSc _ (τ c).2) k hk -
              rayZetaVal F 𝔣 c.1 h𝔣 (hSc _ c.2) k hk
            ‖(q₁ : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(q_k : ℚ_[ℓ])‖ ≤ 1 ∧
            ‖(q_k : ℚ_[ℓ]) - ((Ideal.absNorm c.1 : ℚ_[ℓ]) ^ (k - 1)) * (q₁ : ℚ_[ℓ])‖ ≤
              (ℓ : ℝ) ^ (-(M : ℤ)) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨ι, _, r, v, hdom⟩ := exists_coneDomain F 𝔣 h𝔣
  have hℓ0 : (ℓ : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓ_bot : (Ideal.span {(ℓ : 𝓞 F)} : Ideal (𝓞 F)) ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hℓ0
  let 𝔣ℓ : Ideal (𝓞 F) := Ideal.span {(ℓ : 𝓞 F)} * 𝔣
  have h𝔣ℓ : 𝔣ℓ ≠ ⊥ := mul_ne_zero hℓ_bot h𝔣
  have hdat : ∀ c : S, ∃ (a' 𝔟 : Ideal (𝓞 F)) (J : Type) (_ : Fintype J)
      (r' : J → ℕ) (y : J → 𝓞 F) (v' : ∀ j, Fin (r' j) → 𝓞 F),
      RayRel F 𝔣 a' c.1 ∧ ClassParam 𝔣 a' 𝔟 r' y v' ∧ ¬ ℓ ∣ Ideal.absNorm 𝔟 := by
    intro c
    obtain ⟨a', ha'p, ha'Np, ha'lt, ha'cop, ha'rel, -⟩ :=
      exists_degOne_prime_in_rayClass F 𝔣 c.1 h𝔣 (hSc c.1 c.2) ∅ ℓ
        fun _ h ↦ absurd h (Finset.notMem_empty _)
    have ha'ℓ_not : (ℓ : 𝓞 F) ∉ a' := not_mem_of_lt_absNorm_prime_gen hℓ ha'p ha'Np ha'lt
    have ha'ℓ_cop : a' ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
      by_contra hne
      have heq := (ha'p.isMaximal ha'cop.1).eq_of_le hne le_sup_left
      exact ha'ℓ_not (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have ha'cop_fℓ : CoprimeTo F 𝔣ℓ a' :=
      ⟨ha'cop.1, Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr ha'ℓ_cop).mul_right
          (Ideal.isCoprime_iff_sup_eq.mpr ha'cop.2))⟩
    obtain ⟨𝔟, x₀, hb, hx0, hx1, hxp, hab⟩ := exists_complement h𝔣ℓ ha'cop_fℓ
    obtain ⟨M_sc, w, hM_sc, hw⟩ := exists_scaled (𝔪 := 𝔟 * 𝔣) (mul_ne_zero hb.1 h𝔣) r v
    have hd := hdom.scale hM_sc (u := fun u i ↦ (w u i : F)) (fun u i ↦ (hw u i).2)
    obtain ⟨J, hJf, r', y, v', hP⟩ := classParam_of_scaled hb.1 hx0
      (Ideal.mul_le_right hx1) hxp hab hd
      (fun u i ↦ (Ideal.mul_le_left : 𝔟 * 𝔣 ≤ 𝔟) (hw u i).1)
      (fun u i ↦ (Ideal.mul_le_right : 𝔟 * 𝔣 ≤ 𝔣) (hw u i).1)
    have hb_ℓ : 𝔟 ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ :=
      top_le_iff.mp (hb.2.ge.trans (sup_le_sup_left Ideal.mul_le_left 𝔟))
    exact ⟨a', 𝔟, J, hJf, r', y, v', ha'rel, hP, PositivityTheory.PfDRL.not_dvd_absNorm hℓ hb_ℓ⟩
  choose a' 𝔟 J hJf r' y v' hrel_a' hP hnd_b using hdat
  let W : Finset (𝓞 F) := Finset.univ.biUnion
    fun c : S ↦ (Finset.univ : Finset ((j : J c) × Fin (r' c j))).image fun p ↦ v' c p.1 p.2
  have hmemW : ∀ c j i, v' c j i ∈ W := fun c j i ↦
    Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨j, i⟩, Finset.mem_univ _, rfl⟩⟩
  refine ⟨W, fun x hx ↦ ?_, fun 𝔠 h𝔠p h𝔠N hℓN h𝔠_cop hW ↦ ?_⟩
  · simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨c, p, rfl⟩ := hx
    exact fun h0 ↦ TotPos.ne_zero ((hP c).2.2.1 p.1 p.2).2 (by simp [h0])
  · obtain ⟨τ, hshift⟩ := shift_perm F 𝔣 𝔠 S h𝔠_cop.1 h𝔠_cop.2 hSc hSinj hScov
    have hτ : ∀ c : S, RayRel F 𝔣 (𝔠 * (τ c).1) c.1 := fun c ↦ by
      obtain ⟨e, he⟩ := hshift c
      have h0 := (e ⟨(τ c).1, hSc _ (τ c).2, rayRel_refl _⟩).2.1.2
      rw [he] at h0; exact h0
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
        funext I; simp only [f, classWeight]; split_ifs <;> push_cast <;> ring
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
        (Tc s) := fun s hs ↦ e_ray.hasSum_iff.mpr (hsum_c s hs)
    have hvin : ∀ j i, v' c j i ∉ 𝔠 * 𝔟 c := fun j i hmem ↦
      hW (v' c j i) (hmemW c j i) (Ideal.mul_le_left hmem)
    obtain ⟨q₀, q_k', hT0, hTk, hq0_le, hqk_le, hcong_c⟩ :=
      classTwist_value_cong_prime F ℓ 𝔣 (a' c) (𝔟 c) 𝔠 M h𝔣M (J c) (r' c) (y c) (v' c)
        (hP c) h𝔠p h𝔠N hℓN (hnd_b c) hvin Tc hdiff hsum_a' k hk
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
        push_cast [Nat.cast_sub hk]; ring
      have hpow : ((Ideal.absNorm 𝔠 : ℕ) : ℂ) * ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ (-(1 - (k : ℂ))) =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ k := by
        rw [he, Complex.cpow_natCast, ← pow_succ', Nat.sub_add_cancel hk]
      have h0 : Tc (1 - (k : ℂ)) =
          ((Ideal.absNorm 𝔠 : ℕ) : ℂ) ^ k * Z (τ c) (1 - (k : ℂ)) - Z c (1 - (k : ℂ)) := by
        simp only [Tc]; rw [hpow]
      rw [h0] at hTk
      dsimp only [Z] at hTk
      rw [canonicalRayZeta_at_one_sub _ _ _ _ _ _ hk,
        canonicalRayZeta_at_one_sub _ _ _ _ _ _ hk] at hTk
      exact_mod_cast hTk
    dsimp only
    rw [hq0_eq, hqk_eq]
    exact ⟨hq0_le, hqk_le, hcong_c c.1 (hSc _ c.2) (rayRel_symm (hrel_a' c))⟩

/-! ### Section 2: `ℓ`-power admissible modulus, `galCharToHecke` ray-zeta formula, and `layerCycChar` -/

/-- Any finite abelian extension `H / F` unramified outside `primesDividing F ℓ` admits a full-real
modulus with finite part `(ℓ^N)` for some `N ≥ max 1 b`. -/
theorem prime_pow_conductor_isAdmissible {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (ℓ : ℕ) [Fact ℓ.Prime] (b : ℕ)
    (hunram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ primesDividing F ℓ →
      Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    ∃ N : ℕ, max 1 b ≤ N ∧ ∃ hbot : Ideal.span {(ℓ : 𝓞 F) ^ N} ≠ ⊥,
      IsAdmissibleModulus F H (fullRealModulus (Ideal.span {(ℓ : 𝓞 F) ^ N}) hbot) ∧
      (fullRealModulus (Ideal.span {(ℓ : 𝓞 F) ^ N}) hbot).support = primesDividing F ℓ := by
  have hℓ : ℓ.Prime := Fact.out
  let cond := abelianConductor F H
  let N : ℕ := max (max 1 b) (cond.support.sup cond.exponent)
  have hN_ge : max 1 b ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := (le_max_left 1 b).trans hN_ge
  have hℓne : ((ℓ : 𝓞 F) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hbot : Ideal.span {(ℓ : 𝓞 F) ^ N} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hℓne
  refine ⟨N, hN_ge, hbot, ?_, ?_⟩
  · rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff]
    refine ⟨?_, fun w _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)⟩
    rw [Ideal.dvd_iff_le, fullRealModulus]
    dsimp only
    rw [Ideal.span_singleton_le_iff_mem]
    refine Modulus.mem_finitePart_of_forall_mem_pow_exponent cond fun v hv ↦ ?_
    have hv_mem : v ∈ cond.support := (Modulus.mem_support_iff cond v).mpr hv
    have hv_pos : 0 < cond.exponent v := Modulus.exponent_pos_of_mem_support hv_mem
    have hℓv : (ℓ : 𝓞 F) ∈ v.asIdeal := by
      by_contra hℓnot
      have hv_notS : v ∉ primesDividing F ℓ := fun hm ↦ hℓnot (mem_primesDividing.mp hm)
      obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
      have hQ₀ne : Q₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀
      have hur : Algebra.IsUnramifiedAt (𝓞 F) Q₀ := hunram v hv_notS Q₀ hQ₀p hQ₀lo
      let w : HeightOneSpectrum (𝓞 H) := ⟨Q₀, hQ₀p, hQ₀ne⟩
      have : w.asIdeal.LiesOver v.asIdeal := hQ₀lo
      have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      have : Finite (𝓞 H ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
      have := HeightOneSpectrum.isAbelianGalois_adicCompletion v w
      open scoped AdicCompletionExtension in
      have hexp0 : cond.exponent v = 0 := by
        rw [exponent_abelianConductor v w, TauCeti.ClassFieldTheory.conductorExponent_eq_zero_iff,
          TauCeti.isUnramified_iff_ramificationIndex_eq_one,
          HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff]
        exact hur
      omega
    have hleN : cond.exponent v ≤ N := le_max_of_le_right (Finset.le_sup hv_mem)
    have hpow : (ℓ : 𝓞 F) ^ cond.exponent v ∈ v.asIdeal ^ cond.exponent v :=
      Ideal.pow_mem_pow hℓv (cond.exponent v)
    have hmul : (ℓ : 𝓞 F) ^ N =
        (ℓ : 𝓞 F) ^ cond.exponent v * (ℓ : 𝓞 F) ^ (N - cond.exponent v) := by
      rw [← pow_add, Nat.add_sub_cancel' hleN]
    rw [hmul]
    exact Ideal.mul_mem_right _ _ hpow
  · ext v
    rw [Modulus.mem_support_iff, mem_primesDividing, fullRealModulus]
    dsimp only
    constructor
    · intro hdvd
      have hpow : (ℓ : 𝓞 F) ^ N ∈ v.asIdeal :=
        (Ideal.span_singleton_le_iff_mem _).mp (Ideal.le_of_dvd hdvd)
      exact v.isPrime.mem_of_pow_mem N hpow
    · intro hℓv
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact v.asIdeal.pow_mem_of_mem hℓv N hN1

theorem galCharToHecke_isUnramifiedAt {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (ψ : (H ≃ₐ[F] H) →* ℂˣ) (v : HeightOneSpectrum (𝓞 F))
    (hv : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    (galCharToHecke F H ψ).IsUnramifiedAt v := by
  rw [NumberField.HeckeCharacter.isUnramifiedAt_iff]
  intro u
  have hu_unit : IsUnit ((u : v.adicCompletionIntegers F) : v.adicCompletion F) :=
    IsUnit.map (v.adicCompletionIntegers F).subtype u.isUnit
  have hu_val : Valued.v ((u : v.adicCompletionIntegers F) : v.adicCompletion F) = 1 :=
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mp u.isUnit
  have hu_valu : ValuativeRel.valuation (v.adicCompletion F) (hu_unit.unit : v.adicCompletion F) = 1 := by
    have heqv : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsEquiv
        (ValuativeRel.valuation (v.adicCompletion F)) := ValuativeRel.isEquiv _ _
    have hle1 : ValuativeRel.valuation (v.adicCompletion F) (hu_unit.unit : v.adicCompletion F) ≤ 1 := by
      have h := (heqv (hu_unit.unit : v.adicCompletion F) 1).mp
      rw [map_one, map_one] at h; exact h hu_val.le
    have hge1 : 1 ≤ ValuativeRel.valuation (v.adicCompletion F) (hu_unit.unit : v.adicCompletion F) := by
      have h := (heqv 1 (hu_unit.unit : v.adicCompletion F)).mp
      rw [map_one, map_one] at h; exact h hu_val.ge
    exact le_antisymm hle1 hge1
  have hu_norm : normalizedValuation (v.adicCompletion F) hu_unit.unit = 1 :=
    (TauCeti.normalizedValuation_eq_one_iff hu_unit.unit).mpr hu_valu
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 H) v
  have hw_lies : w.asIdeal.LiesOver v.asIdeal := hw ▸ inferInstance
  have hw_unr : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := hv w.asIdeal w.isPrime hw_lies
  have hart_loc : localArtinAt F H v hu_unit.unit = 1 :=
    localArtinAt_eq_one_of_normalizedValuation_eq_one v w hu_norm
  have hart_glob : ideleClassArtinMap F H
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v hu_unit.unit) = 1 := by
    refine Group.Abelianization.of_injective ?_
    have h1 := of_ideleClassArtinMap F H IsSepClosed.lift
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v hu_unit.unit)
    rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul] at h1
    rw [IdeleClassGroup.ofAdicCompletion_apply, h1, hart_loc, map_one]
  change (NumberField.HeckeCharacter.restrict (galCharToHecke F H ψ) v)
      (hu_unit.unit : v.adicCompletion F) = 1
  rw [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom_coe]
  dsimp only [MonoidHom.comp_apply, MonoidHom.coe_toHomUnits, galCharToHecke,
    ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [hart_glob, map_one, Units.val_one]

theorem galCharToHecke_localValue {F H : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (ψ : (H ≃ₐ[F] H) →* ℂˣ) (𝔪 : Modulus F) (hadm : IsAdmissibleModulus F H 𝔪)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ 𝔪.support) :
    (galCharToHecke F H ψ).localValue v =
      (ψ (rayClassArtinMap 𝔪 hadm (idealClass 𝔪
        ⟨v.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩)) : ℂ) := by
  have hv_unr : Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := fun Q hQp hQl ↦ by
    let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
    have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
    have hw : w.under (𝓞 F) ∉ 𝔪.support := by
      have hEq : w.under (𝓞 F) = v := HeightOneSpectrum.ext hQl.over.symm
      rwa [hEq]
    exact hadm.isUnramifiedAt_of_notMem_support hw w
  have hu : (galCharToHecke F H ψ).IsUnramifiedAt v := galCharToHecke_isUnramifiedAt ψ v hv_unr
  obtain ⟨π, hπ_tau, hprime⟩ := exists_isUniformizer_primeIdeleClass_eq F v
  have hπ_val : (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).IsUniformizer (π : v.adicCompletion F) := by
    have hnorm : normalizedValuation (v.adicCompletion F) π = Multiplicative.ofAdd (1 : ℤ) :=
      (TauCeti.isUniformizer_def π).mp hπ_tau
    have hvwz : normalizedValuationWithZero (v.adicCompletion F) (π : v.adicCompletion F) =
        WithZero.exp (1 : ℤ) := by rw [normalizedValuationWithZero_coe, hnorm]; rfl
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at hvwz
    have hv_eq : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
      have h1 := congrArg (·⁻¹) hvwz; simpa using h1
    rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      ⟨(π : v.adicCompletion F), hv_eq⟩]
    exact hv_eq
  rw [hu.localValue_eq (π : v.adicCompletion F) hπ_val]
  simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
    NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
    MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, dite_eq_left π.isUnit]
  have hunit_eq : π.isUnit.unit = π := Units.ext rfl
  rw [hunit_eq]
  change (ψ (ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π)) : ℂ) = _
  rw [← hprime, ← rayClassArtinMap_rayClassQuotient hadm]
  congr 3
  let Iv : integralIdealsPrimeTo 𝔪 :=
    ⟨v.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hv)⟩
  rw [idealClass_apply]
  exact rayClassQuotient_primeIdeleClass (integralIdealsAwayHom F 𝔪.support Iv)
    (coe_integralIdealsAwayHom 𝔪.support Iv)

open Classical in
/-- Exact evaluation of `sDepletedHeckeL S (galCharToHecke F H ψ) _ (1 - n)` as a finite ray-class
partial-zeta sum over `RayClassGroup 𝔪` for any abstract finite abelian extension `H / F`. -/
theorem sDepletedHeckeL_galCharToHecke_eq_rayZetaSum {F H : Type} [Field F] [NumberField F]
    [IsTotallyReal F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (ψ : (H ≃ₐ[F] H) →* ℂˣ)
    (𝔪 : Modulus F) (hreal : IsFullRealModulus 𝔪) (hsupp : 𝔪.support = S)
    (hadm : IsAdmissibleModulus F H 𝔪) {n : ℕ} (hn : 1 ≤ n) :
    letI := Fintype.ofFinite (RayClassGroup 𝔪)
    sDepletedHeckeL S (galCharToHecke F H ψ) (galCharToHecke_isFiniteOrder F H ψ)
        (1 - (n : ℤ) : ℂ) =
      ∑ b : RayClassGroup 𝔪,
        (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * (rayZetaValMod 𝔪 b n hn : ℂ) := by
  let : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  let χ := galCharToHecke F H ψ
  let hfin := galCharToHecke_isFiniteOrder F H ψ
  let χa := New.Tower.toAlpogeHecke χ hfin
  let wχ : MultiplicativeIdealWeight F :=
    { toMonoidWithZeroHom :=
        { toFun := χa.coeff
          map_zero' := χa.coeff_bot
          map_one' := by rw [Ideal.one_eq_top]; exact χa.coeff_top
          map_mul' := χa.coeff_mul }
      finite_setOf_apply_eq_zero := by
        let cond := χa.conductor
        have hcond_ne : cond ≠ ⊥ := GroundTheory.Global.HeckeCharacter.conductor_ne_bot _
        have hcond_pos : 0 < Ideal.absNorm cond :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hcond_ne)
        refine (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F)
          (Ideal.absNorm cond)).subset fun v hv ↦ ?_
        have hdvd : v.asIdeal ∣ cond := by
          by_contra hndvd
          have hne : χa.coeff v.asIdeal ≠ 0 := by
            rw [GroundTheory.Global.HeckeCharacter.coeff_asIdeal_of_not_dvd _ hndvd]
            exact Circle.coe_ne_zero _
          exact hne hv
        exact Nat.le_of_dvd hcond_pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)) }
  have hwχ_eq : ∀ I : integralIdealsPrimeTo 𝔪,
      wχ I.1 = (ψ (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 I)) : ℂ) := by
    intro I
    have hind : ∀ (J : Ideal (𝓞 F))
        (hJp : Ideal.IsPrimeTo J (𝔪.support : Set (HeightOneSpectrum (𝓞 F)))),
        wχ J = (ψ (rayClassArtinMap 𝔪 hadm
          (idealClass 𝔪 ⟨J, mem_integralIdealsAway_iff_isPrimeTo.mpr hJp⟩)) : ℂ) := by
      intro J hJp
      refine hJp.induction_on
        (motive := fun x ↦ ∀ hx : Ideal.IsPrimeTo x (𝔪.support : Set (HeightOneSpectrum (𝓞 F))),
          wχ x = (ψ (rayClassArtinMap 𝔪 hadm
            (idealClass 𝔪 ⟨x, mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩)) : ℂ))
        (fun hx ↦ ?_) (fun P J₀ hP_not hJ₀_cop ih hx ↦ ?_) hJp
      · have h1 : (⟨⊤, mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
            integralIdealsPrimeTo 𝔪) = 1 := Subtype.ext Ideal.one_eq_top.symm
        rw [wχ.apply_top, h1, map_one, map_one, map_one, Units.val_one]
      · have hP_mem : P.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
          mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hP_not)
        have hJ₀_mem : J₀ ∈ integralIdealsPrimeTo 𝔪 :=
          mem_integralIdealsAway_iff_isPrimeTo.mpr hJ₀_cop
        have hmul_sub : (⟨P.asIdeal * J₀, mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
              integralIdealsPrimeTo 𝔪) = ⟨P.asIdeal, hP_mem⟩ * ⟨J₀, hJ₀_mem⟩ := Subtype.ext rfl
        rw [map_mul, hmul_sub, map_mul, map_mul, map_mul, Units.val_mul, ih hJ₀_cop]
        congr 1
        have hP_unr : Algebra.IsUnramifiedIn (𝓞 H) P.asIdeal := fun Q hQp hQl ↦ by
          let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q⟩
          have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
          have hw : w.under (𝓞 F) ∉ 𝔪.support := by
            have hEq : w.under (𝓞 F) = P := HeightOneSpectrum.ext hQl.over.symm
            rwa [hEq]
          exact hadm.isUnramifiedAt_of_notMem_support hw w
        have hPu : χ.IsUnramifiedAt P := galCharToHecke_isUnramifiedAt ψ P hP_unr
        change χa.coeff P.asIdeal = _
        rw [New.Tower.alpogeCoeff_asIdeal_eq χ hfin P, ite_eq_left hPu]
        exact galCharToHecke_localValue ψ 𝔪 hadm P hP_not
    exact hind I.1 (mem_integralIdealsAway_iff_isPrimeTo.mp I.2)
  let rep : RayClassGroup 𝔪 → integralIdealsPrimeTo 𝔪 := fun b ↦ (idealClass_surjective 𝔪 b).choose
  have hrep : ∀ b : RayClassGroup 𝔪, idealClass 𝔪 (rep b) = b :=
    fun b ↦ (idealClass_surjective 𝔪 b).choose_spec
  let Z : RayClassGroup 𝔪 → ℂ → ℂ := fun b ↦
    canonicalRayZeta F 𝔪.finitePart (rep b).1 𝔪.finitePart_ne_bot
      ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr (rep b).2)
  have hZ : ∀ b : RayClassGroup 𝔪, IsRayZeta 𝔪.finitePart (rep b).1 (Z b) := fun b ↦
    isRayZeta_canonicalRayZeta F 𝔪.finitePart (rep b).1 𝔪.finitePart_ne_bot _
  let L_lhs : ℂ → ℂ := fun s ↦ ∑ b : RayClassGroup 𝔪, (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * Z b s
  let L_rhs : ℂ → ℂ := fun s ↦ sDepletedHeckeL S χ hfin s
  have hdiff_lhs : DifferentiableOn ℂ L_lhs {1}ᶜ := fun s hs ↦
    DifferentiableWithinAt.fun_sum fun b _ ↦ (differentiableWithinAt_const _).mul ((hZ b).1 s hs)
  have hdiff_rhs : DifferentiableOn ℂ L_rhs {1}ᶜ := by
    have hdiff_prod : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), DifferentiableOn ℂ (fun s : ℂ ↦ ∏ v ∈ T,
        ((1 : ℂ) - localEulerCoeff χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) {1}ᶜ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact differentiableOn_const _
      | insert P s_fin hPs ih =>
        have hNP : ((Ideal.absNorm P.asIdeal : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
        have hfac : DifferentiableOn ℂ (fun s : ℂ ↦
            (1 : ℂ) - localEulerCoeff χ P * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) {1}ᶜ :=
          ((differentiable_const _).sub ((differentiable_const _).mul
            (Differentiable.const_cpow differentiable_neg (Or.inl hNP)))).differentiableOn
        have hfun : (fun s : ℂ ↦ ∏ v ∈ insert P s_fin,
            ((1 : ℂ) - localEulerCoeff χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
            (fun s : ℂ ↦ ((1 : ℂ) - localEulerCoeff χ P * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) *
              ∏ v ∈ s_fin, ((1 : ℂ) - localEulerCoeff χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) :=
          funext fun s ↦ Finset.prod_insert hPs
        rw [hfun]; exact hfac.mul ih
    exact (New.Tower.heckeLContinued_differentiableOn χ hfin).mul (hdiff_prod S)
  have heq_gt : ∀ s : ℂ, 1 < s.re → L_lhs s = L_rhs s := by
    intro s hs
    have hsum_wχ : Summable (idealTerm F wχ.toIdealArithmeticFunction s) := by
      refine summable_idealTerm_of_bounded_of_one_lt_re (C := 1) (fun I ↦ ?_) hs
      rw [MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      exact χa.norm_coeff_le I.1
    have hL_wχ : LSeries (normCoeff F wχ.toIdealArithmeticFunction) s = New.Tower.heckeLContinued χ hfin s := by
      rw [New.Tower.heckeLContinued_eq_LSeries χ hfin hs]
      refine LSeries_congr (fun {m} hm ↦ ?_) s
      rw [normCoeff_eq_sum_absNormFiber, New.Tower.heckeLFunction_eq_alpogeLCoeff χ hfin m,
        GroundTheory.Global.HeckeCharacter.LCoeff]
      let e : Ideal.absNormFiber (𝓞 F) m ≃ {I : Ideal (𝓞 F) // Ideal.absNorm I = m} :=
        { toFun := fun I ↦ ⟨I.1.1, Ideal.mem_absNormFiber.mp I.2⟩
          invFun := fun I ↦ ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero fun h ↦
              hm (by rw [← I.2, h, Ideal.zero_eq_bot, Ideal.absNorm_bot])⟩,
              Ideal.mem_absNormFiber.mpr I.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← e.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun I _ ↦ MultiplicativeIdealWeight.toIdealArithmeticFunction_apply wχ I.1
    have hrest := MultiplicativeIdealWeight.LSeries_restrictAway wχ S hsum_wχ
    rw [hL_wχ] at hrest
    let wχ_res := wχ.restrictAway S S.finite_toSet
    have hsum_res : Summable (idealTerm F wχ_res.toIdealArithmeticFunction s) := by
      have hdata : EulerProductData.ofMultiplicativeIdealWeight wχ_res =
          (EulerProductData.ofMultiplicativeIdealWeight wχ).restrictAway ↑S :=
        EulerProductData.ext fun I ↦ by simp [wχ_res]
      rw [show wχ_res.toIdealArithmeticFunction =
          (EulerProductData.ofMultiplicativeIdealWeight wχ_res).toIdealArithmeticFunction by simp,
        hdata]
      exact EulerProductData.summable_idealTerm_restrictAway
        (EulerProductData.ofMultiplicativeIdealWeight wχ) ↑S (by simpa using hsum_wχ)
    have hnorm_res := LSeries_normCoeff F hsum_res
    have h_rhs_eq : L_rhs s = New.Tower.heckeLContinued χ hfin s *
        ∏ v ∈ S, (1 - wχ v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s) := by
      refine congrArg (New.Tower.heckeLContinued χ hfin s * ·) (Finset.prod_congr rfl fun v _ ↦ ?_)
      have hc_eq : wχ v.asIdeal = localEulerCoeff χ v := New.Tower.alpogeCoeff_asIdeal_eq χ hfin v
      rw [← hc_eq, div_eq_mul_inv, ← Complex.cpow_neg]
    rw [h_rhs_eq, ← hrest, hnorm_res]
    have hZ_sum : ∀ b : RayClassGroup 𝔪, HasSum
        (fun I : (Ideal (𝓞 F))⁰ ↦
          if CoprimeTo F 𝔪.finitePart I.1 ∧ RayRel F 𝔪.finitePart I.1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0)
        ((ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * Z b s) := by
      intro b
      let ι : {I : Ideal (𝓞 F) // CoprimeTo F 𝔪.finitePart I ∧ RayRel F 𝔪.finitePart I (rep b).1} →
          (Ideal (𝓞 F))⁰ := fun I ↦ ⟨I.1, mem_nonZeroDivisors_of_ne_zero I.2.1.1⟩
      have hinj : Function.Injective ι := fun x y hxy ↦
        Subtype.ext (congrArg (fun z : (Ideal (𝓞 F))⁰ ↦ z.1) hxy)
      rw [← hinj.hasSum_iff (f := fun I : (Ideal (𝓞 F))⁰ ↦
          if CoprimeTo F 𝔪.finitePart I.1 ∧ RayRel F 𝔪.finitePart I.1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0) (fun I hI ↦ by
            rw [ite_eq_right]; intro hmem; exact hI ⟨⟨I.1, hmem⟩, rfl⟩)]
      have hcomp : (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔪.finitePart I ∧ RayRel F 𝔪.finitePart I (rep b).1} ↦
          if CoprimeTo F 𝔪.finitePart (ι I).1 ∧ RayRel F 𝔪.finitePart (ι I).1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm (ι I).1 : ℕ) : ℂ) ^ (-s)
          else 0) =
          fun I ↦ (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
        funext I; exact ite_eq_left I.2
      rw [Function.comp_def, hcomp]
      exact ((hZ b).2 s hs).mul_left _
    have htotal := hasSum_sum (s := Finset.univ)
      fun b (_ : b ∈ (Finset.univ : Finset (RayClassGroup 𝔪))) ↦ hZ_sum b
    have hterm_eq : (fun I : (Ideal (𝓞 F))⁰ ↦
        ∑ b : RayClassGroup 𝔪,
          if CoprimeTo F 𝔪.finitePart I.1 ∧ RayRel F 𝔪.finitePart I.1 (rep b).1 then
            (ψ (rayClassArtinMap 𝔪 hadm b) : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
          else 0) =
        idealTerm F wχ_res.toIdealArithmeticFunction s := by
      funext I
      rw [idealTerm_def, MultiplicativeIdealWeight.toIdealArithmeticFunction_apply,
        MultiplicativeIdealWeight.restrictAway_apply]
      by_cases hI : Ideal.IsPrimeTo (I : Ideal (𝓞 F)) (S : Set (HeightOneSpectrum (𝓞 F)))
      · rw [ite_eq_left hI]
        have hImem : (I : Ideal (𝓞 F)) ∈ integralIdealsPrimeTo 𝔪 :=
          mem_integralIdealsAway_iff_isPrimeTo.mpr (hsupp ▸ hI)
        have hIcop : CoprimeTo F 𝔪.finitePart I.1 :=
          (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr hImem
        let b₀ := idealClass 𝔪 ⟨I.1, hImem⟩
        have hrel₀ : RayRel F 𝔪.finitePart I.1 (rep b₀).1 :=
          (idealClass_eq_iff_rayRel 𝔪 hreal).mp (hrep b₀).symm
        rw [Finset.sum_eq_single b₀]
        · rw [ite_eq_left ⟨hIcop, hrel₀⟩, div_eq_mul_inv, ← Complex.cpow_neg]
          congr 1; exact (hwχ_eq ⟨I.1, hImem⟩).symm
        · intro b _ hb
          rw [ite_eq_right]; rintro ⟨_, hIb⟩
          have heq : idealClass 𝔪 ⟨I.1, hImem⟩ = idealClass 𝔪 (rep b) :=
            (idealClass_eq_iff_rayRel 𝔪 hreal).mpr hIb
          rw [hrep b] at heq; exact hb heq.symm
        · simp
      · rw [ite_eq_right hI, zero_div]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right]; intro hmem
        have hI' := mem_integralIdealsAway_iff_isPrimeTo.mp
          ((coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hmem.1)
        exact hI (hsupp ▸ hI')
    rw [hterm_eq] at htotal
    exact htotal.tsum_eq.symm
  have h1n_ne : (1 - (n : ℤ) : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]; intro h
    have hC : ((1 - (n : ℤ) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by simpa using h
    have hZ_eq : (1 - (n : ℤ)) = 1 := Int.cast_injective hC
    omega
  have heq := (Integrality.eqOn_compl_one hdiff_lhs hdiff_rhs heq_gt h1n_ne).symm
  refine heq.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  congr 1
  have hcast : (1 - (n : ℤ) : ℂ) = 1 - (n : ℂ) := by push_cast; rfl
  rw [hcast]
  dsimp only [Z]
  rw [canonicalRayZeta_at_one_sub _ _ _ _ _ n hn]
  conv_rhs => rw [← hrep b]
  rw [rayZetaValMod_idealClass 𝔪 hreal (rep b) n hn]

/-- On `H_b = layerField ℓ E b`, the mod-`ℓ^b` cyclotomic character evaluates the Artin symbol of
any integral ideal `I` prime to `ℓ` to `(Ideal.absNorm I : ZMod (ℓ^b))`. -/
theorem layerCycChar_rayClassArtinMap_idealClass
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    (b : ℕ) (𝔪 : Modulus (maximalRealSubfield E))
    (hsupp : 𝔪.support = primesDividing (maximalRealSubfield E) ℓ)
    (hadm : IsAdmissibleModulus (maximalRealSubfield E) (layerField ℓ E b) 𝔪)
    (I : integralIdealsPrimeTo 𝔪) :
    (layerCycChar ℓ b (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 I)) : ZMod (ℓ ^ b)) =
      (Ideal.absNorm I.1 : ZMod (ℓ ^ b)) := by
  let F := maximalRealSubfield E
  let H := layerField ℓ E b
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b hℓ.ne_zero⟩
  have hind : ∀ (J : Ideal (𝓞 F))
      (hJp : Ideal.IsPrimeTo J (𝔪.support : Set (HeightOneSpectrum (𝓞 F)))),
      (layerCycChar ℓ b (rayClassArtinMap 𝔪 hadm
        (idealClass 𝔪 ⟨J, mem_integralIdealsAway_iff_isPrimeTo.mpr hJp⟩)) : ZMod (ℓ ^ b)) =
        (Ideal.absNorm J : ZMod (ℓ ^ b)) := by
    intro J hJp
    refine hJp.induction_on
      (motive := fun x ↦ ∀ hx : Ideal.IsPrimeTo x (𝔪.support : Set (HeightOneSpectrum (𝓞 F))),
        (layerCycChar ℓ b (rayClassArtinMap 𝔪 hadm
          (idealClass 𝔪 ⟨x, mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩)) : ZMod (ℓ ^ b)) =
          (Ideal.absNorm x : ZMod (ℓ ^ b)))
      (fun hx ↦ ?_) (fun P J₀ hP_not hJ₀_cop ih hx ↦ ?_) hJp
    · have h1 : (⟨⊤, mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
          integralIdealsPrimeTo 𝔪) = 1 := Subtype.ext Ideal.one_eq_top.symm
      rw [h1, map_one, map_one, map_one, Units.val_one, Ideal.absNorm_top, Nat.cast_one]
    · have hP_mem : P.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
        mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hP_not)
      have hJ₀_mem : J₀ ∈ integralIdealsPrimeTo 𝔪 :=
        mem_integralIdealsAway_iff_isPrimeTo.mpr hJ₀_cop
      have hmul_sub : (⟨P.asIdeal * J₀, mem_integralIdealsAway_iff_isPrimeTo.mpr hx⟩ :
            integralIdealsPrimeTo 𝔪) = ⟨P.asIdeal, hP_mem⟩ * ⟨J₀, hJ₀_mem⟩ := Subtype.ext rfl
      rw [hmul_sub, map_mul, map_mul, map_mul, Units.val_mul, map_mul, Nat.cast_mul, ih hJ₀_cop]
      congr 1
      obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 H)))
      have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q
      have : Q.IsMaximal := hQp.isMaximal hQ_ne
      let σP : H ≃ₐ[F] H := rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨P.asIdeal, hP_mem⟩)
      have hFrob : IsArithFrobAt (𝓞 F) σP Q :=
        isArithFrobAt_rayClassArtinMap_idealClass hadm ⟨P.asIdeal, hP_mem⟩ Q
      have hcard_eq : Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) = Ideal.absNorm P.asIdeal := by
        rw [← hQlo.over, Ideal.absNorm_of_ne_bot P.ne_bot, Submodule.cardQuot_apply]
      obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot New.Ω (ℓ ^ b)
      let ζH : H := ⟨ζ₀, IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one⟩
      have hζH : IsPrimitiveRoot ζH (ℓ ^ b) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₀
      let ζO : 𝓞 H := ⟨ζH, hζH.isIntegral (pow_pos hℓ.pos b)⟩
      have hζO_prim : IsPrimitiveRoot ζO (ℓ ^ b) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζH
      let a : ℕ := (layerCycChar ℓ b σP : ZMod (ℓ ^ b)).val
      have hσ_ζH : σP ζH = ζH ^ a :=
        modularCyclotomicCharacter.spec H (card_rootsOfUnity_layerField ℓ (E := E) b)
          σP.toRingEquiv (rootsOfUnity.mkOfPowEq ζH hζH.pow_eq_one).property
      have hσ_ζO : σP • ζO = ζO ^ a := by
        apply NumberField.RingOfIntegers.coe_injective
        change σP ζH = ζH ^ a
        exact hσ_ζH
      have hmemQ : ζO ^ a - ζO ^ Ideal.absNorm P.asIdeal ∈ Q := by
        rw [← hσ_ζO, ← hcard_eq]
        exact hFrob ζO
      have hℓ_notP : (ℓ : 𝓞 F) ∉ P.asIdeal := fun hmem ↦
        hP_not (hsupp ▸ mem_primesDividing.mpr hmem)
      have hℓ_notQ : (ℓ : 𝓞 H) ∉ Q := fun hmem ↦ by
        apply hℓ_notP
        rw [hQlo.over, Ideal.mem_comap]
        simpa using hmem
      have hpow_eq : ζO ^ a = ζO ^ Ideal.absNorm P.asIdeal := by
        by_contra hne
        let m := Ideal.absNorm P.asIdeal % (ℓ ^ b)
        have hζ_m : ζO ^ Ideal.absNorm P.asIdeal = ζO ^ m := by
          rw [← Nat.div_add_mod (Ideal.absNorm P.asIdeal) (ℓ ^ b), pow_add, pow_mul,
              hζO_prim.pow_eq_one, one_pow, one_mul]
        rw [hζ_m] at hmemQ hne
        have ha_lt : a < ℓ ^ b := ZMod.val_lt _
        have hm_lt : m < ℓ ^ b := Nat.mod_lt _ (pow_pos hℓ.pos b)
        have ham_ne : a ≠ m := fun h ↦ hne (congrArg (ζO ^ ·) h)
        let d : ℕ := if m ≤ a then a - m else m - a
        have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
        have hd_lt : d < ℓ ^ b := by
          dsimp only [d]; split_ifs
          · exact lt_of_le_of_lt (Nat.sub_le a m) ha_lt
          · exact lt_of_le_of_lt (Nat.sub_le m a) hm_lt
        have hζd_sub : ζO ^ d - 1 ∈ Q := by
          dsimp only [d]
          split_ifs with hma
          · have hfac : ζO ^ a - ζO ^ m = ζO ^ m * (ζO ^ (a - m) - 1) := by
              rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hma]
            rw [hfac] at hmemQ
            rcases hQp.mem_or_mem hmemQ with hzm | hsub
            · exfalso
              have h1 : (1 : 𝓞 H) ∈ Q := by
                have := hQp.mem_of_pow_mem m hzm
                have hpow1 : ζO ^ (ℓ ^ b) ∈ Q := Q.pow_mem_of_mem this (ℓ ^ b) (pow_pos hℓ.pos b)
                rwa [hζO_prim.pow_eq_one] at hpow1
              exact ‹Q.IsMaximal›.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
            · exact hsub
          · have ham : a ≤ m := by omega
            have hfac : ζO ^ m - ζO ^ a = ζO ^ a * (ζO ^ (m - a) - 1) := by
              rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' ham]
            have hneg : ζO ^ m - ζO ^ a ∈ Q := by simpa using Q.neg_mem hmemQ
            rw [hfac] at hneg
            rcases hQp.mem_or_mem hneg with hza | hsub
            · exfalso
              have h1 : (1 : 𝓞 H) ∈ Q := by
                have := hQp.mem_of_pow_mem a hza
                have hpow1 : ζO ^ (ℓ ^ b) ∈ Q := Q.pow_mem_of_mem this (ℓ ^ b) (pow_pos hℓ.pos b)
                rwa [hζO_prim.pow_eq_one] at hpow1
              exact ‹Q.IsMaximal›.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
            · exact hsub
        have hη_ne1 : ζO ^ d ≠ 1 := hζO_prim.pow_ne_one_of_pos_of_lt hd_pos.ne' hd_lt
        have hη_pow : (ζO ^ d) ^ (ℓ ^ b) = 1 := by rw [pow_right_comm, hζO_prim.pow_eq_one, one_pow]
        have hord_dvd : orderOf (ζO ^ d) ∣ ℓ ^ b := orderOf_dvd_of_pow_eq_one hη_pow
        have hord_ne1 : orderOf (ζO ^ d) ≠ 1 := fun h1 ↦ hη_ne1 (orderOf_eq_one_iff.mp h1)
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
        have hp_eq : p = ℓ :=
          (Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow (hpdvd.trans hord_dvd))
        rw [hp_eq] at hpdvd
        have hord_pos : 0 < orderOf (ζO ^ d) :=
          Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (pow_ne_zero b hℓ.ne_zero) hord_dvd)
        let η' : 𝓞 H := (ζO ^ d) ^ (orderOf (ζO ^ d) / ℓ)
        have hη'_ord : orderOf η' = ℓ := by
          rw [orderOf_pow_of_dvd (Nat.div_ne_zero_iff.mpr ⟨hℓ.ne_zero, Nat.le_of_dvd hord_pos hpdvd⟩)
            (Nat.div_dvd_of_dvd hpdvd), Nat.div_div_self hpdvd hord_pos.ne']
        have hη'_prim : IsPrimitiveRoot η' ℓ := hη'_ord ▸ IsPrimitiveRoot.orderOf η'
        have hη'_mem : η' - 1 ∈ Q := by
          obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (ζO ^ d) 1 (orderOf (ζO ^ d) / ℓ)
          rw [one_pow] at hc
          change (ζO ^ d) ^ (orderOf (ζO ^ d) / ℓ) - 1 ∈ Q
          rw [hc]
          exact Q.mul_mem_right c hζd_sub
        have hℓ_inQ : (ℓ : 𝓞 H) ∈ Q := by
          have hsum0 : ∑ j ∈ Finset.range ℓ, η' ^ j = 0 := hη'_prim.geom_sum_eq_zero hℓ.one_lt
          have hℓ_eq : (ℓ : 𝓞 H) = ∑ j ∈ Finset.range ℓ, (1 - η' ^ j) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
                hsum0, sub_zero]
          rw [hℓ_eq]
          refine Q.sum_mem fun j _ ↦ ?_
          obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : 𝓞 H) η' j
          rw [one_pow] at hc; rw [hc]
          exact Q.mul_mem_right c (by simpa using Q.neg_mem hη'_mem)
        exact hℓ_notQ hℓ_inQ
      have hmod : a ≡ Ideal.absNorm P.asIdeal [MOD ℓ ^ b] := by
        have h1 : ζO ^ a = ζO ^ (Ideal.absNorm P.asIdeal % (ℓ ^ b)) := by
          conv_lhs =>
            rw [hpow_eq, ← Nat.div_add_mod (Ideal.absNorm P.asIdeal) (ℓ ^ b), pow_add, pow_mul,
              hζO_prim.pow_eq_one, one_pow, one_mul]
        have ha_eq : a = Ideal.absNorm P.asIdeal % (ℓ ^ b) :=
          hζO_prim.pow_inj (ZMod.val_lt _) (Nat.mod_lt _ (pow_pos hℓ.pos b)) h1
        rw [Nat.ModEq, ha_eq, Nat.mod_mod]
      rw [← ZMod.natCast_zmod_val (layerCycChar ℓ b σP : ZMod (ℓ ^ b))]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  exact hind I.1 (mem_integralIdealsAway_iff_isPrimeTo.mp I.2)

/-- Restricting the ray-class Artin map of `H_b / F` along `layerRestrictToE` gives the ray-class
Artin map of `E / F`. -/
theorem layerRestrictToE_rayClassArtinMap
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    [New.HasPrimitiveRoot5040 E] (b : ℕ) (𝔪 : Modulus (maximalRealSubfield E))
    (hreal : IsFullRealModulus 𝔪)
    (hadm : IsAdmissibleModulus (maximalRealSubfield E) (layerField ℓ E b) 𝔪)
    (c : RayClassGroup 𝔪) :
    let F := maximalRealSubfield E
    letI : IsAbelianGalois F E :=
      isAbelianGalois_of_finrank_two F E (Algebra.IsQuadraticExtension.finrank_eq_two F E)
    have hadmE : IsAdmissibleModulus F E 𝔪 :=
      isAdmissibleModulus_of_isUnramifiedAt
        (fun w ↦ isUnramifiedIn_of_hasPrimitiveRoot5040 E (w.under (𝓞 F)) w.asIdeal w.isPrime ⟨rfl⟩)
        (fun v hv _ _ ↦ absurd rfl (hv ⟨v, IsTotallyReal.isReal v⟩ (hreal v (IsTotallyReal.isReal v))))
    layerRestrictToE ℓ b (rayClassArtinMap 𝔪 hadm c) = rayClassArtinMap 𝔪 hadmE c := by
  let F := maximalRealSubfield E
  let H := layerField ℓ E b
  have : IsAbelianGalois F E :=
    isAbelianGalois_of_finrank_two F E (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  have hadmE : IsAdmissibleModulus F E 𝔪 :=
    isAdmissibleModulus_of_isUnramifiedAt
      (fun w ↦ isUnramifiedIn_of_hasPrimitiveRoot5040 E (w.under (𝓞 F)) w.asIdeal w.isPrime ⟨rfl⟩)
      (fun v hv _ _ ↦ absurd rfl (hv ⟨v, IsTotallyReal.isReal v⟩ (hreal v (IsTotallyReal.isReal v))))
  let lhs : RayClassGroup 𝔪 →* (E ≃ₐ[F] E) :=
    (layerRestrictToE ℓ b).comp (rayClassArtinMap 𝔪 hadm)
  let rhs : RayClassGroup 𝔪 →* (E ≃ₐ[F] E) := rayClassArtinMap 𝔪 hadmE
  suffices h : lhs = rhs from DFunLike.congr_fun h c
  refine MonoidHom.ext fun x ↦ ?_
  obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔪 x
  suffices hI : lhs.comp (rayClassMk 𝔪) = rhs.comp (rayClassMk 𝔪) from DFunLike.congr_fun hI I
  refine idealsAway_hom_ext fun J v hv hJ ↦ ?_
  have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
    mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hv)
  have hJ_eq : J = integralIdealsAwayHom F 𝔪.support ⟨v.asIdeal, hv_mem⟩ := by
    apply Subtype.ext; apply Units.ext
    rw [coe_integralIdealsAwayHom]; exact hJ
  rw [hJ_eq]
  simp only [lhs, rhs, MonoidHom.comp_apply]
  rw [← idealClass_apply]
  obtain ⟨⟨QH, hQHp, hQHlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  let QE : Ideal (𝓞 E) := QH.under (𝓞 E)
  have hQEp : QE.IsPrime := Ideal.IsPrime.under (𝓞 E) QH
  have hQElo : QE.LiesOver v.asIdeal := ⟨by
    change v.asIdeal = Ideal.comap (algebraMap (𝓞 F) (𝓞 E)) (Ideal.comap (algebraMap (𝓞 E) (𝓞 H)) QH)
    rw [Ideal.comap_comap]
    have hcomp : (algebraMap (𝓞 E) (𝓞 H)).comp (algebraMap (𝓞 F) (𝓞 E)) = algebraMap (𝓞 F) (𝓞 H) :=
      RingHom.ext fun r ↦ Subtype.ext rfl
    rw [hcomp]
    exact hQHlo.over⟩
  have hFrobH : IsArithFrobAt (𝓞 F) (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) QH :=
    isArithFrobAt_rayClassArtinMap_idealClass hadm ⟨v.asIdeal, hv_mem⟩ QH
  have hFrobE : IsArithFrobAt (𝓞 F) (rayClassArtinMap 𝔪 hadmE (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) QE :=
    isArithFrobAt_rayClassArtinMap_idealClass hadmE ⟨v.asIdeal, hv_mem⟩ QE
  have hFrob_lhs : IsArithFrobAt (𝓞 F)
      (layerRestrictToE ℓ b (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩))) QE := by
    intro y
    have hcard : Nat.card (𝓞 F ⧸ QE.under (𝓞 F)) = Nat.card (𝓞 F ⧸ QH.under (𝓞 F)) := by
      rw [← hQElo.over, ← hQHlo.over]
    rw [hcard]
    have hy : (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) •
        (algebraMap (𝓞 E) (𝓞 H) y) -
        (algebraMap (𝓞 E) (𝓞 H) y) ^ Nat.card (𝓞 F ⧸ QH.under (𝓞 F)) ∈ QH :=
      hFrobH (algebraMap (𝓞 E) (𝓞 H) y)
    have hsmul : (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) •
        (algebraMap (𝓞 E) (𝓞 H) y) =
        algebraMap (𝓞 E) (𝓞 H)
          ((layerRestrictToE ℓ b (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩))) • y) := by
      apply NumberField.RingOfIntegers.coe_injective
      exact (algebraMap_layerRestrictToE ℓ b _ (y : E)).symm
    rw [hsmul, ← map_pow, ← map_sub] at hy
    exact hy
  have : Algebra.IsUnramifiedAt (𝓞 F) QE :=
    isUnramifiedIn_of_hasPrimitiveRoot5040 E v QE hQEp hQElo
  have : FaithfulSMul (E ≃ₐ[F] E) (𝓞 E) := ⟨fun {τ₁ τ₂} h ↦ AlgEquiv.ext fun y ↦ by
    obtain ⟨a, b', _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) y
    have ha : τ₁ (a : E) = τ₂ (a : E) := congrArg Subtype.val (h a)
    have hb' : τ₁ (b' : E) = τ₂ (b' : E) := congrArg Subtype.val (h b')
    change τ₁ ((a : E) / (b' : E)) = τ₂ ((a : E) / (b' : E))
    rw [map_div₀, map_div₀, ha, hb']⟩
  have hQE_nzd : QE.primeCompl ≤ nonZeroDivisors (𝓞 E) := fun y hy ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hy (h0 ▸ QE.zero_mem)
  exact hFrob_lhs.eq_of_isUnramifiedAt hQE_nzd hFrobE

/-- `cmQuadChar E ^ (e + 1)` evaluated on ray classes equals `(layerEpsChar ℓ b) ^ (e + 1)`. -/
theorem sDepletedHeckeL_cmQuadChar_pow_eq_rayZetaSum
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    [New.HasPrimitiveRoot5040 E] (b e : ℕ)
    (𝔪 : Modulus (maximalRealSubfield E)) (hreal : IsFullRealModulus 𝔪)
    (hsupp : 𝔪.support = primesDividing (maximalRealSubfield E) ℓ)
    (hadm : IsAdmissibleModulus (maximalRealSubfield E) (layerField ℓ E b) 𝔪) :
    letI := Fintype.ofFinite (RayClassGroup 𝔪)
    sDepletedHeckeL (primesDividing (maximalRealSubfield E) ℓ) (cmQuadChar E ^ (e + 1))
        (cmQuadChar_pow_isFiniteOrder E (e + 1)) (1 - (e + 1 : ℤ) : ℂ) =
      ∑ c : RayClassGroup 𝔪,
        (((layerEpsChar ℓ b (rayClassArtinMap 𝔪 hadm c) : ℤ) : ℂ) ^ (e + 1)) *
          (rayZetaValMod 𝔪 c (e + 1) (by omega) : ℂ) := by
  classical
  let F := maximalRealSubfield E
  have : IsAbelianGalois F E :=
    isAbelianGalois_of_finrank_two F E (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have hadmE : IsAdmissibleModulus F E 𝔪 :=
    isAdmissibleModulus_of_isUnramifiedAt
      (fun w ↦ isUnramifiedIn_of_hasPrimitiveRoot5040 E (w.under (𝓞 F)) w.asIdeal w.isPrime ⟨rfl⟩)
      (fun v hv _ _ ↦ absurd rfl (hv ⟨v, IsTotallyReal.isReal v⟩ (hreal v (IsTotallyReal.isReal v))))
  let ψE : (E ≃ₐ[F] E) →* ℂˣ := quadSignHom hcard ^ (e + 1)
  have hchar_eq : cmQuadChar E ^ (e + 1) = galCharToHecke F E ψE := by
    ext x
    rw [ContinuousMonoidHom.pow_apply]
    simp only [ψE, galCharToHecke, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    rfl
  have hsum := sDepletedHeckeL_galCharToHecke_eq_rayZetaSum (primesDividing F ℓ) ψE 𝔪 hreal hsupp
    hadmE (n := e + 1) (by omega)
  have h1e : (1 - ((e + 1 : ℕ) : ℤ) : ℂ) = (1 - (e + 1 : ℤ) : ℂ) := by push_cast; rfl
  rw [h1e] at hsum
  have hL_eq : sDepletedHeckeL (primesDividing F ℓ) (cmQuadChar E ^ (e + 1))
      (cmQuadChar_pow_isFiniteOrder E (e + 1)) (1 - (e + 1 : ℤ) : ℂ) =
      sDepletedHeckeL (primesDividing F ℓ) (galCharToHecke F E ψE)
        (galCharToHecke_isFiniteOrder F E ψE) (1 - (e + 1 : ℤ) : ℂ) := by
    simp only [hchar_eq]
  rw [hL_eq, hsum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  have hres := layerRestrictToE_rayClassArtinMap ℓ b 𝔪 hreal hadm c
  rw [← hres]
  simp only [ψE, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, layerEpsChar, MonoidHom.comp_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, quadSignHom]
  split_ifs <;> simp

theorem localEulerSign_cmQuadChar_pow_eq
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    [New.HasPrimitiveRoot5040 E] (b e : ℕ)
    (𝔪 : Modulus (maximalRealSubfield E)) (hreal : IsFullRealModulus 𝔪)
    (hadm : IsAdmissibleModulus (maximalRealSubfield E) (layerField ℓ E b) 𝔪)
    (q : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (hq : q ∉ 𝔪.support) :
    (localEulerSign (cmQuadChar E ^ (e + 1)) q : ℚ) =
      ((layerEpsChar ℓ b (rayClassArtinMap 𝔪 hadm (idealClass 𝔪
        ⟨q.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hq)⟩)) : ℤ) : ℚ) ^ (e + 1) := by
  classical
  let F := maximalRealSubfield E
  have : IsAbelianGalois F E :=
    isAbelianGalois_of_finrank_two F E (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have hadmE : IsAdmissibleModulus F E 𝔪 :=
    isAdmissibleModulus_of_isUnramifiedAt
      (fun w ↦ isUnramifiedIn_of_hasPrimitiveRoot5040 E (w.under (𝓞 F)) w.asIdeal w.isPrime ⟨rfl⟩)
      (fun v hv _ _ ↦ absurd rfl (hv ⟨v, IsTotallyReal.isReal v⟩ (hreal v (IsTotallyReal.isReal v))))
  let ψE : (E ≃ₐ[F] E) →* ℂˣ := quadSignHom hcard ^ (e + 1)
  have hchar_eq : cmQuadChar E ^ (e + 1) = galCharToHecke F E ψE := by
    ext x
    rw [ContinuousMonoidHom.pow_apply]
    simp only [ψE, galCharToHecke, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    rfl
  have hqu : (cmQuadChar E ^ (e + 1)).IsUnramifiedAt q := by
    rw [hchar_eq]
    exact galCharToHecke_isUnramifiedAt ψE q (isUnramifiedIn_of_hasPrimitiveRoot5040 E q)
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_pow, Rat.cast_intCast, Rat.cast_intCast]
  have hcoe := localEulerSign_coe_eq_of_sq_eq_one (cmQuadChar_pow_sq_eq_one E (e + 1)) q
  rw [hcoe, localEulerCoeff,
    ite_eq_left hqu, hchar_eq, galCharToHecke_localValue ψE 𝔪 hadmE q hq]
  have hres := layerRestrictToE_rayClassArtinMap ℓ b 𝔪 hreal hadm
    (idealClass 𝔪 ⟨q.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hq)⟩)
  rw [← hres]
  simp only [ψE, MonoidHom.pow_apply, Units.val_pow_eq_pow_val, layerEpsChar, MonoidHom.comp_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, quadSignHom]
  split_ifs <;> simp

/-! ### Section 3: Integral `Θ_sharp ∈ ℤ[Gal(H_b / F)]` and Deligne–Ribet `(8.2)` congruence -/

private lemma rat_eq_intCast_of_forall_padicValRat_nonneg_gen (q : ℚ)
    (hq : ∀ l : ℕ, l.Prime → 0 ≤ padicValRat l q) : ∃ z : ℤ, q = (z : ℚ) := by
  by_cases hq0 : q = 0
  · exact ⟨0, by simp [hq0]⟩
  have hden : q.den = 1 := by
    by_contra hne1
    obtain ⟨l, hl, hdvd⟩ := Nat.exists_prime_and_dvd hne1
    have : Fact l.Prime := ⟨hl⟩
    have hval := hq l hl
    have hmult_den : 1 ≤ multiplicity l q.den := one_le_multiplicity_of_dvd q.den_nz hdvd
    have hnot_num : ¬ l ∣ q.num.natAbs := fun hnum ↦
      hl.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hnum hdvd)
    have hnot_numZ : ¬ (l : ℤ) ∣ q.num := fun h ↦ hnot_num (Int.natCast_dvd.mp h)
    have hmult_num : multiplicity (l : ℤ) q.num = 0 := multiplicity_eq_zero_of_not_dvd hnot_numZ
    rw [padicValRat.multiplicity_sub_multiplicity, hmult_num, Int.natCast_zero, zero_sub] at hval
    have hge1 : (1 : ℤ) ≤ (multiplicity l q.den : ℤ) := by exact_mod_cast hmult_den
    omega
  refine ⟨q.num, ?_⟩
  conv_lhs => rw [← Rat.num_div_den q, hden]
  simp

private lemma coeff_single_mul_left_gen {R G : Type*} [CommRing R] [Group G] [DecidableEq G]
    (σ : G) (r : R) (x : MonoidAlgebra R G) (g : G) :
    (MonoidAlgebra.single σ r * x).coeff g = r * x.coeff (σ⁻¹ * g) :=
  MonoidAlgebra.coeff_single_mul_eq_mul_coeff (σ⁻¹ * g) fun m _ ↦
    ⟨fun h ↦ by rw [← h, inv_mul_cancel_left], fun h ↦ by rw [h, mul_inv_cancel_left]⟩

/-- For any prime `p_q > max ℓ ([H_b : ℚ] + 1)`, Chebotarev on `H_b` produces a finite place `q'` of
`F` prime to `ℓ * p_q`, splitting completely in `H_b / F` (`rayClassArtinMap 𝔪 [q'] = 1`), with
`N(q') ≢ 1 (mod p_q)`. -/
private lemma exists_split_prime_not_one_mod
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    [New.HasPrimitiveRoot5040 E] (b : ℕ)
    (𝔪 : Modulus (maximalRealSubfield E))
    (hsupp : 𝔪.support = primesDividing (maximalRealSubfield E) ℓ)
    (hadm : IsAdmissibleModulus (maximalRealSubfield E) (layerField ℓ E b) 𝔪)
    {p_q : ℕ} (hpq : p_q.Prime)
    (hpq_gt : max ℓ (Module.finrank ℚ (layerField ℓ E b) + 1) < p_q) :
    ∃ (q' : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (hq' : q' ∉ 𝔪.support),
      (p_q : 𝓞 (maximalRealSubfield E)) ∉ q'.asIdeal ∧
      ¬ (p_q : ℤ) ∣ (1 - (Ideal.absNorm q'.asIdeal : ℤ)) ∧
      rayClassArtinMap 𝔪 hadm (idealClass 𝔪
        ⟨q'.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hq')⟩) = 1 := by
  -- Use `New.chebotarev` on `H := layerField ℓ E b` for the open set where `cyclotomicCharMod Ω p_q ≠ 1`.
  classical
  let F := maximalRealSubfield E
  let H := layerField ℓ E b
  have : NeZero p_q := ⟨hpq.ne_zero⟩
  have : Fact (1 < p_q) := ⟨hpq.one_lt⟩
  have hne1_exists : ∃ g₀ : Gal(New.Ω/H), New.cyclotomicCharMod New.Ω p_q g₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot New.Ω p_q
    have hfix : ∀ g : Gal(New.Ω/H), g • ζ = ζ := fun g ↦ by
      rw [New.smul_eq_pow_cyclotomicCharMod g hζ.pow_eq_one, hall g]
      simp [ZMod.val_one]
    have hmemH : ∃ η : H, algebraMap H New.Ω η = ζ :=
      (inferInstance : New.IsProGalois Gal(New.Ω/H) H New.Ω).isInvariant.isInvariant ζ hfix
    obtain ⟨η, hη⟩ := hmemH
    have hη_prim : IsPrimitiveRoot η p_q := by
      have : IsPrimitiveRoot (algebraMap H New.Ω η) p_q := hη ▸ hζ
      exact this.of_map_of_injective (algebraMap H New.Ω).injective
    have hmin_eq : minpoly ℚ η = Polynomial.cyclotomic p_q ℚ :=
      (hη_prim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hpq.pos)).symm
    have hmin_deg : (minpoly ℚ η).natDegree = p_q - 1 := by
      rw [hmin_eq, Polynomial.natDegree_cyclotomic, Nat.totient_prime hpq]
    have hdeg : p_q - 1 ≤ Module.finrank ℚ H := by
      rw [← hmin_deg, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral η)]
      exact Submodule.finrank_le (IntermediateField.adjoin ℚ {η}).toSubmodule
    have : Module.finrank ℚ H + 1 < p_q := lt_of_le_of_lt (le_max_right _ _) hpq_gt
    omega
  obtain ⟨g₀, hg₀⟩ := hne1_exists
  let W : Set Gal(New.Ω/H) :=
    {g : Gal(New.Ω/H) | New.cyclotomicCharMod New.Ω p_q g = New.cyclotomicCharMod New.Ω p_q g₀}
  have hW_open : IsOpen W := by
    have hker : IsOpen ((New.cyclotomicCharMod (Γ := Gal(New.Ω/H)) New.Ω p_q).ker : Set Gal(New.Ω/H)) :=
      Fact.out
    have hEq : W = (fun g : Gal(New.Ω/H) ↦ g₀⁻¹ * g) ⁻¹'
        ((New.cyclotomicCharMod (Γ := Gal(New.Ω/H)) New.Ω p_q).ker : Set Gal(New.Ω/H)) := by
      ext g
      simp only [W, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [hEq]
    exact hker.preimage (continuous_const.mul continuous_id)
  let S_excl : Set (New.FinPlace H) := {P : New.FinPlace H | P.q ≤ max ℓ p_q}
  have hS_fin : S_excl.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 H) (max ℓ p_q)
  obtain ⟨P, hP_not, hPq_prime, A, hAP, σ, hσW, hσ_frob, -⟩ :=
    New.chebotarev hW_open ⟨g₀, rfl⟩ hS_fin
  have hPq_gt : max ℓ p_q < P.q := by
    by_contra hle; push Not at hle; exact hP_not hle
  let q' : HeightOneSpectrum (𝓞 F) := P.below F
  have hq'_norm : Ideal.absNorm q'.asIdeal = P.q := by
    have hpow : (Ideal.absNorm q'.asIdeal) ^ P.asIdeal.inertiaDeg (𝓞 F) = P.q :=
      q'.asIdeal.absNorm_pow_inertiaDeg P.asIdeal
    rw [← hpow] at hPq_prime ⊢
    rw [Nat.Prime.eq_one_of_pow hPq_prime, pow_one]
  have hq'_not_supp : q' ∉ 𝔪.support := by
    rw [hsupp, mem_primesDividing]
    exact not_mem_of_lt_absNorm_prime_gen Fact.out q'.isPrime (hq'_norm ▸ hPq_prime)
      (hq'_norm ▸ lt_of_le_of_lt (le_max_left _ _) hPq_gt)
  have hpq_not_q' : (p_q : 𝓞 F) ∉ q'.asIdeal :=
    not_mem_of_lt_absNorm_prime_gen hpq q'.isPrime (hq'_norm ▸ hPq_prime)
      (hq'_norm ▸ lt_of_le_of_lt (le_max_right _ _) hPq_gt)
  have hApq : A.valuation (p_q : New.Ω) = 1 := by
    have hpq_notP : (p_q : 𝓞 H) ∉ P.asIdeal := fun hm ↦ by
      apply hpq_not_q'
      change algebraMap (𝓞 F) (𝓞 H) (p_q : 𝓞 F) ∈ P.asIdeal
      simpa using hm
    have hle1 : A.valuation (p_q : New.Ω) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff A (p_q : New.Ω)).mpr (natCast_mem A p_q)
    have hnotlt : ¬ A.valuation (p_q : New.Ω) < 1 := fun hlt ↦
      hpq_notP ((hAP (p_q : 𝓞 H)).mp (by simpa using hlt))
    exact le_antisymm hle1 (not_lt.mp hnotlt)
  have hmod_ne1 : (P.q : ZMod p_q) ≠ 1 := by
    have h1 : (New.cyclotomicCharMod New.Ω p_q σ).val = (P.q : ZMod p_q) :=
      hσ_frob.cyclotomicCharMod_eq hApq
    rw [← h1, hσW]
    intro heq
    exact hg₀ (Units.ext heq)
  have hndvd : ¬ (p_q : ℤ) ∣ (1 - (Ideal.absNorm q'.asIdeal : ℤ)) := by
    rw [hq'_norm]
    intro ⟨t, ht⟩
    apply hmod_ne1
    have hZ : ((1 - (P.q : ℤ) : ℤ) : ZMod p_q) = 0 := by
      rw [ht, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    push_cast at hZ
    exact (sub_eq_zero.mp hZ).symm
  -- Show `rayClassArtinMap 𝔪 hadm (idealClass 𝔪 q') = 1` via `IsArithFrobAt.eq_of_isUnramifiedAt`
  let Iq' : integralIdealsPrimeTo 𝔪 :=
    ⟨q'.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr
      (Ideal.isPrimeTo_asIdeal_iff.mpr hq'_not_supp)⟩
  have hP_lo : P.asIdeal.LiesOver q'.asIdeal := ⟨rfl⟩
  have hFrob_art : IsArithFrobAt (𝓞 F) (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 Iq')) P.asIdeal :=
    isArithFrobAt_rayClassArtinMap_idealClass hadm Iq' P.asIdeal
  have hFrob_one : IsArithFrobAt (𝓞 F) (1 : H ≃ₐ[F] H) P.asIdeal := by
    intro y
    have hcard_base : Nat.card (𝓞 F ⧸ P.asIdeal.under (𝓞 F)) = P.q := by
      rw [← hP_lo.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot q'.ne_bot]
      exact hq'_norm
    have hcard_top : Nat.card (𝓞 H ⧸ P.asIdeal) = P.q := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot P.ne_bot]
    have : P.asIdeal.IsMaximal := P.isMaximal
    let : Field (𝓞 H ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
    have : Fintype (𝓞 H ⧸ P.asIdeal) := Fintype.ofFinite _
    have hft : Fintype.card (𝓞 H ⧸ P.asIdeal) = P.q := by
      rw [← Nat.card_eq_fintype_card, hcard_top]
    rw [hcard_base]
    change (1 : H ≃ₐ[F] H) • y - y ^ P.q ∈ P.asIdeal
    rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
      ← hft, FiniteField.pow_card, sub_self]
  have : Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal :=
    hadm.isUnramifiedAt_of_integralIdealsPrimeTo Iq' P.asIdeal
  have : FaithfulSMul (H ≃ₐ[F] H) (𝓞 H) := ⟨fun {τ₁ τ₂} h ↦ AlgEquiv.ext fun y ↦ by
    obtain ⟨a, b', _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) y
    have ha : τ₁ (a : H) = τ₂ (a : H) := congrArg Subtype.val (h a)
    have hb' : τ₁ (b' : H) = τ₂ (b' : H) := congrArg Subtype.val (h b')
    change τ₁ ((a : H) / (b' : H)) = τ₂ ((a : H) / (b' : H))
    rw [map_div₀, map_div₀, ha, hb']⟩
  have hP_nzd : P.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 H) := fun y hy ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hy (h0 ▸ P.asIdeal.zero_mem)
  exact ⟨q', hq'_not_supp, hpq_not_q', hndvd, hFrob_art.eq_of_isUnramifiedAt hP_nzd hFrob_one⟩

/-- Helper: for any prime `q` of `F` with `(l : 𝓞 F) ∉ q.asIdeal` (`l` prime), the `q`-smoothed
rational Stickelberger element `δ_q * Θ_S` has `l`-adic integral coefficients. -/
private lemma padicValRat_smoothed_coeff_nonneg
    {F H : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    (𝔪 : Modulus F) (hreal : IsFullRealModulus 𝔪) (hadm : IsAdmissibleModulus F H 𝔪)
    (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ 𝔪.support)
    {l : ℕ} [Fact l.Prime] (hl_not_q : (l : 𝓞 F) ∉ q.asIdeal) :
    letI := Fintype.ofFinite (RayClassGroup 𝔪)
    let Θ_S : MonoidAlgebra ℚ (H ≃ₐ[F] H) :=
      ∑ c : RayClassGroup 𝔪, MonoidAlgebra.single (rayClassArtinMap 𝔪 hadm c)
        (rayZetaValMod 𝔪 c 1 le_rfl)
    let σ_q : H ≃ₐ[F] H := rayClassArtinMap 𝔪 hadm (idealClass 𝔪
      ⟨q.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hq)⟩)
    let δ_q : MonoidAlgebra ℚ (H ≃ₐ[F] H) :=
      MonoidAlgebra.single (1 : H ≃ₐ[F] H) 1 - MonoidAlgebra.single σ_q (Ideal.absNorm q.asIdeal : ℚ)
    ∀ σ : H ≃ₐ[F] H, 0 ≤ padicValRat l ((δ_q * Θ_S).coeff σ) := by
  classical
  have hl : l.Prime := Fact.out
  let : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  let 𝔣₀ := 𝔪.finitePart
  have h𝔣₀ : 𝔣₀ ≠ ⊥ := 𝔪.finitePart_ne_bot
  let rep : RayClassGroup 𝔪 → integralIdealsPrimeTo 𝔪 := fun b ↦ (idealClass_surjective 𝔪 b).choose
  have hrep : ∀ b : RayClassGroup 𝔪, idealClass 𝔪 (rep b) = b :=
    fun b ↦ (idealClass_surjective 𝔪 b).choose_spec
  let S_rep : Finset (Ideal (𝓞 F)) := Finset.univ.image (fun b : RayClassGroup 𝔪 ↦ (rep b).1)
  have hrep_inj : Function.Injective (fun b : RayClassGroup 𝔪 ↦ (rep b).1) := fun b₁ b₂ h12 ↦ by
    have hs : rep b₁ = rep b₂ := Subtype.ext h12
    rw [← hrep b₁, ← hrep b₂, hs]
  have hSc : ∀ x ∈ S_rep, CoprimeTo F 𝔣₀ x := fun x hx ↦ by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
    exact (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr (rep b).2
  have hSinj : ∀ x ∈ S_rep, ∀ y ∈ S_rep, RayRel F 𝔣₀ x y → x = y := fun x hx y hy hrel ↦ by
    obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp hy
    have heq : idealClass 𝔪 (rep b₁) = idealClass 𝔪 (rep b₂) :=
      (idealClass_eq_iff_rayRel 𝔪 hreal).mpr hrel
    rw [hrep b₁, hrep b₂] at heq; rw [heq]
  have hScov : ∀ I : Ideal (𝓞 F), CoprimeTo F 𝔣₀ I → ∃ x ∈ S_rep, RayRel F 𝔣₀ I x := fun I hI ↦ by
    let b := idealClass 𝔪 ⟨I, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hI⟩
    refine ⟨(rep b).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (idealClass_eq_iff_rayRel 𝔪 hreal).mp (hrep b).symm
  let e_rep : RayClassGroup 𝔪 ≃ S_rep :=
    Equiv.ofBijective (fun b ↦ ⟨(rep b).1, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun b₁ b₂ h12 ↦ hrep_inj (congrArg (Subtype.val : S_rep → Ideal (𝓞 F)) h12), fun ⟨x, hx⟩ ↦ by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨b, rfl⟩⟩
  let z : S_rep → ℚ := fun c ↦ rayZetaVal F 𝔣₀ c.1 h𝔣₀ (hSc c.1 c.2) 1 le_rfl
  have hz_mod : ∀ b : RayClassGroup 𝔪, rayZetaValMod 𝔪 b 1 le_rfl = z (e_rep b) := fun b ↦ by
    conv_lhs => rw [← hrep b]
    exact rayZetaValMod_idealClass 𝔪 hreal (rep b) 1 le_rfl
  let m : ℕ := 1 + S_rep.attach.sup fun c ↦ (padicValRat l (z c)).natAbs
  have hpowm_ne : powMod F l m ≠ ⊥ := powMod_ne_bot hl.ne_zero m
  let 𝔣m : Ideal (𝓞 F) := powMod F l m * 𝔣₀
  have h𝔣m : 𝔣m ≠ ⊥ := mul_ne_zero hpowm_ne h𝔣₀
  have hq_cop : CoprimeTo F 𝔣₀ q.asIdeal :=
    (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mpr
      (mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hq))
  have hq_l_cop : q.asIdeal ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ := by
    by_contra hne
    have heq := q.isMaximal.eq_of_le hne le_sup_left
    exact hl_not_q (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hq_powm : q.asIdeal ⊔ powMod F l m = ⊤ := by
    rw [powMod, ← Ideal.span_singleton_pow, ← Ideal.isCoprime_iff_sup_eq]
    exact (Ideal.isCoprime_iff_sup_eq.mpr hq_l_cop).pow_right
  have hq_m : CoprimeTo F 𝔣m q.asIdeal :=
    ⟨q.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_iff_sup_eq.mpr hq_powm).mul_right
        (Ideal.isCoprime_iff_sup_eq.mpr hq_cop.2))⟩
  obtain ⟨W, hW0, hW⟩ :=
    exists_avoid_cong_prime_k_prime l 𝔣₀ h𝔣₀ 0 (by simp [powMod]) S_rep hSc hSinj hScov
  obtain ⟨𝔠', h𝔠'p, h𝔠'Np, h𝔠'lt, h𝔠'm, hrel_m, hav⟩ :=
    exists_degOne_prime_in_rayClass F 𝔣m q.asIdeal h𝔣m hq_m W l hW0
  have h𝔠'0 : CoprimeTo F 𝔣₀ 𝔠' :=
    ⟨h𝔠'm.1, top_le_iff.mp (h𝔠'm.2.ge.trans (sup_le_sup_left (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) _))⟩
  have hrel_0 : RayRel F 𝔣₀ 𝔠' q.asIdeal :=
    PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) hrel_m
  have hrel_lm : RayRel F (powMod F l m) 𝔠' q.asIdeal :=
    PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_left : 𝔣m ≤ powMod F l m) hrel_m
  obtain ⟨τ, hτ, hq_cong⟩ := hW 𝔠' h𝔠'p h𝔠'Np (Nat.ne_of_lt h𝔠'lt) h𝔠'0 hav
  have hmod : Ideal.absNorm 𝔠' ≡ Ideal.absNorm q.asIdeal [MOD l ^ m] :=
    PositivityTheory.PfDRL.absNorm_modEq F l m hrel_lm
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod.symm
  have hcast_t : (Ideal.absNorm 𝔠' : ℚ) - (Ideal.absNorm q.asIdeal : ℚ) = (l : ℚ) ^ m * (t : ℚ) := by
    have h := congrArg (fun u : ℤ ↦ (u : ℚ)) ht
    push_cast at h; exact h
  have hterm_val : ∀ c : S_rep,
      0 ≤ padicValRat l (z c - (Ideal.absNorm q.asIdeal : ℚ) * z (τ c)) := by
    intro c
    have hq1_norm := (hq_cong 1 le_rfl c).1
    have hq1_val : 0 ≤ padicValRat l ((Ideal.absNorm 𝔠' : ℚ) * z (τ c) - z c) := by
      have h := (Padic.norm_le_one_iff_val_nonneg (p := l)
        (x := (((Ideal.absNorm 𝔠' : ℚ) * z (τ c) - z c : ℚ) : ℚ_[l]))).mp hq1_norm
      rwa [Padic.valuation_ratCast] at h
    have hsplit : z c - (Ideal.absNorm q.asIdeal : ℚ) * z (τ c) =
        -((Ideal.absNorm 𝔠' : ℚ) * z (τ c) - z c) +
          ((Ideal.absNorm 𝔠' : ℚ) - (Ideal.absNorm q.asIdeal : ℚ)) * z (τ c) := by ring
    rw [hsplit]
    refine PositivityTheory.PfDRL.val_add_nonneg (by rwa [padicValRat.neg]) ?_
    rw [hcast_t]
    by_cases ht0 : t = 0; · simp [ht0]
    by_cases hz0 : z (τ c) = 0; · simp [hz0]
    have hl0 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have ht0' : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht0
    have hlm : padicValRat l ((l : ℚ) ^ m) = m := by
      rw [show ((l : ℚ) ^ m) = ((l ^ m : ℕ) : ℚ) by push_cast; rfl,
        padicValRat.of_nat, Nat.multiplicity_prime_pow]
    rw [mul_assoc, padicValRat.mul (pow_ne_zero _ hl0) (mul_ne_zero ht0' hz0),
      padicValRat.mul ht0' hz0, hlm]
    have hvt : 0 ≤ padicValRat l (t : ℚ) := by rw [padicValRat.of_int]; exact Nat.cast_nonneg _
    have hle_sup : (padicValRat l (z (τ c))).natAbs ≤ m :=
      le_trans (Finset.le_sup (f := fun c : S_rep ↦ (padicValRat l (z c)).natAbs)
        (Finset.mem_attach S_rep (τ c))) (Nat.le_add_left _ 1)
    have key : -(padicValRat l (z (τ c))) ≤ (m : ℤ) := by
      refine le_trans ?_ (Int.ofNat_le.mpr hle_sup)
      rw [← Int.natAbs_neg]; exact Int.le_natAbs
    linarith
  -- Compute `(δ_q * Θ_S).coeff σ` explicitly using `τ`
  intro Θ_S σ_q δ_q σ
  let τ' : Equiv.Perm (RayClassGroup 𝔪) := (e_rep.trans τ).trans e_rep.symm
  have hτ'_mul : ∀ b : RayClassGroup 𝔪,
      idealClass 𝔪 ⟨q.asIdeal, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hq_cop⟩ * τ' b = b := by
    intro b
    have hrel_prod : RayRel F 𝔣₀ (q.asIdeal * (τ (e_rep b)).1) (e_rep b).1 :=
      rayRel_trans (by simpa only [mul_comm] using rayRel_mul_left (τ (e_rep b)).1 (rayRel_symm hrel_0))
        (hτ (e_rep b))
    have hτ'eq : (rep (τ' b)).1 = (τ (e_rep b)).1 := by
      have : e_rep (τ' b) = τ (e_rep b) := e_rep.apply_symm_apply _
      exact congrArg Subtype.val this
    have hrel' : RayRel F 𝔣₀ (q.asIdeal * (rep (τ' b)).1) (rep b).1 := hτ'eq.symm ▸ hrel_prod
    have heq := rayRel_idealClass_eq 𝔪
      (I := (⟨q.asIdeal, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪).mp hq_cop⟩ : integralIdealsPrimeTo 𝔪) *
        rep (τ' b))
      (J := rep b) hrel'
    rw [map_mul, hrep (τ' b), hrep b] at heq
    exact heq
  have hart_τ' : ∀ b : RayClassGroup 𝔪,
      σ_q * rayClassArtinMap 𝔪 hadm (τ' b) = rayClassArtinMap 𝔪 hadm b := fun b ↦ by
    rw [← map_mul, hτ'_mul b]
  have hΘ_eval : ∀ g : H ≃ₐ[F] H,
      Θ_S.coeff g = ∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = g then z (e_rep b) else 0 :=
    fun g ↦ by simp [Θ_S, MonoidAlgebra.coeff_sum, Finsupp.single_apply, hz_mod]
  have hcoeff : (δ_q * Θ_S).coeff σ =
      ∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = σ then
        z (e_rep b) - (Ideal.absNorm q.asIdeal : ℚ) * z (τ (e_rep b)) else 0 := by
    rw [show δ_q * Θ_S = MonoidAlgebra.single (1 : H ≃ₐ[F] H) 1 * Θ_S -
        MonoidAlgebra.single σ_q (Ideal.absNorm q.asIdeal : ℚ) * Θ_S from sub_mul _ _ _,
      MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      coeff_single_mul_left_gen, inv_one, one_mul, one_mul, coeff_single_mul_left_gen,
      hΘ_eval σ, hΘ_eval (σ_q⁻¹ * σ)]
    have hreind :
        (∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = σ_q⁻¹ * σ then z (e_rep b) else 0) =
        ∑ b : RayClassGroup 𝔪, if rayClassArtinMap 𝔪 hadm b = σ then z (τ (e_rep b)) else 0 := by
      refine (Fintype.sum_equiv τ' _ _ fun b ↦ ?_).symm
      have hcond : (rayClassArtinMap 𝔪 hadm (τ' b) = σ_q⁻¹ * σ) ↔ (rayClassArtinMap 𝔪 hadm b = σ) := by
        rw [← hart_τ' b]; constructor
        · intro h; rw [h, mul_inv_cancel_left]
        · intro h; rw [← h, inv_mul_cancel_left]
      have he : e_rep (τ' b) = τ (e_rep b) := e_rep.apply_symm_apply _
      rw [hcond, he]
    rw [hreind, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring
  rw [hcoeff]
  refine PositivityTheory.PfDRL.val_sum_nonneg _ _ fun b _ ↦ ?_
  split_ifs
  · exact hterm_val (e_rep b)
  · simp

/-- **Main Stickelberger + Deligne–Ribet `(8.2)` congruence theorem** on `H_b = layerField ℓ E b`:
for any finite place `q` of `F = maximalRealSubfield E` lying over a rational prime
`p_q > max ℓ ([H_b : ℚ] + 1)`, there exists an integral Stickelberger element
`Θ_sharp : MonoidAlgebra ℤ (H_b ≃ₐ[F] H_b)` satisfying the interpolation identity `hΘ` and,
for every `e ≥ 1`, the mod-`ℓ^b` Deligne–Ribet congruence against
`P_e = (1 - ε(q)^(e+1) N(q)^(e+1)) * L_{S_ℓ}(cmQuadChar E ^ (e+1), -e)`. -/
theorem exists_integral_stickelberger_and_cong
    (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [New.EmbeddedNumberField E] [IsCMField E]
    [New.HasPrimitiveRoot5040 E] (b : ℕ)
    (q : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) {p_q : ℕ} (hpq : p_q.Prime)
    (hpq_mem : (p_q : 𝓞 (maximalRealSubfield E)) ∈ q.asIdeal)
    (hpq_gt : max ℓ (Module.finrank ℚ (layerField ℓ E b) + 1) < p_q) :
    let F := maximalRealSubfield E
    let H := layerField ℓ E b
    let S := primesDividing F ℓ
    q ∉ S ∧
    ∃ Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H),
      (∀ χ : (H ≃ₐ[F] H) →* ℂˣ,
        (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ)) = smoothedHeckeLZero F H S q χ) ∧
      (∀ (e : ℕ), 1 ≤ e → ∀ L_S : ℚ,
        (L_S : ℂ) = sDepletedHeckeL S (cmQuadChar E ^ (e + 1))
          (cmQuadChar_pow_isFiniteOrder E (e + 1)) (1 - (e + 1 : ℤ) : ℂ) →
        let P_e : ℚ := (1 - (localEulerSign (cmQuadChar E ^ (e + 1)) q : ℚ) *
            (Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1)) * L_S
        ‖(P_e : ℚ_[ℓ])‖ ≤ 1 ∧
        ‖(∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[ℓ]) *
            ((layerEpsChar ℓ b σ : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
            (((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e) - (P_e : ℚ_[ℓ])‖ ≤
          (ℓ : ℝ) ^ (-(b : ℤ))) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  let F := maximalRealSubfield E
  let H := layerField ℓ E b
  let S := primesDividing F ℓ
  have hℓ_lt_pq : ℓ < p_q := lt_of_le_of_lt (le_max_left _ _) hpq_gt
  have hq_notS : q ∉ S := by
    rw [mem_primesDividing]
    intro hℓq
    have hcop : IsCoprime (ℓ : 𝓞 F) (p_q : 𝓞 F) := by
      have hnat : IsCoprime (ℓ : ℤ) (p_q : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using (Nat.coprime_primes hℓ hpq).mpr hℓ_lt_pq.ne)
      simpa using hnat.map (Int.castRingHom (𝓞 F))
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : (1 : 𝓞 F) ∈ q.asIdeal :=
      huv ▸ q.asIdeal.add_mem (q.asIdeal.mul_mem_left u hℓq) (q.asIdeal.mul_mem_left v hpq_mem)
    exact q.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨N, hN_ge, hbot, hadm, hsupp⟩ :=
    prime_pow_conductor_isAdmissible (F := F) (H := H) ℓ b (fun v hv ↦ isUnramifiedIn_layerField ℓ b v hv)
  let 𝔣₀ : Ideal (𝓞 F) := Ideal.span {(ℓ : 𝓞 F) ^ N}
  let 𝔪₀ : Modulus F := fullRealModulus 𝔣₀ hbot
  have hreal : IsFullRealModulus 𝔪₀ := isFullRealModulus_fullRealModulus 𝔣₀ hbot
  have hq_not_𝔪 : q ∉ 𝔪₀.support := hsupp ▸ hq_notS
  let : Fintype (RayClassGroup 𝔪₀) := Fintype.ofFinite (RayClassGroup 𝔪₀)
  let Θ_S : MonoidAlgebra ℚ (H ≃ₐ[F] H) :=
    ∑ c : RayClassGroup 𝔪₀, MonoidAlgebra.single (rayClassArtinMap 𝔪₀ hadm c)
      (rayZetaValMod 𝔪₀ c 1 le_rfl)
  let Iq : integralIdealsPrimeTo 𝔪₀ :=
    ⟨q.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hq_not_𝔪)⟩
  let σ_q : H ≃ₐ[F] H := rayClassArtinMap 𝔪₀ hadm (idealClass 𝔪₀ Iq)
  let δ_q : MonoidAlgebra ℚ (H ≃ₐ[F] H) :=
    MonoidAlgebra.single (1 : H ≃ₐ[F] H) 1 - MonoidAlgebra.single σ_q (Ideal.absNorm q.asIdeal : ℚ)
  let Θ_rat : MonoidAlgebra ℚ (H ≃ₐ[F] H) := δ_q * Θ_S
  -- 1. Prove `0 ≤ padicValRat l (Θ_rat.coeff σ)` for EVERY prime `l`
  have hΘ_int : ∀ (l : ℕ) (hl : l.Prime) (σ : H ≃ₐ[F] H), 0 ≤ padicValRat l (Θ_rat.coeff σ) := by
    intro l hl σ
    have : Fact l.Prime := ⟨hl⟩
    by_cases hlp : l = p_q
    · subst l
      -- Use Chebotarev prime `q'` splitting completely in `H_b / F` with `N(q') ≢ 1 (mod p_q)`
      obtain ⟨q', hq'_not_𝔪, hpq_not_q', hndvd, hσq'_eq1⟩ :=
        exists_split_prime_not_one_mod ℓ b 𝔪₀ hsupp hadm hpq hpq_gt
      let Iq' : integralIdealsPrimeTo 𝔪₀ :=
        ⟨q'.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hq'_not_𝔪)⟩
      let σ_q' : H ≃ₐ[F] H := rayClassArtinMap 𝔪₀ hadm (idealClass 𝔪₀ Iq')
      let δ_q' : MonoidAlgebra ℚ (H ≃ₐ[F] H) :=
        MonoidAlgebra.single (1 : H ≃ₐ[F] H) 1 -
          MonoidAlgebra.single σ_q' (Ideal.absNorm q'.asIdeal : ℚ)
      have hδq'_scalar : δ_q' =
          MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 - (Ideal.absNorm q'.asIdeal : ℚ)) := by
        dsimp only [δ_q']
        rw [show σ_q' = 1 from hσq'_eq1, ← MonoidAlgebra.single_sub]
      have hval_q' : ∀ τ : H ≃ₐ[F] H, 0 ≤ padicValRat p_q ((δ_q' * Θ_S).coeff τ) :=
        padicValRat_smoothed_coeff_nonneg 𝔪₀ hreal hadm q' hq'_not_𝔪 hpq_not_q'
      have hcomm : δ_q' * Θ_rat = δ_q * (δ_q' * Θ_S) := by
        have hcomm_G : ∀ a b : H ≃ₐ[F] H, a * b = b * a :=
          (inferInstance : IsAbelianGalois F H).is_comm.comm
        have hδ_comm : δ_q' * δ_q = δ_q * δ_q' := by
          dsimp only [δ_q', δ_q]
          simp only [sub_mul, mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one,
            mul_comm (Ideal.absNorm q'.asIdeal : ℚ) (Ideal.absNorm q.asIdeal : ℚ),
            hcomm_G σ_q' σ_q]
          abel
        calc δ_q' * (δ_q * Θ_S) = (δ_q' * δ_q) * Θ_S := (mul_assoc _ _ _).symm
          _ = (δ_q * δ_q') * Θ_S := by rw [hδ_comm]
          _ = δ_q * (δ_q' * Θ_S) := mul_assoc _ _ _
      have hval_prod : 0 ≤ padicValRat p_q ((δ_q' * Θ_rat).coeff σ) := by
        rw [hcomm, show δ_q * (δ_q' * Θ_S) =
            MonoidAlgebra.single (1 : H ≃ₐ[F] H) 1 * (δ_q' * Θ_S) -
            MonoidAlgebra.single σ_q (Ideal.absNorm q.asIdeal : ℚ) * (δ_q' * Θ_S) from sub_mul _ _ _,
          MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
          coeff_single_mul_left_gen, inv_one, one_mul, one_mul, coeff_single_mul_left_gen,
          sub_eq_add_neg]
        refine PositivityTheory.PfDRL.val_add_nonneg (hval_q' σ) ?_
        rw [padicValRat.neg]
        refine PositivityTheory.PfDRL.val_mul_nonneg ?_ (hval_q' (σ_q⁻¹ * σ))
        rw [padicValRat.of_nat]; exact Nat.cast_nonneg _
      have hlhs : (δ_q' * Θ_rat).coeff σ = (1 - (Ideal.absNorm q'.asIdeal : ℚ)) * Θ_rat.coeff σ := by
        rw [hδq'_scalar, coeff_single_mul_left_gen, inv_one, one_mul]
      rw [hlhs] at hval_prod
      by_cases h0 : Θ_rat.coeff σ = 0
      · simp [h0]
      · have h1_ne : (1 - (Ideal.absNorm q'.asIdeal : ℚ)) ≠ 0 := by
          intro h; apply hndvd
          have : (1 - (Ideal.absNorm q'.asIdeal : ℤ)) = 0 := by exact_mod_cast h
          rw [this]; exact dvd_zero _
        rw [padicValRat.mul h1_ne h0] at hval_prod
        have h1_val : padicValRat p_q (1 - (Ideal.absNorm q'.asIdeal : ℚ)) = 0 := by
          rw [show (1 - (Ideal.absNorm q'.asIdeal : ℚ)) = ((1 - (Ideal.absNorm q'.asIdeal : ℤ) : ℤ) : ℚ)
            by push_cast; rfl, padicValRat.of_int, padicValInt,
            multiplicity_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])]
          rfl
        linarith
    · have hl_not_q : (l : 𝓞 F) ∉ q.asIdeal := by
        intro hlq
        have hcop : IsCoprime (l : 𝓞 F) (p_q : 𝓞 F) := by
          have hnat : IsCoprime (l : ℤ) (p_q : ℤ) :=
            Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using (Nat.coprime_primes hl hpq).mpr hlp)
          simpa using hnat.map (Int.castRingHom (𝓞 F))
        obtain ⟨u, v, huv⟩ := hcop
        have h1 : (1 : 𝓞 F) ∈ q.asIdeal :=
          huv ▸ q.asIdeal.add_mem (q.asIdeal.mul_mem_left u hlq) (q.asIdeal.mul_mem_left v hpq_mem)
        exact q.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      exact padicValRat_smoothed_coeff_nonneg 𝔪₀ hreal hadm q hq_not_𝔪 hl_not_q σ
  choose coeffZ hcoeffZ using fun σ ↦
    rat_eq_intCast_of_forall_padicValRat_nonneg_gen (Θ_rat.coeff σ) (fun l hl ↦ hΘ_int l hl σ)
  let Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H) := ∑ σ : H ≃ₐ[F] H, MonoidAlgebra.single σ (coeffZ σ)
  have hΘ_coeff : ∀ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ) = Θ_rat.coeff σ := fun σ ↦ by
    have h1 : Θ_sharp.coeff σ = coeffZ σ := by
      simp [Θ_sharp, MonoidAlgebra.coeff_sum, Finsupp.single_apply]
    rw [h1]
    exact (hcoeffZ σ).symm
  refine ⟨hq_notS, Θ_sharp, ?_, ?_⟩
  · -- 2. Verify interpolation `hΘ` for every `χ : Gal(H/F) →* ℂˣ`
    intro χ
    have hsum_Θ : ∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) * (χ σ : ℂ) =
        ((1 : ℂ) - (Ideal.absNorm q.asIdeal : ℂ) * (χ σ_q : ℂ)) *
          ∑ c : RayClassGroup 𝔪₀, (rayZetaValMod 𝔪₀ c 1 le_rfl : ℂ) *
            (χ (rayClassArtinMap 𝔪₀ hadm c) : ℂ) := by
      have hcast : ∀ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℂ) = (Θ_rat.coeff σ : ℂ) := fun σ ↦ by
        rw [← hΘ_coeff σ]; norm_cast
      simp_rw [hcast]
      have hsplit : ∀ σ : H ≃ₐ[F] H, (Θ_rat.coeff σ : ℂ) =
          (Θ_S.coeff σ : ℂ) - (Ideal.absNorm q.asIdeal : ℂ) * (Θ_S.coeff (σ_q⁻¹ * σ) : ℂ) := fun σ ↦ by
        have h1 : Θ_rat.coeff σ = Θ_S.coeff σ - (Ideal.absNorm q.asIdeal : ℚ) * Θ_S.coeff (σ_q⁻¹ * σ) := by
          dsimp only [Θ_rat, δ_q]
          rw [sub_mul, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
            coeff_single_mul_left_gen, inv_one, one_mul, one_mul, coeff_single_mul_left_gen]
        rw [h1]; push_cast; rfl
      simp_rw [hsplit, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ σ : H ≃ₐ[F] H, (Θ_S.coeff σ : ℂ) * (χ σ : ℂ) =
          ∑ c : RayClassGroup 𝔪₀, (rayZetaValMod 𝔪₀ c 1 le_rfl : ℂ) *
            (χ (rayClassArtinMap 𝔪₀ hadm c) : ℂ) := by
        have hΘS : ∀ σ : H ≃ₐ[F] H, (Θ_S.coeff σ : ℂ) =
            ∑ c : RayClassGroup 𝔪₀, if rayClassArtinMap 𝔪₀ hadm c = σ then
              (rayZetaValMod 𝔪₀ c 1 le_rfl : ℂ) else 0 := fun σ ↦ by
          simp [Θ_S, MonoidAlgebra.coeff_sum, Finsupp.single_apply, Rat.cast_sum,
            apply_ite (Rat.cast : ℚ → ℂ)]
        simp_rw [hΘS, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_eq_single (rayClassArtinMap 𝔪₀ hadm c)]
        · simp
        · intro σ _ hne; simp [hne.symm]
        · simp
      have hB : ∑ σ : H ≃ₐ[F] H,
            (Ideal.absNorm q.asIdeal : ℂ) * (Θ_S.coeff (σ_q⁻¹ * σ) : ℂ) * (χ σ : ℂ) =
          (Ideal.absNorm q.asIdeal : ℂ) * (χ σ_q : ℂ) *
            ∑ σ : H ≃ₐ[F] H, (Θ_S.coeff σ : ℂ) * (χ σ : ℂ) := by
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft σ_q) _ _ fun σ ↦ ?_).symm
        change (Ideal.absNorm q.asIdeal : ℂ) * (χ σ_q : ℂ) * ((Θ_S.coeff σ : ℂ) * (χ σ : ℂ)) =
          (Ideal.absNorm q.asIdeal : ℂ) * (Θ_S.coeff (σ_q⁻¹ * (σ_q * σ)) : ℂ) * (χ (σ_q * σ) : ℂ)
        rw [inv_mul_cancel_left, map_mul, Units.val_mul]
        ring
      rw [hB, hA]; ring
    rw [hsum_Θ]
    have hL0 := sDepletedHeckeL_galCharToHecke_eq_rayZetaSum S χ 𝔪₀ hreal hsupp hadm (n := 1) le_rfl
    have h1_sub_1 : (1 - ((1 : ℕ) : ℤ) : ℂ) = 0 := by norm_num
    rw [h1_sub_1] at hL0
    have hsum_comm : (∑ c : RayClassGroup 𝔪₀, (rayZetaValMod 𝔪₀ c 1 le_rfl : ℂ) *
          (χ (rayClassArtinMap 𝔪₀ hadm c) : ℂ)) =
        sDepletedHeckeL S (galCharToHecke F H χ) (galCharToHecke_isFiniteOrder F H χ) 0 := by
      rw [hL0]
      exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
    rw [hsum_comm]
    have hqu : (galCharToHecke F H χ).IsUnramifiedAt q :=
      galCharToHecke_isUnramifiedAt χ q (isUnramifiedIn_layerField ℓ b q hq_notS)
    have hqval : (galCharToHecke F H χ).localValue q = (χ σ_q : ℂ) :=
      galCharToHecke_localValue χ 𝔪₀ hadm q hq_not_𝔪
    dsimp only [F, H, S] at hqu hqval ⊢
    simp only [smoothedHeckeLZero, sDepletedHeckeL, localEulerCoeff, neg_zero, Complex.cpow_zero,
      mul_one, ite_eq_left hqu, hqval]
    ring
  · -- 3. Verify `‖P_e‖_ℓ ≤ 1` and Deligne–Ribet `(8.2)` mod-`ℓ^b` congruence for every `e ≥ 1`
    intro e he L_S hLS P_e
    have hℓ_not_q : (ℓ : 𝓞 F) ∉ q.asIdeal := fun h ↦ hq_notS (mem_primesDividing.mpr h)
    -- Build representatives `S_rep` of `RayClassGroup 𝔪₀` and apply `exists_avoid_cong_prime_k_prime`
    let rep : RayClassGroup 𝔪₀ → integralIdealsPrimeTo 𝔪₀ := fun c ↦ (idealClass_surjective 𝔪₀ c).choose
    have hrep : ∀ c : RayClassGroup 𝔪₀, idealClass 𝔪₀ (rep c) = c :=
      fun c ↦ (idealClass_surjective 𝔪₀ c).choose_spec
    let S_rep : Finset (Ideal (𝓞 F)) := Finset.univ.image (fun c : RayClassGroup 𝔪₀ ↦ (rep c).1)
    have hrep_inj : Function.Injective (fun c : RayClassGroup 𝔪₀ ↦ (rep c).1) := fun c₁ c₂ h12 ↦ by
      have hs : rep c₁ = rep c₂ := Subtype.ext h12
      rw [← hrep c₁, ← hrep c₂, hs]
    have hSc : ∀ x ∈ S_rep, CoprimeTo F 𝔣₀ x := fun x hx ↦ by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
      exact (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mpr (rep c).2
    have hSinj : ∀ x ∈ S_rep, ∀ y ∈ S_rep, RayRel F 𝔣₀ x y → x = y := fun x hx y hy hrel ↦ by
      obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp hy
      have heq : idealClass 𝔪₀ (rep c₁) = idealClass 𝔪₀ (rep c₂) :=
        (idealClass_eq_iff_rayRel 𝔪₀ hreal).mpr hrel
      rw [hrep c₁, hrep c₂] at heq; rw [heq]
    have hScov : ∀ I : Ideal (𝓞 F), CoprimeTo F 𝔣₀ I → ∃ x ∈ S_rep, RayRel F 𝔣₀ I x := fun I hI ↦ by
      let c := idealClass 𝔪₀ ⟨I, (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mp hI⟩
      refine ⟨(rep c).1, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
      exact (idealClass_eq_iff_rayRel 𝔪₀ hreal).mp (hrep c).symm
    let e_rep : RayClassGroup 𝔪₀ ≃ S_rep :=
      Equiv.ofBijective (fun c ↦ ⟨(rep c).1, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun c₁ c₂ h12 ↦ hrep_inj (congrArg (Subtype.val : S_rep → Ideal (𝓞 F)) h12), fun ⟨x, hx⟩ ↦ by
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨c, rfl⟩⟩
    let z₁ : S_rep → ℚ := fun c ↦ rayZetaVal F 𝔣₀ c.1 hbot (hSc c.1 c.2) 1 le_rfl
    let zk : S_rep → ℚ := fun c ↦ rayZetaVal F 𝔣₀ c.1 hbot (hSc c.1 c.2) (e + 1) (by omega)
    have hz₁_mod : ∀ c : RayClassGroup 𝔪₀, rayZetaValMod 𝔪₀ c 1 le_rfl = z₁ (e_rep c) := fun c ↦ by
      conv_lhs => rw [← hrep c]
      exact rayZetaValMod_idealClass 𝔪₀ hreal (rep c) 1 le_rfl
    have hzk_mod : ∀ c : RayClassGroup 𝔪₀,
        rayZetaValMod 𝔪₀ c (e + 1) (by omega) = zk (e_rep c) := fun c ↦ by
      conv_lhs => rw [← hrep c]
      exact rayZetaValMod_idealClass 𝔪₀ hreal (rep c) (e + 1) (by omega)
    have h𝔣₀_le : 𝔣₀ ≤ powMod F ℓ b := by
      rw [powMod, Ideal.span_singleton_le_iff_mem]
      have hNb : b ≤ N := (le_max_right 1 b).trans hN_ge
      rw [show (ℓ : 𝓞 F) ^ N = (ℓ : 𝓞 F) ^ b * (ℓ : 𝓞 F) ^ (N - b) by
        rw [← pow_add, Nat.add_sub_cancel' hNb]]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    let m : ℕ := b + S_rep.attach.sup fun c ↦
      max (padicValRat ℓ (z₁ c)).natAbs (padicValRat ℓ (zk c)).natAbs
    have hpowm_ne : powMod F ℓ m ≠ ⊥ := powMod_ne_bot hℓ.ne_zero m
    let 𝔣m : Ideal (𝓞 F) := powMod F ℓ m * 𝔣₀
    have h𝔣m : 𝔣m ≠ ⊥ := mul_ne_zero hpowm_ne hbot
    have hq_cop : CoprimeTo F 𝔣₀ q.asIdeal :=
      (coprimeTo_iff_mem_integralIdealsPrimeTo 𝔪₀).mpr Iq.2
    have hq_ℓ_cop : q.asIdeal ⊔ Ideal.span {(ℓ : 𝓞 F)} = ⊤ := by
      by_contra hne
      have heq := q.isMaximal.eq_of_le hne le_sup_left
      exact hℓ_not_q (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hq_powm : q.asIdeal ⊔ powMod F ℓ m = ⊤ := by
      rw [powMod, ← Ideal.span_singleton_pow, ← Ideal.isCoprime_iff_sup_eq]
      exact (Ideal.isCoprime_iff_sup_eq.mpr hq_ℓ_cop).pow_right
    have hq_m : CoprimeTo F 𝔣m q.asIdeal :=
      ⟨q.ne_bot, Ideal.isCoprime_iff_sup_eq.mp
        ((Ideal.isCoprime_iff_sup_eq.mpr hq_powm).mul_right
          (Ideal.isCoprime_iff_sup_eq.mpr hq_cop.2))⟩
    obtain ⟨W, hW0, hW⟩ :=
      exists_avoid_cong_prime_k_prime ℓ 𝔣₀ hbot b h𝔣₀_le S_rep hSc hSinj hScov
    obtain ⟨𝔠', h𝔠'p, h𝔠'Np, h𝔠'lt, h𝔠'm, hrel_m, hav⟩ :=
      exists_degOne_prime_in_rayClass F 𝔣m q.asIdeal h𝔣m hq_m W ℓ hW0
    have h𝔠'0 : CoprimeTo F 𝔣₀ 𝔠' :=
      ⟨h𝔠'm.1, top_le_iff.mp (h𝔠'm.2.ge.trans (sup_le_sup_left (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) _))⟩
    have hrel_0 : RayRel F 𝔣₀ 𝔠' q.asIdeal :=
      PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_right : 𝔣m ≤ 𝔣₀) hrel_m
    have hrel_ℓm : RayRel F (powMod F ℓ m) 𝔠' q.asIdeal :=
      PositivityTheory.PfDRL.rayRel_mono (Ideal.mul_le_left : 𝔣m ≤ powMod F ℓ m) hrel_m
    obtain ⟨τ, hτ, hq_cong⟩ := hW 𝔠' h𝔠'p h𝔠'Np (Nat.ne_of_lt h𝔠'lt) h𝔠'0 hav
    let τ' : Equiv.Perm (RayClassGroup 𝔪₀) := (e_rep.trans τ).trans e_rep.symm
    have hτ'_mul : ∀ c : RayClassGroup 𝔪₀, idealClass 𝔪₀ Iq * τ' c = c := by
      intro c
      have hrel_prod : RayRel F 𝔣₀ (q.asIdeal * (τ (e_rep c)).1) (e_rep c).1 :=
        rayRel_trans (by simpa only [mul_comm] using rayRel_mul_left (τ (e_rep c)).1 (rayRel_symm hrel_0))
          (hτ (e_rep c))
      have hτ'eq : (rep (τ' c)).1 = (τ (e_rep c)).1 :=
        congrArg Subtype.val (e_rep.apply_symm_apply (τ (e_rep c)))
      have hrel' : RayRel F 𝔪₀.finitePart (Iq * rep (τ' c)).1 (rep c).1 := by
        change RayRel F 𝔣₀ (q.asIdeal * (rep (τ' c)).1) (rep c).1
        rw [hτ'eq]; exact hrel_prod
      have heq := rayRel_idealClass_eq 𝔪₀ (I := Iq * rep (τ' c)) (J := rep c) hrel'
      rw [map_mul, hrep (τ' c), hrep c] at heq
      exact heq
    have hart_τ' : ∀ c : RayClassGroup 𝔪₀,
        σ_q * rayClassArtinMap 𝔪₀ hadm (τ' c) = rayClassArtinMap 𝔪₀ hadm c := fun c ↦ by
      rw [← map_mul, hτ'_mul c]
    -- Helper: `‖((N(𝔠')^r - N(q)^r) * z_r(τ c) : ℚ_[ℓ])‖ ≤ ℓ^(-b)` for `r = 1` and `r = e + 1`
    have hshift_norm : ∀ (r : ℕ) (c : S_rep) (val : ℚ),
        (padicValRat ℓ val).natAbs ≤ m - b →
        ‖((((Ideal.absNorm 𝔠' : ℚ) ^ r - (Ideal.absNorm q.asIdeal : ℚ) ^ r) * val : ℚ) : ℚ_[ℓ])‖ ≤
          (ℓ : ℝ) ^ (-(b : ℤ)) := by
      intro r c val hle_mb
      have hmod_r : Ideal.absNorm 𝔠' ^ r ≡ Ideal.absNorm q.asIdeal ^ r [MOD ℓ ^ m] :=
        (PositivityTheory.PfDRL.absNorm_modEq F ℓ m hrel_ℓm).pow r
      obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod_r.symm
      have hcast_t : (Ideal.absNorm 𝔠' : ℚ) ^ r - (Ideal.absNorm q.asIdeal : ℚ) ^ r =
          (ℓ : ℚ) ^ m * (t : ℚ) := by
        have h := congrArg (fun u : ℤ ↦ (u : ℚ)) ht
        push_cast at h; exact h
      rw [hcast_t]
      by_cases ht0 : t = 0; · simp [ht0]
      by_cases hv0 : val = 0; · simp [hv0]
      have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
      have ht0' : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht0
      rw [Padic.norm_ratCast_le_zpow_neg_iff]
      right
      have hℓm : padicValRat ℓ ((ℓ : ℚ) ^ m) = m := by
        rw [show ((ℓ : ℚ) ^ m) = ((ℓ ^ m : ℕ) : ℚ) by push_cast; rfl,
          padicValRat.of_nat, Nat.multiplicity_prime_pow]
      rw [mul_assoc, padicValRat.mul (pow_ne_zero _ hℓ0) (mul_ne_zero ht0' hv0),
        padicValRat.mul ht0' hv0, hℓm]
      have hvt : 0 ≤ padicValRat ℓ (t : ℚ) := by rw [padicValRat.of_int]; exact Nat.cast_nonneg _
      have key : -(padicValRat ℓ val) ≤ ((m - b : ℕ) : ℤ) := by
        refine le_trans ?_ (Int.ofNat_le.mpr hle_mb)
        rw [← Int.natAbs_neg]; exact Int.le_natAbs
      have hbm : b ≤ m := Nat.le_add_right _ _
      omega
    -- Per-ray-class integrality and mod-`ℓ^b` congruence for `u₁ c` and `uk c`
    let u₁ : RayClassGroup 𝔪₀ → ℚ := fun c ↦ z₁ (e_rep c) - (Ideal.absNorm q.asIdeal : ℚ) * z₁ (τ (e_rep c))
    let uk : RayClassGroup 𝔪₀ → ℚ := fun c ↦
      zk (e_rep c) - (Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1) * zk (τ (e_rep c))
    have hu_props : ∀ c : RayClassGroup 𝔪₀,
        ‖(u₁ c : ℚ_[ℓ])‖ ≤ 1 ∧ ‖(uk c : ℚ_[ℓ])‖ ≤ 1 ∧
        ‖(uk c : ℚ_[ℓ]) - ((Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ e) * (u₁ c : ℚ_[ℓ])‖ ≤
          (ℓ : ℝ) ^ (-(b : ℤ)) := by
      intro c
      have hcg := hq_cong (e + 1) (by omega) (e_rep c)
      dsimp only at hcg
      have hmb₁ : (padicValRat ℓ (z₁ (τ (e_rep c)))).natAbs ≤ m - b := by
        have h1 : (padicValRat ℓ (z₁ (τ (e_rep c)))).natAbs ≤
            S_rep.attach.sup (fun d ↦ max (padicValRat ℓ (z₁ d)).natAbs (padicValRat ℓ (zk d)).natAbs) :=
          (le_max_left _ _).trans (Finset.le_sup
            (f := fun d : S_rep ↦ max (padicValRat ℓ (z₁ d)).natAbs (padicValRat ℓ (zk d)).natAbs)
            (Finset.mem_attach S_rep (τ (e_rep c))))
        omega
      have hmbk : (padicValRat ℓ (zk (τ (e_rep c)))).natAbs ≤ m - b := by
        have h1 : (padicValRat ℓ (zk (τ (e_rep c)))).natAbs ≤
            S_rep.attach.sup (fun d ↦ max (padicValRat ℓ (z₁ d)).natAbs (padicValRat ℓ (zk d)).natAbs) :=
          (le_max_right _ _).trans (Finset.le_sup
            (f := fun d : S_rep ↦ max (padicValRat ℓ (z₁ d)).natAbs (padicValRat ℓ (zk d)).natAbs)
            (Finset.mem_attach S_rep (τ (e_rep c))))
        omega
      have hsh₁ := hshift_norm 1 (e_rep c) (z₁ (τ (e_rep c))) hmb₁
      have hshk := hshift_norm (e + 1) (e_rep c) (zk (τ (e_rep c))) hmbk
      have hℓb_le1 : (ℓ : ℝ) ^ (-(b : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le))
      have hu₁_split : (u₁ c : ℚ_[ℓ]) =
          -((((Ideal.absNorm 𝔠' : ℚ) * z₁ (τ (e_rep c)) - z₁ (e_rep c) : ℚ) : ℚ_[ℓ])) +
          ((((Ideal.absNorm 𝔠' : ℚ) ^ 1 - (Ideal.absNorm q.asIdeal : ℚ) ^ 1) * z₁ (τ (e_rep c)) : ℚ) : ℚ_[ℓ]) := by
        dsimp only [u₁]; push_cast; ring
      have huk_split : (uk c : ℚ_[ℓ]) =
          -((((Ideal.absNorm 𝔠' : ℚ) ^ (e + 1) * zk (τ (e_rep c)) - zk (e_rep c) : ℚ) : ℚ_[ℓ])) +
          ((((Ideal.absNorm 𝔠' : ℚ) ^ (e + 1) - (Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1)) * zk (τ (e_rep c)) : ℚ) : ℚ_[ℓ]) := by
        dsimp only [uk]; push_cast; ring
      have hu₁_int : ‖(u₁ c : ℚ_[ℓ])‖ ≤ 1 := by
        rw [hu₁_split]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hsh₁.trans hℓb_le1))
        rw [norm_neg]; exact hcg.1
      have huk_int : ‖(uk c : ℚ_[ℓ])‖ ≤ 1 := by
        rw [huk_split]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hshk.trans hℓb_le1))
        rw [norm_neg]; exact hcg.2.1
      refine ⟨hu₁_int, huk_int, ?_⟩
      have hdiff : (uk c : ℚ_[ℓ]) - ((Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ e) * (u₁ c : ℚ_[ℓ]) =
          -((((Ideal.absNorm 𝔠' : ℚ) ^ (e + 1) * zk (τ (e_rep c)) - zk (e_rep c) : ℚ) : ℚ_[ℓ]) -
              ((Ideal.absNorm (e_rep c).1 : ℚ_[ℓ]) ^ e) *
                (((Ideal.absNorm 𝔠' : ℚ) * z₁ (τ (e_rep c)) - z₁ (e_rep c) : ℚ) : ℚ_[ℓ])) +
          (((((Ideal.absNorm 𝔠' : ℚ) ^ (e + 1) - (Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1)) * zk (τ (e_rep c)) : ℚ) : ℚ_[ℓ]) -
            ((Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ e) *
              ((((Ideal.absNorm 𝔠' : ℚ) ^ 1 - (Ideal.absNorm q.asIdeal : ℚ) ^ 1) * z₁ (τ (e_rep c)) : ℚ) : ℚ_[ℓ])) := by
        have hrep_eq : (e_rep c).1 = (rep c).1 := rfl
        rw [hu₁_split, huk_split, hrep_eq]; ring
      rw [hdiff]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg]
        simpa only [Nat.add_sub_cancel] using hcg.2.2
      · refine (norm_sub_le_max_padic _ _).trans (max_le hshk ?_)
        rw [norm_mul, norm_pow]
        have hN_le1 : ‖(Ideal.absNorm (rep c).1 : ℚ_[ℓ])‖ ^ e ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (by
            simpa using Padic.norm_int_le_one (p := ℓ) (Ideal.absNorm (rep c).1 : ℤ))
        exact (mul_le_of_le_one_left (norm_nonneg _) hN_le1).trans hsh₁
    -- Identify `P_e` as `∑ c : RayClassGroup 𝔪₀, ε(art c)^(e+1) * uk c`
    have hPe_eq : P_e = ∑ c : RayClassGroup 𝔪₀,
        (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ) ^ (e + 1)) * uk c := by
      have hLS_eq : L_S = ∑ c : RayClassGroup 𝔪₀,
          (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ) ^ (e + 1)) * zk (e_rep c) := by
        apply Rat.cast_injective (α := ℂ)
        rw [hLS, sDepletedHeckeL_cmQuadChar_pow_eq_rayZetaSum ℓ b e 𝔪₀ hreal hsupp hadm]
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, hzk_mod]
      have hsign_q := localEulerSign_cmQuadChar_pow_eq ℓ b e 𝔪₀ hreal hadm q hq_not_𝔪
      dsimp only [P_e]
      rw [hsign_q, hLS_eq, sub_mul, one_mul]
      have hreind : (∑ c : RayClassGroup 𝔪₀,
            (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ) ^ (e + 1)) * zk (e_rep c)) =
          ∑ c : RayClassGroup 𝔪₀,
            (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm (τ' c)) : ℤ) : ℚ) ^ (e + 1)) *
              zk (τ (e_rep c)) := by
        refine (Fintype.sum_equiv τ' _ _ fun c ↦ ?_).symm
        have he : e_rep (τ' c) = τ (e_rep c) := e_rep.apply_symm_apply _
        rw [he]
      conv_lhs =>
        arg 2
        rw [hreind, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hε_mul : ((layerEpsChar ℓ b σ_q : ℤ) : ℚ) ^ (e + 1) *
            ((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm (τ' c)) : ℤ) : ℚ) ^ (e + 1) =
          ((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ) ^ (e + 1) := by
        rw [← mul_pow, ← Int.cast_mul, ← Units.val_mul, ← map_mul, hart_τ' c]
      dsimp only [uk]
      calc (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ) ^ (e + 1)) * zk (e_rep c) -
            ((layerEpsChar ℓ b σ_q : ℤ) : ℚ) ^ (e + 1) * (Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1) *
              (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm (τ' c)) : ℤ) : ℚ) ^ (e + 1) *
                zk (τ (e_rep c)))
          = (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ) ^ (e + 1)) * zk (e_rep c) -
              (((layerEpsChar ℓ b σ_q : ℤ) : ℚ) ^ (e + 1) *
                ((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm (τ' c)) : ℤ) : ℚ) ^ (e + 1)) *
              ((Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1) * zk (τ (e_rep c))) := by ring
        _ = (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ) ^ (e + 1)) *
              (zk (e_rep c) - (Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1) * zk (τ (e_rep c))) := by
            rw [hε_mul]; ring
    -- Similarly, rewrite the Stickelberger sum over `σ : Gal(H_b / F)` as a sum over `c : RayClassGroup 𝔪₀`
    have hΘ_sum : (∑ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[ℓ]) *
          ((layerEpsChar ℓ b σ : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
          (((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e) =
        ∑ c : RayClassGroup 𝔪₀,
          (((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ_[ℓ]) ^ (e + 1)) *
            ((((layerCycChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e) *
            (u₁ c : ℚ_[ℓ]) := by
      have hcoeff_u₁ : ∀ σ : H ≃ₐ[F] H, (Θ_sharp.coeff σ : ℚ_[ℓ]) =
          ∑ c : RayClassGroup 𝔪₀, if rayClassArtinMap 𝔪₀ hadm c = σ then (u₁ c : ℚ_[ℓ]) else 0 := by
        intro σ
        have hQ : (Θ_sharp.coeff σ : ℚ) =
            ∑ c : RayClassGroup 𝔪₀, if rayClassArtinMap 𝔪₀ hadm c = σ then u₁ c else 0 := by
          rw [hΘ_coeff σ]
          dsimp only [Θ_rat, δ_q]
          rw [sub_mul, MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
            coeff_single_mul_left_gen, inv_one, one_mul, one_mul, coeff_single_mul_left_gen]
          have hΘS : ∀ g : H ≃ₐ[F] H, Θ_S.coeff g =
              ∑ c : RayClassGroup 𝔪₀, if rayClassArtinMap 𝔪₀ hadm c = g then z₁ (e_rep c) else 0 :=
            fun g ↦ by simp [Θ_S, MonoidAlgebra.coeff_sum, Finsupp.single_apply, hz₁_mod]
          rw [hΘS σ, hΘS (σ_q⁻¹ * σ)]
          have hreind :
              (∑ c : RayClassGroup 𝔪₀, if rayClassArtinMap 𝔪₀ hadm c = σ_q⁻¹ * σ then z₁ (e_rep c) else 0) =
              ∑ c : RayClassGroup 𝔪₀, if rayClassArtinMap 𝔪₀ hadm c = σ then z₁ (τ (e_rep c)) else 0 := by
            refine (Fintype.sum_equiv τ' _ _ fun c ↦ ?_).symm
            have hcond : (rayClassArtinMap 𝔪₀ hadm (τ' c) = σ_q⁻¹ * σ) ↔
                (rayClassArtinMap 𝔪₀ hadm c = σ) := by
              rw [← hart_τ' c]; constructor
              · intro h; rw [h, mul_inv_cancel_left]
              · intro h; rw [← h, inv_mul_cancel_left]
            have he : e_rep (τ' c) = τ (e_rep c) := e_rep.apply_symm_apply _
            rw [hcond, he]
          rw [hreind, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp only [u₁]; split_ifs <;> ring
        have hC := congrArg (Rat.cast : ℚ → ℚ_[ℓ]) hQ
        simpa only [Rat.cast_intCast, Rat.cast_sum, apply_ite (Rat.cast : ℚ → ℚ_[ℓ]),
          Rat.cast_zero] using hC
      simp_rw [hcoeff_u₁, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single (rayClassArtinMap 𝔪₀ hadm c)]
      · simp; ring
      · intro σ _ hne; simp [hne.symm]
      · simp
    -- Ultrametric triangle inequality over `RayClassGroup 𝔪₀`
    have hPe_int : ‖(P_e : ℚ_[ℓ])‖ ≤ 1 := by
      rw [hPe_eq, Rat.cast_sum]
      refine norm_sum_le_of_forall_le _ _ zero_le_one fun c _ ↦ ?_
      rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, norm_mul, norm_pow]
      have hε1 : ‖((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ_[ℓ])‖ ≤ 1 :=
        Padic.norm_int_le_one _
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε1)).trans
        (hu_props c).2.1
    refine ⟨hPe_int, ?_⟩
    rw [hΘ_sum, hPe_eq, Rat.cast_sum, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le _ _ (by positivity) fun c _ ↦ ?_
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]
    -- Compare `(layerCycChar ℓ b (art c)).val ^ e` with `Ideal.absNorm (rep c).1 ^ e` mod `ℓ^b`
    have hcyc_mod : (layerCycChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ZMod (ℓ ^ b)).val ≡
        Ideal.absNorm (rep c).1 [MOD ℓ ^ b] := by
      have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b hℓ.ne_zero⟩
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
      conv_lhs => rw [← hrep c]
      exact layerCycChar_rayClassArtinMap_idealClass ℓ b 𝔪₀ hsupp hadm (rep c)
    have hcyc_pow_norm :
        ‖((((layerCycChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e -
          ((Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ e))‖ ≤ (ℓ : ℝ) ^ (-(b : ℤ)) := by
      obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (hcyc_mod.pow e).symm
      have hQ : ((((layerCycChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ZMod (ℓ ^ b)).val : ℕ) : ℚ) ^ e -
          (Ideal.absNorm (rep c).1 : ℚ) ^ e) = ((ℓ : ℤ) ^ b * t : ℤ) := by
        have h := congrArg (Int.cast : ℤ → ℚ) ht
        push_cast at h ⊢; exact h
      have h1 := padic_norm_le_prime_pow_neg_of_mul_eq_dvd (ℓ := ℓ) (D_nat := 1) (M := b)
        (q := ((((layerCycChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ZMod (ℓ ^ b)).val : ℕ) : ℚ) ^ e -
          (Ideal.absNorm (rep c).1 : ℚ) ^ e))
        (z := t) (by exact hℓ.not_dvd_one) one_ne_zero (by rw [Nat.cast_one, one_mul]; exact hQ)
      rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast] at h1
      exact h1
    have hterm_split :
        ((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
            (((layerCycChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e *
            (u₁ c : ℚ_[ℓ]) -
          ((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ_[ℓ]) ^ (e + 1) * (uk c : ℚ_[ℓ]) =
        ((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ_[ℓ]) ^ (e + 1) *
          (((((layerCycChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ZMod (ℓ ^ b)).val : ℕ) : ℚ_[ℓ]) ^ e -
              (Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ e) * (u₁ c : ℚ_[ℓ]) -
            ((uk c : ℚ_[ℓ]) - (Ideal.absNorm (rep c).1 : ℚ_[ℓ]) ^ e * (u₁ c : ℚ_[ℓ]))) := by ring
    rw [hterm_split, norm_mul, norm_pow]
    have hε1 : ‖((layerEpsChar ℓ b (rayClassArtinMap 𝔪₀ hadm c) : ℤ) : ℚ_[ℓ])‖ ^ (e + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (Padic.norm_int_le_one _)
    refine (mul_le_of_le_one_left (norm_nonneg _) hε1).trans ?_
    refine (norm_sub_le_max_padic _ _).trans (max_le ?_ (hu_props c).2.2)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hu_props c).1).trans hcyc_pow_norm

/-! ### Section 4: Unconditional `HeckeFunctionalEqBoundAt` for `cmQuadChar E ^ n` (`n ≥ 2`) -/

private lemma gammaℝ_add_two {z : ℂ} (hz : z ≠ 0) :
    Complex.Gammaℝ (z + 2) = (z / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have h1 : -(z + 2) / 2 = -z / 2 + (-1) := by ring
  have h2 : (z + 2) / 2 = z / 2 + 1 := by ring
  rw [h1, h2, Complex.cpow_add _ _ hpi, Complex.cpow_neg_one,
    Complex.Gamma_add_one (z / 2) (div_ne_zero hz two_ne_zero)]
  ring

private lemma gammaℝ_neg_one : Complex.Gammaℝ (-1) = -(2 * (Real.pi : ℂ)) := by
  have h := gammaℝ_add_two (z := (-1 : ℂ)) (by norm_num)
  rw [show (-1 : ℂ) + 2 = 1 by norm_num, Complex.Gammaℝ_one] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hmul := congrArg (-(2 * (Real.pi : ℂ)) * ·) h
  field_simp [hpi] at hmul
  linear_combination -hmul

/-- Exact norm of the real-place Gamma ratio `Γ_ℝ(n + k) / Γ_ℝ(1 - n + k)` (`k = n % 2`, `n ≥ 2`). -/
theorem norm_Gammaℝ_div_Gammaℝ_eq (n : ℕ) (hn : 2 ≤ n) :
    let k : ℕ := n % 2
    Complex.Gammaℝ ((1 - (n : ℤ) : ℂ) + (k : ℂ)) ≠ 0 ∧
    ‖Complex.Gammaℝ ((n : ℂ) + (k : ℂ)) / Complex.Gammaℝ ((1 - (n : ℤ) : ℂ) + (k : ℂ))‖ =
      2 * ((n - 1).factorial : ℝ) / (2 * Real.pi) ^ n := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi_pos.ne'
  -- Prove by induction on `m` simultaneously for `n = 2*(m+1)` and `n = 2*(m+1) + 1`
  have hmain : ∀ m : ℕ,
      (Complex.Gammaℝ ((1 - ((2 * (m + 1) : ℕ) : ℤ) : ℂ) + ((2 * (m + 1) % 2 : ℕ) : ℂ)) ≠ 0 ∧
       ‖Complex.Gammaℝ (((2 * (m + 1) : ℕ) : ℂ) + ((2 * (m + 1) % 2 : ℕ) : ℂ)) /
          Complex.Gammaℝ ((1 - ((2 * (m + 1) : ℕ) : ℤ) : ℂ) + ((2 * (m + 1) % 2 : ℕ) : ℂ))‖ =
         2 * ((2 * (m + 1) - 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * (m + 1))) ∧
      (Complex.Gammaℝ ((1 - ((2 * (m + 1) + 1 : ℕ) : ℤ) : ℂ) + (((2 * (m + 1) + 1) % 2 : ℕ) : ℂ)) ≠ 0 ∧
       ‖Complex.Gammaℝ (((2 * (m + 1) + 1 : ℕ) : ℂ) + (((2 * (m + 1) + 1) % 2 : ℕ) : ℂ)) /
          Complex.Gammaℝ ((1 - ((2 * (m + 1) + 1 : ℕ) : ℤ) : ℂ) + (((2 * (m + 1) + 1) % 2 : ℕ) : ℂ))‖ =
         2 * ((2 * (m + 1)).factorial : ℝ) / (2 * Real.pi) ^ (2 * (m + 1) + 1)) := by
    intro m
    induction m with
    | zero =>
      have h2_arg : (1 - ((2 : ℕ) : ℤ) : ℂ) + ((2 % 2 : ℕ) : ℂ) = (-1 : ℂ) := by norm_num
      have h3_arg : (1 - ((3 : ℕ) : ℤ) : ℂ) + ((3 % 2 : ℕ) : ℂ) = (-1 : ℂ) := by norm_num
      have hne_m1 : Complex.Gammaℝ (-1) ≠ 0 := by rw [gammaℝ_neg_one]; exact neg_ne_zero.mpr hpiC
      have hG2 : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
        rw [Complex.Gammaℝ_def]; simp [Complex.cpow_neg_one]
      have hG4 : Complex.Gammaℝ 4 = (Real.pi : ℂ)⁻¹ ^ 2 := by
        rw [show (4 : ℂ) = 2 + 2 by norm_num, gammaℝ_add_two (by norm_num), hG2]
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      refine ⟨⟨by convert hne_m1 using 2, ?_⟩, ⟨by convert hne_m1 using 2, ?_⟩⟩
      · simp only [Nat.zero_add, mul_one, h2_arg, show ((2 : ℕ) : ℂ) + ((2 % 2 : ℕ) : ℂ) = 2 by norm_num,
          hG2, gammaℝ_neg_one, norm_div, norm_inv, norm_neg, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        norm_num; field_simp [Real.pi_ne_zero]
      · simp only [Nat.zero_add, mul_one, h3_arg, show ((3 : ℕ) : ℂ) + ((3 % 2 : ℕ) : ℂ) = 4 by norm_num,
          hG4, gammaℝ_neg_one, norm_div, norm_pow, norm_inv, norm_neg, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        norm_num; field_simp [Real.pi_ne_zero]; norm_num
    | succ m ih =>
      obtain ⟨⟨hne_even, hnorm_even⟩, ⟨hne_odd, hnorm_odd⟩⟩ := ih
      have hmod_e : 2 * (m + 1 + 1) % 2 = 0 := by omega
      have hmod_e' : 2 * (m + 1) % 2 = 0 := by omega
      have hmod_o : (2 * (m + 1 + 1) + 1) % 2 = 1 := by omega
      have hmod_o' : (2 * (m + 1) + 1) % 2 = 1 := by omega
      have hden_rel : Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ)) =
          ((1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) / (2 * (Real.pi : ℂ))) *
            Complex.Gammaℝ (1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) := by
        have hstep := gammaℝ_add_two (z := 1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) (by
          intro h; have := congrArg Complex.re h; simp at this; linarith)
        rw [show (1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) + 2 = 1 - ((2 * (m + 1) : ℕ) : ℂ) by
          push_cast; ring] at hstep
        exact hstep
      have hne_prev : Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ)) ≠ 0 := by
        simpa [hmod_e'] using hne_even
      have hne_new : Complex.Gammaℝ (1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) ≠ 0 := fun h0 ↦
        hne_prev (by rw [hden_rel, h0, mul_zero])
      have hfac_ne : (1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hinv_den : (Complex.Gammaℝ (1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)))⁻¹ =
          ((1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) / (2 * (Real.pi : ℂ))) *
            (Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ)))⁻¹ := by
        rw [hden_rel, mul_inv, mul_inv_cancel_left₀ (div_ne_zero hfac_ne hpiC)]
      have hnorm_fac : ‖(1 - ((2 * (m + 1 + 1) : ℕ) : ℂ))‖ = (2 * (m + 1) + 1 : ℝ) := by
        have : (1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) = -(((2 * (m + 1) + 1 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      constructor
      · refine ⟨by simpa [hmod_e] using hne_new, ?_⟩
        have hnum_rel : Complex.Gammaℝ ((2 * (m + 1 + 1) : ℕ) : ℂ) =
            (((2 * (m + 1) : ℕ) : ℂ) / (2 * (Real.pi : ℂ))) *
              Complex.Gammaℝ ((2 * (m + 1) : ℕ) : ℂ) := by
          have hstep := gammaℝ_add_two (z := ((2 * (m + 1) : ℕ) : ℂ))
            (Nat.cast_ne_zero.mpr (by omega))
          rw [show ((2 * (m + 1) : ℕ) : ℂ) + 2 = ((2 * (m + 1 + 1) : ℕ) : ℂ) by push_cast; ring] at hstep
          exact hstep
        simp only [hmod_e, Nat.cast_zero, add_zero, Int.cast_natCast]
        rw [div_eq_mul_inv, hnum_rel, hinv_den]
        have hrearr :
            ((((2 * (m + 1) : ℕ) : ℂ) / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ ((2 * (m + 1) : ℕ) : ℂ)) *
              (((1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) / (2 * (Real.pi : ℂ))) *
                (Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ)))⁻¹) =
            (((2 * (m + 1) : ℕ) : ℂ) / (2 * (Real.pi : ℂ))) *
              ((1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) / (2 * (Real.pi : ℂ))) *
              (Complex.Gammaℝ ((2 * (m + 1) : ℕ) : ℂ) / Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ))) := by
          rw [div_eq_mul_inv]; ring
        rw [hrearr, norm_mul, norm_mul, norm_div, norm_div, hnorm_fac]
        have heven' : ‖Complex.Gammaℝ ((2 * (m + 1) : ℕ) : ℂ) /
              Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ))‖ =
            2 * ((2 * (m + 1) - 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * (m + 1)) := by
          simpa [hmod_e'] using hnorm_even
        rw [heven', Complex.norm_natCast, show ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]]
        have hfac_eq : ((2 * (m + 1 + 1) - 1).factorial : ℝ) =
            (2 * (m + 1) + 1 : ℝ) * ((2 * (m + 1) : ℕ) : ℝ) * ((2 * (m + 1) - 1).factorial : ℝ) := by
          have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 1 + 1 := by omega
          rw [h1, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))]
          push_cast; ring
        rw [hfac_eq, show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, pow_add, sq]
        field_simp [hpi_pos.ne']
      · have harg_o : (1 - ((2 * (m + 1 + 1) + 1 : ℕ) : ℤ) : ℂ) +
            (((2 * (m + 1 + 1) + 1) % 2 : ℕ) : ℂ) = 1 - ((2 * (m + 1 + 1) : ℕ) : ℂ) := by
          rw [hmod_o]; push_cast; ring
        refine ⟨by rw [harg_o]; exact hne_new, ?_⟩
        have hnum_rel : Complex.Gammaℝ (((2 * (m + 1 + 1) + 1 : ℕ) : ℂ) + 1) =
            ((((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) / (2 * (Real.pi : ℂ))) *
              Complex.Gammaℝ (((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) := by
          have hstep := gammaℝ_add_two (z := ((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) (by
            intro h; have := congrArg Complex.re h; simp at this; linarith)
          rw [show (((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) + 2 = ((2 * (m + 1 + 1) + 1 : ℕ) : ℂ) + 1 by
            push_cast; ring] at hstep
          exact hstep
        rw [harg_o, hmod_o, Nat.cast_one, div_eq_mul_inv, hnum_rel, hinv_den]
        have hrearr :
            (((((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) / (2 * (Real.pi : ℂ))) *
                Complex.Gammaℝ (((2 * (m + 1) + 1 : ℕ) : ℂ) + 1)) *
              (((1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) / (2 * (Real.pi : ℂ))) *
                (Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ)))⁻¹) =
            ((((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) / (2 * (Real.pi : ℂ))) *
              ((1 - ((2 * (m + 1 + 1) : ℕ) : ℂ)) / (2 * (Real.pi : ℂ))) *
              (Complex.Gammaℝ (((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) /
                Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ))) := by
          rw [div_eq_mul_inv]; ring
        rw [hrearr, norm_mul, norm_mul, norm_div, norm_div, hnorm_fac]
        have hodd' : ‖Complex.Gammaℝ (((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) /
              Complex.Gammaℝ (1 - ((2 * (m + 1) : ℕ) : ℂ))‖ =
            2 * ((2 * (m + 1)).factorial : ℝ) / (2 * Real.pi) ^ (2 * (m + 1) + 1) := by
          convert hnorm_odd using 2
          congr 2
          · rw [hmod_o']; norm_num
          · rw [hmod_o']; push_cast; ring
        rw [hodd', show ‖(((2 * (m + 1) + 1 : ℕ) : ℂ) + 1)‖ = (2 * (m + 1) + 2 : ℝ) by
          rw [show (((2 * (m + 1) + 1 : ℕ) : ℂ) + 1) = ((2 * (m + 1) + 2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)],
          show ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi by
            rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]]
        have hfac_eq : ((2 * (m + 1 + 1)).factorial : ℝ) =
            (2 * (m + 1) + 2 : ℝ) * (2 * (m + 1) + 1 : ℝ) * ((2 * (m + 1)).factorial : ℝ) := by
          have h1 : 2 * (m + 1 + 1) = (2 * (m + 1) + 1) + 1 := by omega
          rw [h1, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        rw [hfac_eq]
        conv_rhs => rw [show 2 * (m + 1 + 1) + 1 = (2 * (m + 1) + 1) + 2 by omega, pow_add, sq]
        field_simp [hpi_pos.ne']
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simpa [two_mul] using (hmain m').1
  · have hm : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simpa using (hmain m').2

/-- Elementary telescoping bound `∑_{m=1}^K 1/m^2 ≤ 2`. -/
private lemma sum_Icc_sq_inv_le_two (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ 2)⁻¹) ≤ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · norm_num
    · -- Prove the stronger invariant `∑_{m=1}^K 1/m^2 ≤ 2 - 1/K`
      suffices hstrong : ∀ N : ℕ, 1 ≤ N →
          ∑ m ∈ Finset.Icc 1 N, (((m : ℝ) ^ 2)⁻¹) ≤ 2 - (N : ℝ)⁻¹ by
        have hpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
        linarith [hstrong (K + 1) (by omega)]
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ n hn ihn =>
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hstep : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          have hsub : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ := by
            push_cast; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
          rw [hsub, inv_le_inv₀ (by positivity) (by positivity), sq]
          push_cast; nlinarith
        linarith

/-- Elementary upper bound `∑' I : Ideal (𝓞 F), ((Ideal.absNorm I : ℝ) ^ 2)⁻¹ ≤ 2 ^ [F : ℚ]`. -/
private lemma tsum_absNorm_sq_inv_le_two_pow (F : Type) [Field F] [NumberField F] :
    (∑' I : Ideal (𝓞 F), ((Ideal.absNorm I : ℝ) ^ 2)⁻¹) ≤ (2 : ℝ) ^ Module.finrank ℚ F := by
  classical
  have hsum : Summable (fun I : Ideal (𝓞 F) ↦ ((Ideal.absNorm I : ℝ) ^ 2)⁻¹) := by
    simpa [Real.rpow_two] using
      (GroundTheory.Global.summable_absNorm_rpow_inv (K := F) (by norm_num : (1 : ℝ) < 2))
  refine le_of_tendsto hsum.hasSum (Filter.eventually_atTop.mpr ⟨∅, fun T _ ↦ ?_⟩)
  -- Discard `⊥` (whose term is `0`)
  let T₀ : Finset (Ideal (𝓞 F)) := T.filter (· ≠ ⊥)
  have hT_eq : ∑ I ∈ T, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹ = ∑ I ∈ T₀, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hIT hnot ↦ ?_
    have hbot : I = ⊥ := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hIT, hne⟩)
    simp [hbot]
  rw [hT_eq]
  let B : ℕ := T₀.sup Ideal.absNorm
  let S : Finset (HeightOneSpectrum (𝓞 F)) :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 F) B).toFinset
  let M : ℕ := T₀.sup fun I ↦ S.sup fun v ↦ multiplicity v.asIdeal I
  -- Each `I ∈ T₀` factors into `∏ v ∈ S, v.asIdeal ^ (multiplicity v.asIdeal I)`
  have hfac_I : ∀ I ∈ T₀, I = ∏ v ∈ S, v.asIdeal ^ (multiplicity v.asIdeal I) := by
    intro I hI
    have hIne : I ≠ ⊥ := (Finset.mem_filter.mp hI).2
    have hprod := Ideal.finprod_heightOneSpectrum_pow_multiplicity hIne
    conv_lhs => rw [← hprod]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    intro v hv
    rw [Function.mem_mulSupport] at hv
    have hv_pos : 0 < multiplicity v.asIdeal I := Nat.pos_of_ne_zero fun h0 ↦ hv (by simp [h0])
    have hdvd : v.asIdeal ∣ I := by
      have hfin : (Function.mulSupport fun w : HeightOneSpectrum (𝓞 F) ↦
          w.asIdeal ^ multiplicity w.asIdeal I).Finite := by
        simpa [Function.HasFiniteMulSupport, HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity hIne] using
          Ideal.hasFiniteMulSupport hIne
      have hdvd_pow : v.asIdeal ^ multiplicity v.asIdeal I ∣
          ∏ᶠ w : HeightOneSpectrum (𝓞 F), w.asIdeal ^ multiplicity w.asIdeal I := by
        rw [finprod_eq_prod _ hfin]
        exact Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.mpr hv)
      rw [hprod] at hdvd_pow
      exact (dvd_pow_self v.asIdeal hv_pos.ne').trans hdvd_pow
    rw [SetLike.mem_coe, Set.Finite.mem_toFinset]
    have hIpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hIne)
    exact (Nat.le_of_dvd hIpos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))).trans
      (Finset.le_sup (f := Ideal.absNorm) hI)
  -- Injection `T₀ → (S → Fin (M + 1))`
  let φ : T₀ → (S → Fin (M + 1)) := fun I v ↦
    ⟨multiplicity v.1.asIdeal I.1, Nat.lt_succ_of_le <|
      (Finset.le_sup (f := fun w : HeightOneSpectrum (𝓞 F) ↦ multiplicity w.asIdeal I.1) v.2).trans
        (Finset.le_sup (f := fun J ↦ S.sup fun w ↦ multiplicity w.asIdeal J) I.2)⟩
  have hφ_inj : Function.Injective φ := fun I₁ I₂ h ↦ Subtype.ext <| by
    rw [hfac_I I₁.1 I₁.2, hfac_I I₂.1 I₂.2]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hv_eq : multiplicity v.asIdeal I₁.1 = multiplicity v.asIdeal I₂.1 :=
      congrArg Fin.val (congrFun h ⟨v, hv⟩)
    rw [hv_eq]
  have hstep1 : ∑ I ∈ T₀, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹ ≤
      ∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹)⁻¹ := by
    calc ∑ I ∈ T₀, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹
        = ∑ I : T₀, ∏ v : S, (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ (φ I v : ℕ) := by
          rw [← Finset.sum_coe_sort]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          conv_lhs => rw [hfac_I I.1 I.2]
          rw [map_prod, ← Finset.prod_coe_sort S, Nat.cast_prod, ← Finset.prod_pow,
            ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          rw [map_pow, Nat.cast_pow, ← pow_mul, mul_comm, pow_mul, inv_pow]
      _ ≤ ∑ f : S → Fin (M + 1), ∏ v : S, (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ (f v : ℕ) := by
          have himg : (∑ I : T₀, ∏ v : S, (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ (φ I v : ℕ)) =
              ∑ f ∈ Finset.univ.image φ, ∏ v : S, (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ (f v : ℕ) :=
            (Finset.sum_image (f := fun f : S → Fin (M + 1) ↦
                ∏ v : S, (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ (f v : ℕ))
              (g := φ) (fun _ _ _ _ h ↦ hφ_inj h)).symm
          rw [himg]
          exact Finset.sum_le_univ_sum_of_nonneg fun f ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
      _ = ∏ v : S, ∑ j : Fin (M + 1), (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ (j : ℕ) :=
          (Fintype.prod_sum (fun (v : S) (j : Fin (M + 1)) ↦
            (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ (j : ℕ))).symm
      _ ≤ ∏ v : S, (1 - ((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹)⁻¹ := by
          gcongr with v _
          have hN2 : (2 : ℝ) ≤ (Ideal.absNorm v.1.asIdeal : ℝ) := by
            have h0 := Ideal.absNorm_eq_zero_iff.not.mpr v.1.ne_bot
            have h1 := Ideal.absNorm_eq_one_iff.not.mpr v.1.isMaximal.ne_top
            exact_mod_cast (by omega : 2 ≤ Ideal.absNorm v.1.asIdeal)
          have hr_lt : ((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹ < 1 :=
            inv_lt_one_of_one_lt₀ (by nlinarith)
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ (((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) ^ j),
            geom_sum_eq hr_lt.ne]
          have hneg : 0 < 1 - ((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹ := sub_pos.mpr hr_lt
          rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hneg, inv_mul_cancel₀ hneg.ne']
          linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((Ideal.absNorm v.1.asIdeal : ℝ) ^ 2)⁻¹) (M + 1)]
      _ = ∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹)⁻¹ :=
          Finset.prod_coe_sort S (fun v ↦ (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹)⁻¹)
  -- Group `S` by the underlying rational prime `p_of v := Nat.minFac (Ideal.absNorm v.asIdeal)`
  let p_of : HeightOneSpectrum (𝓞 F) → ℕ := fun v ↦ Nat.minFac (Ideal.absNorm v.asIdeal)
  have hp_prime : ∀ v : HeightOneSpectrum (𝓞 F), (p_of v).Prime := fun v ↦
    Nat.minFac_prime (Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top)
  have hp_mem : ∀ v : HeightOneSpectrum (𝓞 F), (p_of v : 𝓞 F) ∈ v.asIdeal := fun v ↦ by
    have hdvd : p_of v ∣ Ideal.absNorm v.asIdeal := Nat.minFac_dvd _
    have hsp : (Ideal.absNorm v.asIdeal : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
    have hfac := dvd_iff_exists_eq_mul_right.mp hdvd
    obtain ⟨c, hc⟩ := hfac
    rw [hc, Nat.cast_mul] at hsp
    rcases v.isPrime.mem_or_mem hsp with h1 | h2
    · exact h1
    · -- Actually `v.asIdeal ∩ ℤ = (p)`, so `p_of v = p` directly!
      have hunder_p : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
      have hunder_ne : v.asIdeal.under ℤ ≠ ⊥ := by
        intro hbot
        have hmemZ : (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal.under ℤ := by
          change algebraMap ℤ (𝓞 F) (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal
          simpa using Ideal.absNorm_mem v.asIdeal
        rw [hbot, Ideal.mem_bot] at hmemZ
        exact Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot (Int.natCast_eq_zero.mp hmemZ)
      obtain ⟨p, hp_gen⟩ := IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)
      have hp_primeZ : Prime p := by
        have hp_ne : p ≠ 0 := fun h0 ↦ hunder_ne (by simp [hp_gen, h0])
        rw [hp_gen] at hunder_p
        exact (Ideal.span_singleton_prime hp_ne).mp hunder_p
      have hp_nat_prime : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp_primeZ
      have : Fact p.natAbs.Prime := ⟨hp_nat_prime⟩
      have hspan_eq : Ideal.span {(p.natAbs : ℤ)} = v.asIdeal.under ℤ := by
        rw [hp_gen, Ideal.span_singleton_eq_span_singleton]
        exact Int.associated_natAbs p |>.symm
      have : v.asIdeal.LiesOver (Ideal.span {(p.natAbs : ℤ)}) := ⟨hspan_eq⟩
      have : v.asIdeal.IsMaximal := v.isMaximal
      have hN_eq : Ideal.absNorm v.asIdeal = p.natAbs ^ v.asIdeal.inertiaDeg ℤ :=
        (Ideal.pow_inertiaDeg p.natAbs v.asIdeal).symm
      have hmin_eq : p_of v = p.natAbs := by
        have hdv : p_of v ∣ p.natAbs ^ v.asIdeal.inertiaDeg ℤ := hN_eq ▸ Nat.minFac_dvd _
        exact (Nat.prime_dvd_prime_iff_eq (hp_prime v) hp_nat_prime).mp
          ((hp_prime v).dvd_of_dvd_pow hdv)
      rw [hmin_eq]
      have hmemZ : (p.natAbs : ℤ) ∈ v.asIdeal.under ℤ := by
        rw [← hspan_eq]; exact Ideal.mem_span_singleton_self _
      change algebraMap ℤ (𝓞 F) (p.natAbs : ℤ) ∈ v.asIdeal at hmemZ
      simpa using hmemZ
  let P : Finset ℕ := S.image p_of
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp; exact hp_prime v
  have hfiber_card : ∀ p ∈ P, (S.filter fun v ↦ p_of v = p).card ≤ Module.finrank ℚ F := by
    intro p hp
    have hp_pr := hP_prime p hp
    let A := S.filter fun v ↦ p_of v = p
    have hdvd : ∏ v ∈ A, v.asIdeal ∣ Ideal.span {(p : 𝓞 F)} := by
      refine Finset.prod_dvd_of_coprime (fun v _ w _ hne ↦ ?_) (fun v hv ↦ ?_)
      · exact Ideal.isCoprime_iff_sup_eq.mpr
          (v.isMaximal.coprime_of_ne w.isMaximal (mt HeightOneSpectrum.ext hne))
      · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        have heq : p_of v = p := (Finset.mem_filter.mp hv).2
        exact heq ▸ hp_mem v
    have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rw [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hnorm_dvd
    have hle_pow : p ^ A.card ≤ p ^ Module.finrank ℚ F := by
      calc p ^ A.card = ∏ _v ∈ A, p := by rw [Finset.prod_const]
        _ ≤ ∏ v ∈ A, Ideal.absNorm v.asIdeal :=
            Finset.prod_le_prod fun v hv ↦ by
              have heq : p_of v = p := (Finset.mem_filter.mp hv).2
              exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))
                (heq ▸ Nat.minFac_dvd _)
        _ ≤ p ^ Module.finrank ℚ F := Nat.le_of_dvd (pow_pos hp_pr.pos _) hnorm_dvd
    exact (Nat.pow_le_pow_iff_right hp_pr.one_lt).mp hle_pow
  have hstep2 : ∏ v ∈ S, (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹)⁻¹ ≤
      (∏ p ∈ P, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹) ^ Module.finrank ℚ F := by
    rw [← Finset.prod_pow, ← Finset.prod_fiberwise_of_maps_to (g := p_of) (fun v hv ↦ Finset.mem_image_of_mem _ hv)]
    gcongr with p hp
    · intro p _
      exact Finset.prod_nonneg fun v _ ↦ by
        have hN2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
          have h0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
          have h1 := Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top
          exact_mod_cast (by omega : 2 ≤ Ideal.absNorm v.asIdeal)
        exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith)))
    · have hp_pr := hP_prime p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_fac_ge1 : (1 : ℝ) ≤ (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ :=
        (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith)))).mpr
          (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)])
      calc ∏ v ∈ S.filter (fun v ↦ p_of v = p), (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ 2)⁻¹)⁻¹
          ≤ ∏ _v ∈ S.filter (fun v ↦ p_of v = p), (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ := by
            gcongr with v hv
            · intro v _
              have hN2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
                have h0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
                have h1 := Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top
                exact_mod_cast (by omega : 2 ≤ Ideal.absNorm v.asIdeal)
              exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith)))
            · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))
            · have heq : p_of v = p := (Finset.mem_filter.mp hv).2
              have hdvd : p ∣ Ideal.absNorm v.asIdeal := by
                rw [← heq]; exact Nat.minFac_dvd _
              exact Nat.le_of_dvd
                (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) hdvd
        _ = ((1 - ((p : ℝ) ^ 2)⁻¹)⁻¹) ^ (S.filter (fun v ↦ p_of v = p)).card := Finset.prod_const _
        _ ≤ ((1 - ((p : ℝ) ^ 2)⁻¹)⁻¹) ^ Module.finrank ℚ F :=
            pow_le_pow_right₀ hp_fac_ge1 (hfiber_card p hp)
  have hstep3 : ∏ p ∈ P, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹ ≤ 2 := by
    -- Truncated geometric series at `K` expand to distinct integers in `Icc 1 N_K`, hence `≤ 2`
    have htend : Filter.Tendsto (fun K : ℕ ↦ ∏ p ∈ P, ∑ j ∈ Finset.range K, (((p : ℝ) ^ 2)⁻¹) ^ j)
        Filter.atTop (nhds (∏ p ∈ P, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹)) := by
      have htend_gen : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
          Filter.Tendsto (fun K : ℕ ↦ ∏ p ∈ Q, ∑ j ∈ Finset.range K, (((p : ℝ) ^ 2)⁻¹) ^ j)
            Filter.atTop (nhds (∏ p ∈ Q, (1 - ((p : ℝ) ^ 2)⁻¹)⁻¹)) := fun Q ↦ by
        induction Q using Finset.induction_on with
        | empty => intro _; simp
        | insert a s has ih =>
          intro hQ
          have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hQ a (Finset.mem_insert_self a s)).two_le
          have h1 : Filter.Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K, (((a : ℝ) ^ 2)⁻¹) ^ j)
              Filter.atTop (nhds ((1 - ((a : ℝ) ^ 2)⁻¹)⁻¹)) :=
            (hasSum_geometric_of_lt_one (by positivity)
              (inv_lt_one_of_one_lt₀ (by nlinarith))).tendsto_sum_nat
          have h2 := ih (fun p hp ↦ hQ p (Finset.mem_insert_of_mem hp))
          simpa only [Finset.prod_insert has] using h1.mul h2
      exact htend_gen P hP_prime
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    let N_K : ℕ := ∏ p ∈ P, p ^ K
    let ψ : (P → Fin K) → ℕ := fun f ↦ ∏ p : P, (p : ℕ) ^ (f p : ℕ)
    have hψ_inj : Function.Injective ψ := fun f₁ f₂ h ↦ funext fun p ↦ Fin.ext <| by
      have hp_pr := hP_prime p.1 p.2
      have hfac := congrArg (fun n : ℕ ↦ n.factorization p.1) h
      have hcalc : ∀ f : P → Fin K, (ψ f).factorization p.1 = (f p : ℕ) := fun f ↦ by
        dsimp only [ψ]
        rw [Nat.factorization_prod (fun q _ ↦ pow_ne_zero _ (hP_prime q.1 q.2).ne_zero),
          Finset.sum_apply']
        rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, hp_pr.factorization_self, smul_eq_mul, mul_one]
        · intro q _ hqp
          rw [Nat.factorization_pow, Finsupp.smul_apply, (hP_prime q.1 q.2).factorization,
            Finsupp.single_apply, ite_eq_right (mt Subtype.ext hqp), smul_zero]
        · simp
      rw [hcalc f₁, hcalc f₂] at hfac
      exact hfac
    have hψ_mem : ∀ f : P → Fin K, ψ f ∈ Finset.Icc 1 N_K := fun f ↦ by
      rw [Finset.mem_Icc]
      refine ⟨Finset.prod_pos (s := Finset.univ) fun (p : P) _ ↦ pow_pos (hP_prime p.1 p.2).pos _, ?_⟩
      dsimp only [ψ, N_K]
      rw [← Finset.prod_coe_sort P]
      exact Finset.prod_le_prod fun p _ ↦ Nat.pow_le_pow_right (hP_prime p.1 p.2).pos (f p).isLt.le
    calc ∏ p ∈ P, ∑ j ∈ Finset.range K, (((p : ℝ) ^ 2)⁻¹) ^ j
        = ∏ p : P, ∑ j : Fin K, (((p.1 : ℝ) ^ 2)⁻¹) ^ (j : ℕ) := by
          rw [← Finset.prod_coe_sort P]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          exact (Fin.sum_univ_eq_sum_range (fun j ↦ (((p.1 : ℝ) ^ 2)⁻¹) ^ j) K).symm
      _ = ∑ f : P → Fin K, ∏ p : P, (((p.1 : ℝ) ^ 2)⁻¹) ^ (f p : ℕ) := Fintype.prod_sum _
      _ = ∑ f : P → Fin K, ((ψ f : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          dsimp only [ψ]
          rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun p _ ↦ ?_
          rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul, inv_pow]
      _ = ∑ m ∈ Finset.univ.image ψ, ((m : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) (g := ψ)
            (fun _ _ _ _ h ↦ hψ_inj h)).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 N_K, ((m : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun f _ ↦ hψ_mem f) (fun _ _ _ ↦ by positivity)
      _ ≤ 2 := sum_Icc_sq_inv_le_two N_K
  exact hstep1.trans (hstep2.trans (pow_le_pow_left₀ (Finset.prod_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith)))) hstep3 _))

private lemma alpoge_infiniteParams_of_quad {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (χ : NumberField.HeckeCharacter (𝓞 F) F)
    (hfin : HeckeCharacterIsFiniteOrder χ) (w : InfinitePlace F) :
    (New.Tower.toAlpogeHecke χ hfin).infiniteTau w = 0 ∧
    (New.Tower.toAlpogeHecke χ hfin).infiniteWeight w =
      (((New.Tower.toTauCetiHecke χ hfin).infinityType.realParity
        ⟨w, IsTotallyReal.isReal w⟩).val : ℤ) := by
  classical
  have hw : w.IsReal := IsTotallyReal.isReal w
  let χa := New.Tower.toAlpogeHecke χ hfin
  obtain ⟨m, hm_pos, hm_pow⟩ := id hfin
  have hτ : χa.infiniteTau w = 0 := by
    by_contra hne
    let r : ℝ := Real.exp (Real.pi / (m * χa.infiniteTau w))
    have hr_pos : 0 < r := Real.exp_pos _
    obtain ⟨a₀, ha_val⟩ :=
      InfinitePlace.Completion.surjective_extensionEmbeddingOfIsReal hw r
    have ha0 : a₀ ≠ 0 := fun h0 ↦ hr_pos.ne' (by rw [← ha_val, h0, map_zero])
    let a : w.Completionˣ := Units.mk0 a₀ ha0
    have ha_ext : InfinitePlace.Completion.extensionEmbedding w (a : w.Completion) = (r : ℂ) := by
      dsimp only [a]
      rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw, Units.val_mk0, ha_val]
    have ha_norm : ‖(a : w.Completion)‖ = r := by
      have h1 := ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
        hw).norm_map_of_map_zero (map_zero _) (a : w.Completion)).symm
      dsimp only [a] at h1
      rw [Real.norm_eq_abs, Units.val_mk0, ha_val, abs_of_pos hr_pos] at h1
      exact h1
    have hinf := χa.infiniteComponent_eq w a
    have hmult : w.mult = 1 := by rw [InfinitePlace.mult, ite_eq_left hw]
    rw [ha_ext, ha_norm, hmult, pow_one, div_self (ofReal_ne_zero.mpr hr_pos.ne'),
      one_zpow, one_mul] at hinf
    have hpow : (χa.infiniteComponent w a : ℂ) ^ m = 1 := by
      rw [← Circle.coe_pow]
      change ((χa.toIdele (GroundTheory.Global.IdeleGroup.infiniteEmbedding w a) ^ m : Circle) : ℂ) = 1
      rw [← map_pow]
      change (((New.Tower.toAlpogeHecke χ hfin).toIdele
        ((GroundTheory.Global.IdeleGroup.infiniteEmbedding w a) ^ m) : Circle) : ℂ) = 1
      rw [New.Tower.coe_toAlpogeHecke_toIdele, map_pow (QuotientGroup.mk' _), map_pow]
      exact hm_pow _
    rw [hinf] at hpow
    have hexp : ((r : ℂ) ^ ((χa.infiniteTau w : ℂ) * I)) ^ m = -1 := by
      rw [show (r : ℂ) = Complex.exp ((Real.pi / (m * χa.infiniteTau w) : ℝ) : ℂ) by
        simp [r, Complex.ofReal_exp]]
      rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
      · rw [← Complex.exp_natCast_mul]
        have harg : (m : ℂ) * (((Real.pi / (m * χa.infiniteTau w) : ℝ) : ℂ) *
            ((χa.infiniteTau w : ℂ) * I)) = (Real.pi : ℂ) * I := by
          have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          have hτ' : (χa.infiniteTau w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hne
          push_cast; field_simp [hm', hτ']
        rw [harg, Complex.exp_pi_mul_I]
      · rw [Complex.ofReal_im]; linarith [Real.pi_pos]
      · rw [Complex.ofReal_im]; linarith [Real.pi_pos]
    rw [hexp] at hpow; norm_num at hpow
  refine ⟨hτ, ?_⟩
  have hinf := χa.infiniteComponent_eq w (-1)
  have hmult : w.mult = 1 := by rw [InfinitePlace.mult, ite_eq_left hw]
  rw [show InfinitePlace.Completion.extensionEmbedding w ((-1 : w.Completionˣ) : w.Completion) = -1 by simp,
    show ‖((-1 : w.Completionˣ) : w.Completion)‖ = 1 by simp,
    hmult, pow_one, hτ, ofReal_zero, zero_mul, cpow_zero, ofReal_one, div_one, mul_one] at hinf
  have hval : (χa.infiniteComponent w (-1) : ℂ) =
      ((-1 : ℂ) ^ (((New.Tower.toTauCetiHecke χ hfin).infinityType.realParity ⟨w, hw⟩).val)) := by
    rw [χa.infiniteComponent_apply]
    change (((New.Tower.toAlpogeHecke χ hfin).toIdele
      (GroundTheory.Global.IdeleGroup.infiniteEmbedding w (-1)) : Circle) : ℂ) = _
    rw [New.Tower.coe_toAlpogeHecke_toIdele]
    have hneg1 : (GroundTheory.Global.IdeleGroup.infiniteEmbedding w (-1) :
        NumberField.IdeleGroup (𝓞 F) F) = NumberField.IdeleGroup.ofCompletion (𝓞 F) F w (-1) := by
      ext <;> rfl
    rw [hneg1]
    have htc := TauCeti.GlobalNumberFields.HeckeCharacter.coe_infiniteComponent_neg_one
      (New.Tower.toTauCetiHecke χ hfin) ⟨w, hw⟩
    rw [TauCeti.GlobalNumberFields.HeckeCharacter.infiniteComponent_apply,
      New.Tower.coe_toTauCetiHecke_apply] at htc
    exact htc
  have heq : (-1 : ℂ) ^ (χa.infiniteWeight w) =
      (-1 : ℂ) ^ (((New.Tower.toTauCetiHecke χ hfin).infinityType.realParity ⟨w, hw⟩).val) :=
    hinf.symm.trans hval
  have ⟨hw0, hw2⟩ := χa.infiniteWeight_of_isReal hw
  have hε2 := ZMod.val_lt ((New.Tower.toTauCetiHecke χ hfin).infinityType.realParity ⟨w, hw⟩)
  generalize ((New.Tower.toTauCetiHecke χ hfin).infinityType.realParity ⟨w, hw⟩).val = k at heq hε2
  rcases (show χa.infiniteWeight w = 0 ∨ χa.infiniteWeight w = 1 by omega) with h0 | h1 <;>
    rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
  · rw [h0, hk0]; rfl
  · rw [h0, hk1] at heq; norm_num at heq
  · rw [h1, hk0] at heq; norm_num at heq
  · rw [h1, hk1]; rfl

/-- **Unconditional `HeckeFunctionalEqBoundAt`** for `cmQuadChar E ^ n` (`n ≥ 2`) over `F = E⁺`
for every CM field `E` with `[New.HasPrimitiveRoot5040 E]`. -/
theorem heckeFunctionalEqBoundAt_cmQuadChar_pow (E : Type) [Field E] [NumberField E] [IsCMField E]
    [New.HasPrimitiveRoot5040 E] (n : ℕ) (hn : 2 ≤ n) :
    HeckeFunctionalEqBoundAt (maximalRealSubfield E) (cmQuadChar E ^ n)
      (cmQuadChar_pow_isFiniteOrder E n) n := by
  classical
  let F := maximalRealSubfield E
  let χ := cmQuadChar E ^ n
  let hfin := cmQuadChar_pow_isFiniteOrder E n
  let χa := New.Tower.toAlpogeHecke χ hfin
  -- 1. `χa⁻¹ = χa` (self-dual quadratic character) and `‖χa.rootNumber‖ = 1`
  have hinv_eq : χa⁻¹ = χa := by
    ext c
    change (((New.Tower.toAlpogeHecke χ hfin c)⁻¹ : Circle) : ℂ) = _
    rw [Circle.coe_inv_eq_conj, New.Tower.coe_toAlpogeHecke_apply,
      ← Complex.inv_eq_conj (New.Tower.norm_eq_one_of_isFiniteOrder hfin _)]
    have hsq : χ (New.Tower.alpogeIdeleClassEquiv F c) ^ 2 = 1 := cmQuadChar_pow_sq_eq_one E n _
    rcases sq_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num
  have hroot_norm : ‖χa.rootNumber‖ = 1 := by
    have hmul : χa.rootNumber * χa.rootNumber = 1 := by
      conv_lhs => arg 2; rw [← hinv_eq]
      exact χa.rootNumber_mul_rootNumber_inv
    have hsq : ‖χa.rootNumber‖ ^ 2 = 1 := by rw [← norm_pow, sq, hmul, norm_one]
    nlinarith [norm_nonneg χa.rootNumber]
  -- 2. `χ` is everywhere unramified → `χa.conductor = ⊤` → `discrNormConductor = |disc F|`
  have hunram_all : ∀ v : HeightOneSpectrum (𝓞 F), χ.IsUnramifiedAt v := fun v ↦ by
    have h1 := cmQuadChar_isUnramifiedAt_of_isUnramifiedIn E v
      (isUnramifiedIn_of_hasPrimitiveRoot5040 E v)
    rw [NumberField.HeckeCharacter.isUnramifiedAt_iff] at h1 ⊢
    intro u
    have hu_unit : IsUnit ((u : v.adicCompletionIntegers F) : v.adicCompletion F) :=
      IsUnit.map (v.adicCompletionIntegers F).subtype u.isUnit
    have h1u := h1 u
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      MonoidHom.comp_apply, MonoidHom.coe_toHomUnits, MulChar.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, dite_eq_left hu_unit] at h1u ⊢
    change cmQuadChar E _ = 1 at h1u
    change (cmQuadChar E ^ n) _ = 1
    rw [ContinuousMonoidHom.pow_apply, h1u, one_pow]
  have hcond_top : χa.conductor = ⊤ := by
    by_contra hne
    obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal χa.conductor hne
    have hm_ne : m ≠ ⊥ := fun hbot ↦
      χa.conductor_ne_bot (le_bot_iff.mp (hbot ▸ hle))
    let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, hm_ne⟩
    have hdvd : v.asIdeal ∣ χa.conductor := Ideal.dvd_iff_le.mpr hle
    have h0 : χa.coeff v.asIdeal = 0 := GroundTheory.Global.HeckeCharacter.coeff_asIdeal_of_dvd _ hdvd
    have hloc := New.Tower.alpogeCoeff_asIdeal_eq χ hfin v
    rw [ite_eq_left (hunram_all v)] at hloc
    have hlv0 : χ.localValue v = 0 := hloc.symm.trans h0
    obtain ⟨π, hπ⟩ := (Valued.v : Valuation (v.adicCompletion F)
      (WithZero (Multiplicative ℤ))).exists_isUniformizer_of_isCyclic_of_nontrivial
    have hπ0 : (π : v.adicCompletion F) ≠ 0 := fun h0' ↦ by
      have hvp := hπ.val_pos; simp [h0'] at hvp
    rw [(hunram_all v).localValue_eq (π : v.adicCompletion F) hπ] at hlv0
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      MonoidHom.comp_apply, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      dite_eq_left hπ0.isUnit] at hlv0
    exact New.Tower.ne_zero_of_isFiniteOrder hfin _ hlv0
  have hD_eq : χa.discrNormConductor = ((NumberField.discr F).natAbs : ℝ) := by
    rw [GroundTheory.Global.HeckeCharacter.discrNormConductor, hcond_top, Ideal.absNorm_top,
      Nat.cast_one, mul_one]
    rcases Int.natAbs_eq (NumberField.discr F) with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    · have h' : (NumberField.discr F : ℝ) = -((NumberField.discr F).natAbs : ℝ) := by exact_mod_cast h
      conv_lhs => rw [h']
      rw [abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg _)
  -- 3. Identify `χa.infiniteWeight w = (n % 2 : ℤ)` for all `w : InfinitePlace F`
  let k : ℕ := n % 2
  have hwt_all : ∀ w : InfinitePlace F, χa.infiniteTau w = 0 ∧ χa.infiniteWeight w = (k : ℤ) := by
    intro w
    obtain ⟨hτ, hwt⟩ := alpoge_infiniteParams_of_quad χ hfin w
    refine ⟨hτ, ?_⟩
    rw [hwt]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hk0 : k = 0 := by dsimp [k]; omega
      have heven : χ (IdeleClassGroup.ofCompletion (𝓞 F) F w (-1)) = 1 := by
        change (cmQuadChar E ^ (m + m)) _ = 1
        rw [ContinuousMonoidHom.pow_apply, ← two_mul, pow_mul, cmQuadChar_sq_eq_one, one_pow]
      have hp0 := (New.Tower.apply_ofCompletion_neg_one_eq_one_iff_realParity χ hfin
        ⟨w, IsTotallyReal.isReal w⟩).mp heven
      rw [hp0, hk0]; rfl
    · have hk1 : k = 1 := by dsimp [k]; omega
      have hodd : χ (IdeleClassGroup.ofCompletion (𝓞 F) F w (-1)) = -1 := by
        change (cmQuadChar E ^ (2 * m + 1)) _ = -1
        rw [ContinuousMonoidHom.pow_apply, pow_add, pow_one, pow_mul, cmQuadChar_sq_eq_one,
          one_pow, one_mul, cmQuadChar_ofCompletion_neg_one]
      have hp1 := (New.Tower.apply_ofCompletion_neg_one_eq_neg_one_iff_realParity χ hfin
        ⟨w, IsTotallyReal.isReal w⟩).mp hodd
      rw [hp1, hk1]; rfl
  -- 4. Functional equation at `s = 1 - n`
  have hcard_inf : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
    have hc0 : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F
    have hr : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := by
      rw [NumberField.InfinitePlace.nrRealPlaces]
      exact Fintype.card_of_subtype _ fun w ↦ by simp [IsTotallyReal.isReal w]
    omega
  obtain ⟨hγ_one_ne, hγ_ratio⟩ := norm_Gammaℝ_div_Gammaℝ_eq n hn
  have hγ_s_eq : χa.gammaFactor (1 - (n : ℤ) : ℂ) =
      (Complex.Gammaℝ ((1 - (n : ℤ) : ℂ) + (k : ℂ))) ^ Module.finrank ℚ F := by
    rw [GroundTheory.Global.HeckeCharacter.gammaFactor, ← hcard_inf, ← Finset.card_univ,
      ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    obtain ⟨hτ, hwt⟩ := hwt_all w
    simp [GroundTheory.Global.HeckeCharacter.infiniteGamma, IsTotallyReal.isReal w, hτ, hwt]
  have hγ_1s_eq : χa.gammaFactor (n : ℂ) =
      (Complex.Gammaℝ ((n : ℂ) + (k : ℂ))) ^ Module.finrank ℚ F := by
    rw [GroundTheory.Global.HeckeCharacter.gammaFactor, ← hcard_inf, ← Finset.card_univ,
      ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    obtain ⟨hτ, hwt⟩ := hwt_all w
    simp [GroundTheory.Global.HeckeCharacter.infiniteGamma, IsTotallyReal.isReal w, hτ, hwt]
  have h1s_eq : (1 : ℂ) - (1 - (n : ℤ) : ℂ) = (n : ℂ) := by push_cast; ring
  have hγ_s_ne : χa.gammaFactor (1 - (n : ℤ) : ℂ) ≠ 0 := by
    rw [hγ_s_eq]; exact pow_ne_zero _ hγ_one_ne
  have hγ_1s_ne : χa⁻¹.gammaFactor (1 - (1 - (n : ℤ) : ℂ)) ≠ 0 := by
    rw [hinv_eq, h1s_eq]
    exact χa.gammaFactor_ne_zero (by exact_mod_cast (by omega : 0 < n))
  have hfe := χa.continuedLFunction_functional_equation hγ_s_ne hγ_1s_ne
  rw [hinv_eq, h1s_eq] at hfe
  have hn_gt1 : (1 : ℝ) < ((n : ℂ)).re := by
    simp; exact_mod_cast (by omega : 1 < n)
  have hLn_ne : χa.continuedLFunction (n : ℂ) ≠ 0 := by
    rw [χa.continuedLFunction_eq hn_gt1]
    exact χa.LFunction_ne_zero hn_gt1
  -- Nonvanishing at `1 - n`
  have hL1n_ne : New.Tower.heckeLContinued χ hfin (1 - (n : ℤ) : ℂ) ≠ 0 := by
    intro h0
    change χa.continuedLFunction (1 - (n : ℤ) : ℂ) = 0 at h0
    rw [h0, mul_zero] at hfe
    have hrhs_ne : χa.rootNumber *
        ((χa.discrNormConductor : ℂ) ^ ((n : ℂ) / 2) * χa.gammaFactor (n : ℂ) *
          χa.continuedLFunction (n : ℂ)) ≠ 0 :=
      mul_ne_zero (norm_pos_iff.mp (by rw [hroot_norm]; exact zero_lt_one))
        (mul_ne_zero (mul_ne_zero (χa.discrNormConductor_cpow_ne_zero _) (by
          rw [← h1s_eq, ← hinv_eq]; exact hγ_1s_ne)) hLn_ne)
    exact hrhs_ne hfe.symm
  -- Upper bound on `‖L(n, χ)‖ ≤ 2 ^ [F : ℚ]`
  have hLn_le : ‖χa.continuedLFunction (n : ℂ)‖ ≤ (2 : ℝ) ^ Module.finrank ℚ F := by
    rw [χa.continuedLFunction_eq hn_gt1, χa.LFunction_eq_tsum_coeffTerm hn_gt1]
    have hsum2 : Summable (fun I : Ideal (𝓞 F) ↦ ((Ideal.absNorm I : ℝ) ^ 2)⁻¹) := by
      simpa [Real.rpow_two] using
        (GroundTheory.Global.summable_absNorm_rpow_inv (K := F) (by norm_num : (1 : ℝ) < 2))
    refine (norm_tsum_le_tsum_norm (χa.summable_norm_coeffTerm hn_gt1)).trans ?_
    refine (Summable.tsum_le_tsum (fun I ↦ ?_) (χa.summable_norm_coeffTerm hn_gt1) hsum2).trans
      (tsum_absNorm_sq_inv_le_two_pow F)
    refine (χa.norm_coeffTerm_le (s := (n : ℂ)) I).trans ?_
    rw [Complex.natCast_re, Real.rpow_natCast]
    by_cases hI0 : Ideal.absNorm I = 0
    · simp [hI0, show n ≠ 0 by omega]
    · have hI1 : (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hI0
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hI1 hn)
  -- Assemble norm bound from `hfe`
  refine ⟨hL1n_ne, ?_⟩
  have hD_pos : 0 < χa.discrNormConductor := χa.discrNormConductor_pos
  have hD_ge1 : (1 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  have hnorm_fe := congrArg norm hfe
  simp only [norm_mul, hroot_norm, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hD_pos] at hnorm_fe
  have hre1 : ((1 - (n : ℤ) : ℂ) / 2).re = (1 - (n : ℝ)) / 2 := by
    simp [Complex.div_ofNat_re]
  have hre2 : ((n : ℂ) / 2).re = (n : ℝ) / 2 := by
    simp [Complex.div_ofNat_re]
  rw [hre1, hre2] at hnorm_fe
  have hL_norm : ‖New.Tower.heckeLContinued χ hfin (1 - (n : ℤ) : ℂ)‖ =
      χa.discrNormConductor ^ ((n : ℝ) - 1 / 2) *
        (‖χa.gammaFactor (n : ℂ)‖ / ‖χa.gammaFactor (1 - (n : ℤ) : ℂ)‖) *
        ‖χa.continuedLFunction (n : ℂ)‖ := by
    have hD_pow_ne : χa.discrNormConductor ^ ((1 - (n : ℝ)) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hD_pos _).ne'
    have hγ_norm_ne : ‖χa.gammaFactor (1 - (n : ℤ) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hγ_s_ne
    have hdiv : χa.discrNormConductor ^ ((n : ℝ) / 2) /
        χa.discrNormConductor ^ ((1 - (n : ℝ)) / 2) = χa.discrNormConductor ^ ((n : ℝ) - 1 / 2) := by
      rw [← Real.rpow_sub hD_pos]; congr 1; ring
    have heq := congrArg (· / (χa.discrNormConductor ^ ((1 - (n : ℝ)) / 2) *
        ‖χa.gammaFactor (1 - (n : ℤ) : ℂ)‖)) hnorm_fe
    rw [mul_div_cancel_left₀ _ (mul_ne_zero hD_pow_ne hγ_norm_ne)] at heq
    change ‖χa.continuedLFunction (1 - (n : ℤ) : ℂ)‖ = _
    rw [heq, ← hdiv]
    field_simp [hD_pow_ne, hγ_norm_ne]
  have hD_le : χa.discrNormConductor ^ ((n : ℝ) - 1 / 2) ≤ ((NumberField.discr F).natAbs : ℝ) ^ n := by
    rw [hD_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
  have hγ_ratio_pow : ‖χa.gammaFactor (n : ℂ)‖ / ‖χa.gammaFactor (1 - (n : ℤ) : ℂ)‖ =
      (2 * ((n - 1).factorial : ℝ) / (2 * Real.pi) ^ n) ^ Module.finrank ℚ F := by
    rw [hγ_1s_eq, hγ_s_eq, norm_pow, norm_pow, ← div_pow, ← norm_div, hγ_ratio]
  have h2pi_ge2 : (2 : ℝ) ≤ (2 * Real.pi) ^ n := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (2 : ℝ) ≤ 2 * Real.pi := by linarith
    exact h1.trans (le_self_pow₀ (by linarith) (by omega))
  rw [hL_norm, hγ_ratio_pow]
  calc χa.discrNormConductor ^ ((n : ℝ) - 1 / 2) *
        (2 * ((n - 1).factorial : ℝ) / (2 * Real.pi) ^ n) ^ Module.finrank ℚ F *
        ‖χa.continuedLFunction (n : ℂ)‖
      ≤ ((NumberField.discr F).natAbs : ℝ) ^ n *
          (2 * ((n - 1).factorial : ℝ) / (2 * Real.pi) ^ n) ^ Module.finrank ℚ F *
          (2 : ℝ) ^ Module.finrank ℚ F := by gcongr
    _ = ((NumberField.discr F).natAbs : ℝ) ^ n *
          ((2 * ((n - 1).factorial : ℝ) / (2 * Real.pi) ^ n) * 2) ^ Module.finrank ℚ F := by
        rw [mul_assoc, ← mul_pow]
    _ ≤ ((NumberField.discr F).natAbs : ℝ) ^ n *
          ((n.pred.factorial : ℝ) * 2) ^ Module.finrank ℚ F := by
        gcongr
        have hfac_eq : (n - 1).factorial = n.pred.factorial := rfl
        rw [hfac_eq, div_le_iff₀ (by positivity)]
        have hnn : (0 : ℝ) ≤ (n.pred.factorial : ℝ) := Nat.cast_nonneg _
        nlinarith

/-! ### Section 5: Universal `b`- and `ℓ`-independent `Y_e` and Chebotarev smoothing prime -/

/-- Existence of a topological generator `g₀ : Gal(New.Ω/E)` modulo `ker(cyclotomicChar New.Ω ℓ)`
for ANY prime `ℓ` and CM field `E` with `[New.CMFieldWithRoot5040 E]`. -/
theorem exists_generator_cycChar (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [Field E] [New.CMFieldWithRoot5040 E] :
    ∃ g₀ : Gal(New.Ω/E), (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀ := by
  let : New.ThePrime ℓ := ⟨⟩
  refine New.Selmer.exists_isGeneratorModKer (New.continuous_cyclotomicChar ℓ) fun g ↦ ?_
  obtain rfl | h_odd := (Fact.out : ℓ.Prime).eq_two_or_odd'
  · obtain ⟨ζ, hζ⟩ := New.HasPrimitiveRoot5040.exists_primitive_root (E := E)
    have h_fix : (New.cyclotomicCharMod New.Ω 5040 g).val = (1 : ℕ) :=
      New.cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap E New.Ω).injective)
        (by simp)
    have h4dvd := (New.pow_dvd_cyclotomicChar_sub_iff 2).mpr
      (New.cyclotomicCharMod_eq_of_dvd (by norm_num : 2 ^ 2 ∣ 5040) h_fix)
    simpa only [Nat.cast_ofNat, Nat.cast_one, show (2 : ℤ_[2]) ^ 2 = 4 by norm_num] using h4dvd
  · have h_unit : IsUnit ((2 : ℕ) : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_right.mpr h_odd))
    simpa [show (4 : ℤ_[ℓ]) = ((2 : ℕ) : ℤ_[ℓ]) ^ 2 by norm_num] using (h_unit.pow 2).dvd

/-- Universal cyclotomic smoothing denominator bound `W_e = 4 · ([E:ℚ](e+1) + 1)! · [E:ℚ](e+1)`,
independent of `ℓ`, `b`, and `q`. -/
def cycFactorBound (E : Type) [Field E] [NumberField E] (e : ℕ) : ℕ :=
  let N := Module.finrank ℚ E * (e + 1)
  4 * (N + 1).factorial * N

theorem cycFactorBound_pos (E : Type) [Field E] [NumberField E] (e : ℕ) :
    0 < cycFactorBound E e := by
  dsimp only [cycFactorBound]
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _))
    (Nat.mul_pos Module.finrank_pos (Nat.succ_pos e))

/-- For any prime `ℓ` and generator `g₀` of `cyclotomicChar New.Ω ℓ` on `Gal(Ω/E)`, every `r` with
`ℓ ^ r ∣ (κ_ℓ(g₀)^(e+1) - 1)` in `ℤ_[ℓ]` satisfies `r ≤ padicValNat ℓ (cycFactorBound E e)`. -/
theorem pow_dvd_cycGen_sub_one_le (ℓ : ℕ) [Fact ℓ.Prime]
    {E : Type} [Field E] [New.EmbeddedNumberField E] (e : ℕ)
    {g₀ : Gal(New.Ω/E)} (hg₀ : (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀)
    (r : ℕ) (hr : (ℓ : ℤ_[ℓ]) ^ r ∣ (New.cyclotomicChar New.Ω ℓ g₀).val ^ (e + 1) - 1) :
    r ≤ padicValNat ℓ (cycFactorBound E e) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact Nat.zero_le _
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.ne_zero⟩
  let d : ℕ := Module.finrank ℚ E
  let N : ℕ := d * (e + 1)
  have hd_pos : 0 < d := Module.finrank_pos
  have hN_pos : 0 < N := Nat.mul_pos hd_pos (Nat.succ_pos e)
  -- Step 1: Every `u : (ZMod (ℓ^r))ˣ` satisfies `u ^ N = 1`
  have hall_pow : ∀ u : (ZMod (ℓ ^ r))ˣ, u ^ N = 1 := by
    intro u
    let H : Subgroup Gal(New.Ω/ℚ) := (AlgEquiv.restrictScalarsHom ℚ (S := E) (A := New.Ω)).range
    have hH_idx : H.index = d :=
      New.index_range_eq_finrank_of_smul_eq_smul
        (AlgEquiv.restrictScalarsHom ℚ (S := E) (A := New.Ω)) fun _ _ ↦ rfl
    let ψ : Gal(New.Ω/ℚ) →* (ZMod (ℓ ^ r))ˣ := New.cyclotomicCharMod New.Ω (ℓ ^ r)
    have hψ_surj : Function.Surjective ψ := New.cyclotomicCharMod_surjective (ℓ ^ r)
    have hmap_dvd : (H.map ψ).index ∣ d := hH_idx ▸ Subgroup.index_map_dvd H hψ_surj
    have hu_mem : u ^ d ∈ H.map ψ := by
      let q : (ZMod (ℓ ^ r))ˣ ⧸ (H.map ψ) := QuotientGroup.mk u
      have hcard_dvd : Nat.card ((ZMod (ℓ ^ r))ˣ ⧸ (H.map ψ)) ∣ d := by
        simpa [Subgroup.index] using hmap_dvd
      have hq_pow : q ^ d = 1 := by
        let : Fintype ((ZMod (ℓ ^ r))ˣ ⧸ (H.map ψ)) := Fintype.ofFinite _
        obtain ⟨k, hk⟩ := hcard_dvd
        rw [hk, pow_mul, Nat.card_eq_fintype_card, pow_card_eq_one, one_pow]
      have hmk : QuotientGroup.mk (u ^ d) = (1 : (ZMod (ℓ ^ r))ˣ ⧸ (H.map ψ)) := by
        simpa [q] using hq_pow
      exact (QuotientGroup.eq_one_iff (u ^ d)).mp hmk
    obtain ⟨gQ, ⟨g, rfl⟩, hg_eq⟩ := hu_mem
    have hchar_eq : New.cyclotomicCharMod New.Ω (ℓ ^ r) g = u ^ d := hg_eq
    have hdvd_g : (New.cyclotomicChar New.Ω ℓ g₀ ^ (e + 1)).val - 1 ∣
        (New.cyclotomicChar New.Ω ℓ g ^ (e + 1)).val - 1 :=
      hg₀.pow_sub_one_dvd (New.continuous_cyclotomicChar ℓ) (e + 1) g
    have hr_g : (ℓ : ℤ_[ℓ]) ^ r ∣ (New.cyclotomicChar New.Ω ℓ g).val ^ (e + 1) - 1 := by
      simpa only [Units.val_pow_eq_pow_val] using hr.trans hdvd_g
    have hmod1 : PadicInt.toZModPow r ((New.cyclotomicChar New.Ω ℓ g).val ^ (e + 1)) = 1 := by
      rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow r), ← map_sub]
      exact (PadicInt.ker_toZModPow r).ge (Ideal.mem_span_singleton.mpr hr_g)
    apply Units.ext
    rw [Units.val_one, Units.val_pow_eq_pow_val, show N = d * (e + 1) from rfl, pow_mul,
      ← Units.val_pow_eq_pow_val, ← hchar_eq, New.cyclotomicCharMod_prime_pow_eq]
    simpa [map_pow] using hmod1
  -- Step 2: Compare `ℓ = 2` vs odd `ℓ`
  have hval_W : padicValNat ℓ (cycFactorBound E e) =
      padicValNat ℓ 4 + padicValNat ℓ (N + 1).factorial + padicValNat ℓ N := by
    dsimp only [cycFactorBound]
    simp only [Nat.padicValNat_def]
    rw [Nat.multiplicity_mul (mul_ne_zero (by decide) (Nat.factorial_ne_zero _)) hN_pos.ne',
      Nat.multiplicity_mul (by decide) (Nat.factorial_ne_zero _)]
  rw [hval_W]
  by_cases h2 : ℓ = 2
  · subst h2
    have hv4 : padicValNat 2 4 = 2 := by
      rw [Nat.padicValNat_def, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.multiplicity_prime_pow]
    rcases le_or_gt r 2 with hr2 | hr3
    · omega
    · -- `2^(r-2) ∣ orderOf (ZMod.unitFive (n := r)) ∣ N`
      have hcard_units : Nat.card (ZMod (2 ^ r))ˣ = 2 ^ (r - 1) := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
          Nat.totient_prime_pow Nat.prime_two hr_pos]
        norm_num
      have hcomp := ZMod.isComplement'_zpowers_unitFive_neg_one r
      have hmul_card : Nat.card (Subgroup.zpowers (ZMod.unitFive (n := r))) *
          Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ r))ˣ)) = 2 ^ (r - 1) := by
        rw [← hcard_units, ← Nat.card_prod]
        exact Nat.card_congr (Equiv.ofBijective _ hcomp)
      have hneg_le : Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ r))ˣ)) ∣ 2 := by
        rw [Nat.card_zpowers]
        exact orderOf_dvd_of_pow_eq_one (by norm_num)
      have hfive_pow : (ZMod.unitFive (n := r)) ^ N = 1 := hall_pow ZMod.unitFive
      have hord_dvd_N : orderOf (ZMod.unitFive (n := r)) ∣ N := orderOf_dvd_of_pow_eq_one hfive_pow
      have hpow_dvd : 2 ^ (r - 2) ∣ orderOf (ZMod.unitFive (n := r)) := by
        rw [← Nat.card_zpowers]
        have h1 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
          rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
        have h2' : 2 ^ (r - 2) * 2 = Nat.card (Subgroup.zpowers (ZMod.unitFive (n := r))) *
            Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ r))ˣ)) := by
          rw [hmul_card, h1, mul_comm]
        have hpos_neg : 0 < Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ r))ˣ)) := Nat.card_pos
        have hle2 : Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ r))ˣ)) ≤ 2 :=
          Nat.le_of_dvd (by decide) hneg_le
        have hdvd_eq : Nat.card (Subgroup.zpowers (ZMod.unitFive (n := r))) ∣ 2 ^ (r - 1) :=
          ⟨_, hmul_card.symm⟩
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_eq
        rw [hj] at h2' ⊢
        have hj_ge : r - 2 ≤ j := by
          by_contra hlt; push Not at hlt
          have : 2 ^ j * Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ r))ˣ)) ≤ 2 ^ (r - 3) * 2 := by
            have hjle : j ≤ r - 3 := by omega
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hjle) hle2
          have : 2 ^ (r - 2) * 2 ≤ 2 ^ (r - 3) * 2 := by linarith
          have : 2 ^ (r - 2) ≤ 2 ^ (r - 3) := by omega
          have := (Nat.pow_le_pow_iff_right one_lt_two).mp this
          omega
        exact Nat.pow_dvd_pow 2 hj_ge
      have h2_dvd_N : 2 ^ (r - 2) ∣ N := hpow_dvd.trans hord_dvd_N
      have hr2_le : r - 2 ≤ padicValNat 2 N := by
        rw [Nat.padicValNat_def]
        exact (multiplicity_dvd_iff_le hN_pos.ne').mp h2_dvd_N
      omega
  · -- Odd `ℓ`: `(ZMod (ℓ^r))ˣ` is cyclic of order `(ℓ - 1) * ℓ^(r - 1)`, which divides `N`
    have : IsCyclic (ZMod (ℓ ^ r))ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hℓ h2 r
    obtain ⟨u, hu⟩ := ‹IsCyclic (ZMod (ℓ ^ r))ˣ›.exists_generator
    have hord : orderOf u = (ℓ - 1) * ℓ ^ (r - 1) := by
      have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun x _ ↦ hu x
      rw [← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv,
        Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hℓ hr_pos,
        mul_comm]
    have hord_dvd : (ℓ - 1) * ℓ ^ (r - 1) ∣ N := hord ▸ orderOf_dvd_of_pow_eq_one (hall_pow u)
    have hℓ_sub_le : ℓ - 1 ≤ N := Nat.le_of_dvd hN_pos (dvd_trans (dvd_mul_right _ _) hord_dvd)
    have hℓ_le : ℓ ≤ N + 1 := by omega
    have hℓ_dvd_fac : ℓ ∣ (N + 1).factorial := Nat.dvd_factorial hℓ.pos hℓ_le
    have h1_le_fac : 1 ≤ padicValNat ℓ (N + 1).factorial := by
      rw [Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd (Nat.factorial_ne_zero _) hℓ_dvd_fac
    have hpow_le : r - 1 ≤ padicValNat ℓ N := by
      rw [Nat.padicValNat_def]
      exact (multiplicity_dvd_iff_le hN_pos.ne').mp (dvd_trans (dvd_mul_left _ _) hord_dvd)
    omega

/-- Existence of a height-one prime ideal of `𝓞 F` lying over a given rational prime `p`. -/
private lemma exists_heightOne_over_prime (F : Type) [Field F] [NumberField F]
    {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQp, hQlo⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 F)))
  have hQne : Q ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hp.ne_zero)) Q
  refine ⟨⟨Q, hQp, hQne⟩, ?_⟩
  have hmemZ : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self (p : ℤ)
  rw [Ideal.over_def Q (Ideal.span {(p : ℤ)})] at hmemZ
  simpa using hmemZ

/-- **Universal critical-value bound and Chebotarev smoothing-prime theorem**:
for any CM field `E` with `[New.CMFieldWithRoot5040 E]` and any `e ≥ 1`, there exists ONE nonzero
natural number `Y_e` (independent of `ℓ`, `b`, and `q`) with explicit logarithmic bound
`log Y_e ≤ ...`, such that for EVERY prime `ℓ`, EVERY layer `b`, and EVERY topological generator
`g₀` of `cyclotomicChar New.Ω ℓ` on `Gal(Ω/E)`, there exists a prime `q` of `F = E⁺` lying over a
rational prime `p_q > max ℓ ([H_b : ℚ] + 1)` and an integral Stickelberger element
`Θ_sharp ∈ ℤ[Gal(H_b / F)]` satisfying `hΘ`, the Deligne–Ribet `(8.2)` mod-`ℓ^b` congruence with
an `ℓ`-adic integral rational `P_e ≠ 0`, AND `padicValRat ℓ P_e ≤ padicValNat ℓ Y_e`. -/
theorem exists_universal_critVal_bound (E : Type) [Field E] [New.CMFieldWithRoot5040 E]
    (e : ℕ) (he : 1 ≤ e) :
    let F := maximalRealSubfield E
    let gF := Module.finrank ℚ F
    let dE := Module.finrank ℚ E
    ∃ Y_e : ℕ, 0 < Y_e ∧
      Real.log (Y_e : ℝ) ≤
        Real.log 4 + ((dE * (e + 1) + 1 : ℕ) : ℝ) * Real.log (dE * (e + 1) + 1 : ℝ) +
          Real.log (dE * (e + 1) : ℝ) +
          2 * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * (Real.log 3 + Real.log 5) +
          ((e + 1 : ℕ) : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
          (gF : ℝ) * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * Real.log (e + 1 : ℝ) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (b : ℕ) (g₀ : Gal(New.Ω/E)),
        (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀ →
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
            (ℓ : ℝ) ^ (-(b : ℤ)) := by
  classical
  let F := maximalRealSubfield E
  let gF := Module.finrank ℚ F
  let dE := Module.finrank ℚ E
  let χ := cmQuadChar E ^ (e + 1)
  let hfin := cmQuadChar_pow_isFiniteOrder E (e + 1)
  have hfe : HeckeFunctionalEqBoundAt F χ hfin (e + 1) :=
    heckeFunctionalEqBoundAt_cmQuadChar_pow E (e + 1) (by omega)
  have hunram_all : ∀ v : HeightOneSpectrum (𝓞 F), χ.IsUnramifiedAt v := fun v ↦ by
    have h1 := cmQuadChar_isUnramifiedAt_of_isUnramifiedIn E v
      (isUnramifiedIn_of_hasPrimitiveRoot5040 E v)
    rw [NumberField.HeckeCharacter.isUnramifiedAt_iff] at h1 ⊢
    intro u
    have hu_unit : IsUnit ((u : v.adicCompletionIntegers F) : v.adicCompletion F) :=
      IsUnit.map (v.adicCompletionIntegers F).subtype u.isUnit
    have h1u := h1 u
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      MonoidHom.comp_apply, MonoidHom.coe_toHomUnits, MulChar.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, dite_eq_left hu_unit] at h1u ⊢
    change cmQuadChar E _ = 1 at h1u
    change (cmQuadChar E ^ (e + 1)) _ = 1
    rw [ContinuousMonoidHom.pow_apply, h1u, one_pow]
  -- Pick two auxiliary primes `q₁ ∣ 3`, `q₂ ∣ 5` to produce the `ℓ`-independent integer `M_e`
  obtain ⟨q₁, hq₁⟩ := exists_heightOne_over_prime F (by decide : Nat.Prime 3)
  obtain ⟨q₂, hq₂⟩ := exists_heightOne_over_prime F (by decide : Nat.Prime 5)
  obtain ⟨L_0, hL0, hDR_int⟩ :=
    deligneRibet1980_smoothed_integrality F ∅ {q₁, q₂} χ hfin (fun v _ ↦ hunram_all v)
      (cmQuadChar_pow_sq_eq_one E (e + 1)) (e + 1) (by omega)
  let f₁ : ℤ := 1 - localEulerSign χ q₁ * (Ideal.absNorm q₁.asIdeal : ℤ) ^ (e + 1)
  let f₂ : ℤ := 1 - localEulerSign χ q₂ * (Ideal.absNorm q₂.asIdeal : ℤ) ^ (e + 1)
  have hf_ne : ∀ (q' : HeightOneSpectrum (𝓞 F)) (p' : ℕ), p'.Prime → 3 ≤ p' → (p' : 𝓞 F) ∈ q'.asIdeal →
      (1 - localEulerSign χ q' * (Ideal.absNorm q'.asIdeal : ℤ) ^ (e + 1)) ≠ 0 := by
    intro q' p' hp' hp3 hqp'
    have hle : Ideal.span {(p' : 𝓞 F)} ≤ q'.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hqp'
    have hdvd : p' ∣ Ideal.absNorm q'.asIdeal := dvd_absNorm_of_natCast_mem_gen hp' q'.isPrime hqp'
    have h3 : (3 : ℤ) ≤ Ideal.absNorm q'.asIdeal := by
      exact_mod_cast hp3.trans (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr q'.ne_bot)) hdvd)
    have h9 : (9 : ℤ) ≤ (Ideal.absNorm q'.asIdeal : ℤ) ^ (e + 1) :=
      calc (9 : ℤ) = 3 ^ 2 := by norm_num
        _ ≤ (Ideal.absNorm q'.asIdeal : ℤ) ^ 2 := by gcongr
        _ ≤ (Ideal.absNorm q'.asIdeal : ℤ) ^ (e + 1) := pow_le_pow_right₀ (by omega) (by omega)
    rcases localEulerSign_mem χ q' with hs | hs | hs <;> simp [hs] <;> omega
  have hf₁_ne : f₁ ≠ 0 := hf_ne q₁ 3 (by decide) le_rfl hq₁
  have hf₂_ne : f₂ ≠ 0 := hf_ne q₂ 5 (by decide) (by decide) hq₂
  let qrat : ℚ := (f₁ : ℚ) * (f₂ : ℚ) * L_0
  have hqrat_int : ∀ l : ℕ, [Fact l.Prime] → ‖(qrat : ℚ_[l])‖ ≤ 1 := by
    intro l _
    by_cases hl3 : l = 3
    · have h2 := hDR_int q₂ (by simp) 5 (by decide) hq₂ (by simp) l (by omega)
      have hmul : (qrat : ℚ_[l]) = (f₁ : ℚ_[l]) *
          (((1 - (localEulerSign χ q₂ : ℚ) * (Ideal.absNorm q₂.asIdeal : ℚ) ^ (e + 1)) * L_0 : ℚ) : ℚ_[l]) := by
        simp only [qrat, f₁, f₂]; push_cast; ring
      rw [hmul, norm_mul]
      exact (mul_le_mul (Padic.norm_int_le_one f₁) h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
    · have h1 := hDR_int q₁ (by simp) 3 (by decide) hq₁ (by simp) l hl3
      have hmul : (qrat : ℚ_[l]) = (f₂ : ℚ_[l]) *
          (((1 - (localEulerSign χ q₁ : ℚ) * (Ideal.absNorm q₁.asIdeal : ℚ) ^ (e + 1)) * L_0 : ℚ) : ℚ_[l]) := by
        simp only [qrat, f₁, f₂]; push_cast; ring
      rw [hmul, norm_mul]
      exact (mul_le_mul (Padic.norm_int_le_one f₂) h1 (norm_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨M_e, hMe⟩ := exists_intCast_eq_of_forall_prime_norm_padic_le_one hqrat_int
  have hL0_ne : L_0 ≠ 0 := by
    intro h0
    have hC0 : New.Tower.heckeLContinued χ hfin (1 - (e + 1 : ℤ) : ℂ) = 0 := by
      have h := hL0
      simp only [sDepletedHeckeL, Finset.prod_empty, mul_one, h0, Rat.cast_zero] at h
      exact h.symm
    exact hfe.1 hC0
  have hMe_ne : M_e ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hMe
    exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hf₁_ne) (Int.cast_ne_zero.mpr hf₂_ne)) hL0_ne hMe.symm
  -- Set `Y_e := cycFactorBound E e * M_e.natAbs`
  let W_e : ℕ := cycFactorBound E e
  let Y_e : ℕ := W_e * M_e.natAbs
  have hW_pos : 0 < W_e := cycFactorBound_pos E e
  have hM_pos : 0 < M_e.natAbs := Int.natAbs_pos.mpr hMe_ne
  have hY_pos : 0 < Y_e := Nat.mul_pos hW_pos hM_pos
  refine ⟨Y_e, hY_pos, ?_, ?_⟩
  · -- Logarithmic upper bound on `Y_e = W_e * |M_e|`
    have hlog_Y : Real.log (Y_e : ℝ) = Real.log (W_e : ℝ) + Real.log (M_e.natAbs : ℝ) := by
      dsimp only [Y_e]; rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hlog_W : Real.log (W_e : ℝ) ≤
        Real.log 4 + ((dE * (e + 1) + 1 : ℕ) : ℝ) * Real.log (dE * (e + 1) + 1 : ℝ) +
          Real.log (dE * (e + 1) : ℝ) := by
      let N := dE * (e + 1)
      have hN_pos : 0 < N := Nat.mul_pos Module.finrank_pos (Nat.succ_pos e)
      have hW_eq : (W_e : ℝ) = 4 * ((N + 1).factorial : ℝ) * (N : ℝ) := by
        dsimp only [W_e, cycFactorBound, N, dE]; push_cast; rfl
      rw [hW_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      have hfac_le : ((N + 1).factorial : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (N + 1) := by
        exact_mod_cast Nat.factorial_le_pow (N + 1)
      have hlog_fac : Real.log ((N + 1).factorial : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * Real.log (N + 1 : ℝ) := by
        calc Real.log ((N + 1).factorial : ℝ)
            ≤ Real.log (((N + 1 : ℕ) : ℝ) ^ (N + 1)) := Real.log_le_log (by positivity) hfac_le
          _ = ((N + 1 : ℕ) : ℝ) * Real.log (N + 1 : ℝ) := by rw [Real.log_pow]; push_cast; rfl
      dsimp only [N] at hlog_fac ⊢
      push_cast at hlog_fac ⊢
      linarith
    have hlog_M : Real.log (M_e.natAbs : ℝ) ≤
        2 * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * (Real.log 3 + Real.log 5) +
          ((e + 1 : ℕ) : ℝ) * Real.log ((NumberField.discr F).natAbs : ℝ) +
          (gF : ℝ) * Real.log 2 + ((gF * (e + 1) : ℕ) : ℝ) * Real.log (e + 1 : ℝ) := by
      have hM_abs : (M_e.natAbs : ℝ) = |(M_e : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hf_le : ∀ (q' : HeightOneSpectrum (𝓞 F)) (p' : ℕ), p'.Prime → (p' : 𝓞 F) ∈ q'.asIdeal →
          |(1 : ℝ) - (localEulerSign χ q' : ℝ) * (Ideal.absNorm q'.asIdeal : ℝ) ^ (e + 1)| ≤
            2 * (p' : ℝ) ^ (gF * (e + 1)) := fun q' p' hp' hqp' ↦ by
        have h1 := abs_smoothingFactor_le hp'.ne_zero hqp' (localEulerSign_mem χ q') (e + 1)
        have hge1 : (1 : ℝ) ≤ (p' : ℝ) ^ (gF * (e + 1)) :=
          one_le_pow₀ (by exact_mod_cast hp'.one_lt.le)
        linarith
      have hprim_le : ‖New.Tower.heckeLContinued χ hfin (1 - (e + 1 : ℤ) : ℂ)‖ ≤
          ((NumberField.discr F).natAbs : ℝ) ^ (e + 1) * (2 * ((e + 1 : ℕ) : ℝ) ^ (e + 1)) ^ gF := by
        have hfac : ((e + 1).pred.factorial : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ (e + 1) := by
          have hnfac : (e + 1).pred.factorial ≤ (e + 1) ^ (e + 1) :=
            (Nat.factorial_le_pow (e + 1).pred).trans
              ((Nat.pow_le_pow_left (Nat.sub_le (e + 1) 1) _).trans
                (Nat.pow_le_pow_right (by omega) (Nat.sub_le (e + 1) 1)))
          exact_mod_cast hnfac
        refine hfe.2.trans ?_
        rw [mul_comm ((e + 1).pred.factorial : ℝ) 2]
        gcongr
      have hM_real : |(M_e : ℝ)| =
          |(1 : ℝ) - (localEulerSign χ q₁ : ℝ) * (Ideal.absNorm q₁.asIdeal : ℝ) ^ (e + 1)| *
          |(1 : ℝ) - (localEulerSign χ q₂ : ℝ) * (Ideal.absNorm q₂.asIdeal : ℝ) ^ (e + 1)| *
          ‖New.Tower.heckeLContinued χ hfin (1 - (e + 1 : ℤ) : ℂ)‖ := by
        have hC := congrArg (fun r : ℚ ↦ (r : ℂ)) hMe
        dsimp only [qrat, f₁, f₂] at hC
        push_cast at hC
        rw [hL0] at hC
        simp only [sDepletedHeckeL, Finset.prod_empty, mul_one] at hC
        have hnorm := congrArg norm hC
        have hnf : ∀ q' : HeightOneSpectrum (𝓞 F),
            ‖(1 : ℂ) - (localEulerSign χ q' : ℂ) * (Ideal.absNorm q'.asIdeal : ℂ) ^ (e + 1)‖ =
              |(1 : ℝ) - (localEulerSign χ q' : ℝ) * (Ideal.absNorm q'.asIdeal : ℝ) ^ (e + 1)| := fun q' ↦ by
          rw [show (1 : ℂ) - (localEulerSign χ q' : ℂ) * (Ideal.absNorm q'.asIdeal : ℂ) ^ (e + 1) =
              (((1 : ℝ) - (localEulerSign χ q' : ℝ) * (Ideal.absNorm q'.asIdeal : ℝ) ^ (e + 1) : ℝ) : ℂ)
              from by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
        rw [show (M_e : ℂ) = ((M_e : ℝ) : ℂ) from by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs] at hnorm
        have h1e : (1 - ((e + 1 : ℕ) : ℤ) : ℂ) = (1 - (e + 1 : ℤ) : ℂ) := by push_cast; rfl
        rw [hnorm, h1e]; simp only [norm_mul, hnf]
      have hdiscr_pos : (0 : ℝ) < ((NumberField.discr F).natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
      have hbound : |(M_e : ℝ)| ≤ (2 * (3 : ℝ) ^ (gF * (e + 1))) * (2 * (5 : ℝ) ^ (gF * (e + 1))) *
          (((NumberField.discr F).natAbs : ℝ) ^ (e + 1) * (2 * ((e + 1 : ℕ) : ℝ) ^ (e + 1)) ^ gF) := by
        rw [hM_real]
        gcongr
        · exact hf_le q₁ 3 (by decide) hq₁
        · exact hf_le q₂ 5 (by decide) hq₂
      rw [hM_abs]
      refine (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hMe_ne)) hbound).trans_eq ?_
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    linarith
  · -- For every `ℓ`, `b`, `g₀`, choose `q` via `New.chebotarev` on `E`
    intro ℓ hfact_ℓ b g₀ hg₀ H S
    have hℓ : ℓ.Prime := Fact.out
    let μ : ℕ := padicValNat ℓ W_e
    have : NeZero (ℓ ^ (μ + 1)) := ⟨pow_ne_zero (μ + 1) hℓ.ne_zero⟩
    -- `W_cheb := {g : Gal(Ω/E) | κ_ℓ(g) ≡ κ_ℓ(g₀) (mod ℓ^(μ+1))}` is nonempty and open
    let W_cheb : Set Gal(New.Ω/E) :=
      {g : Gal(New.Ω/E) | New.cyclotomicCharMod New.Ω (ℓ ^ (μ + 1)) g =
        New.cyclotomicCharMod New.Ω (ℓ ^ (μ + 1)) g₀}
    have hW_open : IsOpen W_cheb := by
      have hker : IsOpen ((New.cyclotomicCharMod (Γ := Gal(New.Ω/E)) New.Ω (ℓ ^ (μ + 1))).ker :
          Set Gal(New.Ω/E)) := Fact.out
      have hEq : W_cheb = (fun g : Gal(New.Ω/E) ↦ g₀⁻¹ * g) ⁻¹'
          ((New.cyclotomicCharMod (Γ := Gal(New.Ω/E)) New.Ω (ℓ ^ (μ + 1))).ker :
            Set Gal(New.Ω/E)) := by
        ext g
        simp only [W_cheb, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker,
          map_mul, map_inv, inv_mul_eq_one]
        exact eq_comm
      rw [hEq]
      exact hker.preimage (continuous_const.mul continuous_id)
    let S_excl : Set (New.FinPlace E) :=
      {Q : New.FinPlace E | Q.q ≤ max ℓ (Module.finrank ℚ H + 1)}
    have hS_fin : S_excl.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 E) _
    obtain ⟨Q, hQ_not, hQq_prime, A, hAQ, σ, hσW, hσ_frob, -⟩ :=
      New.chebotarev hW_open ⟨g₀, rfl⟩ hS_fin
    have hQq_gt : max ℓ (Module.finrank ℚ H + 1) < Q.q := by
      by_contra hle; push Not at hle; exact hQ_not hle
    let q : HeightOneSpectrum (𝓞 F) := Q.below F
    have hq_norm : Ideal.absNorm q.asIdeal = Q.q := by
      have hpow : (Ideal.absNorm q.asIdeal) ^ Q.asIdeal.inertiaDeg (𝓞 F) = Q.q :=
        q.asIdeal.absNorm_pow_inertiaDeg Q.asIdeal
      rw [← hpow] at hQq_prime ⊢
      rw [Nat.Prime.eq_one_of_pow hQq_prime, pow_one]
    have hQq_mem : (Q.q : 𝓞 F) ∈ q.asIdeal := by
      rw [← hq_norm]; exact Ideal.absNorm_mem q.asIdeal
    -- Obtain `Θ_sharp` and the mod-`ℓ^b` congruence from `exists_integral_stickelberger_and_cong`
    obtain ⟨hq_notS, Θ_sharp, hΘ, hcong⟩ :=
      exists_integral_stickelberger_and_cong ℓ b q hQq_prime hQq_mem hQq_gt
    -- Construct `L_S := L_0 * ∏_{v ∈ S} (1 - localEulerSign χ v * N(v)^e)`
    let L_S : ℚ := L_0 * ∏ v ∈ S, (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e)
    have hLS_eq : (L_S : ℂ) = sDepletedHeckeL S χ hfin (1 - (e + 1 : ℤ) : ℂ) := by
      have h1e : (1 - ((e + 1 : ℕ) : ℤ) : ℂ) = (1 - (e + 1 : ℤ) : ℂ) := by push_cast; rfl
      have h1e' : (1 - ((e + 1 : ℕ) : ℤ) : ℂ) = 1 - ((e : ℂ) + 1) := by push_cast; rfl
      rw [← h1e, sDepletedHeckeL_at_one_sub S χ hfin (by omega)]
      have hL0' : (L_0 : ℂ) = New.Tower.heckeLContinued χ hfin (1 - ((e : ℂ) + 1)) := by
        rw [← h1e']; simpa [sDepletedHeckeL] using hL0
      dsimp only [L_S]
      push_cast
      rw [hL0']
      congr 1
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [localEulerSign_coe_eq_of_sq_eq_one (cmQuadChar_pow_sq_eq_one E (e + 1)) v]
    let P_e : ℚ := (1 - (localEulerSign χ q : ℚ) * (Ideal.absNorm q.asIdeal : ℚ) ^ (e + 1)) * L_S
    obtain ⟨hPe_int, hPe_cong⟩ := hcong e he L_S hLS_eq
    -- Since `Q` has residue degree `1` over `q`, `q` splits completely in `E / F`, so `localEulerSign χ q = 1`!
    have hsign_q : localEulerSign χ q = 1 := by
      have : IsAbelianGalois F E :=
        isAbelianGalois_of_finrank_two F E (Algebra.IsQuadraticExtension.finrank_eq_two F E)
      have hcard : Nat.card (E ≃ₐ[F] E) = 2 := by
        rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
      obtain ⟨N', -, hbot', hadm', hsupp'⟩ :=
        prime_pow_conductor_isAdmissible (F := F) (H := E) ℓ 1
          (fun v _ ↦ isUnramifiedIn_of_hasPrimitiveRoot5040 E v)
      let 𝔪' := fullRealModulus (Ideal.span {(ℓ : 𝓞 F) ^ N'}) hbot'
      have hq_not_𝔪' : q ∉ 𝔪'.support := hsupp' ▸ hq_notS
      let Iq' : integralIdealsPrimeTo 𝔪' :=
        ⟨q.asIdeal, mem_integralIdealsAway_iff_isPrimeTo.mpr
          (Ideal.isPrimeTo_asIdeal_iff.mpr hq_not_𝔪')⟩
      have hQ_lo : Q.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
      have hFrob_art : IsArithFrobAt (𝓞 F) (rayClassArtinMap 𝔪' hadm' (idealClass 𝔪' Iq')) Q.asIdeal :=
        isArithFrobAt_rayClassArtinMap_idealClass hadm' Iq' Q.asIdeal
      have hFrob_one : IsArithFrobAt (𝓞 F) (1 : E ≃ₐ[F] E) Q.asIdeal := by
        intro y
        have hcard_base : Nat.card (𝓞 F ⧸ Q.asIdeal.under (𝓞 F)) = Q.q := by
          rw [← hQ_lo.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot q.ne_bot]
          exact hq_norm
        have hcard_top : Nat.card (𝓞 E ⧸ Q.asIdeal) = Q.q := by
          rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_of_ne_bot Q.ne_bot]
        have : Q.asIdeal.IsMaximal := Q.isMaximal
        let : Field (𝓞 E ⧸ Q.asIdeal) := Ideal.Quotient.field Q.asIdeal
        have : Fintype (𝓞 E ⧸ Q.asIdeal) := Fintype.ofFinite _
        have hft : Fintype.card (𝓞 E ⧸ Q.asIdeal) = Q.q := by
          rw [← Nat.card_eq_fintype_card, hcard_top]
        rw [hcard_base]
        change (1 : E ≃ₐ[F] E) • y - y ^ Q.q ∈ Q.asIdeal
        rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
          map_pow, ← hft, FiniteField.pow_card, sub_self]
      have : Algebra.IsUnramifiedAt (𝓞 F) Q.asIdeal :=
        isUnramifiedIn_of_hasPrimitiveRoot5040 E q Q.asIdeal Q.isPrime hQ_lo
      have : FaithfulSMul (E ≃ₐ[F] E) (𝓞 E) := ⟨fun {τ₁ τ₂} h ↦ AlgEquiv.ext fun y ↦ by
        obtain ⟨a, b', _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) y
        have ha : τ₁ (a : E) = τ₂ (a : E) := congrArg Subtype.val (h a)
        have hb' : τ₁ (b' : E) = τ₂ (b' : E) := congrArg Subtype.val (h b')
        change τ₁ ((a : E) / (b' : E)) = τ₂ ((a : E) / (b' : E))
        rw [map_div₀, map_div₀, ha, hb']⟩
      have hQ_nzd : Q.asIdeal.primeCompl ≤ nonZeroDivisors (𝓞 E) := fun y hy ↦
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hy (h0 ▸ Q.asIdeal.zero_mem)
      have hσ_eq1 : rayClassArtinMap 𝔪' hadm' (idealClass 𝔪' Iq') = 1 :=
        hFrob_art.eq_of_isUnramifiedAt hQ_nzd hFrob_one
      let ψE : (E ≃ₐ[F] E) →* ℂˣ := quadSignHom hcard ^ (e + 1)
      have hchar_eq : χ = galCharToHecke F E ψE := by
        ext x
        rw [ContinuousMonoidHom.pow_apply]
        simp only [ψE, galCharToHecke, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
        rfl
      have hlv : χ.localValue q = 1 := by
        rw [hchar_eq, galCharToHecke_localValue ψE 𝔪' hadm' q hq_not_𝔪', hσ_eq1, map_one, Units.val_one]
      simp [localEulerSign, hunram_all q, hlv]
    -- Show `P_e ≠ 0` and `padicValRat ℓ P_e ≤ padicValNat ℓ Y_e`
    have hfac_q_ne : (1 - (Q.q : ℤ) ^ (e + 1)) ≠ 0 := by
      have h2 : (2 : ℤ) ≤ Q.q := by exact_mod_cast hQq_prime.two_le
      have h4 : (4 : ℤ) ≤ (Q.q : ℤ) ^ (e + 1) :=
        calc (4 : ℤ) = 2 ^ 2 := by norm_num
          _ ≤ (Q.q : ℤ) ^ 2 := by gcongr
          _ ≤ (Q.q : ℤ) ^ (e + 1) := pow_le_pow_right₀ (by omega) (by omega)
      omega
    have hprod_S_val0 : (∏ v ∈ S, (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e)) ≠ 0 ∧
        padicValRat ℓ (∏ v ∈ S, (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e)) = 0 := by
      have hterm : ∀ v ∈ S,
          (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e) ≠ 0 ∧
          padicValRat ℓ (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e) = 0 := by
        intro v hv
        have hℓv : (ℓ : 𝓞 F) ∈ v.asIdeal := mem_primesDividing.mp hv
        have hdvd_N : ℓ ∣ Ideal.absNorm v.asIdeal := dvd_absNorm_of_natCast_mem_gen hℓ v.isPrime hℓv
        have hndvd : ¬ (ℓ : ℤ) ∣ (1 - localEulerSign χ v * (Ideal.absNorm v.asIdeal : ℤ) ^ e) := by
          intro h
          have hdvd_pow : (ℓ : ℤ) ∣ localEulerSign χ v * (Ideal.absNorm v.asIdeal : ℤ) ^ e :=
            dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hdvd_N) (by omega)) _
          have h1 : (ℓ : ℤ) ∣ 1 := by
            have := dvd_add h hdvd_pow
            simpa using this
          exact hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
        have hneZ : (1 - localEulerSign χ v * (Ideal.absNorm v.asIdeal : ℤ) ^ e) ≠ 0 :=
          fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
        refine ⟨by exact_mod_cast hneZ, ?_⟩
        rw [show (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e) =
            ((1 - localEulerSign χ v * (Ideal.absNorm v.asIdeal : ℤ) ^ e : ℤ) : ℚ) by push_cast; rfl,
          padicValRat.of_int, padicValInt,
          multiplicity_eq_zero_of_not_dvd (by rwa [← Int.natCast_dvd])]
        rfl
      refine ⟨Finset.prod_ne_zero_iff.mpr fun v hv ↦ (hterm v hv).1, ?_⟩
      have hprod_val_gen : ∀ U : Finset (HeightOneSpectrum (𝓞 F)),
          (∀ v ∈ U, (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e) ≠ 0 ∧
            padicValRat ℓ (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e) = 0) →
          padicValRat ℓ (∏ v ∈ U, (1 - (localEulerSign χ v : ℚ) * (Ideal.absNorm v.asIdeal : ℚ) ^ e)) = 0 := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert v T hvT ih =>
          intro hU
          rw [Finset.prod_insert hvT]
          have hv0 := (hU v (Finset.mem_insert_self v T)).1
          have hT0 := Finset.prod_ne_zero_iff.mpr fun w hw ↦ (hU w (Finset.mem_insert_of_mem hw)).1
          rw [padicValRat.mul hv0 hT0, (hU v (Finset.mem_insert_self v T)).2, zero_add]
          exact ih (fun w hw ↦ hU w (Finset.mem_insert_of_mem hw))
      exact hprod_val_gen S hterm
    have hLS_ne : L_S ≠ 0 := mul_ne_zero hL0_ne hprod_S_val0.1
    have hPe_ne : P_e ≠ 0 := by
      dsimp only [P_e]
      rw [hsign_q, hq_norm, Int.cast_one, one_mul]
      exact mul_ne_zero (by exact_mod_cast hfac_q_ne) hLS_ne
    -- Bound `padicValRat ℓ (1 - Q.q^(e+1)) ≤ μ = padicValNat ℓ W_e` from Chebotarev
    have hAℓ : A.valuation (ℓ : New.Ω) = 1 := by
      have hℓ_notQ : (ℓ : 𝓞 E) ∉ Q.asIdeal := fun hm ↦ by
        apply hq_notS
        rw [mem_primesDividing]
        change algebraMap (𝓞 F) (𝓞 E) (ℓ : 𝓞 F) ∈ Q.asIdeal
        simpa using hm
      have hle1 : A.valuation (ℓ : New.Ω) ≤ 1 :=
        (ValuationSubring.valuation_le_one_iff A (ℓ : New.Ω)).mpr (natCast_mem A ℓ)
      have hnotlt : ¬ A.valuation (ℓ : New.Ω) < 1 := fun hlt ↦
        hℓ_notQ ((hAQ (ℓ : 𝓞 E)).mp (by simpa using hlt))
      exact le_antisymm hle1 (not_lt.mp hnotlt)
    have hndvd_q : ¬ (ℓ : ℤ) ^ (μ + 1) ∣ (1 - (Q.q : ℤ) ^ (e + 1)) := by
      intro hdvd
      have hmod1 : ((Q.q : ZMod (ℓ ^ (μ + 1))) ^ (e + 1)) = 1 := by
        obtain ⟨t, ht⟩ := hdvd
        have hZ : ((1 - (Q.q : ℤ) ^ (e + 1) : ℤ) : ZMod (ℓ ^ (μ + 1))) = 0 := by
          rw [ht, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ZMod.natCast_self,
            zero_mul]
        push_cast at hZ
        exact (sub_eq_zero.mp hZ).symm
      have hA_pow : A.valuation ((ℓ ^ (μ + 1) : ℕ) : New.Ω) = 1 := by
        rw [Nat.cast_pow, map_pow, hAℓ, one_pow]
      have hσ_eq : (New.cyclotomicCharMod New.Ω (ℓ ^ (μ + 1)) g₀ : ZMod (ℓ ^ (μ + 1))) =
          (Q.q : ZMod (ℓ ^ (μ + 1))) := by
        rw [← hσW]; exact hσ_frob.cyclotomicCharMod_eq hA_pow
      have htoZ : PadicInt.toZModPow (μ + 1) ((New.cyclotomicChar New.Ω ℓ g₀).val ^ (e + 1) - 1) = 0 := by
        rw [map_sub, map_pow, map_one]
        have h1 : PadicInt.toZModPow (μ + 1) (New.cyclotomicChar New.Ω ℓ g₀).val =
            (New.cyclotomicCharMod New.Ω (ℓ ^ (μ + 1)) g₀ : ZMod (ℓ ^ (μ + 1))) := by
          rw [New.cyclotomicCharMod_prime_pow_eq]; rfl
        rw [h1, hσ_eq, hmod1, sub_self]
      have hdvd_g₀ : (ℓ : ℤ_[ℓ]) ^ (μ + 1) ∣ (New.cyclotomicChar New.Ω ℓ g₀).val ^ (e + 1) - 1 :=
        Ideal.mem_span_singleton.mp ((PadicInt.ker_toZModPow (μ + 1)).le htoZ)
      have hle := pow_dvd_cycGen_sub_one_le ℓ e hg₀ (μ + 1) hdvd_g₀
      have hμ_eq : μ = padicValNat ℓ (cycFactorBound E e) := rfl
      omega
    have hval_q_le : padicValRat ℓ (1 - (Q.q : ℚ) ^ (e + 1)) ≤ (μ : ℤ) := by
      rw [show (1 - (Q.q : ℚ) ^ (e + 1)) = ((1 - (Q.q : ℤ) ^ (e + 1) : ℤ) : ℚ) by push_cast; rfl,
        padicValRat.of_int, padicValInt]
      have hlt : multiplicity ℓ (1 - (Q.q : ℤ) ^ (e + 1)).natAbs < μ + 1 := by
        by_contra hge; push Not at hge
        have hnat_dvd : ℓ ^ (μ + 1) ∣ (1 - (Q.q : ℤ) ^ (e + 1)).natAbs :=
          (multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr hfac_q_ne)).mpr hge
        exact hndvd_q (by exact_mod_cast Int.natCast_dvd.mpr hnat_dvd)
      exact_mod_cast (by omega : multiplicity ℓ (1 - (Q.q : ℤ) ^ (e + 1)).natAbs ≤ μ)
    have hval_L0_le : padicValRat ℓ L_0 ≤ (padicValNat ℓ M_e.natAbs : ℤ) := by
      have hf12_ne : (f₁ * f₂ : ℤ) ≠ 0 := mul_ne_zero hf₁_ne hf₂_ne
      have hval_M : padicValRat ℓ (M_e : ℚ) = (padicValNat ℓ M_e.natAbs : ℤ) := by
        rw [padicValRat.of_int, padicValInt, Nat.padicValNat_def]
      have hval_f : 0 ≤ padicValRat ℓ ((f₁ * f₂ : ℤ) : ℚ) := by
        rw [padicValRat.of_int]; exact Nat.cast_nonneg _
      have hmul : padicValRat ℓ (M_e : ℚ) = padicValRat ℓ ((f₁ * f₂ : ℤ) : ℚ) + padicValRat ℓ L_0 := by
        rw [hMe, show qrat = ((f₁ * f₂ : ℤ) : ℚ) * L_0 by simp [qrat],
          padicValRat.mul (Int.cast_ne_zero.mpr hf12_ne) hL0_ne]
      omega
    have hval_Pe : padicValRat ℓ P_e ≤ (padicValNat ℓ Y_e : ℤ) := by
      have hPe_eq' : P_e = (1 - (Q.q : ℚ) ^ (e + 1)) * L_S := by
        dsimp only [P_e]; rw [hsign_q, hq_norm]; push_cast; ring
      rw [hPe_eq', padicValRat.mul (by exact_mod_cast hfac_q_ne) hLS_ne]
      dsimp only [L_S]
      rw [padicValRat.mul hL0_ne hprod_S_val0.1, hprod_S_val0.2, add_zero]
      dsimp only [Y_e]
      rw [Nat.padicValNat_def, Nat.multiplicity_mul hW_pos.ne' hM_pos.ne',
        ← Nat.padicValNat_def, ← Nat.padicValNat_def, Nat.cast_add]
      linarith
    exact ⟨q, Q.q, Θ_sharp, P_e, hQq_prime, hQq_mem, hq_norm, hQq_gt, hq_notS, hΘ, hPe_ne,
      hPe_int, hval_Pe, hPe_cong⟩

end Lib.BrumerStark
