module

import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.Analysis.Normed.Ring.Ultra
public import New.Reduction.Data.GeneralAdmissibleData
import New.Reduction.Data.GeneralMagnitudes
import Lib.Adelic.Adeles.StrongApproximation
import Lib.Weil.Construction.FiniteMultiplier
public import Lib.General.LinearAlgebra.Seysen

/-!
# Tight frames in `𝔞₀` via Seysen (1993) dual-basis reduction

A tight frame of length `h` is a finite family of vectors `y` of the lattice `𝔞₀`, counted with
multiplicities, such that `∑ y, (y† z) y = h z` for all `z`: a resolution of `h`.

* `New.General.Parameters.exists_isTightFrame_not_dvd`: a tight frame in `𝔞₀` of length `b > 0` prime
  to `p`.
* `New.General.Parameters.exists_coprime_tightFrames`: two tight frames in `𝔞₀` of coprime lengths
  `h₁, h₂` supplying a `HasUnitLinearForm` vector at every prime `p`.
* `New.General.Parameters.exists_isTightFrame_of_coprime_pair`: combining two coprime-length tight
  frames into a tight frame of every large length `m ≥ h₁ h₂ + R (h₁ + h₂)` with multiplicities
  at least `R`.
* `New.General.Data.exists_isTightFrame`: a tight frame of length `p₀ p₁ = D.M` with multiplicities
  at least `6 D.f D.b` and a unit linear form at every prime `p`.

## Implementation notes

We replace the `RelativeTightFrames` construction (which relied on unramifiedness of `E/E₀`) with
Seysen's dual-basis reduction (`Lib.Seysen.seysen_hermitian_skewAdjoint`) applied directly to the
polarized `ℤ`-lattice `𝔞₀ ⊂ TraceSpace (P.Φ s)` (`rank = 2 f`), together with:
1. the rank-1 cancellation operator `T_v(x) = n_v x - Tr_{E/K}(x v̄) v` applied to the already-known
   integral tight frame `P.isTightFrame_integralFrame s` of length `h₁ = P.integralFrameBound s`;
2. strong approximation (`denseRange_algebraMap_finAdele`) reduced modulo `p` in the Seysen basis
   for primes `p ∣ P.q₀`, and `1 ∈ 𝔞₀` for primes `p ∤ P.q₀`.

This handles arbitrary element-discriminant factors `n₀ ≥ 1`. The per-prime frames of
`RelativeTightFrames` enter only at primes `p ∤ q₁ s`, where they need no unramifiedness.
-/

@[expose] public section
open New New.IsTightFrame New.QuadField

open Polynomial Finset ComplexConjugate NumberField

namespace New.General

section Families

variable {E I J : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [Fintype J]

/-- The disjoint union of a tight frame `w` with multiplicities `m` and frame bound `M` and a tight
frame `w'` with multiplicities `m'` and frame bound `M'` is a tight frame with frame bound `M + M'`.
This disjoint union is the family `Sum.elim w w'` with multiplicities `Sum.elim m m'`. -/
lemma _root_.New.IsTightFrame.sumElim {w : I → E} {w' : J → E} {m : I → ℕ} {m' : J → ℕ} {M M' : ℕ}
    (hw : IsTightFrame w m M) (hw' : IsTightFrame w' m' M') :
    IsTightFrame (Sum.elim w w') (Sum.elim m m') (M + M') := by
  refine ⟨Sum.forall.2 ⟨hw.finiteImage_mem, hw'.finiteImage_mem⟩, fun σ τ ↦ ?_⟩
  simp [Fintype.sum_sum_type, hw.sum_mul_conj, hw'.sum_mul_conj, ite_add_ite]

end Families

/-- Let `d` be a prime with `d ≡ 7 mod 8`. An element of `K = ℚ(√-d)` fixed by complex conjugation
is rational. -/
lemma _root_.New.QuadField.exists_algebraMap_eq_of_star_eq {d : ℕ} [PrimeSevenModEight d]
    {a : QuadField d} (ha : star a = a) : ∃ q : ℚ, algebraMap ℚ (QuadField d) q = a := by
  let R : IntermediateField ℚ (QuadField d) :=
    (maximalRealSubfield (QuadField d)).toIntermediateField (by simp)
  have h_mem {x : QuadField d} : x ∈ R ↔ star x = x := mem_maximalRealSubfield_iff_star_eq
  have h_prime : (Module.finrank ℚ (QuadField d)).Prime := by
    simp [QuadField.finrank_eq_two, Nat.prime_two]
  have h_sqrt : QuadField.sqrtNegD d ∉ R := by
    simp [h_mem, neg_eq_self, Subtype.ext_iff, NeZero.ne]
  rcases (IntermediateField.isSimpleOrder_of_finrank_prime ℚ (QuadField d) h_prime).eq_bot_or_eq_top
    R with h_bot | h_top
  · exact IntermediateField.mem_bot.1 (h_bot.le (h_mem.2 ha))
  · exact absurd (h_top.ge IntermediateField.mem_top) h_sqrt

/-- Let `d` be a prime with `d ≡ 7 mod 8`. If a complex number `z` lies in `quadInt d`, the ring of
integers of `K = ℚ(√-d)` as a subring of `ℂ`, and is real, then `z` is a rational integer. -/
lemma exists_eq_intCast_of_mem_quadInt_of_conj_eq {d : ℕ} [PrimeSevenModEight d] {z : ℂ}
    (hz : z ∈ quadInt d) (h_real : conj z = z) : ∃ n : ℤ, z = n := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 (QuadField d), ((a : QuadField d) : ℂ) = z := RingHom.mem_range.1 hz
  have ha_real : star (a : QuadField d) = a :=
    Subtype.ext ((QuadField.coe_star_eq_conj d a).trans h_real)
  obtain ⟨q, hq⟩ : ∃ q : ℚ, algebraMap ℚ (QuadField d) q = a :=
    QuadField.exists_algebraMap_eq_of_star_eq ha_real
  have h_int : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (B := QuadField d), hq]
    exact a.isIntegral_coe
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, algebraMap ℤ ℚ n = q :=
    IsIntegrallyClosed.algebraMap_eq_of_integral h_int
  exact ⟨n, by simp [← hq]⟩

namespace Parameters

variable {P : Parameters} {s : ℕ}

/-- `periodFactor * conj (Φ τ y)` has absolute value 1 at the embedding `ιₚ : ℂ →+* ℂ_[p]` (the
instance `PadicPlace p`) for all `τ` in the CM type. These numbers are the coefficients of the
linear form `z ↦ periodFactor * ∑ τ, conj (Φ τ y) * Φ τ z`. -/
def HasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.E s) :
    Prop :=
  ∀ τ : InfinitePlace (P.E s), ‖(ιₚ (P.periodFactor s * conj (Φ τ y)) : ℂ_[p])‖ = 1

section SeysenSetup

open Module Submodule
open scoped RealInnerProductSpace

/-- Ambient `2 f`-dimensional real inner product space `WithLp 2 (ι → ℂ)`. Scaling the canonical
embeddings `τ ↦ Φ τ x` by `√2` realizes `Tr_{E/ℚ}(x * star y)` as the standard `ℝ`-inner product
with no custom `InnerProductSpace` boilerplate. -/
private abbrev TraceSpace (ι : Type*) := WithLp 2 (ι → ℂ)

private lemma finrank_traceSpace (P : Parameters) (s : ℕ) :
    Module.finrank ℝ (TraceSpace (P.Φ s)) = 2 * Fintype.card (P.Φ s) := by
  rw [(WithLp.linearEquiv 2 ℝ (P.Φ s → ℂ)).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Complex.finrank_real_complex, mul_comm]

/-- Scaled canonical embedding `E →ₗ[ℚ] TraceSpace (P.Φ s)` sending `x` to `τ ↦ √2 * Φ τ x`. -/
private noncomputable def traceEmb (P : Parameters) (s : ℕ) :
    P.E s →ₗ[ℚ] TraceSpace (P.Φ s) where
  toFun x := WithLp.toLp 2 fun τ ↦ (Real.sqrt 2 : ℂ) * Φ τ x
  map_add' x y := by ext τ; simp [mul_add]
  map_smul' q x := by
    ext τ
    simp only [PiLp.smul_apply, RingHom.id_apply, Rat.smul_def, map_mul, map_ratCast]
    ring

private lemma traceEmb_injective (P : Parameters) (s : ℕ) :
    Function.Injective (P.traceEmb s) := by
  intro x y hxy
  have hτ : (Real.sqrt 2 : ℂ) * Φ (P.tautPlace s) x =
      (Real.sqrt 2 : ℂ) * Φ (P.tautPlace s) y := by
    simpa [traceEmb] using congrArg (fun u : TraceSpace (P.Φ s) ↦ u (P.tautPlace s)) hxy
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  exact (Φ (P.tautPlace s)).injective (mul_left_cancel₀ hsq hτ)

private lemma trace_rat_quadField (P : Parameters) (a : P.K) :
    (Algebra.trace ℚ P.K a : ℝ) = 2 * (a : ℂ).re := by
  rw [New.trace_eq_sum_Φ (E := P.K) a, Fintype.sum_unique]
  have hu : InfinitePlace.mk P.K.val.toRingHom = (default : InfinitePlace P.K) :=
    Subsingleton.elim _ _
  rcases Φ_mk_eq_or_star_eq (E := P.K) P.K.val.toRingHom with h | h
  · rw [← hu, h]
    rfl
  · have h0 : Φ (InfinitePlace.mk P.K.val.toRingHom) = star P.K.val.toRingHom :=
      calc Φ (InfinitePlace.mk P.K.val.toRingHom)
          = star (star (Φ (InfinitePlace.mk P.K.val.toRingHom))) := (star_star _).symm
        _ = star P.K.val.toRingHom := congrArg star h
    rw [← hu, h0]
    simp

private lemma traceEmb_inner (P : Parameters) (s : ℕ) (x y : P.E s) :
    ⟪P.traceEmb s x, P.traceEmb s y⟫ =
      (Algebra.trace ℚ (P.E s) (x * star y) : ℝ) := by
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h_re : ⟪P.traceEmb s x, P.traceEmb s y⟫ =
      2 * (∑ τ : P.Φ s, Φ τ x * conj (Φ τ y)).re := by
    rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [traceEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Complex.inner]
    have hcm : ((Real.sqrt 2 : ℂ) * Φ τ y * conj ((Real.sqrt 2 : ℂ) * Φ τ x)).re =
        2 * (Φ τ x * conj (Φ τ y)).re := by
      calc ((Real.sqrt 2 : ℂ) * Φ τ y * conj ((Real.sqrt 2 : ℂ) * Φ τ x)).re
          = (conj ((Real.sqrt 2 : ℂ) * Φ τ y * conj ((Real.sqrt 2 : ℂ) * Φ τ x))).re :=
              (Complex.conj_re _).symm
        _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) * (Φ τ x * conj (Φ τ y))).re := by
            simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
            congr 1
            ring
        _ = (((2 : ℝ) : ℂ) * (Φ τ x * conj (Φ τ y))).re := by
            congr 2
            exact_mod_cast h2
        _ = 2 * (Φ τ x * conj (Φ τ y)).re := by simp
    exact hcm
  rw [h_re, ← Algebra.trace_trace (R := ℚ) (S := P.K) (T := P.E s)]
  rw [P.trace_rat_quadField]
  congr 2
  rw [coe_trace_eq_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul, map_star_complex, ← starRingEnd_apply]

private lemma traceEmb_norm_sq (P : Parameters) (s : ℕ) (x : P.E s) :
    ‖P.traceEmb s x‖ ^ 2 = 2 * ∑ τ : P.Φ s, ‖Φ τ x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [traceEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]

/-- Skew-adjoint operator `J` representing multiplication by `√(-d)` on `TraceSpace (P.Φ s)`. -/
private noncomputable def skewJ (P : Parameters) (s : ℕ) :
    TraceSpace (P.Φ s) →ₗ[ℝ] TraceSpace (P.Φ s) where
  toFun u := WithLp.toLp 2 fun τ ↦ (Complex.I * (Real.sqrt P.d : ℂ)) * u τ
  map_add' u v := by ext τ; simp [mul_add]
  map_smul' r u := by ext τ; simp [Complex.real_smul]; ring

private lemma skewJ_sq (P : Parameters) (s : ℕ) (u : TraceSpace (P.Φ s)) :
    P.skewJ s (P.skewJ s u) = (-(P.d : ℝ)) • u := by
  ext τ
  simp only [skewJ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.smul_apply,
    Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_natCast]
  have hd : (Real.sqrt P.d : ℂ) ^ 2 = (P.d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg P.d)
  linear_combination (Complex.I ^ 2 * u τ) * hd + ((P.d : ℂ) * u τ) * Complex.I_sq

private lemma skewJ_skew (P : Parameters) (s : ℕ) (u v : TraceSpace (P.Φ s)) :
    ⟪P.skewJ s u, v⟫ = -⟪u, P.skewJ s v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [skewJ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Complex.inner,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  have heq : v τ * (-(Complex.I) * (Real.sqrt P.d : ℂ) * conj (u τ)) =
      -(Complex.I * (Real.sqrt P.d : ℂ) * v τ * conj (u τ)) := by ring
  rw [heq, Complex.neg_re]

private lemma skewJ_traceEmb (P : Parameters) (s : ℕ) (x : P.E s) :
    P.skewJ s (P.traceEmb s x) =
      P.traceEmb s (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) * x) := by
  ext τ
  simp only [skewJ, traceEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, map_mul,
    P.phi_algebraMap s τ, QuadField.sqrtNegD_coe]
  ring

private lemma coeff_skewJ_expand (P : Parameters) (s : ℕ) (τ σ : P.Φ s)
    (v w : TraceSpace (P.Φ s)) :
    ((((1 / 2 : ℝ) * ⟪WithLp.toLp 2 (Pi.single τ (1 : ℂ)), v⟫) • w +
      ((1 / (2 * (P.d : ℝ))) * ⟪WithLp.toLp 2 (Pi.single τ (1 : ℂ)), P.skewJ s v⟫) •
        P.skewJ s w) σ) =
      (1 / 2 : ℂ) * conj (v τ) * w σ := by
  have hd_ne : (P.d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.d_prime.ne_zero
  have hd_sq : Real.sqrt P.d * Real.sqrt P.d = (P.d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h1 : ⟪WithLp.toLp 2 (Pi.single τ (1 : ℂ)), v⟫ = (v τ).re := by
    rw [PiLp.inner_apply, Finset.sum_eq_single τ
      (fun ρ _ hρ ↦ by simp [Pi.single_eq_of_ne hρ])
      (fun h ↦ absurd (Finset.mem_univ τ) h)]
    simp [Complex.inner]
  have h2 : ⟪WithLp.toLp 2 (Pi.single τ (1 : ℂ)), P.skewJ s v⟫ = -Real.sqrt P.d * (v τ).im := by
    rw [PiLp.inner_apply, Finset.sum_eq_single τ
      (fun ρ _ hρ ↦ by simp [Pi.single_eq_of_ne hρ])
      (fun h ↦ absurd (Finset.mem_univ τ) h)]
    simp [skewJ, Complex.inner, mul_assoc]
  rw [h1, h2]
  simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, skewJ, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hconj : conj (v τ) = ((v τ).re : ℂ) - ((v τ).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hconj]
  push_cast
  have h_coeff : ((1 / 2 : ℂ) * ((v τ).re : ℂ) +
      (1 / (2 * (P.d : ℂ))) * (-(Real.sqrt P.d : ℂ) * ((v τ).im : ℂ)) *
        (Complex.I * (Real.sqrt P.d : ℂ))) =
      (1 / 2 : ℂ) * (((v τ).re : ℂ) - ((v τ).im : ℂ) * Complex.I) := by
    have hdc : (Real.sqrt P.d : ℂ) * (Real.sqrt P.d : ℂ) = (P.d : ℂ) := by exact_mod_cast hd_sq
    have hdc_ne : (P.d : ℂ) ≠ 0 := by exact_mod_cast hd_ne
    calc (1 / 2 : ℂ) * ((v τ).re : ℂ) +
          (1 / (2 * (P.d : ℂ))) * (-(Real.sqrt P.d : ℂ) * ((v τ).im : ℂ)) *
            (Complex.I * (Real.sqrt P.d : ℂ))
        = (1 / 2 : ℂ) * ((v τ).re : ℂ) -
            ((Real.sqrt P.d : ℂ) * (Real.sqrt P.d : ℂ) / (P.d : ℂ)) *
              ((1 / 2 : ℂ) * ((v τ).im : ℂ) * Complex.I) := by ring
      _ = (1 / 2 : ℂ) * ((v τ).re : ℂ) - 1 * ((1 / 2 : ℂ) * ((v τ).im : ℂ) * Complex.I) := by
            rw [hdc, div_self hdc_ne]
      _ = (1 / 2 : ℂ) * (((v τ).re : ℂ) - ((v τ).im : ℂ) * Complex.I) := by ring
  linear_combination (w σ) * h_coeff

/-- The polarized lattice `𝔞₀ = { y ∈ E | finiteImage id y ∈ Ô E }` as a `ℤ`-submodule of
`TraceSpace (P.Φ s)` via `traceEmb`. -/
private def polarizedLattice (P : Parameters) (s : ℕ) : Submodule ℤ (TraceSpace (P.Φ s)) where
  carrier := { u | ∃ y : P.E s, finiteImage id y ∈ Ô (P.E s) ∧ P.traceEmb s y = u }
  zero_mem' := ⟨0, by simp [finiteImage_id_eq_inv_alpha_mul], map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, ?_, map_add _ _ _⟩
    rw [finiteImage_id_eq_inv_alpha_mul, map_add, mul_add]
    exact add_mem hx hy
  smul_mem' := by
    rintro n _ ⟨x, hx, rfl⟩
    refine ⟨n • x, ?_, map_zsmul _ _ _⟩
    rw [finiteImage_id_eq_inv_alpha_mul, zsmul_eq_mul, map_mul, map_intCast, mul_left_comm]
    have hn_mem : (n : 𝔸f (P.E s)) ∈ Ô (P.E s) := by
      simpa only [zsmul_one] using zsmul_mem (one_mem (Ô (P.E s))) n
    exact mul_mem hn_mem hx

private lemma exists_nat_eq_sum_norm_sq {P : Parameters} {s : ℕ} {y : P.E s}
    (hy : finiteImage id y ∈ Ô (P.E s)) (hy_ne : y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (∑ τ : P.Φ s, Φ τ y * conj (Φ τ y)) = (n : ℂ) ∧
      (∑ τ : P.Φ s, ‖Φ τ y‖ ^ 2) = (n : ℝ) := by
  have hq : (∑ τ : P.Φ s, Φ τ y * conj (Φ τ y)) ∈ quadInt P.d := sum_mul_conj_mem_quadInt hy hy
  have hreal : conj (∑ τ : P.Φ s, Φ τ y * conj (Φ τ y)) =
      ∑ τ : P.Φ s, Φ τ y * conj (Φ τ y) := by
    simp [map_sum, mul_comm]
  obtain ⟨m, hm⟩ := exists_eq_intCast_of_mem_quadInt_of_conj_eq hq hreal
  have hsum_real : (∑ τ : P.Φ s, Φ τ y * conj (Φ τ y)) =
      ((∑ τ : P.Φ s, ‖Φ τ y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpos : (0 : ℝ) < ∑ τ : P.Φ s, ‖Φ τ y‖ ^ 2 := by
    have h0 : 0 < ‖Φ (P.tautPlace s) y‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 ((map_ne_zero (Φ (P.tautPlace s))).2 hy_ne))
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (fun τ _ ↦ sq_nonneg ‖Φ τ y‖) (Finset.mem_univ (P.tautPlace s)))
  have hm_pos : (0 : ℤ) < m := by
    have hcast : (m : ℝ) = ∑ τ : P.Φ s, ‖Φ τ y‖ ^ 2 := by
      exact_mod_cast hm.symm.trans hsum_real
    exact_mod_cast (hcast.symm ▸ hpos)
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
  have hm_c' : (m : ℂ) = ((m.toNat : ℕ) : ℂ) := by exact_mod_cast hm_nat.symm
  have hm_r' : (m : ℝ) = ((m.toNat : ℕ) : ℝ) := by exact_mod_cast hm_nat.symm
  have hcast : (m : ℝ) = ∑ τ : P.Φ s, ‖Φ τ y‖ ^ 2 := by
    exact_mod_cast hm.symm.trans hsum_real
  exact ⟨m.toNat, Int.pos_iff_toNat_pos.1 hm_pos, hm.trans hm_c', hcast.symm.trans hm_r'⟩

private lemma polarizedLattice_norm_lb (P : Parameters) (s : ℕ) {u : TraceSpace (P.Φ s)}
    (hu : u ∈ P.polarizedLattice s) (hu_ne : u ≠ 0) :
    Real.sqrt 2 ≤ ‖u‖ := by
  obtain ⟨y, hy, rfl⟩ := hu
  have hy_ne : y ≠ 0 := fun h ↦ hu_ne (by simp [h])
  obtain ⟨n, hn_pos, -, hn_real⟩ := exists_nat_eq_sum_norm_sq hy hy_ne
  rw [Real.sqrt_le_left (norm_nonneg _), traceEmb_norm_sq, hn_real]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  linarith

private instance discreteTopology_polarizedLattice (P : Parameters) (s : ℕ) :
    DiscreteTopology (P.polarizedLattice s) := by
  have hc2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  exact DiscreteTopology.of_forall_le_norm hc2 fun u hu ↦ by
    simpa [Submodule.norm_coe] using
      P.polarizedLattice_norm_lb s u.2 fun h0 ↦ hu (Subtype.ext h0)

private instance isZLattice_polarizedLattice (P : Parameters) (s : ℕ) :
    IsZLattice ℝ (P.polarizedLattice s) := by
  refine ⟨eq_top_iff.2 ?_⟩
  obtain ⟨e, -, he⟩ := exists_mixedEquiv (E := P.E s)
  let e₂ : mixedEmbedding.mixedSpace (P.E s) ≃ₗ[ℝ] TraceSpace (P.Φ s) :=
    e.trans (WithLp.linearEquiv 2 ℝ (P.Φ s → ℂ)).symm
  let b := (mixedEmbedding.latticeBasis (P.E s)).map e₂
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  let v : 𝓞 (P.E s) := NumberField.RingOfIntegers.basis (P.E s) i
  have hv_mem : P.traceEmb s (v : P.E s) ∈ P.polarizedLattice s :=
    ⟨v, finiteImage_coe_mem v, rfl⟩
  have hb_eq : b i = (Real.sqrt 2)⁻¹ • P.traceEmb s (v : P.E s) := by
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    have hmixed : mixedEmbedding (P.E s) (v : P.E s) = mixedEmbedding.latticeBasis (P.E s) i := by
      rw [mixedEmbedding.latticeBasis_apply, NumberField.integralBasis_apply]
    ext τ
    simp only [b, Basis.map_apply, e₂, LinearEquiv.trans_apply, WithLp.coe_symm_linearEquiv,
      ← hmixed, he, PiLp.smul_apply, Complex.real_smul, traceEmb, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, Complex.ofReal_inv]
    field_simp [hsqrt]
  rw [hb_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hv_mem)

private lemma mem_dual_polarizedLattice_iff (P : Parameters) (s : ℕ) (u : TraceSpace (P.Φ s)) :
    u ∈ ZLattice.dual (P.polarizedLattice s) ↔
      ∃ y : P.E s, finiteImage id y ∈ Ô (P.E s) ∧
        P.traceEmb s (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * y) = u := by
  have hj : (WeilData.j : P.E s) =
      -(algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d))⁻¹ := by
    rw [P.weilData_j_eq]
    congr 2
    exact (Φ (P.tautPlace s)).injective (by simp [P.phi_algebraMap])
  constructor
  · intro hu
    let zfun : P.Φ s → ℂ := fun τ ↦ conj (u τ) / (Real.sqrt 2 : ℂ)
    have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
    have hpair_re (b : P.E s) :
        ∑ τ : P.Φ s, 2 * (Φ τ b * zfun τ).re = ⟪P.traceEmb s b, u⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [zfun, traceEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Complex.inner]
      have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h_id : (2 : ℂ) * (Φ τ b * (conj (u τ) / (Real.sqrt 2 : ℂ))) =
          conj (u τ * conj ((Real.sqrt 2 : ℂ) * Φ τ b)) := by
        calc (2 : ℂ) * (Φ τ b * (conj (u τ) / (Real.sqrt 2 : ℂ)))
            = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * (Φ τ b * conj (u τ) / (Real.sqrt 2 : ℂ)) := by
                have hc2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast h2
                rw [hc2]; ring
          _ = (Real.sqrt 2 : ℂ) * Φ τ b * conj (u τ) := by field_simp [hsqrt2_ne]
          _ = conj (u τ * conj ((Real.sqrt 2 : ℂ) * Φ τ b)) := by
              simp [map_mul, Complex.conj_ofReal, mul_comm]
      have hre := congrArg Complex.re h_id
      rw [Complex.conj_re] at hre
      simpa using hre
    have h_rat (b : P.E s) : ∃ q : ℚ, ∑ τ : P.Φ s, 2 * (Φ τ b * zfun τ).re = q := by
      rw [hpair_re]
      let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 (P.E s))
      let ω := NumberField.integralBasis (P.E s)
      have h_int (i : ι) : ∃ m : ℤ, ⟪P.traceEmb s (ω i), u⟫ = m := by
        have hmem : P.traceEmb s (ω i) ∈ P.polarizedLattice s := by
          rw [NumberField.integralBasis_apply]
          exact ⟨_, finiteImage_coe_mem _, rfl⟩
        obtain ⟨m, hm⟩ := (ZLattice.mem_dual).1 hu (P.traceEmb s (ω i)) hmem
        exact ⟨m, by rw [real_inner_comm]; exact hm⟩
      choose m hm using h_int
      refine ⟨∑ i : ι, ω.repr b i * m i, ?_⟩
      have hb : b = ∑ i, ω.repr b i • ω i := (ω.sum_repr b).symm
      have hsm (q : ℚ) (x : P.E s) : P.traceEmb s (q • x) = (q : ℝ) • P.traceEmb s x := by
        ext τ
        simp only [PiLp.smul_apply, traceEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
          Complex.real_smul, Rat.smul_def, map_mul, map_ratCast]
        push_cast
        ring
      have hb_sum : P.traceEmb s b = ∑ i : ι, (ω.repr b i : ℝ) • P.traceEmb s (ω i) := by
        calc P.traceEmb s b = P.traceEmb s (∑ i, ω.repr b i • ω i) := congrArg (P.traceEmb s) hb
          _ = ∑ i, P.traceEmb s (ω.repr b i • ω i) := map_sum _ _ _
          _ = ∑ i, (ω.repr b i : ℝ) • P.traceEmb s (ω i) := by
                refine Finset.sum_congr rfl fun i _ ↦ hsm _ _
      calc ⟪P.traceEmb s b, u⟫
          = ⟪∑ i : ι, (ω.repr b i : ℝ) • P.traceEmb s (ω i), u⟫ := by rw [hb_sum]
        _ = ∑ i : ι, (ω.repr b i : ℝ) * ⟪P.traceEmb s (ω i), u⟫ := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
        _ = ↑(∑ i : ι, ω.repr b i * m i) := by
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ by rw [hm i]
    obtain ⟨w, hw⟩ := exists_eq_Φ_of_forall_sum_re_rat h_rat
    let z : P.E s := star w
    have hu_eq : P.traceEmb s z = u := by
      ext τ
      have hwτ : Φ τ w = conj (u τ) / (Real.sqrt 2 : ℂ) := (congrFun hw τ).symm
      change (Real.sqrt 2 : ℂ) * Φ τ (star w) = u τ
      rw [map_star_complex, Complex.star_def, hwτ, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      field_simp [hsqrt2_ne]
    let y : P.E s := algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) * z
    have hy_inv : algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * y = z := by
      have hne : QuadField.sqrtNegD P.d ≠ 0 := by simp [Subtype.ext_iff, P.d_prime.ne_zero]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    have hy_fin : finiteImage id y ∈ Ô (P.E s) := by
      have h_dual_all : ∀ o ∈ Ô (P.E s),
          stdLattice.selfDualAddChar (P.E s) (o * star (finiteImage id y)) = 1 := by
        have h_img (x : P.E s) (hx : finiteImage id x ∈ Ô (P.E s)) :
            stdLattice.selfDualAddChar (P.E s) (finiteImage id x * star (finiteImage id y)) = 1 := by
          have hz_star : star z = WeilData.j * star y := by
            have hstar_sq : star (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)) =
                -algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) := by
              rw [← map_star_CM, QuadField.star_sqrtNegD, map_neg]
            have hstar_y : star y = -algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) * star z := by
              simp [y, star_mul', hstar_sq]
            have hne : algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) ≠ 0 := by
              simp [Subtype.ext_iff, P.d_prime.ne_zero]
            rw [hj, hstar_y]
            field_simp [hne]
          have hαw : (P.α s) = WeilData.α := rfl
          have h_eq : (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j *
                (WeilData.α : (𝔸f (P.E s))ˣ).val * star (WeilData.α : (𝔸f (P.E s))ˣ).val) *
              (finiteImage id x * star (finiteImage id y)) =
              algebraMap (P.E s) (𝔸f (P.E s)) (x * star z) := by
            simp only [finiteImage_id_eq_inv_alpha_mul, hαw, star_mul', star_algebraMap_finAdele,
              hz_star, map_mul]
            have hα1 : (WeilData.α : (𝔸f (P.E s))ˣ).val * (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val = 1 :=
              Units.mul_inv _
            have hα2 : star (WeilData.α : (𝔸f (P.E s))ˣ).val *
                star (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val = 1 := by
              rw [← star_mul', Units.mul_inv, star_one]
            calc (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j *
                    (WeilData.α : (𝔸f (P.E s))ˣ).val * star (WeilData.α : (𝔸f (P.E s))ˣ).val) *
                  (((WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x) *
                    (star (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val *
                      algebraMap (P.E s) (𝔸f (P.E s)) (star y)))
                = ((WeilData.α : (𝔸f (P.E s))ˣ).val * (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val) *
                    (star (WeilData.α : (𝔸f (P.E s))ˣ).val *
                      star (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val) *
                    (algebraMap (P.E s) (𝔸f (P.E s)) x *
                      (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j *
                        algebraMap (P.E s) (𝔸f (P.E s)) (star y))) := by ring
              _ = algebraMap (P.E s) (𝔸f (P.E s)) x *
                    (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j *
                      algebraMap (P.E s) (𝔸f (P.E s)) (star y)) := by
                  rw [hα1, hα2, one_mul, one_mul]
          rw [stdLattice.selfDualAddChar_apply, h_eq, ψf_coe]
          obtain ⟨m, hm⟩ := (ZLattice.mem_dual).1 hu (P.traceEmb s x) ⟨x, hx, rfl⟩
          have hm' : (Algebra.trace ℚ (P.E s) (x * star z) : ℝ) = m := by
            rw [real_inner_comm, ← hu_eq, P.traceEmb_inner] at hm
            exact hm
          have hq_eq : (Algebra.trace ℚ (P.E s) (x * star z) : ℚ) = m := by
            exact_mod_cast hm'
          rw [hq_eq]
          simp only [Real.fourierChar]
          exact Complex.exp_eq_one_iff.2 ⟨m, by push_cast; ring⟩
        let t := star (finiteImage id y)
        intro o ho
        have hcont : Continuous fun r : 𝔸f (P.E s) ↦ stdLattice.selfDualAddChar (P.E s) (r * t) :=
          stdLattice.continuous_selfDualAddChar.comp (continuous_mul_const t)
        have hd : DenseRange (finiteImage id : P.E s → 𝔸f (P.E s)) := by
          let h_homeo : 𝔸f (P.E s) ≃ₜ 𝔸f (P.E s) :=
            { toFun := fun r ↦ (P.α s)⁻¹.val * r
              invFun := fun r ↦ (P.α s).val * r
              left_inv := fun r ↦ by simp [← mul_assoc]
              right_inv := fun r ↦ by simp [← mul_assoc]
              continuous_toFun := continuous_const_mul _
              continuous_invFun := continuous_const_mul _ }
          exact h_homeo.surjective.denseRange.comp denseRange_algebraMap_finAdele
            h_homeo.continuous
        have ho_cl : o ∈ closure ((Ô (P.E s) : Set (𝔸f (P.E s))) ∩ Set.range (finiteImage id)) := by
          rw [_root_.mem_closure_iff]
          intro V hV hoV
          obtain ⟨z', hz'V, hz'O⟩ := hd.exists_mem_open (hV.inter isOpen_Ô) ⟨o, hoV, ho⟩
          exact ⟨finiteImage id z', hz'V, hz'O, z', rfl⟩
        have h_closed : IsClosed {r : 𝔸f (P.E s) | stdLattice.selfDualAddChar (P.E s) (r * t) = 1} :=
          isClosed_eq hcont continuous_const
        exact h_closed.closure_subset_iff.2 (by rintro _ ⟨hxO, x, rfl⟩; exact h_img x hxO) ho_cl
      have hstar_mem : star (finiteImage id y) ∈ Ô (P.E s) :=
        (stdLattice.forall_selfDualAddChar_mul_eq_one_iff _).1 fun o ho ↦ by
          simpa [mul_comm o] using h_dual_all o ho
      simpa using star_mem_Ô hstar_mem
    exact ⟨y, hy_fin, by rw [hy_inv, hu_eq]⟩
  · rintro ⟨y, hy, rfl⟩
    rw [ZLattice.mem_dual]
    rintro _ ⟨x, hx, rfl⟩
    have h_eq_j : star (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * y) =
        WeilData.j * star y := by
      have hstar_inv : star (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹) = WeilData.j := by
        rw [map_inv₀, star_inv₀, ← map_star_CM, QuadField.star_sqrtNegD, map_neg, inv_neg, hj]
      rw [star_mul', hstar_inv, mul_comm]
    have h_inner_eq : ⟪P.traceEmb s (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * y),
        P.traceEmb s x⟫ = (Algebra.trace ℚ (P.E s) (x * (WeilData.j * star y)) : ℝ) := by
      rw [real_inner_comm, P.traceEmb_inner, h_eq_j]
    have hαw : (P.α s) = WeilData.α := rfl
    have h_adele : algebraMap (P.E s) (𝔸f (P.E s)) (x * (WeilData.j * star y)) =
        (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j *
          (WeilData.α : (𝔸f (P.E s))ˣ).val * star (WeilData.α : (𝔸f (P.E s))ˣ).val) *
          (finiteImage id x * star (finiteImage id y)) := by
      simp only [finiteImage_id_eq_inv_alpha_mul, hαw, star_mul', star_algebraMap_finAdele]
      have hα1 : (WeilData.α : (𝔸f (P.E s))ˣ).val * (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val = 1 :=
        Units.mul_inv _
      have hα2 : star (WeilData.α : (𝔸f (P.E s))ˣ).val *
          star (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val = 1 := by
        rw [← star_mul', Units.mul_inv, star_one]
      calc algebraMap (P.E s) (𝔸f (P.E s)) (x * (WeilData.j * star y))
          = algebraMap (P.E s) (𝔸f (P.E s)) x *
              (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j *
                algebraMap (P.E s) (𝔸f (P.E s)) (star y)) := by simp [map_mul]
        _ = ((WeilData.α : (𝔸f (P.E s))ˣ).val * (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val) *
              (star (WeilData.α : (𝔸f (P.E s))ˣ).val *
                star (WeilData.α : (𝔸f (P.E s))ˣ)⁻¹.val) *
              (algebraMap (P.E s) (𝔸f (P.E s)) x *
                (algebraMap (P.E s) (𝔸f (P.E s)) WeilData.j *
                  algebraMap (P.E s) (𝔸f (P.E s)) (star y))) := by
            rw [hα1, hα2, one_mul, one_mul]
        _ = _ := by ring
    have h_char : stdLattice.selfDualAddChar (P.E s) (finiteImage id x * star (finiteImage id y)) = 1 :=
      stdLattice.selfDualAddChar_eq_one_of_mem (mul_mem hx (star_mem_Ô hy))
    rw [stdLattice.selfDualAddChar_apply, ← h_adele, ψf_coe] at h_char
    simp only [Real.fourierChar] at h_char
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h_char
    push_cast at hm
    have h_tr_c : ((Algebra.trace ℚ (P.E s) (x * (WeilData.j * star y)) : ℝ) : ℂ) = (m : ℂ) := by
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
      have hmul : ((Algebra.trace ℚ (P.E s) (x * (WeilData.j * star y)) : ℝ) : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        calc ((Algebra.trace ℚ (P.E s) (x * (WeilData.j * star y)) : ℝ) : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I)
            = 2 * (Real.pi : ℂ) *
                ((Algebra.trace ℚ (P.E s) (x * (WeilData.j * star y)) : ℝ) : ℂ) * Complex.I := by
                  ring
          _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      exact mul_right_cancel₀ h2piI hmul
    exact ⟨m, by rw [h_inner_eq]; exact_mod_cast h_tr_c⟩

private lemma dual_polarizedLattice_norm_lb (P : Parameters) (s : ℕ) {u : TraceSpace (P.Φ s)}
    (hu : u ∈ ZLattice.dual (P.polarizedLattice s)) (hu_ne : u ≠ 0) :
    Real.sqrt (2 / P.d) ≤ ‖u‖ := by
  obtain ⟨y, hy, rfl⟩ := (mem_dual_polarizedLattice_iff P s u).1 hu
  have hy_ne : y ≠ 0 := fun h ↦ hu_ne (by simp [h])
  obtain ⟨n, hn_pos, -, hn_real⟩ := exists_nat_eq_sum_norm_sq hy hy_ne
  have hnorm : ‖P.traceEmb s (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * y)‖ ^ 2 =
      2 * (n : ℝ) / P.d := by
    rw [traceEmb_norm_sq]
    have hsq (τ : P.Φ s) : ‖Φ τ (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * y)‖ ^ 2 =
        ‖Φ τ y‖ ^ 2 / P.d := by
      rw [map_mul, map_inv₀ (algebraMap P.K (P.E s)), map_inv₀ (Φ τ), P.phi_algebraMap s τ,
        norm_mul, norm_inv, QuadField.sqrtNegD_coe, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_eq_div]
    simp_rw [hsq, ← Finset.sum_div, hn_real, mul_div_assoc]
  rw [Real.sqrt_le_left (norm_nonneg _), hnorm]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end SeysenSetup

section RankOneCancel

/-- For `v ∈ 𝔞₀` with `h(v, v) = nv`, the `K`-linear operator `T_v(x) = nv * x - Tr_{E/K}(x * v̄) * v`
preserves `𝔞₀` and maps a tight frame of length `H₁` to `H₁ * nv² * I - H₁ * nv * P_v`. -/
private noncomputable def cancelOp (P : Parameters) (s : ℕ) (v : P.E s) (nv : ℕ) (x : P.E s) :
    P.E s :=
  (nv : P.E s) * x - algebraMap P.K (P.E s) (Algebra.trace P.K (P.E s) (x * star v)) * v

private lemma cancelOp_mem {P : Parameters} {s : ℕ} {v x : P.E s} {nv : ℕ}
    (hv : finiteImage id v ∈ Ô (P.E s)) (hx : finiteImage id x ∈ Ô (P.E s)) :
    finiteImage id (P.cancelOp s v nv x) ∈ Ô (P.E s) := by
  have htr_mem : (algebraMap P.K (P.E s) (Algebra.trace P.K (P.E s) (x * star v)) : 𝔸f (P.E s)) ∈
      Ô (P.E s) := by
    have hq : ((Algebra.trace P.K (P.E s) (x * star v) : P.K) : ℂ) ∈ quadInt P.d := by
      rw [coe_trace_eq_sum]
      simp only [map_mul, map_star_complex, Complex.star_def]
      exact sum_mul_conj_mem_quadInt hx hv
    obtain ⟨a, ha⟩ := RingHom.mem_range.1 hq
    have heq : Algebra.trace P.K (P.E s) (x * star v) = (a : P.K) := Subtype.ext ha.symm
    rw [heq]
    exact algebraMap_mem_Ô.2 (RingOfIntegers.isIntegral_coe a).algebraMap
  have h1 : finiteImage id ((nv : P.E s) * x) ∈ Ô (P.E s) := by
    rw [finiteImage_id_eq_inv_alpha_mul, map_mul, map_natCast, mul_left_comm]
    have hnv_mem : (nv : 𝔸f (P.E s)) ∈ Ô (P.E s) := by
      simpa only [nsmul_one] using nsmul_mem (one_mem (Ô (P.E s))) nv
    exact mul_mem hnv_mem hx
  have h2 : finiteImage id
      (algebraMap P.K (P.E s) (Algebra.trace P.K (P.E s) (x * star v)) * v) ∈ Ô (P.E s) := by
    rw [finiteImage_id_eq_inv_alpha_mul, map_mul, mul_left_comm]
    exact mul_mem htr_mem hv
  rw [cancelOp, finiteImage_id_eq_inv_alpha_mul, map_sub, mul_sub]
  exact sub_mem (by simpa only [finiteImage_id_eq_inv_alpha_mul] using h1)
    (by simpa only [finiteImage_id_eq_inv_alpha_mul] using h2)

private lemma sum_cancelOp_tightFrame {P : Parameters} {s : ℕ} {I : Type} [Fintype I]
    {x : I → P.E s} {c : I → ℕ} {H₁ : ℕ} (hx : IsTightFrame x c H₁)
    {v : P.E s} {nv : ℕ} (hnv : (∑ τ : P.Φ s, Φ τ v * conj (Φ τ v)) = (nv : ℂ))
    (σ τ : P.Φ s) :
    ∑ k : I, (c k : ℂ) * Φ σ (P.cancelOp s v nv (x k)) *
        conj (Φ τ (P.cancelOp s v nv (x k))) =
      (if σ = τ then ((H₁ * nv ^ 2 : ℕ) : ℂ) else 0) -
        ((H₁ * nv : ℕ) : ℂ) * (Φ σ v * conj (Φ τ v)) := by
  have hphi (k : I) (ρ : P.Φ s) :
      Φ ρ (P.cancelOp s v nv (x k)) =
        (nv : ℂ) * Φ ρ (x k) - (∑ μ : P.Φ s, Φ μ (x k) * conj (Φ μ v)) * Φ ρ v := by
    simp only [cancelOp, map_sub, map_mul, map_natCast, P.phi_algebraMap s ρ, coe_trace_eq_sum]
    congr 2
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_star_complex, ← starRingEnd_apply]
  have hconj (k : I) (ρ : P.Φ s) :
      conj (Φ ρ (P.cancelOp s v nv (x k))) =
        (nv : ℂ) * conj (Φ ρ (x k)) -
          (∑ ν : P.Φ s, conj (Φ ν (x k)) * Φ ν v) * conj (Φ ρ v) := by
    rw [hphi]
    simp only [map_sub, map_mul, map_natCast, map_sum, Complex.conj_conj]
  have hterm (k : I) :
      (c k : ℂ) * Φ σ (P.cancelOp s v nv (x k)) * conj (Φ τ (P.cancelOp s v nv (x k))) =
        (nv : ℂ) ^ 2 * ((c k : ℂ) * (Φ σ (x k) * conj (Φ τ (x k)))) -
        (nv : ℂ) * conj (Φ τ v) *
          (∑ ν : P.Φ s, Φ ν v * ((c k : ℂ) * (Φ σ (x k) * conj (Φ ν (x k))))) -
        (nv : ℂ) * Φ σ v *
          (∑ μ : P.Φ s, conj (Φ μ v) * ((c k : ℂ) * (Φ μ (x k) * conj (Φ τ (x k))))) +
        Φ σ v * conj (Φ τ v) *
          ∑ μ : P.Φ s, ∑ ν : P.Φ s,
            conj (Φ μ v) * Φ ν v * ((c k : ℂ) * (Φ μ (x k) * conj (Φ ν (x k)))) := by
    rw [hphi k σ, hconj k τ]
    have hsub :
        (↑nv * Φ σ (x k) - (∑ μ : P.Φ s, Φ μ (x k) * conj (Φ μ v)) * Φ σ v) *
          (↑nv * conj (Φ τ (x k)) - (∑ ν : P.Φ s, conj (Φ ν (x k)) * Φ ν v) * conj (Φ τ v)) =
        ↑nv ^ 2 * (Φ σ (x k) * conj (Φ τ (x k))) -
          ↑nv * conj (Φ τ v) * (Φ σ (x k) * ∑ ν : P.Φ s, conj (Φ ν (x k)) * Φ ν v) -
          ↑nv * Φ σ v * (conj (Φ τ (x k)) * ∑ μ : P.Φ s, Φ μ (x k) * conj (Φ μ v)) +
          Φ σ v * conj (Φ τ v) *
            ((∑ μ : P.Φ s, Φ μ (x k) * conj (Φ μ v)) *
              (∑ ν : P.Φ s, conj (Φ ν (x k)) * Φ ν v)) := by ring
    rw [mul_assoc, hsub]
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      · congr 1
        · ring
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring
      · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : I, (c i : ℂ) * (Φ σ (x i) * conj (Φ τ (x i))) =
      if σ = τ then (H₁ : ℂ) else 0 := hx.sum_mul_conj σ τ
  have h2 : ∑ k : I, ∑ ν : P.Φ s, Φ ν v * ((c k : ℂ) * (Φ σ (x k) * conj (Φ ν (x k)))) =
      (H₁ : ℂ) * Φ σ v := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hx.sum_mul_conj]
    rw [Finset.sum_eq_single σ (fun ν _ hν ↦ by simp [hν.symm])
      (fun h ↦ absurd (Finset.mem_univ σ) h)]
    simp [mul_comm]
  have h3 : ∑ k : I, ∑ μ : P.Φ s, conj (Φ μ v) * ((c k : ℂ) * (Φ μ (x k) * conj (Φ τ (x k)))) =
      (H₁ : ℂ) * conj (Φ τ v) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hx.sum_mul_conj]
    rw [Finset.sum_eq_single τ (fun μ _ hμ ↦ by simp [hμ])
      (fun h ↦ absurd (Finset.mem_univ τ) h)]
    simp [mul_comm]
  have h4 : ∑ k : I, ∑ μ : P.Φ s, ∑ ν : P.Φ s,
        conj (Φ μ v) * Φ ν v * ((c k : ℂ) * (Φ μ (x k) * conj (Φ ν (x k)))) =
      (H₁ : ℂ) * (nv : ℂ) := by
    have h4_swap :
        (∑ k : I, ∑ μ : P.Φ s, ∑ ν : P.Φ s,
          conj (Φ μ v) * Φ ν v * ((c k : ℂ) * (Φ μ (x k) * conj (Φ ν (x k))))) =
        ∑ μ : P.Φ s, ∑ ν : P.Φ s,
          conj (Φ μ v) * Φ ν v * (if μ = ν then (H₁ : ℂ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.mul_sum, hx.sum_mul_conj]
    have hcollapse : ∑ μ : P.Φ s, ∑ ν : P.Φ s,
        conj (Φ μ v) * Φ ν v * (if μ = ν then (H₁ : ℂ) else 0) =
        ∑ μ : P.Φ s, conj (Φ μ v) * (Φ μ v * (H₁ : ℂ)) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_eq_single μ (fun ν _ hν ↦ by simp [hν.symm])
        (fun h ↦ absurd (Finset.mem_univ μ) h)]
      simp [mul_assoc]
    rw [h4_swap, hcollapse]
    calc ∑ μ : P.Φ s, conj (Φ μ v) * (Φ μ v * (H₁ : ℂ))
        = (H₁ : ℂ) * ∑ μ : P.Φ s, Φ μ v * conj (Φ μ v) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = (H₁ : ℂ) * (nv : ℂ) := by rw [hnv]
  rw [h1, h2, h3, h4]
  push_cast
  split_ifs <;> ring

/-- Tight frame `2 * T_v(V₁) + (2 * H₁ * nv - 1) * P_v` of length `2 * H₁ * nv²` with all
multiplicities `≥ 1`, contributing matrix `2 * H₁ * nv² * I - P_v`. -/
private lemma isTightFrame_sub_rankOne {P : Parameters} {s : ℕ} {I : Type} [Fintype I]
    {x : I → P.E s} {c : I → ℕ} {H₁ : ℕ} (hx : IsTightFrame x c H₁)
    (hc1 : ∀ k : I, 1 ≤ c k) (hH1 : 0 < H₁)
    {v : P.E s} (hv : finiteImage id v ∈ Ô (P.E s))
    {nv : ℕ} (hnv_pos : 0 < nv) (hnv : (∑ τ : P.Φ s, Φ τ v * conj (Φ τ v)) = (nv : ℂ)) :
    (∀ k : I ⊕ Unit, 1 ≤ Sum.elim (fun i ↦ 2 * c i) (fun _ : Unit ↦ 2 * H₁ * nv - 1) k) ∧
    (∀ k : I ⊕ Unit, finiteImage id (Sum.elim (fun i ↦ P.cancelOp s v nv (x i)) (fun _ : Unit ↦ v) k)
      ∈ Ô (P.E s)) ∧
    ∀ σ τ : P.Φ s,
      ∑ k : I ⊕ Unit,
        (Sum.elim (fun i ↦ 2 * c i) (fun _ : Unit ↦ 2 * H₁ * nv - 1) k : ℂ) *
          Φ σ (Sum.elim (fun i ↦ P.cancelOp s v nv (x i)) (fun _ : Unit ↦ v) k) *
          conj (Φ τ (Sum.elim (fun i ↦ P.cancelOp s v nv (x i)) (fun _ : Unit ↦ v) k)) =
        (if σ = τ then ((2 * H₁ * nv ^ 2 : ℕ) : ℂ) else 0) - Φ σ v * conj (Φ τ v) := by
  have hmult_ge : 1 ≤ 2 * H₁ * nv := by nlinarith
  have h_mult_ge1 : ∀ k : I ⊕ Unit,
      1 ≤ Sum.elim (fun i ↦ 2 * c i) (fun _ : Unit ↦ 2 * H₁ * nv - 1) k := by
    rintro (i | _)
    · simp only [Sum.elim_inl]
      have := hc1 i
      omega
    · simp only [Sum.elim_inr]
      exact Nat.le_sub_one_of_lt (by nlinarith : 1 < 2 * H₁ * nv)
  refine ⟨h_mult_ge1,
    Sum.forall.2 ⟨fun i ↦ cancelOp_mem hv (hx.finiteImage_mem i), fun _ ↦ hv⟩, fun σ τ ↦ ?_⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  have hT : ∑ i : I, ((2 : ℂ) * (c i : ℂ)) * Φ σ (P.cancelOp s v nv (x i)) *
      conj (Φ τ (P.cancelOp s v nv (x i))) =
      2 * ((if σ = τ then ((H₁ * nv ^ 2 : ℕ) : ℂ) else 0) -
        ((H₁ * nv : ℕ) : ℂ) * (Φ σ v * conj (Φ τ v))) := by
    rw [← sum_cancelOp_tightFrame hx hnv σ τ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hT]
  push_cast [Nat.cast_sub hmult_ge]
  split_ifs <;> ring

private lemma isTightFrame_inject_vector {P : Parameters} {s : ℕ} {I : Type} [Fintype I]
    {x : I → P.E s} {c : I → ℕ} {H₁ : ℕ} (hx : IsTightFrame x c H₁)
    {v : P.E s} (hv : finiteImage id v ∈ Ô (P.E s))
    {nv : ℕ} (hnv : (∑ τ : P.Φ s, Φ τ v * conj (Φ τ v)) = (nv : ℂ)) :
    IsTightFrame (Sum.elim (fun k ↦ P.cancelOp s v nv (x k)) (fun _ : Unit ↦ v))
      (Sum.elim c (fun _ : Unit ↦ H₁ * nv)) (H₁ * nv ^ 2) := by
  refine ⟨Sum.forall.2 ⟨fun k ↦ cancelOp_mem hv (hx.finiteImage_mem k), fun _ ↦ hv⟩, fun σ τ ↦ ?_⟩
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, ← mul_assoc,
    sum_cancelOp_tightFrame hx hnv σ τ]
  push_cast
  ring

end RankOneCancel

section StrongApproxUnitForm

open Module

/-- Strong-approximation unit-form vector `v_p ∈ 𝔞₀` at `p`, reduced modulo `p` in the Seysen
basis `z` so that `‖traceEmb v_p‖ ≤ ∑ i, p * ‖z i‖`. -/
private lemma exists_unitLinearForm_small (P : Parameters) (s p : ℕ) [hp : Fact p.Prime]
    (z : Basis (Fin (Module.finrank ℝ (TraceSpace (P.Φ s)))) ℤ (P.polarizedLattice s))
    (a : Fin (Module.finrank ℝ (TraceSpace (P.Φ s))) → P.E s)
    (ha_mem : ∀ i, finiteImage id (a i) ∈ Ô (P.E s))
    (ha_eq : ∀ i, P.traceEmb s (a i) = (z i : TraceSpace (P.Φ s))) :
    ∃ v : P.E s, v ≠ 0 ∧ finiteImage id v ∈ Ô (P.E s) ∧
      (∀ [PadicPlace p], P.HasUnitLinearForm s p v) ∧
      ‖P.traceEmb s v‖ ≤
        (p : ℝ) * ∑ i : Fin (Module.finrank ℝ (TraceSpace (P.Φ s))),
          ‖(z i : TraceSpace (P.Φ s))‖ := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hpE : (p : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let U : Set (𝔸f (P.E s)) :=
    { x | algebraMap (P.E s) (𝔸f (P.E s)) (p : P.E s)⁻¹ * ((P.α s)⁻¹.val * x - 1) ∈ Ô (P.E s) }
  have hU_open : IsOpen U :=
    isOpen_Ô.preimage (continuous_const_mul _ |>.comp ((continuous_const_mul _).sub continuous_const))
  have hα_mem : (P.α s).val ∈ U := by
    change algebraMap (P.E s) (𝔸f (P.E s)) (p : P.E s)⁻¹ * ((P.α s)⁻¹.val * (P.α s).val - 1) ∈
      Ô (P.E s)
    simp [Units.inv_mul]
  obtain ⟨v', hv'_mem⟩ := denseRange_algebraMap_finAdele.exists_mem_open hU_open ⟨(P.α s).val, hα_mem⟩
  let r' : 𝔸f (P.E s) :=
    algebraMap (P.E s) (𝔸f (P.E s)) (p : P.E s)⁻¹ * (finiteImage id v' - 1)
  have hr' : r' ∈ Ô (P.E s) := hv'_mem
  have hv'_fin : finiteImage id v' = 1 + (p : 𝔸f (P.E s)) * r' := by
    have hmul : (p : 𝔸f (P.E s)) * r' = finiteImage id v' - 1 := by
      dsimp only [r']
      rw [← mul_assoc, ← map_natCast (algebraMap (P.E s) (𝔸f (P.E s))), ← map_mul,
        mul_inv_cancel₀ hpE, map_one, one_mul]
    rw [hmul, add_sub_cancel]
  have hv'_ô : finiteImage id v' ∈ Ô (P.E s) := by
    rw [hv'_fin]
    have hp_ô : (p : 𝔸f (P.E s)) ∈ Ô (P.E s) := by
      simpa only [nsmul_one] using nsmul_mem (one_mem (Ô (P.E s))) p
    exact add_mem (one_mem _) (mul_mem hp_ô hr')
  let c : Fin (Module.finrank ℝ (TraceSpace (P.Φ s))) → ℤ :=
    fun i ↦ z.repr ⟨P.traceEmb s v', ⟨v', hv'_ô, rfl⟩⟩ i
  let q : Fin (Module.finrank ℝ (TraceSpace (P.Φ s))) → ℤ := fun i ↦ (c i).ediv (p : ℤ)
  let r : Fin (Module.finrank ℝ (TraceSpace (P.Φ s))) → ℤ := fun i ↦ (c i).emod (p : ℤ)
  let v : P.E s := ∑ i, r i • a i
  let w_rem : P.E s := ∑ i, q i • a i
  have hfin_zsmul (k : ℤ) (x : P.E s) (hx : finiteImage id x ∈ Ô (P.E s)) :
      finiteImage id (k • x) ∈ Ô (P.E s) := by
    rw [finiteImage_id_eq_inv_alpha_mul, zsmul_eq_mul, map_mul, map_intCast, mul_left_comm]
    have hk_mem : (k : 𝔸f (P.E s)) ∈ Ô (P.E s) := by
      simpa only [zsmul_one] using zsmul_mem (one_mem (Ô (P.E s))) k
    exact mul_mem hk_mem hx
  have hv_mem : finiteImage id v ∈ Ô (P.E s) := by
    dsimp only [v]
    rw [finiteImage_id_eq_inv_alpha_mul, map_sum, Finset.mul_sum]
    exact sum_mem fun i _ ↦ by
      simpa only [← finiteImage_id_eq_inv_alpha_mul] using hfin_zsmul (r i) (a i) (ha_mem i)
  have hw_mem : finiteImage id w_rem ∈ Ô (P.E s) := by
    dsimp only [w_rem]
    rw [finiteImage_id_eq_inv_alpha_mul, map_sum, Finset.mul_sum]
    exact sum_mem fun i _ ↦ by
      simpa only [← finiteImage_id_eq_inv_alpha_mul] using hfin_zsmul (q i) (a i) (ha_mem i)
  have hv_eq : v = v' - (p : ℤ) • w_rem := by
    rw [eq_sub_iff_add_eq]
    apply P.traceEmb_injective s
    have hz_sum : (⟨P.traceEmb s v', ⟨v', hv'_ô, rfl⟩⟩ : P.polarizedLattice s) =
        ∑ i, c i • z i := (z.sum_repr _).symm
    have hz_coe : P.traceEmb s v' = ∑ i, c i • (z i : TraceSpace (P.Φ s)) := by
      simpa [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hz_sum
    rw [map_add, map_zsmul, map_sum, map_sum, hz_coe, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_zsmul, ha_eq i, smul_smul, ← add_smul]
    congr 1
    dsimp only [q, r]
    rw [Int.add_comm]
    exact Int.mul_ediv_add_emod (c i) (p : ℤ)
  have hv_fin : finiteImage id v = 1 + (p : 𝔸f (P.E s)) * (r' - finiteImage id w_rem) := by
    have hv_sub : finiteImage id v = finiteImage id v' - (p : 𝔸f (P.E s)) * finiteImage id w_rem := by
      rw [hv_eq]
      simp only [finiteImage_id_eq_inv_alpha_mul, zsmul_eq_mul, map_sub, map_mul, Int.cast_natCast,
        map_natCast]
      ring
    rw [hv_sub, hv'_fin]
    ring
  have hv_ne : v ≠ 0 := by
    intro h0
    obtain ⟨w₀, hw₀⟩ := FinPlace.exists_natCast_mem (P.E s) p
    have h_one : (1 : 𝔸f (P.E s)) = (p : 𝔸f (P.E s)) * (finiteImage id w_rem - r') := by
      have hfin0 : finiteImage id v = 0 := by
        rw [finiteImage_id_eq_inv_alpha_mul, h0, map_zero, mul_zero]
      rw [hv_fin] at hfin0
      calc (1 : 𝔸f (P.E s))
          = (1 + (p : 𝔸f (P.E s)) * (r' - finiteImage id w_rem)) +
              (p : 𝔸f (P.E s)) * (finiteImage id w_rem - r') := by ring
        _ = 0 + (p : 𝔸f (P.E s)) * (finiteImage id w_rem - r') := by rw [hfin0]
        _ = _ := zero_add _
    have heval := congrArg (evalAt w₀) h_one
    rw [map_one, map_mul, map_natCast] at heval
    have hvp : Valued.v (p : LocField w₀) < 1 := by
      have hp_eq :
          (p : LocField w₀) = algebraMap (P.E s) (LocField w₀) ((p : 𝓞 (P.E s)) : P.E s) := by
        simp
      rw [hp_eq, v_algebraMap_eq_intValuation]
      exact (w₀.intValuation_lt_one_iff_mem (p : 𝓞 (P.E s))).2 hw₀
    have hvr : Valued.v (evalAt w₀ (finiteImage id w_rem - r')) ≤ 1 := by
      rw [evalAt_apply]
      exact mem_Ô.1 (sub_mem hw_mem hr') w₀
    have hlt : Valued.v (1 : LocField w₀) < 1 := by
      rw [heval, map_mul]
      exact (mul_le_of_le_one_right' hvr).trans_lt hvp
    rw [map_one] at hlt
    exact hlt.false
  refine ⟨v, hv_ne, hv_mem, fun τ ↦ ?_, ?_⟩
  · have h_norm_eq : ‖ιₚ (P.periodFactor s * conj (Φ τ v))‖ =
        ‖adeleExtension (weightEmbedding ιₚ τ) (finiteImage id v)‖ := by
      have h_id : adeleExtension (weightEmbedding ιₚ τ) (finiteImage id v) =
          (adeleExtension (weightEmbedding ιₚ τ) (P.α s).val)⁻¹ *
            ιₚ (conj (Φ τ v)) := by
        rw [finiteImage_id_eq_inv_alpha_mul, map_mul, map_units_inv, adeleExtension_algebraMap]
        rw [weightEmbedding, RingHom.comp_apply, RingHom.comp_apply, starRingEnd_apply,
          map_star_complex, ← Complex.star_def]
      rw [map_mul, norm_mul, norm_iota_periodFactor τ, h_id, norm_mul, norm_inv]
    rw [h_norm_eq, hv_fin, map_add, map_one, map_mul, map_natCast]
    have hp_lt : ‖(p : ℂ_[p])‖ < 1 := by
      rw [norm_natCast_eq_inv_pow_padicValNat hp.out.ne_zero, Nat.padicValNat_def,
        Nat.multiplicity_self hp.out.one_lt, pow_one]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hr_le : ‖adeleExtension (weightEmbedding ιₚ τ) (r' - finiteImage id w_rem)‖ ≤ 1 :=
      norm_adeleExtension_le_one _ (sub_mem hr' hw_mem)
    have hprod_lt :
        ‖(p : ℂ_[p]) * adeleExtension (weightEmbedding ιₚ τ) (r' - finiteImage id w_rem)‖ <
          ‖(1 : ℂ_[p])‖ := by
      rw [norm_mul, norm_one]
      calc ‖(p : ℂ_[p])‖ * ‖adeleExtension (weightEmbedding ιₚ τ) (r' - finiteImage id w_rem)‖
          ≤ ‖(p : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left hr_le (norm_nonneg _)
        _ < 1 := by simpa using hp_lt
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hprod_lt.ne', max_eq_left hprod_lt.le,
      norm_one]
  · rw [show P.traceEmb s v = ∑ i, (r i : ℝ) • (z i : TraceSpace (P.Φ s)) by
      simp only [v, map_sum, map_zsmul, ha_eq, ← Int.cast_smul_eq_zsmul ℝ]]
    calc ‖∑ i, (r i : ℝ) • (z i : TraceSpace (P.Φ s))‖
        ≤ ∑ i, ‖(r i : ℝ) • (z i : TraceSpace (P.Φ s))‖ := norm_sum_le _ _
      _ = ∑ i, |(r i : ℝ)| * ‖(z i : TraceSpace (P.Φ s))‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, (p : ℝ) * ‖(z i : TraceSpace (P.Φ s))‖ := by
            gcongr with i
            have hr0 : (0 : ℤ) ≤ r i := Int.emod_nonneg _ hp_pos.ne'
            have hrp : r i < p := Int.emod_lt_of_pos _ hp_pos
            rw [abs_of_nonneg (Int.cast_nonneg hr0)]
            exact_mod_cast hrp.le
      _ = (p : ℝ) * ∑ i, ‖(z i : TraceSpace (P.Φ s))‖ := (Finset.mul_sum _ _ _).symm

end StrongApproxUnitForm

private lemma baseFrameBound_le_constantBound (P : Parameters) :
    (P.baseFrameBound : ℝ) ≤ P.constantBound := by
  have h1 : (1 : ℝ) ≤ P.degM'' + ∑ k : Fin P.degM'', (P.baseFrameMult k : ℝ) := by
    have hdm : (1 : ℝ) ≤ P.degM'' := by exact_mod_cast NeZero.pos P.degM''
    have hs : 0 ≤ ∑ k : Fin P.degM'', (P.baseFrameMult k : ℝ) := by positivity
    linarith
  have hmul : (P.baseFrameBound : ℝ) ≤
      P.baseFrameBound * (P.degM'' + ∑ k : Fin P.degM'', (P.baseFrameMult k : ℝ)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  have hs_eq : ((∑ k : Fin P.degM'', P.baseFrameMult k : ℕ) : ℝ) =
      ∑ k : Fin P.degM'', (P.baseFrameMult k : ℝ) := by
    push_cast; rfl
  rw [Parameters.constantBound, hs_eq]
  have h0 : 0 ≤ P.q₀ + P.n₀ + (P.degM'' + (P.degM'' : ℝ) ^ 2 + P.baseFrameBound) := by
    positivity
  have h1' : 0 ≤ abs (Real.log (abs (NumberField.discr P.M' : ℝ))) := abs_nonneg _
  have h2' : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      abs (Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖) :=
    Finset.sum_nonneg fun w _ ↦ abs_nonneg _
  linarith

/-- `P.d` is coprime to `h₁ = P.integralFrameBound s = P.baseFrameBound * towerDeg s` whenever
`P.constantBound < P.d`. -/
private lemma coprime_integralFrameBound_d (P : Parameters) (s : ℕ)
    (h_const_lt : P.constantBound < P.d) :
    (P.integralFrameBound s).Coprime P.d := by
  refine (P.d_prime.coprime_iff_not_dvd.2 fun hdvd ↦ ?_).symm
  rcases P.d_prime.dvd_mul.1 hdvd with hB | ht
  · exact (Nat.le_of_dvd P.baseFrameBound_pos hB).not_gt
      (Nat.cast_lt.1 (P.baseFrameBound_le_constantBound.trans_lt h_const_lt))
  · have h23 : P.d ∣ 2 ∨ P.d ∣ 3 := by
      have ht' : P.d ∣ 3 ^ (Nat.log 3 s + 5) ∨ P.d ∣ 2 ^ s := P.d_prime.dvd_mul.1 ht
      rcases ht' with h3 | h2
      · exact .inr (P.d_prime.dvd_of_dvd_pow h3)
      · exact .inl (P.d_prime.dvd_of_dvd_pow h2)
    have h6 : P.d ∣ P.q₀ :=
      h23.elim (fun h ↦ h.trans P.two_dvd_q₀) (fun h ↦ h.trans P.three_dvd_q₀)
    exact P.d_prime.one_lt.ne'
      (Nat.Coprime.eq_one_of_dvd (P.coprime_q₁_d 0).symm (h6.trans (Nat.dvd_mul_right _ _)))

section CyclotomicRelativeHelpers

/-- Sum of `Φ σ (ζ^m) * conj (Φ τ (ζ^m))` over `m < q₁`: equals `q₁` if `σ` and `τ` have the same
cyclotomic restriction `resCyclo`, and `0` otherwise. -/
private lemma sum_zeta_pow_mul_conj (P : Parameters) (s : ℕ) (σ τ : P.Φ s) :
    ∑ m : Fin (P.q₁ s),
      Φ σ ((P.zetaInt s : P.E s) ^ m.val) * conj (Φ τ ((P.zetaInt s : P.E s) ^ m.val)) =
      if P.resCyclo s σ = P.resCyclo s τ then (P.q₁ s : ℂ) else 0 := by
  let γ : ℂ := Φ σ (P.ζ s) * conj (Φ τ (P.ζ s))
  have hsum_eq :
      ∑ m : Fin (P.q₁ s),
        Φ σ ((P.zetaInt s : P.E s) ^ m.val) * conj (Φ τ ((P.zetaInt s : P.E s) ^ m.val)) =
        ∑ m : Fin (P.q₁ s), γ ^ m.val := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change Φ σ (P.ζ s ^ m.val) * conj (Φ τ (P.ζ s ^ m.val)) = _
    rw [map_pow, map_pow, map_pow, mul_pow]
  rw [hsum_eq]
  have hprimσ : IsPrimitiveRoot (Φ σ (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective (Φ σ).injective
  have hprimτ : IsPrimitiveRoot (Φ τ (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective (Φ τ).injective
  by_cases hc : P.resCyclo s σ = P.resCyclo s τ
  · rw [ite_eq_left hc]
    have hphi_eq : Φ σ (P.ζ s) = Φ τ (P.ζ s) := by
      rw [P.phi_zeta_eq_pow_resCyclo s σ, P.phi_zeta_eq_pow_resCyclo s τ, hc]
    have hγ1 : γ = 1 := by
      dsimp only [γ]
      rw [hphi_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hprimτ.norm'_eq_one (NeZero.ne _), one_pow, Complex.ofReal_one]
    simp [hγ1]
  · rw [ite_eq_right hc]
    have hγ_pow : γ ^ P.q₁ s = 1 := by
      dsimp only [γ]
      rw [mul_pow, hprimσ.pow_eq_one, one_mul, ← map_pow, hprimτ.pow_eq_one, map_one]
    have hγ_ne : γ ≠ 1 := by
      intro h1
      apply hc
      have hinv : conj (Φ τ (P.ζ s)) = (Φ τ (P.ζ s))⁻¹ :=
        (Complex.inv_eq_conj (hprimτ.norm'_eq_one (NeZero.ne _))).symm
      have hphi_eq : Φ σ (P.ζ s) = Φ τ (P.ζ s) :=
        (mul_inv_eq_one₀ (hprimτ.ne_zero (NeZero.ne _))).1 (hinv ▸ h1)
      rw [P.resCyclo_eq_iff, hphi_eq, ← P.phi_zeta_eq_pow_resCyclo s τ]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hγ_ne, hγ_pow, sub_self, zero_div]

private lemma resM''_comp_F₀_eq_of_resCyclo_eq (P : Parameters) (s : ℕ) {σ τ : P.Φ s}
    (hc : P.resCyclo s σ = P.resCyclo s τ) :
    (P.resM'' s σ).comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') =
      (P.resM'' s τ).comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') := by
  have hζ₀ : zetaℂ P.q₀ = zetaℂ (P.q₁ s) ^ towerDeg s := by
    have hq₀ : (P.q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    have ht : (towerDeg s : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
    simp only [zetaℂ, ← Complex.exp_natCast_mul]
    congr 1; push_cast; field_simp [hq₀, ht]
  let z₀ : P.F₀ := ⟨zetaℂ P.q₀, zetaℂ_mem_cycloField_ℂ P.q₀⟩
  have h_eq_z₀ :
      (P.resM'' s σ) (IsScalarTower.toAlgHom ℚ P.F₀ P.M'' z₀) =
        (P.resM'' s τ) (IsScalarTower.toAlgHom ℚ P.F₀ P.M'' z₀) := by
    have h_alg : algebraMap P.M'' (P.E s) (IsScalarTower.toAlgHom ℚ P.F₀ P.M'' z₀) =
        P.ζ s ^ towerDeg s := Subtype.ext hζ₀
    change Φ σ (algebraMap P.M'' (P.E s) _) = Φ τ (algebraMap P.M'' (P.E s) _)
    rw [h_alg, map_pow, map_pow, P.phi_zeta_eq_pow_resCyclo s σ,
      P.phi_zeta_eq_pow_resCyclo s τ, hc]
  let f₁ := (P.resM'' s σ).comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'')
  let f₂ := (P.resM'' s τ).comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'')
  let E_eq : IntermediateField ℚ P.F₀ :=
    { AlgHom.equalizer f₁ f₂ with
      inv_mem' := fun x hx ↦ by
        change f₁ x⁻¹ = f₂ x⁻¹
        rw [map_inv₀, map_inv₀]
        exact congrArg Inv.inv hx }
  have hle : P.F₀ ≤ IntermediateField.map (P.F₀).val E_eq := by
    change cycloField_ℂ P.q₀ ≤ _
    rw [cycloField_ℂ, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨z₀, h_eq_z₀, rfl⟩
  ext x
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have hxy : y = x := Subtype.ext hyx
  exact hxy ▸ hy

open Classical in
private lemma isTightFrame_tensor_relFrame (P : Parameters) (s : ℕ)
    {I J : Type} [Fintype I] [Fintype J] {u : I → P.E s} {w : J → 𝓞 P.M''} {c M : ℕ}
    (hu_mem : ∀ x : I, finiteImage id (u x) ∈ Ô (P.E s))
    (hu_sum : ∀ σ τ : P.Φ s,
      ∑ x : I, Φ σ (u x) * conj (Φ τ (u x)) =
        if P.resCyclo s σ = P.resCyclo s τ then (c : ℂ) else 0)
    (hw_sum : ∀ m' n' : P.M'' →ₐ[ℚ] ℂ,
      m'.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') =
        n'.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') →
      ∑ j : J, m' (w j) * conj (n' (w j)) = if m' = n' then (M : ℂ) else 0) :
    IsTightFrame (fun p : I × J ↦ u p.1 * (algebraMap (𝓞 P.M'') (𝓞 (P.E s)) (w p.2) : P.E s))
      1 (c * M) := by
  refine ⟨fun ⟨x, j⟩ ↦ ?_, fun σ τ ↦ ?_⟩
  · change (P.α s)⁻¹.val *
        algebraMap (P.E s) (𝔸f (P.E s))
          (u x * (algebraMap (𝓞 P.M'') (𝓞 (P.E s)) (w j) : P.E s)) ∈
        Ô (P.E s)
    rw [map_mul, ← mul_assoc]
    exact mul_mem (hu_mem x) (algebraMap_mem_Ô.2 (RingOfIntegers.isIntegral_coe _))
  · simp only [Pi.one_apply, Nat.cast_one, one_mul, Fintype.sum_prod_type]
    have hfac :
        ∑ x : I, ∑ j : J,
          Φ σ (u x * (algebraMap (𝓞 P.M'') (𝓞 (P.E s)) (w j) : P.E s)) *
            conj (Φ τ (u x * (algebraMap (𝓞 P.M'') (𝓞 (P.E s)) (w j) : P.E s))) =
          (∑ x : I, Φ σ (u x) * conj (Φ τ (u x))) *
            (∑ j : J, P.resM'' s σ (w j) * conj (P.resM'' s τ (w j))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul]
      change Φ σ (u x) * P.resM'' s σ (w j) * (conj (Φ τ (u x)) * conj (P.resM'' s τ (w j))) = _
      ring
    rw [hfac, hu_sum σ τ]
    by_cases hc : P.resCyclo s σ = P.resCyclo s τ
    · rw [ite_eq_left hc, hw_sum _ _ (P.resM''_comp_F₀_eq_of_resCyclo_eq s hc)]
      by_cases hm : P.resM'' s σ = P.resM'' s τ
      · have hστ : σ = τ := P.eq_of_resM''_eq_of_resCyclo_eq s hm hc
        rw [ite_eq_left hm, ite_eq_left hστ, Nat.cast_mul]
      · have hστ : σ ≠ τ := fun h ↦ hm (by rw [h])
        rw [ite_eq_right hm, ite_eq_right hστ, mul_zero]
    · have hστ : σ ≠ τ := fun h ↦ hc (by rw [h])
      rw [ite_eq_right hc, ite_eq_right hστ, zero_mul]

end CyclotomicRelativeHelpers

section MainSeysenFrames

open Module Submodule
open scoped RealInnerProductSpace

/-- Primary integral tight frame `V₁` (filtered to nonzero multiplicities) of length
`h₁ = P.integralFrameBound s`. -/
private lemma exists_primary_tightFrame (P : Parameters) (s : ℕ) :
    ∃ (I₁ : Type) (_ : Fintype I₁) (v₁ : I₁ → P.E s) (c₁ : I₁ → ℕ),
      IsTightFrame v₁ c₁ (P.integralFrameBound s) ∧ ∀ i₁, 1 ≤ c₁ i₁ := by
  let I₁ : Type := { k : Fin P.degM'' × Fin (towerDeg s) // 1 ≤ P.integralFrameMult s k }
  let v₁ : I₁ → P.E s := fun k ↦ P.integralFrameVec s k.1
  let c₁ : I₁ → ℕ := fun k ↦ P.integralFrameMult s k.1
  have hfull := P.isTightFrame_integralFrame s
  refine ⟨I₁, inferInstance, v₁, c₁, ⟨fun k ↦ hfull.finiteImage_mem k.1, fun σ τ ↦ ?_⟩,
    fun k ↦ k.2⟩
  have hsum : ∑ k : I₁, (c₁ k : ℂ) * (Φ σ (v₁ k) * conj (Φ τ (v₁ k))) =
      ∑ k : Fin P.degM'' × Fin (towerDeg s),
        (P.integralFrameMult s k : ℂ) *
          (Φ σ (P.integralFrameVec s k) * conj (Φ τ (P.integralFrameVec s k))) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k ↦ 1 ≤ P.integralFrameMult s k)
      (fun _ ↦ by simp)
      (fun k ↦ (P.integralFrameMult s k : ℂ) *
        (Φ σ (P.integralFrameVec s k) * conj (Φ τ (P.integralFrameVec s k))))]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    have hk0 : P.integralFrameMult s k = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff] at hk
      exact hk
    simp [hk0]
  rw [hsum, hfull.sum_mul_conj]

/-- Seysen secondary tight frame `V₂` of length `h₂ = P.d + h₁ * K`, together supplying a vector
with `HasUnitLinearForm` at every prime `p` and embedding `ιₚ`. -/
private lemma exists_seysen_secondary_tightFrame (P : Parameters) (s : ℕ) :
    let h₁ := P.integralFrameBound s
    let f := Fintype.card (P.Φ s)
    let S := Lib.Seysen.seysenBound (2 * f)
    ∃ (K : ℕ) (I₂ : Type) (_ : Fintype I₂) (v₂ : I₂ → P.E s) (c₂ : I₂ → ℕ),
      IsTightFrame v₂ c₂ (P.d + h₁ * K) ∧
      (∀ i₂, 1 ≤ c₂ i₂) ∧
      ((P.d + h₁ * K : ℕ) : ℝ) ≤ P.d + h₁ * ((9 * f + P.q₀ : ℕ) : ℝ) *
        ((f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2) ^ 2 ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ i₂ : I₂, P.HasUnitLinearForm s p (v₂ i₂) := by
  classical
  let h₁ := P.integralFrameBound s
  let f := Fintype.card (P.Φ s)
  let S := Lib.Seysen.seysenBound (2 * f)
  have hf_pos : 0 < f := Fintype.card_pos
  have hd_pos : 0 < P.d := P.d_prime.pos
  have hh₁_pos : 0 < h₁ := NeZero.pos (P.integralFrameBound s)
  have hS_ge1 : (1 : ℝ) ≤ S := Real.one_le_exp (mul_nonneg (by norm_num) (sq_nonneg _))
  obtain ⟨I₁, _, v₁, c₁, hv₁, hc₁⟩ := P.exists_primary_tightFrame s
  have hn : 0 < Module.finrank ℝ (TraceSpace (P.Φ s)) := by
    rw [P.finrank_traceSpace s]
    exact Nat.mul_pos (by norm_num) hf_pos
  obtain ⟨z, zDual, -, hz_ub, hzDual_ub, -, h_expand⟩ :=
    Lib.Seysen.seysen_hermitian_skewAdjoint (TraceSpace (P.Φ s)) (P.polarizedLattice s) hn
      (Nat.cast_pos.2 hd_pos) (P.skewJ s) (P.skewJ_sq s) (P.skewJ_skew s)
      (fun _ hu hne ↦ P.polarizedLattice_norm_lb s hu hne)
      (fun _ hu hne ↦ P.dual_polarizedLattice_norm_lb s hu hne)
  let n : ℕ := Module.finrank ℝ (TraceSpace (P.Φ s))
  have hn_eq : n = 2 * f := P.finrank_traceSpace s
  have hS_eq : Lib.Seysen.seysenBound n = S := by rw [hn_eq]
  -- Extract lattice representatives `a i ∈ 𝔞₀` for `z i` and `y i` for `zDual i`.
  have ha_ex (i : Fin n) : ∃ ai : P.E s, finiteImage id ai ∈ Ô (P.E s) ∧
      P.traceEmb s ai = (z i : TraceSpace (P.Φ s)) := (z i).2
  choose a ha_mem ha_eq using ha_ex
  have hy_ex (i : Fin n) : ∃ yi' : P.E s, finiteImage id yi' ∈ Ô (P.E s) ∧
      P.traceEmb s (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * yi') =
        (zDual i : TraceSpace (P.Φ s)) :=
    (mem_dual_polarizedLattice_iff P s (zDual i : TraceSpace (P.Φ s))).1 (zDual i).2
  choose y' hy'_mem hy_eq using hy_ex
  let y : Fin n → P.E s := fun i ↦ algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ * y' i
  let w : Fin n → P.E s :=
    fun i ↦ (P.d : P.E s) * algebraMap P.K (P.E s) (star (QuadField.betaK P.d)) * y i
  have hw_mem (i : Fin n) : finiteImage id (w i) ∈ Ô (P.E s) := by
    have h_intK : IsIntegral ℤ
        (-(QuadField.sqrtNegD P.d * star (QuadField.betaK P.d : QuadField P.d))) := by
      have hsq : -(QuadField.sqrtNegD P.d * star (QuadField.betaK P.d : QuadField P.d)) =
          (((-QuadField.sqrtNegDInt P.d * star (QuadField.betaK P.d) : 𝓞 (QuadField P.d)) :
            QuadField P.d)) := by
        simp [QuadField.sqrtNegDInt, map_ofNat]
        ring
      rw [hsq]
      exact RingOfIntegers.isIntegral_coe _
    have hsqrt_ne : algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) ≠ 0 := by
      simp [Subtype.ext_iff, P.d_prime.ne_zero]
    have h_prod : (P.d : P.E s) * algebraMap P.K (P.E s) (star (QuadField.betaK P.d)) *
        algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹ =
        algebraMap P.K (P.E s)
          (-(QuadField.sqrtNegD P.d * star (QuadField.betaK P.d : QuadField P.d))) := by
      have hd_sq : algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) ^ 2 = -(P.d : P.E s) := by
        rw [← map_pow, QuadField.sqrtNegD_sq]
        simp
      calc (P.d : P.E s) * algebraMap P.K (P.E s) (star (QuadField.betaK P.d)) *
            algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d)⁻¹
          = -(algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) ^ 2) *
              algebraMap P.K (P.E s) (star (QuadField.betaK P.d)) *
              (algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d))⁻¹ := by
                rw [hd_sq, neg_neg, map_inv₀]
        _ = -(algebraMap P.K (P.E s) (QuadField.sqrtNegD P.d) *
              algebraMap P.K (P.E s) (star (QuadField.betaK P.d))) := by
                field_simp [hsqrt_ne]
        _ = _ := by simp [map_neg, map_mul]
    have hw_eq : w i = algebraMap P.K (P.E s)
        (-(QuadField.sqrtNegD P.d * star (QuadField.betaK P.d : QuadField P.d))) * y' i := by
      dsimp only [w, y]
      rw [← mul_assoc, h_prod]
    rw [hw_eq, finiteImage_id_eq_inv_alpha_mul, map_mul, mul_left_comm]
    exact mul_mem (algebraMap_mem_Ô.2 h_intK.algebraMap) (hy'_mem i)
  have hy_emb (i : Fin n) : P.traceEmb s (y i) = (zDual i : TraceSpace (P.Φ s)) := hy_eq i
  have hpair_ay (σ τ : P.Φ s) :
      ∑ i : Fin n, Φ σ (a i) * conj (Φ τ (y i)) = if σ = τ then 1 else 0 := by
    let u : TraceSpace (P.Φ s) := WithLp.toLp 2 (Pi.single τ (1 : ℂ))
    have hu_at : u σ = if σ = τ then 1 else 0 := by
      simp [u, Pi.single_apply]
    have hex := congrArg (fun q : TraceSpace (P.Φ s) ↦ q σ) (h_expand u)
    rw [hu_at] at hex
    have hsum_step : (∑ i : Fin n,
        ((((1 / 2 : ℝ) * ⟪u, (zDual i : TraceSpace (P.Φ s))⟫) • (z i : TraceSpace (P.Φ s)) +
          ((1 / (2 * (P.d : ℝ))) * ⟪u, P.skewJ s (zDual i : TraceSpace (P.Φ s))⟫) •
            P.skewJ s (z i : TraceSpace (P.Φ s)))) σ) =
        ∑ i : Fin n, Φ σ (a i) * conj (Φ τ (y i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [P.coeff_skewJ_expand s τ σ (zDual i : TraceSpace (P.Φ s)) (z i : TraceSpace (P.Φ s))]
      rw [← ha_eq i, ← hy_emb i]
      simp only [traceEmb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, map_mul,
        Complex.conj_ofReal]
      have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      calc (1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * conj (Φ τ (y i))) * ((Real.sqrt 2 : ℂ) * Φ σ (a i))
          = ((1 / 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))) *
              (Φ σ (a i) * conj (Φ τ (y i))) := by ring
        _ = Φ σ (a i) * conj (Φ τ (y i)) := by rw [h2]; norm_num
    rw [← hsum_step]
    simpa only [Finset.sum_apply, WithLp.ofLp_sum] using hex.symm
  have hphi_w (i : Fin n) (ρ : P.Φ s) :
      Φ ρ (w i) = (P.d : ℂ) * conj (quadGen P.d) * Φ ρ (y i) := by
    have hstar_beta : ((star (QuadField.betaK P.d : QuadField P.d) : QuadField P.d) : ℂ) =
        conj (quadGen P.d) := by
      rw [QuadField.coe_star_eq_conj]
      congr 1
    simpa [w, map_mul, map_natCast, P.phi_algebraMap s ρ] using
      congrArg (fun z ↦ (P.d : ℂ) * z * Φ ρ (y i)) hstar_beta
  have hsigned (σ τ : P.Φ s) :
      ∑ i : Fin n, (Φ σ (a i + w i) * conj (Φ τ (a i + w i)) -
        Φ σ (a i) * conj (Φ τ (a i)) - Φ σ (w i) * conj (Φ τ (w i))) =
        if σ = τ then (P.d : ℂ) else 0 := by
    have h1 : ∑ i : Fin n, Φ σ (a i) * conj (Φ τ (w i)) =
        if σ = τ then (P.d : ℂ) * quadGen P.d else 0 := by
      have hsum_eq : ∑ i : Fin n, Φ σ (a i) * conj (Φ τ (w i)) =
          (P.d : ℂ) * quadGen P.d * ∑ i : Fin n, Φ σ (a i) * conj (Φ τ (y i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hphi_w i τ, map_mul, map_mul, map_natCast, Complex.conj_conj]
        ring
      rw [hsum_eq, hpair_ay σ τ]
      split_ifs <;> simp
    have h2 : ∑ i : Fin n, Φ σ (w i) * conj (Φ τ (a i)) =
        if σ = τ then (P.d : ℂ) * conj (quadGen P.d) else 0 := by
      have haux : ∑ i : Fin n, Φ τ (a i) * conj (Φ σ (w i)) =
          if τ = σ then (P.d : ℂ) * quadGen P.d else 0 := by
        have hsum_eq : ∑ i : Fin n, Φ τ (a i) * conj (Φ σ (w i)) =
            (P.d : ℂ) * quadGen P.d * ∑ i : Fin n, Φ τ (a i) * conj (Φ σ (y i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hphi_w i σ, map_mul, map_mul, map_natCast, Complex.conj_conj]
          ring
        rw [hsum_eq, hpair_ay τ σ]
        split_ifs <;> simp
      have hconj := congrArg (starRingEnd ℂ) haux
      simp only [map_sum, map_mul, Complex.conj_conj] at hconj
      have hswap : ∑ i : Fin n, Φ σ (w i) * conj (Φ τ (a i)) =
          ∑ i : Fin n, conj (Φ τ (a i)) * Φ σ (w i) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hswap, hconj]
      by_cases hστ : σ = τ
      · simp [hστ, map_mul]
      · simp [hστ, show τ ≠ σ from Ne.symm hστ]
    have hquad : quadGen P.d + conj (quadGen P.d) = 1 := by
      simp only [quadGen, map_div₀, map_add, map_one, map_mul, Complex.conj_I,
        Complex.conj_ofReal, map_ofNat]
      ring
    have hcross (i : Fin n) :
        Φ σ (a i + w i) * conj (Φ τ (a i + w i)) -
          Φ σ (a i) * conj (Φ τ (a i)) - Φ σ (w i) * conj (Φ τ (w i)) =
        Φ σ (a i) * conj (Φ τ (w i)) + Φ σ (w i) * conj (Φ τ (a i)) := by
      simp only [map_add]
      ring
    simp_rw [hcross, Finset.sum_add_distrib, h1, h2]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte]
      linear_combination (P.d : ℂ) * hquad
    · simp [hστ]
  -- Compute integer norm-squares and upper bounds for `a i`, `w i`, `1`, and `v_p`.
  have ha_ne (i : Fin n) : a i ≠ 0 := fun h0 ↦
    z.ne_zero i (Subtype.ext (by simp [← ha_eq i, h0]))
  have hy_ne (i : Fin n) : y i ≠ 0 := fun h0 ↦
    zDual.ne_zero i (Subtype.ext (by simp [← hy_emb i, h0]))
  have hw_ne (i : Fin n) : w i ≠ 0 := by
    have hβ_ne : algebraMap P.K (P.E s) (star (QuadField.betaK P.d)) ≠ 0 := by
      intro h0
      have h1 : (star (QuadField.betaK P.d : QuadField P.d) : P.K) = 0 :=
        (algebraMap P.K (P.E s)).injective (by simpa using h0)
      have h2 : (QuadField.betaK P.d : ℂ) = 0 := by
        have hs : conj ((QuadField.betaK P.d : QuadField P.d) : ℂ) = 0 := by
          simpa [QuadField.coe_star_eq_conj] using congrArg (fun t : QuadField P.d ↦ (t : ℂ)) h1
        exact (map_eq_zero (starRingEnd ℂ)).1 hs
      have h3 : (1 : ℂ) + Complex.I * Real.sqrt P.d = 0 := by
        have := congrArg (· * 2) h2
        rw [QuadField.coe_betaK] at this
        simpa using this
      have hre := congrArg Complex.re h3
      simp at hre
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hd_pos.ne') hβ_ne) (hy_ne i)
  choose na hna_pos hna_c hna_r using fun i ↦ exists_nat_eq_sum_norm_sq (ha_mem i) (ha_ne i)
  choose nw hnw_pos hnw_c hnw_r using fun i ↦ exists_nat_eq_sum_norm_sq (hw_mem i) (hw_ne i)
  have hone_mem : finiteImage id (1 : P.E s) ∈ Ô (P.E s) := finiteImage_coe_mem 1
  have h1_c : (∑ τ : P.Φ s, Φ τ (1 : P.E s) * conj (Φ τ (1 : P.E s))) = (f : ℂ) := by
    simp [f]
  let S_p : Finset ℕ := P.q₀.primeFactors
  have hS_p_prime (p : S_p) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hv_p_ex (p : S_p) : ∃ vp : P.E s, vp ≠ 0 ∧ finiteImage id vp ∈ Ô (P.E s) ∧
      (∀ [PadicPlace p.1], P.HasUnitLinearForm s p.1 vp) ∧
      ‖P.traceEmb s vp‖ ≤ (p.1 : ℝ) * ∑ i : Fin n, ‖(z i : TraceSpace (P.Φ s))‖ :=
    @exists_unitLinearForm_small P s p.1 (hS_p_prime p) z a ha_mem ha_eq
  choose vp hvp_ne hvp_mem hvp_unit hvp_norm using hv_p_ex
  choose nvp hnvp_pos hnvp_c hnvp_r using
    fun p : S_p ↦ exists_nat_eq_sum_norm_sq (hvp_mem p) (hvp_ne p)
  let K : ℕ := (∑ i : Fin n, (2 * na i ^ 2 + 2 * nw i ^ 2)) + f ^ 2 + ∑ p : S_p, nvp p ^ 2
  let v₁_a (i : Fin n) : I₁ ⊕ Unit → P.E s :=
    Sum.elim (fun k ↦ P.cancelOp s (a i) (na i) (v₁ k)) (fun _ ↦ a i)
  let c₁_a (i : Fin n) : I₁ ⊕ Unit → ℕ :=
    Sum.elim (fun k ↦ 2 * c₁ k) (fun _ ↦ 2 * h₁ * na i - 1)
  let v₁_w (i : Fin n) : I₁ ⊕ Unit → P.E s :=
    Sum.elim (fun k ↦ P.cancelOp s (w i) (nw i) (v₁ k)) (fun _ ↦ w i)
  let c₁_w (i : Fin n) : I₁ ⊕ Unit → ℕ :=
    Sum.elim (fun k ↦ 2 * c₁ k) (fun _ ↦ 2 * h₁ * nw i - 1)
  let v_piece1 (x : Fin n × (Unit ⊕ (I₁ ⊕ Unit) ⊕ (I₁ ⊕ Unit))) : P.E s :=
    Sum.elim (fun _ ↦ a x.1 + w x.1) (Sum.elim (v₁_a x.1) (v₁_w x.1)) x.2
  let c_piece1 (x : Fin n × (Unit ⊕ (I₁ ⊕ Unit) ⊕ (I₁ ⊕ Unit))) : ℕ :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (c₁_a x.1) (c₁_w x.1)) x.2
  let v_one : I₁ ⊕ Unit → P.E s := Sum.elim (fun k ↦ P.cancelOp s 1 f (v₁ k)) (fun _ ↦ 1)
  let c_one : I₁ ⊕ Unit → ℕ := Sum.elim c₁ (fun _ ↦ h₁ * f)
  let v_vp (p : S_p) : I₁ ⊕ Unit → P.E s :=
    Sum.elim (fun k ↦ P.cancelOp s (vp p) (nvp p) (v₁ k)) (fun _ ↦ vp p)
  let c_vp (p : S_p) : I₁ ⊕ Unit → ℕ := Sum.elim c₁ (fun _ ↦ h₁ * nvp p)
  let I₂ : Type :=
    (Fin n × (Unit ⊕ (I₁ ⊕ Unit) ⊕ (I₁ ⊕ Unit))) ⊕ ((I₁ ⊕ Unit) ⊕ (Σ _p : S_p, (I₁ ⊕ Unit)))
  let v₂ : I₂ → P.E s := Sum.elim v_piece1 (Sum.elim v_one (fun ⟨p, x⟩ ↦ v_vp p x))
  let c₂ : I₂ → ℕ := Sum.elim c_piece1 (Sum.elim c_one (fun ⟨p, x⟩ ↦ c_vp p x))
  have hc₂ : ∀ i₂ : I₂, 1 ≤ c₂ i₂ := by
    rintro (⟨i, u | (k | u) | (k | u)⟩ | ((k | u) | ⟨p, k | u⟩))
    · exact le_rfl
    · dsimp only [c₂, c_piece1, c₁_a, Sum.elim_inl, Sum.elim_inr]; have := hc₁ k; omega
    · dsimp only [c₂, c_piece1, c₁_a, Sum.elim_inl, Sum.elim_inr]
      have : 1 ≤ h₁ * na i := Nat.mul_pos hh₁_pos (hna_pos i); rw [mul_assoc]; omega
    · dsimp only [c₂, c_piece1, c₁_w, Sum.elim_inl, Sum.elim_inr]; have := hc₁ k; omega
    · dsimp only [c₂, c_piece1, c₁_w, Sum.elim_inl, Sum.elim_inr]
      have : 1 ≤ h₁ * nw i := Nat.mul_pos hh₁_pos (hnw_pos i); rw [mul_assoc]; omega
    · exact hc₁ k
    · exact Nat.mul_pos hh₁_pos hf_pos
    · exact hc₁ k
    · exact Nat.mul_pos hh₁_pos (hnvp_pos p)
  have hv₂_mem : ∀ i₂ : I₂, finiteImage id (v₂ i₂) ∈ Ô (P.E s) := by
    rintro (⟨i, u | (k | u) | (k | u)⟩ | ((k | u) | ⟨p, k | u⟩))
    · simpa [v₂, v_piece1, finiteImage_id_eq_inv_alpha_mul, mul_add] using
        add_mem (ha_mem i) (hw_mem i)
    · exact cancelOp_mem (ha_mem i) (hv₁.finiteImage_mem k)
    · exact ha_mem i
    · exact cancelOp_mem (hw_mem i) (hv₁.finiteImage_mem k)
    · exact hw_mem i
    · exact cancelOp_mem hone_mem (hv₁.finiteImage_mem k)
    · exact hone_mem
    · exact cancelOp_mem (hvp_mem p) (hv₁.finiteImage_mem k)
    · exact hvp_mem p
  have hsum₂ (σ τ : P.Φ s) :
      ∑ i₂ : I₂, (c₂ i₂ : ℂ) * Φ σ (v₂ i₂) * conj (Φ τ (v₂ i₂)) =
        if σ = τ then ((P.d + h₁ * K : ℕ) : ℂ) else 0 := by
    have hfa (i : Fin n) := isTightFrame_sub_rankOne hv₁ hc₁ hh₁_pos (ha_mem i) (hna_pos i) (hna_c i)
    have hfw (i : Fin n) := isTightFrame_sub_rankOne hv₁ hc₁ hh₁_pos (hw_mem i) (hnw_pos i) (hnw_c i)
    have hf1 := isTightFrame_inject_vector hv₁ hone_mem h1_c
    have hfp (p : S_p) := isTightFrame_inject_vector hv₁ (hvp_mem p) (hnvp_c p)
    dsimp only [v₂, c₂]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sigma]
    have hp1 (i : Fin n) :
        ∑ j : Unit ⊕ (I₁ ⊕ Unit) ⊕ (I₁ ⊕ Unit),
          (c_piece1 (i, j) : ℂ) * Φ σ (v_piece1 (i, j)) * conj (Φ τ (v_piece1 (i, j))) =
        (if σ = τ then ((2 * h₁ * na i ^ 2 + 2 * h₁ * nw i ^ 2 : ℕ) : ℂ) else 0) +
          (Φ σ (a i + w i) * conj (Φ τ (a i + w i)) -
            Φ σ (a i) * conj (Φ τ (a i)) - Φ σ (w i) * conj (Φ τ (w i))) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, c_piece1, v_piece1, Sum.elim_inl,
        Sum.elim_inr, Nat.cast_one, one_mul, v₁_a, c₁_a, v₁_w, c₁_w]
      have hge_a : 1 ≤ 2 * h₁ * na i := Nat.mul_pos (Nat.mul_pos (by norm_num) hh₁_pos) (hna_pos i)
      have hge_w : 1 ≤ 2 * h₁ * nw i := Nat.mul_pos (Nat.mul_pos (by norm_num) hh₁_pos) (hnw_pos i)
      have hfa_s := (hfa i).2.2 σ τ
      have hfw_s := (hfw i).2.2 σ τ
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr] at hfa_s hfw_s
      push_cast [Nat.cast_sub hge_a, Nat.cast_sub hge_w]
      dsimp only [h₁]
      rw [hfa_s, hfw_s]
      push_cast
      split_ifs <;> ring
    have hp_one : ∑ x : I₁ ⊕ Unit, (c_one x : ℂ) * Φ σ (v_one x) * conj (Φ τ (v_one x)) =
        if σ = τ then ((h₁ * f ^ 2 : ℕ) : ℂ) else 0 := by
      simpa only [v_one, c_one, h₁, mul_assoc] using hf1.sum_mul_conj σ τ
    have hp_vp (p : S_p) :
        ∑ x : I₁ ⊕ Unit, (c_vp p x : ℂ) * Φ σ (v_vp p x) * conj (Φ τ (v_vp p x)) =
        if σ = τ then ((h₁ * nvp p ^ 2 : ℕ) : ℂ) else 0 := by
      simpa only [v_vp, c_vp, h₁, mul_assoc] using (hfp p).sum_mul_conj σ τ
    simp only [Sum.elim_inl, Sum.elim_inr]
    simp_rw [hp1, Finset.sum_add_distrib, hsigned σ τ, hp_one, hp_vp]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte, K]
      push_cast
      have h_s1 : (∑ x : Fin n, (2 * (h₁ : ℂ) * (na x : ℂ) ^ 2 + 2 * (h₁ : ℂ) * (nw x : ℂ) ^ 2)) =
          (h₁ : ℂ) * ∑ x : Fin n, (2 * (na x : ℂ) ^ 2 + 2 * (nw x : ℂ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h_s1, ← Finset.mul_sum]
      ring
    · simp [hστ]
  -- Size bound on `P.d + h₁ * K`.
  let M₀ : ℝ := (f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2
  have hf_ge1 : (1 : ℝ) ≤ f := by exact_mod_cast hf_pos
  have hq₀_ge1 : (1 : ℝ) ≤ P.q₀ := by exact_mod_cast NeZero.pos P.q₀
  have hd_ge1 : (1 : ℝ) ≤ P.d := by exact_mod_cast hd_pos
  have hM₀_ge1 : 1 ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ (f : ℝ) ^ 2 := one_le_pow₀ hf_ge1
    have h2 : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 2 := one_le_pow₀ hq₀_ge1
    have h3 : (1 : ℝ) ≤ (P.d : ℝ) ^ 3 := one_le_pow₀ hd_ge1
    have h4 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS_ge1
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ (f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2 := by gcongr
  have hna_le (i : Fin n) : (na i : ℝ) ≤ M₀ := by
    have h2 : 2 * (na i : ℝ) = ‖P.traceEmb s (a i)‖ ^ 2 := by
      rw [P.traceEmb_norm_sq, hna_r i]
    rw [ha_eq i] at h2
    have hub : ‖(z i : TraceSpace (P.Φ s))‖ ^ 2 ≤ (P.d / 2 : ℝ) * S ^ 2 := by
      have h1 : ‖(z i : TraceSpace (P.Φ s))‖ ≤ Real.sqrt (P.d / 2) * S :=
        (hz_ub i).trans_eq (by rw [hS_eq])
      calc ‖(z i : TraceSpace (P.Φ s))‖ ^ 2
          ≤ (Real.sqrt (P.d / 2) * S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (P.d / 2 : ℝ) * S ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hna_sm : (na i : ℝ) ≤ (P.d : ℝ) * S ^ 2 := by linarith
    have hfq : (1 : ℝ) ≤ (f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (f : ℝ) ^ 2 := one_le_pow₀ hf_ge1
      have h2' : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 2 := one_le_pow₀ hq₀_ge1
      have h3 : (1 : ℝ) ≤ (P.d : ℝ) ^ 2 := one_le_pow₀ hd_ge1
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ (f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 2 := by gcongr
    calc (na i : ℝ) ≤ 1 * ((P.d : ℝ) * S ^ 2) := by linarith
      _ ≤ ((f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 2) * ((P.d : ℝ) * S ^ 2) :=
          mul_le_mul_of_nonneg_right hfq (by positivity)
      _ = M₀ := by dsimp only [M₀]; ring
  have hnw_le (i : Fin n) : (nw i : ℝ) ≤ M₀ := by
    have hy_norm : ∑ τ : P.Φ s, ‖Φ τ (y i)‖ ^ 2 = ‖(zDual i : TraceSpace (P.Φ s))‖ ^ 2 / 2 := by
      rw [← hy_eq i, P.traceEmb_norm_sq]
      ring
    have hquad_norm : ‖conj (quadGen P.d)‖ ^ 2 = (1 + (P.d : ℝ)) / 4 := by
      rw [Complex.norm_conj, quadGen, norm_div, Complex.norm_ofNat, div_pow,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      ring
    have hsum_w : (nw i : ℝ) =
        (P.d : ℝ) ^ 2 * ((1 + (P.d : ℝ)) / 4) * (‖(zDual i : TraceSpace (P.Φ s))‖ ^ 2 / 2) := by
      rw [← hnw_r i, ← hy_norm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hphi_w i τ, norm_mul, norm_mul, Complex.norm_natCast, mul_pow, mul_pow, hquad_norm]
    have hzD_sq : ‖(zDual i : TraceSpace (P.Φ s))‖ ^ 2 ≤ (1 / 2 : ℝ) * S ^ 2 := by
      have h1 : ‖(zDual i : TraceSpace (P.Φ s))‖ ≤ (Real.sqrt 2)⁻¹ * S :=
        (hzDual_ub i).trans_eq (by rw [hS_eq])
      calc ‖(zDual i : TraceSpace (P.Φ s))‖ ^ 2
          ≤ ((Real.sqrt 2)⁻¹ * S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (1 / 2 : ℝ) * S ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hnw_sm : (nw i : ℝ) ≤ (P.d : ℝ) ^ 3 * S ^ 2 := by
      have h1d : (1 + (P.d : ℝ)) / 4 ≤ P.d := by linarith
      have hprod : (P.d : ℝ) ^ 2 * ((1 + (P.d : ℝ)) / 4) *
          (‖(zDual i : TraceSpace (P.Φ s))‖ ^ 2 / 2) ≤
          (P.d : ℝ) ^ 2 * (P.d : ℝ) * ((1 / 2 * S ^ 2) / 2) := by gcongr
      have hdp : (0 : ℝ) ≤ (P.d : ℝ) ^ 3 * S ^ 2 := by positivity
      linarith
    have hfq : (1 : ℝ) ≤ (f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (f : ℝ) ^ 2 := one_le_pow₀ hf_ge1
      have : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 2 := one_le_pow₀ hq₀_ge1
      nlinarith
    calc (nw i : ℝ) ≤ 1 * ((P.d : ℝ) ^ 3 * S ^ 2) := by linarith
      _ ≤ ((f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2) * ((P.d : ℝ) ^ 3 * S ^ 2) :=
          mul_le_mul_of_nonneg_right hfq (by positivity)
      _ = M₀ := by dsimp only [M₀]; ring
  have hnvp_le (p : S_p) : (nvp p : ℝ) ≤ M₀ := by
    have h2 : 2 * (nvp p : ℝ) = ‖P.traceEmb s (vp p)‖ ^ 2 := by
      rw [P.traceEmb_norm_sq, hnvp_r p]
    have hz_sum : ∑ i : Fin n, ‖(z i : TraceSpace (P.Φ s))‖ ≤
        (2 * f : ℝ) * (Real.sqrt (P.d / 2) * S) := by
      calc ∑ i : Fin n, ‖(z i : TraceSpace (P.Φ s))‖
          ≤ ∑ _i : Fin n, Real.sqrt (P.d / 2) * S :=
              Finset.sum_le_sum fun i _ ↦ (hz_ub i).trans_eq (by rw [hS_eq])
        _ = (n : ℝ) * (Real.sqrt (P.d / 2) * S) := by simp
        _ = (2 * f : ℝ) * (Real.sqrt (P.d / 2) * S) := by rw [hn_eq]; push_cast; rfl
    have hp_le_q₀ : (p.1 : ℝ) ≤ P.q₀ :=
      Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos P.q₀) (Nat.dvd_of_mem_primeFactors p.2))
    have hvp_sq : ‖P.traceEmb s (vp p)‖ ^ 2 ≤
        ((P.q₀ : ℝ) * ((2 * f : ℝ) * (Real.sqrt (P.d / 2) * S))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        ((hvp_norm p).trans (mul_le_mul hp_le_q₀ hz_sum (by positivity) (Nat.cast_nonneg _))) 2
    have hvp_simp : ((P.q₀ : ℝ) * ((2 * f : ℝ) * (Real.sqrt (P.d / 2) * S))) ^ 2 =
        2 * ((f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) * S ^ 2) := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (P.d : ℝ) / 2)]
      ring
    have hd_cube : (P.d : ℝ) ≤ (P.d : ℝ) ^ 3 := by
      calc (P.d : ℝ) = (P.d : ℝ) * 1 := (mul_one _).symm
        _ ≤ (P.d : ℝ) * (P.d : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hd_ge1) (Nat.cast_nonneg _)
        _ = (P.d : ℝ) ^ 3 := by ring
    calc (nvp p : ℝ) ≤ (f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) * S ^ 2 := by linarith
      _ ≤ (f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2 := by gcongr
      _ = M₀ := rfl
  have hS_card : (S_p.card : ℝ) ≤ P.q₀ := by
    have hsub : S_p ⊆ Finset.Ioc 0 P.q₀ := fun q hq ↦
      Finset.mem_Ioc.2 ⟨(Nat.prime_of_mem_primeFactors hq).pos,
        Nat.le_of_dvd (NeZero.pos P.q₀) (Nat.dvd_of_mem_primeFactors hq)⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hK_le : (K : ℝ) ≤ ((9 * f + P.q₀ : ℕ) : ℝ) * M₀ ^ 2 := by
    have hpart1 : (∑ i : Fin n, (2 * na i ^ 2 + 2 * nw i ^ 2 : ℕ) : ℝ) ≤ 8 * f * M₀ ^ 2 := by
      have hterm (i : Fin n) : ((2 * na i ^ 2 + 2 * nw i ^ 2 : ℕ) : ℝ) ≤ 4 * M₀ ^ 2 := by
        push_cast
        have h1 : (na i : ℝ) ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hna_le i) 2
        have h2 : (nw i : ℝ) ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hnw_le i) 2
        linarith
      calc (∑ i : Fin n, (2 * na i ^ 2 + 2 * nw i ^ 2 : ℕ) : ℝ)
          = ∑ i : Fin n, ((2 * na i ^ 2 + 2 * nw i ^ 2 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ∑ _i : Fin n, 4 * M₀ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * (4 * M₀ ^ 2) := by simp
        _ = 8 * f * M₀ ^ 2 := by rw [hn_eq]; push_cast; ring
    have hpart2 : (f : ℝ) ^ 2 ≤ f * M₀ ^ 2 := by
      have hqdS : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2 := by
        have h1 : (1 : ℝ) ≤ (P.q₀ : ℝ) ^ 2 := one_le_pow₀ hq₀_ge1
        have h2 : (1 : ℝ) ≤ (P.d : ℝ) ^ 3 := one_le_pow₀ hd_ge1
        have h3 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS_ge1
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2 := by gcongr
      have hf_M : (f : ℝ) ≤ M₀ := by
        calc (f : ℝ) ≤ (f : ℝ) ^ 2 * 1 := by nlinarith
          _ ≤ (f : ℝ) ^ 2 * ((P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2) :=
              mul_le_mul_of_nonneg_left hqdS (sq_nonneg _)
          _ = M₀ := by dsimp only [M₀]; ring
      calc (f : ℝ) ^ 2 = (f : ℝ) * (f : ℝ) := sq (f : ℝ)
        _ ≤ (f : ℝ) * M₀ := mul_le_mul_of_nonneg_left hf_M (Nat.cast_nonneg _)
        _ = (f : ℝ) * (M₀ * 1) := by ring
        _ ≤ (f : ℝ) * (M₀ * M₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM₀_ge1 (by positivity))
              (Nat.cast_nonneg _)
        _ = f * M₀ ^ 2 := by ring
    have hpart3 : (∑ p : S_p, (nvp p ^ 2 : ℕ) : ℝ) ≤ P.q₀ * M₀ ^ 2 := by
      calc (∑ p : S_p, (nvp p ^ 2 : ℕ) : ℝ)
          = ∑ p : S_p, (nvp p : ℝ) ^ 2 := by push_cast; rfl
        _ ≤ ∑ _p : S_p, M₀ ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hnvp_le p) 2
        _ = (S_p.card : ℝ) * M₀ ^ 2 := by simp
        _ ≤ P.q₀ * M₀ ^ 2 := mul_le_mul_of_nonneg_right hS_card (sq_nonneg _)
    have hK_eq : (K : ℝ) = (∑ i : Fin n, (2 * na i ^ 2 + 2 * nw i ^ 2 : ℕ) : ℝ) +
        (f : ℝ) ^ 2 + (∑ p : S_p, (nvp p ^ 2 : ℕ) : ℝ) := by
      simp only [K, Nat.cast_add, Nat.cast_sum, Nat.cast_pow]
    calc (K : ℝ)
        = (∑ i : Fin n, (2 * na i ^ 2 + 2 * nw i ^ 2 : ℕ) : ℝ) + (f : ℝ) ^ 2 +
            (∑ p : S_p, (nvp p ^ 2 : ℕ) : ℝ) := hK_eq
      _ ≤ 8 * (f : ℝ) * M₀ ^ 2 + (f : ℝ) * M₀ ^ 2 + (P.q₀ : ℝ) * M₀ ^ 2 :=
          add_le_add (add_le_add hpart1 hpart2) hpart3
      _ = ((9 * f + P.q₀ : ℕ) : ℝ) * M₀ ^ 2 := by push_cast; ring
  have hlen_le : ((P.d + h₁ * K : ℕ) : ℝ) ≤ P.d + h₁ * ((9 * f + P.q₀ : ℕ) : ℝ) * M₀ ^ 2 := by
    push_cast
    push_cast at hK_le
    nlinarith [show (0 : ℝ) ≤ h₁ by exact Nat.cast_nonneg _]
  refine ⟨K, I₂, inferInstance, v₂, c₂,
    ⟨hv₂_mem, fun σ τ ↦ by simpa only [mul_assoc] using hsum₂ σ τ⟩,
    hc₂, hlen_le, fun p hp _ ↦ ?_⟩
  by_cases hp_dvd : p ∣ P.q₀
  · have hp_mem : p ∈ S_p := Nat.mem_primeFactors.2 ⟨hp.out, hp_dvd, NeZero.ne _⟩
    exact ⟨Sum.inr (Sum.inr ⟨⟨p, hp_mem⟩, Sum.inr ()⟩), by
      simpa [v₂, v_vp] using hvp_unit ⟨p, hp_mem⟩⟩
  · have hp_ndvd_q₁ : ¬ p ∣ P.q₁ s := mt (P.dvd_q₀_of_dvd_q₁ hp.out) hp_dvd
    refine ⟨Sum.inr (Sum.inl (Sum.inr ())), fun τ ↦ ?_⟩
    simpa [v₂, v_one] using P.norm_iota_periodFactor_eq_one s hp_ndvd_q₁

end MainSeysenFrames

/-- There is a tight frame in `𝔞₀` (`P.E s`), with all multiplicities `1`, whose length is a
positive natural number prime to `p`. -/
lemma exists_isTightFrame_not_dvd (P : Parameters) (s p : ℕ) [hp : Fact p.Prime] :
    ∃ b : ℕ, p.Coprime b ∧
      ∃ (I : Type) (_ : Fintype I) (v : I → P.E s), IsTightFrame v 1 b := by
  by_cases hpq₁ : p ∣ P.q₁ s
  · by_cases hph₁ : p ∣ P.integralFrameBound s
    · obtain ⟨K, I₂, _, v₂, c₂, hv₂, _, _, _⟩ := P.exists_seysen_secondary_tightFrame s
      refine ⟨P.d + P.integralFrameBound s * K, hp.out.coprime_iff_not_dvd.2 fun hpd ↦ ?_,
        _, inferInstance, _, hv₂.repeat_vectors⟩
      have hpd' : p ∣ P.d := (Nat.dvd_add_left (dvd_mul_of_dvd_left hph₁ K)).1 hpd
      have hp_eq_d : p = P.d := (Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hpd'
      exact P.d_prime.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (P.coprime_q₁_d s).symm
        (hp_eq_d ▸ hpq₁))
    · obtain ⟨I₁, _, v₁, c₁, hv₁, _⟩ := P.exists_primary_tightFrame s
      exact ⟨P.integralFrameBound s, hp.out.coprime_iff_not_dvd.2 hph₁,
        _, inferInstance, _, hv₁.repeat_vectors⟩
  · have hp_q₀ : ¬ p ∣ P.q₀ := fun h ↦ hpq₁ (h.mul_right (towerDeg s))
    have h_cop : p.Coprime (P.q₁ s * P.relFrameBoundP p hp_q₀) := by
      refine hp.out.coprime_iff_not_dvd.2 fun hdvd ↦ ?_
      rcases hp.out.dvd_mul.1 hdvd with hq₁ | hrel
      · exact hpq₁ hq₁
      · exact P.not_dvd_relFrameBoundP p hp_q₀ hrel
    have hz_mem (m : Fin (P.q₁ s)) :
        finiteImage id ((P.zetaInt s : P.E s) ^ m.val) ∈ Ô (P.E s) := by
      have hpow : ((P.zetaInt s ^ m.val : 𝓞 (P.E s)) : P.E s) = (P.zetaInt s : P.E s) ^ m.val := by
        simp
      rw [← hpow]
      exact finiteImage_coe_mem _
    have htf := P.isTightFrame_tensor_relFrame s hz_mem (P.sum_zeta_pow_mul_conj s)
      (P.sum_relFrameVecP_mul_conj p hp_q₀)
    exact ⟨P.q₁ s * P.relFrameBoundP p hp_q₀, h_cop, _, inferInstance, _, htf⟩

/-- Two tight frames in `𝔞₀ ⊂ P.E s` of coprime lengths `h₁`, `h₂`, with `h₁ = P.integralFrameBound s`
and `h₂` controlled polynomially in `(d, q₀, f)` times `seysenBound (2 f)^4`, such that at every
prime `p` and embedding `ιₚ` some frame vector has a unit linear form. -/
lemma exists_coprime_tightFrames (P : Parameters) (s : ℕ)
    (h_const_lt : P.constantBound < P.d) :
    let h₁ := P.integralFrameBound s
    let f := Fintype.card (P.Φ s)
    let S := Lib.Seysen.seysenBound (2 * f)
    ∃ (h₁' h₂ : ℕ) (I₁ I₂ : Type) (_ : Fintype I₁) (_ : Fintype I₂)
      (v₁ : I₁ → P.E s) (v₂ : I₂ → P.E s),
      IsTightFrame v₁ 1 h₁' ∧
      IsTightFrame v₂ 1 h₂ ∧
      h₁'.Coprime h₂ ∧
      h₁' = h₁ ∧
      (h₂ : ℝ) ≤ P.d + h₁ * ((9 * f + P.q₀ : ℕ) : ℝ) *
        ((f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 * S ^ 2) ^ 2 ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        (∃ i₁ : I₁, P.HasUnitLinearForm s p (v₁ i₁)) ∨
          (∃ i₂ : I₂, P.HasUnitLinearForm s p (v₂ i₂)) := by
  let h₁ := P.integralFrameBound s
  obtain ⟨I₁, _, v₁, c₁, hv₁, hc₁⟩ := P.exists_primary_tightFrame s
  obtain ⟨K, I₂, _, v₂, c₂, hv₂, hc₂, hlen_le, hunit⟩ := P.exists_seysen_secondary_tightFrame s
  have hcop : h₁.Coprime (P.d + h₁ * K) := by
    refine Nat.coprime_of_dvd fun q hq hq1 hq2 ↦ ?_
    have hqd : q ∣ P.d := (Nat.dvd_add_left (dvd_mul_of_dvd_left hq1 K)).1 hq2
    exact hq.not_dvd_one
      ((P.coprime_integralFrameBound_d s h_const_lt).gcd_eq_one ▸ Nat.dvd_gcd hq1 hqd)
  refine ⟨h₁, P.d + h₁ * K, _, _, inferInstance, inferInstance,
    _, _, hv₁.repeat_vectors, hv₂.repeat_vectors, hcop, rfl, hlen_le, fun p _ _ ↦ ?_⟩
  obtain ⟨i₂, hi₂⟩ := hunit p
  exact .inr ⟨⟨i₂, ⟨0, hc₂ i₂⟩⟩, hi₂⟩

/-- Given two tight frames of coprime lengths `h₁`, `h₂`, for every `m ≥ h₁ h₂ + R (h₁ + h₂)` they
combine into a tight frame of length `m` with all multiplicities at least `R`. -/
lemma exists_isTightFrame_of_coprime_pair {h₁ h₂ : ℕ} {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
    {v₁ : I₁ → P.E s} {v₂ : I₂ → P.E s}
    (hv₁ : IsTightFrame v₁ 1 h₁) (hv₂ : IsTightFrame v₂ 1 h₂) (h_coprime : h₁.Coprime h₂)
    {m R : ℕ} (h_large : h₁ * h₂ + R * (h₁ + h₂) ≤ m) :
    ∃ c : I₁ ⊕ I₂ → ℕ,
      IsTightFrame (Sum.elim v₁ v₂) c m ∧
      ∀ j : I₁ ⊕ I₂, R ≤ c j := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, a * h₁ + b * h₂ = m - R * (h₁ + h₂) :=
    Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le h₁ h₂ _
      (by simp [h_coprime.gcd_eq_one])
      ((Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)).trans (Nat.le_sub_of_add_le h_large))
  have h_sum : (a + R) * h₁ + (b + R) * h₂ = m := by lia
  have h1 : IsTightFrame v₁ (fun _ ↦ a + R) ((a + R) * h₁) := by simpa using hv₁.mul_left_general (a + R)
  have h2 : IsTightFrame v₂ (fun _ ↦ b + R) ((b + R) * h₂) := by simpa using hv₂.mul_left_general (b + R)
  exact ⟨_, by simpa only [h_sum] using h1.sumElim h2, by simp⟩

end Parameters

namespace Data

open Real

variable {P : Parameters} (D : Data P)

/-- Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the
exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. The
principal level `M = D.M` is the product of the two distinct primes `D.levelPrime 0` and
`D.levelPrime 1` of the data, which lie in `[b ^ 10, b ^ 11]`. There is a tight frame `v` of length
`M` with multiplicities `c i ≥ 6 f b`. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y = v i` makes `periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in
the CM type. -/
theorem exists_isTightFrame :
    ∃ (I : Type) (_ : Fintype I) (v : I → D.E) (c : I → ℕ),
      IsTightFrame v c D.M ∧
      (∀ i : I, 6 * D.f * D.b ≤ c i) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ i : I, P.HasUnitLinearForm D.towerExp p (v i) := by
  obtain ⟨h₁, h₂, I₁, I₂, _, _, v₁, v₂, hv₁, hv₂, h_coprime, hh₁_eq, hh₂_le, h_unit⟩ :=
    P.exists_coprime_tightFrames D.towerExp D.constantBound_lt_d
  have hscale := D.scale_inequalities
  have hc_ge64 : (64 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).1
  have hlogB_pos : 0 < D.logB := by linarith
  have hlogX_pos : 0 ≤ D.logX := by linarith
  have hlogX1_ge1 : (1 : ℝ) ≤ D.logX₁ := by linarith
  have hx_ge1 : (1 : ℝ) ≤ D.x := Real.one_le_exp hlogX_pos
  have hf_le_x12 : (D.f : ℝ) ≤ D.x ^ 12 := D.le_of_hasLogBound
  have htower_le_x12 : (towerDeg D.towerExp : ℝ) ≤ D.x ^ 12 := D.le_of_hasLogBound
  have hconst_le_x : P.constantBound ≤ D.x := D.le_of_hasLogBound
  have hB_le_x : (P.baseFrameBound : ℝ) ≤ D.x := P.baseFrameBound_le_constantBound.trans hconst_le_x
  have hq₀_le_x : (P.q₀ : ℝ) ≤ D.x := (le_constantBound (P := P)).2.1.trans hconst_le_x
  have hS_pos : 0 ≤ Lib.Seysen.seysenBound (2 * D.f) := (Lib.Seysen.seysenBound_pos _).le
  have hS_le : Lib.Seysen.seysenBound (2 * D.f) ≤ Real.exp (D.logB / 100) := by
    have hf_pos : 0 < D.f := Fintype.card_pos
    have h4f_ge1 : (1 : ℝ) ≤ 2 * ((2 * D.f : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ D.f := by exact_mod_cast hf_pos
      linarith
    have h4f_le : 2 * ((2 * D.f : ℕ) : ℝ) ≤ Real.exp (12 * D.logX) := by
      have h4 : 2 * ((2 * D.f : ℕ) : ℝ) = 4 * (D.f : ℝ) := by push_cast; ring
      rw [h4]
      exact D.le_of_hasLogBound
    have hlog4f : Real.log (2 * ((2 * D.f : ℕ) : ℝ)) ≤ 12 * D.logX := by
      calc Real.log (2 * ((2 * D.f : ℕ) : ℝ))
          ≤ Real.log (Real.exp (12 * D.logX)) := Real.log_le_log (by linarith) h4f_le
        _ = 12 * D.logX := Real.log_exp _
    have hlog4f_nonneg : 0 ≤ Real.log (2 * ((2 * D.f : ℕ) : ℝ)) := Real.log_nonneg h4f_ge1
    have hsq_le : 6 * (Real.log (2 * ((2 * D.f : ℕ) : ℝ))) ^ 2 ≤ 864 * D.logX ^ 2 := by
      have hsq : (Real.log (2 * ((2 * D.f : ℕ) : ℝ))) ^ 2 ≤ (12 * D.logX) ^ 2 :=
        pow_le_pow_left₀ hlog4f_nonneg hlog4f 2
      nlinarith
    have hlogX1_pow6 : D.logX₁ ^ 6 ≤ D.logB := by
      have hlogX1_pos : 0 < D.logX₁ := by linarith
      have hexp6 : Real.exp (((6 : ℕ) : ℝ) * Real.log D.logX₁) ≤ Real.exp (Real.log D.logB) := by
        simpa using Real.exp_le_exp.2 hscale.2.2.2.2
      rw [Real.exp_natCast_mul, Real.exp_log hlogX1_pos, Real.exp_log hlogB_pos] at hexp6
      exact hexp6
    have hlogX1_pow2 : D.logX₁ ^ 2 ≤ D.logX₁ ^ 6 := by
      calc D.logX₁ ^ 2 = D.logX₁ ^ 2 * 1 := (mul_one _).symm
        _ ≤ D.logX₁ ^ 2 * D.logX₁ ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hlogX1_ge1) (sq_nonneg _)
        _ = D.logX₁ ^ 6 := by ring
    have h_exp_le : 6 * (Real.log (2 * ((2 * D.f : ℕ) : ℝ))) ^ 2 ≤ D.logB / 100 := by
      have h100 : 100 * (864 * D.logX ^ 2) ≤ (1e6 * D.logX) ^ 2 := by nlinarith [sq_nonneg D.logX]
      have hx1 : (1e6 * D.logX) ^ 2 ≤ D.logX₁ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hscale.2.2.1 2
      linarith
    exact Real.exp_le_exp.2 h_exp_le
  have hh₁_le_x13 : (h₁ : ℝ) ≤ D.x ^ 13 := by
    calc (h₁ : ℝ) = (P.baseFrameBound : ℝ) * (towerDeg D.towerExp : ℝ) := by
          rw [hh₁_eq, Parameters.integralFrameBound, Nat.cast_mul]
      _ ≤ D.x * D.x ^ 12 := mul_le_mul hB_le_x htower_le_x12 (Nat.cast_nonneg _) (le_trans zero_le_one hx_ge1)
      _ = D.x ^ 13 := by ring
  have hx_pow_le_b : ∀ k : ℕ, k ≤ 1000 → D.x ^ k ≤ Real.exp (D.logB / 10) := by
    intro k hk
    calc D.x ^ k = Real.exp ((k : ℝ) * D.logX) := by rw [Data.x, ← Real.exp_natCast_mul]
      _ ≤ Real.exp (D.logB / 10) := by
          refine Real.exp_le_exp.2 ?_
          have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
          nlinarith
  have h₁_bound : (h₁ : ℝ) ≤ D.b := by
    calc (h₁ : ℝ) ≤ D.x ^ 13 := hh₁_le_x13
      _ ≤ Real.exp (D.logB / 10) := hx_pow_le_b 13 (by norm_num)
      _ ≤ D.b := Real.exp_le_exp.2 (by linarith)
  have h₂_bound : (h₂ : ℝ) ≤ D.b := by
    have h10_le_x : (10 : ℝ) ≤ D.x := by
      rw [Data.x]
      linarith [Real.add_one_le_exp D.logX]
    have h_lin_le : ((9 * D.f + P.q₀ : ℕ) : ℝ) ≤ D.x ^ 13 := by
      push_cast
      have hqf : (P.q₀ : ℝ) ≤ D.x ^ 12 := hq₀_le_x.trans (by
        calc D.x = D.x * 1 := (mul_one _).symm
          _ ≤ D.x * D.x ^ 11 := mul_le_mul_of_nonneg_left (one_le_pow₀ hx_ge1) (le_trans zero_le_one hx_ge1)
          _ = D.x ^ 12 := by ring)
      calc (9 : ℝ) * (D.f : ℝ) + (P.q₀ : ℝ) ≤ 9 * D.x ^ 12 + D.x ^ 12 := by linarith
        _ = 10 * D.x ^ 12 := by ring
        _ ≤ D.x * D.x ^ 12 := mul_le_mul_of_nonneg_right h10_le_x (by positivity)
        _ = D.x ^ 13 := by ring
    have hd_le_x4 : (P.d : ℝ) ≤ D.x ^ 4 := by
      rw [Data.x, ← Real.exp_natCast_mul]
      simpa using D.d_le
    have hpoly_le : ((D.f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3) ≤ D.x ^ 38 := by
      calc (D.f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3
          ≤ (D.x ^ 12) ^ 2 * D.x ^ 2 * (D.x ^ 4) ^ 3 := by gcongr
        _ = D.x ^ 38 := by ring
    have hS4_le : (Lib.Seysen.seysenBound (2 * D.f) ^ 2) ^ 2 ≤ Real.exp (D.logB / 25) := by
      calc (Lib.Seysen.seysenBound (2 * D.f) ^ 2) ^ 2
          ≤ ((Real.exp (D.logB / 100)) ^ 2) ^ 2 := by gcongr
        _ = Real.exp (D.logB / 25) := by
            rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
            congr 1; push_cast; ring
    have hmain_le : (h₁ : ℝ) * ((9 * D.f + P.q₀ : ℕ) : ℝ) *
        ((D.f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 *
          Lib.Seysen.seysenBound (2 * D.f) ^ 2) ^ 2 ≤
        Real.exp (D.logB / 2) := by
      calc (h₁ : ℝ) * ((9 * D.f + P.q₀ : ℕ) : ℝ) *
            ((D.f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 *
              Lib.Seysen.seysenBound (2 * D.f) ^ 2) ^ 2
          = ((h₁ : ℝ) * ((9 * D.f + P.q₀ : ℕ) : ℝ) *
              ((D.f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3) ^ 2) *
              (Lib.Seysen.seysenBound (2 * D.f) ^ 2) ^ 2 := by ring
        _ ≤ (D.x ^ 13 * D.x ^ 13 * (D.x ^ 38) ^ 2) * Real.exp (D.logB / 25) := by
            gcongr
        _ = D.x ^ 102 * Real.exp (D.logB / 25) := by ring
        _ ≤ Real.exp (D.logB / 10) * Real.exp (D.logB / 25) :=
            mul_le_mul_of_nonneg_right (hx_pow_le_b 102 (by norm_num)) (Real.exp_pos _).le
        _ = Real.exp (D.logB / 10 + D.logB / 25) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (D.logB / 2) := Real.exp_le_exp.2 (by linarith)
    have hd_le_half : (P.d : ℝ) ≤ Real.exp (D.logB / 2) :=
      hd_le_x4.trans ((hx_pow_le_b 4 (by norm_num)).trans (Real.exp_le_exp.2 (by linarith)))
    calc (h₂ : ℝ)
        ≤ (P.d : ℝ) + (h₁ : ℝ) * ((9 * D.f + P.q₀ : ℕ) : ℝ) *
            ((D.f : ℝ) ^ 2 * (P.q₀ : ℝ) ^ 2 * (P.d : ℝ) ^ 3 *
              Lib.Seysen.seysenBound (2 * D.f) ^ 2) ^ 2 := by
            simpa [hh₁_eq] using hh₂_le
      _ ≤ Real.exp (D.logB / 2) + Real.exp (D.logB / 2) := add_le_add hd_le_half hmain_le
      _ = 2 * Real.exp (D.logB / 2) := by ring
      _ ≤ Real.exp 1 * Real.exp (D.logB / 2) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
      _ = Real.exp (1 + D.logB / 2) := (Real.exp_add _ _).symm
      _ ≤ D.b := Real.exp_le_exp.2 (by linarith)
  have h_large : h₁ * h₂ + ⌈6 * D.f * D.b⌉₊ * (h₁ + h₂) ≤ D.M := by
    have h_log₁ : D.HasLogUpper h₁ D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    have h_log₂ : D.HasLogUpper h₂ D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    exact D.nat_le_of_hasLogBound
  obtain ⟨c, hu, hc⟩ := Parameters.exists_isTightFrame_of_coprime_pair hv₁ hv₂ h_coprime h_large
  refine ⟨I₁ ⊕ I₂, inferInstance, Sum.elim v₁ v₂, c, hu, fun j ↦ Nat.ceil_le.1 (hc j),
    fun p _ _ ↦ ?_⟩
  rcases h_unit p with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
  · exact ⟨.inl i₁, hi₁⟩
  · exact ⟨.inr i₂, hi₂⟩

end Data

end New.General

