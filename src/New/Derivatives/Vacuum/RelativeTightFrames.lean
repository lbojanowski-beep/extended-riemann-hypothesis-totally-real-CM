module

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Trace.Basic
public import New.Derivatives.Vacuum.GeneralTightFrames
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Relative tight frames of `𝓞 M''` over `𝓞 F₀` with `p`-coprime length

For every rational prime `p`, this file constructs a relative tight frame `w : I → 𝓞 P.M''` of
`M'' = M'(ζ_{q₀})` over `F₀ = ℚ(ζ_{q₀})` of positive length `M` with `¬ p ∣ M` and `1 ∈ range w`:
whenever two embeddings `m', n' : P.M'' →ₐ[ℚ] ℂ` agree on `F₀`,
`∑ i : I, m' (w i) * conj (n' (w i)) = if m' = n' then M else 0`.

Combining these frames over prime divisors of `q₀` yields the two coprime relative frames used by
`ShortVectors.lean` and `StandardDataProducts.lean` without requiring `E / ℚ` abelian.
-/

@[expose] public section

noncomputable section

namespace New.General.Parameters
open New

open Finset NumberField ComplexConjugate Matrix IntermediateField Classical

section RelFrameHelpers

variable (P : Parameters)

private lemma complex_I_mem_F₀ : Complex.I ∈ P.F₀ := by
  have h4 : zetaℂ 4 = Complex.I := by
    simp only [zetaℂ]
    have harg : 2 * Real.pi * Complex.I / (4 : ℕ) = (Real.pi / 2 : ℝ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  exact cycloField_ℂ_le_of_dvd P.four_dvd_q₀ (h4 ▸ zetaℂ_mem_cycloField_ℂ 4)

private lemma isTotallyComplex_F₀ : IsTotallyComplex P.F₀ := by
  refine ⟨fun φ ↦ InfinitePlace.not_isReal_iff_isComplex.1 fun hreal ↦ ?_⟩
  let i₀ : P.F₀ := ⟨Complex.I, P.complex_I_mem_F₀⟩
  have hi₀_sq : i₀ ^ 2 = -1 := Subtype.ext (by simp [i₀])
  have hsq : (φ.embedding i₀) ^ 2 = -1 := by
    have := congrArg φ.embedding hi₀_sq
    simpa using this
  have him : (φ.embedding i₀).im = 0 := by
    have hconj : starRingEnd ℂ (φ.embedding i₀) = φ.embedding i₀ :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hreal)) i₀
    exact Complex.conj_eq_iff_im.1 hconj
  have hre_sq : (φ.embedding i₀).re ^ 2 = -1 := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re, him] using this
  nlinarith [sq_nonneg (φ.embedding i₀).re]

private lemma isCMField_F₀ : IsCMField P.F₀ := by
  have : IsTotallyComplex P.F₀ := P.isTotallyComplex_F₀
  exact isCMField_of_forall_exists_conj P.F₀ (hasGlobalConj_cycloField_ℂ P.q₀)

private lemma isCMField_M'' : IsCMField P.M'' := by
  have : IsTotallyComplex P.F₀ := P.isTotallyComplex_F₀
  exact isCMField_of_forall_exists_conj P.F₀
    (P.hasGlobalConj_M'.sup (hasGlobalConj_cycloField_ℂ P.q₀))

/-- An element `ω ∈ 𝓞 P.F₀` satisfying `ω + star ω = 1` and `ω * star ω = 1` (namely `-ζ₃`). -/
private lemma exists_omega_F₀ [IsCMField P.F₀] :
    ∃ ω : 𝓞 P.F₀, ω + star ω = 1 ∧ ω * star ω = 1 := by
  have hζ₃_mem : zetaℂ 3 ∈ P.F₀ :=
    cycloField_ℂ_le_of_dvd P.three_dvd_q₀ (zetaℂ_mem_cycloField_ℂ 3)
  let ζ₃ : P.F₀ := ⟨zetaℂ 3, hζ₃_mem⟩
  have hprim : IsPrimitiveRoot ζ₃ 3 :=
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaℂ 3)
  let z : 𝓞 P.F₀ := hprim.toInteger
  have hz : IsPrimitiveRoot z 3 := hprim.toInteger_isPrimitiveRoot
  have hz_star : star z = z ^ 2 := by
    apply RingOfIntegers.ext
    apply (P.F₀).val.injective
    rw [coe_star_ringOfIntegers]
    change (P.F₀).val.toRingHom (star (z : P.F₀)) = _
    rw [map_star_complex (P.F₀).val.toRingHom]
    have hz_coe : ((z : P.F₀) : ℂ) = zetaℂ 3 := rfl
    have hnorm : ‖(z : ℂ)‖ = 1 := by
      rw [hz_coe]
      exact (isPrimitiveRoot_zetaℂ 3).norm'_eq_one (by decide)
    have hpow3 : (z : ℂ) ^ 3 = 1 := by
      rw [hz_coe]
      exact (isPrimitiveRoot_zetaℂ 3).pow_eq_one
    change conj (z : ℂ) = (z : ℂ) ^ 2
    rw [← Complex.inv_eq_conj hnorm]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hpow3])
  have hsum0 : z ^ 2 + z + 1 = 0 := by
    have h := hz.geom_sum_eq_zero (by decide : 1 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one] at h
    linear_combination h
  refine ⟨-z, ?_, ?_⟩
  · rw [star_neg, hz_star]
    linear_combination -hsum0
  · rw [star_neg, hz_star, neg_mul_neg, ← pow_succ', hz.pow_eq_one]

/-- Every element of `P.F₀` clears into `𝓞 P.F₀` by a positive natural number. -/
private lemma exists_nat_mul_mem_ringOfIntegers_F₀ (y : P.F₀) :
    ∃ (n : ℕ) (a : 𝓞 P.F₀), 0 < n ∧ (a : P.F₀) = (n : P.F₀) * y := by
  classical
  obtain ⟨b, c, hc_ne, hbc⟩ := IsFractionRing.div_surjective (A := 𝓞 P.F₀) y
  have hc_ne0 : c ≠ 0 := nonZeroDivisors.ne_zero hc_ne
  have hbc' : (b : P.F₀) / (c : P.F₀) = y := hbc
  let N_int : ℤ := Algebra.norm ℤ (c : 𝓞 P.F₀)
  have hN_ne : N_int ≠ 0 := by
    intro h0
    have hQ : Algebra.norm ℚ (c : P.F₀) = 0 := by
      rw [← Algebra.coe_norm_int (K := P.F₀) c]
      dsimp only [N_int] at h0
      rw [h0, Int.cast_zero]
    exact hc_ne0 (RingOfIntegers.coe_eq_zero_iff.1 ((Algebra.norm_eq_zero_iff (R := ℚ)).1 hQ))
  have hc_dvd : c ∣ (N_int : 𝓞 P.F₀) := by
    have hprod : (∏ σ : Gal(P.F₀ / ℚ), σ (c : P.F₀)) = (N_int : P.F₀) := by
      have h1 := Algebra.norm_eq_prod_automorphisms ℚ (c : P.F₀)
      rw [← Algebra.coe_norm_int (K := P.F₀) c] at h1
      simpa [N_int] using h1.symm
    let u : 𝓞 P.F₀ := ∏ σ ∈ Finset.univ.erase (1 : Gal(P.F₀ / ℚ)),
      galRestrict ℤ ℚ P.F₀ (𝓞 P.F₀) σ c
    refine ⟨u, ?_⟩
    apply RingOfIntegers.ext
    have hcoe : (u : P.F₀) = ∏ σ ∈ Finset.univ.erase (1 : Gal(P.F₀ / ℚ)), σ (c : P.F₀) := by
      simp [u, map_prod, algebraMap_galRestrict_apply]
    change (N_int : P.F₀) = (c : P.F₀) * (u : P.F₀)
    rw [hcoe, ← hprod]
    have hmul := Finset.mul_prod_erase Finset.univ (fun σ : Gal(P.F₀ / ℚ) ↦ σ (c : P.F₀))
      (Finset.mem_univ (1 : Gal(P.F₀ / ℚ)))
    simpa only [AlgEquiv.one_apply] using hmul.symm
  obtain ⟨u, hu⟩ := hc_dvd
  have hnat_pos : 0 < N_int.natAbs := Int.natAbs_pos.2 hN_ne
  rcases Int.natAbs_eq N_int with hpos | hneg
  · refine ⟨N_int.natAbs, u * b, hnat_pos, ?_⟩
    have hc0 : (c : P.F₀) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc_ne0
    have hN_eq : (N_int.natAbs : P.F₀) = (c : P.F₀) * (u : P.F₀) := by
      have h1 : ((N_int.natAbs : ℤ) : P.F₀) = (N_int : P.F₀) := by rw [← hpos]
      simpa [← map_mul, ← hu] using h1
    push_cast
    rw [← hbc', hN_eq]
    field_simp [hc0]
  · refine ⟨N_int.natAbs, -(u * b), hnat_pos, ?_⟩
    have hc0 : (c : P.F₀) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc_ne0
    have hN_eq : (N_int.natAbs : P.F₀) = -((c : P.F₀) * (u : P.F₀)) := by
      have h1 : ((N_int.natAbs : ℤ) : P.F₀) = -(N_int : P.F₀) := by
        have : (N_int.natAbs : ℤ) = -N_int := by omega
        rw [this, Int.cast_neg]
      simpa [← map_mul, ← hu] using h1
    push_cast
    rw [← hbc', hN_eq]
    field_simp [hc0]

/-- Generic fiber-embedding count and trace formula, avoiding any competing `Algebra F ℂ`
instance when `F` is an `IntermediateField ℚ ℂ`. -/
private lemma trace_eq_sum_fiberEmb {F M : Type*} [Field F] [Field M]
    [Algebra ℚ F] [Algebra ℚ M] [Algebra F M] [IsScalarTower ℚ F M]
    [FiniteDimensional ℚ F] [FiniteDimensional ℚ M] [FiniteDimensional F M]
    (φ : F →ₐ[ℚ] ℂ) :
    Fintype.card {m : M →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ F M) = φ} =
      Module.finrank F M ∧
    ∀ x : M, φ (Algebra.trace F M x) =
      ∑ m : {m : M →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ F M) = φ}, m.1 x := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq fun q ↦ (φ.commutes q).symm
  let eqv : {m : M →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ F M) = φ} ≃ (M →ₐ[F] ℂ) :=
    { toFun := fun ⟨m, hm⟩ ↦ { m with commutes' := fun a ↦ AlgHom.congr_fun hm a }
      invFun := fun f ↦ ⟨f.restrictScalars ℚ, AlgHom.ext fun a ↦ f.commutes a⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
  refine ⟨(Fintype.card_congr eqv).trans (AlgHom.card F M ℂ), fun x ↦ ?_⟩
  change algebraMap F ℂ (Algebra.trace F M x) = _
  rw [_root_.trace_eq_sum_embeddings ℂ, ← eqv.sum_comp]
  rfl

/-- Hermitian `LDLᴴ` decomposition over `P.F₀` for any totally positive definite Hermitian matrix. -/
private lemma exists_herm_ldl_decomp [IsCMField P.F₀] (n : ℕ) :
    ∀ (Q : Matrix (Fin n) (Fin n) P.F₀),
      (∀ i j, Q j i = star (Q i j)) →
      (∀ (φ : P.F₀ →ₐ[ℚ] ℂ) (x : Fin n → ℂ), x ≠ 0 →
        0 < (∑ i : Fin n, ∑ j : Fin n, conj (x i) * φ (Q i j) * x j).re) →
      ∃ (α : Fin n → P.F₀) (w : Fin n → Fin n → P.F₀),
        (∀ k, star (α k) = α k ∧ ∀ φ : P.F₀ →ₐ[ℚ] ℂ, 0 < (φ (α k)).re) ∧
        ∀ i j, Q i j = ∑ k : Fin n, α k * w k i * star (w k j) := by
  induction n with
  | zero =>
    intro Q _ _
    exact ⟨Fin.elim0, Fin.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0⟩
  | succ m ih =>
    intro Q hH hpos
    let d : P.F₀ := Q 0 0
    have hd_star : star d = d := (hH 0 0).symm
    have hd_pos (φ : P.F₀ →ₐ[ℚ] ℂ) : 0 < (φ d).re := by
      let e0 : Fin (m + 1) → ℂ := Pi.single (0 : Fin (m + 1)) (1 : ℂ)
      have h0 := hpos φ e0 (by
        intro h
        simpa [e0] using congrFun h 0)
      have heq : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          conj (e0 i) * φ (Q i j) * e0 j = φ d := by
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [e0, d]
          · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
          · simp
        · intro i _ hi; simp [e0, Pi.single_eq_of_ne hi]
        · simp
      rwa [heq] at h0
    have hd_ne : d ≠ 0 := by
      intro hd0
      have h0 := hd_pos (P.F₀).val
      rw [hd0, map_zero, Complex.zero_re] at h0
      exact lt_irrefl _ h0
    let v : Fin (m + 1) → P.F₀ := fun i ↦ Q i 0 * d⁻¹
    let Q' : Matrix (Fin m) (Fin m) P.F₀ := fun i j ↦
      Q i.succ j.succ - d * v i.succ * star (v j.succ)
    have hstar_v (j : Fin (m + 1)) : star (v j) = Q 0 j * d⁻¹ := by
      dsimp only [v]
      rw [star_mul', star_inv₀, hd_star, ← hH j 0]
    have hdvv (i j : Fin (m + 1)) : d * v i * star (v j) = Q i 0 * Q 0 j * d⁻¹ := by
      rw [hstar_v j]
      dsimp only [v]
      field_simp [hd_ne]
    have hQ'_H (i j : Fin m) : Q' j i = star (Q' i j) := by
      simp only [Q', hdvv, star_sub, star_mul', star_inv₀, hd_star, ← hH]
      ring
    have hQ'_pos (φ : P.F₀ →ₐ[ℚ] ℂ) (x : Fin m → ℂ) (hx : x ≠ 0) :
        0 < (∑ i : Fin m, ∑ j : Fin m, conj (x i) * φ (Q' i j) * x j).re := by
      have hφd_ne : φ d ≠ 0 := (map_ne_zero_iff φ φ.injective).2 hd_ne
      have hφd_conj : conj (φ d) = φ d := by
        have h := map_star_complex φ.toRingHom d
        rw [hd_star] at h
        exact h.symm
      let S : ℂ := ∑ j : Fin m, φ (Q 0 j.succ) * x j
      let x₀ : ℂ := -S * (φ d)⁻¹
      let x' : Fin (m + 1) → ℂ := Fin.cons x₀ x
      have hx' : x' ≠ 0 := by
        intro h0
        apply hx
        ext i
        simpa [x'] using congrFun h0 i.succ
      have hconj_S : ∑ i : Fin m, conj (x i) * φ (Q i.succ 0) = conj S := by
        simp only [S, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h := map_star_complex φ.toRingHom (Q 0 i.succ)
        rw [hH 0 i.succ]
        change conj (x i) * φ.toRingHom (star (Q 0 i.succ)) = conj (φ (Q 0 i.succ)) * conj (x i)
        rw [h, Complex.star_def, mul_comm]
        rfl
      have hsum_eq : ∑ i : Fin m, ∑ j : Fin m, conj (x i) * φ (Q' i j) * x j =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), conj (x' i) * φ (Q i j) * x' j := by
        have hLHS : ∑ i : Fin m, ∑ j : Fin m, conj (x i) * φ (Q' i j) * x j =
            (∑ i : Fin m, ∑ j : Fin m, conj (x i) * φ (Q i.succ j.succ) * x j) -
              conj S * S * (φ d)⁻¹ := by
          have hterm (i j : Fin m) : conj (x i) * φ (Q' i j) * x j =
              conj (x i) * φ (Q i.succ j.succ) * x j -
                (conj (x i) * φ (Q i.succ 0)) * (φ (Q 0 j.succ) * x j) * (φ d)⁻¹ := by
            simp only [Q', hdvv, map_sub, map_mul, map_inv₀]
            ring
          simp only [hterm, Finset.sum_sub_distrib]
          congr 1
          calc ∑ i : Fin m, ∑ j : Fin m,
                conj (x i) * φ (Q i.succ 0) * (φ (Q 0 j.succ) * x j) * (φ d)⁻¹
              = ∑ i : Fin m, (conj (x i) * φ (Q i.succ 0) * S) * (φ d)⁻¹ :=
                Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = (∑ i : Fin m, conj (x i) * φ (Q i.succ 0)) * S * (φ d)⁻¹ := by
                rw [← Finset.sum_mul, ← Finset.sum_mul]
            _ = conj S * S * (φ d)⁻¹ := by rw [hconj_S]
        have hRHS : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), conj (x' i) * φ (Q i j) * x' j =
            conj x₀ * φ d * x₀ + conj x₀ * S + conj S * x₀ +
              ∑ i : Fin m, ∑ j : Fin m, conj (x i) * φ (Q i.succ j.succ) * x j := by
          dsimp only [x']
          rw [Fin.sum_univ_succ]
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          rw [Finset.sum_add_distrib]
          have h1 : ∑ j : Fin m, conj x₀ * φ (Q 0 j.succ) * x j = conj x₀ * S := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have h2 : ∑ i : Fin m, conj (x i) * φ (Q i.succ 0) * x₀ = conj S * x₀ := by
            rw [← Finset.sum_mul, hconj_S]
          rw [h1, h2]
          dsimp only [d]
          ring
        rw [hLHS, hRHS]
        have hcx₀ : conj x₀ = -conj S * (φ d)⁻¹ := by
          simp [x₀, hφd_conj]
        rw [hcx₀]
        dsimp only [x₀]
        field_simp [hφd_ne]
        ring
      rw [hsum_eq]
      exact hpos φ x' hx'
    obtain ⟨α', w', hα', hQ'_eq⟩ := ih Q' hQ'_H hQ'_pos
    refine ⟨Fin.cons d α', Fin.cons v (fun k ↦ Fin.cons 0 (w' k)), ?_, fun i j ↦ ?_⟩
    · intro k
      refine Fin.cases ⟨hd_star, hd_pos⟩ hα' k
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp only [hdvv, Fin.cons_zero, mul_zero, star_zero, Finset.sum_const_zero, add_zero]
          dsimp only [d] at hd_ne ⊢; field_simp [hd_ne]
        · simp only [hdvv, Fin.cons_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
          dsimp only [d] at hd_ne ⊢; field_simp [hd_ne]
      · refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp only [hdvv, Fin.cons_zero, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
          dsimp only [d] at hd_ne ⊢; field_simp [hd_ne]
        · simp only [Fin.cons_succ]
          have h := hQ'_eq i' j'
          dsimp only [Q', v] at h ⊢
          linear_combination h

/-- Every totally positive `star`-fixed element of `P.F₀` is a positive rational combination of
norms `y * star y` (`y ∈ P.F₀`). -/
private lemma exists_totPos_decomp_F₀ [IsCMField P.F₀] :
    ∀ (α : P.F₀), star α = α → (∀ φ : P.F₀ →ₐ[ℚ] ℂ, 0 < (φ α).re) →
      ∃ (I : Type) (_ : Fintype I) (q : I → ℚ) (y : I → P.F₀),
        (∀ i, 0 < q i) ∧ α = ∑ i : I, (q i : P.F₀) * (y i * star (y i)) := by
  let _ : CMType P.F₀ := { }
  intro α hα_star hα_pos
  -- Real subspace `S = {x : P.F₀ | star x = x}` has `ℚ`-dimension `g = card (InfinitePlace P.F₀)`.
  let S : Submodule ℚ P.F₀ :=
    { carrier := {x : P.F₀ | star x = x}
      add_mem' := fun {a b} ha hb ↦ show star (a + b) = a + b by rw [star_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun q {x} hx ↦ by
        show star (q • x) = q • x
        rw [Algebra.smul_def, star_mul', hx]
        congr 1
        apply (P.F₀).val.injective
        change (P.F₀).val.toRingHom (star _) = _
        rw [map_star_complex (P.F₀).val.toRingHom]
        simp }
  let i₀ : P.F₀ := ⟨Complex.I, P.complex_I_mem_F₀⟩
  have hi₀_sq : i₀ ^ 2 = -1 := Subtype.ext (by simp [i₀])
  have hi₀_star : star i₀ = -i₀ := by
    apply (P.F₀).val.injective
    change (P.F₀).val.toRingHom (star i₀) = _
    rw [map_star_complex (P.F₀).val.toRingHom]
    simp [i₀]
  let eSplit : P.F₀ ≃ₗ[ℚ] S × S :=
    { toFun := fun x ↦
        (⟨(2 : P.F₀)⁻¹ * (x + star x), by
            change star ((2 : P.F₀)⁻¹ * (x + star x)) = (2 : P.F₀)⁻¹ * (x + star x)
            rw [star_mul', star_inv₀, star_ofNat, star_add, star_star, add_comm, mul_comm]⟩,
         ⟨(2 * i₀)⁻¹ * (x - star x), by
            simp only [Set.mem_ofPred_eq, S, Submodule.mem_mk, AddSubmonoid.mem_mk,
              AddSubsemigroup.mem_mk, star_mul', star_inv₀, star_ofNat, hi₀_star, star_sub,
              star_star]
            have h2i : (2 * i₀ : P.F₀) ≠ 0 := by
              intro h0
              have := congrArg (P.F₀).val h0
              simp [i₀] at this
            field_simp [h2i]
            ring⟩)
      invFun := fun p ↦ p.1.1 + i₀ * p.2.1
      map_add' := fun x y ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, star_add] <;> ring
      map_smul' := fun q x ↦ by
        have hq : star (algebraMap ℚ P.F₀ q) = algebraMap ℚ P.F₀ q := by
          apply (P.F₀).val.injective
          change (P.F₀).val.toRingHom (star _) = _
          rw [map_star_complex (P.F₀).val.toRingHom]; simp
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply,
            Algebra.smul_def, star_mul', hq] <;> ring
      left_inv := fun x ↦ by
        have h2 : (2 : P.F₀) ≠ 0 := two_ne_zero
        have hi : i₀ ≠ 0 := fun h0 ↦ by simpa [i₀] using congrArg (P.F₀).val h0
        field_simp [h2, hi]
        ring
      right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        have h2 : (2 : P.F₀) ≠ 0 := two_ne_zero
        have hi : i₀ ≠ 0 := fun h0 ↦ by simpa [i₀] using congrArg (P.F₀).val h0
        have ha' : star a = a := ha
        have hb' : star b = b := hb
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (2 : P.F₀)⁻¹ * (a + i₀ * b + star (a + i₀ * b)) = a
          rw [star_add, star_mul', ha', hb', hi₀_star]
          field_simp [h2]; ring
        · change (2 * i₀)⁻¹ * (a + i₀ * b - star (a + i₀ * b)) = b
          rw [star_add, star_mul', ha', hb', hi₀_star]
          field_simp [h2, hi]; ring }
  let g : ℕ := Fintype.card (InfinitePlace P.F₀)
  have hfin_S : Module.finrank ℚ S = g := by
    have h2S : Module.finrank ℚ P.F₀ = Module.finrank ℚ S + Module.finrank ℚ S := by
      rw [eSplit.finrank_eq, Module.finrank_prod]
    have h2g : Module.finrank ℚ P.F₀ = 2 * g := finrank_eq_two_mul_card_infinitePlace P.F₀
    omega
  have hg_pos : 0 < g := Fintype.card_pos
  -- Evaluate `α` at each infinite place `τ`: `a τ := (Φ τ α).re > 0`.
  let a : InfinitePlace P.F₀ → ℝ := fun τ ↦ (Φ τ α).re
  have ha_pos (τ : InfinitePlace P.F₀) : 0 < a τ := by
    let φ : P.F₀ →ₐ[ℚ] ℂ := { Φ τ with commutes' := fun q ↦ by simp }
    exact hα_pos φ
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  let a_max : ℝ := Finset.univ.sup' Finset.univ_nonempty a
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun τ _ ↦ ha_pos τ
  have ha_max_pos : 0 < a_max :=
    ha_min_pos.trans_le ((Finset.inf'_le a (Finset.mem_univ (Classical.arbitrary _))).trans
      (Finset.le_sup' a (Finset.mem_univ _)))
  have ha_ge (τ : InfinitePlace P.F₀) : a_min ≤ a τ := Finset.inf'_le a (Finset.mem_univ τ)
  have ha_le (τ : InfinitePlace P.F₀) : a τ ≤ a_max := Finset.le_sup' a (Finset.mem_univ τ)
  -- Choose `ε > 0` small enough that `η := 3 * ε + g * ε ^ 2 < min (1/2) (a_min / (2 * a_max))`.
  let δ : ℝ := min (1 / 2) (a_min / (2 * a_max))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos ha_min_pos (by positivity))
  let ε : ℝ := min 1 (δ / (4 * (g + 3 : ℝ)))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ_pos (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hη_lt : 3 * ε + g * ε ^ 2 < δ := by
    have hε_le : ε ≤ δ / (4 * (g + 3 : ℝ)) := min_le_right _ _
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    calc 3 * ε + g * ε ^ 2 ≤ (g + 3 : ℝ) * ε := by nlinarith
      _ ≤ (g + 3 : ℝ) * (δ / (4 * (g + 3 : ℝ))) := by gcongr
      _ = δ / 4 := by field_simp
      _ < δ := by linarith
  -- By `denseRange_Φ`, pick `y τ₀ : P.F₀` approximating the indicator of `τ₀` within `ε`.
  have hex_y (τ₀ : InfinitePlace P.F₀) :
      ∃ y : P.F₀, ∀ τ : InfinitePlace P.F₀, ‖Φ τ y - (if τ = τ₀ then (1 : ℂ) else 0)‖ < ε := by
    let target : InfinitePlace P.F₀ → ℂ := fun τ ↦ if τ = τ₀ then 1 else 0
    have hopen : IsOpen {f : InfinitePlace P.F₀ → ℂ | ∀ τ, ‖f τ - target τ‖ < ε} := by
      have : {f : InfinitePlace P.F₀ → ℂ | ∀ τ, ‖f τ - target τ‖ < ε} =
          ⋂ τ : InfinitePlace P.F₀, {f | ‖f τ - target τ‖ < ε} := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun τ ↦
        isOpen_lt ((continuous_apply τ).sub continuous_const).norm continuous_const
    obtain ⟨y, hy⟩ := denseRange_Φ.exists_mem_open hopen ⟨target, fun τ ↦ by simp [hε_pos]⟩
    exact ⟨y, hy⟩
  choose y hy using hex_y
  let e : InfinitePlace P.F₀ → S := fun τ₀ ↦
    ⟨y τ₀ * star (y τ₀), by
      change star (y τ₀ * star (y τ₀)) = y τ₀ * star (y τ₀)
      rw [star_mul', star_star, mul_comm]⟩
  let M : InfinitePlace P.F₀ → InfinitePlace P.F₀ → ℝ := fun τ τ₀ ↦ (Φ τ (e τ₀).1).re
  have hM_eq (τ τ₀ : InfinitePlace P.F₀) : M τ τ₀ = ‖Φ τ (y τ₀)‖ ^ 2 := by
    dsimp only [M, e]
    rw [map_mul, map_star_complex, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hM_diag (τ₀ : InfinitePlace P.F₀) : |M τ₀ τ₀ - 1| ≤ 3 * ε := by
    have h1 : ‖Φ τ₀ (y τ₀) - 1‖ < ε := by simpa using hy τ₀ τ₀
    have hnorm_sub : |‖Φ τ₀ (y τ₀)‖ - 1| ≤ ε := by
      simpa using (abs_norm_sub_norm_le (Φ τ₀ (y τ₀)) 1).trans h1.le
    have hlo : 1 - ε ≤ ‖Φ τ₀ (y τ₀)‖ := by linarith [(abs_le.1 hnorm_sub).1]
    have hhi : ‖Φ τ₀ (y τ₀)‖ ≤ 1 + ε := by linarith [(abs_le.1 hnorm_sub).2]
    rw [hM_eq, abs_le]
    constructor <;> nlinarith
  have hM_off (τ τ₀ : InfinitePlace P.F₀) (hne : τ ≠ τ₀) : |M τ τ₀| ≤ ε ^ 2 := by
    have h1 : ‖Φ τ (y τ₀)‖ < ε := by simpa [hne] using hy τ₀ τ
    rw [hM_eq, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (Φ τ (y τ₀))]) h1.le
  -- Bound on deviation `A = M - I`: `|∑ τ₀, (M τ τ₀ - δ_{τ,τ₀}) * c τ₀| ≤ η * max |c|`.
  let η : ℝ := 3 * ε + g * ε ^ 2
  have hdev (c : InfinitePlace P.F₀ → ℝ) (B : ℝ) (hB : ∀ τ, |c τ| ≤ B) (τ : InfinitePlace P.F₀) :
      |∑ τ₀ : InfinitePlace P.F₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * c τ₀| ≤ η * B := by
    have hB_nonneg : 0 ≤ B := (abs_nonneg (c τ)).trans (hB τ)
    calc |∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * c τ₀|
        ≤ ∑ τ₀, |(M τ τ₀ - (if τ = τ₀ then 1 else 0)) * c τ₀| := Finset.abs_sum_le_sum_abs _ _
      _ = |M τ τ - 1| * |c τ| + ∑ τ₀ ∈ Finset.univ.erase τ, |M τ τ₀| * |c τ₀| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ)]
          simp only [↓reduceIte, abs_mul]
          congr 1
          refine Finset.sum_congr rfl fun τ₀ hτ₀ ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hτ₀).symm, sub_zero]
      _ ≤ (3 * ε) * B + ∑ _τ₀ ∈ Finset.univ.erase τ, ε ^ 2 * B := by
          refine add_le_add (mul_le_mul (hM_diag τ) (hB τ) (abs_nonneg _) (by positivity)) ?_
          refine Finset.sum_le_sum fun τ₀ hτ₀ ↦ ?_
          exact mul_le_mul (hM_off τ τ₀ (Finset.ne_of_mem_erase hτ₀).symm) (hB τ₀) (abs_nonneg _)
            (by positivity)
      _ ≤ (3 * ε + g * ε ^ 2) * B := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ,
            nsmul_eq_mul]
          have hcard_le : ((g - 1 : ℕ) : ℝ) ≤ g := Nat.cast_le.2 (Nat.sub_le g 1)
          change (3 * ε) * B + ((g - 1 : ℕ) : ℝ) * (ε ^ 2 * B) ≤ (3 * ε + g * ε ^ 2) * B
          nlinarith [mul_nonneg (sq_nonneg ε) hB_nonneg]
  -- `{e τ₀}` is `ℚ`-linearly independent in `S`.
  have hli : LinearIndependent ℚ e := by
    rw [linearIndependent_iff']
    intro t c hc
    let cR : InfinitePlace P.F₀ → ℝ := fun τ₀ ↦ if τ₀ ∈ t then (c τ₀ : ℝ) else 0
    have hMc0 (τ : InfinitePlace P.F₀) : ∑ τ₀, M τ τ₀ * cR τ₀ = 0 := by
      have h1 : (Φ τ (∑ τ₀ ∈ t, (c τ₀ : ℚ) • (e τ₀).1)).re = 0 := by
        have hcoe : (∑ τ₀ ∈ t, (c τ₀ : ℚ) • (e τ₀).1 : P.F₀) = 0 := by
          simpa using congrArg Subtype.val hc
        rw [hcoe, map_zero, Complex.zero_re]
      rw [map_sum, Complex.re_sum] at h1
      rw [← h1]
      have hsub : ∑ τ₀ : InfinitePlace P.F₀, M τ τ₀ * cR τ₀ = ∑ τ₀ ∈ t, M τ τ₀ * (c τ₀ : ℝ) := by
        simp only [cR, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsub]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      rw [Algebra.smul_def, map_mul,
        show (Φ τ) (algebraMap ℚ P.F₀ (c τ₀)) = ((c τ₀ : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
      dsimp only [M]; ring
    let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun τ ↦ |cR τ|
    have hB_le : B ≤ η * B := by
      refine (Finset.sup'_le_iff Finset.univ_nonempty _).2 fun τ _ ↦ ?_
      have hsplit : cR τ = -(∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * cR τ₀) := by
        have hsum : ∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * cR τ₀ =
            (∑ τ₀, M τ τ₀ * cR τ₀) - cR τ := by
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith [hMc0 τ, hsum]
      rw [hsplit, abs_neg]
      exact hdev cR B (fun τ' ↦ Finset.le_sup' (fun τ'' ↦ |cR τ''|) (Finset.mem_univ τ')) τ
    have hη_half : η < 1 / 2 := hη_lt.trans_le (min_le_left _ _)
    have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (Finset.le_sup' (fun τ'' ↦ |cR τ''|)
      (Finset.mem_univ (Classical.arbitrary _)))
    have hB0 : B = 0 := by nlinarith
    intro τ₀ hτ₀
    have hcR0 : |cR τ₀| = 0 := le_antisymm ((Finset.le_sup' (fun τ'' ↦ |cR τ''|)
      (Finset.mem_univ τ₀)).trans_eq hB0) (abs_nonneg _)
    have : (c τ₀ : ℝ) = 0 := by simpa [cR, hτ₀] using abs_eq_zero.1 hcR0
    exact_mod_cast this
  -- Hence `{e τ₀}` is a `ℚ`-basis of `S`.
  let bS : Module.Basis (InfinitePlace P.F₀) ℚ S :=
    basisOfLinearIndependentOfCardEqFinrank hli hfin_S.symm
  let q : InfinitePlace P.F₀ → ℚ := bS.repr ⟨α, hα_star⟩
  have hα_repr : α = ∑ τ₀ : InfinitePlace P.F₀, (q τ₀ : P.F₀) * (y τ₀ * star (y τ₀)) := by
    have h := (bS.sum_repr ⟨α, hα_star⟩).symm
    have hcoe := congrArg Subtype.val h
    rw [Submodule.coe_sum] at hcoe
    refine hcoe.trans (Finset.sum_congr rfl fun τ₀ _ ↦ ?_)
    rw [SetLike.val_smul, Algebra.smul_def]
    dsimp only [q, bS]
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact congrArg (· * (e τ₀).1) (by simp)
  have hMq (τ : InfinitePlace P.F₀) : ∑ τ₀, M τ τ₀ * (q τ₀ : ℝ) = a τ := by
    have h1 := congrArg (fun z : P.F₀ ↦ (Φ τ z).re) hα_repr
    rw [map_sum, Complex.re_sum] at h1
    dsimp only [a]
    rw [h1]
    refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
    rw [map_mul, map_ratCast, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
    dsimp only [M, e]; ring
  let Qmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun τ ↦ |(q τ : ℝ)|
  have hQmax_le : Qmax ≤ 2 * a_max := by
    have hstep : Qmax ≤ a_max + η * Qmax := by
      refine (Finset.sup'_le_iff Finset.univ_nonempty _).2 fun τ _ ↦ ?_
      have hsplit : (q τ : ℝ) = a τ - ∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * (q τ₀ : ℝ) := by
        have hsum : ∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * (q τ₀ : ℝ) =
            (∑ τ₀, M τ τ₀ * (q τ₀ : ℝ)) - (q τ : ℝ) := by
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith [hMq τ, hsum]
      calc |(q τ : ℝ)|
          ≤ |a τ| + |∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * (q τ₀ : ℝ)| := by
            rw [hsplit]; exact abs_sub _ _
        _ ≤ a_max + η * Qmax := add_le_add
            (by rw [abs_of_pos (ha_pos τ)]; exact ha_le τ)
            (hdev (fun τ₀ ↦ (q τ₀ : ℝ)) Qmax
              (fun τ' ↦ Finset.le_sup' (fun τ'' ↦ |(q τ'' : ℝ)|) (Finset.mem_univ τ')) τ)
    have hη_half : η < 1 / 2 := hη_lt.trans_le (min_le_left _ _)
    have hQ_nonneg : 0 ≤ Qmax := (abs_nonneg _).trans
      (Finset.le_sup' (fun τ'' ↦ |(q τ'' : ℝ)|) (Finset.mem_univ (Classical.arbitrary _)))
    nlinarith
  have hq_pos (τ : InfinitePlace P.F₀) : 0 < q τ := by
    have hsplit : (q τ : ℝ) = a τ - ∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * (q τ₀ : ℝ) := by
      have hsum : ∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * (q τ₀ : ℝ) =
          (∑ τ₀, M τ τ₀ * (q τ₀ : ℝ)) - (q τ : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      linarith [hMq τ, hsum]
    have hbound : |∑ τ₀, (M τ τ₀ - (if τ = τ₀ then 1 else 0)) * (q τ₀ : ℝ)| ≤ η * Qmax :=
      hdev (fun τ₀ ↦ (q τ₀ : ℝ)) Qmax
        (fun τ' ↦ Finset.le_sup' (fun τ'' ↦ |(q τ'' : ℝ)|) (Finset.mem_univ τ')) τ
    have hη_ratio : η * (2 * a_max) < a_min := by
      have hlt : η < a_min / (2 * a_max) := hη_lt.trans_le (min_le_right _ _)
      exact (lt_div_iff₀ (by positivity)).1 hlt
    have hη_nonneg : 0 ≤ η := by positivity
    have hreal : (0 : ℝ) < (q τ : ℝ) := by
      linarith [ha_ge τ, (abs_le.1 hbound).2, mul_le_mul_of_nonneg_left hQmax_le hη_nonneg]
    exact_mod_cast hreal
  exact ⟨InfinitePlace P.F₀, inferInstance, q, y, hq_pos, hα_repr⟩

/-- For Hermitian `B₀, T` over `P.F₀` with `B₀` totally positive definite, there exists `ε ∈ ℚ_{>0}`
such that `B₀ - ε • T` is still totally positive definite. -/
private lemma exists_rat_pos_sub_totPosDef [IsCMField P.F₀] {r : ℕ} (hr : 0 < r) :
    ∀ (B₀ T : Matrix (Fin r) (Fin r) P.F₀),
      (∀ i j, B₀ j i = star (B₀ i j)) →
      (∀ i j, T j i = star (T i j)) →
      (∀ (φ : P.F₀ →ₐ[ℚ] ℂ) (x : Fin r → ℂ), x ≠ 0 →
        0 < (∑ i : Fin r, ∑ j : Fin r, conj (x i) * φ (B₀ i j) * x j).re) →
      ∃ ε : ℚ, 0 < ε ∧
        ∀ (φ : P.F₀ →ₐ[ℚ] ℂ) (x : Fin r → ℂ), x ≠ 0 →
          0 < (∑ i : Fin r, ∑ j : Fin r, conj (x i) * φ (B₀ i j - (ε : P.F₀) * T i j) * x j).re := by
  intro B₀ T _ _ hB₀_pos
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let S : Set (Fin r → ℂ) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere (0 : Fin r → ℂ) 1
  have hS_nonempty : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hr⟩ (1 : ℂ), ?_⟩
    simp [S, Pi.norm_single]
  have hφ_bound (φ : P.F₀ →ₐ[ℚ] ℂ) : ∃ ε_φ : ℝ, 0 < ε_φ ∧
      ∀ x ∈ S, ε_φ * |(∑ i, ∑ j, conj (x i) * φ (T i j) * x j).re| <
        (∑ i, ∑ j, conj (x i) * φ (B₀ i j) * x j).re := by
    let f : (Fin r → ℂ) → ℝ := fun x ↦ (∑ i, ∑ j, conj (x i) * φ (B₀ i j) * x j).re
    let g : (Fin r → ℂ) → ℝ := fun x ↦ |(∑ i, ∑ j, conj (x i) * φ (T i j) * x j).re|
    have hf_cont : Continuous f := by fun_prop
    have hg_cont : Continuous g := by fun_prop
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := hS_compact.exists_isMinOn hS_nonempty hf_cont.continuousOn
    obtain ⟨x_max, hx_max_mem, hx_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hg_cont.continuousOn
    have hx_min_ne : x_min ≠ 0 := by
      intro h0
      have h1 : ‖x_min‖ = 1 := by simpa [S] using hx_min_mem
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hmin_pos : 0 < f x_min := hB₀_pos φ x_min hx_min_ne
    have hmax_nonneg : 0 ≤ g x_max := abs_nonneg _
    refine ⟨f x_min / (g x_max + 1), div_pos hmin_pos (by linarith), fun x hx ↦ ?_⟩
    have hgx : g x ≤ g x_max := hx_max hx
    have hfx : f x_min ≤ f x := hx_min hx
    have hlt : f x_min / (g x_max + 1) * g x < f x_min := by
      calc f x_min / (g x_max + 1) * g x
          ≤ f x_min / (g x_max + 1) * g x_max := by gcongr
        _ < f x_min / (g x_max + 1) * (g x_max + 1) := by gcongr; linarith
        _ = f x_min := div_mul_cancel₀ _ (by linarith)
    exact hlt.trans_le hfx
  choose ε_φ hε_φ_pos hε_φ_lt using hφ_bound
  have : Nonempty (P.F₀ →ₐ[ℚ] ℂ) := ⟨(P.F₀).val⟩
  let ε_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ε_φ
  have hε_min_pos : 0 < ε_min := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun φ _ ↦ hε_φ_pos φ
  obtain ⟨ε, hε_pos, hε_lt⟩ := exists_rat_btwn hε_min_pos
  refine ⟨ε, by exact_mod_cast hε_pos, fun φ x hx ↦ ?_⟩
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  let u : Fin r → ℂ := (‖x‖⁻¹ : ℝ) • x
  have hu_mem : u ∈ S := by
    simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
  have hε_le : (ε : ℝ) ≤ ε_φ φ := hε_lt.le.trans (Finset.inf'_le ε_φ (Finset.mem_univ φ))
  have h_u_pos : 0 < (∑ i, ∑ j, conj (u i) * φ (B₀ i j - (ε : P.F₀) * T i j) * u j).re := by
    have hsplit : (∑ i, ∑ j, conj (u i) * φ (B₀ i j - (ε : P.F₀) * T i j) * u j).re =
        (∑ i, ∑ j, conj (u i) * φ (B₀ i j) * u j).re -
          (ε : ℝ) * (∑ i, ∑ j, conj (u i) * φ (T i j) * u j).re := by
      have hterm (i j : Fin r) :
          conj (u i) * φ (B₀ i j - (ε : P.F₀) * T i j) * u j =
            conj (u i) * φ (B₀ i j) * u j - (ε : ℂ) * (conj (u i) * φ (T i j) * u j) := by
        simp only [map_sub, map_mul, map_ratCast]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.sub_re,
        ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
    rw [hsplit]
    have h1 : (ε : ℝ) * (∑ i, ∑ j, conj (u i) * φ (T i j) * u j).re ≤
        ε_φ φ * |(∑ i, ∑ j, conj (u i) * φ (T i j) * u j).re| :=
      calc (ε : ℝ) * (∑ i, ∑ j, conj (u i) * φ (T i j) * u j).re
          ≤ (ε : ℝ) * |(∑ i, ∑ j, conj (u i) * φ (T i j) * u j).re| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by exact_mod_cast hε_pos.le)
        _ ≤ ε_φ φ * |(∑ i, ∑ j, conj (u i) * φ (T i j) * u j).re| :=
            mul_le_mul_of_nonneg_right hε_le (abs_nonneg _)
    linarith [hε_φ_lt φ u hu_mem]
  have hscale : (∑ i, ∑ j, conj (x i) * φ (B₀ i j - (ε : P.F₀) * T i j) * x j).re =
      ‖x‖ ^ 2 * (∑ i, ∑ j, conj (u i) * φ (B₀ i j - (ε : P.F₀) * T i j) * u j).re := by
    have hx_eq (i : Fin r) : x i = (‖x‖ : ℂ) * u i := by
      simp [u, Complex.real_smul, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hnorm_pos.ne')]
    have hC : ∑ i, ∑ j, conj (x i) * φ (B₀ i j - (ε : P.F₀) * T i j) * x j =
        ((‖x‖ ^ 2 : ℝ) : ℂ) *
          ∑ i, ∑ j, conj (u i) * φ (B₀ i j - (ε : P.F₀) * T i j) * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hx_eq i, hx_eq j, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    rw [hC, Complex.re_ofReal_mul]
  rw [hscale]
  exact mul_pos (sq_pos_of_pos hnorm_pos) h_u_pos

/-- Any totally positive definite Hermitian matrix `Q` over `P.F₀` decomposes as a positive rational
combination of rank-1 integral matrices `y_k y_kᴴ` with `y_k ∈ (𝓞 P.F₀)^r`. -/
private lemma exists_herm_posDef_int_decomp [IsCMField P.F₀] {r : ℕ} :
    ∀ (Q : Matrix (Fin r) (Fin r) P.F₀),
      (∀ i j, Q j i = star (Q i j)) →
      (∀ (φ : P.F₀ →ₐ[ℚ] ℂ) (x : Fin r → ℂ), x ≠ 0 →
        0 < (∑ i : Fin r, ∑ j : Fin r, conj (x i) * φ (Q i j) * x j).re) →
      ∃ (J : Type) (_ : Fintype J) (q : J → ℚ) (y : J → Fin r → 𝓞 P.F₀),
        (∀ k, 0 < q k) ∧
        ∀ i j, Q i j = ∑ k : J, (q k : P.F₀) * ((y k i : P.F₀) * star (y k j : P.F₀)) := by
  intro Q hH hpos
  obtain ⟨α, w, hα, hQ⟩ := P.exists_herm_ldl_decomp r Q hH hpos
  have hdecomp (k : Fin r) := P.exists_totPos_decomp_F₀ (α k) (hα k).1 (hα k).2
  choose I_k hI_k q_k y_k hq_k_pos hα_eq using hdecomp
  let J : Type := Σ k : Fin r, I_k k
  let _ : Fintype J := inferInstance
  -- For each `⟨k, s⟩ : J` and `i : Fin r`, clear the denominator of `y_k k s * w k i` into `𝓞 P.F₀`.
  have hclear (p : J) : ∃ (d : ℕ) (v : Fin r → 𝓞 P.F₀), 0 < d ∧
      ∀ i : Fin r, (v i : P.F₀) = (d : P.F₀) * (y_k p.1 p.2 * w p.1 i) := by
    choose n a hn ha using fun i : Fin r ↦
      P.exists_nat_mul_mem_ringOfIntegers_F₀ (y_k p.1 p.2 * w p.1 i)
    let d : ℕ := ∏ i : Fin r, n i
    have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ hn i
    refine ⟨d, fun i ↦ ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 P.F₀) * a i, hd_pos, fun i ↦ ?_⟩
    dsimp only
    change ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : P.F₀) * (a i : P.F₀) = _
    rw [ha i, ← mul_assoc, ← Nat.cast_mul,
      Finset.prod_erase_mul Finset.univ n (Finset.mem_univ i)]
  choose d_vec v_vec hd_pos hv_eq using hclear
  refine ⟨J, inferInstance, fun p ↦ q_k p.1 p.2 / (d_vec p : ℚ) ^ 2, v_vec,
    fun p ↦ div_pos (hq_k_pos p.1 p.2) (sq_pos_of_pos (Nat.cast_pos.2 (hd_pos p))), fun i j ↦ ?_⟩
  rw [hQ i j, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hα_eq k, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hd_ne : (d_vec ⟨k, s⟩ : P.F₀) ≠ 0 := Nat.cast_ne_zero.2 (hd_pos ⟨k, s⟩).ne'
  rw [hv_eq ⟨k, s⟩ i, hv_eq ⟨k, s⟩ j]
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, star_mul', star_natCast]
  field_simp [hd_ne]

end RelFrameHelpers

section RelativeTightFrame

variable (P : Parameters)

/-- For every rational prime `p ∤ q₀`, there exists a relative tight frame `w : I → 𝓞 P.M''` of
`M''` over `F₀` of positive length `M` with `¬ p ∣ M` and `1 ∈ range w`. Such `p` are unramified in
`M''/F₀`, since `n₀ ∈ 𝔇(M''/F₀)` and the prime factors of `n₀` divide `q₀`. -/
lemma exists_rel_tightFrame_M''_not_dvd (p : ℕ) [hp : Fact p.Prime] (hp_not_q₀ : ¬ p ∣ P.q₀) :
    ∃ (M : ℕ) (I : Type) (_ : Fintype I) (w : I → 𝓞 P.M''),
      ¬ p ∣ M ∧ 0 < M ∧ (∃ i : I, w i = 1) ∧
      ∀ m' n' : P.M'' →ₐ[ℚ] ℂ,
        m'.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') =
          n'.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') →
        ∑ i : I, m' (w i) * conj (n' (w i)) = if m' = n' then (M : ℂ) else 0 := by
  let _ : IsCMField P.F₀ := P.isCMField_F₀
  let _ : IsCMField P.M'' := P.isCMField_M''
  have : FiniteDimensional P.F₀ P.M'' := FiniteDimensional.right ℚ P.F₀ P.M''
  let r : ℕ := Module.finrank P.F₀ P.M''
  have hr_pos : 0 < r := Module.finrank_pos
  -- Step 1: Collect all prime ideals `𝔭 ∈ S_p` of `𝓞 P.F₀` above `(p)`.
  let pF₀ : Ideal (𝓞 P.F₀) := Ideal.span {(p : 𝓞 P.F₀)}
  have hpF₀_ne : pF₀ ≠ ⊥ := by
    simp [pF₀, hp.out.ne_zero]
  have hfin_factors : (UniqueFactorizationMonoid.normalizedFactors pF₀).toFinset.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hunit : IsUnit pF₀ := by
      have h0 : UniqueFactorizationMonoid.normalizedFactors pF₀ = 0 := by
        ext q
        have hq : q ∉ (UniqueFactorizationMonoid.normalizedFactors pF₀).toFinset := by
          simp [hne]
        simp only [Multiset.mem_toFinset] at hq
        simp [Multiset.count_eq_zero.2 hq]
      exact (UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff hpF₀_ne).1 h0
    have htop : pF₀ = ⊤ := Ideal.isUnit_iff.1 hunit
    have h1 : (1 : 𝓞 P.F₀) ∈ pF₀ := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨u, hu⟩ := h1
    have hnorm := congrArg (Algebra.norm ℤ) hu
    rw [map_one, map_mul, Algebra.norm_natCast] at hnorm
    have hp_dvd_1 : (p : ℤ) ∣ 1 := by
      refine ⟨(p : ℤ) ^ (Module.finrank ℚ P.F₀ - 1) * Algebra.norm ℤ u, ?_⟩
      have hpos : 0 < Module.finrank ℚ P.F₀ := Module.finrank_pos
      have hpow : (p : ℤ) ^ Module.finrank ℚ P.F₀ = (p : ℤ) * (p : ℤ) ^ (Module.finrank ℚ P.F₀ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [RingOfIntegers.rank, hpow, mul_assoc] at hnorm
      exact hnorm
    have : p ∣ 1 := Int.natCast_dvd_natCast.1 hp_dvd_1
    exact hp.out.not_dvd_one this
  let S_p : Finset (Ideal (𝓞 P.F₀)) := (UniqueFactorizationMonoid.normalizedFactors pF₀).toFinset
  have hSp_prime (𝔭 : Ideal (𝓞 P.F₀)) (h𝔭 : 𝔭 ∈ S_p) : 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (p : 𝓞 P.F₀) ∈ 𝔭 := by
    have hmem : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors pF₀ := Multiset.mem_toFinset.1 h𝔭
    have hprime : Prime 𝔭 := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 hmem
    have hne_bot : 𝔭 ≠ ⊥ := hprime.ne_zero
    have hIprime : 𝔭.IsPrime := Ideal.isPrime_of_prime hprime
    have hdvd : 𝔭 ∣ pF₀ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    have hle : pF₀ ≤ 𝔭 := Ideal.dvd_iff_le.1 hdvd
    exact ⟨hIprime, hne_bot, hle (Ideal.mem_span_singleton_self _)⟩
  have hSp_mem_of_prime (𝔭 : Ideal (𝓞 P.F₀)) [𝔭.IsPrime] (hp𝔭 : (p : 𝓞 P.F₀) ∈ 𝔭) : 𝔭 ∈ S_p := by
    have hne : 𝔭 ≠ ⊥ := fun hb ↦ by
      rw [hb, Ideal.mem_bot] at hp𝔭
      exact (Nat.cast_ne_zero.2 hp.out.ne_zero) hp𝔭
    have hle : pF₀ ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem 𝔭).2 hp𝔭
    have hdvd : 𝔭 ∣ pF₀ := Ideal.dvd_iff_le.2 hle
    have hprime : Prime 𝔭 := Ideal.prime_of_isPrime hne inferInstance
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hpF₀_ne hprime.irreducible hdvd
    have hq_eq : q = 𝔭 := by
      have h1 := Ideal.dvd_iff_le.1 hq_assoc.dvd
      have h2 := Ideal.dvd_iff_le.1 hq_assoc.symm.dvd
      exact le_antisymm h1 h2
    exact Multiset.mem_toFinset.2 (hq_eq ▸ hq_mem)
  -- Step 2: At each `𝔭 ∈ S_p`, pick a local integral `F₀`-basis `e_𝔭` with `det(traceMatrix e_𝔭) ∉ 𝔭`.
  have hlocal' (𝔭 : S_p) : ∃ (e_p : Fin r → 𝓞 P.M''),
      ∃ (Δ_p : 𝓞 P.F₀), Δ_p ∉ 𝔭.1 ∧
        (Δ_p : P.F₀) =
          (Matrix.of fun i j ↦ Algebra.trace P.F₀ P.M'' ((e_p i : P.M'') * (e_p j : P.M''))).det := by
    have : 𝔭.1.IsPrime := (hSp_prime 𝔭.1 𝔭.2).1
    have hn₀ : (P.n₀ : 𝓞 P.F₀) ∉ 𝔭.1 := by
      intro hmem
      let w₀ : FinPlace P.F₀ := ⟨𝔭.1, (hSp_prime 𝔭.1 𝔭.2).1, (hSp_prime 𝔭.1 𝔭.2).2.1⟩
      exact hp_not_q₀ (P.toFieldData.dvd_q₀_of_dvd_n₀ hp.out
        ((w₀.natCast_mem_iff_dvd (hSp_prime 𝔭.1 𝔭.2).2.2).1 hmem))
    obtain ⟨ι, _, _, e₀, d₀, c₀, hc₀, _, hcard, hpair⟩ :=
      P.exists_local_dual_basis_M'' 𝔭.1 (hSp_prime 𝔭.1 𝔭.2).2.1 hn₀
    let eqv : Fin r ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    let e_p : Fin r → 𝓞 P.M'' := fun i ↦ e₀ (eqv i)
    let d_p : Fin r → 𝓞 P.M'' := fun i ↦ d₀ (eqv i)
    have htr_mem (a : 𝓞 P.M'') : ∃ t : 𝓞 P.F₀, (t : P.F₀) = Algebra.trace P.F₀ P.M'' (a : P.M'') :=
      ⟨⟨Algebra.trace P.F₀ P.M'' (a : P.M''), Algebra.isIntegral_trace (R := ℤ) a.isIntegral_coe⟩, rfl⟩
    let Ge : Matrix (Fin r) (Fin r) (𝓞 P.F₀) :=
      Matrix.of fun i j ↦ (htr_mem (e_p i * e_p j)).choose
    let Gd : Matrix (Fin r) (Fin r) (𝓞 P.F₀) :=
      Matrix.of fun i j ↦ (htr_mem (d_p i * d_p j)).choose
    have hGe_coe (i j : Fin r) : (Ge i j : P.F₀) =
        Algebra.trace P.F₀ P.M'' ((e_p i : P.M'') * (e_p j : P.M'')) :=
      (htr_mem (e_p i * e_p j)).choose_spec
    have hGd_coe (i j : Fin r) : (Gd i j : P.F₀) =
        Algebra.trace P.F₀ P.M'' ((d_p i : P.M'') * (d_p j : P.M'')) :=
      (htr_mem (d_p i * d_p j)).choose_spec
    have hdet_prod : Gd.det * Ge.det = c₀ ^ (2 * r) := by
      apply RingOfIntegers.ext
      apply (P.F₀).val.injective
      let φ₀ : P.F₀ →ₐ[ℚ] ℂ := (P.F₀).val
      obtain ⟨hcard_emb, htr_emb⟩ := trace_eq_sum_fiberEmb (F := P.F₀) (M := P.M'') φ₀
      let eEmb : Fin r ≃ {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ₀} :=
        (Fintype.equivFinOfCardEq hcard_emb).symm
      let Ee : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e_p i : P.M'')
      let Ed : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (d_p i : P.M'')
      have hGe_C : Ge.map (φ₀.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)) = Ee * Ee.transpose := by
        ext i j
        simp only [Matrix.map_apply, RingHom.comp_apply, hGe_coe, Matrix.mul_apply,
          Matrix.transpose_apply, Ee, Matrix.of_apply]
        change φ₀ (Algebra.trace P.F₀ P.M'' ((e_p i : P.M'') * (e_p j : P.M''))) = _
        rw [htr_emb, ← eEmb.sum_comp]
        refine Finset.sum_congr rfl fun k _ ↦ map_mul (eEmb k).1 _ _
      have hGd_C : Gd.map (φ₀.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)) = Ed * Ed.transpose := by
        ext i j
        simp only [Matrix.map_apply, RingHom.comp_apply, hGd_coe, Matrix.mul_apply,
          Matrix.transpose_apply, Ed, Matrix.of_apply]
        change φ₀ (Algebra.trace P.F₀ P.M'' ((d_p i : P.M'') * (d_p j : P.M''))) = _
        rw [htr_emb, ← eEmb.sum_comp]
        refine Finset.sum_congr rfl fun k _ ↦ map_mul (eEmb k).1 _ _
      have hT_C : Ed * Ee.transpose = (φ₀ (c₀ : P.F₀)) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Ed, Ee, Matrix.of_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        have htr : φ₀ (Algebra.trace P.F₀ P.M'' ((d_p i : P.M'') * (e_p j : P.M''))) =
            ∑ k : Fin r, (eEmb k).1 (d_p i : P.M'') * (eEmb k).1 (e_p j : P.M'') := by
          rw [htr_emb, ← eEmb.sum_comp]
          refine Finset.sum_congr rfl fun k _ ↦ map_mul (eEmb k).1 _ _
        rw [← htr, show Algebra.trace P.F₀ P.M'' ((d_p i : P.M'') * (e_p j : P.M'')) =
          if i = j then (c₀ : P.F₀) else 0 by
            simpa [d_p, e_p, eqv.injective.eq_iff] using hpair (eqv i) (eqv j)]
        split_ifs <;> simp [φ₀]
      have hdet_T : Ed.det * Ee.det = (φ₀ (c₀ : P.F₀)) ^ r := by
        have h := congrArg Matrix.det hT_C
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
          Fintype.card_fin] at h
        exact h
      have hdet_Ge : φ₀ (Ge.det : P.F₀) = Ee.det ^ 2 := by
        have h := congrArg Matrix.det hGe_C
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_transpose,
          ← sq] at h
        simpa [φ₀] using h
      have hdet_Gd : φ₀ (Gd.det : P.F₀) = Ed.det ^ 2 := by
        have h := congrArg Matrix.det hGd_C
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_transpose,
          ← sq] at h
        simpa [φ₀] using h
      change φ₀ ((Gd.det * Ge.det : 𝓞 P.F₀) : P.F₀) = φ₀ ((c₀ ^ (2 * r) : 𝓞 P.F₀) : P.F₀)
      push_cast
      rw [map_mul, map_pow, hdet_Gd, hdet_Ge, ← mul_pow, hdet_T, ← pow_mul, mul_comm]
    refine ⟨e_p, Ge.det, ?_, ?_⟩
    · intro hmem
      exact hc₀ ((hSp_prime 𝔭.1 𝔭.2).1.mem_of_pow_mem _ (hdet_prod ▸ Ideal.mul_mem_left _ _ hmem))
    · have hmap : Ge.map (algebraMap (𝓞 P.F₀) P.F₀) =
          Matrix.of fun i j ↦ Algebra.trace P.F₀ P.M'' ((e_p i : P.M'') * (e_p j : P.M'')) :=
        Matrix.ext fun i j ↦ hGe_coe i j
      rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  choose e_loc Δ_loc hΔ_loc_notMem hΔ_loc_eq using hlocal'
  -- Step 3: CRT over `S_p` to glue `{e_loc 𝔭}` into a single integral family `e : Fin r → 𝓞 P.M''`.
  have hcrt (𝔭 : S_p) : ∃ α : 𝓞 P.F₀, α - 1 ∈ 𝔭.1 ∧ ∀ 𝔮 ∈ S_p.erase 𝔭.1, α ∈ 𝔮 := by
    have hcop : IsCoprime 𝔭.1 (∏ 𝔮 ∈ S_p.erase 𝔭.1, 𝔮) := by
      refine IsCoprime.prod_right fun 𝔮 h𝔮 ↦ ?_
      have h𝔭_max : 𝔭.1.IsMaximal :=
        (hSp_prime 𝔭.1 𝔭.2).1.isMaximal (hSp_prime 𝔭.1 𝔭.2).2.1
      have h𝔮_mem : 𝔮 ∈ S_p := Finset.mem_of_mem_erase h𝔮
      have h𝔮_max : 𝔮.IsMaximal :=
        (hSp_prime 𝔮 h𝔮_mem).1.isMaximal (hSp_prime 𝔮 h𝔮_mem).2.1
      exact Ideal.isCoprime_iff_sup_eq.2
        (h𝔭_max.coprime_of_ne h𝔮_max (Finset.ne_of_mem_erase h𝔮).symm)
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1
      (show (1 : 𝓞 P.F₀) ∈ 𝔭.1 ⊔ ∏ 𝔮 ∈ S_p.erase 𝔭.1, 𝔮 by rw [hcop]; exact Submodule.mem_top)
    refine ⟨y, ?_, fun 𝔮 h𝔮 ↦ ?_⟩
    · have : y - 1 = -x := by linear_combination hxy
      rw [this]; exact neg_mem hx
    · exact (Finset.inf_le (f := id) h𝔮 : _ ≤ 𝔮) (Ideal.prod_le_inf hy)
  choose α_crt hα_one hα_zero using hcrt
  let e : Fin r → 𝓞 P.M'' := fun i ↦
    ∑ 𝔭 : S_p, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (α_crt 𝔭) * e_loc 𝔭 i
  -- Trace helper returning an element of `𝓞 P.F₀`.
  let trInt (a : 𝓞 P.M'') : 𝓞 P.F₀ :=
    ⟨Algebra.trace P.F₀ P.M'' (a : P.M''), Algebra.isIntegral_trace (R := ℤ) a.isIntegral_coe⟩
  have htrInt_coe (a : 𝓞 P.M'') : (trInt a : P.F₀) = Algebra.trace P.F₀ P.M'' (a : P.M'') := rfl
  have htrInt_add (a b : 𝓞 P.M'') : trInt (a + b) = trInt a + trInt b :=
    RingOfIntegers.ext (by simp [htrInt_coe, map_add])
  have htrInt_sub (a b : 𝓞 P.M'') : trInt (a - b) = trInt a - trInt b :=
    RingOfIntegers.ext (by simp [htrInt_coe, map_sub])
  have htrInt_mul_base (c : 𝓞 P.F₀) (a : 𝓞 P.M'') :
      trInt (algebraMap (𝓞 P.F₀) (𝓞 P.M'') c * a) = c * trInt a := by
    apply RingOfIntegers.ext
    change Algebra.trace P.F₀ P.M'' ((algebraMap (𝓞 P.F₀) (𝓞 P.M'') c : P.M'') * (a : P.M'')) =
      (c : P.F₀) * Algebra.trace P.F₀ P.M'' (a : P.M'')
    have hcoe : (algebraMap (𝓞 P.F₀) (𝓞 P.M'') c : P.M'') = algebraMap P.F₀ P.M'' (c : P.F₀) := rfl
    rw [hcoe, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  let G : Matrix (Fin r) (Fin r) (𝓞 P.F₀) := Matrix.of fun i j ↦ trInt (e i * e j)
  let Δ : 𝓞 P.F₀ := G.det
  -- Step 4: `Δ ∉ 𝔭` for every `𝔭 ∈ S_p`, because `e i ≡ e_loc 𝔭 i (mod 𝔭)`.
  have hΔ_notMem (𝔭 : S_p) : Δ ∉ 𝔭.1 := by
    let G_loc : Matrix (Fin r) (Fin r) (𝓞 P.F₀) :=
      Matrix.of fun i j ↦ trInt (e_loc 𝔭 i * e_loc 𝔭 j)
    have hGloc_det : G_loc.det = Δ_loc 𝔭 := by
      apply RingOfIntegers.ext
      rw [hΔ_loc_eq 𝔭]
      have hmap : G_loc.map (algebraMap (𝓞 P.F₀) P.F₀) =
          Matrix.of fun i j ↦ Algebra.trace P.F₀ P.M'' ((e_loc 𝔭 i : P.M'') * (e_loc 𝔭 j : P.M'')) :=
        Matrix.ext fun i j ↦ rfl
      rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hdiff_e (i : Fin r) : ∃ s : Finset S_p, ∃ (c : S_p → 𝓞 P.F₀) (x : S_p → 𝓞 P.M''),
        (∀ k ∈ s, c k ∈ 𝔭.1) ∧
        e i - e_loc 𝔭 i = ∑ k ∈ s, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (c k) * x k := by
      refine ⟨Finset.univ, fun k ↦ if k = 𝔭 then α_crt 𝔭 - 1 else α_crt k, fun k ↦ e_loc k i,
        fun k _ ↦ ?_, ?_⟩
      · dsimp only
        split_ifs with hk
        · exact hα_one 𝔭
        · exact hα_zero k 𝔭.1 (Finset.mem_erase.2 ⟨fun heq ↦ hk (Subtype.ext heq.symm), 𝔭.2⟩)
      · dsimp only [e]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 𝔭),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ 𝔭)]
        simp only [↓reduceIte, map_sub, map_one, sub_mul, one_mul]
        have hsum : ∑ x ∈ Finset.univ.erase 𝔭,
            algebraMap (𝓞 P.F₀) (𝓞 P.M'') (if x = 𝔭 then α_crt 𝔭 - 1 else α_crt x) * e_loc x i =
            ∑ x ∈ Finset.univ.erase 𝔭, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (α_crt x) * e_loc x i :=
          Finset.sum_congr rfl fun x hx ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
        rw [hsum]; ring
    have hG_mod (i j : Fin r) : G i j - G_loc i j ∈ 𝔭.1 := by
      obtain ⟨si, ci, xi, hci, hei⟩ := hdiff_e i
      obtain ⟨sj, cj, xj, hcj, hej⟩ := hdiff_e j
      have hprod : e i * e j - e_loc 𝔭 i * e_loc 𝔭 j =
          (e i - e_loc 𝔭 i) * e j + e_loc 𝔭 i * (e j - e_loc 𝔭 j) := by ring
      have htr_sum (s : Finset S_p) (c : S_p → 𝓞 P.F₀) (y : S_p → 𝓞 P.M'')
          (hc : ∀ k ∈ s, c k ∈ 𝔭.1) :
          trInt (∑ k ∈ s, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (c k) * y k) ∈ 𝔭.1 := by
        have hsum_tr : trInt (∑ k ∈ s, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (c k) * y k) =
            ∑ k ∈ s, c k * trInt (y k) := by
          apply RingOfIntegers.ext
          change Algebra.trace P.F₀ P.M''
            (algebraMap (𝓞 P.M'') P.M'' (∑ k ∈ s, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (c k) * y k)) =
            algebraMap (𝓞 P.F₀) P.F₀ (∑ k ∈ s, c k * trInt (y k))
          rw [map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact congrArg (algebraMap (𝓞 P.F₀) P.F₀) (htrInt_mul_base (c k) (y k))
        rw [hsum_tr]
        exact Submodule.sum_mem _ fun k hk ↦ Ideal.mul_mem_right _ _ (hc k hk)
      change trInt (e i * e j) - trInt (e_loc 𝔭 i * e_loc 𝔭 j) ∈ 𝔭.1
      rw [← htrInt_sub, hprod, htrInt_add, hei, hej, Finset.sum_mul, Finset.mul_sum]
      refine add_mem ?_ ?_
      · have := htr_sum si ci (fun k ↦ xi k * e j) hci
        simpa [mul_assoc] using this
      · have := htr_sum sj cj (fun k ↦ e_loc 𝔭 i * xj k) hcj
        simpa [mul_left_comm, mul_assoc] using this
    let qMap : 𝓞 P.F₀ →+* 𝓞 P.F₀ ⧸ 𝔭.1 := Ideal.Quotient.mk 𝔭.1
    have hmap_eq : G.map qMap = G_loc.map qMap :=
      Matrix.ext fun i j ↦ (Ideal.Quotient.eq).2 (hG_mod i j)
    have hdet_eq : qMap Δ = qMap (Δ_loc 𝔭) := by
      rw [← hGloc_det]
      dsimp only [Δ]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap_eq, ← RingHom.mapMatrix_apply,
        ← RingHom.map_det]
    intro hmem
    have h0 : qMap Δ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
    exact hΔ_loc_notMem 𝔭 (Ideal.Quotient.eq_zero_iff_mem.1 (hdet_eq.symm.trans h0))
  -- Step 5: Hermitian Gram matrix `H i j := trInt (e i * star (e j))`, `(det H)^2 = Δ * star Δ`.
  let H : Matrix (Fin r) (Fin r) (𝓞 P.F₀) := Matrix.of fun i j ↦ trInt (e i * star (e j))
  have hH_herm (i j : Fin r) : H j i = star (H i j) := by
    apply RingOfIntegers.ext
    apply (P.F₀).val.injective
    let φ₀ : P.F₀ →ₐ[ℚ] ℂ := (P.F₀).val
    obtain ⟨-, htr_emb⟩ := trace_eq_sum_fiberEmb (F := P.F₀) (M := P.M'') φ₀
    change φ₀ (Algebra.trace P.F₀ P.M'' ((e j : P.M'') * star (e i : P.M''))) =
      φ₀.toRingHom (star (H i j : P.F₀))
    rw [map_star_complex φ₀.toRingHom]
    change φ₀ (Algebra.trace P.F₀ P.M'' ((e j : P.M'') * star (e i : P.M''))) =
      conj (φ₀ (Algebra.trace P.F₀ P.M'' ((e i : P.M'') * star (e j : P.M''))))
    rw [htr_emb, htr_emb, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hσ1 := map_star_complex σ.1.toRingHom (e i : P.M'')
    have hσ2 := map_star_complex σ.1.toRingHom (e j : P.M'')
    change σ.1 ((e j : P.M'') * star (e i : P.M'')) =
      conj (σ.1 ((e i : P.M'') * star (e j : P.M'')))
    rw [map_mul, map_mul, map_mul]
    change σ.1 (e j : P.M'') * σ.1.toRingHom (star (e i : P.M'')) =
      conj (σ.1 (e i : P.M'')) * conj (σ.1.toRingHom (star (e j : P.M'')))
    rw [hσ1, hσ2, Complex.star_def, starRingEnd_self_apply, mul_comm]
    rfl
  -- Evaluate `H` at any `φ : P.F₀ →ₐ[ℚ] ℂ` via the extensions of `φ` to `P.M'' →ₐ[ℚ] ℂ`.
  have hH_eval (φ : P.F₀ →ₐ[ℚ] ℂ)
      (eEmb : Fin r ≃ {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ}) :
      let Eφ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e i : P.M'')
      H.map (φ.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)) = Eφ * Eφ.conjTranspose ∧
      G.map (φ.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)) = Eφ * Eφ.transpose := by
    obtain ⟨-, htr_emb⟩ := trace_eq_sum_fiberEmb (F := P.F₀) (M := P.M'') φ
    constructor <;> refine Matrix.ext fun i j ↦ ?_
    · simp only [Matrix.map_apply, RingHom.comp_apply, H, Matrix.of_apply, htrInt_coe,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      change φ (Algebra.trace P.F₀ P.M'' ((e i : P.M'') * star (e j : P.M''))) = _
      rw [htr_emb, ← eEmb.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul]
      exact congrArg ((eEmb k).1 (e i : P.M'') * ·) (map_star_complex (eEmb k).1.toRingHom (e j : P.M''))
    · simp only [Matrix.map_apply, RingHom.comp_apply, G, Matrix.of_apply, htrInt_coe,
        Matrix.mul_apply, Matrix.transpose_apply]
      change φ (Algebra.trace P.F₀ P.M'' ((e i : P.M'') * (e j : P.M''))) = _
      rw [htr_emb, ← eEmb.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ map_mul (eEmb k).1 _ _
  have hdetH_sq : H.det ^ 2 = Δ * star Δ := by
    apply RingOfIntegers.ext
    apply (P.F₀).val.injective
    let φ₀ : P.F₀ →ₐ[ℚ] ℂ := (P.F₀).val
    obtain ⟨hcard_emb, -⟩ := trace_eq_sum_fiberEmb (F := P.F₀) (M := P.M'') φ₀
    let eEmb : Fin r ≃ {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ₀} :=
      (Fintype.equivFinOfCardEq hcard_emb).symm
    obtain ⟨hH_C, hG_C⟩ := hH_eval φ₀ eEmb
    let E₀ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e i : P.M'')
    have hdH : φ₀ (H.det : P.F₀) = E₀.det * conj E₀.det := by
      have h := congrArg Matrix.det hH_C
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_conjTranspose] at h
      simpa [φ₀, E₀] using h
    have hdG : φ₀ (Δ : P.F₀) = E₀.det ^ 2 := by
      have h := congrArg Matrix.det hG_C
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_transpose,
        ← sq] at h
      simpa [φ₀, Δ, E₀] using h
    change φ₀ ((H.det ^ 2 : 𝓞 P.F₀) : P.F₀) = φ₀ ((Δ * star Δ : 𝓞 P.F₀) : P.F₀)
    push_cast
    rw [map_pow, map_mul]
    change _ = φ₀ (Δ : P.F₀) * φ₀.toRingHom (star (Δ : P.F₀))
    rw [map_star_complex φ₀.toRingHom, Complex.star_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hdH, hdG, map_pow]
    ring
  have hdetH_notMem (𝔭 : S_p) : H.det ∉ 𝔭.1 := by
    have hstar_mem : Ideal.comap (starRingAut (R := 𝓞 P.F₀)).toRingHom 𝔭.1 ∈ S_p := by
      have : 𝔭.1.IsPrime := (hSp_prime 𝔭.1 𝔭.2).1
      have : (Ideal.comap (starRingAut (R := 𝓞 P.F₀)).toRingHom 𝔭.1).IsPrime :=
        Ideal.IsPrime.comap _
      refine hSp_mem_of_prime _ ?_
      change star (p : 𝓞 P.F₀) ∈ 𝔭.1
      rw [star_natCast]
      exact (hSp_prime 𝔭.1 𝔭.2).2.2
    have hstarΔ : star Δ ∉ 𝔭.1 := hΔ_notMem ⟨_, hstar_mem⟩
    intro hmem
    have hsq_mem : Δ * star Δ ∈ 𝔭.1 := by
      rw [← hdetH_sq, sq]
      exact Ideal.mul_mem_right _ _ hmem
    rcases (hSp_prime 𝔭.1 𝔭.2).1.mem_or_mem hsq_mem with h1 | h2
    · exact hΔ_notMem 𝔭 h1
    · exact hstarΔ h2
  have hdetH_ne : H.det ≠ 0 := by
    obtain ⟨𝔭, h𝔭⟩ := hfin_factors
    intro h0
    exact hdetH_notMem ⟨𝔭, h𝔭⟩ (h0 ▸ Ideal.zero_mem _)
  -- Step 6: `D = Norm_{F₀/ℚ}(det H) > 0`, `¬ p ∣ D`, `u * det H = D`, `B₀ = u • (Hᵀ).adjugate`.
  have hφ_detH_pos (φ : P.F₀ →ₐ[ℚ] ℂ) : ∃ t : ℝ, 0 < t ∧ φ (H.det : P.F₀) = (t : ℂ) := by
    obtain ⟨hcard_emb, -⟩ := trace_eq_sum_fiberEmb (F := P.F₀) (M := P.M'') φ
    let eEmb : Fin r ≃ {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ} :=
      (Fintype.equivFinOfCardEq hcard_emb).symm
    obtain ⟨hH_C, -⟩ := hH_eval φ eEmb
    let Eφ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e i : P.M'')
    have hdH : φ (H.det : P.F₀) = (‖Eφ.det‖ ^ 2 : ℝ) := by
      have h := congrArg Matrix.det hH_C
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, Matrix.det_conjTranspose,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
      simpa [Eφ] using h
    have hE_ne : Eφ.det ≠ 0 := by
      intro h0
      have h1 : φ (H.det : P.F₀) = 0 := by rw [hdH, h0, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
      exact hdetH_ne (RingOfIntegers.coe_eq_zero_iff.1 ((map_eq_zero_iff φ φ.injective).1 h1))
    exact ⟨‖Eφ.det‖ ^ 2, sq_pos_of_pos (norm_pos_iff.2 hE_ne), hdH⟩
  let D_int : ℤ := Algebra.norm ℤ H.det
  have hD_pos_int : 0 < D_int := by
    have hnorm_C : ((D_int : ℚ) : ℂ) = ∏ φ : P.F₀ →ₐ[ℚ] ℂ, φ (H.det : P.F₀) := by
      have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ (H.det : P.F₀)
      rw [← Algebra.coe_norm_int (K := P.F₀) H.det] at h1
      simpa [D_int] using h1
    choose t ht_pos ht_eq using hφ_detH_pos
    have hprod_pos : (0 : ℝ) < ∏ φ : P.F₀ →ₐ[ℚ] ℂ, t φ :=
      Finset.prod_pos fun φ _ ↦ ht_pos φ
    have hre : (D_int : ℝ) = ∏ φ : P.F₀ →ₐ[ℚ] ℂ, t φ := by
      have hC : ((D_int : ℝ) : ℂ) = ((∏ φ : P.F₀ →ₐ[ℚ] ℂ, t φ : ℝ) : ℂ) := by
        simpa [ht_eq, Complex.ofReal_prod] using hnorm_C
      exact Complex.ofReal_injective hC
    have : (0 : ℝ) < (D_int : ℝ) := hre ▸ hprod_pos
    exact_mod_cast this
  let D : ℕ := D_int.toNat
  have hD_pos : 0 < D := by omega
  have hD_cast : (D : ℤ) = D_int := Int.toNat_of_nonneg hD_pos_int.le
  let u : 𝓞 P.F₀ := ∏ σ ∈ Finset.univ.erase (1 : Gal(P.F₀ / ℚ)),
    galRestrict ℤ ℚ P.F₀ (𝓞 P.F₀) σ H.det
  have hu_mul : u * H.det = (D : 𝓞 P.F₀) := by
    apply RingOfIntegers.ext
    have hprod : (∏ σ : Gal(P.F₀ / ℚ), σ (H.det : P.F₀)) = (D : P.F₀) := by
      have h1 := Algebra.norm_eq_prod_automorphisms ℚ (H.det : P.F₀)
      rw [← Algebra.coe_norm_int (K := P.F₀) H.det] at h1
      simpa [D_int, ← hD_cast] using h1.symm
    have hcoe : (u : P.F₀) = ∏ σ ∈ Finset.univ.erase (1 : Gal(P.F₀ / ℚ)), σ (H.det : P.F₀) := by
      simp [u, map_prod, algebraMap_galRestrict_apply]
    change (u : P.F₀) * (H.det : P.F₀) = (D : P.F₀)
    rw [hcoe, ← hprod]
    have hmul := Finset.mul_prod_erase Finset.univ
      (fun σ : Gal(P.F₀ / ℚ) ↦ σ (H.det : P.F₀)) (Finset.mem_univ (1 : Gal(P.F₀ / ℚ)))
    rw [AlgEquiv.one_apply, mul_comm] at hmul
    exact hmul
  have hp_ndvd_D : ¬ p ∣ D := by
    intro hpdvd
    obtain ⟨𝔭, h𝔭⟩ := hfin_factors
    have : 𝔭.IsPrime := (hSp_prime 𝔭 h𝔭).1
    have hD_mem : (D : 𝓞 P.F₀) ∈ 𝔭 := by
      obtain ⟨k, hk⟩ := hpdvd
      rw [hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (hSp_prime 𝔭 h𝔭).2.2
    have hprod_mem : (∏ σ : Gal(P.F₀ / ℚ), galRestrict ℤ ℚ P.F₀ (𝓞 P.F₀) σ H.det) ∈ 𝔭 := by
      have heq : (∏ σ : Gal(P.F₀ / ℚ), galRestrict ℤ ℚ P.F₀ (𝓞 P.F₀) σ H.det) = (D : 𝓞 P.F₀) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Gal(P.F₀ / ℚ))), map_one,
          AlgEquiv.one_apply, mul_comm]
        exact hu_mul
      exact heq.symm ▸ hD_mem
    obtain ⟨σ, _, hσ_mem⟩ := Ideal.IsPrime.prod_mem_iff.1 hprod_mem
    let 𝔮 : Ideal (𝓞 P.F₀) := Ideal.comap (galRestrict ℤ ℚ P.F₀ (𝓞 P.F₀) σ).toRingHom 𝔭
    have : 𝔮.IsPrime := Ideal.IsPrime.comap _
    have h𝔮_mem : 𝔮 ∈ S_p := by
      refine hSp_mem_of_prime 𝔮 ?_
      change galRestrict ℤ ℚ P.F₀ (𝓞 P.F₀) σ (p : 𝓞 P.F₀) ∈ 𝔭
      rw [map_natCast]
      exact (hSp_prime 𝔭 h𝔭).2.2
    exact hdetH_notMem ⟨𝔮, h𝔮_mem⟩ hσ_mem
  have hu_star : star u = u := by
    let φ₀ : P.F₀ →ₐ[ℚ] ℂ := (P.F₀).val
    obtain ⟨t, ht_pos, ht_eq⟩ := hφ_detH_pos φ₀
    have hdet_star : star H.det = H.det := by
      apply RingOfIntegers.ext
      apply φ₀.injective
      rw [coe_star_ringOfIntegers]
      change φ₀.toRingHom (star (H.det : P.F₀)) = φ₀ (H.det : P.F₀)
      rw [map_star_complex φ₀.toRingHom]
      change star (φ₀ (H.det : P.F₀)) = φ₀ (H.det : P.F₀)
      rw [ht_eq]
      simp
    have hmul_star : star u * H.det = (D : 𝓞 P.F₀) := by
      have h := congrArg star hu_mul
      rw [star_mul, hdet_star, star_natCast, mul_comm] at h
      exact h
    exact mul_right_cancel₀ hdetH_ne (hmul_star.trans hu_mul.symm)
  let B₀ : Matrix (Fin r) (Fin r) (𝓞 P.F₀) := u • H.transpose.adjugate
  have hB₀_herm (i j : Fin r) : B₀ j i = star (B₀ i j) := by
    have hHt_herm : H.transpose.map star = H :=
      Matrix.ext fun a b ↦ (hH_herm b a).symm
    have hadj_conj : H.transpose.adjugate.transpose = H.transpose.adjugate.map star := by
      have hmap_adj : H.transpose.adjugate.map star = (H.transpose.map star).adjugate := by
        have hfn : (star : 𝓞 P.F₀ → 𝓞 P.F₀) = ⇑(starRingAut (R := 𝓞 P.F₀)) := funext fun _ ↦ rfl
        rw [hfn]
        simpa [RingHom.mapMatrix_apply] using
          (starRingAut (R := 𝓞 P.F₀)).toRingHom.map_adjugate H.transpose
      rw [hmap_adj, hHt_herm, ← Matrix.adjugate_transpose, Matrix.transpose_transpose]
    have h1 := congrFun (congrFun hadj_conj i) j
    simp only [B₀, Matrix.smul_apply, smul_eq_mul, star_mul', hu_star]
    simpa [Matrix.transpose_apply, Matrix.map_apply] using congrArg (u * ·) h1
  -- Fundamental frame identity for `B₀`: `Eφᵀ * φ(B₀) * (Eφᵀ)ᴴ = D • I_r`, and `B₀` is tot pos-def.
  have hB₀_frame (φ : P.F₀ →ₐ[ℚ] ℂ)
      (eEmb : Fin r ≃ {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ}) :
      let Eφ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e i : P.M'')
      Eφ.transpose * B₀.map (φ.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)) *
        Eφ.transpose.conjTranspose = (D : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    let Eφ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e i : P.M'')
    obtain ⟨hH_C, -⟩ := hH_eval φ eEmb
    let fC : 𝓞 P.F₀ →+* ℂ := φ.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)
    have hHt_C : H.transpose.map fC = Eφ.transpose.conjTranspose * Eφ.transpose := by
      have ht := congrArg Matrix.transpose hH_C
      rw [← Matrix.transpose_map, Matrix.transpose_mul] at ht
      exact ht.trans (congrArg (· * Eφ.transpose) (Matrix.ext fun _ _ ↦ rfl))
    have hHB₀ : H.transpose.map fC * B₀.map fC = (D : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
      have h1 : H.transpose * B₀ = (D : 𝓞 P.F₀) • (1 : Matrix (Fin r) (Fin r) (𝓞 P.F₀)) := by
        rw [show B₀ = u • H.transpose.adjugate from rfl, Matrix.mul_smul,
          Matrix.mul_adjugate, Matrix.det_transpose, smul_smul, hu_mul]
      have h2 := congrArg (Matrix.map · fC) h1
      rw [Matrix.map_mul] at h2
      refine h2.trans (Matrix.ext fun i j ↦ ?_)
      simp [Matrix.one_apply, apply_ite fC, map_natCast]
    have hE_det_ne : Eφ.det ≠ 0 := by
      obtain ⟨t, ht_pos, ht_eq⟩ := hφ_detH_pos φ
      have h := congrArg Matrix.det hH_C
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul,
        Matrix.det_conjTranspose] at h
      intro h0
      rw [h0, zero_mul] at h
      have h1 : φ (H.det : P.F₀) = 0 := by simpa [Eφ] using h
      rw [ht_eq] at h1
      exact ht_pos.ne' (Complex.ofReal_eq_zero.1 h1)
    have hEt_ct_unit : IsUnit Eφ.transpose.conjTranspose :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by
        rw [Matrix.det_conjTranspose, Matrix.det_transpose]
        exact (isUnit_iff_ne_zero.2 hE_det_ne).map (starRingEnd ℂ))
    apply hEt_ct_unit.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc, ← hHt_C, hHB₀, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have hB₀_pos (φ : P.F₀ →ₐ[ℚ] ℂ) (x : Fin r → ℂ) (hx : x ≠ 0) :
      0 < (∑ i : Fin r, ∑ j : Fin r, conj (x i) * φ (B₀ i j : P.F₀) * x j).re := by
    obtain ⟨hcard_emb, -⟩ := trace_eq_sum_fiberEmb (F := P.F₀) (M := P.M'') φ
    let eEmb : Fin r ≃ {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ} :=
      (Fintype.equivFinOfCardEq hcard_emb).symm
    let Eφ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e i : P.M'')
    let fC : 𝓞 P.F₀ →+* ℂ := φ.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)
    have hfr : Eφ.transpose * B₀.map fC * Eφ.transpose.conjTranspose = (D : ℂ) • 1 :=
      hB₀_frame φ eEmb
    have hE_det_ne : Eφ.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hfr
      simp only [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_smul,
        Matrix.det_one, mul_one, Fintype.card_fin] at this
      exact pow_ne_zero r (Nat.cast_ne_zero.2 hD_pos.ne') this.symm
    let Einv : Matrix (Fin r) (Fin r) ℂ := Eφ.transpose⁻¹
    have hEinv_mul : Einv * Eφ.transpose = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hE_det_ne)
    have hB₀_fac : B₀.map fC = (D : ℂ) • (Einv * Einv.conjTranspose) := by
      have h1 := congrArg (fun M ↦ Einv * M * Einv.conjTranspose) hfr
      have hct : Eφ.transpose.conjTranspose * Einv.conjTranspose = 1 := by
        rw [← Matrix.conjTranspose_mul, hEinv_mul, Matrix.conjTranspose_one]
      simp only [← mul_assoc, hEinv_mul, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul] at h1
      rw [mul_assoc (B₀.map fC), hct, mul_one] at h1
      exact h1
    let y : Fin r → ℂ := Einv.conjTranspose.mulVec x
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      have h1 : Eφ.transpose.conjTranspose.mulVec y = x := by
        rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, hEinv_mul,
          Matrix.conjTranspose_one, Matrix.one_mulVec]
      rw [hy0, Matrix.mulVec_zero] at h1
      exact h1.symm
    have hsum_eq : ∑ i : Fin r, ∑ j : Fin r, conj (x i) * φ (B₀ i j : P.F₀) * x j =
        (D : ℂ) * ∑ k : Fin r, ((‖y k‖ ^ 2 : ℝ) : ℂ) := by
      have hentry (i j : Fin r) : φ (B₀ i j : P.F₀) =
          (D : ℂ) * ∑ k : Fin r, Einv i k * Einv.conjTranspose k j := by
        have := congrFun (congrFun hB₀_fac i) j
        simpa [Matrix.map_apply, fC, Matrix.mul_apply] using this
      simp_rw [hentry]
      have hswap : ∑ i : Fin r, ∑ j : Fin r, conj (x i) * ((D : ℂ) *
            ∑ k : Fin r, Einv i k * Einv.conjTranspose k j) * x j =
          (D : ℂ) * ∑ k : Fin r,
            (∑ i : Fin r, conj (x i) * Einv i k) * (∑ j : Fin r, Einv.conjTranspose k j * x j) := by
        have hL : ∑ i : Fin r, ∑ j : Fin r, conj (x i) * ((D : ℂ) *
              ∑ k : Fin r, Einv i k * Einv.conjTranspose k j) * x j =
            ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
              (D : ℂ) * conj (x i) * Einv i k * Einv.conjTranspose k j * x j := by
          calc _ = ∑ i : Fin r, ∑ j : Fin r, ∑ k : Fin r,
                (D : ℂ) * conj (x i) * Einv i k * Einv.conjTranspose k j * x j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ∑ i : Fin r, ∑ k : Fin r, ∑ j : Fin r,
                (D : ℂ) * conj (x i) * Einv i k * Einv.conjTranspose k j * x j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
        have hR : (D : ℂ) * ∑ k : Fin r,
              (∑ i : Fin r, conj (x i) * Einv i k) * (∑ j : Fin r, Einv.conjTranspose k j * x j) =
            ∑ k : Fin r, ∑ i : Fin r, ∑ j : Fin r,
              (D : ℂ) * conj (x i) * Einv i k * Einv.conjTranspose k j * x j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        exact hL.trans hR.symm
      rw [hswap]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hyk : ∑ j : Fin r, Einv.conjTranspose k j * x j = y k := rfl
      have hcyk : ∑ i : Fin r, conj (x i) * Einv i k = conj (y k) := by
        rw [← hyk, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, Matrix.conjTranspose_apply, Complex.star_def, starRingEnd_self_apply, mul_comm]
      rw [hyk, hcyk, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    refine mul_pos (Nat.cast_pos.2 hD_pos) ?_
    obtain ⟨k0, hk0⟩ : ∃ k0 : Fin r, y k0 ≠ 0 := by
      by_contra h; push Not at h; exact hy_ne (funext h)
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _)
      ⟨k0, Finset.mem_univ k0, sq_pos_of_pos (norm_pos_iff.2 hk0)⟩
  -- Step 7: `ω`-congruence giving positive rank-1 sum `S_cong` with `S_cong = B₀ + p • diag(r_i)`.
  obtain ⟨ω, hω_add, hω_mul⟩ := P.exists_omega_F₀
  -- Off-diagonal vectors `v_off (i, j) = B₀ i j • e_i + e_j` for `i < j`.
  let OffIdx : Type := {q : Fin r × Fin r // q.1 < q.2}
  let v_off : OffIdx → Fin r → 𝓞 P.F₀ := fun ⟨⟨i, j⟩, _⟩ k ↦
    (if k = i then B₀ i j else 0) + (if k = j then 1 else 0)
  let a_diag : Fin r → 𝓞 P.F₀ := fun i ↦
    B₀ i i - (∑ q : OffIdx, v_off q i * star (v_off q i))
  have ha_star (i : Fin r) : star (a_diag i) = a_diag i := by
    dsimp only [a_diag]
    rw [star_sub, ← hB₀_herm i i, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul', star_star, mul_comm]
  have hS_off (i j : Fin r) :
      (∑ q : OffIdx, v_off q i * star (v_off q j)) + (if i = j then a_diag i else 0) = B₀ i j := by
    by_cases hij : i = j
    · subst hij; simp [a_diag]
    · rw [ite_eq_right hij, add_zero]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [Finset.sum_eq_single ⟨(i, j), hlt⟩]
        · simp [v_off, hij, Ne.symm hij]
        · rintro ⟨⟨a, b⟩, hab⟩ _ hne
          have hpair : (a, b) ≠ (i, j) := fun h ↦ hne (Subtype.ext h)
          by_cases hai : i = a
          · subst hai
            have hbi : i ≠ b := hab.ne
            have hbj : j ≠ b := fun h ↦ hpair (by simp [h])
            simp [v_off, hbi, hbj, Ne.symm hij]
          · by_cases hbi : i = b
            · subst hbi
              have hia : i ≠ a := hab.ne'
              have hja : j ≠ a := fun h ↦ by subst h; exact lt_asymm hlt hab
              simp [v_off, hia, hja, Ne.symm hij]
            · simp [v_off, hai, hbi]
        · simp
      · rw [Finset.sum_eq_single ⟨(j, i), hgt⟩]
        · simp [v_off, hij, Ne.symm hij, hB₀_herm j i]
        · rintro ⟨⟨a, b⟩, hab⟩ _ hne
          have hpair : (a, b) ≠ (j, i) := fun h ↦ hne (Subtype.ext h)
          by_cases haj : i = a
          · subst haj
            have hbi : i ≠ b := hab.ne
            have hbj : j ≠ b := fun h ↦ by subst h; exact lt_asymm hgt hab
            simp [v_off, hbi, hbj, Ne.symm hij]
          · by_cases hbi : i = b
            · subst hbi
              have hia : i ≠ a := hab.ne'
              have hja : j ≠ a := fun h ↦ hpair (by simp [h])
              simp [v_off, hia, hja, Ne.symm hij]
            · simp [v_off, haj, hbi]
        · simp
  let r_diag : Fin r → 𝓞 P.F₀ := fun i ↦ a_diag i ^ 2 + 1
  have hr_star (i : Fin r) : star (r_diag i) = r_diag i := by
    simp [r_diag, star_add, star_pow, ha_star i]
  have hω_id (x : 𝓞 P.F₀) (hx : star x = x) :
      (x * ω + 1) * star (x * ω + 1) + ((p - 1 : ℕ) : 𝓞 P.F₀) * (x * star x) +
        ((p - 1 : ℕ) : 𝓞 P.F₀) * (1 * star 1) = x + (p : 𝓞 P.F₀) * (x ^ 2 + 1) := by
    have hp1 : ((p - 1 : ℕ) : 𝓞 P.F₀) + 1 = (p : 𝓞 P.F₀) := by
      exact_mod_cast Nat.sub_add_cancel hp.out.one_le
    rw [star_add, star_mul', hx, star_one]
    linear_combination x ^ 2 * hω_mul + x * hω_add + (x ^ 2 + 1) * hp1
  have hω_neg (x : 𝓞 P.F₀) (hx : star x = x) :
      ((-x) * ω + 1) * star ((-x) * ω + 1) - ((-x) * star (-x)) - 1 * star 1 = -x := by
    rw [star_add, star_mul', star_neg, hx, star_one]
    linear_combination x ^ 2 * hω_mul - x * hω_add
  -- Step 8: Express `1 ∈ P.M''` in the `F₀`-basis `e`, subtract `ε • T`, and apply integral `LDLᴴ`.
  have he_li : LinearIndependent P.F₀ (fun i : Fin r ↦ (e i : P.M'')) := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have hsum0 : ∑ j : Fin r, (if j ∈ t then c j else 0) • (e j : P.M'') = 0 := by
      simpa [Finset.sum_ite_mem, Finset.univ_inter] using hc
    have hmul0 : ∀ k : Fin r, ∑ j : Fin r,
        Algebra.trace P.F₀ P.M'' ((e k : P.M'') * (e j : P.M'')) * (if j ∈ t then c j else 0) = 0 := by
      intro k
      have h1 : (e k : P.M'') * (∑ j : Fin r, (if j ∈ t then c j else 0) • (e j : P.M'')) = 0 := by
        rw [hsum0, mul_zero]
      have h2 := congrArg (Algebra.trace P.F₀ P.M'') h1
      rw [map_zero, Finset.mul_sum, map_sum] at h2
      have h3 : ∑ j : Fin r,
            Algebra.trace P.F₀ P.M'' ((e k : P.M'') * (e j : P.M'')) * (if j ∈ t then c j else 0) =
          ∑ j : Fin r,
            Algebra.trace P.F₀ P.M'' ((e k : P.M'') * (if j ∈ t then c j else 0) • (e j : P.M'')) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      exact h3.trans h2
    have hG_det_ne : (G.map (algebraMap (𝓞 P.F₀) P.F₀)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      obtain ⟨𝔭, h𝔭⟩ := hfin_factors
      have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_notMem ⟨𝔭, h𝔭⟩ (h0 ▸ Ideal.zero_mem _)
      exact RingOfIntegers.coe_ne_zero_iff.2 hΔ_ne
    have hvec0 : (G.map (algebraMap (𝓞 P.F₀) P.F₀)).mulVec (fun j ↦ if j ∈ t then c j else 0) = 0 :=
      funext fun k ↦ hmul0 k
    have h0 : (fun j : Fin r ↦ if j ∈ t then c j else 0) = 0 := by
      have hinv := congrArg ((G.map (algebraMap (𝓞 P.F₀) P.F₀))⁻¹.mulVec) hvec0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG_det_ne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    simpa [hi] using congrFun h0 i
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  let bE : Module.Basis (Fin r) P.F₀ P.M'' :=
    basisOfLinearIndependentOfCardEqFinrank he_li (Fintype.card_fin r)
  let v₁ : Fin r → P.F₀ := bE.repr (1 : P.M'')
  have hv₁_eq : ∑ i : Fin r, algebraMap P.F₀ P.M'' (v₁ i) * (e i : P.M'') = 1 := by
    have h := bE.sum_repr (1 : P.M'')
    simpa only [Algebra.smul_def, bE, coe_basisOfLinearIndependentOfCardEqFinrank] using h
  -- Auxiliary vectors for `-R = ∑_i (u_i u_iᴴ - w_i w_iᴴ - z_i z_iᴴ)`.
  let u_vec (k : Fin r) : Fin r → 𝓞 P.F₀ := fun i ↦ if i = k then (-r_diag k) * ω + 1 else 0
  let w_vec (k : Fin r) : Fin r → 𝓞 P.F₀ := fun i ↦ if i = k then -r_diag k else 0
  let z_vec (k : Fin r) : Fin r → 𝓞 P.F₀ := fun i ↦ if i = k then 1 else 0
  let T_mat : Matrix (Fin r) (Fin r) P.F₀ := Matrix.of fun i j ↦
    v₁ i * star (v₁ j) +
      ∑ k : Fin r, ((u_vec k i : P.F₀) * star (u_vec k j : P.F₀) +
        (w_vec k i : P.F₀) * star (w_vec k j : P.F₀) +
        (z_vec k i : P.F₀) * star (z_vec k j : P.F₀))
  have hT_herm (i j : Fin r) : T_mat j i = star (T_mat i j) := by
    dsimp only [T_mat]
    simp only [Matrix.of_apply, star_add, star_sum, star_mul', star_star]
    congr 1
    · exact mul_comm _ _
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨ε, hε_pos, hQ_pos⟩ := P.exists_rat_pos_sub_totPosDef hr_pos
    (B₀.map (algebraMap (𝓞 P.F₀) P.F₀)) T_mat
    (fun i j ↦ by
      change (B₀ j i : P.F₀) = star (B₀ i j : P.F₀)
      rw [hB₀_herm i j, coe_star_ringOfIntegers])
    hT_herm hB₀_pos
  let Q_mat : Matrix (Fin r) (Fin r) P.F₀ := Matrix.of fun i j ↦
    (B₀ i j : P.F₀) - (ε : P.F₀) * T_mat i j
  have hQ_herm (i j : Fin r) : Q_mat j i = star (Q_mat i j) := by
    have hε_star : star (ε : P.F₀) = (ε : P.F₀) := by
      apply (P.F₀).val.injective
      change (P.F₀).val.toRingHom (star _) = _
      rw [map_star_complex (P.F₀).val.toRingHom]; simp
    dsimp only [Q_mat]
    rw [Matrix.of_apply, Matrix.of_apply, star_sub, star_mul', hε_star, ← hT_herm i j,
      ← coe_star_ringOfIntegers, ← hB₀_herm i j]
  obtain ⟨J, _, q_vec, y_vec, hq_pos, hQ_decomp⟩ :=
    P.exists_herm_posDef_int_decomp Q_mat hQ_herm hQ_pos
  -- Step 9: Clear denominators of `ε` and `q_vec` via `K = L`.
  let K : ℕ := ε.den * ∏ k : J, (q_vec k).den
  have hK_pos : 0 < K := Nat.mul_pos ε.pos (Finset.prod_pos fun k _ ↦ (q_vec k).pos)
  have hKε : ∃ n_ε : ℕ, 1 ≤ n_ε ∧ (n_ε : ℚ) = (K : ℚ) * ε := by
    have hnum_pos : 0 < ε.num := Rat.num_pos.2 hε_pos
    refine ⟨ε.num.toNat * ∏ k : J, (q_vec k).den,
      Nat.mul_pos (by omega) (Finset.prod_pos fun k _ ↦ (q_vec k).pos), ?_⟩
    have hK_eq : (K : ℚ) = (∏ k : J, (q_vec k).den : ℕ) * (ε.den : ℚ) := by
      dsimp only [K]
      rw [Nat.cast_mul, mul_comm]
    have hto : (ε.num.toNat : ℚ) = ε.num := by exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    rw [Nat.cast_mul, hto, hK_eq, mul_assoc, mul_comm (ε.den : ℚ) ε, Rat.mul_den_eq_num, mul_comm]
  obtain ⟨n_ε, hnε_ge, hnε_eq⟩ := hKε
  have hKq (k : J) : ∃ n_k : ℕ, (n_k : ℚ) = (K : ℚ) * q_vec k := by
    have hnum_pos : 0 < (q_vec k).num := Rat.num_pos.2 (hq_pos k)
    refine ⟨(q_vec k).num.toNat * (ε.den * ∏ j ∈ Finset.univ.erase k, (q_vec j).den), ?_⟩
    have hK_fac : (K : ℚ) = ((ε.den * ∏ j ∈ Finset.univ.erase k, (q_vec j).den : ℕ) : ℚ) *
        (q_vec k).den := by
      have : K = (ε.den * ∏ j ∈ Finset.univ.erase k, (q_vec j).den) * (q_vec k).den := by
        dsimp only [K]
        rw [mul_assoc, Finset.prod_erase_mul Finset.univ (fun j ↦ (q_vec j).den) (Finset.mem_univ k)]
      exact_mod_cast this
    have hto : ((q_vec k).num.toNat : ℚ) = (q_vec k).num := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    rw [Nat.cast_mul, hto, hK_fac, mul_assoc, mul_comm ((q_vec k).den : ℚ) (q_vec k),
      Rat.mul_den_eq_num, mul_comm]
  choose n_q hnq_eq using hKq
  -- Verify the exact matrix identity over `P.F₀` for `(1 + K * p) • B₀`.
  let c1_vec (k : Fin r) : Fin r → 𝓞 P.F₀ := fun i ↦ if i = k then a_diag k * ω + 1 else 0
  let c2_vec (k : Fin r) : Fin r → 𝓞 P.F₀ := fun i ↦ if i = k then a_diag k else 0
  let c3_vec (k : Fin r) : Fin r → 𝓞 P.F₀ := fun i ↦ if i = k then 1 else 0
  let IdxBase : Type :=
    OffIdx ⊕ Fin r ⊕ Fin r ⊕ Fin r ⊕ J ⊕ Unit ⊕ Fin r ⊕ Fin r ⊕ Fin r
  let mult : IdxBase → ℕ
    | .inl _ => 1
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => p - 1
    | .inr (.inr (.inr (.inl _))) => p - 1
    | .inr (.inr (.inr (.inr (.inl k)))) => p * n_q k
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => p * n_ε
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => p * (n_ε + 1)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))) => p * (n_ε - 1)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr _))))))) => p * (n_ε - 1)
  let vecF : IdxBase → Fin r → P.F₀
    | .inl q => fun i ↦ (v_off q i : P.F₀)
    | .inr (.inl k) => fun i ↦ (c1_vec k i : P.F₀)
    | .inr (.inr (.inl k)) => fun i ↦ (c2_vec k i : P.F₀)
    | .inr (.inr (.inr (.inl k))) => fun i ↦ (c3_vec k i : P.F₀)
    | .inr (.inr (.inr (.inr (.inl k)))) => fun i ↦ (y_vec k i : P.F₀)
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => v₁
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))) => fun i ↦ (u_vec k i : P.F₀)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) => fun i ↦ (w_vec k i : P.F₀)
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) => fun i ↦ (z_vec k i : P.F₀)
  let elemInt : IdxBase → 𝓞 P.M''
    | .inl q => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (v_off q i) * e i
    | .inr (.inl k) => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (c1_vec k i) * e i
    | .inr (.inr (.inl k)) => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (c2_vec k i) * e i
    | .inr (.inr (.inr (.inl k))) => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (c3_vec k i) * e i
    | .inr (.inr (.inr (.inr (.inl k)))) => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (y_vec k i) * e i
    | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl k)))))) => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (u_vec k i) * e i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl k))))))) => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (w_vec k i) * e i
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))) => ∑ i : Fin r, algebraMap (𝓞 P.F₀) (𝓞 P.M'') (z_vec k i) * e i
  have helem_coe (a : IdxBase) :
      (elemInt a : P.M'') = ∑ i : Fin r, algebraMap P.F₀ P.M'' (vecF a i) * (e i : P.M'') := by
    rcases a with q | k | k | k | k | ⟨⟩ | k | k | k
    all_goals try (simp [elemInt, vecF, map_sum, map_mul]; rfl)
    exact hv₁_eq.symm
  have hmat_id (i j : Fin r) :
      ∑ a : IdxBase, (mult a : P.F₀) * (vecF a i * star (vecF a j)) =
        ((1 + K * p : ℕ) : P.F₀) * (B₀ i j : P.F₀) := by
    dsimp only [IdxBase]
    simp only [Fintype.sum_sum_type, mult, vecF, Fintype.sum_unique]
    -- Collapse diagonal `Fin r` sums.
    have hdiag (f : Fin r → 𝓞 P.F₀) :
        ∑ k : Fin r, ((if i = k then f k else 0 : 𝓞 P.F₀) : P.F₀) *
            star ((if j = k then f k else 0 : 𝓞 P.F₀) : P.F₀) =
          if i = j then (f i : P.F₀) * star (f i : P.F₀) else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · simp
      · rw [ite_eq_right hij]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : i = k
        · subst hik; simp [Ne.symm hij]
        · simp [hik]
    have h1 : ∑ k : Fin r, ((1 : ℕ) : P.F₀) * ((c1_vec k i : P.F₀) * star (c1_vec k j : P.F₀)) +
        ∑ k : Fin r, ((p - 1 : ℕ) : P.F₀) * ((c2_vec k i : P.F₀) * star (c2_vec k j : P.F₀)) +
        ∑ k : Fin r, ((p - 1 : ℕ) : P.F₀) * ((c3_vec k i : P.F₀) * star (c3_vec k j : P.F₀)) =
        if i = j then (a_diag i : P.F₀) + (p : P.F₀) * (r_diag i : P.F₀) else 0 := by
      simp_rw [← Finset.mul_sum, c1_vec, c2_vec, c3_vec, hdiag]
      split_ifs with hij
      · have h := congrArg (algebraMap (𝓞 P.F₀) P.F₀) (hω_id (a_diag i) (ha_star i))
        simp only [map_add, map_mul, map_natCast, coe_star_ringOfIntegers,
          map_one, map_pow] at h
        simpa [r_diag, Nat.cast_one, one_mul] using h
      · simp
    have hS_part : (∑ q : OffIdx, ((1 : ℕ) : P.F₀) * ((v_off q i : P.F₀) * star (v_off q j : P.F₀))) +
        (if i = j then (a_diag i : P.F₀) + (p : P.F₀) * (r_diag i : P.F₀) else 0) =
        (B₀ i j : P.F₀) + (p : P.F₀) * (if i = j then (r_diag i : P.F₀) else 0) := by
      have h0 := congrArg (algebraMap (𝓞 P.F₀) P.F₀) (hS_off i j)
      simp only [map_add, map_sum, map_mul, coe_star_ringOfIntegers] at h0
      split_ifs at h0 ⊢
      · simp only [Nat.cast_one, one_mul]
        linear_combination h0
      · simp only [Nat.cast_one, one_mul, map_zero] at h0 ⊢
        linear_combination h0
    have hQ_part : ∑ k : J, ((p * n_q k : ℕ) : P.F₀) * ((y_vec k i : P.F₀) * star (y_vec k j : P.F₀)) =
        (p : P.F₀) * ((K : P.F₀) * Q_mat i j) := by
      rw [hQ_decomp i j, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hq : ((n_q k : ℚ) : P.F₀) = (K : P.F₀) * (q_vec k : P.F₀) := by
        simpa [Rat.cast_mul, Rat.cast_natCast] using congrArg (algebraMap ℚ P.F₀) (hnq_eq k)
      rw [Nat.cast_mul, ← Rat.cast_natCast (n_q k), hq]
      ring
    have hR_part :
        ((p * n_ε : ℕ) : P.F₀) * (v₁ i * star (v₁ j)) +
        ∑ k : Fin r, ((p * (n_ε + 1) : ℕ) : P.F₀) * ((u_vec k i : P.F₀) * star (u_vec k j : P.F₀)) +
        ∑ k : Fin r, ((p * (n_ε - 1) : ℕ) : P.F₀) * ((w_vec k i : P.F₀) * star (w_vec k j : P.F₀)) +
        ∑ k : Fin r, ((p * (n_ε - 1) : ℕ) : P.F₀) * ((z_vec k i : P.F₀) * star (z_vec k j : P.F₀)) =
        (p : P.F₀) * ((K : P.F₀) * ((ε : P.F₀) * T_mat i j) -
          (if i = j then (r_diag i : P.F₀) else 0)) := by
      have hε_eq : ((n_ε : ℚ) : P.F₀) = (K : P.F₀) * (ε : P.F₀) := by
        simpa [Rat.cast_mul, Rat.cast_natCast] using congrArg (algebraMap ℚ P.F₀) hnε_eq
      have hsub1 : ((n_ε - 1 : ℕ) : P.F₀) = (n_ε : P.F₀) - 1 := by
        rw [Nat.cast_sub hnε_ge, Nat.cast_one]
      have hT_simp : T_mat i j = v₁ i * star (v₁ j) +
          (∑ k : Fin r, (u_vec k i : P.F₀) * star (u_vec k j : P.F₀)) +
          (∑ k : Fin r, (w_vec k i : P.F₀) * star (w_vec k j : P.F₀)) +
          (∑ k : Fin r, (z_vec k i : P.F₀) * star (z_vec k j : P.F₀)) := by
        simp only [T_mat, Matrix.of_apply, Finset.sum_add_distrib]
        ring
      have hneg_r : (∑ k : Fin r, (u_vec k i : P.F₀) * star (u_vec k j : P.F₀)) -
          (∑ k : Fin r, (w_vec k i : P.F₀) * star (w_vec k j : P.F₀)) -
          (∑ k : Fin r, (z_vec k i : P.F₀) * star (z_vec k j : P.F₀)) =
          -(if i = j then (r_diag i : P.F₀) else 0) := by
        simp only [u_vec, w_vec, z_vec, hdiag]
        split_ifs with hij
        · have h := congrArg (algebraMap (𝓞 P.F₀) P.F₀) (hω_neg (r_diag i) (hr_star i))
          simp only [map_sub, map_add, map_mul, map_neg, map_one,
            coe_star_ringOfIntegers] at h
          simpa using h
        · simp
      simp_rw [← Finset.mul_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub1]
      rw [hT_simp, ← Rat.cast_natCast n_ε, hε_eq]
      linear_combination (p : P.F₀) * hneg_r
    have hQ_def : Q_mat i j = (B₀ i j : P.F₀) - (ε : P.F₀) * T_mat i j := rfl
    have hcombine : ((1 + K * p : ℕ) : P.F₀) * (B₀ i j : P.F₀) =
        ((B₀ i j : P.F₀) + (p : P.F₀) * (if i = j then (r_diag i : P.F₀) else 0)) +
        (p : P.F₀) * ((K : P.F₀) * Q_mat i j) +
        (p : P.F₀) * ((K : P.F₀) * ((ε : P.F₀) * T_mat i j) -
          (if i = j then (r_diag i : P.F₀) else 0)) := by
      rw [hQ_def, Nat.cast_add, Nat.cast_one, Nat.cast_mul]; ring
    rw [hcombine, ← hS_part, ← h1, ← hQ_part, ← hR_part]
    ring
  -- Expand multiplicities into a multiplicity-1 family `I = Σ a : IdxBase, Fin (mult a)`.
  let I : Type := Σ a : IdxBase, Fin (mult a)
  let w : I → 𝓞 P.M'' := fun x ↦ elemInt x.1
  let M_len : ℕ := (1 + K * p) * D
  have hM_pos : 0 < M_len := Nat.mul_pos (by omega) hD_pos
  have hp_ndvd_M : ¬ p ∣ M_len := by
    intro hdvd
    rcases hp.out.dvd_mul.1 hdvd with h1 | h2
    · have : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_left p K)).1 h1
      exact hp.out.not_dvd_one this
    · exact hp_ndvd_D h2
  have h1_mem : ∃ x : I, w x = 1 := by
    let a₁ : IdxBase := .inr (.inr (.inr (.inr (.inr (.inl ())))))
    have hm_pos : 0 < mult a₁ := Nat.mul_pos hp.out.pos hnε_ge
    exact ⟨⟨a₁, ⟨0, hm_pos⟩⟩, rfl⟩
  refine ⟨M_len, I, inferInstance, w, hp_ndvd_M, hM_pos, h1_mem, fun m' n' hres ↦ ?_⟩
  let φ : P.F₀ →ₐ[ℚ] ℂ := m'.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'')
  obtain ⟨hcard_emb, -⟩ := trace_eq_sum_fiberEmb (F := P.F₀) (M := P.M'') φ
  let eEmb : Fin r ≃ {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ} :=
    (Fintype.equivFinOfCardEq hcard_emb).symm
  let Eφ : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (eEmb k).1 (e i : P.M'')
  let mF : {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ} := ⟨m', rfl⟩
  let nF : {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ} :=
    ⟨n', hres.symm⟩
  have hmn_iff : m' = n' ↔ eEmb.symm mF = eEmb.symm nF := by
    rw [eEmb.symm.injective.eq_iff, Subtype.ext_iff]
  have hphi_elem (a : IdxBase)
      (f : {m : P.M'' →ₐ[ℚ] ℂ // m.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') = φ}) :
      f.1 (elemInt a : P.M'') = ∑ i : Fin r, φ (vecF a i) * f.1 (e i : P.M'') := by
    rw [helem_coe, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    have hcomm : f.1 (algebraMap P.F₀ P.M'' (vecF a i)) = φ (vecF a i) :=
      AlgHom.congr_fun f.2 (vecF a i)
    rw [hcomm]
  calc ∑ x : I, m' (w x) * conj (n' (w x))
      = ∑ a : IdxBase, (mult a : ℂ) * (mF.1 (elemInt a : P.M'') * conj (nF.1 (elemInt a : P.M''))) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [w, mF, nF, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i : Fin r, ∑ j : Fin r,
          mF.1 (e i : P.M'') *
            (∑ a : IdxBase, (mult a : ℂ) * (φ (vecF a i) * conj (φ (vecF a j)))) *
            conj (nF.1 (e j : P.M'')) := by
        have hL : ∑ a : IdxBase, (mult a : ℂ) *
              (mF.1 (elemInt a : P.M'') * conj (nF.1 (elemInt a : P.M''))) =
            ∑ a : IdxBase, ∑ i : Fin r, ∑ j : Fin r,
              (mult a : ℂ) * φ (vecF a i) * mF.1 (e i : P.M'') *
                conj (φ (vecF a j)) * conj (nF.1 (e j : P.M'')) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hphi_elem a mF, hphi_elem a nF, map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul]; ring
        have hR : ∑ i : Fin r, ∑ j : Fin r,
              mF.1 (e i : P.M'') *
                (∑ a : IdxBase, (mult a : ℂ) * (φ (vecF a i) * conj (φ (vecF a j)))) *
                conj (nF.1 (e j : P.M'')) =
            ∑ a : IdxBase, ∑ i : Fin r, ∑ j : Fin r,
              (mult a : ℂ) * φ (vecF a i) * mF.1 (e i : P.M'') *
                conj (φ (vecF a j)) * conj (nF.1 (e j : P.M'')) := by
          calc _ = ∑ i : Fin r, ∑ j : Fin r, ∑ a : IdxBase,
                (mult a : ℂ) * φ (vecF a i) * mF.1 (e i : P.M'') *
                  conj (φ (vecF a j)) * conj (nF.1 (e j : P.M'')) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun a _ ↦ by ring
            _ = ∑ i : Fin r, ∑ a : IdxBase, ∑ j : Fin r,
                (mult a : ℂ) * φ (vecF a i) * mF.1 (e i : P.M'') *
                  conj (φ (vecF a j)) * conj (nF.1 (e j : P.M'')) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
        exact hL.trans hR.symm
    _ = ((1 + K * p : ℕ) : ℂ) *
          (Eφ.transpose * B₀.map (φ.toRingHom.comp (algebraMap (𝓞 P.F₀) P.F₀)) *
            Eφ.transpose.conjTranspose) (eEmb.symm mF) (eEmb.symm nF) := by
        have hmid (i j : Fin r) :
            ∑ a : IdxBase, (mult a : ℂ) * (φ (vecF a i) * conj (φ (vecF a j))) =
              ((1 + K * p : ℕ) : ℂ) * φ (B₀ i j : P.F₀) := by
          have h := congrArg φ (hmat_id i j)
          have hstar (x : P.F₀) : φ (star x) = conj (φ x) := map_star_complex φ.toRingHom x
          simp only [map_sum, map_mul, map_natCast, hstar] at h
          exact h
        simp only [hmid, Matrix.mul_apply, Eφ, Matrix.conjTranspose_apply, Matrix.transpose_apply,
          Matrix.map_apply, RingHom.comp_apply, Matrix.of_apply, Equiv.apply_symm_apply,
          Complex.star_def, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change mF.1 (e i : P.M'') * (((1 + K * p : ℕ) : ℂ) * φ (B₀ i j : P.F₀)) *
            (starRingEnd ℂ) (nF.1 (e j : P.M'')) =
          ((1 + K * p : ℕ) : ℂ) * (mF.1 (e i : P.M'') * φ (B₀ i j : P.F₀) *
            (starRingEnd ℂ) (nF.1 (e j : P.M'')))
        ring
    _ = if m' = n' then (M_len : ℂ) else 0 := by
        rw [hB₀_frame φ eEmb, Matrix.smul_apply, Matrix.one_apply, hmn_iff, smul_eq_mul]
        split_ifs <;> simp [M_len]

/-- Chosen relative frame bound `M_p > 0` of `M''` over `F₀` not divisible by `p`. -/
def relFrameBoundP (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) : ℕ :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose

/-- Index type for `relFrameVecP P p`. -/
def relFrameIdxP (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) : Type :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose_spec.choose

instance instFintypeRelFrameIdxP (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) : Fintype (P.relFrameIdxP p hp_q₀) :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose_spec.choose_spec.choose

/-- Relative tight frame vectors in `𝓞 P.M''` at prime `p`. -/
def relFrameVecP (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) : P.relFrameIdxP p hp_q₀ → 𝓞 P.M'' :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose_spec.choose_spec.choose_spec.choose

lemma not_dvd_relFrameBoundP (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) : ¬ p ∣ P.relFrameBoundP p hp_q₀ :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose_spec.choose_spec.choose_spec.choose_spec.1

lemma relFrameBoundP_pos (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) : 0 < P.relFrameBoundP p hp_q₀ :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose_spec.choose_spec.choose_spec.choose_spec.2.1

lemma exists_relFrameVecP_eq_one (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) :
    ∃ i : P.relFrameIdxP p hp_q₀, P.relFrameVecP p hp_q₀ i = 1 :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1

lemma sum_relFrameVecP_mul_conj (p : ℕ) [Fact p.Prime] (hp_q₀ : ¬ p ∣ P.q₀) (m' n' : P.M'' →ₐ[ℚ] ℂ)
    (hres : m'.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'') =
      n'.comp (IsScalarTower.toAlgHom ℚ P.F₀ P.M'')) :
    ∑ i : P.relFrameIdxP p hp_q₀, m' (P.relFrameVecP p hp_q₀ i) * conj (n' (P.relFrameVecP p hp_q₀ i)) =
      if m' = n' then (P.relFrameBoundP p hp_q₀ : ℂ) else 0 :=
  (P.exists_rel_tightFrame_M''_not_dvd p hp_q₀).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    m' n' hres


end RelativeTightFrame

end New.General.Parameters

end
