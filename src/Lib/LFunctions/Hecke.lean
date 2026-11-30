module

public import Lib.LFunctions.Basic
public import Lib.LFunctions.Parity
public import Lib.TateThesis.AnalyticClassNumber.HeckeContinued
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain Filter Set
open scoped NumberField Topology BigOperators ComplexConjugate

namespace New.Tower

/-! ### Conversion between Mathlib and Tate-thesis (`GroundTheory.Global`) Hecke characters -/

/-- The principal idele subgroup of `GroundTheory.Global` equals Mathlib's `principalSubgroup`. -/
theorem diagonal_range_eq_principalSubgroup (K : Type) [Field K] [NumberField K] :
    (GroundTheory.Global.IdeleGroup.diagonal K).range =
      NumberField.IdeleGroup.principalSubgroup (𝓞 K) K := by
  ext x
  rfl

/-- Canonical topological group isomorphism between `GroundTheory.Global.IdeleClassGroup K` and
Mathlib's `NumberField.IdeleClassGroup (𝓞 K) K`. -/
def alpogeIdeleClassEquiv (K : Type) [Field K] [NumberField K] :
    GroundTheory.Global.IdeleClassGroup K ≃ₜ* NumberField.IdeleClassGroup (𝓞 K) K where
  toMulEquiv := QuotientGroup.quotientMulEquivOfEq (diagonal_range_eq_principalSubgroup K)
  continuous_toFun :=
    Topology.IsQuotientMap.continuous_iff (isQuotientMap_quotient_mk') |>.mpr
      (QuotientGroup.continuous_mk : Continuous
        (QuotientGroup.mk : NumberField.IdeleGroup (𝓞 K) K → NumberField.IdeleClassGroup (𝓞 K) K))
  continuous_invFun :=
    Topology.IsQuotientMap.continuous_iff (isQuotientMap_quotient_mk') |>.mpr
      (QuotientGroup.continuous_mk : Continuous
        (QuotientGroup.mk : GroundTheory.Global.IdeleGroup K → GroundTheory.Global.IdeleClassGroup K))

@[simp]
theorem alpogeIdeleClassEquiv_mk {K : Type} [Field K] [NumberField K]
    (x : GroundTheory.Global.IdeleGroup K) :
    alpogeIdeleClassEquiv K (GroundTheory.Global.IdeleClassGroup.mk K x) =
      QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K) x :=
  rfl

/-- Lift a finite-order Mathlib `NumberField.HeckeCharacter (𝓞 K) K` (`IdeleClassGroup →ₜ* ℂ`)
to a unitary `GroundTheory.Global.HeckeCharacter K` (`IdeleClassGroup →ₜ* Circle`). -/
def toAlpogeHecke {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    GroundTheory.Global.HeckeCharacter K where
  toFun c := ⟨χ (alpogeIdeleClassEquiv K c),
    mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_isFiniteOrder hχ (alpogeIdeleClassEquiv K c))⟩
  map_one' := Subtype.ext (by
    change χ (alpogeIdeleClassEquiv K 1) = 1
    rw [map_one, map_one])
  map_mul' x y := Subtype.ext (by
    change χ (alpogeIdeleClassEquiv K (x * y)) =
      χ (alpogeIdeleClassEquiv K x) * χ (alpogeIdeleClassEquiv K y)
    rw [map_mul, map_mul])
  continuous_toFun := (χ.continuous.comp (alpogeIdeleClassEquiv K).continuous).subtype_mk _

@[simp]
theorem coe_toAlpogeHecke_apply {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (c : GroundTheory.Global.IdeleClassGroup K) :
    ((toAlpogeHecke χ hχ c : Circle) : ℂ) = χ (alpogeIdeleClassEquiv K c) :=
  rfl

@[simp]
theorem coe_toAlpogeHecke_toIdele {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (x : GroundTheory.Global.IdeleGroup K) :
    ((toAlpogeHecke χ hχ).toIdele x : ℂ) =
      χ (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K) x) :=
  rfl

/-- Pointwise inverse (equivalently complex conjugate) of a finite-order Mathlib Hecke character. -/
def heckeCharInv {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    NumberField.HeckeCharacter (𝓞 K) K where
  toFun c := (χ c)⁻¹
  map_one' := by simp
  map_mul' x y := by rw [map_mul, mul_inv]
  continuous_toFun := Continuous.inv₀ (f := fun c ↦ χ c) χ.continuous (ne_zero_of_isFiniteOrder hχ)

@[simp]
theorem heckeCharInv_apply {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (c : IdeleClassGroup (𝓞 K) K) :
    heckeCharInv χ hχ c = (χ c)⁻¹ :=
  rfl

theorem heckeCharInv_apply_eq_conj {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (c : IdeleClassGroup (𝓞 K) K) :
    heckeCharInv χ hχ c = conj (χ c) := by
  rw [heckeCharInv_apply, Complex.inv_eq_conj (norm_eq_one_of_isFiniteOrder hχ c)]

theorem heckeCharInv_isFiniteOrder {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    HeckeCharacterIsFiniteOrder (heckeCharInv χ hχ) := by
  rcases id hχ with ⟨n, hn, hpow⟩
  exact ⟨n, hn, fun c ↦ by rw [heckeCharInv_apply, inv_pow, hpow c, inv_one]⟩

theorem toAlpogeHecke_heckeCharInv {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    toAlpogeHecke (heckeCharInv χ hχ) (heckeCharInv_isFiniteOrder χ hχ) =
      (toAlpogeHecke χ hχ)⁻¹ := by
  ext c
  rw [coe_toAlpogeHecke_apply, heckeCharInv_apply]
  change (χ (alpogeIdeleClassEquiv K c))⁻¹ = (((toAlpogeHecke χ hχ c)⁻¹ : Circle) : ℂ)
  rw [Circle.coe_inv_eq_conj, coe_toAlpogeHecke_apply,
    Complex.inv_eq_conj (norm_eq_one_of_isFiniteOrder hχ _)]

theorem toAlpogeHecke_one {K : Type} [Field K] [NumberField K]
    (h1 : HeckeCharacterIsFiniteOrder (1 : NumberField.HeckeCharacter (𝓞 K) K)) :
    toAlpogeHecke (1 : NumberField.HeckeCharacter (𝓞 K) K) h1 = 1 := by
  ext c
  simp

/-- A nontrivial finite-order Hecke character is never of the form `x ↦ |x|^(i τ)`. -/
theorem not_exists_eq_ideleModule_cpow {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) (hχ1 : χ ≠ 1) :
    ¬ ∃ τ : ℝ, ∀ x : GroundTheory.Global.IdeleGroup K,
      ((toAlpogeHecke χ hχ).toIdele x : ℂ) =
        ((GroundTheory.Global.IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := by
  rintro ⟨τ, hτ⟩
  rcases id hχ with ⟨n, hn, hpow⟩
  by_cases hτ0 : τ = 0
  · apply hχ1
    ext c
    obtain ⟨c', rfl⟩ := (alpogeIdeleClassEquiv K).surjective c
    obtain ⟨x, rfl⟩ := GroundTheory.Global.IdeleClassGroup.mk_surjective K c'
    have hx := hτ x
    simp only [hτ0, ofReal_zero, zero_mul, cpow_zero] at hx
    rw [coe_toAlpogeHecke_toIdele] at hx
    simpa [alpogeIdeleClassEquiv_mk] using hx
  · let r : {t : ℝ // 0 < t} := ⟨Real.exp (Real.pi / (n * τ)), Real.exp_pos _⟩
    obtain ⟨x, hx⟩ := GroundTheory.Global.IdeleGroup.ideleModule_surjective (K := K) r
    have hval := hτ x
    rw [hx] at hval
    have h1 : (((toAlpogeHecke χ hχ).toIdele x : Circle) : ℂ) ^ n = 1 := by
      rw [coe_toAlpogeHecke_toIdele]
      exact hpow (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 K) K) x)
    rw [hval] at h1
    have hexp : ((r : ℝ) : ℂ) ^ ((τ : ℂ) * I) =
        Complex.exp (((Real.pi / (n * τ) : ℝ) : ℂ) * ((τ : ℂ) * I)) := by
      rw [show ((r : ℝ) : ℂ) = Complex.exp ((Real.pi / (n * τ) : ℝ) : ℂ) by
        simp [r, Complex.ofReal_exp]]
      rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp]
      · rw [Complex.ofReal_im]; linarith [Real.pi_pos]
      · rw [Complex.ofReal_im]; linarith [Real.pi_pos]
    rw [hexp, ← Complex.exp_natCast_mul] at h1
    have harg : (n : ℂ) * (((Real.pi / (n * τ) : ℝ) : ℂ) * ((τ : ℂ) * I)) = (Real.pi : ℂ) * I := by
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ0
      push_cast
      field_simp [hn', hτ']
    rw [harg, Complex.exp_pi_mul_I] at h1
    norm_num at h1

/-! ### Local and global equality of Mathlib's `χ.LFunction` and Tate-thesis `LCoeff` -/

private theorem finiteEmbedding_eq_ofAdicCompletion {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    GroundTheory.Global.IdeleGroup.finiteEmbedding v x =
      NumberField.IdeleGroup.ofAdicCompletion (𝓞 K) K v x := by
  classical
  apply Units.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext w
    rfl

private theorem isUnramifiedAt_iff_not_dvd_conductor {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (v : HeightOneSpectrum (𝓞 K)) :
    χ.IsUnramifiedAt v ↔ ¬ v.asIdeal ∣ (toAlpogeHecke χ hχ).conductor := by
  rw [(toAlpogeHecke χ hχ).not_dvd_conductor_iff v, NumberField.HeckeCharacter.isUnramifiedAt_iff]
  constructor
  · intro h a ha
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change ((toAlpogeHecke χ hχ).toIdele (GroundTheory.Global.IdeleGroup.finiteEmbedding v a) : ℂ) = 1
    rw [coe_toAlpogeHecke_toIdele, finiteEmbedding_eq_ofAdicCompletion]
    let u : (v.adicCompletionIntegers K)ˣ :=
      ⟨⟨a.1, ha.1⟩, ⟨a.2, ha.2⟩, Subtype.ext a.3, Subtype.ext a.4⟩
    have hu := h u
    simpa [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, u] using hu
  · intro h u
    have ha : Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom u ∈
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units :=
      ⟨u.1.2, u.2.2⟩
    have h1 := h ha
    rw [MonoidHom.mem_ker] at h1
    have hval := congrArg (fun z : Circle ↦ (z : ℂ)) h1
    change ((toAlpogeHecke χ hχ).toIdele (GroundTheory.Global.IdeleGroup.finiteEmbedding v _) : ℂ) = 1
      at hval
    rw [coe_toAlpogeHecke_toIdele, finiteEmbedding_eq_ofAdicCompletion] at hval
    simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply,
      MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    have hu_unit : IsUnit ((u : v.adicCompletionIntegers K) : v.adicCompletion K) :=
      IsUnit.map (v.adicCompletionIntegers K).subtype u.isUnit
    rw [dite_eq_left hu_unit]
    have hu_eq : (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom u : (v.adicCompletion K)ˣ) =
        hu_unit.unit :=
      Units.ext rfl
    rw [hu_eq] at hval
    exact hval

open Classical in
theorem alpogeCoeff_asIdeal_eq {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (v : HeightOneSpectrum (𝓞 K)) :
    (toAlpogeHecke χ hχ).coeff v.asIdeal =
      if χ.IsUnramifiedAt v then χ.localValue v else 0 := by
  by_cases hu : χ.IsUnramifiedAt v
  · rw [ite_eq_left hu]
    have hndvd : ¬ v.asIdeal ∣ (toAlpogeHecke χ hχ).conductor :=
      (isUnramifiedAt_iff_not_dvd_conductor χ hχ v).mp hu
    rw [GroundTheory.Global.HeckeCharacter.coeff_asIdeal_of_not_dvd _ hndvd]
    obtain ⟨π, hπ⟩ := GroundTheory.Global.IdeleGroup.exists_uniformizer v
    rw [GroundTheory.Global.HeckeCharacter.idealCharacter_primeIdealUnit _ hndvd hπ]
    have hπu : (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).IsUniformizer
        (π : v.adicCompletion K) := by
      rw [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
        ⟨(π : v.adicCompletion K), hπ⟩]
      exact hπ
    rw [hu.localValue_eq (π : v.adicCompletion K) hπu]
    change ((toAlpogeHecke χ hχ).toIdele (GroundTheory.Global.IdeleGroup.finiteEmbedding v π) : ℂ) = _
    rw [coe_toAlpogeHecke_toIdele, finiteEmbedding_eq_ofAdicCompletion]
    simp [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom,
      NumberField.IdeleClassGroup.ofAdicCompletion]
  · rw [ite_eq_right hu]
    have hdvd : v.asIdeal ∣ (toAlpogeHecke χ hχ).conductor :=
      not_not.mp ((isUnramifiedAt_iff_not_dvd_conductor χ hχ v).not.mp hu)
    exact GroundTheory.Global.HeckeCharacter.coeff_asIdeal_of_dvd _ hdvd

private theorem natCard_residueField_eq_absNorm {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact (Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv).symm

private theorem coeff_invOfUnit_one_sub_C_mul_X (c : ℂ) (k : ℕ) :
    (PowerSeries.invOfUnit (1 - PowerSeries.C c * PowerSeries.X) 1).coeff k = c ^ k := by
  set φ : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X
  set ψ : PowerSeries ℂ := PowerSeries.invOfUnit φ 1
  have hconst : PowerSeries.constantCoeff φ = (1 : ℂˣ) := by simp [φ]
  have hmul : φ * ψ = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  induction k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  | succ k ih =>
    have hc := congrArg (PowerSeries.coeff (k + 1)) hmul
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)] at hc
    have hsub : (φ * ψ).coeff (k + 1) = ψ.coeff (k + 1) - c * ψ.coeff k := by
      rw [show φ * ψ = ψ - PowerSeries.C c * (PowerSeries.X * ψ) by simp [φ]; ring,
        map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rw [hsub, ih] at hc
    rw [sub_eq_zero.mp hc, pow_succ']

private theorem coeff_localPowerSeries_eq {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    (χ.localPowerSeries v).coeff k = ((toAlpogeHecke χ hχ).coeff v.asIdeal) ^ k := by
  classical
  rw [alpogeCoeff_asIdeal_eq χ hχ v, NumberField.HeckeCharacter.localPowerSeries,
    NumberField.HeckeCharacter.localPolynomial]
  split_ifs with hu
  · simpa [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X] using coeff_invOfUnit_one_sub_C_mul_X (χ.localValue v) k
  · have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℂ) 1 = 1 := by
      have := PowerSeries.mul_invOfUnit (1 : PowerSeries ℂ) 1 (by simp)
      simpa using this
    rw [Polynomial.coe_one, h1, PowerSeries.coeff_one]
    cases k <;> simp

private theorem one_lt_absNorm_asIdeal {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm v.asIdeal := by
  have hne0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have hne1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

private theorem northcott_residueField_card (K : Type) [Field K] [NumberField K] :
    Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  refine ⟨fun B ↦ ?_⟩
  have hfin := Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) B
  convert hfin using 1
  ext v
  simp only [Set.mem_ofPred_eq, natCard_residueField_eq_absNorm]

private theorem prod_localEulerFactor_apply {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    (∏ v ∈ S, χ.localEulerFactor v) n =
      ∑' I : {I : Ideal (𝓞 K) //
        I ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm I = n},
        (toAlpogeHecke χ hχ).coeff I.1 := by
  classical
  let χa := toAlpogeHecke χ hχ
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty]
    by_cases hn : n = 1
    · subst hn
      rw [ArithmeticFunction.one_apply, ite_eq_left rfl]
      let huniq : Unique {I : Ideal (𝓞 K) //
          I ∈ GroundTheory.Global.factoredIdeals (∅ : Finset (HeightOneSpectrum (𝓞 K))) ∧
            Ideal.absNorm I = 1} :=
        { default := ⟨⊤, by rw [GroundTheory.Global.factoredIdeals_empty]; rfl, Ideal.absNorm_top⟩
          uniq := fun ⟨I, hI, _⟩ ↦ by
            rw [GroundTheory.Global.factoredIdeals_empty, Set.mem_singleton_iff] at hI
            exact Subtype.ext hI }
      rw [tsum_fintype, Fintype.sum_unique]
      exact χa.coeff_top.symm
    · rw [ArithmeticFunction.one_apply_ne hn]
      have hemp : IsEmpty {I : Ideal (𝓞 K) //
          I ∈ GroundTheory.Global.factoredIdeals (∅ : Finset (HeightOneSpectrum (𝓞 K))) ∧
            Ideal.absNorm I = n} :=
        ⟨fun ⟨I, hI, hN⟩ ↦ by
          rw [GroundTheory.Global.factoredIdeals_empty, Set.mem_singleton_iff] at hI
          subst hI
          rw [Ideal.absNorm_top] at hN
          exact hn hN.symm⟩
      rw [tsum_empty]
  | insert v S hv ih =>
    rw [Finset.prod_insert hv, ArithmeticFunction.mul_apply]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
      have hemp : IsEmpty {I : Ideal (𝓞 K) //
          I ∈ GroundTheory.Global.factoredIdeals (insert v S) ∧ Ideal.absNorm I = 0} :=
        ⟨fun ⟨I, hI, hN⟩ ↦ hI.1 (Ideal.absNorm_eq_zero_iff.mp hN)⟩
      rw [tsum_empty]
    · have hq : 1 < Ideal.absNorm v.asIdeal := one_lt_absNorm_asIdeal v
      have hfactor (a : ℕ) : χ.localEulerFactor v a =
          if h : ∃ k : ℕ, Ideal.absNorm v.asIdeal ^ k = a then
            χa.coeff v.asIdeal ^ h.choose
          else 0 := by
        rw [NumberField.HeckeCharacter.localEulerFactor, natCard_residueField_eq_absNorm v,
          ArithmeticFunction.ofPowerSeries_apply hq]
        by_cases h : ∃ k : ℕ, Ideal.absNorm v.asIdeal ^ k = a
        · rw [dite_eq_left h]
          set k0 := h.choose
          have hk : Ideal.absNorm v.asIdeal ^ k0 = a := h.choose_spec
          rw [← hk, (Nat.pow_right_injective hq).extend_apply, coeff_localPowerSeries_eq χ hχ v]
        · rw [dite_eq_right h, Function.extend_apply' _ _ _ h, Pi.zero_apply]
      -- Each ideal I ∈ factoredIdeals (insert v S) with absNorm I = n uniquely factors as v^k * J.
      let A := {I : Ideal (𝓞 K) //
        I ∈ GroundTheory.Global.factoredIdeals (insert v S) ∧ Ideal.absNorm I = n}
      let B := Σ ab : n.divisorsAntidiagonal,
        {p : ℕ × {J : Ideal (𝓞 K) //
          J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} //
          Ideal.absNorm v.asIdeal ^ p.1 = ab.1.1}
      have hfinA : Finite A := by
        have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
          Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
        exact Finite.of_injective (fun I : A ↦ (⟨I.1, I.2.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
          fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
      let f : B → A := fun ⟨ab, ⟨⟨k, J⟩, hk⟩⟩ ↦
        ⟨v.asIdeal ^ k * J.1,
          GroundTheory.Global.pow_mul_mem_factoredIdeals_insert J.2.1 k,
          by
            rw [map_mul, map_pow, hk, J.2.2]
            exact (Nat.mem_divisorsAntidiagonal.mp ab.2).1⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨?_, ?_⟩
        · rintro ⟨ab₁, ⟨⟨k₁, J₁⟩, hk₁⟩⟩ ⟨ab₂, ⟨⟨k₂, J₂⟩, hk₂⟩⟩ h
          have hndvd : ∀ {M : Ideal (𝓞 K)},
              M ∈ GroundTheory.Global.factoredIdeals S → ¬ v.asIdeal ∣ M :=
            fun hM hd ↦ hv (hM.2 v hd)
          have heqI : v.asIdeal ^ k₁ * J₁.1 = v.asIdeal ^ k₂ * J₂.1 := congrArg Subtype.val h
          obtain ⟨hk_eq, hJ_eq⟩ := GroundTheory.Global.pow_mul_inj (hndvd J₁.2.1) (hndvd J₂.2.1) heqI
          have hab_eq : ab₁ = ab₂ := Subtype.ext <| Prod.ext
            (by rw [← hk₁, ← hk₂, hk_eq]) (by rw [← J₁.2.2, ← J₂.2.2, hJ_eq])
          subst hab_eq
          subst hk_eq
          have hJ_sub : J₁ = J₂ := Subtype.ext hJ_eq
          subst hJ_sub
          rfl
        · intro I
          obtain ⟨k, J, hJmem, hIeq⟩ := GroundTheory.Global.exists_pow_mul_of_mem_factoredIdeals_insert I.2.1
          have hab : (Ideal.absNorm v.asIdeal ^ k, Ideal.absNorm J) ∈ n.divisorsAntidiagonal := by
            rw [Nat.mem_divisorsAntidiagonal]
            refine ⟨?_, hn0⟩
            rw [← I.2.2, hIeq, map_mul, map_pow]
          exact ⟨⟨⟨(Ideal.absNorm v.asIdeal ^ k, Ideal.absNorm J), hab⟩,
            ⟨⟨k, ⟨J, hJmem, rfl⟩⟩, rfl⟩⟩, Subtype.ext hIeq.symm⟩
      let e : B ≃ A := Equiv.ofBijective f hf_bij
      let hfinFiber (ab : n.divisorsAntidiagonal) :
          Fintype {p : ℕ × {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} //
            Ideal.absNorm v.asIdeal ^ p.1 = ab.1.1} := by
        have hfinJ : Finite {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} := by
          have : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = ab.1.2} :=
            Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) ab.1.2
          exact Finite.of_injective
            (fun J : {J : Ideal (𝓞 K) // J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} ↦
              (⟨J.1, J.2.2⟩ : {J : Ideal (𝓞 K) // Ideal.absNorm J = ab.1.2}))
            fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
        have hfinP : Finite {p : ℕ × {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} //
            Ideal.absNorm v.asIdeal ^ p.1 = ab.1.1} :=
          Finite.of_injective (fun p ↦ p.1.2) fun p₁ p₂ h ↦ by
            apply Subtype.ext
            apply Prod.ext
            · exact Nat.pow_right_injective hq (p₁.2.trans p₂.2.symm)
            · exact h
        exact Fintype.ofFinite _
      rw [← e.tsum_eq, tsum_fintype]
      dsimp only [B]
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [hfactor ab.1.1, ih ab.1.2]
      by_cases hk : ∃ k : ℕ, Ideal.absNorm v.asIdeal ^ k = ab.1.1
      · rw [dite_eq_left hk]
        set k0 := hk.choose
        have hk0 : Ideal.absNorm v.asIdeal ^ k0 = ab.1.1 := hk.choose_spec
        let e' : {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} ≃
          {p : ℕ × {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} //
            Ideal.absNorm v.asIdeal ^ p.1 = ab.1.1} :=
          { toFun := fun J ↦ ⟨(k0, J), hk0⟩
            invFun := fun p ↦ p.1.2
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨k, J⟩, hkp⟩ ↦ by
              have : k = k0 := Nat.pow_right_injective hq (hkp.trans hk0.symm)
              subst this; rfl }
        have : Finite {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} := by
          have : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = ab.1.2} :=
            Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) ab.1.2
          exact Finite.of_injective
            (fun J : {J : Ideal (𝓞 K) // J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} ↦
              (⟨J.1, J.2.2⟩ : {J : Ideal (𝓞 K) // Ideal.absNorm J = ab.1.2}))
            fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
        have : Fintype {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} :=
          Fintype.ofFinite _
        rw [tsum_fintype, Finset.mul_sum]
        refine Fintype.sum_equiv e' _ _ fun J ↦ ?_
        change χa.coeff v.asIdeal ^ k0 * χa.coeff J.1 = χa.coeff (v.asIdeal ^ k0 * J.1)
        rw [χa.coeff_mul]
        congr 1
        induction k0 with
        | zero => simp [Ideal.one_eq_top]
        | succ m ihm => rw [pow_succ, pow_succ, χa.coeff_mul, ihm]
      · rw [dite_eq_right hk, zero_mul]
        have hemp : IsEmpty {p : ℕ × {J : Ideal (𝓞 K) //
            J ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm J = ab.1.2} //
            Ideal.absNorm v.asIdeal ^ p.1 = ab.1.1} :=
          ⟨fun ⟨⟨k, _⟩, hkp⟩ ↦ hk ⟨k, hkp⟩⟩
        simp

/-- **Exact coefficient identity:** for every finite-order Mathlib Hecke character `χ`, the formal
Dirichlet series `χ.LFunction` agrees termwise with `alpoge`'s `(toAlpogeHecke χ hχ).LCoeff`. -/
theorem heckeLFunction_eq_alpogeLCoeff {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) (n : ℕ) :
    χ.LFunction n = (toAlpogeHecke χ hχ).LCoeff n := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    rw [ArithmeticFunction.map_zero, GroundTheory.Global.HeckeCharacter.LCoeff]
    refine (tsum_congr fun I ↦ ?_).trans tsum_zero |>.symm
    have hbot : (I : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.2
    rw [hbot, GroundTheory.Global.HeckeCharacter.coeff_bot]
  · have : Northcott (fun v : HeightOneSpectrum (𝓞 K) ↦
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) :=
      northcott_residueField_card K
    have hev := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
      (fun v ↦ χ.localPowerSeries v)
      (fun v ↦ by
        rw [NumberField.HeckeCharacter.localPowerSeries, PowerSeries.constantCoeff_invOfUnit]
        rfl) n
    rw [Filter.eventually_atTop] at hev
    obtain ⟨S₀, hS₀⟩ := hev
    have hfinP : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ n}.Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) n
    let S : Finset (HeightOneSpectrum (𝓞 K)) := S₀ ∪ hfinP.toFinset
    have hprod := hS₀ S Finset.subset_union_left
    change (∏ v ∈ S, χ.localEulerFactor v) n = χ.LFunction n at hprod
    rw [← hprod, prod_localEulerFactor_apply χ hχ S n, GroundTheory.Global.HeckeCharacter.LCoeff]
    let e : {I : Ideal (𝓞 K) // I ∈ GroundTheory.Global.factoredIdeals S ∧ Ideal.absNorm I = n} ≃
        {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      { toFun := fun I ↦ ⟨I.1, I.2.2⟩
        invFun := fun I ↦ ⟨I.1, ⟨⟨fun hbot ↦ hn0 (by rw [← I.2, hbot, Ideal.absNorm_bot]),
          fun v hv ↦ by
            apply Finset.mem_union_right
            rw [Set.Finite.mem_toFinset]
            have hle : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm I.1 :=
              Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hv)
            rw [I.2] at hle
            exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hle⟩, I.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.tsum_eq (fun I ↦ (toAlpogeHecke χ hχ).coeff I.1)

/-! ### Canonical continuation, functional equation, and zero reflection -/

/-- Canonical holomorphic continuation of `L(s, χ)` to `ℂ \ {1}` (entire if `χ ≠ 1`), supplied by
the cherry-picked `alpoge` Tate-thesis stack. -/
def heckeLContinued {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) : ℂ → ℂ :=
  (toAlpogeHecke χ hχ).continuedLFunction

theorem heckeLContinued_differentiable {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) (hχ1 : χ ≠ 1) :
    Differentiable ℂ (heckeLContinued χ hχ) :=
  (toAlpogeHecke χ hχ).differentiable_continuedLFunction
    (not_exists_eq_ideleModule_cpow χ hχ hχ1)

theorem heckeLContinued_differentiableOn {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ) :
    DifferentiableOn ℂ (heckeLContinued χ hχ) ({1}ᶜ : Set ℂ) := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hτ : ∀ x : GroundTheory.Global.IdeleGroup K,
        ((toAlpogeHecke (1 : NumberField.HeckeCharacter (𝓞 K) K) hχ).toIdele x : ℂ) =
          ((GroundTheory.Global.IdeleGroup.ideleModule K x : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) := by
      intro x
      simp [coe_toAlpogeHecke_toIdele]
    simpa [heckeLContinued] using
      GroundTheory.Global.HeckeCharacter.differentiableOn_continuedLFunction_of_forall hτ
  · exact (heckeLContinued_differentiable χ hχ hχ1).differentiableOn

theorem heckeLContinued_hasSum {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum χ.LFunction s (heckeLContinued χ hχ s) := by
  have hfun : ⇑χ.LFunction = (toAlpogeHecke χ hχ).LCoeff :=
    funext (heckeLFunction_eq_alpogeLCoeff χ hχ)
  rw [LSeriesHasSum, hfun, heckeLContinued, (toAlpogeHecke χ hχ).continuedLFunction_eq hs,
    (toAlpogeHecke χ hχ).LFunction_eq_tsum_coeffTerm hs]
  exact (toAlpogeHecke χ hχ).hasSum_term_LCoeff hs

theorem heckeLContinued_eq_LSeries {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {s : ℂ} (hs : 1 < s.re) :
    heckeLContinued χ hχ s = LSeries χ.LFunction s :=
  (heckeLContinued_hasSum χ hχ hs).LSeries_eq.symm

/-- **I4 Export (`heckeL_hasContinuation`):** Every finite-order Hecke character `χ` has a
holomorphic continuation to `ℂ \ {1}` agreeing with `LSeries χ.LFunction` on `Re s > 1`, and
entire when `χ ≠ 1`. -/
theorem heckeL_hasContinuation {F : Type} [Field F] [NumberField F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.LFunction s (f s)) ∧
      (χ ≠ 1 → Differentiable ℂ f) :=
  ⟨heckeLContinued χ hχ, heckeLContinued_differentiableOn χ hχ,
    fun _ hs ↦ heckeLContinued_hasSum χ hχ hs,
    fun h1 ↦ heckeLContinued_differentiable χ hχ h1⟩

/-- Nonvanishing of `alpoge`'s archimedean gamma factor on `Re s > 0`. -/
theorem alpoge_gammaFactor_ne_zero {K : Type} [Field K] [NumberField K]
    (χa : GroundTheory.Global.HeckeCharacter K) {s : ℂ} (hs : 0 < s.re) :
    χa.gammaFactor s ≠ 0 :=
  χa.gammaFactor_ne_zero hs

/-- Functional equation for `heckeLContinued χ hχ` in the open strip `0 < Re s < 1`. -/
theorem heckeLContinued_functional_equation {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    ((toAlpogeHecke χ hχ).discrNormConductor : ℂ) ^ (s / 2) *
        (toAlpogeHecke χ hχ).gammaFactor s * heckeLContinued χ hχ s =
      (toAlpogeHecke χ hχ).rootNumber *
        (((toAlpogeHecke χ hχ).discrNormConductor : ℂ) ^ ((1 - s) / 2) *
          (toAlpogeHecke χ hχ)⁻¹.gammaFactor (1 - s) *
          heckeLContinued (heckeCharInv χ hχ) (heckeCharInv_isFiniteOrder χ hχ) (1 - s)) := by
  have h1s : 0 < (1 - s).re := by simp; linarith
  have hfe := (toAlpogeHecke χ hχ).continuedLFunction_functional_equation
    (alpoge_gammaFactor_ne_zero _ h0) (alpoge_gammaFactor_ne_zero _ h1s)
  simpa [heckeLContinued, toAlpogeHecke_heckeCharInv] using hfe

/-- Any holomorphic continuation of `L(s, χ)` to `ℂ \ {1}` agrees with `heckeLContinued χ hχ`
on `ℂ \ {1}`. -/
theorem heckeL_continuation_eq_heckeLContinued {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (heq : ∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.LFunction s (f s)) :
    EqOn f (heckeLContinued χ hχ) ({1}ᶜ : Set ℂ) := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hz : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hgerm : f =ᶠ[𝓝 (2 : ℂ)] heckeLContinued χ hχ := by
    have hhp : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hhp.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with s hs
    exact (heq s hs).unique (heckeLContinued_hasSum χ hχ hs)
  exact (hf.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    ((heckeLContinued_differentiableOn χ hχ).analyticOnNhd hopen) hconn hz hgerm

/-- Reflection of zeros in the open critical strip `0 < Re s < 1`:
`heckeLContinued χ hχ s = 0 ↔ heckeLContinued (heckeCharInv χ hχ) _ (1 - s) = 0`. -/
theorem heckeLContinued_zero_reflect_iff {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    heckeLContinued χ hχ s = 0 ↔
      heckeLContinued (heckeCharInv χ hχ) (heckeCharInv_isFiniteOrder χ hχ) (1 - s) = 0 := by
  have h1s : 0 < (1 - s).re := by simp; linarith
  have hfe := heckeLContinued_functional_equation χ hχ h0 h1
  have hL : ((toAlpogeHecke χ hχ).discrNormConductor : ℂ) ^ (s / 2) *
      (toAlpogeHecke χ hχ).gammaFactor s ≠ 0 :=
    mul_ne_zero ((toAlpogeHecke χ hχ).discrNormConductor_cpow_ne_zero _)
      (alpoge_gammaFactor_ne_zero _ h0)
  have hR1 : (toAlpogeHecke χ hχ).rootNumber ≠ 0 := by
    intro h0'
    have := (toAlpogeHecke χ hχ).rootNumber_mul_rootNumber_inv
    rw [h0', zero_mul] at this
    exact zero_ne_one this
  have hR2 : ((toAlpogeHecke χ hχ).discrNormConductor : ℂ) ^ ((1 - s) / 2) *
      (toAlpogeHecke χ hχ)⁻¹.gammaFactor (1 - s) ≠ 0 :=
    mul_ne_zero ((toAlpogeHecke χ hχ).discrNormConductor_cpow_ne_zero _)
      (alpoge_gammaFactor_ne_zero _ h1s)
  constructor
  · intro hs
    rw [hs, mul_zero] at hfe
    have h0' := hfe.symm
    rcases mul_eq_zero.mp h0' with h | h
    · exact absurd h hR1
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hR2
      · exact h
  · intro hs'
    rw [hs', mul_zero, mul_zero] at hfe
    rcases mul_eq_zero.mp hfe with h | h
    · exact absurd h hL
    · exact h

/-- **I4 Export (`heckeL_zero_reflect`):** Zeros of the continuation of `L(s, χ)` in the open
critical strip `0 < Re s < 1` reflect to zeros of the continuation of `L(1 - s, χ⁻¹)`. -/
theorem heckeL_zero_reflect {F : Type} [Field F] [NumberField F]
    (χ : NumberField.HeckeCharacter (𝓞 F) F) (hχ : HeckeCharacterIsFiniteOrder χ)
    {f f' : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hfeq : ∀ s : ℂ, 1 < s.re → LSeriesHasSum χ.LFunction s (f s))
    (hf' : DifferentiableOn ℂ f' ({1}ᶜ : Set ℂ))
    (hfeq' : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (heckeCharInv χ hχ).LFunction s (f' s))
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hs : f s = 0) :
    f' (1 - s) = 0 := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at h1
  have h1s1 : 1 - s ≠ 1 := fun h ↦ by
    have : s = 0 := sub_eq_self.mp h
    simp [this] at h0
  rw [heckeL_continuation_eq_heckeLContinued χ hχ hf hfeq (mem_compl_singleton_iff.mpr hs1)] at hs
  rw [heckeL_continuation_eq_heckeLContinued (heckeCharInv χ hχ) (heckeCharInv_isFiniteOrder χ hχ)
    hf' hfeq' (mem_compl_singleton_iff.mpr h1s1)]
  exact (heckeLContinued_zero_reflect_iff χ hχ h0 h1).mp hs

/-- Schwarz reflection for `heckeLContinued`: `L(s, χ⁻¹) = conj (L(conj s, χ))` on `ℂ \ {1}`. -/
theorem heckeLContinued_inv_eq_conj {K : Type} [Field K] [NumberField K]
    (χ : NumberField.HeckeCharacter (𝓞 K) K) (hχ : HeckeCharacterIsFiniteOrder χ)
    {s : ℂ} (hs : s ≠ 1) :
    heckeLContinued (heckeCharInv χ hχ) (heckeCharInv_isFiniteOrder χ hχ) s =
      conj (heckeLContinued χ hχ (conj s)) := by
  let g : ℂ → ℂ := fun z ↦ conj (heckeLContinued χ hχ (conj z))
  have hg_diff : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hcz : conj z ∈ ({1}ᶜ : Set ℂ) := by
      simp only [mem_compl_singleton_iff] at hz ⊢
      intro h
      exact hz (by simpa using congrArg conj h)
    have hd := (heckeLContinued_differentiableOn χ hχ).differentiableAt
      (isOpen_compl_singleton.mem_nhds hcz)
    have hcc := (hd.hasDerivAt.conj_conj).differentiableAt.differentiableWithinAt (s := ({1}ᶜ : Set ℂ))
    simpa [g, Function.comp_def] using hcc
  have hg_sum : ∀ z : ℂ, 1 < z.re →
      LSeriesHasSum (heckeCharInv χ hχ).LFunction z (g z) := by
    intro z hz
    have hcz : 1 < (conj z).re := by simpa using hz
    have hsum := heckeLContinued_hasSum χ hχ hcz
    have hconj : HasSum (fun n ↦ conj (LSeries.term χ.LFunction (conj z) n)) (g z) :=
      HasSum.map hsum (starRingEnd ℂ) Complex.continuous_conj
    refine hconj.congr_fun fun n ↦ ?_
    rw [LSeries.term_def, LSeries.term_def]
    split_ifs with hn
    · simp
    · have hcpow : conj ((n : ℂ) ^ conj z) = (n : ℂ) ^ z := by
        simpa [conj_natCast] using
          (Complex.cpow_conj (n : ℂ) (conj z) (by simp [Real.pi_ne_zero.symm])).symm
      rw [map_div₀, hcpow]
      congr 1
      rw [heckeLFunction_eq_alpogeLCoeff (heckeCharInv χ hχ) (heckeCharInv_isFiniteOrder χ hχ),
        heckeLFunction_eq_alpogeLCoeff χ hχ,
        GroundTheory.Global.HeckeCharacter.LCoeff, GroundTheory.Global.HeckeCharacter.LCoeff,
        toAlpogeHecke_heckeCharInv]
      have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
        Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n
      have : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Fintype.ofFinite _
      rw [tsum_fintype, tsum_fintype, map_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      -- `((χa⁻¹).coeff I) = conj (χa.coeff I)`
      by_cases hmem : I.1 ≠ ⊥ ∧ IsCoprime I.1 (toAlpogeHecke χ hχ).conductor
      · have hmem' : I.1 ≠ ⊥ ∧ IsCoprime I.1 (toAlpogeHecke χ hχ)⁻¹.conductor := by
          rwa [GroundTheory.Global.HeckeCharacter.conductor_inv]
        rw [GroundTheory.Global.HeckeCharacter.coeff_of_mem _ hmem,
          GroundTheory.Global.HeckeCharacter.coeff_of_mem _ hmem']
        rw [← Circle.coe_inv_eq_conj]
        congr 1
        -- `idealCharacter` commutes with inversion of Hecke characters
        obtain ⟨x, hx, hxeq⟩ :=
          GroundTheory.Global.IdeleGroup.exists_mem_primeToLevel
            (GroundTheory.Global.idealUnit_mem_idealsPrimeTo hmem.1 hmem.2)
        have hx' : x ∈ GroundTheory.Global.IdeleGroup.primeToLevel (toAlpogeHecke χ hχ)⁻¹.conductor := by
          rwa [GroundTheory.Global.HeckeCharacter.conductor_inv]
        rw [GroundTheory.Global.HeckeCharacter.idealCharacter_apply _ hx _ hxeq,
          GroundTheory.Global.HeckeCharacter.idealCharacter_apply _ hx' _ hxeq]
        rfl
      · have hmem' : ¬ (I.1 ≠ ⊥ ∧ IsCoprime I.1 (toAlpogeHecke χ hχ)⁻¹.conductor) := by
          rwa [GroundTheory.Global.HeckeCharacter.conductor_inv]
        rw [GroundTheory.Global.HeckeCharacter.coeff_of_not _ hmem,
          GroundTheory.Global.HeckeCharacter.coeff_of_not _ hmem', map_zero]
  exact (heckeL_continuation_eq_heckeLContinued (heckeCharInv χ hχ)
    (heckeCharInv_isFiniteOrder χ hχ) hg_diff hg_sum (mem_compl_singleton_iff.mpr hs)).symm

/-- Half-plane nonvanishing (`Re s > 1/2`, `s ≠ 1`) implies full critical-line GRH for `L(s, χ)`. -/
theorem heckeLZerosOnLine_of_nonvanishingRightOfHalf {K : Type} [Field K] [NumberField K]
    {χ : NumberField.HeckeCharacter (𝓞 K) K} (hχ : HeckeCharacterIsFiniteOrder χ)
    (h : HeckeLNonvanishingRightOfHalf χ) : HeckeLZerosOnLine χ := by
  rcases h with ⟨f, hf, hfeq, hne⟩
  have hfg := heckeL_continuation_eq_heckeLContinued χ hχ hf hfeq
  refine ⟨heckeLContinued χ hχ, heckeLContinued_differentiableOn χ hχ,
    fun _ hs ↦ heckeLContinued_hasSum χ hχ hs, fun s h0 h1 hs ↦ ?_⟩
  have hneC : ∀ z : ℂ, 1 / 2 < z.re → z ≠ 1 → heckeLContinued χ hχ z ≠ 0 := by
    intro z hz hz1
    rw [← hfg (mem_compl_singleton_iff.mpr hz1)]
    exact hne z hz hz1
  by_contra hne_half
  rcases lt_or_gt_of_ne hne_half with hlt | hgt
  · have hre : 1 / 2 < (1 - conj s).re := by simp; linarith
    have h1cs1 : 1 - conj s ≠ 1 := fun h' ↦ by
      have : conj s = 0 := sub_eq_self.mp h'
      have hs0 : s = 0 := by simpa using congrArg conj this
      simp [hs0] at h0
    have h1s1 : 1 - s ≠ 1 := fun h' ↦ by
      have hs0 : s = 0 := sub_eq_self.mp h'
      simp [hs0] at h0
    have hinv0 := (heckeLContinued_zero_reflect_iff χ hχ h0 h1).mp hs
    rw [heckeLContinued_inv_eq_conj χ hχ h1s1, map_sub, map_one, map_eq_zero] at hinv0
    exact hneC (1 - conj s) hre h1cs1 hinv0
  · exact hneC s hgt (fun h' ↦ by simp [h'] at h1) hs

end New.Tower
