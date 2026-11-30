module

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Algebraic.Integral
public import Lib.Adelic.Adeles.Basic
public import Lib.General.NumberTheory.CMFields
public import Lib.ClassField.RelativeDifferent
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

/-!
# Galois CM Closure Field Setup

For any number field `F` that is totally real or CM we construct the data feeding
`New.General.FieldData`:

* `Lib.GaloisCMClosure.galoisCM F`: a finite Galois CM subfield `M' ⊆ ℂ` (the normal closure of
  `σ(F) · ℚ(i)` for an embedding `σ : F → ℂ`) with an embedding `F →ₐ[ℚ] M'`;
* an integral primitive element `α ∈ 𝓞 M'` (`ℚ(α) = M'`), with `n₀ = elementDiscr α > 0`;
* `q₀ ≠ 0` with `18480 ∣ q₀`, every prime of `disc M'` and of `n₀` dividing `q₀`, and every finite
  abelian `A ≤ M'` contained in `ℚ(ζ_{q₀/2}) ⊆ ℂ` (Kronecker–Weber, TauCeti).

`cyc n = ℚ(exp(2πi/n))` is definitionally `New.cycloField_ℂ n`.
-/

@[expose] public section

noncomputable section

open NumberField IntermediateField

namespace Lib.GaloisCMClosure

/-! ### Cyclotomic subfields of `ℂ` -/

/-- `exp (2 π i / n)`, definitionally `New.zetaℂ n`. -/
def zetaC (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- `ℚ(exp (2 π i / n)) ⊆ ℂ`, definitionally `New.cycloField_ℂ n`. -/
def cyc (n : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zetaC n}

theorem isPrimitiveRoot_zetaC (n : ℕ) [NeZero n] : IsPrimitiveRoot (zetaC n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

instance instIsCyclotomicExtensionCyc (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (cyc n) :=
  (isPrimitiveRoot_zetaC n).intermediateField_adjoin_isCyclotomicExtension ℚ

instance instFiniteDimensionalCyc (n : ℕ) [NeZero n] : FiniteDimensional ℚ (cyc n) :=
  IsCyclotomicExtension.finite {n} ℚ (cyc n)

instance instNumberFieldCyc (n : ℕ) [NeZero n] : NumberField (cyc n) where

instance instIsCMFieldCycFour : IsCMField (cyc 4) :=
  IsCyclotomicExtension.Rat.isCMField (K := cyc 4) (S := {4}) ⟨4, Set.mem_singleton 4, by norm_num⟩

/-! ### Global complex conjugation on subfields of `ℂ` -/

/-- `L ⊆ ℂ` carries a global complex conjugation. -/
def HasConj (L : IntermediateField ℚ ℂ) : Prop :=
  ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)

private def conjSubfield (L : IntermediateField ℚ ℂ) : IntermediateField ℚ L where
  carrier := {x : L | ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)}
  mul_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨y₁ * y₂, fun φ ↦ by rw [map_mul, hy₁, hy₂, map_mul, star_mul']⟩
  one_mem' := ⟨1, fun φ ↦ by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨y₁ + y₂, fun φ ↦ by rw [map_add, hy₁, hy₂, map_add, star_add]⟩
  zero_mem' := ⟨0, fun φ ↦ by simp⟩
  inv_mem' := by
    rintro x ⟨y, hy⟩
    exact ⟨y⁻¹, fun φ ↦ by rw [map_inv₀, map_inv₀, hy, star_inv₀]⟩
  algebraMap_mem' q := ⟨algebraMap ℚ L q, fun φ ↦ by simp [map_ratCast]⟩

theorem hasConj_cyc (n : ℕ) [NeZero n] : HasConj (cyc n) := by
  let S : IntermediateField ℚ ℂ := (conjSubfield (cyc n)).map (cyc n).val
  have hmem : zetaC n ∈ cyc n := IntermediateField.subset_adjoin ℚ {zetaC n} (Set.mem_singleton _)
  have hS : cyc n ≤ S := by
    rw [cyc, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    refine ⟨⟨zetaC n, hmem⟩, ⟨⟨zetaC n, hmem⟩⁻¹, fun φ ↦ ?_⟩, rfl⟩
    have hprim : IsPrimitiveRoot (φ ⟨zetaC n, hmem⟩) n :=
      ((IsPrimitiveRoot.coe_submonoidClass_iff.1 (isPrimitiveRoot_zetaC n) :
        IsPrimitiveRoot (⟨zetaC n, hmem⟩ : cyc n) n)).map_of_injective φ.injective
    have hnorm : ‖φ ⟨zetaC n, hmem⟩‖ = 1 := hprim.norm'_eq_one (NeZero.ne n)
    rw [map_inv₀, Complex.inv_eq_conj hnorm, Complex.star_def]
  intro x
  obtain ⟨x', hx', hxx'⟩ := hS x.2
  exact Subtype.ext hxx' ▸ hx'

theorem HasConj.sup {L₁ L₂ : IntermediateField ℚ ℂ} (h₁ : HasConj L₁) (h₂ : HasConj L₂) :
    HasConj (L₁ ⊔ L₂) := by
  let S : IntermediateField ℚ ℂ := (conjSubfield (L₁ ⊔ L₂)).map (L₁ ⊔ L₂).val
  have hS₁ : L₁ ≤ S := by
    intro a ha
    obtain ⟨b, hb⟩ := h₁ ⟨a, ha⟩
    refine ⟨⟨a, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) ha⟩,
      ⟨⟨b.1, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) b.2⟩, fun φ ↦ ?_⟩, rfl⟩
    exact hb (φ.comp (IntermediateField.inclusion le_sup_left).toRingHom)
  have hS₂ : L₂ ≤ S := by
    intro a ha
    obtain ⟨b, hb⟩ := h₂ ⟨a, ha⟩
    refine ⟨⟨a, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) ha⟩,
      ⟨⟨b.1, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) b.2⟩, fun φ ↦ ?_⟩, rfl⟩
    exact hb (φ.comp (IntermediateField.inclusion le_sup_right).toRingHom)
  intro x
  obtain ⟨x', hx', hxx'⟩ := sup_le hS₁ hS₂ x.2
  exact Subtype.ext hxx' ▸ hx'

theorem HasConj.normalClosure {L : IntermediateField ℚ ℂ} (hL : HasConj L) :
    HasConj (IntermediateField.normalClosure ℚ L ℂ) := by
  set L_gal : IntermediateField ℚ ℂ := IntermediateField.normalClosure ℚ L ℂ
  let S : IntermediateField ℚ ℂ := (conjSubfield L_gal).map L_gal.val
  have hS : L_gal ≤ S := by
    dsimp only [L_gal]
    rw [normalClosure_def, iSup_le_iff]
    intro σ a ha
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, hy⟩ := hL x
    have hmem (z : L) : σ z ∈ L_gal :=
      (le_iSup (fun τ : L →ₐ[ℚ] ℂ ↦ τ.fieldRange) σ : σ.fieldRange ≤ L_gal) ⟨z, rfl⟩
    refine ⟨⟨σ x, hmem x⟩, ⟨⟨σ y, hmem y⟩, fun φ ↦ ?_⟩, rfl⟩
    exact hy (φ.comp (σ.codRestrict L_gal.toSubalgebra hmem).toRingHom)
  intro x
  obtain ⟨x', hx', hxx'⟩ := hS x.2
  exact Subtype.ext hxx' ▸ hx'

/-- The normal closure in `ℂ` of a finite-dimensional `L ⊆ ℂ` is normal over `ℚ`. -/
theorem normal_normalClosure (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] :
    Normal ℚ ↥(IntermediateField.normalClosure ℚ L ℂ) := by
  rw [Algebra.IsAlgebraic.normalClosure_eq_iSup_adjoin_of_splits (fun x ↦ IsAlgClosed.splits _)]
  exact IntermediateField.normal_iSup (h := fun x ↦
    Normal.of_isSplittingField
      (hFEp := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)))

/-! ### The Galois CM field `M'` -/

variable (F : Type) [Field F] [NumberField F]

/-- A fixed `ℚ`-embedding `F → ℂ`. -/
def embC : F →ₐ[ℚ] ℂ := (Classical.arbitrary (F →+* ℂ)).toRatAlgHom

theorem hasConj_fieldRange (h : IsTotallyReal F ∨ IsCMField F) : HasConj (embC F).fieldRange := by
  intro x
  obtain ⟨a, ha⟩ := x.2
  let e : F ≃ₐ[ℚ] (embC F).fieldRange := AlgEquiv.ofInjectiveField (embC F)
  have he : ∀ b : F, ((e b : (embC F).fieldRange) : ℂ) = embC F b := fun _ ↦ rfl
  have hx : x = e a := Subtype.ext (by rw [he]; exact ha.symm)
  rcases h with h | h
  · refine ⟨x, fun φ ↦ ?_⟩
    have hreal : ComplexEmbedding.IsReal (φ.comp e.toRingEquiv.toRingHom) :=
      IsTotallyReal.complexEmbedding_isReal _
    have := (RingHom.congr_fun hreal a)
    rw [hx]
    exact this.symm
  · refine ⟨e (star a), fun φ ↦ ?_⟩
    rw [hx]
    exact New.map_star_complex (φ.comp e.toRingEquiv.toRingHom) a

/-- The compositum `σ(F) ⊔ ℚ(i) ⊆ ℂ`. -/
def compositum (F : Type) [Field F] [NumberField F] : IntermediateField ℚ ℂ :=
  (embC F).fieldRange ⊔ cyc 4

instance instFiniteDimensionalCompositum : FiniteDimensional ℚ (compositum F) :=
  have : FiniteDimensional ℚ (embC F).fieldRange :=
    LinearMap.finiteDimensional_range (embC F).toLinearMap
  IntermediateField.finiteDimensional_sup _ _

/-- The Galois CM field `M' = normalClosure ℚ (σ(F) ⊔ ℚ(i)) ℂ`. -/
def galoisCM (F : Type) [Field F] [NumberField F] : IntermediateField ℚ ℂ :=
  IntermediateField.normalClosure ℚ (compositum F) ℂ

instance instFiniteDimensionalGaloisCM : FiniteDimensional ℚ (galoisCM F) :=
  normalClosure.is_finiteDimensional ℚ (compositum F) ℂ

instance instNumberFieldGaloisCM : NumberField (galoisCM F) where

instance instIsGaloisGaloisCM : IsGalois ℚ (galoisCM F) :=
  isGalois_iff.mpr ⟨inferInstance, normal_normalClosure (compositum F)⟩

theorem compositum_le_galoisCM : compositum F ≤ galoisCM F :=
  IntermediateField.le_normalClosure (compositum F)

theorem cyc_le_galoisCM : cyc 4 ≤ galoisCM F :=
  (le_sup_right : cyc 4 ≤ compositum F).trans (compositum_le_galoisCM F)

theorem fieldRange_le_galoisCM : (embC F).fieldRange ≤ galoisCM F :=
  (le_sup_left : (embC F).fieldRange ≤ compositum F).trans (compositum_le_galoisCM F)

theorem hasConj_galoisCM (h : IsTotallyReal F ∨ IsCMField F) : HasConj (galoisCM F) :=
  ((hasConj_fieldRange F h).sup (hasConj_cyc 4)).normalClosure

theorem isCMField_galoisCM (h : IsTotallyReal F ∨ IsCMField F) : IsCMField (galoisCM F) := by
  let _ : Algebra (cyc 4) (galoisCM F) := (IntermediateField.inclusion (cyc_le_galoisCM F)).toAlgebra
  exact New.isCMField_of_forall_exists_conj (cyc 4) (hasConj_galoisCM F h)

/-- The embedding `F →ₐ[ℚ] M'`. -/
def embGaloisCM : F →ₐ[ℚ] galoisCM F :=
  (embC F).codRestrict (galoisCM F).toSubalgebra
    (fun x ↦ fieldRange_le_galoisCM F ⟨x, rfl⟩)

/-! ### An integral primitive element -/

theorem exists_integral_primitive (M : Type) [Field M] [NumberField M] :
    ∃ α : 𝓞 M, IntermediateField.adjoin ℚ {(α : M)} = ⊤ ∧
      Algebra.adjoin ℚ {(α : M)} = ⊤ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ M
  obtain ⟨y, hy0, hyall⟩ := exists_integral_multiples ℤ ℚ (L := M) {a}
  have hy : IsIntegral ℤ (y • a) := hyall a (Finset.mem_singleton_self a)
  let b : M := y • a
  have hb_le : ℚ⟮a⟯ ≤ ℚ⟮b⟯ := by
    rw [IntermediateField.adjoin_simple_le_iff]
    have hb : b ∈ ℚ⟮b⟯ := IntermediateField.mem_adjoin_simple_self ℚ b
    have hy' : (y : M) ≠ 0 := by exact_mod_cast hy0
    have : a = (y : M)⁻¹ * b := by
      simp only [b, zsmul_eq_mul]
      field_simp
    rw [this]
    exact mul_mem (inv_mem (intCast_mem _ y)) hb
  have htop : ℚ⟮b⟯ = ⊤ := top_le_iff.mp (ha ▸ hb_le)
  refine ⟨⟨b, hy⟩, htop, ?_⟩
  have hint : IsIntegral ℚ b := Algebra.IsIntegral.isIntegral b
  change Algebra.adjoin ℚ {b} = ⊤
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop,
    IntermediateField.top_toSubalgebra]

/-! ### The modulus `q₀` -/

private def algHomRatCast {A B : Type*} [Field A] [Field B] {a₁ a₂ : Algebra ℚ A}
    {b₁ b₂ : Algebra ℚ B} (f : @AlgHom ℚ A B _ _ _ a₁ b₁) : @AlgHom ℚ A B _ _ _ a₂ b₂ := by
  cases Subsingleton.elim a₁ a₂
  cases Subsingleton.elim b₁ b₂
  exact f

open TauCeti.ClassFieldTheory in
private noncomputable def abelianLevel (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ℕ :=
  Ideal.absNorm (abelianConductor ℚ K).finitePart

open TauCeti.ClassFieldTheory in
private lemma abelianLevel_pos (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    0 < abelianLevel K :=
  Nat.pos_of_ne_zero fun h ↦ (abelianConductor ℚ K).finitePart_ne_bot
    (by simpa [abelianLevel, Ideal.absNorm_eq_zero_iff] using h)

open TauCeti.ClassFieldTheory in
/-- A common Kronecker–Weber level for all abelian subfields of a finite Galois `E / ℚ`. -/
theorem exists_common_cyclo_level (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    ∃ N : ℕ, 0 < N ∧
      ∀ (K : IntermediateField ℚ E), IsAbelianGalois ℚ K →
        ∀ M : ℕ, [NeZero M] → N ∣ M → Nonempty (K →ₐ[ℚ] CyclotomicField M ℚ) := by
  classical
  have hfin_sub : Finite (Subgroup (E ≃ₐ[ℚ] E)) :=
    Finite.of_injective (fun H : Subgroup (E ≃ₐ[ℚ] E) ↦ (H : Set (E ≃ₐ[ℚ] E)))
      SetLike.coe_injective
  have hfin_if : Finite (IntermediateField ℚ E) :=
    Finite.of_equiv (Subgroup (E ≃ₐ[ℚ] E))ᵒᵈ
      (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := E)).symm.toEquiv
  let _ : Fintype (IntermediateField ℚ E) := Fintype.ofFinite _
  have hnf : ∀ K : IntermediateField ℚ E, NumberField K := fun K ↦
    { to_charZero := inferInstance
      to_finiteDimensional := Module.Finite.of_injective K.val.toLinearMap K.val.injective }
  let levelOf : IntermediateField ℚ E → ℕ := fun K ↦
    if h : IsAbelianGalois ℚ K then
      let _ : NumberField K := hnf K
      have h1 : @IsAbelianGalois ℚ K _ _ DivisionRing.toRatAlgebra := by convert h
      @abelianLevel K _ _ h1
    else 1
  have hpos_of : ∀ K, 0 < levelOf K := fun K ↦ by
    dsimp only [levelOf]
    split_ifs with h
    · let _ : NumberField K := hnf K
      have h1 : @IsAbelianGalois ℚ K _ _ DivisionRing.toRatAlgebra := by convert h
      exact @abelianLevel_pos K _ _ h1
    · exact Nat.one_pos
  refine ⟨∏ K : IntermediateField ℚ E, levelOf K,
    Finset.prod_pos fun K _ ↦ hpos_of K, fun K hK M _ hNM ↦ ?_⟩
  have h_dvd_K : levelOf K ∣ M :=
    (Finset.dvd_prod_of_mem levelOf (Finset.mem_univ K)).trans hNM
  let _ : NumberField K := hnf K
  have h1 : @IsAbelianGalois ℚ K _ _ DivisionRing.toRatAlgebra := by convert hK
  have h_eq : levelOf K = @abelianLevel K _ _ h1 := by
    simp only [levelOf, dite_eq_left hK]
  rw [h_eq] at h_dvd_K
  obtain ⟨f⟩ := (@nonempty_algHom_cyclotomicField_iff K _ _ h1 M _).2 h_dvd_K
  exact ⟨algHomRatCast f⟩

/-- An abelian `A ⊆ ℂ` with a `ℚ`-embedding into `ℚ(ζ_M)` lies in `cyc M`. -/
theorem le_cyc_of_algHom {A : IntermediateField ℚ ℂ} [Normal ℚ A] (M : ℕ) [NeZero M]
    (f : A →ₐ[ℚ] CyclotomicField M ℚ) : A ≤ cyc M := by
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let e : CyclotomicField M ℚ ≃ₐ[ℚ] cyc M := IsCyclotomicExtension.algEquiv {M} ℚ _ _
  let g : A →ₐ[ℚ] ℂ := (cyc M).val.comp (e.toAlgHom.comp f)
  have hrange : g.fieldRange = A := AlgHom.fieldRange_of_normal g
  intro x hx
  rw [← hrange] at hx
  obtain ⟨y, rfl⟩ := hx
  exact (e (f y)).2

/-- For any number field `F` that is totally real or CM, `M' = galoisCM F` is a
finite Galois (`instIsGaloisGaloisCM`) CM (`isCMField_galoisCM`) subfield of `ℂ` with
`embGaloisCM F : F →ₐ[ℚ] M'`, and there are an integral primitive element `α ∈ 𝓞 M'` and
`q₀ ≠ 0` with `18480 ∣ q₀`, all primes of `disc M'` and of `elementDiscr α` dividing `q₀`, and
every finite abelian `A ≤ M'` contained in `cyc (q₀ / 2)` (`= New.cycloField_ℂ (q₀ / 2)`). -/
theorem exists_fieldSetup :
    ∃ (α : 𝓞 (galoisCM F)) (q₀ : ℕ),
      IntermediateField.adjoin ℚ {(α : galoisCM F)} = ⊤ ∧
      Algebra.adjoin ℚ {(α : galoisCM F)} = ⊤ ∧
      0 < Lib.RelativeDifferent.elementDiscr α ∧ q₀ ≠ 0 ∧ 18480 ∣ q₀ ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr (galoisCM F) → p ∣ q₀) ∧
      (∀ p : ℕ, p.Prime → p ∣ Lib.RelativeDifferent.elementDiscr α → p ∣ q₀) ∧
      (∀ A : IntermediateField ℚ ℂ, FiniteDimensional ℚ A → IsAbelianGalois ℚ A →
        A ≤ galoisCM F → A ≤ cyc (q₀ / 2)) := by
  classical
  obtain ⟨α, hα₁, hα₂⟩ := exists_integral_primitive (galoisCM F)
  obtain ⟨N, hN, hNlev⟩ := exists_common_cyclo_level (galoisCM F)
  set D : ℕ := (NumberField.discr (galoisCM F)).natAbs with hD
  set e : ℕ := Lib.RelativeDifferent.elementDiscr α with he
  have hdisc : 0 < D := Int.natAbs_pos.2 (NumberField.discr_ne_zero (galoisCM F))
  have hn₀ : 0 < e := Lib.RelativeDifferent.elementDiscr_pos α
  refine ⟨α, 2 * (18480 * D * e * N), hα₁, hα₂, hn₀, by positivity,
    ⟨2 * (D * e * N), by ring⟩, ?_, ?_, ?_⟩
  · intro p _ hp
    have hd : p ∣ D := by rw [hD]; exact_mod_cast Int.dvd_natAbs.2 hp
    exact hd.trans ⟨2 * 18480 * e * N, by ring⟩
  · intro p _ hp
    exact hp.trans ⟨2 * 18480 * D * N, by ring⟩
  · intro A _ hA hAM
    have hq : 2 * (18480 * D * e * N) / 2 = 18480 * D * e * N := Nat.mul_div_right _ two_pos
    have : NeZero (2 * (18480 * D * e * N) / 2) := ⟨by rw [hq]; positivity⟩
    let K : IntermediateField ℚ (galoisCM F) := IntermediateField.restrict hAM
    let eK : A ≃ₐ[ℚ] K := IntermediateField.restrictAlgEquiv hAM
    have hK : IsAbelianGalois ℚ K := IsAbelianGalois.of_algHom eK.symm.toAlgHom
    obtain ⟨f⟩ := hNlev K hK (2 * (18480 * D * e * N) / 2)
      (by rw [hq]; exact ⟨18480 * D * e, by ring⟩)
    exact le_cyc_of_algHom _ (f.comp eK.toAlgHom)

end Lib.GaloisCMClosure
