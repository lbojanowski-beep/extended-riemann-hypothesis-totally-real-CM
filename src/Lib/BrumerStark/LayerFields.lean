module

public import Lib.BrumerStark.Stickelberger
public import Lib.ClassField.Places.DecompositionCyclotomic
public import Lib.General.NumberTheory.CMFields
public import Lib.GaloisRep.Main.SelmerModules
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Roots
public import TauCeti.RingTheory.Frobenius
public import TauCeti.RingTheory.RamificationInertia.Unramified
public import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Cyclotomic CM Layers `H_b = E(μ_{ℓ^b})`, Unramifiedness, Galois Structure, and Artin Equivariance

Builds the finite cyclotomic CM layers `layerField ℓ E b = E(μ_{ℓ^b}) ⊆ New.Ω` over
`F = maximalRealSubfield E` for any CM field `E` with `[New.CMFieldWithRoot5040 E]`:

* `Lib.BrumerStark.isUnramifiedIn_of_hasPrimitiveRoot5040`: `E / E⁺` is unramified at all finite
  places (using `New.HasPrimitiveRoot5040.exists_isUnit_sub_star`).
* `Lib.BrumerStark.layerField`: the intermediate field `E(μ_{ℓ^b}) ⊆ New.Ω`, with `IsCMField`,
  `IsAbelianGalois (maximalRealSubfield E) (layerField ℓ E b)`, and unramifiedness outside `ℓ`.
* `Lib.BrumerStark.layerEpsChar`, `Lib.BrumerStark.layerCycChar`, `Lib.BrumerStark.layerRestrictE`:
  canonical decomposition `Gal(H_b / F) = ⟨c⟩ × Gal(H_b / E)` and generation of `Gal(H_b / E)` by
  the restriction of any topological generator `g₀` of `cyclotomicChar New.Ω ℓ`.
* `Lib.BrumerStark.isSmoothPrime_of_lt_prime`: sufficient prime-size criterion for `IsSmoothPrime`.
* `Lib.BrumerStark.isAdmissibleModulus_smoothingModulus` and
  `Lib.BrumerStark.rayClassArtinMap_rayClassAut`: admissibility of `smoothingModulus F H_b q` for
  everywhere-unramified abelian `L / H_b` and Galois equivariance of `rayClassArtinMap`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.RestrictedRamification
  TauCeti.NumberFieldArithmetic
open scoped NumberField

namespace Lib.BrumerStark

/-! ### Part 1: Quadratic CM helpers and `HasPrimitiveRoot5040 E → E / E⁺` unramified everywhere -/

/-- Elements of `maximalRealSubfield E` are fixed by `star` in `E`. -/
theorem star_algebraMap_maximalReal {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x : maximalRealSubfield E) : star (algebraMap (maximalRealSubfield E) E x) =
      algebraMap (maximalRealSubfield E) E x := by
  refine NumberField.canonicalEmbedding_injective E (funext fun φ ↦ ?_)
  change φ (star (algebraMap (maximalRealSubfield E) E x)) =
    φ (algebraMap (maximalRealSubfield E) E x)
  rw [New.map_star_complex]
  exact RingHom.congr_fun
    (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap _ E))) x

/-- Every `a : E` has `a + star a` and `a * star a` in `maximalRealSubfield E`. -/
theorem add_star_mem_maximalReal {E : Type} [Field E] [NumberField E] [IsCMField E] (a : E) :
    ∃ t : maximalRealSubfield E, algebraMap (maximalRealSubfield E) E t = a + star a := by
  refine ⟨⟨a + star a, fun φ ↦ ?_⟩, rfl⟩
  rw [map_add, New.map_star_complex, star_add, star_star, add_comm]

theorem mul_star_mem_maximalReal {E : Type} [Field E] [NumberField E] [IsCMField E] (a : E) :
    ∃ n : maximalRealSubfield E, algebraMap (maximalRealSubfield E) E n = a * star a := by
  refine ⟨⟨a * star a, fun φ ↦ ?_⟩, rfl⟩
  rw [map_mul, New.map_star_complex, star_mul, star_star]

/-- In any `maximalRealSubfield E`-algebra domain `A` containing `E`, any `F`-algebra hom `σ`
sends `a : E` to either `a` or `star a`. -/
theorem eq_or_eq_star_of_algHom {E A : Type} [Field E] [NumberField E] [IsCMField E]
    [CommRing A] [IsDomain A] [Algebra (maximalRealSubfield E) A] [Algebra E A]
    (hcomp : ∀ r : maximalRealSubfield E,
      algebraMap (maximalRealSubfield E) A r = algebraMap E A (algebraMap (maximalRealSubfield E) E r))
    (σ : A →ₐ[maximalRealSubfield E] A) (a : E) :
    σ (algebraMap E A a) = algebraMap E A a ∨ σ (algebraMap E A a) = algebraMap E A (star a) := by
  obtain ⟨t, ht⟩ := add_star_mem_maximalReal a
  obtain ⟨n, hn⟩ := mul_star_mem_maximalReal a
  have h1 : algebraMap (maximalRealSubfield E) A t =
      algebraMap E A a + algebraMap E A (star a) := by
    rw [hcomp t, ht, map_add]
  have h2 : algebraMap (maximalRealSubfield E) A n =
      algebraMap E A a * algebraMap E A (star a) := by
    rw [hcomp n, hn, map_mul]
  have hquad : (algebraMap E A a) ^ 2 -
      algebraMap (maximalRealSubfield E) A t * (algebraMap E A a) +
      algebraMap (maximalRealSubfield E) A n = 0 := by
    rw [h1, h2]
    ring
  have hσ := congrArg σ hquad
  rw [map_add, map_sub, map_pow, map_mul, map_zero, σ.commutes t, σ.commutes n] at hσ
  have hfac : (σ (algebraMap E A a) - algebraMap E A a) *
      (σ (algebraMap E A a) - algebraMap E A (star a)) = 0 := by
    rw [h1, h2] at hσ
    linear_combination hσ
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- `IsCMField.complexConj E ≠ 1`. -/
theorem complexConj_ne_one (E : Type) [Field E] [NumberField E] [IsCMField E] :
    IsCMField.complexConj E ≠ 1 := by
  intro h1
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E
  have hsurj : Function.Surjective
      (IsScalarTower.toAlgHom (maximalRealSubfield E) (maximalRealSubfield E) E).toLinearMap :=
    fun y ↦ ⟨⟨y, fun φ ↦ by
      have hy : star y = y := congrArg (fun f : E ≃ₐ[maximalRealSubfield E] E ↦ f y) h1
      change star (φ y) = φ y
      rw [← New.map_star_complex, hy]⟩, rfl⟩
  have hle : Module.finrank (maximalRealSubfield E) E ≤ 1 := by
    rw [← Module.finrank_self (maximalRealSubfield E)]
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  omega

/-- Every automorphism in `Gal(E / E⁺)` is either `1` or `IsCMField.complexConj E`. -/
theorem eq_one_or_complexConj {E : Type} [Field E] [NumberField E] [IsCMField E]
    (τ : E ≃ₐ[maximalRealSubfield E] E) : τ = 1 ∨ τ = IsCMField.complexConj E := by
  by_contra h
  push Not at h
  obtain ⟨h1, hc⟩ := h
  have hne1 : ∃ a : E, τ a ≠ a := by
    by_contra hall; push Not at hall; exact h1 (AlgEquiv.ext hall)
  have hnec : ∃ b : E, τ b ≠ star b := by
    by_contra hall; push Not at hall; exact hc (AlgEquiv.ext hall)
  obtain ⟨a, ha⟩ := hne1
  obtain ⟨b, hb⟩ := hnec
  have ha_star : τ a = star a :=
    (eq_or_eq_star_of_algHom (fun _ ↦ rfl) τ.toAlgHom a).resolve_left ha
  have hb_id : τ b = b :=
    (eq_or_eq_star_of_algHom (fun _ ↦ rfl) τ.toAlgHom b).resolve_right hb
  rcases eq_or_eq_star_of_algHom (fun _ ↦ rfl) τ.toAlgHom (a + b) with hab | hab
  · change τ (a + b) = a + b at hab
    rw [map_add, ha_star, hb_id] at hab
    exact ha (ha_star.trans (add_right_cancel hab))
  · change τ (a + b) = star (a + b) at hab
    rw [map_add, star_add, ha_star, hb_id] at hab
    exact hb (hb_id.trans (add_left_cancel hab))

/-- If `E` is a CM field containing a primitive `5040`-th root of unity, then `E / E⁺` is
unramified at every finite place of `E⁺`. -/
theorem isUnramifiedIn_of_hasPrimitiveRoot5040 (E : Type) [Field E] [NumberField E]
    [IsCMField E] [New.HasPrimitiveRoot5040 E]
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  let F := maximalRealSubfield E
  have h2 : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  have : IsAbelianGalois F E := Lib.Iwasawa.isAbelianGalois_of_finrank_two F E h2
  obtain ⟨y, hy_unit⟩ := New.HasPrimitiveRoot5040.exists_isUnit_sub_star (E := E)
  intro Q hQp hQl
  have hQ_ne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  have : Q.IsMaximal := hQp.isMaximal hQ_ne
  have : v.asIdeal.IsMaximal := v.isMaximal
  rw [Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_quotient v.asIdeal Q]
  refine ⟨?_, ?_⟩
  · have hinert_bot : Q.inertia (E ≃ₐ[F] E) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro σ hσ
      rcases eq_one_or_complexConj σ with rfl | rfl
      · rfl
      · exfalso
        have hmem : (IsCMField.complexConj E) • y - y ∈ Q := by
          have h := (Ideal.mem_inertia.mp hσ) y
          simpa using h
        have hstar : (IsCMField.complexConj E) • y = star y := by
          apply NumberField.RingOfIntegers.coe_injective
          change (IsCMField.complexConj E) (y : E) = star (y : E)
          rfl
        rw [hstar] at hmem
        have hsub : y - star y ∈ Q := by simpa using Q.neg_mem hmem
        exact ‹Q.IsMaximal›.ne_top (Ideal.eq_top_of_isUnit_mem Q hsub hy_unit)
    have hcard : Nat.card (Q.inertia (E ≃ₐ[F] E)) = 1 := by
      rw [hinert_bot]
      exact Nat.card_unique
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q (E ≃ₐ[F] E),
        ← Ideal.card_inertia_eq_ramificationIdxIn (G := E ≃ₐ[F] E) v.asIdeal Q, hcard]
  · have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    infer_instance

/-! ### Part 2: Cyclotomic CM layers `layerField ℓ E b = E(μ_{ℓ^b}) ⊆ New.Ω` -/

/-- The `b`-th cyclotomic CM layer `H_b = E(μ_{ℓ^b}) ⊆ New.Ω`. -/
def layerField (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [New.EmbeddedNumberField E]
    (b : ℕ) : IntermediateField E New.Ω :=
  IntermediateField.adjoin E {ζ : New.Ω | ζ ^ (ℓ ^ b) = 1}

section LayerProps

variable (ℓ : ℕ) [Fact ℓ.Prime] {E : Type} [Field E] [New.EmbeddedNumberField E]
  [IsCMField E] (b : ℕ)

omit [IsCMField E] in
private lemma exists_primRoot_layerField :
    ∃ ζ₀ : New.Ω, IsPrimitiveRoot ζ₀ (ℓ ^ b) ∧
      layerField ℓ E b = IntermediateField.adjoin E ({ζ₀} : Set New.Ω) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot New.Ω (ℓ ^ b)
  refine ⟨ζ₀, hζ₀, le_antisymm ?_ ?_⟩
  · rw [layerField, IntermediateField.adjoin_le_iff]
    intro ζ hζ
    obtain ⟨i, -, rfl⟩ := hζ₀.eq_pow_of_pow_eq_one hζ
    exact pow_mem (IntermediateField.subset_adjoin E _ rfl) i
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one

instance instFiniteDimensionalLayerFieldOverE : FiniteDimensional E (layerField ℓ E b) := by
  obtain ⟨ζ₀, _, heq⟩ := exists_primRoot_layerField ℓ (E := E) b
  rw [heq]
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ₀)

instance instFiniteDimensionalLayerFieldOverRat : FiniteDimensional ℚ (layerField ℓ E b) :=
  Module.Finite.trans E (layerField ℓ E b)

instance instNumberFieldLayerField : NumberField (layerField ℓ E b) :=
  NumberField.of_module_finite E (layerField ℓ E b)

/-- The canonical algebra structure of `maximalRealSubfield E` on `layerField ℓ E b`. -/
@[instance_reducible]
def layerBaseAlgebra : Algebra (maximalRealSubfield E) (layerField ℓ E b) where
  algebraMap := (algebraMap E (layerField ℓ E b)).comp (algebraMap (maximalRealSubfield E) E)
  smul r x := (r : E) • x
  commutes' _ _ := mul_comm _ _
  smul_def' r x := Algebra.smul_def (r : E) x

attribute [local instance] layerBaseAlgebra

instance instIsScalarTowerRealELayer :
    IsScalarTower (maximalRealSubfield E) E (layerField ℓ E b) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance instIsScalarTowerRealLayerOmega :
    IsScalarTower (maximalRealSubfield E) (layerField ℓ E b) New.Ω :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance instIsScalarTowerRatRealLayer :
    IsScalarTower ℚ (maximalRealSubfield E) (layerField ℓ E b) :=
  IsScalarTower.of_algebraMap_eq fun q ↦
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (layerField ℓ E b))
      ((algebraMap (maximalRealSubfield E) (layerField ℓ E b)).comp
        (algebraMap ℚ (maximalRealSubfield E)))) q

instance instFiniteDimensionalLayerFieldOverReal :
    FiniteDimensional (maximalRealSubfield E) (layerField ℓ E b) :=
  Module.Finite.trans E (layerField ℓ E b)

/-- Every `maximalRealSubfield E`-automorphism of `New.Ω` preserves `layerField ℓ E b`. -/
theorem map_layerField_mem (σ : New.Ω ≃ₐ[maximalRealSubfield E] New.Ω) {x : New.Ω}
    (hx : x ∈ layerField ℓ E b) : σ x ∈ layerField ℓ E b := by
  have hσE : ∀ a : E, σ (algebraMap E New.Ω a) ∈ layerField ℓ E b := fun a ↦ by
    rcases eq_or_eq_star_of_algHom (fun _ ↦ rfl) σ.toAlgHom a with h | h
    · change σ.toAlgHom (algebraMap E New.Ω a) ∈ layerField ℓ E b
      rw [h]; exact (layerField ℓ E b).algebraMap_mem a
    · change σ.toAlgHom (algebraMap E New.Ω a) ∈ layerField ℓ E b
      rw [h]; exact (layerField ℓ E b).algebraMap_mem (star a)
  let S : IntermediateField E New.Ω :=
    { carrier := {z : New.Ω | σ z ∈ layerField ℓ E b}
      mul_mem' := fun {u v} hu hv ↦ by
        change σ (u * v) ∈ layerField ℓ E b; rw [map_mul]; exact mul_mem hu hv
      one_mem' := by change σ 1 ∈ layerField ℓ E b; rw [map_one]; exact one_mem _
      add_mem' := fun {u v} hu hv ↦ by
        change σ (u + v) ∈ layerField ℓ E b; rw [map_add]; exact add_mem hu hv
      zero_mem' := by change σ 0 ∈ layerField ℓ E b; rw [map_zero]; exact zero_mem _
      inv_mem' := fun {u} hu ↦ by
        change σ u⁻¹ ∈ layerField ℓ E b; rw [map_inv₀]; exact inv_mem hu
      algebraMap_mem' := hσE }
  have hle : layerField ℓ E b ≤ S := by
    rw [layerField, IntermediateField.adjoin_le_iff]
    intro ζ hζ
    show σ ζ ∈ layerField ℓ E b
    exact IntermediateField.subset_adjoin E _ (by
      show (σ ζ) ^ (ℓ ^ b) = 1
      rw [← map_pow, hζ, map_one])
  exact hle hx

/-- `New.cmConj` restricts to a `maximalRealSubfield E`-automorphism of `New.Ω`. -/
def cmConjOverReal : New.Ω ≃ₐ[maximalRealSubfield E] New.Ω where
  toRingEquiv := New.cmConj.toRingEquiv
  commutes' x := by
    change New.cmConj (algebraMap E New.Ω (algebraMap (maximalRealSubfield E) E x)) =
      algebraMap E New.Ω (algebraMap (maximalRealSubfield E) E x)
    rw [New.cmConj_algebraMap, star_algebraMap_maximalReal]

/-- `layerField ℓ E b` is a CM field. -/
instance isCMField_layerField : IsCMField (layerField ℓ E b) := by
  refine New.isCMField_of_forall_exists_conj E fun x ↦ ?_
  refine ⟨⟨New.cmConj (x : New.Ω), map_layerField_mem ℓ b (cmConjOverReal (E := E)) x.2⟩, fun φ ↦ ?_⟩
  obtain ⟨ζ₀, hζ₀, heq⟩ := exists_primRoot_layerField ℓ (E := E) b
  let ζH : layerField ℓ E b := ⟨ζ₀, IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one⟩
  have hcm_ζ : New.cmConj ζ₀ = ζ₀⁻¹ := by
    obtain ⟨j₀, hj₀⟩ := New.isComplexConj_cmConj
    apply j₀.injective
    have hj := hj₀ ζ₀
    change j₀ (New.cmConj ζ₀) = star (j₀ ζ₀) at hj
    rw [hj, map_inv₀]
    have hprim : IsPrimitiveRoot (j₀ ζ₀) (ℓ ^ b) := hζ₀.map_of_injective j₀.injective
    have hnorm : ‖j₀ ζ₀‖ = 1 :=
      hprim.norm'_eq_one (pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero)
    exact (Complex.inv_eq_conj hnorm).symm
  let T : IntermediateField E (layerField ℓ E b) :=
    { carrier := {z : layerField ℓ E b |
        φ ⟨New.cmConj (z : New.Ω), map_layerField_mem ℓ b (cmConjOverReal (E := E)) z.2⟩ = star (φ z)}
      mul_mem' := fun {a b'} ha hb' ↦ by
        have h1 : (⟨New.cmConj ((a * b' : layerField ℓ E b) : New.Ω),
              map_layerField_mem ℓ b (cmConjOverReal (E := E)) (a * b').2⟩ : layerField ℓ E b) =
            ⟨New.cmConj (a : New.Ω), map_layerField_mem ℓ b (cmConjOverReal (E := E)) a.2⟩ *
            ⟨New.cmConj (b' : New.Ω), map_layerField_mem ℓ b (cmConjOverReal (E := E)) b'.2⟩ :=
          Subtype.ext (map_mul New.cmConj (a : New.Ω) (b' : New.Ω))
        show φ _ = star (φ (a * b'))
        rw [h1, map_mul, map_mul, ha, hb', star_mul, mul_comm]
      one_mem' := by
        have h1 : (⟨New.cmConj ((1 : layerField ℓ E b) : New.Ω),
              map_layerField_mem ℓ b (cmConjOverReal (E := E)) (1 : layerField ℓ E b).2⟩ :
              layerField ℓ E b) = 1 :=
          Subtype.ext (map_one New.cmConj)
        show φ _ = star (φ 1)
        rw [h1, map_one, star_one]
      add_mem' := fun {a b'} ha hb' ↦ by
        have h1 : (⟨New.cmConj ((a + b' : layerField ℓ E b) : New.Ω),
              map_layerField_mem ℓ b (cmConjOverReal (E := E)) (a + b').2⟩ : layerField ℓ E b) =
            ⟨New.cmConj (a : New.Ω), map_layerField_mem ℓ b (cmConjOverReal (E := E)) a.2⟩ +
            ⟨New.cmConj (b' : New.Ω), map_layerField_mem ℓ b (cmConjOverReal (E := E)) b'.2⟩ :=
          Subtype.ext (map_add New.cmConj (a : New.Ω) (b' : New.Ω))
        show φ _ = star (φ (a + b'))
        rw [h1, map_add, map_add, ha, hb', star_add]
      zero_mem' := by
        have h1 : (⟨New.cmConj ((0 : layerField ℓ E b) : New.Ω),
              map_layerField_mem ℓ b (cmConjOverReal (E := E)) (0 : layerField ℓ E b).2⟩ :
              layerField ℓ E b) = 0 :=
          Subtype.ext (map_zero New.cmConj)
        show φ _ = star (φ 0)
        rw [h1, map_zero, star_zero]
      inv_mem' := fun {a} ha ↦ by
        have h1 : (⟨New.cmConj ((a⁻¹ : layerField ℓ E b) : New.Ω),
              map_layerField_mem ℓ b (cmConjOverReal (E := E)) a⁻¹.2⟩ : layerField ℓ E b) =
            (⟨New.cmConj (a : New.Ω),
              map_layerField_mem ℓ b (cmConjOverReal (E := E)) a.2⟩ : layerField ℓ E b)⁻¹ :=
          Subtype.ext (map_inv₀ New.cmConj (a : New.Ω))
        show φ _ = star (φ a⁻¹)
        rw [h1, map_inv₀, map_inv₀, ha, star_inv₀]
      algebraMap_mem' := fun a ↦ by
        have h1 : (⟨New.cmConj ((algebraMap E (layerField ℓ E b) a : layerField ℓ E b) : New.Ω),
              map_layerField_mem ℓ b (cmConjOverReal (E := E))
                (algebraMap E (layerField ℓ E b) a).2⟩ : layerField ℓ E b) =
            algebraMap E (layerField ℓ E b) (star a) :=
          Subtype.ext (New.cmConj_algebraMap a)
        show φ _ = star (φ (algebraMap E (layerField ℓ E b) a))
        rw [h1]
        exact New.map_star_complex (φ.comp (algebraMap E (layerField ℓ E b))) a }
  have hζ_mem : ζH ∈ T := by
    have h1 : (⟨New.cmConj (ζH : New.Ω), map_layerField_mem ℓ b (cmConjOverReal (E := E)) ζH.2⟩ :
        layerField ℓ E b) = ζH⁻¹ := Subtype.ext hcm_ζ
    show φ _ = star (φ ζH)
    rw [h1, map_inv₀]
    have hprim : IsPrimitiveRoot (φ ζH) (ℓ ^ b) := by
      have hζH : IsPrimitiveRoot ζH (ℓ ^ b) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₀
      exact hζH.map_of_injective φ.injective
    exact Complex.inv_eq_conj (hprim.norm'_eq_one (pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero))
  have hx_alg : (x : New.Ω) ∈ IntermediateField.adjoin E ({ζ₀} : Set New.Ω) := heq ▸ x.2
  have hmap : IntermediateField.adjoin E ({ζ₀} : Set New.Ω) ≤ T.map (layerField ℓ E b).val := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨ζH, hζ_mem, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hmap hx_alg
  exact Subtype.ext hyx ▸ hy

/-- `layerField ℓ E b / maximalRealSubfield E` is Galois. -/
instance isGalois_layerField_over_real : IsGalois (maximalRealSubfield E) (layerField ℓ E b) := by
  let F := maximalRealSubfield E
  let H_F : IntermediateField F New.Ω :=
    { carrier := (layerField ℓ E b : Set New.Ω)
      mul_mem' := (layerField ℓ E b).mul_mem'
      one_mem' := (layerField ℓ E b).one_mem'
      add_mem' := (layerField ℓ E b).add_mem'
      zero_mem' := (layerField ℓ E b).zero_mem'
      inv_mem' := (layerField ℓ E b).inv_mem'
      algebraMap_mem' := fun r ↦ (layerField ℓ E b).algebraMap_mem (algebraMap F E r) }
  have hnorm_HF : Normal F H_F := by
    refine IntermediateField.normal_iff_forall_map_le'.mpr fun σ ↦ ?_
    rw [IntermediateField.map_le_iff_le_comap]
    intro z hz
    exact map_layerField_mem ℓ b σ hz
  let e : H_F ≃ₐ[F] layerField ℓ E b :=
    AlgEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
      ⟨fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hnorm : Normal F (layerField ℓ E b) := Normal.of_algEquiv e
  exact IsGalois.mk

/-- Every `σ : H_b ≃ₐ[F] H_b` preserves the image of `E` in `H_b`. -/
theorem layerAut_maps_E (σ : layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b) (a : E) :
    ∃ a' : E, σ (algebraMap E (layerField ℓ E b) a) = algebraMap E (layerField ℓ E b) a' := by
  rcases eq_or_eq_star_of_algHom (fun _ ↦ rfl) σ.toAlgHom a with h | h
  · exact ⟨a, h⟩
  · exact ⟨star a, h⟩

/-- The `F`-algebra endomorphism of `E` obtained by restricting `σ : Gal(H_b / F)`. -/
def layerRestrictToEHom
    (σ : layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b) :
    E →ₐ[maximalRealSubfield E] E where
  toFun a := (layerAut_maps_E ℓ b σ a).choose
  map_one' := (algebraMap E (layerField ℓ E b)).injective <| by
    have h1 := (layerAut_maps_E ℓ b σ 1).choose_spec
    rw [← h1, map_one, map_one]
  map_mul' x y := (algebraMap E (layerField ℓ E b)).injective <| by
    calc algebraMap E (layerField ℓ E b) (layerAut_maps_E ℓ b σ (x * y)).choose
        = σ (algebraMap E (layerField ℓ E b) (x * y)) :=
          (layerAut_maps_E ℓ b σ (x * y)).choose_spec.symm
      _ = σ (algebraMap E (layerField ℓ E b) x) * σ (algebraMap E (layerField ℓ E b) y) := by
          rw [map_mul, map_mul]
      _ = algebraMap E (layerField ℓ E b) (layerAut_maps_E ℓ b σ x).choose *
            algebraMap E (layerField ℓ E b) (layerAut_maps_E ℓ b σ y).choose :=
          congrArg₂ (· * ·) (layerAut_maps_E ℓ b σ x).choose_spec
            (layerAut_maps_E ℓ b σ y).choose_spec
      _ = algebraMap E (layerField ℓ E b)
            ((layerAut_maps_E ℓ b σ x).choose * (layerAut_maps_E ℓ b σ y).choose) :=
          (map_mul _ _ _).symm
  map_zero' := (algebraMap E (layerField ℓ E b)).injective <| by
    have h0 := (layerAut_maps_E ℓ b σ 0).choose_spec
    rw [← h0, map_zero, map_zero]
  map_add' x y := (algebraMap E (layerField ℓ E b)).injective <| by
    calc algebraMap E (layerField ℓ E b) (layerAut_maps_E ℓ b σ (x + y)).choose
        = σ (algebraMap E (layerField ℓ E b) (x + y)) :=
          (layerAut_maps_E ℓ b σ (x + y)).choose_spec.symm
      _ = σ (algebraMap E (layerField ℓ E b) x) + σ (algebraMap E (layerField ℓ E b) y) := by
          rw [map_add, map_add]
      _ = algebraMap E (layerField ℓ E b) (layerAut_maps_E ℓ b σ x).choose +
            algebraMap E (layerField ℓ E b) (layerAut_maps_E ℓ b σ y).choose :=
          congrArg₂ (· + ·) (layerAut_maps_E ℓ b σ x).choose_spec
            (layerAut_maps_E ℓ b σ y).choose_spec
      _ = algebraMap E (layerField ℓ E b)
            ((layerAut_maps_E ℓ b σ x).choose + (layerAut_maps_E ℓ b σ y).choose) :=
          (map_add _ _ _).symm
  commutes' r := (algebraMap E (layerField ℓ E b)).injective <| by
    have hr := (layerAut_maps_E ℓ b σ (algebraMap _ E r)).choose_spec
    rw [← hr]
    exact σ.commutes r

/-- Restriction of `σ : H_b ≃ₐ[F] H_b` to `E ≃ₐ[F] E`. -/
def layerRestrictToE :
    (layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b) →*
      (E ≃ₐ[maximalRealSubfield E] E) where
  toFun σ :=
    AlgEquiv.ofBijective (layerRestrictToEHom ℓ b σ)
      ⟨(layerRestrictToEHom ℓ b σ).injective,
       (layerRestrictToEHom ℓ b σ).toLinearMap.surjective_of_injective
         (layerRestrictToEHom ℓ b σ).injective⟩
  map_one' := by
    ext a
    apply (algebraMap E (layerField ℓ E b)).injective
    exact (layerAut_maps_E ℓ b 1 a).choose_spec.symm
  map_mul' σ τ := by
    ext a
    apply (algebraMap E (layerField ℓ E b)).injective
    have h1 := (layerAut_maps_E ℓ b (σ * τ) a).choose_spec
    have h2 := (layerAut_maps_E ℓ b τ a).choose_spec
    have h3 := (layerAut_maps_E ℓ b σ (layerAut_maps_E ℓ b τ a).choose).choose_spec
    change algebraMap E (layerField ℓ E b) (layerAut_maps_E ℓ b (σ * τ) a).choose =
      algebraMap E (layerField ℓ E b)
        (layerAut_maps_E ℓ b σ (layerAut_maps_E ℓ b τ a).choose).choose
    rw [← h1, ← h3, ← h2]
    rfl

theorem algebraMap_layerRestrictToE (σ : layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b)
    (a : E) :
    algebraMap E (layerField ℓ E b) (layerRestrictToE ℓ b σ a) =
      σ (algebraMap E (layerField ℓ E b) a) :=
  (layerAut_maps_E ℓ b σ a).choose_spec.symm

/-- The quadratic sign character `ε : Gal(H_b / F) →* ℤˣ` (`+1` on `Gal(H_b / E)`, `-1` on `c`). -/
def layerEpsChar :
    (layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b) →* ℤˣ :=
  open Classical in
  let signE : (E ≃ₐ[maximalRealSubfield E] E) →* ℤˣ :=
    { toFun := fun τ ↦ if τ = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun τ₁ τ₂ ↦ by
        have hne := complexConj_ne_one E
        have hc2 : IsCMField.complexConj E * IsCMField.complexConj E = 1 := by
          ext x; exact star_star x
        rcases eq_one_or_complexConj τ₁ with rfl | rfl <;>
          rcases eq_one_or_complexConj τ₂ with rfl | rfl <;>
          simp [hne, hc2] }
  signE.comp (layerRestrictToE ℓ b)

omit [IsCMField E] in
theorem card_rootsOfUnity_layerField :
    Nat.card (rootsOfUnity (ℓ ^ b) (layerField ℓ E b)) = ℓ ^ b := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ₀, hζ₀, -⟩ := exists_primRoot_layerField ℓ (E := E) b
  let ζH : layerField ℓ E b := ⟨ζ₀, IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one⟩
  have hζH : IsPrimitiveRoot ζH (ℓ ^ b) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₀
  exact hζH.card_rootsOfUnity

/-- The mod-`ℓ^b` cyclotomic character on `Gal(H_b / F)` with values in `(ZMod (ℓ^b))ˣ`. -/
def layerCycChar :
    (layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b) →* (ZMod (ℓ ^ b))ˣ where
  toFun σ :=
    modularCyclotomicCharacter (layerField ℓ E b) (card_rootsOfUnity_layerField ℓ (E := E) b)
      σ.toRingEquiv
  map_one' := map_one (modularCyclotomicCharacter (layerField ℓ E b)
    (card_rootsOfUnity_layerField ℓ (E := E) b))
  map_mul' σ τ :=
    map_mul (modularCyclotomicCharacter (layerField ℓ E b)
      (card_rootsOfUnity_layerField ℓ (E := E) b)) σ.toRingEquiv τ.toRingEquiv

/-- `(layerRestrictToE, layerCycChar)` is injective on `Gal(H_b / F)`. -/
theorem layerRestrictToE_prod_layerCycChar_injective :
    Function.Injective (fun σ : layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b ↦
      (layerRestrictToE ℓ b σ, layerCycChar ℓ b σ)) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  intro σ τ h
  have hE : layerRestrictToE ℓ b σ = layerRestrictToE ℓ b τ := congrArg Prod.fst h
  have hC : layerCycChar ℓ b σ = layerCycChar ℓ b τ := congrArg Prod.snd h
  obtain ⟨ζ₀, hζ₀, heq⟩ := exists_primRoot_layerField ℓ (E := E) b
  let ζH : layerField ℓ E b := ⟨ζ₀, IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one⟩
  have hζH_pow : ζH ^ (ℓ ^ b) = 1 := Subtype.ext hζ₀.pow_eq_one
  have hσ_ζ : σ ζH = ζH ^ ((layerCycChar ℓ b σ : ZMod (ℓ ^ b)).val) :=
    modularCyclotomicCharacter.spec (layerField ℓ E b)
      (card_rootsOfUnity_layerField ℓ (E := E) b) σ.toRingEquiv
      (rootsOfUnity.mkOfPowEq ζH hζH_pow).property
  have hτ_ζ : τ ζH = ζH ^ ((layerCycChar ℓ b τ : ZMod (ℓ ^ b)).val) :=
    modularCyclotomicCharacter.spec (layerField ℓ E b)
      (card_rootsOfUnity_layerField ℓ (E := E) b) τ.toRingEquiv
      (rootsOfUnity.mkOfPowEq ζH hζH_pow).property
  have hζ_eq : σ ζH = τ ζH := by rw [hσ_ζ, hτ_ζ, hC]
  let EqF : IntermediateField E (layerField ℓ E b) :=
    { carrier := {x : layerField ℓ E b | σ x = τ x}
      mul_mem' := fun {u v} hu hv ↦ by show σ (u * v) = τ (u * v); rw [map_mul, map_mul, hu, hv]
      one_mem' := by show σ 1 = τ 1; rw [map_one, map_one]
      add_mem' := fun {u v} hu hv ↦ by show σ (u + v) = τ (u + v); rw [map_add, map_add, hu, hv]
      zero_mem' := by show σ 0 = τ 0; rw [map_zero, map_zero]
      inv_mem' := fun {u} hu ↦ by show σ u⁻¹ = τ u⁻¹; rw [map_inv₀, map_inv₀, hu]
      algebraMap_mem' := fun a ↦ by
        show σ (algebraMap E _ a) = τ (algebraMap E _ a)
        rw [← algebraMap_layerRestrictToE ℓ b σ a, ← algebraMap_layerRestrictToE ℓ b τ a, hE] }
  have hle : IntermediateField.adjoin E ({ζ₀} : Set New.Ω) ≤ EqF.map (layerField ℓ E b).val := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨ζH, hζ_eq, rfl⟩
  ext x
  have hx_alg : (x : New.Ω) ∈ IntermediateField.adjoin E ({ζ₀} : Set New.Ω) := heq ▸ x.2
  obtain ⟨y, hy, hyx⟩ := hle hx_alg
  have hxy : y = x := Subtype.ext hyx
  subst hxy
  exact congrArg Subtype.val hy

/-- `layerField ℓ E b / maximalRealSubfield E` is an abelian Galois extension. -/
instance isAbelianGalois_layerField_over_real :
    IsAbelianGalois (maximalRealSubfield E) (layerField ℓ E b) := by
  let F := maximalRealSubfield E
  have h2 : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  have : IsAbelianGalois F E := Lib.Iwasawa.isAbelianGalois_of_finrank_two F E h2
  have : IsMulCommutative (layerField ℓ E b ≃ₐ[F] layerField ℓ E b) := ⟨⟨fun σ τ ↦ by
    apply layerRestrictToE_prod_layerCycChar_injective ℓ b
    ext1
    · dsimp only
      rw [map_mul, map_mul]
      exact (IsMulCommutative.is_comm (M := E ≃ₐ[F] E)).comm _ _
    · dsimp only
      rw [map_mul, map_mul, mul_comm]⟩⟩
  exact IsAbelianGalois.mk

/-- Under `[HasPrimitiveRoot5040 E]`, `layerField ℓ E b / maximalRealSubfield E` is unramified at
every finite place of `maximalRealSubfield E` not dividing `ℓ`. -/
theorem isUnramifiedIn_layerField [New.HasPrimitiveRoot5040 E]
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
    (hv : v ∉ Lib.Iwasawa.primesDividing (maximalRealSubfield E) ℓ) :
    Algebra.IsUnramifiedIn (𝓞 (layerField ℓ E b)) v.asIdeal := by
  let F := maximalRealSubfield E
  let S : Set (HeightOneSpectrum (𝓞 F)) := (Lib.Iwasawa.primesDividing F ℓ : Set _)
  let H_F : IntermediateField F New.Ω :=
    { carrier := (layerField ℓ E b : Set New.Ω)
      mul_mem' := (layerField ℓ E b).mul_mem'
      one_mem' := (layerField ℓ E b).one_mem'
      add_mem' := (layerField ℓ E b).add_mem'
      zero_mem' := (layerField ℓ E b).zero_mem'
      inv_mem' := (layerField ℓ E b).inv_mem'
      algebraMap_mem' := fun r ↦ (layerField ℓ E b).algebraMap_mem (algebraMap F E r) }
  let e : layerField ℓ E b ≃ₐ[F] H_F :=
    AlgEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
      ⟨fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have : FiniteDimensional F H_F := e.toLinearEquiv.finiteDimensional
  have hE_le : (IsScalarTower.toAlgHom F E New.Ω).fieldRange ≤
      maxUnramifiedOutside F New.Ω S := by
    let E_F : IntermediateField F New.Ω := (IsScalarTower.toAlgHom F E New.Ω).fieldRange
    let eE : E ≃ₐ[F] E_F :=
      AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F E New.Ω)
    have : FiniteDimensional F E_F := eE.toLinearEquiv.finiteDimensional
    refine le_maxUnramifiedOutside fun w _ ↦ ?_
    exact ((RingOfIntegers.mapAlgEquiv eE).isUnramifiedIn_iff w.asIdeal).mp
      (isUnramifiedIn_of_hasPrimitiveRoot5040 E w)
  have hHF_le : H_F ≤ maxUnramifiedOutside F New.Ω S := by
    intro x hx
    let M_E : IntermediateField E New.Ω :=
      { carrier := (maxUnramifiedOutside F New.Ω S : Set New.Ω)
        mul_mem' := (maxUnramifiedOutside F New.Ω S).mul_mem'
        one_mem' := (maxUnramifiedOutside F New.Ω S).one_mem'
        add_mem' := (maxUnramifiedOutside F New.Ω S).add_mem'
        zero_mem' := (maxUnramifiedOutside F New.Ω S).zero_mem'
        inv_mem' := (maxUnramifiedOutside F New.Ω S).inv_mem'
        algebraMap_mem' := fun a ↦ hE_le ⟨a, rfl⟩ }
    have hle : layerField ℓ E b ≤ M_E := by
      rw [layerField, IntermediateField.adjoin_le_iff]
      intro ζ hζ
      exact mem_maxUnramifiedOutside_of_pow_eq_one hζ
        (pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero) fun w hw hpow ↦ by
          have hℓ : (ℓ : 𝓞 F) ∈ w.asIdeal := by
            rw [Nat.cast_pow] at hpow
            exact w.isPrime.mem_of_pow_mem b hpow
          exact hw (Finset.mem_coe.mpr (Lib.Iwasawa.mem_primesDividing.mpr hℓ))
    exact hle hx
  have hunr_HF := (le_maxUnramifiedOutside_iff (S := S) (L := H_F)).mp hHF_le v
    (fun hmem ↦ hv (Finset.mem_coe.mp hmem))
  exact ((RingOfIntegers.mapAlgEquiv e).isUnramifiedIn_iff v.asIdeal).mpr hunr_HF

/-! ### Part 3: Restriction from `Gal(Ω/E)` to `Gal(H_b/F)` and generator factorization -/

/-- Restrict an `E`-automorphism of `New.Ω` to `Gal(H_b / F)` (fixing `E`). -/
def layerRestrictE :
    Gal(New.Ω/E) →* (layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b) where
  toFun g :=
    let gF : New.Ω ≃ₐ[maximalRealSubfield E] New.Ω := g.restrictScalars (maximalRealSubfield E)
    { toFun := fun x ↦ ⟨g x.1, map_layerField_mem ℓ b gF x.2⟩
      invFun := fun x ↦ ⟨g⁻¹ x.1, map_layerField_mem ℓ b gF⁻¹ x.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul g _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add g _ _)
      commutes' := fun r ↦ Subtype.ext (g.commutes (algebraMap _ E r)) }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp]
theorem layerRestrictToE_layerRestrictE (g : Gal(New.Ω/E)) :
    layerRestrictToE ℓ b (layerRestrictE ℓ b g) = 1 := by
  ext a
  apply (algebraMap E (layerField ℓ E b)).injective
  rw [algebraMap_layerRestrictToE, AlgEquiv.one_apply]
  exact Subtype.ext (g.commutes a)

@[simp]
theorem layerEpsChar_layerRestrictE (g : Gal(New.Ω/E)) :
    layerEpsChar ℓ b (layerRestrictE ℓ b g) = 1 := by
  simp [layerEpsChar]

@[simp]
theorem layerEpsChar_cmConjAut :
    layerEpsChar ℓ b (cmConjAut (maximalRealSubfield E) (layerField ℓ E b)) = -1 := by
  have hres : layerRestrictToE ℓ b (cmConjAut (maximalRealSubfield E) (layerField ℓ E b)) =
      IsCMField.complexConj E := by
    ext a
    apply (algebraMap E (layerField ℓ E b)).injective
    rw [algebraMap_layerRestrictToE, cmConjAut_apply]
    refine NumberField.canonicalEmbedding_injective (layerField ℓ E b) (funext fun φ ↦ ?_)
    change φ (star (algebraMap E (layerField ℓ E b) a)) =
      φ (algebraMap E (layerField ℓ E b) (star a))
    rw [New.map_star_complex]
    exact (New.map_star_complex (φ.comp (algebraMap E (layerField ℓ E b))) a).symm
  simp [layerEpsChar, hres, complexConj_ne_one E]

@[simp]
theorem layerCycChar_layerRestrictE (g : Gal(New.Ω/E)) :
    layerCycChar ℓ b (layerRestrictE ℓ b g) = New.cyclotomicCharMod New.Ω (ℓ ^ b) g := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ₀, hζ₀, -⟩ := exists_primRoot_layerField ℓ (E := E) b
  let ζH : layerField ℓ E b := ⟨ζ₀, IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one⟩
  have hζH_pow : ζH ^ (ℓ ^ b) = 1 := Subtype.ext hζ₀.pow_eq_one
  have h1 : (layerRestrictE ℓ b g ζH : New.Ω) =
      ζ₀ ^ ((layerCycChar ℓ b (layerRestrictE ℓ b g) : ZMod (ℓ ^ b)).val) := by
    have hs := modularCyclotomicCharacter.spec (layerField ℓ E b)
      (card_rootsOfUnity_layerField ℓ (E := E) b)
      (layerRestrictE ℓ b g).toRingEquiv (rootsOfUnity.mkOfPowEq ζH hζH_pow).property
    exact (congrArg Subtype.val hs).trans (SubmonoidClass.coe_pow ζH _)
  have h2 : (layerRestrictE ℓ b g ζH : New.Ω) =
      ζ₀ ^ ((New.cyclotomicCharMod New.Ω (ℓ ^ b) g : ZMod (ℓ ^ b)).val) :=
    New.smul_eq_pow_cyclotomicCharMod g hζ₀.pow_eq_one
  apply Units.ext
  apply ZMod.val_injective (ℓ ^ b)
  exact hζ₀.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h1.symm.trans h2)

@[simp]
theorem layerCycChar_cmConjAut :
    layerCycChar ℓ b (cmConjAut (maximalRealSubfield E) (layerField ℓ E b)) = -1 := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ₀, hζ₀, -⟩ := exists_primRoot_layerField ℓ (E := E) b
  let ζH : layerField ℓ E b := ⟨ζ₀, IntermediateField.subset_adjoin E _ hζ₀.pow_eq_one⟩
  have hζH : IsPrimitiveRoot ζH (ℓ ^ b) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ₀
  let u : (ZMod (ℓ ^ b))ˣ :=
    layerCycChar ℓ b (cmConjAut (maximalRealSubfield E) (layerField ℓ E b))
  have h1 : star ζH = ζH ^ (u : ZMod (ℓ ^ b)).val :=
    modularCyclotomicCharacter.spec (layerField ℓ E b)
      (card_rootsOfUnity_layerField ℓ (E := E) b)
      (cmConjAut (maximalRealSubfield E) (layerField ℓ E b)).toRingEquiv
      (rootsOfUnity.mkOfPowEq ζH hζH.pow_eq_one).property
  have h2 : star ζH = ζH⁻¹ := by
    refine NumberField.canonicalEmbedding_injective (layerField ℓ E b) (funext fun φ ↦ ?_)
    change φ (star ζH) = φ ζH⁻¹
    rw [New.map_star_complex, map_inv₀]
    have hprim : IsPrimitiveRoot (φ ζH) (ℓ ^ b) := hζH.map_of_injective φ.injective
    exact (Complex.inv_eq_conj
      (hprim.norm'_eq_one (pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero))).symm
  have hpow : ζH ^ ((u : ZMod (ℓ ^ b)).val + 1) = 1 := by
    rw [pow_succ, ← h1, h2, inv_mul_cancel₀ (hζH.ne_zero (NeZero.ne _))]
  have hdvd : (ℓ ^ b) ∣ ((u : ZMod (ℓ ^ b)).val + 1) := hζH.dvd_of_pow_eq_one _ hpow
  apply Units.ext
  change (u : ZMod (ℓ ^ b)) = -1
  have h0 : (u : ZMod (ℓ ^ b)) + 1 = 0 := by
    rw [← ZMod.natCast_zmod_val (u : ZMod (ℓ ^ b)), ← Nat.cast_one, ← Nat.cast_add,
        ZMod.natCast_eq_zero_iff]
    exact hdvd
  exact eq_neg_of_add_eq_zero_left h0

/-- Every `τ : Gal(H_b / F)` fixing `E` (`layerEpsChar τ = 1`) is a power of `layerRestrictE g₀`
for any topological generator `g₀` of `cyclotomicChar Ω ℓ`. -/
theorem exists_zpow_layerRestrictE {g₀ : Gal(New.Ω/E)}
    (hg₀ : (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀)
    (σ : layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b)
    (hσ : layerEpsChar ℓ b σ = 1) :
    ∃ k : ℕ, (layerRestrictE ℓ b g₀) ^ k = σ := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hres1 : layerRestrictToE ℓ b σ = 1 := by
    by_contra hne
    have : layerEpsChar ℓ b σ = -1 := by simp [layerEpsChar, hne]
    rw [hσ] at this
    exact absurd this (by decide)
  let σE : layerField ℓ E b ≃ₐ[E] layerField ℓ E b :=
    { σ.toRingEquiv with
      commutes' := fun a ↦ by
        change σ (algebraMap E (layerField ℓ E b) a) = algebraMap E (layerField ℓ E b) a
        rw [← algebraMap_layerRestrictToE ℓ b σ a, hres1, AlgEquiv.one_apply] }
  let g : Gal(New.Ω/E) := AlgEquiv.liftNormal σE New.Ω
  have hg_eq : layerRestrictE ℓ b g = σ := by
    ext x
    exact AlgEquiv.liftNormal_commutes σE New.Ω x
  let S : Subgroup Gal(New.Ω/E) :=
    (Subgroup.zpowers (layerRestrictE ℓ b g₀)).comap (layerRestrictE ℓ b)
  have hker_le : (New.cyclotomicCharMod (Γ := Gal(New.Ω/E)) New.Ω (ℓ ^ b)).ker ≤
      (layerRestrictE ℓ (E := E) b).ker := by
    intro h hh
    rw [MonoidHom.mem_ker] at hh ⊢
    apply layerRestrictToE_prod_layerCycChar_injective ℓ b
    ext1
    · simp
    · simp [hh]
  have hS_open : IsOpen (S : Set Gal(New.Ω/E)) := by
    have hker_open : IsOpen ((New.cyclotomicCharMod (Γ := Gal(New.Ω/E)) New.Ω (ℓ ^ b)).ker :
        Set Gal(New.Ω/E)) := Fact.out
    exact Subgroup.isOpen_mono (hker_le.trans (fun h hh ↦ by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hh]; exact one_mem _)) hker_open
  have hcyc_le : (New.cyclotomicChar New.Ω ℓ).ker ≤ S := by
    intro h hh
    have hmod : New.cyclotomicCharMod New.Ω (ℓ ^ b) h = 1 := by
      rw [New.cyclotomicCharMod_prime_pow_eq, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hh, map_one]
    have h1 := hker_le hmod
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp h1]
    exact one_mem _
  have htop : S = ⊤ := hg₀ S (S.isClosed_of_isOpen hS_open) hcyc_le (Subgroup.mem_zpowers _)
  have hg_mem : g ∈ S := htop ▸ Subgroup.mem_top g
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
  let d := orderOf (layerRestrictE ℓ b g₀)
  have hd : 0 < d := orderOf_pos (layerRestrictE ℓ b g₀)
  refine ⟨(m % (d : ℤ)).toNat, ?_⟩
  rw [← hg_eq, ← hm]
  have hnn : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (by exact_mod_cast hd.ne')
  calc (layerRestrictE ℓ b g₀) ^ (m % (d : ℤ)).toNat
      = (layerRestrictE ℓ b g₀) ^ (m % (d : ℤ)) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    _ = (layerRestrictE ℓ b g₀) ^ m := zpow_mod_orderOf (layerRestrictE ℓ b g₀) m

/-- Every `σ : Gal(H_b / F)` factors as `(cmConjAut F H_b)^ε * (layerRestrictE g₀)^k`. -/
theorem exists_cmConj_mul_pow_layerRestrictE {g₀ : Gal(New.Ω/E)}
    (hg₀ : (New.cyclotomicChar New.Ω ℓ).IsGeneratorModKer g₀)
    (σ : layerField ℓ E b ≃ₐ[maximalRealSubfield E] layerField ℓ E b) :
    ∃ (ε : Bool) (k : ℕ),
      σ = (if ε then cmConjAut (maximalRealSubfield E) (layerField ℓ E b) else 1) *
        (layerRestrictE ℓ b g₀) ^ k := by
  by_cases hε : layerEpsChar ℓ b σ = 1
  · obtain ⟨k, hk⟩ := exists_zpow_layerRestrictE ℓ b hg₀ σ hε
    exact ⟨false, k, by simp [hk]⟩
  · have hneg : layerEpsChar ℓ b σ = -1 := by
      rcases Int.units_eq_one_or (layerEpsChar ℓ b σ) with h1 | hm1
      · exact absurd h1 hε
      · exact hm1
    have h1 : layerEpsChar ℓ b (cmConjAut (maximalRealSubfield E) (layerField ℓ E b) * σ) = 1 := by
      rw [map_mul, layerEpsChar_cmConjAut, hneg]; decide
    obtain ⟨k, hk⟩ := exists_zpow_layerRestrictE ℓ b hg₀ _ h1
    refine ⟨true, k, ?_⟩
    simp only [↓reduceIte, hk, ← mul_assoc, cmConjAut_mul_self, one_mul]

end LayerProps

/-! ### Part 4: Smooth prime criterion (`IsSmoothPrime`) -/

/-- If a finite place `q` of `F` lies over a rational prime `r > [H : ℚ] + 1`, then `q` is a smooth
prime for `H / F` (`IsSmoothPrime F H q`). -/
theorem isSmoothPrime_of_lt_prime {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] {q : HeightOneSpectrum (𝓞 F)} {r : ℕ} (hr : r.Prime)
    (hrq : (r : 𝓞 F) ∈ q.asIdeal) (hlt : Module.finrank ℚ H + 1 < r) :
    IsSmoothPrime F H q := by
  intro ζ hfin hcongr
  by_contra hne1
  have hm_pos : 0 < orderOf ζ := orderOf_pos_iff.mpr hfin
  have hm_ne1 : orderOf ζ ≠ 1 := fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1)
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm_ne1
  let η : (𝓞 H)ˣ := ζ ^ (orderOf ζ / p)
  have hη_ord : orderOf η = p := by
    rw [orderOf_pow_of_dvd (Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd hm_pos hpm⟩)
      (Nat.div_dvd_of_dvd hpm), Nat.div_div_self hpm hm_pos.ne']
  have hη_prim : IsPrimitiveRoot (η : 𝓞 H) p := by
    rw [← hη_ord]
    exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf η)
  obtain ⟨Q, hQ⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 H) q
  have hζ_mem : (ζ : 𝓞 H) - 1 ∈ Q.asIdeal := hcongr Q hQ
  have hη_mem : (η : 𝓞 H) - 1 ∈ Q.asIdeal := by
    have hdvd : ((ζ : 𝓞 H) - 1) ∣ ((ζ : 𝓞 H) ^ (orderOf ζ / p) - 1) := by
      simpa using sub_dvd_pow_sub_pow (ζ : 𝓞 H) 1 (orderOf ζ / p)
    obtain ⟨c, hc⟩ := hdvd
    change ((ζ : 𝓞 H) ^ (orderOf ζ / p) - 1) ∈ Q.asIdeal
    rw [hc]
    exact Q.asIdeal.mul_mem_right c hζ_mem
  have hp_mem : (p : 𝓞 H) ∈ Q.asIdeal := by
    have hsum0 : ∑ j ∈ Finset.range p, (η : 𝓞 H) ^ j = 0 := hη_prim.geom_sum_eq_zero hp.one_lt
    have hp_eq : (p : 𝓞 H) = ∑ j ∈ Finset.range p, (1 - (η : 𝓞 H) ^ j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          hsum0, sub_zero]
    rw [hp_eq]
    refine Q.asIdeal.sum_mem fun j _ ↦ ?_
    have hdvd : (1 - (η : 𝓞 H)) ∣ (1 - (η : 𝓞 H) ^ j) := by
      simpa using sub_dvd_pow_sub_pow (1 : 𝓞 H) (η : 𝓞 H) j
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact Q.asIdeal.mul_mem_right c (by simpa using Q.asIdeal.neg_mem hη_mem)
  have hr_mem : (r : 𝓞 H) ∈ Q.asIdeal := by
    have h1 : algebraMap (𝓞 F) (𝓞 H) (r : 𝓞 F) ∈ Q.asIdeal := by
      rw [← Ideal.mem_comap]
      have : Ideal.comap (algebraMap (𝓞 F) (𝓞 H)) Q.asIdeal = q.asIdeal :=
        congrArg HeightOneSpectrum.asIdeal hQ
      rwa [this]
    simpa using h1
  have hpr : p = r := by
    by_contra hne
    have hcop : IsCoprime (p : 𝓞 H) (r : 𝓞 H) := by
      have hnat : IsCoprime (p : ℤ) (r : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by
          simpa using (Nat.coprime_primes hp hr).mpr hne)
      simpa using hnat.map (Int.castRingHom (𝓞 H))
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (1 : 𝓞 H) ∈ Q.asIdeal := by
      rw [← hab]
      exact Q.asIdeal.add_mem (Q.asIdeal.mul_mem_left a hp_mem) (Q.asIdeal.mul_mem_left b hr_mem)
    exact Q.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  subst hpr
  have hηH : IsPrimitiveRoot ((η : 𝓞 H) : H) p :=
    hη_prim.map_of_injective (FaithfulSMul.algebraMap_injective (𝓞 H) H)
  have hdeg : p - 1 ≤ Module.finrank ℚ H := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hmin_eq : minpoly ℚ ((η : 𝓞 H) : H) = Polynomial.cyclotomic p ℚ :=
      (hηH.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm
    have hmin_deg : (minpoly ℚ ((η : 𝓞 H) : H)).natDegree = p - 1 := by
      rw [hmin_eq, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    rw [← hmin_deg, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact Submodule.finrank_le (IntermediateField.adjoin ℚ {((η : 𝓞 H) : H)}).toSubmodule
  omega

/-! ### Part 5: Admissibility of `smoothingModulus` and Galois equivariance of `rayClassArtinMap` -/

/-- For a CM field `H` over totally real `F`, any finite abelian extension `L / H` unramified at
all finite places admits the smoothing modulus `smoothingModulus F H q`. -/
theorem isAdmissibleModulus_smoothingModulus {F H L : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [IsCMField H] [Algebra F H]
    [Field L] [NumberField L] [Algebra H L] [IsAbelianGalois H L]
    (q : HeightOneSpectrum (𝓞 F))
    (hunram : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 H) w.asIdeal) :
    IsAdmissibleModulus H L (smoothingModulus F H q) := by
  refine isAdmissibleModulus_of_isUnramifiedAt hunram fun v _ w _ ↦ ?_
  rw [InfinitePlace.isUnramified_iff, InfinitePlace.LiesOver.comap_eq w v]
  exact Or.inr (IsTotallyComplex.isComplex v)

/-- Conjugating an `H`-automorphism `τ : L ≃ₐ[H] L` by an `F`-automorphism `σL : L ≃ₐ[F] L`
(which stabilizes `H`) produces an `H`-automorphism of `L`. -/
def conjAutOverMid {F H L : Type} [Field F] [Field H] [Field L]
    [Algebra F H] [Algebra H L] [Algebra F L] [IsScalarTower F H L]
    (σ : H ≃ₐ[F] H) (σL : L ≃ₐ[F] L)
    (hres : ∀ a : H, σL (algebraMap H L a) = algebraMap H L (σ a))
    (τ : L ≃ₐ[H] L) : L ≃ₐ[H] L where
  toRingEquiv := (σL * τ.restrictScalars F * σL⁻¹).toRingEquiv
  commutes' a := by
    change σL (τ (σL⁻¹ (algebraMap H L a))) = algebraMap H L a
    have hinv : σL⁻¹ (algebraMap H L a) = algebraMap H L (σ⁻¹ a) := by
      apply σL.injective
      change σL (σL.symm (algebraMap H L a)) = σL (algebraMap H L (σ.symm a))
      rw [hres, σL.apply_symm_apply, σ.apply_symm_apply]
    rw [hinv, τ.commutes, hres]
    exact congrArg (algebraMap H L) (σ.apply_symm_apply a)

/-- **Galois equivariance of `rayClassArtinMap`**: for `σL : L ≃ₐ[F] L` restricting to
`σ : H ≃ₐ[F] H`, `rayClassArtinMap (σ • x) = σL * rayClassArtinMap x * σL⁻¹`. -/
theorem rayClassArtinMap_rayClassAut {F H L : Type} [Field F] [NumberField F]
    [Field H] [NumberField H] [Algebra F H]
    [Field L] [NumberField L] [Algebra H L] [Algebra F L] [IsScalarTower F H L]
    [IsAbelianGalois H L]
    (q : HeightOneSpectrum (𝓞 F))
    (hadm : IsAdmissibleModulus H L (smoothingModulus F H q))
    (σ : H ≃ₐ[F] H) (σL : L ≃ₐ[F] L)
    (hres : ∀ a : H, σL (algebraMap H L a) = algebraMap H L (σ a))
    (x : RayClassGroup (smoothingModulus F H q)) :
    rayClassArtinMap (smoothingModulus F H q) hadm (rayClassAut q σ x) =
      conjAutOverMid σ σL hres (rayClassArtinMap (smoothingModulus F H q) hadm x) := by
  let 𝔪 := smoothingModulus F H q
  let lhs : RayClassGroup 𝔪 →* (L ≃ₐ[H] L) :=
    (rayClassArtinMap 𝔪 hadm).comp (rayClassAut q σ)
  let conjHom : (L ≃ₐ[H] L) →* (L ≃ₐ[H] L) :=
    { toFun := conjAutOverMid σ σL hres
      map_one' := by ext y; change σL (σL⁻¹ y) = y; exact σL.apply_symm_apply y
      map_mul' := fun τ₁ τ₂ ↦ by
        ext y
        change σL (τ₁ (τ₂ (σL.symm y))) = σL (τ₁ (σL.symm (σL (τ₂ (σL.symm y)))))
        rw [σL.symm_apply_apply] }
  let rhs : RayClassGroup 𝔪 →* (L ≃ₐ[H] L) := conjHom.comp (rayClassArtinMap 𝔪 hadm)
  suffices h : lhs = rhs from DFunLike.congr_fun h x
  refine MonoidHom.ext fun c ↦ ?_
  obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔪 c
  suffices hI : lhs.comp (rayClassMk 𝔪) = rhs.comp (rayClassMk 𝔪) from DFunLike.congr_fun hI I
  refine idealsAway_hom_ext fun J v hv hJ ↦ ?_
  have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 :=
    mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr hv)
  have hJ_eq : J = integralIdealsAwayHom H 𝔪.support ⟨v.asIdeal, hv_mem⟩ := by
    apply Subtype.ext; apply Units.ext
    rw [coe_integralIdealsAwayHom]
    exact hJ
  rw [hJ_eq]
  simp only [lhs, rhs, MonoidHom.comp_apply, ← idealClass_apply, conjHom, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [rayClassAut_idealClass]
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  let eL := RingOfIntegers.mapRingEquiv σL.toRingEquiv
  let eH := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let Q' : Ideal (𝓞 L) := Ideal.map eL.toRingHom Q
  have : Q'.IsPrime := Ideal.map_isPrime_of_equiv eL
  have hQ'_lo : Q'.LiesOver (mapIntegralIdealsPrimeTo q σ ⟨v.asIdeal, hv_mem⟩ : Ideal (𝓞 H)) := by
    refine ⟨?_⟩
    change Ideal.map eH.toRingHom v.asIdeal =
      Ideal.comap (algebraMap (𝓞 H) (𝓞 L)) (Ideal.map eL.toRingHom Q)
    have hcomm : eL.toRingHom.comp (algebraMap (𝓞 H) (𝓞 L)) =
        (algebraMap (𝓞 H) (𝓞 L)).comp eH.toRingHom :=
      RingHom.ext fun a ↦ Subtype.ext (hres (a : H))
    ext a
    simp only [Ideal.mem_comap]
    rw [Ideal.mem_map_iff_of_surjective eH.toRingHom eH.surjective,
        Ideal.mem_map_iff_of_surjective eL.toRingHom eL.surjective]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hbQ : algebraMap (𝓞 H) (𝓞 L) b ∈ Q := by
        change b ∈ Q.under (𝓞 H)
        rw [← hQlo.over]; exact hb
      refine ⟨algebraMap (𝓞 H) (𝓞 L) b, hbQ, ?_⟩
      exact RingHom.congr_fun hcomm b
    · rintro ⟨z, hzQ, hz_eq⟩
      refine ⟨eH.symm a, ?_, eH.apply_symm_apply a⟩
      rw [hQlo.over, Ideal.mem_comap]
      have hz' : z = algebraMap (𝓞 H) (𝓞 L) (eH.symm a) := by
        apply eL.injective
        change eL.toRingHom z = eL.toRingHom (algebraMap (𝓞 H) (𝓞 L) (eH.symm a))
        rw [hz_eq]
        have := RingHom.congr_fun hcomm (eH.symm a)
        simpa [eH.apply_symm_apply] using this.symm
      rwa [← hz']
  have hFrob_lhs : IsArithFrobAt (𝓞 H)
      (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 (mapIntegralIdealsPrimeTo q σ ⟨v.asIdeal, hv_mem⟩))) Q' :=
    isArithFrobAt_rayClassArtinMap_idealClass hadm (mapIntegralIdealsPrimeTo q σ ⟨v.asIdeal, hv_mem⟩) Q'
  have hFrob_Q : IsArithFrobAt (𝓞 H)
      (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) Q :=
    isArithFrobAt_rayClassArtinMap_idealClass hadm ⟨v.asIdeal, hv_mem⟩ Q
  have hcard_eq : Nat.card (𝓞 H ⧸ Q'.under (𝓞 H)) = Nat.card (𝓞 H ⧸ Q.under (𝓞 H)) := by
    rw [← hQ'_lo.over, ← hQlo.over]
    exact Nat.card_congr
      (Ideal.quotientEquiv v.asIdeal (Ideal.map eH.toRingHom v.asIdeal) eH rfl).symm.toEquiv
  have hFrob_rhs : IsArithFrobAt (𝓞 H)
      (conjAutOverMid σ σL hres (rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩))) Q' := by
    intro y
    rw [hcard_eq]
    have hy := hFrob_Q (eL.symm y)
    have hmap : eL ((rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) • (eL.symm y) -
        (eL.symm y) ^ Nat.card (𝓞 H ⧸ Q.under (𝓞 H))) ∈ Q' :=
      Ideal.mem_map_of_mem eL.toRingHom hy
    rw [map_sub, map_pow, eL.apply_symm_apply] at hmap
    convert hmap using 2
    apply NumberField.RingOfIntegers.coe_injective
    change σL ((rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) (σL⁻¹ (y : L))) =
      σL ((rayClassArtinMap 𝔪 hadm (idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩)) (σL.symm (y : L)))
    rfl
  have : Algebra.IsUnramifiedAt (𝓞 H) Q' :=
    hadm.isUnramifiedAt_of_integralIdealsPrimeTo (mapIntegralIdealsPrimeTo q σ ⟨v.asIdeal, hv_mem⟩) Q'
  have : FaithfulSMul (L ≃ₐ[H] L) (𝓞 L) := ⟨fun {τ₁ τ₂} h ↦ AlgEquiv.ext fun y ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
    have ha : τ₁ (a : L) = τ₂ (a : L) := congrArg Subtype.val (h a)
    have hb : τ₁ (b : L) = τ₂ (b : L) := congrArg Subtype.val (h b)
    change τ₁ ((a : L) / (b : L)) = τ₂ ((a : L) / (b : L))
    rw [map_div₀, map_div₀, ha, hb]⟩
  have hQ'_nzd : Q'.primeCompl ≤ nonZeroDivisors (𝓞 L) := fun y hy ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hy (h0 ▸ Q'.zero_mem)
  exact hFrob_lhs.eq_of_isUnramifiedAt hQ'_nzd hFrob_rhs

end Lib.BrumerStark
