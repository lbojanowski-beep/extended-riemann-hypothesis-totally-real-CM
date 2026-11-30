module

public import Lib.Analytic.AramataBrauer.EulerIdentity
public import Lib.LFunctions.Factorization
public import TauCeti.GroupTheory.ArtinCoefficient
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.NumberField.FixedField

@[expose] public section

noncomputable section

/-!
# Heilbronn–Aramata–Brauer Positivity of Meromorphic Orders

Combining Artin's order identity `card_mul_ordZeta_eq_sum` with abelian CFT factorization
(`New.Tower.order_dedekindZetaC_eq_sum`), inflation compatibility along `L^C ⊆ L^D ⊆ L` for
cyclic subgroups `C ≤ Gal(L/K)`, and Ramanujan-sum evaluation of Möbius sums on cyclic
subgroups, this file proves that for EVERY finite Galois extension `L / K` of number fields
and EVERY `s₀ : ℂ` (including `s₀ = 1` and the critical strip `0 < Re s₀ < 1`):

`meromorphicOrderAt (dedekindZetaC K) s₀ ≤ meromorphicOrderAt (dedekindZetaC L) s₀`.
-/

open Complex NumberField IntermediateField TauCeti TauCeti.ClassFieldTheory TauCeti.LFunctions
open scoped NumberField BigOperators ArithmeticFunction.Moebius IsMulCommutative

namespace Lib.AramataBrauer

/-! ### Part 1: Character orthogonality and Ramanujan sums on finite cyclic groups -/

section CyclicSums

/-- Character orthogonality on a finite group: the sum of a 1-dimensional character over `F`
equals `|F|` if trivial and `0` otherwise. -/
private lemma sum_char_eq_ite {F : Type*} [Group F] [Fintype F] (χ : F →* ℂˣ) :
    (∑ x : F, (χ x : ℂ)) = if χ = 1 then (Fintype.card F : ℂ) else 0 := by
  by_cases h1 : χ = 1
  · subst h1
    simp
  · rw [ite_eq_right h1]
    have hex : ∃ a : F, (χ a : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply h1
      ext x
      exact (hall x).trans Units.val_one.symm
    rcases hex with ⟨a, ha⟩
    have hmul : (χ a : ℂ) * (∑ x : F, (χ x : ℂ)) = ∑ x : F, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun x ↦ ?_
      simp [map_mul]
    have h0 : ((χ a : ℂ) - 1) * (∑ x : F, (χ x : ℂ)) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)

/-- For a subgroup `F` of a finite group `C` and a character `χ : C →* ℂˣ`,
`∑_{x ∈ F} χ(x) = |F|` if `F ≤ ker χ` and `0` otherwise. -/
private lemma sum_char_subgroup_eq_ite {C : Type*} [Group C] [Fintype C]
    (F : Subgroup C) (χ : C →* ℂˣ)
    [DecidablePred (· ∈ F)] [Decidable (F ≤ χ.ker)] :
    (∑ x ∈ Finset.univ.filter (· ∈ F), (χ x : ℂ)) =
      if F ≤ χ.ker then (Nat.card F : ℂ) else 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hsub : (∑ x ∈ Finset.univ.filter (· ∈ F), (χ x : ℂ)) =
      ∑ x : F, ((χ.comp F.subtype) x : ℂ) := by
    rw [Finset.sum_subtype (Finset.univ.filter (· ∈ F)) (p := (· ∈ F)) (fun _ ↦ by simp)]
    rfl
  rw [hsub, sum_char_eq_ite (χ.comp F.subtype), Nat.card_eq_fintype_card]
  have hiff : χ.comp F.subtype = 1 ↔ F ≤ χ.ker := by
    constructor
    · intro h x hx
      rw [MonoidHom.mem_ker]
      exact DFunLike.congr_fun h ⟨x, hx⟩
    · intro h
      exact MonoidHom.ext fun ⟨x, hx⟩ ↦ h hx
  rw [if_congr hiff rfl rfl]

/-- **Ramanujan sum identity on a finite cyclic group `C`:** for any 1-dimensional character
`χ : C →* ℂˣ`,
`∑_{F ≤ C, F ≤ ker χ} μ([C : F]) * |F| = ∑_{g ∈ C, ⟨g⟩ = C} χ(g)`. -/
lemma sum_moebius_mul_card_of_le_ker {C : Type*} [Group C] [Fintype C] [IsCyclic C]
    (χ : C →* ℂˣ) :
    letI := Fintype.ofFinite (Subgroup C)
    letI := Classical.decPred (fun F : Subgroup C ↦ F ≤ χ.ker)
    letI := Classical.decPred (fun g : C ↦ Subgroup.zpowers g = ⊤)
    (∑ F : Subgroup C, if F ≤ χ.ker then ((μ F.index * (Nat.card F : ℤ) : ℤ) : ℂ) else 0) =
      ∑ g ∈ Finset.univ.filter (fun g : C ↦ Subgroup.zpowers g = ⊤), (χ g : ℂ) := by
  classical
  let _ : Fintype (Subgroup C) := Fintype.ofFinite (Subgroup C)
  have h1 :
      (∑ F : Subgroup C, if F ≤ χ.ker then ((μ F.index * (Nat.card F : ℤ) : ℤ) : ℂ) else 0) =
        ∑ F : Subgroup C, (μ F.index : ℂ) * ∑ g ∈ Finset.univ.filter (· ∈ F), (χ g : ℂ) := by
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [sum_char_subgroup_eq_ite F χ]
    split_ifs <;> simp
  rw [h1]
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 (g : C) :
      (∑ F : Subgroup C, (μ F.index : ℂ) * if g ∈ F then (χ g : ℂ) else 0) =
        if Subgroup.zpowers g = ⊤ then (χ g : ℂ) else 0 := by
    have hfactor :
        (∑ F : Subgroup C, (μ F.index : ℂ) * if g ∈ F then (χ g : ℂ) else 0) =
          (χ g : ℂ) * ((∑ F ∈ Finset.univ.filter (fun F : Subgroup C ↦ Subgroup.zpowers g ≤ F),
            μ F.index : ℤ) : ℂ) := by
      rw [Int.cast_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [Subgroup.zpowers_le]
      split_ifs <;> ring
    rw [hfactor]
    have hmoeb :
        (∑ F ∈ Finset.univ.filter (fun F : Subgroup C ↦ Subgroup.zpowers g ≤ F), μ F.index) =
          if Subgroup.zpowers g = ⊤ then 1 else 0 := by
      rw [← finsum_cond_eq_sum_of_cond_iff (p := fun F : Subgroup C ↦ Subgroup.zpowers g ≤ F) _
        (by simp)]
      exact Subgroup.sum_moebius_index (Subgroup.zpowers g)
    rw [hmoeb]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun g _ ↦ h2 g, ← Finset.sum_filter]

end CyclicSums

/-! ### Part 2: Abelian Galois instances and inflation along cyclic fixed fields -/

section CyclicInflation

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

omit [IsGalois K L] in
/-- The Galois extension `L / L^C` for a cyclic subgroup `C ≤ Gal(L/K)` is abelian Galois. -/
private theorem isAbelianGalois_of_isCyclic (C : Subgroup Gal(L/K)) [IsCyclic C] :
    IsAbelianGalois (fixedField C) L := by
  have : IsGalois (fixedField C) L := IsGalois.of_fixed_field L C
  let _ : CommGroup C := IsCyclic.commGroup
  let e := subgroupEquivAlgEquiv C
  have : IsMulCommutative (L ≃ₐ[fixedField C] L) :=
    IsMulCommutative.of_comm fun σ τ ↦ by
      obtain ⟨a, rfl⟩ := e.surjective σ
      obtain ⟨b, rfl⟩ := e.surjective τ
      rw [← map_mul, mul_comm a b, map_mul]
  exact {}

/-- Integer-valued meromorphic order of `New.Tower.heckeLContinued (galCharToHecke F E ρ)` at `s₀`. -/
private def ordHecke {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsAbelianGalois F E] (ρ : Gal(E/F) →* ℂˣ) (s₀ : ℂ) : ℤ :=
  (meromorphicOrderAt
    (New.Tower.heckeLContinued (New.Tower.galCharToHecke F E ρ)
      (New.Tower.galCharToHecke_isFiniteOrder F E ρ)) s₀).untop₀

private lemma meromorphicOrderAt_heckeLContinued_ne_top
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsAbelianGalois F E] (ρ : Gal(E/F) →* ℂˣ) (s₀ : ℂ) :
    meromorphicOrderAt
      (New.Tower.heckeLContinued (New.Tower.galCharToHecke F E ρ)
        (New.Tower.galCharToHecke_isFiniteOrder F E ρ)) s₀ ≠ ⊤ := by
  classical
  intro htop
  have hord := New.Tower.order_dedekindZetaC_eq_sum F E s₀
  rw [WithTop.sum_eq_top.mpr ⟨ρ, Finset.mem_univ ρ, htop⟩] at hord
  exact TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_ne_top E s₀ hord

private lemma coe_ordHecke {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsAbelianGalois F E] (ρ : Gal(E/F) →* ℂˣ) (s₀ : ℂ) :
    ((ordHecke ρ s₀ : ℤ) : WithTop ℤ) =
      meromorphicOrderAt
        (New.Tower.heckeLContinued (New.Tower.galCharToHecke F E ρ)
          (New.Tower.galCharToHecke_isFiniteOrder F E ρ)) s₀ :=
  WithTop.coe_untop₀_of_ne_top (meromorphicOrderAt_heckeLContinued_ne_top ρ s₀)

private lemma ordZeta_eq_sum_ordHecke {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E] (s₀ : ℂ) :
    ordZeta E s₀ = ∑ ρ : Gal(E/F) →* ℂˣ, ordHecke ρ s₀ := by
  have hord := New.Tower.order_dedekindZetaC_eq_sum F E s₀
  rw [← coe_ordZeta E s₀] at hord
  simp_rw [← coe_ordHecke] at hord
  rw [← WithTop.coe_sum] at hord
  exact WithTop.coe_injective hord

private lemma ordHecke_nonneg_of_ne_one {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsAbelianGalois F E]
    {ρ : Gal(E/F) →* ℂˣ} (hρ : ρ ≠ 1) (s₀ : ℂ) :
    0 ≤ ordHecke ρ s₀ := by
  have hne1 : New.Tower.galCharToHecke F E ρ ≠ 1 := by
    rwa [Ne, New.Tower.galCharToHecke_eq_one_iff]
  have han : AnalyticAt ℂ
      (New.Tower.heckeLContinued (New.Tower.galCharToHecke F E ρ)
        (New.Tower.galCharToHecke_isFiniteOrder F E ρ)) s₀ :=
    (New.Tower.heckeLContinued_differentiable _ _ hne1).analyticAt s₀
  have hge : (0 : WithTop ℤ) ≤ meromorphicOrderAt
      (New.Tower.heckeLContinued (New.Tower.galCharToHecke F E ρ)
        (New.Tower.galCharToHecke_isFiniteOrder F E ρ)) s₀ :=
    han.meromorphicOrderAt_nonneg
  rw [← coe_ordHecke ρ s₀] at hge
  exact WithTop.coe_le_coe.mp hge

/-- **Inflation compatibility along `L^C ⊆ L^D ⊆ L`** for a cyclic subgroup `C ≤ Gal(L/K)`
and a subgroup `F ≤ C` (with `D = F.map C.subtype`):
`ord_{s₀}(ζ_{L^D}) = ∑_{ψ ∈ Gal(L/L^C)^, F ≤ ker (ψ ∘ e_C)} ord_{s₀}(L(s, χ_ψ))`. -/
private theorem ordZeta_fixedField_eq_sum_ordHecke_of_le (C : Subgroup Gal(L/K)) [IsCyclic C]
    (F : Subgroup C) (s₀ : ℂ) :
    letI : NumberField (fixedField C) := NumberField.of_intermediateField (fixedField C)
    letI : NumberField (fixedField (F.map C.subtype)) :=
      NumberField.of_intermediateField (fixedField (F.map C.subtype))
    letI : IsAbelianGalois (fixedField C) L := isAbelianGalois_of_isCyclic C
    let eC := subgroupEquivAlgEquiv C
    letI := Classical.decPred (fun ψ : Gal(L / fixedField C) →* ℂˣ ↦
      F ≤ (ψ.comp eC.toMonoidHom).ker)
    ordZeta (fixedField (F.map C.subtype)) s₀ =
      ∑ ψ : Gal(L / fixedField C) →* ℂˣ,
        if F ≤ (ψ.comp eC.toMonoidHom).ker then ordHecke ψ s₀ else 0 := by
  classical
  let D : Subgroup Gal(L/K) := F.map C.subtype
  have hDC : D ≤ C := Subgroup.map_subtype_le F
  let _ : NumberField (fixedField C) := NumberField.of_intermediateField (fixedField C)
  let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
  let _ : IsAbelianGalois (fixedField C) L := isAbelianGalois_of_isCyclic C
  let _ : Algebra (fixedField C) (fixedField D) :=
    (IntermediateField.inclusion (IntermediateField.fixedField_antitone hDC)).toAlgebra
  have : IsScalarTower (fixedField C) (fixedField D) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsAbelianGalois (fixedField C) (fixedField D) :=
    IsAbelianGalois.tower_bot (fixedField C) (fixedField D) L
  let eC := subgroupEquivAlgEquiv C
  let r : Gal(L / fixedField C) →* Gal(fixedField D / fixedField C) :=
    AlgEquiv.restrictNormalHom (F := fixedField C) (K₁ := L) (fixedField D)
  have hr_surj : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective L
  have hr_ker (σ : Gal(L / fixedField C)) :
      σ ∈ r.ker ↔ eC.symm σ ∈ F := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro h1
      have hfix : ∀ x : fixedField D, ((eC.symm σ : C) : Gal(L/K)) (x : L) = (x : L) := by
        intro x
        have hcomm : ((σ.restrictNormal (fixedField D) x : fixedField D) : L) = σ (x : L) :=
          AlgEquiv.restrictNormal_commutes σ (fixedField D) x
        have h1x : r σ x = x := by rw [h1]; rfl
        have h1x' : (σ.restrictNormal (fixedField D) x : L) = (x : L) :=
          congrArg Subtype.val h1x
        have hσx : σ (x : L) = ((eC.symm σ : C) : Gal(L/K)) (x : L) := by
          simp [eC]
        rw [← hσx, ← hcomm]
        exact h1x'
      have hmemD : ((eC.symm σ : C) : Gal(L/K)) ∈ D := by
        rw [← IntermediateField.fixingSubgroup_fixedField D]
        intro x
        exact hfix x
      rcases Subgroup.mem_map.mp hmemD with ⟨y, hyF, hyEq⟩
      have : eC.symm σ = y := Subtype.ext hyEq.symm
      rwa [this]
    · intro hmemF
      have hmemD : ((eC.symm σ : C) : Gal(L/K)) ∈ D :=
        Subgroup.mem_map.mpr ⟨eC.symm σ, hmemF, rfl⟩
      ext x
      have hcomm : ((σ.restrictNormal (fixedField D) x : fixedField D) : L) = σ (x : L) :=
        AlgEquiv.restrictNormal_commutes σ (fixedField D) x
      have hσx : σ (x : L) = ((eC.symm σ : C) : Gal(L/K)) (x : L) := by
        simp [eC]
      change (σ.restrictNormal (fixedField D) x : L) = (x : L)
      rw [hcomm, hσx]
      exact x.property ⟨_, hmemD⟩
  have hker_iff (ψ : Gal(L / fixedField C) →* ℂˣ) :
      r.ker ≤ ψ.ker ↔ F ≤ (ψ.comp eC.toMonoidHom).ker := by
    constructor
    · intro h y hyF
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      apply h
      rw [hr_ker]
      simpa [eC] using hyF
    · intro h σ hσ
      rw [MonoidHom.mem_ker]
      have hmem : eC.symm σ ∈ F := (hr_ker σ).mp hσ
      have := h hmem
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at this
      simpa [eC] using this
  -- Pullback bijection `ρ ↦ ρ ∘ r` between characters of `Gal(L^D / L^C)` and `ψ` killing `r.ker`.
  let equivChar : (Gal(fixedField D / fixedField C) →* ℂˣ) ≃
      {ψ : Gal(L / fixedField C) →* ℂˣ // F ≤ (ψ.comp eC.toMonoidHom).ker} :=
    { toFun := fun ρ ↦ ⟨ρ.comp r, (hker_iff _).mp fun σ hσ ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hσ, map_one]⟩
      invFun := fun ⟨ψ, hψ⟩ ↦
        r.liftOfSurjective hr_surj ⟨ψ, (hker_iff ψ).mpr hψ⟩
      left_inv := fun ρ ↦ MonoidHom.ext fun τ ↦ by
        obtain ⟨σ, rfl⟩ := hr_surj τ
        exact MonoidHom.liftOfRightInverse_comp_apply r _ (Function.rightInverse_surjInv hr_surj) _ σ
      right_inv := fun ⟨ψ, hψ⟩ ↦ Subtype.ext (MonoidHom.ext fun σ ↦
        MonoidHom.liftOfRightInverse_comp_apply r _ (Function.rightInverse_surjInv hr_surj) _ σ) }
  -- `galCharToHecke` agrees under inflation via `algEquivRestrictNormalHom_ideleClassArtinMap`.
  have hchar_eq (ρ : Gal(fixedField D / fixedField C) →* ℂˣ) :
      New.Tower.galCharToHecke (fixedField C) (fixedField D) ρ =
        New.Tower.galCharToHecke (fixedField C) L (ρ.comp r) := by
    ext c
    simp only [New.Tower.galCharToHecke_apply, MonoidHom.comp_apply, r,
      algEquivRestrictNormalHom_ideleClassArtinMap]
  have hord_eq (ρ : Gal(fixedField D / fixedField C) →* ℂˣ) :
      ordHecke ρ s₀ = ordHecke (ρ.comp r) s₀ := by
    unfold ordHecke
    have hfun : New.Tower.heckeLContinued (New.Tower.galCharToHecke (fixedField C) (fixedField D) ρ)
          (New.Tower.galCharToHecke_isFiniteOrder (fixedField C) (fixedField D) ρ) =
        New.Tower.heckeLContinued (New.Tower.galCharToHecke (fixedField C) L (ρ.comp r))
          (New.Tower.galCharToHecke_isFiniteOrder (fixedField C) L (ρ.comp r)) := by
      congr 1
      exact hchar_eq ρ
    rw [hfun]
  dsimp only
  rw [ordZeta_eq_sum_ordHecke (F := fixedField C) (E := fixedField D) s₀]
  rw [← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter fun ψ : Gal(L / fixedField C) →* ℂˣ ↦
      F ≤ (ψ.comp eC.toMonoidHom).ker)
      (p := fun ψ : Gal(L / fixedField C) →* ℂˣ ↦ F ≤ (ψ.comp eC.toMonoidHom).ker)
      (fun _ ↦ by simp)]
  exact Fintype.sum_equiv equivChar _ _ fun ρ ↦ hord_eq ρ

end CyclicInflation

/-! ### Part 3: Heilbronn–Aramata–Brauer positivity theorem -/

section Positivity

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- **Heilbronn–Aramata–Brauer Order Inequality (every `s₀ : ℂ`, including `s₀ = 1`):**
for any finite Galois extension `L / K` of number fields and every `s₀ : ℂ`,
`ordZeta K s₀ ≤ ordZeta L s₀`. -/
theorem ordZeta_le_of_isGalois (s₀ : ℂ) :
    ordZeta K s₀ ≤ ordZeta L s₀ := by
  classical
  let G := Gal(L/K)
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let cycSub : Finset (Subgroup G) := Finset.univ.filter fun C : Subgroup G ↦ IsCyclic C
  -- Step 1: Rewrite `|G| * ordZeta K s₀` by unfolding `D.artinCoeff` and swapping sums over `D ≤ C`.
  have hK_id : ((Nat.card G : ℤ) * ordZeta K s₀ : ℂ) =
      ∑ C ∈ cycSub,
        ∑ D ∈ Finset.univ.filter (fun D : Subgroup G ↦ D ≤ C),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           ((μ (D.relIndex C) * (Nat.card D : ℤ) * ordZeta (fixedField D) s₀ : ℤ) : ℂ)) := by
    have hZ := card_mul_ordZeta_eq_sum K L s₀
    have hZ_C : ((Nat.card G : ℤ) * ordZeta K s₀ : ℂ) =
        ∑ D : Subgroup G,
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           ((D.artinCoeff * (Nat.card D : ℤ) * ordZeta (fixedField D) s₀ : ℤ) : ℂ)) := by
      have := congrArg (Int.cast (R := ℂ)) hZ
      push_cast at this ⊢
      exact this
    rw [hZ_C]
    have hunfold (D : Subgroup G) :
        D.artinCoeff =
          ∑ C ∈ Finset.univ.filter (fun C : Subgroup G ↦ IsCyclic C ∧ D ≤ C), μ (D.relIndex C) := by
      rw [Subgroup.artinCoeff_def]
      exact finsum_cond_eq_sum_of_cond_iff _ (by simp)
    have hstep (D : Subgroup G) :
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         ((D.artinCoeff * (Nat.card D : ℤ) * ordZeta (fixedField D) s₀ : ℤ) : ℂ)) =
        ∑ C ∈ Finset.univ.filter (fun C : Subgroup G ↦ IsCyclic C ∧ D ≤ C),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           ((μ (D.relIndex C) * (Nat.card D : ℤ) * ordZeta (fixedField D) s₀ : ℤ) : ℂ)) := by
      let _ : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
      rw [hunfold D, Finset.sum_mul, Finset.sum_mul, Int.cast_sum]
    rw [Finset.sum_congr rfl fun D _ ↦ hstep D]
    refine Finset.sum_comm' (t' := cycSub)
      (s' := fun C ↦ Finset.univ.filter (fun D : Subgroup G ↦ D ≤ C)) ?_
    intro D C
    simp only [cycSub, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  -- Step 2: Evaluate each cyclic-subgroup `C` slice using inflation + Ramanujan sum.
  have hC_slice (C : Subgroup G) (hC : C ∈ cycSub) :
      letI : IsCyclic C := (Finset.mem_filter.mp hC).2
      letI : Fintype C := Fintype.ofFinite C
      letI : NumberField (fixedField C) := NumberField.of_intermediateField (fixedField C)
      letI : IsAbelianGalois (fixedField C) L := isAbelianGalois_of_isCyclic C
      let eC := subgroupEquivAlgEquiv C
      (∑ D ∈ Finset.univ.filter (fun D : Subgroup G ↦ D ≤ C),
        (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
         ((μ (D.relIndex C) * (Nat.card D : ℤ) * ordZeta (fixedField D) s₀ : ℤ) : ℂ))) =
      ∑ g ∈ Finset.univ.filter (fun g : C ↦ Subgroup.zpowers g = ⊤),
        ∑ ψ : Gal(L / fixedField C) →* ℂˣ,
          (ordHecke ψ s₀ : ℂ) * ((ψ (eC g) : ℂˣ) : ℂ) := by
    let _ : IsCyclic C := (Finset.mem_filter.mp hC).2
    let _ : Fintype C := Fintype.ofFinite C
    let _ : Fintype (Subgroup C) := Fintype.ofFinite (Subgroup C)
    let _ : NumberField (fixedField C) := NumberField.of_intermediateField (fixedField C)
    let _ : IsAbelianGalois (fixedField C) L := isAbelianGalois_of_isCyclic C
    let eC := subgroupEquivAlgEquiv C
    -- Biject `{D ≤ C}` with `Subgroup C` via `F ↦ F.map C.subtype`.
    have hbij :
        (∑ D ∈ Finset.univ.filter (fun D : Subgroup G ↦ D ≤ C),
          (letI : NumberField (fixedField D) := NumberField.of_intermediateField (fixedField D)
           ((μ (D.relIndex C) * (Nat.card D : ℤ) * ordZeta (fixedField D) s₀ : ℤ) : ℂ))) =
        ∑ F : Subgroup C,
          (letI : NumberField (fixedField (F.map C.subtype)) :=
            NumberField.of_intermediateField (fixedField (F.map C.subtype))
           ((μ F.index * (Nat.card F : ℤ) *
              ordZeta (fixedField (F.map C.subtype)) s₀ : ℤ) : ℂ)) := by
      symm
      refine Finset.sum_bij (fun F _ ↦ F.map C.subtype) ?_ ?_ ?_ ?_
      · intro F _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.map_subtype_le F⟩
      · intro F₁ _ F₂ _ h
        exact Subgroup.map_injective C.subtype_injective h
      · intro D hD
        refine ⟨D.subgroupOf C, Finset.mem_univ _,
          Subgroup.map_subgroupOf_eq_of_le (Finset.mem_filter.mp hD).2⟩
      · intro F _
        let _ : NumberField (fixedField (F.map C.subtype)) :=
          NumberField.of_intermediateField (fixedField (F.map C.subtype))
        have hrel : (F.map C.subtype).relIndex C = F.index := by
          have h := Subgroup.relIndex_map_map_of_injective F ⊤ C.subtype_injective
          rw [Subgroup.map_top, C.range_subtype, Subgroup.relIndex_top_right] at h
          exact h
        have hcard : Nat.card (F.map C.subtype) = Nat.card F :=
          (Nat.card_congr (Subgroup.equivMapOfInjective F C.subtype C.subtype_injective).toEquiv).symm
        rw [hrel, hcard]
    rw [hbij]
    have hsub (F : Subgroup C) :
        (letI : NumberField (fixedField (F.map C.subtype)) :=
          NumberField.of_intermediateField (fixedField (F.map C.subtype))
         ((μ F.index * (Nat.card F : ℤ) *
            ordZeta (fixedField (F.map C.subtype)) s₀ : ℤ) : ℂ)) =
        ∑ ψ : Gal(L / fixedField C) →* ℂˣ,
          (ordHecke ψ s₀ : ℂ) *
            if F ≤ (ψ.comp eC.toMonoidHom).ker then ((μ F.index * (Nat.card F : ℤ) : ℤ) : ℂ)
            else 0 := by
      let _ : NumberField (fixedField (F.map C.subtype)) :=
        NumberField.of_intermediateField (fixedField (F.map C.subtype))
      rw [ordZeta_fixedField_eq_sum_ordHecke_of_le C F s₀]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun F _ ↦ hsub F, Finset.sum_comm]
    have hram (ψ : Gal(L / fixedField C) →* ℂˣ) :
        (∑ F : Subgroup C, (ordHecke ψ s₀ : ℂ) *
          if F ≤ (ψ.comp eC.toMonoidHom).ker then ((μ F.index * (Nat.card F : ℤ) : ℤ) : ℂ)
          else 0) =
        ∑ g ∈ Finset.univ.filter (fun g : C ↦ Subgroup.zpowers g = ⊤),
          (ordHecke ψ s₀ : ℂ) * ((ψ (eC g) : ℂˣ) : ℂ) := by
      rw [← Finset.mul_sum, sum_moebius_mul_card_of_le_ker (ψ.comp eC.toMonoidHom),
        Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl fun ψ _ ↦ hram ψ, Finset.sum_comm]
  -- Step 3: Express `|G| * ordZeta L s₀` over the exact same `(C, g, ψ)` index set.
  have hL_id : ((Nat.card G : ℤ) * ordZeta L s₀ : ℂ) =
      ∑ C ∈ cycSub.attach,
        (letI : IsCyclic C.1 := (Finset.mem_filter.mp C.2).2
         letI : Fintype C.1 := Fintype.ofFinite C.1
         letI : NumberField (fixedField C.1) := NumberField.of_intermediateField (fixedField C.1)
         letI : IsAbelianGalois (fixedField C.1) L := isAbelianGalois_of_isCyclic C.1
         ∑ _g ∈ Finset.univ.filter (fun g : C.1 ↦ Subgroup.zpowers g = ⊤),
           ∑ ψ : Gal(L / fixedField C.1) →* ℂˣ, (ordHecke ψ s₀ : ℂ)) := by
    have hcard_part :
        (Nat.card G : ℂ) =
          ∑ C ∈ cycSub.attach,
            (letI : Fintype C.1 := Fintype.ofFinite C.1
             ((Finset.univ.filter (fun g : C.1 ↦ Subgroup.zpowers g = ⊤)).card : ℂ)) := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := fun g : G ↦ Subgroup.zpowers g) (t := cycSub)
          (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers g⟩),
        Nat.cast_sum, ← Finset.sum_attach cycSub]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      let _ : Fintype C.1 := Fintype.ofFinite C.1
      congr 1
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨g, hg⟩ ↦ ⟨⟨g, by
            rw [← hg]; exact Subgroup.mem_zpowers g⟩, by
            rw [eq_top_iff]
            rintro ⟨x, hx⟩ _
            rw [← hg] at hx
            obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
            exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext rfl⟩⟩
          invFun := fun ⟨⟨g, hgC⟩, htop⟩ ↦ ⟨g, by
            apply le_antisymm
            · exact Subgroup.zpowers_le.mpr hgC
            · intro x hx
              have hx' : (⟨x, hx⟩ : C.1) ∈ Subgroup.zpowers (⟨g, hgC⟩ : C.1) := by
                rw [htop]; trivial
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx'
              exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩⟩
          left_inv := fun ⟨g, _⟩ ↦ Subtype.ext rfl
          right_inv := fun ⟨⟨g, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext rfl) }
    push_cast
    rw [hcard_part, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    let _ : IsCyclic C.1 := (Finset.mem_filter.mp C.2).2
    let _ : Fintype C.1 := Fintype.ofFinite C.1
    let _ : NumberField (fixedField C.1) := NumberField.of_intermediateField (fixedField C.1)
    let _ : IsAbelianGalois (fixedField C.1) L := isAbelianGalois_of_isCyclic C.1
    rw [Finset.sum_const, nsmul_eq_mul, ← Int.cast_sum,
      ← ordZeta_eq_sum_ordHecke (F := fixedField C.1) (E := L) s₀]
  -- Step 4: Subtract and take real parts; every term `(ordHecke ψ s₀) * (1 - Re(ψ(eC g))) ≥ 0`.
  have hdiff_C :
      ((Nat.card G : ℤ) * (ordZeta L s₀ - ordZeta K s₀) : ℂ) =
        ∑ C ∈ cycSub.attach,
          (letI : IsCyclic C.1 := (Finset.mem_filter.mp C.2).2
           letI : Fintype C.1 := Fintype.ofFinite C.1
           letI : NumberField (fixedField C.1) := NumberField.of_intermediateField (fixedField C.1)
           letI : IsAbelianGalois (fixedField C.1) L := isAbelianGalois_of_isCyclic C.1
           let eC := subgroupEquivAlgEquiv C.1
           ∑ g ∈ Finset.univ.filter (fun g : C.1 ↦ Subgroup.zpowers g = ⊤),
             ∑ ψ : Gal(L / fixedField C.1) →* ℂˣ,
               (ordHecke ψ s₀ : ℂ) * (1 - ((ψ (eC g) : ℂˣ) : ℂ))) := by
    have hsub : ((Nat.card G : ℤ) * (ordZeta L s₀ - ordZeta K s₀) : ℂ) =
        ((Nat.card G : ℤ) * ordZeta L s₀ : ℂ) - ((Nat.card G : ℤ) * ordZeta K s₀ : ℂ) := by
      push_cast; ring
    rw [hsub, hL_id, hK_id, ← Finset.sum_attach cycSub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    let _ : IsCyclic C.1 := (Finset.mem_filter.mp C.2).2
    let _ : Fintype C.1 := Fintype.ofFinite C.1
    let _ : NumberField (fixedField C.1) := NumberField.of_intermediateField (fixedField C.1)
    let _ : IsAbelianGalois (fixedField C.1) L := isAbelianGalois_of_isCyclic C.1
    rw [hC_slice C.1 C.2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ψ _ ↦ by ring
  have hre := congrArg Complex.re hdiff_C
  have hre_nonneg : 0 ≤ (((Nat.card G : ℤ) * (ordZeta L s₀ - ordZeta K s₀) : ℂ)).re := by
    rw [hre, Complex.re_sum]
    refine Finset.sum_nonneg fun C _ ↦ ?_
    let _ : IsCyclic C.1 := (Finset.mem_filter.mp C.2).2
    let _ : Fintype C.1 := Fintype.ofFinite C.1
    let _ : NumberField (fixedField C.1) := NumberField.of_intermediateField (fixedField C.1)
    let _ : IsAbelianGalois (fixedField C.1) L := isAbelianGalois_of_isCyclic C.1
    let eC := subgroupEquivAlgEquiv C.1
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ψ _ ↦ ?_
    have hmul_re : ((ordHecke ψ s₀ : ℂ) * (1 - ((ψ (eC g) : ℂˣ) : ℂ))).re =
        (ordHecke ψ s₀ : ℝ) * (1 - ((ψ (eC g) : ℂˣ) : ℂ).re) := by
      simp [Complex.mul_re]
    rw [hmul_re]
    by_cases hψ : ψ = 1
    · subst hψ
      simp
    · refine mul_nonneg (by exact_mod_cast ordHecke_nonneg_of_ne_one hψ s₀) ?_
      have hpow : ((ψ (eC g) : ℂˣ) : ℂ) ^ Nat.card C.1 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, pow_card_eq_one', map_one,
          map_one, Units.val_one]
      have hnorm : ‖((ψ (eC g) : ℂˣ) : ℂ)‖ = 1 := by
        have hnp : ‖((ψ (eC g) : ℂˣ) : ℂ)‖ ^ Nat.card C.1 = 1 := by
          rw [← norm_pow, hpow, norm_one]
        have hn0 : 0 ≤ ‖((ψ (eC g) : ℂˣ) : ℂ)‖ := norm_nonneg _
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_one₀ hn0 hlt Nat.card_pos.ne').ne hnp
        · exact (one_lt_pow₀ hgt Nat.card_pos.ne').ne' hnp
      have hre_le : ((ψ (eC g) : ℂˣ) : ℂ).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq hnorm
      linarith
  have hre_lhs : (((Nat.card G : ℤ) * (ordZeta L s₀ - ordZeta K s₀) : ℂ)).re =
      (Nat.card G : ℝ) * ((ordZeta L s₀ - ordZeta K s₀ : ℤ) : ℝ) := by
    push_cast
    simp [Complex.mul_re]
  rw [hre_lhs] at hre_nonneg
  have hGpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hdiff_nonneg : (0 : ℝ) ≤ ((ordZeta L s₀ - ordZeta K s₀ : ℤ) : ℝ) :=
    nonneg_of_mul_nonneg_right hre_nonneg hGpos
  have hdiffZ : (0 : ℤ) ≤ ordZeta L s₀ - ordZeta K s₀ := by exact_mod_cast hdiff_nonneg
  linarith

/-- **Meromorphic order inequality (for all `s₀ : ℂ`, including `s₀ = 1`):**
for any finite Galois extension `L / K` of number fields,
`meromorphicOrderAt (dedekindZetaC K) s₀ ≤ meromorphicOrderAt (dedekindZetaC L) s₀`. -/
theorem meromorphicOrderAt_dedekindZetaC_le (s₀ : ℂ) :
    meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC K) s₀ ≤
      meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC L) s₀ := by
  rw [← coe_ordZeta K s₀, ← coe_ordZeta L s₀]
  exact WithTop.coe_le_coe.mpr (ordZeta_le_of_isGalois K L s₀)

/-- Away from `s₀ = 1`, `analyticOrderNatAt (dedekindZetaC K) s₀ ≤ analyticOrderNatAt (dedekindZetaC L) s₀`. -/
theorem analyticOrderNatAt_dedekindZetaC_le {s₀ : ℂ} (hs₀ : s₀ ≠ 1) :
    analyticOrderNatAt (TauCeti.LFunctions.dedekindZetaC K) s₀ ≤
      analyticOrderNatAt (TauCeti.LFunctions.dedekindZetaC L) s₀ := by
  have hle := meromorphicOrderAt_dedekindZetaC_le K L s₀
  have hK_an : AnalyticAt ℂ (TauCeti.LFunctions.dedekindZetaC K) s₀ :=
    TauCeti.LFunctions.analyticAt_dedekindZetaC K hs₀
  have hL_an : AnalyticAt ℂ (TauCeti.LFunctions.dedekindZetaC L) s₀ :=
    TauCeti.LFunctions.analyticAt_dedekindZetaC L hs₀
  have hK_eq : meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC K) s₀ =
      ((analyticOrderNatAt (TauCeti.LFunctions.dedekindZetaC K) s₀ : ℤ) : WithTop ℤ) := by
    rw [hK_an.meromorphicOrderAt_eq]
    have hne : analyticOrderAt (TauCeti.LFunctions.dedekindZetaC K) s₀ ≠ ⊤ := by
      intro h
      have htop := TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_ne_top K s₀
      rw [hK_an.meromorphicOrderAt_eq, h] at htop
      exact htop rfl
    rw [← ENat.natCast_toNat hne]
    rfl
  have hL_eq : meromorphicOrderAt (TauCeti.LFunctions.dedekindZetaC L) s₀ =
      ((analyticOrderNatAt (TauCeti.LFunctions.dedekindZetaC L) s₀ : ℤ) : WithTop ℤ) := by
    rw [hL_an.meromorphicOrderAt_eq]
    have hne : analyticOrderAt (TauCeti.LFunctions.dedekindZetaC L) s₀ ≠ ⊤ := by
      intro h
      have htop := TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_ne_top L s₀
      rw [hL_an.meromorphicOrderAt_eq, h] at htop
      exact htop rfl
    rw [← ENat.natCast_toNat hne]
    rfl
  rw [hK_eq, hL_eq] at hle
  exact_mod_cast WithTop.coe_le_coe.mp hle

end Positivity

end Lib.AramataBrauer
