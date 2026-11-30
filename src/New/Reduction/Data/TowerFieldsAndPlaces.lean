module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
public import Lib.General.NumberTheory.CMFields
public import Lib.General.NumberTheory.EmbeddingsAndDifferent
public import Lib.General.Algebra.AdicCompletion
public import Lib.CM.Polarization
public import New.Analytic.Defs
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
# Tower Parameters, CM Field Tower `E_W = L · M'(ζ_{q₁})`, Infinite Places, and Roots of Unity

Defines `New.Tower.Parameters` (totally real base field `F`, abelian Galois `M'/F`, admissible modulus
`q₀` obeying `(Q*)`, totally positive `δ ∈ FamilyD F M' q₀`, fixed base embedding
`baseEmb : CyclotomicField q₀ M' →+* ℂ`, and parameter-only constants), constructs the CM field
tower `L = F(√-δ)`, `L₀ = M'(√-δ)`, `M'' = M'(ζ_{q₀})`, `N_s = M''(ζ_{q₁})`, `E_s = N_s(√-δ)`, and
proves:
- `IsCMField (P.E s)` and `HasPrimitiveRoot5040 (P.E s)` (without assuming `E_s / ℚ` is abelian);
- canonical `CMType (P.E s)` and bijection `placeEquivEmbN : P.Φ s ≃ (P.N s →+* ℂ)`;
- `finrank_N_over_M''`, `numInfPlaces_E`, `card_aPlaces_eq_towerDeg`, `card_conjPlaces_eq_towerDeg`,
  and free transitive `towerGal`-torsor action on `aPlaces` and `conjPlaces`;
- `exists_zeta_pow_eq` (`μ(E_s) = μ_{q₁}`), `norm_zeta_eq_one` (`N_{E_s/L}(ζ_{q₁}) = 1`),
  `prod_phi_eq_norm`;
- `conductor_mem_differentIdeal`, `two_pow_le_rootDiscr`, `rootDiscr_le_absDiscBase_mul_q₁`;
- `ellDelta_pow_ne_neg_one`, `splits_in_L_of_dvd_q₁`, `thirteen_le_of_not_dvd_q₀`;
- `E_gal`, `frobAt`, `isCrossing`, `crossingExponents`, and `partnerPlace`.
-/

@[expose] public section

noncomputable section

namespace New.Tower

open NumberField Polynomial IsCyclotomicExtension InfinitePlace IsAlgClosed cyclotomic
  NeZero Algebra Complex Finset
open scoped Pointwise IntermediateField nonZeroDivisors

/-! ### Tower degree helpers `l₀` and `towerDeg` -/

/-- The number `l₀`: for `s ≥ 1`, the least power of `3` above `27 s`. -/
def l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

lemma mul_lt_l₀ (s : ℕ) : 27 * s < l₀ s := by
  have h_log : s < 3 ^ (Nat.log 3 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  rw [l₀, pow_add] at *
  omega

lemma l₀_le_mul {s : ℕ} (hs : s ≠ 0) : l₀ s ≤ 81 * s := by
  have h_log : 3 ^ Nat.log 3 s ≤ s := Nat.pow_log_le_self 3 hs
  rw [l₀, pow_add]
  omega

/-- The ratio `q₁ / q₀ = 3 l₀ 2 ^ s = 3 ^ (⌊log₃ s⌋ + 5) * 2 ^ s`. -/
def towerDeg (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 5) * 2 ^ s
  deriving NeZero

lemma towerDeg_eq (s : ℕ) : towerDeg s = 3 * l₀ s * 2 ^ s := by
  rw [towerDeg, l₀, ← pow_succ']

/-- If the prime `p` divides `N`, then substituting `X ^ (p ^ k)` in `cyclotomic N` gives
`cyclotomic (N * p ^ k)` over any commutative ring `R`. -/
lemma expand_pow_cyclotomic {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (k : ℕ) (R : Type*)
    [CommRing R] : expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', expand_mul, ih, cyclotomic_expand_eq_cyclotomic hp (hpN.mul_right _)]
    ring_nf

/-! ### Auxiliary algebraic lemmas -/

/-- The modulus `2 · ∞` of a number field `F`: finite part `(2)` and all real infinite places. -/
def twoInfModulus (F : Type) [Field F] [NumberField F] :
    TauCeti.GlobalNumberFields.Modulus F where
  finitePart := Ideal.span {(2 : 𝓞 F)}
  finitePart_ne_bot := mt Ideal.span_singleton_eq_bot.1 two_ne_zero
  infinitePart := (TauCeti.GlobalNumberFields.narrowModulus F).infinitePart

/-- For any number field `K`, the positive integer `|disc K|` lies in `differentIdeal ℤ (𝓞 K)`. -/
lemma natAbs_discr_mem_differentIdeal (K : Type*) [Field K] [NumberField K] :
    ((NumberField.discr K).natAbs : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) := by
  rw [← NumberField.absNorm_differentIdeal K (𝓞 K)]
  exact Ideal.absNorm_mem (differentIdeal ℤ (𝓞 K))

/-- Monotonicity of root discriminant in a tower of number fields `K / F`:
`rootDiscr F ≤ rootDiscr K`. -/
lemma rootDiscr_le_of_algebra (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] : NumberField.rootDiscr F ≤ NumberField.rootDiscr K := by
  have hdiff : differentIdeal (𝓞 F) (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  have hnorm_pos : 1 ≤ Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) :=
    Nat.one_le_iff_ne_zero.2 ((Ideal.absNorm_eq_zero_iff).not.2 hdiff)
  have hdvd : (NumberField.discr F).natAbs ^ Module.finrank F K ≤ (NumberField.discr K).natAbs := by
    rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)]
    exact Nat.le_mul_of_pos_left _ hnorm_pos
  have hdvdR : (|(NumberField.discr F : ℝ)|) ^ Module.finrank F K ≤ |(NumberField.discr K : ℝ)| := by
    have h1 : ((NumberField.discr F).natAbs : ℝ) ^ Module.finrank F K ≤
        ((NumberField.discr K).natAbs : ℝ) := by exact_mod_cast hdvd
    simpa [Int.cast_abs] using h1
  have hdeg : Module.finrank ℚ K = Module.finrank ℚ F * Module.finrank F K :=
    (Module.finrank_mul_finrank ℚ F K).symm
  have hposK : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hposFK : (0 : ℝ) < Module.finrank F K := by exact_mod_cast Module.finrank_pos (R := F) (M := K)
  rw [NumberField.rootDiscr_def, NumberField.rootDiscr_def, Int.cast_abs, Int.cast_abs]
  have h_eq : (|(NumberField.discr F : ℝ)|) ^ ((Module.finrank ℚ F : ℝ)⁻¹) =
      ((|(NumberField.discr F : ℝ)|) ^ Module.finrank F K) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), hdeg, Nat.cast_mul,
      mul_inv, mul_comm (Module.finrank ℚ F : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hposFK.ne',
      one_mul]
  rw [h_eq]
  exact Real.rpow_le_rpow (by positivity) hdvdR (inv_nonneg.2 hposK.le)

/-- Dedekind modular law for a normal subgroup `H_B`: if `H_B ≤ H₀ ≤ H_G ⊔ H_B` with `H_B.Normal`,
then `(H_G ⊓ H₀) ⊔ H_B = H₀`. -/
lemma subgroup_sup_inf_eq_of_le_sup {G : Type*} [Group G] {H_G H₀ H_B : Subgroup G}
    [H_B.Normal] (hB0 : H_B ≤ H₀) (h0 : H₀ ≤ H_G ⊔ H_B) :
    (H_G ⊓ H₀) ⊔ H_B = H₀ := by
  refine le_antisymm (sup_le inf_le_right hB0) fun x hx ↦ ?_
  have hmem : x ∈ ((H_G : Set G) * (H_B : Set G)) := by
    rw [← Subgroup.mul_normal H_G H_B]
    exact h0 hx
  rcases Set.mem_mul.1 hmem with ⟨g, hg, b, hb, rfl⟩
  have hg0 : g ∈ H₀ := by
    have : g * b * b⁻¹ ∈ H₀ := mul_mem hx (inv_mem (hB0 hb))
    simpa using this
  exact mul_mem (Subgroup.mem_sup_left ⟨hg, hg0⟩) (Subgroup.mem_sup_right hb)

section GaloisDiamond

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Pull an intermediate field `K` of `Ω / k` down to an intermediate field of `L / k`. -/
private def pullToSubfield {L : IntermediateField k Ω} (K : IntermediateField k Ω) :
    IntermediateField k L where
  carrier := {x : L | (x : Ω) ∈ K}
  mul_mem' := fun ha hb ↦ K.mul_mem ha hb
  one_mem' := K.one_mem
  add_mem' := fun ha hb ↦ K.add_mem ha hb
  zero_mem' := K.zero_mem
  inv_mem' := fun _ ha ↦ K.inv_mem ha
  algebraMap_mem' := fun r ↦ K.algebraMap_mem r

private def pullToSubfieldEquiv {L : IntermediateField k Ω} (K : IntermediateField k Ω)
    (hKL : K ≤ L) : pullToSubfield (L := L) K ≃ₐ[k] K where
  toFun := fun x ↦ ⟨x.1.1, x.2⟩
  invFun := fun x ↦ ⟨⟨x.1, hKL x.2⟩, x.2⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_mul' := fun _ _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  commutes' := fun _ ↦ rfl

private lemma pullToSubfield_sup {L : IntermediateField k Ω} {A B : IntermediateField k Ω}
    (hAL : A ≤ L) (hBL : B ≤ L) :
    pullToSubfield (L := L) (A ⊔ B) =
      pullToSubfield (L := L) A ⊔ pullToSubfield (L := L) B := by
  refine le_antisymm ?_ (sup_le (fun x hx ↦ (le_sup_left : A ≤ A ⊔ B) hx)
    (fun x hx ↦ (le_sup_right : B ≤ A ⊔ B) hx))
  intro x hx
  have hle : A ⊔ B ≤ IntermediateField.map L.val
      (pullToSubfield (L := L) A ⊔ pullToSubfield (L := L) B) :=
    sup_le
      (fun y hy ↦ ⟨⟨y, hAL hy⟩, (le_sup_left : pullToSubfield (L := L) A ≤ _) hy, rfl⟩)
      (fun y hy ↦ ⟨⟨y, hBL hy⟩, (le_sup_right : pullToSubfield (L := L) B ≤ _) hy, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := hle hx
  have : y = x := Subtype.ext hyx
  rwa [← this]

private lemma normal_fixingSubgroup_of_normal {L : Type*} [Field L] [Algebra k L]
    (B' : IntermediateField k L) [Normal k B'] :
    B'.fixingSubgroup.Normal := by
  rw [← B'.restrictNormalHom_ker]
  exact MonoidHom.normal_ker _

private lemma fixingSubgroup_inf_eq_sup {L : Type*} [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] (A' B' : IntermediateField k L) :
    (A' ⊓ B').fixingSubgroup = A'.fixingSubgroup ⊔ B'.fixingSubgroup := by
  have h := (IsGalois.intermediateFieldEquivSubgroup (F := k) (E := L)).map_inf A' B'
  exact congrArg OrderDual.ofDual h

private lemma fixingSubgroup_sup_eq_inf {L : Type*} [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] (A' B' : IntermediateField k L) :
    (A' ⊔ B').fixingSubgroup = A'.fixingSubgroup ⊓ B'.fixingSubgroup := by
  have h := (IsGalois.intermediateFieldEquivSubgroup (F := k) (E := L)).map_sup A' B'
  exact congrArg OrderDual.ofDual h

/-- Compositum intersection lemma: if `G, B` are finite normal intermediate fields of an algebraic
extension `Ω / k` (`CharZero k`) with `K₀ ≤ B` and `G ⊓ B ≤ K₀`, then `(G ⊔ K₀) ⊓ B = K₀`. -/
lemma sup_inf_eq_of_inf_le [CharZero k] [Algebra.IsAlgebraic k Ω]
    {G K₀ B : IntermediateField k Ω} [FiniteDimensional k G] [FiniteDimensional k B]
    [Normal k G] [Normal k B] (hK₀B : K₀ ≤ B) (hinf : G ⊓ B ≤ K₀) :
    (G ⊔ K₀) ⊓ B = K₀ := by
  let L : IntermediateField k Ω := G ⊔ B
  have hL_fin : FiniteDimensional k L := inferInstance
  have hL_norm : Normal k L := inferInstance
  have hL_gal : IsGalois k L := {}
  let G' : IntermediateField k L := pullToSubfield (L := L) G
  let B' : IntermediateField k L := pullToSubfield (L := L) B
  let K₀' : IntermediateField k L := pullToSubfield (L := L) K₀
  have hB'_norm : Normal k B' := Normal.of_algEquiv (pullToSubfieldEquiv B le_sup_right).symm
  have hB'_fix_norm : B'.fixingSubgroup.Normal := normal_fixingSubgroup_of_normal B'
  have hK₀'_le_B' : K₀' ≤ B' := fun _ hx ↦ hK₀B hx
  have hGB'_le_K₀' : G' ⊓ B' ≤ K₀' := fun _ hx ↦ hinf hx
  have hB_le_0 : B'.fixingSubgroup ≤ K₀'.fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone hK₀'_le_B'
  have h0_le_sup : K₀'.fixingSubgroup ≤ G'.fixingSubgroup ⊔ B'.fixingSubgroup := by
    rw [← fixingSubgroup_inf_eq_sup G' B']
    exact IntermediateField.fixingSubgroup_antitone hGB'_le_K₀'
  have hsub : (G'.fixingSubgroup ⊓ K₀'.fixingSubgroup) ⊔ B'.fixingSubgroup = K₀'.fixingSubgroup :=
    subgroup_sup_inf_eq_of_le_sup hB_le_0 h0_le_sup
  have hfield : (G' ⊔ K₀') ⊓ B' = K₀' := by
    apply (IsGalois.intermediateFieldEquivSubgroup (F := k) (E := L)).injective
    apply OrderDual.ofDual.injective
    change ((G' ⊔ K₀') ⊓ B').fixingSubgroup = K₀'.fixingSubgroup
    rw [fixingSubgroup_inf_eq_sup, fixingSubgroup_sup_eq_inf]
    exact hsub
  refine le_antisymm (fun x hx ↦ ?_) (le_inf le_sup_right hK₀B)
  have hxL : x ∈ L := (le_sup_right : B ≤ G ⊔ B) hx.2
  have hxGK' : (⟨x, hxL⟩ : L) ∈ G' ⊔ K₀' := by
    rw [← pullToSubfield_sup le_sup_left (hK₀B.trans le_sup_right)]
    exact hx.1
  have hxmem : (⟨x, hxL⟩ : L) ∈ (G' ⊔ K₀') ⊓ B' := ⟨hxGK', hx.2⟩
  rw [hfield] at hxmem
  exact hxmem

/-- Galois diamond degree formula: if `A, B` are finite intermediate fields of a normal algebraic
extension `Ω / k` (`CharZero k`) with `B` normal over `k`, then
`Module.finrank k (A ⊔ B) * Module.finrank k (A ⊓ B) = Module.finrank k A * Module.finrank k B`. -/
lemma finrank_sup_mul_finrank_inf [CharZero k] [Normal k Ω]
    {A B : IntermediateField k Ω} [FiniteDimensional k A] [FiniteDimensional k B]
    [Normal k B] :
    Module.finrank k (A ⊔ B : IntermediateField k Ω) *
        Module.finrank k (A ⊓ B : IntermediateField k Ω) =
      Module.finrank k A * Module.finrank k B := by
  let G : IntermediateField k Ω := IntermediateField.normalClosure k A Ω
  have hG_fin : FiniteDimensional k G := normalClosure.is_finiteDimensional k A Ω
  have hG_norm : Normal k G := normalClosure.normal k A Ω
  let L : IntermediateField k Ω := G ⊔ B
  have hL_fin : FiniteDimensional k L := inferInstance
  have hL_norm : Normal k L := inferInstance
  have hL_gal : IsGalois k L := {}
  have hAL : A ≤ L := (IntermediateField.le_normalClosure A).trans le_sup_left
  have hBL : B ≤ L := le_sup_right
  have h_fin_pull (K : IntermediateField k Ω) (hKL : K ≤ L) :
      Module.finrank k (pullToSubfield (L := L) K) = Module.finrank k K :=
    (pullToSubfieldEquiv K hKL).toLinearEquiv.finrank_eq
  let A' : IntermediateField k L := pullToSubfield (L := L) A
  let B' : IntermediateField k L := pullToSubfield (L := L) B
  have hsup_eq : pullToSubfield (L := L) (A ⊔ B) = A' ⊔ B' := pullToSubfield_sup hAL hBL
  have hinf_eq : pullToSubfield (L := L) (A ⊓ B) = A' ⊓ B' := rfl
  have hB'_norm : Normal k B' := Normal.of_algEquiv (pullToSubfieldEquiv B hBL).symm
  have hHB_norm : B'.fixingSubgroup.Normal := normal_fixingSubgroup_of_normal B'
  have hcard_mul (K' : IntermediateField k L) :
      Module.finrank k K' * Nat.card K'.fixingSubgroup = Module.finrank k L := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank, Module.finrank_mul_finrank]
  have hcard_iso : Nat.card (A'.fixingSubgroup ⧸ B'.fixingSubgroup.subgroupOf A'.fixingSubgroup) =
      Nat.card ((A'.fixingSubgroup ⊔ B'.fixingSubgroup : Subgroup _) ⧸
        B'.fixingSubgroup.subgroupOf (A'.fixingSubgroup ⊔ B'.fixingSubgroup)) :=
    Nat.card_congr
      (QuotientGroup.quotientInfEquivProdNormalQuotient A'.fixingSubgroup B'.fixingSubgroup).toEquiv
  have hrel1 : Nat.card (A'.fixingSubgroup ⊓ B'.fixingSubgroup : Subgroup _) *
      Nat.card (A'.fixingSubgroup ⧸ B'.fixingSubgroup.subgroupOf A'.fixingSubgroup) =
      Nat.card A'.fixingSubgroup := by
    have h1 := Subgroup.card_mul_index (B'.fixingSubgroup.subgroupOf A'.fixingSubgroup)
    have h2 : Nat.card (B'.fixingSubgroup.subgroupOf A'.fixingSubgroup) =
        Nat.card (A'.fixingSubgroup ⊓ B'.fixingSubgroup : Subgroup _) :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← h2]
    simpa [Subgroup.index] using h1
  have hrel2 : Nat.card B'.fixingSubgroup *
      Nat.card ((A'.fixingSubgroup ⊔ B'.fixingSubgroup : Subgroup _) ⧸
        B'.fixingSubgroup.subgroupOf (A'.fixingSubgroup ⊔ B'.fixingSubgroup)) =
      Nat.card (A'.fixingSubgroup ⊔ B'.fixingSubgroup : Subgroup _) := by
    have h1 := Subgroup.card_mul_index
      (B'.fixingSubgroup.subgroupOf (A'.fixingSubgroup ⊔ B'.fixingSubgroup))
    have h2 : Nat.card (B'.fixingSubgroup.subgroupOf (A'.fixingSubgroup ⊔ B'.fixingSubgroup)) =
        Nat.card B'.fixingSubgroup :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, Subgroup.mem_sup_right x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← h2]
    simpa [Subgroup.index] using h1
  have hprod_card : Nat.card (A'.fixingSubgroup ⊓ B'.fixingSubgroup : Subgroup _) *
      Nat.card (A'.fixingSubgroup ⊔ B'.fixingSubgroup : Subgroup _) =
      Nat.card A'.fixingSubgroup * Nat.card B'.fixingSubgroup := by
    rw [← hrel1, ← hrel2, hcard_iso]
    ring
  have he_sup : (A' ⊔ B').fixingSubgroup = A'.fixingSubgroup ⊓ B'.fixingSubgroup :=
    fixingSubgroup_sup_eq_inf A' B'
  have he_inf : (A' ⊓ B').fixingSubgroup = A'.fixingSubgroup ⊔ B'.fixingSubgroup :=
    fixingSubgroup_inf_eq_sup A' B'
  rw [← h_fin_pull (A ⊔ B) (sup_le hAL hBL), ← h_fin_pull (A ⊓ B) (inf_le_left.trans hAL),
    ← h_fin_pull A hAL, ← h_fin_pull B hBL, hsup_eq, hinf_eq]
  have hpos_L : 0 < Nat.card A'.fixingSubgroup * Nat.card B'.fixingSubgroup :=
    mul_pos Nat.card_pos Nat.card_pos
  have h1 : Module.finrank k ↥(A' ⊔ B' : IntermediateField k L) *
      Module.finrank k ↥(A' ⊓ B' : IntermediateField k L) *
      (Nat.card A'.fixingSubgroup * Nat.card B'.fixingSubgroup) =
      (Module.finrank k ↥(A' ⊔ B' : IntermediateField k L) * Nat.card (A' ⊔ B').fixingSubgroup) *
        (Module.finrank k ↥(A' ⊓ B' : IntermediateField k L) * Nat.card (A' ⊓ B').fixingSubgroup) := by
    rw [he_sup, he_inf, ← hprod_card]
    ring
  have h2 : Module.finrank k A' * Module.finrank k B' *
      (Nat.card A'.fixingSubgroup * Nat.card B'.fixingSubgroup) =
      (Module.finrank k A' * Nat.card A'.fixingSubgroup) *
        (Module.finrank k B' * Nat.card B'.fixingSubgroup) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos_L (by rw [h1, h2, hcard_mul, hcard_mul, hcard_mul, hcard_mul])

end GaloisDiamond

/-- Transfer `Normal ℚ L` across the unique `Algebra ℚ L` structure (avoiding `toRatAlgebra` diamonds). -/
private lemma normal_rat_cast {L : Type*} [Field L] {a₁ a₂ : Algebra ℚ L}
    (h : @Normal ℚ L _ _ a₁) : @Normal ℚ L _ _ a₂ :=
  Subsingleton.elim a₁ a₂ ▸ h

/-- Transfer `FiniteDimensional ℚ L` across any two `Module ℚ L` structures. -/
private lemma finiteDimensional_rat_cast {L : Type*} [AddCommGroup L] {m₁ m₂ : Module ℚ L}
    (h : @Module.Finite ℚ L _ _ m₁) : @Module.Finite ℚ L _ _ m₂ :=
  Subsingleton.elim m₁ m₂ ▸ h

/-- Transfer `AlgHom ℚ A B` across any two `Algebra ℚ` structures on `A` and `B`. -/
private def algHom_rat_cast {A B : Type*} [Field A] [Field B] {a₁ a₂ : Algebra ℚ A}
    {b₁ b₂ : Algebra ℚ B} (f : @AlgHom ℚ A B _ _ _ a₁ b₁) : @AlgHom ℚ A B _ _ _ a₂ b₂ :=
  Subsingleton.elim a₁ a₂ ▸ Subsingleton.elim b₁ b₂ ▸ f

/-- Transfer `Module.finrank ℚ L` across any two `Module ℚ L` structures. -/
private lemma finrank_rat_cast {L : Type*} [AddCommGroup L] {m₁ m₂ : Module ℚ L} :
    @Module.finrank ℚ L _ _ m₁ = @Module.finrank ℚ L _ _ m₂ := by
  cases Subsingleton.elim m₁ m₂; rfl

/-- Type-alias target for `IsAlgClosed.lift` when domain and codomain share the same carrier `Ω`. -/
private def LiftTarget (Ω : Type*) := Ω

private instance instFieldLiftTarget (Ω : Type*) [Field Ω] : Field (LiftTarget Ω) :=
  inferInstanceAs (Field Ω)

private instance instIsAlgClosedLiftTarget (Ω : Type*) [Field Ω] [IsAlgClosed Ω] :
    IsAlgClosed (LiftTarget Ω) := inferInstanceAs (IsAlgClosed Ω)

/-- Any `k`-embedding of a finite normal intermediate field `K ⊆ Ω` into `K₀ ⊆ Ω` implies `K ≤ K₀`
(polymorphic in `k` to avoid `DivisionRing.toRatAlgebra` diamonds). -/
private lemma intermediateField_le_of_algHom_normal {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
    {K K₀ : IntermediateField k Ω} [FiniteDimensional k K] [Normal k K]
    (f : K →ₐ[k] K₀) : K ≤ K₀ := by
  let g : K →ₐ[k] Ω := K₀.val.comp f
  let _ : Algebra K (LiftTarget Ω) := g.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K Ω := ⟨fun x ↦ by
    obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) x
    refine ⟨p.map (algebraMap k K), Polynomial.map_ne_zero hp0, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact hpx⟩
  let σK : Ω →ₐ[K] LiftTarget Ω := IsAlgClosed.lift
  let σ : Ω →ₐ[k] Ω :=
    { toFun := fun x ↦ (σK x : Ω)
      map_one' := σK.map_one
      map_mul' := σK.map_mul
      map_zero' := σK.map_zero
      map_add' := σK.map_add
      commutes' := fun r ↦ by
        have h1 : σK (algebraMap K Ω (algebraMap k K r)) =
            algebraMap K (LiftTarget Ω) (algebraMap k K r) :=
          σK.commutes (algebraMap k K r)
        change (σK (algebraMap k Ω r) : Ω) = algebraMap k Ω r
        rw [IsScalarTower.algebraMap_apply k K Ω, h1]
        exact g.commutes r }
  have hσ : ∀ y : K, σ (y : Ω) = g y := fun y ↦ σK.commutes y
  have hΩ_norm : Normal k Ω := ⟨fun _ ↦ IsAlgClosed.splits _⟩
  have hsub : K.map σ ≤ K := (IntermediateField.normal_iff_forall_map_le.1 ‹Normal k K›) σ
  have hrange : K.map σ = K := IntermediateField.eq_of_le_of_finrank_eq hsub
    (IntermediateField.equivMap K σ).symm.toLinearEquiv.finrank_eq
  intro x hx
  have hx' : x ∈ K.map σ := by rwa [hrange]
  rcases hx' with ⟨y, hy, rfl⟩
  change σ ((⟨y, hy⟩ : K) : Ω) ∈ K₀
  rw [hσ ⟨y, hy⟩]
  exact (f ⟨y, hy⟩).2

/-- Subfield of a finite-dimensional intermediate field is finite-dimensional (polymorphic in `k`). -/
private lemma finiteDimensional_of_le_intermediateField {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {A B : IntermediateField k Ω} (hAB : A ≤ B) [FiniteDimensional k B] :
    FiniteDimensional k A :=
  Module.Finite.of_injective (IntermediateField.inclusion hAB).toLinearMap
    (IntermediateField.inclusion hAB).injective

/-- Subfield of an abelian Galois intermediate field is abelian Galois (polymorphic in `k`). -/
private lemma isAbelianGalois_of_le_intermediateField {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {A B : IntermediateField k Ω} (hAB : A ≤ B) [hB : IsAbelianGalois k B] :
    IsAbelianGalois k A :=
  hB.of_algHom (IntermediateField.inclusion hAB)

/-- Equivalence `K ≃ₐ[ℚ] f.fieldRange` induced by any `ℚ`-algebra hom `f : K →ₐ[ℚ] Ω`. -/
def fieldRangeEquiv {K Ω : Type*} [Field K] [Algebra ℚ K] [Field Ω] [Algebra ℚ Ω]
    (f : K →ₐ[ℚ] Ω) : K ≃ₐ[ℚ] f.fieldRange :=
  AlgEquiv.ofBijective
    { toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x y)
      commutes' := fun r ↦ Subtype.ext (by simp) }
    ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Normal closure of the field range of a `ℚ`-embedding equals the normal closure of its domain. -/
lemma normalClosure_fieldRange_eq {K Ω : Type*} [Field K] [Algebra ℚ K] [Field Ω] [Algebra ℚ Ω]
    (f : K →ₐ[ℚ] Ω) :
    IntermediateField.normalClosure ℚ f.fieldRange Ω = IntermediateField.normalClosure ℚ K Ω := by
  let e : K ≃ₐ[ℚ] f.fieldRange := fieldRangeEquiv f
  change (⨆ g : f.fieldRange →ₐ[ℚ] Ω, g.fieldRange) = (⨆ g : K →ₐ[ℚ] Ω, g.fieldRange)
  refine le_antisymm (iSup_le fun g ↦ ?_) (iSup_le fun g ↦ ?_)
  · refine le_iSup_of_le (g.comp e.toAlgHom) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨e.symm x, by simp⟩
  · refine le_iSup_of_le (g.comp e.symm.toAlgHom) ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, by simp⟩

/-- If `x = c + m * α` in `𝓞 F` with `c : ℤ` and `m : ℕ`, then
`(Algebra.norm ℤ x : ZMod m) = (c : ZMod m) ^ Module.finrank ℚ F`. -/
lemma norm_int_mod_eq_pow {F : Type*} [Field F] [NumberField F] {c : ℤ} {m : ℕ} {α : 𝓞 F} :
    (Algebra.norm ℤ ((c : 𝓞 F) + (m : 𝓞 F) * α) : ZMod m) =
      (c : ZMod m) ^ Module.finrank ℚ F := by
  let b := NumberField.RingOfIntegers.basis F
  have hrank : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = Module.finrank ℚ F := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  rw [Algebra.norm_eq_matrix_det b]
  change (Int.castRingHom (ZMod m)) (Algebra.leftMulMatrix b ((c : 𝓞 F) + (m : 𝓞 F) * α)).det = _
  rw [RingHom.map_det]
  have hmat : (Int.castRingHom (ZMod m)).mapMatrix
      (Algebra.leftMulMatrix b ((c : 𝓞 F) + (m : 𝓞 F) * α)) =
      (c : ZMod m) • (1 : Matrix _ _ (ZMod m)) := by
    rw [map_add, map_mul, map_intCast, map_natCast, map_add, map_mul, map_intCast, map_natCast]
    have h1 : (m : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 F))
        (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) (ZMod m)) = 0 := by
      ext i j
      simp [Matrix.natCast_apply, ZMod.natCast_self]
    have h2 : (c : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 F))
        (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) (ZMod m)) =
        (c : ZMod m) • (1 : Matrix _ _ (ZMod m)) := by
      ext i j
      simp [Matrix.intCast_apply, Matrix.one_apply]
    rw [h1, h2, zero_mul, add_zero]
  rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, hrank]

/-- If `a : 𝓞 F` is totally positive, then `Algebra.norm ℤ a = Ideal.absNorm (Ideal.span {a})`. -/
lemma norm_int_eq_absNorm_of_isTotallyPositive {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {a : 𝓞 F} (ha : IsTotallyPositive a) :
    Algebra.norm ℤ a = (Ideal.absNorm (Ideal.span {a}) : ℤ) := by
  have hpos : 0 < Algebra.norm ℚ (a : F) := by
    have hC : ((Algebra.norm ℚ (a : F) : ℚ) : ℂ) = ∏ φ : F →ₐ[ℚ] ℂ, φ (a : F) :=
      Algebra.norm_eq_prod_embeddings ℚ ℂ (a : F)
    have hre : ∀ φ : F →ₐ[ℚ] ℂ, ∃ r : ℝ, 0 < r ∧ φ (a : F) = (r : ℂ) := fun φ ↦ by
      have hreal : ComplexEmbedding.IsReal φ.toRingHom :=
        NumberField.IsTotallyReal.complexEmbedding_isReal φ.toRingHom
      let ψ : F →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
      refine ⟨ψ (a : F), ha ψ, ?_⟩
      exact (ComplexEmbedding.IsReal.coe_embedding_apply hreal (a : F)).symm
    choose r hr_pos hr_eq using hre
    have hprod_eq : ((Algebra.norm ℚ (a : F) : ℚ) : ℂ) = ((∏ φ : F →ₐ[ℚ] ℂ, r φ : ℝ) : ℂ) := by
      rw [hC, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun φ _ ↦ hr_eq φ
    have hreal_eq : (Algebra.norm ℚ (a : F) : ℝ) = ∏ φ : F →ₐ[ℚ] ℂ, r φ := by
      have := congrArg Complex.re hprod_eq
      rw [Complex.ofReal_re] at this
      simpa using this
    have hposR : (0 : ℝ) < (Algebra.norm ℚ (a : F) : ℝ) := by
      rw [hreal_eq]
      exact Finset.prod_pos fun φ _ ↦ hr_pos φ
    exact_mod_cast hposR
  have hnorm_eq : (Algebra.norm ℤ a : ℚ) = Algebra.norm ℚ (a : F) :=
    Algebra.coe_norm_int a
  have hposZ : 0 ≤ Algebra.norm ℤ a := by
    have : (0 : ℚ) < (Algebra.norm ℤ a : ℚ) := hnorm_eq.symm ▸ hpos
    exact_mod_cast this.le
  rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg hposZ]

/-- If `K` is a number field in which complex conjugation is induced by a self-map, then the same
holds for `CyclotomicField n K`. -/
lemma exists_conj_cyclotomic {K : Type} [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hK : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = star (φ x)) :
    ∀ x : CyclotomicField n K, ∃ y : CyclotomicField n K,
      ∀ φ : CyclotomicField n K →+* ℂ, φ y = star (φ x) := by
  classical
  let L := CyclotomicField n K
  have hNF : NumberField L := numberField_cyclotomic K n
  let ζ : L := IsCyclotomicExtension.zeta n K L
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n K L
  choose conjK hconjK using hK
  intro x
  have hgen : Algebra.adjoin K ({ζ} : Set L) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hx : x ∈ Algebra.adjoin K ({ζ} : Set L) := hgen ▸ trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  rcases hx with ⟨p, rfl⟩
  let q : K[X] := ∑ i ∈ p.support, Polynomial.monomial i (conjK (p.coeff i))
  refine ⟨Polynomial.aeval ζ⁻¹ q, fun φ ↦ ?_⟩
  have hnorm : ‖φ ζ‖ = 1 :=
    (hζ.map_of_injective φ.injective).norm'_eq_one (NeZero.ne n)
  have hζ_inv : φ ζ⁻¹ = star (φ ζ) := by
    rw [map_inv₀, Complex.inv_eq_conj hnorm]
    rfl
  change φ (Polynomial.aeval ζ⁻¹ q) = star (φ (Polynomial.aeval ζ p))
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  have hq_eval : Polynomial.eval₂ (algebraMap K L) ζ⁻¹ q =
      ∑ i ∈ p.support, algebraMap K L (conjK (p.coeff i)) * ζ⁻¹ ^ i := by
    change (Polynomial.eval₂RingHom (algebraMap K L) ζ⁻¹) q = _
    simp only [q, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  rw [hq_eval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [map_sum, map_mul, map_pow, hζ_inv, star_sum, star_mul', star_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : φ (algebraMap K L (conjK (p.coeff i))) = star (φ (algebraMap K L (p.coeff i))) :=
    hconjK (p.coeff i) (φ.comp (algebraMap K L))
  rw [hci, mul_comm]

/-- A number field `M'` that is either totally real or CM admits a global complex conjugation map. -/
lemma exists_conj_of_isTotallyReal_or_isCMField {M' : Type} [Field M'] [NumberField M']
    (h : NumberField.IsTotallyReal M' ∨ NumberField.IsCMField M') :
    ∀ x : M', ∃ y : M', ∀ φ : M' →+* ℂ, φ y = star (φ x) := by
  rcases h with htr | hcm
  · intro x
    refine ⟨x, fun φ ↦ ?_⟩
    have hreal : ComplexEmbedding.IsReal φ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
    have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) x
    exact hconj.symm
  · intro x
    exact ⟨star x, fun φ ↦ New.map_star_complex φ x⟩

/-! ### Base polarization bound for `Parameters.C_Omega` -/

/-- The raw quadratic polynomial `X ^ 2 + δ` over `F`, matching `Parameters.deltaPoly P.F`
definitionally (`rfl`). -/
def rawDeltaPoly (F : Type) [Field F] (δ : 𝓞 F) : F[X] :=
  X ^ 2 + C (algebraMap F F (δ : F))

/-- Irreducibility of `rawDeltaPoly F δ` over a totally real number field `F` for totally positive `δ`. -/
lemma irreducible_rawDeltaPoly_of_isTotallyPositive {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {δ : 𝓞 F} (hpos : IsTotallyPositive δ) :
    Irreducible (rawDeltaPoly F δ) := by
  have hdeg : (rawDeltaPoly F δ).natDegree = 2 := by
    unfold rawDeltaPoly
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; norm_num) fun a ha ↦ ?_
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  let φ : F →+* ℂ := (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
  have hreal : ComplexEmbedding.IsReal φ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
  let ψ : F →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
  have hδ : 0 < ψ (δ : F) := hpos ψ
  have hev : ψ a ^ 2 + ψ (δ : F) = 0 := by
    have ha' : a ^ 2 + (δ : F) = 0 := by
      simpa [rawDeltaPoly, Polynomial.IsRoot] using ha
    have hψ := congrArg ψ ha'
    simpa [map_add, map_pow, map_zero] using hψ
  nlinarith [sq_nonneg (ψ a)]

lemma rawSqrtNegDelta_sq {F : Type} [Field F] (δ : 𝓞 F) :
    (AdjoinRoot.root (rawDeltaPoly F δ)) ^ 2 =
      -algebraMap F (AdjoinRoot (rawDeltaPoly F δ)) (δ : F) := by
  have h0 : eval₂ (algebraMap F (AdjoinRoot (rawDeltaPoly F δ)))
      (AdjoinRoot.root (rawDeltaPoly F δ)) (X ^ 2 + C (algebraMap F F (δ : F))) = 0 :=
    AdjoinRoot.eval₂_root (rawDeltaPoly F δ)
  rw [eval₂_add, eval₂_X_pow, eval₂_C] at h0
  have hid : algebraMap F F (δ : F) = (δ : F) := rfl
  rw [hid] at h0
  linear_combination h0

lemma rawSqrtNegDelta_re_and_im_ne_zero {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {δ : 𝓞 F} (hpos : IsTotallyPositive δ)
    (φ : AdjoinRoot (rawDeltaPoly F δ) →+* ℂ) :
    (φ (AdjoinRoot.root (rawDeltaPoly F δ))).re = 0 ∧
      (φ (AdjoinRoot.root (rawDeltaPoly F δ))).im ≠ 0 := by
  have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap F _)) :=
    NumberField.IsTotallyReal.complexEmbedding_isReal _
  let ψ : F →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
  have hδ_pos : 0 < ψ (δ : F) := hpos ψ
  have hδ_eq : φ (algebraMap F _ (δ : F)) = (ψ (δ : F) : ℂ) :=
    (ComplexEmbedding.IsReal.coe_embedding_apply hreal (δ : F)).symm
  have hsq : (φ (AdjoinRoot.root (rawDeltaPoly F δ))) ^ 2 = -(ψ (δ : F) : ℂ) := by
    rw [← map_pow, rawSqrtNegDelta_sq, map_neg, hδ_eq]
  have hre_sq : (φ (AdjoinRoot.root (rawDeltaPoly F δ))).re ^ 2 -
      (φ (AdjoinRoot.root (rawDeltaPoly F δ))).im ^ 2 = -ψ (δ : F) := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using this
  have him_sq : (φ (AdjoinRoot.root (rawDeltaPoly F δ))).re = 0 ∨
      (φ (AdjoinRoot.root (rawDeltaPoly F δ))).im = 0 := by
    have := congrArg Complex.im hsq
    simpa [sq, Complex.mul_im, two_mul, mul_comm, mul_left_comm] using this
  have him_ne : (φ (AdjoinRoot.root (rawDeltaPoly F δ))).im ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, sub_zero] at hre_sq
    nlinarith [sq_nonneg (φ (AdjoinRoot.root (rawDeltaPoly F δ))).re]
  exact ⟨him_sq.resolve_right him_ne, him_ne⟩

lemma isTotallyComplex_adjoinRoot_rawDeltaPoly {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {δ : 𝓞 F} (hpos : IsTotallyPositive δ)
    [Fact (Irreducible (rawDeltaPoly F δ))]
    [NumberField (AdjoinRoot (rawDeltaPoly F δ))] :
    IsTotallyComplex (AdjoinRoot (rawDeltaPoly F δ)) where
  isComplex v := by
    rw [InfinitePlace.isComplex_iff]
    intro hreal
    have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal)
      (AdjoinRoot.root (rawDeltaPoly F δ))
    have him0 : (v.embedding (AdjoinRoot.root (rawDeltaPoly F δ))).im = 0 := by
      have := congrArg Complex.im hconj
      change (starRingEnd ℂ (v.embedding (AdjoinRoot.root (rawDeltaPoly F δ)))).im =
        (v.embedding (AdjoinRoot.root (rawDeltaPoly F δ))).im at this
      rw [Complex.conj_im] at this
      linarith
    exact (rawSqrtNegDelta_re_and_im_ne_zero hpos v.embedding).2 him0

lemma isCMField_adjoinRoot_rawDeltaPoly {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {δ : 𝓞 F} (hpos : IsTotallyPositive δ)
    [Fact (Irreducible (rawDeltaPoly F δ))]
    [NumberField (AdjoinRoot (rawDeltaPoly F δ))] :
    IsCMField (AdjoinRoot (rawDeltaPoly F δ)) := by
  have : IsTotallyComplex (AdjoinRoot (rawDeltaPoly F δ)) :=
    isTotallyComplex_adjoinRoot_rawDeltaPoly hpos
  refine New.isCMField_of_forall_exists_conj (AdjoinRoot (rawDeltaPoly F δ)) fun x ↦ ?_
  induction x using AdjoinRoot.induction_on with | ih q =>
  refine ⟨Polynomial.aeval (-AdjoinRoot.root (rawDeltaPoly F δ)) q, fun φ ↦ ?_⟩
  have hroot : φ (-AdjoinRoot.root (rawDeltaPoly F δ)) =
      star (φ (AdjoinRoot.root (rawDeltaPoly F δ))) := by
    obtain ⟨hre, _⟩ := rawSqrtNegDelta_re_and_im_ne_zero hpos φ
    apply Complex.ext <;> simp [hre]
  have hcoeff (a : F) : φ (algebraMap F _ a) = star (φ (algebraMap F _ a)) := by
    have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap F _)) :=
      NumberField.IsTotallyReal.complexEmbedding_isReal _
    have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) a
    exact hconj.symm
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, star_sum, star_mul', star_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [hcoeff (q.coeff i), hroot]

/-- Canonical CM type on `AdjoinRoot (rawDeltaPoly F δ)`, matching `Parameters.instCMTypeL`
definitionally (`rfl`). -/
@[instance_reducible]
def cmType_adjoinRoot_rawDeltaPoly (F : Type) [Field F] [NumberField F]
    (δ : 𝓞 F) [Fact (Irreducible (rawDeltaPoly F δ))]
    [NumberField (AdjoinRoot (rawDeltaPoly F δ))]
    [IsCMField (AdjoinRoot (rawDeltaPoly F δ))] :
    New.CMType (AdjoinRoot (rawDeltaPoly F δ)) where
  Φ v :=
    if 0 < (v.embedding (AdjoinRoot.root (rawDeltaPoly F δ))).im then v.embedding
    else ComplexEmbedding.conjugate v.embedding
  mk_Φ v := by
    split_ifs <;> simp

/-- Existence of a trace-one principal CM polarization on `F(√-δ)`, phrased without depending on
`Parameters` so `Parameters.C_Omega_basePol_ge` can reference it acyclically. -/
def RawBasePolProp {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (δ : 𝓞 F) (hpos : IsTotallyPositive δ) : Prop :=
  letI : Fact (Irreducible (rawDeltaPoly F δ)) :=
    ⟨irreducible_rawDeltaPoly_of_isTotallyPositive hpos⟩
  letI : Module.Finite F (AdjoinRoot (rawDeltaPoly F δ)) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero).finite
  letI : NumberField (AdjoinRoot (rawDeltaPoly F δ)) :=
    NumberField.of_module_finite F (AdjoinRoot (rawDeltaPoly F δ))
  letI : IsTotallyComplex (AdjoinRoot (rawDeltaPoly F δ)) :=
    isTotallyComplex_adjoinRoot_rawDeltaPoly hpos
  letI : IsCMField (AdjoinRoot (rawDeltaPoly F δ)) :=
    isCMField_adjoinRoot_rawDeltaPoly hpos
  letI : New.CMType (AdjoinRoot (rawDeltaPoly F δ)) :=
    cmType_adjoinRoot_rawDeltaPoly F δ
  ∃ (𝔟_L : (FractionalIdeal (𝓞 (AdjoinRoot (rawDeltaPoly F δ)))⁰
      (AdjoinRoot (rawDeltaPoly F δ)))ˣ)
    (j_L : AdjoinRoot (rawDeltaPoly F δ)),
    IsPrincipalCMPolarization (CMTypeDatum.ofClass (AdjoinRoot (rawDeltaPoly F δ))) 𝔟_L j_L ∧
    IsIntegral ℤ j_L⁻¹ ∧
    IsIntegral ℤ ((1 - j_L⁻¹) / 2)

section
open Classical

/-- Parameter-only upper bound controlling `baseDenom P`, `Ideal.absNorm (Ideal.span {baseJInvInt P})`,
`v (baseJInvInt P : P.L)`, and `(v (baseJInvInt P : P.L))⁻¹` across `v : InfinitePlace P.L`. -/
def basePolBound (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (δ : 𝓞 F) : ℝ :=
  if hpos : IsTotallyPositive δ then
    letI : Fact (Irreducible (rawDeltaPoly F δ)) :=
      ⟨irreducible_rawDeltaPoly_of_isTotallyPositive hpos⟩
    letI : Module.Finite F (AdjoinRoot (rawDeltaPoly F δ)) :=
      (AdjoinRoot.powerBasis (Fact.out : Irreducible _).ne_zero).finite
    letI : NumberField (AdjoinRoot (rawDeltaPoly F δ)) :=
      NumberField.of_module_finite F (AdjoinRoot (rawDeltaPoly F δ))
    letI : IsTotallyComplex (AdjoinRoot (rawDeltaPoly F δ)) :=
      isTotallyComplex_adjoinRoot_rawDeltaPoly hpos
    letI : IsCMField (AdjoinRoot (rawDeltaPoly F δ)) :=
      isCMField_adjoinRoot_rawDeltaPoly hpos
    letI : New.CMType (AdjoinRoot (rawDeltaPoly F δ)) :=
      cmType_adjoinRoot_rawDeltaPoly F δ
    if hpol : RawBasePolProp δ hpos then
      let denomElem : 𝓞 (AdjoinRoot (rawDeltaPoly F δ)) := hpol.choose.val.isFractional.choose
      let jInv : 𝓞 (AdjoinRoot (rawDeltaPoly F δ)) :=
        ⟨hpol.choose_spec.choose⁻¹, hpol.choose_spec.choose_spec.2.1⟩
      (Ideal.absNorm (Ideal.span {denomElem}) : ℝ) +
        (Ideal.absNorm (Ideal.span {jInv}) : ℝ) +
        ∑ v : InfinitePlace (AdjoinRoot (rawDeltaPoly F δ)),
          (v (jInv : AdjoinRoot (rawDeltaPoly F δ)) +
            (v (jInv : AdjoinRoot (rawDeltaPoly F δ)))⁻¹)
    else 0
  else 0

lemma basePolBound_nonneg (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (δ : 𝓞 F) : 0 ≤ basePolBound F δ := by
  unfold basePolBound
  split_ifs with hpos hpol
  · refine add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    refine Finset.sum_nonneg fun v _ ↦ add_nonneg (v.1.nonneg _) (inv_nonneg.2 (v.1.nonneg _))
  · exact le_rfl
  · exact le_rfl

/-- Parameter-only upper bound controlling `‖Φ w (sqrtNegDeltaInE s)‖²` (`h_delta_im`). -/
def deltaImBound (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (δ : 𝓞 F) : ℝ :=
  ∑ v : InfinitePlace F, v (δ : F)

lemma deltaImBound_nonneg (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (δ : 𝓞 F) : 0 ≤ deltaImBound F δ :=
  Finset.sum_nonneg fun v _ ↦ v.1.nonneg _

end

/-! ### The Tower Parameters structure -/

/-- The fixed parameters for a totally real base field `F` and abelian Galois extension `M'/F`:
- modulus `q₀` obeying `(Q*)`: `0 < q₀`, `18480 ∣ q₀`, `WACond F q₀`, `rad(disc M') ∣ q₀`, every
  abelian subfield of `M'^gal` embeds in `ℚ(ζ_{q₀/2})`, and every class in `Cl_{2∞}(F)` contains a
  degree-1 prime ideal of prime norm `p` with `p^2 ∣ q₀`;
- twist parameter `δ ∈ FamilyD F M' q₀`;
- fixed complex embedding `baseEmb : CyclotomicField q₀ M' →+* ℂ`;
- parameter-only nonneg/pos constants (`vacuumBoundConst`, `omegaVacConst`, `D₂`, `D_proj`,
  `mStar`, `C_BPhi`, `C_Omega`) independent of the growing scale `x`. -/
structure Parameters where
  /-- The totally real base field `F`. -/
  F : Type
  fieldF : Field F
  numberFieldF : NumberField F
  totallyRealF : NumberField.IsTotallyReal F
  /-- The abelian Galois extension `M'/F`. -/
  M' : Type
  fieldM' : Field M'
  numberFieldM' : NumberField M'
  algFM' : Algebra F M'
  abelianM' : IsAbelianGalois F M'
  /-- `M'` is either totally real or a CM field. -/
  M'_tr_or_cm : NumberField.IsTotallyReal M' ∨ NumberField.IsCMField M'
  /-- The base cyclotomic modulus `q₀`. -/
  q₀ : ℕ
  /-- Positivity of `q₀`. -/
  q₀_pos : 0 < q₀
  /-- `18480 = 16 · 3 · 5 · 7 · 11` divides `q₀`. -/
  dvd_q₀ : 18480 ∣ q₀
  /-- Admissible modulus condition `WACond F q₀`. -/
  waCond : WACond F q₀
  /-- Every prime dividing `disc M'` divides `q₀`. -/
  rad_discM'_dvd_q₀ : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr M' → p ∣ q₀
  /-- Every abelian subfield of `M'^gal` embeds into `ℚ(ζ_{q₀/2})`. -/
  abelian_normalClosure_M'_le_cyclo :
    ∀ (K : IntermediateField ℚ (IntermediateField.normalClosure ℚ M' (AlgebraicClosure ℚ))),
      IsAbelianGalois ℚ K → Nonempty (K →ₐ[ℚ] CyclotomicField (q₀ / 2) ℚ)
  /-- Every ray class in `Cl_{2∞}(F)` contains a prime ideal of prime norm `p` with `p^2 ∣ q₀`. -/
  cl2inf_dvd_q₀ :
    ∀ c : TauCeti.GlobalNumberFields.RayClassGroup (twoInfModulus F),
      ∃ (P : Ideal (𝓞 F))
        (hP : P ∈ TauCeti.GlobalNumberFields.integralIdealsPrimeTo (twoInfModulus F)),
        P.IsMaximal ∧ (Ideal.absNorm P).Prime ∧
        TauCeti.GlobalNumberFields.idealClass (twoInfModulus F) ⟨P, hP⟩ = c ∧
        Ideal.absNorm P ^ 2 ∣ q₀
  /-- The totally positive twist element `δ ∈ 𝓞 F`. -/
  δ : 𝓞 F
  /-- `δ` belongs to the geometric twist family `𝒟_F(q₀)`. -/
  δ_mem : δ ∈ FamilyD F M' q₀
  /-- The chosen base embedding `ν₀'' : M'(ζ_{q₀}) →+* ℂ` selecting the `a`-places. -/
  baseEmb : CyclotomicField q₀ M' →+* ℂ
  /-- Parameter-only constant bounding the conjugates of the integral vacuum. -/
  vacuumBoundConst : ℝ
  vacuumBoundConst_nonneg : 0 ≤ vacuumBoundConst
  /-- Parameter-only constant `C_{Ω,vac}` for the vacuum period ratio. -/
  omegaVacConst : ℝ
  omegaVacConst_nonneg : 0 ≤ omegaVacConst
  /-- Parameter-only constant `D₂` for Weil-representation / theta bounds. -/
  D₂ : ℝ
  D₂_nonneg : 0 ≤ D₂
  /-- Lower bound `1 ≤ D₂` required by global theta-jet divisibility. -/
  D₂_ge_one : 1 ≤ D₂
  /-- Parameter-only constant `D_proj` for projection height bounds. -/
  D_proj : ℝ
  D_proj_nonneg : 0 ≤ D_proj
  /-- Parameter-only integer `m*` (level denominator threshold). -/
  mStar : ℕ
  mStar_pos : 0 < mStar
  /-- Parameter-only constant `C_{B_Φ}` for the CM abelian variety height/conductor. -/
  C_BPhi : ℝ
  C_BPhi_nonneg : 0 ≤ C_BPhi
  /-- Parameter-only constant `C_Ω` for `(S∞)` pointwise period control. -/
  C_Omega : ℝ
  C_Omega_nonneg : 0 ≤ C_Omega
  /-- Lower bound `1 + |logDerivConst| + |log (2π)| ≤ C_Ω` required by `(S∞)`. -/
  C_Omega_ge : 1 + |-(1 + crossConst F δ)| + |Real.log (2 * Real.pi)| ≤ C_Omega
  /-- Lower bound `basePolBound F δ ≤ C_Ω` controlling `baseDenom P` and `baseJInvInt P`. -/
  C_Omega_basePol_ge : basePolBound F δ ≤ C_Omega
  /-- Lower bound `deltaImBound F δ ≤ C_Ω` controlling `‖Φ w (sqrtNegDeltaInE s)‖²`. -/
  C_Omega_delta_ge : deltaImBound F δ ≤ C_Omega

attribute [instance] Parameters.fieldF Parameters.numberFieldF Parameters.totallyRealF
  Parameters.fieldM' Parameters.numberFieldM' Parameters.algFM' Parameters.abelianM'

namespace Parameters

variable (P : Parameters) (s : ℕ)

instance instNeZeroQ₀ : NeZero P.q₀ := ⟨P.q₀_pos.ne'⟩

/-- The degree `g = [F : ℚ]` of the totally real base field `F`. -/
abbrev g : ℕ := Module.finrank ℚ P.F

lemma g_pos : 0 < P.g := Module.finrank_pos

/-- The rank-floor parameter `K_g = 6 (g + 1)`. -/
abbrev K_g : ℕ := 6 * (P.g + 1)

/-- The lower threshold `max 10000 (6 g + 16)` on the chain length `m`. -/
abbrev rankFloor : ℕ := max 10000 (6 * P.g + 16)

/-- The cyclotomic level `q₁ = q₀ * towerDeg s`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

instance instNeZeroQ₁ : NeZero (P.q₁ s) := inferInstance

/-- The prime-modulus power `q₂ s = q₀ ^ (s + 6)`. -/
def q₂ : ℕ := P.q₀ ^ (s + 6)
  deriving NeZero

lemma two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 18480).trans P.dvd_q₀

lemma three_dvd_q₀ : 3 ∣ P.q₀ := (by norm_num : 3 ∣ 18480).trans P.dvd_q₀

lemma four_dvd_q₀ : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_q₀

lemma sixteen_dvd_q₀ : 16 ∣ P.q₀ := (by norm_num : 16 ∣ 18480).trans P.dvd_q₀

lemma two_pow_dvd_q₁ : 2 ^ (s + 1) ∣ P.q₁ s :=
  (dvd_of_eq (pow_succ' 2 s)).trans (mul_dvd_mul P.two_dvd_q₀ (dvd_mul_left _ _))

/-- `q₁ s` divides `q₂ s = q₀ ^ (s + 6)`. -/
lemma q₁_dvd_q₂ {P : Parameters} {s : ℕ} : P.q₁ s ∣ P.q₂ s := by
  have h_six : 3 * 2 ∣ P.q₀ := (by norm_num : 3 * 2 ∣ 18480).trans P.dvd_q₀
  calc P.q₁ s = P.q₀ * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := rfl
    _ ∣ P.q₀ * (3 ^ (s + 5) * 2 ^ (s + 5)) := by grw [Nat.log_le_self, ← s.le_add_right 5]
    _ ∣ P.q₀ * P.q₀ ^ (s + 5) := by grw [← mul_pow, h_six]
    _ = P.q₂ s := by rw [q₂]; ring

/-- The rational prime `ℓ_δ = N_{F/ℚ}(δ)`. -/
abbrev ellDelta : ℕ := Ideal.absNorm (Ideal.span {P.δ})

lemma delta_isTotallyPositive : IsTotallyPositive P.δ := P.δ_mem.1

lemma span_delta_isMaximal : (Ideal.span {P.δ}).IsMaximal := P.δ_mem.2.1

lemma ellDelta_prime : P.ellDelta.Prime := P.δ_mem.2.2.1

instance instNeZeroEllDelta : NeZero P.ellDelta := ⟨P.ellDelta_prime.ne_zero⟩

lemma ellDelta_not_dvd_q₀ : ¬ P.ellDelta ∣ P.q₀ := P.δ_mem.2.2.2.1

lemma ellDelta_not_dvd_discM' : ¬ (P.ellDelta : ℤ) ∣ NumberField.discr P.M' := P.δ_mem.2.2.2.2.1

lemma ellDelta_splits_in_F :
    ∀ Q ∈ Ideal.primesOver (Ideal.span {(P.ellDelta : ℤ)}) (𝓞 P.F),
      Ideal.ramificationIdx Q ℤ = 1 ∧ Ideal.inertiaDeg Q ℤ = 1 :=
  P.δ_mem.2.2.2.2.2.1

lemma delta_congr_neg_sq :
    ((4 * P.q₀ : ℕ) : 𝓞 P.F) ∣ P.δ + ((familyUnitShift P.F P.q₀ ^ 2 : ℕ) : 𝓞 P.F) :=
  P.δ_mem.2.2.2.2.2.2

/-- Every prime not dividing `q₀` is at least `13`, since `18480 = 16 · 3 · 5 · 7 · 11 ∣ q₀`. -/
lemma thirteen_le_of_not_dvd_q₀ {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ P.q₀) : 13 ≤ p := by
  by_contra h_lt
  have h_dvd : p ∣ 18480 := by interval_cases p <;> trivial
  exact h (h_dvd.trans P.dvd_q₀)

/-- `ℓ_δ ≥ 13`. -/
lemma thirteen_le_ellDelta : 13 ≤ P.ellDelta :=
  P.thirteen_le_of_not_dvd_q₀ P.ellDelta_prime P.ellDelta_not_dvd_q₀

/-- Every prime dividing `q₁ s` already divides `q₀`. -/
lemma dvd_q₀_of_prime_dvd_q₁ {p : ℕ} (hp : p.Prime) (h : p ∣ P.q₁ s) : p ∣ P.q₀ := by
  obtain h1 | h3 | h2 := (hp.dvd_mul.1 h).imp_right hp.dvd_mul.1
  · exact h1
  · exact (hp.dvd_of_dvd_pow h3).trans P.three_dvd_q₀
  · exact (hp.dvd_of_dvd_pow h2).trans P.two_dvd_q₀

lemma ellDelta_not_dvd_q₁ : ¬ P.ellDelta ∣ P.q₁ s := fun h ↦
  P.ellDelta_not_dvd_q₀ (P.dvd_q₀_of_prime_dvd_q₁ s P.ellDelta_prime h)

lemma coprime_q₁_ellDelta : (P.q₁ s).Coprime P.ellDelta :=
  (P.ellDelta_prime.coprime_iff_not_dvd.2 (P.ellDelta_not_dvd_q₁ s)).symm

/-- Every prime ideal `𝔭` of `𝓞 F` above a rational prime `p ∣ q₁ s` splits in `L / F`
(`quadCharPrime P.δ 𝔭 = 1`). -/
lemma splits_in_L_of_dvd_q₁ {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s)
    {𝔭 : Ideal (𝓞 P.F)} (h𝔭 : 𝔭.IsMaximal) (hmem : (p : 𝓞 P.F) ∈ 𝔭) :
    quadCharPrime P.δ 𝔭 = 1 := by
  classical
  have hp_q₀ : p ∣ P.q₀ := P.dvd_q₀_of_prime_dvd_q₁ s hp hp_dvd
  have hδ_notMem : P.δ ∉ 𝔭 := by
    intro hδ
    have hle : Ideal.span {P.δ} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem 𝔭).2 hδ
    have heq : Ideal.span {P.δ} = 𝔭 := P.span_delta_isMaximal.eq_of_le h𝔭.ne_top hle
    have h1 : (p : 𝓞 P.F) ∈ Ideal.span {P.δ} := heq ▸ hmem
    have hnorm : P.ellDelta ∣ p ^ P.g := by
      have hsub : Ideal.span {(p : 𝓞 P.F)} ≤ Ideal.span {P.δ} :=
        (Ideal.span_singleton_le_iff_mem _).2 h1
      have hd := Ideal.absNorm_dvd_absNorm_of_le hsub
      rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hd
    have h_ell_eq : P.ellDelta = p :=
      (Nat.prime_dvd_prime_iff_eq P.ellDelta_prime hp).1 (P.ellDelta_prime.dvd_of_dvd_pow hnorm)
    exact P.ellDelta_not_dvd_q₀ (h_ell_eq ▸ hp_q₀)
  unfold quadCharPrime
  rw [dite_eq_left h𝔭, ite_eq_right hδ_notMem]
  by_cases h2 : (2 : 𝓞 P.F) ∈ 𝔭
  · rw [ite_eq_left h2]
  · rw [ite_eq_right h2]
    have hp_ne_two : p ≠ 2 := by
      rintro rfl
      exact h2 (by simpa using hmem)
    have : 𝔭.IsMaximal := h𝔭
    let _ : Field (𝓞 P.F ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    let _ : Fintype (𝓞 P.F ⧸ 𝔭) := Fintype.ofFinite _
    have hu_mod : ((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 P.F) - 1 ∈ 𝔭 := by
      unfold familyUnitShift
      split_ifs
      · simp
      · have hp_q₀4 : p ∣ P.q₀ / 4 := by
          have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.2 fun h ↦
            hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
              (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h)))
          have hmul : 4 * (P.q₀ / 4) = P.q₀ := Nat.mul_div_cancel' P.four_dvd_q₀
          exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hp_q₀)
        obtain ⟨k, hk⟩ := hp_q₀4
        have : (((1 + P.q₀ / 4 : ℕ) : 𝓞 P.F) - 1) = (p : 𝓞 P.F) * (k : 𝓞 P.F) := by
          rw [hk]
          push_cast
          ring
        rw [this]
        exact Ideal.mul_mem_right _ 𝔭 hmem
    have hδ_mod : P.δ + ((familyUnitShift P.F P.q₀ ^ 2 : ℕ) : 𝓞 P.F) ∈ 𝔭 := by
      obtain ⟨c, hc⟩ := P.delta_congr_neg_sq
      obtain ⟨k, hk⟩ := hp_q₀
      rw [hc, hk]
      have : ((4 * (p * k) : ℕ) : 𝓞 P.F) * c = (p : 𝓞 P.F) * (((4 * k : ℕ) : 𝓞 P.F) * c) := by
        push_cast; ring
      rw [this]
      exact Ideal.mul_mem_right _ 𝔭 hmem
    have hq_u : Ideal.Quotient.mk 𝔭 ((familyUnitShift P.F P.q₀ : ℕ) : 𝓞 P.F) = 1 :=
      sub_eq_zero.1 ((Ideal.Quotient.eq_zero_iff_mem).2 hu_mod)
    have hq_neg_δ : Ideal.Quotient.mk 𝔭 (-P.δ) = 1 := by
      have h0 : Ideal.Quotient.mk 𝔭 (P.δ + ((familyUnitShift P.F P.q₀ ^ 2 : ℕ) : 𝓞 P.F)) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).2 hδ_mod
      rw [map_add, Nat.cast_pow, map_pow, hq_u, one_pow] at h0
      rw [map_neg]
      linear_combination -h0
    rw [hq_neg_δ, map_one]

/-- No power of `ℓ_δ` is congruent to `-1` modulo `q₀`. -/
lemma ellDelta_pow_ne_neg_one (n : ℕ) : (P.ellDelta : ZMod P.q₀) ^ n ≠ -1 := by
  have hnorm : Algebra.norm ℤ P.δ = (P.ellDelta : ℤ) :=
    norm_int_eq_absNorm_of_isTotallyPositive P.delta_isTotallyPositive
  obtain ⟨α, hα⟩ := P.delta_congr_neg_sq
  have hδ_eq : P.δ = ((-(familyUnitShift P.F P.q₀ ^ 2 : ℤ) : ℤ) : 𝓞 P.F) +
      ((4 * P.q₀ : ℕ) : 𝓞 P.F) * α := by
    have h1 : P.δ = (4 * P.q₀ : ℕ) * α - ((familyUnitShift P.F P.q₀ ^ 2 : ℕ) : 𝓞 P.F) :=
      eq_sub_of_add_eq hα
    rw [h1]
    push_cast
    ring
  have hmod4q₀ : (P.ellDelta : ZMod (4 * P.q₀)) =
      (-(familyUnitShift P.F P.q₀ ^ 2 : ZMod (4 * P.q₀))) ^ P.g := by
    have h := norm_int_mod_eq_pow (F := P.F) (c := -(familyUnitShift P.F P.q₀ ^ 2 : ℤ))
      (m := 4 * P.q₀) (α := α)
    rw [← hδ_eq, hnorm] at h
    simpa using h
  have hmod : (P.ellDelta : ZMod P.q₀) =
      (-(familyUnitShift P.F P.q₀ ^ 2 : ZMod P.q₀)) ^ P.g := by
    have hcast := congrArg (ZMod.castHom (dvd_mul_left P.q₀ 4) (ZMod P.q₀)) hmod4q₀
    simpa [map_pow, map_neg, map_natCast] using hcast
  have htwo_ne : (2 : ZMod P.q₀) ≠ 0 := by
    intro h2
    have hdvd : P.q₀ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P.q₀).1 h2
    have hle : 18480 ≤ 2 := (Nat.le_of_dvd P.q₀_pos P.dvd_q₀).trans (Nat.le_of_dvd (by norm_num) hdvd)
    omega
  have hone_ne_neg_one : (1 : ZMod P.q₀) ≠ -1 := fun h ↦ htwo_ne (by linear_combination h)
  by_cases hEven : Even P.g
  · have hu : familyUnitShift P.F P.q₀ = 1 := ite_eq_left hEven
    rw [hu, Nat.cast_one, one_pow, hEven.neg_one_pow] at hmod
    rw [hmod, one_pow]
    exact hone_ne_neg_one
  · have hOdd : Odd P.g := Nat.not_even_iff_odd.1 hEven
    have hu : familyUnitShift P.F P.q₀ = 1 + P.q₀ / 4 := ite_eq_right hEven
    obtain ⟨m, hm⟩ := P.sixteen_dvd_q₀
    have hq4 : P.q₀ / 4 = 4 * m := by omega
    have hq2 : P.q₀ / 2 = 8 * m := by omega
    have hq4_sq : ((P.q₀ / 4 : ℕ) : ZMod P.q₀) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hq4, hm]
      exact ⟨m, by ring⟩
    have hq2_zero : 2 * ((P.q₀ / 2 : ℕ) : ZMod P.q₀) = 0 := by
      rw [← Nat.cast_two, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hq2, hm]
      exact ⟨1, by ring⟩
    have hq2_ne : ((P.q₀ / 2 : ℕ) : ZMod P.q₀) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have hq₀_pos : 0 < P.q₀ := P.q₀_pos
      have hm_pos : 0 < m := by omega
      have hle : P.q₀ ≤ P.q₀ / 2 := Nat.le_of_dvd (by omega) h
      omega
    have hu_sq : ((familyUnitShift P.F P.q₀ : ℕ) : ZMod P.q₀) ^ 2 =
        1 + ((P.q₀ / 2 : ℕ) : ZMod P.q₀) := by
      rw [hu, Nat.cast_add, Nat.cast_one, add_sq, one_pow, mul_one, hq4_sq, add_zero]
      have h2q4 : (2 : ZMod P.q₀) * ((P.q₀ / 4 : ℕ) : ZMod P.q₀) = ((P.q₀ / 2 : ℕ) : ZMod P.q₀) := by
        rw [← Nat.cast_two, ← Nat.cast_mul, hq4, hq2]
        congr 1; ring
      linear_combination h2q4
    have hq2_sq : ((P.q₀ / 2 : ℕ) : ZMod P.q₀) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, hq2, hm]
      exact ⟨4 * m, by ring⟩
    have hpow_u : (1 + ((P.q₀ / 2 : ℕ) : ZMod P.q₀)) ^ P.g =
        1 + ((P.q₀ / 2 : ℕ) : ZMod P.q₀) := by
      obtain ⟨k, hk⟩ := hOdd
      rw [hk]
      clear hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, ih]
        have hsq : (1 + ((P.q₀ / 2 : ℕ) : ZMod P.q₀)) ^ 2 = 1 := by
          linear_combination hq2_zero + hq2_sq
        rw [hsq, mul_one]
    have hell : (P.ellDelta : ZMod P.q₀) = -(1 + ((P.q₀ / 2 : ℕ) : ZMod P.q₀)) := by
      rw [hmod, neg_pow, hOdd.neg_one_pow, hu_sq, hpow_u, neg_one_mul]
    have hell_sq : (P.ellDelta : ZMod P.q₀) ^ 2 = 1 := by
      rw [hell]
      linear_combination hq2_zero + hq2_sq
    induction n using Nat.twoStepInduction with
    | zero => simpa using hone_ne_neg_one
    | one =>
      rw [pow_one, hell]
      exact fun h ↦ hq2_ne (by linear_combination -h)
    | more n ih _ =>
      rw [pow_add, hell_sq, mul_one]
      exact ih

/-- The radical of the ramified primes `rad(q₀ · ℓ_δ)`. -/
def ramifiedRad : ℕ := ∏ p ∈ (P.q₀ * P.ellDelta).primeFactors, p

lemma ramifiedRad_pos : 0 < P.ramifiedRad :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

lemma ramifiedRad_le : P.ramifiedRad ≤ P.q₀ * P.ellDelta :=
  Nat.le_of_dvd (mul_pos P.q₀_pos P.ellDelta_prime.pos)
    (Nat.prod_primeFactors_dvd (P.q₀ * P.ellDelta))

lemma prime_dvd_ramifiedRad_iff {p : ℕ} (hp : p.Prime) :
    p ∣ P.ramifiedRad ↔ p ∣ P.q₀ ∨ p = P.ellDelta := by
  have hdvd_prod (S : Finset ℕ) : p ∣ ∏ q ∈ S, q ↔ ∃ q ∈ S, p ∣ q := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [hp.not_dvd_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, hp.dvd_mul, ih]
      constructor
      · rintro (hpa | ⟨q, hqs, hpq⟩)
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · exact ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩
      · rintro ⟨q, hq, hpq⟩
        rcases Finset.mem_insert.1 hq with rfl | hqs
        · exact Or.inl hpq
        · exact Or.inr ⟨q, hqs, hpq⟩
  rw [ramifiedRad, hdvd_prod]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have hqp := Nat.prime_of_mem_primeFactors hq
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).1 hpq
    rcases hp.dvd_mul.1 (Nat.dvd_of_mem_primeFactors hq) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp P.ellDelta_prime).1 h2)
  · rintro (h1 | rfl)
    · exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, h1.mul_right _,
        mul_ne_zero P.q₀_pos.ne' P.ellDelta_prime.ne_zero⟩, dvd_rfl⟩
    · exact ⟨P.ellDelta, Nat.mem_primeFactors.2 ⟨P.ellDelta_prime, dvd_mul_left _ _,
        mul_ne_zero P.q₀_pos.ne' P.ellDelta_prime.ne_zero⟩, dvd_rfl⟩

/-! ### The field tower `M''`, `N s`, `L`, `L₀`, `E s`, and `Mtilde` -/

/-- The quadratic polynomial `X ^ 2 + δ` over any `P.F`-algebra `R`. -/
def deltaPoly (R : Type*) [CommRing R] [Algebra P.F R] : R[X] :=
  X ^ 2 + C (algebraMap P.F R (P.δ : P.F))

lemma deltaPoly_monic (R : Type*) [CommRing R] [Algebra P.F R] : (P.deltaPoly R).Monic := by
  unfold deltaPoly
  monicity!

lemma deltaPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R] [Algebra P.F R] :
    (P.deltaPoly R).natDegree = 2 := by
  unfold deltaPoly
  compute_degree!

lemma map_deltaPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra P.F R] [Algebra P.F S]
    (f : R →ₐ[P.F] S) : (P.deltaPoly R).map f = P.deltaPoly S := by
  simp [deltaPoly]

/-- `M'' = M'(ζ_{q₀})`. -/
abbrev M'' : Type := CyclotomicField P.q₀ P.M'

instance instNumberFieldM'' : NumberField P.M'' := numberField_cyclotomic P.M' P.q₀

/-- The absolute degree `degM'' = [M'' : ℚ]`. -/
abbrev degM'' : ℕ := New.Tower.degM'' P.F P.M' P.q₀

lemma degM''_eq_finrank : P.degM'' = Module.finrank ℚ P.M'' := rfl

lemma degM''_pos : 0 < P.degM'' := Module.finrank_pos

/-- `N s = M''(ζ_{q₁})`. -/
abbrev N : Type := CyclotomicField (P.q₁ s) P.M''

instance instNumberFieldN : NumberField (P.N s) := numberField_cyclotomic P.M'' (P.q₁ s)

instance instIsScalarTowerFM'N : IsScalarTower P.F P.M' (P.N s) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply P.F P.M'' (P.N s),
      IsScalarTower.algebraMap_apply P.F P.M' P.M'',
      ← IsScalarTower.algebraMap_apply P.M' P.M'' (P.N s)]

instance instIsScalarTowerZFN : IsScalarTower ℤ P.F (P.N s) :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)

/-- The chosen primitive `q₁`-th root of unity in `N s`. -/
def zetaN : P.N s := IsCyclotomicExtension.zeta (P.q₁ s) P.M'' (P.N s)

lemma isPrimitiveRoot_zetaN : IsPrimitiveRoot (P.zetaN s) (P.q₁ s) :=
  IsCyclotomicExtension.zeta_spec (P.q₁ s) P.M'' (P.N s)

/-- `P.N s` is generated over `P.M'` by `P.zetaN s`. -/
lemma adjoin_M'_zetaN_eq_top : P.M'[P.zetaN s] = ⊤ := by
  have : IsCyclotomicExtension {P.q₁ s} P.M'' (P.N s) :=
    CyclotomicField.isCyclotomicExtension (P.q₁ s) P.M''
  have : IsCyclotomicExtension {P.q₀} P.M' P.M'' :=
    CyclotomicField.isCyclotomicExtension P.q₀ P.M'
  refine _root_.eq_top_iff.2 fun x _ ↦ ?_
  have hN : x ∈ Algebra.adjoin P.M'' ({P.zetaN s} : Set (P.N s)) :=
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := P.M'') (P.isPrimitiveRoot_zetaN s)) ▸ trivial
  refine Algebra.adjoin_induction (p := fun y _ ↦ y ∈ P.M'[P.zetaN s])
    (fun b hb ↦ by rw [Set.mem_singleton_iff.1 hb]; exact Algebra.subset_adjoin rfl)
    (fun r ↦ ?_) (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hN
  let ζ₀ : P.M'' := IsCyclotomicExtension.zeta P.q₀ P.M' P.M''
  have hζ₀ : IsPrimitiveRoot ζ₀ P.q₀ := IsCyclotomicExtension.zeta_spec P.q₀ P.M' P.M''
  have hr : r ∈ Algebra.adjoin P.M' ({ζ₀} : Set P.M'') :=
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := P.M') hζ₀) ▸ trivial
  refine Algebra.adjoin_induction
    (p := fun y _ ↦ algebraMap P.M'' (P.N s) y ∈ P.M'[P.zetaN s])
    (fun b hb ↦ ?_)
    (fun a ↦ by
      rw [← IsScalarTower.algebraMap_apply P.M' P.M'' (P.N s)]
      exact Subalgebra.algebraMap_mem _ a)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hr
  rw [Set.mem_singleton_iff.1 hb]
  have hpow : (algebraMap P.M'' (P.N s) ζ₀) ^ P.q₁ s = 1 := by
    dsimp only [q₁]
    rw [pow_mul, ← map_pow, hζ₀.pow_eq_one, map_one, one_pow]
  obtain ⟨k, -, hk⟩ := (P.isPrimitiveRoot_zetaN s).eq_pow_of_pow_eq_one hpow
  rw [← hk]
  exact pow_mem (Algebra.subset_adjoin rfl) k

/-- `P.N s` admits a global complex conjugation map. -/
lemma exists_conj_N : ∀ x : P.N s, ∃ y : P.N s, ∀ φ : P.N s →+* ℂ, φ y = star (φ x) :=
  exists_conj_cyclotomic (P.q₁ s)
    (exists_conj_cyclotomic P.q₀ (exists_conj_of_isTotallyReal_or_isCMField P.M'_tr_or_cm))

/-- `((discr M').natAbs * q₁ s : 𝓞 (N s)) ∈ differentIdeal ℤ (𝓞 (N s))`. -/
lemma discM'_mul_q₁_mem_differentIdeal_N :
    (((NumberField.discr P.M').natAbs * P.q₁ s : ℕ) : 𝓞 (P.N s)) ∈
      differentIdeal ℤ (𝓞 (P.N s)) := by
  have h1 : ((NumberField.discr P.M').natAbs : 𝓞 P.M') ∈ differentIdeal ℤ (𝓞 P.M') :=
    natAbs_discr_mem_differentIdeal P.M'
  have h2 : ((P.q₁ s : ℕ) : 𝓞 (P.N s)) ∈ differentIdeal (𝓞 P.M') (𝓞 (P.N s)) := by
    let z : 𝓞 (P.N s) := (P.isPrimitiveRoot_zetaN s).toInteger
    have hz : IsPrimitiveRoot z (P.q₁ s) := (P.isPrimitiveRoot_zetaN s).toInteger_isPrimitiveRoot
    have hgen : P.M'[(z : P.N s)] = ⊤ := P.adjoin_M'_zetaN_eq_top s
    have hcond := conductor_mul_differentIdeal (𝓞 P.M') P.M' (P.N s) z hgen
    have hmin_dvd : minpoly (𝓞 P.M') z ∣ cyclotomic (P.q₁ s) (𝓞 P.M') := by
      refine minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 P.M') z) ?_
      rw [← eval_map_algebraMap, map_cyclotomic]
      exact hz.isRoot_cyclotomic NeZero.one_le
    obtain ⟨Q, hQ⟩ := hmin_dvd
    have hderiv_dvd : aeval z (minpoly (𝓞 P.M') z).derivative ∣
        (cyclotomic (P.q₁ s) (𝓞 (P.N s))).derivative.eval z := by
      have h1' := congrArg (aeval z) (congrArg Polynomial.derivative hQ)
      simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1'
      rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic] at h1'
      exact ⟨aeval z Q, h1'⟩
    have hcycl_dvd : (cyclotomic (P.q₁ s) (𝓞 (P.N s))).derivative.eval z ∣
        (P.q₁ s : 𝓞 (P.N s)) := by
      set f : (𝓞 (P.N s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.N s))
      have hroot : f.eval z = 0 := hz.isRoot_cyclotomic NeZero.one_le
      obtain ⟨R, hR⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
      refine ⟨R.eval z * z, ?_⟩
      calc (P.q₁ s : 𝓞 (P.N s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.N s))[X]).derivative.eval z * z := by
            simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, NeZero.ne]
        _ = f.derivative.eval z * (R.eval z * z) := by simp [hR, hroot, mul_assoc]
    have hmem_span : (P.q₁ s : 𝓞 (P.N s)) ∈ Ideal.span {aeval z (minpoly (𝓞 P.M') z).derivative} :=
      Ideal.mem_span_singleton.2 (hderiv_dvd.trans hcycl_dvd)
    rw [← hcond] at hmem_span
    exact Ideal.mul_le_right hmem_span
  have h1' : ((NumberField.discr P.M').natAbs : 𝓞 (P.N s)) ∈
      Ideal.map (algebraMap (𝓞 P.M') (𝓞 (P.N s))) (differentIdeal ℤ (𝓞 P.M')) := by
    simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 P.M') (𝓞 (P.N s))) h1
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.M') (𝓞 (P.N s)), Nat.cast_mul,
    mul_comm (differentIdeal (𝓞 P.M') (𝓞 (P.N s)))]
  exact Ideal.mul_mem_mul h1' h2

/-- Every maximal ideal `𝔓` of `𝓞 (P.N s)` lying above `(ℓ_δ : ℤ)` is unramified over `ℤ`
(`e(𝔓 | ℤ) = 1`), since `ℓ_δ ∤ disc M' · q₁ s`. -/
lemma ramificationIdx_N_over_ellDelta_eq_one (𝔓 : Ideal (𝓞 (P.N s))) (h𝔓_max : 𝔓.IsMaximal)
    (hcom : 𝔓.comap (algebraMap ℤ (𝓞 (P.N s))) = Ideal.span {(P.ellDelta : ℤ)}) :
    Ideal.ramificationIdx 𝔓 ℤ = 1 := by
  have : Fact P.ellDelta.Prime := ⟨P.ellDelta_prime⟩
  have h𝔓_ne : 𝔓 ≠ ⊥ := isMaximal_ne_bot (P.N s) h𝔓_max
  have h𝔓_over : 𝔓.LiesOver (Ideal.span {(P.ellDelta : ℤ)}) := ⟨hcom.symm⟩
  have hpos : 0 < Ideal.ramificationIdx 𝔓 ℤ :=
    Ideal.ramificationIdx_pos ℤ (q := 𝔓)
  by_contra hne
  have hge2 : 2 ≤ Ideal.ramificationIdx 𝔓 ℤ := by omega
  have hmap_ne : (Ideal.span {(P.ellDelta : ℤ)}).map (algebraMap ℤ (𝓞 (P.N s))) ≠ ⊥ := by
    intro hbot
    have hmem : (P.ellDelta : 𝓞 (P.N s)) ∈ (⊥ : Ideal (𝓞 (P.N s))) := by
      rw [← hbot]
      simpa using Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 (P.N s)))
        (Ideal.subset_span (Set.mem_singleton (P.ellDelta : ℤ)))
    exact P.ellDelta_prime.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 hmem))
  have hge2' : 2 ≤ Ideal.ramificationIdx' (Ideal.span {(P.ellDelta : ℤ)}) 𝔓 := by
    rwa [Ideal.ramificationIdx'_eq_ramificationIdx' (Ideal.span {(P.ellDelta : ℤ)}) 𝔓 hmap_ne]
  have hle_sq : Ideal.map (algebraMap ℤ (𝓞 (P.N s))) (Ideal.span {(P.ellDelta : ℤ)}) ≤ 𝔓 ^ 2 :=
    Ideal.le_pow_of_le_ramificationIdx' hge2'
  have hell_sq : (P.ellDelta : 𝓞 (P.N s)) ∈ 𝔓 ^ 2 := by
    have hmem : algebraMap ℤ (𝓞 (P.N s)) (P.ellDelta : ℤ) ∈
        Ideal.map (algebraMap ℤ (𝓞 (P.N s))) (Ideal.span {(P.ellDelta : ℤ)}) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    simpa using hle_sq hmem
  have hdvd_diff : 𝔓 ∣ differentIdeal ℤ (𝓞 (P.N s)) := New.dvd_differentIdeal_of_mem_sq hell_sq
  have hmem_diff : (((NumberField.discr P.M').natAbs * P.q₁ s : ℕ) : 𝓞 (P.N s)) ∈ 𝔓 :=
    Ideal.le_of_dvd hdvd_diff (P.discM'_mul_q₁_mem_differentIdeal_N s)
  have hmem_Z : (((NumberField.discr P.M').natAbs * P.q₁ s : ℕ) : ℤ) ∈
      Ideal.span {(P.ellDelta : ℤ)} := by
    rw [← hcom]; simpa using hmem_diff
  have hdvd_nat : P.ellDelta ∣ (NumberField.discr P.M').natAbs * P.q₁ s := by
    exact_mod_cast Ideal.mem_span_singleton.1 hmem_Z
  rcases P.ellDelta_prime.dvd_mul.1 hdvd_nat with hdisc | hq₁
  · exact P.ellDelta_not_dvd_discM' (Int.dvd_natAbs.1 (by exact_mod_cast hdisc))
  · exact P.ellDelta_not_dvd_q₁ s hq₁

/-- `X^2 + δ` is irreducible over `P.N s`. -/
lemma irreducible_deltaPoly_N : Irreducible (P.deltaPoly (P.N s)) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by
    rw [P.deltaPoly_natDegree]; norm_num) fun a ha ↦ ?_
  have ha_sq : a ^ 2 = -algebraMap P.F (P.N s) (P.δ : P.F) := by
    simp only [deltaPoly, Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_C] at ha
    linear_combination ha
  have hδ_int : IsIntegral ℤ (algebraMap P.F (P.N s) (P.δ : P.F)) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := P.δ.2
    refine ⟨p, hp_monic, ?_⟩
    have h := congrArg (algebraMap P.F (P.N s)) hp_eval
    rw [Polynomial.hom_eval₂, map_zero] at h
    rwa [Subsingleton.elim (algebraMap ℤ (P.N s))
      ((algebraMap P.F (P.N s)).comp (algebraMap ℤ P.F))]
  have ha_int : IsIntegral ℤ a := IsIntegral.of_pow (by norm_num : 0 < 2) (ha_sq ▸ hδ_int.neg)
  let b : 𝓞 (P.N s) := ⟨a, ha_int⟩
  have hb_sq : b ^ 2 = -algebraMap (𝓞 P.F) (𝓞 (P.N s)) P.δ := by
    apply NumberField.RingOfIntegers.coe_injective
    change a ^ 2 = -algebraMap P.F (P.N s) (P.δ : P.F)
    exact ha_sq
  have : (Ideal.span {P.δ}).IsMaximal := P.span_delta_isMaximal
  obtain ⟨𝔓, h𝔓_max, h𝔓_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (P.N s)) (Ideal.span {P.δ})
  have hδ_mem : algebraMap (𝓞 P.F) (𝓞 (P.N s)) P.δ ∈ 𝔓 := by
    have hov : Ideal.span {P.δ} = 𝔓.comap (algebraMap (𝓞 P.F) (𝓞 (P.N s))) := h𝔓_over.over
    rw [← Ideal.mem_comap, ← hov]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hb_mem : b ∈ 𝔓 :=
    h𝔓_max.isPrime.mem_of_pow_mem 2 (hb_sq.symm ▸ neg_mem hδ_mem)
  have hδ_mem_sq : algebraMap (𝓞 P.F) (𝓞 (P.N s)) P.δ ∈ 𝔓 ^ 2 := by
    have h1 : b ^ 2 ∈ 𝔓 ^ 2 := by
      rw [sq, sq]
      exact Ideal.mul_mem_mul hb_mem hb_mem
    have : algebraMap (𝓞 P.F) (𝓞 (P.N s)) P.δ = -(b ^ 2) := by rw [hb_sq, neg_neg]
    rw [this]
    exact neg_mem h1
  have hell_mem_δ : (P.ellDelta : 𝓞 P.F) ∈ Ideal.span {P.δ} :=
    Ideal.absNorm_mem (Ideal.span {P.δ})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hell_mem_δ
  have hell_mem_sq : (P.ellDelta : 𝓞 (P.N s)) ∈ 𝔓 ^ 2 := by
    have hmap := congrArg (algebraMap (𝓞 P.F) (𝓞 (P.N s))) hc
    simp only [map_natCast, map_mul] at hmap
    rw [hmap]
    exact Ideal.mul_mem_right _ (𝔓 ^ 2) hδ_mem_sq
  have : Fact P.ellDelta.Prime := ⟨P.ellDelta_prime⟩
  have hdvd_diff : 𝔓 ∣ differentIdeal ℤ (𝓞 (P.N s)) :=
    New.dvd_differentIdeal_of_mem_sq hell_mem_sq
  have hmem_diff : (((NumberField.discr P.M').natAbs * P.q₁ s : ℕ) : 𝓞 (P.N s)) ∈ 𝔓 :=
    Ideal.le_of_dvd hdvd_diff (P.discM'_mul_q₁_mem_differentIdeal_N s)
  have hmem_span_δ :
      (((NumberField.discr P.M').natAbs * P.q₁ s : ℕ) : 𝓞 P.F) ∈ Ideal.span {P.δ} := by
    rw [h𝔓_over.over]
    simpa [Ideal.mem_comap] using hmem_diff
  have hdvd_pow : P.ellDelta ∣ ((NumberField.discr P.M').natAbs * P.q₁ s) ^ P.g := by
    have hle : Ideal.span {(((NumberField.discr P.M').natAbs * P.q₁ s : ℕ) : 𝓞 P.F)} ≤
        Ideal.span {P.δ} := (Ideal.span_singleton_le_iff_mem _).2 hmem_span_δ
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hd
  have hdvd_nat : P.ellDelta ∣ (NumberField.discr P.M').natAbs * P.q₁ s :=
    P.ellDelta_prime.dvd_of_dvd_pow hdvd_pow
  rcases P.ellDelta_prime.dvd_mul.1 hdvd_nat with hdisc | hq₁
  · exact P.ellDelta_not_dvd_discM' (Int.dvd_natAbs.1 (by exact_mod_cast hdisc))
  · exact P.ellDelta_not_dvd_q₁ s hq₁

instance instFactIrreducibleDeltaPolyN : Fact (Irreducible (P.deltaPoly (P.N s))) :=
  ⟨P.irreducible_deltaPoly_N s⟩

lemma irreducible_deltaPoly_M' : Irreducible (P.deltaPoly P.M') := by
  refine (P.deltaPoly_monic P.M').irreducible_of_irreducible_map (algebraMap P.M' (P.N 0)) _ ?_
  have hmap : (P.deltaPoly P.M').map (algebraMap P.M' (P.N 0)) = P.deltaPoly (P.N 0) := by
    simp [deltaPoly, ← IsScalarTower.algebraMap_apply P.F P.M' (P.N 0)]
  rw [hmap]
  exact P.irreducible_deltaPoly_N 0

instance instFactIrreducibleDeltaPolyM' : Fact (Irreducible (P.deltaPoly P.M')) :=
  ⟨P.irreducible_deltaPoly_M'⟩

lemma irreducible_deltaPoly_F : Irreducible (P.deltaPoly P.F) := by
  refine (P.deltaPoly_monic P.F).irreducible_of_irreducible_map (algebraMap P.F (P.N 0)) _ ?_
  have hmap : (P.deltaPoly P.F).map (algebraMap P.F (P.N 0)) = P.deltaPoly (P.N 0) := by
    simp [deltaPoly]
  rw [hmap]
  exact P.irreducible_deltaPoly_N 0

instance instFactIrreducibleDeltaPolyF : Fact (Irreducible (P.deltaPoly P.F)) :=
  ⟨P.irreducible_deltaPoly_F⟩

/-- The CM quadratic extension `L = F(√-δ)` over `F`. -/
abbrev L : Type := AdjoinRoot (P.deltaPoly P.F)

instance instNumberFieldL : NumberField P.L := by
  have : Module.Finite P.F P.L :=
    (AdjoinRoot.powerBasis (P.irreducible_deltaPoly_F).ne_zero).finite
  exact NumberField.of_module_finite P.F P.L

/-- The chosen square root `√-δ ∈ L`. -/
def sqrtNegDelta : P.L := AdjoinRoot.root (P.deltaPoly P.F)

lemma sqrtNegDelta_sq : P.sqrtNegDelta ^ 2 = -algebraMap P.F P.L (P.δ : P.F) := by
  have h0 : eval₂ (algebraMap P.F P.L) P.sqrtNegDelta (P.deltaPoly P.F) = 0 :=
    AdjoinRoot.eval₂_root (P.deltaPoly P.F)
  simp only [deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C] at h0
  linear_combination h0

/-- For every embedding `φ : L →+* ℂ`, `φ(√-δ)` is purely imaginary with nonzero imaginary part. -/
lemma embedding_sqrtNegDelta_re_and_im_ne_zero (φ : P.L →+* ℂ) :
    (φ P.sqrtNegDelta).re = 0 ∧ (φ P.sqrtNegDelta).im ≠ 0 := by
  have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap P.F P.L)) :=
    NumberField.IsTotallyReal.complexEmbedding_isReal _
  let ψ : P.F →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
  have hδ_pos : 0 < ψ (P.δ : P.F) := P.delta_isTotallyPositive ψ
  have hδ_eq : φ (algebraMap P.F P.L (P.δ : P.F)) = (ψ (P.δ : P.F) : ℂ) :=
    (ComplexEmbedding.IsReal.coe_embedding_apply hreal (P.δ : P.F)).symm
  have hsq : (φ P.sqrtNegDelta) ^ 2 = -(ψ (P.δ : P.F) : ℂ) := by
    rw [← map_pow, P.sqrtNegDelta_sq, map_neg, hδ_eq]
  have hre_sq : (φ P.sqrtNegDelta).re ^ 2 - (φ P.sqrtNegDelta).im ^ 2 = -ψ (P.δ : P.F) := by
    have := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using this
  have him_sq : (φ P.sqrtNegDelta).re = 0 ∨ (φ P.sqrtNegDelta).im = 0 := by
    have := congrArg Complex.im hsq
    simpa [sq, Complex.mul_im, two_mul, mul_comm, mul_left_comm] using this
  have him_ne : (φ P.sqrtNegDelta).im ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, sub_zero] at hre_sq
    nlinarith [sq_nonneg (φ P.sqrtNegDelta).re]
  exact ⟨him_sq.resolve_right him_ne, him_ne⟩

instance instIsTotallyComplexL : IsTotallyComplex P.L where
  isComplex := fun v ↦ by
    rw [InfinitePlace.isComplex_iff]
    intro hreal
    have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) P.sqrtNegDelta
    have him0 : (v.embedding P.sqrtNegDelta).im = 0 := by
      have := congrArg Complex.im hconj
      change (starRingEnd ℂ (v.embedding P.sqrtNegDelta)).im = (v.embedding P.sqrtNegDelta).im at this
      rw [Complex.conj_im] at this
      linarith
    exact (P.embedding_sqrtNegDelta_re_and_im_ne_zero v.embedding).2 him0

instance instIsCMFieldL : IsCMField P.L := by
  refine New.isCMField_of_forall_exists_conj P.L fun x ↦ ?_
  induction x using AdjoinRoot.induction_on with | ih q =>
  refine ⟨Polynomial.aeval (-P.sqrtNegDelta) q, fun φ ↦ ?_⟩
  have hroot : φ (-P.sqrtNegDelta) = star (φ P.sqrtNegDelta) := by
    obtain ⟨hre, _⟩ := P.embedding_sqrtNegDelta_re_and_im_ne_zero φ
    apply Complex.ext <;> simp [hre]
  have hcoeff (a : P.F) : φ (algebraMap P.F P.L a) = star (φ (algebraMap P.F P.L a)) := by
    have hreal : ComplexEmbedding.IsReal (φ.comp (algebraMap P.F P.L)) :=
      NumberField.IsTotallyReal.complexEmbedding_isReal _
    have hconj := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hreal) a
    exact hconj.symm
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, map_mul, map_pow, star_sum, star_mul', star_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [hcoeff (q.coeff i), hroot]
  rfl

/-- Canonical CM type on `L = F(√-δ)`: at each infinite place `v` of `L`, choose the unique
embedding `Φ v` inducing `v` with `0 < (Φ v √-δ).im`. -/
instance instCMTypeL : New.CMType P.L where
  Φ v :=
    if 0 < (v.embedding P.sqrtNegDelta).im then v.embedding
    else ComplexEmbedding.conjugate v.embedding
  mk_Φ v := by
    split_ifs <;> simp

lemma phi_L_sqrtNegDelta_im_pos (v : InfinitePlace P.L) :
    0 < (New.Φ v P.sqrtNegDelta).im := by
  change 0 < ((if 0 < (v.embedding P.sqrtNegDelta).im then v.embedding
    else ComplexEmbedding.conjugate v.embedding) P.sqrtNegDelta).im
  split_ifs with h
  · exact h
  · have hne := (P.embedding_sqrtNegDelta_re_and_im_ne_zero v.embedding).2
    change 0 < (starRingEnd ℂ (v.embedding P.sqrtNegDelta)).im
    rw [Complex.conj_im]
    linarith [lt_of_le_of_ne (not_lt.1 h) hne]

/-- The base CM field `L₀ = M'(√-δ) = L · M'`. -/
abbrev L₀ : Type := AdjoinRoot (P.deltaPoly P.M')

instance instNumberFieldL₀ : NumberField P.L₀ := by
  have : Module.Finite P.M' P.L₀ :=
    (AdjoinRoot.powerBasis (P.irreducible_deltaPoly_M').ne_zero).finite
  exact NumberField.of_module_finite P.M' P.L₀

/-- The absolute discriminant `|disc (L · M')|` of the fixed base field `L₀ = L · M'`. -/
def absDiscBase : ℕ := (NumberField.discr P.L₀).natAbs

lemma absDiscBase_pos : 0 < P.absDiscBase :=
  Int.natAbs_pos.2 (NumberField.discr_ne_zero P.L₀)

instance instNeZeroAbsDiscBase : NeZero P.absDiscBase := ⟨P.absDiscBase_pos.ne'⟩

/-- The fixed Galois closure `Mtilde = (L · M')^gal` inside `AlgebraicClosure ℚ`. -/
def Mtilde : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.normalClosure ℚ P.L₀ (AlgebraicClosure ℚ)

/-- The top CM field `E s = N s(√-δ) = L · M'(ζ_{q₁})`. -/
abbrev E : Type := AdjoinRoot (P.deltaPoly (P.N s))

instance instNumberFieldE : NumberField (P.E s) := by
  have : Module.Finite (P.N s) (P.E s) :=
    (AdjoinRoot.powerBasis (P.irreducible_deltaPoly_N s).ne_zero).finite
  exact NumberField.of_module_finite (P.N s) (P.E s)

/-- The chosen square root `√-δ ∈ E s`. -/
def sqrtNegDeltaInE : P.E s := AdjoinRoot.root (P.deltaPoly (P.N s))

lemma sqrtNegDeltaInE_sq : P.sqrtNegDeltaInE s ^ 2 = -algebraMap P.F (P.E s) (P.δ : P.F) := by
  have h0 : eval₂ (algebraMap (P.N s) (P.E s)) (P.sqrtNegDeltaInE s) (P.deltaPoly (P.N s)) = 0 :=
    AdjoinRoot.eval₂_root (P.deltaPoly (P.N s))
  simp only [deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C,
    ← IsScalarTower.algebraMap_apply P.F (P.N s) (P.E s)] at h0
  linear_combination h0

/-- Canonical `P.F`-embedding `L →ₐ[F] E s` sending `√-δ` to `√-δ`. -/
def LToE : P.L →ₐ[P.F] P.E s :=
  AdjoinRoot.liftAlgHom (P.deltaPoly P.F) (Algebra.ofId P.F (P.E s))
    (P.sqrtNegDeltaInE s) (by
      simp only [deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C]
      change P.sqrtNegDeltaInE s ^ 2 + algebraMap P.F (P.E s) (P.δ : P.F) = 0
      linear_combination P.sqrtNegDeltaInE_sq s)

instance instAlgebraLE : Algebra P.L (P.E s) := (P.LToE s).toRingHom.toAlgebra

instance instIsScalarTowerFLE : IsScalarTower P.F P.L (P.E s) :=
  IsScalarTower.of_algebraMap_eq' ((P.LToE s).comp_algebraMap.symm)

lemma algebraMap_L_E_sqrtNegDelta :
    algebraMap P.L (P.E s) P.sqrtNegDelta = P.sqrtNegDeltaInE s :=
  AdjoinRoot.liftAlgHom_root ..

/-- Canonical `P.M'`-embedding `L₀ →ₐ[M'] E s` sending `√-δ` to `√-δ`. -/
def L₀ToE : P.L₀ →ₐ[P.M'] P.E s :=
  AdjoinRoot.liftAlgHom (P.deltaPoly P.M') (Algebra.ofId P.M' (P.E s))
    (P.sqrtNegDeltaInE s) (by
      simp only [deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C]
      change P.sqrtNegDeltaInE s ^ 2 + algebraMap P.M' (P.E s) (algebraMap P.F P.M' (P.δ : P.F)) = 0
      have hmap : algebraMap P.M' (P.E s) (algebraMap P.F P.M' (P.δ : P.F)) =
          algebraMap P.F (P.E s) (P.δ : P.F) := by
        rw [IsScalarTower.algebraMap_apply P.M' (P.N s) (P.E s),
          ← IsScalarTower.algebraMap_apply P.F P.M' (P.N s),
          ← IsScalarTower.algebraMap_apply P.F (P.N s) (P.E s)]
      rw [hmap]
      linear_combination P.sqrtNegDeltaInE_sq s)

instance instAlgebraL₀E : Algebra P.L₀ (P.E s) := (P.L₀ToE s).toRingHom.toAlgebra

instance instIsScalarTowerM'L₀E : IsScalarTower P.M' P.L₀ (P.E s) :=
  IsScalarTower.of_algebraMap_eq' ((P.L₀ToE s).comp_algebraMap.symm)

instance instIsTotallyComplexE : IsTotallyComplex (P.E s) :=
  isTotallyComplex_of_algebra P.L (P.E s)

/-- Explicit `IsCMField (P.E s)` via `New.isCMField_of_forall_exists_conj` (NO `IsAbelianGalois ℚ`). -/
instance instIsCMFieldE : IsCMField (P.E s) := by
  classical
  choose conjN hconjN using P.exists_conj_N s
  refine New.isCMField_of_forall_exists_conj P.L fun x ↦ ?_
  induction x using AdjoinRoot.induction_on with | ih q =>
  let q' : (P.N s)[X] := ∑ i ∈ q.support, Polynomial.monomial i (conjN (q.coeff i))
  refine ⟨Polynomial.aeval (-P.sqrtNegDeltaInE s) q', fun φ ↦ ?_⟩
  have hroot : φ (-P.sqrtNegDeltaInE s) = star (φ (P.sqrtNegDeltaInE s)) := by
    have hre := (P.embedding_sqrtNegDelta_re_and_im_ne_zero (φ.comp (algebraMap P.L (P.E s)))).1
    rw [RingHom.comp_apply, P.algebraMap_L_E_sqrtNegDelta s] at hre
    apply Complex.ext <;> simp [hre]
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.aeval_def]
  have hq'_eval : Polynomial.eval₂ (algebraMap (P.N s) (P.E s)) (-P.sqrtNegDeltaInE s) q' =
      ∑ i ∈ q.support,
        algebraMap (P.N s) (P.E s) (conjN (q.coeff i)) * (-P.sqrtNegDeltaInE s) ^ i := by
    change (Polynomial.eval₂RingHom (algebraMap (P.N s) (P.E s)) (-P.sqrtNegDeltaInE s)) q' = _
    simp only [q', map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
  rw [hq'_eval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [map_sum, map_mul, map_pow, hroot, star_sum, star_mul', star_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hci : φ (algebraMap (P.N s) (P.E s) (conjN (q.coeff i))) =
      star (φ (algebraMap (P.N s) (P.E s) (q.coeff i))) :=
    hconjN (q.coeff i) (φ.comp (algebraMap (P.N s) (P.E s)))
  rw [hci]
  rfl

/-- The chosen primitive `q₁`-th root of unity `ζ ∈ E s`. -/
def ζ : P.E s := algebraMap (P.N s) (P.E s) (P.zetaN s)

lemma isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.q₁ s) :=
  (P.isPrimitiveRoot_zetaN s).map_of_injective (algebraMap (P.N s) (P.E s)).injective

/-- `E s` contains a primitive `5040`-th root of unity (since `5040 ∣ 18480 * 3 ∣ q₁ s`). -/
instance instHasPrimitiveRoot5040E : New.HasPrimitiveRoot5040 (P.E s) where
  exists_primitive_root := by
    have h_three : 3 ∣ towerDeg s := (dvd_pow_self 3 (Nat.succ_ne_zero _)).mul_right _
    have h_dvd : 5040 ∣ P.q₁ s := (by norm_num : 5040 ∣ 18480 * 3).trans (mul_dvd_mul P.dvd_q₀ h_three)
    exact ⟨P.ζ s ^ (P.q₁ s / 5040),
      (P.isPrimitiveRoot_zeta s).pow (mul_pos P.q₀_pos (NeZero.pos _))
        (Nat.div_mul_cancel h_dvd).symm⟩

@[simp]
lemma star_zeta : star (P.ζ s) = (P.ζ s)⁻¹ := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace (P.E s)) := inferInstance
  let φ : P.E s →+* ℂ := v.embedding
  have hnorm : ‖φ (P.ζ s)‖ = 1 :=
    ((P.isPrimitiveRoot_zeta s).map_of_injective φ.injective).norm'_eq_one (NeZero.ne _)
  exact φ.injective (by rw [New.map_star_complex, map_inv₀, Complex.inv_eq_conj hnorm]; rfl)

/-- The infinite places of `E s` (not assumed to carry a `CommGroup` structure). -/
protected abbrev Φ : Type := InfinitePlace (P.E s)

/-- Canonical lifted CM type on `E s`: choose the unique embedding `Φ v` inducing `v` with
`0 < (Φ v √-δ).im` (extending the canonical CM type `Φ_L` of `L`). -/
instance instCMTypeE : New.CMType (P.E s) where
  Φ v :=
    if 0 < (v.embedding (P.sqrtNegDeltaInE s)).im then v.embedding
    else ComplexEmbedding.conjugate v.embedding
  mk_Φ v := by
    split_ifs <;> simp

lemma phi_E_sqrtNegDelta_im_pos (v : P.Φ s) : 0 < (New.Φ v (P.sqrtNegDeltaInE s)).im := by
  change 0 < ((if 0 < (v.embedding (P.sqrtNegDeltaInE s)).im then v.embedding
    else ComplexEmbedding.conjugate v.embedding) (P.sqrtNegDeltaInE s)).im
  split_ifs with h
  · exact h
  · have hne := (P.embedding_sqrtNegDelta_re_and_im_ne_zero
      (v.embedding.comp (algebraMap P.L (P.E s)))).2
    rw [RingHom.comp_apply, P.algebraMap_L_E_sqrtNegDelta s] at hne
    change 0 < (starRingEnd ℂ (v.embedding (P.sqrtNegDeltaInE s))).im
    rw [Complex.conj_im]
    linarith [lt_of_le_of_ne (not_lt.1 h) hne]

/-- Characterization of `Φ v`: if `φ : E s →+* ℂ` has `0 < (φ √-δ).im`, then `Φ (mk φ) = φ`. -/
lemma phi_mk_eq_of_im_pos {φ : P.E s →+* ℂ} (h : 0 < (φ (P.sqrtNegDeltaInE s)).im) :
    New.Φ (InfinitePlace.mk φ) = φ := by
  have hmk : InfinitePlace.mk (New.Φ (InfinitePlace.mk φ)) = InfinitePlace.mk φ :=
    New.PlaceEmbedding.mk_Φ _
  rcases InfinitePlace.mk_eq_iff.1 hmk with heq | hconj
  · exact heq
  · have hpos := P.phi_E_sqrtNegDelta_im_pos s (InfinitePlace.mk φ)
    rw [← hconj] at h
    change 0 < (starRingEnd ℂ (New.Φ (InfinitePlace.mk φ) (P.sqrtNegDeltaInE s))).im at h
    rw [Complex.conj_im] at h
    linarith

lemma phi_E_comp_L_eq_phi_L (v : P.Φ s) :
    (New.Φ v).comp (algebraMap P.L (P.E s)) = New.Φ (v.comap (algebraMap P.L (P.E s))) := by
  set φL : P.L →+* ℂ := (New.Φ v).comp (algebraMap P.L (P.E s))
  have hmk : InfinitePlace.mk φL = v.comap (algebraMap P.L (P.E s)) := by
    rw [← New.PlaceEmbedding.mk_Φ v, InfinitePlace.comap_mk]
  have hmk2 : InfinitePlace.mk (New.Φ (v.comap (algebraMap P.L (P.E s)))) = InfinitePlace.mk φL :=
    (New.PlaceEmbedding.mk_Φ _).trans hmk.symm
  rcases InfinitePlace.mk_eq_iff.1 hmk2 with heq | hconj
  · exact heq.symm
  · have h1 := P.phi_L_sqrtNegDelta_im_pos (v.comap (algebraMap P.L (P.E s)))
    have h2 : 0 < (φL P.sqrtNegDelta).im := by
      simpa [φL, P.algebraMap_L_E_sqrtNegDelta s] using P.phi_E_sqrtNegDelta_im_pos s v
    rw [← hconj] at h2
    change 0 < (starRingEnd ℂ (New.Φ (v.comap (algebraMap P.L (P.E s))) P.sqrtNegDelta)).im at h2
    rw [Complex.conj_im] at h2
    linarith

/-! ### Bijection `P.Φ s ≃ (P.N s →+* ℂ)`, `aPlaces`, `conjPlaces`, and degrees -/

lemma liftEmbN_eval (ψ : P.N s →+* ℂ) :
    let hreal : ComplexEmbedding.IsReal (ψ.comp (algebraMap P.F (P.N s))) :=
      NumberField.IsTotallyReal.complexEmbedding_isReal _
    let ψR : P.F →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
    eval₂ ψ (Complex.I * (Real.sqrt (ψR (P.δ : P.F)) : ℂ)) (P.deltaPoly (P.N s)) = 0 := by
  intro hreal ψR
  have hδ_pos : 0 < ψR (P.δ : P.F) := P.delta_isTotallyPositive ψR
  have hδ_eq : ψ (algebraMap P.F (P.N s) (P.δ : P.F)) = (ψR (P.δ : P.F) : ℂ) :=
    (ComplexEmbedding.IsReal.coe_embedding_apply hreal (P.δ : P.F)).symm
  simp only [deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C, hδ_eq]
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hδ_pos.le]
  ring

/-- Canonical lift of any complex embedding `ψ : N s →+* ℂ` to `E s →+* ℂ` with `im(√-δ) > 0`. -/
def liftEmbN (ψ : P.N s →+* ℂ) : P.E s →+* ℂ :=
  let hreal : ComplexEmbedding.IsReal (ψ.comp (algebraMap P.F (P.N s))) :=
    NumberField.IsTotallyReal.complexEmbedding_isReal _
  let ψR : P.F →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
  AdjoinRoot.lift ψ (Complex.I * (Real.sqrt (ψR (P.δ : P.F)) : ℂ)) (P.liftEmbN_eval s ψ)

lemma liftEmbN_comp_algebraMap (ψ : P.N s →+* ℂ) :
    (P.liftEmbN s ψ).comp (algebraMap (P.N s) (P.E s)) = ψ := by
  ext x
  exact AdjoinRoot.lift_of (P.liftEmbN_eval s ψ)

lemma liftEmbN_sqrtNegDelta_im_pos (ψ : P.N s →+* ℂ) :
    0 < (P.liftEmbN s ψ (P.sqrtNegDeltaInE s)).im := by
  have hreal : ComplexEmbedding.IsReal (ψ.comp (algebraMap P.F (P.N s))) :=
    NumberField.IsTotallyReal.complexEmbedding_isReal _
  let ψR : P.F →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
  have hδ_pos : 0 < ψR (P.δ : P.F) := P.delta_isTotallyPositive ψR
  change 0 < (AdjoinRoot.lift ψ (Complex.I * (Real.sqrt (ψR (P.δ : P.F)) : ℂ))
    (P.liftEmbN_eval s ψ) (AdjoinRoot.root (P.deltaPoly (P.N s)))).im
  rw [AdjoinRoot.lift_root]
  simpa using Real.sqrt_pos.2 hδ_pos

/-- Canonical bijection `P.Φ s ≃ (P.N s →+* ℂ)` sending `v` to `(Φ v)|_{N s}`. -/
def placeEquivEmbN : P.Φ s ≃ (P.N s →+* ℂ) where
  toFun v := (New.Φ v).comp (algebraMap (P.N s) (P.E s))
  invFun ψ := InfinitePlace.mk (P.liftEmbN s ψ)
  left_inv v := by
    dsimp only
    let ψ := (New.Φ v).comp (algebraMap (P.N s) (P.E s))
    have h1 : (P.liftEmbN s ψ).comp (AdjoinRoot.of (P.deltaPoly (P.N s))) =
        (New.Φ v).comp (AdjoinRoot.of (P.deltaPoly (P.N s))) :=
      P.liftEmbN_comp_algebraMap s ψ
    have hpos1 := P.liftEmbN_sqrtNegDelta_im_pos s ψ
    have hpos2 := P.phi_E_sqrtNegDelta_im_pos s v
    have hsq1 : (P.liftEmbN s ψ (P.sqrtNegDeltaInE s)) ^ 2 =
        (New.Φ v (P.sqrtNegDeltaInE s)) ^ 2 := by
      rw [← map_pow, ← map_pow, P.sqrtNegDeltaInE_sq s, map_neg, map_neg,
        IsScalarTower.algebraMap_apply P.F (P.N s) (P.E s)]
      have := RingHom.congr_fun h1 (algebraMap P.F (P.N s) (P.δ : P.F))
      simpa [ψ] using congrArg Neg.neg this
    have hroot : P.liftEmbN s ψ (P.sqrtNegDeltaInE s) = New.Φ v (P.sqrtNegDeltaInE s) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq1 with heq | hneg
      · exact heq
      · exfalso
        have him := congrArg Complex.im hneg
        simp only [Complex.neg_im] at him
        linarith
    have hemb : P.liftEmbN s ψ = New.Φ v := AdjoinRoot.ringHom_ext h1 hroot
    rw [hemb, New.PlaceEmbedding.mk_Φ v]
  right_inv ψ := by
    dsimp only
    rw [P.phi_mk_eq_of_im_pos s (P.liftEmbN_sqrtNegDelta_im_pos s ψ)]
    exact P.liftEmbN_comp_algebraMap s ψ

lemma finrank_E_over_N : Module.finrank (P.N s) (P.E s) = 2 := by
  rw [(AdjoinRoot.powerBasis (P.irreducible_deltaPoly_N s).ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, P.deltaPoly_natDegree]

/-- The set `Φ_a` of `a`-places: infinite places of `E s` whose CM-type embedding restricts to
`P.baseEmb` on `M''`. -/
def aPlaces : Finset (P.Φ s) :=
  open Classical in
  Finset.univ.filter fun v : P.Φ s ↦ (New.Φ v).comp (algebraMap P.M'' (P.E s)) = P.baseEmb

/-- The set `Φ_conj` of conjugate places: infinite places of `E s` whose CM-type embedding restricts
to `conj ∘ P.baseEmb` on `M''`. -/
def conjPlaces : Finset (P.Φ s) :=
  open Classical in
  Finset.univ.filter fun v : P.Φ s ↦
    (New.Φ v).comp (algebraMap P.M'' (P.E s)) = ComplexEmbedding.conjugate P.baseEmb

lemma mem_aPlaces_iff {v : P.Φ s} :
    v ∈ P.aPlaces s ↔ (New.Φ v).comp (algebraMap P.M'' (P.E s)) = P.baseEmb := by
  classical
  simp [aPlaces]

lemma mem_conjPlaces_iff {v : P.Φ s} :
    v ∈ P.conjPlaces s ↔
      (New.Φ v).comp (algebraMap P.M'' (P.E s)) = ComplexEmbedding.conjugate P.baseEmb := by
  classical
  simp [conjPlaces]

lemma baseEmb_ne_conjugate : P.baseEmb ≠ ComplexEmbedding.conjugate P.baseEmb := by
  intro h
  let ζ₀ : P.M'' := IsCyclotomicExtension.zeta P.q₀ P.M' P.M''
  have hζ₀ : IsPrimitiveRoot ζ₀ P.q₀ := IsCyclotomicExtension.zeta_spec P.q₀ P.M' P.M''
  have h1 : P.baseEmb ζ₀ = starRingEnd ℂ (P.baseEmb ζ₀) := RingHom.congr_fun h ζ₀
  have hnorm : ‖P.baseEmb ζ₀‖ = 1 :=
    (hζ₀.map_of_injective P.baseEmb.injective).norm'_eq_one P.q₀_pos.ne'
  have hz_ne : P.baseEmb ζ₀ ≠ 0 := by
    intro h0
    rw [h0, _root_.norm_zero] at hnorm
    norm_num at hnorm
  have hsq : P.baseEmb ζ₀ ^ 2 = 1 := by
    calc P.baseEmb ζ₀ ^ 2 = P.baseEmb ζ₀ * P.baseEmb ζ₀ := sq _
      _ = P.baseEmb ζ₀ * (P.baseEmb ζ₀)⁻¹ := by
          rw [Complex.inv_eq_conj hnorm]; exact congrArg (P.baseEmb ζ₀ * ·) h1
      _ = 1 := mul_inv_cancel₀ hz_ne
  have hdvd : P.q₀ ∣ 2 := (hζ₀.map_of_injective P.baseEmb.injective).dvd_of_pow_eq_one 2 hsq
  have hle : 18480 ≤ 2 := (Nat.le_of_dvd P.q₀_pos P.dvd_q₀).trans (Nat.le_of_dvd (by norm_num) hdvd)
  omega

lemma disjoint_aPlaces_conjPlaces : Disjoint (P.aPlaces s) (P.conjPlaces s) := by
  rw [Finset.disjoint_left]
  intro v hva hvc
  rw [P.mem_aPlaces_iff s] at hva
  rw [P.mem_conjPlaces_iff s] at hvc
  exact P.baseEmb_ne_conjugate (hva.symm.trans hvc)

/-- Canonical `ℚ`-embedding `CyclotomicField n ℚ →ₐ[ℚ] C` sending `zeta n` to a primitive `n`-th root `z`. -/
private noncomputable def cycloRatLift {n : ℕ} [NeZero n] {C : Type*} [CommRing C] [IsDomain C]
    [Algebra ℚ C] {z : C} (hz : IsPrimitiveRoot z n) : CyclotomicField n ℚ →ₐ[ℚ] C :=
  let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  ((IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).embeddingsEquivPrimitiveRoots C
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm
    ⟨z, (mem_primitiveRoots (NeZero.pos n)).2 hz⟩

private lemma cycloRatLift_zeta {n : ℕ} [NeZero n] {C : Type*} [CommRing C] [IsDomain C]
    [Algebra ℚ C] {z : C} (hz : IsPrimitiveRoot z n) :
    let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
      CyclotomicField.isCyclotomicExtension n ℚ
    cycloRatLift hz (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) = z := by
  let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have h := ((IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).embeddingsEquivPrimitiveRoots C
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).apply_symm_apply
    ⟨z, (mem_primitiveRoots (NeZero.pos n)).2 hz⟩
  exact congrArg Subtype.val h

/-- Diamond intersection for `M'`: inside `Ω`, if `B` is any finite cyclotomic subfield containing
`K₀ = ℚ(ζ_{q₀})`, then `(M_gal ⊔ K₀) ⊓ B = K₀`. -/
lemma normalClosure_M'_sup_cyclo_inf_eq {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω] {m : ℕ} [NeZero m]
    {M_gal K₀ B : IntermediateField ℚ Ω}
    (hM_gal : Nonempty (M_gal ≃ₐ[ℚ] IntermediateField.normalClosure ℚ P.M' (AlgebraicClosure ℚ)))
    [hM_fin : FiniteDimensional ℚ M_gal] [hM_norm : Normal ℚ M_gal]
    [hB_fin : FiniteDimensional ℚ B]
    [IsCyclotomicExtension {P.q₀} ℚ K₀] [IsCyclotomicExtension {m} ℚ B]
    (hK₀B : K₀ ≤ B) :
    (M_gal ⊔ K₀) ⊓ B = K₀ := by
  have hB_ab : IsAbelianGalois ℚ B := IsCyclotomicExtension.isAbelianGalois {m} ℚ B
  have hB_norm : Normal ℚ B := inferInstance
  have hinf_le : M_gal ⊓ B ≤ K₀ := by
    have hK_fin : FiniteDimensional ℚ (M_gal ⊓ B : IntermediateField ℚ Ω) :=
      finiteDimensional_of_le_intermediateField (inf_le_right : M_gal ⊓ B ≤ B)
    let fB : ↥(M_gal ⊓ B : IntermediateField ℚ Ω) →ₐ[ℚ] ↥B :=
      { toFun := fun x ↦ ⟨x.1, x.2.2⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun r ↦ Subtype.ext (by simp) }
    have hK_ab : IsAbelianGalois ℚ ↥(M_gal ⊓ B : IntermediateField ℚ Ω) :=
      hB_ab.of_algHom fB
    obtain ⟨eM⟩ := hM_gal
    let fM : ↥(M_gal ⊓ B : IntermediateField ℚ Ω) →ₐ[ℚ]
        IntermediateField.normalClosure ℚ P.M' (AlgebraicClosure ℚ) :=
      eM.toAlgHom.comp
        { toFun := fun x ↦ ⟨x.1, x.2.1⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun r ↦ Subtype.ext (by simp) }
    let K' : IntermediateField ℚ (IntermediateField.normalClosure ℚ P.M' (AlgebraicClosure ℚ)) :=
      fM.fieldRange
    have eKK' : ↥(M_gal ⊓ B : IntermediateField ℚ Ω) ≃ₐ[ℚ] K' := fieldRangeEquiv fM
    have hK'_ab : IsAbelianGalois ℚ K' := hK_ab.of_algHom eKK'.symm.toAlgHom
    obtain ⟨emb⟩ := P.abelian_normalClosure_M'_le_cyclo K' hK'_ab
    have hq₀2_pos : 0 < P.q₀ / 2 := by
      have : 18480 ≤ P.q₀ := Nat.le_of_dvd P.q₀_pos P.dvd_q₀
      omega
    have : NeZero (P.q₀ / 2) := ⟨hq₀2_pos.ne'⟩
    have hζ₀ : IsPrimitiveRoot (IsCyclotomicExtension.zeta P.q₀ ℚ K₀) P.q₀ :=
      IsCyclotomicExtension.zeta_spec P.q₀ ℚ K₀
    have hζ_half : IsPrimitiveRoot ((IsCyclotomicExtension.zeta P.q₀ ℚ K₀) ^ 2) (P.q₀ / 2) :=
      hζ₀.pow P.q₀_pos (Nat.mul_div_cancel' P.two_dvd_q₀).symm
    let toK₀ : CyclotomicField (P.q₀ / 2) ℚ →ₐ[ℚ] K₀ := cycloRatLift hζ_half
    let fK₀ : ↥(M_gal ⊓ B : IntermediateField ℚ Ω) →ₐ[ℚ] K₀ := toK₀.comp (emb.comp eKK'.toAlgHom)
    have hK_norm : Normal ℚ ↥(M_gal ⊓ B : IntermediateField ℚ Ω) := inferInstance
    exact @intermediateField_le_of_algHom_normal ℚ Ω _ _ _ _ _ (M_gal ⊓ B) K₀
      (finiteDimensional_rat_cast hK_fin) (normal_rat_cast hK_norm) (algHom_rat_cast fK₀)
  exact @sup_inf_eq_of_inf_le ℚ Ω _ _ _ _ _ M_gal K₀ B
    (finiteDimensional_rat_cast hM_fin) (finiteDimensional_rat_cast hB_fin)
    (normal_rat_cast hM_norm) (normal_rat_cast hB_norm) hK₀B hinf_le

/-- The relative degree `[P.N s : P.M'']` equals `towerDeg s` (from `(Q*)`). -/
lemma finrank_N_over_M'' : Module.finrank P.M'' (P.N s) = towerDeg s := by
  let Ω := AlgebraicClosure ℚ
  let iN : P.N s →ₐ[ℚ] Ω := IsAlgClosed.lift
  let iM'' : P.M'' →ₐ[ℚ] Ω := iN.comp (IsScalarTower.toAlgHom ℚ P.M'' (P.N s))
  let iM' : P.M' →ₐ[ℚ] Ω := iM''.comp (IsScalarTower.toAlgHom ℚ P.M' P.M'')
  let A : IntermediateField ℚ Ω := iM''.fieldRange
  let M_gal : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ iM'.fieldRange Ω
  have hM'_fin : FiniteDimensional ℚ iM'.fieldRange :=
    (fieldRangeEquiv iM').toLinearEquiv.finiteDimensional
  have hM_gal_fin : FiniteDimensional ℚ M_gal := normalClosure.is_finiteDimensional ℚ iM'.fieldRange Ω
  have hM_gal_norm : Normal ℚ M_gal := normalClosure.normal ℚ iM'.fieldRange Ω
  have hA_fin : FiniteDimensional ℚ A := (fieldRangeEquiv iM'').toLinearEquiv.finiteDimensional
  let z₁ : Ω := iN (P.zetaN s)
  have hz₁ : IsPrimitiveRoot z₁ (P.q₁ s) :=
    (P.isPrimitiveRoot_zetaN s).map_of_injective iN.injective
  let z₀ : Ω := z₁ ^ towerDeg s
  have hz₀ : IsPrimitiveRoot z₀ P.q₀ := hz₁.pow (NeZero.pos _) (mul_comm _ _)
  let B : IntermediateField ℚ Ω := ℚ⟮z₁⟯
  let K₀ : IntermediateField ℚ Ω := ℚ⟮z₀⟯
  have hB_cyc : IsCyclotomicExtension {P.q₁ s} ℚ B :=
    hz₁.intermediateField_adjoin_isCyclotomicExtension _
  have hK₀_cyc : IsCyclotomicExtension {P.q₀} ℚ K₀ :=
    hz₀.intermediateField_adjoin_isCyclotomicExtension _
  have hB_fin : FiniteDimensional ℚ B :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z₁)
  have hK₀_fin : FiniteDimensional ℚ K₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z₀)
  have hB_norm : Normal ℚ B := (IsCyclotomicExtension.isAbelianGalois {P.q₁ s} ℚ B).to_normal
  have hK₀B : K₀ ≤ B := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z₁) _
  have hK₀A : K₀ ≤ A := by
    rw [IntermediateField.adjoin_simple_le_iff]
    let ζ₀ : P.M'' := IsCyclotomicExtension.zeta P.q₀ P.M' P.M''
    have hζ₀ : IsPrimitiveRoot (iM'' ζ₀) P.q₀ :=
      (IsCyclotomicExtension.zeta_spec P.q₀ P.M' P.M'').map_of_injective iM''.injective
    obtain ⟨k, -, hk⟩ := hζ₀.eq_pow_of_pow_eq_one hz₀.pow_eq_one
    exact ⟨ζ₀ ^ k, by simpa [map_pow] using hk⟩
  have hA_le : A ≤ M_gal ⊔ K₀ := by
    rintro _ ⟨y, rfl⟩
    have : IsCyclotomicExtension {P.q₀} P.M' P.M'' :=
      CyclotomicField.isCyclotomicExtension P.q₀ P.M'
    let ζ₀ : P.M'' := IsCyclotomicExtension.zeta P.q₀ P.M' P.M''
    have hζ₀ : IsPrimitiveRoot ζ₀ P.q₀ := IsCyclotomicExtension.zeta_spec P.q₀ P.M' P.M''
    have hy : y ∈ Algebra.adjoin P.M' ({ζ₀} : Set P.M'') :=
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := P.M') hζ₀) ▸ trivial
    refine Algebra.adjoin_induction (p := fun u _ ↦ iM'' u ∈ M_gal ⊔ K₀)
      (fun b hb ↦ (le_sup_right : K₀ ≤ M_gal ⊔ K₀) ?_)
      (fun a ↦ (le_sup_left : M_gal ≤ M_gal ⊔ K₀) (IntermediateField.le_normalClosure _ ⟨a, rfl⟩))
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hy
    rw [Set.mem_singleton_iff.1 hb]
    obtain ⟨k, -, hk⟩ := hz₀.eq_pow_of_pow_eq_one (ξ := iM'' ζ₀)
      (by rw [← map_pow, hζ₀.pow_eq_one, map_one])
    rw [← hk]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z₀) k
  have hM_gal_eqv : Nonempty (M_gal ≃ₐ[ℚ] IntermediateField.normalClosure ℚ P.M' Ω) :=
    ⟨IntermediateField.equivOfEq (normalClosure_fieldRange_eq iM')⟩
  have hinf_eq : A ⊓ B = K₀ := by
    have hupper := P.normalClosure_M'_sup_cyclo_inf_eq (m := P.q₁ s) hM_gal_eqv hK₀B
    exact le_antisymm ((inf_le_inf_right B hA_le).trans hupper.le) (le_inf hK₀A hK₀B)
  have hsup_eq : A ⊔ B = iN.fieldRange := by
    refine le_antisymm (sup_le (by rintro _ ⟨y, rfl⟩; exact ⟨algebraMap P.M'' (P.N s) y, rfl⟩)
      (by rw [IntermediateField.adjoin_simple_le_iff]; exact ⟨P.zetaN s, rfl⟩)) ?_
    rintro _ ⟨x, rfl⟩
    have : IsCyclotomicExtension {P.q₁ s} P.M'' (P.N s) :=
      CyclotomicField.isCyclotomicExtension (P.q₁ s) P.M''
    have hx : x ∈ Algebra.adjoin P.M'' ({P.zetaN s} : Set (P.N s)) :=
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := P.M'') (P.isPrimitiveRoot_zetaN s)) ▸ trivial
    refine Algebra.adjoin_induction (p := fun u _ ↦ iN u ∈ A ⊔ B)
      (fun b hb ↦ by
        rw [Set.mem_singleton_iff.1 hb]
        exact (le_sup_right : B ≤ A ⊔ B) (IntermediateField.mem_adjoin_simple_self ℚ z₁))
      (fun a ↦ (le_sup_left : A ≤ A ⊔ B) ⟨a, rfl⟩)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hx
  have hdiamond : Module.finrank ℚ ↥(A ⊔ B : IntermediateField ℚ Ω) *
      Module.finrank ℚ ↥(A ⊓ B : IntermediateField ℚ Ω) =
      Module.finrank ℚ A * Module.finrank ℚ B := by
    have hd := @finrank_sup_mul_finrank_inf ℚ Ω _ _ _ _ _ A B
      (finiteDimensional_rat_cast hA_fin)
      (finiteDimensional_rat_cast hB_fin)
      (normal_rat_cast (a₂ := B.algebra') hB_norm)
    convert hd using 2
  rw [hsup_eq, hinf_eq] at hdiamond
  have hA_fin_eq : Module.finrank ℚ A = Module.finrank ℚ P.M'' :=
    (fieldRangeEquiv iM'').symm.toLinearEquiv.finrank_eq
  have hN_fin_eq : Module.finrank ℚ iN.fieldRange = Module.finrank ℚ (P.N s) :=
    (fieldRangeEquiv iN).symm.toLinearEquiv.finrank_eq
  have hB_deg : Module.finrank ℚ B = (P.q₁ s).totient :=
    IsCyclotomicExtension.Rat.finrank (P.q₁ s) B
  have hK₀_deg : Module.finrank ℚ K₀ = P.q₀.totient :=
    IsCyclotomicExtension.Rat.finrank P.q₀ K₀
  have htot : (P.q₁ s).totient = P.q₀.totient * towerDeg s := by
    have hexp : expand ℂ (towerDeg s) (cyclotomic P.q₀ ℂ) = cyclotomic (P.q₁ s) ℂ := by
      rw [q₁, towerDeg, expand_mul, expand_pow_cyclotomic Nat.prime_two P.two_dvd_q₀,
        expand_pow_cyclotomic Nat.prime_three (P.three_dvd_q₀.mul_right _), mul_right_comm, mul_assoc]
    simp [← natDegree_cyclotomic _ ℂ, ← hexp, natDegree_expand]
  rw [hN_fin_eq, hA_fin_eq, hB_deg, hK₀_deg, htot, ← Module.finrank_mul_finrank ℚ P.M'' (P.N s)]
    at hdiamond
  have hpos : 0 < Module.finrank ℚ P.M'' * P.q₀.totient :=
    mul_pos Module.finrank_pos (Nat.totient_pos.2 P.q₀_pos)
  exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)

/-- The number of infinite places of `E s` is `towerDeg s * P.degM''`. -/
lemma numInfPlaces_E : New.Core.numInfPlaces (P.E s) = towerDeg s * P.degM'' := by
  have hcard : New.Core.numInfPlaces (P.E s) = Fintype.card (P.N s →+* ℂ) :=
    Fintype.card_congr (P.placeEquivEmbN s)
  rw [hcard, NumberField.Embeddings.card (P.N s) ℂ, ← Module.finrank_mul_finrank ℚ P.M'' (P.N s),
    P.finrank_N_over_M'' s, degM''_eq_finrank, mul_comm]

open Classical in
/-- Cardinality of any fibre of `(N s →+* ℂ) → (M'' →+* ℂ)` equals `towerDeg s`. -/
lemma card_embN_restrict_eq (ψ₀ : P.M'' →+* ℂ) :
    #{ψ : P.N s →+* ℂ | ψ.comp (algebraMap P.M'' (P.N s)) = ψ₀} = towerDeg s := by
  let _ : Algebra P.M'' ℂ := ψ₀.toAlgebra
  have e : {ψ : P.N s →+* ℂ // ψ.comp (algebraMap P.M'' (P.N s)) = ψ₀} ≃ (P.N s →ₐ[P.M''] ℂ) :=
    { toFun := fun ψ ↦ { ψ.1 with commutes' := fun x ↦ RingHom.congr_fun ψ.2 x }
      invFun := fun f ↦ ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e,
    AlgHom.card P.M'' (P.N s) ℂ, P.finrank_N_over_M'' s]

lemma card_aPlaces_eq_towerDeg : (P.aPlaces s).card = towerDeg s := by
  classical
  rw [aPlaces]
  have h := Finset.card_equiv (P.placeEquivEmbN s) (s := Finset.univ.filter fun v : P.Φ s ↦
      (New.Φ v).comp (algebraMap P.M'' (P.E s)) = P.baseEmb)
    (t := Finset.univ.filter fun ψ : P.N s →+* ℂ ↦
      ψ.comp (algebraMap P.M'' (P.N s)) = P.baseEmb) fun v ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeEquivEmbN, Equiv.coe_fn_mk]
    have hcomp : ((New.Φ v).comp (algebraMap (P.N s) (P.E s))).comp (algebraMap P.M'' (P.N s)) =
        (New.Φ v).comp (algebraMap P.M'' (P.E s)) := by
      ext x
      simp [IsScalarTower.algebraMap_apply P.M'' (P.N s) (P.E s)]
    rw [hcomp]
  rw [h, P.card_embN_restrict_eq s P.baseEmb]

lemma card_conjPlaces_eq_towerDeg : (P.conjPlaces s).card = towerDeg s := by
  classical
  rw [conjPlaces]
  have h := Finset.card_equiv (P.placeEquivEmbN s) (s := Finset.univ.filter fun v : P.Φ s ↦
      (New.Φ v).comp (algebraMap P.M'' (P.E s)) = ComplexEmbedding.conjugate P.baseEmb)
    (t := Finset.univ.filter fun ψ : P.N s →+* ℂ ↦
      ψ.comp (algebraMap P.M'' (P.N s)) = ComplexEmbedding.conjugate P.baseEmb) fun v ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, placeEquivEmbN, Equiv.coe_fn_mk]
    have hcomp : ((New.Φ v).comp (algebraMap (P.N s) (P.E s))).comp (algebraMap P.M'' (P.N s)) =
        (New.Φ v).comp (algebraMap P.M'' (P.E s)) := by
      ext x
      simp [IsScalarTower.algebraMap_apply P.M'' (P.N s) (P.E s)]
    rw [hcomp]
  rw [h, P.card_embN_restrict_eq s (ComplexEmbedding.conjugate P.baseEmb)]

lemma aPlaces_nonempty : (P.aPlaces s).Nonempty :=
  Finset.card_pos.1 (by rw [P.card_aPlaces_eq_towerDeg s]; exact NeZero.pos _)

lemma conjPlaces_nonempty : (P.conjPlaces s).Nonempty :=
  Finset.card_pos.1 (by rw [P.card_conjPlaces_eq_towerDeg s]; exact NeZero.pos _)

/-! ### Cyclotomic projection `piCyc`, `placeClass`, and the `towerGal`-torsor action -/

/-- The kernel `Γ_s = ker((ℤ/q₁)ˣ → (ℤ/q₀)ˣ)` of order `towerDeg s`. -/
abbrev towerGal : Subgroup (ZMod (P.q₁ s))ˣ :=
  (ZMod.unitsMap (P.q₀.dvd_mul_right (towerDeg s))).ker

lemma card_towerGal : Fintype.card (P.towerGal s) = towerDeg s := by
  have hsurj := ZMod.unitsMap_surjective (P.q₀.dvd_mul_right (towerDeg s))
  have hidx : (P.towerGal s).index = P.q₀.totient := by
    rw [towerGal, Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have htot : (P.q₁ s).totient = P.q₀.totient * towerDeg s := by
    have hexp : expand ℂ (towerDeg s) (cyclotomic P.q₀ ℂ) = cyclotomic (P.q₁ s) ℂ := by
      rw [q₁, towerDeg, expand_mul, expand_pow_cyclotomic Nat.prime_two P.two_dvd_q₀,
        expand_pow_cyclotomic Nat.prime_three (P.three_dvd_q₀.mul_right _), mul_right_comm, mul_assoc]
    simp [← natDegree_cyclotomic _ ℂ, ← hexp, natDegree_expand]
  have hmul := (P.towerGal s).card_mul_index
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, htot, hidx] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.2 P.q₀_pos) (by linarith)

/-- The canonical injective homomorphism `Gal(N s / M'') →* towerGal s` via the action on `ζ_{q₁}`. -/
def galNOverM''ToTowerGal : (P.N s ≃ₐ[P.M''] P.N s) →* P.towerGal s where
  toFun σ :=
    ⟨(P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ, by
      rw [towerGal, MonoidHom.mem_ker]
      let ζ₀_in_N : P.N s := P.zetaN s ^ towerDeg s
      have hζ₀_prim : IsPrimitiveRoot ζ₀_in_N P.q₀ :=
        (P.isPrimitiveRoot_zetaN s).pow (NeZero.pos _) (mul_comm _ _)
      have hζ₀_mem : ζ₀_in_N ∈ Set.range (algebraMap P.M'' (P.N s)) := by
        let w : P.M'' := IsCyclotomicExtension.zeta P.q₀ P.M' P.M''
        have hw : IsPrimitiveRoot (algebraMap P.M'' (P.N s) w) P.q₀ :=
          (IsCyclotomicExtension.zeta_spec P.q₀ P.M' P.M'').map_of_injective
            (algebraMap P.M'' (P.N s)).injective
        obtain ⟨k, -, hk⟩ := hw.eq_pow_of_pow_eq_one hζ₀_prim.pow_eq_one
        exact ⟨w ^ k, by rw [map_pow, hk]⟩
      obtain ⟨w₀, hw₀⟩ := hζ₀_mem
      have hfix : σ ζ₀_in_N = ζ₀_in_N := by
        rw [← hw₀, AlgEquiv.commutes]
      have hpow : σ (P.zetaN s) =
          P.zetaN s ^ ((P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ : ZMod (P.q₁ s)).val :=
        ((P.isPrimitiveRoot_zetaN s).autToPow_spec P.M'' σ).symm
      have hfix2 : ζ₀_in_N ^ ((P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ : ZMod (P.q₁ s)).val =
          ζ₀_in_N := by
        calc ζ₀_in_N ^ ((P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ : ZMod (P.q₁ s)).val
            = (P.zetaN s ^ ((P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ : ZMod (P.q₁ s)).val) ^
                towerDeg s := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (σ (P.zetaN s)) ^ towerDeg s := by rw [← hpow]
          _ = σ ζ₀_in_N := (map_pow σ _ _).symm
          _ = ζ₀_in_N := hfix
      have hmod : ((P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ : ZMod (P.q₁ s)).val ≡ 1 [MOD P.q₀] := by
        have h1lt : 1 < P.q₀ := by have := Nat.le_of_dvd P.q₀_pos P.dvd_q₀; omega
        have hrem : ((P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ : ZMod (P.q₁ s)).val % P.q₀ = 1 :=
          hζ₀_prim.pow_inj (Nat.mod_lt _ P.q₀_pos) h1lt (by
            rw [← pow_eq_pow_mod _ hζ₀_prim.pow_eq_one, pow_one]
            exact hfix2)
        change _ % P.q₀ = 1 % P.q₀
        rw [hrem, Nat.mod_eq_of_lt h1lt]
      ext
      simp only [ZMod.unitsMap_val, Units.val_one]
      rw [← ZMod.natCast_zmod_val ((P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ : ZMod (P.q₁ s)),
        ZMod.cast_natCast (P.q₀.dvd_mul_right (towerDeg s))]
      simpa using (ZMod.natCast_eq_natCast_iff _ 1 P.q₀).2 hmod⟩
  map_one' := Subtype.ext (map_one ((P.isPrimitiveRoot_zetaN s).autToPow P.M''))
  map_mul' := fun σ τ ↦ Subtype.ext (map_mul ((P.isPrimitiveRoot_zetaN s).autToPow P.M'') σ τ)

/-- `Gal(N s / M'') ≃* towerGal s` (injective between finite groups of the same cardinality `towerDeg s`). -/
def galNOverM''EquivTowerGal : (P.N s ≃ₐ[P.M''] P.N s) ≃* P.towerGal s :=
  have hinj : Function.Injective (P.galNOverM''ToTowerGal s) := fun σ τ h ↦ by
    have h1 : (P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ =
        (P.isPrimitiveRoot_zetaN s).autToPow P.M'' τ := by
      simpa [galNOverM''ToTowerGal] using congrArg Subtype.val h
    exact (P.isPrimitiveRoot_zetaN s).autToPow_injective P.M'' h1
  have hcard : Fintype.card (P.N s ≃ₐ[P.M''] P.N s) = Fintype.card (P.towerGal s) := by
    have hgal : IsGalois P.M'' (P.N s) :=
      IsCyclotomicExtension.isGalois {P.q₁ s} P.M'' (P.N s)
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, P.finrank_N_over_M'' s,
      P.card_towerGal s]
  MulEquiv.ofBijective (P.galNOverM''ToTowerGal s)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩)

/-- The free action of `towerGal s` on `P.Φ s` transported along `placeEquivEmbN`. -/
def towerAct (γ : P.towerGal s) (v : P.Φ s) : P.Φ s :=
  (P.placeEquivEmbN s).symm
    ((P.placeEquivEmbN s v).comp ((P.galNOverM''EquivTowerGal s).symm γ).toAlgHom.toRingHom)

lemma towerAct_one (v : P.Φ s) : P.towerAct s 1 v = v := by
  unfold towerAct
  have hcomp : (P.placeEquivEmbN s v).comp
      ((P.galNOverM''EquivTowerGal s).symm 1).toAlgHom.toRingHom = P.placeEquivEmbN s v := by
    ext x
    simp
  rw [hcomp, Equiv.symm_apply_apply]

lemma towerAct_mul (γ₁ γ₂ : P.towerGal s) (v : P.Φ s) :
    P.towerAct s (γ₁ * γ₂) v = P.towerAct s γ₂ (P.towerAct s γ₁ v) := by
  simp only [towerAct, Equiv.apply_symm_apply, map_mul]
  rfl

lemma towerAct_mem_aPlaces {γ : P.towerGal s} {v : P.Φ s} (hv : v ∈ P.aPlaces s) :
    P.towerAct s γ v ∈ P.aPlaces s := by
  rw [P.mem_aPlaces_iff s] at hv ⊢
  have h1 : (New.Φ (P.towerAct s γ v)).comp (algebraMap (P.N s) (P.E s)) =
      ((New.Φ v).comp (algebraMap (P.N s) (P.E s))).comp
        ((P.galNOverM''EquivTowerGal s).symm γ).toAlgHom.toRingHom := by
    simpa [towerAct, placeEquivEmbN] using
      (P.placeEquivEmbN s).apply_symm_apply
        ((P.placeEquivEmbN s v).comp ((P.galNOverM''EquivTowerGal s).symm γ).toAlgHom.toRingHom)
  ext x
  have h2 := RingHom.congr_fun h1 (algebraMap P.M'' (P.N s) x)
  have hfix : ((P.galNOverM''EquivTowerGal s).symm γ).toAlgHom.toRingHom
      (algebraMap P.M'' (P.N s) x) = algebraMap P.M'' (P.N s) x :=
    ((P.galNOverM''EquivTowerGal s).symm γ).commutes x
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply P.M'' (P.N s) (P.E s)] at h2 ⊢
  rw [h2, hfix, ← IsScalarTower.algebraMap_apply P.M'' (P.N s) (P.E s), ← hv]
  rfl

lemma towerAct_mem_conjPlaces {γ : P.towerGal s} {v : P.Φ s} (hv : v ∈ P.conjPlaces s) :
    P.towerAct s γ v ∈ P.conjPlaces s := by
  rw [P.mem_conjPlaces_iff s] at hv ⊢
  have h1 : (New.Φ (P.towerAct s γ v)).comp (algebraMap (P.N s) (P.E s)) =
      ((New.Φ v).comp (algebraMap (P.N s) (P.E s))).comp
        ((P.galNOverM''EquivTowerGal s).symm γ).toAlgHom.toRingHom := by
    simpa [towerAct, placeEquivEmbN] using
      (P.placeEquivEmbN s).apply_symm_apply
        ((P.placeEquivEmbN s v).comp ((P.galNOverM''EquivTowerGal s).symm γ).toAlgHom.toRingHom)
  ext x
  have h2 := RingHom.congr_fun h1 (algebraMap P.M'' (P.N s) x)
  have hfix : ((P.galNOverM''EquivTowerGal s).symm γ).toAlgHom.toRingHom
      (algebraMap P.M'' (P.N s) x) = algebraMap P.M'' (P.N s) x :=
    ((P.galNOverM''EquivTowerGal s).symm γ).commutes x
  simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply P.M'' (P.N s) (P.E s)] at h2 ⊢
  rw [h2, hfix, ← IsScalarTower.algebraMap_apply P.M'' (P.N s) (P.E s), ← hv]
  rfl

/-- Fixed chosen base `a`-place `v₀ ∈ P.aPlaces s` normalizing the cyclotomic projection `piCyc`. -/
def basePlace : P.Φ s := (P.aPlaces_nonempty s).choose

lemma basePlace_mem_aPlaces : P.basePlace s ∈ P.aPlaces s := (P.aPlaces_nonempty s).choose_spec

/-- The cyclotomic projection `π_cyc : P.Φ s → (ℤ/q₁)ˣ`, uniquely characterized by
`Φ v (ζ_{q₁}) = (Φ (basePlace s) (ζ_{q₁})) ^ (π_cyc v).val`. -/
def piCyc (v : P.Φ s) : (ZMod (P.q₁ s))ˣ :=
  let h0 : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta s).map_of_injective (New.Φ (P.basePlace s)).injective
  let hv : IsPrimitiveRoot (New.Φ v (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta s).map_of_injective (New.Φ v).injective
  let k : ℕ := (h0.eq_pow_of_pow_eq_one hv.pow_eq_one).choose
  have hk_spec : k < P.q₁ s ∧ New.Φ (P.basePlace s) (P.ζ s) ^ k = New.Φ v (P.ζ s) :=
    (h0.eq_pow_of_pow_eq_one hv.pow_eq_one).choose_spec
  have hcop : k.Coprime (P.q₁ s) := by
    have hpow : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s) ^ k) (P.q₁ s) :=
      hk_spec.2.symm ▸ hv
    exact (h0.pow_iff_coprime (NeZero.pos _) k).1 hpow
  ZMod.unitOfCoprime k hcop

lemma phi_zeta_eq_pow_piCyc (v : P.Φ s) :
    New.Φ v (P.ζ s) = New.Φ (P.basePlace s) (P.ζ s) ^ (P.piCyc s v : ZMod (P.q₁ s)).val := by
  let h0 : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta s).map_of_injective (New.Φ (P.basePlace s)).injective
  let hv : IsPrimitiveRoot (New.Φ v (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta s).map_of_injective (New.Φ v).injective
  set k : ℕ := (h0.eq_pow_of_pow_eq_one hv.pow_eq_one).choose
  have hk : k < P.q₁ s ∧ New.Φ (P.basePlace s) (P.ζ s) ^ k = New.Φ v (P.ζ s) :=
    (h0.eq_pow_of_pow_eq_one hv.pow_eq_one).choose_spec
  have hval : (P.piCyc s v : ZMod (P.q₁ s)).val = k := by
    change ((k : ZMod (P.q₁ s))).val = k
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]
  rw [hval, hk.2]

/-- For a divisor `m ∣ q₁ s`, the reduction `placeClass h : P.Φ s → (ℤ/m)ˣ`. -/
def placeClass {s m : ℕ} (h : m ∣ P.q₁ s) (v : P.Φ s) : (ZMod m)ˣ :=
  ZMod.unitsMap h (P.piCyc s v)

lemma piCyc_towerAct (γ : P.towerGal s) (v : P.Φ s) :
    P.piCyc s (P.towerAct s γ v) = γ.1 * P.piCyc s v := by
  let h0 : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta s).map_of_injective (New.Φ (P.basePlace s)).injective
  let σ : P.N s ≃ₐ[P.M''] P.N s := (P.galNOverM''EquivTowerGal s).symm γ
  have hσ_val : (P.isPrimitiveRoot_zetaN s).autToPow P.M'' σ = γ.1 :=
    congrArg Subtype.val ((P.galNOverM''EquivTowerGal s).apply_symm_apply γ)
  have hσ_zeta : σ (P.zetaN s) = P.zetaN s ^ (γ.1 : ZMod (P.q₁ s)).val := by
    rw [← hσ_val]
    exact ((P.isPrimitiveRoot_zetaN s).autToPow_spec P.M'' σ).symm
  have hphi_act : New.Φ (P.towerAct s γ v) (P.ζ s) = New.Φ v (P.ζ s) ^ (γ.1 : ZMod (P.q₁ s)).val := by
    have h1 : (New.Φ (P.towerAct s γ v)).comp (algebraMap (P.N s) (P.E s)) =
        ((New.Φ v).comp (algebraMap (P.N s) (P.E s))).comp σ.toAlgHom.toRingHom := by
      simpa [towerAct, placeEquivEmbN, σ] using
        (P.placeEquivEmbN s).apply_symm_apply
          ((P.placeEquivEmbN s v).comp σ.toAlgHom.toRingHom)
    have h2 := RingHom.congr_fun h1 (P.zetaN s)
    change New.Φ (P.towerAct s γ v) (P.ζ s) =
      New.Φ v (algebraMap (P.N s) (P.E s) (σ (P.zetaN s))) at h2
    rw [h2, hσ_zeta, map_pow, map_pow]
    rfl
  have hpow : New.Φ (P.basePlace s) (P.ζ s) ^ (P.piCyc s (P.towerAct s γ v) : ZMod (P.q₁ s)).val =
      New.Φ (P.basePlace s) (P.ζ s) ^ ((γ.1 * P.piCyc s v : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val := by
    rw [← P.phi_zeta_eq_pow_piCyc s, hphi_act, P.phi_zeta_eq_pow_piCyc s v, ← pow_mul, mul_comm]
    have hmod : ((γ.1 : ZMod (P.q₁ s)).val * (P.piCyc s v : ZMod (P.q₁ s)).val) % P.q₁ s =
        ((γ.1 * P.piCyc s v : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)).val := by
      rw [Units.val_mul, ZMod.val_mul]
    rw [← hmod, pow_eq_pow_mod _ h0.pow_eq_one]
  apply Units.ext
  exact ZMod.val_injective (P.q₁ s) (h0.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow)

lemma placeClass_of_mem_aPlaces {v : P.Φ s} (hv : v ∈ P.aPlaces s) :
    P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) v = 1 := by
  let h0 : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta s).map_of_injective (New.Φ (P.basePlace s)).injective
  have hζ₀ : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s) ^ towerDeg s) P.q₀ :=
    h0.pow (NeZero.pos _) (mul_comm _ _)
  have hζ₀_in_M'' : ∃ w : P.M'', algebraMap P.M'' (P.E s) w = P.ζ s ^ towerDeg s := by
    let w₀ : P.M'' := IsCyclotomicExtension.zeta P.q₀ P.M' P.M''
    have hw₀ : IsPrimitiveRoot (algebraMap P.M'' (P.E s) w₀) P.q₀ :=
      (IsCyclotomicExtension.zeta_spec P.q₀ P.M' P.M'').map_of_injective
        (algebraMap P.M'' (P.E s)).injective
    have hz₀ : IsPrimitiveRoot (P.ζ s ^ towerDeg s) P.q₀ :=
      (P.isPrimitiveRoot_zeta s).pow (NeZero.pos _) (mul_comm _ _)
    obtain ⟨k, -, hk⟩ := hw₀.eq_pow_of_pow_eq_one hz₀.pow_eq_one
    exact ⟨w₀ ^ k, by rw [map_pow, hk]⟩
  obtain ⟨w, hw⟩ := hζ₀_in_M''
  have heq : New.Φ v (P.ζ s) ^ towerDeg s = New.Φ (P.basePlace s) (P.ζ s) ^ towerDeg s := by
    rw [← map_pow, ← map_pow, ← hw]
    have h1 := RingHom.congr_fun ((P.mem_aPlaces_iff s).1 hv) w
    have h2 := RingHom.congr_fun ((P.mem_aPlaces_iff s).1 (P.basePlace_mem_aPlaces s)) w
    exact h1.trans h2.symm
  rw [P.phi_zeta_eq_pow_piCyc s v, ← pow_mul, mul_comm, pow_mul] at heq
  have hmod : ((P.piCyc s v : ZMod (P.q₁ s)).val : ZMod P.q₀) = 1 := by
    have h1lt : 1 < P.q₀ := by have := Nat.le_of_dvd P.q₀_pos P.dvd_q₀; omega
    have hrem : (P.piCyc s v : ZMod (P.q₁ s)).val % P.q₀ = 1 :=
      hζ₀.pow_inj (Nat.mod_lt _ P.q₀_pos) h1lt (by
        rw [← pow_eq_pow_mod _ hζ₀.pow_eq_one, pow_one]
        exact heq)
    have hd : (P.piCyc s v : ZMod (P.q₁ s)).val ≡ 1 [MOD P.q₀] := by
      change _ % P.q₀ = 1 % P.q₀
      rw [hrem, Nat.mod_eq_of_lt h1lt]
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 P.q₀).2 hd
  ext
  simp only [placeClass, ZMod.unitsMap_val, Units.val_one]
  rw [← ZMod.natCast_zmod_val (P.piCyc s v : ZMod (P.q₁ s)),
    ZMod.cast_natCast (P.q₀.dvd_mul_right (towerDeg s))]
  exact hmod

lemma placeClass_of_mem_conjPlaces {v : P.Φ s} (hv : v ∈ P.conjPlaces s) :
    P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) v = -1 := by
  let h0 : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s)) (P.q₁ s) :=
    (P.isPrimitiveRoot_zeta s).map_of_injective (New.Φ (P.basePlace s)).injective
  have hζ₀ : IsPrimitiveRoot (New.Φ (P.basePlace s) (P.ζ s) ^ towerDeg s) P.q₀ :=
    h0.pow (NeZero.pos _) (mul_comm _ _)
  have hζ₀_in_M'' : ∃ w : P.M'', algebraMap P.M'' (P.E s) w = P.ζ s ^ towerDeg s := by
    let w₀ : P.M'' := IsCyclotomicExtension.zeta P.q₀ P.M' P.M''
    have hw₀ : IsPrimitiveRoot (algebraMap P.M'' (P.E s) w₀) P.q₀ :=
      (IsCyclotomicExtension.zeta_spec P.q₀ P.M' P.M'').map_of_injective
        (algebraMap P.M'' (P.E s)).injective
    have hz₀ : IsPrimitiveRoot (P.ζ s ^ towerDeg s) P.q₀ :=
      (P.isPrimitiveRoot_zeta s).pow (NeZero.pos _) (mul_comm _ _)
    obtain ⟨k, -, hk⟩ := hw₀.eq_pow_of_pow_eq_one hz₀.pow_eq_one
    exact ⟨w₀ ^ k, by rw [map_pow, hk]⟩
  obtain ⟨w, hw⟩ := hζ₀_in_M''
  have hnorm : ‖New.Φ (P.basePlace s) (P.ζ s) ^ towerDeg s‖ = 1 :=
    hζ₀.norm'_eq_one P.q₀_pos.ne'
  have heq : New.Φ v (P.ζ s) ^ towerDeg s = (New.Φ (P.basePlace s) (P.ζ s) ^ towerDeg s)⁻¹ := by
    rw [← map_pow, ← map_pow, ← hw]
    have h1 := RingHom.congr_fun ((P.mem_conjPlaces_iff s).1 hv) w
    have h2 := RingHom.congr_fun ((P.mem_aPlaces_iff s).1 (P.basePlace_mem_aPlaces s)) w
    change New.Φ v (algebraMap P.M'' (P.E s) w) = starRingEnd ℂ (P.baseEmb w) at h1
    change New.Φ (P.basePlace s) (algebraMap P.M'' (P.E s) w) = P.baseEmb w at h2
    rw [h1, ← h2, hw, map_pow, Complex.inv_eq_conj hnorm]
  rw [P.phi_zeta_eq_pow_piCyc s v, ← pow_mul, mul_comm, pow_mul] at heq
  have hmul : (New.Φ (P.basePlace s) (P.ζ s) ^ towerDeg s) ^
      ((P.piCyc s v : ZMod (P.q₁ s)).val + 1) = 1 := by
    rw [pow_add, pow_one, heq, inv_mul_cancel₀ (hζ₀.ne_zero P.q₀_pos.ne')]
  have hdvd : P.q₀ ∣ (P.piCyc s v : ZMod (P.q₁ s)).val + 1 :=
    hζ₀.dvd_of_pow_eq_one _ hmul
  have hmod : ((P.piCyc s v : ZMod (P.q₁ s)).val : ZMod P.q₀) = -1 := by
    have h0' : (((P.piCyc s v : ZMod (P.q₁ s)).val + 1 : ℕ) : ZMod P.q₀) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    rw [Nat.cast_add, Nat.cast_one] at h0'
    linear_combination h0'
  ext
  simp only [placeClass, ZMod.unitsMap_val, Units.val_neg, Units.val_one]
  rw [← ZMod.natCast_zmod_val (P.piCyc s v : ZMod (P.q₁ s)),
    ZMod.cast_natCast (P.q₀.dvd_mul_right (towerDeg s))]
  exact hmod

/-! ### Roots of unity (`μ(E_s) = μ_{q₁}`), norms to `L`, and product over `Φ` -/

/-- Every element of `E s = N s[X]/(X^2 + δ)` decomposes as `c0 + c1 * √-δ` with `c0, c1 ∈ N s`. -/
lemma exists_add_mul_sqrtNegDeltaInE (y : P.E s) :
    ∃ c0 c1 : P.N s, y = algebraMap (P.N s) (P.E s) c0 +
      algebraMap (P.N s) (P.E s) c1 * P.sqrtNegDeltaInE s := by
  induction y using AdjoinRoot.induction_on with | ih q =>
  set r : (P.N s)[X] := q %ₘ P.deltaPoly (P.N s)
  have hmon := P.deltaPoly_monic (P.N s)
  have hdeg : r.natDegree < 2 := by
    have hlt := Polynomial.degree_modByMonic_lt q hmon
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, P.deltaPoly_natDegree] at hlt
    by_cases hr0 : r = 0
    · simp [hr0]
    · change r.degree < ↑2 at hlt
      rw [Polynomial.degree_eq_natDegree hr0] at hlt
      exact WithBot.coe_lt_coe.1 hlt
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hq_eq : AdjoinRoot.mk (P.deltaPoly (P.N s)) q = AdjoinRoot.mk (P.deltaPoly (P.N s)) r := by
    rw [AdjoinRoot.mk_eq_mk]
    have hdiv := Polynomial.modByMonic_add_div q (P.deltaPoly (P.N s))
    exact ⟨q /ₘ P.deltaPoly (P.N s), by linear_combination -hdiv⟩
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  conv_lhs => rw [hq_eq, hr_eq]
  rw [map_add, map_mul]
  rfl

private lemma le_ramificationIdx_of_mem_pow {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {Q : Ideal (𝓞 K)} (hQ : Q.IsMaximal)
    (hQ_over : Q.LiesOver (Ideal.span {(p : ℤ)})) {n : ℕ}
    (hle : (p : 𝓞 K) ∈ Q ^ n) : n ≤ Ideal.ramificationIdx Q ℤ := by
  have hQ_ne : Q ≠ ⊥ := isMaximal_ne_bot K hQ
  have hmap_le : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≤ Q ^ n := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    simpa using hle
  have hmap_ne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    intro hbot
    have hmem : (p : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := by
      rw [← hbot]
      simpa using Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 K))
        (Ideal.subset_span (Set.mem_singleton (p : ℤ)))
    exact hp.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 hmem))
  have hmul := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
    (Ideal.span {(p : ℤ)}) Q hmap_ne
  rw [hmul]
  have hfin : FiniteMultiplicity Q ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K))) :=
    FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hQ_ne hQ.isPrime) hmap_ne
  exact hfin.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 hmap_le)

private lemma finrank_int_E_over_N : Module.finrank (𝓞 (P.N s)) (𝓞 (P.E s)) = 2 := by
  rw [← IsFractionRing.finrank_eq (𝓞 (P.N s)) (P.N s) (𝓞 (P.E s)) (P.E s), P.finrank_E_over_N s]

/-- Every root of unity of `P.E s` is a power of `P.ζ s` (`μ(E_s) = μ_{q₁}`). -/
lemma exists_zeta_pow_eq {P : Parameters} {s : ℕ} {y : P.E s} (hy : IsOfFinOrder y) :
    ∃ k < P.q₁ s, P.ζ s ^ k = y := by
  classical
  refine (P.isPrimitiveRoot_zeta s).eq_pow_of_pow_eq_one ?_
  set m : ℕ := orderOf y
  have hm_pos : 0 < m := hy.orderOf_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hym : y ^ m = 1 := pow_orderOf_eq_one y
  -- Step A: `P.ellDelta ∤ m`.
  have hell_not_dvd : ¬ P.ellDelta ∣ m := by
    intro hdiv
    let z : P.E s := y ^ (m / P.ellDelta)
    have hz : IsPrimitiveRoot z P.ellDelta :=
      (IsPrimitiveRoot.orderOf (ζ := y)).pow hm_pos (Nat.div_mul_cancel hdiv).symm
    have hz_int : IsIntegral ℤ z :=
      ⟨X ^ P.ellDelta - 1, Polynomial.monic_X_pow_sub_C 1 P.ellDelta_prime.ne_zero, by
        simp only [eval₂_sub, eval₂_X_pow, eval₂_one, hz.pow_eq_one, sub_self]⟩
    have : Fact P.ellDelta.Prime := ⟨P.ellDelta_prime⟩
    have hmaxZ : (Ideal.span {(P.ellDelta : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.2 (show (P.ellDelta : ℤ).natAbs.Prime from P.ellDelta_prime)).irreducible
    obtain ⟨Q, hQ_max, hQ_over⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (P.E s))
        (Ideal.span {(P.ellDelta : ℤ)})
    have hQ_com : Ideal.span {(P.ellDelta : ℤ)} = Q.comap (algebraMap ℤ (𝓞 (P.E s))) := hQ_over.over
    let 𝔓 : Ideal (𝓞 (P.N s)) := Q.comap (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)))
    have h𝔓_comap : 𝔓.comap (algebraMap ℤ (𝓞 (P.N s))) = Ideal.span {(P.ellDelta : ℤ)} := by
      have : 𝔓.comap (algebraMap ℤ (𝓞 (P.N s))) = Q.comap (algebraMap ℤ (𝓞 (P.E s))) := by
        ext a; simp [𝔓]
      rw [this, ← hQ_com]
    have h𝔓_ne_bot : 𝔓 ≠ ⊥ := by
      intro hbot
      have hmem : (P.ellDelta : 𝓞 (P.N s)) ∈ 𝔓 := by
        rw [← Int.cast_natCast, ← eq_intCast (algebraMap ℤ (𝓞 (P.N s))), ← Ideal.mem_comap, h𝔓_comap]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [hbot, Ideal.mem_bot] at hmem
      exact P.ellDelta_prime.ne_zero (Nat.cast_eq_zero.1 hmem)
    have h𝔓_max : 𝔓.IsMaximal := (Ideal.IsPrime.comap _).isMaximal h𝔓_ne_bot
    have h𝔓_e1 : Ideal.ramificationIdx 𝔓 ℤ = 1 :=
      P.ramificationIdx_N_over_ellDelta_eq_one s 𝔓 h𝔓_max h𝔓_comap
    have hQ_over_𝔓 : Q.LiesOver 𝔓 := ⟨rfl⟩
    have h𝔓_over_Z : 𝔓.LiesOver (Ideal.span {(P.ellDelta : ℤ)}) := ⟨h𝔓_comap.symm⟩
    have he_Q_le_2 : Ideal.ramificationIdx Q ℤ ≤ 2 := by
      have hmul := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (P.N s)) (T := 𝓞 (P.E s)) 𝔓 Q
      let _ : Fintype (𝔓.primesOver (𝓞 (P.E s))) := Fintype.ofFinite _
      have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔓 (𝓞 (P.E s))
      have hQ_mem : Q ∈ 𝔓.primesOver (𝓞 (P.E s)) := ⟨hQ_max.isPrime, hQ_over_𝔓⟩
      have hf_pos : 1 ≤ Ideal.inertiaDeg Q (𝓞 (P.N s)) := Ideal.inertiaDeg_pos Q (𝓞 (P.N s))
      have he_le : Ideal.ramificationIdx Q (𝓞 (P.N s)) ≤ Module.finrank (𝓞 (P.N s)) (𝓞 (P.E s)) := by
        have hterm : Ideal.ramificationIdx Q (𝓞 (P.N s)) * Ideal.inertiaDeg Q (𝓞 (P.N s)) ≤
            Module.finrank (𝓞 (P.N s)) (𝓞 (P.E s)) := by
          rw [← hsum]
          exact Finset.single_le_sum
            (f := fun R : 𝔓.primesOver (𝓞 (P.E s)) ↦
              R.val.ramificationIdx (𝓞 (P.N s)) * R.val.inertiaDeg (𝓞 (P.N s)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨Q, hQ_mem⟩)
        nlinarith
      rw [P.finrank_int_E_over_N s] at he_le
      nlinarith [hmul, h𝔓_e1, he_le]
    let zInt : 𝓞 (P.E s) := ⟨z, hz_int⟩
    have hzInt : IsPrimitiveRoot zInt P.ellDelta :=
      IsPrimitiveRoot.coe_submonoidClass_iff.1 hz
    have hprod_ell : ∏ t ∈ primitiveRoots P.ellDelta (𝓞 (P.E s)), (1 - t) =
        (P.ellDelta : 𝓞 (P.E s)) := by
      have h1 := eval_one_cyclotomic_prime (R := 𝓞 (P.E s)) (p := P.ellDelta)
      have h2 := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hzInt
      rw [← h1, h2]
      simp [eval_prod]
    have hell_mem_Q : (P.ellDelta : 𝓞 (P.E s)) ∈ Q := by
      rw [← Int.cast_natCast, ← eq_intCast (algebraMap ℤ (𝓞 (P.E s))), ← Ideal.mem_comap, ← hQ_com]
      exact Ideal.subset_span (Set.mem_singleton _)
    have h1sub_mem : 1 - zInt ∈ Q := by
      rw [← hprod_ell] at hell_mem_Q
      obtain ⟨t, ht_mem, ht_Q⟩ := (hQ_max.isPrime.prod_mem_iff).1 hell_mem_Q
      have ht_prim : IsPrimitiveRoot t P.ellDelta :=
        (mem_primitiveRoots P.ellDelta_prime.pos).1 ht_mem
      obtain ⟨j, -, hj⟩ := ht_prim.eq_pow_of_pow_eq_one hzInt.pow_eq_one
      have hdvd : (1 - t) ∣ (1 - zInt) := by
        rw [← hj]
        simpa using sub_dvd_pow_sub_pow (1 : 𝓞 (P.E s)) t j
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact Ideal.mul_mem_right c Q ht_Q
    have hdvd_ell : (1 - zInt) ^ (P.ellDelta - 1) ∣ (P.ellDelta : 𝓞 (P.E s)) := by
      rw [← hprod_ell]
      have hcard : (primitiveRoots P.ellDelta (𝓞 (P.E s))).card = P.ellDelta - 1 := by
        rw [hzInt.card_primitiveRoots, Nat.totient_prime P.ellDelta_prime]
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun t ht ↦ ?_
      have ht_prim : IsPrimitiveRoot t P.ellDelta :=
        (mem_primitiveRoots P.ellDelta_prime.pos).1 ht
      obtain ⟨j, -, hj⟩ := hzInt.eq_pow_of_pow_eq_one ht_prim.pow_eq_one
      rw [← hj]
      simpa using sub_dvd_pow_sub_pow (1 : 𝓞 (P.E s)) zInt j
    have hell_mem_pow : (P.ellDelta : 𝓞 (P.E s)) ∈ Q ^ (P.ellDelta - 1) := by
      obtain ⟨c, hc⟩ := hdvd_ell
      rw [hc]
      exact Ideal.mul_mem_right c _ (Ideal.pow_mem_pow h1sub_mem _)
    have hle_e : P.ellDelta - 1 ≤ Ideal.ramificationIdx Q ℤ :=
      le_ramificationIdx_of_mem_pow P.ellDelta_prime hQ_max hQ_over hell_mem_pow
    have h13 : 13 ≤ P.ellDelta := P.thirteen_le_ellDelta
    omega
  -- Step B: `y ∈ Set.range (algebraMap (P.N s) (P.E s))`.
  have hτ_eval : eval₂ (algebraMap (P.N s) (P.E s)) (-P.sqrtNegDeltaInE s)
      (P.deltaPoly (P.N s)) = 0 := by
    simp only [deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C, even_two.neg_pow]
    rw [← IsScalarTower.algebraMap_apply P.F (P.N s) (P.E s)]
    linear_combination P.sqrtNegDeltaInE_sq s
  let τ : P.E s ≃ₐ[P.N s] P.E s :=
    AlgEquiv.ofAlgHom
      (AdjoinRoot.liftAlgHom (P.deltaPoly (P.N s)) (Algebra.ofId (P.N s) (P.E s))
        (-P.sqrtNegDeltaInE s) hτ_eval)
      (AdjoinRoot.liftAlgHom (P.deltaPoly (P.N s)) (Algebra.ofId (P.N s) (P.E s))
        (-P.sqrtNegDeltaInE s) hτ_eval)
      (by apply AdjoinRoot.algHom_ext; simp [sqrtNegDeltaInE])
      (by apply AdjoinRoot.algHom_ext; simp [sqrtNegDeltaInE])
  have hτ_root : τ (P.sqrtNegDeltaInE s) = -P.sqrtNegDeltaInE s :=
    AdjoinRoot.liftAlgHom_root (P.deltaPoly (P.N s)) (Algebra.ofId (P.N s) (P.E s))
      (-P.sqrtNegDeltaInE s) hτ_eval
  have hy_fix : τ y = y := by
    have : (Ideal.span {P.δ}).IsMaximal := P.span_delta_isMaximal
    obtain ⟨Q, hQ_max, hQ_overF⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (P.E s)) (Ideal.span {P.δ})
    let 𝔓 : Ideal (𝓞 (P.N s)) := Q.comap (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)))
    have h𝔓_ne_bot : 𝔓 ≠ ⊥ := by
      intro hbot
      have hδ : algebraMap (𝓞 P.F) (𝓞 (P.N s)) P.δ ∈ 𝔓 := by
        show algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ ∈ Q
        have hov : Ideal.span {P.δ} = Q.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := hQ_overF.over
        rw [← Ideal.mem_comap, ← hov]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [hbot, Ideal.mem_bot] at hδ
      have hδ0 : P.δ = 0 := by
        apply NumberField.RingOfIntegers.coe_injective
        apply (algebraMap P.F (P.N s)).injective
        have h1 := congrArg (algebraMap (𝓞 (P.N s)) (P.N s)) hδ
        simpa using h1
      exact isMaximal_ne_bot P.F P.span_delta_isMaximal
        (by rw [hδ0, Ideal.span_singleton_eq_bot])
    have h𝔓_max : 𝔓.IsMaximal := (Ideal.IsPrime.comap _).isMaximal h𝔓_ne_bot
    have hmaxZ : (Ideal.span {(P.ellDelta : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Int.prime_iff_natAbs_prime.2 (show (P.ellDelta : ℤ).natAbs.Prime from P.ellDelta_prime)).irreducible
    have hell_mem_Q : (P.ellDelta : 𝓞 (P.E s)) ∈ Q := by
      have h1 : (P.ellDelta : 𝓞 P.F) ∈ Ideal.span {P.δ} := Ideal.absNorm_mem (Ideal.span {P.δ})
      have hov : Ideal.span {P.δ} = Q.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := hQ_overF.over
      rw [hov] at h1
      simpa [Ideal.mem_comap] using h1
    have hQ_comapZ : Q.comap (algebraMap ℤ (𝓞 (P.E s))) = Ideal.span {(P.ellDelta : ℤ)} := by
      have hle : Ideal.span {(P.ellDelta : ℤ)} ≤ Q.comap (algebraMap ℤ (𝓞 (P.E s))) :=
        (Ideal.span_singleton_le_iff_mem _).2 (by
          rw [Ideal.mem_comap, eq_intCast, Int.cast_natCast]
          exact hell_mem_Q)
      exact (hmaxZ.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
    have h𝔓_comapZ : 𝔓.comap (algebraMap ℤ (𝓞 (P.N s))) = Ideal.span {(P.ellDelta : ℤ)} := by
      have : 𝔓.comap (algebraMap ℤ (𝓞 (P.N s))) = Q.comap (algebraMap ℤ (𝓞 (P.E s))) := by
        ext a; simp [𝔓]
      rw [this, hQ_comapZ]
    have h𝔓_e1 : Ideal.ramificationIdx 𝔓 ℤ = 1 :=
      P.ramificationIdx_N_over_ellDelta_eq_one s 𝔓 h𝔓_max h𝔓_comapZ
    have hδ_intE : IsIntegral ℤ (algebraMap P.F (P.E s) (P.δ : P.F)) := by
      obtain ⟨p, hp_monic, hp_eval⟩ := P.δ.2
      refine ⟨p, hp_monic, ?_⟩
      have h := congrArg (algebraMap P.F (P.E s)) hp_eval
      rw [Polynomial.hom_eval₂, map_zero] at h
      rwa [Subsingleton.elim (algebraMap ℤ (P.E s))
        ((algebraMap P.F (P.E s)).comp (algebraMap ℤ P.F))]
    have hroot_int : IsIntegral ℤ (P.sqrtNegDeltaInE s) :=
      IsIntegral.of_pow (by norm_num : 0 < 2)
        ((P.sqrtNegDeltaInE_sq s).symm ▸ hδ_intE.neg)
    let rInt : 𝓞 (P.E s) := ⟨P.sqrtNegDeltaInE s, hroot_int⟩
    have hr_sq : rInt ^ 2 = -algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ := by
      apply NumberField.RingOfIntegers.coe_injective
      change P.sqrtNegDeltaInE s ^ 2 = -algebraMap P.F (P.E s) (P.δ : P.F)
      exact P.sqrtNegDeltaInE_sq s
    have hδ_Q : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ ∈ Q := by
      have hov : Ideal.span {P.δ} = Q.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := hQ_overF.over
      rw [← Ideal.mem_comap, ← hov]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hr_Q : rInt ∈ Q := hQ_max.isPrime.mem_of_pow_mem 2 (hr_sq.symm ▸ neg_mem hδ_Q)
    have hell_Q2 : (P.ellDelta : 𝓞 (P.E s)) ∈ Q ^ 2 := by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {P.δ}))
      have hδ_Q2 : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ ∈ Q ^ 2 := by
        have h1 : rInt ^ 2 ∈ Q ^ 2 := by rw [sq, sq]; exact Ideal.mul_mem_mul hr_Q hr_Q
        have : algebraMap (𝓞 P.F) (𝓞 (P.E s)) P.δ = -(rInt ^ 2) := by rw [hr_sq, neg_neg]
        rw [this]; exact neg_mem h1
      have hmap := congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hc
      simp only [map_natCast, map_mul] at hmap
      rw [hmap]
      exact Ideal.mul_mem_right _ (Q ^ 2) hδ_Q2
    have hQ_over_𝔓 : Q.LiesOver 𝔓 := ⟨rfl⟩
    have h𝔓_over_Z : 𝔓.LiesOver (Ideal.span {(P.ellDelta : ℤ)}) := ⟨h𝔓_comapZ.symm⟩
    have hQ_over_Z : Q.LiesOver (Ideal.span {(P.ellDelta : ℤ)}) := ⟨hQ_comapZ.symm⟩
    have he_Q_ge_2 : 2 ≤ Ideal.ramificationIdx Q (𝓞 (P.N s)) := by
      have h1 : 2 ≤ Ideal.ramificationIdx Q ℤ :=
        le_ramificationIdx_of_mem_pow P.ellDelta_prime hQ_max hQ_over_Z hell_Q2
      have hmul := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (P.N s)) (T := 𝓞 (P.E s)) 𝔓 Q
      nlinarith [h1, hmul, h𝔓_e1]
    let _ : Fintype (𝔓.primesOver (𝓞 (P.E s))) := Fintype.ofFinite _
    have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔓 (𝓞 (P.E s))
    rw [P.finrank_int_E_over_N s] at hsum
    have hQ_mem : Q ∈ 𝔓.primesOver (𝓞 (P.E s)) := ⟨hQ_max.isPrime, hQ_over_𝔓⟩
    have hf_pos : 1 ≤ Ideal.inertiaDeg Q (𝓞 (P.N s)) := Ideal.inertiaDeg_pos Q (𝓞 (P.N s))
    have hQ_term_le : Ideal.ramificationIdx Q (𝓞 (P.N s)) * Ideal.inertiaDeg Q (𝓞 (P.N s)) ≤ 2 := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun R : 𝔓.primesOver (𝓞 (P.E s)) ↦
          R.val.ramificationIdx (𝓞 (P.N s)) * R.val.inertiaDeg (𝓞 (P.N s)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨Q, hQ_mem⟩)
    have hf_eq1 : Ideal.inertiaDeg Q (𝓞 (P.N s)) = 1 := by nlinarith
    have he_eq2 : Ideal.ramificationIdx Q (𝓞 (P.N s)) = 2 := by nlinarith
    have hQ_unique : ∀ Q' : Ideal (𝓞 (P.E s)), Q'.IsPrime → Q'.LiesOver 𝔓 → Q' = Q := by
      intro Q' hQ'p hQ'over
      by_contra hne
      have hQ'_mem : Q' ∈ 𝔓.primesOver (𝓞 (P.E s)) := ⟨hQ'p, hQ'over⟩
      let q1 : 𝔓.primesOver (𝓞 (P.E s)) := ⟨Q, hQ_mem⟩
      let q2 : 𝔓.primesOver (𝓞 (P.E s)) := ⟨Q', hQ'_mem⟩
      have hq_ne : q1 ≠ q2 := fun h ↦ hne (congrArg Subtype.val h).symm
      have hle2 : ∑ R ∈ ({q1, q2} : Finset (𝔓.primesOver (𝓞 (P.E s)))),
          R.val.ramificationIdx (𝓞 (P.N s)) * R.val.inertiaDeg (𝓞 (P.N s)) ≤ 2 := by
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair hq_ne] at hle2
      change Q.ramificationIdx (𝓞 (P.N s)) * Q.inertiaDeg (𝓞 (P.N s)) +
        Q'.ramificationIdx (𝓞 (P.N s)) * Q'.inertiaDeg (𝓞 (P.N s)) ≤ 2 at hle2
      rw [he_eq2, hf_eq1] at hle2
      have hQ'_ne : Q' ≠ ⊥ := by
        intro hbot
        have h1 : 𝔓 = ⊥ := by
          have hov : 𝔓 = Q'.comap (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s))) := hQ'over.over
          rw [hov, hbot]
          exact Ideal.comap_bot_of_injective _ (fun x y h ↦
            NumberField.RingOfIntegers.coe_injective
              ((algebraMap (P.N s) (P.E s)).injective (congrArg Subtype.val h)))
        exact h𝔓_ne_bot h1
      have hQ'_max : Q'.IsMaximal := hQ'p.isMaximal hQ'_ne
      have he'_pos : 1 ≤ Ideal.ramificationIdx Q' (𝓞 (P.N s)) :=
        Ideal.ramificationIdx_pos (𝓞 (P.N s)) (q := Q')
      have hf'_pos : 1 ≤ Ideal.inertiaDeg Q' (𝓞 (P.N s)) := Ideal.inertiaDeg_pos Q' (𝓞 (P.N s))
      nlinarith
    let τInt : 𝓞 (P.E s) ≃+* 𝓞 (P.E s) := NumberField.RingOfIntegers.mapRingEquiv τ.toRingEquiv
    have hτInt_fix : ∀ a : 𝓞 (P.N s), τInt (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a) =
        algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a := fun a ↦ by
      apply NumberField.RingOfIntegers.coe_injective
      exact τ.commutes (a : P.N s)
    have hτQ : Q.map τInt.toRingHom = Q := by
      refine hQ_unique (Q.map τInt.toRingHom) (Ideal.map_isPrime_of_equiv τInt) ⟨?_⟩
      ext a
      change algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a ∈ Q ↔
        algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a ∈ Q.map τInt.toRingHom
      constructor
      · intro ha
        have hmem : τInt (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a) ∈ Q.map τInt.toRingHom :=
          Ideal.mem_map_of_mem _ ha
        rwa [hτInt_fix a] at hmem
      · intro ha
        obtain ⟨x, hxQ, hx_eq⟩ := (Ideal.mem_map_iff_of_surjective _ τInt.surjective).1 ha
        have hx_a : x = algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a :=
          τInt.injective (hx_eq.trans (hτInt_fix a).symm)
        exact hx_a ▸ hxQ
    have hτ_mod : ∀ x : 𝓞 (P.E s), τInt x - x ∈ Q := by
      let _ : Field (𝓞 (P.N s) ⧸ 𝔓) := Ideal.Quotient.field 𝔓
      let _ : Field (𝓞 (P.E s) ⧸ Q) := Ideal.Quotient.field Q
      have hfin1 : Module.finrank (𝓞 (P.N s) ⧸ 𝔓) (𝓞 (P.E s) ⧸ Q) = 1 := by
        rw [← Ideal.inertiaDeg_eq_of_isMaximal 𝔓 Q]
        exact hf_eq1
      have hsurj : Function.Surjective (algebraMap (𝓞 (P.N s) ⧸ 𝔓) (𝓞 (P.E s) ⧸ Q)) := by
        intro q
        have hspan : Submodule.span (𝓞 (P.N s) ⧸ 𝔓) ({(1 : 𝓞 (P.E s) ⧸ Q)} : Set _) = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [hfin1, finrank_span_singleton one_ne_zero]
        have hmem : q ∈ Submodule.span (𝓞 (P.N s) ⧸ 𝔓) ({(1 : 𝓞 (P.E s) ⧸ Q)} : Set _) :=
          hspan ▸ Submodule.mem_top
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, rfl⟩
        exact ⟨c, by simp [Algebra.smul_def]⟩
      intro x
      obtain ⟨c, hc⟩ := hsurj (Ideal.Quotient.mk Q x)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hxa : x - algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have hfa : algebraMap (𝓞 (P.N s) ⧸ 𝔓) (𝓞 (P.E s) ⧸ Q) (Ideal.Quotient.mk 𝔓 a) =
            Ideal.Quotient.mk Q (algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a) := rfl
        rw [← hfa, hc, sub_self]
      have hτxa : τInt x - algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a ∈ Q := by
        rw [← hτInt_fix a, ← map_sub, ← hτQ]
        exact Ideal.mem_map_of_mem _ hxa
      have hdiff : τInt x - x =
          (τInt x - algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a) -
            (x - algebraMap (𝓞 (P.N s)) (𝓞 (P.E s)) a) := by ring
      rw [hdiff]
      exact sub_mem hτxa hxa
    have hy_int : IsIntegral ℤ y :=
      ⟨X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm_pos.ne', by simp [hym]⟩
    let yInt : 𝓞 (P.E s) := ⟨y, hy_int⟩
    by_contra hne
    let z : P.E s := τ y * y⁻¹
    have hy_ne0 : y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hm_pos.ne'] at hym
      exact zero_ne_one hym
    have hz_ne1 : z ≠ 1 := fun h1 ↦ hne (by calc τ y = z * y := by simp [z, hy_ne0]
      _ = y := by rw [h1, one_mul])
    have hzm : z ^ m = 1 := by
      rw [mul_pow, ← map_pow, inv_pow, hym, map_one, inv_one, mul_one]
    have hz_sum : ∑ i ∈ Finset.range m, z ^ i = 0 := by
      have hgeom := geom_sum_mul z m
      rw [hzm, sub_self] at hgeom
      exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hz_ne1)
    have hy_inv_int : IsIntegral ℤ y⁻¹ := by
      have : y⁻¹ = y ^ (m - 1) := by
        apply mul_left_cancel₀ hy_ne0
        rw [mul_inv_cancel₀ hy_ne0, ← pow_succ', Nat.sub_add_cancel hm_pos, hym]
      rw [this]
      exact hy_int.pow _
    let zInt : 𝓞 (P.E s) := τInt yInt * ⟨y⁻¹, hy_inv_int⟩
    have hzInt_val : (zInt : P.E s) = z := rfl
    have hz_sub_mem : zInt - 1 ∈ Q := by
      have h1 : zInt - 1 = (τInt yInt - yInt) * ⟨y⁻¹, hy_inv_int⟩ := by
        apply NumberField.RingOfIntegers.coe_injective
        change τ y * y⁻¹ - 1 = (τ y - y) * y⁻¹
        rw [sub_mul, mul_inv_cancel₀ hy_ne0]
      rw [h1]
      exact Ideal.mul_mem_right _ Q (hτ_mod yInt)
    have hsum_int : ∑ i ∈ Finset.range m, zInt ^ i = 0 := by
      apply NumberField.RingOfIntegers.coe_injective
      simpa [hzInt_val] using hz_sum
    have hm_mem : (m : 𝓞 (P.E s)) ∈ Q := by
      have hdiff : (m : 𝓞 (P.E s)) = ∑ i ∈ Finset.range m, (1 - zInt ^ i) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          hsum_int, sub_zero]
      rw [hdiff]
      refine Ideal.sum_mem Q fun i _ ↦ ?_
      obtain ⟨c, hc⟩ := show (1 - zInt) ∣ (1 - zInt ^ i) by
        simpa using sub_dvd_pow_sub_pow (1 : 𝓞 (P.E s)) zInt i
      rw [hc, show 1 - zInt = -(zInt - 1) by ring]
      exact Ideal.mul_mem_right c Q (neg_mem hz_sub_mem)
    have hm_mem_δ : (m : 𝓞 P.F) ∈ Ideal.span {P.δ} := by
      have hQ_comF : Ideal.span {P.δ} = Q.comap (algebraMap (𝓞 P.F) (𝓞 (P.E s))) := hQ_overF.over
      rw [hQ_comF]
      simpa [Ideal.mem_comap] using hm_mem
    have hdvd_pow : P.ellDelta ∣ m ^ P.g := by
      have hle : Ideal.span {(m : 𝓞 P.F)} ≤ Ideal.span {P.δ} :=
        (Ideal.span_singleton_le_iff_mem _).2 hm_mem_δ
      have hd := Ideal.absNorm_dvd_absNorm_of_le hle
      rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at hd
    exact hell_not_dvd (P.ellDelta_prime.dvd_of_dvd_pow hdvd_pow)
  -- Since `τ y = y`, `y` lies in `P.N s`.
  have hy_in_N : ∃ y₀ : P.N s, algebraMap (P.N s) (P.E s) y₀ = y := by
    obtain ⟨c0, c1, hy_decomp⟩ := P.exists_add_mul_sqrtNegDeltaInE s y
    have hc1 : c1 = 0 := by
      have h1 := congrArg τ hy_decomp
      rw [hy_fix, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hτ_root] at h1
      have h2 : (2 : P.E s) * (algebraMap (P.N s) (P.E s) c1 * P.sqrtNegDeltaInE s) = 0 := by
        linear_combination h1 - hy_decomp
      have hroot_ne : P.sqrtNegDeltaInE s ≠ 0 := by
        intro h0
        have hsq := P.sqrtNegDeltaInE_sq s
        rw [h0, zero_pow two_ne_zero] at hsq
        have hδ0 : (P.δ : P.F) = 0 := by
          apply (algebraMap P.F (P.E s)).injective
          rw [map_zero]
          linear_combination hsq
        exact isMaximal_ne_bot P.F P.span_delta_isMaximal
          (by rw [Ideal.span_singleton_eq_bot]; exact Subtype.ext hδ0)
      have hmap0 : algebraMap (P.N s) (P.E s) c1 = 0 := by
        rcases mul_eq_zero.1 h2 with h20 | hm0
        · exact absurd h20 two_ne_zero
        · exact (mul_eq_zero.1 hm0).resolve_right hroot_ne
      exact (algebraMap (P.N s) (P.E s)).injective (hmap0.trans (map_zero _).symm)
    exact ⟨c0, by rw [hy_decomp, hc1, map_zero, zero_mul, add_zero]⟩
  -- Step C: `y₀ ∈ P.N s` with `y₀ ^ m = 1` lies in `ℚ(ζ_{q₁})` by the diamond intersection lemma.
  obtain ⟨y₀, rfl⟩ := hy_in_N
  have hy₀m : y₀ ^ m = 1 := (algebraMap (P.N s) (P.E s)).injective (by simpa using hym)
  suffices hy₀q₁ : y₀ ^ P.q₁ s = 1 by rw [← map_pow, hy₀q₁, map_one]
  let Ω := AlgebraicClosure ℚ
  let iN : P.N s →ₐ[ℚ] Ω := IsAlgClosed.lift
  let iM' : P.M' →ₐ[ℚ] Ω := iN.comp (IsScalarTower.toAlgHom ℚ P.M' (P.N s))
  let M_gal : IntermediateField ℚ Ω := IntermediateField.normalClosure ℚ iM'.fieldRange Ω
  have hM'_fin : FiniteDimensional ℚ iM'.fieldRange :=
    (fieldRangeEquiv iM').toLinearEquiv.finiteDimensional
  have hM_gal_fin : FiniteDimensional ℚ M_gal := normalClosure.is_finiteDimensional ℚ iM'.fieldRange Ω
  have hM_gal_norm : Normal ℚ M_gal := normalClosure.normal ℚ iM'.fieldRange Ω
  set n_lcm : ℕ := Nat.lcm m (P.q₁ s)
  have hn_pos : 0 < n_lcm := Nat.lcm_pos hm_pos (NeZero.pos _)
  have : NeZero n_lcm := ⟨hn_pos.ne'⟩
  obtain ⟨ζ_big, hζ_big⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot Ω Ω (S := {n_lcm}) (Set.mem_singleton n_lcm) hn_pos.ne'
  let B' : IntermediateField ℚ Ω := ℚ⟮ζ_big⟯
  let z₁ : Ω := iN (P.zetaN s)
  have hz₁ : IsPrimitiveRoot z₁ (P.q₁ s) :=
    (P.isPrimitiveRoot_zetaN s).map_of_injective iN.injective
  let K₁ : IntermediateField ℚ Ω := ℚ⟮z₁⟯
  let z₀ : Ω := z₁ ^ towerDeg s
  have hz₀ : IsPrimitiveRoot z₀ P.q₀ := hz₁.pow (NeZero.pos _) (mul_comm _ _)
  let K₀ : IntermediateField ℚ Ω := ℚ⟮z₀⟯
  have hB'_cyc : IsCyclotomicExtension {n_lcm} ℚ B' :=
    hζ_big.intermediateField_adjoin_isCyclotomicExtension _
  have hK₁_cyc : IsCyclotomicExtension {P.q₁ s} ℚ K₁ :=
    hz₁.intermediateField_adjoin_isCyclotomicExtension _
  have hK₀_cyc : IsCyclotomicExtension {P.q₀} ℚ K₀ :=
    hz₀.intermediateField_adjoin_isCyclotomicExtension _
  have hB'_fin : FiniteDimensional ℚ B' :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ_big)
  have hK₀K₁ : K₀ ≤ K₁ := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z₁) _
  have hK₁B' : K₁ ≤ B' := by
    rw [IntermediateField.adjoin_simple_le_iff]
    obtain ⟨k, -, hk⟩ := hζ_big.eq_pow_of_pow_eq_one (ξ := z₁)
      (by
        obtain ⟨c, hc⟩ := Nat.dvd_lcm_right m (P.q₁ s)
        dsimp only [n_lcm]
        rw [hc, pow_mul, hz₁.pow_eq_one, one_pow])
    rw [← hk]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ_big) k
  have hK₀B' : K₀ ≤ B' := hK₀K₁.trans hK₁B'
  have hM_gal_eqv : Nonempty (M_gal ≃ₐ[ℚ] IntermediateField.normalClosure ℚ P.M' Ω) :=
    ⟨IntermediateField.equivOfEq (normalClosure_fieldRange_eq iM')⟩
  have hinf_K₀ : M_gal ⊓ B' ≤ K₀ := by
    have h1 := P.normalClosure_M'_sup_cyclo_inf_eq (m := n_lcm) hM_gal_eqv hK₀B'
    exact (inf_le_inf_right B' le_sup_left).trans h1.le
  have hinf_K₁ : (M_gal ⊔ K₁) ⊓ B' = K₁ := by
    have hB'_norm : Normal ℚ B' := (IsCyclotomicExtension.isAbelianGalois {n_lcm} ℚ B').to_normal
    exact @sup_inf_eq_of_inf_le ℚ Ω _ _ _ _ _ M_gal K₁ B'
      (finiteDimensional_rat_cast hM_gal_fin) (finiteDimensional_rat_cast hB'_fin)
      (normal_rat_cast hM_gal_norm) (normal_rat_cast hB'_norm) hK₁B' (hinf_K₀.trans hK₀K₁)
  have hy₀_in_MK₁ : iN y₀ ∈ M_gal ⊔ K₁ := by
    have hy : y₀ ∈ P.M'[P.zetaN s] := (P.adjoin_M'_zetaN_eq_top s) ▸ trivial
    refine Algebra.adjoin_induction (p := fun u _ ↦ iN u ∈ M_gal ⊔ K₁)
      (fun b hb ↦ by
        rw [Set.mem_singleton_iff.1 hb]
        exact (le_sup_right : K₁ ≤ M_gal ⊔ K₁) (IntermediateField.mem_adjoin_simple_self ℚ z₁))
      (fun a ↦ (le_sup_left : M_gal ≤ M_gal ⊔ K₁) (IntermediateField.le_normalClosure _ ⟨a, rfl⟩))
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hy
  have hy₀_in_B' : iN y₀ ∈ B' := by
    obtain ⟨k, -, hk⟩ := hζ_big.eq_pow_of_pow_eq_one (ξ := iN y₀) (by
      obtain ⟨c, hc⟩ := Nat.dvd_lcm_left m (P.q₁ s)
      dsimp only [n_lcm]
      rw [hc, pow_mul, ← map_pow, hy₀m, map_one, one_pow])
    rw [← hk]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ_big) k
  have hy₀_in_K₁ : iN y₀ ∈ K₁ := hinf_K₁ ▸ ⟨hy₀_in_MK₁, hy₀_in_B'⟩
  -- Pull `iN y₀ ∈ K₁` back to `CyclotomicField (P.q₁ s) ℚ` to apply `torsionOrder_eq` cleanly.
  have : IsCyclotomicExtension {P.q₁ s} ℚ (CyclotomicField (P.q₁ s) ℚ) :=
    CyclotomicField.isCyclotomicExtension (P.q₁ s) ℚ
  let embCyc : CyclotomicField (P.q₁ s) ℚ →ₐ[ℚ] Ω := cycloRatLift hz₁
  have hK₁_le_range : K₁ ≤ embCyc.fieldRange := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact ⟨IsCyclotomicExtension.zeta (P.q₁ s) ℚ (CyclotomicField (P.q₁ s) ℚ), cycloRatLift_zeta hz₁⟩
  obtain ⟨yC, hyC⟩ := hK₁_le_range hy₀_in_K₁
  have hyC' : embCyc yC = iN y₀ := hyC
  have hyCm : yC ^ m = 1 := embCyc.injective (by
    change embCyc (yC ^ m) = embCyc 1
    rw [map_pow, hyC', ← map_pow, hy₀m, map_one, map_one])
  have hord_dvd : orderOf yC ∣ P.q₁ s := by
    have hfin : IsOfFinOrder yC := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm_pos, hyCm⟩
    have : NeZero (orderOf yC) := ⟨hfin.orderOf_pos.ne'⟩
    have heven : Even (P.q₁ s) := even_iff_two_dvd.2 (P.two_dvd_q₀.mul_right _)
    simpa [IsCyclotomicExtension.Rat.torsionOrder_eq (K := CyclotomicField (P.q₁ s) ℚ) (n := P.q₁ s),
      heven] using NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf (ζ := yC))
  have hyC_pow : yC ^ P.q₁ s = 1 := orderOf_dvd_iff_pow_eq_one.1 hord_dvd
  exact iN.injective (by
    change iN (y₀ ^ P.q₁ s) = iN 1
    rw [map_pow, ← hyC', ← map_pow, hyC_pow, map_one, map_one])

/-- The norm of `P.ζ s` from `P.E s` to `P.L` is `1`. -/
lemma norm_zeta_eq_one {P : Parameters} {s : ℕ} : Algebra.norm P.L (P.ζ s) = 1 := by
  obtain ⟨vL⟩ : Nonempty (InfinitePlace P.L) := inferInstance
  let φ : P.L →+* ℂ := New.Φ vL
  let φF : P.F →+* ℂ := φ.comp (algebraMap P.F P.L)
  let _ : Algebra P.L ℂ := φ.toAlgebra
  let _ : Algebra P.F ℂ := φF.toAlgebra
  have htower : IsScalarTower P.F P.L ℂ := IsScalarTower.of_algebraMap_eq' rfl
  have hlift (g : P.N s →ₐ[P.F] ℂ) :
      eval₂ g.toRingHom (φ P.sqrtNegDelta) (P.deltaPoly (P.N s)) = 0 := by
    simp only [deltaPoly, eval₂_add, eval₂_X_pow, eval₂_C]
    have h1 : g.toRingHom (algebraMap P.F (P.N s) (P.δ : P.F)) =
        φ (algebraMap P.F P.L (P.δ : P.F)) := g.commutes (P.δ : P.F)
    rw [h1, ← map_pow, P.sqrtNegDelta_sq, map_neg]
    ring
  let e : (P.E s →ₐ[P.L] ℂ) ≃ (P.N s →ₐ[P.F] ℂ) :=
    { toFun := fun f ↦
        { toRingHom := f.toRingHom.comp (algebraMap (P.N s) (P.E s))
          commutes' := fun a ↦ by
            change f (algebraMap (P.N s) (P.E s) (algebraMap P.F (P.N s) a)) =
              φ (algebraMap P.F P.L a)
            rw [← IsScalarTower.algebraMap_apply P.F (P.N s) (P.E s),
              IsScalarTower.algebraMap_apply P.F P.L (P.E s)]
            exact f.commutes (algebraMap P.F P.L a) }
      invFun := fun g ↦
        { toRingHom := AdjoinRoot.lift g.toRingHom (φ P.sqrtNegDelta) (hlift g)
          commutes' := fun x ↦ by
            induction x using AdjoinRoot.induction_on with | ih q =>
            change AdjoinRoot.lift g.toRingHom (φ P.sqrtNegDelta) (hlift g)
                (algebraMap P.L (P.E s) (AdjoinRoot.mk (P.deltaPoly P.F) q)) =
              φ (AdjoinRoot.mk (P.deltaPoly P.F) q)
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
            simp only [map_sum, map_mul, map_pow]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 : AdjoinRoot.lift g.toRingHom (φ P.sqrtNegDelta) (hlift g)
                (algebraMap P.L (P.E s) (AdjoinRoot.root (P.deltaPoly P.F))) =
                φ (AdjoinRoot.root (P.deltaPoly P.F)) := by
              change AdjoinRoot.lift g.toRingHom (φ P.sqrtNegDelta) (hlift g)
                  (algebraMap P.L (P.E s) P.sqrtNegDelta) = φ P.sqrtNegDelta
              rw [P.algebraMap_L_E_sqrtNegDelta s]
              exact AdjoinRoot.lift_root (hlift g)
            have h2 : AdjoinRoot.lift g.toRingHom (φ P.sqrtNegDelta) (hlift g)
                (algebraMap P.L (P.E s) (algebraMap P.F P.L (q.coeff i))) =
                φ (algebraMap P.F P.L (q.coeff i)) := by
              rw [← IsScalarTower.algebraMap_apply P.F P.L (P.E s),
                IsScalarTower.algebraMap_apply P.F (P.N s) (P.E s)]
              change AdjoinRoot.lift g.toRingHom (φ P.sqrtNegDelta) (hlift g)
                (AdjoinRoot.of (P.deltaPoly (P.N s)) (algebraMap P.F (P.N s) (q.coeff i))) = _
              rw [AdjoinRoot.lift_of]
              exact g.commutes (q.coeff i)
            rw [h1, h2] }
      left_inv := fun f ↦ by
        apply AlgHom.ext
        intro x
        let g : P.N s →ₐ[P.F] ℂ :=
          { toRingHom := f.toRingHom.comp (algebraMap (P.N s) (P.E s))
            commutes' := fun a ↦ by
              change f (algebraMap (P.N s) (P.E s) (algebraMap P.F (P.N s) a)) =
                φ (algebraMap P.F P.L a)
              rw [← IsScalarTower.algebraMap_apply P.F (P.N s) (P.E s),
                IsScalarTower.algebraMap_apply P.F P.L (P.E s)]
              exact f.commutes (algebraMap P.F P.L a) }
        exact RingHom.congr_fun (AdjoinRoot.ringHom_ext
          (by ext a; exact AdjoinRoot.lift_of (hlift g))
          (by
            rw [AdjoinRoot.lift_root]
            change φ P.sqrtNegDelta = f (P.sqrtNegDeltaInE s)
            rw [← P.algebraMap_L_E_sqrtNegDelta s]
            exact (f.commutes P.sqrtNegDelta).symm)) x
      right_inv := fun g ↦ by
        ext a
        exact AdjoinRoot.lift_of (hlift g) }
  apply φ.injective
  rw [map_one]
  change algebraMap P.L ℂ (Algebra.norm P.L (P.ζ s)) = 1
  rw [Algebra.norm_eq_prod_embeddings P.L ℂ (P.ζ s)]
  have hprod : ∏ f : P.E s →ₐ[P.L] ℂ, f (P.ζ s) = ∏ g : P.N s →ₐ[P.F] ℂ, g (P.zetaN s) :=
    Fintype.prod_equiv e _ _ fun f ↦ by simp [e, ζ]
  rw [hprod]
  have hrealF : ComplexEmbedding.IsReal φF :=
    NumberField.IsTotallyReal.complexEmbedding_isReal φF
  let conjG : (P.N s →ₐ[P.F] ℂ) → (P.N s →ₐ[P.F] ℂ) := fun g ↦
    { toRingHom := ComplexEmbedding.conjugate g.toRingHom
      commutes' := fun a ↦ by
        change starRingEnd ℂ (g (algebraMap P.F (P.N s) a)) = φF a
        rw [g.commutes]
        exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hrealF) a }
  refine Finset.prod_involution (fun g _ ↦ conjG g) ?_ ?_ ?_ ?_
  · intro g _
    have hnorm : ‖g (P.zetaN s)‖ = 1 :=
      ((P.isPrimitiveRoot_zetaN s).map_of_injective g.injective).norm'_eq_one (NeZero.ne _)
    have hne : g (P.zetaN s) ≠ 0 := fun h0 ↦ by rw [h0, _root_.norm_zero] at hnorm; norm_num at hnorm
    change g (P.zetaN s) * starRingEnd ℂ (g (P.zetaN s)) = 1
    rw [← Complex.inv_eq_conj hnorm, mul_inv_cancel₀ hne]
  · intro g _ _ heq
    have h1 : g (P.zetaN s) = starRingEnd ℂ (g (P.zetaN s)) :=
      (AlgHom.congr_fun heq (P.zetaN s)).symm
    have hnorm : ‖g (P.zetaN s)‖ = 1 :=
      ((P.isPrimitiveRoot_zetaN s).map_of_injective g.injective).norm'_eq_one (NeZero.ne _)
    have hne : g (P.zetaN s) ≠ 0 := fun h0 ↦ by rw [h0, _root_.norm_zero] at hnorm; norm_num at hnorm
    have hsq : g (P.zetaN s) ^ 2 = 1 := by
      calc g (P.zetaN s) ^ 2 = g (P.zetaN s) * g (P.zetaN s) := sq _
        _ = g (P.zetaN s) * (g (P.zetaN s))⁻¹ := by
            rw [Complex.inv_eq_conj hnorm]; exact congrArg (g (P.zetaN s) * ·) h1
        _ = 1 := mul_inv_cancel₀ hne
    have hdvd : P.q₁ s ∣ 2 :=
      ((P.isPrimitiveRoot_zetaN s).map_of_injective g.injective).dvd_of_pow_eq_one 2 hsq
    have hle : 18480 ≤ 2 :=
      (Nat.le_of_dvd P.q₀_pos P.dvd_q₀).trans
        ((Nat.le_of_dvd (NeZero.pos _) (P.q₀.dvd_mul_right (towerDeg s))).trans
          (Nat.le_of_dvd (by norm_num) hdvd))
    omega
  · intro g _; exact Finset.mem_univ _
  · intro g _
    ext x
    change starRingEnd ℂ (starRingEnd ℂ (g x)) = g x
    simp

/-- Product of `Φ v y` over all `v : P.Φ s` equals `∏ u : InfinitePlace P.L, Φ u (Algebra.norm P.L y)`. -/
lemma prod_phi_eq_norm {P : Parameters} {s : ℕ} {y : P.E s} :
    ∏ v : P.Φ s, New.Φ v y = ∏ u : InfinitePlace P.L, New.Φ u (Algebra.norm P.L y) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun v : P.Φ s ↦ v.comap (algebraMap P.L (P.E s)))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  let _ : Algebra P.L ℂ := (New.Φ u).toAlgebra
  have hnorm := Algebra.norm_eq_prod_embeddings P.L ℂ y
  change _ = algebraMap P.L ℂ (Algebra.norm P.L y)
  rw [hnorm]
  let e : {v : P.Φ s // v.comap (algebraMap P.L (P.E s)) = u} ≃ (P.E s →ₐ[P.L] ℂ) :=
    { toFun := fun v ↦
        { toRingHom := New.Φ v.1
          commutes' := fun x ↦ by
            have := P.phi_E_comp_L_eq_phi_L s v.1
            rw [v.2] at this
            exact RingHom.congr_fun this x }
      invFun := fun f ↦
        ⟨InfinitePlace.mk f.toRingHom, by
          rw [InfinitePlace.comap_mk]
          have : f.toRingHom.comp (algebraMap P.L (P.E s)) = New.Φ u := RingHom.ext f.commutes
          rw [this, New.PlaceEmbedding.mk_Φ u]⟩
      left_inv := fun v ↦ Subtype.ext (by simp [New.PlaceEmbedding.mk_Φ])
      right_inv := fun f ↦ by
        apply AlgHom.ext
        intro x
        have him : 0 < (f.toRingHom (P.sqrtNegDeltaInE s)).im := by
          rw [← P.algebraMap_L_E_sqrtNegDelta s]
          change 0 < (f (algebraMap P.L (P.E s) P.sqrtNegDelta)).im
          rw [f.commutes]
          exact P.phi_L_sqrtNegDelta_im_pos u
        have hphi := P.phi_mk_eq_of_im_pos s him
        exact RingHom.congr_fun hphi x }
  rw [Finset.prod_subtype (p := fun v : P.Φ s ↦ v.comap (algebraMap P.L (P.E s)) = u)
    (Finset.univ.filter fun v : P.Φ s ↦ v.comap (algebraMap P.L (P.E s)) = u) (fun _ ↦ by simp)]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-! ### Different containment and unconditional root discriminant bounds -/

/-- `P.E s` is generated over `P.L₀` by `P.ζ s`. -/
lemma adjoin_L₀_zeta_eq_top : P.L₀[P.ζ s] = ⊤ := by
  refine _root_.eq_top_iff.2 fun x _ ↦ ?_
  induction x using AdjoinRoot.induction_on with | ih q =>
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ i)
  · have hmem : q.coeff i ∈ P.M'[P.zetaN s] := (P.adjoin_M'_zetaN_eq_top s) ▸ trivial
    refine Algebra.adjoin_induction
      (p := fun u _ ↦ algebraMap (P.N s) (P.E s) u ∈ P.L₀[P.ζ s])
      (fun b hb ↦ by
        rw [Set.mem_singleton_iff.1 hb]
        exact Algebra.subset_adjoin rfl)
      (fun a ↦ by
        rw [← IsScalarTower.algebraMap_apply P.M' (P.N s) (P.E s),
          IsScalarTower.algebraMap_apply P.M' P.L₀ (P.E s)]
        exact Subalgebra.algebraMap_mem _ _)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hmem
  · have : P.sqrtNegDeltaInE s = algebraMap P.L₀ (P.E s) (AdjoinRoot.root (P.deltaPoly P.M')) :=
      (AdjoinRoot.liftAlgHom_root ..).symm
    change P.sqrtNegDeltaInE s ∈ P.L₀[P.ζ s]
    rw [this]
    exact Subalgebra.algebraMap_mem _ _

/-- `((P.absDiscBase * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s))`. -/
lemma conductor_mem_differentIdeal :
    ((P.absDiscBase * P.q₁ s : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  have h1 : (P.absDiscBase : 𝓞 P.L₀) ∈ differentIdeal ℤ (𝓞 P.L₀) :=
    natAbs_discr_mem_differentIdeal P.L₀
  have h2 : (P.q₁ s : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)) := by
    let z : 𝓞 (P.E s) := (P.isPrimitiveRoot_zeta s).toInteger
    have hz : IsPrimitiveRoot z (P.q₁ s) := (P.isPrimitiveRoot_zeta s).toInteger_isPrimitiveRoot
    have hgen : P.L₀[(z : P.E s)] = ⊤ := P.adjoin_L₀_zeta_eq_top s
    have hcond := conductor_mul_differentIdeal (𝓞 P.L₀) P.L₀ (P.E s) z hgen
    have hmin_dvd : minpoly (𝓞 P.L₀) z ∣ cyclotomic (P.q₁ s) (𝓞 P.L₀) := by
      refine minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 P.L₀) z) ?_
      rw [← eval_map_algebraMap, map_cyclotomic]
      exact hz.isRoot_cyclotomic NeZero.one_le
    obtain ⟨Q, hQ⟩ := hmin_dvd
    have hderiv_dvd : aeval z (minpoly (𝓞 P.L₀) z).derivative ∣
        (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z := by
      have h1' := congrArg (aeval z) (congrArg Polynomial.derivative hQ)
      simp only [derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero] at h1'
      rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic] at h1'
      exact ⟨aeval z Q, h1'⟩
    have hcycl_dvd : (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣
        (P.q₁ s : 𝓞 (P.E s)) := by
      set f : (𝓞 (P.E s))[X] := cyclotomic (P.q₁ s) (𝓞 (P.E s))
      have hroot : f.eval z = 0 := hz.isRoot_cyclotomic NeZero.one_le
      obtain ⟨R, hR⟩ : f ∣ X ^ P.q₁ s - 1 := cyclotomic.dvd_X_pow_sub_one _ _
      refine ⟨R.eval z * z, ?_⟩
      calc (P.q₁ s : 𝓞 (P.E s)) = (X ^ P.q₁ s - 1 : (𝓞 (P.E s))[X]).derivative.eval z * z := by
            simp [derivative_pow, mul_assoc, pow_sub_one_mul, hz.pow_eq_one, NeZero.ne]
        _ = f.derivative.eval z * (R.eval z * z) := by simp [hR, hroot, mul_assoc]
    have hmem_span : (P.q₁ s : 𝓞 (P.E s)) ∈ Ideal.span {aeval z (minpoly (𝓞 P.L₀) z).derivative} :=
      Ideal.mem_span_singleton.2 (hderiv_dvd.trans hcycl_dvd)
    rw [← hcond] at hmem_span
    exact Ideal.mul_le_right hmem_span
  have h1' : (P.absDiscBase : 𝓞 (P.E s)) ∈
      Ideal.map (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))) (differentIdeal ℤ (𝓞 P.L₀)) := by
    simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 P.L₀) (𝓞 (P.E s))) h1
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.L₀) (𝓞 (P.E s)), Nat.cast_mul,
    mul_comm (differentIdeal (𝓞 P.L₀) (𝓞 (P.E s)))]
  exact Ideal.mul_mem_mul h1' h2

/-- Unconditional upper bound `rootDiscr (P.E s) ≤ P.absDiscBase * P.q₁ s`. -/
lemma rootDiscr_le_absDiscBase_mul_q₁ :
    NumberField.rootDiscr (P.E s) ≤ (P.absDiscBase * P.q₁ s : ℕ) := by
  have hdvd : (NumberField.discr (P.E s)).natAbs ∣
      (P.absDiscBase * P.q₁ s) ^ Module.finrank ℚ (P.E s) := by
    rw [← NumberField.absNorm_differentIdeal (P.E s) (𝓞 (P.E s)),
      ← NumberField.RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem _).2 (P.conductor_mem_differentIdeal s))
  have hle : |(NumberField.discr (P.E s) : ℝ)| ≤
      ((P.absDiscBase * P.q₁ s : ℕ) : ℝ) ^ (Module.finrank ℚ (P.E s) : ℝ) := by
    rw [Real.rpow_natCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.le_of_dvd (pow_pos (mul_pos P.absDiscBase_pos (NeZero.pos _)) _) hdvd
  rw [NumberField.rootDiscr_def, Int.cast_abs,
    Real.rpow_inv_le_iff_of_pos (abs_nonneg _)
      (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := P.E s))]
  exact hle

/-- Unconditional lower bound `2 ^ s ≤ rootDiscr (P.E s)` via `CyclotomicField (2 ^ (s + 1)) ℚ`,
whose root discriminant equals `2 ^ s`. -/
lemma two_pow_le_rootDiscr : (2 : ℝ) ^ s ≤ NumberField.rootDiscr (P.E s) := by
  have h2_dvd : 2 ^ (s + 1) ∣ P.q₁ s := P.two_pow_dvd_q₁ s
  let ζ₂ : P.E s := P.ζ s ^ (P.q₁ s / 2 ^ (s + 1))
  have hζ₂ : IsPrimitiveRoot ζ₂ (2 ^ (s + 1)) :=
    (P.isPrimitiveRoot_zeta s).pow (NeZero.pos _) (Nat.div_mul_cancel h2_dvd).symm
  let K₂ : Type := CyclotomicField (2 ^ (s + 1)) ℚ
  have : IsCyclotomicExtension {2 ^ (s + 1)} ℚ K₂ :=
    CyclotomicField.isCyclotomicExtension (2 ^ (s + 1)) ℚ
  let _ : Algebra K₂ (P.E s) := (cycloRatLift hζ₂).toRingHom.toAlgebra
  have hgen : IsPrimitiveRoot (IsCyclotomicExtension.zeta (2 ^ (s + 1)) ℚ K₂) (2 ^ (s + 1)) :=
    IsCyclotomicExtension.zeta_spec (2 ^ (s + 1)) ℚ K₂
  let g : 𝓞 K₂ := hgen.toInteger
  have hg : IsPrimitiveRoot g (2 ^ (s + 1)) := hgen.toInteger_isPrimitiveRoot
  have hcond : conductor ℤ g * differentIdeal ℤ (𝓞 K₂) =
      Ideal.span {aeval g (minpoly ℤ g).derivative} :=
    conductor_mul_differentIdeal ℤ ℚ K₂ g
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hgen)
  have hmin : cyclotomic (2 ^ (s + 1)) ℤ = minpoly ℤ g :=
    (Polynomial.cyclotomic_eq_minpoly hgen (pow_pos two_pos _)).trans
      (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K₂) K₂)
        NumberField.RingOfIntegers.coe_injective g)
  rw [conductor_eq_top_of_adjoin_eq_top (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hgen),
    Ideal.top_mul, ← hmin] at hcond
  have hcyc : cyclotomic (2 ^ (s + 1)) ℤ = X ^ (2 ^ s) + 1 := by
    rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ, add_comm]
  have hderiv : (cyclotomic (2 ^ (s + 1)) ℤ).derivative =
      C ((2 ^ s : ℕ) : ℤ) * X ^ (2 ^ s - 1) := by
    rw [hcyc, derivative_add, derivative_X_pow, derivative_one, add_zero]
  have haeval : aeval g (cyclotomic (2 ^ (s + 1)) ℤ).derivative =
      ((2 ^ s : ℕ) : 𝓞 K₂) * g ^ (2 ^ s - 1) := by
    rw [hderiv, map_mul, aeval_C, map_pow, aeval_X, eq_intCast, Int.cast_natCast]
  have hg_unit : IsUnit (g ^ (2 ^ s - 1)) :=
    (isUnit_iff_exists_inv.2 ⟨g ^ (2 ^ (s + 1) - 1), by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ two_pos)]
      exact hg.pow_eq_one⟩).pow _
  have hspan_eq : differentIdeal ℤ (𝓞 K₂) = Ideal.span {((2 ^ s : ℕ) : 𝓞 K₂)} := by
    rw [hcond, haeval]
    exact Ideal.span_singleton_mul_right_unit hg_unit _
  have hdiscr : (NumberField.discr K₂).natAbs = (2 ^ s) ^ Module.finrank ℚ K₂ := by
    rw [← NumberField.absNorm_differentIdeal K₂ (𝓞 K₂), hspan_eq,
      Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hrd_K₂ : NumberField.rootDiscr K₂ = (2 : ℝ) ^ s := by
    rw [NumberField.rootDiscr_def, Int.abs_eq_natAbs, Int.cast_natCast, hdiscr, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < Module.finrank ℚ K₂ :=
      by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K₂)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hpos.ne',
      Real.rpow_one]
  exact hrd_K₂ ▸ rootDiscr_le_of_algebra K₂ (P.E s)

/-! ### Period constant `bigOmega` -/

/-- The logarithmic derivative constant `-(1 + c_off(F, δ))` generalizing `chowlaSelbergConst d`. -/
def logDerivConst : ℝ := -(1 + crossConst P.F P.δ)

/-- The archimedean period constant `Ω = exp(logDerivConst) * (2π / rd_E)`. -/
def bigOmega : ℝ := Real.exp P.logDerivConst * (2 * Real.pi / NumberField.rootDiscr (P.E s))

lemma bigOmega_pos : 0 < P.bigOmega s := by
  unfold bigOmega
  have hrd : 0 < NumberField.rootDiscr (P.E s) := New.rootDiscr_pos (P.E s)
  positivity

/-! ### Galois closure `E_gal`, Frobenius lifts `frobAt`, crossing exponents, and partner places -/

/-- The Galois closure `E_s^gal` inside `ℂ`: compositum of all complex images of `P.E s`. -/
def E_gal : IntermediateField ℚ ℂ :=
  ⨆ (φ : P.E s →+* ℂ), φ.toRatAlgHom.fieldRange

/-- The canonical embedding `Φ v` valued in `P.E_gal s`. -/
def phiToGal (v : P.Φ s) : P.E s →+* P.E_gal s where
  toFun x := ⟨New.Φ v x,
    (le_iSup (fun φ : P.E s →+* ℂ ↦ φ.toRatAlgHom.fieldRange) (New.Φ v)) ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' := fun x y ↦ Subtype.ext (map_add _ x y)

/-- A Frobenius lift `σ ∈ Gal(E_s^gal / ℚ)` at a `p`-adic place `ι : New.PadicPlace p`, selected
canonically via `Classical.epsilon` (identity if none satisfies the local congruence). -/
def frobAt (p : ℕ) [Fact p.Prime] [New.PadicPlace p] : P.E_gal s ≃ₐ[ℚ] P.E_gal s :=
  open Classical in
  if h : ∃ σ : P.E_gal s ≃ₐ[ℚ] P.E_gal s,
      ∀ x : P.E_gal s, IsIntegral ℤ (x : ℂ) →
        ‖New.ιₚ (p := p) ((σ x : ℂ) - (x : ℂ) ^ p)‖ < 1 then
    h.choose
  else AlgEquiv.refl

/-- Whether the `e`-th power of `Frob_ι` sends the `L`-component of `w` into the conjugate CM type
`Φ̄_L` (detected by `im(Frob_ι^e (Φ w √-δ)) < 0`). -/
def isCrossing (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (e : ℕ) (w : P.Φ s) : Prop :=
  0 < e ∧ (((P.frobAt s p ^ e) (P.phiToGal s w (P.sqrtNegDeltaInE s)) : P.E_gal s) : ℂ).im < 0

/-- The set of crossing exponents `{e ≥ 1 | Frob_ι^e (λ_w) ∈ Φ̄_L}` at `(p, ι, w)`. -/
def crossingExponents (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (w : P.Φ s) : Set ℕ :=
  {e : ℕ | P.isCrossing s p e w}

/-- The Frobenius partner place `c ∘ Frob_ι^e ∘ w ∈ P.Φ s` at `(p, ι, e, w)`. -/
def partnerPlace (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (e : ℕ) (w : P.Φ s) : P.Φ s :=
  InfinitePlace.mk ((ComplexEmbedding.conjugate ((P.E_gal s).val.toRingHom.comp
    ((P.frobAt s p ^ e).toAlgHom.toRingHom.comp (P.phiToGal s w)))))

end Parameters

end New.Tower
