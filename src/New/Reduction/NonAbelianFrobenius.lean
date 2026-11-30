module

public import Mathlib
public import New.Analytic.Defs
public import New.Reduction.KeyIdentity
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.MaximalRealOrCMSubfield
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Non-Abelian Weighted Frobenius Sums and Two-Cutoff Remainder Identity

Formalizes the weighted Frobenius identities and two-cutoff remainder identity:

1. **Abstract finite-group core (`GroupFrobeniusDatum`)**: for a finite group `J` embedding via
   `(π, ψ)` into `G × H` with `H` abelian (`G = Gal(K/ℚ)`, `H = Gal(E₀/ℚ)`), quadratic character
   `χ : J →* ℤˣ` with `C = ker χ` surjecting onto `G`, central involution `c ∈ J` with `χ c = -1`,
   `Φ = ker (π|_C)`, and `T₀ ⊆ (π|_C)⁻¹(π c)`:
   * `ker π` (and hence `Φ`) is central in `J` (`ker_le_center`, `phi_le_center`);
   * `|C| = |G| · |Φ|`, i.e. `f / u = N` (`card_C_eq_card_G_mul_card_phi`, `card_C_div_card_phi`);
   * exact coset-hit count `|sΦ ∩ T₀| = v · 1_{π(g)^j = 1}` for `s = c g^j ∈ C` (`card_coset_inter_T0`);
   * **Eq. (8)** (`sum_phi_posPart_eq`):
     `∑_{τ ∈ Φ} (a / p^j - κ(sτ))_+ = u r₂ + v · 1_{π(g)^j = 1} · (r₁ - r₂)`;
   * **Eq. (9)** (`sum_C_posPart_eq`):
     `∑_{τ ∈ C} (κ(τ) / p^j - κ(sτ))_+ = (v - |T₀ ∩ s⁻¹ T₀|) (κ₁ / p^j - κ₂)_+`;
   * independence of both right-hand sides from the conjugacy-class representative `g`
     (`sum_phi_posPart_eq_of_isConj`, `card_T0_inter_inv_mul_eq_of_isConj`,
     `sum_C_posPart_eq_of_isConj`).

2. **Number-field Galois instantiation**: for a finite Galois CM extension `E / ℚ` realized as the
   compositum `E = K · E₀` of a Galois totally real or CM field `K / ℚ` and an abelian extension
   `E₀ / ℚ` containing an imaginary quadratic field `k₀` with `K ∩ k₀ = ℚ`, we prove `E` is CM
   (`isCMField_of_sup_eq_top`), construct the `GroupFrobeniusDatum` (`galoisFrobeniusDatum`), and
   verify centrality of `Gal(E / K)` and surjectivity of `Gal(E / k₀) → Gal(K / ℚ)`.

3. **Unramified Euler-factor coefficient identity**: for `K / ℚ` finite Galois of
   degree `N` and `p` unramified in `K` with arithmetic Frobenius `g_p ∈ Gal(K / ℚ)` of order
   `d_p`,
   `∑_{N(I) = p^j} Λ_K(I) (1 - χ_p^j) = N · log p · 1_{g_p^j = 1} · (1 - χ_p^j)`
   (`sum_idealVonMangoldt_prime_pow_galois`, `finrank_mul_hitWeight_prime_pow_galois`).

4. **Two-cutoff remainder identity and `PlaceFibres` bridge**: exact cancellation of logarithmic
   main terms and constants giving
   `R^χ = (a * v / N) * (R^χ_K(x) - R^χ_K(x₁)) + a * u * R^χ_ℚ(x₁)`
   (`twoCutoff_remainder_identity`, `twoCutoff_remainder_identity_Rhit_Roff`), plus a canonical
   `New.Tower.PlaceFibres` constructor (`GroupFrobeniusDatum.toPlaceFibres`) when `K` is CM.
-/

@[expose] public section

noncomputable section

open Finset NumberField

namespace New.General

/-! ## Section 1: Abstract finite-group core -/

/-- Abstract group-theoretic package for non-abelian weighted Frobenius sums:
`J = Gal(E/ℚ)` embeds in `G × H` (`G = Gal(K/ℚ)`, `H = Gal(E₀/ℚ)` abelian), with quadratic
character `χ : J →* ℤˣ`, central complex conjugation `c ∈ J` (`χ c = -1`), CM-type subgroup
`C = ker χ` surjecting onto `G`, fibre kernel `Φ = ker (π|_C)`, and sparse subset
`T₀ ⊆ (π|_C)⁻¹(π c)`. -/
structure GroupFrobeniusDatum (J G H : Type*) [Group J] [Fintype J] [DecidableEq J]
    [Group G] [Fintype G] [DecidableEq G] [CommGroup H] [Fintype H] [DecidableEq H] where
  /-- Restriction `π : J →* G`. -/
  π : J →* G
  /-- Restriction `ψ : J →* H` to the abelian factor `H`. -/
  ψ : J →* H
  /-- Injectivity of `J → G × H` (`E = K · E₀`). -/
  injective_prod : Function.Injective fun g : J ↦ (π g, ψ g)
  /-- Quadratic character `χ : J →* ℤˣ` of `k₀ / ℚ`. -/
  χ : J →* ℤˣ
  /-- Complex conjugation `c ∈ J`. -/
  c : J
  /-- Complex conjugation is central in `J`. -/
  c_mem_center : c ∈ Subgroup.center J
  /-- Complex conjugation is an involution. -/
  c_mul_c : c * c = 1
  /-- Complex conjugation acts nontrivially on `k₀`. -/
  χ_c : χ c = -1
  /-- Surjectivity of `π|_{ker χ} : ker χ → G` (`K ∩ k₀ = ℚ`). -/
  surjective_π_ker_χ : Function.Surjective (π.comp χ.ker.subtype)
  /-- Sparse subset `T₀ ⊆ (π|_C)⁻¹(π c)`. -/
  T₀ : Finset χ.ker
  /-- Every element of `T₀` maps to `π c` under `π`. -/
  π_eq_of_mem_T₀ : ∀ τ ∈ T₀, π (τ : J) = π c

namespace GroupFrobeniusDatum

variable {J G H : Type*} [Group J] [Fintype J] [DecidableEq J]
  [Group G] [Fintype G] [DecidableEq G] [CommGroup H] [Fintype H] [DecidableEq H]

/-- The CM-type subgroup `C = ker χ ≤ J`. -/
abbrev C (D : GroupFrobeniusDatum J G H) : Subgroup J := D.χ.ker

/-- Restriction `π|_C : C →* G`. -/
def πC (D : GroupFrobeniusDatum J G H) : D.C →* G := D.π.comp D.C.subtype

/-- The fibre kernel `Φ = ker (π|_C) ≤ C`. -/
abbrev Φ (D : GroupFrobeniusDatum J G H) : Subgroup D.C := D.πC.ker

/-- Cardinality `f = |C|`. -/
def f (D : GroupFrobeniusDatum J G H) : ℕ := Fintype.card D.C

/-- Cardinality `u = |Φ|`. -/
def u (D : GroupFrobeniusDatum J G H) : ℕ := Fintype.card D.Φ

/-- Cardinality `v = |T₀|`. -/
def v (D : GroupFrobeniusDatum J G H) : ℕ := D.T₀.card

/-- Degree `N = |G|`. -/
def N (_ : GroupFrobeniusDatum J G H) : ℕ := Fintype.card G

/-- Two-valued weight function `κ : C → ℝ`, equal to `κ₁` on `T₀` and `κ₂` on `C \ T₀`. -/
def weight (D : GroupFrobeniusDatum J G H) (κ₁ κ₂ : ℝ) (τ : D.C) : ℝ :=
  if τ ∈ D.T₀ then κ₁ else κ₂

variable (D : GroupFrobeniusDatum J G H)

@[simp]
lemma πC_apply (τ : D.C) : D.πC τ = D.π (τ : J) := rfl

/-- **Centrality of `ker π`**: since `J ↪ G × H` with `H` abelian, every element
of `ker π = Gal(E/K)` is central in `J`. -/
theorem ker_le_center : D.π.ker ≤ Subgroup.center J := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply D.injective_prod
  have hx1 : D.π x = 1 := hx
  exact Prod.ext
    (by simp [map_mul, hx1])
    (by simp [map_mul, mul_comm])

/-- Every element of `Φ = ker (π|_C)` is central in `J`. -/
theorem phi_le_center (τ : D.Φ) : ((τ : D.C) : J) ∈ Subgroup.center J :=
  D.ker_le_center τ.2

/-- Every element of `Φ` is central in `C`. -/
theorem phi_le_center_C : D.Φ ≤ Subgroup.center D.C := by
  intro τ hτ
  rw [Subgroup.mem_center_iff]
  intro y
  exact Subtype.ext ((Subgroup.mem_center_iff.mp (D.ker_le_center hτ)) (y : J))

/-- **Index identity `f = N · u`**: `|C| = |G| · |Φ|`. -/
theorem card_C_eq_card_G_mul_card_phi : D.f = D.N * D.u := by
  have h1 : Fintype.card D.C = Fintype.card (D.C ⧸ D.Φ) * Fintype.card D.Φ := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup D.Φ
    simpa [Nat.card_eq_fintype_card] using this
  have heq : D.C ⧸ D.Φ ≃* G :=
    QuotientGroup.quotientKerEquivOfSurjective D.πC D.surjective_π_ker_χ
  simpa [f, N, u, Fintype.card_congr heq.toEquiv] using h1

/-- Rational form `f / u = N`. -/
theorem card_C_div_card_phi : (D.f : ℝ) / (D.u : ℝ) = (D.N : ℝ) := by
  have hu : (D.u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := D.Φ)).ne'
  rw [D.card_C_eq_card_G_mul_card_phi, Nat.cast_mul, mul_div_cancel_right₀ _ hu]

/-- For an element `g ∈ J` with `χ g = -1` and odd `j`, `c * g^j ∈ C = ker χ`. -/
theorem mul_pow_mem_C {g : J} (hg : D.χ g = -1) {j : ℕ} (hj : Odd j) :
    D.c * g ^ j ∈ D.C := by
  change D.χ (D.c * g ^ j) = 1
  rw [map_mul, map_pow, D.χ_c, hg, Odd.neg_one_pow hj]
  norm_num

/-- The shifted Frobenius element `s = c * g^j ∈ C` for `χ g = -1` and odd `j`. -/
def shiftedFrob {g : J} (hg : D.χ g = -1) {j : ℕ} (hj : Odd j) : D.C :=
  ⟨D.c * g ^ j, D.mul_pow_mem_C hg hj⟩

@[simp]
lemma coe_shiftedFrob {g : J} (hg : D.χ g = -1) {j : ℕ} (hj : Odd j) :
    (D.shiftedFrob hg hj : J) = D.c * g ^ j := rfl

/-- `πC (c * g^j) = π c` if and only if `π g ^ j = 1`. -/
lemma πC_shiftedFrob_eq_iff {g : J} (hg : D.χ g = -1) {j : ℕ} (hj : Odd j) :
    D.πC (D.shiftedFrob hg hj) = D.π D.c ↔ D.π g ^ j = 1 := by
  simp [πC, shiftedFrob, map_mul, map_pow]

/-- **Coset-fibre hit count**: for any `s ∈ C`, the coset `sΦ` is the `πC`-fibre
over `πC s`, so `|sΦ ∩ T₀| = v · 1_{πC s = π c}`. -/
theorem card_coset_inter_T0_of_mem_C (s : D.C) :
    (Finset.univ.filter fun τ : D.Φ ↦ s * (τ : D.C) ∈ D.T₀).card =
      if D.πC s = D.π D.c then D.v else 0 := by
  split_ifs with hs
  · refine Finset.card_bij (fun τ _ ↦ s * (τ : D.C))
      (fun τ hτ ↦ (Finset.mem_filter.mp hτ).2)
      (fun τ₁ _ τ₂ _ h ↦ Subtype.ext (mul_left_cancel h)) ?_
    intro ω hω
    have hmem : s⁻¹ * ω ∈ D.Φ := by
      change D.πC (s⁻¹ * ω) = 1
      rw [map_mul, map_inv, hs, D.πC_apply ω, D.π_eq_of_mem_T₀ ω hω, inv_mul_cancel]
    exact ⟨⟨s⁻¹ * ω, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hω]⟩, by simp⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hmem
    apply hs
    have h1 : D.πC (s * (τ : D.C)) = D.π D.c := D.π_eq_of_mem_T₀ _ hmem
    rw [map_mul, τ.2, mul_one] at h1
    exact h1

/-- Coset-fibre hit count specialized to `s = c * g^j ∈ C`:
`|{τ ∈ Φ | sτ ∈ T₀}| = v · 1_{π(g)^j = 1}`. -/
theorem card_coset_inter_T0 {g : J} (hg : D.χ g = -1) {j : ℕ} (hj : Odd j) :
    (Finset.univ.filter fun τ : D.Φ ↦ D.shiftedFrob hg hj * (τ : D.C) ∈ D.T₀).card =
      if D.π g ^ j = 1 then D.v else 0 := by
  rw [D.card_coset_inter_T0_of_mem_C]
  simp only [D.πC_shiftedFrob_eq_iff]

/-- **Signed coset sum**: for `s = c * g^j ∈ C` (`χ g = -1`, `j` odd) and any
`a, p_pow, κ₁, κ₂ : ℝ`,
`∑_{τ ∈ Φ} (a / p_pow - κ(sτ))_+ = u · r₂ + v · 1_{π(g)^j = 1} · (r₁ - r₂)`
where `rᵢ = (a / p_pow - κᵢ)_+`. -/
theorem sum_phi_posPart_eq {g : J} (hg : D.χ g = -1) {j : ℕ} (hj : Odd j)
    (a p_pow κ₁ κ₂ : ℝ) :
    ∑ τ : D.Φ, max (a / p_pow - D.weight κ₁ κ₂ (D.shiftedFrob hg hj * (τ : D.C))) 0 =
      (D.u : ℝ) * max (a / p_pow - κ₂) 0 +
        if D.π g ^ j = 1 then
          (D.v : ℝ) * (max (a / p_pow - κ₁) 0 - max (a / p_pow - κ₂) 0)
        else 0 := by
  set s := D.shiftedFrob hg hj
  have hsplit : ∀ τ : D.Φ,
      max (a / p_pow - D.weight κ₁ κ₂ (s * (τ : D.C))) 0 =
        max (a / p_pow - κ₂) 0 +
          if s * (τ : D.C) ∈ D.T₀ then
            max (a / p_pow - κ₁) 0 - max (a / p_pow - κ₂) 0
          else 0 := fun τ ↦ by
    unfold weight
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [D.card_coset_inter_T0 hg hj]
  change (D.u : ℝ) * max (a / p_pow - κ₂) 0 + _ = _
  split_ifs <;> simp

/-- **Independence of the signed coset sum from the Frobenius representative**: replacing `g`
by a conjugate `h * g * h⁻¹` leaves `1_{π(g)^j = 1}` and hence the sum unchanged. -/
theorem π_conj_pow_eq_one_iff (g h : J) (j : ℕ) :
    D.π (h * g * h⁻¹) ^ j = 1 ↔ D.π g ^ j = 1 := by
  have hpow : D.π (h * g * h⁻¹) ^ j = D.π h * D.π g ^ j * (D.π h)⁻¹ := by
    rw [map_mul, map_mul, map_inv, conj_pow]
  rw [hpow, mul_inv_eq_one, mul_eq_left]

/-- Conjugating `g` preserves `χ g = -1` (since `ℤˣ` is abelian). -/
lemma χ_conj {g : J} (hg : D.χ g = -1) (h : J) : D.χ (h * g * h⁻¹) = -1 := by
  rw [map_mul, map_mul, map_inv, mul_comm (D.χ h), mul_assoc, mul_inv_cancel, mul_one, hg]

/-- Eq. (8) is independent of the choice of representative `g` in its conjugacy class. -/
theorem sum_phi_posPart_eq_of_isConj {g : J} (hg : D.χ g = -1) (h : J) {j : ℕ} (hj : Odd j)
    (a p_pow κ₁ κ₂ : ℝ) :
    ∑ τ : D.Φ,
        max (a / p_pow - D.weight κ₁ κ₂ (D.shiftedFrob (D.χ_conj hg h) hj * (τ : D.C))) 0 =
      ∑ τ : D.Φ, max (a / p_pow - D.weight κ₁ κ₂ (D.shiftedFrob hg hj * (τ : D.C))) 0 := by
  rw [D.sum_phi_posPart_eq (D.χ_conj hg h) hj, D.sum_phi_posPart_eq hg hj]
  simp only [D.π_conj_pow_eq_one_iff]

/-- The set `T₀ ∩ s⁻¹ T₀` as a `Finset D.C`. -/
def interInvMulT0 (s : D.C) : Finset D.C :=
  D.T₀ ∩ D.T₀.image (fun τ ↦ s⁻¹ * τ)

lemma mem_interInvMulT0 {s τ : D.C} :
    τ ∈ D.interInvMulT0 s ↔ τ ∈ D.T₀ ∧ s * τ ∈ D.T₀ := by
  simp only [interInvMulT0, Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨h1, ω, hω, rfl⟩
    exact ⟨h1, by simpa using hω⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, s * τ, h2, by simp⟩

lemma card_filter_T0_eq_card_interInvMulT0 (s : D.C) :
    (D.T₀.filter fun τ ↦ s * τ ∈ D.T₀).card = (D.interInvMulT0 s).card := by
  congr 1
  ext τ
  rw [Finset.mem_filter, D.mem_interInvMulT0]

/-- **Full-coset shift sum**: for `0 < κ₂ < κ₁`, `1 < p_pow`, and any `s ∈ C`,
`∑_{τ ∈ C} (κ(τ) / p_pow - κ(sτ))_+ = (v - |T₀ ∩ s⁻¹ T₀|) · (κ₁ / p_pow - κ₂)_+`. -/
theorem sum_C_posPart_eq (s : D.C) {κ₁ κ₂ p_pow : ℝ}
    (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁) (hp : 1 < p_pow) :
    ∑ τ : D.C, max (D.weight κ₁ κ₂ τ / p_pow - D.weight κ₁ κ₂ (s * τ)) 0 =
      ((D.v : ℝ) - ((D.interInvMulT0 s).card : ℝ)) * max (κ₁ / p_pow - κ₂) 0 := by
  have hp0 : 0 < p_pow := zero_lt_one.trans hp
  have hκ₁ : 0 < κ₁ := hκ₂.trans hκ
  have hκ₁_div : κ₁ / p_pow < κ₁ := (div_lt_iff₀ hp0).mpr (lt_mul_of_one_lt_right hκ₁ hp)
  have hκ₂_div : κ₂ / p_pow < κ₂ := (div_lt_iff₀ hp0).mpr (lt_mul_of_one_lt_right hκ₂ hp)
  have hterm : ∀ τ : D.C,
      max (D.weight κ₁ κ₂ τ / p_pow - D.weight κ₁ κ₂ (s * τ)) 0 =
        if τ ∈ D.T₀ ∧ s * τ ∉ D.T₀ then max (κ₁ / p_pow - κ₂) 0 else 0 := by
    intro τ
    unfold weight
    by_cases h1 : τ ∈ D.T₀ <;> by_cases h2 : s * τ ∈ D.T₀
    · simp only [h1, h2, ↓reduceIte, not_true_eq_false, and_false]
      exact max_eq_right (by linarith)
    · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self]
    · simp only [h1, h2, ↓reduceIte, false_and]
      exact max_eq_right (by linarith)
    · simp only [h1, h2, ↓reduceIte, false_and]
      exact max_eq_right (by linarith)
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfilt : (Finset.univ.filter fun τ : D.C ↦ τ ∈ D.T₀ ∧ s * τ ∉ D.T₀) =
      D.T₀ \ D.interInvMulT0 s := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, D.mem_interInvMulT0]
    tauto
  have hsub : D.interInvMulT0 s ⊆ D.T₀ := Finset.inter_subset_left
  rw [hfilt, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  rfl

/-- If `πC s ≠ 1`, then `T₀ ∩ s⁻¹ T₀ = ∅`. -/
theorem interInvMulT0_eq_empty_of_πC_ne_one {s : D.C} (hs : D.πC s ≠ 1) :
    D.interInvMulT0 s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro τ hτ
  obtain ⟨h1, h2⟩ := D.mem_interInvMulT0.mp hτ
  have hπ1 : D.πC τ = D.π D.c := D.π_eq_of_mem_T₀ τ h1
  have hπ2 : D.πC (s * τ) = D.π D.c := D.π_eq_of_mem_T₀ (s * τ) h2
  rw [map_mul, hπ1] at hπ2
  exact hs (mul_right_cancel (hπ2.trans (one_mul _).symm))

/-- **Conjugacy invariance of `shiftedFrob` when `πC s = 1`**: if `π (c * g^j) = 1`, then
`c * g^j ∈ ker π ≤ center J`, so conjugating `g` by `h` leaves `s = c * g^j` literally fixed. -/
theorem shiftedFrob_conj_eq_of_πC_eq_one {g : J} (hg : D.χ g = -1) (h : J) {j : ℕ} (hj : Odd j)
    (hs : D.πC (D.shiftedFrob hg hj) = 1) :
    D.shiftedFrob (D.χ_conj hg h) hj = D.shiftedFrob hg hj := by
  apply Subtype.ext
  change D.c * (h * g * h⁻¹) ^ j = D.c * g ^ j
  have hc_comm : h * D.c = D.c * h := (Subgroup.mem_center_iff.mp D.c_mem_center) h
  have hconj : D.c * (h * g * h⁻¹) ^ j = h * (D.c * g ^ j) * h⁻¹ := by
    rw [conj_pow]
    calc D.c * (h * g ^ j * h⁻¹) = (D.c * h) * g ^ j * h⁻¹ := by group
      _ = (h * D.c) * g ^ j * h⁻¹ := by rw [hc_comm]
      _ = h * (D.c * g ^ j) * h⁻¹ := by group
  have hs_center : D.c * g ^ j ∈ Subgroup.center J := D.ker_le_center hs
  rw [hconj, (Subgroup.mem_center_iff.mp hs_center) h, mul_inv_cancel_right]

/-- **Independence of `|T₀ ∩ s⁻¹ T₀|` from the Frobenius representative**. -/
theorem card_T0_inter_inv_mul_eq_of_isConj {g : J} (hg : D.χ g = -1) (h : J) {j : ℕ} (hj : Odd j) :
    (D.interInvMulT0 (D.shiftedFrob (D.χ_conj hg h) hj)).card =
      (D.interInvMulT0 (D.shiftedFrob hg hj)).card := by
  by_cases hs : D.πC (D.shiftedFrob hg hj) = 1
  · rw [D.shiftedFrob_conj_eq_of_πC_eq_one hg h hj hs]
  · have hs' : D.πC (D.shiftedFrob (D.χ_conj hg h) hj) ≠ 1 := by
      intro h1
      apply hs
      have hc_comm : h * D.c = D.c * h := (Subgroup.mem_center_iff.mp D.c_mem_center) h
      have hconj : D.c * (h * g * h⁻¹) ^ j = h * (D.c * g ^ j) * h⁻¹ := by
        rw [conj_pow]
        calc D.c * (h * g ^ j * h⁻¹) = (D.c * h) * g ^ j * h⁻¹ := by group
          _ = (h * D.c) * g ^ j * h⁻¹ := by rw [hc_comm]
          _ = h * (D.c * g ^ j) * h⁻¹ := by group
      change D.π (D.c * (h * g * h⁻¹) ^ j) = 1 at h1
      rw [hconj, map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h1
      exact h1
    rw [D.interInvMulT0_eq_empty_of_πC_ne_one hs, D.interInvMulT0_eq_empty_of_πC_ne_one hs']

/-- **Independence of the full-coset shift sum from the Frobenius representative**. -/
theorem sum_C_posPart_eq_of_isConj {g : J} (hg : D.χ g = -1) (h : J) {j : ℕ} (hj : Odd j)
    {κ₁ κ₂ p_pow : ℝ} (hκ₂ : 0 < κ₂) (hκ : κ₂ < κ₁) (hp : 1 < p_pow) :
    ∑ τ : D.C,
        max (D.weight κ₁ κ₂ τ / p_pow -
          D.weight κ₁ κ₂ (D.shiftedFrob (D.χ_conj hg h) hj * τ)) 0 =
      ∑ τ : D.C,
        max (D.weight κ₁ κ₂ τ / p_pow -
          D.weight κ₁ κ₂ (D.shiftedFrob hg hj * τ)) 0 := by
  rw [D.sum_C_posPart_eq _ hκ₂ hκ hp, D.sum_C_posPart_eq _ hκ₂ hκ hp,
    D.card_T0_inter_inv_mul_eq_of_isConj hg h hj]

/-! ### Bridge to `New.Tower.PlaceFibres` (when `K` is CM, i.e., `π c ≠ 1`) -/

/-- When `π c ≠ 1` (i.e., `K` is CM), `D` induces a canonical `New.Tower.PlaceFibres D.C G`
with `aPlaces = Φ` and `bPlaces = T₀`. -/
def toPlaceFibres (hπc : D.π D.c ≠ 1) : New.Tower.PlaceFibres D.C G where
  res := D.πC
  conjM := fun g ↦ D.π D.c * g
  conjM_involutive := fun g ↦ by
    simp only [← mul_assoc, ← map_mul, D.c_mul_c, map_one, one_mul]
  ν₀ := 1
  conjM_ν₀_ne := by simpa using hπc
  bPlaces := D.T₀
  res_of_mem_bPlaces := fun τ hτ ↦ by simpa using D.π_eq_of_mem_T₀ τ hτ
  card_fiber_eq := fun m ↦ by
    obtain ⟨s, rfl⟩ := D.surjective_π_ker_χ m
    refine Finset.card_bij (fun τ _ ↦ s⁻¹ * τ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro τ hτ
      have h1 : D.πC τ = D.πC s := (Finset.mem_filter.mp hτ).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [map_mul, map_inv, h1, inv_mul_cancel]⟩
    · intro ω hω
      have h1 : D.πC ω = 1 := (Finset.mem_filter.mp hω).2
      refine ⟨s * ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [map_mul, h1, mul_one]
      rfl

lemma toPlaceFibres_aPlaces (hπc : D.π D.c ≠ 1) :
    (D.toPlaceFibres hπc).aPlaces = Finset.univ.filter (fun τ : D.C ↦ τ ∈ D.Φ) := rfl

lemma toPlaceFibres_card_aPlaces (hπc : D.π D.c ≠ 1) :
    (D.toPlaceFibres hπc).aPlaces.card = D.u := by
  rw [toPlaceFibres_aPlaces]
  refine Finset.card_bij (fun τ hτ ↦ (⟨τ, (Finset.mem_filter.mp hτ).2⟩ : D.Φ))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun τ _ ↦ ⟨τ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.2⟩, rfl⟩)

lemma toPlaceFibres_bPlaces (hπc : D.π D.c ≠ 1) :
    (D.toPlaceFibres hπc).bPlaces = D.T₀ := rfl

end GroupFrobeniusDatum

/-! ## Section 2: Number-field Galois instantiation (`E = K · E₀`, `K ∩ k₀ = ℚ`) -/

section GaloisInstantiation

open IntermediateField TauCeti.NumberField

/-- Complex conjugation of a CM field `E` viewed as a `ℚ`-automorphism `Gal(E/ℚ)`. -/
def cmComplexConjRat (E : Type*) [Field E] [NumberField E] [IsCMField E] : Gal(E/ℚ) :=
  (IsCMField.complexConj E).toRingEquiv.toRatAlgEquiv

@[simp]
lemma cmComplexConjRat_apply {E : Type*} [Field E] [NumberField E] [IsCMField E] (x : E) :
    cmComplexConjRat E x = IsCMField.complexConj E x := rfl

/-- `cmComplexConjRat E` is central in `Gal(E/ℚ)`. -/
theorem cmComplexConjRat_mem_center (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    cmComplexConjRat E ∈ Subgroup.center Gal(E/ℚ) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext x
  let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  change φ (g (IsCMField.complexConj E x)) = φ (IsCMField.complexConj E (g x))
  rw [IsCMField.complexEmbedding_complexConj E φ (g x)]
  exact IsCMField.complexEmbedding_complexConj E (φ.comp g.toRingHom) x

/-- `cmComplexConjRat E` is an involution. -/
theorem cmComplexConjRat_mul_self (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    cmComplexConjRat E * cmComplexConjRat E = 1 := by
  ext x
  exact IsCMField.complexConj_apply_apply E x

/-- Compositum of a totally real or CM field `K` and a CM field `E₀` inside a number field `E`
(with `K ⊔ E₀ = ⊤`) is CM. -/
theorem isCMField_of_sup_eq_top {E : Type*} [Field E] [NumberField E]
    (K E₀ : IntermediateField ℚ E) (hK : IsTotallyReal K ∨ IsCMField K) [IsCMField E₀]
    (hsup : K ⊔ E₀ = ⊤) : IsCMField E := by
  have hK_le : K ≤ maximalRealOrCMIntermediateField E := fun x hx ↦
    mem_maximalRealOrCMIntermediateField.mpr
      ((le_maximalRealOrCMSubfield_iff (F := K.toSubfield)).mpr hK hx)
  have hE₀_le : E₀ ≤ maximalRealOrCMIntermediateField E := fun x hx ↦
    mem_maximalRealOrCMIntermediateField.mpr
      ((le_maximalRealOrCMSubfield_iff (F := E₀.toSubfield)).mpr (.inr inferInstance) hx)
  have htop : maximalRealOrCMSubfield E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ K ⊔ E₀ := hsup ▸ mem_top
    exact mem_maximalRealOrCMIntermediateField.mp ((sup_le hK_le hE₀_le) hx)
  have h_or : IsTotallyReal E ∨ IsCMField E := maximalRealOrCMSubfield_eq_top_iff.mp htop
  refine h_or.resolve_left fun hTR ↦ ?_
  have : IsTotallyComplex E := isTotallyComplex_of_algebra E₀ E
  exact IsTotallyComplex.not_isTotallyReal hTR

/-- When `E = K ⊔ E₀` inside a Galois extension `E / ℚ`, the product of normal restrictions
`Gal(E/ℚ) → Gal(K/ℚ) × Gal(E₀/ℚ)` is injective. -/
theorem injective_restrictNormalHom_prod {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (K E₀ : IntermediateField ℚ E) [Normal ℚ K] [Normal ℚ E₀] (hsup : K ⊔ E₀ = ⊤) :
    Function.Injective fun σ : Gal(E/ℚ) ↦
      (AlgEquiv.restrictNormalHom K σ, AlgEquiv.restrictNormalHom E₀ σ) := by
  intro σ₁ σ₂ h
  obtain ⟨hK, hE₀⟩ := Prod.mk.inj h
  set τ : Gal(E/ℚ) := σ₁⁻¹ * σ₂
  have h1 : AlgEquiv.restrictNormalHom K τ = 1 := by
    rw [map_mul, map_inv, hK, inv_mul_cancel]
  have h2 : AlgEquiv.restrictNormalHom E₀ τ = 1 := by
    rw [map_mul, map_inv, hE₀, inv_mul_cancel]
  have hmemK : τ ∈ K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hval := congrArg (fun f : Gal(K/ℚ) ↦ (f ⟨x, hx⟩ : E)) h1
    change ((AlgEquiv.restrictNormalHom K τ ⟨x, hx⟩ : K) : E) = x at hval
    rw [AlgEquiv.restrictNormalHom_apply] at hval
    exact hval
  have hmemE₀ : τ ∈ E₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hval := congrArg (fun f : Gal(E₀/ℚ) ↦ (f ⟨x, hx⟩ : E)) h2
    change ((AlgEquiv.restrictNormalHom E₀ τ ⟨x, hx⟩ : E₀) : E) = x at hval
    rw [AlgEquiv.restrictNormalHom_apply] at hval
    exact hval
  have hmemTop : τ ∈ (⊤ : IntermediateField ℚ E).fixingSubgroup := by
    rw [← hsup, IntermediateField.fixingSubgroup_sup]
    exact ⟨hmemK, hmemE₀⟩
  have heq1 : τ = 1 := by
    ext x
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmemTop x trivial
  exact inv_mul_eq_one.mp heq1

/-- The fixing subgroup of a normal intermediate field is normal in the Galois group. -/
private lemma fixingSubgroup_normal {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (K : IntermediateField ℚ E) [Normal ℚ K] : K.fixingSubgroup.Normal where
  conj_mem n hn g := by
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
    intro x hx
    have hgx : g⁻¹ x ∈ K := by
      have hcomm := AlgEquiv.restrictNormal_commutes g⁻¹ K ⟨x, hx⟩
      exact hcomm ▸ (g⁻¹.restrictNormal K ⟨x, hx⟩).2
    have h1 := hn (g⁻¹ x) hgx
    change g (n (g⁻¹ x)) = x
    rw [h1]
    exact g.apply_symm_apply x

/-- For Galois `K, k₀ ≤ E` with `K ⊓ k₀ = ⊥`, restriction `Gal(E/k₀) → Gal(K/ℚ)` is surjective. -/
theorem surjective_restrictNormalHom_fixingSubgroup {E : Type*} [Field E] [NumberField E]
    [IsGalois ℚ E] (K k₀ : IntermediateField ℚ E) [Normal ℚ K] [Normal ℚ k₀]
    (hinf : K ⊓ k₀ = ⊥) :
    Function.Surjective ((AlgEquiv.restrictNormalHom K).comp k₀.fixingSubgroup.subtype) := by
  intro τ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) (E := E) τ
  have hsup : K.fixingSubgroup ⊔ k₀.fixingSubgroup = ⊤ := by
    have h1 := (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := E)).map_inf K k₀
    have h2 : (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := E)) (K ⊓ k₀) =
        OrderDual.toDual (⊤ : Subgroup Gal(E/ℚ)) := by
      rw [hinf]
      change OrderDual.toDual (⊥ : IntermediateField ℚ E).fixingSubgroup = _
      congr 1
      ext g
      simp only [IntermediateField.mem_fixingSubgroup_iff, Subgroup.mem_top, iff_true]
      intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      exact g.commutes q
    exact OrderDual.toDual.injective (h1.symm.trans h2)
  have : k₀.fixingSubgroup.Normal := fixingSubgroup_normal k₀
  have hσ_mem : σ ∈ (K.fixingSubgroup ⊔ k₀.fixingSubgroup : Subgroup Gal(E/ℚ)) :=
    hsup ▸ Subgroup.mem_top σ
  have hσ_mul : open scoped Pointwise in
      σ ∈ (K.fixingSubgroup : Set Gal(E/ℚ)) * (k₀.fixingSubgroup : Set Gal(E/ℚ)) := by
    open scoped Pointwise in
    rw [← Subgroup.mul_normal K.fixingSubgroup k₀.fixingSubgroup]
    exact hσ_mem
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hσ_mul
  refine ⟨⟨b, hb⟩, ?_⟩
  have ha1 : AlgEquiv.restrictNormalHom K a = 1 := by
    ext x
    change ((AlgEquiv.restrictNormalHom K a x : K) : E) = (x : E)
    rw [AlgEquiv.restrictNormalHom_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp ha x.1 x.2
  simp [map_mul, ha1]

/-- The unique quadratic character `χ : Gal(k₀/ℚ) →* ℤˣ` of a quadratic extension `k₀ / ℚ`,
sending `1 ↦ 1` and the nontrivial automorphism to `-1`. -/
def quadraticGaloisChar (k₀ : Type*) [Field k₀] [NumberField k₀] [IsGalois ℚ k₀]
    (hdeg : Module.finrank ℚ k₀ = 2) : Gal(k₀/ℚ) →* ℤˣ :=
  open Classical in
  { toFun := fun g ↦ if g = 1 then 1 else -1
    map_one' := by simp
    map_mul' := fun g₁ g₂ ↦ by
      classical
      have hcard : Fintype.card Gal(k₀/ℚ) = 2 := by
        rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
      have hsq : ∀ g : Gal(k₀/ℚ), g * g = 1 := fun g ↦ by
        simpa [hcard, pow_two] using pow_card_eq_one (x := g)
      have hne_eq : ∀ g₁ g₂ : Gal(k₀/ℚ), g₁ ≠ 1 → g₂ ≠ 1 → g₁ = g₂ := by
        intro g₁ g₂ h1 h2
        by_contra h12
        have h3 : ({1, g₁, g₂} : Finset Gal(k₀/ℚ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using h12
          · simp [h1.symm, h2.symm]
        have hle : ({1, g₁, g₂} : Finset Gal(k₀/ℚ)).card ≤ Fintype.card Gal(k₀/ℚ) :=
          Finset.card_le_univ _
        omega
      by_cases h1 : g₁ = 1 <;> by_cases h2 : g₂ = 1
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · have heq : g₁ = g₂ := hne_eq g₁ g₂ h1 h2
        subst heq
        simp [h1, hsq g₁] }

lemma quadraticGaloisChar_apply_eq_one_iff {k₀ : Type*} [Field k₀] [NumberField k₀]
    [IsGalois ℚ k₀] (hdeg : Module.finrank ℚ k₀ = 2) (g : Gal(k₀/ℚ)) :
    quadraticGaloisChar k₀ hdeg g = 1 ↔ g = 1 := by
  classical
  change (if g = 1 then (1 : ℤˣ) else -1) = 1 ↔ g = 1
  split_ifs with h
  · simp [h]
  · simp [h]

lemma ker_quadraticGaloisChar_comp {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (k₀ : IntermediateField ℚ E) [IsGalois ℚ k₀] (hdeg : Module.finrank ℚ k₀ = 2) :
    ((quadraticGaloisChar k₀ hdeg).comp (AlgEquiv.restrictNormalHom k₀)).ker =
      k₀.fixingSubgroup := by
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, quadraticGaloisChar_apply_eq_one_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have hval := congrArg (fun f : Gal(k₀/ℚ) ↦ (f ⟨x, hx⟩ : E)) h
    change ((AlgEquiv.restrictNormalHom k₀ σ ⟨x, hx⟩ : k₀) : E) = x at hval
    rw [AlgEquiv.restrictNormalHom_apply] at hval
    exact hval
  · intro h
    ext x
    change ((AlgEquiv.restrictNormalHom k₀ σ x : k₀) : E) = (x : E)
    rw [AlgEquiv.restrictNormalHom_apply]
    exact h x.1 x.2

/-- **Number-field instantiation of `GroupFrobeniusDatum`**:
for `E = K · E₀` Galois over `ℚ`, with `K / ℚ` Galois totally real or CM, `E₀ / ℚ` abelian CM
containing an imaginary quadratic field `k₀` with `K ∩ k₀ = ℚ`, and `T₀ ⊆ (π|_C)⁻¹(π c)`,
constructs the `GroupFrobeniusDatum` on `Gal(E/ℚ) ↪ Gal(K/ℚ) × Gal(E₀/ℚ)`. -/
def galoisFrobeniusDatum {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (K E₀ k₀ : IntermediateField ℚ E)
    [IsGalois ℚ K] [IsAbelianGalois ℚ E₀] [IsGalois ℚ k₀]
    (hK : IsTotallyReal K ∨ IsCMField K) [IsCMField E₀] [IsCMField k₀]
    (hdeg_k₀ : Module.finrank ℚ k₀ = 2)
    (hsup : K ⊔ E₀ = ⊤) (hinf : K ⊓ k₀ = ⊥)
    (T₀ : Finset ((quadraticGaloisChar k₀ hdeg_k₀).comp
      (AlgEquiv.restrictNormalHom ↥k₀ : Gal(E/ℚ) →* Gal(k₀/ℚ))).ker)
    (hT₀ : ∀ τ ∈ T₀,
      have : IsCMField E := isCMField_of_sup_eq_top K E₀ hK hsup
      AlgEquiv.restrictNormalHom K τ.1 =
        AlgEquiv.restrictNormalHom K (cmComplexConjRat E)) :
    letI : DecidableEq Gal(E/ℚ) := Classical.decEq _
    letI : DecidableEq Gal(K/ℚ) := Classical.decEq _
    letI : DecidableEq Gal(E₀/ℚ) := Classical.decEq _
    letI : CommGroup Gal(E₀/ℚ) :=
      { (inferInstance : Group Gal(E₀/ℚ)) with
        mul_comm := (inferInstance : IsAbelianGalois ℚ E₀).is_comm.comm }
    GroupFrobeniusDatum Gal(E/ℚ) Gal(K/ℚ) Gal(E₀/ℚ) := by
  letI : DecidableEq Gal(E/ℚ) := Classical.decEq _
  letI : DecidableEq Gal(K/ℚ) := Classical.decEq _
  letI : DecidableEq Gal(E₀/ℚ) := Classical.decEq _
  letI : CommGroup Gal(E₀/ℚ) :=
    { (inferInstance : Group Gal(E₀/ℚ)) with
      mul_comm := (inferInstance : IsAbelianGalois ℚ E₀).is_comm.comm }
  haveI : IsCMField E := isCMField_of_sup_eq_top K E₀ hK hsup
  refine
    { π := AlgEquiv.restrictNormalHom K
      ψ := AlgEquiv.restrictNormalHom E₀
      injective_prod := injective_restrictNormalHom_prod K E₀ hsup
      χ := (quadraticGaloisChar k₀ hdeg_k₀).comp (AlgEquiv.restrictNormalHom k₀)
      c := cmComplexConjRat E
      c_mem_center := cmComplexConjRat_mem_center E
      c_mul_c := cmComplexConjRat_mul_self E
      χ_c := by
        have hne : AlgEquiv.restrictNormalHom k₀ (cmComplexConjRat E) ≠ 1 := by
          intro h1
          apply IsCMField.complexConj_ne_one k₀
          ext x
          have hval := congrArg (fun f : Gal(k₀/ℚ) ↦ (f x : E)) h1
          change ((AlgEquiv.restrictNormalHom k₀ (cmComplexConjRat E) x : k₀) : E) = (x : E) at hval
          rw [AlgEquiv.restrictNormalHom_apply, cmComplexConjRat_apply] at hval
          have hcompat : IsCMField.complexConj E (x : E) = (IsCMField.complexConj k₀ x : E) :=
            IsCMField.complexConj_algebraMap k₀ E x
          exact hcompat.symm.trans hval
        classical
        change (if AlgEquiv.restrictNormalHom k₀ (cmComplexConjRat E) = 1 then (1 : ℤˣ)
          else -1) = -1
        simp [hne]
      surjective_π_ker_χ := by
        intro τ
        obtain ⟨⟨σ, hσ⟩, rfl⟩ := surjective_restrictNormalHom_fixingSubgroup K k₀ hinf τ
        refine ⟨⟨σ, ?_⟩, rfl⟩
        rwa [ker_quadraticGaloisChar_comp k₀ hdeg_k₀]
      T₀ := T₀
      π_eq_of_mem_T₀ := hT₀ }

end GaloisInstantiation

/-! ## Section 3: Unramified Euler-factor prime-power identity -/

section EulerFactor

/-- **Unramified Euler-factor prime-power identity (generic character value `χ_p`)**:
for `K / ℚ` finite Galois of degree `N = [K : ℚ]`, a rational prime `p` unramified in `K` at a
prime `P₀ ∣ p` with arithmetic Frobenius `g_p ∈ Gal(K / ℚ)`, and any `j ≥ 1`,
`∑_{N(I) = p^j} Λ_K(I) (1 - χ_p^j) = N · log p · 1_{g_p^j = 1} · (1 - χ_p^j)`. -/
theorem sum_idealVonMangoldt_prime_pow_galois (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (P₀ : Ideal (𝓞 K)) [P₀.IsPrime] [P₀.LiesOver (Ideal.span {(p : ℤ)})]
    [Algebra.IsUnramifiedAt (𝓞 ℚ) P₀]
    {g_p : Gal(K/ℚ)} (hg : IsArithFrobAt (𝓞 ℚ) g_p P₀) (χ_p : ℝ) :
    letI : Decidable (g_p ^ j = 1) := Classical.propDecidable _
    (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = p ^ j),
        New.Tower.idealVonMangoldt K I * (1 - χ_p ^ j)) =
      if g_p ^ j = 1 then
        (Module.finrank ℚ K : ℝ) * Real.log p * (1 - χ_p ^ j)
      else 0 := by
  classical
  let _ : Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :=
    (New.Tower.finite_primesOver_span_prime K hp).fintype
  rw [New.Tower.sum_idealVonMangoldt_mul_prime_pow K (fun _ ↦ 1 - χ_p ^ j) hp hj]
  have hord : P₀.inertiaDeg ℤ = orderOf g_p :=
    Ideal.inertiaDeg_eq_orderOf P₀ ((Ideal.isArithFrobAt_ringOfIntegers_rat_iff g_p P₀).mp hg)
  have hsame : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P.1.inertiaDeg ℤ = P₀.inertiaDeg ℤ := by
    intro P
    have : P.1.IsPrime := P.2.1
    have : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
    exact Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) P.1 P₀ Gal(K/ℚ)
  have hdvd_iff : P₀.inertiaDeg ℤ ∣ j ↔ g_p ^ j = 1 := by
    rw [hord, orderOf_dvd_iff_pow_eq_one]
  by_cases hgj : g_p ^ j = 1
  · have hdvd₀ : P₀.inertiaDeg ℤ ∣ j := hdvd_iff.mpr hgj
    rw [ite_eq_left hgj]
    have hconst : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        (if P.1.inertiaDeg ℤ ∣ j then
          (P.1.inertiaDeg ℤ : ℝ) * Real.log p * (1 - χ_p ^ j)
        else 0) = (P₀.inertiaDeg ℤ : ℝ) * Real.log p * (1 - χ_p ^ j) := by
      intro P
      rw [hsame P, ite_eq_left hdvd₀]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hncard :=
      Ideal.ncard_primesOver_mul_inertiaDeg_eq_finrank_of_isUnramifiedAt (K := K) (p := p) P₀
    have hcard : Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) * P₀.inertiaDeg ℤ =
        Module.finrank ℚ K := by
      rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hncard
    have hcard_r : (Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : ℝ) *
        (P₀.inertiaDeg ℤ : ℝ) = (Module.finrank ℚ K : ℝ) := by
      exact_mod_cast hcard
    calc (Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : ℝ) *
          ((P₀.inertiaDeg ℤ : ℝ) * Real.log p * (1 - χ_p ^ j))
        = ((Fintype.card ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : ℝ) *
            (P₀.inertiaDeg ℤ : ℝ)) * Real.log p * (1 - χ_p ^ j) := by ring
      _ = (Module.finrank ℚ K : ℝ) * Real.log p * (1 - χ_p ^ j) := by rw [hcard_r]
  · have hndvd₀ : ¬ P₀.inertiaDeg ℤ ∣ j := by rwa [hdvd_iff]
    rw [ite_eq_right hgj]
    refine Finset.sum_eq_zero fun P _ ↦ ?_
    rw [hsame P, ite_eq_right hndvd₀]

/-- Bridge from the Euler-factor prime-power identity to `New.Tower.hitWeight ℚ K δ (p ^ j)`:
for any `δ : 𝓞 ℚ`, Galois `K / ℚ`, and unramified prime `p` with arithmetic Frobenius `g_p`,
`[K : ℚ] * hitWeight ℚ K δ (p ^ j) = N · log p · 1_{g_p^j = 1} · (1 - quadChar δ (p) ^ j)`. -/
theorem finrank_mul_hitWeight_prime_pow_galois (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (δ : 𝓞 ℚ) {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (P₀ : Ideal (𝓞 K)) [P₀.IsPrime] [P₀.LiesOver (Ideal.span {(p : ℤ)})]
    [Algebra.IsUnramifiedAt (𝓞 ℚ) P₀]
    {g_p : Gal(K/ℚ)} (hg : IsArithFrobAt (𝓞 ℚ) g_p P₀) :
    letI : Decidable (g_p ^ j = 1) := Classical.propDecidable _
    (Module.finrank ℚ K : ℝ) * New.Tower.hitWeight ℚ K δ (p ^ j) =
      if g_p ^ j = 1 then
        (Module.finrank ℚ K : ℝ) * Real.log p *
          (1 - (New.Tower.quadChar δ (Ideal.span {(p : 𝓞 ℚ)}) : ℝ) ^ j)
      else 0 := by
  have hN_ne : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  rw [New.Tower.hitWeight, mul_inv_cancel_left₀ hN_ne]
  have hrel_eq : ∀ I : Ideal (𝓞 K), Ideal.absNorm I = p ^ j →
      Ideal.relNorm (𝓞 ℚ) I = Ideal.span {(p : 𝓞 ℚ)} ^ j := by
    intro I hnorm
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (Ideal.relNorm (𝓞 ℚ) I),
      Ideal.absNorm_relNorm, hnorm, Nat.cast_pow, Ideal.span_singleton_pow]
  have hquad_pow : ∀ (I : Ideal (𝓞 ℚ)) (k : ℕ),
      New.Tower.quadChar δ (I ^ k) = (New.Tower.quadChar δ I) ^ k := by
    intro I k
    induction k with
    | zero => simp [New.Tower.quadChar_top]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      classical
      by_cases hI : I = ⊥
      · simp [hI, New.Tower.quadChar_bot]
      · have hIk : I ^ k ≠ ⊥ := pow_ne_zero k hI
        have hIks : I ^ k * I ≠ ⊥ := mul_ne_zero hIk hI
        simp only [New.Tower.quadChar, hI, hIk, hIks, ↓reduceIte,
          UniqueFactorizationMonoid.normalizedFactors_mul hIk hI,
          Multiset.map_add, Multiset.prod_add]
  have hcongr : (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = p ^ j),
        New.Tower.idealVonMangoldt K I *
          (1 - (New.Tower.quadChar δ (Ideal.relNorm (𝓞 ℚ) I) : ℝ))) =
      (∑ᶠ (I : Ideal (𝓞 K)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = p ^ j),
        New.Tower.idealVonMangoldt K I *
          (1 - (New.Tower.quadChar δ (Ideal.span {(p : 𝓞 ℚ)}) : ℝ) ^ j)) := by
    refine finsum_congr fun I ↦ ?_
    refine finsum_congr fun hI ↦ ?_
    rw [hrel_eq I hI.2, hquad_pow, Int.cast_pow]
  rw [hcongr]
  exact sum_idealVonMangoldt_prime_pow_galois K hp hj P₀ hg _

end EulerFactor

/-! ## Section 4: Exact Two-Cutoff Remainder Identity -/

section TwoCutoff

variable {J G H : Type*} [Group J] [Fintype J] [DecidableEq J]
  [Group G] [Fintype G] [DecidableEq G] [CommGroup H] [Fintype H] [DecidableEq H]

/-- Archimedean log-weight sum on `C` for weights `a / x` on `T₀` and `a / x₁` on `C \ T₀`. -/
lemma GroupFrobeniusDatum.sum_log_weight (D : GroupFrobeniusDatum J G H)
    {a x x₁ : ℝ} (ha : 0 < a) (hx : 0 < x) (hx₁ : 0 < x₁) :
    ∑ τ : D.C, Real.log (D.weight (a / x) (a / x₁) τ) =
      (D.f : ℝ) * (Real.log a - Real.log x₁) - (D.v : ℝ) * (Real.log x - Real.log x₁) := by
  have hterm : ∀ τ : D.C,
      Real.log (D.weight (a / x) (a / x₁) τ) =
        (Real.log a - Real.log x₁) - if τ ∈ D.T₀ then Real.log x - Real.log x₁ else 0 := by
    intro τ
    unfold GroupFrobeniusDatum.weight
    split_ifs
    · rw [Real.log_div ha.ne' hx.ne']
      ring
    · rw [Real.log_div ha.ne' hx₁.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  change (D.f : ℝ) * Real.log a - (D.f : ℝ) * Real.log x₁ - (D.v : ℝ) * (Real.log x - Real.log x₁) = _
  ring

/-- Main prime sum per `a`-place:
`s_main = a * (log a - f⁻¹ ∑_{τ ∈ C} log κ(τ) + c_Q)`. -/
def GroupFrobeniusDatum.mainPrimeSum (D : GroupFrobeniusDatum J G H)
    (c_Q a x x₁ : ℝ) : ℝ :=
  a * (Real.log a - (∑ τ : D.C, Real.log (D.weight (a / x) (a / x₁) τ)) / (D.f : ℝ) + c_Q)

/-- **Algebraic two-cutoff remainder identity**:
works for BOTH totally real and CM Galois fields `K` (no `π c ≠ 1` assumption required).
All logarithmic main terms and constants `c_K, c_Q` cancel identically using `f = N * u`, leaving
`R^χ = (a * v / N) * (R_K(x) - R_K(x₁)) + a * u * R_Q(x₁)`. -/
theorem GroupFrobeniusDatum.twoCutoff_remainder_identity (D : GroupFrobeniusDatum J G H)
    (R_K R_Q : ℝ → ℝ) (c_K c_Q : ℝ) {a x x₁ : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hx₁ : 0 < x₁) :
    ((D.u : ℝ) * (a * (R_Q x₁ + Real.log x₁ + c_Q)) +
        ((D.v : ℝ) / (D.N : ℝ)) *
          (a * (R_K x + Real.log x + c_K) - a * (R_K x₁ + Real.log x₁ + c_K))) -
      (D.u : ℝ) * D.mainPrimeSum c_Q a x x₁ =
      (a * (D.v : ℝ) / (D.N : ℝ)) * (R_K x - R_K x₁) + a * (D.u : ℝ) * R_Q x₁ := by
  have hu : (D.u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := D.Φ)).ne'
  have hN : (D.N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos (α := G)).ne'
  have hf : (D.f : ℝ) = (D.N : ℝ) * (D.u : ℝ) := by
    exact_mod_cast D.card_C_eq_card_G_mul_card_phi
  unfold GroupFrobeniusDatum.mainPrimeSum
  rw [D.sum_log_weight ha hx hx₁, hf]
  field_simp [hu, hN]
  ring

/-- **Two-cutoff remainder identity specialized to `New.Tower.Rhit ℚ K δ` and `New.Tower.Roff ℚ δ`**
(compatible with `New.Reduction.PrimeSums` and `New.Reduction.KeyIdentity`):
for `N = |G| = [K : ℚ]` and truncation `M ≥ max ⌊x⌋₊ ⌊x₁⌋₊`,
`(∑_{1 ≤ n ≤ M} (u · w_cross(n) · (a/n - a/x₁)_+ + v · w_hit(n) · ((a/n - a/x)_+ - (a/n - a/x₁)_+)))
  - u · s_main = (a * v / N) * (Rhit ℚ K δ x - Rhit ℚ K δ x₁) + a * u * Roff ℚ δ x₁`. -/
theorem GroupFrobeniusDatum.twoCutoff_remainder_identity_Rhit_Roff
    (D : GroupFrobeniusDatum J G H)
    (K : Type) [Field K] [NumberField K] (δ : 𝓞 ℚ)
    {a x x₁ : ℝ} (ha : 0 < a) (hx : 0 < x) (hx₁ : 0 < x₁)
    {M : ℕ} (hMx : ⌊x⌋₊ ≤ M) (hMx₁ : ⌊x₁⌋₊ ≤ M)
    (hdeg : D.N = Module.finrank ℚ K) :
    (∑ n ∈ Finset.Icc 1 M,
        ((D.u : ℝ) * (New.Tower.crossWeight ℚ δ n * max (a / (n : ℝ) - a / x₁) 0) +
          (D.v : ℝ) *
            (New.Tower.hitWeight ℚ K δ n * max (a / (n : ℝ) - a / x) 0 -
              New.Tower.hitWeight ℚ K δ n * max (a / (n : ℝ) - a / x₁) 0))) -
      (D.u : ℝ) * D.mainPrimeSum (New.Tower.crossConst ℚ δ) a x x₁ =
      (a * (D.v : ℝ) / (Module.finrank ℚ K : ℝ)) *
          (New.Tower.Rhit ℚ K δ x - New.Tower.Rhit ℚ K δ x₁) +
        a * (D.u : ℝ) * New.Tower.Roff ℚ δ x₁ := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    New.Tower.sum_crossWeight_mul_posPart ℚ δ ha.le hx₁ hMx₁,
    New.Tower.sum_hitWeight_mul_posPart ℚ K δ ha.le hx hMx,
    New.Tower.sum_hitWeight_mul_posPart ℚ K δ ha.le hx₁ hMx₁]
  have hid := D.twoCutoff_remainder_identity (New.Tower.Rhit ℚ K δ) (New.Tower.Roff ℚ δ)
    (New.Tower.hitConst ℚ K δ) (New.Tower.crossConst ℚ δ) ha hx hx₁
  rw [hdeg] at hid
  rw [← hid]
  ring

end TwoCutoff

end New.General

end
