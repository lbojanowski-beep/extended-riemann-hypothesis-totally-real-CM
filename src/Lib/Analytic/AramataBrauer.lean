module

public import Lib.Analytic.AramataBrauer.EulerIdentity
public import Lib.Analytic.AramataBrauer.Positivity
public import Lib.LFunctions.Dedekind
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Lib.LFunctions.Basic
public import Statements

@[expose] public section

noncomputable section

/-!
# Aramata–Brauer Theorem (1947) and Galois Descent for Dedekind Zeta Zeros

For any finite Galois extension `L / K` of number fields:

* `Lib.AramataBrauer.dedekindZetaQuotient`: canonical entire extension of `ζ_L(s) / ζ_K(s)`
  to all of `ℂ` (defined via `toMeromorphicNFOn`).
* `Lib.AramataBrauer.aramataBrauer_entire`: **Aramata–Brauer theorem (1947)** — there exists
  an entire function `g : ℂ → ℂ` (`Differentiable ℂ g`) satisfying
  `dedekindZetaC L s = dedekindZetaC K s * g s` for all `s ≠ 1` and
  `NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * g s` for all `Re s > 1`.
* `Lib.AramataBrauer.dedekindZetaZerosOnLine_of_isGalois` and
  `Lib.AramataBrauer.dedekindZetaNonvanishingRightOfHalf_of_isGalois`: Galois descent of
  Dedekind-zeta RH and half-plane nonvanishing (`Re s > 1/2`) from `L` to `K`.
* `Lib.AramataBrauer.dedekindZetaZerosOnLine_of_isGalois_base`: descent from any finite
  Galois extension `L / F` (e.g. `F = ℚ`) to any intermediate number field `K`.

## References
* H. Aramata, *Über die Teilbarkeit der Dedekindschen Zetafunktionen*, Proc. Imp. Acad. Tokyo 9
  (1933), 31–34.
* R. Brauer, *On the Zeta-Functions of Algebraic Number Fields*, Amer. J. Math. 69 (1947),
  243–250.
-/

open Complex NumberField Filter Set TauCeti.LFunctions
open scoped Topology

namespace Lib.AramataBrauer

section MainTheorem

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The canonical holomorphic continuation of `ζ_L(s) / ζ_K(s)` to all of `ℂ`, constructed as
the meromorphic normal form of `dedekindZetaC L / dedekindZetaC K` on `Set.univ`. -/
def dedekindZetaQuotient : ℂ → ℂ :=
  toMeromorphicNFOn (fun s ↦ TauCeti.LFunctions.dedekindZetaC L s /
    TauCeti.LFunctions.dedekindZetaC K s) Set.univ

variable [IsGalois K L]

omit [Algebra K L] [IsGalois K L] in
private lemma meromorphicOn_dedekindZetaC_div :
    MeromorphicOn (fun s ↦ TauCeti.LFunctions.dedekindZetaC L s /
      TauCeti.LFunctions.dedekindZetaC K s) Set.univ :=
  fun s _ ↦ (TauCeti.LFunctions.meromorphic_dedekindZetaC L s).div
    (TauCeti.LFunctions.meromorphic_dedekindZetaC K s)

private lemma meromorphicOrderAt_dedekindZetaC_div_nonneg (s : ℂ) :
    (0 : WithTop ℤ) ≤ meromorphicOrderAt (fun z ↦ TauCeti.LFunctions.dedekindZetaC L z /
      TauCeti.LFunctions.dedekindZetaC K z) s := by
  change (0 : WithTop ℤ) ≤ meromorphicOrderAt
    (TauCeti.LFunctions.dedekindZetaC L / TauCeti.LFunctions.dedekindZetaC K) s
  rw [meromorphicOrderAt_div (TauCeti.LFunctions.meromorphic_dedekindZetaC L s)
      (TauCeti.LFunctions.meromorphic_dedekindZetaC K s),
    ← coe_ordZeta L s, ← coe_ordZeta K s, sub_eq_add_neg]
  change (0 : WithTop ℤ) ≤ ((ordZeta L s + -ordZeta K s : ℤ) : WithTop ℤ)
  exact WithTop.coe_le_coe.mpr (by linarith [ordZeta_le_of_isGalois K L s])

/-- **Aramata–Brauer (1947), analyticity:** for any finite Galois extension `L / K` of number
fields, `dedekindZetaQuotient K L` is analytic at every point of `ℂ`. -/
theorem analyticOnNhd_dedekindZetaQuotient :
    AnalyticOnNhd ℂ (dedekindZetaQuotient K L) Set.univ := by
  intro s hs
  unfold dedekindZetaQuotient
  rw [← (meromorphicNFOn_toMeromorphicNFOn _ Set.univ hs).meromorphicOrderAt_nonneg_iff_analyticAt,
    meromorphicOrderAt_toMeromorphicNFOn (meromorphicOn_dedekindZetaC_div K L) hs]
  exact meromorphicOrderAt_dedekindZetaC_div_nonneg K L s

/-- **Aramata–Brauer (1947), entireness:** `dedekindZetaQuotient K L` is entire on `ℂ`. -/
theorem differentiable_dedekindZetaQuotient :
    Differentiable ℂ (dedekindZetaQuotient K L) :=
  fun s ↦ (analyticOnNhd_dedekindZetaQuotient K L s (Set.mem_univ s)).differentiableAt

/-- **Product identity on `ℂ \ {1}`:** `dedekindZetaC L s = dedekindZetaC K s * dedekindZetaQuotient K L s`
for every `s ≠ 1`. -/
theorem dedekindZetaC_eq_mul_dedekindZetaQuotient {s : ℂ} (hs : s ≠ 1) :
    TauCeti.LFunctions.dedekindZetaC L s =
      TauCeti.LFunctions.dedekindZetaC K s * dedekindZetaQuotient K L s := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hz : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hL_an : AnalyticOnNhd ℂ (TauCeti.LFunctions.dedekindZetaC L) ({1}ᶜ : Set ℂ) :=
    (New.Tower.dedekindZeta_hasContinuation L).1.analyticOnNhd hopen
  have hR_an : AnalyticOnNhd ℂ
      (fun z ↦ TauCeti.LFunctions.dedekindZetaC K z * dedekindZetaQuotient K L z)
      ({1}ᶜ : Set ℂ) :=
    ((New.Tower.dedekindZeta_hasContinuation K).1.analyticOnNhd hopen).mul
      ((analyticOnNhd_dedekindZetaQuotient K L).mono (Set.subset_univ _))
  have hne : ∀ᶠ z in 𝓝[≠] (2 : ℂ), TauCeti.LFunctions.dedekindZetaC K z ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (TauCeti.LFunctions.meromorphic_dedekindZetaC K 2)).mp
      (TauCeti.LFunctions.meromorphicOrderAt_dedekindZetaC_ne_top K 2)
  have hnf : dedekindZetaQuotient K L =ᶠ[𝓝[≠] (2 : ℂ)]
      (fun z ↦ TauCeti.LFunctions.dedekindZetaC L z / TauCeti.LFunctions.dedekindZetaC K z) :=
    (meromorphicOn_dedekindZetaC_div K L).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ (2 : ℂ))
  have hgerm_ne : TauCeti.LFunctions.dedekindZetaC L =ᶠ[𝓝[≠] (2 : ℂ)]
      (fun z ↦ TauCeti.LFunctions.dedekindZetaC K z * dedekindZetaQuotient K L z) := by
    filter_upwards [hne, hnf] with z hzK hzQ
    rw [hzQ, mul_div_cancel₀ _ hzK]
  have hgerm : TauCeti.LFunctions.dedekindZetaC L =ᶠ[𝓝 (2 : ℂ)]
      (fun z ↦ TauCeti.LFunctions.dedekindZetaC K z * dedekindZetaQuotient K L z) :=
    ((hL_an 2 hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hR_an 2 hz).continuousAt).mp hgerm_ne
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hR_an hconn hz hgerm
    (mem_compl_singleton_iff.mpr hs)

/-- **Product identity on `Re s > 1`** in terms of Mathlib's `NumberField.dedekindZeta`. -/
theorem dedekindZeta_eq_mul_dedekindZetaQuotient {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      NumberField.dedekindZeta K s * dedekindZetaQuotient K L s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [← (New.Tower.dedekindZeta_hasContinuation L).2 s hs,
    ← (New.Tower.dedekindZeta_hasContinuation K).2 s hs]
  exact dedekindZetaC_eq_mul_dedekindZetaQuotient K L hs1

/-- On `{s ≠ 1 | ζ_K(s) ≠ 0}`, `dedekindZetaQuotient K L s = ζ_L(s) / ζ_K(s)`. -/
theorem dedekindZetaQuotient_eq_div {s : ℂ} (hs : s ≠ 1)
    (hK : TauCeti.LFunctions.dedekindZetaC K s ≠ 0) :
    dedekindZetaQuotient K L s =
      TauCeti.LFunctions.dedekindZetaC L s / TauCeti.LFunctions.dedekindZetaC K s := by
  rw [dedekindZetaC_eq_mul_dedekindZetaQuotient K L hs, mul_div_cancel_left₀ _ hK]

/-- **Aramata–Brauer Theorem (1947):** for any finite Galois extension `L / K` of number fields,
`ζ_L(s) / ζ_K(s)` extends to an entire function `g : ℂ → ℂ` on all of `ℂ`. -/
theorem aramataBrauer_entire :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, s ≠ 1 →
        TauCeti.LFunctions.dedekindZetaC L s = TauCeti.LFunctions.dedekindZetaC K s * g s) ∧
      (∀ s : ℂ, 1 < s.re →
        NumberField.dedekindZeta L s = NumberField.dedekindZeta K s * g s) :=
  ⟨dedekindZetaQuotient K L, differentiable_dedekindZetaQuotient K L,
    fun _ hs ↦ dedekindZetaC_eq_mul_dedekindZetaQuotient K L hs,
    fun _ hs ↦ dedekindZeta_eq_mul_dedekindZetaQuotient K L hs⟩

/-! ### Galois descent of zeros, nonvanishing, and RH -/

/-- Every zero of `dedekindZetaC K` away from `s = 1` is also a zero of `dedekindZetaC L`. -/
theorem dedekindZetaC_eq_zero_of_eq_zero {s : ℂ} (hs : s ≠ 1)
    (hK : TauCeti.LFunctions.dedekindZetaC K s = 0) :
    TauCeti.LFunctions.dedekindZetaC L s = 0 := by
  rw [dedekindZetaC_eq_mul_dedekindZetaQuotient K L hs, hK, zero_mul]

/-- Nonvanishing of `dedekindZetaC L` at `s ≠ 1` descends to `dedekindZetaC K`. -/
theorem dedekindZetaC_ne_zero_of_ne_zero {s : ℂ} (hs : s ≠ 1)
    (hL : TauCeti.LFunctions.dedekindZetaC L s ≠ 0) :
    TauCeti.LFunctions.dedekindZetaC K s ≠ 0 :=
  fun hK ↦ hL (dedekindZetaC_eq_zero_of_eq_zero K L hs hK)

/-- **Half-plane nonvanishing descent:** if `ζ_L` has no zeros in
`Re s > 1/2` (`s ≠ 1`), then neither does `ζ_K`. -/
theorem dedekindZetaNonvanishingRightOfHalf_of_isGalois
    (hL : DedekindZetaNonvanishingRightOfHalf L) :
    DedekindZetaNonvanishingRightOfHalf K := by
  rcases hL with ⟨fL, hfL, heqL, hneL⟩
  have hfg := New.Tower.dedekindZeta_continuation_eq_dedekindZetaC L hfL heqL
  have hcontK := New.Tower.dedekindZeta_hasContinuation K
  refine ⟨TauCeti.LFunctions.dedekindZetaC K, hcontK.1, hcontK.2, fun s hre hs1 ↦ ?_⟩
  apply dedekindZetaC_ne_zero_of_ne_zero K L hs1
  rw [← hfg (mem_compl_singleton_iff.mpr hs1)]
  exact hneL s hre hs1

/-- **RH descent:** for any finite Galois extension `L / K` of number
fields, `DedekindZetaZerosOnLine L` implies `DedekindZetaZerosOnLine K`. -/
theorem dedekindZetaZerosOnLine_of_isGalois
    (hL : DedekindZetaZerosOnLine L) :
    DedekindZetaZerosOnLine K := by
  rcases hL with ⟨fL, hfL, heqL, hlineL⟩
  have hfg := New.Tower.dedekindZeta_continuation_eq_dedekindZetaC L hfL heqL
  have hcontK := New.Tower.dedekindZeta_hasContinuation K
  refine ⟨TauCeti.LFunctions.dedekindZetaC K, hcontK.1, hcontK.2, fun s h0 hs1 hK0 ↦ ?_⟩
  have hL0 : fL s = 0 := by
    rw [hfg (mem_compl_singleton_iff.mpr hs1)]
    exact dedekindZetaC_eq_zero_of_eq_zero K L hs1 hK0
  exact hlineL s h0 hs1 hL0

end MainTheorem

section TowerDescent

/-- **Tower Galois descent:** if `L / F` is a finite Galois extension of number fields and
`K` is any intermediate number field (`F ⊆ K ⊆ L`), then `DedekindZetaZerosOnLine L` implies
`DedekindZetaZerosOnLine K`. -/
theorem dedekindZetaZerosOnLine_of_isGalois_base (F K L : Type)
    [Field F] [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L] [IsGalois F L]
    (hL : DedekindZetaZerosOnLine L) :
    DedekindZetaZerosOnLine K := by
  have : IsGalois K L := IsGalois.tower_top_of_isGalois F K L
  exact dedekindZetaZerosOnLine_of_isGalois K L hL

/-- **Tower half-plane nonvanishing descent:** if `L / F` is a finite Galois extension of number
fields and `K` is any intermediate number field (`F ⊆ K ⊆ L`), then
`DedekindZetaNonvanishingRightOfHalf L` implies `DedekindZetaNonvanishingRightOfHalf K`. -/
theorem dedekindZetaNonvanishingRightOfHalf_of_isGalois_base (F K L : Type)
    [Field F] [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L] [IsGalois F L]
    (hL : DedekindZetaNonvanishingRightOfHalf L) :
    DedekindZetaNonvanishingRightOfHalf K := by
  have : IsGalois K L := IsGalois.tower_top_of_isGalois F K L
  exact dedekindZetaNonvanishingRightOfHalf_of_isGalois K L hL

end TowerDescent

end Lib.AramataBrauer
