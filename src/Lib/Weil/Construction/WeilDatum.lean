module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Lib.Weil.Construction.WeilData
public import Lib.Weil.Construction.FiniteMultiplier
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Explicit Weil data, CM-type conjugation, and the half-transfer cocycle

This file packages explicit Weil data, CM-type conjugation, and the half-transfer cocycle.

In the baseline over `ℚ`, `New.CMType E`, `New.SplittingChar E`, and `New.WeilData E` are typeclasses, and
`New.WeilData.traceOne` is hardcoded to `(1 - j⁻¹) / 2`. On a CM field `E` of degree `2g` with
`g > 1`, Galois conjugation moves the CM type `Φ ↦ σΦ` and produces multiple conjugate Weil data
`W_Φ, W_{σ̄}, W_{σ̄'}` on the same field `E` simultaneously, whose `j_{σ̄}` need not make
`(1 - j_{σ̄}⁻¹) / 2` integral.

To avoid typeclass coherence diamonds while keeping existing consumers working unchanged, we:
1. Package an explicit CM type `New.Tower.CMTypeDatum E` together with the `Aut(ℂ)` action `mapAut`,
   complementary CM-type involution `compl` (also `star`), and the centrality law
   `conjAut_comp_embedding` showing that `c ∘ σ ∘ c` acts identically to `σ` on embeddings and
   CM types of every CM field.
2. Define explicit `New.Tower.SplittingCharDatum E T` and `New.Tower.WeilDatum E T` with an independent
   decoupled `traceOne : E` (`isIntegral_traceOne`, `traceOne_add_star`), plus round-trip bridges
   to `New.WeilData E` and a wrapper class `New.Tower.HasWeilDatum`.
3. Define unitary rescaling `WeilDatum.mulUnitary` (scaling `α ↦ u * α` for `u ∈ unitary (𝔸f E)`),
   preserving `j`, `traceOne`, `selfDualAddChar`, and `semichar`.
4. Formalize Tate's half-transfer 1-cocycle (`New.Tower.HalfTransferCocycle`) and prove the
   identities `f_Φ(cσc) = f_{Φ̄}(σ) = star (f_Φ(σ))` and the orbit-paired conjugate construction
   `WeilDatum.conjugate`, showing that `W_{σ̄'}` and `W_{σ̄}` share the exact same CM type
   `T.mapAut σ`, the same `j`, `traceOne`, `selfDualAddChar`, and `semichar`, and differ in `α`
   only by the finite unitary scalar `u = star f₀ * f₀⁻¹`.

## Main definitions and results

* `New.Tower.CMTypeDatum`: explicit choice of complex embedding `Φ w` at each infinite place `w`.
* `New.Tower.conjAut`: the conjugation involution `σ ↦ c ∘ σ ∘ c` on `ℂ ≃+* ℂ`.
* `New.Tower.CMTypeDatum.conjAut_comp_embedding`, `New.Tower.CMTypeDatum.mapAut_conjAut`:
  centrality of complex conjugation on CM fields.
* `New.Tower.SplittingCharDatum`, `New.Tower.WeilDatum`, `New.Tower.HasWeilDatum`: explicit Weil data
  with decoupled `traceOne` and round-trip bridges `WeilDatum.ofWeilData` / `WeilDatum.toWeilData`.
* `New.Tower.WeilDatum.mulUnitary`: unitary rescaling of `α` preserving `j`, `traceOne`,
  `selfDualAddChar`, and `semichar`.
* `New.Tower.HalfTransferCocycle`, `New.Tower.HalfTransferCocycle.apply_conjAut_eq_compl`,
  `New.Tower.HalfTransferCocycle.apply_conjAut_eq_star`: Tate's half-transfer `cσc` identity
  (Tate's half-transfer conjugation identity).
* `New.Tower.WeilDatum.conjugate`, `New.Tower.WeilDatum.conjugate_conjAut_eq_mulUnitary`:
  orbit-paired conjugate Weil data and unitary coincidence of `W_{σ̄'}` with `W_{σ̄}`
  (unitary coincidence of orbit-paired conjugates).

## Relation to the literature

Extends `Lib.Weil.Construction.WeilData` and `Lib.Weil.Construction.FiniteMultiplier` to explicit
multi-datum CM conjugation. Sources: J. S. Milne, *Complex Multiplication*, §§1, 4 (Props. 4.6,
4.8).
-/

@[expose] public section

noncomputable section

open NumberField Complex Valued MulEquiv

namespace New.Tower

/-! ## Centrality of complex conjugation on CM fields -/

section ConjAut

/-- The conjugation involution `σ ↦ c ∘ σ ∘ c` on `Aut(ℂ) = (ℂ ≃+* ℂ)`, where `c = starRingAut`
is complex conjugation on `ℂ`. -/
def conjAut (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ :=
  (starRingAut (R := ℂ)).trans (σ.trans (starRingAut (R := ℂ)))

@[simp]
lemma conjAut_apply (σ : ℂ ≃+* ℂ) (z : ℂ) : conjAut σ z = star (σ (star z)) := rfl

@[simp]
lemma conjAut_one : conjAut (RingEquiv.refl ℂ) = RingEquiv.refl ℂ := by
  ext z
  simp

@[simp]
lemma conjAut_conjAut (σ : ℂ ≃+* ℂ) : conjAut (conjAut σ) = σ := by
  ext z
  simp

lemma conjAut_involutive : Function.Involutive conjAut := conjAut_conjAut

@[simp]
lemma conjAut_starRingAut : conjAut (starRingAut (R := ℂ)) = starRingAut (R := ℂ) := by
  ext z
  simp

lemma conjAut_trans (σ τ : ℂ ≃+* ℂ) : conjAut (σ.trans τ) = (conjAut σ).trans (conjAut τ) := by
  ext z
  simp

lemma conjAut_symm (σ : ℂ ≃+* ℂ) : (conjAut σ).symm = conjAut σ.symm := by
  ext z
  simp only [conjAut, RingEquiv.symm_trans_apply, RingEquiv.trans_apply]
  have hsymm : (starRingAut (R := ℂ)).symm = starRingAut (R := ℂ) := by
    ext w
    simp [RingEquiv.symm_apply_eq]
  rw [hsymm]

/-- On a CM field `E`, every ring endomorphism `σ : ℂ →+* ℂ` commutes with complex conjugation on
every complex embedding `φ : E →+* ℂ`: `conj (σ (φ x)) = σ (conj (φ x))`. -/
lemma star_comp_embedding_of_isCMField {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (σ : ℂ →+* ℂ) (φ : E →+* ℂ) (x : E) :
    star (σ (φ x)) = σ (star (φ x)) := by
  have h1 := NumberField.IsCMField.complexEmbedding_complexConj E (σ.comp φ) x
  have h2 := NumberField.IsCMField.complexEmbedding_complexConj E φ x
  simpa only [RingHom.comp_apply, Complex.star_def, h2] using h1.symm

/-- On a CM field `E`, `conjAut σ = c ∘ σ ∘ c` agrees with `σ` on the image of every complex
embedding `φ : E →+* ℂ`. -/
lemma conjAut_comp_embedding {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (σ : ℂ ≃+* ℂ) (φ : E →+* ℂ) :
    (conjAut σ : ℂ →+* ℂ).comp φ = (σ : ℂ →+* ℂ).comp φ := by
  ext x
  have h := star_comp_embedding_of_isCMField (σ : ℂ →+* ℂ) φ x
  change star ((σ : ℂ →+* ℂ) (star (φ x))) = (σ : ℂ →+* ℂ) (φ x)
  rw [← h, star_star]

/-- Pointwise form of `conjAut_comp_embedding`: `(c ∘ σ ∘ c)(φ x) = σ(φ x)` on a CM field `E`. -/
@[simp]
lemma conjAut_apply_embedding {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (σ : ℂ ≃+* ℂ) (φ : E →+* ℂ) (x : E) :
    conjAut σ (φ x) = σ (φ x) :=
  RingHom.congr_fun (conjAut_comp_embedding σ φ) x

/-- Every ring endomorphism `σ : ℂ →+* ℂ` commutes with `ComplexEmbedding.conjugate` on complex
embeddings of a CM field `E`. -/
lemma comp_conjugate_of_isCMField {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (σ : ℂ →+* ℂ) (φ : E →+* ℂ) :
    σ.comp (ComplexEmbedding.conjugate φ) = ComplexEmbedding.conjugate (σ.comp φ) := by
  ext x
  exact (star_comp_embedding_of_isCMField σ φ x).symm

end ConjAut

/-! ## Explicit CM types and the `Aut(ℂ)` action -/

section CMTypeDatum

/-- An explicit CM type on a field `E`: a choice of complex embedding `Φ w : E →+* ℂ` inducing
each infinite place `w : InfinitePlace E`. Passing `CMTypeDatum E` explicitly allows multiple
conjugate CM types on a CM field `E` to coexist without typeclass diamonds. -/
@[ext]
structure CMTypeDatum (E : Type*) [Field E] where
  /-- The chosen complex embedding at each infinite place. -/
  Φ : InfinitePlace E → E →+* ℂ
  /-- The chosen embedding at `w` induces `w`. -/
  mk_Φ : ∀ w : InfinitePlace E, InfinitePlace.mk (Φ w) = w

namespace CMTypeDatum

section Basic

variable {E : Type*} [Field E]

/-- Extract a `CMTypeDatum E` from an ambient `New.CMType E` instance. -/
def ofClass (E : Type*) [Field E] [CMType E] : CMTypeDatum E where
  Φ := New.Φ
  mk_Φ := New.mk_Φ

/-- Convert an explicit `CMTypeDatum E` into a `New.PlaceEmbedding E`. -/
@[instance_reducible]
def toPlaceEmbedding (T : CMTypeDatum E) : PlaceEmbedding E where
  Φ := T.Φ
  mk_Φ := T.mk_Φ

/-- Convert an explicit `CMTypeDatum E` into a `New.CMType E`. -/
@[instance_reducible]
def toCMType [NumberField E] [IsCMField E] (T : CMTypeDatum E) : CMType E where
  toPlaceEmbedding := T.toPlaceEmbedding

@[simp]
lemma ofClass_Φ [CMType E] (w : InfinitePlace E) : (ofClass E).Φ w = New.Φ w := rfl

@[simp]
lemma mk_Φ_apply (T : CMTypeDatum E) (w : InfinitePlace E) : InfinitePlace.mk (T.Φ w) = w :=
  T.mk_Φ w

/-- Every complex embedding of `E` equals either `T.Φ w` or its conjugate at `w = mk φ`. -/
lemma eq_Φ_or_conjugate_Φ (T : CMTypeDatum E) (φ : E →+* ℂ) :
    φ = T.Φ (InfinitePlace.mk φ) ∨
      φ = ComplexEmbedding.conjugate (T.Φ (InfinitePlace.mk φ)) := by
  have hmk : InfinitePlace.mk (T.Φ (InfinitePlace.mk φ)) = InfinitePlace.mk φ := T.mk_Φ _
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · exact .inl h.symm
  · exact .inr h.symm

/-- The complementary CM type `Φ̄`, replacing each `Φ w` by `conj ∘ Φ w`. -/
def compl (T : CMTypeDatum E) : CMTypeDatum E where
  Φ w := ComplexEmbedding.conjugate (T.Φ w)
  mk_Φ w := by rw [InfinitePlace.mk_conjugate_eq, T.mk_Φ w]

instance : InvolutiveStar (CMTypeDatum E) where
  star := compl
  star_involutive T := by
    ext w x
    change star (star (T.Φ w x)) = T.Φ w x
    exact star_star _

@[simp]
lemma compl_Φ (T : CMTypeDatum E) (w : InfinitePlace E) :
    T.compl.Φ w = ComplexEmbedding.conjugate (T.Φ w) := rfl

@[simp]
lemma compl_Φ_apply (T : CMTypeDatum E) (w : InfinitePlace E) (x : E) :
    T.compl.Φ w x = star (T.Φ w x) := rfl

@[simp]
lemma compl_compl (T : CMTypeDatum E) : T.compl.compl = T := star_star T

@[simp]
lemma star_eq_compl (T : CMTypeDatum E) : star T = T.compl := rfl

end Basic

section CMAction

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- For a CM field `E`, `T.Φ w` maps `star x` to `star (T.Φ w x)`. -/
@[simp]
lemma map_star (T : CMTypeDatum E) (w : InfinitePlace E) (x : E) :
    T.Φ w (star x) = star (T.Φ w x) :=
  NumberField.IsCMField.complexEmbedding_complexConj E (T.Φ w) x

/-- The action of `σ : ℂ ≃+* ℂ` on infinite places of a CM field `E`: sending `mk φ` to
`mk (σ ∘ φ)`. Well-defined because `σ` commutes with conjugation on embeddings of `E`. -/
def placeMap (σ : ℂ ≃+* ℂ) (w : InfinitePlace E) : InfinitePlace E :=
  InfinitePlace.mk ((σ : ℂ →+* ℂ).comp w.embedding)

lemma placeMap_mk (σ : ℂ ≃+* ℂ) (φ : E →+* ℂ) :
    placeMap σ (InfinitePlace.mk φ) = InfinitePlace.mk ((σ : ℂ →+* ℂ).comp φ) := by
  unfold placeMap
  have hmk : InfinitePlace.mk (InfinitePlace.mk φ).embedding = InfinitePlace.mk φ :=
    InfinitePlace.mk_embedding _
  rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
  · rw [h]
  · rw [InfinitePlace.mk_eq_iff]
    right
    rw [← comp_conjugate_of_isCMField, h]

@[simp]
lemma placeMap_refl (w : InfinitePlace E) : placeMap (RingEquiv.refl ℂ) w = w := by
  rw [← InfinitePlace.mk_embedding w, placeMap_mk]
  rfl

lemma placeMap_trans (σ τ : ℂ ≃+* ℂ) (w : InfinitePlace E) :
    placeMap (σ.trans τ) w = placeMap τ (placeMap σ w) := by
  rw [← InfinitePlace.mk_embedding w, placeMap_mk, placeMap_mk, placeMap_mk]
  rfl

@[simp]
lemma placeMap_symm_self (σ : ℂ ≃+* ℂ) (w : InfinitePlace E) :
    placeMap σ.symm (placeMap σ w) = w := by
  rw [← placeMap_trans, RingEquiv.self_trans_symm, placeMap_refl]

@[simp]
lemma placeMap_self_symm (σ : ℂ ≃+* ℂ) (w : InfinitePlace E) :
    placeMap σ (placeMap σ.symm w) = w := by
  rw [← placeMap_trans, RingEquiv.symm_trans_self, placeMap_refl]

/-- The bijection `placeEquiv σ : InfinitePlace E ≃ InfinitePlace E` induced by `σ : ℂ ≃+* ℂ`. -/
def placeEquiv (σ : ℂ ≃+* ℂ) : InfinitePlace E ≃ InfinitePlace E where
  toFun := placeMap σ
  invFun := placeMap σ.symm
  left_inv := placeMap_symm_self σ
  right_inv := placeMap_self_symm σ

lemma placeEquiv_apply (σ : ℂ ≃+* ℂ) (w : InfinitePlace E) :
    placeEquiv σ w = placeMap σ w := rfl

lemma placeEquiv_symm (σ : ℂ ≃+* ℂ) :
    (placeEquiv σ).symm = placeEquiv (E := E) σ.symm := rfl

@[simp]
lemma placeEquiv_refl : placeEquiv (E := E) (RingEquiv.refl ℂ) = Equiv.refl _ :=
  Equiv.ext fun w ↦ placeMap_refl w

@[simp]
lemma placeEquiv_starRingAut : placeEquiv (E := E) starRingAut = Equiv.refl _ :=
  Equiv.ext fun w ↦ by
    rw [placeEquiv_apply, ← InfinitePlace.mk_embedding w, placeMap_mk]
    exact InfinitePlace.mk_conjugate_eq (K := E) w.embedding

/-- `c ∘ σ ∘ c` and `σ` induce the exact same bijection on `InfinitePlace E`
(centrality of complex conjugation on CM fields). -/
@[simp]
lemma placeEquiv_conjAut (σ : ℂ ≃+* ℂ) :
    placeEquiv (E := E) (conjAut σ) = placeEquiv σ :=
  Equiv.ext fun w ↦ by
    simp [placeEquiv_apply, placeMap, conjAut_comp_embedding]

/-- The conjugated CM type `σ • T` obtained by composing each embedding of `T` with `σ : ℂ ≃+* ℂ`
and reindexing by `placeEquiv σ`. -/
def mapAut (σ : ℂ ≃+* ℂ) (T : CMTypeDatum E) : CMTypeDatum E where
  Φ w := (σ : ℂ →+* ℂ).comp (T.Φ ((placeEquiv σ).symm w))
  mk_Φ w := by
    rw [← placeMap_mk, T.mk_Φ]
    exact (placeEquiv σ).apply_symm_apply w

@[simp]
lemma mapAut_Φ (σ : ℂ ≃+* ℂ) (T : CMTypeDatum E) (w : InfinitePlace E) :
    (T.mapAut σ).Φ (placeEquiv σ w) = (σ : ℂ →+* ℂ).comp (T.Φ w) := by
  simp [mapAut]

@[simp]
lemma mapAut_Φ_apply (σ : ℂ ≃+* ℂ) (T : CMTypeDatum E) (w : InfinitePlace E) (x : E) :
    (T.mapAut σ).Φ (placeEquiv σ w) x = σ (T.Φ w x) := by
  simp [mapAut]

@[simp]
lemma mapAut_refl (T : CMTypeDatum E) : T.mapAut (RingEquiv.refl ℂ) = T := by
  ext w x
  simp [mapAut]

/-- Composition law: `(T.mapAut β).mapAut α = T.mapAut (β.trans α)`, corresponding to
`(α ∘ β) Φ = α (β Φ)`. -/
lemma mapAut_trans (β α : ℂ ≃+* ℂ) (T : CMTypeDatum E) :
    T.mapAut (β.trans α) = (T.mapAut β).mapAut α := by
  ext w x
  have hsymm : (placeEquiv (E := E) (β.trans α)).symm w =
      (placeEquiv β).symm ((placeEquiv α).symm w) := by
    change placeMap (β.trans α).symm w = placeMap β.symm (placeMap α.symm w)
    rw [RingEquiv.symm_trans, placeMap_trans]
  change (β.trans α) (T.Φ ((placeEquiv (E := E) (β.trans α)).symm w) x) =
    α (β (T.Φ ((placeEquiv β).symm ((placeEquiv α).symm w)) x))
  rw [hsymm]
  rfl

/-- Complex conjugation sends `T` to its complementary CM type `T.compl`. -/
@[simp]
lemma mapAut_starRingAut (T : CMTypeDatum E) : T.mapAut starRingAut = T.compl := by
  ext w x
  change star (T.Φ ((placeEquiv (E := E) starRingAut).symm w) x) = star (T.Φ w x)
  rw [placeEquiv_starRingAut]
  rfl

/-- `mapAut` commutes with taking the complementary CM type: `(σΦ)̄ = σ(Φ̄)`. -/
lemma mapAut_compl (σ : ℂ ≃+* ℂ) (T : CMTypeDatum E) :
    (T.compl).mapAut σ = (T.mapAut σ).compl := by
  ext w x
  change (σ : ℂ →+* ℂ) (star (T.Φ ((placeEquiv σ).symm w) x)) =
    star ((σ : ℂ →+* ℂ) (T.Φ ((placeEquiv σ).symm w) x))
  exact (star_comp_embedding_of_isCMField (σ : ℂ →+* ℂ) (T.Φ ((placeEquiv σ).symm w)) x).symm

/-- **Centrality of `c` on CM types:**
for any `σ : ℂ ≃+* ℂ` and CM type `T` of a CM field `E`, `(c ∘ σ ∘ c) T = σ T` on the nose. -/
@[simp]
lemma mapAut_conjAut (σ : ℂ ≃+* ℂ) (T : CMTypeDatum E) :
    T.mapAut (conjAut σ) = T.mapAut σ := by
  ext w x
  change conjAut σ (T.Φ ((placeEquiv (conjAut σ)).symm w) x) = σ (T.Φ ((placeEquiv σ).symm w) x)
  rw [placeEquiv_conjAut, conjAut_apply_embedding]

/-- The diagonal embedding `E →+* 𝔸 E` determined by an explicit CM type `T`. -/
@[simps! apply_fst apply_snd]
def toAdeleOf (T : CMTypeDatum E) : E →+* 𝔸 E :=
  RingHom.prod (RingHom.pi T.Φ) (algebraMap E (𝔸f E))

lemma toAdeleOf_ofClass {E : Type*} [Field E] [CMType E] :
    toAdeleOf (ofClass E) = New.toAdele := rfl

@[simp]
lemma star_toAdeleOf (T : CMTypeDatum E) (x : E) :
    star (T.toAdeleOf x) = T.toAdeleOf (star x) := by
  refine Prod.ext (funext fun w ↦ ?_) ?_
  · simp [toAdeleOf]
  · simp [toAdeleOf]

/-- Compatibility of CM types along a field extension `L → E` (explicit analogue of
`New.CMTypeOver`). -/
def IsInduced {L : Type*} [Field L] [NumberField L] [IsCMField L] [Algebra L E]
    (T_L : CMTypeDatum L) (T_E : CMTypeDatum E) : Prop :=
  ∀ w : InfinitePlace E,
    (T_E.Φ w).comp (algebraMap L E) = T_L.Φ (w.comap (algebraMap L E))

lemma IsInduced.mapAut {L : Type*} [Field L] [NumberField L] [IsCMField L] [Algebra L E]
    {T_L : CMTypeDatum L} {T_E : CMTypeDatum E} (h : IsInduced T_L T_E) (σ : ℂ ≃+* ℂ) :
    IsInduced (T_L.mapAut σ) (T_E.mapAut σ) := by
  intro w
  have hcomap : ((placeEquiv σ).symm w).comap (algebraMap L E) =
      (placeEquiv σ).symm (w.comap (algebraMap L E)) := by
    have hw : (placeEquiv σ).symm w =
        InfinitePlace.mk ((σ.symm : ℂ →+* ℂ).comp (T_E.Φ w)) := by
      simpa [placeEquiv_symm, placeEquiv_apply, T_E.mk_Φ w] using placeMap_mk σ.symm (T_E.Φ w)
    rw [hw, InfinitePlace.comap_mk, RingHom.comp_assoc, h w]
    simpa [placeEquiv_symm, placeEquiv_apply, T_L.mk_Φ] using
      (placeMap_mk σ.symm (T_L.Φ (w.comap (algebraMap L E)))).symm
  ext x
  have hx := RingHom.congr_fun (h ((placeEquiv σ).symm w)) x
  change σ (T_E.Φ ((placeEquiv σ).symm w) (algebraMap L E x)) =
    σ (T_L.Φ ((placeEquiv σ).symm (w.comap (algebraMap L E))) x)
  rw [← hcomap]
  exact congrArg σ hx

end CMAction

end CMTypeDatum

end CMTypeDatum

/-! ## Explicit splitting characters and Weil data (`R2`) -/

section ExplicitWeilDatum

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- An explicit splitting character for a CM type `T : CMTypeDatum E`: a continuous unitary
character `υ : (𝔸 E)ˣ →ₜ* Circle` trivial on `T.toAdeleOf`, equal to `∏ x_w / ‖x_w‖` on ideles
whose finite part is a unit of `Ô E`, inverted by `star`, and equal to `-1` at uniformizers of
finite places fixed by complex conjugation. -/
structure SplittingCharDatum (T : CMTypeDatum E) where
  /-- The underlying continuous circle-valued character of `(𝔸 E)ˣ`. -/
  υ : (𝔸 E)ˣ →ₜ* Circle
  /-- `υ` is trivial on principal ideles embedded via `T.toAdeleOf`. -/
  υ_principal : ∀ x : (𝔸 E)ˣ, (x : 𝔸 E) ∈ T.toAdeleOf.range → υ x = 1
  /-- On ideles with unit finite part, `υ(x) = ∏_w x_w / ‖x_w‖`. -/
  υ_unit : ∀ x : (𝔸 E)ˣ,
    x.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units →
      (υ x : ℂ) = ∏ w : InfinitePlace E, (x : 𝔸 E).fst w / ‖(x : 𝔸 E).fst w‖
  /-- Complex conjugation inverts `υ`. -/
  υ_star : ∀ x : (𝔸 E)ˣ, υ (star x) = (υ x)⁻¹
  /-- At every finite place fixed by conjugation, `υ` takes the value `-1` on the chosen
  uniformizer. -/
  υ_inert : ∀ w : FinPlace E, star w = w →
    (υ (finIdeleIncl (locIdele w (uniformizer w))) : ℂ) = -1

namespace SplittingCharDatum

variable {E}

/-- The value of `S.υ` at the chosen uniformizer of a finite place `w`. -/
def atUniformizer {T : CMTypeDatum E} (S : SplittingCharDatum E T) (w : FinPlace E) : ℂ :=
  (S.υ (finIdeleIncl (locIdele w (uniformizer w))) : ℂ)

/-- Extract a `SplittingCharDatum` from an ambient `New.WeilData E` instance. -/
def ofWeilData (E : Type*) [Field E] [CMType E] [WeilData E] :
    SplittingCharDatum E (CMTypeDatum.ofClass E) where
  υ := (WeilData.υ (E := E)).val
  υ_principal := (WeilData.υ (E := E)).property
  υ_unit := WeilData.υ_unit
  υ_star := WeilData.υ_star
  υ_inert := WeilData.υ_inert

/-- Convert a `SplittingCharDatum` on `CMTypeDatum.ofClass E` back into `New.SplittingChar E`. -/
@[instance_reducible]
def toSplittingChar {E : Type*} [Field E] [CMType E]
    (S : SplittingCharDatum E (CMTypeDatum.ofClass E)) :
    SplittingChar E where
  υ := ⟨S.υ, S.υ_principal⟩
  υ_unit := S.υ_unit
  υ_star := S.υ_star

@[simp]
lemma toSplittingChar_atUniformizer {E : Type*} [Field E] [CMType E]
    (S : SplittingCharDatum E (CMTypeDatum.ofClass E)) (w : FinPlace E) :
    (S.toSplittingChar.υ).atUniformizer w = S.atUniformizer w := rfl

end SplittingCharDatum

/-- Explicit Weil data on a CM field `E` with explicit CM type `T : CMTypeDatum E`.

Compared to `New.WeilData E`:
1. Both `T` and the Weil datum itself are explicit values, allowing multiple conjugate data
   `W_Φ, W_{σ̄}, W_{σ̄'}` to coexist on the same field `E` with zero typeclass coherence issues.
2. `traceOne : E` is promoted to an independent field with axioms `isIntegral_traceOne` and
   `traceOne_add_star`, so conjugate data `W_{σ̄}` can reuse the base `c₀ ∈ 𝓞 E` even when
   `(1 - j_{σ̄}⁻¹) / 2` is not integral. -/
structure WeilDatum (T : CMTypeDatum E) where
  /-- `E` contains a primitive 5040th root of unity. -/
  hasRoot5040 : HasPrimitiveRoot5040 E
  /-- The splitting character for `T`. -/
  splittingChar : SplittingCharDatum E T
  /-- The purely imaginary element `ȷ ∈ E`. -/
  j : E
  /-- `ȷ` is purely imaginary: `star ȷ = -ȷ`. -/
  star_j : star j = -j
  /-- `ȷ` has positive imaginary part under every embedding of `T`. -/
  im_pos : ∀ w : InfinitePlace E, 0 < (T.Φ w j).im
  /-- The finite idele `α ∈ (𝔸f E)ˣ` scaling the vacuum lattice. -/
  α : (𝔸f E)ˣ
  /-- Self-duality: at every finite place `w`, `v(ȷ α ᾱ)_w = exp (ord_w 𝔇_{E/ℚ})`. -/
  self_dual : ∀ w : FinPlace E,
    Valued.v ((algebraMap E (𝔸f E) j * α.val * star α.val) w) =
      WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)
  /-- The decoupled trace-one integer `c₀ ∈ 𝓞 E` (`c₀ + c̄₀ = 1`). -/
  traceOne : E
  /-- `c₀` is an algebraic integer. -/
  isIntegral_traceOne : IsIntegral ℤ traceOne
  /-- `c₀ + c̄₀ = 1`. -/
  traceOne_add_star : traceOne + star traceOne = 1

namespace WeilDatum

variable {E} {T : CMTypeDatum E}

@[simp]
lemma j_ne_zero (W : WeilDatum E T) : W.j ≠ 0 := by
  intro hj
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  simpa [hj] using W.im_pos w

/-- The scaling idele of `W`: `(2π Im(Φ_w j))^{-1/2}` at each infinite place `w`, and `W.α` at the
finite places. -/
def scaleIdele (W : WeilDatum E T) : (𝔸 E)ˣ :=
  prodUnits.symm
    (piUnits.symm fun w ↦
        Units.mk0 ↑(√(2 * Real.pi * (T.Φ w W.j).im))⁻¹ (mod_cast by positivity [W.im_pos w]),
      W.α)

/-- The finite adele `W.traceOne` viewed in `𝔸f E`. -/
def traceOneAdele (W : WeilDatum E T) : 𝔸f E := algebraMap E (𝔸f E) W.traceOne

lemma traceOneAdele_mem (W : WeilDatum E T) : W.traceOneAdele ∈ Ô E :=
  algebraMap_mem_Ô.mpr W.isIntegral_traceOne

@[simp]
lemma traceOneAdele_add_star (W : WeilDatum E T) :
    W.traceOneAdele + star W.traceOneAdele = (1 : 𝔸f E) := by
  rw [traceOneAdele, star_algebraMap_finAdele, ← map_add, W.traceOne_add_star, map_one]

/-- The self-dual additive character `z ↦ ψf (j α ᾱ z)` attached to an explicit `WeilDatum`. -/
def selfDualAddChar (W : WeilDatum E T) : AddChar (𝔸f E) ℂ :=
  Circle.coeHom.compAddChar
    ((ψf E).mulShift (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val))

lemma selfDualAddChar_apply (W : WeilDatum E T) (z : 𝔸f E) :
    W.selfDualAddChar z = ψf E (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val * z) := rfl

@[simp]
lemma norm_selfDualAddChar (W : WeilDatum E T) (z : 𝔸f E) : ‖W.selfDualAddChar z‖ = 1 :=
  Circle.norm_coe _

lemma selfDualAddChar_star (W : WeilDatum E T) (z : 𝔸f E) :
    W.selfDualAddChar (star z) = W.selfDualAddChar (-z) := by
  rw [selfDualAddChar_apply, selfDualAddChar_apply, ← ψf_star]
  simp [W.star_j, mul_right_comm]

/-- The quadratic semicharacter `x ↦ ψ_W (c₀ · ½ · x* x)` on finite adelic vectors, attached to
an explicit `WeilDatum`. -/
def semichar (W : WeilDatum E T) {n : Type*} [Fintype n] (x : n → 𝔸f E) : ℂ :=
  W.selfDualAddChar (W.traceOneAdele * stdLattice.half * (star x ⬝ᵥ x))

/-! ### Round-trip bridge with `New.WeilData` -/

/-- Build an explicit `WeilDatum` from an ambient `New.WeilData E` instance. -/
def ofWeilData (E : Type*) [Field E] [CMType E] [WeilData E] :
    WeilDatum E (CMTypeDatum.ofClass E) where
  hasRoot5040 := inferInstance
  splittingChar := SplittingCharDatum.ofWeilData E
  j := WeilData.j
  star_j := WeilData.star_j
  im_pos := WeilData.im_pos
  α := WeilData.α
  self_dual := WeilData.self_dual
  traceOne := WeilData.traceOne
  isIntegral_traceOne := WeilData.isIntegral_traceOne
  traceOne_add_star := WeilData.traceOne_add_star

/-- Recover a `New.WeilData E` instance from any explicit `WeilDatum` on
`CMTypeDatum.ofClass E` (preserving `W.traceOne` identically with no `(1 - j⁻¹) / 2` coupling). -/
@[instance_reducible]
def toWeilData {E : Type*} [Field E] [CMType E] (W : WeilDatum E (CMTypeDatum.ofClass E)) :
    WeilData E where
  toHasPrimitiveRoot5040 := W.hasRoot5040
  toSplittingChar := W.splittingChar.toSplittingChar
  j := W.j
  star_j := W.star_j
  im_pos := W.im_pos
  α := W.α
  self_dual := W.self_dual
  traceOneOverride := some ⟨W.traceOne, W.isIntegral_traceOne, W.traceOne_add_star⟩
  isIntegral_traceOne := W.isIntegral_traceOne
  υ_inert := W.splittingChar.υ_inert

lemma ofWeilData_selfDualAddChar {E : Type*} [Field E] [CMType E] [WeilData E] :
    (ofWeilData E).selfDualAddChar = stdLattice.selfDualAddChar E := rfl

lemma ofWeilData_traceOneAdele {E : Type*} [Field E] [CMType E] [WeilData E] :
    (ofWeilData E).traceOneAdele = stdLattice.traceOneAdele := rfl

/-! ### Unitary rescaling of `α` -/

private lemma mul_unitary_cancel (W : WeilDatum E T) (u : unitary (𝔸f E)) :
    algebraMap E (𝔸f E) W.j * (u.val * W.α.val) * star (u.val * W.α.val) =
      algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val := by
  have hu : (u.val : 𝔸f E) * star u.val = 1 := Unitary.coe_mul_star_self u
  rw [star_mul']
  calc algebraMap E (𝔸f E) W.j * (u.val * W.α.val) * (star u.val * star W.α.val)
      = (u.val * star u.val) * (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val := by rw [hu, one_mul]

/-- Rescaling `α` by a finite unitary adele `u ∈ unitary (𝔸f E)` (`u * star u = 1`) produces a new
`WeilDatum` on the same CM type `T` with identical `j`, `traceOne`, `splittingChar`,
`selfDualAddChar`, and `semichar`. -/
def mulUnitary (W : WeilDatum E T) (u : unitary (𝔸f E)) : WeilDatum E T where
  hasRoot5040 := W.hasRoot5040
  splittingChar := W.splittingChar
  j := W.j
  star_j := W.star_j
  im_pos := W.im_pos
  α := Units.mk u.val (star u.val) (Unitary.coe_mul_star_self u)
    (Unitary.coe_star_mul_self u) * W.α
  self_dual w := by
    change Valued.v ((algebraMap E (𝔸f E) W.j * (u.val * W.α.val) * star (u.val * W.α.val)) w) = _
    rw [mul_unitary_cancel W u]
    exact W.self_dual w
  traceOne := W.traceOne
  isIntegral_traceOne := W.isIntegral_traceOne
  traceOne_add_star := W.traceOne_add_star

@[simp]
lemma mulUnitary_j (W : WeilDatum E T) (u : unitary (𝔸f E)) :
    (W.mulUnitary u).j = W.j := rfl

@[simp]
lemma mulUnitary_traceOne (W : WeilDatum E T) (u : unitary (𝔸f E)) :
    (W.mulUnitary u).traceOne = W.traceOne := rfl

@[simp]
lemma mulUnitary_splittingChar (W : WeilDatum E T) (u : unitary (𝔸f E)) :
    (W.mulUnitary u).splittingChar = W.splittingChar := rfl

@[simp]
lemma mulUnitary_α_val (W : WeilDatum E T) (u : unitary (𝔸f E)) :
    ((W.mulUnitary u).α : 𝔸f E) = u.val * W.α.val := rfl

@[simp]
lemma mulUnitary_selfDualAddChar (W : WeilDatum E T) (u : unitary (𝔸f E)) :
    (W.mulUnitary u).selfDualAddChar = W.selfDualAddChar := by
  ext z
  change (ψf E (algebraMap E (𝔸f E) W.j * (u.val * W.α.val) * star (u.val * W.α.val) * z) : ℂ) =
    (ψf E (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val * z) : ℂ)
  rw [mul_unitary_cancel W u]

@[simp]
lemma mulUnitary_semichar (W : WeilDatum E T) (u : unitary (𝔸f E))
    {n : Type*} [Fintype n] (x : n → 𝔸f E) :
    (W.mulUnitary u).semichar x = W.semichar x := by
  simp [semichar, traceOneAdele]

@[simp]
lemma mulUnitary_one (W : WeilDatum E T) : W.mulUnitary 1 = W := by
  cases W
  simp only [mulUnitary, WeilDatum.mk.injEq, true_and, and_true]
  exact Units.ext (one_mul _)

lemma mulUnitary_mul (W : WeilDatum E T) (u₁ u₂ : unitary (𝔸f E)) :
    (W.mulUnitary u₂).mulUnitary u₁ = W.mulUnitary (u₁ * u₂) := by
  cases W
  simp only [mulUnitary, WeilDatum.mk.injEq, true_and, and_true]
  exact Units.ext (by simp [Units.val_mul, mul_assoc])

end WeilDatum

end ExplicitWeilDatum

/-- Typeclass wrapper around an explicit `WeilDatum`, enabling typeclass consumers to read a
single canonical datum while explicit sites take `(W : WeilDatum)`. -/
class HasWeilDatum (E : Type*) [Field E] [CMType E] where
  /-- The bundled explicit Weil datum. -/
  datum : WeilDatum E (CMTypeDatum.ofClass E)

instance {E : Type*} [Field E] [CMType E] [WeilData E] : HasWeilDatum E where
  datum := WeilDatum.ofWeilData E

/-! ## K2 Tate half-transfer 1-cocycle and orbit-paired conjugate Weil data -/

section K2Conjugation

variable {L : Type*} [Field L] [NumberField L] [IsCMField L]

/-- The subgroup of principal finite ideles `Lˣ ≤ (𝔸f L)ˣ`. -/
def principalFinIdeles (L : Type*) [Field L] [NumberField L] : Subgroup (𝔸f L)ˣ :=
  (Units.map (algebraMap L (𝔸f L)).toMonoidHom).range

/-- The finite idele class group `(𝔸f L)ˣ / Lˣ` in which Tate's half-transfer cocycle `f_Φ(σ)`
takes values. -/
abbrev FinIdeleClass (L : Type*) [Field L] [NumberField L] : Type _ :=
  (𝔸f L)ˣ ⧸ principalFinIdeles L

/-- Complex conjugation on `(𝔸f L)ˣ` descends to an involutive group automorphism on
`FinIdeleClass L = (𝔸f L)ˣ / Lˣ`. -/
def finIdeleClassStar (L : Type*) [Field L] [NumberField L] [IsCMField L] :
    FinIdeleClass L ≃* FinIdeleClass L :=
  QuotientGroup.congr (principalFinIdeles L) (principalFinIdeles L) starMulAut <| by
    ext x
    simp only [Subgroup.mem_map, principalFinIdeles, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨star y, Units.ext (by simp)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨Units.map (algebraMap L (𝔸f L)).toMonoidHom (star y), ⟨star y, rfl⟩,
        Units.ext (by simp)⟩

@[simp]
lemma finIdeleClassStar_mk (x : (𝔸f L)ˣ) :
    finIdeleClassStar L (QuotientGroup.mk x) = QuotientGroup.mk (star x) := rfl

@[simp]
lemma finIdeleClassStar_involutive (x : FinIdeleClass L) :
    finIdeleClassStar L (finIdeleClassStar L x) = x := by
  refine QuotientGroup.induction_on x fun u ↦ ?_
  simp

/-- Abstract axiomatization of Tate's half-transfer 1-cocycle
`f : CMTypeDatum L → (ℂ ≃+* ℂ) → A` taking values in a commutative group `A` equipped with a
conjugation involution `conjA` (the canonical instance being `A = FinIdeleClass L` with
`conjA = finIdeleClassStar L`; Milne Prop. 4.6 & Prop. 4.8).

The four axioms capture:
1. the 1-cocycle law `f_Φ(β.trans α) = f_{βΦ}(α) * f_Φ(β)` (i.e. `f_Φ(α ∘ β) = f_{βΦ}(α) f_Φ(β)`),
2. triviality at complex conjugation `f_Φ(c) = 1`,
3. the norm law `f_Φ(σ) * conjA(f_Φ(σ)) = χ_cyc(σ)`,
4. the full-transfer product law `f_Φ(σ) * f_{Φ̄}(σ) = χ_cyc(σ)`. -/
structure HalfTransferCocycle (L : Type*) [Field L] [NumberField L] [IsCMField L]
    (A : Type*) [CommGroup A] (conjA : A ≃* A) where
  /-- The cyclotomic character `χ_cyc : Aut(ℂ) → A`. -/
  chiCyc : (ℂ ≃+* ℂ) → A
  /-- The half-transfer cocycle `f_Φ(σ)`. -/
  f : CMTypeDatum L → (ℂ ≃+* ℂ) → A
  /-- 1-cocycle law: `f_Φ(α ∘ β) = f_{βΦ}(α) * f_Φ(β)`. -/
  cocycle : ∀ (T : CMTypeDatum L) (β α : ℂ ≃+* ℂ),
    f T (β.trans α) = f (T.mapAut β) α * f T β
  /-- Triviality on complex conjugation: `f_Φ(c) = 1`. -/
  at_conj : ∀ T : CMTypeDatum L, f T starRingAut = 1
  /-- Norm law: `f_Φ(σ) * conjA (f_Φ(σ)) = χ_cyc(σ)`. -/
  norm_eq : ∀ (T : CMTypeDatum L) (σ : ℂ ≃+* ℂ), f T σ * conjA (f T σ) = chiCyc σ
  /-- Full-transfer product law: `f_Φ(σ) * f_{Φ̄}(σ) = χ_cyc(σ)`. -/
  full_transfer : ∀ (T : CMTypeDatum L) (σ : ℂ ≃+* ℂ), f T σ * f T.compl σ = chiCyc σ

namespace HalfTransferCocycle

variable {A : Type*} [CommGroup A] {conjA : A ≃* A}

/-- **Half-transfer cocycle identity, part 1:**
`f_Φ(c ∘ σ ∘ c) = f_{Φ̄}(σ)` from the 1-cocycle law and `f_Φ(c) = 1`. -/
theorem apply_conjAut_eq_compl (H : HalfTransferCocycle L A conjA)
    (T : CMTypeDatum L) (σ : ℂ ≃+* ℂ) :
    H.f T (conjAut σ) = H.f T.compl σ := by
  unfold conjAut
  rw [H.cocycle T (starRingAut (R := ℂ)) (σ.trans (starRingAut (R := ℂ))),
    H.at_conj T, mul_one, CMTypeDatum.mapAut_starRingAut,
    H.cocycle T.compl σ (starRingAut (R := ℂ)), H.at_conj, one_mul]

/-- **Half-transfer cocycle identity, part 2:**
`f_{Φ̄}(σ) = conjA (f_Φ(σ))` from the norm law and the full-transfer product law. -/
theorem apply_compl_eq_star (H : HalfTransferCocycle L A conjA)
    (T : CMTypeDatum L) (σ : ℂ ≃+* ℂ) :
    H.f T.compl σ = conjA (H.f T σ) := by
  apply mul_left_cancel (a := H.f T σ)
  rw [H.full_transfer, H.norm_eq]

/-- **Combined half-transfer conjugation identity:**
`f_Φ(c ∘ σ ∘ c) = f_{Φ̄}(σ) = conjA (f_Φ(σ))`. -/
theorem apply_conjAut_eq_star (H : HalfTransferCocycle L A conjA)
    (T : CMTypeDatum L) (σ : ℂ ≃+* ℂ) :
    H.f T (conjAut σ) = conjA (H.f T σ) :=
  (H.apply_conjAut_eq_compl T σ).trans (H.apply_compl_eq_star T σ)

/-- The `F_Φ(cσc) = F_{Φ̄}(σ)` identity for any group-valued 1-cocycle (such as the Galois
half-transfer `F_Φ : Aut(ℂ) → Gal(L^ab / L)`) satisfying the 1-cocycle law and `F_Φ(c) = 1`. -/
theorem group_cocycle_conjAut {G : Type*} [Monoid G] (F : CMTypeDatum L → (ℂ ≃+* ℂ) → G)
    (h_coc : ∀ (T : CMTypeDatum L) (β α : ℂ ≃+* ℂ),
      F T (β.trans α) = F (T.mapAut β) α * F T β)
    (h_c : ∀ T : CMTypeDatum L, F T starRingAut = 1)
    (T : CMTypeDatum L) (σ : ℂ ≃+* ℂ) :
    F T (conjAut σ) = F T.compl σ := by
  unfold conjAut
  rw [h_coc T (starRingAut (R := ℂ)) (σ.trans (starRingAut (R := ℂ))),
    h_c T, mul_one, CMTypeDatum.mapAut_starRingAut,
    h_coc T.compl σ (starRingAut (R := ℂ)), h_c, one_mul]

/-- Lifting the K2 identity to finite idele representatives in `(𝔸f L)ˣ`: if `f₀` represents
`H.f T σ` in `FinIdeleClass L = (𝔸f L)ˣ / Lˣ`, then `star f₀` represents `H.f T (conjAut σ)`. -/
theorem mk_star_eq_apply_conjAut
    (H : HalfTransferCocycle L (FinIdeleClass L) (finIdeleClassStar L))
    (T : CMTypeDatum L) (σ : ℂ ≃+* ℂ) {f₀ : (𝔸f L)ˣ}
    (hf₀ : QuotientGroup.mk f₀ = H.f T σ) :
    QuotientGroup.mk (star f₀) = H.f T (conjAut σ) := by
  rw [H.apply_conjAut_eq_star T σ, ← hf₀, finIdeleClassStar_mk]

end HalfTransferCocycle

/-! ### Orbit-paired conjugate `WeilDatum` and unitary coincidence -/

section OrbitPairing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {T : CMTypeDatum E}

/-- For any finite idele `f₀ : (𝔸f E)ˣ`, the ratio `star f₀ * f₀⁻¹` lies in `unitary (𝔸f E)`. -/
def starDivSelfUnitary (f₀ : (𝔸f E)ˣ) : unitary (𝔸f E) :=
  ⟨star f₀.val * f₀⁻¹.val, by
    rw [Unitary.mem_iff]
    have hmul : (star f₀.val * f₀⁻¹.val) * star (star f₀.val * f₀⁻¹.val) = 1 := by
      rw [star_mul', star_star]
      calc star f₀.val * f₀⁻¹.val * (f₀.val * star f₀⁻¹.val)
          = (f₀⁻¹.val * f₀.val) * star (f₀.val * f₀⁻¹.val) := by
            rw [star_mul']
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = 1 := by rw [Units.inv_mul, Units.mul_inv, star_one, one_mul]
    exact ⟨by rw [mul_comm]; exact hmul, hmul⟩⟩

@[simp]
lemma starDivSelfUnitary_val (f₀ : (𝔸f E)ˣ) :
    (starDivSelfUnitary f₀ : 𝔸f E) = star f₀.val * f₀⁻¹.val := rfl

/-- Construct the conjugate `WeilDatum` `W_{σ̄}` on `T.mapAut σ` from a base `W : WeilDatum E T`,
a totally real scaling factor `c_σ : Eˣ` (`star c_σ = c_σ`), a half-transfer representative
`f₀ : (𝔸f E)ˣ`, and a cyclotomic unit `χ_f ∈ (Ô E).units` satisfying `c_σ * f₀ * f̄₀ = χ_f`
The `traceOne` field `c₀` is preserved verbatim (decoupled from `j`). -/
def WeilDatum.conjugate (W : WeilDatum E T) (σ : ℂ ≃+* ℂ)
    (c_σ : Eˣ) (f₀ χ_f : (𝔸f E)ˣ)
    (hc_star : star (c_σ : E) = c_σ)
    (h_norm : algebraMap E (𝔸f E) (c_σ : E) * (f₀.val * star f₀.val) = χ_f.val)
    (hχ_unit : χ_f ∈ (Ô E).units)
    (h_pos : ∀ w : InfinitePlace E, 0 < ((T.mapAut σ).Φ w ((c_σ : E) * W.j)).im)
    (υ_Ψ : SplittingCharDatum E (T.mapAut σ)) :
    WeilDatum E (T.mapAut σ) where
  hasRoot5040 := W.hasRoot5040
  splittingChar := υ_Ψ
  j := (c_σ : E) * W.j
  star_j := by rw [star_mul', hc_star, W.star_j, mul_neg]
  im_pos := h_pos
  α := f₀ * W.α
  self_dual w := by
    have hχ_val : Valued.v (χ_f.val w) = 1 := by
      have h1 : χ_f.val ∈ Ô E := hχ_unit.1
      have h2 : χ_f⁻¹.val ∈ Ô E := hχ_unit.2
      have h_isUnit : IsUnit (⟨χ_f.val, h1⟩ : Ô E) :=
        isUnit_iff_exists_inv.mpr ⟨⟨χ_f⁻¹.val, h2⟩, Subtype.ext χ_f.mul_inv⟩
      exact isUnit_Ô.mp h_isUnit w
    have hmul : algebraMap E (𝔸f E) ((c_σ : E) * W.j) * (f₀ * W.α).val * star (f₀ * W.α).val =
        χ_f.val * (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by
      rw [map_mul, Units.val_mul, star_mul']
      calc algebraMap E (𝔸f E) (c_σ : E) * algebraMap E (𝔸f E) W.j * (f₀.val * W.α.val) *
              (star f₀.val * star W.α.val)
          = (algebraMap E (𝔸f E) (c_σ : E) * (f₀.val * star f₀.val)) *
              (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = χ_f.val * (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) := by rw [h_norm]
    rw [hmul, IsDedekindDomain.FiniteAdeleRing.mul_apply, map_mul, hχ_val, one_mul]
    exact W.self_dual w
  traceOne := W.traceOne
  isIntegral_traceOne := W.isIntegral_traceOne
  traceOne_add_star := W.traceOne_add_star

/-- **Unitary coincidence of the orbit-paired conjugate Weil data:**

Let `W_σ := W.conjugate σ c_σ f₀ χ_f ...` and let `W_σ'` be the paired conjugate for
`σ' = conjAut σ = c ∘ σ ∘ c` built with the paired representative `f₀' = star f₀` and the SAME
`c_σ, χ_f, υ_Ψ` (which live on the exact same CM type `T.mapAut (conjAut σ) = T.mapAut σ`).
Then:
1. `W_σ' = W_σ.mulUnitary (starDivSelfUnitary f₀)` on the nose;
2. `W_σ'.j = W_σ.j`, `W_σ'.traceOne = W_σ.traceOne`, `W_σ'.selfDualAddChar = W_σ.selfDualAddChar`,
   and `W_σ'.α = (starDivSelfUnitary f₀) * W_σ.α`. -/
theorem WeilDatum.conjugate_conjAut_eq_mulUnitary (W : WeilDatum E T) (σ : ℂ ≃+* ℂ)
    (c_σ : Eˣ) (f₀ χ_f : (𝔸f E)ˣ)
    (hc_star : star (c_σ : E) = c_σ)
    (h_norm : algebraMap E (𝔸f E) (c_σ : E) * (f₀.val * star f₀.val) = χ_f.val)
    (hχ_unit : χ_f ∈ (Ô E).units)
    (h_pos : ∀ w : InfinitePlace E, 0 < ((T.mapAut σ).Φ w ((c_σ : E) * W.j)).im)
    (υ_Ψ : SplittingCharDatum E (T.mapAut σ)) :
    let h_norm' : algebraMap E (𝔸f E) (c_σ : E) * ((star f₀).val * star (star f₀).val) = χ_f.val := by
      simpa [mul_comm] using h_norm
    let h_pos' : ∀ w : InfinitePlace E,
        0 < ((T.mapAut (conjAut σ)).Φ w ((c_σ : E) * W.j)).im := by
      simpa only [CMTypeDatum.mapAut_conjAut] using h_pos
    let υ_Ψ' : SplittingCharDatum E (T.mapAut (conjAut σ)) :=
      (CMTypeDatum.mapAut_conjAut σ T).symm ▸ υ_Ψ
    let W_σ : WeilDatum E (T.mapAut σ) :=
      W.conjugate σ c_σ f₀ χ_f hc_star h_norm hχ_unit h_pos υ_Ψ
    let W_σ' : WeilDatum E (T.mapAut σ) :=
      (CMTypeDatum.mapAut_conjAut σ T) ▸
        W.conjugate (conjAut σ) c_σ (star f₀) χ_f hc_star h_norm' hχ_unit h_pos' υ_Ψ'
    W_σ' = W_σ.mulUnitary (starDivSelfUnitary f₀) ∧
      W_σ'.j = W_σ.j ∧
      W_σ'.traceOne = W_σ.traceOne ∧
      W_σ'.selfDualAddChar = W_σ.selfDualAddChar ∧
      W_σ'.α.val = (starDivSelfUnitary f₀ : 𝔸f E) * W_σ.α.val := by
  intro h_norm' h_pos' υ_Ψ' W_σ W_σ'
  have h_eq : W_σ' = W_σ.mulUnitary (starDivSelfUnitary f₀) := by
    have h_α : (star f₀ * W.α : (𝔸f E)ˣ).val =
        ((starDivSelfUnitary f₀ : 𝔸f E) * (f₀ * W.α).val) := by
      calc (star f₀ * W.α : (𝔸f E)ˣ).val
          = star f₀.val * W.α.val := rfl
        _ = star f₀.val * (f₀⁻¹.val * f₀.val) * W.α.val := by rw [Units.inv_mul, mul_one]
        _ = (star f₀.val * f₀⁻¹.val) * (f₀.val * W.α.val) := by simp only [mul_assoc]
    have h_aux : ∀ {T' : CMTypeDatum E} (hT : T' = T.mapAut σ)
        (h_pos₁ : ∀ w : InfinitePlace E, 0 < (T'.Φ w ((c_σ : E) * W.j)).im),
        (hT ▸ ({
          hasRoot5040 := W.hasRoot5040
          splittingChar := hT.symm ▸ υ_Ψ
          j := (c_σ : E) * W.j
          star_j := by rw [star_mul', hc_star, W.star_j, mul_neg]
          im_pos := h_pos₁
          α := star f₀ * W.α
          self_dual := (W.conjugate (conjAut σ) c_σ (star f₀) χ_f hc_star h_norm'
            hχ_unit h_pos' υ_Ψ').self_dual
          traceOne := W.traceOne
          isIntegral_traceOne := W.isIntegral_traceOne
          traceOne_add_star := W.traceOne_add_star } : WeilDatum E T')) =
        W_σ.mulUnitary (starDivSelfUnitary f₀) := by
      rintro _ rfl h_pos₁
      dsimp only [W_σ, WeilDatum.conjugate, WeilDatum.mulUnitary]
      congr 1
      exact Units.ext h_α
    exact h_aux (CMTypeDatum.mapAut_conjAut σ T) h_pos'
  refine ⟨h_eq, ?_, ?_, ?_, ?_⟩
  · rw [h_eq, WeilDatum.mulUnitary_j]
  · rw [h_eq, WeilDatum.mulUnitary_traceOne]
  · rw [h_eq, WeilDatum.mulUnitary_selfDualAddChar]
  · rw [h_eq, WeilDatum.mulUnitary_α_val]

end OrbitPairing

end K2Conjugation

end New.Tower

end
