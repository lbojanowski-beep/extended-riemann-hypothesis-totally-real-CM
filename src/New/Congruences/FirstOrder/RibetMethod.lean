module

public import Lib.Speed
import TauCeti.LinearAlgebra.Matrix.Charpoly.Amitsur
import TauCeti.RepresentationTheory.GroupAlgebra.RibetElement

/-!
# Amitsur's formula and Ribet's method for matrices over an algebra

This file provides thin wrappers over `TauCeti.LinearAlgebra.Matrix.Charpoly.Amitsur` and
`TauCeti.RepresentationTheory.GroupAlgebra.RibetElement` (which builds on
`TauCeti.LinearAlgebra.Matrix.Charpoly.Ribet`,
`TauCeti.LinearAlgebra.Matrix.Charpoly.PolynomialExtension`,
`TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks`, and
`TauCeti.LinearAlgebra.Matrix.Trace.Ideal`) for a family of matrix representations `u x` (`x : Y`)
of `O[G]` and an `R`-subalgebra `S` of functions `Y → L` receiving `O` via a ring homomorphism `κ`.

## Main results

* `New.Selmer.det_mem_of_coeff_mem`: if the characteristic polynomial coefficients of the group
  elements lie in `S`, then so does the determinant of every `w : O[G]`.
* `New.Selmer.exists_ribet_element_of_tied_rows`: Ribet's element for a matrix of tied rows.
-/

@[expose] public section

namespace New

open Matrix Algebra Submodule Polynomial MonoidAlgebra

variable {O Y σ G L R N : Type*} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G] [CommRing L]
  [Algebra O L] [CommRing R] [Algebra R L]
  {S : Subalgebra R (Y → L)} [Fintype N] [DecidableEq N]

/-- View an `R`-subalgebra `S` of `Y → L` receiving `O` via `κ` as an `O`-subalgebra with the same
underlying set of functions. -/
private def subalgebraOfRingHom (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L)) :
    Subalgebra O (Y → L) where
  toSubsemiring := S.toSubsemiring
  algebraMap_mem' c := by simp [← RingHom.congr_fun hκ c]

/-- Let `u x` (`x : Y`) be representations of `O[G]`, and let `κ : O → S` send an element of `O` to
the constant function. If the coefficients of the characteristic polynomials of the group elements,
as functions `Y → L` of `x`, lie in the subalgebra `S`, then so does the determinant of every
`w : O[G]`. -/
lemma Selmer.det_mem_of_coeff_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (w : O[G]) :
    (fun x : Y ↦ algebraMap O L (u x w).det) ∈ S := by
  let S' : Subalgebra O (Y → L) := subalgebraOfRingHom κ hκ
  let ρ₀ : O[G] →ₐ[O] Matrix σ σ (Y → L) :=
    (piAlgEquiv O).symm.toAlgHom.comp (AlgHom.pi fun x ↦ (ofId O L).mapMatrix.comp (u x))
  let ρ : S'[G] →ₐ[S'] Matrix σ σ (Y → L) := lift S' _ G (ρ₀.toMonoidHom.comp (of O G))
  have hρ_map : (ρ.restrictScalars O).comp (mapAlgHom G (ofId O S')) = ρ₀ :=
    algHom_ext (fun g ↦ by simp [ρ]) (Subsingleton.elim _ _)
  have hchar := AlgHom.charpoly_coeff_mem_range_of_span ρ (basis G S').span_eq (by
    rintro _ ⟨g, rfl⟩ k
    refine ⟨⟨_, show _ ∈ S by simpa only [charpoly_map, Polynomial.coeff_map] using h_coeff g k⟩,
      funext fun x ↦ ?_⟩
    have h := congrArg (·.coeff k)
      (charpoly_map (ρ (.single g 1)) (Pi.evalRingHom (fun _ : Y ↦ L) x))
    have hev : (ρ (.single g 1)).map (Pi.evalRingHom (fun _ : Y ↦ L) x) =
        (u x (.single g 1)).map (algebraMap O L) := by
      ext i j
      simp [ρ, ρ₀]
    rw [hev, charpoly_map, Polynomial.coeff_map] at h
    simpa [Polynomial.coeff_map] using h)
  obtain ⟨-, D, hD, -, -⟩ :=
    AlgHom.exists_mul_eq_smul_one_of_charpoly_coeff_mem_range ρ (hchar (mapAlgHom G (ofId O S') w))
  have hdet : (fun x : Y ↦ algebraMap O L (u x w).det) = algebraMap S' (Y → L) D := by
    rw [← hD]
    funext x
    have h := RingHom.map_det (Pi.evalRingHom (fun _ : Y ↦ L) x) (ρ (mapAlgHom G (ofId O S') w))
    have hev : (Pi.evalRingHom (fun _ : Y ↦ L) x).mapMatrix (ρ (mapAlgHom G (ofId O S') w)) =
        (algebraMap O L).mapMatrix (u x w) := by
      have hw : ρ (mapAlgHom G (ofId O S') w) = ρ₀ w := AlgHom.congr_fun hρ_map w
      ext i j
      simp [hw, ρ₀]
    rw [hev, ← RingHom.map_det] at h
    exact h.symm
  rw [hdet]
  exact D.property

/-- Ribet's element for a matrix of tied rows. Let `u x` (`x : Y`) be representations of `O[G]`, and
let `S` be an algebra of functions `Y → L` that contains the constants from `O` and, as functions of
`x`, the coefficients of the characteristic polynomials of the group elements. Let `𝒥` be an
`S`-module of functions `Y → L`, `I` the left ideal spanned by `y`, and `𝔞` the left ideal spanned
by the elements whose traces against every group element lie in `𝒥`. Let `B` be a square matrix,
indexed like `y` by the finite type `N`, of tied rows: the entries of `B y` lie in `𝔞 + I ρ₀`.
Suppose that for `x ∈ 𝓧`, `u x` is, after reindexing along `blockEquiv`, the block `ψ x` plus the
characters `η e`, that `ρ₁` is `μ₀` on `η 0` and zero on the other summands, and that `ρ₀` is zero
on `η 0`. Then one `f : S` multiplies `det (u x w)` into `𝒥` for every `w ∈ I`, and its value at
`x ∈ 𝓧` is `μ₀ det (ψ x B) ∏ det (η e B)`. -/
lemma Selmer.exists_ribet_element_of_tied_rows {r : Type*} [Fintype r] [DecidableEq r] {t : ℕ}
    [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → O[G]) (ρ₀ ρ₁ : O[G]) (B : Matrix N N O[G])
    (hB_tied : ∀ i : N,
      ∃ a ∈ span O[G] {w : O[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ span O[G] (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → O[G] →ₐ[O] Matrix r r O) (η : Fin t → O[G] →ₐ[O] O)
    (hu_block : ∀ (x : 𝓧) (w : O[G]),
      u x w = reindex blockEquiv blockEquiv
        (fromBlocks (ψ x w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    (hψ₁ : ∀ x : 𝓧, ψ x ρ₁ = 0) {μ₀ : O} (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    ∃ f : S,
      (∀ w ∈ span O[G] (Set.range y),
        (f : Y → L) * (fun x : Y ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → L) x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ e : Fin t, (B.map (η e)).det) := by
  let S' : Subalgebra O (Y → L) := subalgebraOfRingHom κ hκ
  let 𝒥' : Submodule S' (Y → L) :=
    { 𝒥.toAddSubmonoid with smul_mem' s x hx := 𝒥.smul_mem ⟨s.val, s.property⟩ hx }
  have h𝒥' (f : Y → L) : f ∈ 𝒥' ↔ f ∈ 𝒥 := Iff.rfl
  obtain ⟨f, hf, hJ, hval⟩ := TauCeti.exists_ribet_element_of_tied_rows_of_blocks (e := blockEquiv)
    u S' (fun g k ↦ show _ ∈ S by simpa only [charpoly_map, Polynomial.coeff_map] using h_coeff g k)
    𝒥' y ρ₀ ρ₁ B (fun i ↦ by simpa only [h𝒥', map_mul] using hB_tied i) ψ η hu_block hψ₁ 0 hη₁ hη₀
  exact ⟨⟨f, hf⟩, hJ, hval⟩

end New
