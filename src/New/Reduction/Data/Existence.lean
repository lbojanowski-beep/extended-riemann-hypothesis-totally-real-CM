module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.RingTheory.ZMod.UnitsCyclic
public import New.Reduction.Data.GeneralAdmissibleData
public import New.Reduction.Data.LevelPrimes

/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `New.Data`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `New.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `New.eventually_exists_data_of_isAdmissibleData`: at every large `x` such data give the ranks,
  scales and tower exponent (`New.Data.HasFields`) of the data `New.Data`.
* `New.eventually_exists_data`: admissible data exist at every large `x`.

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E = P.E s`, a group identified with `(ℤ/q₁)ˣ`;
  `P.placeOfInt s ν` is the place of the class of `ν`, and `P.placeClass` reduces this class modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.

## Relation to the literature

Alon–Shapira, *A characterization of easily testable induced subgraphs* (2006),
[Lemma 4.1, pp. 6–7 of the authors' version](https://web.math.princeton.edu/~nalon/PDFS/testindfull2.pdf#page=6),
construct one set of integers on which every equation `a x + b y = (a + b) z` with
`1 ≤ a, b ≤ h` has only the solutions `x = y = z`. Their proof uses Behrend's digit sphere
(PNAS 32, 1946). Shapira, *Behrend-type constructions for sets of linear equations*
(Acta Arith. 2006), also treats individual equations and systems of equations.

`exists_three_term_free` bounds the sum of the positive weights by `L` and states the result
modulo `o`, with a prescribed digit count `n` and digit bound `H`. Both weighted sums have
base-`L * H` digits less than `L * H`, so their values are below `(L * H) ^ n ≤ o` and a
congruence gives an equality. The sphere count gives the bound `H ^ n / (n * H ^ 2)`.
-/

@[expose] public section

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s`, the field and the scales `x₁`, `b` come from `x`. The places
of weight `b` are `-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The windows are those of `exists_prime_modEq_one_log_mem`, a consequence of the
Siegel–Walfisz theorem. That lemma needs an upper bound for the start of a window, so the upper
bound for `log N₋` is used as well.
-/

namespace New.General
open New

open Finset Behrend Real Filter NumberField ClassGroup NeZero _root_.New.QuadField

/-- A sphere is strictly convex: if three integer vectors of equal squared length satisfy
`(α + α') v = α u + α' w` with `α, α' > 0`, they are equal. -/
lemma eq_of_add_mul_eq_of_sum_sq_eq {ι : Type*} [Fintype ι] {α α' : ℕ} {u v w : ι → ℕ}
    (hα : 0 < α) (hα' : 0 < α') (h_coord : ∀ l : ι, ((α : ℤ) + α') * v l = α * u l + α' * w l)
    (huv_sq : ∑ l : ι, u l ^ 2 = ∑ l : ι, v l ^ 2)
    (hvw_sq : ∑ l : ι, v l ^ 2 = ∑ l : ι, w l ^ 2) : u = v ∧ v = w := by
  -- the three squared lengths agree, so `α α' ∑ (u l - w l) ^ 2 = 0`
  have h_sq : ∑ l, (α * α' : ℤ) * (u l - w l : ℤ) ^ 2 = 0 := by
    zify at huv_sq hvw_sq
    calc _ = ∑ l, ((α + α') * (α * (u l : ℤ) ^ 2 + α' * (w l : ℤ) ^ 2) -
            ((α + α') * v l) ^ 2) := sum_congr rfl fun l _ ↦ by grind [h_coord l]
      _ = 0 := by
          simp only [mul_pow, sum_sub_distrib, sum_add_distrib, ← mul_sum, huv_sq, ← hvw_sq]
          ring
  obtain rfl : u = w := funext fun l ↦ by
    simpa [hα.ne', hα'.ne', sub_eq_zero] using
      (sum_eq_zero_iff_of_nonneg fun l _ ↦ by positivity).1 h_sq l (mem_univ l)
  have h_eq : u = v := funext fun l ↦ by nlinarith [h_coord l]
  exact ⟨h_eq, h_eq.symm⟩

/-- **Behrend's sets.** If `0 < L` and `(L H) ^ n ≤ o`, there is a set `S` of at least
`H ^ n / (n H ^ 2)` integers in `[0, o)` such that a congruence `(α + α') e₂ ≡ α e₁ + α' e₃`
modulo `o`, with `e₁, e₂, e₃ ∈ S`, `α, α' > 0` and `α + α' ≤ L`, forces `e₁ = e₂ = e₃`. -/
lemma exists_three_term_free {n H L o : ℕ} (hL : 0 < L) (ho : (L * H) ^ n ≤ o) :
    ∃ S : Finset ℕ,
      (∀ e ∈ S, e < o) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #S ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ α α' : ℕ, 0 < α → 0 < α' → α + α' ≤ L →
        (α + α') * e₂ ≡ α * e₁ + α' * e₃ [MOD o] → e₁ = e₂ ∧ e₂ = e₃ := by
  -- Take the integers whose digits in base `L * H` form a vector on a large sphere in
  -- `{0, …, H - 1} ^ n`. A congruence between three of them is an equation between digit vectors,
  -- which makes one a mean of the other two; on a sphere this forces equality.
  obtain ⟨k, hk⟩ := exists_large_sphere n H
  -- `map (L * H) v` is the number with digits `v` in base `L * H`
  have h_lt (v : Fin n → ℕ) (hv : ∀ l : Fin n, v l < L * H) : map (L * H) v < o :=
    calc ∑ l : Fin n, v l * (L * H) ^ (l : ℕ) < (L * H) ^ n :=
          (finFunctionFinEquiv fun l : Fin n ↦ ⟨v l, hv l⟩).isLt
      _ ≤ o := ho
  have h_sphere {v : Fin n → ℕ} :
      v ∈ sphere n H k ↔ (∀ l : Fin n, v l < H) ∧ ∑ l : Fin n, v l ^ 2 = k := by
    simp [sphere, Behrend.mem_box]
  have h_digit (v : Fin n → ℕ) (hv : v ∈ sphere n H k) (l : Fin n) : v l < L * H :=
    ((h_sphere.1 hv).1 l).trans_le (Nat.le_mul_of_pos_left H hL)
  refine ⟨(sphere n H k).image (map (L * H)), forall_mem_image.2 fun v hv ↦ h_lt v (h_digit v hv),
    by simpa [card_image_of_injOn (map_injOn.mono (s₁ := (sphere n H k : Set (Fin n → ℕ)))
      fun v hv ↦ h_digit v (Finset.mem_coe.1 hv))] using hk, ?_⟩
  simp only [forall_mem_image, h_sphere]
  rintro u ⟨hu, hu_sq⟩ v ⟨hv, hv_sq⟩ w ⟨hw, hw_sq⟩ α α' hα hα' h_sum h_cong
  -- both sides of the congruence have digits below `L * H`, so they are equal digit by digit
  have h_left (l : Fin n) : ((α + α') • v) l < L * H :=
    show (α + α') * v l < L * H by nlinarith [hv l]
  have h_right (l : Fin n) : (α • u + α' • w) l < L * H :=
    show α * u l + α' * w l < L * H by nlinarith [hu l, hw l]
  have h_mean : (α + α') • v = α • u + α' • w := by
    refine map_injOn h_left h_right (Nat.ModEq.eq_of_lt_of_lt ?_ (h_lt _ h_left) (h_lt _ h_right))
    simpa only [map_add, map_nsmul, smul_eq_mul] using h_cong
  exact (eq_of_add_mul_eq_of_sum_sq_eq hα hα' (fun l ↦ mod_cast congrFun h_mean l)
    (hu_sq.trans hv_sq.symm) (hv_sq.trans hw_sq.symm)).imp (congrArg _) (congrArg _)

/-- `3 * l₀ s * P.q₀ + 1` is coprime to `P.q₁ s = P.q₀ * (3 * l₀ s * 2 ^ s)`. -/
lemma Parameters.coprime_behrendGen_q₁ (P : Parameters) (s : ℕ) :
    Nat.Coprime (3 * l₀ s * P.q₀ + 1) (P.q₁ s) := by
  rw [Parameters.q₁, towerDeg_eq]
  have hcop : Nat.Coprime (3 * l₀ s * P.q₀ + 1) (3 * l₀ s * P.q₀) := by simp
  have hq₀ : Nat.Coprime (3 * l₀ s * P.q₀ + 1) P.q₀ :=
    hcop.coprime_dvd_right (dvd_mul_left P.q₀ (3 * l₀ s))
  have h3 : Nat.Coprime (3 * l₀ s * P.q₀ + 1) (3 * l₀ s) :=
    hcop.coprime_dvd_right (dvd_mul_right (3 * l₀ s) P.q₀)
  have h2 : Nat.Coprime (3 * l₀ s * P.q₀ + 1) 2 :=
    hq₀.coprime_dvd_right ((by norm_num : 2 ∣ 18480).trans P.dvd_q₀)
  exact hq₀.mul_right (h3.mul_right (h2.pow_right s))

/-- The element `g = 1 + 3 l₀ q₀` in `(ℤ/q₁)ˣ`, where `q₀ = P.q₀` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)`,
has order `2 ^ s` modulo some power `2 ^ (s + v)` that divides `q₁`. -/
lemma Parameters.exists_orderOf_unitsMap_eq (P : Parameters) (s : ℕ) :
    ∃ (v : ℕ) (hv : 2 ^ (s + v) ∣ P.q₁ s),
      orderOf (ZMod.unitsMap hv
        (ZMod.unitOfCoprime (3 * l₀ s * P.q₀ + 1) (P.coprime_behrendGen_q₁ s))) = 2 ^ s := by
  -- Write `q₀ = 2 ^ v u` with `u` odd and `v ≥ 2`; then `g = 1 + 2 ^ v (3 l₀ u)`.
  obtain ⟨v, u, hu, hq₀⟩ : ∃ v u : ℕ, Odd u ∧ P.q₀ = 2 ^ v * u :=
    Nat.exists_eq_two_pow_mul_odd (ne P.q₀)
  have h_four : 2 ^ 2 ∣ 2 ^ v * u := (Nat.dvd_trans (by norm_num) P.dvd_q₀).trans hq₀.dvd
  have h_two_le : 2 ≤ v := (Nat.pow_dvd_pow_iff_le_right one_lt_two).1
    ((hu.coprime_two_left.pow_left 2).dvd_of_dvd_mul_right h_four)
  set a : ℕ := 3 * l₀ s * u with ha
  have ha_odd : Odd a := by simp [ha, l₀, Nat.odd_mul, Nat.odd_pow_iff, hu, Nat.odd_iff.2]
  have h_order : orderOf (1 + 2 ^ v * (a : ℤ) : ZMod (2 ^ (s + v))) = 2 ^ s :=
    ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two v (by omega) a
      (mod_cast ha_odd.not_two_dvd_nat) s
  have hv : 2 ^ (s + v) ∣ P.q₁ s := ⟨a, by grind [towerDeg_eq]⟩
  refine ⟨v, hv, ?_⟩
  rw [← orderOf_units, ← h_order]
  congr 1
  change ZMod.castHom hv (ZMod (2 ^ (s + v)))
    ((ZMod.unitOfCoprime (3 * l₀ s * P.q₀ + 1) (P.coprime_behrendGen_q₁ s) : (ZMod (P.q₁ s))ˣ) :
      ZMod (P.q₁ s)) = _
  rw [ZMod.coe_unitOfCoprime, map_natCast, hq₀, ha]
  push_cast
  ring_nf

/-- Let `y ∈ (ℤ/q₁)ˣ` have class `± ℓ ^ i` modulo the part of `q₁` prime to the prime `ℓ`.
Then the square of its class modulo every divisor of `q₁` prime to `ℓ` is `ℓ ^ (2 i)`. -/
lemma unitsMap_sq_eq {q₁ ℓ i q : ℕ} (hℓ : ℓ.Prime) {y : (ZMod q₁)ˣ} {ε : ℤˣ}
    (hy : (ZMod.unitsMap (Nat.ordCompl_dvd q₁ ℓ) y).val = (ε : ℤ) * ℓ ^ i) (hq : q ∣ q₁)
    (h_coprime : ℓ.Coprime q) : (ZMod.unitsMap hq y).val ^ 2 = (ℓ : ZMod q) ^ (2 * i) := by
  have h_dvd : q ∣ ordCompl[ℓ] q₁ :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hq (hℓ.coprime_iff_not_dvd.1 h_coprime)
  have h_val : (ZMod.unitsMap hq y).val =
      ZMod.castHom h_dvd (ZMod q) (ZMod.unitsMap (Nat.ordCompl_dvd q₁ ℓ) y).val := by
    rw [← ZMod.unitsMap_comp h_dvd (Nat.ordCompl_dvd q₁ ℓ)]
    simp [ZMod.unitsMap_def]
  rw [h_val, hy, map_mul, map_pow, map_intCast, map_natCast, mul_pow, ← Int.cast_pow,
    Int.isUnit_sq ε.isUnit, Int.cast_one, one_mul, ← pow_mul']

/-- In a commutative group, `(g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b` forces
`(a + b) e₂ ≡ a e₁ + b e₃` modulo the order of `g`. -/
lemma modEq_orderOf_of_div_pow_eq {G : Type*} [CommGroup G] {g : G} {e₁ e₂ e₃ a b : ℕ}
    (h_eq : (g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b) :
    (a + b) * e₂ ≡ a * e₁ + b * e₃ [MOD orderOf g] := by
  refine Nat.ModEq.add_right_cancel' (e₁ * b) (pow_eq_pow_iff_modEq.1 ?_)
  rw [div_pow, div_pow, div_eq_div_iff_mul_eq_mul] at h_eq
  calc g ^ ((a + b) * e₂ + e₁ * b) = g ^ (e₃ * b + e₁ * (a + b)) := by
        simpa only [← pow_mul, ← pow_add, mul_comm e₂] using h_eq
    _ = g ^ (a * e₁ + b * e₃ + e₁ * b) := by ring_nf

/-- If `(2 l₀ H) ^ n ≤ 2 ^ s` and `2 l₀ (L + 1) < 2 ^ s`, there is a subset `T ⊆ P.cPlaces s` of
at least `H ^ n / (n H ^ 2)` places that is sparse for the primes `ℓ ≤ L`. -/
lemma Parameters.exists_large_isSparse (P : Parameters) {s n H L : ℕ}
    (h_room : (2 * l₀ s * H) ^ n ≤ 2 ^ s) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      T ⊆ P.cPlaces s ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #T ∧
      P.IsSparse s L T := by
  -- Work in `(ZMod (P.q₁ s))ˣ` with `g = 1 + 3 l₀ q₀`, `u e = -g ^ e`, and lift to `P.cPlaces s`
  -- via `P.cPlacesEquivUnitsNegOne s`.
  let g : (ZMod (P.q₁ s))ˣ := ZMod.unitOfCoprime (3 * l₀ s * P.q₀ + 1) (P.coprime_behrendGen_q₁ s)
  obtain ⟨v, hv, h_order_g⟩ := P.exists_orderOf_unitsMap_eq s
  let ψ : (ZMod (P.q₁ s))ˣ →* (ZMod (2 ^ (s + v)))ˣ := ZMod.unitsMap hv
  obtain ⟨S, h_lt, h_card, h_free⟩ := exists_three_term_free (o := orderOf (ψ g))
    (by linarith [mul_lt_l₀ s]) (h_room.trans h_order_g.ge)
  let u (e : ℕ) : (ZMod (P.q₁ s))ˣ := -1 * g ^ e
  have hu_class {q : ℕ} (hq : q ∣ P.q₁ s) (hq' : q ∣ 3 * l₀ s * P.q₀) (e : ℕ) :
      ZMod.unitsMap hq (u e) = -1 := by
    rw [Units.ext_iff, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    have hg_val : (ZMod.unitsMap hq g : ZMod q) = 1 := by
      change ZMod.castHom hq (ZMod q) (g : ZMod (P.q₁ s)) = 1
      simp only [g, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one]
      rw [map_add, map_natCast, map_one, (ZMod.natCast_eq_zero_iff _ q).2 hq', zero_add]
    have hneg_val : (ZMod.unitsMap hq (-1) : ZMod q) = -1 := by
      change ZMod.castHom hq (ZMod q) ((-1 : (ZMod (P.q₁ s))ˣ) : ZMod (P.q₁ s)) = -1
      rw [Units.val_neg, Units.val_one, map_neg, map_one]
    rw [hneg_val, hg_val, one_pow, mul_one]
  let place (e : ℕ) : P.Φ s :=
    ((P.cPlacesEquivUnitsNegOne s).symm ⟨u e, hu_class _ (dvd_mul_left P.q₀ (3 * l₀ s)) e⟩).1
  have hplace_mem (e : ℕ) : place e ∈ P.cPlaces s :=
    ((P.cPlacesEquivUnitsNegOne s).symm ⟨u e, hu_class _ (dvd_mul_left P.q₀ (3 * l₀ s)) e⟩).2
  have hres_place (e : ℕ) : P.resCyclo s (place e) = u e := by
    have h := (P.cPlacesEquivUnitsNegOne s).apply_symm_apply
      ⟨u e, hu_class _ (dvd_mul_left P.q₀ (3 * l₀ s)) e⟩
    exact congrArg Subtype.val h
  have h_inj : Set.InjOn place S := fun e he e' he' h ↦ by
    have hu_eq : u e = u e' := by rw [← hres_place e, ← hres_place e', h]
    exact pow_injOn_Iio_orderOf (x := ψ g) (h_lt e he) (h_lt e' he')
      (by simpa only [map_pow] using congrArg ψ (mul_left_cancel hu_eq))
  refine ⟨S.image place, Finset.image_subset_iff.mpr fun e _ ↦ hplace_mem e,
    by rwa [card_image_of_injOn h_inj], ?_⟩
  rintro ℓ hℓ hℓL i j hi hij hj φ ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h_ratio_i, h_ratio_j⟩
  obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 hσ
  obtain ⟨e₂, he₂, rfl⟩ := mem_image.1 hτ
  obtain ⟨e₃, he₃, rfl⟩ := mem_image.1 hρ
  have hφ_div (a b : ℕ) : φ (place a) * (φ (place b))⁻¹ =
      ZMod.unitsMap (Nat.ordCompl_dvd (P.q₁ s) ℓ) (u a / u b) := by
    simp only [φ, Parameters.resCycloMod, hres_place, div_eq_mul_inv, map_mul, map_inv]
  rw [hφ_div e₂ e₁] at h_ratio_i
  rw [hφ_div e₃ e₁] at h_ratio_j
  obtain rfl | h_odd := hℓ.eq_two_or_odd'
  · -- `ℓ = 2`: modulo `3 l₀ = 3 ^ c` the ratio is `1`, so `4 ^ i ≡ 1`; but `4` has order `l₀ > i`
    set c : ℕ := Nat.log 3 s + 5
    have h_dvd : 3 ^ c ∣ P.q₁ s := Dvd.dvd.mul_left (dvd_mul_right ..) P.q₀
    have h_dvd' : 3 ^ c ∣ 3 * l₀ s * P.q₀ := ⟨P.q₀, by rw [l₀, ← pow_succ']⟩
    have h_four : (1 + 3 : ZMod (3 ^ c)) ^ i = 1 := by
      have h_sq := unitsMap_sq_eq hℓ h_ratio_i h_dvd (.pow_right c (by norm_num))
      norm_num [map_div, hu_class h_dvd h_dvd', pow_mul] at h_sq ⊢
      exact h_sq.symm
    have h_order : orderOf (1 + 3 : ZMod (3 ^ c)) = l₀ s :=
      ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) _
    linarith [orderOf_le_of_pow_eq_one hi h_four]
  · -- `ℓ` odd: modulo `2 ^ (s + v)`, the `2 j`-th power of the first ratio and the `2 i`-th
    -- power of the second are both `ℓ ^ (2 i j)`
    have h_coprime_two (k : ℕ) : ℓ.Coprime (2 ^ k) := .pow_right _ (by simpa using h_odd)
    have h_sq_i : (ψ (u e₂ / u e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * i) :=
      unitsMap_sq_eq hℓ h_ratio_i hv (h_coprime_two _)
    have h_sq_j : (ψ (u e₃ / u e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * j) :=
      unitsMap_sq_eq hℓ h_ratio_j hv (h_coprime_two _)
    have h_rel : ψ (u e₂ / u e₁) ^ (2 * j) = ψ (u e₃ / u e₁) ^ (2 * i) := by
      simp only [Units.ext_iff, Units.val_pow_eq_pow_val, pow_mul _ 2, h_sq_i, h_sq_j]
      ring
    -- compare exponents of `g`: `2 j e₂ ≡ 2 (j - i) e₁ + 2 i e₃`
    obtain ⟨a, ha, rfl⟩ : ∃ a > 0, a + i = j := ⟨j - i, by omega, by omega⟩
    have h_cong : (2 * a + 2 * i) * e₂ ≡ 2 * a * e₁ + 2 * i * e₃ [MOD orderOf (ψ g)] := by
      have h_ψ (e : ℕ) : ψ (u e / u e₁) = ψ g ^ e / ψ g ^ e₁ := by
        simp only [u, mul_div_mul_left_eq_div, map_div, map_pow]
      exact modEq_orderOf_of_div_pow_eq (by rwa [← h_ψ e₂, ← h_ψ e₃, ← mul_add])
    obtain ⟨rfl, -⟩ : e₁ = e₂ ∧ e₂ = e₃ :=
      h_free e₁ he₁ e₂ he₂ e₃ he₃ (2 * a) (2 * i) (by omega) (by omega) (by omega) h_cong
    -- so `2 ^ (s + 1) ∣ ℓ ^ (2 i) - 1`, and the order of `ℓ` is too large for that
    have h_pow : (ℓ : ZMod (2 ^ (s + 1))) ^ (2 * i) = 1 := by
      simpa using (unitsMap_sq_eq hℓ h_ratio_i P.two_pow_dvd_q₁ (h_coprime_two _)).symm
    have h_order : 2 ^ s ≤ (ℓ + 1) * (2 * i) :=
      two_pow_le_of_pow_eq_one (q := ℓ) hℓ.one_lt (by omega) (by simpa using h_pow)
    have h_small : (ℓ + 1) * (2 * i) ≤ (L + 1) * (2 * l₀ s) := Nat.mul_le_mul (by omega) (by omega)
    linarith only [h_order, h_small, hL]

/-- **A large sparse set of places.** Let `0 < n`, `1 ≤ W ≤ 2 ^ s ≤ W ^ n`, `(2 l₀) ^ n ≤ W`,
`3 l₀ n 2 ^ n ≤ W ^ 3` and `2 l₀ (L + 1) < 2 ^ s`. There is a subset `T ⊆ P.cPlaces s` of at least
`towerDeg s / W ^ 6` places that is sparse for the primes `ℓ ≤ L`. -/
lemma Parameters.exists_isSparse (P : Parameters) {s n L : ℕ} {W : ℝ} (hn : 0 < n) (hW : 1 ≤ W)
    (h_lower : W ≤ 2 ^ s) (h_upper : 2 ^ s ≤ W ^ n) (h_room : (2 * l₀ s) ^ n ≤ W)
    (h_count : 3 * l₀ s * n * 2 ^ n ≤ W ^ 3) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      T ⊆ P.cPlaces s ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s L T := by
  have hW_pos : 0 < W := one_pos.trans_le hW
  -- the side `H = 2 ^ k` of Behrend's cube has `H ^ n ≤ 2 ^ s / W < (2 H) ^ n`, so `H ≤ W`
  obtain ⟨k, hk_lower, hk_upper⟩ :
      ∃ k : ℕ, (2 ^ n) ^ k ≤ 2 ^ s / W ∧ 2 ^ s / W < (2 ^ n) ^ (k + 1) :=
    exists_nat_pow_near ((one_le_div hW_pos).2 h_lower) (one_lt_pow₀ one_lt_two hn.ne')
  rw [pow_right_comm, le_div_iff₀ hW_pos] at hk_lower
  rw [pow_right_comm, div_lt_iff₀ hW_pos, pow_succ', mul_pow] at hk_upper
  have hH : 2 ^ k ≤ W :=
    le_of_pow_le_pow_left₀ hn.ne' hW_pos.le (by grw [← h_upper, ← hk_lower, ← hW, mul_one])
  have h_fit : (2 * l₀ s * 2 ^ k) ^ n ≤ 2 ^ s := by
    rify
    grw [mul_pow _ (2 ^ k), h_room, ← hk_lower, mul_comm]
  obtain ⟨T, h_sub, h_card, h_sparse⟩ := P.exists_large_isSparse h_fit hL
  refine ⟨T, h_sub, ?_, h_sparse⟩
  push_cast at h_card
  calc (towerDeg s : ℝ) = 3 * l₀ s * 2 ^ s := by simp [towerDeg_eq]
    _ ≤ 3 * l₀ s * (2 ^ n * (2 ^ k) ^ n * W) := by grw [hk_upper]
    _ = (2 ^ k) ^ n / (n * (2 ^ k) ^ 2) * (3 * l₀ s * n * 2 ^ n * W * (2 ^ k) ^ 2) := by field
    _ ≤ #T * (W ^ 3 * W * W ^ 2) := by gcongr
    _ = #T * W ^ 6 := by ring

/-- For `1 < q` and `1 < z`, the least power of `q` that is at least `z` is some `q ^ (e + 1)` with
`q ^ e < z`. -/
lemma exists_isLeast_pow {q : ℕ} {z : ℝ} (hq : 1 < q) (hz : 1 < z) :
    ∃ e : ℕ, IsLeast {n : ℕ | (∃ j : ℕ, n = q ^ j) ∧ z ≤ n} (q ^ (e + 1)) ∧ (q : ℝ) ^ e < z := by
  have h_exists : ∃ j : ℕ, z ≤ (q : ℝ) ^ j :=
    (pow_unbounded_of_one_lt z (mod_cast hq)).imp fun _ ↦ le_of_lt
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find h_exists) (by simpa using hz)
  have h_le : z ≤ (q : ℝ) ^ (e + 1) := by simpa [he] using Nat.find_spec h_exists
  refine ⟨e, ⟨⟨⟨_, rfl⟩, mod_cast h_le⟩, ?_⟩, not_le.1 (Nat.find_min h_exists (by omega))⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact Nat.pow_le_pow_right hq.le (he.ge.trans (Nat.find_min' h_exists (mod_cast hj)))

/-- The ranks at `x = exp y`, `y ≥ 2`. The least power `m` of `2` with `m ≥ √x` is at most `2 √x`,
and the least power `r` of `3` with `r ≥ x⁵` is at most `3 x⁵`. Both have a positive exponent, and
for `m = 2 ^ (e + 1)` the exponent `s = 22 (e + 1)` is at most `32 log x`. -/
lemma exists_isLeast_two_pow_three_pow {y : ℝ} (hy : 2 ≤ y) :
    ∃ m r s : ℕ,
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ exp (y / 2) ≤ n} m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ exp (5 * y) ≤ n} r ∧
      m ≤ 2 * exp (y / 2) ∧
      r ≤ 3 * exp (5 * y) ∧
      (∃ e : ℕ, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22) ∧
      (∃ e : ℕ, r = 3 ^ (e + 1)) ∧
      s ≤ 32 * y := by
  obtain ⟨a, hm, hm_pred_lt : ((2 : ℕ) : ℝ) ^ a < exp (y / 2)⟩ :=
    exists_isLeast_pow (z := exp (y / 2)) one_lt_two (Real.one_lt_exp_iff.2 (by linarith))
  obtain ⟨c, hr, hr_pred_lt : ((3 : ℕ) : ℝ) ^ c < exp (5 * y)⟩ :=
    exists_isLeast_pow (q := 3) (z := exp (5 * y)) (by simp) (Real.one_lt_exp_iff.2 (by linarith))
  refine ⟨2 ^ (a + 1), 3 ^ (c + 1), (a + 1) * 22, hm, hr, by simpa [pow_succ'] using hm_pred_lt.le,
    by simpa [pow_succ'] using hr_pred_lt.le, ⟨a, rfl, rfl⟩, ⟨c, rfl⟩, ?_⟩
  -- `a log 2 < y / 2` and `2 ≤ y`
  rw [← log_lt_iff_lt_exp (by positivity), log_pow, Nat.cast_ofNat] at hm_pred_lt
  push_cast
  nlinarith [log_two_gt_d9]

/-- The inequality `2 l₀ (k t + 1) < 2 ^ s` for `k = r + 1 - m`, `t = 5 r` and
`l₀ = 3 ^ (⌊log₃ s⌋ + 4)`, the bound on the exponents in `Parameters.IsSparse`. It holds when
`0 < y`, `10⁶ y ≤ exp y`, `exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`, `2 ^ s = m ^ 22` and
`l₀ ≤ 2592 y`. -/
lemma mul_rank_lt_two_pow {y : ℝ} {m r s : ℕ} (hy : 0 < y) (h_large : 1e6 * y ≤ exp y)
    (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hl : l₀ s ≤ 2592 * y) : 2 * l₀ s * ((r + 1 - m) * (5 * r) + 1) < 2 ^ s := by
  have h_rank : (((r + 1 - m) * (5 * r) + 1 : ℕ) : ℝ) ≤ 46 * exp (5 * y) ^ 2 := by
    have hm_pos : 0 < m := mod_cast (exp_pos _).trans_le hm
    grw [show r + 1 - m ≤ r by omega]
    push_cast
    grw [hr, hr]
    linarith only [one_le_pow₀ (n := 2) (one_le_exp (x := 5 * y) (by positivity))]
  rw [h_pow, ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc _ ≤ 2 * (2592 * y) * (46 * exp (5 * y) ^ 2) := by grw [h_rank, hl, Nat.cast_ofNat]
    _ < 1e6 * y * exp (5 * y) ^ 2 := by linarith [mul_pos hy (pow_pos (exp_pos (5 * y)) 2)]
    _ ≤ exp y * exp (5 * y) ^ 2 := by gcongr
    _ = exp (y / 2) ^ 22 := by
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
      ring_nf
    _ ≤ m ^ 22 := by gcongr

/-- The modulus `q₂² = (d * q₀ ^ (s + 6)) ^ 2` is at most `W ^ n` if `2 ≤ y`, `0 < W`,
`s ≤ 32 y`, `d ≤ exp (4 y)`, and `(8 + 70 q₀) y ≤ n log W`. -/
lemma Parameters.q₂_sq_le (P : Parameters) {s n : ℕ} {y W : ℝ} (hy : 2 ≤ y) (hW : 0 < W)
    (hs : s ≤ 32 * y) (hd : (P.d : ℝ) ≤ exp (4 * y))
    (hn : (8 + 70 * P.q₀) * y ≤ n * log W) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n := by
  have hq₀_pos : (0 : ℝ) < P.q₀ := mod_cast NeZero.pos P.q₀
  have hd_pos : (0 : ℝ) < P.d := mod_cast P.d_prime.pos
  have hlog_d : log (P.d : ℝ) ≤ 4 * y := (log_le_iff_le_exp hd_pos).2 hd
  have hlog_q₀ : log (P.q₀ : ℝ) ≤ P.q₀ := log_le_self hq₀_pos.le
  rw [Parameters.q₂, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  refine pow_le_of_le_log hW ?_
  rw [log_pow, log_mul hd_pos.ne' (pow_ne_zero _ hq₀_pos.ne'), log_pow]
  push_cast
  have h_s6 : ((s : ℝ) + 6) * log (P.q₀ : ℝ) ≤ 35 * (P.q₀ : ℝ) * y := by
    have hs6 : (s : ℝ) + 6 ≤ 35 * y := by linarith
    calc ((s : ℝ) + 6) * log (P.q₀ : ℝ)
        ≤ (35 * y) * (P.q₀ : ℝ) :=
          mul_le_mul hs6 hlog_q₀ (log_nonneg (mod_cast NeZero.one_le)) (by linarith)
      _ = 35 * (P.q₀ : ℝ) * y := by ring
  linarith

/-- For `0 ≤ W`, the logarithm of the integer `⌊exp W⌋` lies in `[W - 1, W]`. -/
lemma log_floor_exp_mem_Icc {W : ℝ} (hW : 0 ≤ W) : log ⌊exp W⌋₊ ∈ Set.Icc (W - 1) W := by
  have h_one : (1 : ℝ) ≤ ⌊exp W⌋₊ := mod_cast Nat.floor_pos.2 (one_le_exp hW)
  rw [Set.mem_Icc, le_log_iff_exp_le (by linarith), log_le_iff_le_exp (by linarith), exp_sub,
    div_le_iff₀ (exp_pos 1)]
  -- `exp W ≤ ⌊exp W⌋ e`, since `exp W < ⌊exp W⌋ + 1 ≤ 2 ⌊exp W⌋` and `2 ≤ e`
  exact ⟨by nlinarith [Nat.lt_floor_add_one (exp W), add_one_le_exp 1], Nat.floor_le (exp_pos W).le⟩

/-- The least multiple of `q` that exceeds `exp U` has logarithm in `[U, U + 1]` if `q ≤ exp U`. -/
lemma exists_isLeast_dvd_and_exp_lt {q : ℕ} {U : ℝ} (hq : 0 < q) (h_le : q ≤ exp U) :
    ∃ b : ℕ, IsLeast {b : ℕ | q ∣ b ∧ exp U < b} b ∧ log b ∈ Set.Icc U (U + 1) := by
  have hq' : (0 : ℝ) < q := mod_cast hq
  have h_lt_iff (c : ℕ) : exp U < (q * c : ℕ) ↔ ⌊exp U / q⌋₊ < c := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀' hq', Nat.cast_mul]
  have h_lt : exp U < (q * (⌊exp U / q⌋₊ + 1) : ℕ) := (h_lt_iff _).2 (Nat.lt_succ_self _)
  refine ⟨_, ⟨⟨dvd_mul_right .., h_lt⟩, ?_⟩, (le_log_iff_exp_le (by positivity)).2 h_lt.le, ?_⟩
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact Nat.mul_le_mul_left q ((h_lt_iff c).1 hc)
  · have h_floor : q * ⌊exp U / q⌋₊ ≤ exp U := (le_div_iff₀' hq').1 (Nat.floor_le (by positivity))
    rw [log_le_iff_le_exp (by positivity), exp_add, Nat.cast_mul, Nat.cast_succ]
    nlinarith [add_one_le_exp 1, exp_pos U]

/-- `W ^ n exp W ≤ exp (W ^ 6)` if `1 ≤ W` and `n + 1 ≤ W`. -/
lemma pow_mul_exp_le_exp_pow_six {n : ℕ} {W : ℝ} (hW : 1 ≤ W) (hn : n + 1 ≤ W) :
    W ^ n * exp W ≤ exp (W ^ 6) :=
  calc W ^ n * exp W ≤ exp W ^ n * exp W := by
        gcongr
        linarith only [add_one_le_exp W]
    _ = exp ((n + 1) * W) := by rw [← exp_natCast_mul, ← exp_add, add_one_mul]
    _ ≤ exp (W ^ 6) := by grw [hn, ← sq, pow_le_pow_right₀ hW (by norm_num : 2 ≤ 6)]

/-- The scale `b`, the least multiple of `q x₁` above `exp (W ^ 6)`, where `x₁ = ⌊exp W⌋` and
`q ≤ W ^ n`: `log b` lies in `[W ^ 6, W ^ 6 + 1]`, and `log log b` in `[6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc {q n : ℕ} {W : ℝ} (hq : 0 < q) (hW : 1 ≤ W)
    (hn : n + 1 ≤ W) (hq_le : q ≤ W ^ n) :
    ∃ b : ℕ, IsLeast {b : ℕ | q * ⌊exp W⌋₊ ∣ b ∧ exp (W ^ 6) < b} b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hW_pow : 1 ≤ W ^ 6 := one_le_pow₀ hW
  have h_step_le : (q * ⌊exp W⌋₊ : ℕ) ≤ exp (W ^ 6) := by
    grw [← pow_mul_exp_le_exp_pow_six hW hn, Nat.cast_mul, hq_le, Nat.floor_le (exp_pos W).le]
  obtain ⟨b, hb, h_lower, h_upper⟩ := exists_isLeast_dvd_and_exp_lt
    (mul_pos hq (Nat.floor_pos.2 (one_le_exp (by linarith)))) h_step_le
  have h_log_pow : log (W ^ 6) = 6 * log W := by simp
  refine ⟨b, hb, ⟨h_lower, h_upper⟩, h_log_pow.ge.trans (log_le_log (by linarith) h_lower), ?_⟩
  rw [← h_log_pow, log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
  nlinarith [add_one_le_exp 1]

/-- Let `2 ≤ y`, `0 < n`, `10⁶ y ≤ W ≤ exp (y / 2) ≤ m`, `r ≤ 3 exp (5 y)`,
`2 ^ s = m ^ 22 ≤ W ^ n`, `s ≤ 32 y`, `(5184 y) ^ n ≤ W` and `7776 y n 2 ^ n ≤ W`. At least
`towerDeg s / W ^ 6` places of class `-1` modulo `q₀` form a set that is sparse for the primes
`ℓ ≤ k t`, where `k = r + 1 - m` and `t = 5 r`: it has no places `σ, τ, ρ` with `τ / σ ≡ ± ℓ ^ i`
and `ρ / σ ≡ ± ℓ ^ j`, `0 < i < j < l₀`, modulo the part of `q₁` prime to `ℓ`
(`Parameters.IsSparse`). -/
lemma Parameters.exists_isSparse_of_ranks (P : Parameters) {m r s n : ℕ} {y W : ℝ} (hy : 2 ≤ y)
    (hn : 0 < n) (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hs : s ≤ 32 * y) (hW : W ≤ exp (y / 2)) (h_upper : 2 ^ s ≤ W ^ n) (h_large : 1e6 * y ≤ W)
    (h_room : (5184 * y) ^ n ≤ W) (h_count : 7776 * y * n * 2 ^ n ≤ W) :
    ∃ T : Finset (P.Φ s), T ⊆ P.cPlaces s ∧
      towerDeg s ≤ #T * W ^ 6 ∧
      P.IsSparse s ((r + 1 - m) * (5 * r)) T := by
  have hW_one : 1 < W := by linarith
  have h_lower : W ≤ 2 ^ s :=
    calc W ≤ m ^ 22 := (hW.trans hm).trans (le_self_pow₀ (by linarith) (by norm_num))
      _ = 2 ^ s := mod_cast h_pow.symm
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h, hW_one.not_ge] at h_lower
  have hl : l₀ s ≤ 2592 * y := by linarith [show (l₀ s : ℝ) ≤ 81 * s from mod_cast l₀_le_mul hs_ne]
  have h_exp : 1e6 * y ≤ exp y := (h_large.trans hW).trans (exp_le_exp.2 (by linarith))
  refine P.exists_isSparse hn hW_one.le h_lower h_upper ?_ ?_
    (mul_rank_lt_two_pow (by linarith) h_exp hm hr h_pow hl)
  · grw [← h_room, hl, ← mul_assoc, show (2 * 2592 : ℝ) = 5184 by norm_num]
  · grw [hl, ← le_self_pow₀ hW_one.le three_ne_zero]
    linarith

/-- For any proposition `p`, the value `if p then b else x * b / x₁` (natural-number division) lies
in `[1, b]` if `1 ≤ x ≤ x₁ ≤ b`. -/
lemma ite_mul_div_mem_Icc {x x₁ b : ℕ} (hx : 1 ≤ x) (hx₁ : x ≤ x₁) (hb : x₁ ≤ b) (p : Prop)
    [Decidable p] : (if p then b else x * b / x₁) ∈ Set.Icc 1 b := by
  split_ifs
  exacts [⟨by omega, le_rfl⟩, ⟨Nat.div_pos (hb.trans (Nat.le_mul_of_pos_left b hx)) (by omega),
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right b hx₁)⟩]

lemma exp_five_mul_log {x : ℝ} (hx : 0 < x) : exp (5 * log x) = x ^ 5 := by
  simpa [exp_log hx] using exp_natCast_mul 5 (log x)

lemma rpow_div_six_pow_six (x : ℕ) (ε : ℝ) : ((x : ℝ) ^ (ε / 6)) ^ 6 = (x : ℝ) ^ ε := by
  simp [← rpow_mul_natCast x.cast_nonneg]

/-! ### Admissible data -/

/-- The admissible data at the integer `x` and the real `W`. The ranks `m`, `r`, the exponent `s`
and the scales `x₁ = ⌊exp W⌋` and `b` are determined by `x` and `W`; the set `T` of `b`-places (the
infinite places of `P.E s` that get the weight `b`), the
primes `p₀ = g 0`, `p₁ = g 1`, `N` and the elements `α`, `β` with `α ᾱ = p₀ p₁` and `β β̄ = N` are
any with the listed properties. -/
structure Parameters.IsAdmissibleData (P : Parameters) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- `m` is the least power of `2` with `m ≥ √x`. -/
  isLeast_m : IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} m
  /-- `r` is the least power of `3` with `r ≥ x⁵`. -/
  isLeast_r : IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} r
  /-- `s = 22 log₂ m`. -/
  two_pow_eq : 2 ^ s = m ^ 22
  /-- `b` is the least multiple of `q₁ x₁` that exceeds `exp (W ^ 6)`. -/
  isLeast_b : IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b
  /-- The `b`-places lie in the conjugate `M''`-fibre `P.cPlaces s`. -/
  bPlaces_subset_cPlaces : T ⊆ P.cPlaces s
  /-- There are at least `towerDeg s / log b` of them. -/
  towerDeg_le : towerDeg s ≤ #T * log b
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse s ((r + 1 - m) * (5 * r)) T
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (g i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`. -/
  levelPrime_modEq_one (i : Fin 2) : g i ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `p₀` and `p₁` split completely in `P.E s`. -/
  levelPrime_splits (i : Fin 2) : IsSplitCompletely (P.E s) (g i)
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : g.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (g i : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11)
  /-- The norm of `α` is `p₀ p₁`. -/
  α_mul_star : α * star α = g 0 * g 1
  /-- The level `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one : N ≡ 1 [MOD P.q₂ s ^ 2]
  /-- `N` splits completely in `P.E s`. -/
  N_splits : IsSplitCompletely (P.E s) N
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, for the weights `b` on `T` and `x b / x₁` elsewhere. -/
  log_N_mem :
    let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
    log N ∈ Set.Icc (P.logLevelMin s m κ (g 0 * g 1) (log b))
      (P.logLevelMin s m κ (g 0 * g 1) (log b) + √(log b))
  /-- `β` times its complex conjugate is `N`. -/
  β_mul_star : β * star β = N

/-- The scalar fields of the admissible data `D` are the given values, with `x₁ = ⌊exp W⌋`. The
arguments are the first of those of `Parameters.IsAdmissibleData`. -/
structure Data.HasFields {P : Parameters} (D : Data P) (x : ℕ) (W : ℝ) (m r s b : ℕ) : Prop where
  /-- The length of the prime sum is `x`. -/
  natX_eq : D.natX = x
  /-- The scale `x₁` is `⌊exp W⌋`. -/
  natX₁_eq : D.natX₁ = ⌊exp W⌋₊
  /-- The scale `D.natB` is `b`. -/
  natB_eq : D.natB = b
  /-- The rank `D.m` is `m`. -/
  m_eq : D.m = m
  /-- The rank `D.r` is `r`. -/
  r_eq : D.r = r
  /-- The exponent of the tower is `s`. -/
  towerExp_eq : D.towerExp = s

/-- `W` is a `d`-uniform large scale for `y = log x` with exponent `n` over fixed `P₀ : FieldData`:
`W` is small against `x = exp y` and large against `P₀.constantBound`, `P₀.degM''`, `n`, `64 y³ + 1`
(so `log x₁ ≥ (log Q)³`), and the Behrend bounds; `n` is so large that `q₂² ≤ W ^ n` whenever
`s ≤ 32 y` and `d ≤ exp (4 y)` (`Parameters.q₂_sq_le`). -/
structure FieldData.IsLargeScale (P₀ : FieldData) (n : ℕ) (y W : ℝ) : Prop where
  /-- `(e W ^ 6) ^ 100 ≤ x`. -/
  log_W_le : 100 * (6 * log W + 1) ≤ y
  /-- `log W` is large against `P₀.constantBound` (`d`-free). -/
  const_le : 1e12 * P₀.constantBound ≤ log W
  /-- `W` is large against `y`. -/
  mul_y_le_W : 2e6 * y ≤ W
  /-- `64 y³ + 1 ≤ W`, ensuring `log x₁ ≥ W - 1 ≥ 64 (log x)³ = (log Q)³` for Lemma 5.1 `(6)`. -/
  cube_le_W : 64 * y ^ 3 + 1 ≤ W
  /-- `W` dominates `[M'' : ℚ]`. -/
  degM''_le_W : (P₀.degM'' : ℝ) ≤ W
  /-- `n` is positive. -/
  n_pos : 0 < n
  /-- `n` is small against `W`. -/
  add_one_le : n + 1 ≤ W
  /-- `n log W` is large against `log q₂²` for `d ≤ exp (4 y)`. -/
  le_mul_log_W : (8 + 70 * P₀.q₀) * y ≤ n * log W
  /-- Room for a set of Behrend's type. -/
  pow_le : (5184 * y) ^ n ≤ W
  /-- The loss in the size of that set. -/
  mul_two_pow_le : 7776 * y * n * 2 ^ n ≤ W

/-- For `0 < ε < 1 / 100` there is an `n` (depending only on `P₀` and `ε`, independent of `d`) such
that `W = x ^ (ε / 6)` is a large scale for `y = log x` at every large integer `x`. -/
lemma FieldData.exists_eventually_isLargeScale (P₀ : FieldData) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∃ n : ℕ, ∀ᶠ x : ℕ in atTop, P₀.IsLargeScale n (log x) ((x : ℝ) ^ (ε / 6)) := by
  have hε_six : 0 < ε / 6 := by positivity
  obtain ⟨n, hn, hn_pos⟩ : ∃ n : ℕ, (8 + 70 * P₀.q₀ : ℝ) < n * (ε / 6) ∧ 0 < n := by
    simpa [div_lt_iff₀ hε_six] using exists_nat_gt ((8 + 70 * P₀.q₀ : ℝ) / (ε / 6) ⊔ 0)
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop hε_six).comp tendsto_natCast_atTop_atTop
  have h_pow_le (c : ℝ) (j : ℕ) : ∀ᶠ x : ℕ in atTop, c * log x ^ j ≤ (x : ℝ) ^ (ε / 6) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop j hε_six).const_mul_left c).eventuallyLE] with x hx
    simpa [abs_of_nonneg (rpow_nonneg x.cast_nonneg _)] using (le_norm_self _).trans hx
  use n
  filter_upwards [eventually_gt_atTop 0, h_pow_le 2e6 1, h_pow_le 65 3, h_pow_le (5184 ^ n) n,
    h_pow_le (7776 * n * 2 ^ n) 1, hW.eventually_ge_atTop (exp (1e12 * P₀.constantBound)),
    hW.eventually_ge_atTop (P₀.degM'' : ℝ), hW.eventually_ge_atTop (n + 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (max 2 (100 / (1 - 100 * ε)))]
    with x hx h_large h_cube h_room h_count h_const h_degM'' hn_le h_log_ge
  have h_small : 100 / (1 - 100 * ε) ≤ log x := (le_max_right _ _).trans h_log_ge
  have h_log_ge2 : 2 ≤ log x := (le_max_left _ _).trans h_log_ge
  have h_log : log ((x : ℝ) ^ (ε / 6)) = ε / 6 * log x := log_rpow (mod_cast hx) _
  have h_cube_le : 64 * log x ^ 3 + 1 ≤ (x : ℝ) ^ (ε / 6) := by
    have h1 : (1 : ℝ) ≤ log x ^ 3 := one_le_pow₀ (by linarith)
    linarith
  exact
    { log_W_le := by linarith only [h_log, (div_le_iff₀ (by linarith)).1 h_small]
      const_le := (le_log_iff_exp_le (by positivity)).2 h_const
      mul_y_le_W := by simpa only [pow_one] using h_large
      cube_le_W := h_cube_le
      degM''_le_W := h_degM''
      n_pos := hn_pos, add_one_le := hn_le
      le_mul_log_W := by grw [h_log, hn, mul_assoc]
      pow_le := by rwa [mul_pow]
      mul_two_pow_le := by linarith only [h_count] }

namespace FieldData.IsLargeScale

variable {P₀ : FieldData} {n s : ℕ} {y W : ℝ}

/-- A large scale `W` (`FieldData.IsLargeScale`) is at least `1`. -/
lemma one_le (h_scale : P₀.IsLargeScale n y W) : 1 ≤ W := by
  linarith only [h_scale.add_one_le, n.cast_nonneg (α := ℝ)]

/-- If `W` is a large scale for `y` (`FieldData.IsLargeScale`), then `100 ≤ y`. -/
lemma hundred_le (h_scale : P₀.IsLargeScale n y W) : 100 ≤ y := by
  linarith only [h_scale.log_W_le, log_nonneg h_scale.one_le]

/-- At a large scale `W`, the modulus `q₂² = P.q₂ s ^ 2` is at most `W ^ n` for `s ≤ 32 y` and
`d ≤ exp (4 y)`. -/
lemma q₂_sq_le (h_scale : P₀.IsLargeScale n y W) {P : Parameters} (hP : P.toFieldData = P₀)
    (hs : s ≤ 32 * y) (hd : (P.d : ℝ) ≤ exp (4 * y)) : (P.q₂ s ^ 2 : ℕ) ≤ W ^ n :=
  P.q₂_sq_le (by linarith [h_scale.hundred_le]) (one_pos.trans_le h_scale.one_le) hs hd
    (by simpa only [hP] using h_scale.le_mul_log_W)

/-- At a large scale `W`, `q₁ d ≤ W ^ n` for `s ≤ 32 y` and `d ≤ exp (4 y)`. -/
lemma q₁_mul_d_le (h_scale : P₀.IsLargeScale n y W) {P : Parameters} (hP : P.toFieldData = P₀)
    (hs : s ≤ 32 * y) (hd : (P.d : ℝ) ≤ exp (4 * y)) :
    (P.q₁ s * P.d : ℕ) ≤ W ^ n := by
  grw [Nat.le_of_dvd (NeZero.pos _) (P.q₁_mul_d_dvd_q₂.pow two_ne_zero), h_scale.q₂_sq_le hP hs hd]

/-- At a large scale `W`, `2 ^ s ≤ W ^ n` for `s ≤ 32 y` and `d ≤ exp (4 y)`. -/
lemma two_pow_le (h_scale : P₀.IsLargeScale n y W) {P : Parameters} (hP : P.toFieldData = P₀)
    (hs : s ≤ 32 * y) (hd : (P.d : ℝ) ≤ exp (4 * y)) : 2 ^ s ≤ W ^ n :=
  (h_scale.q₁_mul_d_le hP hs hd).trans' <| mod_cast Nat.le_of_dvd
    (mul_pos (NeZero.pos _) P.d_prime.pos)
    (((pow_dvd_pow 2 s.le_succ).trans P.two_pow_dvd_q₁).mul_right P.d)

/-- If `s ≤ 32 y`, `d ≤ exp (4 y)`, and `W ^ 6 ≤ L`, then `P.q₁ s * P.d ≤ exp L`. -/
lemma q₁_mul_d_le_exp (h_scale : P₀.IsLargeScale n y W) {P : Parameters} (hP : P.toFieldData = P₀)
    (hs : s ≤ 32 * y) (hd : (P.d : ℝ) ≤ exp (4 * y)) {L : ℝ} (hL : W ^ 6 ≤ L) :
    (P.q₁ s * P.d : ℕ) ≤ exp L := by
  have hW : 0 ≤ W := zero_le_one.trans h_scale.one_le
  grw [h_scale.q₁_mul_d_le hP hs hd, ← hL,
    ← pow_mul_exp_le_exp_pow_six h_scale.one_le h_scale.add_one_le, ← one_le_exp hW, mul_one]

/-- If `s ≤ 32 y`, `d ≤ exp (4 y)`, and `W ^ 6 ≤ L`, then `P.n₀ * P.q₁ s * P.d ≤ exp L`: the factor
`n₀ ≤ P.constantBound` is at most `exp W`. -/
lemma n₀_mul_q₁_mul_d_le_exp (h_scale : P₀.IsLargeScale n y W) {P : Parameters}
    (hP : P.toFieldData = P₀) (hs : s ≤ 32 * y) (hd : (P.d : ℝ) ≤ exp (4 * y)) {L : ℝ}
    (hL : W ^ 6 ≤ L) : (P.n₀ * P.q₁ s * P.d : ℕ) ≤ exp L := by
  have hW : 0 ≤ W := zero_le_one.trans h_scale.one_le
  have hC : P.constantBound ≤ W := by
    have h_const := h_scale.const_le
    rw [← hP, ← P.constantBound_eq] at h_const
    have h_log := Real.log_le_self hW
    by_cases h0 : 0 ≤ P.constantBound
    · nlinarith
    · linarith
  have hn₀ : (P.n₀ : ℝ) ≤ exp W := by linarith [P.n₀_le_constantBound, add_one_le_exp W]
  have h_qd := h_scale.q₁_mul_d_le hP hs hd
  calc ((P.n₀ * P.q₁ s * P.d : ℕ) : ℝ) = P.n₀ * ((P.q₁ s * P.d : ℕ) : ℝ) := by push_cast; ring
    _ ≤ exp W * W ^ n := by gcongr
    _ = W ^ n * exp W := mul_comm _ _
    _ ≤ exp (W ^ 6) := pow_mul_exp_le_exp_pow_six h_scale.one_le h_scale.add_one_le
    _ ≤ exp L := exp_le_exp.2 hL

/-- The least multiple `b` of `P.q₁ s * ⌊exp W⌋` above `exp (W ^ 6)` has `exp (log b) = b`,
`log b ∈ [W ^ 6, W ^ 6 + 1]`, and `log (log b) ∈ [6 log W, 6 log W + 1]`. -/
lemma exists_isLeast_dvd_log_log_mem_Icc (h_scale : P₀.IsLargeScale n y W) {P : Parameters}
    (hP : P.toFieldData = P₀) (hs : s ≤ 32 * y) (hd : (P.d : ℝ) ≤ exp (4 * y)) :
    ∃ b : ℕ, IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b ∧
      exp (log b) = b ∧
      log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hq₁_le : P.q₁ s ≤ W ^ n := by
    grw [Nat.le_mul_of_pos_right (P.q₁ s) P.d_prime.pos, h_scale.q₁_mul_d_le hP hs hd]
  obtain ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, h_log⟩ :=
    New.General.exists_isLeast_dvd_log_log_mem_Icc (NeZero.pos (P.q₁ s)) h_scale.one_le h_scale.add_one_le
      hq₁_le
  exact ⟨b, ⟨⟨hb_dvd, hb_lt⟩, hb_min⟩, exp_log ((exp_pos (W ^ 6)).trans hb_lt), h_log⟩

end FieldData.IsLargeScale

/-- **Admissible data are fields of `Data P`** (`d`-uniform over `P₀ = P.toFieldData`):
given `P₀.IsLargeScale n (log x) W`, `d ∈ [x⁴ / 2, x⁴]`, `|chowlaSelbergConst P.d| ≤ 8 log x`,
and admissible data at `(x, W)`, there exists `D : Data P` with those exact fields,
`W - 1 ≤ D.logX₁`, `64 * log x ^ 3 ≤ D.logX₁`, and `D.logB ∈ [W ^ 6, W ^ 6 + 1]`. -/
lemma Parameters.IsAdmissibleData.exists_hasFields {P : Parameters} {x n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.K} {β : 𝓞 (P.E s)}
    (h_adm : P.IsAdmissibleData x W m r s b T g α N β)
    (h_scale : P.toFieldData.IsLargeScale n (log x) W)
    (hd_le : (P.d : ℝ) ≤ exp (4 * log x))
    (hd_ge : exp (4 * log x) / 2 ≤ (P.d : ℝ))
    (hcs : |chowlaSelbergConst P.d| ≤ 8 * log x) :
    ∃ D : Data P,
      D.HasFields x W m r s b ∧
      W - 1 ≤ D.logX₁ ∧
      64 * log x ^ 3 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hy : 100 ≤ log x := h_scale.hundred_le
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  obtain ⟨m', r', s', hm, hr, hm_upper, hr_upper, ⟨e, hm_pow, hs_eq⟩, hr_pow, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  obtain rfl : m = m' := h_adm.isLeast_m.unique (by simpa [exp_half, exp_log hx_pos] using hm)
  obtain rfl : r = r' := h_adm.isLeast_r.unique (by simpa [exp_five_mul_log hx_pos] using hr)
  obtain rfl : s = s' := Nat.pow_right_injective le_rfl <|
    show 2 ^ s = 2 ^ s' by rw [h_adm.two_pow_eq, hs_eq, pow_mul, ← hm_pow]
  obtain ⟨b', hb, hb_eq, h_log_b, h_log_log_lower, h_log_log_upper⟩ :=
    h_scale.exists_isLeast_dvd_log_log_mem_Icc rfl hs hd_le
  obtain rfl : b = b' := h_adm.isLeast_b.unique hb
  obtain ⟨⟨-, hm_lower : exp (log x / 2) ≤ m⟩, -⟩ := hm
  obtain ⟨⟨-, hr_lower : exp (5 * log x) ≤ r⟩, -⟩ := hr
  obtain ⟨⟨hb_dvd : P.q₁ s * ⌊exp W⌋₊ ∣ b, -⟩, -⟩ := hb
  obtain ⟨hx₁_lower : W - 1 ≤ log ⌊exp W⌋₊, hx₁_upper : log ⌊exp W⌋₊ ≤ W⟩ :=
    log_floor_exp_mem_Icc (zero_le_one.trans hW_one)
  have hb_large : 2e8 * W ≤ log b := by
    nlinarith only [pow_le_pow_right₀ hW_one (by norm_num : 2 ≤ 6), h_log_b.1, h_scale.mul_y_le_W,
      hy]
  have h_log_log : log (log ⌊exp W⌋₊) ≤ log W :=
    log_le_log (by linarith [h_scale.mul_y_le_W]) hx₁_upper
  have h_const_eq : P.constantBound = P.toFieldData.constantBound := P.constantBound_eq
  let D : Data P :=
    { h_adm with
      m, r, towerExp := s, levelPrime := g, N
      natX := x, natX₁ := ⌊exp W⌋₊, natB := b
      logX := log x, logX₁ := log ⌊exp W⌋₊, logB := log b
      bPlaces := T, piMBar := α, piN := β
      levelPrime_prime := h_adm.levelPrime_prime
      levelPrime_modEq_one_q₂_sq := h_adm.levelPrime_modEq_one
      levelPrime_splits := h_adm.levelPrime_splits
      levelPrime_injective := h_adm.levelPrime_injective
      N_modEq_one_q₂_sq := h_adm.N_modEq_one
      N_splits := h_adm.N_splits
      weight τ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
      exp_logX := exp_log hx_pos
      exp_logX₁ := exp_log (mod_cast Nat.floor_pos.2 (one_le_exp (by linarith)))
      exp_logB := hb_eq
      constantBound_le := by linarith [h_scale.const_le, h_const_eq, log_nonneg hW_one]
      mul_log_logB_le_logX := by linarith [h_scale.log_W_le]
      logX_le_logX₁ := by linarith [h_scale.mul_y_le_W]
      logX₁_le_logB := by linarith
      log_logX₁_le_log_logB := by linarith
      m_mem := ⟨hm_lower, hm_upper⟩, r_mem := ⟨hr_lower, hr_upper⟩
      exists_m_eq_two_pow := ⟨e, hm_pow, hs_eq⟩, exists_r_eq_three_pow := hr_pow
      towerExp_le := hs, dvd_natB := hb_dvd, weight_eq _ := rfl
      bPlaces_subset_cPlaces := h_adm.bPlaces_subset_cPlaces
      towerDeg_le_card_bPlaces_mul := h_adm.towerDeg_le
      levelPrime_mem i := by simpa only [hb_eq] using h_adm.levelPrime_mem i
      piMBar_mul_star := h_adm.α_mul_star, piN_mul_star := h_adm.β_mul_star
      d_le := hd_le, d_ge := hd_ge, abs_chowlaSelbergConst_le := hcs }
  have h_fields : D.HasFields x W m r s b := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨D, h_fields, hx₁_lower, by linarith [h_scale.cube_le_W], h_log_b⟩

/-- **Existence of admissible data from dyadic split-prime counts on fixed `P₀.M''`:**
given `h_scale : P₀.IsLargeScale n (log x) W`, `P : Parameters` extending `P₀` with
`d ≤ exp (4 * log x)`, and the dyadic split-prime lower bound for `Y ≥ exp W` at exponent `A₀ = n`,
there exist admissible data at `(x, W)`. -/
lemma FieldData.IsLargeScale.exists_isAdmissibleData {P₀ : FieldData} {P : Parameters}
    {x n : ℕ} {W : ℝ} (h_scale : P₀.IsLargeScale n (log x) W) (hP : P.toFieldData = P₀)
    (hd_le : (P.d : ℝ) ≤ exp (4 * log x))
    (h_dyadic : ∀ Y : ℝ, exp W ≤ Y → ∀ s : ℕ, ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ (log Y) ^ n →
      1 / (32 * (P₀.degM'' : ℝ)) * (Y / (((P.q₂ s ^ 2 : ℕ) : ℝ) * log Y)) ≤
        ((P₀.dyadicSplitPrimes (P.q₂ s ^ 2) Y).card : ℝ)) :
    ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)),
      P.IsAdmissibleData x W m r s b T g α N β := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hW_big : 2e8 ≤ W := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  obtain ⟨m, r, s, hm, hr, -, hr_upper, ⟨e, hm_pow, hs_eq⟩, -, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hP hs hd_le
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  have hm_two : 2 ≤ m := mod_cast (by linarith : (2 : ℝ) ≤ m)
  obtain ⟨T, h_sub_T, h_card, h_sparse⟩ := P.exists_isSparse_of_ranks (by linarith) h_scale.n_pos
    hm_lower hr_upper h_pow hs hW_le h_two_pow (by linarith) h_scale.pow_le h_scale.mul_two_pow_le
  obtain ⟨b, hb, hb_eq, hL, -⟩ := h_scale.exists_isLeast_dvd_log_log_mem_Icc hP hs hd_le
  set L : ℝ := log b
  have hW2_le_W6 : W ^ 2 ≤ W ^ 6 := pow_le_pow_right₀ hW_one (by norm_num)
  have hW_le_W2 : W ≤ W ^ 2 := by nlinarith
  have hL_ge_W6 : W ^ 6 ≤ L := hL.1
  have hL_ge_W : W ≤ L := (hW_le_W2.trans hW2_le_W6).trans hL_ge_W6
  have hL_pos : 0 < L := by linarith
  have hQ_le_Wn : ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ W ^ n := h_scale.q₂_sq_le hP hs hd_le
  have hQ_pos : (0 : ℝ) < (P.q₂ s ^ 2 : ℕ) := mod_cast NeZero.pos (P.q₂ s ^ 2)
  have hdeg_pos : (0 : ℝ) < P₀.degM'' := mod_cast NeZero.pos P₀.degM''
  have hW_le_expW : W ≤ exp W := by linarith [add_one_le_exp W]
  have hWn_le_expW2 : W ^ n ≤ exp (W ^ 2) := by
    calc W ^ n ≤ exp W ^ n := pow_le_pow_left₀ hW_pos.le hW_le_expW n
      _ = exp (n * W) := (exp_natCast_mul n W).symm
      _ ≤ exp (W ^ 2) := exp_le_exp.2 (by nlinarith [h_scale.add_one_le])
  have h32_deg_Q : 32 * (P₀.degM'' : ℝ) * ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ exp (2 * W + W ^ 2) := by
    calc 32 * (P₀.degM'' : ℝ) * ((P.q₂ s ^ 2 : ℕ) : ℝ)
        ≤ W * W * W ^ n := by
          have h32 : (32 : ℝ) ≤ W := by linarith
          have h1 : 32 * (P₀.degM'' : ℝ) ≤ W * W :=
            mul_le_mul h32 h_scale.degM''_le_W hdeg_pos.le hW_pos.le
          exact mul_le_mul h1 hQ_le_Wn hQ_pos.le (by positivity)
      _ ≤ exp W * exp W * exp (W ^ 2) := by
          have h1 : W * W ≤ exp W * exp W :=
            mul_le_mul hW_le_expW hW_le_expW hW_pos.le (exp_pos W).le
          exact mul_le_mul h1 hWn_le_expW2 (pow_nonneg hW_pos.le n) (by positivity)
      _ = exp (2 * W + W ^ 2) := by rw [← exp_add, ← exp_add]; ring_nf
  have hW_W2_le_W6 : 5 * W + W ^ 2 ≤ W ^ 6 := by
    have hW4 : 6 * W ^ 2 ≤ W ^ 6 := by
      have : (6 : ℝ) ≤ W ^ 4 := by
        have h1 : (6 : ℝ) ≤ W := by linarith
        exact h1.trans (le_self_pow₀ hW_one (by norm_num))
      calc 6 * W ^ 2 ≤ W ^ 4 * W ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg W)
        _ = W ^ 6 := by ring
    nlinarith
  -- Step 1: principal-level prime pair `p₀ ≠ p₁ ∈ [b¹⁰, b¹¹]` from dyadic count at `Y₁ = exp (10 L)`
  have hY₁_ge : exp W ≤ exp (10 * L) := exp_le_exp.2 (by linarith)
  have hQ_le_Y₁ : ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ (log (exp (10 * L))) ^ n := by
    rw [log_exp]
    exact hQ_le_Wn.trans (pow_le_pow_left₀ hW_pos.le (by linarith) n)
  have hcount₁_raw := h_dyadic (exp (10 * L)) hY₁_ge s hQ_le_Y₁
  rw [log_exp] at hcount₁_raw
  have h_class_le : (NumberField.classNumber P.K + 1 : ℝ) ≤
      1 / (32 * (P₀.degM'' : ℝ)) * (exp (10 * L) / (((P.q₂ s ^ 2 : ℕ) : ℝ) * (10 * L))) := by
    have h_cn_exp : (NumberField.classNumber P.K + 1 : ℝ) ≤ exp (W + 24 * log x) := by
      have h_d6 : ((P.d : ℝ) ^ 6) ≤ exp (24 * log x) := by
        calc (P.d : ℝ) ^ 6 ≤ exp (4 * log x) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 6
          _ = exp (24 * log x) := by rw [← exp_natCast_mul]; ring_nf
      have h1_le : (1 : ℝ) ≤ exp (24 * log x) := one_le_exp (by linarith)
      have hcn : (NumberField.classNumber P.K : ℝ) ≤ 64 * (P.d : ℝ) ^ 6 := by
        exact_mod_cast P.classNumber_K_le
      calc (NumberField.classNumber P.K + 1 : ℝ)
          ≤ 64 * exp (24 * log x) + 1 := by linarith
        _ ≤ 65 * exp (24 * log x) := by linarith
        _ ≤ W * exp (24 * log x) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
        _ ≤ exp W * exp (24 * log x) :=
            mul_le_mul_of_nonneg_right hW_le_expW (exp_pos _).le
        _ = exp (W + 24 * log x) := (exp_add _ _).symm
    have h10L_exp : 10 * L ≤ exp (W + L) := by
      calc 10 * L ≤ W * exp L :=
            mul_le_mul (by linarith) (by linarith [add_one_le_exp L]) hL_pos.le hW_pos.le
        _ ≤ exp W * exp L := mul_le_mul_of_nonneg_right hW_le_expW (exp_pos L).le
        _ = exp (W + L) := (exp_add _ _).symm
    have hprod_le : (NumberField.classNumber P.K + 1 : ℝ) *
        (32 * (P₀.degM'' : ℝ) * ((P.q₂ s ^ 2 : ℕ) : ℝ) * (10 * L)) ≤ exp (10 * L) := by
      calc (NumberField.classNumber P.K + 1 : ℝ) *
            (32 * (P₀.degM'' : ℝ) * ((P.q₂ s ^ 2 : ℕ) : ℝ) * (10 * L))
          ≤ exp (W + 24 * log x) * (exp (2 * W + W ^ 2) * exp (W + L)) := by
            have h_rhs : 32 * (P₀.degM'' : ℝ) * ((P.q₂ s ^ 2 : ℕ) : ℝ) * (10 * L) ≤
                exp (2 * W + W ^ 2) * exp (W + L) :=
              mul_le_mul h32_deg_Q h10L_exp (by positivity) (exp_pos _).le
            exact mul_le_mul h_cn_exp h_rhs (by positivity) (exp_pos _).le
        _ = exp (4 * W + 24 * log x + W ^ 2 + L) := by rw [← exp_add, ← exp_add]; ring_nf
        _ ≤ exp (10 * L) := exp_le_exp.2 (by linarith)
    have hdenom_pos : 0 < ((P.q₂ s ^ 2 : ℕ) : ℝ) * (10 * L) * (32 * (P₀.degM'' : ℝ)) := by
      positivity
    rw [one_div, inv_mul_eq_div, div_div, le_div_iff₀ hdenom_pos]
    linarith
  have hcount₁ : (NumberField.classNumber P.K + 1 : ℝ) ≤
      ((P.toFieldData.dyadicSplitPrimes (P.q₂ s ^ 2) (exp (10 * L))).card : ℝ) := by
    rw [hP]
    exact h_class_le.trans hcount₁_raw
  obtain ⟨p₀, p₁, α, h_ne, hp₀, hp₁, h_norm⟩ :=
    P.exists_prime_pair_norm_of_dyadic s (by linarith) hcount₁
  have hg : ∀ i : Fin 2, P.IsPrincipalLevelPrime s L (![p₀, p₁] i) :=
    Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
  -- Step 2: weights and level prime `N` from dyadic count at `Y₂ = exp V_N`
  have hx_le : x ≤ ⌊exp W⌋₊ := Nat.le_floor ((log_le_iff_le_exp hx_pos).1 (by linarith))
  have hb_ge : ⌊exp W⌋₊ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) := by
    simpa [hb_eq] using ite_mul_div_mem_Icc (mod_cast hx_pos) hx_le hb_ge (τ ∈ T)
  set V_N : ℝ := P.logLevelMin s m κ (p₀ * p₁) L
  have hVN_mem : V_N ∈ Set.Icc (m * L) (24 * m * L) :=
    P.logLevelMin_mem_Icc hm_two (by linarith) hκ (hp₀.mul_mem_Icc hp₁)
      (h_scale.n₀_mul_q₁_mul_d_le_exp hP hs hd_le hL.1)
  have hVN_ge_2L : 2 * L ≤ V_N := by
    have hm2_real : (2 : ℝ) ≤ m := mod_cast hm_two
    nlinarith [hVN_mem.1]
  have hVN_pos : 0 < V_N := by linarith
  have hY₂_ge : exp W ≤ exp V_N := exp_le_exp.2 (by linarith)
  have hQ_le_Y₂ : ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ (log (exp V_N)) ^ n := by
    rw [log_exp]
    exact hQ_le_Wn.trans (pow_le_pow_left₀ hW_pos.le (by linarith) n)
  have hcount₂_raw := h_dyadic (exp V_N) hY₂_ge s hQ_le_Y₂
  rw [log_exp] at hcount₂_raw
  have h_one_le : (1 : ℝ) ≤
      1 / (32 * (P₀.degM'' : ℝ)) * (exp V_N / (((P.q₂ s ^ 2 : ℕ) : ℝ) * V_N)) := by
    have hVN_exp : V_N ≤ exp (W + V_N / 2) := by
      have hhalf : V_N / 2 ≤ exp (V_N / 2) := by linarith [add_one_le_exp (V_N / 2)]
      calc V_N = 2 * (V_N / 2) := by ring
        _ ≤ W * exp (V_N / 2) := mul_le_mul (by linarith) hhalf (by linarith) hW_pos.le
        _ ≤ exp W * exp (V_N / 2) := mul_le_mul_of_nonneg_right hW_le_expW (exp_pos _).le
        _ = exp (W + V_N / 2) := (exp_add _ _).symm
    have hprod_le : 32 * (P₀.degM'' : ℝ) * ((P.q₂ s ^ 2 : ℕ) : ℝ) * V_N ≤ exp V_N := by
      calc 32 * (P₀.degM'' : ℝ) * ((P.q₂ s ^ 2 : ℕ) : ℝ) * V_N
          ≤ exp (2 * W + W ^ 2) * exp (W + V_N / 2) :=
            mul_le_mul h32_deg_Q hVN_exp hVN_pos.le (exp_pos _).le
        _ = exp (3 * W + W ^ 2 + V_N / 2) := by rw [← exp_add]; ring_nf
        _ ≤ exp V_N := exp_le_exp.2 (by linarith)
    have hdenom_pos : 0 < ((P.q₂ s ^ 2 : ℕ) : ℝ) * V_N * (32 * (P₀.degM'' : ℝ)) := by positivity
    rw [one_div, inv_mul_eq_div, div_div, le_div_iff₀ hdenom_pos, one_mul]
    linarith
  have hcount₂ : (1 : ℝ) ≤
      ((P.toFieldData.dyadicSplitPrimes (P.q₂ s ^ 2) (exp V_N)).card : ℝ) := by
    rw [hP]
    exact h_one_le.trans hcount₂_raw
  obtain ⟨N, β, hN, hN_mod, hN_sp, hN_log, hβ⟩ :=
    P.exists_levelPrime_of_dyadic (by linarith) hcount₂
  exact ⟨m, r, s, b, T, ![p₀, p₁], α, N, β,
    { isLeast_m := by simpa [exp_half, exp_log hx_pos] using hm
      isLeast_r := by simpa [exp_five_mul_log hx_pos] using hr
      two_pow_eq := h_pow, isLeast_b := hb
      bPlaces_subset_cPlaces := h_sub_T, towerDeg_le := by grw [h_card, hL.1]
      sparse := h_sparse
      levelPrime_prime i := (hg i).prime, levelPrime_modEq_one i := (hg i).modEq_one
      levelPrime_splits i := (hg i).splits
      levelPrime_injective := Matrix.injective_pair_iff_ne.2 h_ne
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      α_mul_star := h_norm
      N_prime := hN, N_modEq_one := hN_mod, N_splits := hN_sp
      log_N_mem := hN_log, β_mul_star := hβ }⟩

/-- **`d`-uniform existence of admissible data from a good quadratic prime:**
For any fixed `P₀ : FieldData`, `0 < ε < 1 / 100`, and `c_zf > 0`, there is an explicit threshold
`X₀` depending only on `(P₀, ε, c_zf)` such that for every integer `x ≥ X₀` and every
`P : Parameters` extending `P₀` with `d ∈ [x⁴ / 2, x⁴]`, `|chowlaSelbergConst P.d| ≤ 8 log x`,
and `P₀.LevelPrimeZeroFree P.d c_zf`, there exists `D : Data P` with exact scales `D.natX = x`,
`D.logX₁ ≥ max (x ^ (ε / 6) - 1) (64 * (log x) ^ 3)`, and `D.logB ∈ [x ^ ε, x ^ ε + 1]`. -/
theorem exists_data_of_goodPrime (P₀ : FieldData) {ε c_zf : ℝ}
    (hε : 0 < ε) (hε_lt : ε < 1 / 100) (hc_zf : 0 < c_zf) :
    ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ (P : Parameters), P.toFieldData = P₀ →
        (P.d : ℝ) ≤ exp (4 * log x) →
        exp (4 * log x) / 2 ≤ (P.d : ℝ) →
        |chowlaSelbergConst P.d| ≤ 8 * log x →
        P₀.LevelPrimeZeroFree P.d c_zf →
        ∃ D : Data P,
          D.natX = x ∧
          D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
          IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
          IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
          IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} D.r ∧
          (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
          64 * log x ^ 3 ≤ D.logX₁ ∧
          D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P₀.exists_eventually_isLargeScale hε hε_lt
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (P₀.eventually_card_dyadicSplitPrimes_ge n c_zf hc_zf)
  have hW_exp : Tendsto (fun x : ℕ ↦ exp ((x : ℝ) ^ (ε / 6))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  have h_ev : ∀ᶠ x : ℕ in atTop,
      P₀.IsLargeScale n (log x) ((x : ℝ) ^ (ε / 6)) ∧ Y₀ ≤ exp ((x : ℝ) ^ (ε / 6)) :=
    h_scale.and (hW_exp.eventually_ge_atTop Y₀)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨X₀, fun x hx P hP hd_le hd_ge hcs hzf ↦ ?_⟩
  obtain ⟨h_sc, h_Y₀_le⟩ := hX₀ x hx
  obtain ⟨m, r, s, b, T, g, α, N, β, h_adm⟩ :=
    h_sc.exists_isAdmissibleData hP hd_le fun Y hY s hQ ↦
      hY₀ Y (h_Y₀_le.trans hY) P hP hzf s (by rwa [Real.rpow_natCast])
  obtain ⟨D, h_fields, h_logX₁, h_cube, h_logB⟩ :=
    h_adm.exists_hasFields (by rwa [hP]) hd_le hd_ge hcs
  obtain rfl : D.m = m := h_fields.m_eq
  obtain rfl : D.r = r := h_fields.r_eq
  obtain rfl : D.natB = b := h_fields.natB_eq
  obtain rfl : D.towerExp = s := h_fields.towerExp_eq
  have h_natB : IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB := by
    simpa only [h_fields.natX₁_eq, rpow_div_six_pow_six] using h_adm.isLeast_b
  exact ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, h_natB, h_adm.isLeast_m, h_adm.isLeast_r,
    h_logX₁, h_cube, by simpa only [rpow_div_six_pow_six] using h_logB⟩

end New.General
