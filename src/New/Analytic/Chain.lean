module

public import New.Analytic.Interfaces

/-!
# The Analytic Chain `MainInequalityAnalytic ⟹ OSB` and the Jump Lemma for `Rhit`

Generalizes the chain of `New.Reduction.OneSidedBound` (`Data.primeRemainder_le`,
`eventually_primeRemainder_natCast_le`, `eventually_primeRemainder_le_mul_rpow`) to arbitrary
remainders satisfying `MainInequalityAnalytic` with degree parameter `deg = [M'' : ℚ]` in place of `φ(q₀)`,
together with the elementary jump bound `Rhit_sub_floor_le` for `Rhit F M δ`.

## Main results

* `New.Tower.sum_idealVonMangoldt_le_finrank_mul_vonMangoldt`: push-forward bound
  `Σ_{N𝔞 = n} Λ_M(𝔞) ≤ [M : ℚ] · Λ(n)`.
* `New.Tower.Rhit_sub_floor_le`: `Rhit F M δ y - Rhit F M δ ⌊y⌋₊ ≤ 12 [M : ℚ] / y` for `y ≥ 2`.
* `New.Tower.osb_of_mainInequalityAnalytic`: `MainInequalityAnalytic` + far cut-off decay + floor jump bound implies
  `OSB R (1 / 2)`.

## Relation to the literature

Generalizes `New.Reduction.OneSidedBound` to a totally real base field `F` and finite
extension `M'' / F`.
-/

@[expose] public section

open NumberField Filter Finset Real

namespace New.Tower

/-! ### Push-forward bound for `idealVonMangoldt` and the jump lemma `Rhit_sub_floor_le` -/

/-- Chebyshev's bound with a round constant: `∑_{n ≤ z} Λ(n) ≤ 6 z` for `z ≥ 0`. -/
lemma sum_Icc_vonMangoldt_le_six_mul {z : ℝ} (hz : 0 ≤ z) :
    ∑ n ∈ Icc 0 ⌊z⌋₊, ArithmeticFunction.vonMangoldt n ≤ 6 * z :=
  calc ∑ n ∈ Icc 0 ⌊z⌋₊, ArithmeticFunction.vonMangoldt n
      = Chebyshev.psi z := (Chebyshev.psi_eq_sum_Icc z).symm
    _ ≤ (Real.log 4 + 4) * z := Chebyshev.psi_le_const_mul_self hz
    _ ≤ 6 * z := by gcongr; linarith [log_four_eq, log_two_lt_d9]

/-- Every maximal ideal `P` of `𝓞 M` lies over `(p)` for a rational prime `p`. -/
private lemma exists_prime_liesOver_of_isMaximal (M : Type) [Field M] [NumberField M]
    {P : Ideal (𝓞 M)} (hP : P.IsMaximal) :
    ∃ p : ℕ, p.Prime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hPne : P ≠ ⊥ := isMaximal_ne_bot M hP
  have hP_under_prime : (Ideal.under ℤ P).IsPrime := Ideal.IsPrime.under ℤ P
  have hP_under_ne : Ideal.under ℤ P ≠ ⊥ := by
    intro hbot
    have hnorm_ne : Ideal.absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff).not.2 hPne
    have hmem : (Ideal.absNorm P : 𝓞 M) ∈ P := Ideal.absNorm_mem P
    have hmem_int : (Ideal.absNorm P : ℤ) ∈ Ideal.under ℤ P := by
      change algebraMap ℤ (𝓞 M) (Ideal.absNorm P : ℤ) ∈ P
      simpa using hmem
    rw [hbot, Ideal.mem_bot] at hmem_int
    exact hnorm_ne (Int.natCast_eq_zero.1 hmem_int)
  obtain ⟨p_int, hp_span⟩ := IsPrincipalIdealRing.principal (Ideal.under ℤ P)
  change Ideal.under ℤ P = Ideal.span {p_int} at hp_span
  have hp_int_prime : Prime p_int := by
    have hne : p_int ≠ 0 := by
      intro h0
      rw [h0, Ideal.span_singleton_zero] at hp_span
      exact hP_under_ne hp_span
    have hsp_prime : (Ideal.span {p_int}).IsPrime := hp_span ▸ hP_under_prime
    exact (Ideal.span_singleton_prime hne).1 hsp_prime
  refine ⟨p_int.natAbs, Int.prime_iff_natAbs_prime.1 hp_int_prime, ⟨?_⟩⟩
  rw [hp_span]
  exact (Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs p_int)).symm

/-- Push-forward bound on the ideal von Mangoldt function: for every number field `M` and natural
number `n`, `∑_{N𝔞 = n} Λ_M(𝔞) ≤ [M : ℚ] · Λ(n)`. -/
lemma sum_idealVonMangoldt_le_finrank_mul_vonMangoldt (M : Type) [Field M] [NumberField M]
    (n : ℕ) :
    ∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), idealVonMangoldt M I ≤
      (Module.finrank ℚ M : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  have hfin : {I : Ideal (𝓞 M) | I ≠ ⊥ ∧ Ideal.absNorm I = n}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 M) n).subset fun _ h ↦ h.2
  rw [show (∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), idealVonMangoldt M I) =
      ∑ᶠ I ∈ {I : Ideal (𝓞 M) | I ≠ ⊥ ∧ Ideal.absNorm I = n}, idealVonMangoldt M I from rfl,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  -- Filter to ideals where `idealVonMangoldt M I ≠ 0`.
  set S := hfin.toFinset.filter (fun I ↦ idealVonMangoldt M I ≠ 0)
  have hS_eq : ∑ I ∈ hfin.toFinset, idealVonMangoldt M I = ∑ I ∈ S, idealVonMangoldt M I := by
    rw [Finset.sum_filter_of_ne]
    intro I _ hne
    exact hne
  rw [hS_eq]
  rcases S.eq_empty_or_nonempty with hS_empty | ⟨I₀, hI₀⟩
  · rw [hS_empty, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  -- Since `S` is nonempty, `n` must be a prime power `p ^ m` with `m ≥ 1`.
  have hI₀_mem : I₀ ∈ hfin.toFinset ∧ idealVonMangoldt M I₀ ≠ 0 := Finset.mem_filter.1 hI₀
  have hI₀_norm : Ideal.absNorm I₀ = n := (hfin.mem_toFinset.1 hI₀_mem.1).2
  have hI₀_pow : ∃ (P : Ideal (𝓞 M)) (k : ℕ), P.IsMaximal ∧ 0 < k ∧ I₀ = P ^ k := by
    by_contra hnot
    exact hI₀_mem.2 (by unfold idealVonMangoldt; exact dite_eq_right hnot)
  obtain ⟨P₀, k₀, hP₀, hk₀, rfl⟩ := hI₀_pow
  obtain ⟨p, hp_prime, hP₀_over⟩ := exists_prime_liesOver_of_isMaximal M hP₀
  have : P₀.LiesOver (Ideal.span {(p : ℤ)}) := hP₀_over
  have hn_eq : n = p ^ (P₀.inertiaDeg ℤ * k₀) := by
    rw [← hI₀_norm, map_pow, ← Ideal.pow_inertiaDeg p P₀, ← pow_mul]
  have hf₀_pos : 0 < P₀.inertiaDeg ℤ := Ideal.inertiaDeg_pos P₀ ℤ
  have hΛn : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn_eq, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_pos hf₀_pos hk₀).ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
  -- Every `I ∈ S` is `P ^ k` for a unique maximal ideal `P` lying over `(p)` with `f(P) * k = m`.
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hp_prime.ne_zero)).2
      (Nat.prime_iff_prime_int.1 hp_prime)
  have hfin_over : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)).Finite := by
    refine (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 M)
      (Ideal.absNorm (Ideal.span {(p : 𝓞 M)}))).subset ?_
    rintro Q ⟨_, hQlo⟩
    have hp_mem : (p : 𝓞 M) ∈ Q := by
      have h1 : (p : ℤ) ∈ Ideal.under ℤ Q := by
        rw [← hQlo.over]
        exact Ideal.subset_span (Set.mem_singleton _)
      change algebraMap ℤ (𝓞 M) (p : ℤ) ∈ Q at h1
      simpa using h1
    have hle : Ideal.span {(p : 𝓞 M)} ≤ Q := (Ideal.span_singleton_le_iff_mem Q).2 hp_mem
    have hdvd : Ideal.absNorm Q ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 M)}) :=
      map_dvd Ideal.absNorm (Ideal.dvd_iff_le.2 hle)
    have hne : Ideal.absNorm (Ideal.span {(p : 𝓞 M)}) ≠ 0 := by
      rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.2 hp_prime.ne_zero
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  let _ : Fintype ↑((Ideal.span {(p : ℤ)}).primesOver (𝓞 M)) := hfin_over.fintype
  -- Define the map `I ↦ P` sending `I = P ^ k ∈ S` to its unique prime factor `P` above `(p)`.
  have hS_factor : ∀ I ∈ S, ∃ (P : Ideal (𝓞 M)) (k : ℕ),
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) ∧ P.IsMaximal ∧ 0 < k ∧ I = P ^ k := by
    intro I hI
    have hImem := Finset.mem_filter.1 hI
    have hInorm : Ideal.absNorm I = n := (hfin.mem_toFinset.1 hImem.1).2
    have hIpow : ∃ (P : Ideal (𝓞 M)) (k : ℕ), P.IsMaximal ∧ 0 < k ∧ I = P ^ k := by
      by_contra hnot
      exact hImem.2 (by unfold idealVonMangoldt; exact dite_eq_right hnot)
    obtain ⟨P, k, hP, hk, rfl⟩ := hIpow
    obtain ⟨q, hq_prime, hP_over⟩ := exists_prime_liesOver_of_isMaximal M hP
    have : P.LiesOver (Ideal.span {(q : ℤ)}) := hP_over
    have hqp : q = p := by
      have hpow_eq : q ^ (P.inertiaDeg ℤ * k) = p ^ (P₀.inertiaDeg ℤ * k₀) := by
        rw [← hn_eq, ← hInorm, map_pow, ← Ideal.pow_inertiaDeg q P, ← pow_mul]
      have hq_dvd : q ∣ p ^ (P₀.inertiaDeg ℤ * k₀) := by
        rw [← hpow_eq]
        exact dvd_pow_self q (Nat.mul_pos (Ideal.inertiaDeg_pos P ℤ) hk).ne'
      exact (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).1 (hq_prime.dvd_of_dvd_pow hq_dvd)
    subst hqp
    exact ⟨P, k, ⟨hP.isPrime, hP_over⟩, hP, hk, rfl⟩
  -- Build an injection from `S` into `(Ideal.span {(p : ℤ)}).primesOver (𝓞 M)`.
  let toPrime (I : Ideal (𝓞 M)) : Ideal (𝓞 M) :=
    if hI : I ∈ S then (hS_factor I hI).choose else ⊤
  have htoPrime_mem : ∀ I (hI : I ∈ S),
      toPrime I ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) := fun I hI ↦ by
    simp only [toPrime, dite_eq_left hI]
    exact (hS_factor I hI).choose_spec.choose_spec.1
  have htoPrime_inj : Set.InjOn toPrime (S : Set (Ideal (𝓞 M))) := by
    intro I₁ hI₁ I₂ hI₂ hEq
    simp only [Finset.mem_coe] at hI₁ hI₂
    simp only [toPrime, dite_eq_left hI₁, dite_eq_left hI₂] at hEq
    obtain ⟨k₁, hP₁_over, _, _, hI₁_eq⟩ := (hS_factor I₁ hI₁).choose_spec
    obtain ⟨k₂, _, _, _, hI₂_eq⟩ := (hS_factor I₂ hI₂).choose_spec
    have hN₁ : Ideal.absNorm I₁ = n := (hfin.mem_toFinset.1 (Finset.mem_filter.1 hI₁).1).2
    have hN₂ : Ideal.absNorm I₂ = n := (hfin.mem_toFinset.1 (Finset.mem_filter.1 hI₂).1).2
    have hP₁_gt : 1 < Ideal.absNorm (hS_factor I₁ hI₁).choose := by
      have : (hS_factor I₁ hI₁).choose.IsPrime := hP₁_over.1
      have : (hS_factor I₁ hI₁).choose.LiesOver (Ideal.span {(p : ℤ)}) := hP₁_over.2
      rw [← Ideal.pow_inertiaDeg p (hS_factor I₁ hI₁).choose]
      exact one_lt_pow₀ hp_prime.one_lt (Ideal.inertiaDeg_pos (hS_factor I₁ hI₁).choose ℤ).ne'
    have hpow_eq :
        Ideal.absNorm (hS_factor I₁ hI₁).choose ^ k₁ =
        Ideal.absNorm (hS_factor I₁ hI₁).choose ^ k₂ := by
      rw [← map_pow, ← hI₁_eq, hN₁, ← hN₂, hI₂_eq, map_pow, hEq]
    have hk_eq : k₁ = k₂ := Nat.pow_right_injective hP₁_gt hpow_eq
    rw [hI₁_eq, hI₂_eq, hEq, hk_eq]
  have hterm_le : ∀ I (hI : I ∈ S),
      idealVonMangoldt M I ≤ ((toPrime I).ramificationIdx ℤ * (toPrime I).inertiaDeg ℤ : ℕ) *
        Real.log p := by
    intro I hI
    simp only [toPrime, dite_eq_left hI]
    set P := (hS_factor I hI).choose
    obtain ⟨k, hP_over, hP_max, hk, hI_eq⟩ := (hS_factor I hI).choose_spec
    have : P.IsPrime := hP_over.1
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP_over.2
    rw [hI_eq, idealVonMangoldt_prime_pow M hP_max hk, ← Ideal.pow_inertiaDeg p P,
      Nat.cast_pow, Real.log_pow]
    have he_pos : 0 < P.ramificationIdx ℤ := Ideal.ramificationIdx_pos ℤ P
    have hlog_nonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_mul_of_pos_left (P.inertiaDeg ℤ) he_pos) hlog_nonneg
  calc ∑ I ∈ S, idealVonMangoldt M I
      ≤ ∑ I ∈ S, (((toPrime I).ramificationIdx ℤ * (toPrime I).inertiaDeg ℤ : ℕ) : ℝ) *
          Real.log p := Finset.sum_le_sum fun I hI ↦ hterm_le I hI
    _ = (∑ I ∈ S, (((toPrime I).ramificationIdx ℤ * (toPrime I).inertiaDeg ℤ : ℕ) : ℝ)) *
          Real.log p := by rw [← Finset.sum_mul]
    _ ≤ (∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 M),
          (((q : Ideal (𝓞 M)).ramificationIdx ℤ * (q : Ideal (𝓞 M)).inertiaDeg ℤ : ℕ) : ℝ)) *
          Real.log p := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by exact_mod_cast hp_prime.one_le))
        have hmap := Finset.sum_le_sum_of_subset_of_nonneg
          (s := S.attach.image fun I ↦ (⟨toPrime I.1, htoPrime_mem I.1 I.2⟩ :
            (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)))
          (t := Finset.univ)
          (f := fun q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) ↦
            (((q : Ideal (𝓞 M)).ramificationIdx ℤ * (q : Ideal (𝓞 M)).inertiaDeg ℤ : ℕ) : ℝ))
          (Finset.subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
        rw [Finset.sum_image] at hmap
        · rw [← Finset.sum_attach S (fun x ↦
            (((toPrime x).ramificationIdx ℤ * (toPrime x).inertiaDeg ℤ : ℕ) : ℝ))]
          exact hmap
        · rintro ⟨I₁, hI₁⟩ _ ⟨I₂, hI₂⟩ _ hEq
          exact Subtype.ext (htoPrime_inj hI₁ hI₂ (congrArg Subtype.val hEq))
    _ = (Module.finrank ℚ M : ℝ) * ArithmeticFunction.vonMangoldt n := by
        rw [hΛn]
        congr 1
        norm_cast
        rw [← NumberField.RingOfIntegers.rank M]
        exact Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 M)

/-- **Jump lemma for `Rhit`**: for every `y ≥ 2`,
`Rhit F M δ y - Rhit F M δ ⌊y⌋₊ ≤ 12 * [M : ℚ] / y`. -/
lemma Rhit_sub_floor_le (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) {y : ℝ} (hy : 2 ≤ y) :
    Rhit F M δ y - Rhit F M δ ⌊y⌋₊ ≤ (12 * Module.finrank ℚ M : ℝ) / y := by
  classical
  have hy_pos : 0 < y := two_pos.trans_le hy
  have hfl_one : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).2 (one_le_two.trans hy)
  have hfl_pos : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast (Nat.zero_lt_one.trans_le hfl_one)
  have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hset_eq : idealsNormLe M y = idealsNormLe M (⌊y⌋₊ : ℝ) := idealsNormLe_eq_floor M hy_pos.le
  have hfin : (idealsNormLe M (⌊y⌋₊ : ℝ)).Finite := finite_idealsNormLe M (⌊y⌋₊ : ℝ)
  -- Express `hitSum y - hitSum ⌊y⌋₊` as `(1/⌊y⌋₊ - 1/y)` times the weighted ideal count.
  have hhit_sub : hitSum F M δ y - hitSum F M δ ⌊y⌋₊ =
      (1 / (⌊y⌋₊ : ℝ) - 1 / y) *
        ∑ I ∈ hfin.toFinset, idealVonMangoldt M I *
          (1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) := by
    unfold hitSum
    rw [hset_eq, finsum_mem_eq_finite_toFinset_sum _ hfin,
      finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    ring
  -- Bound the weighted ideal count by `2 * [M : ℚ] * ∑_{n ≤ ⌊y⌋₊} Λ(n) ≤ 12 * [M : ℚ] * ⌊y⌋₊`.
  have hcount_le : ∑ I ∈ hfin.toFinset, idealVonMangoldt M I *
      (1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) ≤
      12 * (Module.finrank ℚ M : ℝ) * ⌊y⌋₊ := by
    have hstep1 : ∑ I ∈ hfin.toFinset, idealVonMangoldt M I *
        (1 - (quadChar δ (Ideal.relNorm (𝓞 F) I) : ℝ)) ≤
        2 * ∑ I ∈ hfin.toFinset, idealVonMangoldt M I := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ ↦ ?_
      have h2 := (one_sub_quadChar_mem_Icc δ (Ideal.relNorm (𝓞 F) I)).2
      have hΛ := idealVonMangoldt_nonneg M I
      nlinarith
    have hstep2 : ∑ I ∈ hfin.toFinset, idealVonMangoldt M I =
        ∑ n ∈ Icc 0 ⌊y⌋₊, ∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
          idealVonMangoldt M I := by
      have hmaps : ∀ I ∈ hfin.toFinset, Ideal.absNorm I ∈ Icc 0 ⌊y⌋₊ := fun I hI ↦ by
        rw [Finset.mem_Icc]
        exact ⟨Nat.zero_le _, by exact_mod_cast (hfin.mem_toFinset.1 hI).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hfn : {I : Ideal (𝓞 M) | I ≠ ⊥ ∧ Ideal.absNorm I = n}.Finite :=
        (Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 M) n).subset fun _ h ↦ h.2
      rw [show (∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n), idealVonMangoldt M I) =
          ∑ᶠ I ∈ {I : Ideal (𝓞 M) | I ≠ ⊥ ∧ Ideal.absNorm I = n}, idealVonMangoldt M I from rfl,
        finsum_mem_eq_finite_toFinset_sum _ hfn]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext I
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, idealsNormLe,
        Set.mem_ofPred_eq, Nat.cast_le]
      constructor
      · rintro ⟨⟨hne, _⟩, rfl⟩; exact ⟨hne, rfl⟩
      · rintro ⟨hne, rfl⟩; exact ⟨⟨hne, (Finset.mem_Icc.1 hn).2⟩, rfl⟩
    have hstep3 : ∑ I ∈ hfin.toFinset, idealVonMangoldt M I ≤
        (Module.finrank ℚ M : ℝ) * (6 * ⌊y⌋₊) := by
      rw [hstep2]
      calc ∑ n ∈ Icc 0 ⌊y⌋₊, ∑ᶠ (I : Ideal (𝓞 M)) (_ : I ≠ ⊥ ∧ Ideal.absNorm I = n),
              idealVonMangoldt M I
          ≤ ∑ n ∈ Icc 0 ⌊y⌋₊, (Module.finrank ℚ M : ℝ) * ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum fun n _ ↦ sum_idealVonMangoldt_le_finrank_mul_vonMangoldt M n
        _ = (Module.finrank ℚ M : ℝ) * ∑ n ∈ Icc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n := by
            rw [← Finset.mul_sum]
        _ ≤ (Module.finrank ℚ M : ℝ) * (6 * ⌊y⌋₊) := by
            gcongr
            simpa [Nat.floor_natCast] using sum_Icc_vonMangoldt_le_six_mul (z := (⌊y⌋₊ : ℝ))
              (Nat.cast_nonneg _)
    linarith
  have hlog_le : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y := Real.log_le_log hfl_pos hfl_le
  have hdiff_nonneg : 0 ≤ 1 / (⌊y⌋₊ : ℝ) - 1 / y := sub_nonneg.2 (one_div_le_one_div_of_le hfl_pos hfl_le)
  have hdiff_le : 1 / (⌊y⌋₊ : ℝ) - 1 / y ≤ 1 / (y * ⌊y⌋₊) := by
    have hsub : y - (⌊y⌋₊ : ℝ) ≤ 1 := (Nat.self_sub_floor_lt_one y).le
    have heq : 1 / (⌊y⌋₊ : ℝ) - 1 / y = (y - (⌊y⌋₊ : ℝ)) / (y * ⌊y⌋₊) := by
      field_simp [hfl_pos.ne', hy_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hsub (mul_pos hy_pos hfl_pos).le
  calc Rhit F M δ y - Rhit F M δ ⌊y⌋₊
      = (hitSum F M δ y - hitSum F M δ ⌊y⌋₊) - (Real.log y - Real.log (⌊y⌋₊ : ℝ)) := by
          unfold Rhit; ring
    _ ≤ hitSum F M δ y - hitSum F M δ ⌊y⌋₊ := by linarith
    _ ≤ (1 / (⌊y⌋₊ : ℝ) - 1 / y) * (12 * (Module.finrank ℚ M : ℝ) * ⌊y⌋₊) := by
          rw [hhit_sub]
          exact mul_le_mul_of_nonneg_left hcount_le hdiff_nonneg
    _ ≤ (1 / (y * ⌊y⌋₊)) * (12 * (Module.finrank ℚ M : ℝ) * ⌊y⌋₊) := by
          exact mul_le_mul_of_nonneg_right hdiff_le (by positivity)
    _ = (12 * Module.finrank ℚ M : ℝ) / y := by
          field_simp [hy_pos.ne', hfl_pos.ne']

/-- Existential form of `Rhit_sub_floor_le`, directly matching the jump hypothesis of
`osb_of_mainInequalityAnalytic`. -/
lemma exists_Rhit_sub_floor_le (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] (δ : 𝓞 F) :
    ∃ K : ℝ, ∀ y : ℝ, 2 ≤ y → Rhit F M δ y - Rhit F M δ ⌊y⌋₊ ≤ K / y :=
  ⟨12 * Module.finrank ℚ M, fun _ hy ↦ Rhit_sub_floor_le F M δ hy⟩

/-! ### The chain `MainInequalityAnalytic ⟹ OSB R (1 / 2)` -/

/-- Generalization of `New.Data.primeRemainder_le` with `deg = [M'' : ℚ]` in place of `φ(q₀)`:
from an admissible scale datum `D` with `2 ≤ D.x` and the analytic main inequality,
`R(x) ≤ deg ^ 2 * (log b) ^ 6 / m + |R(x₁)| + deg * log b * |Roff(x₁)|`. -/
lemma R_le_of_scaleDatum {deg : ℕ} {C : ℝ} {R Roff : ℝ → ℝ} (hdeg : 0 < deg)
    (D : ScaleDatum deg C) (hx : 2 ≤ D.x)
    (hMI : (D.m : ℝ) * (D.x * D.b) *
        ((D.nB : ℝ) * (R D.x - R D.x₁) / deg + D.nA * Roff D.x₁) ≤
      D.f * (D.x * D.b) * Real.log D.b ^ 5) :
    R D.x ≤ (deg : ℝ) ^ 2 * Real.log D.b ^ 6 / D.m +
      |R D.x₁| + (deg : ℝ) * Real.log D.b * |Roff D.x₁| := by
  have hx_ge : (2 : ℝ) ≤ D.x := by exact_mod_cast hx
  have hx_pos : (0 : ℝ) < D.x := two_pos.trans_le hx_ge
  have hx₁_ge : (2 : ℝ) ≤ D.x₁ :=
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (10 ^ 6 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
      _ ≤ (D.x : ℝ) ^ (10 ^ 6 : ℕ) := pow_le_pow_left₀ zero_le_two hx_ge _
      _ ≤ D.x₁ := D.x_pow_le
  have hb_ge : (4 : ℝ) ≤ D.b :=
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (10 ^ 6 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) := pow_le_pow_left₀ zero_le_two hx₁_ge _
      _ ≤ D.b := D.x₁_pow_le
  have hb_pos : (0 : ℝ) < D.b := by linarith
  have h_logB_pos : 0 < Real.log D.b := Real.log_pos (by linarith)
  have hm_pos : (0 : ℝ) < D.m := (Real.sqrt_pos.2 hx_pos).trans_le D.m_mem.1
  have hnB_pos : (0 : ℝ) < D.nB := by exact_mod_cast D.nB_pos
  have hdeg_pos : (0 : ℝ) < deg := by exact_mod_cast hdeg
  have ha_pos : (0 : ℝ) < D.x * D.b := mul_pos hx_pos hb_pos
  have h_ratio : (D.nA : ℝ) / D.nB ≤ Real.log D.b := (div_le_iff₀' hnB_pos).2 D.nA_le
  -- Divide the main inequality by `m * (x * b) > 0`.
  have h_div1 : (D.nB : ℝ) * (R D.x - R D.x₁) / deg + D.nA * Roff D.x₁ ≤
      D.f * Real.log D.b ^ 5 / D.m := by
    have hmul : (D.m : ℝ) * (D.x * D.b) *
        ((D.nB : ℝ) * (R D.x - R D.x₁) / deg + D.nA * Roff D.x₁) ≤
        (D.m : ℝ) * (D.x * D.b) * (D.f * Real.log D.b ^ 5 / D.m) := by
      calc _ ≤ D.f * (D.x * D.b) * Real.log D.b ^ 5 := hMI
        _ = (D.m : ℝ) * (D.x * D.b) * (D.f * Real.log D.b ^ 5 / D.m) := by
            field_simp [hm_pos.ne']
    exact le_of_mul_le_mul_left hmul (mul_pos hm_pos ha_pos)
  -- Multiply by `deg / nB > 0` and rearrange.
  have h_div2 : R D.x - R D.x₁ + (deg : ℝ) * ((D.nA : ℝ) / D.nB) * Roff D.x₁ ≤
      (deg : ℝ) * ((D.f : ℝ) / D.nB) * Real.log D.b ^ 5 / D.m := by
    have hscale := mul_le_mul_of_nonneg_left h_div1 (div_pos hdeg_pos hnB_pos).le
    have hlhs : (deg : ℝ) / D.nB * ((D.nB : ℝ) * (R D.x - R D.x₁) / deg + D.nA * Roff D.x₁) =
        R D.x - R D.x₁ + (deg : ℝ) * ((D.nA : ℝ) / D.nB) * Roff D.x₁ := by
      field_simp [hnB_pos.ne', hdeg_pos.ne']
    have hrhs : (deg : ℝ) / D.nB * (D.f * Real.log D.b ^ 5 / D.m) =
        (deg : ℝ) * ((D.f : ℝ) / D.nB) * Real.log D.b ^ 5 / D.m := by
      field_simp [hnB_pos.ne', hm_pos.ne']
    linarith
  have hf_eq : (D.f : ℝ) = (deg : ℝ) * D.nA := by exact_mod_cast D.f_eq
  calc R D.x
      ≤ (deg : ℝ) * ((D.f : ℝ) / D.nB) * Real.log D.b ^ 5 / D.m + R D.x₁ -
          (deg : ℝ) * ((D.nA : ℝ) / D.nB) * Roff D.x₁ := by linarith
    _ ≤ (deg : ℝ) * ((D.f : ℝ) / D.nB) * Real.log D.b ^ 5 / D.m + |R D.x₁| +
          (deg : ℝ) * ((D.nA : ℝ) / D.nB) * |Roff D.x₁| := by
        have h1 : R D.x₁ ≤ |R D.x₁| := le_abs_self _
        have h2 : -Roff D.x₁ ≤ |Roff D.x₁| := neg_le_abs _
        have h3 : 0 ≤ (deg : ℝ) * ((D.nA : ℝ) / D.nB) := by positivity
        nlinarith
    _ = (deg : ℝ) ^ 2 * ((D.nA : ℝ) / D.nB * Real.log D.b ^ 5) / D.m + |R D.x₁| +
          (deg : ℝ) * ((D.nA : ℝ) / D.nB) * |Roff D.x₁| := by
        rw [hf_eq]
        ring
    _ ≤ (deg : ℝ) ^ 2 * Real.log D.b ^ 6 / D.m + |R D.x₁| +
          (deg : ℝ) * Real.log D.b * |Roff D.x₁| := by
        have hpow : (D.nA : ℝ) / D.nB * Real.log D.b ^ 5 ≤ Real.log D.b ^ 6 := by
          calc (D.nA : ℝ) / D.nB * Real.log D.b ^ 5
              ≤ Real.log D.b * Real.log D.b ^ 5 :=
                mul_le_mul_of_nonneg_right h_ratio (pow_nonneg h_logB_pos.le 5)
            _ = Real.log D.b ^ 6 := by ring
        gcongr

/-- Far cut-off decay at `y` with `log y ≥ x ^ (δ / 12)`: both `|R y|` and `|Roff y|` are at most
`x ^ (-2)` for all large integers `x`. -/
lemma eventually_abs_le_rpow_neg_two {R Roff : ℝ → ℝ}
    (hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
      |R y| ≤ (Real.log y ^ B)⁻¹ ∧ |Roff y| ≤ (Real.log y ^ B)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℝ, 0 < y → (x : ℝ) ^ (δ / 12) ≤ Real.log y →
      |R y| ≤ (x : ℝ) ^ (-2 : ℝ) ∧ |Roff y| ≤ (x : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 24 / δ ≤ B := exists_nat_ge (24 / δ)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ y ≥ Y,
      |R y| ≤ (Real.log y ^ B)⁻¹ ∧ |Roff y| ≤ (Real.log y ^ B)⁻¹ :=
    eventually_atTop.1 (hfar B)
  have h_large : ∀ᶠ x : ℕ in atTop, Y ≤ (x : ℝ) ^ (δ / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y
  filter_upwards [h_large, eventually_ge_atTop 1] with x hY_le hx_one y hy_pos hl
  have hx_ge : (1 : ℝ) ≤ x := by exact_mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have h_exp : -(δ / 12 * B) ≤ -2 := by linarith [(div_le_iff₀ hδ).1 hB]
  have h_small : (Real.log y ^ B)⁻¹ ≤ (x : ℝ) ^ (-2 : ℝ) :=
    calc (Real.log y ^ B)⁻¹
        ≤ (((x : ℝ) ^ (δ / 12)) ^ B)⁻¹ := by gcongr
      _ = (x : ℝ) ^ (-(δ / 12 * B)) := by
          rw [← rpow_mul_natCast hx_pos.le, rpow_neg hx_pos.le]
      _ ≤ (x : ℝ) ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_le hx_ge h_exp
  have hy_ge : Y ≤ y := by
    have hlog_lt : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    linarith
  exact (hY y hy_ge).imp h_small.trans' h_small.trans'

/-- One-sided bound at integers from `MainInequalityAnalytic` and far cut-off decay (generalizing
`New.eventually_primeRemainder_natCast_le`). -/
lemma eventually_natCast_le_of_mainInequalityAnalytic {deg : ℕ} {C : ℝ} {R Roff : ℝ → ℝ}
    (hdeg : 0 < deg) (hMI : MainInequalityAnalytic deg C R Roff)
    (hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
      |R y| ≤ (Real.log y ^ B)⁻¹ ∧ |Roff y| ≤ (Real.log y ^ B)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < 1 / 100) :
    ∀ᶠ x : ℕ in atTop,
      R x ≤ (64 * (deg : ℝ) ^ 2 + 2 * deg + 1) * (x : ℝ) ^ (-1 / 2 + 6 * δ) := by
  filter_upwards [hMI δ hδ hδ_lt, eventually_abs_le_rpow_neg_two hfar hδ,
    eventually_ge_atTop 2] with x ⟨D, hx_eq, h_logB, hm, h_logX₁, h_ineq⟩ h_at_x₁ hx_two
  have hx_ge : (1 : ℝ) ≤ x := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hx_two)
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have hx₁_pos : (0 : ℝ) < D.x₁ := by
    have hx_two_r : (2 : ℝ) ≤ D.x := by rw [hx_eq]; exact_mod_cast hx_two
    have : (1 : ℝ) ≤ (D.x : ℝ) ^ (10 ^ 6 : ℕ) := one_le_pow₀ (by linarith)
    linarith [D.x_pow_le]
  obtain ⟨h_rem, h_roff⟩ := h_at_x₁ D.x₁ hx₁_pos h_logX₁
  have h_logB_nonneg : 0 ≤ Real.log D.b := by
    have hx_two_r : (2 : ℝ) ≤ D.x := by rw [hx_eq]; exact_mod_cast hx_two
    have hx₁_ge : (2 : ℝ) ≤ D.x₁ :=
      calc (2 : ℝ) ≤ (2 : ℝ) ^ (10 ^ 6 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
        _ ≤ (D.x : ℝ) ^ (10 ^ 6 : ℕ) := pow_le_pow_left₀ zero_le_two hx_two_r _
        _ ≤ D.x₁ := D.x_pow_le
    have hb_ge : (2 : ℝ) ≤ D.b :=
      calc (2 : ℝ) ≤ (2 : ℝ) ^ (10 ^ 6 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
        _ ≤ (D.x₁ : ℝ) ^ (10 ^ 6 : ℕ) := pow_le_pow_left₀ zero_le_two hx₁_ge _
        _ ≤ D.b := D.x₁_pow_le
    exact Real.log_nonneg (by linarith)
  have h_remainder_decay : (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * δ) :=
    rpow_le_rpow_of_exponent_le hx_ge (by linarith)
  have h_weighted_remainder_decay :
      (x : ℝ) ^ δ * (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * δ) := by
    rw [← rpow_add hx_pos]
    exact rpow_le_rpow_of_exponent_le hx_ge (by linarith)
  have h_main_exponent :
      ((x : ℝ) ^ δ) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) ^ (-1 / 2 + 6 * δ) := by
    rw [← rpow_mul_natCast hx_pos.le, ← rpow_sub hx_pos]
    ring_nf
  have h_base : R D.x ≤ (deg : ℝ) ^ 2 * Real.log D.b ^ 6 / D.m +
      |R D.x₁| + (deg : ℝ) * Real.log D.b * |Roff D.x₁| := by
    refine R_le_of_scaleDatum hdeg D (hx_eq.symm ▸ hx_two) ?_
    simpa only [hx_eq] using h_ineq
  calc R x = R D.x := by rw [hx_eq]
    _ ≤ (deg : ℝ) ^ 2 * Real.log D.b ^ 6 / D.m + |R D.x₁| +
        (deg : ℝ) * Real.log D.b * |Roff D.x₁| := h_base
    _ ≤ (deg : ℝ) ^ 2 * (2 * (x : ℝ) ^ δ) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) + (x : ℝ) ^ (-2 : ℝ) +
        (deg : ℝ) * (2 * (x : ℝ) ^ δ) * (x : ℝ) ^ (-2 : ℝ) := by
        have hm_pos : (0 : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) := rpow_pos_of_pos hx_pos _
        gcongr
    _ = 64 * (deg : ℝ) ^ 2 * (x : ℝ) ^ (-1 / 2 + 6 * δ) + (x : ℝ) ^ (-2 : ℝ) +
        2 * (deg : ℝ) * ((x : ℝ) ^ δ * (x : ℝ) ^ (-2 : ℝ)) := by
        rw [mul_pow, mul_div_assoc, mul_div_assoc, h_main_exponent]
        ring
    _ ≤ 64 * (deg : ℝ) ^ 2 * (x : ℝ) ^ (-1 / 2 + 6 * δ) + (x : ℝ) ^ (-1 / 2 + 6 * δ) +
        2 * (deg : ℝ) * (x : ℝ) ^ (-1 / 2 + 6 * δ) := by
        gcongr
    _ = (64 * (deg : ℝ) ^ 2 + 2 * deg + 1) * (x : ℝ) ^ (-1 / 2 + 6 * δ) := by ring

/-- For `y ≥ 2` and `-1 ≤ t ≤ 0` we have `⌊y⌋ ^ t ≤ 2 y ^ t`, since `y / 2 ≤ ⌊y⌋`. -/
lemma natFloor_rpow_le_two_mul_rpow {y t : ℝ} (hy : 2 ≤ y) (ht_ge : -1 ≤ t) (ht_le : t ≤ 0) :
    (⌊y⌋₊ : ℝ) ^ t ≤ 2 * y ^ t := by
  have hy_pos : 0 < y := two_pos.trans_le hy
  calc (⌊y⌋₊ : ℝ) ^ t
      ≤ (y / 2) ^ t :=
        rpow_le_rpow_of_nonpos (half_pos hy_pos) (Nat.div_two_lt_floor (one_le_two.trans hy)).le
          ht_le
    _ = y ^ t / 2 ^ t := div_rpow hy_pos.le zero_le_two t
    _ ≤ y ^ t / 2 ^ (-1 : ℝ) := by
        gcongr
        exact one_le_two
    _ = 2 * y ^ t := by
        rw [rpow_neg_one]
        field_simp

/-- **Main analytic chain (`MainInequalityAnalytic ⟹ OSB`)**: given
`MainInequalityAnalytic deg C R Roff` with `deg > 0`,
super-logarithmic far cut-off decay for `R` and `Roff`, and a `O(1/y)` floor jump bound for `R`,
the one-sided bound `OSB R (1 / 2)` holds. -/
theorem osb_of_mainInequalityAnalytic {deg : ℕ} {C : ℝ} {R Roff : ℝ → ℝ}
    (hdeg : 0 < deg) (hMI : MainInequalityAnalytic deg C R Roff)
    (hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop,
      |R y| ≤ (Real.log y ^ B)⁻¹ ∧ |Roff y| ≤ (Real.log y ^ B)⁻¹)
    (hjump : ∃ K : ℝ, ∀ y : ℝ, 2 ≤ y → R y - R ⌊y⌋₊ ≤ K / y) :
    OSB R (1 / 2) := by
  intro ε hε
  obtain ⟨K, hK⟩ := hjump
  set K' : ℝ := max K 0
  have hK'_nonneg : 0 ≤ K' := le_max_right K 0
  obtain ⟨δ, hδ, hδ_lt, h_slack⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 100 ∧ 6 * δ ≤ ε := by
    refine ⟨min (1 / 200) (ε / 6), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 200) (ε / 6)]
    · linarith [min_le_right (1 / 200) (ε / 6)]
  set C₀ : ℝ := 64 * (deg : ℝ) ^ 2 + 2 * deg + 1
  set t : ℝ := -1 / 2 + 6 * δ with ht
  have ht_ge : -1 ≤ t := by linarith
  have ht_le : t ≤ 0 := by linarith
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  refine ⟨2 * C₀ + K', ?_⟩
  have h_int : ∀ᶠ y : ℝ in atTop, R ⌊y⌋₊ ≤ C₀ * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually (eventually_natCast_le_of_mainInequalityAnalytic hdeg hMI hfar hδ hδ_lt)
  filter_upwards [h_int, eventually_ge_atTop (2 : ℝ)] with y hy_floor hy
  have hy_one : 1 ≤ y := one_le_two.trans hy
  have hy_pos : 0 < y := two_pos.trans_le hy
  have hjump_y : R y ≤ R ⌊y⌋₊ + K' / y := by
    have h1 := sub_le_iff_le_add'.1 (hK y hy)
    have h2 : K / y ≤ K' / y := div_le_div_of_nonneg_right (le_max_left K 0) hy_pos.le
    linarith
  calc R y
      ≤ R ⌊y⌋₊ + K' / y := hjump_y
    _ ≤ C₀ * (⌊y⌋₊ : ℝ) ^ t + K' * y ^ (-1 : ℝ) := by
        rw [rpow_neg_one, ← div_eq_mul_inv]
        linarith
    _ ≤ C₀ * (2 * y ^ t) + K' * y ^ t := by
        have h1 : (⌊y⌋₊ : ℝ) ^ t ≤ 2 * y ^ t := natFloor_rpow_le_two_mul_rpow hy ht_ge ht_le
        have h2 : y ^ (-1 : ℝ) ≤ y ^ t := rpow_le_rpow_of_exponent_le hy_one ht_ge
        nlinarith
    _ = (2 * C₀ + K') * y ^ t := by ring
    _ ≤ (2 * C₀ + K') * y ^ (1 / 2 - 1 + ε) := by
        refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hy_one ?_) (by positivity)
        linarith [ht]

end New.Tower
