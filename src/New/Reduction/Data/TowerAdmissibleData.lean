module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
public import New.Reduction.Data.TowerFieldsAndPlaces

/-!
# Tower Admissible Data

Defines the tower parameter constant bound `Parameters.constantBound`, cyclotomic-ratio sparsity
`Parameters.IsSparse`, the level lower bound `Parameters.logLevelMin` with `logLevelMin_mem_Icc`,
complete splitting `SplitsCompletelyIn`, the tower data bundle `New.Tower.Data P`, derived scales/ranks
(`D.x`, `D.x₁`, `D.b`, `D.E`, `D.Φ`, `D.q₁`, `D.f`, `D.diffBound`, `D.ramifiedRad`, `D.rootDisc`,
`D.k`, `D.t`, `D.halfGap`, `D.gap`, `D.reducedHalfGap`, `D.a`, `D.offWeight`, `D.n`, `D.posRank`,
`D.M`, `D.aPlaces`, `D.conjPlaces`, `D.shiftedWeight`, `D.liftWeight`, `D.nSharp`, `D.errorUnit`,
`D.jetSizeAvg`, `D.jetSizeAt`), and the canonical Option (b) non-split prime filter
`D.IsNonsplitCandidate`, `D.IsSmallNonsplit`, and `D.smallNonsplitPrimes`.
-/

@[expose] public section

noncomputable section

open NumberField Set
open Real (exp log)

namespace New.Tower

instance instNumberFieldMtilde (P : Parameters) : NumberField P.Mtilde where
  to_charZero := inferInstance
  to_finiteDimensional := normalClosure.is_finiteDimensional ℚ P.L₀ (AlgebraicClosure ℚ)

/-! ### Complete splitting predicate -/

/-- A rational prime `p` splits completely in a number field `K`: every prime ideal of `𝓞 K` above
`(p : ℤ)` has ramification index `1` and inertia degree `1`. -/
def SplitsCompletelyIn (p : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K),
    Ideal.ramificationIdx Q ℤ = 1 ∧ Ideal.inertiaDeg Q ℤ = 1

/-- If `p` splits completely in `K`, then every finite place `w` of `K` above `p` has norm `w.q = p`. -/
lemma SplitsCompletelyIn.q_eq {p : ℕ} (hp : p.Prime) {K : Type*} [Field K] [NumberField K]
    (h : SplitsCompletelyIn p K) {w : New.FinPlace K} (hw : (p : 𝓞 K) ∈ w.asIdeal) :
    w.q = p := by
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_max : pZ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.2 (show (p : ℤ).natAbs.Prime from hp)).irreducible
  have hle : pZ ≤ w.asIdeal.comap (algebraMap ℤ (𝓞 K)) :=
    (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hw)
  have hcomap : w.asIdeal.comap (algebraMap ℤ (𝓞 K)) = pZ :=
    (hpZ_max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  have hover : w.asIdeal.LiesOver pZ := ⟨hcomap.symm⟩
  have hmem : w.asIdeal ∈ Ideal.primesOver pZ (𝓞 K) := ⟨w.isPrime, hover⟩
  have hf1 : Ideal.inertiaDeg w.asIdeal ℤ = 1 := (h w.asIdeal hmem).2
  have hpow := Ideal.pow_inertiaDeg p w.asIdeal
  rw [hf1, pow_one] at hpow
  exact hpow.symm

/-- Complete splitting descends to subfields. -/
lemma SplitsCompletelyIn.of_algebra {p : ℕ} (hp : p.Prime) {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (hL : SplitsCompletelyIn p L) :
    SplitsCompletelyIn p K := by
  intro P hP
  have hP_prime : P.IsPrime := hP.1
  have hP_over : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hp0 : ((p : ℤ) : ℤ) ∈ (⊥ : Ideal ℤ) := by
      have h1 : (Ideal.span {(p : ℤ)} : Ideal ℤ) = P.comap (algebraMap ℤ (𝓞 K)) := hP_over.over
      rw [hbot] at h1
      have h2 : (⊥ : Ideal (𝓞 K)).comap (algebraMap ℤ (𝓞 K)) = ⊥ :=
        Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
      rw [h2] at h1
      exact h1 ▸ Ideal.subset_span (Set.mem_singleton _)
    exact hp.ne_zero (Int.ofNat_eq_zero.1 (Ideal.mem_bot.1 hp0))
  have hP_max : P.IsMaximal := hP_prime.isMaximal hP_ne_bot
  obtain ⟨Q, hQ_max, hQ_overP⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have hQ_overZ : Q.LiesOver (Ideal.span {(p : ℤ)}) := by
    refine ⟨?_⟩
    have h1 := hQ_overP.over
    have h2 := hP_over.over
    rw [h2, h1]
    ext a
    simp [Ideal.mem_comap]
  have hQ_mem : Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 L) := ⟨hQ_max.isPrime, hQ_overZ⟩
  obtain ⟨heQ, hfQ⟩ := hL Q hQ_mem
  have he_tower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 L) P Q
  have heP_pos : 0 < Ideal.ramificationIdx P ℤ := Ideal.ramificationIdx_pos ℤ (q := P)
  have heQ_pos : 0 < Ideal.ramificationIdx Q (𝓞 K) :=
    Ideal.ramificationIdx_pos (𝓞 K) (q := Q)
  have heP : Ideal.ramificationIdx P ℤ = 1 := by nlinarith
  have hf_tower := Ideal.inertiaDeg_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 L) P Q
  have hfP_pos : 0 < Ideal.inertiaDeg P ℤ := Ideal.inertiaDeg_pos P ℤ
  have hfQ_pos : 0 < Ideal.inertiaDeg Q (𝓞 K) := Ideal.inertiaDeg_pos Q (𝓞 K)
  have hfP : Ideal.inertiaDeg P ℤ = 1 := by nlinarith
  exact ⟨heP, hfP⟩

/-! ### Parameter constant bound, cyclotomic-ratio sparsity, and `logLevelMin` -/

/-- Canonical bound for all constants depending only on the fixed parameters `P`. Every
parameter-only constant (`vacuumBoundConst`, `omegaVacConst`, `6 g + 16`, `degM''`, `degM'' ^ 2`,
`ramifiedRad`, `absDiscBase`, `q₀`, `ellDelta`, `D₂`, `D_proj`, `mStar`, `C_BPhi`, `C_Omega`,
`|logDerivConst|`, and the cyclotomic derivative sum at `q₀`) is bounded by `P.constantBound`. -/
def Parameters.constantBound (P : Parameters) : ℝ :=
  P.vacuumBoundConst + P.omegaVacConst + (6 * P.g + 16) +
    P.degM'' + (P.degM'' : ℝ) ^ 2 + P.ramifiedRad + P.absDiscBase +
    P.q₀ + P.ellDelta + P.D₂ + P.D_proj + P.mStar + P.C_BPhi + P.C_Omega +
    |P.logDerivConst| +
    ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|

/-- A set `T` of infinite places of `P.E s` is sparse for primes up to `L` if for every prime
`ℓ ≤ L` and `0 < i < j < l₀ s`, there are no `σ, τ, ρ ∈ T` whose cyclotomic projections satisfy
`φ(τ) φ(σ)⁻¹ ≡ ± ℓ ^ i` and `φ(ρ) φ(σ)⁻¹ ≡ ± ℓ ^ j` modulo `ordCompl[ℓ] (P.q₁ s)`. -/
def Parameters.IsSparse (P : Parameters) (s L : ℕ) (T : Finset (P.Φ s)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < l₀ s →
    let φ : P.Φ s → (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ := P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ)
    ¬∃ σ ∈ T, ∃ τ ∈ T, ∃ ρ ∈ T, ∃ ε ε' : ℤˣ,
      (φ τ * (φ σ)⁻¹).val = (ε : ℤ) * ℓ ^ i ∧ (φ ρ * (φ σ)⁻¹).val = (ε' : ℤ) * ℓ ^ j

/-- The logarithm of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, the lower end of the
range for the level `N`. -/
def Parameters.logLevelMin (P : Parameters) (s m : ℕ) (κ : P.Φ s → ℕ) (M : ℕ) (logB : ℝ) : ℝ :=
  m * ((∑ τ : P.Φ s, log (κ τ)) / New.Core.numInfPlaces (P.E s)) +
    (m - 1) * log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi)) - 15 / 2 * logB

/-! ### The Tower Data structure -/

/-- Admissible tower data over fixed parameters `P : Parameters`. -/
structure Data (P : Parameters) where
  /-- The length `x` of the prime sum, as a natural number. -/
  natX : ℕ
  /-- The second cut-off `x₁`, as a natural number. -/
  natX₁ : ℕ
  /-- The weight `b` at the `b`-places, as a natural number. -/
  natB : ℕ
  /-- `log x`. -/
  logX : ℝ
  /-- `log x₁`. -/
  logX₁ : ℝ
  /-- `log b`. -/
  logB : ℝ
  /-- `exp logX = natX`. -/
  exp_logX : exp logX = natX
  /-- `exp logX₁ = natX₁`. -/
  exp_logX₁ : exp logX₁ = natX₁
  /-- `exp logB = natB`. -/
  exp_logB : exp logB = natB
  /-- `10¹² P.constantBound ≤ log log b`. -/
  constantBound_le : 1e12 * P.constantBound ≤ log logB
  /-- `(log b) ^ 100 ≤ x`. -/
  mul_log_logB_le_logX : 100 * log logB ≤ logX
  /-- `x ^ 10⁶ ≤ x₁`. -/
  logX_le_logX₁ : 1e6 * logX ≤ logX₁
  /-- `x₁ ^ 10⁶ ≤ b`. -/
  logX₁_le_logB : 1e6 * logX₁ ≤ logB
  /-- `(log x₁) ^ 6 ≤ log b`. -/
  log_logX₁_le_log_logB : 6 * log logX₁ ≤ log logB
  /-- The number `m` of lifts in the chain. -/
  m : ℕ
  /-- The rank `r` of the target hermitian spaces. -/
  r : ℕ
  /-- The exponent `s` with `2 ^ s = m ^ 22`. -/
  towerExp : ℕ
  /-- `m ∈ [√x, 2 √x]`. -/
  m_mem : (m : ℝ) ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  /-- `r ∈ [x⁵, 3 x⁵]`. -/
  r_mem : (r : ℝ) ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  /-- `m = 2 ^ (e + 1)` and `s = 22 (e + 1)`. -/
  exists_m_eq_two_pow : ∃ e : ℕ, m = 2 ^ (e + 1) ∧ towerExp = (e + 1) * 22
  /-- `r = 3 ^ (e + 1)`. -/
  exists_r_eq_three_pow : ∃ e : ℕ, r = 3 ^ (e + 1)
  /-- `s ≤ 32 log x`. -/
  towerExp_le : towerExp ≤ 32 * logX
  /-- `q₁ x₁ ∣ b`. -/
  dvd_natB : P.q₁ towerExp * natX₁ ∣ natB
  /-- The set `Φ_b` of `b`-places, contained in the conjugate fibre `P.conjPlaces towerExp`. -/
  bPlaces : Finset (P.Φ towerExp)
  /-- Every `b`-place lies in the conjugate fibre `Φ_conj` (in particular has cyclotomic class `-1`
  modulo `q₀`). -/
  bPlaces_subset_conjPlaces : bPlaces ⊆ P.conjPlaces towerExp
  /-- `#Φ_b ≥ towerDeg s / log b`. -/
  towerDeg_le_card_bPlaces_mul : towerDeg towerExp ≤ bPlaces.card * logB
  /-- `Φ_b` is sparse for primes up to `(r + 1 - m) * (5 * r)`. -/
  sparse : P.IsSparse towerExp ((r + 1 - m) * (5 * r)) bPlaces
  /-- The weight `κ(τ)` at each infinite place `τ` of `E`. -/
  weight : P.Φ towerExp → ℕ
  /-- `κ(τ) = b` on `Φ_b` and `x b / x₁` outside `Φ_b`. -/
  weight_eq (τ : P.Φ towerExp) : weight τ = if τ ∈ bPlaces then natB else natX * natB / natX₁
  /-- The two primes `p₀`, `p₁` of the principal level `M = p₀ p₁`. -/
  levelPrime : Fin 2 → ℕ
  /-- `p₀`, `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (levelPrime i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`. -/
  levelPrime_modEq_one_q₂_sq (i : Fin 2) : levelPrime i ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `p₀`, `p₁` split completely in `Mtilde = (L · M')^gal`. -/
  levelPrime_splits (i : Fin 2) : SplitsCompletelyIn (levelPrime i) P.Mtilde
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : levelPrime.Injective
  /-- `p₀, p₁ ∈ [b¹⁰, b¹¹]`. -/
  levelPrime_mem (i : Fin 2) : (levelPrime i : ℝ) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)
  /-- An integer `piMBar ∈ 𝓞 L` with `piMBar * star piMBar = p₀ p₁`. -/
  piMBar : 𝓞 P.L
  /-- `piMBar * star piMBar = p₀ p₁`. -/
  piMBar_mul_star : piMBar * star piMBar = levelPrime 0 * levelPrime 1
  /-- The level prime `N`. -/
  N : ℕ
  /-- `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one_q₂_sq : N ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `N` splits completely in `Mtilde = (L · M')^gal`. -/
  N_splits : SplitsCompletelyIn N P.Mtilde
  /-- `log N ∈ [log N₋, log N₋ + √(log b)]`. -/
  log_N_mem : log N ∈ Icc (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB)
    (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB + √logB)
  /-- An integer `π_N ∈ 𝓞 E` with `π_N * star π_N = N`. -/
  piN : 𝓞 (P.E towerExp)
  /-- `π_N * star π_N = N`. -/
  piN_mul_star : piN * star piN = N

namespace Data

variable {P : Parameters} (D : Data P)

/-- The length `x` of the prime sum, as a real number. -/
abbrev x : ℝ := exp D.logX

/-- The second cut-off `x₁`, as a real number. -/
abbrev x₁ : ℝ := exp D.logX₁

/-- The weight `b` at the `b`-places, as a real number. -/
abbrev b : ℝ := exp D.logB

/-- The top CM field `E = P.E D.towerExp = L · M'(ζ_{q₁})`. -/
abbrev E : Type := P.E D.towerExp

/-- The infinite places of `E`. -/
protected abbrev Φ : Type := P.Φ D.towerExp

/-- The cyclotomic level `q₁ = P.q₁ D.towerExp`. -/
abbrev q₁ : ℕ := P.q₁ D.towerExp

/-- The number `f = towerDeg s * P.degM''` of infinite places of `E`. -/
abbrev f : ℕ := New.Core.numInfPlaces D.E

/-- The different-ideal bound `|disc(L · M')| * q₁`, replacing `q₁ * d` at geometry-of-numbers
and root-discriminant sites. -/
abbrev diffBound : ℕ := P.absDiscBase * D.q₁

/-- The ramification-locus radical `rad(q₀ · ℓ_δ)`, independent of `s` and `x`. -/
abbrev ramifiedRad : ℕ := P.ramifiedRad

/-- The root discriminant `rd_E` of `E`. -/
abbrev rootDisc : ℝ := NumberField.rootDiscr D.E

/-- The source rank `k = r + 1 - m`. -/
def k : ℕ := D.r + 1 - D.m

/-- The rank step parameter `t = 5 r`. -/
def t : ℕ := 5 * D.r

/-- Half the gap, `Δ / 2 = r ^ 8`. -/
def halfGap : ℕ := D.r ^ 8

/-- The gap `Δ = 2 r ^ 8`. -/
def gap : ℕ := 2 * D.halfGap

/-- `Δ / 2 - (t + 1) / 2`. -/
def reducedHalfGap : ℕ := D.halfGap - (D.t + 1) / 2

/-- The long order `a = x b`. -/
def a : ℕ := D.natX * D.natB

/-- The off-weight `a / x₁`. -/
def offWeight : ℕ := D.a / D.natX₁

/-- The chain ranks `n j = k + j (t + 1)`. -/
def n (j : ℕ) : ℕ := D.k + j * (D.t + 1)

/-- The positive signature count `k + j - 1`. -/
abbrev posRank (j : ℕ) : ℕ := D.k + j - 1

instance instFactLevelPrime (j : Fin 2) : Fact (D.levelPrime j).Prime := ⟨D.levelPrime_prime j⟩

instance instFactNPrime : Fact D.N.Prime := ⟨D.N_prime⟩

/-- The principal level `M = p₀ p₁`. -/
def M : ℕ := D.levelPrime 0 * D.levelPrime 1
  deriving NeZero

/-- The set `Φ_a` of `a`-places (`P.aPlaces D.towerExp`). -/
abbrev aPlaces : Finset D.Φ := P.aPlaces D.towerExp

/-- The conjugate fibre `Φ_conj` (`P.conjPlaces D.towerExp`). -/
abbrev conjPlaces : Finset D.Φ := P.conjPlaces D.towerExp

lemma placeClass_of_mem_bPlaces {σ : D.Φ} (hσ : σ ∈ D.bPlaces) :
    P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ = -1 :=
  P.placeClass_of_mem_conjPlaces D.towerExp (D.bPlaces_subset_conjPlaces hσ)

lemma disjoint_aPlaces_bPlaces : Disjoint D.aPlaces D.bPlaces :=
  (P.disjoint_aPlaces_conjPlaces D.towerExp).mono_right D.bPlaces_subset_conjPlaces

/-- Shifted weight `κ(σ) + (i + 1) Δ / 2`. -/
def shiftedWeight (i : ℕ) (σ : D.Φ) : ℕ := D.weight σ + (i + 1) * D.halfGap

/-- Lift weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ`. -/
def liftWeight (j : ℕ) (σ : D.Φ) : ℕ := D.shiftedWeight (2 * j) σ

/-- The rank-tail parameter `n# = ⌈6 b / k⌉₊` (replacing `O(b/k)` in the `b`-weight tail). -/
def nSharp : ℕ := ⌈6 * (D.b : ℝ) / D.k⌉₊

/-- The unit of loss `f a log³ b`. -/
abbrev errorUnit : ℝ := D.f * D.a * D.logB ^ 3

/-- The averaged jet size `s̄_∞(j) = log j! + j log (M / Ω_W)`. -/
def jetSizeAvg (j : ℕ) : ℝ := log j.factorial + j * log (D.M / P.bigOmega D.towerExp)

/-- The pointwise jet size `s_∞(j; Ω_jet) = log j! + j log (M / Ω_jet)` parameterized by the
pointwise period quantity `Ω_jet` (controlled by `(S∞)`). -/
def jetSizeAt (Ω_jet : ℝ) (j : ℕ) : ℝ := log j.factorial + j * log (D.M / Ω_jet)

/-! ### Canonical Option (b) small non-split / ramified primes -/

/-- Whether a prime `p` is a non-split / ramified candidate: `p ∣ q₁ 0` (equivalently `p ∣ q₀`),
`p = ℓ_δ`, or some `p`-adic place and infinite place have a nonempty crossing-exponent set. -/
def IsNonsplitCandidate (p : ℕ) [Fact p.Prime] : Prop :=
  p ∣ P.q₁ 0 ∨ p = P.ellDelta ∨
    ∃ (_ : New.PadicPlace p) (τ : D.Φ), (P.crossingExponents D.towerExp p τ).Nonempty

/-- Canonical Option (b) small non-split predicate (`p < x₁` and `D.IsNonsplitCandidate p`). -/
def IsSmallNonsplit (p : ℕ) [Fact p.Prime] : Prop :=
  (p : ℝ) < D.x₁ ∧ D.IsNonsplitCandidate p

/-- Canonical Option (b) finite set of small non-split / ramified primes below `x₁`. -/
def smallNonsplitPrimes : Finset ℕ :=
  open Classical in
  (Finset.range ⌈D.x₁⌉₊).filter fun p ↦
    if hp : p.Prime then @IsNonsplitCandidate P D p ⟨hp⟩ else False

lemma prime_of_mem_smallNonsplitPrimes {p : ℕ} (hp : p ∈ D.smallNonsplitPrimes) : p.Prime := by
  classical
  simp only [smallNonsplitPrimes, Finset.mem_filter, Finset.mem_range] at hp
  by_contra hnp
  rw [dite_eq_right hnp] at hp
  exact hp.2

lemma lt_x₁_of_mem_smallNonsplitPrimes {p : ℕ} (hp : p ∈ D.smallNonsplitPrimes) : (p : ℝ) < D.x₁ := by
  classical
  simp only [smallNonsplitPrimes, Finset.mem_filter, Finset.mem_range] at hp
  exact Nat.lt_ceil.1 hp.1

/-- Characterization of membership in `D.smallNonsplitPrimes` for a prime `p`. -/
lemma mem_smallNonsplitPrimes_iff_isSmallNonsplit {p : ℕ} [hp : Fact p.Prime] :
    p ∈ D.smallNonsplitPrimes ↔ D.IsSmallNonsplit p := by
  classical
  simp only [smallNonsplitPrimes, IsSmallNonsplit, Finset.mem_filter, Finset.mem_range,
    Nat.lt_ceil, dite_eq_left hp.out]

end Data

/-! ### Bounds on `rootDiscr` and `Parameters.logLevelMin` -/

/-- The root discriminant of any number field is at least `1`. -/
lemma one_le_rootDiscr (K : Type*) [Field K] [NumberField K] :
    1 ≤ NumberField.rootDiscr K := by
  rw [NumberField.rootDiscr_def, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero K)
  exact Real.one_le_rpow h1 (by positivity)

/-- If a positive integer `c` lies in `differentIdeal ℤ (𝓞 K)`, then `rootDiscr K ∈ [1, c]`. -/
lemma rootDiscr_mem_Icc {K : Type*} [Field K] [NumberField K] {c : ℕ} (hc : c ≠ 0)
    (h_mem : (c : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)) : NumberField.rootDiscr K ∈ Icc (1 : ℝ) c := by
  refine ⟨one_le_rootDiscr K, ?_⟩
  have h_dvd : (NumberField.discr K).natAbs ∣ c ^ Module.finrank ℚ K := by
    rw [← NumberField.absNorm_differentIdeal K (𝓞 K), ← NumberField.RingOfIntegers.rank,
      ← Ideal.absNorm_span_natCast]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h_mem)
  have h_le : |(NumberField.discr K : ℝ)| ≤ (c : ℝ) ^ (Module.finrank ℚ K : ℝ) := by
    rw [Real.rpow_natCast, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.le_of_dvd (by positivity) h_dvd
  rw [NumberField.rootDiscr_def, Int.cast_abs,
    Real.rpow_inv_le_iff_of_pos (by positivity) c.cast_nonneg
      (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))]
  exact h_le

/-- Mean of logarithms of weights in `[1, exp L]` lies in `[0, L]`. -/
lemma sum_log_div_card_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ} {L : ℝ}
    (hκ : ∀ i : ι, κ i ∈ Icc 1 (exp L)) :
    (∑ i : ι, log (κ i)) / Fintype.card ι ∈ Icc 0 L := by
  have h_log (i : ι) : log (κ i) ∈ Icc 0 L := by
    obtain ⟨h_lower, h_upper⟩ := hκ i
    exact ⟨Real.log_nonneg h_lower, (Real.log_le_iff_le_exp (by positivity)).2 h_upper⟩
  rw [← Fintype.expect_eq_sum_div_card]
  exact ⟨Finset.expect_nonneg fun i _ ↦ (h_log i).1,
    Finset.expect_le Finset.univ_nonempty fun i _ ↦ (h_log i).2⟩

/-- If `7 ≤ L`, `M ∈ [exp L ^ 20, exp L ^ 22]`, and `R ∈ [1, exp L]`, then
`log (M * R / (2 * π)) ∈ [19 * L, 23 * L]`. -/
lemma log_mul_div_two_pi_mem_Icc {M R L : ℝ} (hL : 7 ≤ L) (hM : M ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (hR : R ∈ Icc 1 (exp L)) : log (M * R / (2 * Real.pi)) ∈ Icc (19 * L) (23 * L) := by
  obtain ⟨hM_lower, hM_upper⟩ := hM
  obtain ⟨hR_lower, hR_upper⟩ := hR
  have hM_pos : 0 < M := hM_lower.trans_lt' (by positivity)
  have h_pi_upper : 2 * Real.pi ≤ exp L := by linarith [Real.pi_le_four, Real.add_one_le_exp L]
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    calc exp (19 * L) * (2 * Real.pi) ≤ exp (19 * L) * exp L := by gcongr
      _ = exp L ^ 20 * 1 := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]
        ring_nf
      _ ≤ M * R := by gcongr
  · rw [Real.log_le_iff_le_exp (by positivity)]
    calc M * R / (2 * Real.pi) ≤ M * R := div_le_self (by positivity) (by linarith [Real.two_le_pi])
      _ ≤ exp L ^ 22 * exp L := by gcongr
      _ = exp (23 * L) := mod_cast (Real.exp_natCast_mul 23 L).symm

/-- Bounds on `logLevelMin`: `m * L ≤ P.logLevelMin s m κ M L ≤ 24 * m * L` whenever `2 ≤ m`,
`7 ≤ L`, `κ τ ∈ [1, exp L]`, `M ∈ [exp L ^ 20, exp L ^ 22]`, and `P.absDiscBase * P.q₁ s ≤ exp L`. -/
lemma Parameters.logLevelMin_mem_Icc (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (h_diff_le : (P.absDiscBase * P.q₁ s : ℕ) ≤ exp L) :
    P.logLevelMin s m κ M L ∈ Icc (m * L) (24 * m * L) := by
  have hm_real : (2 : ℝ) ≤ m := mod_cast hm
  have hm_sub : (0 : ℝ) ≤ m - 1 := by linarith
  have h_rootDiscr : NumberField.rootDiscr (P.E s) ∈ Icc (1 : ℝ) (P.absDiscBase * P.q₁ s : ℕ) :=
    ⟨one_le_rootDiscr (P.E s), P.rootDiscr_le_absDiscBase_mul_q₁ s⟩
  set logMean : ℝ := (∑ τ : P.Φ s, log (κ τ)) / Fintype.card (P.Φ s)
  set logScaled : ℝ := log (M * NumberField.rootDiscr (P.E s) / (2 * Real.pi))
  obtain ⟨h_mean_lower, h_mean_upper⟩ : logMean ∈ Icc 0 L := sum_log_div_card_mem_Icc hκ
  obtain ⟨h_scaled_lower, h_scaled_upper⟩ : logScaled ∈ Icc (19 * L) (23 * L) :=
    log_mul_div_two_pi_mem_Icc hL hM (Icc_subset_Icc_right h_diff_le h_rootDiscr)
  change m * logMean + (m - 1) * logScaled - 15 / 2 * L ∈ Icc (m * L) (24 * m * L)
  constructor
  · calc m * L ≤ m * 0 + (m - 1) * (19 * L) - 15 / 2 * L := by nlinarith
      _ ≤ m * logMean + (m - 1) * logScaled - 15 / 2 * L := by gcongr
  · calc m * logMean + (m - 1) * logScaled - 15 / 2 * L
      _ ≤ m * L + (m - 1) * (23 * L) - 15 / 2 * L := by gcongr
      _ ≤ 24 * m * L := by linarith

end New.Tower

end
