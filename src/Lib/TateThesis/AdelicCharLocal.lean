module

public import Lib.TateThesis.AdelicChar

@[expose] public section

namespace GroundTheory.Global

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

open Classical in
def finiteAdeleSingleAdd (v : HeightOneSpectrum (𝓞 K)) :
    v.adicCompletion K →+ FiniteAdeleRing (𝓞 K) K where
  toFun x := RestrictedProduct.single
    (fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletionIntegers K) v x
  map_zero' := Subtype.ext (Pi.single_zero (M := fun u : HeightOneSpectrum (𝓞 K) =>
    u.adicCompletion K) v)
  map_add' x y := Subtype.ext (Pi.single_add (f := fun u : HeightOneSpectrum (𝓞 K) =>
    u.adicCompletion K) v x y)

open Classical in
theorem finiteAdeleSingleAdd_apply (v u : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    finiteAdeleSingleAdd v x u =
      Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) => u.adicCompletion K) v x u := rfl

@[simp]
theorem finiteAdeleSingleAdd_apply_self (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    finiteAdeleSingleAdd v x v = x := by
  classical
  rw [finiteAdeleSingleAdd_apply]
  exact Pi.single_eq_same v x

theorem finiteAdeleSingleAdd_apply_of_ne {v u : HeightOneSpectrum (𝓞 K)} (h : u ≠ v)
    (x : v.adicCompletion K) : finiteAdeleSingleAdd v x u = 0 := by
  classical
  rw [finiteAdeleSingleAdd_apply]
  exact Pi.single_eq_of_ne h x

def finiteAdeleInr : FiniteAdeleRing (𝓞 K) K →+ 𝔸[K] :=
  (AddMonoidHom.inr (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) :
    FiniteAdeleRing (𝓞 K) K →+ InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

@[simp] theorem finiteAdeleInr_fst (a : FiniteAdeleRing (𝓞 K) K) : (finiteAdeleInr a).1 = 0 :=
  rfl

@[simp] theorem finiteAdeleInr_snd (a : FiniteAdeleRing (𝓞 K) K) : (finiteAdeleInr a).2 = a :=
  rfl

def finitePlaceIncl (v : HeightOneSpectrum (𝓞 K)) : v.adicCompletion K →+ 𝔸[K] :=
  finiteAdeleInr.comp (finiteAdeleSingleAdd v)

theorem finitePlaceIncl_apply (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    finitePlaceIncl v x = finiteAdeleInr (finiteAdeleSingleAdd v x) := rfl

def infiniteAdeleInl : InfiniteAdeleRing K →+ 𝔸[K] :=
  (AddMonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) :
    InfiniteAdeleRing K →+ InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)

@[simp] theorem infiniteAdeleInl_fst (x : InfiniteAdeleRing K) : (infiniteAdeleInl x).1 = x :=
  rfl

@[simp] theorem infiniteAdeleInl_snd (x : InfiniteAdeleRing K) : (infiniteAdeleInl x).2 = 0 :=
  rfl

theorem infiniteAdeleInl_add_finiteAdeleInr (x : 𝔸[K]) :
    infiniteAdeleInl x.1 + finiteAdeleInr x.2 = x := by
  have h : infiniteAdeleInl x.1 + finiteAdeleInr x.2 = (x.1 + 0, 0 + x.2) := rfl
  simpa using h

variable (K) in
def localAdelicChar (v : HeightOneSpectrum (𝓞 K)) : AddChar (v.adicCompletion K) Circle :=
  (adelicChar K).compAddMonoidHom (finitePlaceIncl v)

theorem localAdelicChar_apply (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K) :
    localAdelicChar K v y = adelicChar K (finitePlaceIncl v y) := rfl

theorem addChar_map_finsetSum {ι A : Type*} [AddCommMonoid A] (χ : AddChar A Circle)
    (s : Finset ι) (f : ι → A) : χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem coe_sub_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (a b : K) :
    ((a - b : K) : v.adicCompletion K) = (a : v.adicCompletion K) - (b : v.adicCompletion K) := by
  have hc : ∀ z : K, (z : v.adicCompletion K) = algebraMap K (v.adicCompletion K) z :=
    fun z => by simp [algebraMap_adicCompletion]
  rw [hc, hc, hc, map_sub]

theorem exists_sub_mem_adicCompletionIntegers_and_forall_ne (v : HeightOneSpectrum (𝓞 K))
    (y : v.adicCompletion K) :
    ∃ k : K, y - k ∈ v.adicCompletionIntegers K ∧
      ∀ u ≠ v, (k : u.adicCompletion K) ∈ u.adicCompletionIntegers K := by
  classical
  have hU : IsOpen {z : v.adicCompletion K | y - z ∈ v.adicCompletionIntegers K} :=
    (Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage
      (continuous_const.sub continuous_id)
  obtain ⟨z, hz⟩ := (denseRange_algebraMap (K := K) v).exists_mem_open hU ⟨y, by simp⟩
  obtain ⟨k, hkS, hkn⟩ := _root_.UpperTheory.Reformulated.B.ExistsValuationSubLeOne.exists_valuation_sub_le_one {v} (fun _ => z)
  refine ⟨k, ?_, fun u hu => ?_⟩
  · have h1 := (coe_mem_adicCompletionIntegers_iff v (k - z)).mpr (hkS v (Finset.mem_singleton_self v))
    have h2 : y - (k : v.adicCompletion K) =
        (y - (z : v.adicCompletion K)) - ((k - z : K) : v.adicCompletion K) := by
      rw [coe_sub_adicCompletion]
      ring
    rw [h2]
    have hz' : y - (z : v.adicCompletion K) ∈ v.adicCompletionIntegers K := hz
    exact sub_mem hz' h1
  · exact (coe_mem_adicCompletionIntegers_iff u k).mpr (hkn u (by simpa using hu))

theorem localAdelicChar_eq_one_of_mem {v : HeightOneSpectrum (𝓞 K)} {y : v.adicCompletion K}
    (hy : y ∈ localInvDifferent v) : localAdelicChar K v y = 1 := by
  rw [localAdelicChar_apply, adelicChar_of_mem_invDifferentAdeles]
  · simp [finitePlaceIncl_apply]
  · refine mem_invDifferentAdeles.mpr fun u => ?_
    rw [finitePlaceIncl_apply, finiteAdeleInr_snd]
    by_cases hu : u = v
    · subst hu
      rwa [finiteAdeleSingleAdd_apply_self]
    · rw [finiteAdeleSingleAdd_apply_of_ne hu]
      exact zero_mem _

theorem localAdelicChar_eq (v : HeightOneSpectrum (𝓞 K)) (y : v.adicCompletion K) {k : K}
    (hk : y - k ∈ localInvDifferent v)
    (hk' : ∀ u ≠ v, (k : u.adicCompletion K) ∈ localInvDifferent u) :
    localAdelicChar K v y = 𝐞 (Algebra.trace ℚ K k) := by
  rw [localAdelicChar_apply, adelicChar_eq (k := k)]
  · rw [finitePlaceIncl_apply, finiteAdeleInr_fst, zero_sub, map_neg (infiniteTrace K), neg_neg,
      infiniteTrace_algebraMap]
  · intro u
    show finiteAdeleSingleAdd v y u - (k : u.adicCompletion K) ∈ localInvDifferent u
    by_cases hu : u = v
    · subst hu
      rwa [finiteAdeleSingleAdd_apply_self]
    · rw [finiteAdeleSingleAdd_apply_of_ne hu, zero_sub]
      exact neg_mem (hk' u hu)

theorem localAdelicChar_coe (v : HeightOneSpectrum (𝓞 K)) {k : K}
    (hk' : ∀ u ≠ v, (k : u.adicCompletion K) ∈ localInvDifferent u) :
    localAdelicChar K v k = 𝐞 (Algebra.trace ℚ K k) :=
  localAdelicChar_eq v _ (by rw [sub_self]; exact zero_mem _) hk'

theorem forall_localAdelicChar_mul_eq_one_iff (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) :
    (∀ a ∈ v.adicCompletionIntegers K, localAdelicChar K v (a * x) = 1) ↔
      x ∈ localInvDifferent v := by
  refine ⟨fun h => ?_, fun hx a ha => localAdelicChar_eq_one_of_mem
    (mul_mem_localInvDifferent ha hx)⟩
  obtain ⟨k, hk, hk'⟩ := exists_sub_mem_adicCompletionIntegers_and_forall_ne v x
  have htr : ∀ a : 𝓞 K,
      Algebra.trace ℚ K (k * algebraMap (𝓞 K) K a) ∈ (algebraMap ℤ ℚ).range := by
    intro a
    have hb' : ∀ u ≠ v, ((k * algebraMap (𝓞 K) K a : K) : u.adicCompletion K) ∈
        localInvDifferent u := fun u hu => mem_localInvDifferent_of_mem (by
      rw [coe_mul_adicCompletion]
      exact mul_mem (hk' u hu) (coe_algebraMap_mem_adicCompletionIntegers u a))
    have h1 := localAdelicChar_coe v hb'
    have hbx : ((k * algebraMap (𝓞 K) K a : K) : v.adicCompletion K) =
        ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) * x -
          ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) * (x - k) := by
      rw [coe_mul_adicCompletion]
      ring
    rw [hbx, AddChar.map_sub_eq_div, h _ (coe_algebraMap_mem_adicCompletionIntegers v a),
      localAdelicChar_eq_one_of_mem (mul_mem_localInvDifferent
        (coe_algebraMap_mem_adicCompletionIntegers v a) (mem_localInvDifferent_of_mem hk)),
      div_one, eq_comm, fourierChar_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, by exact_mod_cast hn.symm⟩
  have hk_mem := (forall_mul_mem_iff_forall_trace_mem K k).mpr htr
  intro y hy
  obtain ⟨z, hz⟩ := hk_mem y hy
  have : x * ((algebraMap (𝓞 K) K y : K) : v.adicCompletion K) =
      ((k * algebraMap (𝓞 K) K y : K) : v.adicCompletion K) +
        (x - k) * ((algebraMap (𝓞 K) K y : K) : v.adicCompletion K) := by
    rw [coe_mul_adicCompletion]
    ring
  rw [this, ← hz]
  exact add_mem (coe_algebraMap_mem_adicCompletionIntegers v z)
    (mul_mem hk (coe_algebraMap_mem_adicCompletionIntegers v y))

end

end GroundTheory.Global
