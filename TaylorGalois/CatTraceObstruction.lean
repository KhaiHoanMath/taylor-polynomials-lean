import TaylorGalois.CatTraceProduct
import TaylorGalois.CatFrobInertia
import TaylorGalois.PermutationGalois
import TaylorGalois.WindowBounds
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The global trace obstruction for large Catalan blocks

Every translate has trace in the ring of integers of the splitting field.
Multiplication over translates descends the obstruction to an ordinary
nonzero integer. Its archimedean upper bound contradicts divisibility by
every prime in the window.
-/

open NumberField Polynomial Finset MulAction IsDedekindDomain
open scoped Pointwise Classical
noncomputable section
namespace TaylorGalois.Catalan.TraceProduct

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {n : ℕ}

private def restrictAut (σ : Gal(K/ℚ)) : 𝓞 K →+* 𝓞 K :=
  RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom

private theorem fixed_integer (z : 𝓞 K) (h : ∀ σ, restrictAut σ z = z) :
    ∃ m : ℤ, (m : 𝓞 K) = z := by
  have hf : ∀ σ : Gal(K/ℚ), σ (z : K) = (z : K) := fun σ =>
    congrArg (algebraMap (𝓞 K) K) (h σ)
  obtain ⟨q,hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (z : K)).mpr hf
  have hi : IsIntegral ℤ (z : K) := RingOfIntegers.isIntegral_coe z
  rw [← hq] at hi
  have hq' : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ K)).mp hi
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq'
  refine ⟨m, RingOfIntegers.ext ?_⟩
  calc
    ((m : 𝓞 K) : K) = (m : K) := map_intCast (algebraMap (𝓞 K) K) m
    _ = algebraMap ℚ K q := by rw [← hm]; simp
    _ = (z : K) := hq

omit [IsGalois ℚ K] in
private theorem window_dvd {z : ℤ}
    (h : ∀ p : ℕ, p.Prime → n+1 < p → p ≤ 2*n →
      ∀ P : HeightOneSpectrum (𝓞 K), (∀ m : ℕ, (m:𝓞 K) ∈ P.asIdeal ↔ p ∣ m) →
        (z:𝓞 K) ∈ P.asIdeal) : (∏ p ∈ Primes.window n, p) ∣ z.natAbs := by
  apply prod_primes_dvd _ fun _ hp => (mem_filter.mp hp).2.prime
  intro p hp
  obtain ⟨hi,hp'⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  obtain ⟨P,hP⟩ := Reciprocal.prime_above K hp'
  apply (hP z.natAbs).mp
  have hz := h p hp' hl hu P hP
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 z with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Int.cast_neg]
    exact P.asIdeal.neg_mem hz

variable [Fact ((Q ℚ n).map (algebraMap ℚ K)).Splits]

omit [IsGalois ℚ K] in
private theorem trace_total (hn : 1 ≤ n) (hi : Irreducible (Q ℚ n)) :
    ∑ i : (Q ℚ n).rootSet K, whole i = -1 := by
  have h₁ : (Q (𝓞 K) n).nextCoeff = 1 := by
    rw [Polynomial.nextCoeff, (Q_monic n).2, if_neg (by omega), coeff_Q hn, c_one, Nat.cast_one]
  rw [whole_factor hi.separable (Fact.out :
    ((Q ℚ n).map (algebraMap ℚ K)).Splits),prod_X_sub_C_nextCoeff] at h₁
  exact neg_eq_iff_eq_neg.mp h₁

omit [IsGalois ℚ K] [Fact ((Q ℚ n).map (algebraMap ℚ K)).Splits] in
private theorem whole_bound (hn : 1 ≤ n) (φ : K →ₐ[ℚ] ℂ) (i : (Q ℚ n).rootSet K) :
    ‖(φ.toRingHom.comp (algebraMap (𝓞 K) K)) (whole i)‖ ≤ 4 := by
  change ‖φ i.val‖ ≤ 4
  apply le_of_lt
  apply norm_lt_four hn
  have h := (mem_rootSet.mp i.property).2
  rw [← eval_map_algebraMap, map_Q] at h
  rw [← map_Q φ.toRingHom]
  exact Polynomial.IsRoot.map (f := φ.toRingHom) h

set_option maxHeartbeats 1000000 in
theorem obstruction (hn : 32768 ≤ n) (hi : Irreducible (Q ℚ n))
    {B : Set ((Q ℚ n).rootSet K)} (hB : IsBlock (Gal.galActionHom (Q ℚ n) K).range B)
    (hm : 10*Nat.log 2 n ≤ B.ncard) (hsmall : B.ncard < n)
    (hlocal : ∀ p : ℕ, p.Prime → n+1 < p → p ≤ 2*n →
      ∀ P : HeightOneSpectrum (𝓞 K), (∀ m : ℕ, (m:𝓞 K) ∈ P.asIdeal ↔ p ∣ m) →
      ∃ σ : (Gal.galActionHom (Q ℚ n) K).range,
        trace whole (σ • B) ∈ P.asIdeal ∨
        trace whole (σ • B) - 2*(B.ncard:𝓞 K) + (2*(n:𝓞 K)+1) ∈ P.asIdeal) :
    False := by
  let G := (Gal.galActionHom (Q ℚ n) K).range
  have : IsPretransitive G ((Q ℚ n).rootSet K) := gal_range_pretransitive (Q ℚ n) hi
  have hc : Nat.card ((Q ℚ n).rootSet K) = n := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable
      (Fact.out : ((Q ℚ n).map (algebraMap ℚ K)).Splits),(Q_monic n).2]
  have hne : B.Nonempty := (Set.ncard_pos B.toFinite).mp (by
    have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n by omega)
    omega)
  let u : (Q ℚ n).rootSet K → 𝓞 K := whole
  have hfix (σ : Gal(K/ℚ)) : restrictAut σ (product G u B n) = product G u B n := by
    let g : G := ⟨_,Gal.restrict (Q ℚ n) K σ,rfl⟩
    apply invariant (g := g)
    intro i
    exact RingOfIntegers.ext (Gal.galActionHom_restrict (Q ℚ n) K σ i).symm
  have act (g : G) : ∃ σ : 𝓞 K →+* 𝓞 K, ∀ i, σ (u i) = u (g • i) := by
    obtain ⟨g,τ,rfl⟩ := g
    obtain ⟨σ,rfl⟩ := Gal.restrict_surjective (Q ℚ n) K τ
    exact ⟨restrictAut σ,fun i =>
      RingOfIntegers.ext (Gal.galActionHom_restrict (Q ℚ n) K σ i).symm⟩
  obtain ⟨z,hz⟩ := fixed_integer _ hfix
  have hz0 : z ≠ 0 := by
    intro e
    apply product_ne_zero hB hne hsmall act (trace_total (by omega) hi)
    rw [← hz,e,Int.cast_zero]
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hb := product_bound _ (by omega) hc hB hne hsmall hm (whole_bound (by omega) φ) hz
  have hd : (∏ p ∈ Primes.window n, p) ∣ z.natAbs := by
    apply window_dvd (K := K)
    intro p hp hl hu P hP
    obtain ⟨g,hg⟩ := hlocal p hp hl hu P hP
    rw [hz]
    exact product_mem (g := g) hg
  have hw := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) hd
  exact (Primes.two_pow_lt_window_large hn).not_ge
    (hw.trans (hb.trans (Nat.pow_le_pow_right (by decide) (by omega))))

end TaylorGalois.Catalan.TraceProduct
