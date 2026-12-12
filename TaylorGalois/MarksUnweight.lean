import TaylorGalois.MarksFrobenius
import Mathlib.NumberTheory.Chebyshev

/-!
# Removing the logarithmic prime weights

For a nonnegative bounded weight, the error in replacing `log p` by
`log N` is bounded by the corresponding unweighted Chebyshev error times
the bound on the weight. The number of degree-one prime ideals above
a prime is at most the degree, and for ℚ it is one.
-/

namespace TaylorGalois.Marks
open Filter Topology Finset Real NumberField IsDedekindDomain PrimeZeta

private theorem theta_error :
    Tendsto (fun N : ℕ => ((Nat.primeCounting N:ℝ)*log N - Chebyshev.theta N) / N)
      atTop (𝓝 0) := by
  have ht := Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < log (N:ℝ) := log_pos (by linarith)
  have he := Chebyshev.primeCounting_eq_theta_div_log_add_integral hN'
  rw [Nat.floor_natCast] at he
  simp only [Function.comp_apply, he]
  have hp : (0:ℝ) < N := by linarith
  field_simp
  ring

private theorem theta_error_bound {g : ℕ → ℝ} {d : ℝ}
    (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ d) (N : ℕ) :
    let E := (∑ p ∈ Nat.primesLE N, g p) * log N -
      ∑ p ∈ Nat.primesLE N, g p * log p
    0 ≤ E ∧ E ≤ d * ((Nat.primeCounting N:ℝ) * log N - Chebyshev.theta N) := by
  have hsum : (Nat.primeCounting N:ℝ) * log N - Chebyshev.theta N =
      ∑ p ∈ Nat.primesLE N, (log N - log p) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
      Chebyshev.theta_eq_sum_primesLE_log]
  have hlog (p : ℕ) (hp : p ∈ Nat.primesLE N) : 0 ≤ log N - log p := by
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr hprime.pos) (Nat.cast_le.mpr hle))
  dsimp only
  rw [sum_mul, ← sum_sub_distrib, hsum, mul_sum]
  simp_rw [← mul_sub]
  exact ⟨sum_nonneg fun p hp => mul_nonneg (hg p (Nat.mem_primesLE.mp hp).2).1 (hlog p hp),
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      (hg p (Nat.mem_primesLE.mp hp).2).2 (hlog p hp)⟩

/-- A weighted prime number theorem implies its unweighted version for
every bounded nonnegative multiplicity. -/
theorem unweight {g : ℕ → ℝ} {d : ℝ}
    (hg : ∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p ≤ d)
    (ht : Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N, g p * log p) / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N, g p) * log N / N) atTop (𝓝 1) := by
  have hu := ht.add (theta_error.const_mul d)
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu ?_ ?_
  · exact fun N => div_le_div_of_nonneg_right
      (sub_nonneg.mp (theta_error_bound hg N).1) (Nat.cast_nonneg _)
  · intro N
    dsimp only
    rw [← mul_div_assoc, ← add_div, add_comm]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mp (theta_error_bound hg N).2)
      (Nat.cast_nonneg _)

/-- The degree-one primes form a subset of all primes over `p`. -/
theorem card_norm_le (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    Finite (PrimesOfNorm K p) ∧ Nat.card (PrimesOfNorm K p) ≤ Module.finrank ℚ K := by
  let f : PrimesOfNorm K p → {v : HeightOneSpectrum (𝓞 K) // below v = p} :=
    fun v => ⟨v.val,by
      obtain ⟨e,he,_,hb,heq⟩ := below_spec v.val
      apply (Nat.prime_dvd_prime_iff_eq hb hp).mp
      exact (dvd_pow_self _ he.ne').trans (dvd_of_eq (heq.symm.trans v.property))⟩
  have hf : Function.Injective f := by
    intro v w h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  have := (below_card K p).1
  exact ⟨Finite.of_injective f hf,(Nat.card_le_card_of_injective f hf).trans (below_card K p).2⟩

theorem card_norm_rat {p : ℕ} (hp : p.Prime) : Nat.card (PrimesOfNorm ℚ p) = 1 := by
  have hdim : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [RingOfIntegers.rank]
    let A : Algebra ℚ ℚ := DivisionRing.toRatAlgebra
    have hA : A = Algebra.id ℚ := Subsingleton.elim _ _
    change @Module.finrank ℚ ℚ _ _ (@Algebra.toModule ℚ ℚ _ _ A) = 1
    rw [hA]
    exact Module.finrank_self _
  let I := Ideal.span {(p:𝓞 ℚ)}
  have hn : I.absNorm = p := by rw [Ideal.absNorm_span_natCast,hdim,pow_one]
  have hi : I.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hn]; exact hp)
  have hne : I ≠ ⊥ := by
    intro h
    rw [h,Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn.symm
  have hupper := (card_norm_le ℚ hp).2
  rw [← RingOfIntegers.rank, hdim] at hupper
  exact le_antisymm hupper
    (Nat.card_pos_iff.mpr ⟨⟨⟨⟨I,hi,hne⟩,hn⟩⟩,(card_norm_le ℚ hp).1⟩)

/-- Prime-norm Chebyshev asymptotic on the rational-prime scale. -/
def WeightedPrimeNorm (K : Type) [Field K] [NumberField K] : Prop :=
  Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N,
    (Nat.card (PrimesOfNorm K p):ℝ) * log p) / N) atTop (𝓝 1)

private theorem plain_norm_limit (K : Type) [Field K] [NumberField K]
    (h : WeightedPrimeNorm K) :
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N, normPrimeCount K p) * log N / N)
      atTop (𝓝 1) :=
  unweight (d := Module.finrank ℚ K) (fun _ hp =>
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_norm_le K hp).2⟩) h

theorem prime_counting_limit (h : WeightedPrimeNorm ℚ) :
    Tendsto (fun N : ℕ => (Nat.primeCounting N:ℝ) * log N / N) atTop (𝓝 1) := by
  apply (plain_norm_limit ℚ h).congr
  intro N
  have he : ∑ p ∈ Nat.primesLE N, normPrimeCount ℚ p = ∑ _ ∈ Nat.primesLE N, (1:ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    rw [normPrimeCount,card_norm_rat (Nat.mem_primesLE.mp hp).2,Nat.cast_one]
  simp only [he,sum_const,nsmul_eq_mul,mul_one,Nat.primesLE_card_eq_primeCounting]

/-- Divide the unweighted count by the rational prime count. -/
theorem prime_norm_average_of_weighted (K : Type) [Field K] [NumberField K]
    (hK : WeightedPrimeNorm K) (hQ : WeightedPrimeNorm ℚ) :
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N, (Nat.card (PrimesOfNorm K p):ℝ)) /
      (Nat.primeCounting N:ℝ)) atTop (𝓝 1) := by
  have ht := (plain_norm_limit K hK).div (prime_counting_limit hQ) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast show 1 < N by omega)
  have hpos : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Pi.div_apply,normPrimeCount,mul_div_assoc _ _ (N:ℝ)]
  exact mul_div_mul_right _ _ (div_pos hlog hpos).ne'

theorem primeNormNatural_of_weighted
    (h : ∀ (K : Type) [Field K] [NumberField K], WeightedPrimeNorm K) : PrimeNormNatural :=
  fun K _ _ => prime_norm_average_of_weighted K (h K) (h ℚ)

end TaylorGalois.Marks
