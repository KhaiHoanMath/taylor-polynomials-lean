import TaylorGalois.PrimeZetaPairs
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Prime powers dividing an integral ideal

The sum of `log N(P)` over all prime powers `P^(m+1)` dividing a
nonzero integral ideal `I` is `log N(I)`. This finite identity gives the
coefficients in the convolution with the ideal series.
-/

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace TaylorGalois.PrimeZeta

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private lemma power_sum (I : (Ideal R)⁰) (v : HeightOneSpectrum R) (z : ℂ) :
    (∑' m : ℕ, if v.asIdeal ^ (m+1) ∣ I.val then z else 0) =
      (multiplicity v.asIdeal I.val : ℂ) * z := by
  have hf := FiniteMultiplicity.of_prime_left v.prime (nonZeroDivisors.coe_ne_zero I)
  let k := multiplicity v.asIdeal I.val
  have h (m : ℕ) : v.asIdeal ^ (m+1) ∣ I.val ↔ m ∈ Finset.range k := by
    rw [hf.pow_dvd_iff_le_multiplicity, Finset.mem_range]
    exact Nat.add_one_le_iff
  rw [tsum_eq_sum (s := Finset.range k) (fun m hm => if_neg (mt (h m).mp hm))]
  calc
    _ = ∑ _ ∈ Finset.range k, z :=
      Finset.sum_congr rfl fun m hm => if_pos ((h m).mpr hm)
    _ = _ := by simp [k]

private lemma multiplicity_zero {I : (Ideal R)⁰} {v : HeightOneSpectrum R}
    (h : ¬v.asIdeal ∣ I.val) : multiplicity v.asIdeal I.val = 0 := by
  by_contra hne
  have hf := FiniteMultiplicity.of_prime_left v.prime (nonZeroDivisors.coe_ne_zero I)
  apply h
  simpa only [pow_one] using hf.pow_dvd_iff_le_multiplicity.mpr (Nat.one_le_iff_ne_zero.mpr hne)

variable {K : Type*} [Field K] [NumberField K]

lemma log_factor_sum (I : (Ideal (𝓞 K))⁰) (z : ℂ) :
    (∑' v : HeightOneSpectrum (𝓞 K), ∑' m : ℕ,
      if v.asIdeal ^ (m+1) ∣ I.val then (Real.log v.asIdeal.absNorm : ℂ) * z else 0) =
      (Real.log I.val.absNorm : ℂ) * z := by
  let S := (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero I)).toFinset
  have hmem (v : HeightOneSpectrum (𝓞 K)) : v ∈ S ↔ v.asIdeal ∣ I.val :=
    Set.Finite.mem_toFinset _
  have hz (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
      multiplicity v.asIdeal I.val = 0 :=
    multiplicity_zero (mt (hmem v).mpr hv)
  have hprod : (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I.val) = I.val := by
    rw [← finprod_eq_prod_of_mulSupport_subset]
    · exact Ideal.finprod_heightOneSpectrum_pow_multiplicity (nonZeroDivisors.coe_ne_zero I)
    · intro v hv
      by_contra h
      exact hv (by simp only [hz v h, pow_zero])
  have hlog := congrArg (fun J : Ideal (𝓞 K) => Real.log (J.absNorm : ℝ)) hprod
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at hlog
  rw [Real.log_prod] at hlog
  · simp only [Real.log_pow] at hlog
    simp only [power_sum]
    rw [tsum_eq_sum (s := S) (fun v hv => by rw [hz v hv, Nat.cast_zero, zero_mul]), ← hlog,
      Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  · intro v _
    have hne : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hne)

end TaylorGalois.PrimeZeta
