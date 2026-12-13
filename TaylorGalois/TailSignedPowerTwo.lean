import TaylorGalois.TailSigned
import TaylorGalois.BinomialGalois
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Signed sections whose numerator degree is a power of two

When n+1 is a power of two and k is odd, translating the signed
section by one gives an Eisenstein polynomial at two. This proves
irreducibility for an infinite subfamily without using Schinzel's
general theorem.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial Finset

def signedIntegral (k n : ℕ) : ℤ[X] :=
  (∑ i ∈ range (n+1), X^i) - C 2 * ∑ i ∈ range k, X^i

theorem signedIntegral_coeff (k n i : ℕ) :
    (signedIntegral k n).coeff i = (if i < n+1 then 1 else 0) -
      2 * (if i < k then 1 else 0) := by
  simp [signedIntegral, finsetSum_coeff, coeff_X_pow]

theorem signedIntegral_map {k n : ℕ} (hn : k ≤ n) :
    (signedIntegral k n).map (algebraMap ℤ ℚ) = signed k n := by
  rw [signed, section_split _ _ hn]
  simp only [signedIntegral, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sum,
    Polynomial.map_pow, map_X, map_ofNat, geom]
  norm_num [C_ofNat, sub_eq_add_neg]

theorem signedIntegral_degree {k n : ℕ} (hn : k ≤ n) :
    (signedIntegral k n).natDegree = n := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
    signedIntegral_map hn]
  exact section_degree one_ne_zero hn

theorem signedIntegral_monic {k n : ℕ} (hn : k ≤ n) : (signedIntegral k n).Monic := by
  rw [Monic, leadingCoeff, signedIntegral_degree hn, signedIntegral_coeff]
  simp [not_lt.mpr hn]

theorem signedIntegral_identity {k n : ℕ} (_hn : k ≤ n) :
    signedIntegral k n * (X-1) = X^(n+1) - C 2 * X^k + 1 := by
  rw [signedIntegral, sub_mul, mul_assoc, geom_sum_mul, geom_sum_mul, C_ofNat]
  ring

theorem signedIntegral_eval_one (k n : ℕ) :
    (signedIntegral k n).eval 1 = (n+1 : ℕ) - 2*(k : ℤ) := by
  simp [signedIntegral, eval_finsetSum]

private theorem power_two_shift_reduction {k n r : ℕ} (hn : k ≤ n) (hr : n+1 = 2^r) :
    ((signedIntegral k n).comp (X+1)).map (algebraMap ℤ (ZMod 2)) = X^n := by
  let φ := algebraMap ℤ (ZMod 2)
  let q := ((signedIntegral k n).comp (X+1)).map φ
  have h := congrArg (fun f : ℤ[X] => (f.comp (X+1)).map φ) (signedIntegral_identity hn)
  have hp : ((X : (ZMod 2)[X])+1)^(n+1) = X^(n+1)+1 := by
    rw [hr, add_pow_char_pow (X : (ZMod 2)[X]) 1 2 r, one_pow]
  have hq : q * X = (X : (ZMod 2)[X])^(n+1) := by
    simpa only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp,
      Polynomial.pow_comp, X_comp, C_comp, one_comp, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      map_X, map_C, Polynomial.map_one, Polynomial.ofNat_comp, Polynomial.map_natCast, Polynomial.map_ofNat,
      map_one, map_ofNat, Nat.cast_ofNat, add_sub_cancel_right,
      show (2 : ZMod 2) = 0 by decide,
      show (2 : (ZMod 2)[X]) = 0 by exact CharP.cast_eq_zero _ 2, C_0, zero_mul, sub_zero, hp,
      add_assoc, show (1 : (ZMod 2)[X]) + 1 = 0 by
        simpa only [Nat.cast_two, one_add_one_eq_two] using
          (CharP.cast_eq_zero ((ZMod 2)[X]) 2),
      add_zero] using h
  apply mul_right_cancel₀ (X_ne_zero : (X : (ZMod 2)[X]) ≠ 0)
  simpa only [pow_succ] using hq

/-- The translated signed section is Eisenstein at the ideal (2). -/
theorem signed_power_two_eisenstein {k n r : ℕ} (hn : k ≤ n) (hk : Odd k)
    (hr : 2 ≤ r) (he : n+1 = 2^r) :
    ((signedIntegral k n).comp (X+1)).IsEisensteinAt (Ideal.span {(2 : ℤ)}) := by
  let q := (signedIntegral k n).comp (X+1)
  have hm : q.Monic := by simpa using (signedIntegral_monic hn).comp_X_add_C (1 : ℤ)
  have hd : q.natDegree = n := by
    change ((signedIntegral k n).comp (X+1)).natDegree = n
    rw [natDegree_comp, signedIntegral_degree hn]
    change n * (X+C (1 : ℤ)).natDegree = n
    rw [natDegree_X_add_C, mul_one]
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  apply hm.isEisensteinAt_of_mem_of_notMem hprime.ne_top
  · intro i hi
    rw [Ideal.mem_span_singleton]
    apply (CharP.intCast_eq_zero_iff (ZMod 2) 2 (q.coeff i)).mp
    have h := congrArg (fun f : (ZMod 2)[X] => f.coeff i) (power_two_shift_reduction hn he)
    rw [coeff_map, coeff_X_pow, if_neg (by omega : i ≠ n)] at h
    exact h
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have h0 : q.coeff 0 = (n+1 : ℕ) - 2*(k : ℤ) := by
      change ((signedIntegral k n).comp (X+1)).coeff 0 = _
      rw [coeff_zero_eq_eval_zero, eval_comp]
      simpa using signedIntegral_eval_one k n
    rw [h0]
    have h4 : (4 : ℕ) ∣ n+1 := by
      rw [he]
      exact pow_dvd_pow 2 hr
    obtain ⟨a,ha⟩ := h4
    obtain ⟨b,hb⟩ := hk
    intro h
    obtain ⟨c,hc⟩ := h
    have ha' : ((n+1 : ℕ) : ℤ) = 4*(a : ℤ) := by exact_mod_cast ha
    have hb' : (k : ℤ) = 2*(b : ℤ)+1 := by exact_mod_cast hb
    norm_num at hc
    omega

/-- Irreducibility in every power-of-two numerator degree with odd k. -/
theorem signed_power_two_irreducible {k n r : ℕ} (hn : k ≤ n) (hk : Odd k)
    (hr : 2 ≤ r) (he : n+1 = 2^r) : Irreducible (signed k n) := by
  let q := (signedIntegral k n).comp (X+1)
  have hm : q.Monic := by simpa using (signedIntegral_monic hn).comp_X_add_C (1 : ℤ)
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have hi : Irreducible q := (signed_power_two_eisenstein hn hk hr he).irreducible
    hprime hm.isPrimitive (by
      change 0 < ((signedIntegral k n).comp (X+1)).natDegree
      rw [natDegree_comp, signedIntegral_degree hn]
      change 0 < n * (X+C (1 : ℤ)).natDegree
      rw [natDegree_X_add_C, mul_one]
      have hk0 := hk.pos
      omega)
  have hiq : Irreducible (q.map (algebraMap ℤ ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  change Irreducible (((signedIntegral k n).comp (X+1)).map (algebraMap ℤ ℚ)) at hiq
  rw [Polynomial.map_comp, signedIntegral_map hn] at hiq
  simp only [Polynomial.map_add, map_X, Polynomial.map_one] at hiq
  exact (Binomial.irreducible_comp_iff _ (X+1) (X-1) (by simp) (by simp)).mp hiq

end TaylorGalois.Tail
