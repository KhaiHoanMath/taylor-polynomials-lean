import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-! Prime-uniform congruence lifting for the local different construction. -/

namespace TaylorGalois.LocalDifferent

class PrimeContext where
  prime : ℕ
  prime_isPrime : prime.Prime

abbrev residuePrime [PrimeContext] : ℕ := PrimeContext.prime

instance [PrimeContext] : Fact residuePrime.Prime := ⟨PrimeContext.prime_isPrime⟩

instance [PrimeContext] : NeZero residuePrime := ⟨PrimeContext.prime_isPrime.ne_zero⟩

theorem residuePrime_prime [PrimeContext] : residuePrime.Prime :=
  PrimeContext.prime_isPrime

theorem residuePrime_two_le [PrimeContext] : 2 ≤ residuePrime :=
  residuePrime_prime.two_le

@[simp] theorem residuePrime_ne_zero [PrimeContext] : residuePrime ≠ 0 :=
  residuePrime_prime.ne_zero

/-- A prime power improves every positive ideal-adic congruence by one step
when the ideal contains that prime. -/
theorem pow_prime_sub_mem_succ {R : Type*} [CommRing R]
    (I : Ideal R) {p : ℕ} (hp : p.Prime) (hpI : (p : R) ∈ I)
    {a b : R} {m : ℕ} (hm : 1 ≤ m) (h : a-b ∈ I^m) :
    a^p-b^p ∈ I^(m+1) := by
  obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp (a-b) b
  rw [sub_add_cancel] at hr
  have heq : a^p-b^p = (a-b)^p + (p : R)*(a-b)*b*r := by
    rw [hr]
    ring
  rw [heq]
  apply Ideal.add_mem
  · have hpow := Ideal.pow_mem_pow h p
    rw [← pow_mul] at hpow
    apply Ideal.pow_le_pow_right (I := I) _ hpow
    have hp2 := hp.two_le
    nlinarith
  · have hmul : (p : R)*(a-b) ∈ I*I^m := Ideal.mul_mem_mul hpI h
    rw [← pow_succ'] at hmul
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hmul)

end TaylorGalois.LocalDifferent
