import TaylorGalois.FactorialShiftAmplify
import TaylorGalois.FactorialShiftPrimeProducts

set_option Elab.async false

/-!
# Arbitrary-power amplification of common quadratic-residue tests

Products of `k` distinct test primes give the amplification. The only
distribution input is an explicit lower bound on the number of primes;
the character moment is the elementary complete-period bound already
proved in this project.
-/

namespace TaylorGalois.Sieve
open Finset Mittag.PrimeProducts

/-- A finite quantitative logarithmic-power estimate. The parameter
height `R` is arbitrary: it only appears in the explicit dominance
condition, allowing polynomially growing square-class representatives. -/
theorem prime_class_bound_power {D : Finset ℤ} {P : Finset ℕ} {R B K n k : ℕ}
    (hn : 0 < n) (hk : 0 < k)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n)
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R)
    (hc : ∀ d ∈ D, ∀ p ∈ P, chi d p = 1)
    (hcard : 2*k ≤ P.card)
    (hprime : n ≤ K*(Nat.log 2 n+1)*P.card)
    (hdom : 32*(2^k*k.factorial)*R^2 ≤ P.card^k) :
    D.card ≤ 2*(2^k*k.factorial)*((B+1)*K*(Nat.log 2 n+1))^k := by
  apply class_bound_of_power_amplification hn hprime
  apply class_bound_of_test_set (A := kProducts P k) hd
  · intro a ha
    have hle := (mem_Icc.mp (kProducts_subset_Icc
      (fun p hp' => (hp p hp').1) (fun p hp' => (hp p hp').2) ha)).2
    apply mem_range.mpr
    apply hle.trans_lt
    apply Nat.pow_lt_pow_left _ hk.ne'
    rw [add_mul, one_mul]
    omega
  · intro d hd' a ha
    exact chi_kProducts (hc d hd') ha
  · exact pow_card_le_factorial_mul_card (fun p hp' => (hp p hp').1) hcard
  · exact hdom

end TaylorGalois.Sieve
