import TaylorGalois.FactorialShiftPrimeAmplify
import TaylorGalois.FactorialShiftPolylogDominance

/-!
# A logarithmic bound for polynomially bounded quadratic-character families

For a fixed degree `h`, amplification with `2*h+1` distinct primes
absorbs the complete-period correlation error for parameters bounded by
`A*n^h`.  The constant is uniform in the finite prime and character sets.
-/

set_option Elab.async false
namespace TaylorGalois.Mittag.PolylogDominance
open Finset Filter

def characterClassBound (B K h : ℕ) : ℕ :=
  2*(2^(2*h+1)*(2*h+1).factorial)*((B+1)*K)^(2*h+1)

theorem eventually_character_classes (A B K h : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Finset ℕ) (D : Finset ℤ),
      (∀ p ∈ P, p.Prime ∧ p ≤ B*n) →
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A*n^h) →
      (∀ d ∈ D, ∀ p ∈ P, Sieve.chi d p = 1) →
      n ≤ K*(Nat.log 2 n+1)*P.card →
      D.card ≤ characterClassBound B K h*(Nat.log 2 n+1)^(2*h+1) := by
  let k := 2*h+1
  let C := 2^k*k.factorial
  filter_upwards [eventually_prime_count_lower K (2*k),
    eventually_prime_count_power (32*C*A^2) K (2*h),
    eventually_gt_atTop 0] with n hcount hpower hn
  intro P D hp hd hc hprime
  have hdom : 32*C*(A*n^h)^2 ≤ P.card^k := by
    have hb := hpower P.card hprime
    have he : 32*C*(A*n^h)^2 = (32*C*A^2)*n^(2*h) := by
      rw [mul_pow,←pow_mul,Nat.mul_comm h 2]
      ring
    rw [he]
    exact hb
  have hb := Sieve.prime_class_bound_power (k:=k) hn (by dsimp [k]; omega)
    hp hd hc (hcount P.card hprime) hprime hdom
  simpa only [characterClassBound,k,C,mul_pow,mul_assoc] using hb

end TaylorGalois.Mittag.PolylogDominance
