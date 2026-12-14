import TaylorGalois.HalfHighChebyshev

/-! # Small-prime valuations of the Chebyshev ratio -/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias

theorem cheb_v_sum {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Ratio.v p (cheb N) =
      ∑ k ∈ Ico 1 (log p N+1), High.slope (N/p^k) := by
  have hf (j : ℕ) : ((N/j)!).factorization p =
      ∑ k ∈ Ico 1 (log p N+1), (N/j)/p^k :=
    factorization_factorial hp ((log_mono_right (Nat.div_le_self N j)).trans_lt (by omega))
  have hN := factorization_factorial hp (show log p N < log p N+1 by omega)
  simp only [Ratio.v,cheb,factorization_mul (factorial_ne_zero _) (factorial_ne_zero _),
    factorization_mul (mul_ne_zero (factorial_ne_zero _) (factorial_ne_zero _))
      (factorial_ne_zero _),Finsupp.add_apply,Nat.cast_add]
  rw [hN,hf 30,hf 2,hf 3,hf 5]
  simp only [Nat.cast_sum,High.slope,sum_add_distrib,sum_sub_distrib,
    Nat.div_div_eq_div_mul]
  simp only [mul_comm 30 _,mul_comm 2 _,mul_comm 3 _,mul_comm 5 _]
  ring

theorem cheb_v_bound {p : ℕ} (hp : p.Prime) (N : ℕ) :
    0 ≤ Ratio.v p (cheb N) ∧ Ratio.v p (cheb N) ≤ log p N := by
  rw [cheb_v_sum hp N]
  constructor
  · exact sum_nonneg fun k hk => (High.slope_control _).1.1
  · calc
      _ ≤ ∑ _k ∈ Ico 1 (log p N+1), (1:ℤ) :=
        sum_le_sum fun k hk => (High.slope_control _).1.2
      _ = _ := by simp

end TaylorGalois.Primes.HalfHigh
