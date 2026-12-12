import TaylorGalois.Binomial
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Central

/-!
# Small-degree prime witnesses from integral translations

The arithmetic is evaluated by the kernel. Computing binomial
coefficients as factorial quotients avoids expanding Pascal's recursion.
-/

namespace TaylorGalois.Central
open Polynomial Binomial Finset

def bin (m r : ℕ) : ℕ :=
  if r ≤ m then m.factorial / (r.factorial * (m-r).factorial) else 0

theorem bin_eq (m r : ℕ) : bin m r = m.choose r := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Coefficient of X^i in Cₙ(X+c), including all terms of lower index. -/
def translated (c i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => translated c i m + bin m i * bin (2*m) m * c^(m-i)

theorem translated_sum (c i m : ℕ) :
    translated c i m = ∑ r ∈ range m, r.choose i * r.centralBinom * c^(r-i) := by
  induction m with
  | zero => simp [translated]
  | succ m ih => rw [translated, sum_range_succ, ih, bin_eq, bin_eq, Nat.centralBinom_eq_two_mul_choose]

theorem translated_coeff (c i n : ℕ) :
    (taylor (c:ℚ) (central ℚ n)).coeff i = (translated c i (n+1) : ℚ) := by
  rw [taylor_coeff, translated_sum]
  simp only [central, C_mul_X_pow_eq_monomial, map_sum, hasseDeriv_monomial,
    eval_finsetSum, eval_monomial, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

def Check (n p c : ℕ) : Prop :=
  ¬p^2 ∣ translated c 0 (n+1) ∧ ¬p ∣ translated c p (n+1) ∧
    ∀ i : Fin p, p ∣ translated c i.val (n+1)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem check11 : Check 11 7 3 := by
  unfold Check
  decide +kernel

theorem check12 : Check 12 7 3 := by
  unfold Check
  decide +kernel

theorem check13 : Check 13 7 3 := by
  unfold Check
  decide +kernel

theorem check22 : Check 22 13 6 := by
  unfold Check
  decide +kernel

theorem check23 : Check 23 13 6 := by
  unfold Check
  decide +kernel

theorem check24 : Check 24 13 6 := by
  unfold Check
  decide +kernel

theorem check25 : Check 25 13 6 := by
  unfold Check
  decide +kernel

end TaylorGalois.Central
