import TaylorGalois.PrimeSupply

/-!
# A factorial estimate for the upper quarter of an arithmetic progression

An integral version of Bernoulli's inequality gives the monotonicity of
`(1 + 1/k)^k`. Comparing successive terms then proves the estimate starting
at 184, with all computations carried out in the natural numbers.
-/

namespace TaylorGalois.Primes

private theorem bernoulli_nat (a k : ℕ) :
    (a+1) * (a+1)^k ≤ (a+1) * a^k + k * (a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = a*((a+1)*(a+1)^k) + (a+1)*(a+1)^k := by ring
      _ ≤ a*((a+1)*a^k + k*(a+1)^k) + (a+1)*(a+1)^k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ _ := by
        rw [pow_succ, pow_succ]
        nlinarith only [Nat.zero_le (k*(a+1)^k)]

private theorem growth_step (k : ℕ) :
    (k+1)^(k+1) * (k+1)^k ≤ (k+2)^(k+1) * k^k := by
  have hb := bernoulli_nat (k*(k+2)) k
  rw [show k*(k+2)+1 = (k+1)^2 by ring] at hb
  have hh : (k+1) * ((k+1)^2)^k ≤ (k+2) * (k*(k+2))^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (k+1)^2 by positivity)
    nlinarith only [Nat.mul_le_mul_left (k+2) hb, Nat.zero_le (((k+1)^2)^k)]
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2, pow_mul, pow_two] at hh
  rw [pow_succ, pow_succ]
  exact le_trans (le_of_eq (by ring)) (le_trans hh (le_of_eq (by ring)))

private theorem growth_lower (m : ℕ) (hm : 26 ≤ m) : 8*m^m ≤ 3*(m+1)^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k^k by positivity)
    calc
      _ = (k+1)^(k+1) * (8*k^k) := by ring
      _ ≤ (k+1)^(k+1) * (3*(k+1)^k) := Nat.mul_le_mul_left _ ih
      _ = 3 * ((k+1)^(k+1) * (k+1)^k) := by ring
      _ ≤ 3 * ((k+2)^(k+1) * k^k) := Nat.mul_le_mul_left _ (growth_step k)
      _ = _ := by ring

set_option maxRecDepth 2000 in
theorem fact_refined_of_le {m : ℕ} (hm : 184 ≤ m) : 8^m * m.factorial ≤ (3*m)^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      _ = (8^k * k.factorial) * (8*(k+1)) := by rw [Nat.factorial_succ]; ring
      _ ≤ (3*k)^k * (8*(k+1)) := Nat.mul_le_mul_right _ ih
      _ = (3^k * (k+1)) * (8*k^k) := by rw [mul_pow]; ring
      _ ≤ (3^k * (k+1)) * (3*(k+1)^k) := Nat.mul_le_mul_left _ (growth_lower k (by omega))
      _ = _ := by rw [mul_pow]; ring

theorem fact_refined {m : ℕ} (hm : 2^50 ≤ m) : 8^m * m.factorial ≤ (3*m)^m :=
  fact_refined_of_le (by omega)

end TaylorGalois.Primes
