import TaylorGalois.WindowError
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Chebyshev's factorial ratio at multiples of 240

We use (30m)! m! / ((15m)! (10m)! (6m)!), represented as a
quotient of binomial products. Vandermonde at a fixed block size
gives the lower estimates, and a weighted expansion the upper ones.
-/

namespace TaylorGalois.Primes.High
open Nat Finset

def top (u : ℕ) := (240*u).choose (120*u) * (120*u).choose (80*u)
def bot (u : ℕ) := (48*u).choose (40*u)

theorem top_pos (u : ℕ) : 0 < top u := Nat.mul_pos (choose_pos (by omega)) (choose_pos (by omega))
theorem bot_pos (u : ℕ) : 0 < bot u := choose_pos (by omega)

private theorem repeated (a b t : ℕ) (h : 2^t ≤ a.choose b) (u : ℕ) :
    2^(t*u) ≤ (a*u).choose (b*u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, Nat.mul_succ a, Nat.mul_succ b, pow_add, Nat.add_choose_eq]
    exact (Nat.mul_le_mul ih h).trans (single_le_sum
      (f := fun ij : ℕ × ℕ => (a*u).choose ij.1 * a.choose ij.2)
      (fun _ _ => Nat.zero_le _) (show (b*u,b) ∈ antidiagonal (b*u+b) from mem_antidiagonal.mpr rfl))


private theorem weighted {a b t w : ℕ} (h : (w+1)^a ≤ 2^t*w^b) (u : ℕ) :
    (a*u).choose (b*u) ≤ 2^(t*u) := by
  have hh := Nat.pow_le_pow_left h u
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hh
  by_cases hba : b*u ≤ a*u
  · have hw : 0 < w^ (b*u) := by
      by_contra! hz
      have hp := pow_pos (show 0 < w+1 by omega) (a*u)
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hh
      omega
    apply Nat.le_of_mul_le_mul_right _ hw
    apply le_trans _ hh
    rw [add_pow, mul_comm]
    simp only [one_pow, mul_one, Nat.cast_id]
    exact single_le_sum (f := fun i => w^i * (a*u).choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  rw [choose_eq_zero_of_lt (by omega)]
  exact Nat.zero_le _

theorem top_upper (u : ℕ) : top u ≤ 2^(352*u) := by
  unfold top
  rw [show 352*u = 240*u + 112*u by omega, pow_add]
  exact Nat.mul_le_mul (choose_le_two_pow _ _) (weighted (w := 2) (by decide) _)

theorem bot_upper (u : ℕ) : bot u ≤ 2^(32*u) :=
  weighted (w := 5) (by decide) _

theorem bot_lower (u : ℕ) : 2^(28*u) ≤ bot u :=
  repeated 48 40 28 (by decide +kernel) u

theorem top_lower {u : ℕ} (h : 0 < u) : 2^(346*u) ≤ 120*u * top u := by
  have h1 := Nat.four_pow_lt_mul_centralBinom (120*u) (by omega)
  rw [centralBinom_eq_two_mul_choose, show 4 = (2:ℕ)^2 by decide, ← pow_mul,
    show 2*(120*u)=240*u by omega] at h1
  rw [top, ← mul_assoc, show 346*u = 240*u+106*u by omega, pow_add]
  exact Nat.mul_le_mul h1.le (repeated 120 80 106 (by decide +kernel) u)

end TaylorGalois.Primes.High

