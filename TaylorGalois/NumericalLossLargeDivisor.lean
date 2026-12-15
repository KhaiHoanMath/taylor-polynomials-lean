import TaylorGalois.NumericalLossArithmetic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

/-!
# The explicit larger-block loss

At the manuscript onset, a set with at most `sqrt n + 1` members costs
less than one hundredth of the progression's main scale. The application
below counts actual Newton indices divisible by the larger block factor.
-/

namespace TaylorGalois.Primes.NumericalLoss
open Finset

theorem exp_half_ge_square_log {t : ℝ} (ht : 60 ≤ t) :
    10000 * t ^ 2 ≤ Real.exp (t / 2) := by
  have hp : (60 : ℝ) ^ 8 ≤ t ^ 8 := pow_le_pow_left₀ (by norm_num) ht 8
  have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg t)
  have he := Real.pow_div_factorial_le_exp (t / 2) (by linarith : 0 ≤ t / 2) 10
  rw [← pow_add] at hp'
  norm_num [div_pow] at hp' he
  nlinarith

theorem sqrt_ge_square_log {n : ℝ} (hn : Real.exp 60 ≤ n) :
    10000 * (Real.log n) ^ 2 ≤ Real.sqrt n := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  simpa only [Real.exp_half, Real.exp_log hn0] using exp_half_ge_square_log ht

/-- A square-root-sized exceptional set is strictly below the one-percent
allowance, uniformly at the original exponential onset. -/
theorem sqrt_card_budget {n phi kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hphi : 0 < phi)
    (hphilog : phi ≤ 5 * Real.log n) (hkappa : 1 / 8 ≤ kappa) :
    Real.sqrt n + 1 < (1 / 100) * (kappa * n / (phi * Real.log n)) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have ht0 : 0 < Real.log n := by linarith
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hs := sqrt_ge_square_log hn
  have hs1 : 1 < Real.sqrt n := by nlinarith [sq_nonneg (Real.log n - 60)]
  have hmain : 10000 * (Real.log n) ^ 2 * Real.sqrt n ≤ n := by
    simpa only [← pow_two, Real.sq_sqrt hn0.le] using
      mul_le_mul_of_nonneg_right hs hs0
  have hden : phi * Real.log n ≤ 5 * (Real.log n) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hphilog ht0.le]
  have hcost := mul_le_mul_of_nonneg_right hden
    (show 0 ≤ Real.sqrt n + 1 by positivity)
  have hstrict : 4000 * (Real.log n) ^ 2 * (Real.sqrt n + 1) < n := by
    have hgap := mul_pos (sq_pos_of_pos ht0) (show 0 < 6000 * Real.sqrt n - 4000 by linarith)
    nlinarith
  have hk := mul_le_mul_of_nonneg_right hkappa hn0.le
  have hnum : 100 * (Real.sqrt n + 1) * (phi * Real.log n) < kappa * n := by
    nlinarith
  have hresult := (lt_div_iff₀ (mul_pos hphi ht0)).mpr hnum
  linarith

/-- Count distinct values whose Newton indices are divisible by `d`.
Only the exact linear relation is needed in this counting step. -/
theorem card_of_divisible_indices {a : ℤ} {b c d n : ℕ}
    (hc : 0 < c) (S : Finset ℕ)
    (hindex : ∀ p ∈ S, ∃ j : ℕ, j ≤ n ∧
      a + b * (j : ℤ) = (c : ℤ) * p ∧ d ∣ j) :
    S.card ≤ n / d + 1 := by
  classical
  choose! j hj he hd using hindex
  calc
    S.card ≤ (range (n / d + 1)).card := by
      apply card_le_card_of_injOn (fun p => j p / d)
      · intro p hp
        exact mem_range.mpr (lt_of_le_of_lt (Nat.div_le_div_right (hj p hp))
          (Nat.lt_succ_self _))
      · intro p hp q hq hpq
        change j p / d = j q / d at hpq
        have hjeq : j p = j q := by
          calc
            j p = d * (j p / d) := (Nat.mul_div_cancel' (hd p hp)).symm
            _ = d * (j q / d) := by rw [hpq]
            _ = j q := Nat.mul_div_cancel' (hd q hq)
        have hceq : (c : ℤ) * p = (c : ℤ) * q := by
          rw [← he p hp, ← he q hq, hjeq]
        exact Int.natCast_inj.mp (mul_left_cancel₀
          (by exact_mod_cast hc.ne' : (c : ℤ) ≠ 0) hceq)
    _ = n / d + 1 := card_range _

/-- The larger-divisor exceptional set costs less than `T/100`.
The condition `n/d ≤ sqrt n` is exactly what the block-system application
uses for its larger block factor. -/
theorem large_index_divisor_bound {a : ℤ} {b c d n Q : ℕ} {kappa : ℝ}
    (hn : Real.exp 60 ≤ (n : ℝ)) (hQ : 0 < Q)
    (hQlog : (Q : ℝ) ≤ 5 * Real.log n) (hkappa : 1 / 8 ≤ kappa)
    (hc : 0 < c) (hd : n / d ≤ n.sqrt) (S : Finset ℕ)
    (hindex : ∀ p ∈ S, ∃ j : ℕ, j ≤ n ∧
      a + b * (j : ℤ) = (c : ℤ) * p ∧ d ∣ j) :
    (S.card : ℝ) < (1 / 100) * (kappa * n / ((Q.totient : ℝ) * Real.log n)) := by
  have hcard : S.card ≤ n.sqrt + 1 := (card_of_divisible_indices hc S hindex).trans
    (Nat.add_le_add_right hd 1)
  have hreal : (S.card : ℝ) ≤ Real.sqrt n + 1 := by
    calc
      (S.card : ℝ) ≤ (n.sqrt : ℝ) + 1 := by exact_mod_cast hcard
      _ ≤ Real.sqrt n + 1 := by
        have hs : (n.sqrt : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
        linarith only [Real.le_sqrt_of_sq_le hs]
  have hphilog : (Q.totient : ℝ) ≤ 5 * Real.log n :=
    (by exact_mod_cast Nat.totient_le Q : (Q.totient : ℝ) ≤ Q).trans hQlog
  exact hreal.trans_lt (sqrt_card_budget hn
    (by exact_mod_cast Nat.totient_pos.mpr hQ) hphilog hkappa)

end TaylorGalois.Primes.NumericalLoss
