import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic bounds and the number of consecutive-product square classes

Every fixed power of the binary logarithm is negligible compared with the
cutoff.  Consequently a lower prime count absorbs the correlation cost
of a sufficiently high character amplifier, whereas a positive-density
set of consecutive products has more than any fixed logarithmic number
of distinct square classes.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag.PolylogDominance
open Finset Filter Topology
open scoped Classical

theorem tendsto_natLog_pow_div (k : ℕ) :
    Tendsto (fun n : ℕ => (((Nat.log 2 n : ℝ)+1)^k)/(n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (2:ℝ)^k *
      (Real.logb 2 (n : ℝ))^k/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,mul_zero,mul_div_assoc,Function.comp_def] using
      ((Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 k one_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_mul ((2:ℝ)^k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : (1:ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hnlog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
    exact (show (1:ℝ) ≤ (Nat.log 2 n:ℝ) by exact_mod_cast hnlog).trans
      (Real.natLog_le_logb n 2)
  have hbase : (Nat.log 2 n : ℝ)+1 ≤ 2*Real.logb 2 (n : ℝ) := by
    have hl := Real.natLog_le_logb n 2
    norm_num only [Nat.cast_ofNat] at hl
    linarith
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hbase k

theorem eventually_log_power_lt (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(Nat.log 2 n+1)^k < n := by
  have hlim := (tendsto_natLog_pow_div k).const_mul (C : ℝ)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop 0] with n hn hn0
  have h : (C:ℝ)*((Nat.log 2 n:ℝ)+1)^k < (n:ℝ) := by
    apply (div_lt_one (by exact_mod_cast hn0 : (0:ℝ)<n)).mp
    simpa only [mul_zero,mul_div_assoc] using hn
  exact_mod_cast h

/-- Any fixed lower bound on the prime count follows from a lower bound
of order `n/log n`, uniformly for all sufficiently large cutoffs. -/
theorem eventually_prime_count_lower (K B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      n ≤ K*(Nat.log 2 n+1)*m → B ≤ m := by
  filter_upwards [eventually_log_power_lt (K*B) 1] with n hn m hm
  simp only [pow_one] at hn
  by_contra hBm
  have hBm' : m ≤ B := by omega
  have ht := Nat.mul_le_mul_left (K*(Nat.log 2 n+1)) hBm'
  nlinarith

/-- One additional power of the prime count absorbs every fixed
polynomial correlation cost. -/
theorem eventually_prime_count_power (C K r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      n ≤ K*(Nat.log 2 n+1)*m → C*n^r ≤ m^(r+1) := by
  filter_upwards [eventually_log_power_lt (C*K^(r+1)) (r+1),
    eventually_gt_atTop 0] with n hn hn0 m hm
  have hbase : 0 < K*(Nat.log 2 n+1) := Nat.pos_of_mul_pos_right (hn0.trans_le hm)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hbase (r+1))
  calc
    (K*(Nat.log 2 n+1))^(r+1)*(C*n^r) =
        (C*K^(r+1)*(Nat.log 2 n+1)^(r+1))*n^r := by rw [mul_pow]; ring
    _ ≤ n*n^r := Nat.mul_le_mul_right _ hn.le
    _ = n^(r+1) := by rw [pow_succ]; ring
    _ ≤ (K*(Nat.log 2 n+1)*m)^(r+1) := Nat.pow_le_pow_left hm _
    _ = _ := mul_pow _ _ _

end TaylorGalois.Mittag.PolylogDominance
