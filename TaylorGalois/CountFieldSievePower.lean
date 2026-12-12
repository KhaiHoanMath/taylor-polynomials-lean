import TaylorGalois.CountFieldSieveGlobal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform bounds with an arbitrary positive exponent loss

Bernoulli's inequality applied to `2^(ε/3)` absorbs the three logarithmic
factors. The explicit constant is independent of the predicate counted.
-/

namespace TaylorGalois.Sieve
open Finset

noncomputable section

def powerConst (N c L : ℕ) (ε : ℝ) : ℝ :=
  ((globalConst N c L:ℝ)+1) * (1 + ((2:ℝ)^(ε/3)-1)⁻¹)^3

theorem powerConst_pos (N c L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < powerConst N c L ε := by
  have h : 0 < (2:ℝ)^(ε/3)-1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  unfold powerConst
  positivity

private theorem log_estimate {ε : ℝ} (hε : 0 < ε) {X : ℕ} (hx : 0 < X) :
    ((Nat.log 2 X:ℝ)+1)^3 ≤ (1 + ((2:ℝ)^(ε/3)-1)⁻¹)^3 * (X:ℝ)^ε := by
  let r := (2:ℝ)^(ε/3)
  let k := Nat.log 2 X
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr' := sub_pos.mpr hr
  have hk : (k:ℝ) ≤ (r-1)⁻¹ * r^k := by
    apply (le_inv_mul_iff₀ hr').mpr
    have h := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) k
    rw [show 1+(r-1) = r by ring] at h
    linarith
  have hlog : (k:ℝ)+1 ≤ (1+(r-1)⁻¹)*r^k := by
    rw [add_mul, one_mul, add_comm (r^k)]
    exact add_le_add hk (one_le_pow₀ hr.le)
  have hr3 : r^3 = (2:ℝ)^ε := by
    unfold r
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hpow : (r^k)^3 ≤ (X:ℝ)^ε := by
    rw [← pow_mul, Nat.mul_comm k, pow_mul, hr3,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm ε,
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow (by positivity) _ hε.le
    exact_mod_cast Nat.pow_log_le_self 2 hx.ne'
  refine (pow_le_pow_left₀ (by positivity) hlog 3).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Pointwise conversion of the global bound into a power estimate. -/
theorem global_power_bound {Bad : ℕ → Prop} [DecidablePred Bad] {N c L : ℕ}
    (hL : 0 < L) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*(Nat.log 2 n+1)^3*n.sqrt)
    (X : ℕ) :
    (((Icc 1 X).filter Bad).card:ℝ) ≤ powerConst N c L ε * (X:ℝ)^(1/2+ε) := by
  rcases Nat.eq_zero_or_pos X with rfl | hx
  · rw [Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)), filter_empty, card_empty, Nat.cast_zero]
    exact mul_nonneg (powerConst_pos _ _ _ hε).le (Real.rpow_nonneg (by norm_num) _)
  have hb := Nat.cast_le (α := ℝ) |>.mpr (global_bound hL h X)
  push_cast at hb
  have hs : (X.sqrt:ℝ) ≤ (X:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
  have hc : (globalConst N c L:ℝ) ≤ (globalConst N c L:ℝ)+1 := by linarith
  refine hb.trans ((mul_le_mul (mul_le_mul hc (log_estimate hε hx)
    (by positivity) (by positivity)) hs (by positivity) ?_).trans ?_)
  · have hp : 0 < (2:ℝ)^(ε/3)-1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
    positivity
  · rw [powerConst, Real.rpow_add (Nat.cast_pos.mpr hx : (0:ℝ) < X)]
    exact le_of_eq (by ring)

/-- The same power constant works for every family obeying the prescribed
short interval bound. -/
theorem global_power (N c L : ℕ) (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Bad : ℕ → Prop) [DecidablePred Bad],
      (∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*(Nat.log 2 n+1)^3*n.sqrt) →
      ∀ X : ℕ, (((Icc 1 X).filter Bad).card:ℝ) ≤ C * (X:ℝ)^(1/2+ε) :=
  ⟨powerConst N c L ε, powerConst_pos _ _ _ hε, fun _ _ h => global_power_bound hL hε h⟩

/-- The estimate for real cutoffs. -/
theorem global_power_real {Bad : ℕ → Prop} [DecidablePred Bad] {N c L : ℕ}
    (hL : 0 < L) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ n ≥ N, ((Icc n (n+n/L)).filter Bad).card ≤ c*(Nat.log 2 n+1)^3*n.sqrt)
    {X : ℝ} (hx : 0 ≤ X) :
    (((Icc 1 ⌊X⌋₊).filter Bad).card:ℝ) ≤ powerConst N c L ε * X^(1/2+ε) :=
  (global_power_bound hL hε h _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.floor_le hx) (by positivity))
    (powerConst_pos _ _ _ hε).le)

end
end TaylorGalois.Sieve
