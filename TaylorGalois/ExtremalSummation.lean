import TaylorGalois.CountFieldSieveGlobal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing short-interval estimates with logarithmic savings

For a given cutoff X use a common saving throughout X^(1/4) ≤ n ≤ X.
The contribution from the initial segment is bounded trivially.
-/

namespace TaylorGalois.Extremal
open Finset Filter
open scoped Classical

private theorem exp_dominates (D : ℕ) :
    ∀ᶠ k : ℕ in atTop, (8*k)^D ≤ 2^k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt D
    (by norm_num : (1:ℝ) < 2)).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/8^D))
  filter_upwards [h] with k hk
  have hh := (div_lt_div_iff₀ (by positivity : (0:ℝ) < 2^k)
    (by positivity : (0:ℝ) < 8^D)).mp hk
  rw [one_mul,mul_comm,← mul_pow] at hh
  exact_mod_cast hh.le

theorem global_log_bound {L c D : ℕ} (hL : 0 < L)
    {α : Type*} {P : α → ℕ → Prop} {U : α → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ u, U u →
      ((Icc n (n+n/L)).filter (P u)).card * (Nat.log 2 n+1)^D ≤ c*n.sqrt) :
    ∀ᶠ X : ℕ in atTop, ∀ u, U u →
      ((Icc 1 X).filter (P u)).card * (Nat.log 2 X+1)^D ≤
        (4 + 6*L*(c*4^D)) * X.sqrt := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨K,hK⟩ := eventually_atTop.mp (exp_dominates D)
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(4*(K+N+1))),eventually_gt_atTop 0] with X hX hx
  intro u hu
  let k := Nat.log 2 X / 4
  let T := (Nat.log 2 X+1)^D
  have hk : K+N+1 ≤ k := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hX
    unfold k
    omega
  have ht : T ≤ 2^k :=
    (Nat.pow_le_pow_left (show Nat.log 2 X + 1 ≤ 8*k by unfold k at *; omega) _).trans
      (hK k (by omega))
  have hs : 2^k * T ≤ X.sqrt := by
    rw [Nat.le_sqrt']
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _).trans ?_
    rw [← pow_add,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (k+k)*2 ≤ Nat.log 2 X by unfold k; omega)).trans (Nat.pow_log_le_self _ hx.ne')
  have hw (n : ℕ) (hn : 2^k ≤ n) :
      ((Icc n (n+n/L)).filter (P u)).card * T ≤ c*4^D*1*n.sqrt := by
    have hn' : N ≤ n := (show N ≤ k by omega).trans
      ((Nat.lt_two_pow_self (n := k)).le.trans hn)
    have hlog : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    have hT : T ≤ (Nat.log 2 n+1)^D * 4^D := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by unfold k at hlog; omega) _
    refine (Nat.mul_le_mul_left _ hT).trans ?_
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (hN n hn' u hu)).trans_eq (by ring)
  have hsum := Sieve.global_scaled_bound (w := fun _ => 1) hL monotone_const hw X
  rw [mul_one,mul_assoc 4] at hsum
  rw [add_mul]
  exact hsum.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hs) _)

private theorem log_comparison {X : ℝ} (hx : 1 ≤ X) :
    1 + Real.log X ≤ 2 * ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) := by
  let k := Nat.log 2 ⌊X⌋₊ + 1
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have hm : ⌊X⌋₊ + 1 ≤ 2^k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hX : X ≤ (2:ℝ)^k :=
    (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast hm)
  have h := Real.log_le_log (by linarith : 0 < X) hX
  rw [Real.log_pow] at h
  change 1 + Real.log X ≤ 2 * (k:ℝ)
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg k)]

/-- Conversion to the real cutoff, natural logarithm and arbitrary
real exponent in the statement of the corollary. -/
theorem real_log_bound {α : Type*} {P : α → ℕ → Prop} {U : α → Prop}
    {c D : ℕ} {B : ℝ} (hB : B ≤ D)
    (h : ∀ᶠ n : ℕ in atTop, ∀ u, U u →
      ((Icc 1 n).filter (P u)).card * (Nat.log 2 n+1)^D ≤ c*n.sqrt) :
    ∀ᶠ X : ℝ in atTop, ∀ u, U u →
      (((Icc 1 ⌊X⌋₊).filter (P u)).card : ℝ) ≤ (2:ℝ)^D * c * √X / (1 + Real.log X)^B := by
  filter_upwards [tendsto_nat_floor_atTop.eventually h,eventually_ge_atTop (1:ℝ)] with X hc hx
  intro u hu
  let n := ⌊X⌋₊
  let L := Nat.log 2 n + 1
  let N := ((Icc 1 n).filter (P u)).card
  have hL : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hx]
  have hs : (n.sqrt:ℝ) ≤ √X :=
    Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' n)
      (Nat.floor_le (show 0 ≤ X by linarith)))
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 + Real.log X) _)]
  calc
    _ ≤ (N:ℝ) * (1 + Real.log X)^(D:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hB) (Nat.cast_nonneg N)
    _ ≤ (N:ℝ) * (2*L)^D := by
      rw [Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
        (log_comparison hx) _) (Nat.cast_nonneg N)
    _ = 2^D * ((N:ℝ) * (L:ℝ)^D) := by ring
    _ ≤ 2^D * ((c:ℝ) * n.sqrt) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hc u hu) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity)

end TaylorGalois.Extremal
