import TaylorGalois.NumericalLossArithmetic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Numerical conversion of endpoint theta bounds to the required supply

The endpoint theta estimates are explicit hypotheses here. This module
proves the scalar deductions needed at `Q ≤ 5 log n`; it does not use the
stronger bound `Q ≤ log n` or introduce any new prime estimate as an axiom.
-/

namespace TaylorGalois.Primes.NumericalLoss
open Finset

theorem log_le_two_twentyfifths {t : ℝ} (ht : 60 ≤ t) :
    Real.log t ≤ (2/25)*t := by
  have ht0 : 0 < t := by linarith
  have he4 : (50 : ℝ) ≤ Real.exp 4 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8/3)
      (by linarith [Real.exp_one_gt_d9] : (8/3 : ℝ) ≤ Real.exp 1) 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlin := Real.add_one_le_exp ((2/25)*t-4)
  have hnonneg : 0 ≤ ((2/25)*t-4)+1 := by linarith
  have hmul := mul_le_mul he4 hlin hnonneg (Real.exp_pos 4).le
  rw [← Real.exp_add] at hmul
  have harg : 4+((2/25)*t-4)=(2/25)*t := by ring
  rw [harg] at hmul
  have hbound : 50*(1+((2/25)*t-4)) ≤ Real.exp ((2/25)*t) := by linarith
  have he : t ≤ Real.exp ((2/25)*t) :=
    (by linarith : t ≤ 50*(1+((2/25)*t-4))).trans hbound
  exact (Real.log_le_iff_le_exp ht0).mpr he

/-- Exact logarithmic margins for the wider manuscript interval. -/
theorem theta_interval_logs {n kappa : ℝ}
    (hn : Real.exp 60 ≤ n) (hk : 3/16 ≤ kappa)
    (hkupper : kappa ≤ (5/48)*Real.log n) :
    Real.log n ≤ Real.log (6*kappa*n) ∧
      Real.log n ≤ Real.log (7*kappa*n) ∧
      Real.log (7*kappa*n) ≤ (27/25)*Real.log n := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have ht0 : 0 < Real.log n := by linarith
  have hk0 : 0 < kappa := by linarith
  have hU : n ≤ 6*kappa*n := by nlinarith
  have hV : n ≤ 7*kappa*n := by nlinarith
  have hVupper : 7*kappa*n ≤ n*Real.log n := by nlinarith
  refine ⟨Real.log_le_log hn0 hU, Real.log_le_log hn0 hV, ?_⟩
  have hlog := Real.log_le_log (by positivity : 0 < 7*kappa*n) hVupper
  rw [Real.log_mul hn0.ne' ht0.ne'] at hlog
  linarith [log_le_two_twentyfifths ht]

/-- If the two actual theta endpoint estimates hold, their difference
supplies more than four fifths of the main count. The `phi` hypothesis is
what `6 | Q` and `Q ≤ 5 log n` imply for `phi = phi(Q)`. -/
theorem card_gt_four_fifths_of_theta_bounds (S : Finset ℕ)
    {n kappa phi thetaU thetaV : ℝ}
    (hn : Real.exp 60 ≤ n) (hk : 3/16 ≤ kappa)
    (hkupper : kappa ≤ (5/48)*Real.log n)
    (hphi : 0 < phi) (hphilog : phi ≤ (5/3)*Real.log n)
    (hprime : ∀ p ∈ S, p.Prime)
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ 7*kappa*n)
    (hmass : ∑ p ∈ S, Real.log p = thetaV-thetaU)
    (hU : |thetaU-(6*kappa*n)/phi| < (6*kappa*n)/(160*Real.log (6*kappa*n)))
    (hV : |thetaV-(7*kappa*n)/phi| < (7*kappa*n)/(160*Real.log (7*kappa*n))) :
    (4/5)*(kappa*n/(phi*Real.log n)) < (S.card : ℝ) := by
  have hn0 : 0 < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have ht0 : 0 < Real.log n := by linarith
  have hk0 : 0 < kappa := by linarith
  have hW : 0 < kappa*n := mul_pos hk0 hn0
  obtain ⟨hlogU, hlogV, hlogVupper⟩ := theta_interval_logs hn hk hkupper
  have hlogU0 : 0 < Real.log (6*kappa*n) := ht0.trans_le hlogU
  have hlogV0 : 0 < Real.log (7*kappa*n) := ht0.trans_le hlogV
  have hUerror : (6*kappa*n)/(160*Real.log (6*kappa*n)) ≤
      (6*kappa*n)/(160*Real.log n) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hVerror : (7*kappa*n)/(160*Real.log (7*kappa*n)) ≤
      (7*kappa*n)/(160*Real.log n) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have herror : (13*kappa*n)/(160*Real.log n) ≤ (13*kappa*n)/(96*phi) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have herror_eq : (13*kappa*n)/(96*phi)=(13/96)*(kappa*n/phi) := by
    field_simp [hphi.ne']
  rw [herror_eq] at herror
  have herror_add : (6*kappa*n)/(160*Real.log n)+(7*kappa*n)/(160*Real.log n)=
      (13*kappa*n)/(160*Real.log n) := by ring
  have hmain_sub : (7*kappa*n)/phi-(6*kappa*n)/phi=kappa*n/phi := by ring
  have hmasslower : (83/96)*(kappa*n/phi) < ∑ p ∈ S, Real.log p := by
    rw [hmass]
    obtain ⟨_, hUb⟩ := abs_lt.mp hU
    obtain ⟨hVb, _⟩ := abs_lt.mp hV
    linarith
  have hmassupper : (∑ p ∈ S, Real.log p) ≤ (S.card : ℝ)*((27/25)*Real.log n) := by
    calc
      _ ≤ ∑ _p ∈ S, (27/25)*Real.log n := sum_le_sum fun p hp =>
        (Real.log_le_log (by exact_mod_cast (hprime p hp).pos) (hupper p hp)).trans hlogVupper
      _ = _ := by simp
  have hc := hmasslower.trans_le hmassupper
  rw [← mul_div_assoc, div_lt_iff₀ hphi] at hc
  have hcross : (4/5)*(kappa*n) < (S.card : ℝ)*(phi*Real.log n) := by nlinarith
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ (mul_pos hphi ht0)).mpr hcross

end TaylorGalois.Primes.NumericalLoss
