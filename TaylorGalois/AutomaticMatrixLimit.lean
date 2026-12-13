import TaylorGalois.AutomaticStochastic

/-!
# Finite certificates for periodic matrix limits

A matrix `L` fixed on both sides by `Q`, with `L²=L`, is the limit of
`Q^n` as soon as every absolute row sum of `Q-L` is strictly less than
one.  The conditions are finite algebraic inequalities.  In particular,
for rational matrices the certificate can be checked using exact rational
arithmetic, and its conclusion constructs the limit required by the
automatic-sequence matrix criterion.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem mul_pow_eq_of_mul_eq {Q L : Matrix σ σ ℝ} (h : L * Q = L) (n : ℕ) :
    L * Q ^ n = L := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, h]

/-- Exact algebraic separation of the stationary and decaying parts. -/
theorem pow_sub_projection {Q L : Matrix σ σ ℝ}
    (hQL : Q * L = L) (hLQ : L * Q = L) (hLL : L * L = L)
    {n : ℕ} (hn : 0 < n) : (Q - L) ^ n = Q ^ n - L := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simp
    rw [pow_succ', ih hn', mul_sub, sub_mul, sub_mul, hQL, hLL,
      mul_pow_eq_of_mul_eq hLQ, sub_self, sub_zero, ← pow_succ']

/-- An absolute row-sum bound gives a geometric bound for every entry
of every power, including the identity power. -/
theorem abs_pow_entry_le {R : Matrix σ σ ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hR : ∀ i, ∑ j, |R i j| ≤ r) (n : ℕ) (i j : σ) :
    |(R ^ n) i j| ≤ r ^ n := by
  induction n generalizing i j with
  | zero =>
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    calc
      |∑ k, R i k * (R ^ n) k j| ≤ ∑ k, |R i k * (R ^ n) k j| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |R i k| * r ^ n := by
        apply sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih k j) (abs_nonneg _)
      _ = (∑ k, |R i k|) * r ^ n := (sum_mul ..).symm
      _ ≤ r * r ^ n := mul_le_mul_of_nonneg_right (hR i) (pow_nonneg hr n)
      _ = r ^ (n+1) := by ring

/-- The certificate's explicit entrywise approximation bound. -/
theorem projection_error_le {Q L : Matrix σ σ ℝ} {r : ℝ}
    (hQL : Q * L = L) (hLQ : L * Q = L) (hLL : L * L = L)
    (hr : 0 ≤ r) (hR : ∀ i, ∑ j, |(Q - L) i j| ≤ r)
    {n : ℕ} (hn : 0 < n) (i j : σ) :
    |(Q ^ n) i j - L i j| ≤ r ^ n := by
  change |(Q ^ n - L) i j| ≤ r ^ n
  rw [← pow_sub_projection hQL hLQ hLL hn]
  exact abs_pow_entry_le hr hR n i j

/-- A finite projection and row-sum certificate constructs an actual limit.
No entrywise or matrix convergence is assumed. -/
theorem tendsto_pow_of_projection {Q L : Matrix σ σ ℝ} {r : ℝ}
    (hQL : Q * L = L) (hLQ : L * Q = L) (hLL : L * L = L)
    (hr : 0 ≤ r) (hr' : r < 1) (hR : ∀ i, ∑ j, |(Q - L) i j| ≤ r)
    (i j : σ) : Tendsto (fun n => (Q ^ n) i j) atTop (𝓝 (L i j)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
    (gt_mem_nhds hε), eventually_gt_atTop 0] with n hn hpos
  rw [Real.dist_eq]
  exact (projection_error_le hQL hLQ hLL hr hR hpos i j).trans_lt hn

end TaylorGalois.Automatic
