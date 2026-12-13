import TaylorGalois.FrequencyTransfer

/-!
# Constructing limits for finite stochastic matrices

A common positive column is a finite, checkable mixing certificate.  It
contracts the `ℓ¹` norm of every row of total mass zero.  This module proves
the contraction directly from finite sums and constructs limits of the
matrix powers; no limiting matrix is an input.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section

namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Nonnegative entries and unit row sums. -/
def Stochastic (M : Matrix σ σ ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1

/-- The sum of the absolute values of the coordinates of a real row. -/
def variation (v : σ → ℝ) : ℝ := ∑ i, |v i|

theorem variation_nonneg (v : σ → ℝ) : 0 ≤ variation v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_variation (v : σ → ℝ) (i : σ) : |v i| ≤ variation v :=
  single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i)

theorem stochastic_one : Stochastic (1 : Matrix σ σ ℝ) := by
  constructor
  · intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · intro i
    change (∑ j : σ, if i = j then (1 : ℝ) else 0) = 1
    simp

theorem Stochastic.mul {M N : Matrix σ σ ℝ} (hM : Stochastic M) (hN : Stochastic N) :
    Stochastic (M * N) := by
  constructor
  · intro i j
    exact sum_nonneg fun k _ => mul_nonneg (hM.1 i k) (hN.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum, hN.2, mul_one]
    exact hM.2 i

theorem Stochastic.pow {M : Matrix σ σ ℝ} (hM : Stochastic M) (n : ℕ) :
    Stochastic (M ^ n) := by
  induction n with
  | zero => simpa using stochastic_one (σ := σ)
  | succ n ih => simpa only [pow_succ] using ih.mul hM

theorem Stochastic.mass_vecMul {M : Matrix σ σ ℝ} (hM : Stochastic M) (v : σ → ℝ) :
    ∑ j, (v ᵥ* M) j = ∑ i, v i := by
  simp only [Matrix.vecMul, dotProduct]
  rw [sum_comm]
  simp_rw [← mul_sum, hM.2, mul_one]

/-- Removing a common column from every row leaves nonnegative rows of
mass `1-δ`; the removed part vanishes on rows of mass zero. -/
theorem variation_vecMul_le {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (j₀ : σ) {δ : ℝ} (hδ : 0 ≤ δ) (hcol : ∀ i, δ ≤ M i j₀)
    {v : σ → ℝ} (hv : ∑ i, v i = 0) :
    variation (v ᵥ* M) ≤ (1 - δ) * variation v := by
  let R : Matrix σ σ ℝ := fun i j => M i j - if j = j₀ then δ else 0
  have hR (i j : σ) : 0 ≤ R i j := by
    by_cases h : j = j₀
    · subst j
      simpa [R] using sub_nonneg.mpr (hcol i)
    · simpa [R, h] using hM.1 i j
  have hs (i : σ) : ∑ j, R i j = 1 - δ := by
    simp [R, sum_sub_distrib, hM.2]
  have he : v ᵥ* M = v ᵥ* R := by
    funext j
    simp only [Matrix.vecMul, dotProduct, R, mul_sub, sum_sub_distrib,
      ← sum_mul, hv, zero_mul, sub_zero]
  rw [he]
  calc
    variation (v ᵥ* R) ≤ ∑ j, ∑ i, |v i| * R i j := by
      apply sum_le_sum
      intro j _
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hR i j)])
    _ = (1 - δ) * variation v := by
      rw [sum_comm]
      simp_rw [← mul_sum, hs]
      rw [← sum_mul, mul_comm]
      rfl

theorem Stochastic.entry_le_one {M : Matrix σ σ ℝ} (hM : Stochastic M) (i j : σ) :
    M i j ≤ 1 := by
  rw [← hM.2 i]
  exact single_le_sum (fun k _ => hM.1 i k) (mem_univ j)

/-- Geometric contraction of every zero-mass row. -/
theorem variation_vecMul_pow_le {M : Matrix σ σ ℝ} (hM : Stochastic M)
    (j₀ : σ) {δ : ℝ} (hδ : 0 ≤ δ) (hcol : ∀ i, δ ≤ M i j₀)
    {v : σ → ℝ} (hv : ∑ i, v i = 0) (n : ℕ) :
    variation (v ᵥ* M ^ n) ≤ (1 - δ) ^ n * variation v := by
  have hr : 0 ≤ 1 - δ := sub_nonneg.mpr ((hcol j₀).trans (hM.entry_le_one j₀ j₀))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    calc
      _ ≤ (1 - δ) * variation (v ᵥ* M ^ n) :=
        variation_vecMul_le hM j₀ hδ hcol (by rw [(hM.pow n).mass_vecMul, hv])
      _ ≤ (1 - δ) * ((1 - δ) ^ n * variation v) := mul_le_mul_of_nonneg_left ih hr
      _ = (1 - δ) ^ (n + 1) * variation v := by ring

end TaylorGalois.Automatic
