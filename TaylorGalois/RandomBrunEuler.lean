import TaylorGalois.RandomBrun
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quantitative control of the Brun truncation

A generating-function argument bounds the omitted elementary symmetric
sum. If every reciprocal norm is at most one half and the truncation order
is at least six times their sum, that omitted term is at most the Euler
product. This supplies the factor two in the upper-bound sieve without an
asymptotic or unproved sieve estimate.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem elementaryWeight_nonneg (s : Finset ι) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (k : ℕ) :
    0 ≤ elementaryWeight s t k :=
  sum_nonneg fun _J _ => prod_nonneg fun i _ => ht i

omit [Fintype ι] in
theorem elementaryWeight_exp_bound (s : Finset ι) {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) (k : ℕ) :
    (2 : ℝ)^k*elementaryWeight s t k ≤ Real.exp (2*∑ i ∈ s, t i) := by
  calc
    _ = ∑ J ∈ s.powersetCard k, ∏ i ∈ J, (2*t i) := by
      rw [elementaryWeight,mul_sum]
      apply sum_congr rfl
      intro J hJ
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hJ).2]
    _ ≤ ∑ J ∈ s.powerset, ∏ i ∈ J, (2*t i) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro J hJ
        exact mem_powerset.mpr (mem_powersetCard.mp hJ).1
      · intro J _ _
        exact prod_nonneg fun i _ => mul_nonneg (by norm_num) (ht i)
    _ = ∏ i ∈ s, (1+2*t i) := (prod_one_add s).symm
    _ ≤ ∏ i ∈ s, Real.exp (2*t i) := by
      apply prod_le_prod
      · intro i _
        exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (ht i))
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (2*t i)
    _ = _ := by rw [mul_sum,Real.exp_sum]

theorem exp_neg_two_le_one_sub {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/2) :
    Real.exp (-2*t) ≤ 1-t := by
  have hz : 0 < 1-t := by linarith
  have hi : (1-t)⁻¹ ≤ 1+2*t := by
    apply (inv_le_iff_one_le_mul₀ hz).mpr
    nlinarith [mul_nonneg ht (show 0 ≤ 1-2*t by linarith)]
  have hl : -2*t ≤ Real.log (1-t) :=
    (by linarith : -2*t ≤ 1-(1-t)⁻¹).trans (Real.one_sub_inv_le_log_of_pos hz)
  calc
    _ ≤ Real.exp (Real.log (1-t)) := Real.exp_le_exp.mpr hl
    _ = _ := Real.exp_log hz

omit [Fintype ι] in
theorem exp_neg_two_sum_le_euler (s : Finset ι) {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1/2) :
    Real.exp (-2*∑ i ∈ s, t i) ≤ ∏ i ∈ s, (1-t i) := by
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod
  · intro i _
    exact (Real.exp_pos _).le
  · intro i _
    exact exp_neg_two_le_one_sub (ht i) (ht1 i)

/-- A fully explicit sufficient order for the omitted Brun term to be no
larger than the main Euler product. -/
theorem elementaryWeight_le_euler (s : Finset ι) {t : ι → ℝ}
    (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i ≤ 1/2) (k : ℕ)
    (hk : 6*(∑ i ∈ s, t i) ≤ k) :
    elementaryWeight s t k ≤ ∏ i ∈ s, (1-t i) := by
  have hlog : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp : 4*(∑ i ∈ s, t i) ≤ (k : ℝ)*Real.log 2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hlog)]
  have hpow : Real.exp (4*∑ i ∈ s, t i) ≤ (2 : ℝ)^k := by
    calc
      _ ≤ Real.exp ((k : ℝ)*Real.log 2) := Real.exp_le_exp.mpr hexp
      _ = _ := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2^k)).mp
  calc
    _ ≤ Real.exp (2*∑ i ∈ s, t i) := elementaryWeight_exp_bound s ht k
    _ = Real.exp (4*∑ i ∈ s, t i)*Real.exp (-2*∑ i ∈ s, t i) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (2 : ℝ)^k*Real.exp (-2*∑ i ∈ s, t i) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_two_sum_le_euler s ht ht1) (by positivity)

end TaylorGalois.RandomPolynomial
