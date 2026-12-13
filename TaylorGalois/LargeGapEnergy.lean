import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring.Basic
import Lean.Elab.Tactic.Omega

/-!
# Integral coefficient energy for the positive large-gap family

The squared coefficient norm used in the reciprocal-product argument of
Sawin--Shusterman--Stoll, *Acta Arithmetica* 192 (2020), 111--139, §4.
Here the special coefficient relation `M = N + 1` leaves an energy budget of
exactly two. All estimates are over the integers.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial Finset

/-- The sum of the squares of the integral coefficients. -/
def weight (p : ℤ[X]) : ℤ := p.sum (fun _ a => a ^ 2)

theorem weight_nonneg (p : ℤ[X]) : 0 ≤ weight p :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem weight_eq_sum {p : ℤ[X]} {s : Finset ℕ} (h : p.support ⊆ s) :
    weight p = ∑ i ∈ s, p.coeff i ^ 2 :=
  p.sum_eq_of_subset (fun _ a => a ^ 2) (by simp) h

theorem weight_eq_range {p : ℤ[X]} {L : ℕ} (h : p.natDegree < L) :
    weight p = ∑ i ∈ range L, p.coeff i ^ 2 := by
  apply weight_eq_sum
  intro i hi
  exact mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt h)

theorem sum_sq_le_weight (p : ℤ[X]) (s : Finset ℕ) :
    (∑ i ∈ s, p.coeff i ^ 2) ≤ weight p := by
  rw [weight_eq_sum (show p.support ⊆ p.support ∪ s from subset_union_left)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => sq_nonneg _)

theorem coeff_sq_le_weight (p : ℤ[X]) (i : ℕ) : p.coeff i ^ 2 ≤ weight p := by
  simpa only [sum_singleton] using sum_sq_le_weight p {i}

/-- Retain precisely the coefficients of indices at most `k`. -/
def low (p : ℤ[X]) (k : ℕ) : ℤ[X] :=
  ∑ i ∈ range (k + 1), monomial i (p.coeff i)

@[simp] theorem coeff_low (p : ℤ[X]) (k i : ℕ) :
    (low p k).coeff i = if i ≤ k then p.coeff i else 0 := by
  simp [low, finsetSum_coeff, coeff_monomial, mem_range]

theorem low_degree (p : ℤ[X]) (k : ℕ) : (low p k).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [not_le.mpr hi]

theorem weight_low (p : ℤ[X]) (k : ℕ) :
    weight (low p k) = ∑ i ∈ range (k + 1), p.coeff i ^ 2 := by
  rw [weight_eq_range (Nat.lt_succ_of_le (low_degree p k))]
  apply sum_congr rfl
  intro i hi
  simp [Nat.le_of_lt_succ (mem_range.mp hi)]

theorem weight_low_le (p : ℤ[X]) (k : ℕ) : weight (low p k) ≤ weight p := by
  rw [weight_low]
  exact sum_sq_le_weight p _

theorem low_add_coeff_sq_le {p : ℤ[X]} {k i : ℕ} (hi : k < i) :
    weight (low p k) + p.coeff i ^ 2 ≤ weight p := by
  have h := sum_sq_le_weight p (insert i (range (k + 1)))
  rw [sum_insert (by simp; omega), ← weight_low] at h
  simpa only [add_comm] using h

theorem low_mul_coeff {a b : ℤ[X]} {k i : ℕ} (hi : i ≤ k) :
    (low a k * low b k).coeff i = (a * b).coeff i := by
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  simp [hj'.trans hi, (Nat.sub_le i j).trans hi]

theorem completion_of_squares (a b : ℤ[X]) (k : ℕ) :
    (∑ i ∈ range (k + 1), (a.coeff i + b.coeff (k-i)) ^ 2) =
      weight (low a k) + weight (low b k) + 2 * (a*b).coeff k := by
  rw [weight_low, weight_low, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr : (∑ i ∈ range (k+1), b.coeff (k-i)^2) =
      ∑ i ∈ range (k+1), b.coeff i^2 := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun i => b.coeff i^2) (k+1)
  calc
    _ = (∑ i ∈ range (k+1), a.coeff i^2) +
        (∑ i ∈ range (k+1), b.coeff (k-i)^2) +
        2 * ∑ i ∈ range (k+1), a.coeff i*b.coeff (k-i) := by
          simp only [mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          ring
    _ = _ := by rw [hr]

theorem one_le_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : 1 ≤ z^2 := by
  have h := sq_pos_of_ne_zero hz
  omega

/-- A positive product of consecutive integers is not a square. -/
theorem sq_ne_mul_succ {M z : ℤ} (hM : 0 < M) : z^2 ≠ M*(M+1) := by
  intro h
  have ha := abs_nonneg z
  have hs : |z|^2 = M*(M+1) := by simpa only [sq_abs] using h
  by_cases hz : |z| ≤ M
  · have hsq := mul_self_le_mul_self ha hz
    nlinarith
  · have hz' : M+1 ≤ |z| := by omega
    have hsq := mul_self_le_mul_self (show 0 ≤ M+1 by omega) hz'
    nlinarith

end TaylorGalois.LargeGap
