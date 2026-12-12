import TaylorGalois.ReciprocalRow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Positivity for the even reciprocal half-integral sections

A direct sum of squares gives a quantitative strengthening of the
real-root exclusion used in the corollary following the central-binomial
classification. This argument does not require integration.
-/

namespace TaylorGalois.Reciprocal
open Polynomial Finset

private theorem three_terms (x : ℝ) (m : ℕ) :
    0 ≤ x^(2*m)/(2*((2*m : ℕ) : ℝ)+1)
      + 2*(x^(2*m+1)/(2*((2*m+1 : ℕ) : ℝ)+1))
      + x^(2*m+2)/(2*((2*m+2 : ℕ) : ℝ)+1) := by
  have h : ∀ a : ℝ, 0 < a →
      0 ≤ 1/a + 2*x/(a+2) + x^2/(a+4) := by
    intro a ha
    have hp : 0 < a+2 := by positivity
    have hq : 0 < a+4 := by positivity
    have e : 1/a + 2*x/(a+2) + x^2/(a+4) =
        ((a+2)*x+(a+4))^2 / ((a+2)^2*(a+4)) + 4/(a*(a+2)^2) := by
      field_simp
      ring
    rw [e]
    positivity
  have h₁ := h (4*(m : ℝ)+1) (by positivity)
  have h₂ : 0 ≤ x^(2*m) := by rw [pow_mul]; positivity
  convert! mul_nonneg h₂ h₁ using 1
  push_cast
  rw [pow_add, pow_add]
  ring

theorem half_lower (x : ℝ) (m : ℕ) :
    1 + x^(2*m) / (2*((2*m : ℕ) : ℝ)+1) ≤
      2 * ∑ i ∈ range (2*m+1), x^i / (2*(i : ℝ)+1) := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ]
    linarith only [ih, three_terms x m]

theorem half_positive (x : ℝ) (m : ℕ) :
    0 < ((row 1 2 (2*m) (fun _ => 1)).map (Rat.castHom ℝ)).eval x := by
  have h₁ := half_lower x m
  have h₂ : 0 ≤ x^(2*m) / (2*((2*m : ℕ) : ℝ)+1) := by rw [pow_mul]; positivity
  have h₃ : 0 < ∑ i ∈ range (2*m+1), x^i / (2*(i : ℝ)+1) := by linarith
  rw [row, Polynomial.map_sum, eval_finsetSum]
  refine h₃.trans_eq (sum_congr rfl ?_)
  intro i _
  rw [map_monomial, eval_monomial]
  simp [add_comm, div_eq_mul_inv, mul_comm]

end TaylorGalois.Reciprocal
