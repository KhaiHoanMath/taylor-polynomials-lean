import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Contraction in consecutive blocks

If a product has factors in [0,1] and at least one factor in every block
of length d is at most β, then its first n factors have product at most
β^(n/d). This is the product estimate in Lemma 5.1 of Bary-Soroker,
Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, https://arxiv.org/abs/2007.14567.
-/

namespace TaylorGalois.RandomPolynomial
open Finset

/-- A product of numbers in [0,1] is at most any one of its factors. -/
theorem product_le_factor {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    {j : ι} (hj : j ∈ s) : ∏ i ∈ s, f i ≤ f j := by
  rw [← prod_erase_mul s f hj]
  apply mul_le_of_le_one_left (hf0 j hj)
  exact prod_le_one (fun i hi => hf0 i (mem_of_mem_erase hi))
    (fun i hi => hf1 i (mem_of_mem_erase hi))

/-- The complete-block form of the geometric contraction estimate. -/
theorem product_complete_blocks_le (f : ℕ → ℝ) (d : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) (hf0 : ∀ i, 0 ≤ f i)
    (hb : ∀ r, ∏ j ∈ range d, f (r*d+j) ≤ β) (r : ℕ) :
    ∏ i ∈ range (r*d), f i ≤ β^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,prod_range_add,pow_succ]
    exact mul_le_mul ih (hb r) (prod_nonneg (fun _ _ => hf0 _)) (pow_nonneg hβ _)

/-- One contracting factor in each block gives geometric decay. -/
theorem product_range_le_pow_div (f : ℕ → ℝ) (d n : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hb : ∀ r, ∃ j < d, f (r*d+j) ≤ β) :
    ∏ i ∈ range n, f i ≤ β^(n/d) := by
  have hblocks (r : ℕ) : ∏ j ∈ range d, f (r*d+j) ≤ β := by
    obtain ⟨j,hj,hjβ⟩ := hb r
    exact (product_le_factor (range d) (fun j => f (r*d+j))
      (fun _ _ => hf0 _) (fun _ _ => hf1 _) (mem_range.mpr hj)).trans hjβ
  have hn : (n/d)*d ≤ n := Nat.div_mul_le_self n d
  rw [← prod_range_mul_prod_Ico f hn]
  apply le_trans (mul_le_of_le_one_right (prod_nonneg (fun _ _ => hf0 _))
    (prod_le_one (fun _ _ => hf0 _) (fun _ _ => hf1 _)))
  exact product_complete_blocks_le f d hβ hf0 hblocks (n/d)

end TaylorGalois.RandomPolynomial
