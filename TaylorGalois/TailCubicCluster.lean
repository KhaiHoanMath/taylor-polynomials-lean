import TaylorGalois.TailThreeFourOrder
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination

/-!
# The multiplicities of the two positive slopes in a cubic cluster
-/

namespace TaylorGalois.Tail.ThreeFour
open Finset Reciprocal
open scoped Classical

theorem order_prod {K ι : Type*} [Field K] (v : DiscreteOrder K)
    (s : Finset ι) (x : ι → K) (hx : ∀ i ∈ s, x i ≠ 0) :
    v.val (∏ i ∈ s, x i) = ∑ i ∈ s, v.val (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [v.one]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha,
      v.mul (hx a (mem_insert_self ..))
        (prod_ne_zero_iff.mpr (fun i hi => hx i (mem_insert_of_mem hi))),
      ih (fun i hi => hx i (mem_insert_of_mem hi))]

theorem cubic_order_counts {ι : Type*} [Fintype ι] (w : ι → ℤ) {e C : ℤ}
    (he : 0 < e) (hC : 3*e ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, 0 < w i → 2*w i = e ∨ w i = C-e)
    (hcard : (univ.filter fun i => 0 < w i).card = 3)
    (hsum : ∑ i, w i = C) :
    (univ.filter fun i => w i = C-e).card = 1 ∧
    (univ.filter fun i => 2*w i = e).card = 2 := by
  classical
  have pointwise (i : ι) :
      2*w i = (if 0 < w i then e else 0) +
        (if w i = C-e then 2*C-3*e else 0) := by
    by_cases hp : 0 < w i
    · rcases hc i hp with h | h
      · have hn : w i ≠ C-e := by omega
        rw [if_pos hp, if_neg hn]
        omega
      · rw [if_pos hp, if_pos h]
        omega
    · have hz : w i = 0 := by have := hw i; omega
      have hn : w i ≠ C-e := by omega
      rw [if_neg hp, if_neg hn, hz]
      ring
  have htotal := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => pointwise i)
  simp only [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
    hcard, hsum] at htotal
  have hhigh : (univ.filter fun i => w i = C-e).card = 1 := by
    have hpos : 0 < 2*C-3*e := by omega
    have hh : ((univ.filter fun i => w i = C-e).card : ℤ)*(2*C-3*e) =
        1*(2*C-3*e) := by linear_combination -htotal
    exact_mod_cast mul_right_cancel₀ hpos.ne' hh
  refine ⟨hhigh, ?_⟩
  have hsplit : (univ.filter fun i => 0 < w i) =
      (univ.filter fun i => 2*w i = e) ∪ (univ.filter fun i => w i = C-e) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · exact hc i
    · rintro (h|h) <;> omega
  have hd : Disjoint (univ.filter fun i => 2*w i = e)
      (univ.filter fun i => w i = C-e) := by
    apply disjoint_left.mpr
    intro i hi hi'
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hi').2
    omega
  rw [hsplit, card_union_of_disjoint hd, hhigh] at hcard
  omega

end TaylorGalois.Tail.ThreeFour
