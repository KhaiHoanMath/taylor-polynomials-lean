import TaylorGalois.EdgeClassSlope
import Mathlib.Tactic.LinearCombination

/-!
# Counting both sets of roots and multiplying the residues

The product of all roots has order zero. Together with the two possible
orders, this determines the multiplicity of each slope, including when
the horizontal lengths coincide. All products run over multisets.
-/

open Polynomial
namespace TaylorGalois.Reciprocal.Edge

variable {K : Type*} [Field K] {v : DiscreteOrder K} {f : K[X]} {j : ℕ} {e : ℤ}

/-- Multiplying terms with the same scaled order adds their orders. -/
private theorem order_product {s : Multiset K} {a b : ℤ}
    (h : ∀ x ∈ s, x ≠ 0 ∧ a * v.val x = b) :
    s.prod ≠ 0 ∧ a * v.val s.prod = (s.card:ℤ) * b := by
  induction s using Multiset.induction_on with
  | empty => simp [v.one]
  | cons x s ih =>
    obtain ⟨hx, h₁⟩ := h x (Multiset.mem_cons_self ..)
    obtain ⟨hs, h₂⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.prod_cons, Multiset.card_cons, v.mul hx hs, mul_add, h₁, h₂, Nat.cast_succ]
    exact ⟨mul_ne_zero hx hs, by ring⟩

/-- The arithmetic of the two slopes, with integers for the orders. -/
private theorem count_of_orders {n j k r s : ℕ} {a b : ℤ}
    (hn : 0 < n) (he : 0 < e) (hjk : j+k = n) (hrs : r+s = n)
    (ha : (j:ℤ) * a = (r:ℤ)*e) (hb : (k:ℤ) * b = (s:ℤ)*(-e))
    (hsum : a+b = 0) : r = j ∧ s = k := by
  have heq : ((k:ℤ)*r)*e = ((j:ℤ)*s)*e := by
    linear_combination (j:ℤ)*k*hsum - (k:ℤ)*ha - (j:ℤ)*hb
  have hcross : k*r = j*s := by exact_mod_cast mul_right_cancel₀ he.ne' heq
  have hprod : n*r = n*j := by nlinarith
  have hh := Nat.eq_of_mul_eq_mul_left hn hprod
  exact ⟨hh, by omega⟩

namespace Scaled

private theorem roots_order (h : Scaled v f j e) (hs : f.Splits)
    (hne : f.roots.prod ≠ 0) : v.val f.roots.prod = 0 := by
  have hl := leadingCoeff_ne_zero.mpr h.ne_zero
  have hm : (-1:K)^f.natDegree ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have he := h.constant_val
  rw [hs.coeff_zero_eq_leadingCoeff_mul_prod_roots, v.mul (mul_ne_zero hm hl) hne,
    v.mul hm hl, v.pow_eq (neg_ne_zero.mpr one_ne_zero), v.neg, v.one,
    h.leading_val, mul_zero, zero_add, zero_add] at he
  exact he

/-- Exact counts of both slopes in a splitting field. -/
theorem root_counts (h : Scaled v f j e) (hs : f.Splits) :
    (f.roots.filter (fun x => 0 < v.val x)).card = j ∧
    (f.roots.filter (fun x => ¬0 < v.val x)).card = f.natDegree-j := by
  let A := f.roots.filter (fun x => 0 < v.val x)
  let B := f.roots.filter (fun x => ¬0 < v.val x)
  have hsum : A + B = f.roots := Multiset.filter_add_not _ _
  have hcards : A.card + B.card = f.natDegree := by
    rw [← Multiset.card_add, hsum, hs.natDegree_eq_card_roots]
  have hA : A.prod ≠ 0 ∧ (j:ℤ) * v.val A.prod = (A.card:ℤ)*e := by
    apply order_product
    intro x hx
    obtain ⟨hr,hx'⟩ := Multiset.mem_filter.mp hx
    have hr' := (mem_roots h.ne_zero).mp hr
    exact ⟨h.root_ne hr', (h.positive hr' hx').1⟩
  have hB : B.prod ≠ 0 ∧ ((f.natDegree-j:ℕ):ℤ) * v.val B.prod = (B.card:ℤ)*(-e) := by
    apply order_product
    intro x hx
    obtain ⟨hr,hx'⟩ := Multiset.mem_filter.mp hx
    have hr' := (mem_roots h.ne_zero).mp hr
    exact ⟨h.root_ne hr', (h.negative hr' hx').1⟩
  refine count_of_orders (h.left.trans h.right) h.pos (Nat.add_sub_of_le h.right.le)
    hcards hA.2 hB.2 ?_
  rw [← v.mul hA.1 hB.1, ← Multiset.prod_add, hsum]
  apply h.roots_order hs
  rw [← hsum, Multiset.prod_add]
  exact mul_ne_zero hA.1 hB.1

/-- Residue of the product of the normalized derivatives. -/
theorem product_residue (h : Scaled v f j e) (hs : f.Splits) :
    v.Red (f.roots.map (normalized f j)).prod
      ((((j:ℤ)^j * (-((f.natDegree-j:ℕ):ℤ))^(f.natDegree-j)) : ℤ) : K) := by
  let A := f.roots.filter (fun x => 0 < v.val x)
  let B := f.roots.filter (fun x => ¬0 < v.val x)
  have hsum : A + B = f.roots := Multiset.filter_add_not _ _
  have hA : v.Red (A.map (normalized f j)).prod (((j:ℤ)^A.card : ℤ) : K) := by
    apply DiscreteOrder.Red.prod_const
    intro x hx
    obtain ⟨hr,hx'⟩ := Multiset.mem_filter.mp hx
    exact (h.positive ((mem_roots h.ne_zero).mp hr) hx').2
  have hB : v.Red (B.map (normalized f j)).prod
      (((-((f.natDegree-j:ℕ):ℤ))^B.card : ℤ) : K) := by
    apply DiscreteOrder.Red.prod_const
    intro x hx
    obtain ⟨hr,hx'⟩ := Multiset.mem_filter.mp hx
    exact (h.negative ((mem_roots h.ne_zero).mp hr) hx').2
  have hc : A.card = j ∧ B.card = f.natDegree-j := h.root_counts hs
  have hh := hA.mul_int hB
  rw [hc.1, hc.2, ← Multiset.prod_add, ← Multiset.map_add, hsum] at hh
  exact hh

end Scaled
end TaylorGalois.Reciprocal.Edge
