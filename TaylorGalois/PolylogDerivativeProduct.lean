import TaylorGalois.PolylogShape
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The local discriminant valuation for polylogarithms

Write M = n+1. The three weights min(M ord(x), t), for t = 0, 1,
−1, record the negative part of ord(x) and detect unit roots by
a second difference. This avoids counting the roots on each edge
separately. The valuations below are in the splitting field.
-/

open Polynomial
namespace TaylorGalois.Polylog.Shape
open Reciprocal

variable {K : Type*} [Field K] {v : DiscreteOrder K} {f : K[X]} {p q k n : ℕ} {e : ℤ}
  (h : Shape v f p q k n e)

include h

theorem weighted (hs : f.Splits) {t : ℤ} (ht : -1 ≤ t) (ht' : t ≤ 1)
    {j : ℕ} (hj : j=p ∨ j=q) (hj' : t*p ≥ t*j) (hj'' : t*q ≥ t*j) :
    (f.roots.map (contribution v ((n:ℤ)+1) t)).sum =
      ((n:ℤ)+1)*(-(k:ℤ)*e) + t*j := by
  have hjn : j ≤ n := by have := h.pn; have := h.right; omega
  have hm : (k:ℤ)*e ≥ 1 := mul_pos (by exact_mod_cast h.pos) h.pos_e
  refine gauss_sum v (by positivity) hs (h.all_ne _ (Nat.zero_le _))
    h.leading ?_ (h.all_ne j hjn) ?_
  · intro i hi
    have hin := (le_natDegree_of_ne_zero hi).trans_eq h.deg
    rw [h.values _ hin]
    split
    · rename_i hi'
      rcases hi' with rfl | rfl <;> omega
    have htij : t*(j:ℤ) ≤ t*i + n := by
      rcases (show t = -1 ∨ t = 0 ∨ t = 1 by omega) with ht|ht|ht <;> rw [ht] <;> linarith
    have hb := mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℤ)+1 by positivity)
    linarith only [htij,hb]
  rw [h.values j hjn,if_pos hj]

variable [CharZero K]

private theorem root_identity {x : K} (hr : f.IsRoot x) :
    let m : ℤ := (n:ℤ)+1
    let g := fun t => contribution v m t x
    m*v.val (f.derivative.eval x) = ((n:ℤ)-1)*g 0 +
      m*((k:ℤ)-1)*e*(g 1 + g (-1) - 2*g 0) := by
  dsimp only [contribution]
  rw [(h.deriv_order hr).2]
  split
  · have hm : 1 ≤ ((n:ℤ)+1)*v.val x := mul_pos (by positivity) ‹0 < v.val x›
    rw [min_eq_right (by omega : (0:ℤ) ≤ ((n:ℤ)+1)*v.val x),
      min_eq_right hm, min_eq_right (by omega : (-1:ℤ) ≤ ((n:ℤ)+1)*v.val x)]
    ring
  split
  · have hm : ((n:ℤ)+1)*v.val x ≤ -1 := by
      have ht := mul_neg_of_pos_of_neg (by positivity : 0 < (n:ℤ)+1) ‹v.val x < 0›
      omega
    rw [min_eq_left (by omega : ((n:ℤ)+1)*v.val x ≤ 0),
      min_eq_left (by omega : ((n:ℤ)+1)*v.val x ≤ 1), min_eq_left hm]
    ring
  rw [show v.val x = 0 by omega]
  norm_num
  ring

private theorem product_identity (s : Multiset K) (hs : ∀ x ∈ s, f.IsRoot x) :
    let m : ℤ := (n:ℤ)+1
    let G := fun t => (s.map (contribution v m t)).sum
    (s.map f.derivative.eval).prod ≠ 0 ∧
    m*v.val (s.map f.derivative.eval).prod = ((n:ℤ)-1)*G 0 +
      m*((k:ℤ)-1)*e*(G 1 + G (-1) - 2*G 0) := by
  dsimp only
  induction s using Multiset.induction_on with
  | empty => simp [v.one]
  | cons x s ih =>
    have hr := hs x (Multiset.mem_cons_self ..)
    obtain ⟨hne,hid⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    have hd := (h.deriv_order hr).1
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨mul_ne_zero hd hne, ?_⟩
    rw [v.mul hd hne]
    have hx := h.root_identity hr
    dsimp only at hx
    linarith only [hx,hid]

theorem product_order (hs : f.Splits) :
    (f.roots.map f.derivative.eval).prod ≠ 0 ∧
    v.val (f.roots.map f.derivative.eval).prod =
      e * (-(k:ℤ)*((n:ℤ)-1) - ((k:ℤ)-1)*((q:ℤ)-p)) := by
  have hf : f ≠ 0 := fun he => h.all_ne _ (Nat.zero_le _) (by simp [he])
  have hpq := h.pq
  have hpq' : (p:ℤ) ≤ q := by exact_mod_cast hpq
  have h₀ := h.weighted hs (t:=0) (by decide) (by decide)
    (Or.inl rfl) le_rfl (by simp)
  have h₁ := h.weighted hs (t:=1) (by decide) le_rfl
    (Or.inl rfl) le_rfl (by simpa using hpq')
  have h₂ := h.weighted hs (t:=-1) le_rfl (by decide)
    (Or.inr rfl) (by simpa using hpq') le_rfl
  obtain ⟨hne,he⟩ := h.product_identity f.roots (fun x hx => (mem_roots hf).mp hx)
  refine ⟨hne,mul_left_cancel₀ (show (n:ℤ)+1 ≠ 0 by positivity) ?_⟩
  simp only [he,h₀,h₁,h₂]
  ring

theorem discriminant_order (hs : f.Splits) :
    f.discr ≠ 0 ∧
    v.val f.discr = e * (-(k:ℤ)*((n:ℤ)-1) - ((k:ℤ)-1)*((q:ℤ)-p)) := by
  obtain ⟨hne,he⟩ := h.product_order hs
  have hn : 0 < f.natDegree := h.deg.symm ▸ (h.prime.pos.trans h.pn)
  have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  have hmul := mul_ne_zero (pow_ne_zero (f.natDegree-1) hl) hne
  have hr := resultant_eq_prod_eval f f.derivative (f.natDegree-1)
    (natDegree_derivative_le _) hs
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)] at hr
  have hleft := hr.trans_ne hmul
  have hd : f.discr ≠ 0 := right_ne_zero_of_mul hleft
  have hm := pow_ne_zero (f.natDegree*(f.natDegree-1)/2) (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))
  refine ⟨hd,?_⟩
  apply_fun v.val at hr
  rw [v.mul (mul_ne_zero hm hl) hd,v.mul hm hl,v.mul (pow_ne_zero _ hl) hne,
    v.pow_eq hl, v.pow_eq (neg_ne_zero.mpr one_ne_zero), v.neg, v.one, h.leading] at hr
  simp only [mul_zero,zero_add] at hr
  exact hr.trans he

end TaylorGalois.Polylog.Shape
