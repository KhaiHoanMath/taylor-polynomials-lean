import TaylorGalois.EdgeClassOrder

/-!
# The two positive root orders at a cubic unit cluster

This is the Newton-edge calculation needed at two for change index four,
proved directly from the root equation and the unique-minimum rule.
-/

namespace TaylorGalois.Tail.ThreeFour
open Polynomial Finset Reciprocal

variable {K : Type*} [Field K]

theorem add_order_of_lt (v : DiscreteOrder K) {a b : K} (ha : a ≠ 0)
    (hlt : v.val a < v.val b) :
    a+b ≠ 0 ∧ v.val (a+b) = v.val a := by
  have hn : a+b ≠ 0 := by
    intro he
    have hb' : b = -a := eq_neg_of_add_eq_zero_left (add_comm b a ▸ he)
    rw [hb', v.neg] at hlt
    exact hlt.false
  refine ⟨hn, ?_⟩
  have hlo := v.add hn
  have hback := v.add (a := a+b) (b := -b) (by simpa using ha)
  rw [add_neg_cancel_right, v.neg] at hback
  omega

structure CubicEdge (v : DiscreteOrder K) (f : K[X]) (e : ℤ) : Prop where
  pos : 0 < e
  constant_ne : f.coeff 0 ≠ 0
  constant_lower : 3*e ≤ v.val (f.coeff 0)
  one_ne : f.coeff 1 ≠ 0
  one_val : v.val (f.coeff 1) = e
  two_lower : f.coeff 2 ≠ 0 → e ≤ v.val (f.coeff 2)
  three_ne : f.coeff 3 ≠ 0
  three_val : v.val (f.coeff 3) = 0
  integral : ∀ i, f.coeff i ≠ 0 → 0 ≤ v.val (f.coeff i)

namespace CubicEdge

variable {v : DiscreteOrder K} {f : K[X]} {e : ℤ}

theorem root_ne (h : CubicEdge v f e) {x : K} (hr : f.IsRoot x) : x ≠ 0 := by
  rintro rfl
  exact h.constant_ne (by rw [coeff_zero_eq_eval_zero]; exact hr)

theorem positive_root_order (h : CubicEdge v f e) {x : K}
    (hr : f.IsRoot x) (hx : 0 < v.val x) :
    2*v.val x = e ∨ v.val x = v.val (f.coeff 0)-e := by
  have hx0 := h.root_ne hr
  let u : ℕ → K := fun i => f.coeff i*x^i
  have hv (i : ℕ) (hi : f.coeff i ≠ 0) :
      v.val (u i) = v.val (f.coeff i)+(i:ℤ)*v.val x := by
    rw [show u i = _ from rfl, v.mul hi (pow_ne_zero i hx0), v.pow_eq hx0]
  have hz : ∑ i ∈ f.support, u i = 0 := by
    have hh := hr
    rw [IsRoot, eval_eq_sum, Polynomial.sum_def] at hh
    exact hh
  have h3 : v.val (u 3) = 3*v.val x := by rw [hv 3 h.three_ne, h.three_val]; simp
  have h1 : v.val (u 1) = e+v.val x := by rw [hv 1 h.one_ne, h.one_val]; simp
  have h0 : v.val (u 0) = v.val (f.coeff 0) := by rw [hv 0 h.constant_ne]; simp
  have hlo : e ≤ 2*v.val x := by
    by_contra! hn
    apply (v.sum_exact (mem_support_iff.mpr h.three_ne)
      (mul_ne_zero h.three_ne (pow_ne_zero 3 hx0)) ?_).1 hz
    intro i hi hi3 hui
    have hci : f.coeff i ≠ 0 := (mul_ne_zero_iff.mp hui).1
    rw [h3, hv i hci]
    rcases i with _ | _ | _ | i
    · simpa using (show 3*v.val x < v.val (f.coeff 0) by
        have := h.constant_lower; omega)
    · rw [h.one_val]; norm_num only; omega
    · have := h.two_lower hci
      norm_num only
      omega
    · have hi4 : 4 ≤ i+3 := by omega
      have hi4' : (4 : ℤ) ≤ i+3 := by exact_mod_cast hi4
      have hvi := h.integral (i+3) hci
      push_cast
      nlinarith
  rcases eq_or_lt_of_le hlo with he | he
  · exact Or.inl he.symm
  · right
    have ht := v.tie (mem_support_iff.mpr h.constant_ne) (mem_support_iff.mpr h.one_ne)
      (mul_ne_zero h.constant_ne (pow_ne_zero 0 hx0))
      (mul_ne_zero h.one_ne (pow_ne_zero 1 hx0)) hz (by
        intro i hi hi0 hi1 hui
        have hci : f.coeff i ≠ 0 := (mul_ne_zero_iff.mp hui).1
        rw [h1, hv i hci]
        by_cases hi2 : i = 2
        · subst i
          have := h.two_lower hci
          norm_num only
          omega
        have hi3 : 3 ≤ i := by omega
        have hi3' : (3 : ℤ) ≤ i := by exact_mod_cast hi3
        have hvi := h.integral i hci
        nlinarith)
    rw [h0, h1] at ht
    omega

theorem positive_root_lower (h : CubicEdge v f e) {x : K}
    (hr : f.IsRoot x) (hx : 0 < v.val x) : e ≤ 2*v.val x := by
  rcases h.positive_root_order hr hx with he | he
  · omega
  · have := h.constant_lower
    omega

end CubicEdge
end TaylorGalois.Tail.ThreeFour
