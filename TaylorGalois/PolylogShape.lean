import TaylorGalois.PolylogGauss

/-!
# Valuations at the roots of a polylogarithm section

The indices divisible by p are either just p, or p and 2p.
For a root of order zero in the latter case we subtract p times
the root equation from the Euler derivative. This removes one
of the two exceptional terms and avoids any residual root choices.
-/

open Polynomial Finset
namespace TaylorGalois.Polylog
open Reciprocal

variable {K : Type*} [Field K] (v : DiscreteOrder K)

/-- Arithmetic of the section after extending the order to its
splitting field. The last index divisible by p is q. -/
structure Shape (f : K[X]) (p q k n : ℕ) (e : ℤ) : Prop where
  pk : k < p
  pos : 0 < k
  prime : p.Prime
  pos_e : 0 < e
  cases : q = p ∨ (q = 2*p ∧ 2 ≤ k)
  right : q < n
  deg : f.natDegree = n
  all_ne : ∀ i ≤ n, f.coeff i ≠ 0
  values : ∀ i ≤ n, v.val (f.coeff i) = if i = p ∨ i = q then -(k:ℤ)*e else 0
  nat_val : ∀ i ≤ n, i ≠ 0 → v.val (i:K) = if i = p ∨ i = q then e else 0

namespace Shape

variable {v} {f : K[X]} {p q k n : ℕ} {e : ℤ} (h : Shape v f p q k n e)
include h

theorem pq : p ≤ q := by rcases h.cases with hp|hp <;> omega
theorem pn : p < n := h.pq.trans_lt h.right

theorem support : f.support = range (n+1) := by
  ext i
  rw [mem_support_iff,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h' => (le_natDegree_of_ne_zero h').trans_eq h.deg, h.all_ne i⟩

theorem leading : v.val f.leadingCoeff = 0 := by
  rw [← coeff_natDegree, h.deg, h.values n le_rfl, if_neg]
  have := h.pn
  have := h.right
  omega

theorem root_ne {x : K} (hr : f.IsRoot x) : x ≠ 0 := by
  rintro rfl
  exact h.all_ne _ (Nat.zero_le _) (by rw [coeff_zero_eq_eval_zero]; exact hr)

variable {x : K}

theorem sum_eq (hr : f.IsRoot x) :
    ∑ i ∈ range (n+1), f.coeff i * x^i = 0 := by
  rw [← h.deg, ← eval_eq_sum_range]; exact hr

theorem eval_diff (hr : f.IsRoot x) (b : ℕ) :
    x * f.derivative.eval x =
      ∑ i ∈ range (n+1), ((i:K)-b)*(f.coeff i*x^i) := by
  have he : x * f.derivative.eval x =
      ∑ i ∈ range (n+1), (i:K) * (f.coeff i*x^i) := by
    rw [derivative_eval, Polynomial.sum_def, h.support, Finset.mul_sum]
    apply sum_congr rfl
    rintro (_|i) _
    · simp
    · rw [Nat.succ_sub_one,pow_succ]; ring
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← Finset.mul_sum, h.sum_eq hr, mul_zero, sub_zero, he]

theorem term (hr : f.IsRoot x) {i : ℕ} (hi : i ≤ n) :
    v.val (f.coeff i*x^i) =
      (if i = p ∨ i = q then -(k:ℤ)*e else 0) + (i:ℤ)*v.val x := by
  rw [v.mul (h.all_ne i hi) (pow_ne_zero i (h.root_ne hr)), v.pow_eq (h.root_ne hr), h.values i hi]

/-- For positive-order roots, the term of index p cannot dominate
the constant coefficient strictly. -/
private theorem positive_bound (hr : f.IsRoot x) (hx : 0 < v.val x) :
    0 ≤ -(k:ℤ)*e + p*v.val x := by
  by_contra! hb
  refine (v.sum_exact (u:=fun i => f.coeff i*x^i)
    (mem_range.mpr (Nat.lt_succ_of_le h.pn.le))
    (mul_ne_zero (h.all_ne p h.pn.le) (pow_ne_zero p (h.root_ne hr))) ?_).1 (h.sum_eq hr)
  intro i hi hip _
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [h.term hr h.pn.le,h.term hr hi', if_pos (Or.inl rfl)]
  split
  · rename_i he
    have hlt : p < i := by have := h.pq; omega
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hx) _
  exact hb.trans_le (add_nonneg le_rfl (mul_nonneg (by positivity) hx.le))

/-- For negative-order roots, the term of index q cannot dominate
the leading monomial strictly. -/
private theorem negative_bound (hr : f.IsRoot x) (hx : v.val x < 0) :
    (n:ℤ)*v.val x ≤ -(k:ℤ)*e + q*v.val x := by
  by_contra! hb
  refine (v.sum_exact (u:=fun i => f.coeff i*x^i)
    (mem_range.mpr (Nat.lt_succ_of_le h.right.le))
    (mul_ne_zero (h.all_ne q h.right.le) (pow_ne_zero q (h.root_ne hr))) ?_).1 (h.sum_eq hr)
  intro i hi hiq _
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [h.term hr h.right.le,h.term hr hi', if_pos (Or.inr rfl)]
  split
  · rename_i he
    have hlt : i < q := by have := h.pq; omega
    exact add_lt_add_right (mul_lt_mul_of_neg_right (by exact_mod_cast hlt) hx) _
  rw [zero_add]
  exact hb.trans_le (mul_le_mul_of_nonpos_right (by exact_mod_cast hi') hx.le)

variable [CharZero K]

private theorem deriv_eq (hr : f.IsRoot x) {j b : ℕ} (hj : j ≤ n)
    (hjb : j ≠ b) (r : ℤ)
    (he : v.val ((j:K)-b) + v.val (f.coeff j * x^j) = v.val x + r)
    (hl : ∀ i ≤ n, i ≠ j → i ≠ b →
      v.val x + r < v.val ((i:K)-b) + v.val (f.coeff i * x^i)) :
    f.derivative.eval x ≠ 0 ∧ v.val (f.derivative.eval x) = r := by
  have hx := h.root_ne hr
  let d (i : ℕ) := ((i:K)-b)*(f.coeff i*x^i)
  have hd : (j:K)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjb)
  have hj' := mul_ne_zero (h.all_ne j hj) (pow_ne_zero j hx)
  have hsum := v.sum_exact (s:=range (n+1)) (u:=d) (a:=j)
    (mem_range.mpr (Nat.lt_succ_of_le hj)) (mul_ne_zero hd hj') (by
      intro i hi hij hdi
      have hb : i ≠ b := fun e => hdi (by simp [d,e])
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hdi
      unfold d
      rw [v.mul hd hj', he, v.mul h₁ h₂]
      exact hl _ (Nat.le_of_lt_succ (mem_range.mp hi)) hij hb)
  unfold d at hsum
  rw [← h.eval_diff hr b] at hsum
  have hne := right_ne_zero_of_mul hsum.1
  have hev := hsum.2
  rw [v.mul hx hne, v.mul hd hj', he] at hev
  exact ⟨hne,add_left_cancel hev⟩


omit [CharZero K] in
theorem pos_higher (hr : f.IsRoot x) (hx : 0 < v.val x) :
    ∀ i ≤ n, i ≠ 1 → i ≠ 0 →
      v.val x + 0 < v.val ((i:K)-(0:ℕ)) + v.val (f.coeff i * x^i) := by
  have hp := h.prime.one_lt
  have hpq := h.pq
  have hqn := h.right
  have hkp := h.pk
  have he := h.pos_e
  intro i hi hi1 hi0
  rw [Nat.cast_zero, sub_zero, h.nat_val i hi hi0, h.term hr hi]
  split
  · rename_i hi'
    have hip : p ≤ i := by omega
    have hi' := mul_le_mul_of_nonneg_right (show (p:ℤ) ≤ i by omega) hx.le
    by_cases hxe : v.val x < e
    · linarith only [hxe, hi',h.positive_bound hr hx]
    have hmul := mul_le_mul_of_nonneg_left (show e ≤ v.val x by omega)
      (Int.natCast_nonneg k)
    have hmul' := mul_le_mul_of_nonneg_right (show (k:ℤ)+1 ≤ p by omega) hx.le
    linarith only [hmul,hmul',hi',he]
  have hi' := mul_lt_mul_of_pos_right (show (1:ℤ) < i by omega) hx
  linarith only [hi']

private theorem pos_derivative (hr : f.IsRoot x) (hx : 0 < v.val x) :
    f.derivative.eval x ≠ 0 ∧ v.val (f.derivative.eval x) = 0 := by
  have hp := h.prime.one_lt
  have hpq := h.pq
  have hqn := h.right
  have hkp := h.pk
  have he := h.pos_e
  refine h.deriv_eq hr (j:=1) (b:=0) (by omega) (by decide) 0 ?_ ?_
  · rw [Nat.cast_zero,sub_zero,Nat.cast_one,v.one,h.term hr (by omega),
      if_neg (by omega : ¬(1 = p ∨ 1 = q)), Nat.cast_one]
    ring
  exact h.pos_higher hr hx

omit [CharZero K] in
theorem neg_higher (hr : f.IsRoot x) (hx : v.val x < 0) :
    ∀ i ≤ n, i ≠ n → i ≠ 0 →
      v.val x + ((n:ℤ)-1)*v.val x < v.val ((i:K)-(0:ℕ)) + v.val (f.coeff i * x^i) := by
  have hpn := h.pn
  have hqn := h.right
  have hpq := h.pq
  intro i hi hin hi0
  rw [Nat.cast_zero,sub_zero,h.nat_val i hi hi0,h.term hr hi]
  split
  · rename_i hi'
    have hm := mul_le_mul_of_nonpos_right (show (i:ℤ) ≤ q by omega) hx.le
    linarith only [hm, h.pos_e, h.negative_bound hr hx]
  have hm := mul_lt_mul_of_neg_right (show (i:ℤ) < n by omega) hx
  linarith only [hm]

private theorem neg_derivative (hr : f.IsRoot x) (hx : v.val x < 0) :
    f.derivative.eval x ≠ 0 ∧ v.val (f.derivative.eval x) = ((n:ℤ)-1)*v.val x := by
  have hpn := h.pn
  have hqn := h.right
  have hpq := h.pq
  refine h.deriv_eq hr (j:=n) (b:=0) le_rfl (by omega) _ ?_ ?_
  · rw [Nat.cast_zero,sub_zero,h.nat_val n le_rfl (by omega),h.term hr le_rfl,
      if_neg (by omega : ¬(n=p ∨ n=q)),if_neg (by omega : ¬(n=p ∨ n=q))]
    ring
  exact h.neg_higher hr hx

omit [CharZero K] in
theorem no_unit (hq : q = p) (hr : f.IsRoot x) (hx : v.val x = 0) : False := by
  subst q
  have he := h.pos_e
  have hq := h.right
  have h₀ : -(k:ℤ)*e < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast h.pos)) he
  refine (v.sum_exact (u:=fun i => f.coeff i*x^i)
    (mem_range.mpr (Nat.lt_succ_of_le hq.le))
    (mul_ne_zero (h.all_ne p hq.le) (pow_ne_zero p (h.root_ne hr))) ?_).1 (h.sum_eq hr)
  intro i hi hip _
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [h.term hr hq.le,h.term hr hi', if_pos (Or.inl rfl), if_neg (by tauto : ¬(i=p ∨ i=p)),
    hx,mul_zero,mul_zero,add_zero,add_zero]
  exact h₀

private theorem unit_derivative (hr : f.IsRoot x) (hx : v.val x = 0) :
    f.derivative.eval x ≠ 0 ∧ v.val (f.derivative.eval x) = (1-(k:ℤ))*e := by
  have he := h.pos_e
  have hq := h.right
  rcases h.cases with hqp | ⟨hqp,hk⟩
  · exact (h.no_unit hqp hr hx).elim
  have hpos := h.prime.pos
  have hm : (1-(k:ℤ))*e < 0 := mul_neg_of_neg_of_pos (by omega) he
  refine h.deriv_eq hr (j:=q) (b:=p) hq.le (by omega) _ ?_ ?_
  · have hred : (q:K)-p = p := by rw [hqp]; push_cast; ring
    rw [hred,h.nat_val p h.pn.le hpos.ne', if_pos (Or.inl rfl),
      h.term hr hq.le, if_pos (Or.inr rfl), hx]
    ring
  intro i hi hiq hip
  have ht : ((i:ℤ)-p:ℤ) ≠ 0 := by omega
  have hv := v.int_integral ((i:ℤ)-p) (Int.cast_ne_zero.mpr ht)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at hv
  rw [h.term hr hi, if_neg (by tauto : ¬(i=p ∨ i=q)), hx,mul_zero,zero_add,zero_add,add_zero]
  exact hm.trans_le hv

theorem deriv_order (hr : f.IsRoot x) :
    f.derivative.eval x ≠ 0 ∧
    v.val (f.derivative.eval x) =
      if 0 < v.val x then 0 else if v.val x < 0 then ((n:ℤ)-1)*v.val x else (1-(k:ℤ))*e := by
  split
  · exact h.pos_derivative hr ‹_›
  split
  · exact h.neg_derivative hr ‹_›
  exact h.unit_derivative hr (by omega)

end Shape
end TaylorGalois.Polylog
