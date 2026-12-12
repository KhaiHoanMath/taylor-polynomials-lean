import TaylorGalois.Newton
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Reduction at a discrete order

An integer-valued order may have an arbitrary value at zero. For congruences we
use membership in its maximal ideal, keeping zero as a separate case. This lets
us reason directly with the order on the splitting field, including at ramified
primes.
-/

namespace TaylorGalois.Reciprocal.DiscreteOrder

variable {K : Type*} [Field K] {v : DiscreteOrder K} {x y z t : K}

/-- Strictly positive order or zero. -/
def Small (v : DiscreteOrder K) (x : K) : Prop := x ≠ 0 → 0 < v.val x

/-- Equality after reduction, used on integral elements. -/
def Red (v : DiscreteOrder K) (x y : K) : Prop := v.Small (x - y)

theorem Small.add (hx : v.Small x) (hy : v.Small y) : v.Small (x + y) := by
  by_cases h : x = 0
  · rwa [h, zero_add]
  by_cases h' : y = 0
  · rwa [h', add_zero]
  exact fun hne => (lt_min (hx h) (hy h')).trans_le (v.add hne)

theorem Small.mul_left (hx : v.Small x) (hy : y ≠ 0 → 0 ≤ v.val y) : v.Small (y*x) := by
  intro h
  obtain ⟨hy',hx'⟩ := mul_ne_zero_iff.mp h
  rw [v.mul hy' hx']
  exact add_pos_of_nonneg_of_pos (hy hy') (hx hx')

theorem one (v : DiscreteOrder K) : v.val 1 = 0 := by
  simpa using v.pow_eq (one_ne_zero : (1 : K) ≠ 0) 0

theorem nat_integral (v : DiscreteOrder K) (n : ℕ) (hn : (n : K) ≠ 0) : 0 ≤ v.val n := by
  induction n with
  | zero => exact (hn (by simp)).elim
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    by_cases h : (n : K) = 0
    · rw [h, zero_add, v.one]
    exact (le_min (ih h) v.one.ge).trans (v.add hn)

theorem int_integral (v : DiscreteOrder K) (d : ℤ) (hd : (d : K) ≠ 0) : 0 ≤ v.val d := by
  rcases Int.natAbs_eq d with e|e
  · rw [e, Int.cast_natCast] at hd ⊢
    exact v.nat_integral _ hd
  · rw [e, Int.cast_neg, Int.cast_natCast] at hd ⊢
    rw [v.neg]
    exact v.nat_integral _ (neg_ne_zero.mp hd)

theorem Red.refl (v : DiscreteOrder K) (x : K) : v.Red x x := by
  intro h
  exact (h (sub_self _)).elim

theorem Red.mul (hx : v.Red x y) (hz : v.Red z t)
    (hy : y ≠ 0 → 0 ≤ v.val y) (ht : t ≠ 0 → 0 ≤ v.val t) :
    v.Red (x*z) (y*t) := by
  have h₁ := Small.mul_left hx (y := z-t) (fun h => (hz h).le)
  have h₂ := Small.mul_left hx ht
  have h₃ := Small.mul_left hz hy
  unfold Red
  rw [show x*z - y*t = (z-t)*(x-y) + t*(x-y) + y*(z-t) by ring]
  exact (h₁.add h₂).add h₃

theorem Red.mul_int {a b : ℤ} (hx : v.Red x (a : K)) (hz : v.Red z (b : K)) :
    v.Red (x*z) (((a*b : ℤ)) : K) := by
  rw [Int.cast_mul]
  exact hx.mul hz (v.int_integral a) (v.int_integral b)

theorem Red.prod_const {α : Type*} {s : Multiset α} {g : α → K} {a : ℤ}
    (h : ∀ x ∈ s, v.Red (g x) (a : K)) :
    v.Red (s.map g).prod ((a^s.card : ℤ) : K) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, Int.cast_one]
    exact Red.refl _ _
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact (h x (Multiset.mem_cons_self ..)).mul_int
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

/-- Two distinguished summands must tie in order when the entire sum is zero
and all the other terms have greater order than the second one. -/
theorem tie (v : DiscreteOrder K) {ι : Type*} {s : Finset ι} {u : ι → K}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hua : u a ≠ 0) (hub : u b ≠ 0)
    (hz : ∑ i ∈ s, u i = 0)
    (h : ∀ i ∈ s, i ≠ a → i ≠ b → u i ≠ 0 → v.val (u b) < v.val (u i)) :
    v.val (u a) = v.val (u b) := by
  rcases lt_trichotomy (v.val (u a)) (v.val (u b)) with he|he|he
  · exfalso
    refine (v.sum_exact ha hua ?_).1 hz
    intro i hi hia hui
    by_cases hib : i = b
    · rwa [hib]
    exact he.trans (h i hi hia hib hui)
  · exact he
  · exfalso
    refine (v.sum_exact hb hub ?_).1 hz
    intro i hi hib hui
    by_cases hia : i = a
    · rwa [hia]
    exact h i hi hia hib hui

/-- A sum with all but one summand strictly smaller in the valuation norm,
after division by a nonzero element. -/
theorem reduce_sum (v : DiscreteOrder K) {ι : Type*} {s : Finset ι} {u : ι → K}
    {a : ι} (ha : a ∈ s) (hz : z ≠ 0)
    (h : ∀ i ∈ s, i ≠ a → u i ≠ 0 → v.val z < v.val (u i)) :
    v.Red ((∑ i ∈ s, u i) / z) (u a / z) := by
  classical
  unfold Red
  rw [← sub_div, ← Finset.add_sum_erase _ u ha, add_sub_cancel_left]
  intro hne
  have hs : ∑ i ∈ s.erase a, u i ≠ 0 := by
    intro hzero
    exact hne (by rw [hzero, zero_div])
  have hle : v.val z + 1 ≤ v.val (∑ i ∈ s.erase a, u i) :=
    v.sum_lower (fun i hi hi' => h i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1 hi') hs
  have hm := v.mul hne hz
  rw [div_mul_cancel₀ _ hz] at hm
  omega

end TaylorGalois.Reciprocal.DiscreteOrder
