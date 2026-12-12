import TaylorGalois.Reciprocal
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Recovering the left slope from a positive-order root

At such a root each other nonzero term has order strictly above the
constant term or the exceptional term. These two terms must tie.
This proof works even when the residue characteristic divides the index.
-/

namespace TaylorGalois.Reciprocal
open Polynomial Finset

variable {K : Type*} [Field K]

theorem DiscreteOrder.pow_eq (v : DiscreteOrder K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    v.val (x^n) = (n:ℤ) * v.val x := by
  induction n with
  | zero =>
    have := v.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero
    rw [one_mul] at this
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, v.mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem left_index_dvd_of_root (v : DiscreteOrder K) {f : K[X]} {j e : ℕ}
    (hc : f.coeff 0 ≠ 0) (hc' : v.val (f.coeff 0) = 0)
    (hj : f.coeff j ≠ 0) (hj' : v.val (f.coeff j) = -(e:ℤ))
    (hi : ∀ i, i ≠ j → f.coeff i ≠ 0 →
      0 ≤ v.val (f.coeff i) ∨ (j < i ∧ -(e:ℤ) ≤ v.val (f.coeff i)))
    {x : K} (hr : f.IsRoot x) (hx : x ≠ 0) (hx' : 0 < v.val x) : j ∣ e := by
  let u := fun i : ℕ => f.coeff i * x^i
  let s := range (f.natDegree+1)
  have hz : ∑ i ∈ s, u i = 0 := (eval_eq_sum_range (p := f) x).symm.trans hr
  have hu0 : u 0 = f.coeff 0 := by simp [u]
  have huj : u j ≠ 0 := mul_ne_zero hj (pow_ne_zero j hx)
  have h₀ : v.val (u 0) = 0 := by rw [hu0, hc']
  have hp (i : ℕ) (hi0 : i ≠ 0) (hij : i ≠ j) (hu : u i ≠ 0) :
      0 < v.val (u i) ∨ v.val (u j) < v.val (u i) := by
    have hb : f.coeff i ≠ 0 := left_ne_zero_of_mul hu
    rcases hi i hij hb with h|⟨hlt,h⟩
    · left
      change 0 < v.val (f.coeff i * x^i)
      rw [v.mul hb (pow_ne_zero i hx), v.pow_eq hx]
      exact add_pos_of_nonneg_of_pos h (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi0) hx')
    · right
      unfold u
      rw [v.mul hb (pow_ne_zero i hx), v.pow_eq hx, v.mul hj (pow_ne_zero j hx),
        v.pow_eq hx, hj']
      exact add_lt_add_of_le_of_lt h (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hx')
  have ht : v.val (u j) = 0 := by
    rcases lt_trichotomy (v.val (u j)) 0 with h|h|h
    · exfalso
      refine (v.sum_exact (s := s) (u := u) (a := j)
        (mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hj))) huj ?_).1 hz
      intro i _ hij hui
      by_cases hi0 : i = 0
      · rwa [hi0,h₀]
      exact (hp i hi0 hij hui).elim (fun hh => h.trans hh) id
    · exact h
    · exfalso
      refine (v.sum_exact (s := s) (u := u) (a := 0)
        (mem_range.mpr (Nat.succ_pos _)) (by rw [hu0]; exact hc) ?_).1 hz
      intro i _ hi0 hui
      rw [h₀]
      by_cases hij : i = j
      · rwa [hij]
      exact (hp i hi0 hij hui).elim id (fun hh => h.trans hh)
  change v.val (f.coeff j * x^j) = 0 at ht
  rw [v.mul hj (pow_ne_zero j hx), hj', v.pow_eq hx] at ht
  exact Int.natCast_dvd_natCast.mp ⟨v.val x, by omega⟩

end TaylorGalois.Reciprocal
