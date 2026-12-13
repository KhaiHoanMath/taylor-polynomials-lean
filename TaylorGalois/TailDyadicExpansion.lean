import TaylorGalois.TailSwanValuation
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Choose.Basic

/-!
# The cancellation in Swan's formula at two

A second-order expansion over the integers determines the valuation
when Swan's two summands have equal valuations. The proof uses an
actual polynomial remainder divisible by X cubed, so every higher
coefficient is retained.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

/-- If the linear coefficient is twice the evaluation point times an
integer, and the quadratic coefficient is odd, evaluation at a nonzero
even integer has exactly twice that integer's 2-adic valuation. -/
theorem valuation_second_order {f : ℤ[X]} {v z : ℤ}
    (hv : v ≠ 0) (he : (2 : ℤ) ∣ v) (h0 : f.coeff 0 = 0)
    (h1 : f.coeff 1 = 2*v*z) (h2 : (f.coeff 2 : ZMod 2) = 1) :
    f.eval v ≠ 0 ∧ padicValRat 2 ((f.eval v : ℤ) : ℚ) = 2 * padicValRat 2 (v : ℚ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : X^3 ∣ f - C (f.coeff 1)*X - C (f.coeff 2)*X^2 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i <;>
      simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, h0] <;> norm_num
  obtain ⟨g,hg⟩ := hd
  let w : ℤ := 2*z + f.coeff 2 + v*g.eval v
  have hval : f.eval v = v^2*w := by
    have h := congrArg (fun f : ℤ[X] => f.eval v) hg
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow, h1] at h
    dsimp [w]
    linear_combination h
  have hv0 : (v : ZMod 2) = 0 := (CharP.intCast_eq_zero_iff (ZMod 2) 2 v).mpr he
  have hw : (w : ZMod 2) = 1 := by
    simp [w, h2, hv0, show (2 : ZMod 2) = 0 by decide]
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hw2 : ¬ (2 : ℤ) ∣ w := by
    intro h
    have hz := (CharP.intCast_eq_zero_iff (ZMod 2) 2 w).mpr h
    rw [hw] at hz
    exact one_ne_zero hz
  have hfw : f.eval v ≠ 0 := by rw [hval]; exact mul_ne_zero (pow_ne_zero _ hv) hw0
  refine ⟨hfw,?_⟩
  rw [hval, Int.cast_mul, Int.cast_pow, padicValRat.mul
    (pow_ne_zero _ (by exact_mod_cast hv)) (by exact_mod_cast hw0), padicValRat.pow]
  simp only [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hw2, Int.ofNat_zero,
    add_zero, Nat.cast_ofNat]

private theorem choose_two_odd (d : ℕ) : (2*d+1).choose 2 = (2*d+1)*d := by
  rw [Nat.choose_two_right, show 2*d+1-1 = 2*d by omega]
  have he : (2*d+1)*(2*d) = ((2*d+1)*d)*2 := by ring
  rw [he, Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- The quadratic coefficient parity needed by the positive family. -/
theorem choose_two_sum_odd {m u : ℕ} (hm : Odd m) (hu : Odd u) :
    Odd ((m+2*u).choose 2 + m.choose 2) := by
  obtain ⟨c,hc⟩ := hm
  obtain ⟨b,hb⟩ := hu
  have hA : m+2*u = 2*(c+u)+1 := by omega
  rw [hA, hc, choose_two_odd, choose_two_odd]
  refine ⟨(c+u)^2+c^2+c+b,?_⟩
  nlinarith

/-- The integer bracket after removing the common power of two from
Swan's formula for k = 2u, with u and m odd. -/
theorem positive_swan_bracket {u m : ℕ} (hu : Odd u) (hm : Odd m) :
    let A := m+2*u
    let v := m+u
    (A : ℤ)^A + (u : ℤ)^(2*u)*(m : ℤ)^m ≠ 0 ∧
      padicValRat 2 (((A : ℤ)^A + (u : ℤ)^(2*u)*(m : ℤ)^m : ℤ) : ℚ) =
        2 * padicValRat 2 (v : ℕ) := by
  let A := m+2*u
  let v := m+u
  let f : ℤ[X] := (X+C (u : ℤ))^A + C ((u : ℤ)^(2*u))*(X+C (-(u : ℤ)))^m
  have hm0 : 0 < m := hm.pos
  have hu0 : 0 < u := hu.pos
  have hA0 : 0 < A := by dsimp [A]; omega
  have hA1 : A-1 = 2*u+(m-1) := by dsimp [A]; omega
  have hcoeff (j : ℕ) : f.coeff j =
      (u : ℤ)^(A-j)*(A.choose j : ℤ) +
      (u : ℤ)^(2*u)* (-(u : ℤ))^(m-j)*(m.choose j : ℤ) := by
    simp only [f, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
    ring
  have h0 : f.coeff 0 = 0 := by
    rw [hcoeff]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hm.neg_pow]
    rw [mul_neg, ← pow_add]
    simp [A, add_comm]
  have hm1 : Even (m-1) := by
    obtain ⟨c,hc⟩ := hm
    exact ⟨c, by omega⟩
  have h1 : f.coeff 1 = 2*(v : ℕ)*(u : ℤ)^(A-1) := by
    rw [hcoeff, Nat.choose_one_right, Nat.choose_one_right, hm1.neg_pow,
      ← pow_add, ← hA1]
    have he : (A : ℤ)+(m : ℤ) = 2*(v : ℕ) := by dsimp [A,v]; ring
    linear_combination (u : ℤ)^(A-1)*he
  have h2 : (f.coeff 2 : ZMod 2) = 1 := by
    have hu1 : (u : ZMod 2) = 1 := by
      obtain ⟨b,hb⟩ := hu
      simp [hb, Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
    have hsum : ((A.choose 2 + m.choose 2 : ℕ) : ZMod 2) = 1 := by
      obtain ⟨b,hb⟩ := choose_two_sum_odd hm hu
      simp [A, hb, Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
    rw [hcoeff]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_natCast, Nat.cast_add, hu1, one_pow, one_mul, mul_one,
      show -(1 : ZMod 2) = 1 by decide] using hsum
  have hve : (2 : ℤ) ∣ (v : ℕ) := by
    have h := hm.add_odd hu
    exact_mod_cast h.two_dvd
  have hv0 : (v : ℤ) ≠ 0 := by dsimp [v]; positivity
  have hval := valuation_second_order hv0 hve h0 h1 h2
  have hev : f.eval (v : ℤ) = (A : ℤ)^A+(u : ℤ)^(2*u)*(m : ℤ)^m := by
    simp only [f, eval_add, eval_pow, eval_X, eval_C, eval_mul]
    have he1 : (v : ℤ)+(u : ℤ) = (A : ℤ) := by dsimp [A,v]; ring
    have he2 : (v : ℤ)+ -(u : ℤ) = (m : ℤ) := by dsimp [v]; ring
    rw [he1,he2]
  rw [hev] at hval
  simpa only [Int.cast_natCast] using hval

end TaylorGalois.Tail
