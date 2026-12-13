import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coefficients at the dyadic unit cluster for change index four

For `N=4u-1` and odd `m`, translating the quotient of
`X^(m+4)+N X^m-4u` by one gives a constant divisible by eight,
linear and quadratic coefficients congruent to two modulo four,
and an odd cubic coefficient.
-/

namespace TaylorGalois.Tail.ThreeFour
open Polynomial

theorem translated_coeff {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u)) (j : ℕ) :
    (f.comp (X+1)).coeff j = ((m+4).choose (j+1) : ℤ) +
      (4*u-1)*(m.choose (j+1) : ℤ) := by
  have h := congrArg (fun p : ℤ[X] => p.comp (X+1)) hf
  simp only [mul_comp, sub_comp, add_comp, pow_comp, X_comp, C_comp, one_comp] at h
  rw [add_sub_cancel_right] at h
  have hc := congrArg (fun p : ℤ[X] => p.coeff (j+1)) h
  simpa only [coeff_mul_X, coeff_sub, coeff_add, coeff_C_mul, coeff_X_add_one_pow,
    coeff_C, Nat.add_one_ne_zero, if_false, sub_zero] using hc

theorem choose_add_four_two (m : ℕ) :
    ((m+4).choose 2 : ℤ) = (m.choose 2 : ℤ)+4*m+6 := by
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one]
  ring

theorem choose_add_four_three (m : ℕ) :
    ((m+4).choose 3 : ℤ) = (m.choose 3 : ℤ)+4*(m.choose 2 : ℤ)+6*m+4 := by
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one]
  ring

theorem choose_add_four_four (m : ℕ) :
    ((m+4).choose 4 : ℤ) = (m.choose 4 : ℤ)+4*(m.choose 3 : ℤ)+
      6*(m.choose 2 : ℤ)+4*m+1 := by
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one]
  ring

theorem translated_zero {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u)) :
    (f.comp (X+1)).coeff 0 = 4*(u*m+1) := by
  rw [translated_coeff hf]
  simp only [zero_add, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem translated_one {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u)) :
    (f.comp (X+1)).coeff 1 = 4*(u*(m.choose 2 : ℤ)+m+1)+2 := by
  rw [translated_coeff hf]
  norm_num only
  rw [choose_add_four_two]
  ring

theorem translated_two {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u)) :
    (f.comp (X+1)).coeff 2 = 4*u*(m.choose 3 : ℤ)+
      4*(m.choose 2 : ℤ)+6*m+4 := by
  rw [translated_coeff hf]
  norm_num only
  rw [choose_add_four_three]
  ring

theorem translated_three {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u)) :
    (f.comp (X+1)).coeff 3 = 2*(2*u*(m.choose 4 : ℤ)+
      2*(m.choose 3 : ℤ)+3*(m.choose 2 : ℤ)+2*m)+1 := by
  rw [translated_coeff hf]
  norm_num only
  rw [choose_add_four_four]
  ring

theorem translated_low_congruences {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hu : Odd u) (hm : Odd m)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u)) :
    8 ∣ (f.comp (X+1)).coeff 0 ∧
      (∃ a : ℤ, (f.comp (X+1)).coeff 1 = 4*a+2) ∧
      (∃ a : ℤ, (f.comp (X+1)).coeff 2 = 4*a+2) ∧
      Odd ((f.comp (X+1)).coeff 3) := by
  refine ⟨?_, ⟨_, translated_one hf⟩, ?_, ?_⟩
  · rw [translated_zero hf]
    have hodd : Odd (u*(m : ℤ)) := hu.mul (by exact_mod_cast hm)
    obtain ⟨a, ha⟩ := hodd
    exact ⟨a+1, by rw [ha]; ring⟩
  · obtain ⟨a, ha⟩ := hm
    refine ⟨u*(m.choose 3 : ℤ)+(m.choose 2 : ℤ)+3*a+2, ?_⟩
    rw [translated_two hf]
    have he : (m : ℤ) = 2*a+1 := by exact_mod_cast ha
    rw [he]
    ring
  · rw [translated_three hf]
    exact ⟨_, rfl⟩

end TaylorGalois.Tail.ThreeFour
