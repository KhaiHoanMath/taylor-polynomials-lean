import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring

/-! # Removing the linear factor from a polynomial discriminant -/

namespace TaylorGalois.Tail.Swan
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Removing X − r divides the discriminant by the square of the
remaining factor evaluated at r, without a separability assumption. -/
theorem discr_linear (f : K[X]) (hf : 0 < f.natDegree) (r : K) :
    (f * (X-C r)).discr = (f.eval r)^2 * f.discr := by
  let n := f.natDegree
  have hn : 0 < n := hf
  have hn' : f.natDegree = n := rfl
  have h0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  let g := f * (X-C r)
  have hd : g.natDegree = n+1 := by
    rw [show g = f*(X-C r) from rfl, natDegree_mul h0 (X_sub_C_ne_zero r),
      natDegree_X_sub_C]
  have hd' : g.derivative.natDegree ≤ n :=
    (natDegree_derivative_le g).trans (by omega)
  have hmul := resultant_mul_right f f.derivative (X-C r) n hn'.le
  rw [natDegree_derivative,hn',natDegree_X_sub_C,show n-1+1=n by omega,
    resultant_X_sub_C_right f n r hn'.le] at hmul
  have hr := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp hf)
  rw [hn'] at hr
  rw [hr] at hmul
  have hadd := resultant_add_mul_right (f := f) (g := f.derivative*(X-C r))
    (p := 1) (m := n) (n := n) (by simp) hn'.le
  rw [mul_one,hmul] at hadd
  have he : g.derivative = f.derivative * (X-C r) + f := by
    simp [g,derivative_mul]
  have hgm := resultant_mul_left f (X-C r) g.derivative n hd'
  rw [hn',natDegree_X_sub_C,resultant_X_sub_C_left _ _ r hd',he,hadd,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,mul_zero,zero_add] at hgm
  have hg := resultant_deriv (f := g) (natDegree_pos_iff_degree_pos.mp (by omega))
  have hl : g.leadingCoeff = f.leadingCoeff := by
    rw [show g = f*(X-C r) from rfl,leadingCoeff_mul,(monic_X_sub_C r).leadingCoeff,mul_one]
  rw [hd,hl,Nat.add_sub_cancel,he] at hg
  change resultant (f*(X-C r)) _ _ _ = _ at hg
  rw [hgm] at hg
  have har : (n+1)*n/2 = n*(n-1)/2 + n := by
    have : (n+1)*n = n*(n-1) + 2*n := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [ht,Nat.succ_sub_one,Nat.succ_eq_add_one];ring
    omega
  rw [har,pow_add] at hg
  apply mul_left_cancel₀ (show (-1:K)^(n*(n-1)/2)*(-1)^n * f.leadingCoeff ≠ 0 from
    mul_ne_zero (by simp) (leadingCoeff_ne_zero.mpr h0))
  change _ * g.discr = _
  rw [← hg]
  ring

end TaylorGalois.Tail.Swan
