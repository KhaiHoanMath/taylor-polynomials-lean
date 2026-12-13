import TaylorGalois.TailSwanRoots

/-!
# The discriminant of a monic trinomial with coprime exponents

The derivative is a monomial times a binomial. Factoring it on the
left of the resultant avoids a spurious sign from the zero roots.
-/

noncomputable section
namespace TaylorGalois.Tail.Swan
open Polynomial

variable {s t A : ℕ}

private theorem clear (hA : 0 < A) (ha : A = s+t) (a b : ℂ) :
    let w := -a*s/A
    (A:ℂ)^A * (b^t - (-(w+a))^t*w^s) =
      (A:ℂ)^A*b^t - (-1:ℂ)^A*(t:ℂ)^t*(s:ℂ)^s*a^A := by
  let w := -a*s/A
  have hn : (A:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hw : (A:ℂ)*w = -a*s := by unfold w; field_simp
  have hw' : (A:ℂ)* (-(w+a)) = -a*t := by
    have hx : (A:ℂ) = (s:ℂ) + t := by exact_mod_cast ha
    linear_combination -hw - a*hx
  dsimp only
  rw [mul_sub]
  congr 1
  change (A:ℂ)^A * ((-(w+a))^t * w^s) = _
  rw [show (A:ℂ)^A = (A:ℂ)^t * A^s by rw [← pow_add]; congr 1;omega,
    mul_mul_mul_comm,← mul_pow,← mul_pow,hw',hw,mul_pow,mul_pow,
    neg_eq_neg_one_mul a,mul_pow,mul_pow,ha,pow_add,pow_add]
  ring

private theorem diff (hs : 0 < s) (ha : A = s+t) (a b : ℂ) :
    (tri A s a b).derivative =
      X^(s-1) * (C (A:ℂ) * (X^t-C (-a*s/A))) := by
  have hn : (A:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (A:ℂ)*(-a*s/A) = -(a*s) := by field_simp
  rw [tri,derivative_add,derivative_add,derivative_C,add_zero,derivative_X_pow,
    derivative_C_mul_X_pow, mul_sub (C _),← map_mul,he,map_neg,map_mul,
    show A-1 = (s-1)+t by omega,pow_add]
  ring

theorem resultant_tri (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (ha : A = s+t) (a b : ℂ) :
    resultant (tri A s a b).derivative (tri A s a b) (A-1) A =
      b^(s-1) * ((A:ℂ)^A*b^t - (-1:ℂ)^A*(t:ℂ)^t*(s:ℂ)^s*a^A) := by
  have hd := tri_degree (by omega : s < A) a b
  have hn : (A:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz : (tri A s a b).coeff 0 = b := by
    simp [coeff_zero_eq_eval_zero,tri,zero_pow hs.ne',zero_pow (by omega : A ≠ 0)]
  have h := resultant_mul_left (X^(s-1)) (C (A:ℂ) * (X^t-C (-a*s/A)))
    (tri A s a b) A hd.le
  rw [natDegree_X_pow,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hn),
    natDegree_X_pow_sub_C,show (s-1)+t=A-1 by omega,resultant_X_pow_left _ _ _ hd.le,
    hz,resultant_C_mul_left,res_binomial ht hc ha,clear (by omega) ha] at h
  rw [diff hs ha]
  exact h


private theorem sign_even (A : ℕ) : (-1:ℂ)^(A*(A-1)) = 1 := by
  rcases Nat.even_or_odd A with h|h
  · exact (h.mul_right _).neg_one_pow
  · have : Even (A-1) := by rw [Nat.odd_iff] at h;rw [Nat.even_iff];omega
    exact (this.mul_left _).neg_one_pow

/-- Swan's formula, with the same sign convention as Polynomial.discr. -/
theorem discr_tri (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (ha : A = s+t) (a b : ℂ) :
    (tri A s a b).discr = (-1:ℂ)^(A*(A-1)/2)*b^(s-1) *
      ((A:ℂ)^A*b^t - (-1:ℂ)^A*(t:ℂ)^t*(s:ℂ)^s*a^A) := by
  have hd := tri_degree (by omega : s < A) a b
  have hr := resultant_deriv (f := tri A s a b)
    (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [hd,(tri_monic (by omega : s < A) a b).leadingCoeff,mul_one,
    resultant_comm,sign_even,one_mul,resultant_tri hs ht hc ha] at hr
  rw [mul_assoc,hr,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

end TaylorGalois.Tail.Swan
