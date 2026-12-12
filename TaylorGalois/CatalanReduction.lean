import TaylorGalois.CatalanCoefficients
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.CharP.Frobenius

/-!
# The reduction of the reciprocal Catalan sections

We prove the polynomial identities of §5 in arbitrary characteristic-`p` fields,
including the squarefreeness and the Frobenius action on all nonzero roots.
-/

open Finset Polynomial

namespace TaylorGalois.Catalan

noncomputable section

/-- The monic reciprocal of the degree-`n` Catalan section. -/
def Q (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ j ∈ range (n+1), (c j : R[X]) * X ^ (n-j)

/-- The unreversed section. -/
def P (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ j ∈ range (n+1), (c j : R[X]) * X ^ j

section Integral

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]

theorem map_Q (f : R →+* S) (n : ℕ) : (Q R n).map f = Q S n := by
  simp [Q, Polynomial.map_sum]

@[simp] theorem Q_zero : Q R 0 = 1 := by simp [Q]

theorem Q_succ (n : ℕ) : Q R (n+1) = X * Q R n + (c (n+1) : R[X]) := by
  unfold Q
  rw [sum_range_succ, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [show n + 1 - j = n - j + 1 by have := mem_range.mp hj; omega, pow_succ]
    ring
  · simp

theorem Q_monic [Nontrivial R] (n : ℕ) : (Q R n).Monic ∧ (Q R n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Q_succ]
    have hd : (X * Q R n).natDegree = n + 1 := by
      rw [natDegree_X_mul ih.1.ne_zero, ih.2]
    have hlt : (c (n+1) : R[X]).natDegree < (X * Q R n).natDegree := by
      rw [hd]
      simp
    exact ⟨(monic_X.mul ih.1).add_of_left (degree_lt_degree hlt), (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd⟩

theorem reflect_P (n : ℕ) : (P R n).reflect n = Q R n := by
  let h : R[X] →+ R[X] :=
    { toFun := reflect n
      map_zero' := reflect_zero
      map_add' := fun f g ↦ reflect_add f g n }
  change h (P R n) = Q R n
  unfold P Q
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  change reflect n ((c j : R[X]) * X ^ j) = _
  rw [← C_eq_natCast, reflect_C_mul_X_pow, revAt_le (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem reverse_Q [Nontrivial R] (n : ℕ) : (Q R n).reverse = P R n := by
  rw [Polynomial.reverse, (Q_monic n).2, ← reflect_P, reflect_reflect]

theorem coeff_Q {n j : ℕ} (hj : j ≤ n) : (Q R n).coeff (n-j) = (c j : R) := by
  rw [← reflect_P, coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hj]
  unfold P
  rw [finsetSum_coeff, sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [← C_eq_natCast, coeff_C_mul_X_pow]; simp
  · intro i _ hi
    rw [← C_eq_natCast, coeff_C_mul_X_pow]; simp [Ne.symm hi]

end Integral

section Reduction

variable {K : Type*} [Field K] {p k n : ℕ} [CharP K p]

/-- The trailing coefficients after index `k` disappear modulo `p`. -/
theorem reduction (hk : p = 2 * k + 1) (hkn : k ≤ n) (hn : n+1 < p) :
    Q K n = X ^ (n-k) * Q K k := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Q_succ, cast_eq_zero_of_gt_half hk hn (by omega), add_zero, ih (by omega),
      show n + 1 - k = n - k + 1 by omega, pow_succ]
    ring

variable [Fact p.Prime]

/-- The reduction identity `2 Q_k = X^(k+1) - (X-4)^(k+1)`. -/
theorem difference_of_powers (hk : p = 2 * k + 1) :
    2 * Q K k = X ^ (k+1) - (X - 4) ^ (k+1) := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  rw [sub_eq_add_neg X, add_comm X, add_pow, sum_range_succ']
  simp only [pow_zero, tsub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
    Nat.succ_sub_succ_eq_sub]
  rw [show ∀ a b : K[X], a - (b + a) = -b by intros; ring, ← Finset.sum_neg_distrib]
  unfold Q
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjk := mem_range.mp hj
  rw [← mul_assoc, coefficient_congruence hk (by omega)]
  ring

/-- The Frobenius polynomial is a multiple of the reduced reciprocal. -/
theorem frobenius_product (hk : p = 2 * k + 1) :
    Q K k * (X ^ (k+1) + (X-4) ^ (k+1)) = 2 * (X ^ p + X - 4) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : K[X]) ≠ 0 := by
    simpa using cast_ne_zero (R := K[X]) (m := 2) (by decide) (by have := hp.two_le; omega)
  have h4 : (4 : K[X]) ^ p = 4 := by
    simpa only [frobenius_def] using map_ofNat (frobenius K[X] p) 4
  apply mul_left_cancel₀ h2
  rw [← mul_assoc, difference_of_powers hk, mul_comm (_ - _) (_ + _), ← sq_sub_sq,
    ← pow_mul, ← pow_mul, show (k+1)*2 = p+1 by omega, pow_succ, pow_succ,
    sub_pow_char, h4]
  ring

theorem reduced_separable (hk : p = 2 * k + 1) : (Q K k).Separable := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : K) ≠ 0 := by
    simpa using cast_ne_zero (R := K) (m := 2) (by decide) (by have := hp.two_le; omega)
  apply Polynomial.Separable.of_mul_left (g := X ^ (k+1) + (X-4) ^ (k+1))
  rw [frobenius_product hk, separable_def]
  have hd : derivative (2 * (X ^ p + X - 4) : K[X]) = 2 := by
    simp [Polynomial.derivative_X_pow]
  rw [hd]
  exact ⟨0, C ((2 : K)⁻¹), by rw [zero_mul, zero_add, ← C_ofNat, ← C_mul,
    inv_mul_cancel₀ h2, map_one]⟩

theorem reduced_squarefree (hk : p = 2 * k + 1) : Squarefree (Q K k) :=
  (reduced_separable hk).squarefree

/-- Arithmetic Frobenius acts as the affine involution on nonzero roots. -/
theorem root_frobenius (hk : p = 2 * k + 1) (hkn : k ≤ n) (hn : n+1 < p)
    {x : K} (hx : x ≠ 0) (hr : (Q K n).IsRoot x) : x ^ p = 4 - x := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : K) ≠ 0 := by
    simpa using cast_ne_zero (R := K) (m := 2) (by decide) (by have := hp.two_le; omega)
  rw [Polynomial.IsRoot, reduction hk hkn hn, eval_mul, eval_pow, eval_X] at hr
  have hr' := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hx)
  have hf := congrArg (Polynomial.eval x) (frobenius_product (K := K) hk)
  simp only [eval_mul, hr', zero_mul, eval_ofNat, eval_sub, eval_add, eval_pow, eval_X] at hf
  have he := (mul_eq_zero.mp hf.symm).resolve_left h2
  linear_combination he

end Reduction
end
end TaylorGalois.Catalan
