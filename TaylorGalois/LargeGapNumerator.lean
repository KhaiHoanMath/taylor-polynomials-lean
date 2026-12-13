import TaylorGalois.LargeGapTails
import TaylorGalois.LargeGapMate

/-!
# The positive large-gap numerator

Concrete coefficient, energy and end-window identities for
`X^A + N X^(A-k) - (N+1)`.  These supply the hypotheses of the generic
reciprocal-product rigidity theorem.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial Finset

theorem front_degree (N : ℤ) (k : ℕ) : (front N k).natDegree ≤ k := by
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_one]; omega
  · exact natDegree_C_mul_X_pow_le _ _

theorem weight_front (N : ℤ) {k : ℕ} (hk : 0 < k) :
    weight (front N k) = 1 + N^2 := by
  have hs : (front N k).support ⊆ {0, k} := by
    intro i hi
    by_contra hn
    have hn' : i ≠ 0 ∧ i ≠ k := by
      simpa only [mem_insert, mem_singleton, not_or] using hn
    have hi0 : i ≠ 0 := hn'.1
    have hik : i ≠ k := hn'.2
    have hz : (front N k).coeff i = 0 := by
      simp [front, coeff_one, coeff_X_pow, hi0, hik]
    exact (mem_support_iff.mp hi) hz
  rw [weight_eq_sum hs, sum_insert (by simp; omega), sum_singleton]
  simp [front, coeff_one, coeff_X_pow, hk.ne, hk.ne']

theorem weight_back (N : ℤ) : weight (back N) = (N+1)^2 := by
  rw [weight, back, sum_C_index (by simp)]
  ring

theorem weight_front_add_back (N : ℤ) {k : ℕ} (hk : 0 < k) :
    weight (front N k) + weight (back N) = budget N := by
  rw [weight_front N hk, weight_back]
  rfl

/-- The reverse numerator of the positive section. -/
def numerator (N : ℤ) (k A : ℕ) : ℤ[X] :=
  (front N k).reflect A + back N

theorem numerator_eq (N : ℤ) {k A : ℕ} (hkA : k ≤ A) :
    numerator N k A = X^A + C N * X^(A-k) - C (N+1) := by
  simp only [numerator, front, back, reflect_add, reflect_one,
    reflect_C_mul_X_pow, revAt_le hkA, map_neg]
  rfl

theorem numerator_eq_trinomial (N : ℤ) {k A : ℕ} (hkA : k ≤ A) :
    numerator N k A = trinomial 0 (A-k) A (-(N+1)) N 1 := by
  rw [numerator_eq N hkA]
  simp only [trinomial_def, pow_zero, mul_one, C_1, one_mul, map_neg]
  ring

theorem numerator_degree (N : ℤ) {k A : ℕ} (hk : 0 < k) (hkA : k < A) :
    (numerator N k A).natDegree = A := by
  rw [numerator_eq_trinomial N hkA.le]
  exact trinomial_natDegree (by omega) (by omega) one_ne_zero

theorem numerator_monic (N : ℤ) {k A : ℕ} (hk : 0 < k) (hkA : k < A) :
    (numerator N k A).Monic := by
  rw [numerator_eq_trinomial N hkA.le]
  exact trinomial_monic (by omega) (by omega)

theorem numerator_zero (N : ℤ) {k A : ℕ} (hk : 0 < k) (hkA : k < A) :
    (numerator N k A).coeff 0 = -(N+1) := by
  rw [numerator_eq_trinomial N hkA.le]
  exact trinomial_trailing_coeff' (by omega) (by omega)

theorem numerator_trailing {N : ℤ} {k A : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hkA : k < A) :
    (numerator N k A).natTrailingDegree = 0 := by
  apply natTrailingDegree_eq_zero.mpr
  right
  rw [numerator_zero N hk hkA]
  omega

theorem weight_numerator {N : ℤ} {k A : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hkA : k < A) :
    weight (numerator N k A) = budget N := by
  have ht : 0 < A-k := by omega
  have htA : A-k < A := by omega
  rw [weight, numerator_eq_trinomial N hkA.le, sum_def,
    trinomial_support ht htA (by omega) hN.ne' one_ne_zero,
    sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton,
    trinomial_trailing_coeff' ht htA, trinomial_middle_coeff ht htA,
    trinomial_leading_coeff' ht htA]
  simp only [budget]
  ring

/-- The low part of two separated reflected polynomials comes entirely from
the polynomial at the low end. -/
theorem low_reflect_add_of_degrees {a b : ℤ[X]} {A m : ℕ}
    (ha : a.natDegree < m) (hb : b.natDegree < m)
    (hm : 0 < m) (hsep : 2*m ≤ A+1) :
    low (a.reflect A + b) (m-1) = b := by
  ext i
  by_cases hi : i < m
  · have hi' : i ≤ m-1 := by omega
    have hiA : i ≤ A := by omega
    have hai : a.natDegree < A-i := by omega
    simp only [coeff_low, if_pos hi', coeff_add, coeff_reflect,
      revAt_le hiA, coeff_eq_zero_of_natDegree_lt hai, zero_add]
  · have hi' : ¬i ≤ m-1 := by omega
    have hbi : b.natDegree < i := by omega
    simp only [coeff_low, if_neg hi', coeff_eq_zero_of_natDegree_lt hbi]

theorem numerator_low (N : ℤ) {k A m : ℕ}
    (hkm : k < m) (hm : 0 < m) (hsep : 2*m ≤ A+1) :
    low (numerator N k A) (m-1) = back N := by
  apply low_reflect_add_of_degrees ((front_degree N k).trans_lt hkm)
  · simpa only [back, natDegree_C] using hm
  · exact hm
  · exact hsep

theorem numerator_mirror {N : ℤ} {k A : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hkA : k < A) :
    (numerator N k A).mirror = (back N).reflect A + front N k := by
  rw [mirror_eq_reflect_of_endpoints (numerator_degree N hk hkA)
    (numerator_trailing hN hk hkA)]
  simp only [numerator, reflect_add, reflect_reflect, add_comm]

theorem numerator_mirror_low {N : ℤ} {k A m : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hkA : k < A)
    (hkm : k < m) (hm : 0 < m) (hsep : 2*m ≤ A+1) :
    low (numerator N k A).mirror (m-1) = front N k := by
  rw [numerator_mirror hN hk hkA]
  apply low_reflect_add_of_degrees
  · simpa only [back, natDegree_C] using hm
  · exact (front_degree N k).trans_lt hkm
  · exact hm
  · exact hsep

end TaylorGalois.LargeGap
