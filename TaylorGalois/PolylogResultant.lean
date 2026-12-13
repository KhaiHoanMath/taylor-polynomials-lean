import TaylorGalois.PolylogSections
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The logarithmic discriminant in every positive degree

The logarithmic derivative is the geometric sum.  The discriminant is
the signed product of the section at the nontrivial roots of unity,
multiplied by its degree.  The constant term may be any nonzero rational;
no nonvanishing hypothesis at 1 is needed.
-/

namespace TaylorGalois.Polylog
open Polynomial Finset

/-- The finite polylogarithms satisfy the usual weight-lowering identity. -/
theorem X_mul_derivative (c : ℚ) (k n : ℕ) :
    X * (L c (k+1) n).derivative = L c k n - C c := by
  ext i
  cases i with
  | zero => simp [coeff_L]
  | succ i =>
    rw [coeff_X_mul, coeff_derivative, coeff_sub, coeff_C]
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    rw [coeff_L, coeff_L]
    by_cases hi : i+1 ≤ n
    · simp only [hi, ↓reduceIte, Nat.succ_ne_zero]
      have hn : ((i+1:ℕ):ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.cast_add, Nat.cast_one] at hn ⊢
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hn, mul_one]
    · simp [hi]

/-- The derivative of a logarithmic section is a geometric sum. -/
theorem logarithm_derivative (c : ℚ) (n : ℕ) :
    (L c 1 n).derivative = ∑ j ∈ range n, X^j := by
  rw [L_eq, map_add, derivative_C, zero_add, derivative_sum]
  apply sum_congr rfl
  intro j _
  rw [derivative_C_mul_X_pow, pow_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one, one_mul,
    Nat.add_sub_cancel]

/-- The polynomial version of `(x-1)L'(x)=x^n-1`. -/
theorem logarithm_derivative_mul (c : ℚ) (n : ℕ) :
    (X - C 1) * (L c 1 n).derivative = X^n - C 1 := by
  rw [logarithm_derivative, map_one]
  exact mul_geom_sum _ _

private theorem logarithm_leadingCoeff {c : ℚ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    (L c 1 n).leadingCoeff = (n:ℚ)⁻¹ := by
  rw [← coeff_natDegree, degree hc, coeff_L, if_pos le_rfl, if_neg hn.ne', pow_one]

/-- The resultant identity, without division by the value at 1. -/
theorem logarithm_discriminant_resultant {c : ℚ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    (L c 1 n).discr = (-1:ℚ)^(n*(n-1)/2) * n *
      resultant (L c 1 n).derivative (L c 1 n) (n-1) n := by
  have hd : (L c 1 n).natDegree = n := degree hc _ _
  have he : Even (n*(n-1)) := Nat.even_mul_pred_self n
  have hs : (-1:ℚ)^(n*(n-1)) = 1 := he.neg_one_pow
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp (hd.symm ▸ hn))
  rw [hd, logarithm_leadingCoeff hc hn, resultant_comm, hs, one_mul] at h
  have hn' : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs' : (-1:ℚ)^(n*(n-1)/2) * (-1:ℚ)^(n*(n-1)/2) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  rw [h]
  calc
    (L c 1 n).discr = 1 * 1 * (L c 1 n).discr := by ring
    _ = ((-1:ℚ)^(n*(n-1)/2) * (-1:ℚ)^(n*(n-1)/2)) *
        ((n:ℚ) * (n:ℚ)⁻¹) * (L c 1 n).discr := by rw [hs', mul_inv_cancel₀ hn']
    _ = _ := by ring

/-- Including the factor at 1 yields a division-free norm identity.
It remains valid when the logarithmic section vanishes at 1. -/
theorem logarithm_norm_identity {c : ℚ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    (-1:ℚ)^(n*(n-1)/2) * n * resultant (X^n-C 1) (L c 1 n) n n =
      (L c 1 n).eval 1 * (L c 1 n).discr := by
  have hd : (L c 1 n).natDegree = n := degree hc _ _
  have h := resultant_mul_left (X-C 1) (L c 1 n).derivative (L c 1 n) n hd.le
  rw [logarithm_derivative_mul, natDegree_X_sub_C, natDegree_derivative, hd,
    show 1+(n-1) = n by omega, resultant_X_sub_C_left _ n 1 hd.le] at h
  rw [h, logarithm_discriminant_resultant hc hn]
  ring

section Roots
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] (φ : ℚ →+* K)
  {c : ℚ} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n)

include hn in
omit [CharZero K] in
private theorem logarithm_derivative_monic :
    ((L c 1 n).map φ).derivative.Monic := by
  rw [derivative_map, logarithm_derivative]
  exact (monic_geom_sum_X hn.ne').map φ

include hc hn in
/-- The product formula is valid whenever the geometric sum splits. -/
theorem logarithm_discriminant_roots
    (hs : ((L c 1 n).map φ).derivative.Splits) :
    φ (L c 1 n).discr = (-1:K)^(n*(n-1)/2) * n *
      ((((L c 1 n).map φ).derivative.roots).map ((L c 1 n).map φ).eval).prod := by
  have hd : ((L c 1 n).map φ).natDegree = n :=
    (natDegree_map_eq_of_injective φ.injective _).trans (degree hc _ _)
  have hr := resultant_eq_prod_eval ((L c 1 n).map φ).derivative
    ((L c 1 n).map φ) n hd.le hs
  rw [natDegree_derivative, hd, (logarithm_derivative_monic φ hn).leadingCoeff,
    one_pow, one_mul] at hr
  have he := congrArg φ (logarithm_discriminant_resultant hc hn)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast,
    ← resultant_map_map] at he
  rw [← derivative_map] at he
  exact he.trans (by rw [hr])

include hn in
omit [CharZero K] in
/-- The roots of the logarithmic derivative are all nontrivial nth roots of unity,
with multiplicities. -/
theorem logarithm_derivative_roots :
    ((L c 1 n).map φ).derivative.roots = (nthRoots n (1:K)).erase 1 := by
  classical
  have he : (X - C (1:K)) * ((L c 1 n).map φ).derivative = X^n - C 1 := by
    simpa only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_one,
      Polynomial.map_one, Polynomial.map_pow, derivative_map] using
      congrArg (Polynomial.map φ) (logarithm_derivative_mul c n)
  have hr := congrArg Polynomial.roots he
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero 1)
    (logarithm_derivative_monic φ hn).ne_zero), roots_X_sub_C] at hr
  apply_fun (fun s : Multiset K => s.erase 1) at hr
  simpa only [Multiset.singleton_add, Multiset.erase_cons_head, nthRoots] using hr

include hc hn in
/-- The logarithmic resultant formula in the manuscript, in every positive degree.
The product is over all nontrivial nth roots of unity. -/
theorem logarithm_discriminant_roots_of_unity {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    φ (L c 1 n).discr = (-1:K)^(n*(n-1)/2) * n *
      (((nthRoots n (1:K)).erase 1).map ((L c 1 n).map φ).eval).prod := by
  have hs : (X^n - C (1:K)).Splits := by
    rw [splits_iff_card_roots, natDegree_X_pow_sub_C]
    exact hζ.card_nthRoots_one
  have he : (X - C (1:K)) * ((L c 1 n).map φ).derivative = X^n - C 1 := by
    simpa only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_one,
      Polynomial.map_one, Polynomial.map_pow, derivative_map] using
      congrArg (Polynomial.map φ) (logarithm_derivative_mul c n)
  rw [← he, splits_X_sub_C_mul_iff] at hs
  rw [← logarithm_derivative_roots φ hn]
  exact logarithm_discriminant_roots φ hc hn hs

end Roots

end TaylorGalois.Polylog
