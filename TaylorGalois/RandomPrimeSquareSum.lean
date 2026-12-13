import TaylorGalois.RandomPrimeHarmonic
import Mathlib.Algebra.Field.GeomSum

/-!
# A strict bound for reciprocal squared prime norms

For every finite field and every degree cutoff, the sum of N(P)⁻² over
monic prime polynomials is at most 3/4.  The proof only uses the elementary
degree-d prime count and a finite geometric sum.  No prime asymptotic or
analytic zeta theorem is needed.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

private theorem half_geometric_Icc_le_one (m : ℕ) :
    (∑ d ∈ Icc 1 m, (1/2 : ℝ)^d) ≤ 1 := by
  have he : Icc 1 m = Ico 1 (m+1) := by ext d; simp
  rw [he, geom_sum_Ico' (by norm_num : (1/2 : ℝ) ≠ 1) (by omega)]
  norm_num only [pow_one]
  have hp : 0 ≤ (1/2 : ℝ)^(m+1) := by positivity
  linarith

private theorem half_logarithmic_sum_le (m : ℕ) :
    (∑ d ∈ Icc 1 m, (1/2 : ℝ)^d / d) ≤ 3/4 := by
  have hterm (d : ℕ) (hd : d ∈ Icc 1 m) :
      (1/2 : ℝ)^d / d ≤ (1/2)*(1/2 : ℝ)^d + if d=1 then 1/4 else 0 := by
    by_cases h : d=1
    · simp only [h]; norm_num
    · have hd2 : 2 ≤ d := by have := (mem_Icc.mp hd).1; omega
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_lt_of_lt hd2)
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
      rw [if_neg h, add_zero, div_le_iff₀ hdpos]
      have hp : 0 ≤ (1/2 : ℝ)^d := by positivity
      nlinarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hi : (∑ d ∈ Icc 1 m, if d=1 then (1/4 : ℝ) else 0) ≤ 1/4 := by
    rw [sum_ite_eq']
    split <;> norm_num
  have hg := half_geometric_Icc_le_one m
  linarith

variable (K : Type*) [Field K] [Fintype K]

theorem sum_primePolynomialsUpTo_reciprocal_square_le (m : ℕ) :
    (∑ P ∈ primePolynomialsUpTo K m,
      ((Fintype.card K : ℝ)⁻¹^P.natDegree)^2) ≤ 3/4 := by
  let r : ℝ := (Fintype.card K : ℝ)⁻¹
  have hr : 0 ≤ r := by positivity
  have hrhalf : r ≤ (1/2 : ℝ) := by
    have hq : (2 : ℝ) ≤ Fintype.card K := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))
    simpa only [r, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq
  have hmap : ∀ P ∈ primePolynomialsUpTo K m, P.natDegree ∈ Icc 1 m := by
    intro P hP
    obtain ⟨_,hd,hi⟩ := (mem_primePolynomialsUpTo K m P).mp hP
    exact mem_Icc.mpr ⟨hi.natDegree_pos,hd⟩
  calc
    _ = ∑ d ∈ Icc 1 m, ∑ P ∈ primePolynomialsUpTo K m with P.natDegree=d,
        (r^P.natDegree)^2 := (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ d ∈ Icc 1 m, r^d/d := by
      apply sum_le_sum
      intro d hd
      rw [primePolynomialsUpTo_degree_fiber K (mem_Icc.mp hd).2,
        sum_image (fun P _ Q _ h => Subtype.ext h)]
      calc
        _ = (∑ _P ∈ primePolynomials K d, r^d)*r^d := by
          rw [sum_mul]
          exact sum_congr rfl (fun P _ => by rw [P.property.2,pow_two])
        _ ≤ (1/(d : ℝ))*r^d := mul_le_mul_of_nonneg_right
          (sum_primePolynomial_reciprocal_le K (mem_Icc.mp hd).1) (pow_nonneg hr _)
        _ = _ := by ring
    _ ≤ ∑ d ∈ Icc 1 m, (1/2 : ℝ)^d/d := by
      exact sum_le_sum (fun d _ => div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hr hrhalf d) (Nat.cast_nonneg d))
    _ ≤ _ := half_logarithmic_sum_le m

theorem sum_unitPrime_reciprocal_square_le (m : ℕ) :
    (∑ P ∈ unitPrimePolynomialsUpTo K m,
      ((Fintype.card K : ℝ)⁻¹^P.natDegree)^2) ≤ 3/4 := by
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun P _ _ => sq_nonneg ((Fintype.card K : ℝ)⁻¹^P.natDegree))).trans
  exact sum_primePolynomialsUpTo_reciprocal_square_le K m

end TaylorGalois.RandomPolynomial
