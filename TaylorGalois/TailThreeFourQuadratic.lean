import TaylorGalois.TailQuadraticSymmetric
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # The quadratic section preceding the change at index four -/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem positive_three_four_two_cyclotomic : positive 3 4 2 = cyclotomic 3 ℚ := by
  rw [cyclotomic_three]
  norm_num [positive,sectionPoly,coefficients,Prescription.trunc,Prescription.segment,
    Finset.sum_range_succ,← C_mul_X_pow_eq_monomial]
  ring

theorem positive_three_four_two_symmetric : Means.symmetric (positive 3 4 2) := by
  rw [positive_three_four_two_cyclotomic]
  apply symmetric_of_irreducible_quadratic (cyclotomic.irreducible_rat (by decide))
  rw [natDegree_cyclotomic]
  decide

end TaylorGalois.Tail
