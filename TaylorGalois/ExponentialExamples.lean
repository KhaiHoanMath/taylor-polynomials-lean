import TaylorGalois.ExponentialRational

/-! # Exact checks for exponential normalization and small Galois groups -/

noncomputable section
namespace TaylorGalois.Exponential
open Polynomial Central

example : sectionQ 2 = 1 + X + C (1/2:ℚ) * X^2 := by
  simp [sectionQ, SchurTruncatedExponential.truncatedExp,
    Finset.sum_range_succ, smul_eq_C_mul]

example : (sectionQ 2).discr = -1 := by
  rw [sectionQ_discr_div (by decide)]
  norm_num

example : (sectionQ 3).discr = -1/6 := by
  rw [sectionQ_discr_div (by decide)]
  norm_num

example : (sectionQ 4).discr = 1/576 := by
  rw [sectionQ_discr_div (by decide)]
  norm_num

example : image (sectionQ 3) = ⊤ := by
  simpa using rational_group (by decide : 2 ≤ 3)

example : image (sectionQ 4) = alt (sectionQ 4) := by
  simpa using rational_group (by decide : 2 ≤ 4)

end TaylorGalois.Exponential
