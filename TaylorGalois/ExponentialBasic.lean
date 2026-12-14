import TaylorGalois.SchurExponential.Discriminant
import TaylorGalois.FactorialPowers

/-! # The exponential Taylor sections as project polynomials -/

noncomputable section
namespace TaylorGalois.Exponential
open Polynomial Finset
open scoped Classical

/-- The actual degree-`n` section of the exponential series over the rationals. -/
def sectionQ (n : ℕ) : ℚ[X] := SchurTruncatedExponential.truncatedExp n

/-- The same section over a characteristic-zero field. -/
def sectionPoly (F : Type*) [Field F] [CharZero F] (n : ℕ) : F[X] :=
  (sectionQ n).map (algebraMap ℚ F)

/-- Identification with the reciprocal-factorial-power family, exponent one. -/
theorem sectionQ_eq_factorial (n : ℕ) :
    sectionQ n = Factorial.sectionPoly 1 n (fun _ => 1) := by
  simp only [sectionQ, SchurTruncatedExponential.truncatedExp, Factorial.sectionPoly,
    pow_one, smul_eq_C_mul, C_mul_X_pow_eq_monomial]

@[simp] theorem sectionQ_coeff (n j : ℕ) :
    (sectionQ n).coeff j = if j ≤ n then (j.factorial : ℚ)⁻¹ else 0 := by
  rw [sectionQ_eq_factorial, Factorial.sectionPoly_coeff]
  simp

@[simp] theorem sectionQ_natDegree (n : ℕ) : (sectionQ n).natDegree = n := by
  rw [sectionQ_eq_factorial]
  exact Factorial.sectionPoly_degree (fun _ => Or.inl rfl)

@[simp] theorem sectionQ_leadingCoeff (n : ℕ) :
    (sectionQ n).leadingCoeff = (n.factorial : ℚ)⁻¹ := by
  rw [← coeff_natDegree, sectionQ_natDegree, sectionQ_coeff, if_pos le_rfl]

@[simp] theorem sectionPoly_natDegree (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    (sectionPoly F n).natDegree = n := by
  simp [sectionPoly, natDegree_map_eq_of_injective (algebraMap ℚ F).injective]

@[simp] theorem sectionPoly_coeff (F : Type*) [Field F] [CharZero F] (n j : ℕ) :
    (sectionPoly F n).coeff j = if j ≤ n then (j.factorial : F)⁻¹ else 0 := by
  rw [sectionPoly, coeff_map, sectionQ_coeff]
  split_ifs <;> simp

end TaylorGalois.Exponential
