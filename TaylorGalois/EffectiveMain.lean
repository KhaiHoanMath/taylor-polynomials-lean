import TaylorGalois.PrescribeEffective
import TaylorGalois.EffectiveDisk

/-!
# Exact coefficients and certified polynomial approximation

The computational inputs are a Boolean label function and a rational
approximation function. Validity of the approximation is a proposition.
A closed disk and the precision of a polynomial approximation are
specified by a rational and a natural number.
-/

namespace TaylorGalois.Prescription.Effective

open Polynomial

/-- Compute one polynomial over ℚ for the whole closed disk. -/
def approximateDisk (B : ℕ → Bool) (q : ℕ → ℕ → ℚ) (h : ValidApprox q)
    (R : ℚ) (k : ℕ) : ℚ[X] :=
  diskPolynomial (coefficientsQ B q h) R k

/-- The computability proposition after Theorem A. Both outputs use
the same coefficients and the error bound is uniform in z. -/
theorem effective_prescription (B : ℕ → Bool) {ε : ℕ → ℝ} (q : ℕ → ℕ → ℚ)
    (hq : ∀ n, 2 ≤ n → ∀ k, |(q n k : ℝ) - ε n| ≤ ((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2 ≤ n → 0 < ε n) :
    let h : ValidApprox q := ⟨ε,hq,he⟩
    let a := coefficientsQ B q h
    GaloisRealization {n | B n = true} ε a ∧
      ∀ (R : ℚ) (k : ℕ) (z : ℂ), ‖z‖ ≤ (R:ℝ) →
        ‖Hutchinson.entire (fun i => (a i:ℝ)) z -
          ((approximateDisk B q h R k).map (Rat.castHom ℂ)).eval z‖ ≤ ((2:ℝ)^k)⁻¹ :=
  ⟨coefficients_spec B q hq he,fun R k _ hz =>
    disk_error (coefficients_spec B q hq he) R k hz⟩

end TaylorGalois.Prescription.Effective
