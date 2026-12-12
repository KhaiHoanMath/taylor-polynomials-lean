import TaylorGalois.Realization
import TaylorGalois.PrescribeArithmetic

/-!
# Effective uniform approximation on a closed disk

With an exact coefficient program, construct a polynomial with rational
coefficients at any prescribed dyadic precision. The cutoff depends only
on the radius and requested precision.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial

/-- Degree used for error at most 2⁻ᵏ throughout the disk of radius R. -/
def diskDegree (R : ℚ) (k : ℕ) := max 1 (max ⌈R⌉₊ k)

/-- Compute coefficients up to the chosen degree. -/
def diskPolynomial (a : ℕ → ℚ) (R : ℚ) (k : ℕ) : ℚ[X] :=
  build (diskDegree R k + 1) a

theorem diskPolynomial_eq (a : ℕ → ℚ) (R : ℚ) (k : ℕ) :
    diskPolynomial a R k = trunc a (diskDegree R k) := by
  ext i
  simp only [diskPolynomial,build_coeff,trunc,coeff_segment, Nat.zero_add, Nat.lt_succ_iff]

theorem diskPolynomial_map (a : ℕ → ℚ) (R : ℚ) (k : ℕ) :
    (diskPolynomial a R k).map (Rat.castHom ℂ) =
    (Hutchinson.segment (fun i => (a i:ℝ)) 0 (diskDegree R k)).map Complex.ofRealHom := by
  rw [diskPolynomial_eq, trunc, ← map_segment, Polynomial.map_map]
  congr 1

/-- A rational polynomial approximant with a uniform error bound. -/
theorem disk_error {B : Set ℕ} {ε : ℕ → ℝ} {a : ℕ → ℚ}
    (h : GaloisRealization B ε a) (R : ℚ) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ (R:ℝ)) :
    ‖Hutchinson.entire (fun i => (a i:ℝ)) z -
      ((diskPolynomial a R k).map (Rat.castHom ℂ)).eval z‖ ≤ ((2:ℝ)^k)⁻¹ := by
  rw [diskPolynomial_map]
  have hR : (R:ℝ) ≤ (⌈R⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil R
  exact h.toRealization.approximation ⌈R⌉₊ k (le_refl _) (hz.trans hR)

end TaylorGalois.Prescription.Effective
