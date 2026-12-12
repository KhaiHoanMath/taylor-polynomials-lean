import TaylorGalois.EntirePrescription
import TaylorGalois.Transitivity
import TaylorGalois.CentralSmall

/-! # Arithmetic and analytic consequences for the same series -/

open Polynomial
namespace TaylorGalois.Prescription
variable {B : Set ℕ} {ε : ℕ → ℝ} {a : ℕ → ℚ}

/-- Every embedding of each segment splitting field is real. -/
theorem Realization.totally_real (h : Realization B ε a) (r d : ℕ)
    (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L (segment a r d)]
    (σ : L →ₐ[ℚ] ℂ) (x : L) : (σ x).im = 0 :=
  Hutchinson.segment_totally_real (fun j => by exact_mod_cast h.pos j)
    h.ratios (map_segment a r d) L σ x

theorem Realization.quadratic (h : Realization B ε a) :
    Central.image (trunc a 2) = ⊤ := by
  have hi : Irreducible (trunc a 2) := (h.pattern 2 le_rfl).1 (.inl rfl) 0 (by decide)
  have hd : (trunc a 2).natDegree = 2 := degree_segment (d := 2) (by simpa using (h.pos 2).ne')
  exact Central.image_eq_top_small hi hi.separable (by omega) (by omega)

/-- A concrete uniform approximation bound for the series realized above. -/
theorem Realization.approximation (h : Realization B ε a) (R k : ℕ)
    {N : ℕ} (hN : max 1 (max R k) ≤ N) {z : ℂ} (hz : ‖z‖ ≤ (R : ℝ)) :
    let b := fun j => (a j : ℝ)
    ‖Hutchinson.entire b z - Hutchinson.truncation b N z‖ ≤ ((2 : ℝ)^k)⁻¹ :=
  Hutchinson.truncation_error_dyadic (a := fun j => (a j : ℝ))
    (fun j => by exact_mod_cast h.pos j) h.ratios
    (fun j hj => (h.bounds j hj).2.1) R k hN hz

end TaylorGalois.Prescription
