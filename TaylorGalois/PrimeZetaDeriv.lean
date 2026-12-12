import TaylorGalois.PrimeZetaConvolution
import TaylorGalois.InertiaCoefficients

/-!
# Coefficients of the logarithmic derivative of the Dedekind zeta function
-/

open NumberField

namespace TaylorGalois.PrimeZeta

/-- The coefficients are nonnegative, bounded by the absolute degree times
the von Mangoldt function, and on rational primes they count prime ideals
of residue degree one with logarithmic weight. -/
theorem logDeriv_coefficients (K : Type) [Field K] [NumberField K] :
    ∃ f : ℕ → ℝ, 0 ≤ f ∧
      (∀ n, f n ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) ∧
      (∀ p : ℕ, p.Prime → f p = (Nat.card (Marks.PrimesOfNorm K p) : ℝ) * Real.log p) ∧
      (∀ s : ℂ, 1 < s.re → dedekindZeta K s ≠ 0 ∧
        HasSum (fun n ↦ LSeries.term (fun n ↦ (f n : ℂ)) s n)
          (-(deriv (dedekindZeta K) s) / dedekindZeta K s)) := by
  obtain ⟨f,hf,hB,hp,hS⟩ := exists_coefficients K
  refine ⟨f,hf,hB,hp,fun s hs => ⟨zeta_ne_zero K hs,?_⟩⟩
  rw [← pair_log_deriv K hs]
  exact hS s hs

end TaylorGalois.PrimeZeta
