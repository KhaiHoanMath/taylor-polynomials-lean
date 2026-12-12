import TaylorGalois.InertiaMangoldt
import TaylorGalois.PrimeZetaPairs

/-!
# Dirichlet coefficients of the sum over prime ideals and powers
-/

open NumberField IsDedekindDomain

namespace TaylorGalois.PrimeZeta

/-- The Euler sum for the negative logarithmic derivative has coefficients
bounded by the degree times the von Mangoldt function. -/
theorem exists_coefficients (K : Type) [Field K] [NumberField K] :
    ∃ f : ℕ → ℝ, 0 ≤ f ∧
      (∀ n, f n ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n) ∧
      (∀ p : ℕ, p.Prime → f p = (Nat.card (Marks.PrimesOfNorm K p) : ℝ) * Real.log p) ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun n ↦ LSeries.term (fun n ↦ (f n : ℂ)) s n)
        (∑' v : HeightOneSpectrum (𝓞 K), ∑' m : ℕ, (Real.log v.asIdeal.absNorm : ℂ) *
          ((v.asIdeal.absNorm : ℂ)^(-s)) ^ (m+1))) :=
  ⟨logCoeff K, logCoeff_nonneg K, logCoeff_le K, fun _ hp => logCoeff_prime K hp,
    fun s hs => logCoeff_hasSum s (summable_pair K hs)⟩

end TaylorGalois.PrimeZeta
