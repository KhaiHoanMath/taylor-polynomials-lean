import TaylorGalois.AlphabetMain
import TaylorGalois.FourierUniform

/-! # Uniform alphabet laws from the common four-prime probability input

The Fourier condition for every L ≥ 35 is proved. Consequently a separate
`UniformEstimate` assumption is unnecessary if `FourPrimeEstimate L` is given.
The random-polynomial probability estimate itself remains an explicit input.
-/

noncomputable section
namespace TaylorGalois.Alphabet
open Filter Topology MeasureTheory Fourier26

variable {L : ℕ} [NeZero L]

theorem uniform_monic_of_fourPrime (hL : 35 ≤ L) (h : FourPrimeEstimate L) :
    MonicEstimate (fun _ : Fin L => (L:ℝ)⁻¹) := by
  apply h _ (fun _ => by positivity)
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  · exact Uniform.fourierTest hL

theorem uniformEstimate_of_fourPrime
    (h : ∀ L : ℕ, ∀ [NeZero L], FourPrimeEstimate L) : UniformEstimate := by
  intro L _ hL
  exact uniform_monic_of_fourPrime hL (h L)

/-- The uniform-law measure conclusion uses the same probability theorem
as the quadratic and convolution laws. -/
theorem uniform_ae_zero_of_fourPrime (F : Type*) [Field F] [NumberField F]
    (hL : 35 ≤ L) (h : FourPrimeEstimate L) :
    ∀ᵐ w ∂iid (fun _ : Fin L => (L:ℝ)⁻¹), Tendsto (rate F w) atTop (𝓝 0) := by
  have hp (i : Fin L) : 0 < (L:ℝ)⁻¹ := by positivity
  have hs : (∑ _ : Fin L, (L:ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (by positivity)]
  exact (proposition_of_monic F hp hs (uniform_monic_of_fourPrime hL h)).2.2.1

end TaylorGalois.Alphabet
