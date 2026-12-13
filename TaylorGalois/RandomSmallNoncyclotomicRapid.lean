import TaylorGalois.RandomSmallNoncyclotomic
import TaylorGalois.RandomSmallFactorAsymptotics

/-! # Rapid exclusion of actual small noncyclotomic integer factors -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Filter
open scoped Topology

/-- Every inverse-polynomial rate holds for the actual noncyclotomic
small-factor probability under every positive interval law. -/
theorem positive_law_small_noncyclotomic_rapid {L : ℕ} (hL : 2≤L)
    {p : Fin L → ℝ} (hp : ∀ a,0<p a) (hs : ∑ a,p a=1) (r : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^r*
      eventMass (vectorMass (fun _ : Fin n => p))
        (SmallNoncyclotomicFactor (smallIntegerFactorCutoff n))) atTop (𝓝 0) := by
  obtain ⟨ρ,K,hρ,hρ1,hK,N,hN,hbound⟩ := positive_law_small_noncyclotomic_bound hL hp hs
  -- The pointwise estimate is evaluated at the same small-degree cutoff.
  let f : ℕ → ℝ := fun n => eventMass (vectorMass (fun _ : Fin n => p))
    (SmallNoncyclotomicFactor (smallIntegerFactorCutoff n))
  have hf (n : ℕ) : 0≤f n := eventMass_nonneg (vectorMass_nonneg (fun _ a => (hp a).le)) _
  apply rapid_decay_of_small_integer_factor_bound f hf hρ hρ1 hK
    (N := N) (C := 1+2*Real.log ((L:ℝ)+2)) ?_ r
  intro n hn hD hDn
  exact hbound n hn (smallIntegerFactorCutoff n) hD hDn

end TaylorGalois.RandomPolynomial
