import TaylorGalois.PrimeSupplyFrequency
import TaylorGalois.SieveRareMain

/-!
# The subexponential prime-loss and polynomial-weight corollaries

The constants in the square-root bounds may depend on the array. For
polynomial weights the bound concerns the original Taylor sections,
including the exceptional prefix.
-/

namespace TaylorGalois.Reciprocal
open Filter Finset Polynomial
open scoped Classical Topology

variable {a : ℤ} {b c : ℕ} {C : ℝ} {v : ℕ → ℕ → ℚ}
variable (F : Type*) [Field F] [NumberField F]

/-- Both conclusions of the prime-loss argument, stated in terms of
the exceptional sets for the three vertex conditions. -/
theorem Rare.conclusions (hr : Rare a b c v) (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) :
    LargeWithCount F (sectionRow F a b v) :=
  hr.conclusions_of_count F h hb hv (hr.count F h hb hv)

/-- Corollary 4.12 for a subexponential product of primes supporting
nonunits. The result includes the real-cutoff square-root bound. -/
theorem subexponential (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hC : 0 ≤ C) (v : ℕ → ℕ → ℚ) (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0)
    (hl : Tendsto (fun n => Real.log (badProduct C n (v n)) / (n:ℝ)) atTop (𝓝 0)) :
    LargeWithCount F (sectionRow F a b v) :=
  (rare_of_subexponential a b hC v hv hl).conclusions F h hb hv

/-- Corollary 4.13. For every fixed number field the Galois groups
eventually contain Aₙ and are symmetric in odd degrees. The exceptional
count is bounded by a constant times √X, and the frequency triple
converges to (1,0,0). -/
theorem PolynomialWeights.main (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (P : ℚ[X]) (r : ℕ) (hP : P.eval (-(a:ℚ)/b) ≠ 0)
    (u : ℕ → ℚ) (hu : ∀ i, u i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop,
      u i = P.eval (i:ℚ) / (((a:ℚ)/b + i) * (i.factorial:ℚ)^r)) :
    LargeWithCount F (fun n ↦ (∑ i ∈ range (n+1), monomial i (u i)).map (Rat.castHom F)) := by
  obtain ⟨Q,w,hQ,hw,htail,hrow⟩ := PolynomialWeights.normalize_sections h hb P r hP u hu he
  have hr := PolynomialWeights.rare (by omega : 0 < b) Q r hQ hw htail
  have heq : sectionRow F a b (fun _ ↦ w) =
      (fun n ↦ (∑ i ∈ range (n+1), monomial i (u i)).map (Rat.castHom F)) := by
    funext n
    rw [sectionRow,hrow]
  rw [← heq]
  exact hr.conclusions F h hb (fun _ _ i _ ↦ hw i)

end TaylorGalois.Reciprocal
