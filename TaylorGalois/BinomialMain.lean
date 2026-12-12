import TaylorGalois.CountFieldDecision
import TaylorGalois.BinomialSeries

/-!
# Theorem C with its computational assertions

The same integer multiplication table supplies the branch test in every
degree, a decision procedure for eventual symmetry, and approximations
to the asymptotic leading constant at every precision.
-/

namespace TaylorGalois.Binomial.CountField
open Central PrimeSupply Enumeration NumberField Filter Module

/-- **Theorem C.** Classification, bounded remainder, sign and vanishing
criteria, limiting frequencies and a uniform algorithm for the constant. -/
theorem theorem_C (F : Type*) [Field F] [NumberField F] {a : ℤ} {b : ℕ}
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    (∀ n : ℕ, threshold F a b 0 ≤ n →
      let f := B ((a:F)/b) n
      Irreducible f ∧ (image f = alt f ↔ criterion F a b n) ∧
        (image f = ⊤ ↔ ¬criterion F a b n)) ∧
    Conclusions F a b ∧
    ∃ m : Table (finrank ℚ F),
      enumerate m = classes F 1 ∧
      (∀ N : ℕ, constant F a b - evaluate m a b N ∈ Set.Icc (0:ℝ) (1/((N:ℝ)+1))) ∧
      (vanishes m a b = true ↔ ∀ᶠ n in atTop, image (B ((a:F)/b) n) = ⊤) ∧
      ∀ n : ℕ, threshold F a b 0 ≤ n →
        let f := B ((a:F)/b) n
        image f = if alternatingTest m a b n then alt f else ⊤ := by
  obtain ⟨hc,hs⟩ := theoremC F ha hb
  refine ⟨hc,hs,?_⟩
  have ha0 : a ≠ 0 := fun hz => nonintegral ha hb (by rw [hz]; exact dvd_zero _)
  rw [← RingOfIntegers.rank]
  let β := finBasis ℤ (𝓞 F)
  exact ⟨table β,enumerate_eq β,fun N => evaluate_error β rfl ha0 (by omega) N,
    eventual_symmetry_iff β rfl ha hb,fun _ hn => binomial_group β rfl ha hb hn⟩

end TaylorGalois.Binomial.CountField
