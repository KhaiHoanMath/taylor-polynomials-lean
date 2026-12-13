import TaylorGalois.RandomSmallIntegerFactors
import TaylorGalois.RandomRationalFactorEvents

/-!
# Removing small integer factors before the common-degree sieve

Rational reducibility is covered once by the small integer-factor event and
then by simultaneous reduction factors of degrees above the cutoff. The small
probability is not summed again over all possible degrees.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped Classical

/-- The exact deterministic split between the small integer-factor estimate
and the complementary simultaneous finite-field degree window. -/
theorem reducible_monicPolynomial_small_or_joint_large {I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {L n c : ℕ} (hn : 2≤n)
    (a : Fin n → Fin L) (hred : ¬Irreducible (monicPolynomial (R := ℚ) a)) :
    SmallIntegerFactor c a ∨ ∃ d : ℕ, c+1≤d ∧ d≤n/2 ∧
      jointFactorDegreeEvent q d a := by
  have hred' : ¬Irreducible ((monicPolynomial (R := ℤ) a).map (algebraMap ℤ ℚ)) := by
    simpa only [map_monicPolynomial] using hred
  obtain ⟨d,hd,g,hg,hdeg,hdiv⟩ := exists_monic_small_integral_factor
    (monicPolynomial_monic (R := ℤ) a)
    (by simpa only [monicPolynomial_natDegree] using hn) hred'
  have hdlo : 1≤d := (mem_Icc.mp hd).1
  have hdhi : d≤n/2 := by
    simpa only [monicPolynomial_natDegree] using (mem_Icc.mp hd).2
  by_cases hdc : d≤c
  · exact Or.inl (smallIntegerFactor_of_monic_divisor hg
      (by simpa only [hdeg] using hdlo) (hdeg.trans_le hdc) hdiv)
  · refine Or.inr ⟨d,by omega,hdhi,?_⟩
    intro i
    refine ⟨⟨g.map (Int.castRingHom (ZMod (q i))),hg.map _,
      (hg.natDegree_map _).trans hdeg⟩,?_⟩
    simpa only [map_monicPolynomial] using
      Polynomial.map_dvd (Int.castRingHom (ZMod (q i))) hdiv

end TaylorGalois.RandomPolynomial
