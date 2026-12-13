import TaylorGalois.FactorialGaloisOrder
import TaylorGalois.FactorialPrimeIrreducible
import TaylorGalois.FactorialBaseChange
import TaylorGalois.PermutationGalois
import TaylorGalois.Primes
import TaylorGalois.BaseChange
import TaylorGalois.PrimeSupplyThreshold

/-!
# Alternating groups for signed reciprocal factorial powers

The explicit starting degree is the manuscript's maximum of `50`, `2k`,
and `B_F = min([F:Q]+1, 2 R_F)`. Rational irreducibility is the only
arithmetic hypothesis left in the general implication; separate theorems
in this development discharge it in the stated coprime and squared cases.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial NumberField Reciprocal Central IntermediateField
open scoped Classical

variable {p k n : ℕ} {ε : ℕ → ℚ}

/-- Three Bertrand-window primes leave at least three fixed letters for
the first prime cycle. This avoids an additional prime-distribution input. -/
theorem jordan_prime (hn : 50 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ p+3 ≤ n := by
  obtain ⟨p,q,r,hp,hq,hr,hl,hpq,hqr,hu⟩ := Primes.three (n := n/2) (by omega)
  refine ⟨p,hp,by omega,?_⟩
  rcases hq.eq_two_or_odd with hq2 | hqodd
  · omega
  rcases hr.eq_two_or_odd with hr2 | hrodd
  · omega
  omega

/-- The rational alternating-containment implication at the exact elementary
threshold, independent of the signs. -/
theorem alternating_of_irreducible (hε : Signs ε) (hk : 0 < k)
    (hn : 50 ≤ n) (hkn : 2*k ≤ n) (hi : Irreducible (sectionPoly k n ε)) :
    alt (sectionPoly k n ε) ≤ image (sectionPoly k n ε) := by
  let f := sectionPoly k n ε
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨p,hp,hl,hu⟩ := jordan_prime hn
  have hd : f.natDegree=n := sectionPoly_degree hε
  apply (gal_alternating_iff_large_prime_dvd (E := f.SplittingField)
    f hi hi.separable hp (by omega) (by omega)).mpr
  exact prime_dvd_galois_order hp hε hk (by omega) (by omega) hl

/-- The ramification alternative for extending the base field. -/
theorem alternating_field_of_unramified (F : Type*) [Field F] [NumberField F]
    (hε : Signs ε) (hk : 0 < k) (hn : 50 ≤ n) (hkn : 2*k ≤ n)
    (hi : Irreducible (sectionPoly k n ε)) (hF : UnramifiedAbove F (n/2)) :
    alt ((sectionPoly k n ε).map (algebraMap ℚ F)) ≤
      image ((sectionPoly k n ε).map (algebraMap ℚ F)) := by
  let E := AlgebraicClosure F
  have : IsAlgClosure ℚ E := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ F E⟩
  have : Nonempty (F →ₐ[ℚ] E) := ⟨IsScalarTower.toAlgHom ℚ F E⟩
  let M := ↥(normalClosure ℚ F E)
  have : IsNormalClosure ℚ F M := isNormalClosure_normalClosure ℚ F E
  have : Normal ℚ M := IsNormalClosure.normal (K := F)
  have : NumberField M := NumberField.of_module_finite ℚ M
  obtain ⟨p,hp,hl,hu⟩ := jordan_prime hn
  have hFM : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 M), (p : 𝓞 M) ∉ P.asIdeal ^ 2 :=
    Places.unramified_normalClosure hp (hF p hp (by omega))
  have hdiv := prime_dvd_relative_order M hp hε hk (by omega : k<p) (by omega) hl hFM
  have hcard : 1 < Nat.card ((sectionPoly k n ε).map (algebraMap ℚ M)).Gal :=
    hp.one_lt.trans_le (Nat.le_of_dvd (Nat.card_pos) hdiv)
  exact Transfer.ascent_via_normal_nontrivial (sectionPoly k n ε) F M hi.separable
    (by rw [sectionPoly_degree hε]; omega) hcard (alternating_of_irreducible hε hk hn hkn hi)

/-- The manuscript's minimum of the degree and ramification bounds. -/
def baseBound (F : Type*) [Field F] [NumberField F] : ℕ :=
  min (Module.finrank ℚ F+1) (2*PrimeSupply.ramificationBound F)

/-- The full alternating-containment implication of the factorial-power
proposition over every number field, at its exact stated threshold. -/
theorem alternating_field (F : Type*) [Field F] [NumberField F]
    (hε : Signs ε) (hk : 0 < k) (hn : 50 ≤ n) (hkn : 2*k ≤ n)
    (hF : baseBound F ≤ n) (hi : Irreducible (sectionPoly k n ε)) :
    alt ((sectionPoly k n ε).map (algebraMap ℚ F)) ≤
      image ((sectionPoly k n ε).map (algebraMap ℚ F)) := by
  rcases min_le_iff.mp hF with h | h
  · exact alternating_base_change F (sectionPoly k n ε) hi.separable
      (by rw [sectionPoly_degree hε]; omega)
      (by rw [sectionPoly_degree hε]; omega)
      (alternating_of_irreducible hε hk hn hkn hi)
  · apply alternating_field_of_unramified F hε hk hn hkn hi
    intro p hp hl
    exact (PrimeSupply.ramificationBound_spec F).2 p hp (by
      omega)

/-- Unconditional number-field alternating containment in every coprime
factorial degree beyond the explicit maximum. -/
theorem alternating_field_of_coprime (F : Type*) [Field F] [NumberField F]
    (hε : Signs ε) (hk : 0 < k) (hn : 50 ≤ n) (hkn : 2*k ≤ n)
    (hF : baseBound F ≤ n) (hc : n.Coprime k) :
    alt ((sectionPoly k n ε).map (algebraMap ℚ F)) ≤
      image ((sectionPoly k n ε).map (algebraMap ℚ F)) :=
  alternating_field F hε hk hn hkn hF (irreducible_of_coprime hε hk (by omega) hc)

/-- The squared-factorial family has alternating containment over every
number field once the explicit degree and ramification cutoff is reached. -/
theorem squared_alternating_field (F : Type*) [Field F] [NumberField F]
    (hε : Signs ε) (hn : 50 ≤ n) (hF : baseBound F ≤ n) :
    alt ((sectionPoly 2 n ε).map (algebraMap ℚ F)) ≤
      image ((sectionPoly 2 n ε).map (algebraMap ℚ F)) :=
  alternating_field F hε (by decide) hn (by omega) hF (squared_irreducible hε (by omega))

end TaylorGalois.Factorial
