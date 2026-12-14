import TaylorGalois.PrimeSupplyBudgetPolynomialTail
import TaylorGalois.HalfFiniteGroup

/-!
# The reduced polynomial-weight cutoff above the elementary analytic floor

For degrees at least `2^80`, the reduced half-integral appendix maximum
dominates every term of the existing `tailThreshold`. Thus the full
group conclusion in this range needs no small-prime-support hypothesis.
The remaining uniform polynomial-weight gap is a finite degree window.
-/

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The exact reduced half-integral appendix bounds give the full group
conclusion in every degree at least `2^80`, including arbitrary composites. -/
theorem group_at_half_appendix_bound_large
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : halfThreshold F a 0 ≤ n) (hlarge : 2^80 ≤ n)
    (hJ : 100 * J ≤ n) (hD' : 100 * D ≤ n)
    (hk : 100 * (specialNumerator A a 2).natAbs ≤ n)
    (hd : 100 * (A.natDegree + 2)^2 ≤ n)
    (hm : 100 * ((A.natDegree + 1) * height A) ≤ n)
    (hpre : 100 * prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n + 1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧
      (Odd n → Central.image g = ⊤) := by
  obtain ⟨habs, _, hF⟩ := halfThreshold_spec F hn
  have hR : ramificationBound F ≤ n :=
    ramificationBound_le F (by omega : 1 ≤ n) hF
  apply group_at_tailThreshold F ha (by decide) hD hu he hk₀
  unfold tailThreshold bound
  norm_num
  omega

end TaylorGalois.Reciprocal.PolynomialWeights
