import TaylorGalois.HalfSharperGroup

/-!
# The complete reduced half-integral polynomial-weight appendix bound

The original finite certificates and the sharper elementary estimates
overlap from 1,000,000 through 1,036,784. Thus the appendix's stated maximum
gives all three Galois conclusions in every degree, without an additional prime
support condition, upper cutoff, or quantitative prime-distribution input.
-/

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The exact reduced half-integral appendix maximum for polynomially
weighted tails, with no remaining intermediate-degree gap. -/
theorem group_at_half_appendix_bound (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i,u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : halfThreshold F a 0 ≤ n)
    (hJ : 100*J ≤ n) (hD' : 100*D ≤ n)
    (hk : 100*(specialNumerator A a 2).natAbs ≤ n)
    (hd : 100*(A.natDegree+2)^2 ≤ n)
    (hm : 100*((A.natDegree+1)*height A) ≤ n)
    (hpre : 100*prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n+1),monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  by_cases hsmall : n ≤ 1036784
  · exact group_at_half_appendix_bound_checked F ha hD hu he hk₀ hn hsmall
      hJ hD' hk hd hm hpre
  obtain ⟨habs,_,hF⟩ := halfThreshold_spec F hn
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n := by
    have hle := le_sup (f := fun i => max (u i).num.natAbs (u i).den) (mem_range.mpr hi)
    have : prefixHeight u J ≤ n := by omega
    exact max_le_iff.mp (hle.trans this)
  obtain ⟨E,hE,hw⟩ := explicit_exclusions_after_tail ha (by decide) hD hu he hk₀
    (by omega) (by omega) (by omega) (by omega) (by omega) hpre'
  have hdw : A.natDegree+2 ≤ n.sqrt/10 := by
    have hroot : 10*(A.natDegree+2) ≤ n.sqrt := Nat.le_sqrt'.mpr (by nlinarith only [hd])
    omega
  rw [← row_weights ha (by decide) n]
  exact half_group_large_of_zero_margin_card F (by omega) ha habs (by omega) hJ hF
    (fun i _ => weights_ne ha (by decide) hu i) hw

end TaylorGalois.Reciprocal.PolynomialWeights
