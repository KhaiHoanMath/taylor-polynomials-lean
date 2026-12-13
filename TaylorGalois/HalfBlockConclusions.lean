import TaylorGalois.HalfBlockGroup
import TaylorGalois.HalfBlockCertificates
import TaylorGalois.HalfPolynomialGroup

/-!
# The reduced half-integral cutoff through degree 1,036,784

The initial prime-index bands and the 73 common-window certificates
cover this whole finite range. Both ordinary rows and polynomially
weighted tails use precisely the reduced appendix maximum. The
remaining infinite range is not asserted in this file.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The complete checked finite range for reduced half-integral rows. -/
theorem half_group_checked (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hn : 100 ≤ n) (hn' : n ≤ 1036784)
    (habs : 100*a.natAbs ≤ n) (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → 3*n < 2*p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  by_cases hsmall : n < 3000
  · exact half_group_finite F ha hn hsmall habs hF hu hv
  obtain ⟨L, U, hL, hLn, hnU, ⟨D⟩⟩ := Primes.HalfBlock.covering n (by omega) hn'
  apply half_group_of_block F D (E := ∅) (J := 0) hL hLn hnU ha habs
    (by simpa using D.two) (by omega) hF hu
  intro p j hl _ _ w
  constructor
  · intro i hi
    exact (hv p w.prime hl i hi).ge
  · intro i hi
    apply hv p w.prime hl i
    rcases hi with rfl | rfl | rfl
    · omega
    · exact w.le
    · exact le_rfl

/-- The appendix's exact reduced threshold, with arbitrary nonnegative
prime-unit margin, is sufficient throughout the checked finite range. -/
theorem half_group_of_reduced_threshold_checked (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (_hC : 0 ≤ C)
    (hn : halfThreshold F a C ≤ n) (hn' : n ≤ 1036784)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n : ℝ)+C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨habs, hC, hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz ↦ nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hpos := Int.natAbs_pos.mpr ha'
  apply half_group_checked F ha (by omega) hn' habs hF hu
  intro p hp hl
  have hl' : (3 : ℝ)*n < 2*p := by exact_mod_cast hl
  exact hv p hp (by linarith)

end TaylorGalois.Reciprocal

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The exact reduced half-integral polynomial-weight maximum, including
all leading-value prime exclusions, through degree 1,036,784. -/
theorem group_at_half_appendix_bound_checked (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : halfThreshold F a 0 ≤ n) (hn' : n ≤ 1036784)
    (hJ : 100*J ≤ n) (hD' : 100*D ≤ n)
    (hk : 100*(specialNumerator A a 2).natAbs ≤ n)
    (hd : 100*(A.natDegree+2)^2 ≤ n)
    (hm : 100*((A.natDegree+1)*height A) ≤ n)
    (hpre : 100*prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n+1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  by_cases hsmall : n < 3000
  · exact group_at_half_appendix_bound_finite F ha hD hu he hk₀ hn hsmall hJ hD' hk hd hm hpre
  obtain ⟨L, U, hL, hLn, hnU, ⟨B⟩⟩ := Primes.HalfBlock.covering n (by omega) hn'
  obtain ⟨habs, _, hF⟩ := halfThreshold_spec F hn
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n := by
    have hle := le_sup (f := fun i ↦ max (u i).num.natAbs (u i).den) (mem_range.mpr hi)
    have : prefixHeight u J ≤ n := by omega
    exact max_le_iff.mp (hle.trans this)
  obtain ⟨E, hE, hw⟩ := explicit_exclusions_after_tail ha (by decide) hD hu he hk₀
    (by omega) (by omega) (by omega) (by omega) (by omega) hpre'
  have hdw : A.natDegree+2 ≤ B.w := by
    by_contra h
    have hsq := Nat.pow_le_pow_left (by omega : B.w+1 ≤ A.natDegree+2) 2
    have hb := B.budget
    omega
  rw [← row_weights ha (by decide) n]
  exact half_group_of_block F B hL hLn hnU ha habs (by omega) hJ hF
    (fun i _ ↦ weights_ne ha (by decide) hu i) (fun p j _ ↦ hw p j)

end TaylorGalois.Reciprocal.PolynomialWeights
