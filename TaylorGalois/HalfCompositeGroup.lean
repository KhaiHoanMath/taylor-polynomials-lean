import TaylorGalois.HalfCompositeSupply
import TaylorGalois.HalfInfinitePrime

/-!
# Full symmetric groups for an explicit infinite class of composite degrees

The reduced half-integral cutoff suffices whenever every prime divisor
of the degree below 65536 divides the numerator. This includes arbitrary
degrees supported on numerator primes and powers of any prime at least
65536. The small-prime-support condition is explicit throughout.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset Primes.HalfComposite
open scoped Classical

theorem half_group_large_of_smallPrimeSupport (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 1000000 ≤ n) (ha : a.natAbs.Coprime 2)
    (habs : 100*a.natAbs ≤ n) (hs : SmallPrimeSupport a n)
    (hE : E.card+2 ≤ n.sqrt/10) (hJ : 100*J ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hw : ∀ p j, 3*n < 2*p → p ∉ E → J ≤ j →
      Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.image g = ⊤ := by
  obtain ⟨⟨j,k,⟨p,wp,hp,hpE,hJj⟩,⟨q,wq,hq,hqE,hJk⟩,hne,hsum⟩,ht⟩ :=
    half_composite_supply hn ha habs hs hE hJ
  have hi := weighted_irreducible F wp wq hne hsum hF hu
    (hw p j hp hpE hJj wp) (hw q k hq hqE hJk wq)
  have hd : ((row a 2 n u).map (Rat.castHom F)).natDegree = n := by
    rw [natDegree_map,wp.degree hu]
  have htypes : Inertia.Types (Central.image ((row a 2 n u).map (Rat.castHom F))) n := by
    apply ht.mono
    rintro i ⟨z,wz,hz,hout,hJi⟩
    have : Fact z.Prime := ⟨wz.prime⟩
    simpa only [wz.degree hu] using
      Inertia.twoEdge_cycles (wz.twoEdge_weights hu (hw z i hz hout hJi wz))
        (by rw [wz.degree hu]; exact wz.large) (hF z wz.prime wz.large) rfl
  exact ⟨hi,(Inertia.Types.large_image htypes hi hd (by omega)).2 (odd_degree ha hs)⟩

/-- Full symmetry at the exact reduced cutoff for every degree whose
prime divisors below 65536 divide the numerator. -/
theorem half_group_of_supported_small_primes (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {C : ℝ} {n : ℕ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hC : 0 ≤ C)
    (hn : halfThreshold F a C ≤ n) (hs : SmallPrimeSupport a n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n:ℝ)+C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.image g = ⊤ := by
  by_cases hsmall : n ≤ 1036784
  · obtain ⟨hi,_,ho⟩ := half_group_of_reduced_threshold_checked F ha hC hn hsmall hu hv
    exact ⟨hi,ho (odd_degree ha hs)⟩
  obtain ⟨habs,hC',hF⟩ := halfThreshold_spec F hn
  apply half_group_large_of_smallPrimeSupport F (E:=∅) (J:=0) (by omega) ha habs hs
    (by
      simp only [Finset.card_empty]
      have : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1000000 ≤ n by omega))
      omega)
    (by omega) hF hu
  intro p j hp _ _ w
  have hp' : (n:ℝ)+C < p := by
    have : (3:ℝ)*n < 2*p := by exact_mod_cast hp
    linarith
  constructor
  · intro i hi
    exact (hv p w.prime hp' i hi).ge
  · intro i hi
    apply hv p w.prime hp' i
    rcases hi with rfl | rfl | rfl
    · omega
    · exact w.le
    · exact le_rfl

end TaylorGalois.Reciprocal

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Polynomial Finset Primes.HalfComposite
open scoped Classical

/-- The polynomial-weight appendix bounds give full symmetry in every
degree with the stated support condition on its small prime factors. -/
theorem group_at_half_appendix_bound_of_supported_small_primes
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : halfThreshold F a 0 ≤ n) (hs : SmallPrimeSupport a n)
    (hJ : 100*J ≤ n) (hD' : 100*D ≤ n)
    (hk : 100*(specialNumerator A a 2).natAbs ≤ n)
    (hd : 100*(A.natDegree+2)^2 ≤ n)
    (hm : 100*((A.natDegree+1)*height A) ≤ n)
    (hpre : 100*prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n+1),monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.image g = ⊤ := by
  by_cases hsmall : n ≤ 1036784
  · obtain ⟨hi,_,ho⟩ := group_at_half_appendix_bound_checked F ha hD hu he hk₀ hn hsmall
      hJ hD' hk hd hm hpre
    exact ⟨hi,ho (odd_degree ha hs)⟩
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
  exact half_group_large_of_smallPrimeSupport F (by omega) ha habs hs (by omega) hJ hF
    (fun i _ => weights_ne ha (by decide) hu i) (fun p j _ => hw p j)

end TaylorGalois.Reciprocal.PolynomialWeights

namespace TaylorGalois.Binomial
open PrimeSupply Reciprocal Polynomial Central Primes.HalfComposite
open scoped Classical

/-- The exact reduced half-integral cutoff gives full symmetry for
binomial sections with the explicit small-prime-support condition. -/
theorem half_group_of_supported_small_primes (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n : ℕ} (ha : a.natAbs.Coprime 2)
    (hn : halfThreshold F a 0 ≤ n) (hs : SmallPrimeSupport a n) :
    Irreducible (B ((a:F)/2) n) ∧ image (B ((a:F)/2) n) = ⊤ := by
  obtain ⟨habs,_,hF⟩ := halfThreshold_spec F hn
  have ha' : a ≠ 0 := fun hz => nonintegral ha (by decide) (hz.symm ▸ dvd_zero _)
  have hapos := Int.natAbs_pos.mpr ha'
  by_cases hsmall : n ≤ 1036784
  · obtain ⟨hi,_,ho⟩ := half_group_checked F ha (by omega) hsmall habs hF
    exact ⟨hi,ho (odd_degree ha hs)⟩
  have hi := half_irreducible_of_reduced_threshold F ha hn
  obtain ⟨_,ht⟩ := half_composite_supply (E:=∅) (J:=0) (by omega) ha habs hs
    (by
      simp only [Finset.card_empty]
      have : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1000000 ≤ n by omega))
      omega) (by omega)
  have hnd := nonintegral ha (by decide : 2 ≤ 2)
  have hd := natDegree_B (admissible_rat F (by decide : 2 ≠ 0) hnd) n
  have htypes : Inertia.Types (image (B ((a:F)/2) n)) n := by
    apply ht.mono
    rintro i ⟨z,wz,_,_,_⟩
    exact Inertia.binomial_cycles (by decide) hnd wz (hF z wz.prime wz.large)
  exact ⟨hi,(Inertia.Types.large_image htypes hi hd (by omega)).2 (odd_degree ha hs)⟩

/-- In particular, all prime powers are covered if their prime divides
the numerator or is at least 65536. -/
theorem half_group_prime_power (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {p k : ℕ} (ha : a.natAbs.Coprime 2) (hp : p.Prime)
    (hpa : p ∣ a.natAbs ∨ 65536 ≤ p)
    (hn : halfThreshold F a 0 ≤ p^k) :
    Irreducible (B ((a:F)/2) (p^k)) ∧ image (B ((a:F)/2) (p^k)) = ⊤ := by
  apply half_group_of_supported_small_primes F ha hn
  intro q hq hqn hsmall
  have hqp : q ∣ p := hq.dvd_of_dvd_pow hqn
  have he : q = p := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
  rcases hpa with h | h
  · simpa only [he] using h
  · omega

end TaylorGalois.Binomial
