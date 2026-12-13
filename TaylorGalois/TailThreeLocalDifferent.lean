import TaylorGalois.LocalDifferent.Proof

/-!
# The local different bound above three

This wrapper exposes the unconditional local theorem in the current
ramification-index API. The underlying proof is adapted, under Apache-2.0,
from tianyipeng/fermats-last-theorem at
`9e5f05a13048588eeef806e16f4cb2161801bc8a`.
See the accompanying provenance and upstream attribution records.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField UniqueFactorizationMonoid

/-- At a prime above three, the different exponent is at most
`e - 1 + e * v₃(e)`. -/
theorem local_different_three_bound (K : Type) [Field K] [NumberField K]
    (P : Ideal (𝓞 K))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(3 : ℤ)}) (𝓞 K)) :
    (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P ≤
      P.ramificationIdx ℤ + P.ramificationIdx ℤ * padicValNat 3 (P.ramificationIdx ℤ) - 1 := by
  have h3 : (Ideal.span {(3 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp
  have hprime : (Ideal.span {(3 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three
  let : (Ideal.span {(3 : ℤ)} : Ideal ℤ).IsPrime := hprime
  let : (Ideal.span {(3 : ℤ)} : Ideal ℤ).IsMaximal := hprime.isMaximal h3
  have hm := (IsDedekindDomain.mem_primesOverFinset_iff h3 (𝓞 K)).mp hP
  let : P.IsPrime := hm.1
  let : P.LiesOver (Ideal.span {(3 : ℤ)}) := hm.2
  have h := P2MW.S_NumberField_count_normalizedFactors_differentIdeal_le_of_mem_primesOverFinset_three.solution K P hP
  rwa [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(3 : ℤ)}) P h3] at h

end TaylorGalois.Tail
