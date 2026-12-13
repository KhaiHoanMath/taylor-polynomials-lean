import TaylorGalois.LocalDifferent.Five

/-!
# The local different bound above five

This wrapper exposes the unconditional local theorem in the current
ramification-index API. The underlying proof is a separately checked
prime-five adaptation, under Apache-2.0, of the prime-three proof from
tianyipeng/fermats-last-theorem at
`9e5f05a13048588eeef806e16f4cb2161801bc8a`.
See the accompanying provenance and upstream attribution records.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField UniqueFactorizationMonoid

/-- At a prime above five, the different exponent is at most
`e - 1 + e * v₅(e)`. -/
theorem local_different_five_bound (K : Type) [Field K] [NumberField K]
    (P : Ideal (𝓞 K))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(5 : ℤ)}) (𝓞 K)) :
    (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P ≤
      P.ramificationIdx ℤ + P.ramificationIdx ℤ * padicValNat 5 (P.ramificationIdx ℤ) - 1 := by
  have h5 : (Ideal.span {(5 : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp
  have hprime : (Ideal.span {(5 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_ofNat_iff.mpr Nat.prime_five)
  let : (Ideal.span {(5 : ℤ)} : Ideal ℤ).IsPrime := hprime
  let : (Ideal.span {(5 : ℤ)} : Ideal ℤ).IsMaximal := hprime.isMaximal h5
  have hm := (IsDedekindDomain.mem_primesOverFinset_iff h5 (𝓞 K)).mp hP
  let : P.IsPrime := hm.1
  let : P.LiesOver (Ideal.span {(5 : ℤ)}) := hm.2
  have h := P2MW.S_NumberField_count_normalizedFactors_differentIdeal_le_of_mem_primesOverFinset_five.solution K P hP
  rwa [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(5 : ℤ)}) P h5] at h

end TaylorGalois.Tail
