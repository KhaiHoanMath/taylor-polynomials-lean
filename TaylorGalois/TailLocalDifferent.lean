import TaylorGalois.LocalDifferent.Generic

/-! The local different bound at an arbitrary rational prime. -/

noncomputable section
namespace TaylorGalois.Tail
open NumberField UniqueFactorizationMonoid

theorem local_different_bound {p : ℕ} (hp : p.Prime)
    (K : Type) [Field K] [NumberField K]
    (P : Ideal (𝓞 K))
    (hP : P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)) :
    (normalizedFactors (differentIdeal ℤ (𝓞 K))).count P ≤
      P.ramificationIdx ℤ + P.ramificationIdx ℤ * padicValNat p (P.ramificationIdx ℤ) - 1 := by
  let : TaylorGalois.LocalDifferent.PrimeContext := ⟨p,hp⟩
  have h0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa only [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero] using hp.ne_zero
  have hprime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime := hprime
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hprime.isMaximal h0
  have hm := (IsDedekindDomain.mem_primesOverFinset_iff h0 (𝓞 K)).mp hP
  let : P.IsPrime := hm.1
  let : P.LiesOver (Ideal.span {(p : ℤ)}) := hm.2
  have h := P2MW.S_NumberField_count_normalizedFactors_differentIdeal_le_of_mem_primesOverFinset_prime.solution K P hP
  change _ ≤ (Ideal.span {(p : ℤ)}).ramificationIdx' P +
    (Ideal.span {(p : ℤ)}).ramificationIdx' P *
      padicValNat p ((Ideal.span {(p : ℤ)}).ramificationIdx' P) - 1 at h
  rwa [Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P h0] at h

end TaylorGalois.Tail
