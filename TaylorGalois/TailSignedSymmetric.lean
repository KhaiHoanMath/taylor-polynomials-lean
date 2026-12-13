import TaylorGalois.TailTrinomialSymmetric
import TaylorGalois.TailSignedDiscriminant

/-!
# Full symmetric groups in a signed power-of-two subfamily

For every odd change index k and n+1 = 2^r with r at least two,
the signed Taylor section has the full symmetric group. Irreducibility
is proved by shifting to an Eisenstein polynomial; the group statement
then follows from inertia and the strict discriminant bound.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

/-- An unconditional infinite subfamily of the signed classification. -/
theorem signed_power_two_symmetric {k n r : ℕ} (hn : k ≤ n) (hk : Odd k)
    (hr : 2 ≤ r) (he : n+1 = 2^r) : Means.symmetric (signed k n) := by
  have hc : k.Coprime (n+1) := by
    rw [he]
    exact hk.coprime_two_right.pow_right r
  have h4 : 4 ∣ n+1 := by
    rw [he]
    exact pow_dvd_pow 2 hr
  have hi : Irreducible (ThreeTerm.overQ (signedIntegral k n)) := by
    rw [ThreeTerm.overQ, signedIntegral_map hn]
    exact signed_power_two_irreducible hn hk hr he
  have hd : signedIntegral k n ∣ X^(n+1) + C (-2 : ℤ) * X^k + C (1 : ℤ) := by
    refine ⟨X-1,?_⟩
    simpa only [map_neg, map_ofNat, C_1, neg_mul, sub_eq_add_neg] using
      (signedIntegral_identity hn).symm
  have h := symmetric_of_trinomial_discr (signedIntegral_monic hn) hi
    hk.pos (by omega : k < n+1) hc.symm hd (by
      intro p hp hp2
      constructor
      · intro h
        have hd : p ∣ 2 := by exact_mod_cast (Int.dvd_neg.mp h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one) (by
      rw [ThreeTerm.overQ, signedIntegral_map hn]
      have hd : (signed k n).natDegree = n := section_degree one_ne_zero hn
      rw [hd]
      exact (signed_four_discr hn hk h4 hc).2)
  simpa only [ThreeTerm.overQ, signedIntegral_map hn] using h

end TaylorGalois.Tail
