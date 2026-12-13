import TaylorGalois.SchinzelFull
import TaylorGalois.TailSignedClassification

/-!
# The complete signed rational-family classification

Schinzel's theorem proves irreducibility of the coprime signed sections,
with precisely the two exceptional factorizations in degree six.
The established local and discriminant argument then gives the full
symmetric Galois action in every irreducible case. The frequency formula
has no remaining irreducibility or Galois-group hypothesis.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open Polynomial Filter Topology Frequency

/-- Every coprime signed section outside the two degree-six exceptions is irreducible. -/
theorem signed_irreducible {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) (hex : ¬(n=6 ∧ (k=2 ∨ k=5))) :
    Irreducible (signed k n) := by
  by_cases hn1 : n=1
  · have hd : (signed k n).natDegree = 1 := by
      rw [show (signed k n).natDegree = n from section_degree one_ne_zero hn, hn1]
    have hz : signed k n ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hd
      omega
    apply irreducible_of_degree_eq_one
    rw [degree_eq_natDegree hz, hd]
    rfl
  · have hi : Irreducible (signedIntegral k n) :=
      Schinzel.signedQuotient_irreducible (by omega) hk (by omega) hc.symm
        (by rintro ⟨hA,hk⟩; exact hex ⟨by omega,hk⟩) (signedIntegral_identity hn)
    have hq : Irreducible ((signedIntegral k n).map (algebraMap ℤ ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        (signedIntegral_monic hn).isPrimitive).mp hi
    rwa [signedIntegral_map hn] at hq

/-- The exact signed irreducibility classification, including both exceptions. -/
theorem signed_irreducible_iff {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    Irreducible (signed k n) ↔ k.Coprime (n+1) ∧ ¬(n=6 ∧ (k=2 ∨ k=5)) := by
  constructor
  · intro hi
    refine ⟨?_, ?_⟩
    · by_contra hc
      exact signed_reducible hk hn hc hi
    · rintro ⟨rfl,h⟩
      rcases h with rfl | rfl
      · exact signed_exceptions.1 hi
      · exact signed_exceptions.2 hi
  · rintro ⟨hc,hex⟩
    exact signed_irreducible hk hn hc hex

/-- Every nonexceptional coprime signed section has the full symmetric group. -/
theorem signed_symmetric {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) (hex : ¬(n=6 ∧ (k=2 ∨ k=5))) :
    Means.symmetric (signed k n) :=
  signed_symmetric_of_irreducible hk hn (signed_irreducible hk hn hc hex)

/-- The full signed symmetric-group classification in every positive degree. -/
theorem signed_symmetric_iff {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    Means.symmetric (signed k n) ↔ k.Coprime (n+1) ∧ ¬(n=6 ∧ (k=2 ∨ k=5)) :=
  (signed_symmetric_iff_irreducible hk hn).trans (signed_irreducible_iff hk hn)

/-- Schinzel's theorem supplies the signed totient frequency without assumptions. -/
theorem signed_frequency_unconditional {k : ℕ} (hk : 0 < k) :
    Tendsto (triple (Means.S (signed k)) (Means.A (signed k))
      (Means.O (signed k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply signed_frequency hk
  intro n hn h6 hc
  exact signed_symmetric hk hn hc (by omega)

end TaylorGalois.Tail
