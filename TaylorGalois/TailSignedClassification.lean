import TaylorGalois.TailSignedOddNumerator
import TaylorGalois.TailSignedEvenDiscriminant
import TaylorGalois.TailSignedSymmetric

/-!
# Full symmetric action for every irreducible signed section

Every coprime signed section has a strict dyadic discriminant bound.
Combining this bound with the odd-prime inertia criterion removes all
Galois-theoretic hypotheses: irreducibility alone implies the full
symmetric group. The irreducibility classification is proved separately
by the Schinzel argument in TailSignedFull.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial Filter Topology Frequency

/-- A uniform strict bound, including the cancelling numerator degrees. -/
theorem signed_discr_bound {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) :
    (signed k n).discr ≠ 0 ∧ padicValRat 2 (signed k n).discr < n := by
  by_cases hn1 : n = 1
  · have hd : (signed k n).natDegree = 1 := by
      rw [show (signed k n).natDegree = n from section_degree one_ne_zero hn, hn1]
    have hz : signed k n ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hd
      omega
    have hd' : (signed k n).degree = 1 := by
      rw [degree_eq_natDegree hz, hd]
      rfl
    rw [discr_of_degree_eq_one hd', padicValRat.one]
    norm_num [hn1]
  have hn2 : 2 ≤ n := by omega
  rcases Nat.even_or_odd (n+1) with he | ho
  · have hko : Odd k := by
      apply Nat.not_even_iff_odd.mp
      intro hk2
      have hd := Nat.dvd_gcd hk2.two_dvd he.two_dvd
      rw [hc.gcd_eq_one] at hd
      norm_num at hd
    by_cases h4 : 4 ∣ n+1
    · exact signed_four_discr hn hko h4 hc
    obtain ⟨u, hu⟩ := he.two_dvd
    have huo : Odd u := by
      apply Nat.not_even_iff_odd.mp
      intro h
      obtain ⟨b, hb⟩ := h.two_dvd
      apply h4
      refine ⟨b, ?_⟩
      rw [hu, hb]
      ring
    obtain ⟨hd, hv⟩ := signed_twice_odd_discr huo hko hn hn2 hu hc
    exact ⟨hd, by rw [hv]; omega⟩
  · obtain ⟨hd, hv⟩ := signed_odd_numerator_discr hk hn ho hc
    exact ⟨hd, by rw [hv]; positivity⟩

/-- Every irreducible signed section of positive degree has the full
symmetric group on its roots. -/
theorem signed_symmetric_of_irreducible {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hi : Irreducible (signed k n)) : Means.symmetric (signed k n) := by
  have hc : k.Coprime (n+1) := by
    by_contra h
    exact signed_reducible hk hn h hi
  have hif : Irreducible (ThreeTerm.overQ (signedIntegral k n)) := by
    rw [ThreeTerm.overQ, signedIntegral_map hn]
    exact hi
  have hd : signedIntegral k n ∣ X^(n+1) + C (-2 : ℤ) * X^k + C (1 : ℤ) := by
    refine ⟨X-1, ?_⟩
    simpa only [map_neg, map_ofNat, C_1, neg_mul, sub_eq_add_neg] using
      (signedIntegral_identity hn).symm
  have h := symmetric_of_trinomial_discr (signedIntegral_monic hn) hif
    hk (by omega : k < n+1) hc.symm hd (by
      intro p hp hp2
      constructor
      · intro h
        have hd : p ∣ 2 := by exact_mod_cast (Int.dvd_neg.mp h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one) (by
      rw [ThreeTerm.overQ, signedIntegral_map hn]
      have hd : (signed k n).natDegree = n := section_degree one_ne_zero hn
      rw [hd]
      exact (signed_discr_bound hk hn hc).2)
  simpa only [ThreeTerm.overQ, signedIntegral_map hn] using h

/-- The signed group classification reduces exactly to irreducibility;
TailSignedFull supplies the arithmetic criterion. -/
theorem signed_symmetric_iff_irreducible {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    Means.symmetric (signed k n) ↔ Irreducible (signed k n) := by
  classical
  refine ⟨fun hs => ?_, signed_symmetric_of_irreducible hk hn⟩
  let q := signed k n
  let : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) :=
    ⟨SplittingField.splits q⟩
  apply irreducible_of_gal_range_pretransitive (E := q.SplittingField) q hs.1
    (by rw [show q.natDegree = n from section_degree one_ne_zero hn]; omega)
  have ht : (Gal.galActionHom q q.SplittingField).range = ⊤ := hs.2
  rw [ht]
  constructor
  intro x y
  refine ⟨⟨Equiv.swap x y, by trivial⟩, ?_⟩
  exact Equiv.swap_apply_left x y

/-- Eventual irreducibility in the coprime degrees suffices for the
signed frequency formula, with no extra group-theoretic input. -/
theorem signed_frequency_of_irreducible {k : ℕ} (hk : 0 < k)
    (hi : ∀ᶠ n in atTop, k.Coprime (n+1) → Irreducible (signed k n)) :
    Tendsto (triple (Means.S (signed k)) (Means.A (signed k))
      (Means.O (signed k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply frequency (a := -1) (b := 1) one_ne_zero hk
  filter_upwards [hi, eventually_ge_atTop k] with n hi hn hc
  exact signed_symmetric_of_irreducible hk hn (hi hc)

end TaylorGalois.Tail
