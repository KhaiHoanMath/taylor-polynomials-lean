import TaylorGalois.TailPositiveEven
import TaylorGalois.TailPositiveOddIndex
import TaylorGalois.TailPositiveReduction

/-!
# Positive rational sections for every change index greater than one

The even indices use the strict discriminant bound. For odd indices,
the nonstrict bound leaves only the quadratic field containing a
square root of minus one; the simple dyadic root rules that field out.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial Filter Topology Frequency

/-- The full group for odd k greater than one, in all coprime degrees. -/
theorem positive_odd_index_symmetric {k n : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (hn : k ≤ n) (hc : k.Coprime (n+1)) : Means.symmetric (positive 1 k n) := by
  let f := (integral 1 k n).reverse
  have hq : ThreeTerm.overQ f = (positive 1 k n).reverse := integral_reverse_map 1 k n
  have hm : f.Monic := by
    apply monic_of_injective (algebraMap ℤ ℚ).injective_int
    change (ThreeTerm.overQ f).Monic
    rw [hq]
    exact reverse_positive_monic 1 hk.pos hn
  have hi : Irreducible (positive 1 k n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (1+1)) hk.pos hn).mpr hc
  have h0 : (positive 1 k n).coeff 0 ≠ 0 := by
    simp [positive, sectionPoly, Prescription.trunc, Prescription.coeff_segment,
      coefficients, hk.pos]
  have hir : Irreducible (ThreeTerm.overQ f) := hq.symm ▸
    Prescription.Specialization.irreducible_reverse hi h0
  have hdiv : f ∣ X^(n+1) + C (1 : ℤ) * X^(n+1-k) + C (-2 : ℤ) := by
    refine ⟨X-1,?_⟩
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    have h := reverse_positive_identity 1 hn
    change ThreeTerm.overQ _ = ThreeTerm.overQ _
    simp only [ThreeTerm.overQ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    change _ = ThreeTerm.overQ f * (X-1)
    rw [hq]
    norm_num [threeTerm] at h ⊢
    exact h.symm
  have hsym : Means.symmetric (positive 1 k n).reverse := by
    rw [← hq]
    apply symmetric_of_trinomial_discr_le hm hir (by omega : 0 < n+1-k)
      (by omega : n+1-k < n+1)
      ((Nat.coprime_self_sub_right (by omega)).mpr hc.symm) hdiv
    · intro p hp hp2
      constructor
      · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
      · intro h
        have hd : p ∣ 2 := by exact_mod_cast (Int.dvd_neg.mp h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · rw [hq,reverse_positive_degree 1 hk.pos hn]
      exact (positive_odd_index_discr hk hn hc).2
    · exact positive_dyadic_fixed_root hk hk1 hn hir.separable
  refine ⟨hi.separable, (Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree 1 hk.pos hn] at h
  have hd : (positive 1 k n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

/-- All positive change indices k greater than one are classified. -/
theorem positive_large_index_symmetric {k n : ℕ} (hk : 1 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 1 k n) := by
  rcases Nat.even_or_odd k with he|ho
  · exact positive_even_symmetric (by omega) hn he hc
  · exact positive_odd_index_symmetric ho hk hn hc

/-- Exact classification, including the reducible noncoprime degrees. -/
theorem positive_large_index_symmetric_iff {k n : ℕ} (hk : 1 < k) (hn : k ≤ n) :
    Means.symmetric (positive 1 k n) ↔ k.Coprime (n+1) :=
  ⟨positive_symmetric_coprime (by omega) hn, positive_large_index_symmetric hk hn⟩

/-- The unconditional frequency triple for every k greater than one. -/
theorem positive_large_index_frequency {k : ℕ} (hk : 1 < k) :
    Tendsto (triple (Means.S (positive 1 k)) (Means.A (positive 1 k))
      (Means.O (positive 1 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply positive_frequency (by omega)
  filter_upwards [eventually_ge_atTop k] with n hn hc
  exact positive_large_index_symmetric hk hn hc

end TaylorGalois.Tail
