import TaylorGalois.TailTrinomialSymmetric
import TaylorGalois.TailPositiveDiscriminant
import TaylorGalois.TailFrequencies
import TaylorGalois.SekiTransfer

/-!
# Full symmetric groups for every positive change index divisible by four

This closes the positive-family inertia argument in the congruence
class k = 0 mod 4, without a hypothesis asserting the desired Galois
group. Every coprime degree n >= k is symmetric, all noncoprime degrees
are reducible, and the three limiting frequencies follow.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial
open Filter Topology Frequency

theorem integral_reverse_map (N k n : ℕ) :
    ThreeTerm.overQ (integral N k n).reverse = (positive N k n).reverse := by
  rw [ThreeTerm.overQ, ← integral_map]
  ext i
  rw [coeff_map, coeff_reverse, coeff_reverse,
    natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int, coeff_map]
  rfl

/-- The positive-family specialization of the arithmetic criterion. -/
theorem positive_symmetric_of_discr {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1))
    (hv : padicValRat 2 (positive 1 k n).reverse.discr < n) :
    Means.symmetric (positive 1 k n) := by
  let f := (integral 1 k n).reverse
  have hq : ThreeTerm.overQ f = (positive 1 k n).reverse := integral_reverse_map 1 k n
  have hm : f.Monic := by
    apply monic_of_injective (algebraMap ℤ ℚ).injective_int
    change (ThreeTerm.overQ f).Monic
    rw [hq]
    exact reverse_positive_monic 1 hk hn
  have hi : Irreducible (positive 1 k n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (1+1)) hk hn).mpr hc
  have h0 : (positive 1 k n).coeff 0 ≠ 0 := by
    simp [positive, sectionPoly, Prescription.trunc, Prescription.coeff_segment, coefficients, hk]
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
    apply symmetric_of_trinomial_discr hm hir (by omega : 0 < n+1-k)
      (by omega : n+1-k < n+1)
      ((Nat.coprime_self_sub_right (by omega)).mpr hc.symm) hdiv
    · intro p hp hp2
      constructor
      · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
      · intro h
        have hd : p ∣ 2 := by exact_mod_cast (Int.dvd_neg.mp h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · rw [hq, reverse_positive_degree 1 hk hn]
      exact hv
  refine ⟨hi.separable, (Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse, reverse_positive_degree 1 hk hn] at h
  have hd : (positive 1 k n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

/-- The full symmetric conclusion in all coprime degrees when four
 divides the change index. -/
theorem positive_four_symmetric {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (h4 : 4 ∣ k) (hc : k.Coprime (n+1)) : Means.symmetric (positive 1 k n) :=
  positive_symmetric_of_discr hk hn hc (positive_four_discr hk hn h4 hc).2

/-- Full symmetric action forces the necessary coprimality in every
positive degree, including degrees below the frequency cutoff. -/
theorem positive_symmetric_coprime {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hs : Means.symmetric (positive 1 k n)) : k.Coprime (n+1) := by
  classical
  let q := positive 1 k n
  let : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) :=
    ⟨SplittingField.splits q⟩
  apply (positive_irreducible_iff (by decide : Nat.Prime (1+1)) hk hn).mp
  apply irreducible_of_gal_range_pretransitive (E := q.SplittingField) q hs.1
    (by rw [show q.natDegree = n from section_degree (by norm_num) hn]; omega)
  have ht : (Gal.galActionHom q q.SplittingField).range = ⊤ := hs.2
  rw [ht]
  constructor
  intro x y
  refine ⟨⟨Equiv.swap x y, by trivial⟩,?_⟩
  exact Equiv.swap_apply_left x y

/-- Exact symmetric-group classification when four divides k. -/
theorem positive_four_symmetric_iff {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (h4 : 4 ∣ k) : Means.symmetric (positive 1 k n) ↔ k.Coprime (n+1) :=
  ⟨positive_symmetric_coprime hk hn, positive_four_symmetric hk hn h4⟩

/-- The manuscript's three-frequency formula is unconditional for
every positive change index divisible by four. -/
theorem positive_four_frequency {k : ℕ} (hk : 0 < k) (h4 : 4 ∣ k) :
    Tendsto (triple (Means.S (positive 1 k)) (Means.A (positive 1 k))
      (Means.O (positive 1 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_ge_atTop k] with n hn hc
  exact positive_four_symmetric hk hn h4 hc

end TaylorGalois.Tail
