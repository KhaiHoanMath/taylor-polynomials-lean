import TaylorGalois.TailTwoGroup
import TaylorGalois.TailPrimeOrbitGeneral
import TaylorGalois.TailPrimeSquareIndex

/-!
# Multiplier-two indices divisible by nine

The odd-orbit block argument does not require a simple root modulo three.
Together with Swan's distinct-valuation branch, it proves the symmetric
classification for every positive even change index divisible by nine.
Only the indices with exact three-adic valuation one remain outside the
combined multiplier-two group theorem.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem positive_two_nine_symmetric {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h9k : 9 ∣ k) (hsize : 4*(k-1) < n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 2 k n) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, ha⟩ := hke; omega
  have hn : k ≤ n := by omega
  have hA : Odd (n+1) := Nat.coprime_two_left.mp (hc.of_dvd_left (even_iff_two_dvd.mp hke))
  have hm : Odd (n+1-k) := Nat.Odd.sub_even (by omega) hA hke
  have hc3 : ¬3 ∣ k-1 := by
    intro h
    obtain ⟨a, ha⟩ := h9k
    obtain ⟨b, hb⟩ := h
    omega
  let f := (integral 2 k n).reverse
  let q := ThreeTerm.overQ f
  have hq : q = (positive 2 k n).reverse := integral_reverse_map 2 k n
  have hi : Irreducible (positive 2 k n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (2+1)) hk hn).mpr hc
  have hir : Irreducible q :=
    positive_prime_reverse_irreducible (by decide : Nat.Prime (2+1)) hk hn hc
  have hdeg : q.natDegree = n := by rw [hq, reverse_positive_degree 2 hk hn]
  have hv : padicValRat 3 q.discr ≤ q.natDegree := by
    rw [hq, reverse_positive_degree 2 hk hn]
    exact (positive_prime_square_index_discr (by decide : Nat.Prime (2+1))
      hk hn hc h9k).2
  have ho : InertiaOrbitLength q 3 (n+1-k) := inertia_orbit_length_of_ramified_root
    (by decide) (positive_prime_ramified_root (by decide : Nat.Prime (2+1)) hk hn hc)
  have hs : Means.symmetric q := symmetric_of_prime_three_odd_orbit
    (integral_reverse_monic 2 hk hn) hir hv
    (positive_two_inertia_swaps_away_three hk hke hn hc hir.separable)
    ho (by rw [hdeg]; omega) hm hc3 (by rwa [hdeg])
  have hsym : Means.symmetric (positive 2 k n).reverse := hq ▸ hs
  refine ⟨hi.separable, (Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse, reverse_positive_degree 2 hk hn] at h
  have hd : (positive 2 k n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

theorem positive_two_nine_symmetric_iff {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h9k : 9 ∣ k) (hsize : 4*(k-1) < n) :
    Means.symmetric (positive 2 k n) ↔ k.Coprime (n+1) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, ha⟩ := hke; omega
  exact ⟨positive_prime_symmetric_coprime (by decide : Nat.Prime (2+1)) hk (by omega),
    positive_two_nine_symmetric hk hke h9k hsize⟩

theorem positive_two_nine_frequency {k : ℕ} (hk : 0 < k)
    (hke : Even k) (h9k : 9 ∣ k) :
    Tendsto (triple (Means.S (positive 2 k)) (Means.A (positive 2 k))
      (Means.O (positive 2 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_gt_atTop (4*(k-1))] with n hn
  exact positive_two_nine_symmetric hk hke h9k hn

/-- A common explicit cutoff for the two proved multiplier-two cases. -/
theorem positive_two_symmetric_iff_nonexceptional {k n : ℕ}
    (hk : 0 < k) (hke : Even k) (hv : (¬3 ∣ k) ∨ 9 ∣ k)
    (hsize : 5*(k-1) < n) :
    Means.symmetric (positive 2 k n) ↔ k.Coprime (n+1) := by
  rcases hv with h3 | h9
  · exact positive_two_symmetric_iff hk hke h3 hsize
  · exact positive_two_nine_symmetric_iff hk hke h9 (by omega)

theorem positive_two_frequency_nonexceptional {k : ℕ} (hk : 0 < k)
    (hke : Even k) (hv : (¬3 ∣ k) ∨ 9 ∣ k) :
    Tendsto (triple (Means.S (positive 2 k)) (Means.A (positive 2 k))
      (Means.O (positive 2 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  rcases hv with h3 | h9
  · exact positive_two_frequency hk hke h3
  · exact positive_two_nine_frequency hk hke h9

/-- Equivalently, the combined frequency statement excludes exactly
the fixed indices with three-adic valuation one. -/
theorem positive_two_frequency_valuation_ne_one {k : ℕ} (hk : 0 < k)
    (hke : Even k) (hv : padicValNat 3 k ≠ 1) :
    Tendsto (triple (Means.S (positive 2 k)) (Means.A (positive 2 k))
      (Means.O (positive 2 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply positive_two_frequency_nonexceptional hk hke
  by_cases h3 : 3 ∣ k
  · right
    have h1 : 1 ≤ padicValNat 3 k := one_le_padicValNat_of_dvd hk.ne' h3
    have h2 : 2 ≤ padicValNat 3 k := by omega
    exact (padicValNat_dvd_iff_le hk.ne').mpr h2
  · exact Or.inl h3

end TaylorGalois.Tail
