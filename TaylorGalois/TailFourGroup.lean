import TaylorGalois.TailPrimeReductionGeneral
import TaylorGalois.TailPrimeFiveCriterion
import TaylorGalois.TailTwoGroup

/-!
# Full symmetric groups for multiplier four away from indices divisible by five

For every positive even `k` with `5 ∤ k`, the section of
`(1+4 X^k)/(1-X)` has full symmetric group in every coprime degree
`n > 63*(k-1)`.  This also gives the complete three-frequency formula.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem positive_multiplier_four_fixed_inertia_orbit {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h5k : ¬5 ∣ k) (hn : k ≤ n) (hc : k.Coprime (n+1)) :
    FixedInertiaOrbit (ThreeTerm.overQ (integral 4 k n).reverse) 5 (k-1) := by
  apply fixed_inertia_orbit_of_ramified_root (by decide : Nat.Prime 5)
    (positive_prime_ramified_root (by decide : Nat.Prime (4+1)) hk hn hc) ?_ ?_
  · rw [integral_reverse_map, reverse_positive_degree 4 hk hn]
    omega
  · let q := ThreeTerm.overQ (integral 4 k n).reverse
    let L := q.SplittingField
    let : NumberField L := NumberField.of_module_finite ℚ L
    let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
    change ∀ J : Ideal (𝓞 L), J.IsPrime → (5 : 𝓞 L) ∈ J →
      ∃ z : q.rootSet L, ∀ σ ∈ J.inertia Gal(L/ℚ), σ (z : L) = z
    intro J hJ h5J
    have hJ0 : J ≠ ⊥ := by
      intro he
      have hz : (5 : 𝓞 L) = 0 := Ideal.mem_bot.mp (he ▸ h5J)
      norm_num at hz
    let : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ
    exact positive_prime_inertia_fixed_root (by decide : Nat.Prime (4+1)) (by decide)
      hk hke h5k hn
      (positive_prime_reverse_irreducible (by decide : Nat.Prime (4+1)) hk hn hc).separable J h5J

/-- The explicit symmetric-group range for multiplier four. -/
theorem positive_multiplier_four_symmetric {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h5k : ¬5 ∣ k) (hsize : 63*(k-1) < n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 4 k n) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, ha⟩ := hke; omega
  have hn : k ≤ n := by omega
  have hgap : k < n+1-k := by omega
  let f := (integral 4 k n).reverse
  let q := ThreeTerm.overQ f
  have hq : q = (positive 4 k n).reverse := integral_reverse_map 4 k n
  have hi : Irreducible (positive 4 k n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (4+1)) hk hn).mpr hc
  have hir : Irreducible q :=
    positive_prime_reverse_irreducible (by decide : Nat.Prime (4+1)) hk hn hc
  have hdeg : q.natDegree = n := by rw [hq, reverse_positive_degree 4 hk hn]
  have hv : padicValRat 5 q.discr ≤ q.natDegree := by
    rw [hq, reverse_positive_degree 4 hk hn]
    exact (positive_prime_constant_discr (by decide : Nat.Prime (4+1)) hk hn hc h5k hgap).2
  have hs : Means.symmetric q := symmetric_of_prime_five_orbit
    (integral_reverse_monic 4 hk hn) hir hv
    (positive_power_two_inertia_swaps (by decide : Nat.Prime (4+1))
      ⟨2, by decide⟩ (by decide) hk hke hn hc hir.separable)
    (positive_multiplier_four_fixed_inertia_orbit hk hke h5k hn hc) (by rwa [hdeg])
  have hsym : Means.symmetric (positive 4 k n).reverse := hq ▸ hs
  refine ⟨hi.separable, (Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse, reverse_positive_degree 4 hk hn] at h
  have hd : (positive 4 k n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

theorem positive_multiplier_four_symmetric_iff {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h5k : ¬5 ∣ k) (hsize : 63*(k-1) < n) :
    Means.symmetric (positive 4 k n) ↔ k.Coprime (n+1) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, ha⟩ := hke; omega
  exact ⟨positive_prime_symmetric_coprime (by decide : Nat.Prime (4+1)) hk (by omega),
    positive_multiplier_four_symmetric hk hke h5k hsize⟩

/-- The three Galois frequencies for every positive even change index
not divisible by five in the multiplier-four family. -/
theorem positive_multiplier_four_frequency {k : ℕ} (hk : 0 < k)
    (hke : Even k) (h5k : ¬5 ∣ k) :
    Tendsto (triple (Means.S (positive 4 k)) (Means.A (positive 4 k))
      (Means.O (positive 4 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_gt_atTop (63*(k-1))] with n hn
  exact positive_multiplier_four_symmetric hk hke h5k hn

end TaylorGalois.Tail
