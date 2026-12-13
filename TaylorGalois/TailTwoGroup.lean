import TaylorGalois.TailPrimeReduction
import TaylorGalois.TailPrimeOrbitLift
import TaylorGalois.TailPrimeConstantDiscriminant

/-!
# Full symmetric groups for multiplier two away from indices divisible by three

For every positive even `k` with `3 ∤ k`, the section of
`(1+2 X^k)/(1-X)` has full symmetric group in every coprime degree
`n > 5*(k-1)`.  The complete three-frequency formula follows.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem positive_prime_reverse_irreducible {N k n : ℕ} (hp : (N+1).Prime)
    (hk : 0 < k) (hn : k ≤ n) (hc : k.Coprime (n+1)) :
    Irreducible (ThreeTerm.overQ (integral N k n).reverse) := by
  rw [integral_reverse_map]
  apply Prescription.Specialization.irreducible_reverse
    ((positive_irreducible_iff hp hk hn).mpr hc)
  simp [positive, sectionPoly, Prescription.trunc, Prescription.coeff_segment, coefficients, hk]

theorem positive_two_fixed_inertia_orbit {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : ¬3 ∣ k) (hn : k ≤ n) (hc : k.Coprime (n+1)) :
    FixedInertiaOrbit (ThreeTerm.overQ (integral 2 k n).reverse) 3 (k-1) := by
  apply fixed_inertia_orbit_of_ramified_root (by decide : Nat.Prime 3)
    (positive_prime_ramified_root (by decide : Nat.Prime (2+1)) hk hn hc) ?_ ?_
  · rw [integral_reverse_map, reverse_positive_degree 2 hk hn]
    omega
  · let q := ThreeTerm.overQ (integral 2 k n).reverse
    let L := q.SplittingField
    let : NumberField L := NumberField.of_module_finite ℚ L
    let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
    change ∀ J : Ideal (𝓞 L), J.IsPrime → (3 : 𝓞 L) ∈ J →
      ∃ z : q.rootSet L, ∀ σ ∈ J.inertia Gal(L/ℚ), σ (z : L) = z
    intro J hJ h3J
    have hJ0 : J ≠ ⊥ := by
      intro he
      have hz : (3 : 𝓞 L) = 0 := Ideal.mem_bot.mp (he ▸ h3J)
      norm_num at hz
    let : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ
    exact positive_two_inertia_fixed_root hk hke h3k hn
      (positive_prime_reverse_irreducible (by decide : Nat.Prime (2+1)) hk hn hc).separable J h3J

/-- The explicit symmetric-group range for multiplier two. -/
theorem positive_two_symmetric {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : ¬3 ∣ k) (hsize : 5*(k-1) < n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 2 k n) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, ha⟩ := hke; omega
  have hn : k ≤ n := by omega
  have hgap : k < n+1-k := by omega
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
    exact (positive_prime_constant_discr (by decide : Nat.Prime (2+1)) hk hn hc h3k hgap).2
  have hs : Means.symmetric q := symmetric_of_prime_three_orbit
    (integral_reverse_monic 2 hk hn) hir hv
    (positive_two_inertia_swaps_away_three hk hke hn hc hir.separable)
    (positive_two_fixed_inertia_orbit hk hke h3k hn hc) (by rwa [hdeg])
  have hsym : Means.symmetric (positive 2 k n).reverse := hq ▸ hs
  refine ⟨hi.separable, (Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse, reverse_positive_degree 2 hk hn] at h
  have hd : (positive 2 k n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

/-- A full symmetric group forces the usual coprimality condition. -/
theorem positive_prime_symmetric_coprime {N k n : ℕ} (hp : (N+1).Prime)
    (hk : 0 < k) (hn : k ≤ n) (hs : Means.symmetric (positive N k n)) :
    k.Coprime (n+1) := by
  let q := positive N k n
  let : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) := ⟨SplittingField.splits q⟩
  apply (positive_irreducible_iff hp hk hn).mp
  apply irreducible_of_gal_range_pretransitive (E := q.SplittingField) q hs.1
    (by rw [show q.natDegree = n from section_degree (by positivity) hn]; omega)
  have ht : (Gal.galActionHom q q.SplittingField).range = ⊤ := hs.2
  rw [ht]
  constructor
  intro x y
  exact ⟨⟨Equiv.swap x y, by trivial⟩, Equiv.swap_apply_left x y⟩

theorem positive_two_symmetric_iff {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : ¬3 ∣ k) (hsize : 5*(k-1) < n) :
    Means.symmetric (positive 2 k n) ↔ k.Coprime (n+1) := by
  have hk2 : 2 ≤ k := by obtain ⟨a, ha⟩ := hke; omega
  exact ⟨positive_prime_symmetric_coprime (by decide : Nat.Prime (2+1)) hk (by omega),
    positive_two_symmetric hk hke h3k hsize⟩

/-- The three Galois frequencies for every positive even change index
not divisible by three in the multiplier-two family. -/
theorem positive_two_frequency {k : ℕ} (hk : 0 < k) (hke : Even k) (h3k : ¬3 ∣ k) :
    Tendsto (triple (Means.S (positive 2 k)) (Means.A (positive 2 k))
      (Means.O (positive 2 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_gt_atTop (5*(k-1))] with n hn
  exact positive_two_symmetric hk hke h3k hn

end TaylorGalois.Tail
