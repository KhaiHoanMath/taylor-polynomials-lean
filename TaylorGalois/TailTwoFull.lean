import TaylorGalois.TailThreeDifferentSurplus
import TaylorGalois.TailInertiaFibers
import TaylorGalois.TailPrimeThreeSurplusCriterion
import TaylorGalois.TailTwoNineGroup

/-!
# The complete multiplier-two frequency theorem for even indices

The remaining indices divisible by three but not nine are handled by
the actual field discriminant, a long tame inertia orbit, and the
three-element reduction fiber at minus one. This closes every positive
even index, with an explicit sufficient starting degree.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem positive_two_root_field_surplus {k n : ℕ} (hk : 0 < k)
    (hn : k ≤ n) (hc : k.Coprime (n+1)) (h3 : 3 ∣ k) :
    RootFieldDiscrBound (ThreeTerm.overQ (integral 2 k n).reverse) 3 (k^2) := by
  let f := (integral 2 k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hm : f.Monic := integral_reverse_monic 2 hk hn
  have hir : Irreducible q :=
    positive_prime_reverse_irreducible (by decide : Nat.Prime (2+1)) hk hn hc
  have hq : q = (positive 2 k n).reverse := integral_reverse_map 2 k n
  intro β
  let K := ℚ⟮(β : L)⟯
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis
    (IsIntegral.of_finite ℚ (β : L))
  have hmin : minpoly ℚ pb.gen = q := by
    rw [show pb = IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite ℚ (β : L)) from rfl,
      IntermediateField.adjoin.powerBasis_gen,IntermediateField.minpoly_gen]
    exact (minpoly.eq_of_irreducible_of_monic hir (mem_rootSet.mp β.property).2
      (hm.map (algebraMap ℤ ℚ))).symm
  have hi : IsIntegral ℤ pb.gen := by
    apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    exact (ThreeTerm.integralRoot hm β).property
  exact positive_two_field_discr_three_surplus K pb hi hk hn hc h3 (hmin.trans hq)

theorem positive_two_invariant_triple {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : 3 ∣ k) (h9k : ¬9 ∣ k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) :
    InertiaInvariantFiber (ThreeTerm.overQ (integral 2 k n).reverse) 3 3 := by
  let q := ThreeTerm.overQ (integral 2 k n).reverse
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  intro J hJ hpJ
  have hJ0 : J ≠ ⊥ := by
    intro h
    have hz : (3 : 𝓞 L) = 0 := Ideal.mem_bot.mp (h ▸ hpJ)
    norm_num at hz
  let : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ
  exact positive_two_inertia_triple_fiber hk hke h3k h9k hn
    (positive_prime_reverse_irreducible (by decide : Nat.Prime (2+1)) hk hn hc).separable
    J hpJ

theorem positive_two_symmetric_of_three_order_one {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h3k : 3 ∣ k) (h9k : ¬9 ∣ k)
    (hsize : (63+3*k^2)*(k-1) < n) (hc : k.Coprime (n+1)) :
    Means.symmetric (positive 2 k n) := by
  have hk2 : 2 ≤ k := by obtain ⟨a,ha⟩ := hke; omega
  have hsize5 : 5*(k-1) < n :=
    (Nat.mul_le_mul_right (k-1) (by omega : 5 ≤ 63+3*k^2)).trans_lt hsize
  have hn : k ≤ n := by omega
  let f := (integral 2 k n).reverse
  let q := ThreeTerm.overQ f
  have hq : q = (positive 2 k n).reverse := integral_reverse_map 2 k n
  have hi : Irreducible (positive 2 k n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (2+1)) hk hn).mpr hc
  have hir : Irreducible q :=
    positive_prime_reverse_irreducible (by decide : Nat.Prime (2+1)) hk hn hc
  have hdeg : q.natDegree = n := by rw [hq,reverse_positive_degree 2 hk hn]
  have hcop : (n+1-k).Coprime 3 :=
    ((Nat.coprime_sub_self_left (by omega : k ≤ n+1)).mpr hc.symm).of_dvd_right h3k
  have ho : InertiaOrbitLength q 3 (n+1-k) := inertia_orbit_length_of_ramified_root
    Nat.prime_three (positive_prime_ramified_root (by decide : Nat.Prime (2+1)) hk hn hc)
  have hs : Means.symmetric q := symmetric_of_prime_three_surplus
    (c := k-1) hir (positive_two_root_field_surplus hk hn hc h3k)
    (positive_two_inertia_swaps_away_three hk hke hn hc hir.separable) ho
    (positive_two_invariant_triple hk hke h3k h9k hn hc)
    (by rw [hdeg]; omega) hcop (by rwa [hdeg])
  have hsym : Means.symmetric (positive 2 k n).reverse := hq ▸ hs
  refine ⟨hi.separable,(Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree 2 hk hn] at h
  have hd : (positive 2 k n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

theorem positive_two_symmetric_even {k n : ℕ} (hk : 0 < k) (hke : Even k)
    (hsize : (63+3*k^2)*(k-1) < n) (hc : k.Coprime (n+1)) :
    Means.symmetric (positive 2 k n) := by
  have hsize5 : 5*(k-1) < n :=
    (Nat.mul_le_mul_right (k-1) (by omega : 5 ≤ 63+3*k^2)).trans_lt hsize
  by_cases h3 : 3 ∣ k
  · by_cases h9 : 9 ∣ k
    · exact positive_two_nine_symmetric hk hke h9 (by omega) hc
    · exact positive_two_symmetric_of_three_order_one hk hke h3 h9 hsize hc
  · exact positive_two_symmetric hk hke h3 hsize5 hc

theorem positive_two_symmetric_iff_even {k n : ℕ} (hk : 0 < k) (hke : Even k)
    (hsize : (63+3*k^2)*(k-1) < n) :
    Means.symmetric (positive 2 k n) ↔ k.Coprime (n+1) := by
  have hk2 : 2 ≤ k := by obtain ⟨a,ha⟩ := hke; omega
  have hsize5 : 5*(k-1) < n :=
    (Nat.mul_le_mul_right (k-1) (by omega : 5 ≤ 63+3*k^2)).trans_lt hsize
  exact ⟨positive_prime_symmetric_coprime (by decide : Nat.Prime (2+1)) hk (by omega),
    positive_two_symmetric_even hk hke hsize⟩

theorem positive_two_frequency_even {k : ℕ} (hk : 0 < k) (hke : Even k) :
    Tendsto (triple (Means.S (positive 2 k)) (Means.A (positive 2 k))
      (Means.O (positive 2 k))) atTop
      (𝓝 ((k.totient : ℝ)/k,0,1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_gt_atTop ((63+3*k^2)*(k-1))] with n hn
  exact positive_two_symmetric_even hk hke hn

end TaylorGalois.Tail
