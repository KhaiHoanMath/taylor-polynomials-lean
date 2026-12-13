import TaylorGalois.TailFiveDifferentSurplus
import TaylorGalois.TailPrimeFiveSurplusCriterion
import TaylorGalois.TailFourSquareIndex

/-!
# The complete multiplier-four frequency theorem for even indices

An actual field-discriminant estimate controls indices divisible by
five. The prime-power reduction fiber makes the normal-block argument
uniform in their five-adic valuation.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem positive_multiplier_four_root_field_surplus {k n : ℕ} (hk : 0 < k)
    (hn : k ≤ n) (hc : k.Coprime (n+1)) (h5 : 5 ∣ k) :
    RootFieldDiscrBound (ThreeTerm.overQ (integral 4 k n).reverse) 5 (k^2) := by
  let f := (integral 4 k n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hm : f.Monic := integral_reverse_monic 4 hk hn
  have hir : Irreducible q :=
    positive_prime_reverse_irreducible (by decide : Nat.Prime (4+1)) hk hn hc
  have hq : q = (positive 4 k n).reverse := integral_reverse_map 4 k n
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
  exact positive_four_field_discr_five_surplus K pb hi hk hn hc h5 (hmin.trans hq)

theorem positive_multiplier_four_symmetric_of_five_dvd {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h5 : 5 ∣ k) (hsize : (127+200*k^2)*(k-1) < n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 4 k n) := by
  have hk2 : 2 ≤ k := by obtain ⟨a,ha⟩ := hke; omega
  have hsize63 : 63*(k-1) < n :=
    (Nat.mul_le_mul_right (k-1) (by omega : 63 ≤ 127+200*k^2)).trans_lt hsize
  have hn : k ≤ n := by omega
  let f := (integral 4 k n).reverse
  let q := ThreeTerm.overQ f
  have hq : q = (positive 4 k n).reverse := integral_reverse_map 4 k n
  have hi : Irreducible (positive 4 k n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (4+1)) hk hn).mpr hc
  have hir : Irreducible q :=
    positive_prime_reverse_irreducible (by decide : Nat.Prime (4+1)) hk hn hc
  have hdeg : q.natDegree = n := by rw [hq,reverse_positive_degree 4 hk hn]
  have hcop : (n+1-k).Coprime (5^(padicValNat 5 k)) :=
    (((Nat.coprime_sub_self_left (by omega : k ≤ n+1)).mpr hc.symm).of_dvd_right h5).pow_right _
  have ho : InertiaOrbitLength q 5 (n+1-k) := inertia_orbit_length_of_ramified_root
    (by decide : Nat.Prime 5)
    (positive_prime_ramified_root (by decide : Nat.Prime (4+1)) hk hn hc)
  have hs : Means.symmetric q := symmetric_of_prime_five_surplus
    (c := k-1) hir (positive_multiplier_four_root_field_surplus hk hn hc h5)
    (positive_power_two_inertia_swaps (by decide : Nat.Prime (4+1))
      ⟨2,by decide⟩ (by decide) hk hke hn hc hir.separable) ho
    (positive_multiplier_four_invariant_fiber hk hke hn hc)
    (by rw [hdeg]; omega) hcop (by rwa [hdeg])
  have hsym : Means.symmetric (positive 4 k n).reverse := hq ▸ hs
  refine ⟨hi.separable,(Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree 4 hk hn] at h
  have hd : (positive 4 k n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

theorem positive_multiplier_four_symmetric_even {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (hsize : (127+200*k^2)*(k-1) < n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 4 k n) := by
  by_cases h5 : 5 ∣ k
  · exact positive_multiplier_four_symmetric_of_five_dvd hk hke h5 hsize hc
  · have hsize63 : 63*(k-1) < n :=
      (Nat.mul_le_mul_right (k-1) (by omega : 63 ≤ 127+200*k^2)).trans_lt hsize
    exact positive_multiplier_four_symmetric hk hke h5 hsize63 hc

theorem positive_multiplier_four_symmetric_iff_even {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (hsize : (127+200*k^2)*(k-1) < n) :
    Means.symmetric (positive 4 k n) ↔ k.Coprime (n+1) := by
  have hk2 : 2 ≤ k := by obtain ⟨a,ha⟩ := hke; omega
  have hsize63 : 63*(k-1) < n :=
    (Nat.mul_le_mul_right (k-1) (by omega : 63 ≤ 127+200*k^2)).trans_lt hsize
  exact ⟨positive_prime_symmetric_coprime (by decide : Nat.Prime (4+1)) hk (by omega),
    positive_multiplier_four_symmetric_even hk hke hsize⟩

theorem positive_multiplier_four_frequency_even {k : ℕ} (hk : 0 < k) (hke : Even k) :
    Tendsto (triple (Means.S (positive 4 k)) (Means.A (positive 4 k))
      (Means.O (positive 4 k))) atTop
      (𝓝 ((k.totient : ℝ)/k,0,1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_gt_atTop ((127+200*k^2)*(k-1))] with n hn
  exact positive_multiplier_four_symmetric_even hk hke hn

end TaylorGalois.Tail
