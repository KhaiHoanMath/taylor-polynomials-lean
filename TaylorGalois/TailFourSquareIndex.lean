import TaylorGalois.TailPrimeFiveFiberCriterion
import TaylorGalois.TailPrimeMultiplicity
import TaylorGalois.TailPrimeSquareIndex
import TaylorGalois.TailFourGroup

/-!
# Multiplier-four indices divisible by twenty-five

The square-index discriminant estimate and the prime-power reduction
fiber prove the full symmetric group with the same cutoff as the
prime-to-five case. Only indices of exact five-adic order one remain
outside the combined theorem.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem positive_multiplier_four_invariant_fiber {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (hn : k ≤ n) (hc : k.Coprime (n+1)) :
    InertiaInvariantFiber (ThreeTerm.overQ (integral 4 k n).reverse) 5
      (5^(padicValNat 5 k)) := by
  let q := ThreeTerm.overQ (integral 4 k n).reverse
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
  intro J hJ hpJ
  have hJ0 : J ≠ ⊥ := by
    intro h
    have hz : (5 : 𝓞 L) = 0 := Ideal.mem_bot.mp (h ▸ hpJ)
    norm_num at hz
  let : J.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ0 hJ
  exact positive_prime_divisor_inertia_fiber (by decide : Nat.Prime 5) (by decide)
    (by decide : 5 ∣ 4+1) hk hke hn
    (positive_prime_reverse_irreducible (by decide : Nat.Prime (4+1)) hk hn hc).separable J hpJ

theorem positive_multiplier_four_symmetric_square_index {k n : ℕ} (hk : 0 < k)
    (hke : Even k) (h25 : 25 ∣ k) (hsize : 63*(k-1) < n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 4 k n) := by
  have hk2 : 2 ≤ k := by obtain ⟨a,ha⟩ := hke; omega
  have hn : k ≤ n := by omega
  let f := (integral 4 k n).reverse
  let q := ThreeTerm.overQ f
  have hq : q = (positive 4 k n).reverse := integral_reverse_map 4 k n
  have hi : Irreducible (positive 4 k n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (4+1)) hk hn).mpr hc
  have hir : Irreducible q :=
    positive_prime_reverse_irreducible (by decide : Nat.Prime (4+1)) hk hn hc
  have hdeg : q.natDegree = n := by rw [hq,reverse_positive_degree 4 hk hn]
  have hv : padicValRat 5 q.discr ≤ q.natDegree := by
    rw [hq,reverse_positive_degree 4 hk hn]
    exact (positive_prime_square_index_discr (by decide : Nat.Prime (4+1))
      hk hn hc h25).2
  have hcop : (n+1-k).Coprime (5^(padicValNat 5 k)) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.coprime_sub_self_left (by omega : k ≤ n+1)).mpr hc.symm).of_dvd_right
      (dvd_trans (by decide : 5 ∣ 25) h25)
  have ho : InertiaOrbitLength q 5 (n+1-k) := inertia_orbit_length_of_ramified_root
    (by decide : Nat.Prime 5)
    (positive_prime_ramified_root (by decide : Nat.Prime (4+1)) hk hn hc)
  have hs : Means.symmetric q := symmetric_of_prime_five_fiber
    (c := k-1) (integral_reverse_monic 4 hk hn) hir hv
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

theorem positive_multiplier_four_symmetric_iff_nonexceptional {k n : ℕ}
    (hk : 0 < k) (hke : Even k) (hv : (¬5 ∣ k) ∨ 25 ∣ k)
    (hsize : 63*(k-1) < n) :
    Means.symmetric (positive 4 k n) ↔ k.Coprime (n+1) := by
  have hk2 : 2 ≤ k := by obtain ⟨a,ha⟩ := hke; omega
  refine ⟨positive_prime_symmetric_coprime (by decide : Nat.Prime (4+1)) hk (by omega),?_⟩
  intro hc
  rcases hv with h5 | h25
  · exact positive_multiplier_four_symmetric hk hke h5 hsize hc
  · exact positive_multiplier_four_symmetric_square_index hk hke h25 hsize hc

theorem positive_multiplier_four_frequency_nonexceptional {k : ℕ}
    (hk : 0 < k) (hke : Even k) (hv : (¬5 ∣ k) ∨ 25 ∣ k) :
    Tendsto (triple (Means.S (positive 4 k)) (Means.A (positive 4 k))
      (Means.O (positive 4 k))) atTop
      (𝓝 ((k.totient : ℝ)/k,0,1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_gt_atTop (63*(k-1))] with n hn hc
  exact (positive_multiplier_four_symmetric_iff_nonexceptional hk hke hv hn).mpr hc

end TaylorGalois.Tail
