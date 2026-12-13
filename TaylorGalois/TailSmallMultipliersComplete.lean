import TaylorGalois.TailSmallTwoPrimeGroup
import TaylorGalois.TailDyadicFiber
import TaylorGalois.TailOdlyzko

/-!
# Complete small-multiplier symmetric groups and frequencies

For each multiplier in `{2,3,4,6,8,16}` and each positive even change
index, the full symmetric group occurs in exactly the coprime degrees
beyond an explicit sufficient cutoff. All arithmetic, signature, and
discriminant hypotheses are discharged here.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem complex_discriminant_degree_bound (C : ℕ) :
    ComplexDiscriminantDegreeBound C (99999+200*C) := by
  intro K _ _ _ hD
  apply totallyComplex_degree_bound_of_discr_le K
  exact_mod_cast hD

theorem positive_any_symmetric_coprime {N k n : ℕ} (hk : 0<k) (hn : k≤n)
    (hs : Means.symmetric (positive N k n)) : k.Coprime (n+1) := by
  let q := positive N k n
  let : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) := ⟨SplittingField.splits q⟩
  have hi : Irreducible q := by
    apply irreducible_of_gal_range_pretransitive (E := q.SplittingField) q hs.1
      (by rw [show q.natDegree=n from section_degree (by positivity) hn];omega)
    have ht : (Gal.galActionHom q q.SplittingField).range=⊤ := hs.2
    rw [ht]
    constructor
    intro x y
    exact ⟨⟨Equiv.swap x y,by trivial⟩,Equiv.swap_apply_left x y⟩
  by_contra hc
  exact positive_reducible N hk hn hc hi

private theorem small_multiplier_reverse_irreducible {N k n : ℕ}
    (hN : 0<N) (hk : 0<k) (hgap : 8*k<n+1) (hc : k.Coprime (n+1)) :
    Irreducible (ThreeTerm.overQ (integral N k n).reverse) := by
  rw [integral_reverse_map]
  apply Prescription.Specialization.irreducible_reverse ((positive_large_gap_iff hN hk hgap).mpr hc)
  simp [positive,sectionPoly,Prescription.trunc,Prescription.coeff_segment,coefficients,hk]

theorem positive_small_multiplier_symmetric_even {N k n : ℕ}
    (hN : N∈({2,3,4,6,8,16} : Finset ℕ))
    (hk : 0<k) (hke : Even k) (hsize : smallMultiplierCutoff k<n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive N k n) := by
  have hk2 : 2≤k := by obtain ⟨a,ha⟩ := hke;omega
  have hn8 := (smallMultiplierCutoff_bounds hk2 hsize).1
  have hn : k≤n := by omega
  have hA : Odd (n+1) := Nat.coprime_two_left.mp
    (hc.of_dvd_left (even_iff_two_dvd.mp hke))
  have hmo : Odd (n+1-k) := by
    rw [Nat.odd_iff] at hA ⊢
    rw [Nat.even_iff] at hke
    omega
  have hbound := complex_discriminant_degree_bound (k^2)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hN
  rcases hN with rfl|rfl|rfl|rfl|rfl|rfl
  · exact positive_small_prime_power_symmetric_of_complex_bound
      (p := 3) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨1,by decide⟩ (by decide) hk hke hsize hc hbound
  · have hir := small_multiplier_reverse_irreducible (N := 3) (n := n) (by decide) hk (by omega) hc
    obtain ⟨t,hS⟩ := positive_three_dyadic_invariant_fiber hk hke hn hir.separable
    exact positive_small_two_prime_symmetric_of_complex_bound
      (p := 2) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        intro r hr _ hr3 hd
        exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hd))
      (Or.inr rfl) hk hke hsize hc hS (Nat.coprime_two_right.mpr hmo |>.pow_right t) hbound
  · exact positive_small_prime_power_symmetric_of_complex_bound
      (p := 5) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨2,by decide⟩ (by decide) hk hke hsize hc hbound
  · have hir := small_multiplier_reverse_irreducible (N := 6) (n := n) (by decide) hk (by omega) hc
    have hp : Nat.Prime 7 := by decide
    have hcop : (n+1-k).Coprime (7^(padicValNat 7 k)) := by
      by_cases h7 : 7∣k
      · exact (((Nat.coprime_sub_self_left (by omega : k≤n+1)).mpr hc.symm).of_dvd_right h7).pow_right _
      · rw [padicValNat.eq_zero_of_not_dvd h7,pow_zero]
        exact Nat.coprime_one_right _
    have hS := positive_prime_divisor_invariant_fiber (N := 6) hp (by decide)
      (by decide) hk hke hn hir.separable
    exact positive_small_two_prime_symmetric_of_complex_bound
      (p := 7) (e := 1) hp (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        intro r hr hr2 hr3 hd
        rcases hr.dvd_mul.mp (show r∣2*3 from hd) with h2|h3
        · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
        · exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3))
      (Or.inl (by decide)) hk hke hsize hc hS hcop hbound
  · exact positive_small_prime_power_symmetric_of_complex_bound
      (p := 3) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨3,by decide⟩ (by decide) hk hke hsize hc hbound
  · exact positive_small_prime_power_symmetric_of_complex_bound
      (p := 17) (e := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨4,by decide⟩ (by decide) hk hke hsize hc hbound

theorem positive_small_multiplier_symmetric_iff_even {N k n : ℕ}
    (hN : N∈({2,3,4,6,8,16} : Finset ℕ))
    (hk : 0<k) (hke : Even k) (hsize : smallMultiplierCutoff k<n) :
    Means.symmetric (positive N k n) ↔ k.Coprime (n+1) := by
  have hk2 : 2≤k := by obtain ⟨a,ha⟩ := hke;omega
  have hn8 := (smallMultiplierCutoff_bounds hk2 hsize).1
  exact ⟨positive_any_symmetric_coprime hk (by omega),
    positive_small_multiplier_symmetric_even hN hk hke hsize⟩

theorem positive_small_multiplier_frequency_even {N k : ℕ}
    (hN : N∈({2,3,4,6,8,16} : Finset ℕ)) (hk : 0<k) (hke : Even k) :
    Tendsto (triple (Means.S (positive N k)) (Means.A (positive N k))
      (Means.O (positive N k))) atTop
      (𝓝 ((k.totient : ℝ)/k,0,1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_gt_atTop (smallMultiplierCutoff k)] with n hn
  exact positive_small_multiplier_symmetric_even hN hk hke hn

end TaylorGalois.Tail
