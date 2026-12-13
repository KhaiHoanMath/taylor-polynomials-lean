import TaylorGalois.TailSmallPrimePowerGroup
import TaylorGalois.TailTwoPrimeReduction
import TaylorGalois.TailBadThreeFieldDiscriminant

/-! # Arithmetic assembly with one coefficient-prime exception -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

theorem positive_small_two_prime_symmetric_of_complex_bound {N p e k n s : ℕ}
    (hp : p.Prime) (hp3 : p≠3) (hp21 : p≤21) (he : 0<e) (he2 : e≤2)
    (hM : N+1=p^e) (hM21 : p^e*3≤21)
    (hN : 0<N) (h3N : 3∣N) (h9N : ¬9∣N)
    (hNdiv : ∀r : ℕ,r.Prime → r≠2 → r≠3 → ¬r∣N)
    (hNe : Even N ∨ p=2)
    (hk : 0<k) (hke : Even k) (hsize : smallMultiplierCutoff k<n)
    (hc : k.Coprime (n+1))
    (hS : InertiaInvariantFiber (ThreeTerm.overQ (integral N k n).reverse) p s)
    (hcop : (n+1-k).Coprime s)
    (hbound : ComplexDiscriminantDegreeBound (k^2) (99999+200*k^2)) :
    Means.symmetric (positive N k n) := by
  have hk2 : 2≤k := by obtain ⟨a,ha⟩ := hke;omega
  obtain ⟨hn8,hnB,hmlong⟩ := smallMultiplierCutoff_bounds hk2 hsize
  have hn : k≤n := by omega
  have hA : Odd (n+1) := Nat.coprime_two_left.mp
    (hc.of_dvd_left (even_iff_two_dvd.mp hke))
  have hne : Even n := by rw [Nat.odd_iff] at hA;rw [Nat.even_iff];omega
  have hmo : Odd (n+1-k) := by
    rw [Nat.odd_iff] at hA ⊢
    rw [Nat.even_iff] at hke
    omega
  have hme : (n+1-k).Coprime e := by
    rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_two_right.mpr hmo
  have hlong : n<2*(n+1-k) := by omega
  have hgap : e*k<n+1-k := by nlinarith
  let f := (integral N k n).reverse
  let q := ThreeTerm.overQ f
  have hq : q=(positive N k n).reverse := integral_reverse_map N k n
  have hi : Irreducible (positive N k n) := (positive_large_gap_iff hN hk (by omega)).mpr hc
  have h0 : (positive N k n).coeff 0≠0 := by
    simp [positive,sectionPoly,Prescription.trunc,Prescription.coeff_segment,coefficients,hk]
  have hir : Irreducible q := hq.symm ▸ Prescription.Specialization.irreducible_reverse hi h0
  have hdeg : q.natDegree=n := by rw [hq,reverse_positive_degree N hk hn]
  have hs : Means.symmetric q := symmetric_of_two_prime_complex_bound hp Nat.prime_three hp3 hp21 hM21 hir
    (positive_prime_power_root_field_scaled hp he hM hk hn hc hme hlong hgap hir)
    (positive_bad_three_root_field_discr_bound h3N h9N hk hn hc.symm hA hir.separable)
    (positive_root_fields_totallyComplex hk hke hn hne hir)
    (positive_two_prime_power_inertia_swaps hp hM hNdiv hNe hk hke hn hc hir.separable)
    (positive_prime_power_inertia_orbit hp he hM hk hn hme hir.separable)
    hS
    (c := k-1) (by rw [hdeg];omega) hcop hmo (by simpa only [Nat.sub_sub] using hmlong)
    hbound (by rwa [hdeg])
  have hsym : Means.symmetric (positive N k n).reverse := hq ▸ hs
  refine ⟨hi.separable,(Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree N hk hn] at h
  have hd : (positive N k n).natDegree=n := section_degree (by positivity) hn
  simpa only [hd] using h

end TaylorGalois.Tail
