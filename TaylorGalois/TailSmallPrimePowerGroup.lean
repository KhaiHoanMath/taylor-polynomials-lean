import TaylorGalois.TailPrimePowerSuppliers
import TaylorGalois.TailPrimePowerReduction
import TaylorGalois.TailLargeGap

/-! # The arithmetic assembly for small prime-power final coefficients -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv Filter Frequency Topology
open scoped Classical

def smallMultiplierCutoff (k : ℕ) : ℕ := 8*k+(99999+200*k^2)*(k-1)

theorem smallMultiplierCutoff_bounds {k n : ℕ} (hk : 2≤k)
    (hn : smallMultiplierCutoff k<n) :
    8*k<n ∧ (99999+200*k^2)*(k-1)<n ∧ (k-2)*(k-1)<n+1-k := by
  unfold smallMultiplierCutoff at hn
  have h1 : 8*k<n := (Nat.le_add_right _ _).trans_lt hn
  have h2 : (99999+200*k^2)*(k-1)<n := (Nat.le_add_left _ _).trans_lt hn
  have hb : k-1≤99999+200*k^2 := by
    have hs : k-1≤k := Nat.sub_le _ _
    nlinarith
  have hp := (Nat.mul_le_mul_right (k-1) hb).trans_lt h2
  have he : (k-2)*(k-1)+(k-1)=(k-1)*(k-1) := by
    have : k-2+1=k-1 := by omega
    nlinarith
  exact ⟨h1,h2,by omega⟩

theorem positive_small_prime_power_symmetric_of_complex_bound {N p e k n : ℕ}
    (hp : p.Prime) (hp2 : p≠2) (hp21 : p≤21) (he : 0<e) (he2 : e≤2)
    (hM : N+1=p^e) (hM21 : p^e≤21)
    (hN : 0<N) (hNpow : ∃a : ℕ,N=2^a) (hNe : Even N)
    (hk : 0<k) (hke : Even k) (hsize : smallMultiplierCutoff k<n)
    (hc : k.Coprime (n+1))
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
  have hpM : p∣N+1 := hM ▸ dvd_pow_self p he.ne'
  have hcop : (n+1-k).Coprime (p^(padicValNat p k)) := by
    by_cases hpk : p∣k
    · exact (((Nat.coprime_sub_self_left (by omega : k≤n+1)).mpr hc.symm).of_dvd_right hpk).pow_right _
    · rw [padicValNat.eq_zero_of_not_dvd hpk,pow_zero]
      exact Nat.coprime_one_right _
  have hs : Means.symmetric q := symmetric_of_prime_power_complex_bound hp hp21 hM21 hir
    (positive_prime_power_root_field_scaled hp he hM hk hn hc hme hlong hgap hir)
    (positive_root_fields_totallyComplex hk hke hn hne hir)
    (positive_power_two_prime_power_inertia_swaps hp hM hNpow hNe hk hke hn hc hir.separable)
    (positive_prime_power_inertia_orbit hp he hM hk hn hme hir.separable)
    (positive_prime_divisor_invariant_fiber hp hp2 hpM hk hke hn hir.separable)
    (c := k-1) (by rw [hdeg];omega) hcop hmo (by simpa only [Nat.sub_sub] using hmlong)
    hbound (by rwa [hdeg])
  have hsym : Means.symmetric (positive N k n).reverse := hq ▸ hs
  refine ⟨hi.separable,(Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree N hk hn] at h
  have hd : (positive N k n).natDegree=n := section_degree (by positivity) hn
  simpa only [hd] using h

end TaylorGalois.Tail
