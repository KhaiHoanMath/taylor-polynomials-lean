import TaylorGalois.TailThreeFourLocalSymmetric
import TaylorGalois.TailIrreducibleExamples
import TaylorGalois.TailPrimeReduction

/-!
# Full symmetric groups for the multiplier-eleven index-four sections

The long orbit, fixed root and transposition are obtained from actual
dyadic valuations. The family has no additional local Galois hypothesis.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open Polynomial

theorem positive_index_four_local_symmetric {N u n : ℕ}
    (hu : Odd u) (hu0 : 0 < u) (hN : N+1=4*u)
    (hn : 8 ≤ n) (he : Even n) (h3 : ¬3 ∣ n)
    (hi : Irreducible (positive N 4 n)) : Means.symmetric (positive N 4 n) := by
  let f := (integral N 4 n).reverse
  let q := ThreeTerm.overQ f
  have hq : q = (positive N 4 n).reverse := integral_reverse_map N 4 n
  have hmon : f.Monic := integral_reverse_monic N (by decide) (by omega)
  have h0 : (positive N 4 n).coeff 0 ≠ 0 := by
    simp [positive,sectionPoly,Prescription.trunc,Prescription.coeff_segment,coefficients]
  have hir : Irreducible q := hq.symm ▸ Prescription.Specialization.irreducible_reverse hi h0
  have hm : Odd (n-3) := by
    obtain ⟨t,ht⟩ := he
    exact ⟨t-2,by omega⟩
  have hN'' : (N : ℤ)+1 = 4*(u : ℤ) := by exact_mod_cast hN
  have hN' : (N : ℤ) = 4*(u : ℤ)-1 := by omega
  have hf : f*(X-1) = X^((n-3)+4)+C (4*(u : ℤ)-1)*X^(n-3)-C (4*(u : ℤ)) := by
    simpa only [show n-3+4=n+1 by omega, show n+1-4=n-3 by omega, hN', sub_add_cancel]
      using integral_reverse_trinomial N (k := 4) (n := n) (by omega)
  have hsym : Means.symmetric q := ThreeFour.symmetric_of_odd_parameter
    (by exact_mod_cast hu) (by exact_mod_cast hu0) hm (by omega) hmon hir hf (by
      change ¬3 ∣ q.natDegree
      rw [hq,reverse_positive_degree N (by decide) (by omega)]
      exact h3)
  have hsym' : Means.symmetric (positive N 4 n).reverse := hq ▸ hsym
  refine ⟨hi.separable,(Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym'.1).mp hsym'.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree N (by decide) (by omega)] at h
  have hd : (positive N 4 n).natDegree = n := section_degree (by positivity) (by omega)
  simpa only [hd] using h

/-- The multiplier-eleven conclusion of Proposition `katz-three-four`. -/
theorem positive_eleven_four_symmetric {n : ℕ}
    (hn : 8 ≤ n) (he : Even n) (h3 : ¬3 ∣ n) :
    Means.symmetric (positive 11 4 n) :=
  positive_index_four_local_symmetric (u := 3) (by decide) (by decide) (by decide)
    hn he h3 (positive_eleven_even (by omega) he)

theorem positive_three_four_symmetric_of_degree_not_dvd {n : ℕ}
    (hn : 8 ≤ n) (he : Even n) (h3 : ¬3 ∣ n) :
    Means.symmetric (positive 3 4 n) :=
  positive_index_four_local_symmetric (u := 1) (by decide) (by decide) (by decide)
    hn he h3 (positive_three_even (by omega) he)

end TaylorGalois.Tail
