import TaylorGalois.TailThreeFourFieldDiscriminant
import TaylorGalois.TailThreeFourThreeReduction
import TaylorGalois.TailIrreducibleExamples

/-!
# Symmetry for the multiplier-three family from the corrected field discriminant

When three does not divide the numerator degree, every odd-prime inertia
acts by identities or transpositions. The corresponding orbit field is
supported only at two. The explicit integral family bounds its normalized
discriminant exponent strictly below one, forcing that field to be rational.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField MulAction Equiv
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
theorem positive_three_four_symmetric_of_three_not_dvd {n : ℕ}
    (hn : 4 ≤ n) (he : Even n) (hA : ¬ 3 ∣ n+1) :
    Means.symmetric (positive 3 4 n) := by
  let f := (integral 3 4 n).reverse
  let q := ThreeTerm.overQ f
  have hq : q = (positive 3 4 n).reverse := integral_reverse_map 3 4 n
  have hm : f.Monic := integral_reverse_monic 3 (by decide) hn
  have hqm : q.Monic := hm.map (algebraMap ℤ ℚ)
  have hi : Irreducible (positive 3 4 n) := positive_three_even hn he
  have h0 : (positive 3 4 n).coeff 0 ≠ 0 := by
    simp [positive,sectionPoly,Prescription.trunc,Prescription.coeff_segment,coefficients]
  have hir : Irreducible q := hq.symm ▸ Prescription.Specialization.irreducible_reverse hi h0
  have hc : Nat.Coprime 4 (n+1) := by
    simpa using (Nat.coprime_two_left.mpr he.add_one).pow_left 2
  have hs : InertiaSwapsAway q 2 :=
    positive_three_inertia_swaps_away_two (by decide) hn hc hA hir.separable
  have hsym : Means.symmetric q := by
    let L := q.SplittingField
    let : NumberField L := NumberField.of_module_finite ℚ L
    let : Normal ℚ L := SplittingField.instNormal q
    let : IsGalois ℚ L := ⟨⟩
    let : Fact ((q.map (algebraMap ℚ L)).Splits) := ⟨SplittingField.splits q⟩
    have hcard := card_rootSet_eq_natDegree (K := L) hir.separable (SplittingField.splits q)
    obtain ⟨β⟩ : Nonempty (q.rootSet L) := Fintype.card_pos_iff.mp (by
      exact hcard.symm ▸ hir.natDegree_pos)
    let S := inertiaAway L 2
    let H := Subgroup.normalClosure S
    let E := orbitField H (β : L)
    let K := ℚ⟮(β : L)⟯
    have hEK : E ≤ K := orbitField_le_root H β
    let : Algebra E K := (IntermediateField.inclusion hEK).toAlgebra
    have hpow : ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e := by
      apply orbitField_discr_two_power
      intro p hp hp2 J hJ hpJ σ hσ
      exact Subgroup.subset_normalClosure ⟨p,hp,hp2,J,hJ,hpJ,hσ⟩
    let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite ℚ (β : L))
    have hmin : minpoly ℚ pb.gen = q := by
      rw [show pb = IntermediateField.adjoin.powerBasis
        (IsIntegral.of_finite ℚ (β : L)) from rfl,
        IntermediateField.adjoin.powerBasis_gen,IntermediateField.minpoly_gen]
      have h := minpoly.eq_of_irreducible hir (mem_rootSet.mp β.property).2
      simpa only [hqm.leadingCoeff,inv_one,C_1,mul_one] using h.symm
    have hInt : IsIntegral ℤ pb.gen := by
      apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
      exact (ThreeTerm.integralRoot hm β).property
    have hKdeg : Module.finrank ℚ K = n := by
      rw [pb.finrank,←pb.natDegree_minpoly,hmin,hq,reverse_positive_degree 3 (by decide) hn]
    have hbound := positive_three_four_field_discr pb hInt (u := 1) (by decide)
      (by decide : 3+1=4*1) hn he (hmin.trans hq)
    have hE : Module.finrank ℚ E = 1 := by
      apply subfield_degree_one_of_field_discr_bound (K := K) E hpow
      rw [hKdeg]
      omega
    exact symmetric_label_of_orbitField_degree_one hir β S hs hE
  have hsym' : Means.symmetric (positive 3 4 n).reverse := hq ▸ hsym
  refine ⟨hi.separable,(Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym'.1).mp hsym'.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree 3 (by decide) hn] at h
  have hd : (positive 3 4 n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

end TaylorGalois.Tail
