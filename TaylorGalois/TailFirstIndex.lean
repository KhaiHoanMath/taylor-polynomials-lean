import TaylorGalois.TailPositiveClassification
import TaylorGalois.TailQuadraticSymmetric
import TaylorGalois.TailTotalRamification
import TaylorGalois.TailDyadicObstructionRamifiedCriterion

/-!
# The positive family with change index one

The reversed section has an integral primitive generator of norm
of absolute value two. Its degree-th power is divisible by two,
so ideal norms prove total ramification and exclude the remaining
quadratic orbit field in degree at least three.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField Polynomial IntermediateField Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- A concrete highly ramified prime in the root field of the k=1 section. -/
theorem positive_first_ramified_root {n : ℕ} (hn : 3 ≤ n) :
    DyadicRamifiedRoot (ThreeTerm.overQ (integral 1 1 n).reverse) := by
  have hn1 : 1 ≤ n := by omega
  let f := (integral 1 1 n).reverse
  let q := ThreeTerm.overQ f
  let L := q.SplittingField
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hq : q = (positive 1 1 n).reverse := integral_reverse_map 1 1 n
  have hm : f.Monic := by
    apply monic_of_injective (algebraMap ℤ ℚ).injective_int
    change q.Monic
    rw [hq]
    exact reverse_positive_monic 1 (by decide) hn1
  have hi : Irreducible (positive 1 1 n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (1+1)) (by decide) hn1).mpr
      (Nat.coprime_one_left _)
  have h0 : (positive 1 1 n).coeff 0 ≠ 0 := by
    simp [positive,sectionPoly,Prescription.trunc,Prescription.coeff_segment,coefficients]
  have hir : Irreducible q := hq.symm ▸ Prescription.Specialization.irreducible_reverse hi h0
  have hd : q.natDegree = n := by rw [hq,reverse_positive_degree 1 (by decide) hn1]
  have hcard := card_rootSet_eq_natDegree (K := L) hir.separable (SplittingField.splits q)
  obtain ⟨β⟩ : Nonempty (q.rootSet L) := Fintype.card_pos_iff.mp (by rw [hcard,hd]; omega)
  let K := ℚ⟮(β : L)⟯
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ (β : L))
  have hmin : minpoly ℚ pb.gen = q := by
    rw [show pb = IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite ℚ (β : L)) from rfl,
      IntermediateField.adjoin.powerBasis_gen,IntermediateField.minpoly_gen]
    exact (minpoly.eq_of_irreducible_of_monic hir (mem_rootSet.mp β.property).2
      (hm.map (algebraMap ℤ ℚ))).symm
  have hInt : IsIntegral ℤ pb.gen := by
    apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    exact (ThreeTerm.integralRoot hm β).property
  have hKdeg : Module.finrank ℚ K = n := by
    rw [pb.finrank,← pb.natDegree_minpoly,hmin,hd]
  have hf : f = X^n + C (2 : ℤ)*(∑ i ∈ range n, (X : ℤ[X])^i) := by
    simpa [sum_range_succ,add_comm] using (positive_reverse_integral hn1)
  have hq0 : q.coeff 0 = 2 := by
    change (f.map (algebraMap ℤ ℚ)).coeff 0 = 2
    rw [coeff_map,hf]
    simp [finsetSum_coeff,coeff_X_pow,show 0 < n by omega,show (0 : ℕ) ≠ n by omega]
  have hN : |Algebra.norm ℚ pb.gen| = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,hmin,hq0,abs_mul,
      abs_pow,abs_neg,abs_one,one_pow,one_mul]
    norm_num
  let α : 𝓞 K := ⟨pb.gen,hInt⟩
  have hroot : aeval α f = 0 := by
    apply RingOfIntegers.coe_injective
    rw [← aeval_algebraMap_apply,map_zero]
    change aeval pb.gen f = 0
    rw [← aeval_map_algebraMap ℚ]
    change aeval pb.gen q = 0
    simpa only [hmin] using minpoly.aeval ℚ pb.gen
  have hpow : α ^ Module.finrank ℚ K ∈ Ideal.span {(2 : 𝓞 K)} := by
    rw [hKdeg,Ideal.mem_span_singleton]
    refine ⟨-aeval α (∑ i ∈ range n, (X : ℤ[X])^i),?_⟩
    rw [hf] at hroot
    simp only [map_add,map_pow,aeval_X,map_mul,map_ofNat] at hroot
    linear_combination hroot
  obtain ⟨P,hP,htwo,he⟩ := total_ramification_of_powerBasis pb hInt hN hpow
  refine ⟨β,P,hP,htwo,?_⟩
  rw [he,hKdeg]
  omega

/-- Every section of h₁ of degree at least three has the full symmetric group. -/
theorem positive_first_large_symmetric {n : ℕ} (hlarge : 3 ≤ n) :
    Means.symmetric (positive 1 1 n) := by
  have hn : 1 ≤ n := by omega
  have hk : Odd (1 : ℕ) := by decide
  have hc : (1 : ℕ).Coprime (n+1) := Nat.coprime_one_left _
  let f := (integral 1 1 n).reverse
  have hq : ThreeTerm.overQ f = (positive 1 1 n).reverse := integral_reverse_map 1 1 n
  have hm : f.Monic := by
    apply monic_of_injective (algebraMap ℤ ℚ).injective_int
    change (ThreeTerm.overQ f).Monic
    rw [hq]
    exact reverse_positive_monic 1 hk.pos hn
  have hi : Irreducible (positive 1 1 n) :=
    (positive_irreducible_iff (by decide : Nat.Prime (1+1)) hk.pos hn).mpr hc
  have h0 : (positive 1 1 n).coeff 0 ≠ 0 := by
    simp [positive, sectionPoly, Prescription.trunc, Prescription.coeff_segment,
      coefficients, hk.pos]
  have hir : Irreducible (ThreeTerm.overQ f) := hq.symm ▸
    Prescription.Specialization.irreducible_reverse hi h0
  have hdiv : f ∣ X^(n+1) + C (1 : ℤ) * X^(n+1-1) + C (-2 : ℤ) := by
    refine ⟨X-1,?_⟩
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    have h := reverse_positive_identity 1 hn
    change ThreeTerm.overQ _ = ThreeTerm.overQ _
    simp only [ThreeTerm.overQ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    change _ = ThreeTerm.overQ f * (X-1)
    rw [hq]
    norm_num [threeTerm] at h ⊢
    exact h.symm
  have hsym : Means.symmetric (positive 1 1 n).reverse := by
    rw [← hq]
    apply symmetric_of_trinomial_discr_le_of_ramified_root hm hir (by omega : 0 < n+1-1)
      (by omega : n+1-1 < n+1)
      ((Nat.coprime_self_sub_right (by omega)).mpr hc.symm) hdiv
    · intro p hp hp2
      constructor
      · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
      · intro h
        have hd : p ∣ 2 := by exact_mod_cast (Int.dvd_neg.mp h)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · rw [hq,reverse_positive_degree 1 hk.pos hn]
      exact (positive_odd_index_discr hk hn hc).2
    · exact positive_first_ramified_root hlarge
  refine ⟨hi.separable, (Transfer.symmetric_iff _ hi.separable).mpr ?_⟩
  have h := (Transfer.symmetric_iff _ hsym.1).mp hsym.2
  rw [Transfer.card_Gal_reverse,reverse_positive_degree 1 hk.pos hn] at h
  have hd : (positive 1 1 n).natDegree = n := section_degree (by norm_num) hn
  simpa only [hd] using h

/-- The first change index, including both small positive degrees. -/
theorem positive_first_symmetric {n : ℕ} (hn : 1 ≤ n) : Means.symmetric (positive 1 1 n) := by
  by_cases hlarge : 3 ≤ n
  · exact positive_first_large_symmetric hlarge
  have hs : n = 1 ∨ n = 2 := by omega
  rcases hs with rfl|rfl
  · exact positive_odd_symmetric (by decide) (by decide) (by decide) (by decide)
  · apply symmetric_of_irreducible_quadratic
    · exact (positive_irreducible_iff (by decide : Nat.Prime (1+1))
        (by decide) (by decide : 1 ≤ 2)).mpr (by decide)
    · exact section_degree (by norm_num) (by decide)

end TaylorGalois.Tail
