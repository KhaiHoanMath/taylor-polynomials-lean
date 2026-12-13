import TaylorGalois.RandomPrimeAtoms
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Logarithmic reciprocal-prime sums

The elementary prime-polynomial count bounds each degree-d contribution
by 1/d. Grouping by degree therefore gives the harmonic and logarithmic
bounds needed for the efficient Brun truncation in BSK, Section 8.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

theorem primePolynomialsUpTo_degree_fiber {m d : ℕ} (hd : d ≤ m) :
    (primePolynomialsUpTo K m).filter (fun F => F.natDegree = d) =
      (primePolynomials K d).image Subtype.val := by
  ext F
  constructor
  · intro h
    obtain ⟨hF,hdeg⟩ := mem_filter.mp h
    obtain ⟨hm,_,hi⟩ := (mem_primePolynomialsUpTo K m F).mp hF
    exact mem_image.mpr ⟨⟨F,hm,hdeg⟩,(mem_primePolynomials K _).mpr hi,rfl⟩
  · intro h
    obtain ⟨P,hP,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_primePolynomialsUpTo K m P.val).mpr
      ⟨P.property.1,P.property.2.le.trans hd,(mem_primePolynomials K P).mp hP⟩,P.property.2⟩

theorem sum_primePolynomialsUpTo_reciprocal_le_harmonic (m : ℕ) :
    (∑ F ∈ primePolynomialsUpTo K m, (Fintype.card K : ℝ)⁻¹^F.natDegree) ≤ harmonic m := by
  have hmap : ∀ F ∈ primePolynomialsUpTo K m, F.natDegree ∈ Icc 1 m := by
    intro F hF
    obtain ⟨_,hd,hi⟩ := (mem_primePolynomialsUpTo K m F).mp hF
    exact mem_Icc.mpr ⟨hi.natDegree_pos,hd⟩
  calc
    _ = ∑ d ∈ Icc 1 m, ∑ F ∈ primePolynomialsUpTo K m with F.natDegree = d,
        (Fintype.card K : ℝ)⁻¹^F.natDegree := (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ d ∈ Icc 1 m, 1/(d : ℝ) := by
      apply sum_le_sum
      intro d hd
      rw [primePolynomialsUpTo_degree_fiber K (mem_Icc.mp hd).2,
        sum_image (fun P _ Q _ h => Subtype.ext h)]
      calc
        _ = ∑ _P ∈ primePolynomials K d, (Fintype.card K : ℝ)⁻¹^d :=
          sum_congr rfl (fun P _ => by rw [P.property.2])
        _ ≤ _ := sum_primePolynomial_reciprocal_le K (mem_Icc.mp hd).1
    _ = _ := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem sum_unitPrime_reciprocal_le_log (m : ℕ) :
    (∑ F ∈ unitPrimePolynomialsUpTo K m, (Fintype.card K : ℝ)⁻¹^F.natDegree) ≤
      1+Real.log m := by
  calc
    _ ≤ ∑ F ∈ primePolynomialsUpTo K m, (Fintype.card K : ℝ)⁻¹^F.natDegree := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset _ _
      · intro F _ _
        positivity
    _ ≤ harmonic m := sum_primePolynomialsUpTo_reciprocal_le_harmonic K m
    _ ≤ _ := harmonic_le_one_add_log m

variable {I : Type*} [Fintype I] (q : I → ℕ) [∀ i, Fact (q i).Prime]

theorem sum_primeAtom_reciprocal_le_log (ℓ : ℕ) :
    (∑ a : PrimeAtom q ℓ, (degreeNorm q (fun i => (primeAtom q ℓ a i).natDegree))⁻¹) ≤
      Fintype.card I*(1+Real.log ℓ) := by
  simp only [primeAtom_degreeNorm,← inv_pow]
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _i : I, (1+Real.log ℓ) := by
      apply sum_le_sum
      intro i _
      have hh := sum_unitPrime_reciprocal_le_log (ZMod (q i)) ℓ
      have he : (∑ P : unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
          (q i : ℝ)⁻¹^P.val.natDegree) =
          ∑ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ, (q i : ℝ)⁻¹^P.natDegree :=
        sum_coe_sort _ (fun P : (ZMod (q i))[X] => (q i : ℝ)⁻¹^P.natDegree)
      rw [he]
      simpa only [ZMod.card] using hh
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]

end TaylorGalois.RandomPolynomial
