import TaylorGalois.RandomPolynomialBrun
import TaylorGalois.RandomUnitPrimeEuler

/-!
# Prime factors in individual reduction coordinates

A prime atom places one monic irreducible polynomial in one residue
coordinate and the polynomial 1 in the others.  Distinct atoms are
componentwise coprime. Their reciprocal norms and Euler products factor
exactly over the residue coordinates.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem sum_unitPrime_reciprocal_le (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    (∑ F ∈ unitPrimePolynomialsUpTo K m, (Fintype.card K : ℝ)⁻¹^F.natDegree) ≤ m+1 := by
  calc
    _ ≤ ∑ F ∈ monicPolynomialsUpTo K m, (Fintype.card K : ℝ)⁻¹^F.natDegree := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro F hF
        have hh := (mem_unitPrimePolynomialsUpTo K m F).mp hF
        exact (mem_monicPolynomialsUpTo K m F).mpr ⟨hh.1,hh.2.1⟩
      · intro F _ _
        positivity
    _ = ∑ P : BoundedMonic K m, (Fintype.card K : ℝ)⁻¹^P.2.val.natDegree := by
      rw [monicPolynomialsUpTo,sum_image (fun P _ Q _ h => boundedMonic_val_injective K m h)]
    _ = _ := sum_boundedMonic_reciprocal K m

variable {I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]

abbrev PrimeAtom (ℓ : ℕ) := Σ i : I, unitPrimePolynomialsUpTo (ZMod (q i)) ℓ

def primeAtom (ℓ : ℕ) (a : PrimeAtom q ℓ) : ∀ i, (ZMod (q i))[X] :=
  Pi.mulSingle a.1 a.2.val

theorem primeAtom_monic (ℓ : ℕ) (a : PrimeAtom q ℓ) (i : I) :
    (primeAtom q ℓ a i).Monic := by
  by_cases hi : i = a.1
  · subst i
    simpa only [primeAtom,Pi.mulSingle_eq_same] using
      ((mem_unitPrimePolynomialsUpTo _ ℓ a.2.val).mp a.2.property).1
  · simp [primeAtom,Pi.mulSingle_eq_of_ne hi]

theorem primeAtom_const_ne_zero (ℓ : ℕ) (a : PrimeAtom q ℓ) (i : I) :
    (primeAtom q ℓ a i).coeff 0 ≠ 0 := by
  by_cases hi : i = a.1
  · subst i
    simpa only [primeAtom,Pi.mulSingle_eq_same] using
      ((mem_unitPrimePolynomialsUpTo _ ℓ a.2.val).mp a.2.property).2.2.2
  · simp [primeAtom,Pi.mulSingle_eq_of_ne hi]

theorem primeAtom_degree_le (ℓ : ℕ) (a : PrimeAtom q ℓ) (i : I) :
    (primeAtom q ℓ a i).natDegree ≤ ℓ := by
  by_cases hi : i = a.1
  · subst i
    simpa only [primeAtom,Pi.mulSingle_eq_same] using
      ((mem_unitPrimePolynomialsUpTo _ ℓ a.2.val).mp a.2.property).2.1
  · simp [primeAtom,Pi.mulSingle_eq_of_ne hi]

theorem primeAtom_nonconstant (ℓ : ℕ) (a : PrimeAtom q ℓ) :
    ∃ i, 0 < (primeAtom q ℓ a i).natDegree := by
  refine ⟨a.1,?_⟩
  simpa only [primeAtom,Pi.mulSingle_eq_same] using
    ((mem_unitPrimePolynomialsUpTo _ ℓ a.2.val).mp a.2.property).2.2.1.natDegree_pos

theorem primeAtom_coprime (ℓ : ℕ) :
    Pairwise fun a b : PrimeAtom q ℓ => ∀ i, IsCoprime (primeAtom q ℓ a i) (primeAtom q ℓ b i) := by
  rintro ⟨j,P⟩ ⟨k,Q⟩ hne i
  by_cases hjk : j = k
  · subst k
    by_cases hij : i = j
    · subst i
      simp only [primeAtom,Pi.mulSingle_eq_same]
      have hp := (mem_unitPrimePolynomialsUpTo _ ℓ P.val).mp P.property
      have hq := (mem_unitPrimePolynomialsUpTo _ ℓ Q.val).mp Q.property
      rcases hp.2.2.1.isCoprime_or_dvd Q.val with hc | hd
      · exact hc
      · have he : P.val = Q.val := eq_of_monic_of_associated hp.1 hq.1
          (hp.2.2.1.associated_of_dvd hq.2.2.1 hd)
        exact (hne (congrArg (fun R => (⟨j,R⟩ : PrimeAtom q ℓ)) (Subtype.ext he))).elim
    · simp [primeAtom,Pi.mulSingle_eq_of_ne hij,isCoprime_one_left]
  · by_cases hij : i = j
    · subst i
      simp [primeAtom,Pi.mulSingle_eq_of_ne hjk,isCoprime_one_right]
    · simp [primeAtom,Pi.mulSingle_eq_of_ne hij,isCoprime_one_left]

variable [Fintype I]

theorem primeAtom_degreeNorm (ℓ : ℕ) (a : PrimeAtom q ℓ) :
    degreeNorm q (fun i => (primeAtom q ℓ a i).natDegree) =
      (q a.1 : ℝ)^a.2.val.natDegree := by
  rw [degreeNorm,prod_eq_single a.1]
  · simp [primeAtom]
  · intro i _ hi
    simp [primeAtom,Pi.mulSingle_eq_of_ne hi]
  · simp

theorem sum_primeAtom_reciprocal_le (ℓ : ℕ) :
    (∑ a : PrimeAtom q ℓ, (degreeNorm q (fun i => (primeAtom q ℓ a i).natDegree))⁻¹) ≤
      Fintype.card I*(ℓ+1 : ℝ) := by
  simp only [primeAtom_degreeNorm,← inv_pow]
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _i : I, (ℓ+1 : ℝ) := by
      apply sum_le_sum
      intro i _
      have hh := sum_unitPrime_reciprocal_le (ZMod (q i)) ℓ
      have he : (∑ P : unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
          (q i : ℝ)⁻¹^P.val.natDegree) =
          ∑ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ, (q i : ℝ)⁻¹^P.natDegree :=
        sum_coe_sort _ (fun P : (ZMod (q i))[X] => (q i : ℝ)⁻¹^P.natDegree)
      rw [he]
      simpa only [ZMod.card] using hh
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]

theorem primeAtom_euler_le (ℓ : ℕ) :
    (∏ a : PrimeAtom q ℓ, (1-(degreeNorm q (fun i => (primeAtom q ℓ a i).natDegree))⁻¹)) ≤
      (2/(ℓ+1 : ℝ))^(Fintype.card I) := by
  simp only [primeAtom_degreeNorm,← inv_pow]
  rw [Fintype.prod_sigma]
  calc
    _ ≤ ∏ _i : I, (2/(ℓ+1 : ℝ)) := by
      apply prod_le_prod
      · intro i _
        apply prod_nonneg
        intro P _
        have hp : (q i : ℝ)⁻¹^P.val.natDegree ≤ 1 := by
          apply pow_le_one₀ (inv_nonneg.mpr (Nat.cast_nonneg _))
          apply inv_le_one_of_one_le₀
          exact_mod_cast (Fact.out : (q i).Prime).one_lt.le
        exact sub_nonneg.mpr hp
      · intro i _
        have hh := unitPrimePolynomial_euler_le (ZMod (q i)) ℓ
        have he : (∏ P : unitPrimePolynomialsUpTo (ZMod (q i)) ℓ,
            (1-(q i : ℝ)⁻¹^P.val.natDegree)) =
            ∏ P ∈ unitPrimePolynomialsUpTo (ZMod (q i)) ℓ, (1-(q i : ℝ)⁻¹^P.natDegree) :=
          prod_coe_sort _ (fun P : (ZMod (q i))[X] => (1-(q i : ℝ)⁻¹^P.natDegree))
        rw [he]
        simpa only [ZMod.card] using hh
    _ = _ := by simp only [prod_const,card_univ]

end TaylorGalois.RandomPolynomial
