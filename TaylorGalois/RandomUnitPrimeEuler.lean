import TaylorGalois.RandomPolynomialEulerBound

/-!
# The Euler product with the zero root omitted

For polynomials with nonzero constant coefficient the prime polynomial X
is excluded.  Removing its Euler factor costs at most two, giving the
precise elementary upper bound from BSK, Lemma 8.3.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

def unitPrimePolynomialsUpTo (m : ℕ) : Finset K[X] :=
  (primePolynomialsUpTo K m).filter fun P => P.coeff 0 ≠ 0

@[simp] theorem mem_unitPrimePolynomialsUpTo (m : ℕ) (P : K[X]) :
    P ∈ unitPrimePolynomialsUpTo K m ↔
      P.Monic ∧ P.natDegree ≤ m ∧ Irreducible P ∧ P.coeff 0 ≠ 0 := by
  simp only [unitPrimePolynomialsUpTo,mem_filter,mem_primePolynomialsUpTo,and_assoc]

omit [Fintype K] in
theorem monic_irreducible_const_ne_zero_iff {P : K[X]} (hm : P.Monic) (hi : Irreducible P) :
    P.coeff 0 ≠ 0 ↔ P ≠ X := by
  constructor
  · intro h he
    exact h (by simp [he])
  · intro h hz
    have hx : (X : K[X]) ∣ P := X_dvd_iff.mpr hz
    exact h (eq_of_monic_of_associated monic_X hm
      ((irreducible_X (R := K)).associated_of_dvd hi hx)).symm

theorem unitPrimePolynomialsUpTo_eq_erase (m : ℕ) :
    unitPrimePolynomialsUpTo K m = (primePolynomialsUpTo K m).erase X := by
  ext P
  simp only [unitPrimePolynomialsUpTo,mem_filter,mem_erase]
  constructor
  · rintro ⟨hp,h0⟩
    obtain ⟨hm,_,hi⟩ := (mem_primePolynomialsUpTo K m P).mp hp
    exact ⟨(monic_irreducible_const_ne_zero_iff K hm hi).mp h0,hp⟩
  · rintro ⟨hne,hp⟩
    obtain ⟨hm,_,hi⟩ := (mem_primePolynomialsUpTo K m P).mp hp
    exact ⟨hp,(monic_irreducible_const_ne_zero_iff K hm hi).mpr hne⟩

theorem unitPrimePolynomial_euler_le (m : ℕ) :
    (∏ F ∈ unitPrimePolynomialsUpTo K m,
      (1-(Fintype.card K : ℝ)⁻¹^F.natDegree)) ≤ 2/(m+1 : ℝ) := by
  by_cases hm : m = 0
  · subst m
    have he : unitPrimePolynomialsUpTo K 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      have hh := (mem_unitPrimePolynomialsUpTo K 0 P).mp hP
      have := hh.2.2.1.natDegree_pos
      omega
    simp [he]
  let r : ℝ := (Fintype.card K : ℝ)⁻¹
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hrhalf : r ≤ 1/2 := by
    simpa only [one_div,r] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq
  have hr1 : r < 1 := by linarith
  have hX : (X : K[X]) ∈ primePolynomialsUpTo K m :=
    (mem_primePolynomialsUpTo K m X).mpr ⟨monic_X,by simpa using Nat.one_le_iff_ne_zero.mpr hm,
      irreducible_X⟩
  have he : (1-r)*(∏ F ∈ unitPrimePolynomialsUpTo K m, (1-r^F.natDegree)) =
      ∏ F ∈ primePolynomialsUpTo K m, (1-r^F.natDegree) := by
    rw [unitPrimePolynomialsUpTo_eq_erase]
    simpa only [natDegree_X,pow_one] using
      mul_prod_erase (primePolynomialsUpTo K m) (fun F => (1-r^F.natDegree)) hX
  have hn : 0 ≤ ∏ F ∈ unitPrimePolynomialsUpTo K m, (1-r^F.natDegree) := by
    apply prod_nonneg
    intro F _
    exact sub_nonneg.mpr (pow_le_one₀ hr.le hr1.le)
  have hb := primePolynomial_euler_le K m
  change (∏ F ∈ primePolynomialsUpTo K m, (1-r^F.natDegree)) ≤ _ at hb
  rw [← he] at hb
  change (∏ F ∈ unitPrimePolynomialsUpTo K m, (1-r^F.natDegree)) ≤ _
  have hmul := mul_nonneg (show 0 ≤ 1-r-1/2 by linarith) hn
  simp only [div_eq_mul_inv,one_mul] at hb ⊢
  linarith only [hb,hmul]

end TaylorGalois.RandomPolynomial
