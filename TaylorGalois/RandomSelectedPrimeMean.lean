import TaylorGalois.RandomPrimeSquareSum

/-!
# Uniform comparison of selected prime means with harmonic sums

For every selection of factor degrees, its reciprocal-prime mean differs
from the corresponding harmonic sum by at most four. The proof uses the
elementary Euler-product estimate and the reciprocal-square bound, then
subtracts the upper estimate for the complementary degrees. It requires
neither a prime-polynomial asymptotic nor a Gauss counting formula.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

def selectedDegreeMean (m : ℕ) (D : ℕ → Prop) : ℝ :=
  ∑ d ∈ Icc 1 m, if D d then 1 / (d : ℝ) else 0

def selectedPrimeMean (K : Type*) [Field K] [Fintype K]
    (m : ℕ) (D : ℕ → Prop) : ℝ :=
  ∑ P ∈ unitPrimePolynomialsUpTo K m,
    if D P.natDegree then (Fintype.card K : ℝ)⁻¹ ^ P.natDegree else 0

theorem selectedDegreeMean_nonneg (m : ℕ) (D : ℕ → Prop) :
    0 ≤ selectedDegreeMean m D :=
  sum_nonneg fun d _ => by split <;> positivity

variable (K : Type*) [Field K] [Fintype K]

theorem selectedPrimeMean_nonneg (m : ℕ) (D : ℕ → Prop) :
    0 ≤ selectedPrimeMean K m D :=
  sum_nonneg fun P _ => by split <;> positivity

theorem selectedPrimeMean_le_degreeMean (m : ℕ) (D : ℕ → Prop) :
    selectedPrimeMean K m D ≤ selectedDegreeMean m D := by
  have hmap : ∀ P ∈ primePolynomialsUpTo K m, P.natDegree ∈ Icc 1 m := by
    intro P hP
    obtain ⟨_, hd, hi⟩ := (mem_primePolynomialsUpTo K m P).mp hP
    exact mem_Icc.mpr ⟨hi.natDegree_pos, hd⟩
  calc
    _ ≤ ∑ P ∈ primePolynomialsUpTo K m,
        if D P.natDegree then (Fintype.card K : ℝ)⁻¹ ^ P.natDegree else 0 := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro P _ _
      split <;> positivity
    _ = ∑ d ∈ Icc 1 m, ∑ P ∈ primePolynomialsUpTo K m with P.natDegree = d,
        if D P.natDegree then (Fintype.card K : ℝ)⁻¹ ^ P.natDegree else 0 :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      rw [primePolynomialsUpTo_degree_fiber K (mem_Icc.mp hd).2,
        sum_image (fun P _ Q _ h => Subtype.ext h)]
      simp_rw [show ∀ P : MonicDegree K d, P.val.natDegree = d from fun P => P.property.2]
      by_cases hD : D d
      · simpa only [if_pos hD] using
          sum_primePolynomial_reciprocal_le K (mem_Icc.mp hd).1
      · simp [hD]

theorem unitPrime_reciprocal_le_half {m : ℕ} {P : K[X]}
    (hP : P ∈ unitPrimePolynomialsUpTo K m) :
    (Fintype.card K : ℝ)⁻¹ ^ P.natDegree ≤ 1 / 2 := by
  have hq : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hr : (Fintype.card K : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq
  exact (pow_le_of_le_one (by positivity) (by linarith)
    ((mem_unitPrimePolynomialsUpTo K m P).mp hP).2.2.1.natDegree_pos.ne').trans hr

omit [Field K] [Fintype K] in
theorem exp_neg_sub_two_sq_le_one_sub {t : ℝ} (_ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-t - 2 * t ^ 2) ≤ 1 - t := by
  have hz : 0 < 1 - t := by linarith
  have hi : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    apply (inv_le_iff_one_le_mul₀ hz).mpr
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]
  have hl : -t - 2 * t ^ 2 ≤ Real.log (1 - t) :=
    (by linarith : -t - 2 * t ^ 2 ≤ 1 - (1 - t)⁻¹).trans
      (Real.one_sub_inv_le_log_of_pos hz)
  exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hz)

theorem harmonic_le_unitPrimeMean_add_four (m : ℕ) :
    (harmonic m : ℝ) ≤ selectedPrimeMean K m (fun _ => True) + 4 := by
  let s := unitPrimePolynomialsUpTo K m
  let t : K[X] → ℝ := fun P => (Fintype.card K : ℝ)⁻¹ ^ P.natDegree
  let S := ∑ P ∈ s, t P
  let Q := ∑ P ∈ s, (t P) ^ 2
  have hQ : Q ≤ 3 / 4 := sum_unitPrime_reciprocal_square_le K m
  have hprod : Real.exp (-S - 2 * Q) ≤ ∏ P ∈ s, (1 - t P) := by
    calc
      _ = ∏ P ∈ s, Real.exp (-t P - 2 * (t P) ^ 2) := by
        rw [← Real.exp_sum, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
      _ ≤ _ := prod_le_prod (fun _ _ => (Real.exp_pos _).le)
        (fun P hP => exp_neg_sub_two_sq_le_one_sub (by positivity)
          (unitPrime_reciprocal_le_half K hP))
  have hexp : Real.exp (-S - 3 / 2) ≤ 2 / (m + 1 : ℝ) := by
    apply (Real.exp_le_exp.mpr (by linarith : -S - 3 / 2 ≤ -S - 2 * Q)).trans
    exact hprod.trans (unitPrimePolynomial_euler_le K m)
  have hlog := Real.log_le_log (Real.exp_pos (-S - 3 / 2)) hexp
  rw [Real.log_exp, Real.log_div (by norm_num : (2 : ℝ) ≠ 0)
    (by positivity : (m + 1 : ℝ) ≠ 0)] at hlog
  have hH : (harmonic m : ℝ) ≤ 1 + Real.log (m + 1 : ℝ) := by
    by_cases hm : m = 0
    · subst m
      norm_num
    · apply (harmonic_le_one_add_log m).trans
      exact add_le_add le_rfl
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) (by linarith))
  have heq : selectedPrimeMean K m (fun _ => True) = S := by
    simp only [selectedPrimeMean, if_true, S, t, s]
  rw [heq]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith

/-- The comparison is uniform in the finite field, cutoff, and arbitrary
selection of degrees. Omitting the zero-root prime is included in the loss. -/
theorem selectedDegreeMean_le_prime_add_four (m : ℕ) (D : ℕ → Prop) :
    selectedDegreeMean m D ≤ selectedPrimeMean K m D + 4 := by
  have hp : selectedPrimeMean K m D + selectedPrimeMean K m (fun d => ¬ D d) =
      selectedPrimeMean K m (fun _ => True) := by
    unfold selectedPrimeMean
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro P _
    by_cases hD : D P.natDegree <;> simp [hD]
  have hd : selectedDegreeMean m D + selectedDegreeMean m (fun d => ¬ D d) =
      (harmonic m : ℝ) := by
    unfold selectedDegreeMean
    rw [← sum_add_distrib]
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply sum_congr rfl
    intro d _
    by_cases hD : D d <;> simp [hD, one_div]
  have hu := selectedPrimeMean_le_degreeMean K m (fun d => ¬ D d)
  have hl := harmonic_le_unitPrimeMean_add_four K m
  linarith

end TaylorGalois.RandomPolynomial
