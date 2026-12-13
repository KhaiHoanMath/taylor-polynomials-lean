import TaylorGalois.RandomPolynomialEuler
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Reciprocal-norm Euler products tend to zero

The proof is finite: monic polynomials of degrees 0 through m contribute
exactly m+1 to the reciprocal-norm sum, and unique factorization embeds
them into a box of exponents of prime polynomials of degree at most m.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable (K : Type*) [Field K] [Fintype K]

theorem sum_boundedMonic_reciprocal (m : ℕ) :
    (∑ P : BoundedMonic K m, (Fintype.card K : ℝ)⁻¹^P.2.val.natDegree) = m+1 := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ d : Fin (m+1), (1 : ℝ) := by
      apply sum_congr rfl
      intro d _
      calc
        _ = ∑ _P : MonicDegree K d.val, (Fintype.card K : ℝ)⁻¹^d.val :=
          sum_congr rfl (fun P _ => by rw [P.property.2])
        _ = (Fintype.card K : ℝ)^d.val*((Fintype.card K : ℝ)⁻¹)^d.val := by
          simp only [sum_const,card_univ,card_monicDegree,nsmul_eq_mul,Nat.cast_pow]
        _ = 1 := by rw [← mul_pow,mul_inv_cancel₀ hq,one_pow]
    _ = _ := by simp

theorem factorExponentBox_weight (m : ℕ) (P : BoundedMonic K m) (r : ℝ) :
    r^P.2.val.natDegree =
      ∏ F : primePolynomialsUpTo K m, (r^F.val.natDegree)^(factorExponentBox K m P F).val := by
  have hd := congrArg natDegree (factorExponentBox_prod K m P)
  rw [natDegree_prod_of_monic _ _ (fun F _ =>
    ((mem_primePolynomialsUpTo K m F.val).mp F.property).1.pow _)] at hd
  simp only [natDegree_pow] at hd
  rw [← hd,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro F _
  rw [Nat.mul_comm,pow_mul]

private theorem finite_geom_sum_le_inv {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    (∑ e : Fin (m+1), r^e.val) ≤ (1-r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range]
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hr1)).mp
  rw [inv_mul_cancel₀ (sub_pos.mpr hr1).ne',geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hr _)

/-- The Euler product over all monic prime polynomials up to degree m. -/
theorem primePolynomial_euler_le (m : ℕ) :
    (∏ F ∈ primePolynomialsUpTo K m,
      (1-(Fintype.card K : ℝ)⁻¹^F.natDegree)) ≤ 1/(m+1 : ℝ) := by
  let r : ℝ := (Fintype.card K : ℝ)⁻¹
  have hq : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans hq)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hq
  have hF (F : primePolynomialsUpTo K m) : 0 < 1-r^F.val.natDegree :=
    sub_pos.mpr (pow_lt_one₀ hr.le hr1
      ((mem_primePolynomialsUpTo K m F.val).mp F.property).2.2.natDegree_pos.ne')
  let W : (primePolynomialsUpTo K m → Fin (m+1)) → ℝ :=
    fun e => ∏ F, (r^F.val.natDegree)^(e F).val
  have hW (e : primePolynomialsUpTo K m → Fin (m+1)) : 0 ≤ W e :=
    prod_nonneg fun F _ => pow_nonneg (pow_nonneg hr.le _) _
  have he : Function.Injective (factorExponentBox K m) := factorExponentBox_injective K m
  have hsum : (m+1 : ℝ) ≤ ∏ F : primePolynomialsUpTo K m, (1-r^F.val.natDegree)⁻¹ := by
    calc
      _ = ∑ P : BoundedMonic K m, W (factorExponentBox K m P) := by
        rw [← sum_boundedMonic_reciprocal K m]
        apply sum_congr rfl
        intro P _
        exact factorExponentBox_weight K m P r
      _ = ∑ e ∈ univ.image (factorExponentBox K m), W e := by
        rw [sum_image (fun P _ Q _ h => he h)]
      _ ≤ ∑ e : primePolynomialsUpTo K m → Fin (m+1), W e :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => hW e)
      _ = ∏ F : primePolynomialsUpTo K m, ∑ e : Fin (m+1), (r^F.val.natDegree)^e.val := by
        dsimp only [W]
        exact (Fintype.prod_sum (fun (F : primePolynomialsUpTo K m) (e : Fin (m+1)) =>
          (r^F.val.natDegree)^e.val)).symm
      _ ≤ _ := by
        apply prod_le_prod
        · intro F _
          exact sum_nonneg fun e _ => pow_nonneg (pow_nonneg hr.le _) _
        · intro F _
          exact finite_geom_sum_le_inv (pow_nonneg hr.le _) (by linarith [hF F]) m
  have hp : 0 < ∏ F : primePolynomialsUpTo K m, (1-r^F.val.natDegree) :=
    prod_pos fun F _ => hF F
  rw [prod_inv_distrib] at hsum
  have hh := inv_anti₀ (by positivity : (0 : ℝ) < m+1) hsum
  rw [inv_inv] at hh
  have he : (∏ F : primePolynomialsUpTo K m, (1-r^F.val.natDegree)) =
      ∏ F ∈ primePolynomialsUpTo K m, (1-r^F.natDegree) :=
    prod_coe_sort (primePolynomialsUpTo K m) (fun F : K[X] => (1-r^F.natDegree))
  rw [he] at hh
  simpa only [one_div,r] using hh

end TaylorGalois.RandomPolynomial
