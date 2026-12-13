import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.Basic

/-!
# Finite Fourier inversion for independent weighted sums

This module proves the elementary finite probability and Fourier identities
used for reductions of random polynomials. The coefficient distributions
may vary with the index. All probabilities are explicit finite sums.

The application to polynomial quotients is the finite-group formulation of
Section 4 of Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random
polynomials: general measures*, Inventiones Mathematicae 233 (2023),
1041–1120, https://arxiv.org/abs/2007.14567.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {ι α G : Type*} [Fintype ι] [Fintype α] [AddCommGroup G]

/-- Product mass of an independent coefficient vector. -/
def vectorMass (p : ι → α → ℝ) (a : ι → α) : ℝ := ∏ i, p i (a i)

/-- Probability of a prescribed value of the sum of independent finite variables. -/
def sumProbability (p : ι → α → ℝ) (v : ι → α → G) (x : G) : ℝ :=
  ∑ a : ι → α, if ∑ i, v i (a i) = x then vectorMass p a else 0

/-- The characteristic function of one finite variable. -/
def coefficientTransform (p : α → ℝ) (v : α → G) (ψ : AddChar G ℂ) : ℂ :=
  ∑ a, (p a : ℂ) * ψ (v a)

omit [Fintype α] in
theorem vectorMass_nonneg {p : ι → α → ℝ} (hp : ∀ i a, 0 ≤ p i a) (a : ι → α) :
    0 ≤ vectorMass p a := Finset.prod_nonneg fun i _ => hp i (a i)

theorem vectorMass_sum {p : ι → α → ℝ} (hs : ∀ i, ∑ a, p i a = 1) :
    ∑ a : ι → α, vectorMass p a = 1 := by
  classical
  simp only [vectorMass]
  rw [← Fintype.prod_sum]
  simp only [hs,prod_const_one]

theorem sumProbability_nonneg {p : ι → α → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (v : ι → α → G) (x : G) : 0 ≤ sumProbability p v x := by
  classical
  exact sum_nonneg fun a _ => by split <;> simp_all [vectorMass_nonneg hp]

variable [Fintype G]

theorem sumProbability_total (p : ι → α → ℝ) (v : ι → α → G)
    (hs : ∀ i, ∑ a, p i a = 1) : ∑ x, sumProbability p v x = 1 := by
  classical
  simp only [sumProbability]
  rw [sum_comm]
  simpa using vectorMass_sum hs

theorem sumProbability_le_one {p : ι → α → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hs : ∀ i, ∑ a, p i a = 1) (v : ι → α → G) (x : G) :
    sumProbability p v x ≤ 1 := by
  rw [← sumProbability_total p v hs]
  exact single_le_sum (fun y _ => sumProbability_nonneg hp v y) (mem_univ x)

omit [Fintype ι] [Fintype G] in
private theorem character_sum (ψ : AddChar G ℂ) (s : Finset ι) (v : ι → G) :
    ψ (∑ i ∈ s, v i) = ∏ i ∈ s, ψ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,prod_insert hi,ψ.map_add_eq_mul,ih]

omit [Fintype G] in
/-- Independence turns the characteristic function of the sum into a product. -/
theorem transform_product (p : ι → α → ℝ) (v : ι → α → G) (ψ : AddChar G ℂ) :
    (∑ a : ι → α, (vectorMass p a : ℂ) * ψ (∑ i, v i (a i))) =
      ∏ i, coefficientTransform (p i) (v i) ψ := by
  classical
  simp only [vectorMass,Complex.ofReal_prod,character_sum,← prod_mul_distrib,
    coefficientTransform]
  exact (Fintype.prod_sum (fun i a => (p i a : ℂ) * ψ (v i a))).symm

/-- Character orthogonality gives the exact probability of each value. -/
theorem sumProbability_fourier (p : ι → α → ℝ) (v : ι → α → G) (x : G) :
    (sumProbability p v x : ℂ) = (Fintype.card G : ℂ)⁻¹ *
      ∑ ψ : AddChar G ℂ, ψ (-x) * ∏ i, coefficientTransform (p i) (v i) ψ := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horth (y : G) : (if y = x then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, ψ (y-x) := by
    rw [AddChar.sum_apply_eq_ite]
    by_cases h : y=x
    · simp [h,hc]
    · simp [h,sub_ne_zero.mpr h]
  calc
    (sumProbability p v x : ℂ) =
        ∑ a : ι → α, (vectorMass p a : ℂ) *
          (if ∑ i, v i (a i) = x then (1 : ℂ) else 0) := by
      simp only [sumProbability,Complex.ofReal_sum]
      apply sum_congr rfl
      intro a _
      split <;> simp
    _ = ∑ a : ι → α, (vectorMass p a : ℂ) *
        ((Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, ψ ((∑ i, v i (a i))-x)) := by
      simp_rw [horth]
    _ = (Fintype.card G : ℂ)⁻¹ *
        ∑ ψ : AddChar G ℂ, ψ (-x) *
          ∑ a : ι → α, (vectorMass p a : ℂ) * ψ (∑ i, v i (a i)) := by
      simp only [sub_eq_add_neg,AddChar.map_add_eq_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro ψ _
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by simp_rw [transform_product]

omit [Fintype G] in
/-- The trivial character contributes exactly the uniform mass. -/
theorem coefficientTransform_zero {p : α → ℝ} (hs : ∑ a, p a = 1) (v : α → G) :
    coefficientTransform p v 0 = 1 := by
  simp only [coefficientTransform,AddChar.zero_apply,mul_one,← Complex.ofReal_sum,hs,
    Complex.ofReal_one]

/-- The absolute value of every characteristic function is at most one. -/
theorem coefficientTransform_norm_le_one {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a, p a = 1) (v : α → G) (ψ : AddChar G ℂ) :
    ‖coefficientTransform p v ψ‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),
    ψ.norm_apply,mul_one] using (le_of_eq hs)


/-- The discrepancy from the uniform law is bounded by the nontrivial characters. -/
theorem sumProbability_discrepancy_le {p : ι → α → ℝ}
    (hs : ∀ i, ∑ a, p i a = 1) (v : ι → α → G) (x : G) :
    |sumProbability p v x - (Fintype.card G : ℝ)⁻¹| ≤
      (Fintype.card G : ℝ)⁻¹ *
        ∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 0,
          ∏ i, ‖coefficientTransform (p i) (v i) ψ‖ := by
  classical
  let t := fun ψ : AddChar G ℂ => ψ (-x) * ∏ i, coefficientTransform (p i) (v i) ψ
  have ht : t 0 = 1 := by simp only [t,AddChar.zero_apply,coefficientTransform_zero (hs _),
    prod_const_one,mul_one]
  have hsum := sum_erase_add (univ : Finset (AddChar G ℂ)) t (mem_univ 0)
  rw [ht] at hsum
  have he : (sumProbability p v x : ℂ) - (Fintype.card G : ℂ)⁻¹ =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 0, t ψ := by
    rw [sumProbability_fourier]
    change (Fintype.card G : ℂ)⁻¹ * (∑ ψ, t ψ) - _ = _
    rw [← hsum]
    ring
  have hcast : ‖(sumProbability p v x : ℂ) - (Fintype.card G : ℂ)⁻¹‖ =
      |sumProbability p v x - (Fintype.card G : ℝ)⁻¹| := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,Real.norm_eq_abs]
      using Complex.norm_real (sumProbability p v x - (Fintype.card G : ℝ)⁻¹)
  rw [← hcast,he,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply (norm_sum_le _ _).trans
  exact le_of_eq (by simp only [t,norm_mul,AddChar.norm_apply,one_mul,norm_prod])

/-- A common bound for all nontrivial transforms also bounds the discrepancy. -/
theorem sumProbability_discrepancy_le_of_transform_bound {p : ι → α → ℝ}
    (hs : ∀ i, ∑ a, p i a = 1) (v : ι → α → G) (x : G) {B : ℝ}
    (hB : 0 ≤ B)
    (htrans : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
      ∏ i, ‖coefficientTransform (p i) (v i) ψ‖ ≤ B) :
    |sumProbability p v x - (Fintype.card G : ℝ)⁻¹| ≤ B := by
  classical
  have hc : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : #((univ : Finset (AddChar G ℂ)).erase 0) ≤ Fintype.card G := by
    simpa only [card_univ,AddChar.card_eq] using
      card_le_card (erase_subset (a := (0 : AddChar G ℂ)) (s := univ))
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ *
        ∑ ψ ∈ (univ : Finset (AddChar G ℂ)).erase 0,
          ∏ i, ‖coefficientTransform (p i) (v i) ψ‖ := sumProbability_discrepancy_le hs v x
    _ ≤ (Fintype.card G : ℝ)⁻¹ *
        (#((univ : Finset (AddChar G ℂ)).erase 0) * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      simpa only [sum_const,nsmul_eq_mul] using
        sum_le_sum (fun ψ hψ => htrans ψ (mem_erase.mp hψ).1)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB
    _ = B := inv_mul_cancel_left₀ hc.ne' _

end TaylorGalois.RandomPolynomial
