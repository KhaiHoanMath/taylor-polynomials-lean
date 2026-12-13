import TaylorGalois.RandomFareySeparation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic

/-!
# A finite polynomial large-sieve inequality

Polynomial Farey separation embeds reduced fractions of denominator
degree d into the set of 2d independent field coordinates. Positivity
then bounds any weighted sum on those fractions by the full coordinate
sum. Summing the unused coordinates gives the factor |K|^(2d-m).

This proves the finite-coordinate form of Lemma 6.2 of Bary-Soroker,
Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, https://arxiv.org/abs/2007.14567. No probability
estimate or equidistribution statement is a hypothesis.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset Polynomial
open scoped BigOperators Classical

/-- A nonnegative weighted sum over an injected finite set is at most the full sum. -/
theorem sum_comp_le_sum {ι α : Type*} [Fintype ι] [Fintype α]
    (e : ι → α) (he : Function.Injective e) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ i, f (e i) ≤ ∑ a, f a := by
  calc
    (∑ i, f (e i)) = ∑ a ∈ univ.image e, f a :=
      (sum_image (fun _ _ _ _ h => he h)).symm
    _ ≤ ∑ a, f a := sum_le_univ_sum_of_nonneg hf

/-- The full 2d-coordinate form of the polynomial large sieve. -/
theorem polynomial_large_sieve_full {K : Type*} [Field K] [Fintype K] (d : ℕ)
    (w : Fin (2*d) → K → ℝ) (hw : ∀ i x, 0 ≤ w i x) :
    (∑ u : FareyPair K d, ∏ i, w i (fareyFingerprint u i)) ≤
      ∏ i, ∑ x, w i x := by
  calc
    _ ≤ ∑ a : Fin (2*d) → K, ∏ i, w i (a i) :=
      sum_comp_le_sum fareyFingerprint fareyFingerprint_injective
        (fun a => ∏ i, w i (a i)) (fun a => prod_nonneg (fun i _ => hw i (a i)))
    _ = _ := (Fintype.prod_sum w).symm

private theorem prod_range_ite_one (f : ℕ → ℝ) {m D : ℕ} (hm : m ≤ D) :
    (∏ j ∈ range D, if j<m then f j else 1) = ∏ j ∈ range m, f j := by
  calc
    _ = ∏ j ∈ range m, if j<m then f j else 1 := by
      symm
      apply prod_subset (range_mono hm)
      intro j _ hj
      exact if_neg (fun h => hj (mem_range.mpr h))
    _ = _ := prod_congr rfl (fun j hj => if_pos (mem_range.mp hj))

private theorem prod_range_ite_const (f : ℕ → ℝ) (c : ℝ) {m D : ℕ} (hm : m ≤ D) :
    (∏ j ∈ range D, if j<m then f j else c) = c^(D-m) * ∏ j ∈ range m, f j := by
  have hprod := prod_range_add (fun j => if j<m then f j else c) m (D-m)
  rw [Nat.add_sub_of_le hm] at hprod
  rw [hprod]
  have hl : (∏ j ∈ range m, if j<m then f j else c) = ∏ j ∈ range m, f j :=
    prod_congr rfl (fun j hj => if_pos (mem_range.mp hj))
  have hr : (∏ j ∈ range (D-m), if m+j<m then f (m+j) else c) = c^(D-m) := by
    simp only [show ∀ j : ℕ, ¬ m+j<m by omega,if_false,prod_const,card_range]
  rw [hl,hr,mul_comm]

/-- Polynomial large sieve for any m ≤ 2d nonnegative coordinate weights.
The coefficients are exactly those of G/H at infinity, expressed in the reciprocal variable. -/
theorem polynomial_large_sieve {K : Type*} [Field K] [Fintype K]
    (d m : ℕ) (hm : m ≤ 2*d) (w : ℕ → K → ℝ)
    (hw : ∀ j < m, ∀ x, 0 ≤ w j x) :
    (∑ u : FareyPair K d, ∏ j ∈ range m,
      w j (PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2))) ≤
      (Fintype.card K : ℝ)^(2*d-m) * ∏ j ∈ range m, ∑ x, w j x := by
  let W : Fin (2*d) → K → ℝ := fun j x => if j.val<m then w j.val x else 1
  have hW (j : Fin (2*d)) (x : K) : 0 ≤ W j x := by
    dsimp [W]
    split
    · exact hw _ ‹j.val < m› x
    · exact zero_le_one
  have h := polynomial_large_sieve_full d W hW
  have hl (u : FareyPair K d) : (∏ j, W j (fareyFingerprint u j)) =
      ∏ j ∈ range m, w j (PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2)) := by
    change (∏ j : Fin (2*d), if j.val<m then
      w j.val (PowerSeries.coeff (j.val+1) (reciprocalSeries d u.val.1 u.val.2)) else 1) = _
    exact (Fin.prod_univ_eq_prod_range
      (fun j : ℕ => if j<m then
        w j (PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2)) else 1)
      (2*d)).trans (prod_range_ite_one _ hm)
  have hr : (∏ j : Fin (2*d), ∑ x, W j x) =
      (Fintype.card K : ℝ)^(2*d-m) * ∏ j ∈ range m, ∑ x, w j x := by
    have hs (j : Fin (2*d)) : (∑ x, W j x) =
        if j.val<m then (∑ x, w j.val x) else (Fintype.card K : ℝ) := by
      dsimp [W]
      split <;> simp_all
    simp_rw [hs]
    exact (Fin.prod_univ_eq_prod_range
      (fun j : ℕ => if j<m then (∑ x, w j x) else (Fintype.card K : ℝ))
      (2*d)).trans (prod_range_ite_const _ _ hm)
  simpa only [hl,hr] using h

/-- A common coordinate-sum bound controls a polynomial Farey sum. -/
theorem polynomial_large_sieve_of_sum_le {K : Type*} [Field K] [Fintype K]
    (d m : ℕ) (hm : m ≤ 2*d) (w : ℕ → K → ℝ)
    (hw : ∀ j < m, ∀ x, 0 ≤ w j x) {B : ℝ}
    (hs : ∀ j < m, ∑ x, w j x ≤ B) :
    (∑ u : FareyPair K d, ∏ j ∈ range m,
      w j (PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2))) ≤
      (Fintype.card K : ℝ)^(2*d-m) * B^m := by
  apply (polynomial_large_sieve d m hm w hw).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
  simpa only [prod_const,card_range] using
    prod_le_prod (fun j hj => sum_nonneg (fun x _ => hw j (mem_range.mp hj) x))
      (fun j hj => hs j (mem_range.mp hj))

end TaylorGalois.RandomPolynomial
