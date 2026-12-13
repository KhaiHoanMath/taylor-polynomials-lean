import TaylorGalois.RandomLargeSieve

/-!
# Iterating the polynomial large sieve

The elimination lemma removes one finite-field Farey variable, sums its
coordinate weights, and bounds a final interval of coordinates by the
available marginal bound. This is the finite form of the iteration in
Bary-Soroker, Koukoulopoulos and Kozma, Lemma 6.3, equation (6.6).
A two-field corollary records the resulting product of exact constants.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset Polynomial
open scoped BigOperators Classical

/-- Remove a bounded final interval of a product. -/
theorem product_range_le_tail_bound (f : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t)
    (hf : ∀ j < t, 0 ≤ f j) {B : ℝ}
    (hB : ∀ j, s ≤ j → j < t → f j ≤ B) :
    (∏ j ∈ range t, f j) ≤ B^(t-s) * ∏ j ∈ range s, f j := by
  rw [← prod_range_mul_prod_Ico f hst]
  have ht : (∏ j ∈ Ico s t, f j) ≤ B^(t-s) := by
    simpa only [prod_const,Nat.card_Ico] using
      prod_le_prod (fun j hj => hf j (mem_Ico.mp hj).2)
        (fun j hj => hB j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
  calc
    _ ≤ (∏ j ∈ range s, f j) * B^(t-s) :=
      mul_le_mul_of_nonneg_left ht (prod_nonneg (fun j hj => hf j ((mem_range.mp hj).trans_le hst)))
    _ = _ := mul_comm _ _

/-- Sum out one polynomial Farey variable and remove the newly exposed final coordinates. -/
theorem largeSieve_eliminate {A K : Type*} [Fintype A] [Field K] [Fintype K]
    (d s t : ℕ) (hst : s ≤ t) (ht : t ≤ 2*d)
    (w : A → ℕ → K → ℝ) (hw : ∀ a j, j < t → ∀ x, 0 ≤ w a j x)
    {B : ℝ} (hB : ∀ a j, s ≤ j → j < t → ∑ x, w a j x ≤ B) :
    (∑ a : A, ∑ u : FareyPair K d, ∏ j ∈ range t,
      w a j (PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2))) ≤
      ((Fintype.card K : ℝ)^(2*d-t) * B^(t-s)) *
        ∑ a : A, ∏ j ∈ range s, ∑ x, w a j x := by
  have ha (a : A) : (∑ u : FareyPair K d, ∏ j ∈ range t,
      w a j (PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2))) ≤
      ((Fintype.card K : ℝ)^(2*d-t) * B^(t-s)) *
        ∏ j ∈ range s, ∑ x, w a j x := by
    apply (polynomial_large_sieve d t ht (w a) (hw a)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact product_range_le_tail_bound (fun j => ∑ x, w a j x) hst
      (fun j hj => sum_nonneg (fun x _ => hw a j hj x)) (hB a)
  calc
    _ ≤ ∑ a : A, ((Fintype.card K : ℝ)^(2*d-t) * B^(t-s)) *
        ∏ j ∈ range s, ∑ x, w a j x := sum_le_sum (fun a _ => ha a)
    _ = _ := (mul_sum ..).symm

/-- Two successive polynomial large-sieve eliminations with distinct coordinate widths. -/
theorem polynomial_large_sieve_two {K₁ K₂ : Type*}
    [Field K₁] [Fintype K₁] [Field K₂] [Fintype K₂]
    (d₁ d₂ t₁ t₂ : ℕ) (ht : t₁ ≤ t₂) (h₁ : t₁ ≤ 2*d₁) (h₂ : t₂ ≤ 2*d₂)
    (w : ℕ → K₁ → K₂ → ℝ) (hw : ∀ j < t₂, ∀ x y, 0 ≤ w j x y)
    {B₁ B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (h₂sum : ∀ j, t₁ ≤ j → j < t₂ → ∀ x, ∑ y, w j x y ≤ B₂)
    (h₁sum : ∀ j < t₁, ∑ x, ∑ y, w j x y ≤ B₁) :
    (∑ u : FareyPair K₁ d₁, ∑ v : FareyPair K₂ d₂, ∏ j ∈ range t₂,
      w j (PowerSeries.coeff (j+1) (reciprocalSeries d₁ u.val.1 u.val.2))
        (PowerSeries.coeff (j+1) (reciprocalSeries d₂ v.val.1 v.val.2))) ≤
      ((Fintype.card K₂ : ℝ)^(2*d₂-t₂) * B₂^(t₂-t₁)) *
        ((Fintype.card K₁ : ℝ)^(2*d₁-t₁) * B₁^t₁) := by
  apply le_trans (largeSieve_eliminate d₂ t₁ t₂ ht h₂
    (fun (u : FareyPair K₁ d₁) j y =>
      w j (PowerSeries.coeff (j+1) (reciprocalSeries d₁ u.val.1 u.val.2)) y)
    (fun _ j hj y => hw j hj _ y) (fun _ j hj hj' => h₂sum j hj hj' _))
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hB₂ _))
  exact polynomial_large_sieve_of_sum_le d₁ t₁ h₁
    (fun j x => ∑ y, w j x y)
    (fun j hj x => sum_nonneg (fun y _ => hw j (hj.trans_le ht) x y)) h₁sum

/-- The jth coefficient of a reduced fraction at infinity. -/
def fareyCoordinate {K : Type*} [Field K] {d : ℕ} (u : FareyPair K d) (j : ℕ) : K :=
  PowerSeries.coeff (j+1) (reciprocalSeries d u.val.1 u.val.2)

/-- Three successive eliminations, keeping the exact marginal constants. -/
theorem polynomial_large_sieve_three {K₁ K₂ K₃ : Type*}
    [Field K₁] [Fintype K₁] [Field K₂] [Fintype K₂] [Field K₃] [Fintype K₃]
    (d₁ d₂ d₃ t₁ t₂ t₃ : ℕ) (ht₁ : t₁ ≤ t₂) (ht₂ : t₂ ≤ t₃)
    (h₁ : t₁ ≤ 2*d₁) (h₂ : t₂ ≤ 2*d₂) (h₃ : t₃ ≤ 2*d₃)
    (w : ℕ → K₁ → K₂ → K₃ → ℝ)
    (hw : ∀ j < t₃, ∀ x y z, 0 ≤ w j x y z)
    {B₁ B₂ B₃ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (h₃sum : ∀ j, t₂ ≤ j → j < t₃ → ∀ x y, ∑ z, w j x y z ≤ B₃)
    (h₂sum : ∀ j, t₁ ≤ j → j < t₂ → ∀ x, ∑ y, ∑ z, w j x y z ≤ B₂)
    (h₁sum : ∀ j < t₁, ∑ x, ∑ y, ∑ z, w j x y z ≤ B₁) :
    (∑ u : FareyPair K₁ d₁, ∑ v : FareyPair K₂ d₂, ∑ z : FareyPair K₃ d₃,
      ∏ j ∈ range t₃, w j (fareyCoordinate u j) (fareyCoordinate v j) (fareyCoordinate z j)) ≤
      ((Fintype.card K₃ : ℝ)^(2*d₃-t₃) * B₃^(t₃-t₂)) *
        (((Fintype.card K₂ : ℝ)^(2*d₂-t₂) * B₂^(t₂-t₁)) *
          ((Fintype.card K₁ : ℝ)^(2*d₁-t₁) * B₁^t₁)) := by
  have he := largeSieve_eliminate d₃ t₂ t₃ ht₂ h₃
    (fun (a : FareyPair K₁ d₁ × FareyPair K₂ d₂) j z =>
      w j (fareyCoordinate a.1 j) (fareyCoordinate a.2 j) z)
    (fun _ j hj z => hw j hj _ _ z) (fun _ j hj hj' => h₃sum j hj hj' _ _)
  simp only [Fintype.sum_prod_type] at he
  apply le_trans he
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hB₃ _))
  exact polynomial_large_sieve_two d₁ d₂ t₁ t₂ ht₁ h₁ h₂
    (fun j x y => ∑ z, w j x y z)
    (fun j hj x y => sum_nonneg (fun z _ => hw j (hj.trans_le ht₂) x y z))
    hB₂ h₂sum h₁sum

/-- Four-field iteration: the finite weighted estimate used by the four-prime method. -/
theorem polynomial_large_sieve_four {K₁ K₂ K₃ K₄ : Type*}
    [Field K₁] [Fintype K₁] [Field K₂] [Fintype K₂]
    [Field K₃] [Fintype K₃] [Field K₄] [Fintype K₄]
    (d₁ d₂ d₃ d₄ t₁ t₂ t₃ t₄ : ℕ)
    (ht₁ : t₁ ≤ t₂) (ht₂ : t₂ ≤ t₃) (ht₃ : t₃ ≤ t₄)
    (h₁ : t₁ ≤ 2*d₁) (h₂ : t₂ ≤ 2*d₂) (h₃ : t₃ ≤ 2*d₃) (h₄ : t₄ ≤ 2*d₄)
    (w : ℕ → K₁ → K₂ → K₃ → K₄ → ℝ)
    (hw : ∀ j < t₄, ∀ a b c e, 0 ≤ w j a b c e)
    {B₁ B₂ B₃ B₄ : ℝ} (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (hB₄ : 0 ≤ B₄)
    (h₄sum : ∀ j, t₃ ≤ j → j < t₄ → ∀ a b c, ∑ e, w j a b c e ≤ B₄)
    (h₃sum : ∀ j, t₂ ≤ j → j < t₃ → ∀ a b, ∑ c, ∑ e, w j a b c e ≤ B₃)
    (h₂sum : ∀ j, t₁ ≤ j → j < t₂ → ∀ a, ∑ b, ∑ c, ∑ e, w j a b c e ≤ B₂)
    (h₁sum : ∀ j < t₁, ∑ a, ∑ b, ∑ c, ∑ e, w j a b c e ≤ B₁) :
    (∑ u : FareyPair K₁ d₁, ∑ v : FareyPair K₂ d₂,
      ∑ z : FareyPair K₃ d₃, ∑ e : FareyPair K₄ d₄, ∏ j ∈ range t₄,
        w j (fareyCoordinate u j) (fareyCoordinate v j)
          (fareyCoordinate z j) (fareyCoordinate e j)) ≤
      ((Fintype.card K₄ : ℝ)^(2*d₄-t₄) * B₄^(t₄-t₃)) *
        (((Fintype.card K₃ : ℝ)^(2*d₃-t₃) * B₃^(t₃-t₂)) *
          (((Fintype.card K₂ : ℝ)^(2*d₂-t₂) * B₂^(t₂-t₁)) *
            ((Fintype.card K₁ : ℝ)^(2*d₁-t₁) * B₁^t₁))) := by
  have he := largeSieve_eliminate d₄ t₃ t₄ ht₃ h₄
    (fun (a : FareyPair K₁ d₁ × (FareyPair K₂ d₂ × FareyPair K₃ d₃)) j e =>
      w j (fareyCoordinate a.1 j) (fareyCoordinate a.2.1 j) (fareyCoordinate a.2.2 j) e)
    (fun _ j hj e => hw j hj _ _ _ e) (fun _ j hj hj' => h₄sum j hj hj' _ _ _)
  simp only [Fintype.sum_prod_type] at he
  apply le_trans he
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hB₄ _))
  exact polynomial_large_sieve_three d₁ d₂ d₃ t₁ t₂ t₃ ht₁ ht₂ h₁ h₂ h₃
    (fun j a b c => ∑ e, w j a b c e)
    (fun j hj a b c => sum_nonneg (fun e _ => hw j (hj.trans_le ht₃) a b c e))
    hB₂ hB₃ h₃sum h₂sum h₁sum

end TaylorGalois.RandomPolynomial
