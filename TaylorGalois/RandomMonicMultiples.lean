import TaylorGalois.RandomReducedFractions
import TaylorGalois.RandomBonferroni

/-!
# Exact counting of monic multiples over a finite field

Multiplication by a fixed monic polynomial identifies its monic multiples
of degree `j` with all monic polynomials of the complementary degree.
Consequently divisibility has exactly its reciprocal-norm probability in
the uniform distribution, with no discrepancy term.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

variable {K : Type*} [Field K]

def monicMultipleEquiv {D : K[X]} (hD : D.Monic) {j : ℕ} (hj : D.natDegree ≤ j) :
    MonicDegree K (j-D.natDegree) ≃ {R : MonicDegree K j // D ∣ R.val} where
  toFun Q := ⟨⟨D*Q.val,hD.mul Q.property.1,by
    rw [natDegree_mul hD.ne_zero Q.property.1.ne_zero,Q.property.2]
    omega⟩,dvd_mul_right _ _⟩
  invFun R := by
    let Q := R.val.val/D
    have he : D*Q = R.val.val := EuclideanDomain.mul_div_cancel' hD.ne_zero R.property
    have hm : Q.Monic := hD.of_mul_monic_left (he.symm ▸ R.val.property.1)
    have hd : D.natDegree+Q.natDegree = j := by
      rw [← natDegree_mul hD.ne_zero hm.ne_zero,he,R.val.property.2]
    exact ⟨Q,hm,by omega⟩
  left_inv Q := by
    apply Subtype.ext
    apply mul_left_cancel₀ hD.ne_zero
    exact EuclideanDomain.mul_div_cancel' hD.ne_zero (dvd_mul_right _ _)
  right_inv R := by
    apply Subtype.ext
    apply Subtype.ext
    exact EuclideanDomain.mul_div_cancel' hD.ne_zero R.property

theorem card_monic_multiples [Fintype K] {D : K[X]} (hD : D.Monic)
    {j : ℕ} (hj : D.natDegree ≤ j) :
    Fintype.card {R : MonicDegree K j // D ∣ R.val} = Fintype.card K^(j-D.natDegree) := by
  rw [← Fintype.card_congr (monicMultipleEquiv hD hj),card_monicDegree]

theorem card_monic_multiples_eq_zero [Fintype K] {D : K[X]} (_hD : D.Monic)
    {j : ℕ} (hj : j < D.natDegree) :
    Fintype.card {R : MonicDegree K j // D ∣ R.val} = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun R => hj.not_ge (R.val.property.2 ▸ natDegree_le_of_dvd R.property R.val.property.1.ne_zero)⟩

theorem sum_monic_multiples_reciprocal [Fintype K] {D : K[X]} (hD : D.Monic)
    {j : ℕ} (hj : D.natDegree ≤ j) :
    (∑ R : MonicDegree K j with D ∣ R.val, (Fintype.card K : ℝ)⁻¹^j) =
      (Fintype.card K : ℝ)⁻¹^D.natDegree := by
  have hc : ((univ : Finset (MonicDegree K j)).filter fun R => D ∣ R.val).card =
      Fintype.card K^(j-D.natDegree) := by
    rw [← Fintype.card_subtype]
    exact card_monic_multiples hD hj
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow]
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : ((Fintype.card K : ℝ)⁻¹)^j =
      ((Fintype.card K : ℝ)⁻¹)^(j-D.natDegree) * ((Fintype.card K : ℝ)⁻¹)^D.natDegree := by
    rw [← pow_add,Nat.sub_add_cancel hj]
  rw [he,← mul_assoc,← mul_pow,mul_inv_cancel₀ hq,one_pow,one_mul]

theorem uniform_monic_divisor_mass [Fintype K] {D : K[X]} (hD : D.Monic)
    {j : ℕ} (hj : D.natDegree ≤ j) :
    eventMass (fun _R : MonicDegree K j => (Fintype.card K : ℝ)⁻¹^j)
      (fun R => D ∣ R.val) = (Fintype.card K : ℝ)⁻¹^D.natDegree := by
  unfold eventMass
  rw [← sum_filter]
  exact sum_monic_multiples_reciprocal hD hj

end TaylorGalois.RandomPolynomial
