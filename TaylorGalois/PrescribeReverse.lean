import TaylorGalois.PrescribeRows

/-!
# From reversed roots to factors of the original sections
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

variable {a b : ℕ → ℚ} {n r : ℕ}

theorem reverse_row (ha : a r ≠ 0) (d : ℕ) :
    (row a r d + C (a (r+d))).reverse = segment a r d := by
  induction d with
  | zero => simp [row,segment]
  | succ d ih =>
    rw [reverse_add_C,row_degree ha,row,reverse_mul_X,ih,C_mul_X_pow_eq_monomial]
    simp only [segment,sum_range_succ _ (d+1)]

theorem reflected_row (ha : a 0 ≠ 0) {u : ℕ} (hu : 0 < u) (n : ℕ) :
    -(row a 0 (n+1)).eval (-(u:ℚ)⁻¹) = reflected a n u * (u:ℚ)⁻¹ := by
  have hn : (u:ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  let : Invertible (-(u:ℚ)⁻¹) := invertibleOfNonzero (neg_ne_zero.mpr (inv_ne_zero hn))
  have he := eval₂_reverse_mul_pow (RingHom.id ℚ) (-(u:ℚ)⁻¹) (row a 0 n + C (a (0+n)))
  rw [invOf_eq_inv,inv_neg,inv_inv,eval₂_id,eval₂_id,reverse_row ha,
    natDegree_add_C,row_degree ha,← reflected_eval a n hu] at he
  rw [row,eval_mul,eval_X,← he,← inv_neg,inv_pow,mul_inv_cancel_right₀
    (pow_ne_zero _ (neg_ne_zero.mpr hn))]
  ring

private theorem reverse_degree {P : ℚ[X]} (h : P.coeff 0 ≠ 0) :
    P.reverse.natDegree = P.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (reverse_natDegree_le P)
  rwa [coeff_reverse,revAt_le le_rfl,Nat.sub_self]

private theorem unit_of_reverse_unit {P : ℚ[X]} (h : P.coeff 0 ≠ 0) (hu : IsUnit P.reverse) :
    IsUnit P := by
  have hp : P ≠ 0 := fun e => h (by rw [e,coeff_zero])
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree hp]
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree (reverse_eq_zero.not.mpr hp),reverse_degree h] at hu
  exact hu

theorem irreducible_reverse {P : ℚ[X]} (hir : Irreducible P) (h : P.coeff 0 ≠ 0) :
    Irreducible P.reverse := by
  refine ⟨fun hu => hir.not_isUnit (unit_of_reverse_unit h hu),?_⟩
  intro A B he
  have hh : (A*B).reverse = P := by
    rw [← he,reverse,reverse_degree h,reverse,reflect_reflect]
  have hn : A.coeff 0 * B.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero,← he,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hir.ne_zero
  rw [reverse_mul_of_domain] at hh
  exact (hir.isUnit_or_isUnit hh.symm).imp
    (unit_of_reverse_unit (left_ne_zero_of_mul hn))
    (unit_of_reverse_unit (right_ne_zero_of_mul hn))

private theorem reverse_linear {x : ℚ} (hx : x ≠ 0) :
    (X - C (-x⁻¹)).reverse = C x⁻¹ * (X - C (-x)) := by
  rw [map_neg,sub_neg_eq_add,reverse_add_C,natDegree_X,pow_one,map_neg,sub_neg_eq_add,
    mul_add,← map_mul,inv_mul_cancel₀ hx,map_one]
  have h : (X:ℚ[X]).reverse = 1 := by rw [reverse,natDegree_X,reflect_one_X]
  rw [h,add_comm]

/-- A factorization in the original variable with exactly one
distinguished linear factor and an irreducible complement. -/
def Pointed (P : ℚ[X]) (u : ℕ) : Prop :=
  ∃ Q : ℚ[X], Irreducible Q ∧ P = Q * (X - C (-(u:ℚ)))

theorem pointed_reverse {P : ℚ[X]} (h : P.coeff 0 ≠ 0) {u : ℕ} (hu : 0 < u)
    {Q : ℚ[X]} (hir : Irreducible Q) (he : Q * (X - C (-(u:ℚ)⁻¹)) = P) :
    Pointed P.reverse u := by
  have hq : Q.coeff 0 ≠ 0 := by
    rw [← he,mul_coeff_zero] at h
    exact left_ne_zero_of_mul h
  have hn : (u:ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hc : IsUnit (C ((u:ℚ)⁻¹)) := (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)).map C
  refine ⟨Q.reverse * C ((u:ℚ)⁻¹),(irreducible_mul_isUnit hc).mpr (irreducible_reverse hir hq),?_⟩
  rw [← he,reverse_mul_of_domain,reverse_linear hn,mul_assoc]

/-- The translated polynomial at the pointed parameter gives the original
segment, with the linear factor restored for the full section. -/
theorem transfer_row {p k : ℕ} (hk : 0 < k)
    (ha : ∀ i < n+1, 0 < a i) (hr : r < n)
    (hab : ∀ i < n+1, b i = a i) (hb : b (n+1) ≠ 0)
    (ht : b (n+1) = reflected a n (k^p) * ((k^p:ℕ):ℚ)⁻¹)
    (hir : Irreducible (translated (row a r (n+1-r)) (row a 0 (n+1)) (r=0) p k)) :
    if r=0 then Pointed (trunc b (n+1)) (k^p) else Irreducible (segment b r (n+1-r)) := by
  have h₀ := (ha 0 (by omega)).ne'
  have h₁ := (ha r (by omega)).ne'
  have h₂ : b r ≠ 0 := by rwa [hab r (by omega)]
  have h₃ : 0 < k^p := pow_pos hk _
  have he := (reflected_row h₀ h₃ n).trans ht.symm
  rw [Nat.cast_pow,← inv_pow] at he
  let Q := translated (row a r (n+1-r)) (row a 0 (n+1)) (r=0) p (k:ℚ)
  let P := row b r (n+1-r) + C (b (n+1))
  have heq : Q * diagonal (r=0) (-((k:ℚ)⁻¹^p)) = P := by
    have hz : r = 0 → row a 0 (n+1) = row a r (n+1-r) := by
      rintro rfl
      simp
    unfold Q P
    rw [translated_mul hz,row_agree hab r _ (by omega),← he,map_neg,sub_eq_add_neg]
  have hz : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simpa [P,row_zero] using hb
  have hrev : P.reverse = segment b r (n+1-r) := by
    simpa only [show r+(n+1-r) = n+1 by omega,P] using reverse_row h₂ (n+1-r)
  split
  · next h =>
      rw [diagonal,if_pos h] at heq
      have hq : Pointed P.reverse (k^p) := pointed_reverse hz h₃ hir
        (by rw [Nat.cast_pow,← inv_pow]; exact heq)
      rw [hrev,h,Nat.sub_zero] at hq
      exact hq
  · next h =>
      rw [diagonal,if_neg h,mul_one] at heq
      rw [← hrev]
      exact irreducible_reverse (heq ▸ (show Irreducible Q from hir)) hz

end TaylorGalois.Prescription.Specialization
