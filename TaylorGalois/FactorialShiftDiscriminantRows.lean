import TaylorGalois.FactorialShiftDiscriminantMatrix
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! # The normalized Sylvester rows for an Eisenstein polynomial -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial Matrix Finset
open scoped Classical

variable {R : Type*} [CommRing R]

def discriminantSylvester (f : R[X]) (m : ℕ) :
    Matrix (Fin m ⊕ Fin (m+1)) (Fin m ⊕ Fin (m+1)) R :=
  (f.derivative.sylvester f m (m+1)).submatrix finSumFinEquiv finSumFinEquiv

theorem discriminantSylvester_top_left (f : R[X]) (m : ℕ) (i j : Fin m) :
    discriminantSylvester f m (.inl i) (.inl j) =
      if j.val ≤ i.val then f.coeff (i.val-j.val) else 0 := by
  have h : i.val ≤ j.val+(m+1) := by omega
  simp [discriminantSylvester,Polynomial.sylvester,Set.mem_Icc,h]

theorem discriminantSylvester_top_right (f : R[X]) (m : ℕ)
    (i : Fin m) (j : Fin (m+1)) :
    discriminantSylvester f m (.inl i) (.inr j) =
      if j.val ≤ i.val then f.derivative.coeff (i.val-j.val) else 0 := by
  have h : i.val ≤ j.val+m := by omega
  simp [discriminantSylvester,Polynomial.sylvester,Set.mem_Icc,h]

theorem discriminantSylvester_monomial_bottom_left (m : ℕ)
    (i : Fin (m+1)) (j : Fin m) :
    discriminantSylvester (X^(m+1) : R[X]) m (.inr i) (.inl j) =
      discriminantBoundaryShift R m i j := by
  simp only [discriminantSylvester,Matrix.submatrix_apply,finSumFinEquiv_apply_right,
    finSumFinEquiv_apply_left,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,
    Fin.val_natAdd,Set.mem_Icc,coeff_X_pow,discriminantBoundaryShift]
  split_ifs <;> simp_all only [Fin.ext_iff,Fin.val_succ] <;> omega

theorem discriminantSylvester_monomial_bottom_right (m : ℕ)
    (i j : Fin (m+1)) :
    discriminantSylvester (X^(m+1) : R[X]) m (.inr i) (.inr j) =
      ((m+1:R) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) R)) i j := by
  simp only [discriminantSylvester,Matrix.submatrix_apply,finSumFinEquiv_apply_right,
    Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right,Fin.val_natAdd,
    Set.mem_Icc,coeff_derivative,coeff_X_pow,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply]
  by_cases hij : i=j
  · subst j
    simp [Nat.add_comm]
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [if_neg hij,mul_zero]
    split_ifs <;> simp_all <;> omega

def discriminantDividedMatrix (f B : R[X]) (m : ℕ) :
    Matrix (Fin m ⊕ Fin (m+1)) (Fin m ⊕ Fin (m+1)) R := fun i j =>
  match i with
  | .inl i => discriminantSylvester B m (.inl i) j
  | .inr i => discriminantSylvester f m (.inr i) j

theorem discriminantSylvester_factor_rows (B : R[X]) (m : ℕ) (t : R) :
    discriminantSylvester (X^(m+1)+C t*B) m =
      Matrix.of (fun i j => (Sum.elim (fun _ : Fin m => t) (fun _ : Fin (m+1) => 1) i)*
        discriminantDividedMatrix (X^(m+1)+C t*B) B m i j) := by
  ext i j
  cases i with
  | inr i => simp [discriminantDividedMatrix]
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.of_apply,Sum.elim_inl,discriminantDividedMatrix,
        discriminantSylvester_top_left,coeff_add,coeff_C_mul,coeff_X_pow]
      have h : i.val-j.val ≠ m+1 := by omega
      split_ifs <;> simp_all
    | inr j =>
      simp only [Matrix.of_apply,Sum.elim_inl,discriminantDividedMatrix,
        discriminantSylvester_top_right,coeff_derivative,coeff_add,coeff_C_mul,coeff_X_pow]
      have h : i.val-j.val+1 ≠ m+1 := by omega
      split_ifs <;> simp_all [mul_assoc]

theorem discriminantSylvester_map {K : Type*} [CommRing K]
    (φ : R →+* K) (f : R[X]) (m : ℕ) :
    discriminantSylvester (f.map φ) m = φ.mapMatrix (discriminantSylvester f m) := by
  ext i j
  simp only [discriminantSylvester,Matrix.submatrix_apply,derivative_map,
    sylvester_map_map,RingHom.mapMatrix_apply,Matrix.map_apply]

theorem discriminantDividedMatrix_map {K : Type*} [CommRing K]
    (φ : R →+* K) (f B : R[X]) (m : ℕ) :
    discriminantDividedMatrix (f.map φ) (B.map φ) m =
      φ.mapMatrix (discriminantDividedMatrix f B m) := by
  ext i j
  cases i <;> simp only [discriminantDividedMatrix,discriminantSylvester_map,
    RingHom.mapMatrix_apply,Matrix.map_apply]

theorem discriminantDividedMatrix_monomial_det {K : Type*} [Field K]
    (B : K[X]) (m : ℕ) (hd : (m+1:K) ≠ 0) :
    (discriminantDividedMatrix (X^(m+1)) B m).det =
      (m+1:K)^(m+1)*(B.coeff 0)^m := by
  let A : Matrix (Fin m) (Fin m) K := fun i j => discriminantSylvester B m (.inl i) (.inl j)
  let T : Matrix (Fin m) (Fin (m+1)) K := fun i j => discriminantSylvester B m (.inl i) (.inr j)
  have hA : A.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp only [A,discriminantSylvester_top_left,if_neg (not_le.mpr hij)]
  have hT : ∀ i j, i.val < j.val → T i j = 0 := by
    intro i j hij
    simp only [T,discriminantSylvester_top_right,if_neg (not_le.mpr hij)]
  have he : discriminantDividedMatrix (X^(m+1)) B m =
      Matrix.fromBlocks A T (discriminantBoundaryShift K m)
        ((m+1:K) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) K)) := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inl j => exact discriminantSylvester_monomial_bottom_left m i j
      | inr j => exact discriminantSylvester_monomial_bottom_right m i j
  rw [he,det_sylvester_boundary A T (m+1:K) hd hA hT]
  congr 1
  simp [A,discriminantSylvester_top_left]

end TaylorGalois.Mittag
