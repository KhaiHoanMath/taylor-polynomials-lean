import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The residue determinant in the tame discriminant calculation

After the ramified rows have been divided by the uniformizer, the
Sylvester matrix has an invertible scalar lower-right block. Its Schur
complement is lower triangular. This file proves the determinant step
independently of any valued-field or polynomial assumptions.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Matrix Finset
open scoped Classical

def discriminantBoundaryShift (K : Type*) [Zero K] [One K] (m : ℕ) :
    Matrix (Fin (m+1)) (Fin m) K := fun i j => if i = j.succ then 1 else 0

theorem det_sylvester_boundary {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin m) (Fin (m+1)) K)
    (c : K) (hc : c ≠ 0) (hA : A.IsLowerTriangular)
    (hB : ∀ i j, i.val < j.val → B i j = 0) :
    (Matrix.fromBlocks A B (discriminantBoundaryShift K m) (c • (1 : Matrix (Fin (m+1)) _ K))).det =
      c^(m+1) * ∏ i, A i i := by
  let C := discriminantBoundaryShift K m
  have hBC (i j : Fin m) (hij : i ≤ j) : (B*(c⁻¹ • C)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j.succ
    · subst k
      rw [hB i j.succ (by exact Nat.lt_succ_of_le hij)]
      simp
    · simp [C,discriminantBoundaryShift,hk]
  have hlow : (A-B*(c⁻¹ • C)).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    rw [Matrix.sub_apply,hA hij,hBC i j hij.le,sub_self]
  have hdet : (A-B*(c⁻¹ • C)).det = ∏ i, A i i := by
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    apply Finset.prod_congr rfl
    intro i _
    rw [Matrix.sub_apply,hBC i i le_rfl,sub_zero]
  let v : Fin m ⊕ Fin (m+1) → K := Sum.elim (fun _ => 1) (fun _ => c)
  have he : Matrix.fromBlocks A B C (c • (1 : Matrix (Fin (m+1)) _ K)) =
      Matrix.of (fun i j => v i * (Matrix.fromBlocks A B (c⁻¹ • C) 1) i j) := by
    ext i j
    cases i <;> cases j <;> simp [v,Matrix.smul_apply,hc]
  change (Matrix.fromBlocks A B C (c • (1 : Matrix (Fin (m+1)) _ K))).det = _
  rw [he,Matrix.det_mul_column,Matrix.det_fromBlocks_one₂₂,hdet]
  congr 1
  simp [v,Fintype.prod_sum_type]

end TaylorGalois.Mittag
