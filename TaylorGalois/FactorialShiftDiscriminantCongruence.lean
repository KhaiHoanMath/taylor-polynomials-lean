import TaylorGalois.FactorialShiftDiscriminantRows

/-! # The leading residue of a tame Eisenstein discriminant

For a monic polynomial `f = X^(m+1) + C t*B`, the discriminant has a
factor `t^m`. Modulo `t`, the remaining factor is exactly
`(-1)^((m+1)*m/2) * (m+1)^(m+1) * B(0)^m`, whenever the degree is
invertible in the residue field. The quotient is constructed from a
normalized Sylvester determinant; no division or discriminant formula
is assumed.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial Matrix Finset
open scoped Classical

theorem discr_monic_eisenstein_residue {R K : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (t : R) (B f : R[X]) (m : ℕ)
    (hf : f.Monic) (hdeg : f.natDegree = m+1)
    (hshape : f = X^(m+1)+C t*B) (ht : φ t = 0) (hd : (m+1:K) ≠ 0) :
    ∃ u : R, f.discr = t^m*u ∧
      φ u = (-1:K)^((m+1)*m/2)*(m+1:K)^(m+1)*(φ (B.coeff 0))^m := by
  let E := discriminantDividedMatrix f B m
  let sign : R := (-1)^((m+1)*m/2)
  have hpar : (-1:R)^(m*(m+1)) = 1 :=
    (even_iff_two_dvd.mpr (Nat.two_dvd_mul_add_one m)).neg_one_pow
  have hsq : sign*sign = 1 := by
    dsimp only [sign]
    rw [← sq,← pow_mul,Nat.mul_comm _ 2,pow_mul]
    simp
  have hres : (discriminantSylvester f m).det = sign*f.discr := by
    have hD := resultant_deriv (f:=f)
      (natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega))
    rw [hdeg,Nat.add_sub_cancel,hf.leadingCoeff,mul_one] at hD
    calc
      _ = resultant f.derivative f m (m+1) :=
        Matrix.det_submatrix_equiv_self finSumFinEquiv _
      _ = (-1:R)^(m*(m+1))*resultant f f.derivative (m+1) m :=
        resultant_comm _ _ _ _
      _ = sign*f.discr := by rw [hpar,one_mul,hD]
  have hrows : (discriminantSylvester f m).det = t^m*E.det := by
    change (discriminantSylvester f m).det = t^m*(discriminantDividedMatrix f B m).det
    rw [hshape,discriminantSylvester_factor_rows,Matrix.det_mul_column]
    simp [Fintype.prod_sum_type]
  refine ⟨sign*E.det, ?_, ?_⟩
  · calc
      f.discr = sign*(sign*f.discr) := by rw [← mul_assoc,hsq,one_mul]
      _ = sign*(t^m*E.det) := by rw [←hres,hrows]
      _ = t^m*(sign*E.det) := by ring
  · have hfbar : f.map φ = X^(m+1) := by rw [hshape]; simp [ht]
    rw [map_mul]
    change φ sign * φ (discriminantDividedMatrix f B m).det = _
    rw [RingHom.map_det,← discriminantDividedMatrix_map,hfbar,
      discriminantDividedMatrix_monomial_det _ _ hd]
    simp only [sign,map_pow,map_neg,map_one,coeff_map]
    ring

end TaylorGalois.Mittag
