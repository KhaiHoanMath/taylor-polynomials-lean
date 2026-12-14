import TaylorGalois.FactorialShiftDiscriminantCongruence
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-! # The unit residue of a tame Eisenstein discriminant

The normalized determinant congruence applies to every monic Eisenstein
polynomial over the p-adic integers. Its surviving constant coefficient
is nonzero in the residue field, and the normalized discriminant is a unit.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial IsLocalRing

private theorem padic_eisenstein_shape {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} (hf : f.Monic) (he : f.IsEisensteinAt (maximalIdeal ℤ_[p]))
    {m : ℕ} (hdeg : f.natDegree=m+1) :
    ∃ B : ℤ_[p][X], f=X^(m+1)+C (p:ℤ_[p])*B ∧ PadicInt.toZMod (B.coeff 0) ≠ 0 := by
  have hdiv : C (p:ℤ_[p]) ∣ f-X^(m+1) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
      coeff_sub,coeff_X_pow]
    by_cases hj : j=m+1
    · subst j
      rw [if_pos rfl,←hdeg,coeff_natDegree,hf.leadingCoeff,sub_self]
      exact Ideal.zero_mem _
    · rw [if_neg hj,sub_zero]
      exact he.coeff_mem (by omega)
  obtain ⟨B,hB⟩ := hdiv
  have hshape : f=X^(m+1)+C (p:ℤ_[p])*B := by rw [←hB]; abel
  have hconstant : f.coeff 0=(p:ℤ_[p])*B.coeff 0 := by
    rw [hshape,coeff_add,coeff_C_mul,coeff_X_pow,if_neg (by omega),zero_add]
  refine ⟨B,hshape,?_⟩
  intro hb
  have hbmem : B.coeff 0 ∈ maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker]
    exact hb
  apply he.notMem
  rw [hconstant,pow_two]
  apply Ideal.mul_mem_mul _ hbmem
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

theorem padic_eisenstein_discr_residue {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p][X]} (hf : f.Monic) (he : f.IsEisensteinAt (maximalIdeal ℤ_[p]))
    {m : ℕ} (hdeg : f.natDegree=m+1) (hd : (m+1:ZMod p) ≠ 0) :
    ∃ (u : ℤ_[p]) (b : ZMod p), f.discr=(p:ℤ_[p])^m*u ∧
      PadicInt.toZMod u=(-1:ZMod p)^((m+1)*m/2)*(m+1:ZMod p)^(m+1)*b^m ∧
      b ≠ 0 ∧ IsUnit u := by
  obtain ⟨B,hshape,hb⟩ := padic_eisenstein_shape hf he hdeg
  obtain ⟨u,hu,hres⟩ := discr_monic_eisenstein_residue PadicInt.toZMod (p:ℤ_[p])
    B f m hf hdeg hshape (by simp) hd
  refine ⟨u,PadicInt.toZMod (B.coeff 0),hu,hres,hb,?_⟩
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← PadicInt.ker_toZMod,RingHom.mem_ker,hres]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ hd)) (pow_ne_zero _ hb)

/-- A square root in Q_p of a p-adic integer is itself a p-adic integer. -/
theorem padicInt_isSquare_of_coe {p : ℕ} [Fact p.Prime] {u : ℤ_[p]}
    (hu : IsSquare (u:ℚ_[p])) : IsSquare u := by
  obtain ⟨x,hx⟩ := hu
  have hnorm : ‖x‖ ≤ 1 := by
    have h := u.2
    rw [hx,norm_mul] at h
    nlinarith [norm_nonneg x]
  refine ⟨⟨x,hnorm⟩,?_⟩
  apply Subtype.ext
  exact hx

end TaylorGalois.Mittag
