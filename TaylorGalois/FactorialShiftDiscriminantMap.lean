import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Monic discriminants under reduction

Monicity preserves degree even when the coefficient homomorphism is not
injective. Consequently the discriminant commutes with reduction to a
residue field, including degree zero.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial

theorem monic_discr_map {R K : Type*} [CommRing R] [Nontrivial R]
    [CommRing K] [IsDomain K] (φ : R →+* K) {f : R[X]} (hf : f.Monic) :
    (f.map φ).discr = φ f.discr := by
  by_cases hn : f.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero hn,Polynomial.map_C,discr_C,discr_C,map_one]
  have hn' : 0<f.natDegree := Nat.pos_of_ne_zero hn
  have hm : (f.map φ).natDegree=f.natDegree := hf.natDegree_map φ
  have h₁ := resultant_deriv (f:=f) (natDegree_pos_iff_degree_pos.mp hn')
  have h₂ := resultant_deriv (f:=f.map φ)
    (natDegree_pos_iff_degree_pos.mp (hm ▸ hn'))
  rw [hm,derivative_map,resultant_map_map,(hf.map φ).leadingCoeff,mul_one] at h₂
  rw [hf.leadingCoeff,mul_one] at h₁
  have he := h₂.symm.trans (congrArg φ h₁)
  simp only [map_mul,map_pow,map_neg,map_one] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he

end TaylorGalois.Mittag
