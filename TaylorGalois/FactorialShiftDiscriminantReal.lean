import TaylorGalois.FactorialShiftDiscriminantSign

/-! # The complete real sign of shifted exponential discriminants -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open Polynomial Equiv Equiv.Perm
open scoped Classical
attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

private theorem map_vandermonde_conj {n : ℕ} (v : Fin n → ℂ)
    (τ : Equiv.Perm (Fin n)) (hγ : ∀ i, star (v i) = v (τ i)) :
    star (Matrix.vandermonde v).det =
      (Equiv.Perm.sign τ : ℤ) * (Matrix.vandermonde v).det := by
  rw [← Matrix.det_permute]
  have he : Complex.conjAe.toRingEquiv.toRingHom.mapMatrix (Matrix.vandermonde v) =
      (Matrix.vandermonde v).submatrix τ id := by
    ext i k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
      Matrix.submatrix_apply, map_pow, id_eq]
    exact congrArg (fun z : ℂ => z^k.val) (hγ i)
  exact (RingHom.map_det _ _).trans (congrArg Matrix.det he)

theorem shifted_discr_ne_zero (s : ℕ) {n : ℕ} (hn : 0 < n)
    (hsep : (shiftedExpSection s n).Separable) :
    (shiftedExpSection s n).discr ≠ 0 := by
  let f := shiftedExpSection s n
  have hd : f.natDegree = n := sectionPoly_degree_of_top (by norm_num)
  have hc : Fintype.card (f.rootSet ℂ) = n :=
    (card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)).trans hd
  let e : Fin n ≃ f.rootSet ℂ := (Fintype.equivFinOfCardEq hc).symm
  let v : Fin n → ℂ := fun j => (e j).val
  have hD := Sign.map_discr_eq_vandermonde (algebraMap ℚ ℂ) f hd hn v
    (DiscriminantTransport.root_factorization hsep (IsAlgClosed.splits _) e)
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (by rwa [hd])
  have hlead : algebraMap ℚ ℂ f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ ℂ).injective).mpr (leadingCoeff_ne_zero.mpr hf0)
  have hδ : (algebraMap ℚ ℂ f.leadingCoeff)^(n-1) * (Matrix.vandermonde v).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hlead)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective))
  intro h
  change f.discr = 0 at h
  rw [h,map_zero] at hD
  exact (pow_ne_zero 2 hδ) hD.symm


theorem shifted_real_discr_square_of_conj_even (s : ℕ) {n : ℕ} (hn : 0 < n)
    (hsep : (shiftedExpSection s n).Separable)
    (hsign : (-1 : ℤˣ)^(n/2) = 1) :
    IsSquare ((shiftedExpSection s n).discr : ℝ) := by
  let f := shiftedExpSection s n
  have hd : f.natDegree = n := sectionPoly_degree_of_top (by norm_num)
  have hc : Fintype.card (f.rootSet ℂ) = n :=
    (card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)).trans hd
  let e : Fin n ≃ f.rootSet ℂ := (Fintype.equivFinOfCardEq hc).symm
  let v : Fin n → ℂ := fun j => (e j).val
  let δ : ℂ := (algebraMap ℚ ℂ f.leadingCoeff)^(n-1) * (Matrix.vandermonde v).det
  have hD : algebraMap ℚ ℂ f.discr = δ^2 :=
    Sign.map_discr_eq_vandermonde (algebraMap ℚ ℂ) f hd hn v
      (DiscriminantTransport.root_factorization hsep (IsAlgClosed.splits _) e)
  have hconj (i : Fin n) : star (v i) =
      v ((e.symm.permCongr (shiftedConjugation s n)) i) := by
    simpa [v, shiftedConjugation, Equiv.permCongr_apply] using
      (Gal.galActionHom_restrict f ℂ (Complex.conjAe.restrictScalars ℚ) (e i)).symm
  have hfix : star δ = δ := by
    dsimp only [δ]
    rw [star_mul, star_pow, map_vandermonde_conj v _ hconj,
      sign_permCongr, shiftedConjugation_sign s n hsep, hsign]
    simp [mul_comm]
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hfix
  refine ⟨r, ?_⟩
  apply Complex.ofReal_injective
  simpa [f] using
    (hD.trans (show δ^2=(r:ℂ)*(r:ℂ) by rw [hr,sq]))

theorem shifted_real_discr_square_iff (s : ℕ) {n : ℕ} (hn : 0 < n)
    (hsep : (shiftedExpSection s n).Separable) :
    IsSquare ((shiftedExpSection s n).discr : ℝ) ↔
      (-1 : ℤˣ)^(n/2) = 1 := by
  constructor
  · intro hsq
    by_cases he : Even (n/2)
    · exact he.neg_one_pow
    · have ho : Odd (n/2) := Nat.not_even_iff_odd.mp he
      have hm : n%4=2 ∨ n%4=3 := by
        have := Nat.odd_iff.mp ho
        omega
      have hneg := shifted_discr_neg_of_two_three_mod_four s hm hsep
      have hnneg := Real.isSquare_iff.mp hsq
      have : ¬(0:ℝ)≤(shiftedExpSection s n).discr := by exact_mod_cast not_le.mpr hneg
      exact False.elim (this hnneg)
  · exact shifted_real_discr_square_of_conj_even s hn hsep

theorem shifted_discr_pos_of_zero_one_mod_four (s : ℕ) {n : ℕ}
    (hn : n%4=0 ∨ n%4=1) (hnpos : 0<n)
    (hsep : (shiftedExpSection s n).Separable) :
    0 < (shiftedExpSection s n).discr := by
  have he : Even (n/2) := Nat.even_iff.mpr (by omega)
  have hsq := shifted_real_discr_square_of_conj_even s hnpos hsep he.neg_one_pow
  have hnonneg : 0 ≤ (shiftedExpSection s n).discr := by
    exact_mod_cast Real.isSquare_iff.mp hsq
  exact lt_of_le_of_ne hnonneg (Ne.symm (shifted_discr_ne_zero s hnpos hsep))

end TaylorGalois.Mittag
