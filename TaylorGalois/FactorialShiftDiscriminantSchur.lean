import TaylorGalois.FactorialShiftDiscriminantMap
import TaylorGalois.FactorialShiftGaloisReduction
import TaylorGalois.ExponentialDiscriminant

/-! # The ordinary monic exponential discriminant in residue characteristic

The rational Schur formula first descends to the integral monic polynomial,
then maps to any domain. In particular it applies to the ordinary factor
of the shifted section modulo a prime, including its constant-degree case.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial SchurTruncatedExponential

private theorem schG_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (n : ℕ) : (schG A n).map φ = schG B n := by
  ext j
  simp only [coeff_map,schG_coeff_desc]
  split_ifs
  · exact map_natCast φ _
  · exact map_zero φ

theorem schG_discr_int (n : ℕ) :
    (schG ℤ n).discr = (-1:ℤ)^(n*(n-1)/2)*(n.factorial:ℤ)^n := by
  by_cases hn : n=0
  · subst n
    simpa [schG] using (Polynomial.discr_C (1:ℤ))
  have hQ : (schG ℚ n).discr = (-1:ℚ)^(n*(n-1)/2)*(n.factorial:ℚ)^n := by
    rw [sch_G_eq_truncatedExp]
    simpa only [Exponential.sectionQ,Exponential.squareClass] using
      Exponential.monic_section_discr (n:=n) (by omega)
  apply Int.cast_injective (α:=ℚ)
  change (Int.castRingHom ℚ) (schG ℤ n).discr = _
  rw [← monic_discr_map (Int.castRingHom ℚ) (schG_monic ℤ n),schG_map,hQ]
  norm_cast

theorem schG_discr (K : Type*) [CommRing K] [IsDomain K] (n : ℕ) :
    (schG K n).discr = (-1:K)^(n*(n-1)/2)*(n.factorial:K)^n := by
  rw [← schG_map (Int.castRingHom K) n,
    monic_discr_map (Int.castRingHom K) (schG_monic ℤ n),schG_discr_int]
  simp

end TaylorGalois.Mittag
