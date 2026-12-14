import TaylorGalois.FactorialShiftGaloisPolynomial
import TaylorGalois.PrescribeDisjoint
import TaylorGalois.CatFrobTransfer

/-!
# Galois groups are unchanged by factorial normalization

The integral monic polynomial and the rational shifted section have the
same roots in the fixed algebraic closure. Their splitting-field orders
therefore agree. The order criteria transfer alternating containment and
full symmetry to the actual rational section.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Central Prescription Prescription.Specialization
open scoped Classical

theorem shifted_integral_galois_order (s n : ℕ) :
    Nat.card ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).Gal =
      Nat.card (shiftedExpSection s n).Gal := by
  rw [shiftedExpIntegral_map_rat, ← rootField_degree, ← rootField_degree]
  have hfact : ((n+s).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n+s)
  have hroot : (C ((n+s).factorial : ℚ) * shiftedExpSection s n).rootSet Qbar =
      (shiftedExpSection s n).rootSet Qbar := by
    simp only [Polynomial.rootSet, aroots_C_mul _ hfact]
  rw [rootField, rootField, hroot]

theorem shifted_alternating_of_integral {s n : ℕ}
    (hs : (shiftedExpSection s n).Separable) (hn : 5 ≤ n)
    (ha : alt ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)) ≤
      image ((shiftedExpIntegral s n).map (Int.castRingHom ℚ))) :
    alt (shiftedExpSection s n) ≤ image (shiftedExpSection s n) := by
  have hd : (shiftedExpSection s n).natDegree = n :=
    sectionPoly_degree_of_top (by norm_num)
  have hi : ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).Separable := by
    rw [shiftedExpIntegral_map_rat]
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (by exact_mod_cast Nat.factorial_ne_zero (n+s)))) hs
  apply (Transfer.alt_iff _ hs (by omega)).mpr
  have hh := (Transfer.alt_iff _ hi (by
    rw [shiftedExpIntegral_map_natDegree]; exact hn)).mp ha
  rw [hd]
  simpa only [shiftedExpIntegral_map_natDegree, shifted_integral_galois_order] using hh

theorem shifted_symmetric_of_integral {s n : ℕ}
    (hs : (shiftedExpSection s n).Separable)
    (ht : image ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)) = ⊤) :
    image (shiftedExpSection s n) = ⊤ := by
  have hd : (shiftedExpSection s n).natDegree = n :=
    sectionPoly_degree_of_top (by norm_num)
  have hi : ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).Separable := by
    rw [shiftedExpIntegral_map_rat]
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (by exact_mod_cast Nat.factorial_ne_zero (n+s)))) hs
  apply (Transfer.symmetric_iff _ hs).mpr
  have hh := (Transfer.symmetric_iff _ hi).mp ht
  rw [hd]
  simpa only [shiftedExpIntegral_map_natDegree, shifted_integral_galois_order] using hh

end TaylorGalois.Mittag
