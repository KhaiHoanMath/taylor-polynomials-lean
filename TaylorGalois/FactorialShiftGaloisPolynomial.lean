import TaylorGalois.FactorialShiftDensity

/-!
# The integral monic polynomial for a shifted exponential section

Multiplying the degree-n section by (n+s)! gives integer coefficients.
Writing them as descending factorials avoids division in positive
characteristic and makes the reduction at every prime transparent.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Finset
open scoped BigOperators Classical

def shiftedExpIntegral (s n : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n+1), monomial j ((n+s).descFactorial (n-j) : ℤ)

theorem shiftedExpIntegral_coeff (s n j : ℕ) :
    (shiftedExpIntegral s n).coeff j =
      if j ≤ n then ((n+s).descFactorial (n-j) : ℤ) else 0 := by
  simp [shiftedExpIntegral,finsetSum_coeff,coeff_monomial,mem_range]

theorem shiftedExpIntegral_coeff_pos (s n : ℕ) {j : ℕ} (hj : j ≤ n) :
    0 < (shiftedExpIntegral s n).coeff j := by
  rw [shiftedExpIntegral_coeff,if_pos hj]
  exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : n-j ≤ n+s))

theorem shiftedExpIntegral_natDegree_le (s n : ℕ) :
    (shiftedExpIntegral s n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [shiftedExpIntegral_coeff,if_neg (by omega)]

theorem shiftedExpIntegral_monic (s n : ℕ) : (shiftedExpIntegral s n).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n (shiftedExpIntegral_natDegree_le s n)
    (by simp [shiftedExpIntegral_coeff])

theorem shiftedExpIntegral_natDegree (s n : ℕ) :
    (shiftedExpIntegral s n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (shiftedExpIntegral_natDegree_le s n)
    (by simp [shiftedExpIntegral_coeff])

theorem shiftedExpIntegral_map_coeff (R : Type*) [CommRing R] (s n j : ℕ) :
    ((shiftedExpIntegral s n).map (Int.castRingHom R)).coeff j =
      if j ≤ n then ((n+s).descFactorial (n-j) : R) else 0 := by
  rw [coeff_map,shiftedExpIntegral_coeff]
  split_ifs <;> simp

theorem shiftedExpIntegral_map_monic (R : Type*) [CommRing R] (s n : ℕ) :
    ((shiftedExpIntegral s n).map (Int.castRingHom R)).Monic :=
  (shiftedExpIntegral_monic s n).map _

theorem shiftedExpIntegral_map_natDegree (R : Type*) [CommRing R] [Nontrivial R]
    (s n : ℕ) : ((shiftedExpIntegral s n).map (Int.castRingHom R)).natDegree = n := by
  rw [(shiftedExpIntegral_monic s n).natDegree_map,shiftedExpIntegral_natDegree]

/-- Exact scaling over the rationals, with no condition on the shift
or the degree. In particular the multiplying constant is nonzero. -/
theorem shiftedExpIntegral_map_rat (s n : ℕ) :
    (shiftedExpIntegral s n).map (Int.castRingHom ℚ) =
      C ((n+s).factorial : ℚ) * shiftedExpSection s n := by
  ext j
  rw [shiftedExpIntegral_map_coeff,coeff_C_mul,shiftedExpSection,sectionPoly_coeff]
  simp only [one_mul,Int.cast_one]
  by_cases hj : j ≤ n
  · rw [if_pos hj,if_pos hj,mul_one_div]
    have hfact : ((j+s).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j+s)
    rw [eq_div_iff hfact,mul_comm]
    have hh := Nat.factorial_mul_descFactorial (n := n+s) (k := n-j) (by omega)
    rw [show n+s-(n-j) = j+s by omega] at hh
    exact_mod_cast hh
  · simp only [if_neg hj,mul_zero]

end TaylorGalois.Mittag
