import TaylorGalois.FactorialShiftGaloisPolynomial

/-! # Irreducibility is unchanged by the integral normalization -/

namespace TaylorGalois.Mittag
open Polynomial

theorem shifted_integral_irreducible_iff (s n : ℕ) :
    Irreducible ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)) ↔
      Irreducible (shiftedExpSection s n) := by
  rw [shiftedExpIntegral_map_rat]
  exact irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (by exact_mod_cast Nat.factorial_ne_zero (n+s))))

end TaylorGalois.Mittag
