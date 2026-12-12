import TaylorGalois.ReciprocalNumberField
import Mathlib.Data.Nat.Prime.Factorial

/-!
# All-degree consequences for the classical series of §4

The exponents r = 0 and r = 1 include the normalized inverse
tangent or hyperbolic tangent series and the normalized error function
series, with either choice of sign. The same argument treats every
nonnegative integral factorial exponent.
-/

namespace TaylorGalois.Reciprocal

/-- Rational multipliers for the two sign choices. -/
def signedFactorial (r : ℕ) (s : ℚ) (i : ℕ) : ℚ := s^i / (i.factorial : ℚ)^r

variable {s : ℚ} {n : ℕ}

theorem signedFactorial_ne (hs : s ≠ 0) (r i : ℕ) : signedFactorial r s i ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ (Nat.cast_ne_zero.mpr i.factorial_ne_zero))

theorem signedFactorial_unit (r : ℕ) (hs : s = 1 ∨ s = -1)
    {p i : ℕ} (hp : p.Prime) (hi : i < p) :
    padicValRat p (signedFactorial r s i) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs₁ : padicValRat p s = 0 := by rcases hs with rfl | rfl <;> simp
  have h₀ : ¬p ∣ i.factorial := mt hp.dvd_factorial.mp hi.not_ge
  rw [signedFactorial, padicValRat.div (pow_ne_zero i hs₀)
    (pow_ne_zero r (Nat.cast_ne_zero.mpr i.factorial_ne_zero)), padicValRat.pow,
    hs₁, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h₀]
  simp

/-- Every nonconstant section with coefficients
`s^i / ((2*i + 1) * (i!)^r)`, where `s = ±1`, is irreducible over ℚ. -/
theorem factorial_half_irreducible (hn : 1 ≤ n) (r : ℕ) (hs : s = 1 ∨ s = -1) :
    Irreducible (row 1 2 n (signedFactorial r s)) := by
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [← half_eq_row]
  exact half_irreducible hn (signedFactorial r s) (fun i _ => signedFactorial_ne hs₀ r i)
    (fun _ hp hpn _ hi => signedFactorial_unit r hs hp (lt_of_le_of_lt hi hpn))

theorem factorial_half_irreducible_field (K : Type*) [Field K] [NumberField K]
    (hn : 1 ≤ n) (hK : UnramifiedAbove K n) (r : ℕ) (hs : s = 1 ∨ s = -1) :
    Irreducible ((row 1 2 n (signedFactorial r s)).map (Rat.castHom K)) := by
  have hs₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [← half_map]
  exact half_irreducible_field K hn hK (signedFactorial r s) (fun i _ => signedFactorial_ne hs₀ r i)
    (fun _ hp hpn _ hi => signedFactorial_unit r hs hp (lt_of_le_of_lt hi hpn))

/-- The unweighted section Hₙ in Proposition on central-binomial irreducibility. -/
theorem H_irreducible (hn : 1 ≤ n) : Irreducible (row 1 2 n (fun _ => 1)) := by
  have e : signedFactorial 0 1 = (fun _ => 1) := by funext i; simp [signedFactorial]
  rw [← e]
  exact factorial_half_irreducible hn 0 (Or.inl rfl)

end TaylorGalois.Reciprocal
