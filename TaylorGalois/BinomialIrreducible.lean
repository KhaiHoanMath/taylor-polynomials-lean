import Mathlib.Data.Rat.Cast.Order
import TaylorGalois.BinomialGalois
import TaylorGalois.BinomialDiscriminant
import TaylorGalois.ReciprocalHalf

/-!
# Irreducibility of binomial sections over the rationals

The change of variables and the two-prime Newton argument give an
unconditional irreducibility theorem for all central-binomial sections.
-/

namespace TaylorGalois.Binomial
open Polynomial TaylorGalois.Reciprocal

/-- Exact identification of the shifted polynomial with a reciprocal row
after base change from the rationals. -/
theorem T_rat_map (K : Type*) [Field K] [CharZero K] (a : ℤ) {d : ℕ}
    (hd : d ≠ 0) (n : ℕ) :
    T ((a : K) / d) n = (row a d n (multiplier n)).map (Rat.castHom K) := by
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  ext j
  rw [coeff_T, coeff_map, row_coeff]
  by_cases h : j ≤ n
  · rw [if_pos h]
    have hden : (a : K) / d + j = ((a : K) + d * (j : K)) / d := by
      rw [add_div, mul_div_cancel_left₀ _ hd']
    rw [hden, ← mul_div_assoc, div_div_div_cancel_right₀ hd']
    simp [multiplier]
  · simp [h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem irreducible_B_of_witnesses {a : ℤ} {d n p q j k : ℕ}
    (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (wp : Witness a d n p j) (wq : Witness a d n q k) (hne : j ≠ k) (hs : j + k ≠ n) :
    Irreducible (B ((a : ℚ) / d) n) := by
  rw [irreducible_B_iff (admissible_rat ℚ hd ha), T_rat_map ℚ a hd]
  have hrow := row_irreducible (u := multiplier n) wp wq hne hs
    (fun _ hi => multiplier_ne_zero hi)
    (fun _ hi => multiplier_unit wp.prime wp.large hi)
    (fun _ hi => multiplier_unit wq.prime wq.large hi)
  simpa using hrow

/-- The central-binomial irreducibility assertion in Section 4. -/
theorem central_irreducible {n : ℕ} (hn : 1 ≤ n) : Irreducible (central ℚ n) := by
  rw [irreducible_central_iff]
  simpa using half_irreducible hn (multiplier n)
    (fun _ hj => multiplier_ne_zero hj) (fun _ hp hpn _ hj => multiplier_unit hp hpn hj)

end TaylorGalois.Binomial
