import TaylorGalois.SekiLocal
import Mathlib.RingTheory.Polynomial.Content

/-!
# The obstruction at 2 for a factor invariant at the endpoints

The values of a reciprocal Catalan section at 0 and 4 have only powers of
2 as common divisors. After substituting 2X, its constant term divides
the polynomial up to an odd multiplier. Multiplicativity of content
passes this restriction to every monic divisor.
-/

open Polynomial

namespace TaylorGalois.Catalan.Seki
noncomputable section

variable {n : ℕ} {F G : ℤ[X]}

theorem eval_four (n : ℕ) :
    (Q ℤ n).eval 4 + (2 * n + 1) * (c n : ℤ) = 2 * 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : ((n : ℤ) + 2) * c (n+1) = 2 * (2 * (n : ℤ) + 1) * c n := by
      exact_mod_cast succ_mul_c_succ n
    rw [Q_succ, eval_add, eval_mul, eval_X, eval_natCast, pow_succ, Nat.cast_succ]
    linear_combination 4 * ih + 2 * he

theorem constant_dvd_of_gap_eq_zero (h : Q ℤ n = F * G) (hgap : gap F = 0) :
    F.coeff 0 ∣ (2 : ℤ)^(2*n+1) := by
  have he := sub_eq_zero.mp hgap
  rw [pow_succ', pow_mul, show (2 : ℤ)^2 = 4 by decide, ← eval_four n]
  apply dvd_add
  · rw [h, eval_mul, he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [← constant_eq h]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- The odd multiplier clears just the odd denominators in the descending
Catalan recurrence. -/
private theorem odd_multiplier (n : ℕ) :
    ∃ m : ℤ, Odd m ∧
      C (c n : ℤ) ∣ C m * (Q ℤ n).comp (C 2 * X) := by
  induction n with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨(2 * n + 1) * m, Odd.mul ⟨(n : ℤ), rfl⟩ hm, ?_⟩
    have he : ((n : ℤ) + 2) * c (n+1) = 2 * (2 * (n : ℤ) + 1) * c n := by
      exact_mod_cast succ_mul_c_succ n
    have hd : (c (n+1) : ℤ) ∣ 2 * (2 * (n : ℤ) + 1) * c n :=
      he ▸ dvd_mul_left _ _
    rw [Q_succ, add_comp, mul_comp, X_comp, natCast_comp, mul_add]
    apply dvd_add
    · apply dvd_trans (_root_.map_dvd C hd)
      rw [map_mul, map_mul, map_mul]
      obtain ⟨A, hA⟩ := h
      refine ⟨X * A, ?_⟩
      linear_combination C 2 * C (2 * n + 1 : ℤ) * X * hA
    · rw [C_eq_natCast]
      exact dvd_mul_left _ _

/-- For *any* monic divisor, the 2-part of the constant term divides
2 raised to the degree. We record this without valuations. -/
theorem constant_dvd_with_odd (hF : F.Monic) (h : Q ℤ n = F * G) :
    ∃ m : ℤ, Odd m ∧ F.coeff 0 ∣ m * 2^F.natDegree := by
  obtain ⟨m, hm, hdiv⟩ := odd_multiplier n
  refine ⟨m, hm, ?_⟩
  apply (mul_dvd_mul_iff_right (constant_ne_zero h).2).mp
  rw [constant_eq h]
  rw [h, mul_comp, ← mul_assoc, ← dvd_content_iff_C_dvd, content_mul] at hdiv
  apply hdiv.trans
  apply mul_dvd_mul
  · have hl := content_dvd_coeff (p := C m * F.comp (C 2 * X))
      (C m * F.comp (C 2 * X)).natDegree
    rw [← leadingCoeff, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp
      (by rw [natDegree_C_mul_X 2 (by decide)]; decide), hF.leadingCoeff,
      leadingCoeff_C_mul_X, one_mul] at hl
    exact hl
  · have hz := content_dvd_coeff (p := G.comp (C 2 * X)) 0
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_X, mul_zero,
      ← coeff_zero_eq_eval_zero] at hz
    exact hz

theorem constant_bound_of_gap_eq_zero (hF : F.Monic) (h : Q ℤ n = F * G)
    (hgap : gap F = 0) : (F.coeff 0).natAbs ≤ 2^F.natDegree := by
  obtain ⟨m, hm, hd⟩ := constant_dvd_with_odd hF h
  have hc : IsCoprime (2 : ℤ) m := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨-k, 1, by ring⟩
  have hc' : IsCoprime (F.coeff 0) m :=
    hc.pow_left.of_isCoprime_of_dvd_left (constant_dvd_of_gap_eq_zero h hgap)
  have h2 := Int.natAbs_dvd_natAbs.mpr (hc'.dvd_of_dvd_mul_left hd)
  rw [Int.natAbs_pow] at h2
  exact Nat.le_of_dvd (by exact pow_pos (by decide : (0 : ℕ) < (2 : ℤ).natAbs) _) h2

end
end TaylorGalois.Catalan.Seki
