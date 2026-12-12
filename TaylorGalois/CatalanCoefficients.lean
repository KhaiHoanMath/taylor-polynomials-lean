import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalan coefficients at primes larger than the section degree

The coefficient computation for §5 is done in a domain of characteristic `p`.
It applies both in residue fields and in the polynomial ring over a residue field.
-/

namespace TaylorGalois.Catalan

/-- The coefficients of the Catalan series in their integral closed form. -/
def c (j : ℕ) : ℕ := j.centralBinom / (j + 1)

theorem succ_mul_c (j : ℕ) : (j + 1) * c j = j.centralBinom :=
  Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom j)

@[simp] theorem c_zero : c 0 = 1 := by simp [c]
@[simp] theorem c_one : c 1 = 1 := by decide

theorem c_pos (j : ℕ) : 0 < c j := by
  have h := Nat.centralBinom_pos j
  rw [← succ_mul_c] at h
  exact Nat.pos_of_mul_pos_left h

theorem succ_mul_c_succ (j : ℕ) : (j + 2) * c (j + 1) = 2 * (2 * j + 1) * c j := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j)
  rw [show j + 2 = j + 1 + 1 by rfl, succ_mul_c, Nat.succ_mul_centralBinom_succ,
    ← succ_mul_c j, Nat.succ_eq_add_one]
  ring

/-- The exact valuation pattern of §5, including the endpoint `j = (p-1)/2`. -/
theorem valuation {p j : ℕ} (hp : p.Prime) (hj : j + 1 < p) :
    (c j).factorization p = if 2 * j < p then 0 else 1 := by
  rw [c, Nat.factorization_div (Nat.succ_dvd_centralBinom j), Finsupp.coe_tsub,
    Pi.sub_apply, Nat.factorization_eq_zero_of_lt hj, tsub_zero]
  split
  · exact Nat.factorization_centralBinom_eq_zero_of_two_mul_lt ‹_›
  · rename_i h
    apply Nat.le_antisymm
    · exact Nat.factorization_choose_le_one (by nlinarith [hp.two_le])
    · apply hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero j)
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
      exact hp.dvd_choose_add (by omega) (by omega) (by omega)

section Reduction

variable {R : Type*} [CommRing R] {p k j : ℕ} [CharP R p]

lemma cast_ne_zero {m : ℕ} (hm : 0 < m) (hmp : m < p) : (m : R) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt hm hmp ((CharP.cast_eq_zero_iff R p m).mp h)

lemma half_relation (hk : p = 2 * k + 1) : 2 * (k : R) + 1 = 0 := by
  have h := CharP.cast_eq_zero R p
  rw [hk] at h
  push_cast at h
  exact h

variable [IsDomain R]

/-- The truncated central binomial coefficients agree with those of `(1-4x)^k`
through degree `p-1`, by the ratio of successive coefficients. -/
theorem central_cast (hk : p = 2 * k + 1) (hj : j < p) :
    (j.centralBinom : R) = (-4 : R) ^ j * (k.choose j : R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : (↑(j + 1) : R) * (↑(j + 1).centralBinom : R) =
        2 * (2 * (j : R) + 1) * j.centralBinom := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ j)
    apply mul_left_cancel₀ (cast_ne_zero (R := R) (Nat.succ_pos j) hj)
    rw [hs, ih (by omega), pow_succ]
    by_cases hjk : j ≤ k
    · have hb := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq k j)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjk] at hb
      have hhalf := half_relation (R := R) hk
      linear_combination
        4 * (-4 : R)^j * hb + 2 * (-4 : R)^j * (k.choose j : R) * hhalf
    · simp [Nat.choose_eq_zero_of_lt (show k < j by omega),
        Nat.choose_eq_zero_of_lt (show k < j + 1 by omega)]

/-- The coefficient identity used to reduce the monic reciprocal. -/
theorem coefficient_congruence (hk : p = 2 * k + 1) (hj : j + 1 < p) :
    2 * (c j : R) = -(-4 : R) ^ (j+1) * ((k+1).choose (j+1) : R) := by
  have hc := congrArg (Nat.cast : ℕ → R) (succ_mul_c j)
  rw [Nat.cast_mul, central_cast hk (by omega)] at hc
  have hb := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq k j)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hb
  have hhalf := half_relation (R := R) hk
  apply mul_left_cancel₀ (cast_ne_zero (R := R) (Nat.succ_pos j) hj)
  rw [pow_succ]
  linear_combination
    2 * hc + 4 * (-4 : R)^j * hb - 2 * (-4 : R)^j * (k.choose j : R) * hhalf

theorem cast_eq_zero_of_gt_half (hk : p = 2 * k + 1) (hj : j + 1 < p)
    (hjk : k < j) : (c j : R) = 0 := by
  have hc := congrArg (Nat.cast : ℕ → R) (succ_mul_c j)
  rw [Nat.cast_mul, central_cast hk (by omega), Nat.choose_eq_zero_of_lt hjk,
    Nat.cast_zero, mul_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left (cast_ne_zero (Nat.succ_pos j) hj)

end Reduction

end TaylorGalois.Catalan
