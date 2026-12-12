import TaylorGalois.PrimeSupplyShiftCost

/-!
# An upper bound at steps four, five, and six

A fourth power supplies a full prime power for every factor of
the index step and permits exact accounting at the small primes.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b m L p : ℕ}

/-- The cost in the fourth power for the primes dividing `b`. -/
def midSupport (b : ℕ) : ℕ := if b = 4 then 16 else if b = 5 then 5 else 144

/-- The number of bits per degree in the upper bound on the fourth power. -/
def midRate (b : ℕ) : ℕ := if b = 6 then 7 else 5

private theorem mid_powers (L : ℕ) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hp : p.Prime) (hd : p ∣ b) :
    p ^ (4 * (L !).factorization p) ∣ (midSupport b) ^ L := by
  have hv := factorization_factorial_le_div_pred hp L
  have hp₁ := hp.two_le
  have hp₂ := Nat.le_of_dvd (by omega : 0 < b) hd
  have hh : p = 2 ∧ (b = 4 ∨ b = 6) ∨ p = 3 ∧ b = 6 ∨ p = 5 ∧ b = 5 := by
    interval_cases b <;> interval_cases p <;> first | omega | revert hp; decide
  rcases hh with ⟨rfl, hb₁⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply Nat.pow_dvd_of_le_of_pow_dvd (show 4 * (L !).factorization 2 ≤ 4 * L by omega)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by rcases hb₁ with rfl | rfl <;> decide) _
  · apply Nat.pow_dvd_of_le_of_pow_dvd (show 4 * (L !).factorization 3 ≤ 2 * L by omega)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by decide) _
  · exact Nat.pow_dvd_of_le_of_pow_dvd (show 4 * (L !).factorization 5 ≤ L by omega)
      (pow_dvd_pow_of_dvd (by decide) _)

theorem mid_cost_base (hb : 4 ≤ b) (hb' : b ≤ 6) (hm : 5 ≤ m) :
    midSupport b * m * (b * m) ^ 4 * 2 ≤ 2 ^ (midRate b * m) := by
  induction m, hm using Nat.le_induction with
  | base => interval_cases b <;> decide
  | succ m hm ih =>
    have hs : m + 1 ≤ m * 2 := by omega
    calc
      _ ≤ midSupport b * (m * 2) * (b * (m * 2)) ^ 4 * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs)
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hs) _))
      _ = midSupport b * m * (b * m) ^ 4 * 2 * 2 ^ 5 := by ring
      _ ≤ 2 ^ (midRate b * m) * 2 ^ midRate b :=
        Nat.mul_le_mul ih (Nat.pow_le_pow_right (by decide) (by unfold midRate; split <;> omega))
      _ = _ := by rw [Nat.mul_succ, pow_add]

theorem mid_cost (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hm : 5 ≤ m) (hc : m.Coprime 6) (hL : 200 ≤ L) (ha : 100 * a.natAbs ≤ m * L)
    {s : Finset ℕ} (hs : ∀ p ∈ s, ∃ j, Witness a b (m * L) p j ∧ m ∣ j) :
    (∏ p ∈ s, p) ^ 4 ≤ 2 ^ (midRate b * (m * L)) := by
  have hpos : 0 < midSupport b * m := by
    apply Nat.mul_pos _ (by omega)
    unfold midSupport; split_ifs <;> decide
  have hsupp (p : ℕ) (hp : p.Prime) (hd : p ∣ b * m) :
      p ^ (4 * (L !).factorization p) ∣ (midSupport b * m) ^ L := by
    rw [mul_pow]
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact dvd_mul_of_dvd_left (mid_powers L hb hb' hp hd) _
    · exact dvd_mul_of_dvd_right (support_fourth L hc p hp hd) _
  have hu := shifted_cost h (by omega) (by omega) hL ha hpos hsupp hs
  have hx := Nat.pow_le_pow_left (mid_cost_base hb hb' hm) L
  rw [← pow_mul 2, Nat.mul_assoc (midRate b)] at hx
  apply hu.trans
  refine le_trans ?_ hx
  rw [mul_pow _ (2 ^ (L / 4)), ← pow_mul _ L, ← pow_mul 2, Nat.mul_comm L 4, pow_mul _ 4,
    mul_pow _ 2, mul_pow _ ((b * m) ^ 4), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

end TaylorGalois.PrimeSupply
