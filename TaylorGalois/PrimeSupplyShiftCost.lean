import TaylorGalois.PrimeSupplyPower

/-!
# Cost of large factors with a small initial shift

An upper bound using an ascending factorial in place of the largest
term to the power of the length. The binomial correction accounts
for a shift which is small compared with the degree.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b m L e k : ℕ}

theorem shifted_product (hb : 2 ≤ b) (hL : 200 ≤ L) (ha : 100 * a.natAbs ≤ m * L) :
    (∏ i ∈ range L, (a + ((b * m : ℕ) : ℤ) + ((b * m : ℕ) : ℤ) * i).natAbs) ≤
      ((b * m) ^ L * 2 ^ (L / 4)) * L ! := by
  let t := L / 100
  have ht : a.natAbs ≤ b * m * t := by
    have ht₀ : L ≤ 100 * (b * t) := by
      have := Nat.mul_le_mul_right t hb
      unfold t at *
      omega
    apply Nat.le_of_mul_le_mul_left (ha.trans ((Nat.mul_le_mul_left m ht₀).trans
      (by ring_nf; exact le_rfl))) (by decide : 0 < 100)
  calc
    _ ≤ ∏ i ∈ range L, b * m * (t + 1 + i) := by
      apply prod_le_prod'
      intro i hi
      apply le_trans (Int.natAbs_add_le _ _)
      apply le_trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _)
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Nat.mul_add,
        Nat.mul_add _ t, Nat.mul_one]
      omega
    _ = (b * m) ^ L * (L ! * (t + L).choose L) := by
      rw [prod_mul_distrib, prod_const, card_range, ← Nat.ascFactorial_eq_prod_range,
        Nat.ascFactorial_eq_factorial_mul_choose]
    _ ≤ _ := by
      rw [Nat.mul_comm (L !), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (sparse_choose (by omega : 100 ≤ L) (by omega) (by omega) (by unfold t; omega)))

/-- Sharp large-factor bound when the indices must be divisible by `m`. -/
theorem shifted_cost (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hm : 0 < m)
    (hL : 200 ≤ L) (ha : 100 * a.natAbs ≤ m * L)
    (he : 0 < e) (hsupp : ∀ p : ℕ, p.Prime → p ∣ b * m →
      p ^ (k * (L !).factorization p) ∣ e ^ L)
    {s : Finset ℕ} (hs : ∀ p ∈ s, ∃ j, Witness a b (m * L) p j ∧ m ∣ j) :
    (∏ p ∈ s, p) ^ k ≤ e ^ L * ((b * m) ^ L * 2 ^ (L / 4)) ^ k := by
  let d := b * m
  have shift (i : ℕ) :
      (a + d : ℤ) + (d : ℤ) * i = a + (b : ℤ) * ((m * (i + 1) : ℕ) : ℤ) := by
    unfold d; push_cast; ring
  refine large_factors_power_of_prod (a := a + d) he hsupp ?_ (shifted_product hb hL ha) ?_
  · intro i hi
    rw [shift, Int.natAbs_pos]
    intro hz
    have he' : a = -((b : ℤ) * ((m * (i + 1) : ℕ) : ℤ)) := eq_neg_of_add_eq_zero_left hz
    exact nonintegral h hb (he'.symm ▸ dvd_neg.mpr (dvd_mul_right _ _))
  · intro p hp
    obtain ⟨j, w, hdj⟩ := hs p hp
    have hpos := Nat.div_pos (Nat.le_of_dvd w.pos hdj) hm
    refine ⟨w.prime, lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hm) w.large, j / m - 1, ?_, ?_⟩
    · have := Nat.div_le_div_right w.le (c := m)
      rw [Nat.mul_div_cancel_left _ hm] at this
      omega
    · rw [shift, Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdj]
      obtain ⟨c, -, he'⟩ := w.special
      rw [he']; exact dvd_mul_left _ _

end TaylorGalois.PrimeSupply
