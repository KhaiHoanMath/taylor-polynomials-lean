import TaylorGalois.PrimeSupplyMidCost
import TaylorGalois.PrimeSupplyUpperQuarter
import TaylorGalois.PrimeSupplySmallBlock

/-!
# Avoiding two complementary block sizes for small denominators

For steps four through six a single missing prime in the factorial
gives a large enough product. This suffices for all smaller block
factors coprime to six.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b n C m r M : ℕ}

private theorem mid_lower (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : 2 ^ 80 ≤ n) (hM : 99 * n ≤ 100 * M) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧
      2 ^ (809 * n / 500 + midRate b * n / 4 + 1) ≤ b ^ M * z ^ (M !).factorization z := by
  by_cases h5 : b = 5
  · subst b
    have hp : Nat.Prime 5 := by decide
    have := extra_val (L := M) hp
    have := extra_val (L := M / 5) hp
    have := extra_val (L := M / 5 / 5) hp
    have := extra_val (L := M / 5 / 5 / 5) hp
    refine ⟨5, hp, dvd_refl _, ?_⟩
    rw [← pow_add, show midRate 5 = 5 by decide]
    exact transfer_power (by decide : 28 ≠ 0) (by decide : 2 ^ 65 ≤ 5 ^ 28) (by omega)
  have := extra_val (L := M) prime_two
  have := extra_val (L := M / 2) prime_two
  have := extra_val (L := M / 2 / 2) prime_two
  have := extra_val (L := M / 2 / 2 / 2) prime_two
  refine ⟨2, prime_two, by omega, ?_⟩
  rcases (show b = 4 ∨ b = 6 by omega) with rfl | rfl
  · rw [show midRate 4 = 5 by decide, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have h := transfer_power (by decide : 2 ≠ 0) (by decide : 2 ^ 5 ≤ 6 ^ 2)
      (show 5 * M / 2 * 2 ≤ 5 * M by omega)
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    rw [show midRate 6 = 7 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem mid_compare {V z : ℕ}
    (hl : 2 ^ (809 * n / 500 + midRate b * n / 4 + 1) ≤ b ^ M * z ^ (M !).factorization z)
    (hprod : b ^ M * z ^ (M !).factorization z ≤ 2 ^ (809 * n / 500) * V)
    (hu : V ^ 4 ≤ 2 ^ (midRate b * n)) : False := by
  have hh := hl.trans hprod
  rw [Nat.add_assoc, pow_add] at hh
  have h := (Nat.pow_le_pow_left (Nat.le_of_mul_le_mul_left hh (by positivity)) 4).trans hu
  rw [← pow_mul] at h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)).not_ge h

/-- At steps four through six the sharper subprogression estimate
excludes concentration on multiples of a block factor coprime to six. -/
theorem avoid_mid_block (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (hm : 5 ≤ m) (hc : m.Coprime 6) (hmr : m ≤ r) (he : m * r = n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  let u := a.natAbs
  let M := n - u
  have ha : a ≠ 0 := fun hz => nonintegral h (by omega) (hz.symm ▸ dvd_zero _)
  have hu : 0 < u := Int.natAbs_pos.mpr ha
  have hM : 99 * n ≤ 100 * M := by unfold bound at hn; unfold M u; omega
  have hN : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have hr : n / r ≤ n.sqrt := by
    have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  have hL : 200 ≤ r := by
    by_contra! hlt
    have := Nat.mul_le_mul (hmr.trans hlt.le) hlt.le
    omega
  obtain ⟨A, hA, hcop, hcast⟩ := positive_shift h (by omega) (le_refl u)
  obtain ⟨s, hs, hgood⟩ := exclude_multiple hN hr
  obtain ⟨z, hz, hzd, hlow⟩ := mid_lower hb hb' hN hM
  obtain ⟨S, hprod, hS⟩ := spread_product (b := b) (a := a) (g := 1) (u := u) (e := 1)
    (m := M) (by omega) hn hA hcop (by omega) hu (by decide)
    (by unfold M u; unfold bound at hn; omega) (by decide)
    (by simpa using hcast) (by simp) hz hzd (progression_lower hA) s hs
  by_contra hnot
  apply mid_compare hlow hprod
  rw [← he]
  refine mid_cost h hb hb' hm hc hL (by unfold bound at hn; omega) ?_
  rw [he]
  intro p hpS
  obtain ⟨hl, i, hi, hnoti, w⟩ := hS p hpS
  obtain ⟨hj, hj', hr'⟩ := hgood _ w.le w.pos hnoti
  refine ⟨_, w, ?_⟩
  by_contra hqj
  exact hnot ⟨p, _, w, hl, hj, hj', hqj, hr'⟩

end TaylorGalois.PrimeSupply
