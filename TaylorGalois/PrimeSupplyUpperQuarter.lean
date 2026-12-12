import TaylorGalois.PrimeSupplyTrim
import TaylorGalois.CountFieldFactorial

/-!
# A short second cycle at every sufficiently large denominator

Use just the upper quarter of the index range. Pairing the first
and last factors, the second and penultimate factors, and so on gives
a useful lower bound for the numerator, complementing the factorial estimate.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b C n A m : ℕ}

theorem forbidden_indices (n : ℕ) (hn : 2 ^ 80 ≤ n) :
    ∃ s : Finset ℕ, s.card ≤ 3 * n.sqrt ∧
      ∀ j ≤ n, j ∉ s → j + 2 ≤ n ∧ ¬ (n - j) ∣ n := by
  let S := (range (n.sqrt + 1)).image fun d => n - d
  let T := (range (n.sqrt + 1)).image fun d => n - n / d
  have hs : S.card ≤ n.sqrt + 1 := card_image_le.trans (card_range _).le
  have ht : T.card ≤ n.sqrt + 1 := card_image_le.trans (card_range _).le
  have hroot : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  refine ⟨S ∪ T, (card_union_le _ _).trans (by omega), ?_⟩
  intro j hj hnot
  have hbig : n.sqrt < n - j := by
    by_contra! hsmall
    exact hnot (mem_union_left _ (mem_image.mpr ⟨n - j, mem_range.mpr
      (Nat.lt_succ_of_le hsmall), Nat.sub_sub_self hj⟩))
  refine ⟨by omega, fun hd => ?_⟩
  have hsmall : n / (n - j) ≤ n.sqrt := by
    by_contra! hl
    have hh := Nat.mul_le_mul hbig hl
    rw [Nat.mul_div_cancel' hd] at hh
    exact (Nat.lt_succ_sqrt n).not_ge hh
  apply hnot
  apply mem_union_right
  refine mem_image.mpr ⟨n / (n - j), mem_range.mpr (Nat.lt_succ_of_le hsmall), ?_⟩
  rw [Nat.div_div_self hd (by omega), Nat.sub_sub_self hj]


theorem transfer_power {d z k u v : ℕ} (hk : k ≠ 0) (hz : 2 ^ d ≤ z ^ k)
    (huv : u * k ≤ d * v) : 2 ^ u ≤ z ^ v := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hk).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm v k, pow_mul z]
  have hh := Nat.pow_le_pow_left hz v
  rw [← pow_mul 2] at hh
  exact (Nat.pow_le_pow_right (by decide) huv).trans hh

theorem paired_lower {w W : ℕ} (hA : 0 < A) (hm : 184 ≤ m) (hw : w ^ 2 ≤ W ^ m)
    (hsize : W * (3 * m) ^ 2 ≤ 64 * (A * (A + b * (m - 1)))) :
    w * m ! ≤ progression A b m := by
  let f := fun i : ℕ => A + b * i
  have ht : (A * (A + b * (m - 1))) ^ m ≤ (∏ i ∈ range m, f i) ^ 2 := by
    rw [sq]
    nth_rw 1 [← prod_range_reflect f m]
    rw [← prod_mul_distrib]
    calc
      _ = ∏ _i ∈ range m, A * (A + b * (m - 1)) := by rw [prod_const, card_range]
      _ ≤ _ := by
        refine prod_le_prod' fun i hi => ?_
        have hi' := mem_range.mp hi
        unfold f
        conv_lhs => rw [show m - 1 = m - 1 - i + i by omega]
        nlinarith only [Nat.zero_le ((b * i) * (b * (m - 1 - i)))]
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (8 ^ m) ^ 2 by positivity)
  calc
    _ = w ^ 2 * (8 ^ m * m !) ^ 2 := by ring
    _ ≤ W ^ m * ((3 * m) ^ m) ^ 2 :=
      Nat.mul_le_mul hw (Nat.pow_le_pow_left (Primes.fact_refined_of_le hm) 2)
    _ = (W * (3 * m) ^ 2) ^ m := by rw [mul_pow W, ← pow_mul, ← pow_mul, Nat.mul_comm m 2]
    _ ≤ (64 * (A * (A + b * (m - 1)))) ^ m := Nat.pow_le_pow_left hsize m
    _ = (8 ^ m) ^ 2 * (A * (A + b * (m - 1))) ^ m := by
      rw [mul_pow, ← pow_mul 8, Nat.mul_comm m 2, pow_mul 8]; rfl
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply le_trans ht
      apply Nat.pow_le_pow_left
      unfold progression f
      rw [prod_range_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)


theorem extra_val {z L : ℕ} (hz : z.Prime) :
    ((L / z) !).factorization z + L / z ≤ (L !).factorization z := by
  rw [← Nat.factorization_factorial_mul hz]
  exact Nat.factorization_le_factorization_of_dvd_right
    (Nat.factorial_dvd_factorial (Nat.mul_div_le L z))
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)

/-- A uniform gain from the missing prime when the denominator is 7, 8 or 9. -/
theorem gain_small {b L : ℕ} (hb : 7 ≤ b) (hb' : b ≤ 9) (hL : 1000000 ≤ L) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧ 2 ^ (465 * L / 1000) ≤ z ^ (L !).factorization z := by
  interval_cases b
  · have hz : Nat.Prime 7 := by decide
    have := extra_val (L := L) hz
    have := extra_val (L := L / 7) hz
    have := extra_val (L := L / 7 / 7) hz
    have := extra_val (L := L / 7 / 7 / 7) hz
    exact ⟨7, hz, dvd_refl _, transfer_power (by decide : 5 ≠ 0)
      (by decide : 2 ^ 14 ≤ 7 ^ 5) (by omega)⟩
  · have := extra_val (L := L) Nat.prime_two
    exact ⟨2, Nat.prime_two, by decide, Nat.pow_le_pow_right (by decide) (by omega)⟩
  · have := extra_val (L := L) Nat.prime_three
    exact ⟨3, Nat.prime_three, by decide, transfer_power (by decide : 2 ≠ 0)
      (by decide : 2 ^ 3 ≤ 3 ^ 2) (by omega)⟩

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
private theorem terminal_size (hb : 7 ≤ b) (hn : bound a b C ≤ n)
    {u : ℕ} (hm : m = n / 4 - 2) (hu : u = n - m)
    (ha : a + (b : ℤ) * u = A) (hA : 0 < A) :
    ∃ z w : ℕ, z.Prime ∧ z ∣ b ∧ w * m ! ≤ progression A b m ∧
      2 ^ (809 * n / 500) < w * z ^ (m !).factorization z := by
  unfold bound at hn
  rw [← Int.natCast_mul] at ha
  have hh := Nat.pow_le_pow_left (show 12 * m ≤ 3 * n by omega) 2
  by_cases hb' : b ≤ 9
  · have h₁ := Nat.mul_le_mul_right u hb
    have h₂ := Nat.mul_le_mul_right (m - 1) hb
    have h₃ := Nat.mul_le_mul (show 524 * n ≤ 100 * A by omega)
      (show 698 * n ≤ 100 * (A + b * (m - 1)) by omega)
    have hsize : 4160 * (3 * m) ^ 2 ≤ 64 * (A * (A + b * (m - 1))) := by
      nlinarith only [hh, h₃, Nat.zero_le (n ^ 2)]
    have hw : (2 ^ (601 * m / 100)) ^ 2 ≤ 4160 ^ m := by
      rw [← pow_mul]
      exact transfer_power (by decide : 50 ≠ 0) (by decide : 2 ^ 601 ≤ 4160 ^ 50) (by omega)
    obtain ⟨z, hz, hzd, hval⟩ := gain_small hb hb' (show 1000000 ≤ m by omega)
    refine ⟨z, _, hz, hzd, paired_lower hA (by omega) hw hsize, ?_⟩
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ hval)
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · have h₁ := Nat.mul_le_mul_right u (show 10 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_right (m - 1) (show 10 ≤ b by omega)
    have h₃ := Nat.mul_le_mul (show 745 * n ≤ 100 * A by omega)
      (show 990 * n ≤ 100 * (A + b * (m - 1)) by omega)
    have hsize : 8100 * (3 * m) ^ 2 ≤ 64 * (A * (A + b * (m - 1))) := by
      nlinarith only [hh, h₃, Nat.zero_le (n ^ 2)]
    have hw : (90 ^ m) ^ 2 ≤ 8100 ^ m := by
      rw [← pow_mul, Nat.mul_comm m 2, pow_mul]; exact le_rfl
    have hz := Nat.minFac_prime (show b ≠ 1 by omega)
    refine ⟨_, _, hz, Nat.minFac_dvd b, paired_lower hA (by omega) hw hsize, ?_⟩
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (pow_pos hz.pos _))
    refine lt_of_lt_of_le ?_ (transfer_power (by decide : 25 ≠ 0)
      (by decide : 2 ^ 162 ≤ 90 ^ 25) (show (809 * n / 500 + 1) * 25 ≤ 162 * m by omega))
    exact Nat.pow_lt_pow_right (by decide) (by omega)


/-- The arithmetic input for the short-support argument at every
denominator at least seven. -/
theorem avoid_short_large_base (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 4 * (n - j) + 7 ≤ n ∧
      j + 2 ≤ n ∧ ¬ (n - j) ∣ n := by
  let m := n / 4 - 2
  let u := n - m
  have hl : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have hd : a.natAbs ≤ u := by unfold bound at hn; unfold u m; omega
  obtain ⟨A, hA, hc, ha⟩ := positive_shift h (by omega) hd
  obtain ⟨z, w, hz, hzd, hprod, hbig⟩ := terminal_size hb hn (m := m) rfl rfl ha hA
  obtain ⟨s, hs, hgood⟩ := forbidden_indices n hl
  obtain ⟨p, i, hi, hnot, hp, hw⟩ := spread_witness (b := b) (a := a)
    (g := 1) (u := u) (e := 1) (m := m) (by omega) hn hA hc (by omega)
    (by unfold u m; omega) (by decide) (by unfold u m; omega) (by decide)
    (by simpa using ha) (by simp) hz hzd hprod hbig s hs
  exact ⟨p, _, hw, hp, by unfold u m at *; omega, hgood _ hw.le hnot⟩

end TaylorGalois.PrimeSupply

