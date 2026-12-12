import TaylorGalois.PrimeSupplyPower
import TaylorGalois.PrimeSupplyUpperQuarter

/-!
# Excluding a whole subprogression of index multiples

A product of large primes that is supported on a subprogression of
index step `q` is too small to account for all witnesses. For `q ≥ 7`
a uniform square bound suffices. When `q = 5` we use the fourth
power for the two smallest odd prime steps where the square estimate
is insufficient.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b C n q M z u v k d L g : ℕ} {s : Finset ℕ}

/-- Compare the square of a product with a single power of two
after cancelling its large common power of `b`. -/
private theorem square_contra (hb : 0 < b) (hk : k ≠ 0) (hbk : 2 ^ d ≤ b ^ k)
    (hc : 24 * q ^ 3 ≤ 2 ^ u) (hl : 3 * L ≤ 2 * M)
    (hv : 2 ^ g ≤ z ^ (M !).factorization z)
    (hsize : (2 * (809 * n / 500) + u * L + 1) * k ≤
      d * (2 * M - 3 * L) + 2 * g * k)
    (hprod : b ^ M * z ^ (M !).factorization z ≤ 2 ^ (809 * n / 500) * v)
    (hbad : v ^ 2 ≤ (24 * (b * q) ^ 3) ^ L) : False := by
  have h₁ : (b ^ M * 2 ^ g) ^ 2 ≤ (2 ^ (809 * n / 500)) ^ 2 *
      (24 * (b * q) ^ 3) ^ L := by
    have h₂ := Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ hv).trans hprod) 2
    rw [mul_pow _ v] at h₂
    exact h₂.trans (Nat.mul_le_mul_left _ hbad)
  have h₂ : (b ^ M * 2 ^ g) ^ 2 ≤
      2 ^ (2 * (809 * n / 500) + u * L) * b ^ (3 * L) := by
    apply h₁.trans
    have hmul := Nat.mul_le_mul_right (b ^ 3) hc
    rw [show 24 * (b * q) ^ 3 = 24 * q ^ 3 * b ^ 3 by ring]
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmul L))
    rw [mul_pow (2 ^ u), ← pow_mul b, ← pow_mul 2, ← pow_mul 2, ← Nat.mul_assoc, ← pow_add,
      Nat.mul_comm (809 * n / 500)]
  rw [mul_pow, ← pow_mul b, ← pow_mul 2, Nat.mul_comm M, Nat.mul_comm g,
    ← Nat.sub_add_cancel hl, pow_add, Nat.mul_right_comm] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (pow_pos hb _)
  have h₄ := Nat.pow_le_pow_left h₃ k
  rw [mul_pow, ← pow_mul b, ← pow_mul 2, ← pow_mul 2] at h₄
  have h₅ := Nat.pow_le_pow_left hbk (2 * M - 3 * L)
  rw [← pow_mul 2, ← pow_mul b, Nat.mul_comm k] at h₅
  have h₆ := (Nat.mul_le_mul_right _ h₅).trans h₄
  rw [← pow_add] at h₆
  exact not_lt_of_ge h₆ (Nat.pow_lt_pow_right (by decide) (by rw [Nat.add_mul] at hsize; omega))


private theorem cube_cost {q : ℕ} (hq : 7 ≤ q) : 24 * q ^ 3 ≤ 2 ^ (2 * q) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have hh := Nat.pow_le_pow_left (show 2 * (q + 1) ≤ 3 * q by omega) 3
    rw [mul_pow, mul_pow 3] at hh
    rw [Nat.mul_succ, pow_add]
    omega

private theorem small_gain {b L : ℕ} (hb : 7 ≤ b) (hb' : b ≤ 10) (hL : 1000000 ≤ L) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧ 2 ^ (465 * L / 1000) ≤ z ^ (L !).factorization z := by
  by_cases hh : b ≤ 9
  · exact gain_small hb hh hL
  · have := extra_val (L := L) Nat.prime_two
    exact ⟨2, Nat.prime_two, by omega, Nat.pow_le_pow_right (by decide) (by omega)⟩

private theorem gain_two_three {b L : ℕ} (hb : 2 ∣ b ∨ 3 ∣ b) (hL : 1000000 ≤ L) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧ 2 ^ (76 * L / 100) ≤ z ^ (L !).factorization z := by
  rcases hb with h | h
  · have := extra_val (L := L) Nat.prime_two
    have := extra_val (L := L / 2) Nat.prime_two
    have := extra_val (L := L / 2 / 2) Nat.prime_two
    exact ⟨2, Nat.prime_two, h, Nat.pow_le_pow_right (by decide) (by omega)⟩
  · have := extra_val (L := L) Nat.prime_three
    have := extra_val (L := L / 3) Nat.prime_three
    have := extra_val (L := L / 3 / 3) Nat.prime_three
    exact ⟨3, Nat.prime_three, h, transfer_power (by decide : 12 ≠ 0)
      (by decide : 2 ^ 19 ≤ 3 ^ 12) (by omega)⟩


private theorem fourth_contra {Q : ℕ} (hk : k ≠ 0) (hQ : Q ^ k ≤ 2 ^ d)
    (hlift : 2 ^ g ≤ b ^ M * z ^ (M !).factorization z)
    (hsize : 809 * n / 500 * 4 * k + d * L < g * 4 * k)
    (hprod : b ^ M * z ^ (M !).factorization z ≤ 2 ^ (809 * n / 500) * v)
    (hbad : v ^ 4 ≤ Q ^ L) : False := by
  have h₁ := Nat.pow_le_pow_left (hlift.trans hprod) 4
  rw [mul_pow] at h₁
  have h₂ := Nat.pow_le_pow_left (h₁.trans (Nat.mul_le_mul_left _ hbad)) k
  rw [mul_pow, ← pow_mul Q, Nat.mul_comm L k, pow_mul Q] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ L))
  simp only [← pow_mul, ← pow_add] at h₃
  have := Nat.pos_of_ne_zero hk
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hsize).not_ge (by simpa [Nat.mul_assoc] using h₃)

private theorem five_exception (hn : 2 ^ 80 ≤ n) (hM : 99 * n ≤ 100 * M)
    (hb : b = 7 ∨ b = 11) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧ ∀ v : ℕ,
      b ^ M * z ^ (M !).factorization z ≤ 2 ^ (809 * n / 500) * v →
      v ^ 4 ≤ (b * 5 * ((b * 5 + 1) * 3) ^ 4) ^ (n / 5) → False := by
  rcases hb with rfl | rfl
  · obtain ⟨z, hz, hzd, hv⟩ := gain_small (le_refl 7) (by decide) (show 1000000 ≤ M by omega)
    have hl := transfer_power (by decide : 5 ≠ 0) (by decide : 2 ^ 14 ≤ 7 ^ 5)
      (show 14 * M / 5 * 5 ≤ 14 * M by omega)
    have h₁ := Nat.mul_le_mul hl hv
    rw [← pow_add] at h₁
    refine ⟨z, hz, hzd, fun v => fourth_contra (by decide : 5 ≠ 0)
      (by decide : (7 * 5 * ((7 * 5 + 1) * 3) ^ 4) ^ 5 ≤ 2 ^ 161) h₁ (by omega)⟩
  · have hl := transfer_power (by decide : 20 ≠ 0) (by decide : 2 ^ 69 ≤ 11 ^ 20)
      (show 69 * M / 20 * 20 ≤ 69 * M by omega)
    have h₁ : 2 ^ (69 * M / 20) ≤ 11 ^ M * 11 ^ (M !).factorization 11 :=
      hl.trans (Nat.le_mul_of_pos_right _ (by positivity))
    refine ⟨11, by decide, dvd_refl _, fun v => fourth_contra (by decide : 2 ≠ 0)
      (by decide : (11 * 5 * ((11 * 5 + 1) * 3) ^ 4) ^ 2 ≤ 2 ^ 71) h₁ (by omega)⟩

private theorem five_large_size (hn : 2 ^ 80 ≤ n) (hM : 99 * n ≤ 100 * M) :
    (2 * (809 * n / 500) + 12 * (n / 5) + 1) * 35 ≤
      143 * (2 * M - 3 * (n / 5)) + 2 * 0 * 35 := by
  have h₁ := Nat.div_mul_le_self (809 * n) 500
  have h₂ := Nat.div_mul_le_self n 5
  have h₃ : 3 * (n / 5) ≤ 2 * M := by omega
  have h₄ := Nat.sub_add_cancel h₃
  linarith only [hn, hM, h₁, h₂, h₄]

set_option maxHeartbeats 600000 in
private theorem five_other (hn : 2 ^ 80 ≤ n) (hM : 99 * n ≤ 100 * M)
    (hb : 7 ≤ b) (hne : ¬ (b = 7 ∨ b = 11)) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧ ∀ v : ℕ,
      b ^ M * z ^ (M !).factorization z ≤ 2 ^ (809 * n / 500) * v →
      v ^ 2 ≤ (24 * (b * 5) ^ 3) ^ (n / 5) → False := by
  have hcost : 24 * 5 ^ 3 ≤ 2 ^ 12 := by decide
  have hbl : 0 < b := by omega
  have hl : 3 * (n / 5) ≤ 2 * M := by omega
  by_cases hd : 2 ∣ b ∨ 3 ∣ b
  · obtain ⟨z, hz, hzd, hv⟩ := gain_two_three hd (show 1000000 ≤ M by omega)
    have hbk : 2 ^ 3 ≤ b ^ 1 := by rw [pow_one]; omega
    exact ⟨z, hz, hzd, fun _ => square_contra hbl (by decide) hbk hcost hl hv (by omega)⟩
  by_cases h₁₃ : b = 13
  · subst b
    have hv := extra_val (L := M) (by decide : Nat.Prime 13)
    have hs := transfer_power (by decide : 10 ≠ 0) (by decide : 2 ^ 37 ≤ 13 ^ 10)
      (show (28 * M / 100) * 10 ≤ 37 * (M !).factorization 13 by omega)
    exact ⟨13, by decide, dvd_refl _, fun _ => square_contra hbl (by decide : 10 ≠ 0)
      (by decide : 2 ^ 37 ≤ 13 ^ 10) hcost hl hs (by omega)⟩
  have hbk : 2 ^ 143 ≤ b ^ 35 := (show 2 ^ 143 ≤ 17 ^ 35 by decide).trans
    (Nat.pow_le_pow_left (by omega) _)
  have hz := Nat.minFac_prime (by omega : b ≠ 1)
  have hv : 2 ^ 0 ≤ b.minFac ^ (M !).factorization b.minFac := by
    rw [pow_zero]; exact pow_pos hz.pos _
  exact ⟨_, hz, Nat.minFac_dvd b, fun _ => square_contra hbl (by decide) hbk hcost hl hv
    (five_large_size hn hM)⟩


private theorem seven_or_more (hn : 2 ^ 80 ≤ n) (hM : 99 * n ≤ 100 * M)
    (hb : 7 ≤ b) (hq : 7 ≤ q) (hqn : q ∣ n) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧ ∀ v : ℕ,
      b ^ M * z ^ (M !).factorization z ≤ 2 ^ (809 * n / 500) * v →
      v ^ 2 ≤ (24 * (b * q) ^ 3) ^ (n / q) → False := by
  have hbl : 0 < b := by omega
  have hL := (Nat.mul_le_mul_right (n / q) hq).trans (Nat.mul_div_le n q)
  have hl : 3 * (n / q) ≤ 2 * M := by omega
  have he : 2 * q * (n / q) = 2 * n := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hqn]
  by_cases hb' : b ≤ 10
  · obtain ⟨z, hz, hzd, hv⟩ := small_gain hb hb' (show 1000000 ≤ M by omega)
    have hbk := (show 2 ^ 14 ≤ 7 ^ 5 by decide).trans (Nat.pow_le_pow_left hb 5)
    exact ⟨z, hz, hzd, fun _ => square_contra hbl (by decide) hbk (cube_cost hq) hl hv
      (by rw [he]; omega)⟩
  have hbk : 2 ^ 17 ≤ b ^ 5 := (show 2 ^ 17 ≤ 11 ^ 5 by decide).trans
    (Nat.pow_le_pow_left (by omega) _)
  have hz := Nat.minFac_prime (by omega : b ≠ 1)
  have hv : 2 ^ 0 ≤ b.minFac ^ (M !).factorization b.minFac := by
    rw [pow_zero]; exact pow_pos hz.pos _
  exact ⟨_, hz, Nat.minFac_dvd b, fun _ => square_contra hbl (by decide) hbk
    (cube_cost hq) hl hv (by rw [he]; omega)⟩

/-- For a prime divisor of the degree of size at least five, restricting
all witnesses to its multiples contradicts the lower product bound. -/
theorem subprogression_contra (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hM : 99 * n ≤ 100 * M)
    (hq : 5 ≤ q) (hp : q.Prime) (hqn : q ∣ n) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b ∧ ∀ s : Finset ℕ,
      b ^ M * z ^ (M !).factorization z ≤ 2 ^ (809 * n / 500) * (∏ p ∈ s, p) →
      (∀ p ∈ s, ∃ j, Witness a b n p j ∧ q ∣ j) → False := by
  unfold bound at hn
  have hl : 2 ^ 80 ≤ n := by omega
  by_cases hq5 : q = 5
  · subst q
    by_cases he : b = 7 ∨ b = 11
    · obtain ⟨z, hz, hzd, hbad⟩ := five_exception hl hM he
      have hc : (b * 5).Coprime 6 := by rcases he with rfl | rfl <;> decide
      exact ⟨z, hz, hzd, fun _ hs h' =>
        hbad _ hs (fourth_cost h (by omega) (by omega) hqn hc h')⟩
    · obtain ⟨z, hz, hzd, hbad⟩ := five_other hl hM hb he
      exact ⟨z, hz, hzd, fun _ hs h' =>
        hbad _ hs (square_cost h hb (by omega) (by decide) hqn h')⟩
  have hq6 : q ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hp
  obtain ⟨z, hz, hzd, hbad⟩ := seven_or_more hl hM hb (by omega) hqn
  exact ⟨z, hz, hzd, fun _ hs h' =>
    hbad _ hs (square_cost h hb (by omega) hp.pos hqn h')⟩

end TaylorGalois.PrimeSupply

