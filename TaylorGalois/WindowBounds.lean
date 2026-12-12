import TaylorGalois.WindowDivisors

/-!
# A lower bound on the product of primes between n+1 and 2n

We estimate each binomial by one term of a weighted binomial expansion.
Integer powers replace all logarithm approximations. The exponents
271, 131 and 50 are in thousandths of N = 2n.
-/

namespace TaylorGalois.Primes
open Nat Finset
set_option exponentiation.threshold 4096
set_option maxRecDepth 8000

private theorem weighted {a b w : ℕ} :
    w^a * (a+b).choose a ≤ (w+1)^(a+b) := by
  rw [add_pow]
  simp only [one_pow, mul_one, Nat.cast_id]
  exact single_le_sum (f := fun i => w^i * (a+b).choose i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

private theorem bound_choose {a b w u v e : ℕ} (hw : 2^u ≤ w^1000)
    (hw' : (w+1)^1000 ≤ 2^v) (he : v*(a+b) ≤ u*a + 1000*e) :
    (a+b).choose a ≤ 2^e := by
  have h := Nat.pow_le_pow_left (weighted (a := a) (b := b) (w := w)) 1000
  rw [mul_pow, ← pow_mul, Nat.mul_comm a, pow_mul, ← pow_mul (w+1), Nat.mul_comm (a+b), pow_mul] at h
  have hle : (2^u)^a * ((a+b).choose a)^1000 ≤ (2^v)^(a+b) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw _)).trans
      (h.trans (Nat.pow_le_pow_left hw' _))
  rw [← pow_mul, ← pow_mul] at hle
  have hz := hle.trans (Nat.pow_le_pow_right (by decide) he)
  rw [pow_add, Nat.mul_comm 1000, pow_mul _ e] at hz
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 1000 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left hz (by positivity))

theorem cost1 {N : ℕ} (h : 2 ≤ N) :
    cost N 4 12 ≤ N * 2^(271*N/1000+4) := by
  unfold cost
  apply Nat.mul_le_mul (by omega)
  exact bound_choose (w := 3) (u := 1584) (v := 2000) (by decide) (by decide) (by omega)

theorem cost2 {N : ℕ} (h : 2 ≤ N) :
    cost N 6 30 ≤ N * 2^(131*N/1000+4) := by
  unfold cost
  apply Nat.mul_le_mul (by omega)
  exact bound_choose (w := 5) (u := 2321) (v := 2585) (by decide) (by decide) (by omega)

theorem cost3 {N : ℕ} (h : 2 ≤ N) :
    cost N 14 84 ≤ N * 2^(50*N/1000+4) := by
  unfold cost
  apply Nat.mul_le_mul (by omega)
  exact bound_choose (w := 6) (u := 2584) (v := 2808) (by decide) (by decide) (by omega)


private theorem growth (k : ℕ) (hk : 16 ≤ k) : (15 * (k+1))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

/-- Absorb all small primes and five linear factors into 3.5% of N. -/
theorem small_cost {N : ℕ} (hn : 65536 ≤ N) :
    N ^ (sqrt N / 2 + 6) ≤ 2 ^ (7*N/200) := by
  let k := log 2 N
  let s := sqrt N
  have hk : 16 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hl : 15 * (k+1) ≤ s := Nat.le_sqrt'.mpr
    ((growth k hk).trans (Nat.pow_log_le_self 2 (by omega)))
  have hs : 256 ≤ s := Nat.le_sqrt'.mpr hn
  have hcap : (k+1) * (s/2+6) ≤ 7*N/200 := by
    have hm := Nat.mul_le_mul hl (show 40 * (s/2+6) ≤ 21*s by omega)
    have hr : s^2 ≤ N := Nat.sqrt_le' _
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hr]
  calc
    _ ≤ (2^(k+1))^(s/2+6) := Nat.pow_le_pow_left
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hcap


theorem two_pow_lt_window_large {n : ℕ} (hn : 32768 ≤ n) :
    2^(n+1) < ∏ p ∈ window n, p := by
  by_contra! h
  let N := 2*n
  have hn' : 65536 ≤ N := by unfold N; omega
  have hn2 : 2 ≤ N := by omega
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  apply hlow.not_ge
  have he := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h (show n+1 ≤ N by unfold N; omega))
    (primorial_le_four_pow (N/169))) (cost1 hn2)) (cost2 hn2)) (cost3 hn2)
  have hc := (central_upper (n := n) (by omega)).trans (Nat.mul_le_mul_left _ he)
  let w := (n+1) + 2*(N/169) + (271*N/1000+4) + (131*N/1000+4) + (50*N/1000+4)
  calc
    _ ≤ _ := Nat.mul_le_mul (show n ≤ N by unfold N; omega) hc
    _ = N ^ (sqrt N / 2 + 6) * 2^w := by
      unfold w
      rw [show 4 = (2:ℕ)^2 by decide]
      simp only [pow_add, pow_mul, N]
      ring
    _ ≤ 2^(7*N/200) * 2^w := Nat.mul_le_mul_right _ (small_cost hn')
    _ ≤ 4^n := by
      rw [← pow_add, show 4 = (2:ℕ)^2 by decide, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      unfold w N
      omega

end TaylorGalois.Primes

