import TaylorGalois.HalfInfiniteBounds
import TaylorGalois.InertiaShiftBounds

/-!
# Smaller explicit errors for the half-integral prime window

These integer estimates retain the one-million cutoff of the appendix.
They are used with one endpoint strip, determined by the numerator's sign.
-/

namespace TaylorGalois.Primes.HalfSharper
open Nat Finset

private theorem growth (k : ℕ) (hk : 21 ≤ k) :
    (65*(k+1))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem sqrt_log {N : ℕ} (hn : 2000000 ≤ N) :
    65*(log 2 N+1) ≤ N.sqrt := by
  have hs : 1400 ≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hk : 20 ≤ log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  by_cases h : 21 ≤ log 2 N
  · exact Nat.le_sqrt'.mpr ((growth _ h).trans (Nat.pow_log_le_self 2 (by omega)))
  · have : log 2 N = 20 := by omega
    omega

theorem central_error {N : ℕ} (hn : 2000000 ≤ N) :
    N^(N.sqrt/2+6) ≤ 2^(N/100) := by
  have hlog := sqrt_log hn
  have hs : 1400 ≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hr := Nat.sqrt_le' N
  have hm := Nat.mul_le_mul hlog (show 100*(N.sqrt/2+6) ≤ 65*N.sqrt by omega)
  have hb : (log 2 N+1)*(N.sqrt/2+6) ≤ N/100 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hr]
  refine (Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

theorem character_small_error {N : ℕ} (hn : 2000000 ≤ N) :
    N^(2*N.sqrt+40) ≤ 2^(32*N/1000) := by
  have hlog := sqrt_log hn
  have hs : 1400 ≤ N.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hr := Nat.sqrt_le' N
  have hm := Nat.mul_le_mul hlog
    (show 1000*(2*N.sqrt+40) ≤ 2080*N.sqrt by omega)
  have hb : (log 2 N+1)*(2*N.sqrt+40) ≤ 32*N/1000 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hr]
  refine (Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

theorem window_lower {n : ℕ} (hn : 1000000 ≤ n) :
    2^(105*n/100) < ∏ p ∈ window n,p := by
  by_contra! h
  let N := 2*n
  have hn' : 2000000 ≤ N := by unfold N; omega
  have hn2 : 2 ≤ N := by omega
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  apply hlow.not_ge
  have he := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h (show n+1 ≤ N by unfold N; omega))
    (primorial_le_four_pow (N/169))) (cost1 hn2)) (cost2 hn2)) (cost3 hn2)
  have hc := (central_upper (n := n) (by omega)).trans (Nat.mul_le_mul_left _ he)
  let w := 105*n/100 + 2*(N/169) + (271*N/1000+4) +
    (131*N/1000+4) + (50*N/1000+4)
  calc
    _ ≤ _ := Nat.mul_le_mul (show n ≤ N by unfold N; omega) hc
    _ = N^(N.sqrt/2+6)*2^w := by
      unfold w
      rw [show 4 = (2:ℕ)^2 by decide]
      simp only [pow_add,pow_mul,N]
      ring
    _ ≤ 2^(N/100)*2^w := Nat.mul_le_mul_right _ (central_error hn')
    _ ≤ 4^n := by
      rw [← pow_add,show 4 = (2:ℕ)^2 by decide,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      unfold w N
      omega

private theorem sparse_growth (k : ℕ) (hk : 20 ≤ k) :
    (45*(k+2))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem sqrt_log_window {n : ℕ} (hn : 1000000 ≤ n) :
    45*(log 2 n+2) ≤ n.sqrt := by
  have hs : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hk : 19 ≤ log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  by_cases h : 20 ≤ log 2 n
  · exact Nat.le_sqrt'.mpr ((sparse_growth _ h).trans (Nat.pow_log_le_self 2 (by omega)))
  · have : log 2 n = 19 := by omega
    omega

/-- A set containing the larger block divisor's indices and the
polynomial-weight exceptions has at most this product. -/
theorem block_set_bound {n : ℕ} (hn : 1000000 ≤ n) {S : Finset ℕ}
    (hS : ∀ p ∈ S,p ≤ 2*n) (hc : S.card ≤ n.sqrt+n.sqrt/10+6) :
    (∏ p ∈ S,p) ≤ 2^(3*n/100) := by
  have hs : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hl := sqrt_log_window hn
  have hr := Nat.sqrt_le' n
  have hm := Nat.mul_le_mul hl
    (show 100*(n.sqrt+n.sqrt/10+6) ≤ 135*n.sqrt by omega)
  have hb : (log 2 n+2)*(n.sqrt+n.sqrt/10+6) ≤ 3*n/100 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hr]
  have hpow : 2*n ≤ 2^(log 2 n+2) := by
    rw [show log 2 n+2 = log 2 n+1+1 by omega,pow_succ]
    simpa only [mul_comm] using Nat.mul_le_mul_left 2
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc
    _ ≤ ∏ _p ∈ S,2*n := prod_le_prod' hS
    _ = (2*n)^S.card := prod_const _
    _ ≤ (2^(log 2 n+2))^(n.sqrt+n.sqrt/10+6) :=
      (Nat.pow_le_pow_left hpow _).trans (Nat.pow_le_pow_right (by positivity) hc)
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hb

/-- The two complementary-divisor images, the polynomial exceptions,
and bounded endpoint corrections cost less than five percent. -/
theorem short_set_bound {n : ℕ} (hn : 1000000 ≤ n) {S : Finset ℕ}
    (hS : ∀ p ∈ S,p ≤ 2*n) (hc : S.card ≤ 2*n.sqrt+n.sqrt/10+20) :
    (∏ p ∈ S,p) ≤ 2^(48*n/1000) := by
  have hs : 1000 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hl := sqrt_log_window hn
  have hr := Nat.sqrt_le' n
  have hm := Nat.mul_le_mul hl
    (show 1000*(2*n.sqrt+n.sqrt/10+20) ≤ 2160*n.sqrt by omega)
  have hb : (log 2 n+2)*(2*n.sqrt+n.sqrt/10+20) ≤ 48*n/1000 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hr]
  have hpow : 2*n ≤ 2^(log 2 n+2) := by
    rw [show log 2 n+2 = log 2 n+1+1 by omega,pow_succ]
    simpa only [mul_comm] using Nat.mul_le_mul_left 2
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc
    _ ≤ ∏ _p ∈ S,2*n := prod_le_prod' hS
    _ = (2*n)^S.card := prod_const _
    _ ≤ (2^(log 2 n+2))^(2*n.sqrt+n.sqrt/10+20) :=
      (Nat.pow_le_pow_left hpow _).trans (Nat.pow_le_pow_right (by positivity) hc)
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hb

end TaylorGalois.Primes.HalfSharper
