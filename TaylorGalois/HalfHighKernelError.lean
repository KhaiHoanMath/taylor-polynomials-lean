import TaylorGalois.WindowError

/-!
# The error budget for the upper-window certificates

The finite kernels have total coefficient norm at most one hundred times
their denominator.  At the large-degree threshold, the contribution from
small primes and every factorial-ratio rounding term fits in this uniform
integer power bound.
-/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset

private theorem error_growth (k : ℕ) (hk : 80 ≤ k) :
    (100000000*(k+2))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem error_sqrt_log {N : ℕ} (hN : 2^80 ≤ N) :
    100000000*(log 2 N+2) ≤ N.sqrt :=
  Nat.le_sqrt'.mpr ((error_growth _ (Nat.le_log_of_pow_le (by decide) hN)).trans
    (Nat.pow_log_le_self 2 (by omega)))

private theorem kernel_error_hundred {N : ℕ} (hN : 2^80 ≤ N) :
    (Bias.small N*(N+1)^10)^100 ≤ 2^(N/100000) := by
  have hsmall := Bias.small_le (show 0 < N by omega)
  have hlog := error_sqrt_log hN
  have hs : 4 ≤ N.sqrt := by omega
  have hsq := Nat.sqrt_le' N
  have hm := Nat.mul_le_mul hlog
    (show 10000000*(6*(N.sqrt+1)+10) ≤ 100000000*N.sqrt by omega)
  have hexp : (log 2 N+2)*(6*(N.sqrt+1)+10)*100 ≤ N/100000 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hsq]
  have hpow : N+1 ≤ 2^(log 2 N+2) := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hm := Nat.pow_le_pow_right (n:=2) (by decide)
      (show log 2 N+1 ≤ log 2 N+2 by omega)
    omega
  have hb : Bias.small N*(N+1)^10 ≤ (N+1)^(6*(N.sqrt+1)+10) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (hsmall.trans
      (Nat.pow_le_pow_left (show N ≤ N+1 by omega) _))
  calc
    _ ≤ ((N+1)^(6*(N.sqrt+1)+10))^100 := Nat.pow_le_pow_left hb _
    _ ≤ ((2^(log 2 N+2))^(6*(N.sqrt+1)+10))^100 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left hpow _) _
    _ = 2^((log 2 N+2)*(6*(N.sqrt+1)+10)*100) := by simp only [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

theorem kernel_error_bound {N W D : ℕ} (hN : 2^80 ≤ N) (hW : W ≤ 100*D) :
    (Bias.small N)^W*(N+1)^(10*W) ≤ 2^(D*(N/100000)) := by
  have hpos : 0 < Bias.small N*(N+1)^10 :=
    Nat.mul_pos (Bias.small_pos N) (Nat.pow_pos (by omega))
  calc
    _ = (Bias.small N*(N+1)^10)^W := by rw [mul_pow,← pow_mul]
    _ ≤ (Bias.small N*(N+1)^10)^(100*D) := Nat.pow_le_pow_right hpos hW
    _ = ((Bias.small N*(N+1)^10)^100)^D := by rw [pow_mul]
    _ ≤ (2^(N/100000))^D := Nat.pow_le_pow_left (kernel_error_hundred hN) D
    _ = _ := by rw [← pow_mul,Nat.mul_comm]

end TaylorGalois.Primes.HalfHigh
