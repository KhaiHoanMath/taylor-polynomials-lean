import TaylorGalois.WindowBounds

/-!
# Explicit error terms for the residue-class argument

The factors are small prime powers, primorials coming from quotients
at least 10 and 107, and at most eight omitted endpoints.
-/

namespace TaylorGalois.Primes.Bias
open Nat Finset

def small (N : ℕ) :=
  ∏ p ∈ (range (N.sqrt+1)).filter Nat.Prime, p^(6 * log p N)

theorem small_pos (N : ℕ) : 0 < small N :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

theorem small_le {N : ℕ} (h : 0 < N) : small N ≤ N^(6*(N.sqrt+1)) := by
  let S := (range (N.sqrt+1)).filter Nat.Prime
  have hs : S.card ≤ N.sqrt+1 := by
    exact (card_filter_le _ _).trans (card_range _).le
  unfold small
  refine (prod_le_prod' fun p _ => (?_ : p^(6 * log p N) ≤ N^6)).trans ?_
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ h.ne') _
  rw [prod_const, ← pow_mul]
  exact Nat.pow_le_pow_right h (Nat.mul_le_mul_left _ hs)

theorem small_val {p N : ℕ} (hp : p.Prime) (h : p ≤ N.sqrt) :
    6 * log p N ≤ (small N).factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization (small_pos _).ne']
  exact dvd_prod_of_mem (fun p => p^(6 * log p N)) (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)


def endpoints (n : ℕ) := insert (n+1) (Ioc (2*n-7) (2*n))

def ends (n : ℕ) := ∏ p ∈ endpoints n, p

theorem ends_pos (n : ℕ) : 0 < ends n := by
  apply prod_pos
  intro p hp
  simp only [endpoints, mem_insert, mem_Ioc] at hp
  omega

theorem ends_le {n : ℕ} (h : 1 ≤ n) : ends n ≤ (2*n)^8 := by
  unfold ends
  refine (prod_le_prod' fun p hp => (?_ : p ≤ 2*n)).trans ?_
  · simp only [endpoints, mem_insert, mem_Ioc] at hp
    omega
  rw [prod_const]
  apply Nat.pow_le_pow_right (by omega)
  have := card_insert_le (n+1) (Ioc (2*n-7) (2*n))
  rw [Nat.card_Ioc] at this
  unfold endpoints
  omega

def err (n : ℕ) :=
  small (2*n) * ends n ^ 2 * primorial (2*n/10) ^ 2 * primorial (2*n/107)

theorem err_pos (n : ℕ) : 0 < err n :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (small_pos _) (pow_pos (ends_pos _) _))
    (pow_pos (primorial_pos _) _)) (primorial_pos _)

theorem err_val (p n : ℕ) :
    (err n).factorization p = (small (2*n)).factorization p + 2*(ends n).factorization p +
      2*(primorial (2*n/10)).factorization p + (primorial (2*n/107)).factorization p := by
  have h1 := (small_pos (2*n)).ne'
  have h2 := (pow_pos (ends_pos n) 2).ne'
  have h3 := (pow_pos (primorial_pos (2*n/10)) 2).ne'
  rw [err, factorization_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) (primorial_ne_zero _),
    factorization_mul (mul_ne_zero h1 h2) h3, factorization_mul h1 h2]
  simp [factorization_pow, two_mul]


private theorem growth (k : ℕ) (hk : 24 ≤ k) : (100 * (k+1))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem small_limit {N : ℕ} (h : 20000000 ≤ N) :
    N ^ (6*(sqrt N+1) + 16 + 12 + 2) ≤ 2^(7*N/100) := by
  let s := sqrt N
  let k := log 2 N
  have hk : 24 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hl : 100 * (k+1) ≤ s := Nat.le_sqrt'.mpr
    ((growth k hk).trans (Nat.pow_log_le_self 2 (by omega)))
  have hs : s^2 ≤ N := Nat.sqrt_le' N
  have hb : (k+1) * (6*(s+1) + 16 + 12 + 2) ≤ 7*N/100 := by
    have hm := Nat.mul_le_mul hl (show 6*(s+1) + 16 + 12 + 2 ≤ 7*s by omega)
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm, hs]
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

theorem err_bound {n : ℕ} (h : 10000000 ≤ n) :
    err n * (2*n + 1)^6 * (2*n)^2 ≤ 2^(n+1) := by
  let N := 2*n
  have hn : 20000000 ≤ N := by unfold N; omega
  have h1 := small_le (show 0 < N by omega)
  have h2 := Nat.pow_le_pow_left (ends_le (show 1 ≤ n by omega)) 2
  have h3 := Nat.pow_le_pow_left (primorial_le_four_pow (N/10)) 2
  have h4 := primorial_le_four_pow (N/107)
  have h5 := Nat.pow_le_pow_left (show N+1 ≤ N^2 by nlinarith) 6
  have hb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
  calc
    _ ≤ _ := Nat.mul_le_mul_right (N^2) hb
    _ = N^(6*(sqrt N+1)+16+12+2) * 2^(4*(N/10) + 2*(N/107)) := by
      rw [← pow_mul 4 (N/10) 2, Nat.mul_comm (N/10) 2, pow_mul 4 2 (N/10),
        show 4 = (2:ℕ)^2 by decide]
      simp only [N, pow_add, pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (small_limit hn)
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold N
      omega

end TaylorGalois.Primes.Bias

