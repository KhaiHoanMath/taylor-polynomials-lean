import TaylorGalois.WindowPrimeLower

/-!
# Prime supply for sections with denominator powers

We use the project's Chebyshev bounds instead of a prime number theorem.
In the window from n/2 to 5n/6 the quotient kd/(n-p), if integral, is
at most 6k for d ≤ n. Distinct primes give distinct quotients. This
avoids any uniform divisor bound on kd.
-/

open Finset Nat
namespace TaylorGalois.Polylog

def primes (n : ℕ) : Finset ℕ :=
  (Ioc (n/2) (5*n/6)).filter Nat.Prime

theorem mem_primes {n p : ℕ} :
    p ∈ primes n ↔ n < 2*p ∧ 6*p ≤ 5*n ∧ p.Prime := by
  simp only [primes,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨by omega,by omega,hp⟩
  · rintro ⟨hl,hu,hp⟩
    exact ⟨⟨by omega,by omega⟩,hp⟩

theorem primes_card {n : ℕ} (hn : 2^82 ≤ n) :
    6*n.sqrt + 1 < (primes n).card := by
  by_contra! hc
  let s := (range (5*n/6+1)).filter Nat.Prime
  have h₁ : s.filter (fun p => p ≤ n/2) = (range (n/2+1)).filter Nat.Prime := by
    ext p
    simp only [s,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨by omega,hp⟩
    · rintro ⟨h,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩
  have h₂ : s.filter (fun p => ¬p ≤ n/2) = primes n := by
    ext p
    simp only [s,primes,mem_filter,mem_range,mem_Ioc]
    constructor
    · rintro ⟨⟨h,hp⟩,h'⟩
      exact ⟨⟨by omega,by omega⟩,hp⟩
    · rintro ⟨⟨h,h'⟩,hp⟩
      exact ⟨⟨by omega,hp⟩,by omega⟩
  have he : primorial (5*n/6) = primorial (n/2) * ∏ p ∈ primes n, p := by
    change (∏ p ∈ s,p) = _
    rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ n/2), h₁, h₂, primorial]
  have hsmall : (∏ p ∈ primes n, p) ≤ 2^(7*n/100) := by
    apply le_trans _ (Primes.Bias.small_limit (show 20000000 ≤ n by omega))
    calc
      _ ≤ ∏ _p ∈ primes n,n := prod_le_prod' fun p hp => by
        obtain ⟨_,h,_⟩ := mem_primes.mp hp
        omega
      _ ≤ _ := by
        rw [prod_const]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbound := Primes.prime_lower (show 2^80 ≤ 5*n/6 by omega)
  rw [he] at hbound
  have h := lt_of_lt_of_le hbound (Nat.mul_le_mul (primorial_le_four_pow _) hsmall)
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add] at h
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

theorem avoiding_prime {n k d : ℕ} (hn : 2^82 ≤ n) (hk : 0 < k) (hkn : k^2 ≤ n)
    (hd : 0 < d) (hdn : d ≤ n) : ∃ p ∈ primes n, ¬ n-p ∣ k*d := by
  by_contra! hc
  let t (p : ℕ) := k*d/(n-p)
  have he (p : ℕ) (hp : p ∈ primes n) : t p * (n-p) = k*d :=
    Nat.div_mul_cancel (hc p hp)
  have hpos (p : ℕ) (hp : p ∈ primes n) : 0 < t p := by
    have h := he p hp
    by_contra! hz
    have h' := Nat.mul_pos hk hd
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at h
    omega
  have hcard : (primes n).card ≤ (range (6*k+1)).card := by
    apply card_le_card_of_injOn t
    · intro p hp
      obtain ⟨_,hu,_⟩ := mem_primes.mp hp
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_of_mul_le_mul_right _ (show 0 < n-p by omega)
      rw [he p hp]
      have hb : d ≤ 6*(n-p) := by omega
      simpa only [Nat.mul_assoc, Nat.mul_left_comm k 6] using Nat.mul_le_mul_left k hb
    · intro p hp q hq h
      have e := (he p hp).trans (he q hq).symm
      rw [show t p = t q from h] at e
      have ee := Nat.eq_of_mul_eq_mul_left (hpos q hq) e
      obtain ⟨_,hu,_⟩ := mem_primes.mp hp
      obtain ⟨_,hu',_⟩ := mem_primes.mp hq
      omega
  rw [card_range] at hcard
  have := Nat.le_sqrt'.mpr hkn
  have := primes_card hn
  omega

end TaylorGalois.Polylog
