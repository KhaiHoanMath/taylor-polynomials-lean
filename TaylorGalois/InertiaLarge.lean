import TaylorGalois.InertiaCentral
import TaylorGalois.PrimeSupplyWindow

/-!
# Avoiding large divisors in the central-binomial window

The lower bound for the product of the primes gives a lower bound for
their number. This permits exclusion of a large divisor by counting its
multiples. Smaller divisors at least four use the progression estimate.
-/

namespace TaylorGalois.Primes
open Finset

private theorem log_budget (k : ℕ) (hk : 15 ≤ k) : 10 * (k+2) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem window_card_lower {n : ℕ} (hn : 32768 ≤ n) :
    n+1 < (Nat.log 2 n + 2)*(window n).card := by
  have hbound : 2*n ≤ 2^(Nat.log 2 n+2) := by
    rw [pow_succ 2 (Nat.log 2 n + 1)]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  have h : 2^(n+1) < 2^((Nat.log 2 n+2)*(window n).card) := by
    apply lt_of_lt_of_le (two_pow_lt_window_large hn)
    rw [pow_mul, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp =>
      (mem_Ioc.mp (mem_filter.mp hp).1).2.trans hbound
  exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h

private theorem card_multiples {n q : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ∈ window n ∧ q ∣ p/2) : s.card ≤ n/q + 1 := by
  let f (p : ℕ) := p/2/q
  have hm (p : ℕ) (hp : p ∈ s) : f p ∈ range (n/q+1) := by
    have hu := (mem_Ioc.mp (mem_filter.mp (hs _ hp).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p/2 ≤ n)))
  have inj : Set.InjOn f ↑s := by
    intro p hp t ht he
    have hh := congrArg (fun a : ℕ => a*q) he
    dsimp only [f] at hh
    rw [Nat.div_mul_cancel (hs _ hp).2, Nat.div_mul_cancel (hs _ ht).2] at hh
    obtain ⟨hpl,hpp⟩ := mem_filter.mp (hs _ hp).1
    obtain ⟨htl,htp⟩ := mem_filter.mp (hs _ ht).1
    have := mem_Ioc.mp hpl
    have := mem_Ioc.mp htl
    have := hpp.eq_two_or_odd
    have := htp.eq_two_or_odd
    omega
  exact (card_le_card_of_injOn f hm inj).trans (card_range _).le

private theorem card_tail {n : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ∈ window n ∧ 2*n < p+3) : s.card ≤ 3 := by
  have hsub : s ⊆ Icc (2*n-2) (2*n) := by
    intro p hp
    obtain ⟨hw,hl⟩ := hs p hp
    have := mem_Ioc.mp (mem_filter.mp hw).1
    rw [mem_Icc]
    omega
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

theorem avoid_large_index {n q : ℕ} (hn : 32768 ≤ n) (hq : 10*Nat.log 2 n < q) :
    ∃ p ∈ window n, p+3 ≤ 2*n ∧ ¬q ∣ p/2 := by
  by_contra! h
  have hw : (window n).card ≤ n/q+4 := by
    rw [← card_filter_add_card_filter_not (s := window n) (fun p => p+3 ≤ 2*n)]
    have h₁ : ((window n).filter fun p => p+3 ≤ 2*n).card ≤ n/q+1 := by
      apply card_multiples
      intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      exact ⟨hp,h _ hp hl⟩
    have h₂ : ((window n).filter fun p => ¬ p+3 ≤ 2*n).card ≤ 3 := by
      apply card_tail
      intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      exact ⟨hp,not_le.mp hl⟩
    omega
  let k := Nat.log 2 n
  have hk : 15 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hb := (log_budget k hk).trans (Nat.pow_log_le_self _ (by omega : n ≠ 0))
  have hq' : 2*(k+2) ≤ q := by omega
  have ht := (Nat.mul_le_mul_right (n/q) hq').trans (Nat.mul_div_le n q)
  have hlt := (window_card_lower hn).trans_le (Nat.mul_le_mul_left (k+2) hw)
  rw [Nat.mul_add] at hlt
  rw [Nat.mul_assoc] at ht
  omega

/-- Avoidance for every index divisor at least four. -/
theorem avoid_index {n q : ℕ} (hn : 10000000 ≤ n) (hq : 4 ≤ q) :
    ∃ p ∈ window n, p+3 ≤ 2*n ∧ ¬q ∣ p/2 := by
  rcases le_or_gt q (10*Nat.log 2 n) with h|h
  · obtain ⟨p,hp,hl,ha⟩ := avoid_medium hn hq h
    refine ⟨p,hp,by omega,fun he => ha ?_⟩
    have hh := mem_Ioc.mp (mem_filter.mp hp).1
    have := (mem_filter.mp hp).2.eq_two_or_odd
    rw [show p-1 = 2*(p/2) by omega]
    exact Nat.mul_dvd_mul_left 2 he
  · exact avoid_large_index (by omega) h

end TaylorGalois.Primes
