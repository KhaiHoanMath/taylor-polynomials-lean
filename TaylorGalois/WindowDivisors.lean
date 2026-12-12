import TaylorGalois.Primes

/-!
# Covering the prime divisors below the central window

Write N = 2n. For p² > N the central binomial coefficient has a
factor p precisely when t = ⌊N/p⌋ is odd. For 3 ≤ t < 169, one of
the decompositions

* 1/3 = 1/4 + 1/12
* 1/5 = 1/6 + 1/30
* 1/12 = 1/14 + 1/84

produces a carry. The three corresponding binomial coefficients,
with one extra factor each to handle rounding, cover all these primes.
-/

namespace TaylorGalois.Primes
open Nat Finset

def cost (N a b : ℕ) :=
  (N/a + N/b + 1) * (N/a + N/b).choose (N/a)

theorem cost_pos (N a b : ℕ) : 0 < cost N a b :=
  Nat.mul_pos (Nat.succ_pos _) (choose_pos (Nat.le_add_right _ _))

private theorem val_fact {p m : ℕ} (hp : p.Prime) (hm : m < p^2) :
    m.factorial.factorization p = m / p := by
  by_cases hz : m = 0
  · simp [hz]
  rw [factorization_factorial hp (log_lt_of_lt_pow hz hm)]
  simp

private theorem carry {p A B : ℕ} (hp : p.Prime) (h : A+B+1 < p^2)
    (hc : A/p + B/p < (A+B+1)/p) :
    p ∣ (A+B+1) * (A+B).choose A := by
  have he : (A+B+1) * (A+B).choose A * A.factorial * B.factorial = (A+B+1).factorial := by
    rw [mul_assoc, mul_assoc, ← mul_assoc ((A+B).choose A), factorial_succ]
    have hc' := choose_mul_factorial_mul_factorial (show A ≤ A+B by omega)
    congr 1
    rwa [Nat.add_sub_cancel_left] at hc'
  have hn : (A+B+1) * (A+B).choose A ≠ 0 :=
    (Nat.mul_pos (by omega) (choose_pos (by omega))).ne'
  have hv := congrArg (fun m : ℕ => m.factorization p) he
  simp only [factorization_mul (mul_ne_zero hn (factorial_ne_zero A)) (factorial_ne_zero B),
    factorization_mul hn (factorial_ne_zero A), Finsupp.add_apply,
    val_fact hp h, val_fact hp (show A < p^2 by omega), val_fact hp (show B < p^2 by omega)] at hv
  exact (hp.dvd_iff_one_le_factorization hn).mpr (by omega)

theorem swap_div (N p d : ℕ) : N/p/d = N/d/p := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]


private theorem cover {p N d a b : ℕ} (hp : p.Prime)
    (ha : N/a + N/b + 1 ≤ N) (hs : N < p^2)
    (h : N/d ≤ N/a + N/b + 1) (ht : N/p/a + N/p/b < N/p/d) :
    p ∣ cost N a b := by
  rw [swap_div N p a, swap_div N p b, swap_div N p d] at ht
  exact carry hp (ha.trans_lt hs) (ht.trans_le (Nat.div_le_div_right h))

private theorem covers : ∀ t : Fin 169, 3 ≤ t.val → t.val % 2 = 1 →
    t.val/4 + t.val/12 < t.val/3 ∨ t.val/6 + t.val/30 < t.val/5 ∨
      t.val/14 + t.val/84 < t.val/12 := by
  decide +kernel

private theorem odd_quotient {p n : ℕ} (hp : p.Prime) (hs : 2*n < p^2)
    (hd : p ∣ n.centralBinom) : 2*n/p % 2 = 1 := by
  have he : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    rw [centralBinom_eq_two_mul_choose]
    have h := choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rwa [show 2*n-n=n by omega] at h
  have hv := congrArg (fun m : ℕ => m.factorization p) he
  have hn := (centralBinom_pos n).ne'
  simp only [factorization_mul (mul_ne_zero hn (factorial_ne_zero n)) (factorial_ne_zero n),
    factorization_mul hn (factorial_ne_zero n), Finsupp.add_apply,
    val_fact hp hs, val_fact hp (show n < p^2 by omega)] at hv
  have h1 := (hp.dvd_iff_one_le_factorization hn).mp hd
  have h2 := swap_div (2*n) p 2
  rw [Nat.mul_div_cancel_left _ (by decide)] at h2
  omega


def envelope (n : ℕ) :=
  (∏ p ∈ window n, p) * (n+1) * primorial (2*n/169) *
    cost (2*n) 4 12 * cost (2*n) 6 30 * cost (2*n) 14 84

theorem envelope_pos (n : ℕ) : 0 < envelope n := by
  have h : 0 < ∏ p ∈ window n, p := prod_pos fun _ hp => (mem_filter.mp hp).2.pos
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos h (Nat.succ_pos _)) (primorial_pos _)) (cost_pos ..))
    (cost_pos ..)) (cost_pos ..)

theorem dvd_envelope {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hs : 2*n < p^2) (hd : p ∣ n.centralBinom) (hu : p ≤ 2*n) :
    p ∣ envelope n := by
  unfold envelope
  by_cases h : n < p
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl|h'
    · exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p => p)
        (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h',hu⟩,hp⟩)) _
  have ho := odd_quotient hp hs hd
  have ht : 2 ≤ 2*n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  by_cases hq : 169 ≤ 2*n/p
  · have hl : p ≤ 2*n/169 := by
      rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp hq
    have hpr : p ∣ primorial (2*n/169) :=
      dvd_prod_of_mem (fun p => p) (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hpr _) _) _) _
  have hh := covers ⟨2*n/p, by omega⟩ (show 3 ≤ 2*n/p by omega) ho
  simp only at hh
  rcases hh with h1 | h2 | h3
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact cover hp (by omega) hs (by omega) h1
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    exact cover hp (by omega) hs (by omega) h2
  · apply dvd_mul_of_dvd_right
    exact cover hp (by omega) hs (by omega) h3


private theorem small_primes {s : ℕ} (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ p ≤ s) : S.card ≤ s/2 + 1 := by
  let f (p : ℕ) := if p = 2 then 0 else p/2
  have hm : ∀ p ∈ S, f p ∈ range (s/2+1) := by
    intro p hp
    have := (h p hp).2
    unfold f
    rw [mem_range]
    split <;> omega
  have hi : Set.InjOn f ↑S := by
    intro p hp q hq he
    have h1 := (h p hp).1
    have h2 := (h q hq).1
    have := h1.two_le
    have := h2.two_le
    have := h1.eq_two_or_odd
    have := h2.eq_two_or_odd
    unfold f at he
    split_ifs at he <;> omega
  exact (card_le_card_of_injOn f hm hi).trans (card_range _).le


/-- A single bound tracking the full central binomial coefficient. -/
theorem central_upper {n : ℕ} (hn : 2 ≤ n) :
    n.centralBinom ≤ (2*n) ^ (sqrt (2*n)/2 + 1) * envelope n := by
  let S := (range (2*n+1)).filter (fun p => p.Prime ∧ p ∣ n.centralBinom)
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hprod : ∏ p ∈ S, f p = n.centralBinom := by
    refine Eq.trans ?_ (prod_pow_factorization_centralBinom n)
    apply prod_filter_of_ne
    intro p _ hne
    constructor
    · by_contra h
      simp [f, factorization_eq_zero_of_not_prime n.centralBinom h] at hne
    · by_contra h
      simp [f, factorization_eq_zero_of_not_dvd h] at hne
  let P (p : ℕ) := p ≤ sqrt (2*n)
  have hc : (S.filter P).card ≤ sqrt (2*n)/2 + 1 := by
    apply small_primes
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp).2.1,hp'⟩
  have hsmall : ∏ p ∈ S.filter P, f p ≤ (2*n) ^ (sqrt (2*n)/2 + 1) := by
    refine (prod_le_prod' (fun p _ => show f p ≤ 2*n from
      pow_factorization_choose_le (by omega : 0 < 2*n))).trans ?_
    rw [prod_const]
    exact pow_right_mono₀ (show 1 ≤ 2*n by omega) hc
  have hbig : ∏ p ∈ S.filter (fun p => ¬ P p), f p ≤ envelope n := by
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hp' := (mem_filter.mp h1).2.1
      refine (pow_right_mono₀ hp'.one_lt.le ?_).trans (pow_one p).le
      exact factorization_choose_le_one (sqrt_lt'.mp (not_le.mp h2))
    apply Nat.le_of_dvd (envelope_pos n)
    apply prod_primes_dvd
    · intro p hp
      exact ((mem_filter.mp (mem_filter.mp hp).1).2.1).prime
    · intro p hp
      obtain ⟨hp,hs⟩ := mem_filter.mp hp
      obtain ⟨h1,hp,hd⟩ := mem_filter.mp hp
      exact dvd_envelope hn hp (sqrt_lt'.mp (not_le.mp hs)) hd
        (Nat.le_of_lt_succ (mem_range.mp h1))
  rw [← hprod, ← prod_filter_mul_prod_filter_not S P]
  exact Nat.mul_le_mul hsmall hbig

end TaylorGalois.Primes

