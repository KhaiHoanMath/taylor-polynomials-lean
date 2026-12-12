import TaylorGalois.PrimeSupply

/-!
# A uniform elementary lower bound for the number of large prime factors

All estimates are in natural numbers. We use `2^80` as a convenient
cutoff so that the small primes can be handled by elementary powers.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat

private theorem growth (l : ℕ) (hl : 32 ≤ l) : 32768 * (l + 1) ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem root_growth {k : ℕ} (hk : 2 ^ 20 ≤ k) : k + 1 ≤ 2 ^ (k / 32768) :=
  le_trans (by omega) (growth (k / 32768) (by omega))

private theorem root_cost {n k B : ℕ} (hlo : k ^ 4 ≤ n) (hhi : n < (k + 1) ^ 4)
    (hB : B ≤ (k + 1) ^ 5) (hk : 2 ^ 20 ≤ k) :
    B ^ (B.sqrt + n.sqrt) ≤ 2 ^ (n / 1024) := by
  have hk1 : 0 < k := by omega
  have hk2 : 0 < k + 1 := by omega
  have hbound : B.sqrt + n.sqrt ≤ 4 * k ^ 3 := by
    have hb6 : B ≤ ((k + 1) ^ 3) ^ 2 := by
      rw [← pow_mul]
      exact hB.trans (Nat.pow_le_pow_right hk2 (by decide))
    have hn6 : n ≤ ((k + 1) ^ 3) ^ 2 := by
      rw [← pow_mul]
      exact hhi.le.trans (Nat.pow_le_pow_right hk2 (by decide))
    have hs : B.sqrt ≤ (k + 1) ^ 3 :=
      (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
        ((Nat.sqrt_le' _).trans hb6)
    have hs' : n.sqrt ≤ (k + 1) ^ 3 :=
      (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
        ((Nat.sqrt_le' _).trans hn6)
    have hd := Nat.pow_le_pow_left (show 5 * (k + 1) ≤ 6 * k by omega) 3
    rw [mul_pow, mul_pow 6] at hd
    omega
  have hfinal : (k / 32768 * 5) * (4 * k ^ 3) ≤ n / 1024 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    calc
      _ = 20480 * (k / 32768) * k ^ 3 := by ring
      _ ≤ k * k ^ 3 := Nat.mul_le_mul_right _ (by have := Nat.mul_div_le k 32768; omega)
      _ = k ^ 4 := by ring
      _ ≤ n := hlo
  calc
    _ ≤ ((2 ^ (k / 32768)) ^ 5) ^ (B.sqrt + n.sqrt) :=
      Nat.pow_le_pow_left (hB.trans (Nat.pow_le_pow_left (root_growth hk) _)) _
    _ ≤ ((2 ^ (k / 32768)) ^ 5) ^ (4 * k ^ 3) := Nat.pow_le_pow_right (by positivity) hbound
    _ = 2 ^ (k / 32768 * 5 * (4 * k ^ 3)) := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hfinal

/-- Even if each small prime and each of `√n` large primes contributes
the full size of the largest term, their combined contribution is small. -/
theorem small_cost_refined {n B b : ℕ} (hn : 2 ^ 80 ≤ n) (hb : b ^ 4 ≤ n)
    (hB : B ≤ (b + 1) * n) : B ^ (B.sqrt + n.sqrt) ≤ 2 ^ (n / 1024) := by
  let k := n.sqrt.sqrt
  have hlo : k ^ 4 ≤ n := by
    rw [show 4 = 2 * 2 by decide, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' n.sqrt) _).trans (Nat.sqrt_le' n)
  have hhi : n < (k + 1) ^ 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, ← Nat.sqrt_lt', ← Nat.sqrt_lt']
    exact Nat.lt_succ_self k
  have hbk : b ≤ k := by
    by_contra! h'
    exact not_le_of_gt hhi ((Nat.pow_le_pow_left h' 4).trans hb)
  have hk : 2 ^ 20 ≤ k := by
    by_contra! h'
    have hpow := Nat.pow_le_pow_left h' 4
    rw [← pow_mul] at hpow
    exact not_le_of_gt hhi (hpow.trans hn)
  apply root_cost hlo hhi _ hk
  rw [pow_succ']
  exact hB.trans (Nat.mul_le_mul (Nat.add_le_add_right hbk _) hhi.le)

theorem small_cost {n B b : ℕ} (hn : 2 ^ 80 ≤ n) (hb : b ^ 4 ≤ n)
    (hB : B ≤ (b + 1) * n) : B ^ (B.sqrt + n.sqrt) ≤ 2 ^ (n / 32) :=
  (small_cost_refined hn hb hB).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem sparse_choose {n m N : ℕ} (hn : 100 ≤ n) (hm : m ≤ N)
    (hl : 99 * n ≤ 100 * m) (hu : 100 * N ≤ 101 * n) :
    N.choose m ≤ 2 ^ (n / 4) := by
  have hterm : (16 : ℕ) ^ m * N.choose m ≤ 17 ^ N := by
    rw [show 17 = 16 + 1 by decide, add_pow]
    simp only [one_pow, mul_one, Nat.cast_id]
    exact single_le_sum (f := fun i => 16 ^ i * N.choose i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hm))
  have hpower : (17 : ℕ) ^ N ≤ 2 ^ (4 * m + n / 4) := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm N, pow_mul]
    have hpow := Nat.pow_le_pow_left (by decide : 17 ^ 10 ≤ 2 ^ 41) N
    rw [← pow_mul 2] at hpow
    exact hpow.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_add, pow_mul] at hpower
  exact Nat.le_of_mul_le_mul_left (hterm.trans hpower) (by positivity)

private theorem factorial_lower {m t : ℕ} (ht : t.Prime) :
    ((m / t) !).factorization t + m / t ≤ (m !).factorization t := by
  rw [← Nat.factorization_factorial_mul ht]
  exact Nat.factorization_le_factorization_of_dvd_right
    (Nat.factorial_dvd_factorial (Nat.mul_div_le m t)) (factorial_ne_zero _) (factorial_ne_zero _)


private theorem contradict_three {n m N : ℕ} (hn : 1000 ≤ n)
    (hl : 99 * n ≤ 100 * m) (hu : 100 * N ≤ 101 * n) :
    ¬ 3 ^ m * 3 ^ (m !).factorization 3 ≤ 2 ^ (n / 16) * 4 ^ N := by
  intro h
  rw [← pow_add, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add] at h
  have hval := factorial_lower (m := m) Nat.prime_three
  have hval' := factorial_lower (m := m / 3) Nat.prime_three
  have he : (n / 16 + 2 * N) * 2 < 3 * (m + (m !).factorization 3) := by omega
  have hs := Nat.pow_le_pow_left h 2
  rw [← pow_mul, ← pow_mul, Nat.mul_comm _ 2, pow_mul] at hs
  have hm := Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) (m + (m !).factorization 3)
  rw [← pow_mul 2] at hm
  exact (not_lt_of_ge (hm.trans hs)) (Nat.pow_lt_pow_right (by decide) he)

private theorem contradict_four {n m N : ℕ} (hn : 1000 ≤ n)
    (hl : 99 * n ≤ 100 * m) (hu : 100 * N ≤ 101 * n) :
    ¬ 4 ^ m * 2 ^ (m !).factorization 2 ≤ 2 ^ (n / 16) * 4 ^ N := by
  intro h
  rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h
  have hval := factorial_lower (m := m) Nat.prime_two
  exact not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem contradict_five {n m N : ℕ} (hn : 1000 ≤ n)
    (hl : 99 * n ≤ 100 * m) (hu : 100 * N ≤ 101 * n) :
    ¬ 5 ^ m ≤ 2 ^ (n / 16) * 4 ^ N := by
  intro h
  rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add] at h
  have hs := Nat.pow_le_pow_left h 4
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m 4, pow_mul] at hs
  have hm := Nat.pow_le_pow_left (by decide : 2 ^ 9 ≤ 5 ^ 4) m
  rw [← pow_mul 2] at hm
  exact (not_lt_of_ge (hm.trans hs)) (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem contradict_two {n m N : ℕ} (hn : 1000 ≤ n) (hm : m ≤ N)
    (hl : 99 * n ≤ 100 * m) (hu : 100 * N ≤ 101 * n) :
    ¬ 2 ^ m * 2 ^ (m !).factorization 2 ≤ 2 ^ (n / 16) * (4 ^ (3 * m / 4) * N.choose m) := by
  intro h
  have hh := h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (sparse_choose (by omega : 100 ≤ n) hm hl hu)))
  rw [show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add, ← pow_add] at hh
  have hval := factorial_lower (m := m) Nat.prime_two
  have hval' := factorial_lower (m := m / 2) Nat.prime_two
  have hval'' := factorial_lower (m := m / 2 / 2) Nat.prime_two
  exact not_lt_of_ge hh (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Even after discarding up to `√n` prime factors, the product
of the remaining distinct prime factors above the cutoff exceeds
`2^(n/32)`. -/
theorem large_product {A b m n N : ℕ}
    (hA : 0 < A) (h : A.Coprime b) (hb : 2 ≤ b)
    (hn : 2 ^ 80 ≤ n) (hn' : b ^ 4 ≤ n) (hm : m ≤ N)
    (hl : 99 * n ≤ 100 * m) (hu : 100 * N ≤ 101 * n)
    (hB : 100 * (A + b * m) ≤ 100 * (b * n) + n)
    (s : Finset ℕ) (hcard : s.card ≤ n.sqrt) :
    2 ^ (n / 32) < ∏ p ∈ above (progression A b m) N \ s, p := by
  by_contra! hc
  have hn0 : 1000 ≤ n := by omega
  let B := A + b * m
  let S := above (progression A b m) N
  have hcost := small_cost hn hn' (B := B) (by unfold B; rw [Nat.add_mul]; omega)
  have hpos : 0 < B := Nat.add_pos_left hA _
  have hbad : ∏ p ∈ S ∩ s, p ≤ B ^ n.sqrt := by
    calc
      _ ≤ ∏ _p ∈ S ∩ s, B := by
        apply prod_le_prod'
        intro p hp
        obtain ⟨-, i, hi, hd⟩ := (prime_factor_iff hA).mp (mem_filter.mp (mem_inter.mp hp).1).1
        exact (Nat.le_of_dvd (Nat.add_pos_left hA _) hd).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left b hi) A)
      _ = B ^ (S ∩ s).card := by rw [prod_const]
      _ ≤ _ := Nat.pow_le_pow_right hpos ((card_le_card inter_subset_right).trans hcard)
  have hs : B ^ B.sqrt * (∏ p ∈ S, p) ≤ 2 ^ (n / 16) := by
    rw [← prod_inter_mul_prod_sdiff S s, ← Nat.mul_assoc]
    have hcost' := (Nat.mul_le_mul_left (B ^ B.sqrt) hbad).trans
      (by rwa [← pow_add] : B ^ B.sqrt * B ^ n.sqrt ≤ 2 ^ (n / 32))
    refine (Nat.mul_le_mul hcost' hc).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hb2 : b = 2
  · subst b
    have hu' := excess_prod_upper_odd hA h (N := N) (by omega) hm (by omega)
    have hb' := excess_prod_lower (m := m) hA h Nat.prime_two (dvd_refl _)
    exact contradict_two hn0 hm hl hu (hb'.trans (hu'.trans (Nat.mul_le_mul_right _ hs)))
  have hu' := (excess_prod_upper hA h (N := N)).trans (Nat.mul_le_mul_right _ hs)
  by_cases hb3 : b = 3
  · subst b
    have hb' := excess_prod_lower (m := m) hA h Nat.prime_three (dvd_refl _)
    exact contradict_three hn0 hl hu (hb'.trans hu')
  by_cases hb4 : b = 4
  · subst b
    have hb' := excess_prod_lower (m := m) hA h Nat.prime_two (by decide)
    exact contradict_four hn0 hl hu (hb'.trans hu')
  have ht := Nat.minFac_prime (by omega : b ≠ 1)
  have hb' := excess_prod_lower (m := m) hA h ht (Nat.minFac_dvd b)
  apply contradict_five hn0 hl hu
  refine le_trans (Nat.pow_le_pow_left (show 5 ≤ b by omega) m) ?_
  exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos ht.pos _)) (hb'.trans hu')

/-- The terminal point of the progression is at most `bn+n/100`, the length
is at least `0.99n`, and the required lower cutoff is at most `1.01n`.
There are more than `√n` distinct prime divisors above that cutoff. -/
theorem many_large_primes {A b m n N : ℕ}
    (hA : 0 < A) (h : A.Coprime b) (hb : 2 ≤ b)
    (hn : 2 ^ 80 ≤ n) (hn' : b ^ 4 ≤ n) (hm : m ≤ N)
    (hl : 99 * n ≤ 100 * m) (hu : 100 * N ≤ 101 * n)
    (hB : 100 * (A + b * m) ≤ 100 * (b * n) + n) :
    n.sqrt < (above (progression A b m) N).card := by
  by_contra! hc
  have hh := large_product hA h hb hn hn' hm hl hu hB _ hc
  simp only [sdiff_self, Finset.bot_eq_empty, prod_empty] at hh
  exact not_lt_of_ge (show 0 < 2 ^ (n / 32) by positivity) hh

end TaylorGalois.PrimeSupply

