import TaylorGalois.PrimeSupplyWindow
import TaylorGalois.WindowResidues

/-!
# The central-binomial block obstruction in every sufficiently large degree

For divisors at least four there are enough admissible indices to omit
all multiples of a second large divisor and a short interval at the top.
For two and three, the estimates for primes in prescribed residue classes
suffice, with just one exceptional prime omitted.
-/

namespace TaylorGalois.Primes
open Finset

private theorem odd_window {n p : ℕ} (_hn : 10000000 ≤ n) (hp : p ∈ window n) :
    p = 2 * (p / 2) + 1 := by
  have := mem_Ioc.mp (mem_filter.mp hp).1
  have := (mem_filter.mp hp).2.eq_two_or_odd
  omega

private theorem multiples_image {n q p : ℕ} (hn : 10000000 ≤ n)
    (hp : p ∈ window n) (hd : q ∣ p / 2) :
    p ∈ (range (n / q + 1)).image (fun i => 2 * (q * i) + 1) := by
  have := (mem_Ioc.mp (mem_filter.mp hp).1).2
  refine mem_image.mpr ⟨p / 2 / q, mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p / 2 ≤ n))), ?_⟩
  rw [Nat.mul_div_cancel' hd]
  exact (odd_window hn hp).symm

/-- More than `3√n` window primes avoid any prescribed divisor at least four. -/
theorem many_avoiding {n m : ℕ} (hn : 10000000 ≤ n) (hm : 4 ≤ m) :
    3 * n.sqrt < ((window n).filter fun p => ¬ m ∣ p / 2).card := by
  rcases le_or_gt m (10 * Nat.log 2 n) with h | h
  · exact many_medium hn hm h
  by_contra! hbad
  let s := (window n).filter fun p => m ∣ p / 2
  let t := (window n).filter fun p => ¬ m ∣ p / 2
  have hs : s.card ≤ n / m + 1 := by
    have hsub : s ⊆ (range (n / m + 1)).image (fun i => 2 * (m * i) + 1) := by
      intro p hp
      exact multiples_image hn (mem_filter.mp hp).1 (mem_filter.mp hp).2
    exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
  have hp : (∏ p ∈ s, p) ≤ 2 ^ ((Nat.log 2 n + 2) * (n / m + 1)) := by
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hb : 2 * n ≤ 2 ^ (Nat.log 2 n + 2) := by
      rw [pow_succ' 2 (Nat.log 2 n + 1)]
      exact Nat.mul_le_mul_left 2 hu.le
    calc
      _ ≤ ∏ _p ∈ s, 2 ^ (Nat.log 2 n + 2) := prod_le_prod' fun p hps =>
        (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hps).1).1).2.trans hb
      _ ≤ _ := by
        rw [prod_const, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)
  have hcost := window_small_set hn (show t ⊆ window n from filter_subset _ _)
    (show t.card ≤ 4 * n.sqrt from hbad.trans (by omega))
  have hk : 23 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  have hml := Nat.mul_le_mul_right (n / m) (show 2 * (Nat.log 2 n + 2) ≤ m by omega)
  rw [Nat.mul_assoc] at hml
  have hml' := hml.trans (Nat.mul_div_le n m)
  have := (window_square_bound hn).trans (Nat.sqrt_lt_self (by omega)).le
  apply (two_pow_lt_window_large (n := n) (by omega)).not_ge
  rw [← prod_filter_mul_prod_filter_not (window n) (fun p => m ∣ p / 2)]
  apply le_trans (Nat.mul_le_mul hp hcost)
  rw [← pow_add, Nat.mul_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


/-- A two-cycle index with both parts larger than the square root
in the range of large block divisors. -/
theorem avoid_central_pair {n m r : ℕ} (hn : 10000000 ≤ n) (hm : 4 ≤ m)
    (hr : n / r ≤ n.sqrt) :
    ∃ j : ℕ, (2 * j + 1).Prime ∧ n < 2 * j ∧ j + n.sqrt < n ∧ ¬ m ∣ j ∧ ¬ r ∣ j := by
  let A := (range (n / r + 1)).image fun i => 2 * (r * i) + 1
  let B := (Icc (n - n.sqrt) n).image fun j => 2 * j + 1
  have ha : A.card ≤ n / r + 1 := card_image_le.trans (card_range _).le
  have hb : B.card ≤ n.sqrt + 1 := card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hu : (A ∪ B).card ≤ 3 * n.sqrt := (card_union_le _ _).trans (by omega)
  have hh := many_avoiding hn hm
  have hnsub : ¬ ((window n).filter fun p => ¬ m ∣ p / 2) ⊆ A ∪ B :=
    fun h => hh.not_ge ((card_le_card h).trans hu)
  obtain ⟨p, hp, hnot⟩ := not_subset.mp hnsub
  obtain ⟨hp', hdm⟩ := mem_filter.mp hp
  have he := odd_window hn hp'
  have := mem_Ioc.mp (mem_filter.mp hp').1
  refine ⟨p / 2, ?_, by omega, ?_, hdm, ?_⟩
  · rw [← he]; exact (mem_filter.mp hp').2
  · by_contra! htop
    exact hnot (mem_union_right _ (mem_image.mpr ⟨p / 2, mem_Icc.mpr (by omega), he.symm⟩))
  · exact fun hd => hnot (mem_union_left _ (multiples_image hn hp' hd))

/-- An index outside the exceptional square-degree case of the two-cycle
criterion. -/
theorem avoid_central_large {n : ℕ} (hn : 10000000 ≤ n) :
    ∃ j : ℕ, (2 * j + 1).Prime ∧ n < 2 * j ∧ j + n.sqrt < n ∧
      (n.sqrt * n.sqrt = n → ¬ n.sqrt ∣ j) := by
  have hs : 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hr : n / n ≤ n.sqrt := by rw [Nat.div_self (by omega)]; omega
  obtain ⟨j, hp, hl, hu, hm, -⟩ := avoid_central_pair hn hs hr
  exact ⟨j, hp, hl, hu, fun _ => hm⟩


/-- The full block-divisor exclusion for the central-binomial pairs. -/
theorem avoid_central {n m r : ℕ} (hn : 10000000 ≤ n)
    (hm : 2 ≤ m) (hmr : m ≤ r) (he : m * r = n) :
    ∃ j : ℕ, (2 * j + 1).Prime ∧ n < 2 * j ∧ j + 2 ≤ n ∧ ¬ m ∣ j ∧ ¬ r ∣ j := by
  have hr0 : 0 < r := by omega
  by_cases hm2 : m = 2
  · subst m
    obtain ⟨p, hp, hu, hd⟩ := residue_window hn (d := 4) (r := 3) (by omega) (by omega)
    have ho := odd_window hn hp
    have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
    refine ⟨p / 2, ?_, by omega, by omega, by omega, ?_⟩
    · rw [← ho]; exact (mem_filter.mp hp).2
    · rintro ⟨i, hi⟩
      have hil : 2 ≤ i := by
        by_contra! hle
        have := Nat.mul_le_mul_left r (show i ≤ 1 by omega)
        omega
      have := Nat.mul_le_mul_left r hil
      omega
  by_cases hm3 : m = 3
  · subst m
    obtain ⟨p, hp, hu, hd, hne⟩ := residue_window_avoid hn (d := 3) (r := 2)
      (by omega) (by omega) (4 * r + 1)
    have ho := odd_window hn hp
    have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
    refine ⟨p / 2, ?_, by omega, by omega, by omega, ?_⟩
    · rw [← ho]; exact (mem_filter.mp hp).2
    · rintro ⟨i, hi⟩
      have hil : 2 ≤ i := by
        by_contra! hle
        have := Nat.mul_le_mul_left r (show i ≤ 1 by omega)
        omega
      have hiu : i ≤ 2 := by
        by_contra! hle
        have := Nat.mul_le_mul_left r (show 3 ≤ i by omega)
        omega
      rw [show i = 2 by omega] at hi
      omega
  have hm4 : 4 ≤ m := by omega
  have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
  have hdiv : n / r ≤ n.sqrt := by rw [← he, Nat.mul_div_cancel _ hr0, he]; exact hs
  obtain ⟨j, hp, hl, hu, h₁, h₂⟩ := avoid_central_pair hn hm4 hdiv
  exact ⟨j, hp, hl, by omega, h₁, h₂⟩

end TaylorGalois.Primes

