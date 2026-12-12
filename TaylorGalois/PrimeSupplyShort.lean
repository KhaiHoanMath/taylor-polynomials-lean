import TaylorGalois.WindowHigh

/-!
# A short second cycle whose length does not divide the degree

Each divisor of `n` has at least one member of its complementary pair
at most `√n`. We remove the corresponding at most `2√n` prime values
and a bounded number of endpoint values from the upper prime interval.
-/

namespace TaylorGalois.Primes
open Finset

private theorem short_growth (k : ℕ) (hk : 23 ≤ k) : (110 * (k + 2)) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

private theorem short_cost {n : ℕ} (hn : 10000000 ≤ n) :
    (2 * n) ^ (2 * n.sqrt + 10) ≤ 2 ^ (n / 50) := by
  have hk : 23 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  have h₁ : 110 * (Nat.log 2 n + 2) ≤ n.sqrt :=
    Nat.le_sqrt'.mpr ((short_growth _ hk).trans (Nat.pow_log_le_self 2 (by omega)))
  have h₂ : (2 * n.sqrt + 10) * 50 ≤ 110 * n.sqrt := by omega
  have h₃ := (Nat.mul_le_mul_right n.sqrt h₁).trans (Nat.sqrt_le n)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hb : 2 * n ≤ 2 ^ (Nat.log 2 n + 2) := by
    rw [pow_succ' 2 (Nat.log 2 n + 1)]
    exact Nat.mul_le_mul_left 2 hu.le
  apply le_trans (Nat.pow_le_pow_left hb _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ h₂).trans (le_trans (le_of_eq (by ring)) h₃)

private theorem complementary_small {n d : ℕ} (hd : d ∣ n) (hl : n.sqrt < d) :
    n / d ≤ n.sqrt := by
  by_contra! he
  have h := Nat.mul_le_mul hl he
  rw [Nat.mul_div_cancel' hd] at h
  exact (Nat.lt_succ_sqrt n).not_ge h

private theorem short_card {n : ℕ} (hn : 10000000 ≤ n) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p ∈ window n ∧ 3 * n < 2 * p)
    (hbad : ∀ j : ℕ, (2 * j + 1).Prime → 4 * (n - j) + 7 ≤ n → j + 2 ≤ n → n - j ∣ n) :
    S.card ≤ 2 * n.sqrt + 10 := by
  let A := (range (n.sqrt + 1)).image (fun d => 2 * (n - d) + 1)
  let B := (range (n.sqrt + 1)).image (fun e => 2 * (n - n / e) + 1)
  let C := Icc (3 * n / 2) (3 * n / 2 + 5)
  let D := Icc (2 * n - 1) (2 * n)
  have hsub : S ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro p hp
    obtain ⟨hwin, hhigh⟩ := hs p hp
    obtain ⟨hp', hpr⟩ := mem_filter.mp hwin
    have := mem_Ioc.mp hp'
    have := hpr.eq_two_or_odd
    have he : p = 2 * (p / 2) + 1 := by omega
    by_cases hl : 4 * (n - p / 2) + 7 ≤ n
    · by_cases hu : p / 2 + 2 ≤ n
      · have hd := hbad (p / 2) (by rw [← he]; exact hpr) hl hu
        apply mem_union_left
        rcases le_or_gt (n - p / 2) n.sqrt with h | h
        · apply mem_union_left
          exact mem_image.mpr ⟨n - p / 2, mem_range.mpr (Nat.lt_succ_of_le h), by omega⟩
        · apply mem_union_right
          refine mem_image.mpr ⟨n / (n - p / 2),
            mem_range.mpr (Nat.lt_succ_of_le (complementary_small hd h)), ?_⟩
          rw [Nat.div_div_self hd (by omega)]
          omega
      · exact mem_union_right _ (mem_union_right _ (mem_Icc.mpr (by omega)))
    · exact mem_union_right _ (mem_union_left _ (mem_Icc.mpr (by omega)))
  have ha : A.card ≤ n.sqrt + 1 := card_image_le.trans (card_range _).le
  have hb : B.card ≤ n.sqrt + 1 := card_image_le.trans (card_range _).le
  have hc : C.card ≤ 6 := by unfold C; rw [Nat.card_Icc]; omega
  have hd : D.card ≤ 2 := by unfold D; rw [Nat.card_Icc]; omega
  have hab := card_union_le A B
  have hcd := card_union_le C D
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (by omega)

/-- A product lower bound on any subset of the upper window suffices. -/
theorem avoid_divisor_of_product {n : ℕ} (hn : 10000000 ≤ n) {S : Finset ℕ}
    (hs : ∀ p ∈ S, p ∈ window n ∧ 3 * n < 2 * p)
    (hprod : 2 ^ (n / 50) < ∏ p ∈ S, p) :
    ∃ j : ℕ, (2 * j + 1).Prime ∧ 4 * (n - j) + 7 ≤ n ∧ j + 2 ≤ n ∧ ¬ (n - j) ∣ n := by
  by_contra! h
  apply hprod.not_ge
  calc
    _ ≤ ∏ _p ∈ S, 2 * n := prod_le_prod' fun p hp =>
      (mem_Ioc.mp (mem_filter.mp (hs p hp).1).1).2
    _ ≤ _ := by
      rw [prod_const]
      exact (Nat.pow_le_pow_right (by omega : 0 < 2 * n)
        (short_card hn hs h)).trans (short_cost hn)

/-- A central witness with the second cycle short and not dividing the degree. -/
theorem avoid_divisor {n : ℕ} (hn : 10000000 ≤ n) :
    ∃ j : ℕ, (2 * j + 1).Prime ∧ 4 * (n - j) + 7 ≤ n ∧ j + 2 ≤ n ∧ ¬ (n - j) ∣ n :=
  avoid_divisor_of_product hn (fun _ hp => mem_filter.mp hp) (high_product hn)

end TaylorGalois.Primes

