/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import TaylorGalois.SylvesterSchur.SylvesterSchurCore

/-!
# Prime-counting bridge lemmas

Auxiliary prime-counting and cancellation lemmas used in the Sylvester-Schur argument.

The main output is `no_large_prime_implies_n_sq_lt_k_cube`, which turns
`NoLargePrimeDividesChoose n k` into the numerical bound `n ^ 2 < k ^ 3`
for `k > 37`.
-/

open scoped BigOperators

namespace SylvesterSchur

open Nat

/-- Trivial counting bound: the number of primes up to `k` is at most `k`. -/
lemma primeCounting_le_self (k : ℕ) :
    Nat.primeCounting k ≤ k := by
  rw [← card_primesLe_eq_primeCounting]
  have hsubset : primesLe k ⊆ Finset.range (k + 1) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hssub : primesLe k ⊂ Finset.range (k + 1) := by
    refine (Finset.ssubset_iff_of_subset hsubset).2 ?_
    -- `0 ∈ range (k + 1)` but `0 ∉ primesLe k`.
    refine ⟨0, ?_, ?_⟩
    · exact Finset.mem_range.mpr (Nat.succ_pos _)
    · intro h0
      exact Nat.not_prime_zero ((Finset.mem_filter.mp h0).2)
  have hcard_lt : (primesLe k).card < (Finset.range (k + 1)).card :=
    Finset.card_lt_card hssub
  have hcard_lt' : (primesLe k).card < k + 1 := by
    simpa using hcard_lt
  exact Nat.lt_succ_iff.mp hcard_lt'

/--
Core bridge: under `NoLargePrimeDividesChoose`, cancel the `n ^ π(k)` factor.
-/
lemma pow_sub_primeCounting_le_pow
    {n k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ n)
    (hno : NoLargePrimeDividesChoose n k) :
    n ^ (k - Nat.primeCounting k) ≤ k ^ k := by
  have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hk_le
  have hpi_le : Nat.primeCounting k ≤ k := primeCounting_le_self k
  have hlow : n ^ k ≤ n.choose k * k ^ k := pow_le_choose_mul_pow hk_le
  have hhigh_choose : n.choose k ≤ n ^ Nat.primeCounting k :=
    choose_le_n_pow_primeCounting (n := n) (k := k) hk_le hno
  have hcomb : n ^ k ≤ k ^ k * n ^ Nat.primeCounting k := by
    refine le_trans hlow ?_
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_le_mul_left (k ^ k) hhigh_choose)
  have hsplitL :
      n ^ Nat.primeCounting k * n ^ (k - Nat.primeCounting k)
        ≤ k ^ k * n ^ Nat.primeCounting k := by
    calc
      n ^ Nat.primeCounting k * n ^ (k - Nat.primeCounting k) = n ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hpi_le]
      _ ≤ k ^ k * n ^ Nat.primeCounting k := hcomb
  have hsplit :
      n ^ (k - Nat.primeCounting k) * n ^ Nat.primeCounting k
        ≤ k ^ k * n ^ Nat.primeCounting k := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hsplitL
  exact Nat.le_of_mul_le_mul_right hsplit (pow_pos hn_pos _)

/-- Explicit large-range estimate: `k ≥ 180 → 3 * π(k) < k`. -/
private lemma primeCounting_lt_third_large {k : ℕ} (hk180 : 180 ≤ k) :
    3 * Nat.primeCounting k < k := by
  set q : ℕ := (k - 30) / 30
  have hq_ge5 : 5 ≤ q := by
    have hk150 : 150 ≤ k - 30 := by omega
    have hmul : 5 * 30 ≤ k - 30 := by simpa using hk150
    exact (Nat.le_div_iff_mul_le (k := 30) (by decide)).2
      (by simpa [q, Nat.mul_comm] using hmul)
  have hk_from_q : 30 * q + 30 ≤ k := by
    have hdiv : 30 * q ≤ k - 30 := by
      simpa [q] using (Nat.mul_div_le (k - 30) 30)
    omega
  have hpi_bound : Nat.primeCounting k ≤ 10 + 8 * (q + 1) := by
    have htmp :
        Nat.primeCounting' (31 + (k - 30))
          ≤ Nat.primeCounting' 31 + Nat.totient 30 * ((k - 30) / 30 + 1) :=
      Nat.primeCounting'_add_le (a := 30) (k := 31) (by decide) (by decide) (k - 30)
    have hpi31 : Nat.primeCounting' 31 = 10 := by decide
    have hphi30 : Nat.totient 30 = 8 := by decide
    have hk31 : 31 + (k - 30) = k + 1 := by omega
    have htmp' : Nat.primeCounting' (k + 1) ≤ 10 + 8 * (q + 1) := by
      simpa [hk31, hpi31, hphi30, q] using htmp
    simpa [Nat.primeCounting] using htmp'
  have hlin : 3 * (10 + 8 * (q + 1)) < 30 * q + 30 := by omega
  have h3pi_lt : 3 * Nat.primeCounting k < 30 * q + 30 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 3 hpi_bound) hlin
  exact lt_of_lt_of_le h3pi_lt hk_from_q

set_option maxRecDepth 10000 in
/-- Finite check for `38 ≤ k ≤ 179`. -/
private lemma primeCounting_lt_third_small (k : ℕ) (hk38 : 38 ≤ k) (hk179 : k ≤ 179) :
    3 * Nat.primeCounting k < k := by
  have hcheck :
      (List.range 180).all (fun t => decide (38 ≤ t → 3 * Nat.primeCounting t < t)) = true := by
    decide
  have hk_mem : k ∈ List.range 180 := by
    simpa [List.mem_range] using (Nat.lt_succ_of_le hk179)
  have hk_dec : decide (38 ≤ k → 3 * Nat.primeCounting k < k) = true :=
    (List.all_eq_true.mp hcheck) k hk_mem
  exact (of_decide_eq_true hk_dec) hk38

/-- Explicit bound on the prime-counting function: `k > 37 → 3 * π(k) < k`. -/
lemma primeCounting_lt_third_of_gt37 {k : ℕ} (hk37 : 37 < k) :
    3 * Nat.primeCounting k < k := by
  by_cases hk180 : 180 ≤ k
  · exact primeCounting_lt_third_large hk180
  · have hk38 : 38 ≤ k := by omega
    have hk179 : k ≤ 179 := by omega
    exact primeCounting_lt_third_small k hk38 hk179

lemma two_k_lt_three_sub_primeCounting
    {k : ℕ} (hk37 : 37 < k) :
    2 * k < 3 * (k - Nat.primeCounting k) := by
  have hpi_lt : 3 * Nat.primeCounting k < k :=
    primeCounting_lt_third_of_gt37 (k := k) hk37
  omega

/-- If `n^(2k) < k^(3k)`, then `n^2 < k^3`. -/
lemma sq_lt_cube_of_pow_mul_lt
    {n k : ℕ} (hpow : n ^ (2 * k) < k ^ (3 * k)) :
    n ^ 2 < k ^ 3 := by
  by_contra hnk
  have hpow_le : k ^ (3 * k) ≤ n ^ (2 * k) := by
    calc
      k ^ (3 * k) = (k ^ 3) ^ k := by rw [pow_mul]
      _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left (le_of_not_gt hnk) k
      _ = n ^ (2 * k) := by rw [pow_mul]
  exact (not_le_of_gt hpow) hpow_le

/--
For `k > 37`, the no-large-prime hypothesis implies `n ^ 2 < k ^ 3`.
-/
lemma no_large_prime_implies_n_sq_lt_k_cube
    {n k : ℕ} (hk37 : 37 < k) (hk_le : k ≤ n)
    (hno : NoLargePrimeDividesChoose n k) :
    n ^ 2 < k ^ 3 := by
  have hk_pos : 0 < k := by omega
  have hn_one_lt : 1 < n := by
    have hk_one_lt : 1 < k := by omega
    exact lt_of_lt_of_le hk_one_lt hk_le
  have hcancel : n ^ (k - Nat.primeCounting k) ≤ k ^ k :=
    pow_sub_primeCounting_le_pow (n := n) (k := k) hk_pos hk_le hno
  have hcube : n ^ (3 * (k - Nat.primeCounting k)) ≤ k ^ (3 * k) := by
    have hpow3 := Nat.pow_le_pow_left hcancel 3
    simpa [pow_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hpow3
  have h2k_lt_3gap : 2 * k < 3 * (k - Nat.primeCounting k) :=
    two_k_lt_three_sub_primeCounting (k := k) hk37
  exact sq_lt_cube_of_pow_mul_lt (n := n) (k := k) <| by
    calc
      n ^ (2 * k) < n ^ (3 * (k - Nat.primeCounting k)) :=
        Nat.pow_lt_pow_right hn_one_lt h2k_lt_3gap
      _ ≤ k ^ (3 * k) := hcube

end SylvesterSchur
