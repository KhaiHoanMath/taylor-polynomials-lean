/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import TaylorGalois.SylvesterSchur.SylvesterSchurCore

/-!
# Case 1 / Case 3 Bounds

This file packages the two remaining numerical case analyses used in the proof of
the Sylvester–Schur theorem, after the common combinatorial and envelope machinery
has been developed in `SylvesterSchurCore`.

## Main results

* `case_one_bound_n`:
  in the **Case 1** range `4 * k ≤ n`, assuming the contradiction-side estimate
  `n.choose k ≤ upperBound n k` together with `n^2 < k^3`, one obtains the explicit
  bound `n ≤ 729`.

* `case_three_n_le_1296`:
  in the **Case 3** range `2 * k ≤ n ≤ 5 * k / 2`, assuming
  `NoLargePrimeDividesChoose n k`, one obtains the explicit bound `n ≤ 1296`.

## Strategy

The arguments in this file are entirely explicit and quantitative.

For Case 1, we combine:
* monotonicity of binomial coefficients,
* the standard lower bound for the central binomial coefficient,
* a ratio step comparing `choose (4k) k` with `choose (2k) k`,
* and elementary exponential / square-root comparisons.

For Case 3, we first sharpen the “no large prime divisor” threshold from `k` down to
`n / 3`, then push `n.choose k` through the same envelope chain as in the core file,
and finally derive a contradiction when `n` is too large.

The constants `729` and `1296` are therefore not mysterious magic pebbles from the void:
they are the explicit cutoffs produced by these quantitative inequalities.
-/

open scoped BigOperators

namespace SylvesterSchur

open Nat

/-!
## Case 1 helpers
-/

/-- Auxiliary inequality:
doubling the top parameter dominates multiplication by `2^n`
for descending factorials. This is the multiplicative engine behind the
ratio step from `choose (2k) k` to `choose (4k) k`. -/
lemma two_pow_mul_descFactorial_le_double (a n : ℕ) :
    2 ^ n * a.descFactorial n ≤ (2 * a).descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      rw [pow_succ]
      calc
        2 ^ n * 2 * ((a - n) * a.descFactorial n)
            = (2 * (a - n)) * (2 ^ n * a.descFactorial n) := by ring
        _ ≤ (2 * a - n) * ((2 * a).descFactorial n) := by
          -- Compare the two factors separately:
          -- `2 * (a - n) ≤ 2 * a - n`, and use the induction hypothesis
          -- on the descending-factorial part.
          gcongr
          omega

/-- Paper-style ratio step:
`choose (4k) k` is at least `2^k * choose (2k) k`. -/
lemma choose_four_mul_ge_two_pow_mul_choose (k : ℕ) :
    2 ^ k * (2 * k).choose k ≤ (4 * k).choose k := by
  have hdesc : 2 ^ k * (2 * k).descFactorial k ≤ (4 * k).descFactorial k := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (two_pow_mul_descFactorial_le_double (a := 2 * k) (n := k))
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hdesc' : k.factorial * (2 ^ k * (2 * k).choose k) ≤ k.factorial * (4 * k).choose k := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hdesc
  -- Cancel the positive factor `k!`.
  exact Nat.le_of_mul_le_mul_left hdesc' (Nat.factorial_pos _)

/-- Elementary linear-vs-exponential estimate used later with `q = k / 3`. -/
lemma six_mul_add_four_le_two_pow_of_ge_27 {q : ℕ} (hq : 27 ≤ q) :
    6 * q + 4 ≤ 2 ^ q := by
  have hbase : 6 * 27 + 4 ≤ 2 ^ 27 := by decide
  have hstep :
      ∀ n : ℕ, 27 ≤ n → 6 * n + 4 ≤ 2 ^ n → 6 * (n + 1) + 4 ≤ 2 ^ (n + 1) := by
    intro n _ hn
    calc
      6 * (n + 1) + 4 = 6 * n + 10 := by ring
      _ ≤ 2 * (6 * n + 4) := by omega
      _ ≤ 2 * 2 ^ n := by gcongr
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  exact Nat.le_induction hbase (fun n hn ih => hstep n hn ih) q hq

/-- A convenient corollary of the previous bound:
once `k / 3` is large enough, the linear factor `2k` is absorbed by `2^(k/3)`. -/
lemma two_mul_le_two_pow_div_three_of_div_ge_27 {k : ℕ} (hq : 27 ≤ k / 3) :
    2 * k ≤ 2 ^ (k / 3) := by
  have hmod : k % 3 ≤ 2 := by
    exact Nat.lt_succ_iff.mp (Nat.mod_lt k (by decide : 0 < 3))
  have hk : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
  calc
    2 * k = 2 * (3 * (k / 3) + k % 3) := by
      nth_rewrite 1 [← hk]
      rfl
    _ = 6 * (k / 3) + 2 * (k % 3) := by ring
    _ ≤ 6 * (k / 3) + 4 := by omega
    _ ≤ 2 ^ (k / 3) := six_mul_add_four_le_two_pow_of_ge_27 hq

/-- If `n ≥ 730` and `n^2 < k^3`, then `k` must already be at least `82`.
This is just a numerical threshold extraction used to make `k / 3 ≥ 27` available. -/
private lemma eighty_two_le_of_large_n
    {n k : ℕ} (hn730 : 730 ≤ n) (hnk : n ^ 2 < k ^ 3) :
    82 ≤ k := by
  have h730sq_lt_k3 : 730 ^ 2 < k ^ 3 := by
    have h730sq_le_nsq : 730 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn730 2
    exact lt_of_le_of_lt h730sq_le_nsq hnk
  have h81cube_lt_k3 : 81 ^ 3 < k ^ 3 :=
    lt_trans (by decide : 81 ^ 3 < 730 ^ 2) h730sq_lt_k3
  by_contra hk82
  have hk_le_81 : k ≤ 81 := by omega
  have hk3_le : k ^ 3 ≤ 81 ^ 3 := Nat.pow_le_pow_left hk_le_81 3
  exact (not_le_of_gt h81cube_lt_k3) hk3_le

/-- Core quantitative step in Case 1:
from the contradiction-side upper bound on `n.choose k`, deduce
`k ≤ k / 3 + 2 * sqrt(n)`. The proof turns the lower bound `8^k ≤ ...`
into an upper bound for `2^k`. -/
private lemma k_le_div_three_add_two_mul_sqrt_of_choose_le_ub
    {n k : ℕ} (hk : 0 < k) (h4 : 4 * k ≤ n)
    (hchoose : n.choose k ≤ upperBound n k) (h_k_div_three_ge_27 : 27 ≤ k / 3) :
    k ≤ k / 3 + 2 * Nat.sqrt n := by
  have h_two_k_le_two_pow_div_three : 2 * k ≤ 2 ^ (k / 3) :=
    two_mul_le_two_pow_div_three_of_div_ge_27 h_k_div_three_ge_27
  have h_choose_mono : (4 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h4
  have h_ratio_step : 2 ^ k * (2 * k).choose k ≤ (4 * k).choose k :=
    choose_four_mul_ge_two_pow_mul_choose k
  have h_central_binom :
      4 ^ k ≤ 2 * k * (2 * k).choose k := by
    simpa [Nat.centralBinom_eq_two_mul_choose, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.four_pow_le_two_mul_self_mul_centralBinom k hk)
  have h_eight_pow_le_choose4 : 8 ^ k ≤ (2 * k) * (4 * k).choose k := by
    -- Multiply the central-binomial lower bound by `2^k`,
    -- then use the ratio step.
    have h_mul_left :
        2 ^ k * 4 ^ k ≤ 2 ^ k * (2 * k * (2 * k).choose k) :=
      Nat.mul_le_mul_left _ h_central_binom
    have h_mul_right :
        2 ^ k * (2 * k * (2 * k).choose k) ≤ (2 * k) * (4 * k).choose k := by
      have :
          (2 * k) * (2 ^ k * (2 * k).choose k) ≤ (2 * k) * (4 * k).choose k :=
        Nat.mul_le_mul_left (2 * k) h_ratio_step
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
    have h_tmp : 2 ^ k * 4 ^ k ≤ (2 * k) * (4 * k).choose k :=
      le_trans h_mul_left h_mul_right
    have h_eight_eq : 8 ^ k = 2 ^ k * 4 ^ k := by
      calc
        8 ^ k = (2 * 4) ^ k := by norm_num
        _ = 2 ^ k * 4 ^ k := by simpa [Nat.mul_comm] using (Nat.mul_pow 2 4 k)
    simpa [h_eight_eq] using h_tmp
  have h_eight_pow_le_choose : 8 ^ k ≤ (2 * k) * n.choose k :=
    le_trans h_eight_pow_le_choose4 (Nat.mul_le_mul_left _ h_choose_mono)
  have h_eight_pow_le_ub : 8 ^ k ≤ (2 * k) * upperBound n k :=
    le_trans h_eight_pow_le_choose (Nat.mul_le_mul_left _ hchoose)
  set s : ℕ := Nat.sqrt n
  have h_two_pow_le_mul_four_pow_sqrt : 2 ^ k ≤ (2 * k) * 4 ^ s := by
    -- Unfold `upperBound`; after cancelling `4^k`, the remaining statement
    -- is exactly `2^k ≤ (2k) * 4^sqrt(n)`.
    have h_eight_eq : 8 ^ k = 2 ^ k * 4 ^ k := by
      calc
        8 ^ k = (2 * 4) ^ k := by norm_num
        _ = 2 ^ k * 4 ^ k := by simpa [Nat.mul_comm] using (Nat.mul_pow 2 4 k)
    have h_four_pow_mul :
        4 ^ k * 2 ^ k ≤ 4 ^ k * ((2 * k) * 4 ^ s) := by
      simpa [upperBound, s, h_eight_eq, pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        using h_eight_pow_le_ub
    exact Nat.le_of_mul_le_mul_left h_four_pow_mul (pow_pos (by decide : 0 < 4) _)
  have h_two_pow_le_mul_two_pow_two_sqrt : 2 ^ k ≤ (2 * k) * 2 ^ (2 * s) := by
    have h_four_pow_eq_two_pow_two_sqrt : 4 ^ s = 2 ^ (2 * s) := by
      calc
        4 ^ s = (2 ^ 2) ^ s := by norm_num
        _ = 2 ^ (2 * s) := by rw [pow_mul]
    simpa [h_four_pow_eq_two_pow_two_sqrt, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      h_two_pow_le_mul_four_pow_sqrt
  have h_k_le_div_three_add_two_s : k ≤ k / 3 + 2 * s := by
    have h_pow_compare : 2 ^ k ≤ 2 ^ (k / 3 + 2 * s) := by
      calc
        2 ^ k ≤ (2 * k) * 2 ^ (2 * s) := h_two_pow_le_mul_two_pow_two_sqrt
        _ ≤ 2 ^ (k / 3) * 2 ^ (2 * s) := by
          exact Nat.mul_le_mul_right _ h_two_k_le_two_pow_div_three
        _ = 2 ^ (k / 3 + 2 * s) := by rw [pow_add]
    by_contra hk_gt
    have hk_lt : k / 3 + 2 * s < k := lt_of_not_ge hk_gt
    have h_pow_lt : 2 ^ (k / 3 + 2 * s) < 2 ^ k :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) hk_lt
    exact (not_lt_of_ge h_pow_compare) h_pow_lt
  simpa [s] using h_k_le_div_three_add_two_s

/-- Final numerical squeeze for Case 1:
if `n^2 < k^3` and `k ≤ 3 * sqrt(n)`, then necessarily `n < 729`. -/
private lemma n_lt_729_of_sq_lt_cube_and_k_le_three_mul_sqrt
    {n k : ℕ} (hnk : n ^ 2 < k ^ 3)
    (h_k_le_three_sqrt : k ≤ 3 * Nat.sqrt n) :
    n < 729 := by
  set s : ℕ := Nat.sqrt n
  have h_k_le_three_s : k ≤ 3 * s := by
    simpa [s] using h_k_le_three_sqrt
  have hs4_le_n2 : s ^ 4 ≤ n ^ 2 := by
    have hs2_le_n : s * s ≤ n := by
      simpa [s] using Nat.sqrt_le n
    have hs4_le_n2' : (s * s) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hs2_le_n 2
    simpa [pow_two, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      hs4_le_n2'
  have hn2_lt_27s3 : n ^ 2 < (3 * s) ^ 3 := by
    have hk3_le : k ^ 3 ≤ (3 * s) ^ 3 := Nat.pow_le_pow_left h_k_le_three_s 3
    exact lt_of_lt_of_le hnk hk3_le
  have hs4_lt_27s3 : s ^ 4 < 27 * s ^ 3 := by
    have hs4_lt : s ^ 4 < (3 * s) ^ 3 := lt_of_le_of_lt hs4_le_n2 hn2_lt_27s3
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hs4_lt
  have hs_lt_27 : s < 27 := by
    -- Since `s^4 < 27*s^3`, cancellation yields `s < 27`.
    have hs_mul : s * s ^ 3 < 27 * s ^ 3 := by
      simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        hs4_lt_27s3
    exact Nat.lt_of_mul_lt_mul_right hs_mul
  have hs1_le_27 : s + 1 ≤ 27 := Nat.succ_le_of_lt hs_lt_27
  have hn_lt_729 : n < 729 := by
    have hsq_bd : (s + 1) * (s + 1) ≤ 27 * 27 := Nat.mul_le_mul hs1_le_27 hs1_le_27
    have hn_lt_sq : n < (s + 1) * (s + 1) := by
      simpa [s] using Nat.lt_succ_sqrt n
    have : n < 27 * 27 := lt_of_lt_of_le hn_lt_sq hsq_bd
    simpa using this
  exact hn_lt_729

/--
Case 1 (`4k ≤ n`): under `n ^ 2 < k ^ 3` and the contradiction-side bound
`n.choose k ≤ upperBound n k`, the large-ratio band forces `n ≤ 729`.

This is the internal proof; `case_one_bound_n` below is the public wrapper.
-/
private lemma case_one_bound_n_core
    {n k : ℕ} (hk : 0 < k) (h4 : 4 * k ≤ n)
    (hnk : n ^ 2 < k ^ 3)
    (hchoose : n.choose k ≤ upperBound n k) :
    n ≤ 729 := by
  by_contra hn729
  have hn730 : 730 ≤ n := by omega
  have hk82 : 82 ≤ k := eighty_two_le_of_large_n hn730 hnk
  have h_k_div_three_ge_27 : 27 ≤ k / 3 := by omega
  have h_k_le_div_three_add_two_sqrt :
      k ≤ k / 3 + 2 * Nat.sqrt n :=
    k_le_div_three_add_two_mul_sqrt_of_choose_le_ub hk h4 hchoose h_k_div_three_ge_27
  have h_k_le_three_sqrt : k ≤ 3 * Nat.sqrt n := by omega
  have hn_lt_729 : n < 729 :=
    n_lt_729_of_sq_lt_cube_and_k_le_three_mul_sqrt hnk h_k_le_three_sqrt
  exact hn729 (Nat.le_of_lt hn_lt_729)

/--
Case 1 (`4k ≤ n`): under `n ^ 2 < k ^ 3` and the contradiction-side bound
`n.choose k ≤ upperBound n k`, one gets the explicit cutoff `n ≤ 729`.
-/
lemma case_one_bound_n
    {n k : ℕ} (hk : 0 < k) (h4 : 4 * k ≤ n)
    (hnk : n ^ 2 < k ^ 3)
    (hchoose : n.choose k ≤ upperBound n k) :
    n ≤ 729 :=
  case_one_bound_n_core hk h4 hnk hchoose

/-!
## Case 3 helpers
-/

/-- Basic remainder estimate for division by `3`. -/
private lemma le_three_mul_div_add_two (n : ℕ) :
    n ≤ 3 * (n / 3) + 2 := by
  have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
  have hmod_le : n % 3 ≤ 2 := Nat.le_of_lt_succ (by simpa using hmod_lt)
  calc
    n = 3 * (n / 3) + n % 3 := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod n 3).symm
    _ ≤ 3 * (n / 3) + 2 := Nat.add_le_add_left hmod_le _

/-- If `n / 3 < p`, then automatically `n < 3p`. This is the form needed by
`Nat.factorization_choose_of_lt_three_mul`. -/
private lemma lt_three_mul_of_div_three_lt {n p : ℕ}
    (h : n / 3 < p) : n < 3 * p := by
  have hsucc : n / 3 + 1 ≤ p := Nat.succ_le_of_lt h
  have hle : n ≤ 3 * (n / 3) + 2 := le_three_mul_div_add_two n
  have hstep : 3 * (n / 3) + 2 < 3 * (n / 3 + 1) := by
    calc
      3 * (n / 3) + 2 < 3 * (n / 3) + 3 :=
        Nat.add_lt_add_left (by decide : 2 < 3) _
      _ = 3 * (n / 3 + 1) := by
        simp [Nat.mul_add]
  have hnlt : n < 3 * (n / 3 + 1) := lt_of_le_of_lt hle hstep
  exact lt_of_lt_of_le hnlt (Nat.mul_le_mul_left 3 hsucc)

/-- Case-3 pruning lemma:
if `p ≤ k` is prime and divides `n.choose k`, then either `p = 2`
or already `p ≤ n / 3`. This is the key upgrade from threshold `k` to threshold `n/3`. -/
lemma prime_eq_two_or_le_third_of_dvd_choose_case3
    {n k p : ℕ} (hp : p.Prime) (h2k : 2 * k ≤ n)
    (hpk : p ≤ k) (hpdvd : p ∣ n.choose k) :
    p = 2 ∨ p ≤ n / 3 := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    by_contra hnot
    have hgt : n / 3 < p := Nat.lt_of_not_ge hnot
    have hnlt : n < 3 * p := lt_three_mul_of_div_three_lt hgt
    have hkk : k + k ≤ n := by simpa [Nat.two_mul] using h2k
    have hk_le_nmk : k ≤ n - k := Nat.le_sub_of_add_le hkk
    have hp_le_nmk : p ≤ n - k := by
      exact le_trans hpk hk_le_nmk
    -- The factorization formula forces the `p`-adic valuation to vanish.
    have hfac0 : (n.choose k).factorization p = 0 :=
      Nat.factorization_choose_of_lt_three_mul hp2 hpk hp_le_nmk hnlt
    have hkn : k ≤ n := le_trans (Nat.le_add_left k k) hkk
    have hchoose0 : n.choose k ≠ 0 := Nat.choose_ne_zero hkn
    -- But divisibility by the prime implies valuation at least `1`: contradiction.
    have hfac_pos : 1 ≤ (n.choose k).factorization p :=
      (hp.dvd_iff_one_le_factorization hchoose0).1 hpdvd
    have hfac_pos0 : 1 ≤ 0 := by
      rw [hfac0] at hfac_pos
      exact hfac_pos
    exact (Nat.not_succ_le_zero 0) hfac_pos0

/-- Elementary bound `(s + 1)^2 ≤ 4^s`. -/
private lemma succ_sq_le_four_pow (s : ℕ) : (s + 1) ^ 2 ≤ 4 ^ s := by
  induction s with
  | zero =>
      decide
  | succ s ih =>
      have hsquare : (s + 2) ^ 2 ≤ 4 * (s + 1) ^ 2 := by
        nlinarith [Nat.zero_le s]
      calc
        (s + 2) ^ 2 ≤ 4 * (s + 1) ^ 2 := hsquare
        _ ≤ 4 * 4 ^ s := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (s + 1) := by simp [pow_succ, Nat.mul_comm]

/-- Crude but convenient estimate `n ≤ 4^(sqrt n)`. -/
private lemma self_le_four_pow_sqrt (n : ℕ) : n ≤ 4 ^ Nat.sqrt n := by
  have hn_lt_sq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
    simpa using Nat.lt_succ_sqrt n
  have hsq_le_pow : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ 4 ^ Nat.sqrt n := by
    simpa [pow_two] using succ_sq_le_four_pow (Nat.sqrt n)
  exact le_trans (Nat.le_of_lt hn_lt_sq) hsq_le_pow

/-- Under the Case-3 assumptions and for large `n`, no prime strictly above `n/3`
can divide `n.choose k`. This is where the previous pruning lemma is combined with
`NoLargePrimeDividesChoose`. -/
private lemma no_prime_above_third_dvd_choose_case_three
    {n k : ℕ} (hn_big : 1296 < n) (h2k : 2 * k ≤ n)
    (hno : NoLargePrimeDividesChoose n k) :
    ∀ p : ℕ, p.Prime → n / 3 < p → ¬ p ∣ n.choose k := by
  intro p hp hpgt hpdvd
  by_cases hpk : p ≤ k
  · have hprune :
      p = 2 ∨ p ≤ n / 3 :=
      prime_eq_two_or_le_third_of_dvd_choose_case3
        (n := n) (k := k) (p := p) hp h2k hpk hpdvd
    cases hprune with
    | inl hp2 =>
        have htwo_le_third : 2 ≤ n / 3 := by omega
        exact (not_lt_of_ge htwo_le_third) (by simpa [hp2] using hpgt)
    | inr hple =>
        exact (not_lt_of_ge hple) hpgt
  · -- If `p > k`, use the ambient `NoLargePrimeDividesChoose` hypothesis directly.
    exact hno p hp (lt_of_not_ge hpk) hpdvd

/-- Rewrite `n.choose k` as a prime-power product over primes `≤ t`,
assuming no larger prime divides it. -/
private lemma choose_eq_prod_primes_le_of_threshold
    {n k t : ℕ} (hk_le : k ≤ n)
    (hno : ∀ p : ℕ, p.Prime → t < p → ¬ p ∣ n.choose k) :
    n.choose k =
      ∏ p ∈ primesLe t, p ^ (n.choose k).factorization p := by
  classical
  have hne : n.choose k ≠ 0 := (Nat.choose_pos hk_le).ne'
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hne]
  simp only [Finsupp.prod]
  apply Finset.prod_subset
  · intro p hp
    have hpf : p ∈ (n.choose k).primeFactors := by
      rwa [← Nat.support_factorization]
    have hp_prime := (Nat.mem_primeFactors.mp hpf).1
    have hp_dvd := (Nat.mem_primeFactors.mp hpf).2.1
    have hp_le_t : p ≤ t := by
      by_contra h; push_neg at h; exact hno p hp_prime h hp_dvd
    simp only [primesLe, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp_prime⟩
  · intro p _ hnp
    have : (n.choose k).factorization p = 0 := by
      rwa [Finsupp.mem_support_iff, not_not] at hnp
    simp [this]

/-- Once all prime divisors are known to be at most `t`, the binomial coefficient
is bounded by the prime-power envelope at threshold `t`. -/
private lemma choose_le_prime_power_envelope_of_threshold
    {n k t : ℕ} (hk_le : k ≤ n)
    (hno : ∀ p : ℕ, p.Prime → t < p → ¬ p ∣ n.choose k) :
    n.choose k ≤ primePowerEnvelope n t := by
  rw [choose_eq_prod_primes_le_of_threshold (n := n) (k := k) (t := t) hk_le hno]
  unfold primePowerEnvelope
  apply Finset.prod_le_prod
  · intro p _
    exact Nat.zero_le _
  · intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Nat.pow_le_pow_right hp_prime.pos Nat.factorization_choose_le_log

/--
Case 3 (`2k ≤ n ≤ 5k/2`): after pruning prime divisors down to threshold `n/3`,
we obtain the same type of contradiction-side estimate as in Case 1, but now at `n/3`.
-/
private lemma four_pow_le_two_mul_choose
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) :
    4 ^ k ≤ (2 * k) * n.choose k := by
  have hmono : (2 * k).choose k ≤ n.choose k := Nat.choose_le_choose k h2k
  have hcentral : 4 ^ k ≤ (2 * k) * (2 * k).choose k := by
    simpa [Nat.centralBinom_eq_two_mul_choose, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.four_pow_le_two_mul_self_mul_centralBinom k hk)
  exact le_trans hcentral (Nat.mul_le_mul_left _ hmono)

/-- For `n > 1296`, the square-root threshold is strictly below `n / 3`. -/
private lemma sqrt_lt_div_three_of_lt1296
    {n : ℕ} (hn_big : 1296 < n) :
    Nat.sqrt n < n / 3 := by
  have hq : 432 ≤ n / 3 := by omega
  have hn_le : n ≤ 3 * (n / 3) + 2 := by omega
  have hlin : 3 * (n / 3) + 2 < (n / 3) * (n / 3) := by
    nlinarith [hq]
  have hn_lt_sq : n < (n / 3) * (n / 3) := lt_of_le_of_lt hn_le hlin
  exact (Nat.sqrt_lt).2 hn_lt_sq

/-- For `n > 1296`, the inequality `n^2 < (n/3)^3` needed by the mixed-chain
estimate is available numerically. -/
private lemma sq_lt_cube_div_three_of_lt1296
    {n : ℕ} (hn_big : 1296 < n) :
    n ^ 2 < (n / 3) ^ 3 := by
  have hq4 : 324 ≤ n / 4 := by omega
  have hn_le : n ≤ 4 * (n / 4) + 3 := by omega
  have hpoly : (4 * (n / 4) + 3) ^ 2 < (n / 4) ^ 3 := by
    nlinarith [hq4]
  have hn_sq_lt_quarter_cube : n ^ 2 < (n / 4) ^ 3 := by
    have hn_sq_le : n ^ 2 ≤ (4 * (n / 4) + 3) ^ 2 :=
      Nat.pow_le_pow_left hn_le 2
    exact lt_of_le_of_lt hn_sq_le hpoly
  have hquarter_le_third : n / 4 ≤ n / 3 :=
    Nat.div_le_div_left (by decide : 3 ≤ 4) (by decide : 0 < 3)
  have hpow : (n / 4) ^ 3 ≤ (n / 3) ^ 3 := Nat.pow_le_pow_left hquarter_le_third 3
  exact lt_of_lt_of_le hn_sq_lt_quarter_cube hpow

/-- The envelope chain at threshold `n / 3`:
`choose ≤ primePowerEnvelope ≤ mixedChain < upperBound`. -/
private lemma choose_le_ub_at_third
    {n k : ℕ} (hn : 0 < n) (hk_le : k ≤ n)
    (hn_big : 1296 < n) (h2k : 2 * k ≤ n)
    (hno : NoLargePrimeDividesChoose n k) :
    n.choose k ≤ upperBound n (n / 3) := by
  have hno_third : ∀ p : ℕ, p.Prime → n / 3 < p → ¬ p ∣ n.choose k :=
    no_prime_above_third_dvd_choose_case_three
      (n := n) (k := k) hn_big h2k hno
  have hsqrt_lt_third : Nat.sqrt n < n / 3 :=
    sqrt_lt_div_three_of_lt1296 hn_big
  have hn_sq_lt_third_cube : n ^ 2 < (n / 3) ^ 3 :=
    sq_lt_cube_div_three_of_lt1296 hn_big
  have hchoose_env : n.choose k ≤ primePowerEnvelope n (n / 3) :=
    choose_le_prime_power_envelope_of_threshold
      (n := n) (k := k) (t := n / 3) hk_le hno_third
  have henv_mixed : primePowerEnvelope n (n / 3) ≤ mixedChain n (n / 3) :=
    prime_power_envelope_le_mixed_chain
      (n := n) (k := n / 3) hn (Nat.div_le_self _ _) hsqrt_lt_third
  have hmix_ub : mixedChain n (n / 3) < upperBound n (n / 3) := by
    simpa [upperBound] using
      (mixedChain_lt_four_pow_add_sqrt
        (n := n) (k := n / 3) hn (Nat.div_le_self _ _) hsqrt_lt_third hn_sq_lt_third_cube)
  calc
    n.choose k ≤ primePowerEnvelope n (n / 3) := hchoose_env
    _ ≤ mixedChain n (n / 3) := henv_mixed
    _ ≤ upperBound n (n / 3) := le_of_lt hmix_ub

/-- From the upper bound at threshold `n/3`, deduce
`k ≤ n/3 + 2 * sqrt(n)`. This is the Case-3 analogue of the main quantitative
estimate used earlier in Case 1. -/
private lemma k_le_third_add_two_sqrt
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n)
    (hchoose_third : n.choose k ≤ upperBound n (n / 3)) :
    k ≤ n / 3 + 2 * Nat.sqrt n := by
  have hfour_choose : 4 ^ k ≤ (2 * k) * n.choose k :=
    four_pow_le_two_mul_choose hk h2k
  have h4k_le : 4 ^ k ≤ (2 * k) * 4 ^ (n / 3 + Nat.sqrt n) := by
    have hmul : (2 * k) * n.choose k ≤ (2 * k) * upperBound n (n / 3) :=
      Nat.mul_le_mul_left (2 * k) hchoose_third
    exact le_trans hfour_choose (by simpa [upperBound] using hmul)
  have htwo_k_le_four_pow_sqrt : 2 * k ≤ 4 ^ Nat.sqrt n :=
    le_trans h2k (self_le_four_pow_sqrt n)
  have h4k_le_pow : 4 ^ k ≤ 4 ^ (n / 3 + 2 * Nat.sqrt n) := by
    have hmul_bound :
        (2 * k) * 4 ^ (n / 3 + Nat.sqrt n)
          ≤ 4 ^ Nat.sqrt n * 4 ^ (n / 3 + Nat.sqrt n) := by
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        (Nat.mul_le_mul_right (4 ^ (n / 3 + Nat.sqrt n)) htwo_k_le_four_pow_sqrt)
    have htmp :
        4 ^ k ≤ 4 ^ Nat.sqrt n * 4 ^ (n / 3 + Nat.sqrt n) :=
      le_trans h4k_le hmul_bound
    have htmp' : 4 ^ k ≤ 4 ^ (Nat.sqrt n + (n / 3 + Nat.sqrt n)) := by
      simpa [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using htmp
    have hsums : Nat.sqrt n + (n / 3 + Nat.sqrt n) = n / 3 + 2 * Nat.sqrt n := by omega
    simpa [hsums] using htmp'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 h4k_le_pow

/-- Final contradiction for Case 3:
if `n > 1296`, `2n ≤ 5k`, and also `k ≤ n/3 + 2*sqrt(n)`, then the resulting gap
estimate forces `n < 961`, absurd. -/
private lemma case_three_contradiction_of_large_n
    {n k : ℕ} (hn_big : 1296 < n)
    (hupper : 2 * n ≤ 5 * k)
    (hk_upper : k ≤ n / 3 + 2 * Nat.sqrt n) :
    False := by
  have hgap_lb : n / 15 ≤ k - n / 3 := by omega
  have hgap_ub : k - n / 3 ≤ 2 * Nat.sqrt n := by omega
  have h15 : n / 15 ≤ 2 * Nat.sqrt n := le_trans hgap_lb hgap_ub
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hdiv : n ≤ (2 * Nat.sqrt n) * 15 + 14 :=
    (Nat.div_le_iff_le_mul (k := 15) (x := n) (y := 2 * Nat.sqrt n) (by decide)).1 h15
  have hquad : Nat.sqrt n * Nat.sqrt n ≤ (2 * Nat.sqrt n) * 15 + 14 :=
    le_trans hsq hdiv
  have hsqrt_le_30 : Nat.sqrt n ≤ 30 := by nlinarith [hquad]
  have hn_lt_sq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by
    simpa using Nat.lt_succ_sqrt n
  have hsq31 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ 31 * 31 := by
    nlinarith [hsqrt_le_30]
  have hn_lt_961 : n < 31 * 31 := lt_of_lt_of_le hn_lt_sq hsq31
  omega

/--
Case 3 (`2k ≤ n ≤ 5k/2`): if no prime `p > k` divides `n.choose k`,
then in fact `n ≤ 1296`.

The proof proceeds by contradiction:
for `n > 1296`, prime-divisor pruning lowers the threshold to `n / 3`,
which yields `n.choose k ≤ upperBound n (n / 3)`, then
`k ≤ n / 3 + 2 * sqrt(n)`, contradicting `2n ≤ 5k`.
-/
lemma case_three_n_le_1296
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) (hupper : 2 * n ≤ 5 * k)
    (hno : NoLargePrimeDividesChoose n k) :
    n ≤ 1296 := by
  by_contra hn_small
  have hn_big : 1296 < n := lt_of_not_ge hn_small
  have hn : 0 < n := by omega
  have hk_le : k ≤ n := by omega
  have hchoose_third : n.choose k ≤ upperBound n (n / 3) :=
    choose_le_ub_at_third (n := n) (k := k) hn hk_le hn_big h2k hno
  have hk_upper : k ≤ n / 3 + 2 * Nat.sqrt n :=
    k_le_third_add_two_sqrt (n := n) (k := k) hk h2k hchoose_third
  exact case_three_contradiction_of_large_n (n := n) (k := k) hn_big hupper hk_upper

end SylvesterSchur
