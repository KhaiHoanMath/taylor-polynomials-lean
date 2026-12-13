/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import TaylorGalois.SylvesterSchur.SylvesterSchurCore
import TaylorGalois.SylvesterSchur.EntropyChoose

/-!
# Sylvester–Schur: the entropy estimate in Case 2

This file handles the middle band
`5 * k < 2 * n ∧ 2 * n < 8 * k`
in the proof of the Sylvester–Schur theorem.

The goal of this block is to show that, in this range, the assumption
`n.choose k ≤ upperBound n k`
forces `n ≤ 2304`.

## Strategy

For `n > 2304`, we construct an explicit lower model
`case2LowerModel n k` for `n.choose k` coming from the entropy/Stirling
lower bound proved in `EntropyChoose`. We then show:

* `upperBound n k < case2LowerModel n k`, and
* `case2LowerModel n k ≤ n.choose k`.

This gives `upperBound n k < n.choose k`, contradicting the assumed upper bound.

## Proof architecture

The proof is organized into four layers.

* Elementary arithmetic lemmas on the band `5k < 2n < 8k`.
* Constant/logarithmic inequalities used to build entropy lower bounds.
* A prefactor estimate giving a simple lower bound for the Stirling prefactor.
* Assembly of the lower model and the final contradiction argument.

The split into the two subcases `k ≤ n / 3` and `n / 3 < k`
is purely for optimization of the entropy lower bound.
-/

open scoped BigOperators

namespace SylvesterSchur

open Nat

/-!
## Elementary arithmetic consequences of the Case 2 band
-/

private lemma case2_four_n_sub_k_lt_three_n
    {n k : ℕ} (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    4 * (n - k) < 3 * n := by
  omega

/-!
## Constant logarithmic inequalities

These lemmas package fixed numerical inequalities in a form convenient for
later `nlinarith`/`log` arguments.
-/

private lemma three_log_two_le_eight_log_four_thirds :
    3 * Real.log 2 ≤ 8 * Real.log (4 / 3 : ℝ) := by
  -- First prove the corresponding power inequality, then apply monotonicity of `log`.
  have hpow : (2 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ 8 := by norm_num
  have hlog : Real.log ((2 : ℝ) ^ 3) ≤ Real.log ((4 / 3 : ℝ) ^ 8) := by
    exact Real.log_le_log (by positivity) hpow
  have hleft : Real.log ((2 : ℝ) ^ 3) = 3 * Real.log 2 := by
    rw [Real.log_pow]
    ring
  have hright : Real.log ((4 / 3 : ℝ) ^ 8) = 8 * Real.log (4 / 3 : ℝ) := by
    rw [Real.log_pow]
    ring
  simpa [hleft, hright] using hlog

private lemma log_two_le_three_log_675_512 :
    Real.log 2 ≤ 3 * Real.log (675 / 512 : ℝ) := by
  have hpow : (2 : ℝ) ≤ (675 / 512 : ℝ) ^ 3 := by norm_num
  have hlog : Real.log 2 ≤ Real.log ((675 / 512 : ℝ) ^ 3) := by
    exact Real.log_le_log (by positivity) hpow
  have hright : Real.log ((675 / 512 : ℝ) ^ 3) = 3 * Real.log (675 / 512 : ℝ) := by
    rw [Real.log_pow]
    ring
  simpa [hright] using hlog

/-!
## Coarse growth bounds for `n > 2304`

These are used to dominate logarithmic error terms by a linear function of `n`.
-/

private lemma sqrt_linearize_2304 {n : ℕ} (hn : 2304 < n) :
    Nat.sqrt n ≤ n / 48 := by
  -- Since `2304 = 48^2`, we have `48 ≤ sqrt n`.
  have h2304 : 2304 ≤ n := Nat.le_of_lt hn
  have h48sq_le : 48 * 48 ≤ n := by simpa using h2304
  have h48_le_sqrt : 48 ≤ Nat.sqrt n := (Nat.le_sqrt).2 h48sq_le
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hmul : Nat.sqrt n * 48 ≤ n := by
    have hmul' : Nat.sqrt n * 48 ≤ Nat.sqrt n * Nat.sqrt n :=
      Nat.mul_le_mul_left _ h48_le_sqrt
    exact le_trans hmul' hsq
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 48)).2 (by simpa [Nat.mul_comm] using hmul)

private lemma linear_lt_two_pow_from57 {t : ℕ} (ht : 57 ≤ t) :
    320 * t + 312 < 2 ^ t := by
  -- A simple induction showing the exponential term dominates the chosen linear function.
  have hbase : 320 * 57 + 312 < 2 ^ 57 := by decide
  have hstep :
      ∀ n : ℕ, 57 ≤ n → 320 * n + 312 < 2 ^ n → 320 * (n + 1) + 312 < 2 ^ (n + 1) := by
    intro n hn hpow
    calc
      320 * (n + 1) + 312 = 320 * n + 632 := by ring
      _ < 2 * (320 * n + 312) := by omega
      _ < 2 * 2 ^ n := by gcongr
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  exact Nat.le_induction hbase (fun n hn ih => hstep n hn ih) t ht

private lemma div40_ge_57_of_gt_2304 {n : ℕ} (hn : 2304 < n) :
    57 ≤ n / 40 := by
  have hmul : 57 * 40 ≤ n := by omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 40)).2
    (by simpa [Nat.mul_comm] using hmul)

private lemma self_le_40_mul_div_add_39 (n : ℕ) :
    n ≤ 40 * (n / 40) + 39 := by
  -- This is just the Euclidean division decomposition `n = 40 * (n / 40) + n % 40`,
  -- together with `n % 40 ≤ 39`.
  have hmod_lt : n % 40 < 40 := Nat.mod_lt _ (by decide : 0 < 40)
  have hmod_le : n % 40 ≤ 39 := Nat.le_pred_of_lt hmod_lt
  have hdivmod : n / 40 * 40 + n % 40 = n := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod n 40)
  omega

private lemma natCast_div40_le (n : ℕ) :
    ((n / 40 : ℕ) : ℝ) ≤ (n : ℝ) / 40 := by
  -- Cast the obvious natural inequality `(n / 40) * 40 ≤ n` to `ℝ`.
  have hmul_nat : (n / 40) * 40 ≤ n := by
    simpa [Nat.mul_comm] using (Nat.mul_div_le n 40)
  have hmul_real : ((n / 40 : ℕ) : ℝ) * 40 ≤ (n : ℝ) := by
    exact_mod_cast hmul_nat
  nlinarith

private lemma log_8n_lt_div40_log2 {n : ℕ} (hn : 2304 < n) :
    Real.log (8 * n : ℝ) < ((n : ℝ) / 40) * Real.log 2 := by
  -- We first show `8n < 2^(n/40)`, then take logs.
  have h8n_lt_pow : 8 * n < 2 ^ (n / 40) := by
    have h57 : 57 ≤ n / 40 := div40_ge_57_of_gt_2304 hn
    have hlin : 320 * (n / 40) + 312 < 2 ^ (n / 40) :=
      linear_lt_two_pow_from57 h57
    have hn_le : n ≤ 40 * (n / 40) + 39 := self_le_40_mul_div_add_39 n
    have h8n_le : 8 * n ≤ 320 * (n / 40) + 312 := by omega
    exact lt_of_le_of_lt h8n_le hlin
  calc
    Real.log (8 * n : ℝ) < Real.log (((2 ^ (n / 40) : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < 8 * n := by positivity
      have hlt : (8 * n : ℝ) < (((2 ^ (n / 40) : ℕ) : ℝ)) := by
        exact_mod_cast h8n_lt_pow
      exact Real.log_lt_log hpos hlt
    _ = ((n / 40 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    _ ≤ ((n : ℝ) / 40) * Real.log 2 := by
      have hlog2_nonneg : 0 ≤ Real.log 2 := by
        exact Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      gcongr
      exact natCast_div40_le n

/-!
## Entropy lower bound: subcase A (`k ≤ n / 3`)
-/

private lemma case2_entropy_constant_bound {n : ℕ} :
    ((n : ℝ) / 8) * Real.log 2 ≤ ((n : ℝ) / 3) * Real.log (4 / 3 : ℝ) := by
  have hconst : (1 / 8 : ℝ) * Real.log 2 ≤ (1 / 3 : ℝ) * Real.log (4 / 3 : ℝ) := by
    nlinarith [three_log_two_le_eight_log_four_thirds]
  have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
  have hmul := _root_.mul_le_mul_of_nonneg_left hconst hn_nonneg
  nlinarith [hmul]

private lemma case2_log_left_ge
    {n k : ℕ} (hk : 0 < k) (hk_third : k ≤ n / 3) :
    Real.log (3 / 4 : ℝ) ≤ Real.log ((n : ℝ) / (4 * k)) := by
  -- From `k ≤ n/3`, we get `(3/4) ≤ n/(4k)`, hence the logarithmic inequality.
  have hratio34 : (3 / 4 : ℝ) ≤ (n : ℝ) / (4 * k) := by
    have h3k_le_n : 3 * k ≤ n := by omega
    have h3k_le_n_real : (3 : ℝ) * k ≤ n := by exact_mod_cast h3k_le_n
    have hden_ne : (4 * (k : ℝ)) ≠ 0 := by positivity
    field_simp [hden_ne]
    nlinarith [h3k_le_n_real]
  exact Real.log_le_log (by norm_num) hratio34

private lemma case2_log_right_ge
    {n k : ℕ} (hk : 0 < k) (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    Real.log (4 / 3 : ℝ) ≤ Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
  have hk_le : k ≤ n := by omega
  have hnk_pos : 0 < n - k := by omega
  -- Rewrite the cast of `n - k` as a real subtraction; this is the standard
  -- place where `Nat.cast_sub` is needed.
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    simpa using (Nat.cast_sub hk_le : ((n - k : ℕ) : ℝ) = (n : ℝ) - k)
  have h4nk_lt_3n : 4 * (n - k) < 3 * n := case2_four_n_sub_k_lt_three_n hband
  have hratio43 : (4 / 3 : ℝ) < (n : ℝ) / ((n : ℝ) - k) := by
    have hcast : (4 : ℝ) * ((n : ℝ) - k) < 3 * n := by
      have hcast' : (4 : ℝ) * ((n - k : ℕ) : ℝ) < 3 * n := by
        exact_mod_cast h4nk_lt_3n
      simpa [hsub] using hcast'
    have hden_pos : 0 < (n : ℝ) - k := by
      have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_pos
      simpa [hsub] using this
    have hden_ne : (n : ℝ) - k ≠ 0 := _root_.ne_of_gt hden_pos
    field_simp [hden_ne]
    nlinarith [hcast]
  exact Real.log_le_log (by norm_num) (le_of_lt hratio43)

private lemma case2_replace_logs
    {n k : ℕ}
    (hlog34 : Real.log (3 / 4 : ℝ) ≤ Real.log ((n : ℝ) / (4 * k)))
    (hlog43 : Real.log (4 / 3 : ℝ) ≤ Real.log ((n : ℝ) / ((n : ℝ) - k))) :
    (k : ℝ) * Real.log (3 / 4 : ℝ) + ((n - k : ℕ) : ℝ) * Real.log (4 / 3 : ℝ)
      ≤ (k : ℝ) * Real.log ((n : ℝ) / (4 * k))
        + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
  exact _root_.add_le_add
    (_root_.mul_le_mul_of_nonneg_left hlog34 (by positivity))
    (_root_.mul_le_mul_of_nonneg_left hlog43
      (show (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) by positivity))

private lemma case2_replace_coeffs
    {n k : ℕ} (hk_le : k ≤ n) (hk_third : k ≤ n / 3) :
    ((n : ℝ) / 3) * Real.log (4 / 3 : ℝ)
      ≤ (k : ℝ) * Real.log (3 / 4 : ℝ)
        + ((n - k : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) := by
  -- Replace the variable coefficients by the extremal ones forced by `k ≤ n/3`.
  have hk_real : (k : ℝ) ≤ (n : ℝ) / 3 := by
    have h3k_le_n : 3 * k ≤ n := by omega
    have h3k_le_n_real : (3 : ℝ) * k ≤ n := by exact_mod_cast h3k_le_n
    nlinarith [h3k_le_n_real]
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    simpa using (Nat.cast_sub hk_le : ((n - k : ℕ) : ℝ) = (n : ℝ) - k)
  have hnk_ge : (2 : ℝ) * n / 3 ≤ ((n - k : ℕ) : ℝ) := by
    nlinarith [hk_real, hsub]
  have hlog34_neg : Real.log (3 / 4 : ℝ) < 0 := by
    exact Real.log_neg (by norm_num) (by norm_num)
  have hlog43_nonneg : 0 ≤ Real.log (4 / 3 : ℝ) := by
    exact Real.log_nonneg (by norm_num)
  have hcoef :
      ((n : ℝ) / 3) * Real.log (3 / 4 : ℝ) + ((2 : ℝ) * n / 3) * Real.log (4 / 3 : ℝ)
        ≤ (k : ℝ) * Real.log (3 / 4 : ℝ)
          + ((n - k : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) := by
    exact _root_.add_le_add
      (mul_le_mul_of_nonpos_right hk_real (le_of_lt hlog34_neg))
      (_root_.mul_le_mul_of_nonneg_right hnk_ge
        (show (0 : ℝ) ≤ Real.log (4 / 3 : ℝ) by simpa using hlog43_nonneg))
  -- The two logarithms cancel because `(3/4) * (4/3) = 1`.
  have hlog_cancel : Real.log (3 / 4 : ℝ) + Real.log (4 / 3 : ℝ) = 0 := by
    have hne1 : (3 / 4 : ℝ) ≠ 0 := by norm_num
    have hne2 : (4 / 3 : ℝ) ≠ 0 := by norm_num
    have hmul : (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 := by norm_num
    calc
      Real.log (3 / 4 : ℝ) + Real.log (4 / 3 : ℝ)
          = Real.log ((3 / 4 : ℝ) * (4 / 3 : ℝ)) := (Real.log_mul hne1 hne2).symm
      _ = Real.log 1 := by simp [hmul]
      _ = 0 := by simp
  have hcomb :
      ((n : ℝ) / 3) * Real.log (3 / 4 : ℝ) + ((2 : ℝ) * n / 3) * Real.log (4 / 3 : ℝ)
        = ((n : ℝ) / 3) * Real.log (4 / 3 : ℝ) := by
    have haux : Real.log (3 / 4 : ℝ) = - Real.log (4 / 3 : ℝ) := by
      linarith [hlog_cancel]
    nlinarith [haux]
  exact hcomb ▸ hcoef

private lemma case2_entropy_lower_A
    {n k : ℕ} (hk : 0 < k) (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k)
    (hk_third : k ≤ n / 3) :
    (k : ℝ) * Real.log ((n : ℝ) / (4 * k))
      + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k))
      ≥ ((n : ℝ) / 8) * Real.log 2 := by
  have hk_le : k ≤ n := by omega
  have hconst :
      ((n : ℝ) / 8) * Real.log 2 ≤ ((n : ℝ) / 3) * Real.log (4 / 3 : ℝ) :=
    case2_entropy_constant_bound (n := n)
  have hcoeff :
      ((n : ℝ) / 3) * Real.log (4 / 3 : ℝ)
        ≤ (k : ℝ) * Real.log (3 / 4 : ℝ)
          + ((n - k : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) :=
    case2_replace_coeffs (n := n) (k := k) hk_le hk_third
  have hlogs :
      (k : ℝ) * Real.log (3 / 4 : ℝ)
        + ((n - k : ℕ) : ℝ) * Real.log (4 / 3 : ℝ)
        ≤ (k : ℝ) * Real.log ((n : ℝ) / (4 * k))
          + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) :=
    case2_replace_logs
      (case2_log_left_ge (n := n) (k := k) hk hk_third)
      (case2_log_right_ge (n := n) (k := k) hk hband)
  exact le_trans (le_trans hconst hcoeff) hlogs

/-!
## Auxiliary inequalities for subcase B (`n / 3 < k`)
-/

private lemma case2_k_le_two_fifths_n
    {n k : ℕ} (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    (k : ℝ) ≤ (2 : ℝ) * n / 5 := by
  have hband1 : (5 : ℝ) * k < 2 * n := by
    exact_mod_cast hband.1
  nlinarith [hband1]

private lemma case2_n_sub_k_ge_three_fifths_n
    {n k : ℕ} (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    (3 : ℝ) * n / 5 ≤ ((n - k : ℕ) : ℝ) := by
  have hk_le : k ≤ n := by omega
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    simpa using (Nat.cast_sub hk_le : ((n - k : ℕ) : ℝ) = (n : ℝ) - k)
  have hk_bound : (k : ℝ) ≤ (2 : ℝ) * n / 5 := case2_k_le_two_fifths_n hband
  nlinarith [hsub, hk_bound]

private lemma case2_n_sub_k_lt_two_thirds_n
    {n k : ℕ} (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) (hk_third : n / 3 < k) :
    ((n - k : ℕ) : ℝ) < (2 : ℝ) * n / 3 := by
  have hk_le : k ≤ n := by omega
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    simpa using (Nat.cast_sub hk_le : ((n - k : ℕ) : ℝ) = (n : ℝ) - k)
  have hn_thirds_lt_k_real : (n : ℝ) / 3 < k := by
    have hlt_nat : n < 3 * k := by omega
    have hlt_real : (n : ℝ) < 3 * k := by exact_mod_cast hlt_nat
    nlinarith [hlt_real]
  nlinarith [hsub, hn_thirds_lt_k_real]

private lemma case2_log_lower_left
    {n k : ℕ} (hk : 0 < k) (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    Real.log (5 / 8 : ℝ) ≤ Real.log ((n : ℝ) / (4 * k)) := by
  have hratio : (5 / 8 : ℝ) < (n : ℝ) / (4 * k) := by
    have hband1 : (5 : ℝ) * k < 2 * n := by
      exact_mod_cast hband.1
    have hden_ne : (4 * (k : ℝ)) ≠ 0 := by positivity
    field_simp [hden_ne]
    nlinarith [hband1]
  exact Real.log_le_log (by norm_num) (le_of_lt hratio)

private lemma case2_log_lower_right
    {n k : ℕ} (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) (hk_third : n / 3 < k) :
    Real.log (3 / 2 : ℝ) ≤ Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
  have hk_le : k ≤ n := by omega
  have hnk_pos : 0 < n - k := by omega
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    simpa using (Nat.cast_sub hk_le : ((n - k : ℕ) : ℝ) = (n : ℝ) - k)
  have hnk_lt : ((n - k : ℕ) : ℝ) < (2 : ℝ) * n / 3 :=
    case2_n_sub_k_lt_two_thirds_n hband hk_third
  have hden_pos : 0 < (n : ℝ) - k := by
    have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk_pos
    simpa [hsub] using this
  have hratio : (3 / 2 : ℝ) < (n : ℝ) / ((n : ℝ) - k) := by
    have hden_ne : (n : ℝ) - k ≠ 0 := _root_.ne_of_gt hden_pos
    field_simp [hden_ne]
    nlinarith [hnk_lt]
  exact Real.log_le_log (by norm_num) (le_of_lt hratio)

private lemma two_log_five_eighths_add_three_log_three_halves :
    (2 : ℝ) * Real.log (5 / 8 : ℝ) + (3 : ℝ) * Real.log (3 / 2 : ℝ)
      = Real.log (675 / 512 : ℝ) := by
  have h58_ne : ((5 / 8 : ℝ) ^ 2) ≠ 0 := by positivity
  have h32_ne : ((3 / 2 : ℝ) ^ 3) ≠ 0 := by positivity
  calc
    (2 : ℝ) * Real.log (5 / 8 : ℝ) + (3 : ℝ) * Real.log (3 / 2 : ℝ)
        = Real.log ((5 / 8 : ℝ) ^ 2) + Real.log ((3 / 2 : ℝ) ^ 3) := by
            rw [Real.log_pow, Real.log_pow]
            ring
    _ = Real.log (((5 / 8 : ℝ) ^ 2) * ((3 / 2 : ℝ) ^ 3)) := by
          exact (Real.log_mul h58_ne h32_ne).symm
    _ = Real.log (675 / 512 : ℝ) := by norm_num

private lemma one_fifteenth_log_two_le_one_fifth_log_675_512 :
    (1 / 15 : ℝ) * Real.log 2 ≤ (1 / 5 : ℝ) * Real.log (675 / 512 : ℝ) := by
  nlinarith [log_two_le_three_log_675_512]

private lemma case2_entropy_lower_B
    {n k : ℕ} (hk : 0 < k) (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k)
    (hk_third : n / 3 < k) :
    (k : ℝ) * Real.log ((n : ℝ) / (4 * k))
      + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k))
      ≥ ((n : ℝ) / 15) * Real.log 2 := by
  have hlog_left :
      Real.log (5 / 8 : ℝ) ≤ Real.log ((n : ℝ) / (4 * k)) :=
    case2_log_lower_left hk hband
  have hlog_right :
      Real.log (3 / 2 : ℝ) ≤ Real.log ((n : ℝ) / ((n : ℝ) - k)) :=
    case2_log_lower_right hband hk_third
  have hcoeff :
      ((2 : ℝ) * n / 5) * Real.log (5 / 8 : ℝ)
        + ((3 : ℝ) * n / 5) * Real.log (3 / 2 : ℝ)
      ≤ (k : ℝ) * Real.log (5 / 8 : ℝ)
        + ((n - k : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) := by
    -- Use the extremal coefficient bounds given by the band assumptions.
    have hk_bound : (k : ℝ) ≤ (2 : ℝ) * n / 5 :=
      case2_k_le_two_fifths_n hband
    have hnk_bound : (3 : ℝ) * n / 5 ≤ ((n - k : ℕ) : ℝ) :=
      case2_n_sub_k_ge_three_fifths_n hband
    have hlog58_neg : Real.log (5 / 8 : ℝ) < 0 := by
      exact Real.log_neg (by norm_num) (by norm_num)
    have hlog32_nonneg : 0 ≤ Real.log (3 / 2 : ℝ) := by
      exact Real.log_nonneg (by norm_num)
    exact add_le_add
      (mul_le_mul_of_nonpos_right hk_bound (le_of_lt hlog58_neg))
      (mul_le_mul_of_nonneg_right hnk_bound hlog32_nonneg)
  have hlogs :
      (k : ℝ) * Real.log (5 / 8 : ℝ)
        + ((n - k : ℕ) : ℝ) * Real.log (3 / 2 : ℝ)
      ≤ (k : ℝ) * Real.log ((n : ℝ) / (4 * k))
        + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hlog_left (show (0 : ℝ) ≤ k by positivity))
      (mul_le_mul_of_nonneg_left hlog_right
        (show (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) by positivity))
  have hconst :
      ((n : ℝ) / 15) * Real.log 2
      ≤ ((2 : ℝ) * n / 5) * Real.log (5 / 8 : ℝ)
        + ((3 : ℝ) * n / 5) * Real.log (3 / 2 : ℝ) := by
    have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have hbase : (1 / 15 : ℝ) * Real.log 2 ≤ (1 / 5 : ℝ) * Real.log (675 / 512 : ℝ) :=
      one_fifteenth_log_two_le_one_fifth_log_675_512
    have hmul : (n : ℝ) * ((1 / 15 : ℝ) * Real.log 2)
        ≤ (n : ℝ) * ((1 / 5 : ℝ) * Real.log (675 / 512 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbase hn_nonneg
    have htarget :
        ((n : ℝ) / 15) * Real.log 2 ≤ ((n : ℝ) / 5) * Real.log (675 / 512 : ℝ) := by
      nlinarith [hmul]
    have hrewrite :
        ((2 : ℝ) * n / 5) * Real.log (5 / 8 : ℝ)
          + ((3 : ℝ) * n / 5) * Real.log (3 / 2 : ℝ)
        = ((n : ℝ) / 5) * Real.log (675 / 512 : ℝ) := by
      nlinarith [two_log_five_eighths_add_three_log_three_halves]
    calc
      ((n : ℝ) / 15) * Real.log 2 ≤ ((n : ℝ) / 5) * Real.log (675 / 512 : ℝ) := htarget
      _ = ((2 : ℝ) * n / 5) * Real.log (5 / 8 : ℝ)
          + ((3 : ℝ) * n / 5) * Real.log (3 / 2 : ℝ) := hrewrite.symm
  calc
    ((n : ℝ) / 15) * Real.log 2
        ≤ ((2 : ℝ) * n / 5) * Real.log (5 / 8 : ℝ)
          + ((3 : ℝ) * n / 5) * Real.log (3 / 2 : ℝ) := hconst
    _ ≤ (k : ℝ) * Real.log (5 / 8 : ℝ)
          + ((n - k : ℕ) : ℝ) * Real.log (3 / 2 : ℝ) := hcoeff
    _ ≤ (k : ℝ) * Real.log ((n : ℝ) / (4 * k))
          + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) := hlogs

/-!
## Prefactor bounds

We now control the Stirling prefactor by a very coarse but explicit inequality:
`1 / (8n) ≤ case2Prefactor n k`.
-/

private lemma sqrt_mul_sqrt_sub_le
    {n k : ℕ} (hkn : k ≤ n) :
    Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ n := by
  have hsqrtk_le : Real.sqrt k ≤ Real.sqrt n := by
    exact Real.sqrt_le_sqrt (by exact_mod_cast hkn)
  have hsqrtnk_le : Real.sqrt (n - k : ℕ) ≤ Real.sqrt n := by
    exact Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le n k))
  have hprod_le :
      Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ Real.sqrt n * Real.sqrt n := by
    exact mul_le_mul hsqrtk_le hsqrtnk_le (by positivity) (by positivity)
  have hn_nonneg : (0 : ℝ) ≤ n := by positivity
  calc
    Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ Real.sqrt n * Real.sqrt n := hprod_le
    _ = n := by nlinarith [Real.sq_sqrt hn_nonneg]

private lemma prefactor_denom_le
    {n k : ℕ} (hkn : k < n) :
    Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ (384 : ℝ) * n := by
  have hk_le : k ≤ n := Nat.le_of_lt hkn
  have hsqrt_le : Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ n := sqrt_mul_sqrt_sub_le hk_le
  have he_bound : Real.exp 1 * Real.exp 1 ≤ (384 : ℝ) := by
    have he_nonneg : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos _)
    have he_sq_lt9 : Real.exp 1 * Real.exp 1 < 9 := by
      nlinarith [Real.exp_one_lt_three, he_nonneg]
    linarith
  nlinarith [hsqrt_le, he_bound, show (0 : ℝ) ≤ n by positivity]

private lemma fortyEight_le_sqrt_two_pi_mul
    {n : ℕ} (hn : 2304 < n) :
    (48 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
  -- `2304 = 48^2` and `2 * π ≥ 1`.
  have h48sq_le : (48 : ℝ) ^ 2 ≤ n := by
    exact_mod_cast (show 48 * 48 ≤ n by simpa using Nat.le_of_lt hn)
  have hsqrt_n_ge : (48 : ℝ) ≤ Real.sqrt n := by
    have h48_nonneg : (0 : ℝ) ≤ 48 := by norm_num
    have hsqrt := Real.sqrt_le_sqrt h48sq_le
    simpa [pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg h48_nonneg] using hsqrt
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by
    nlinarith [Real.pi_gt_three]
  have hmul_ge : (n : ℝ) ≤ 2 * Real.pi * n := by
    nlinarith [h2pi_ge1, show (0 : ℝ) ≤ n by positivity]
  exact le_trans hsqrt_n_ge (Real.sqrt_le_sqrt hmul_ge)

private lemma prefactor_ge_inv_eight_mul_n
    {n k : ℕ} (hn : 2304 < n) (hk : 0 < k) (hkn : k < n) :
    (1 : ℝ) / (8 * n)
      ≤ Real.sqrt (2 * Real.pi * n) /
        (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
  have hden_le :
      Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ (384 : ℝ) * n :=
    prefactor_denom_le hkn
  have hnum_ge : (48 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := fortyEight_le_sqrt_two_pi_mul hn
  have hnk1 : 1 ≤ n - k := by omega
  have hden_pos :
      0 < Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ) := by
    refine mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) ?_) ?_
    · exact Real.sqrt_pos.2 (by exact_mod_cast hk)
    · exact Real.sqrt_pos.2 (by exact_mod_cast hnk1)
  have hrecip :
      (1 : ℝ) / ((384 : ℝ) * n)
        ≤ 1 / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
    exact one_div_le_one_div_of_le hden_pos hden_le
  have hscaled :
      (48 : ℝ) / ((384 : ℝ) * n)
        ≤ (48 : ℝ) / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
    have hmul := _root_.mul_le_mul_of_nonneg_left hrecip (by positivity : (0 : ℝ) ≤ 48)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hnum_div :
      (48 : ℝ) / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ))
        ≤ Real.sqrt (2 * Real.pi * n) /
          (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
    exact div_le_div_of_nonneg_right hnum_ge (le_of_lt hden_pos)
  calc
    (1 : ℝ) / (8 * n) = (48 : ℝ) / ((384 : ℝ) * n) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
      norm_num
    _ ≤ (48 : ℝ) / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)) := hscaled
    _ ≤ Real.sqrt (2 * Real.pi * n) /
          (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)) := hnum_div

/-!
## Packaged quantities

These definitions isolate the prefactor, the two entropy ratios,
their product, and the final logarithmic margin.
-/

private noncomputable def case2Prefactor (n k : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * n) / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ))

private noncomputable def case2LeftRatio (n k : ℕ) : ℝ := ((n : ℝ) / k) ^ k

private noncomputable def case2RightRatio (n k : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - k)) ^ (n - k)

private noncomputable def case2EntropyGap (n k : ℕ) : ℝ :=
  (k : ℝ) * Real.log ((n : ℝ) / (4 * k))
    + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k))

private noncomputable def case2LowerModel (n k : ℕ) : ℝ :=
  case2Prefactor n k * case2LeftRatio n k * case2RightRatio n k

private noncomputable def case2Margin (n k : ℕ) : ℝ :=
  Real.log ((1 : ℝ) / (8 * n)) + case2EntropyGap n k - (Nat.sqrt n : ℝ) * Real.log 4

private lemma lt_of_log_lt_log {a b : ℝ}
    (hb : 0 < b) (hlog : Real.log a < Real.log b) : a < b := by
  by_contra hab
  have hba : b ≤ a := le_of_not_gt hab
  have hlog_le : Real.log b ≤ Real.log a := Real.log_le_log hb hba
  exact (not_le_of_gt hlog) hlog_le

private lemma case2Prefactor_pos
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    0 < case2Prefactor n k := by
  have hnk1 : 1 ≤ n - k := by omega
  have hden_pos : 0 < Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ) := by
    refine mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) ?_) ?_
    · exact Real.sqrt_pos.2 (by exact_mod_cast hk)
    · exact Real.sqrt_pos.2 (by exact_mod_cast hnk1)
  have hnum_pos : 0 < Real.sqrt (2 * Real.pi * n) := by
    have hn_pos_nat : 0 < n := lt_trans hk hkn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
    have hinner_pos : 0 < (2 : ℝ) * Real.pi * n := by positivity
    exact Real.sqrt_pos.2 hinner_pos
  simpa [case2Prefactor] using _root_.div_pos hnum_pos hden_pos

private lemma case2LeftRatio_pos
    {n k : ℕ} (hn1 : 1 ≤ n) (hk : 0 < k) :
    0 < case2LeftRatio n k := by
  have hbase_pos : 0 < (n : ℝ) / k := by
    exact _root_.div_pos (by exact_mod_cast (Nat.succ_le_iff.mp hn1)) (by exact_mod_cast hk)
  simpa [case2LeftRatio] using pow_pos hbase_pos k

private lemma case2RightRatio_pos
    {n k : ℕ} (hn1 : 1 ≤ n) (hkn : k < n) :
    0 < case2RightRatio n k := by
  have hk_le : k ≤ n := Nat.le_of_lt hkn
  have hnk1 : 1 ≤ n - k := by omega
  have hden_pos : 0 < (n : ℝ) - k := by
    have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk1
    simpa [Nat.cast_sub hk_le] using this
  have hbase_pos : 0 < (n : ℝ) / ((n : ℝ) - k) := by
    exact _root_.div_pos (by exact_mod_cast (Nat.succ_le_iff.mp hn1)) hden_pos
  simpa [case2RightRatio] using pow_pos hbase_pos (n - k)

private lemma case2LowerModel_pos
    {n k : ℕ} (hn1 : 1 ≤ n) (hk : 0 < k) (hkn : k < n) :
    0 < case2LowerModel n k := by
  have hpref_pos : 0 < case2Prefactor n k := case2Prefactor_pos hk hkn
  have hr1_pos : 0 < case2LeftRatio n k := case2LeftRatio_pos hn1 hk
  have hr2_pos : 0 < case2RightRatio n k := case2RightRatio_pos hn1 hkn
  simpa [case2LowerModel, mul_assoc] using mul_pos (mul_pos hpref_pos hr1_pos) hr2_pos

private lemma case2_ratio_log
    {n k : ℕ} (hn1 : 1 ≤ n) (hk : 0 < k) :
    (k : ℝ) * Real.log ((n : ℝ) / k)
      = (k : ℝ) * Real.log 4 + (k : ℝ) * Real.log ((n : ℝ) / (4 * k)) := by
  -- Factor `n/k` as `4 * (n / (4k))`.
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hratio : (n : ℝ) / k = (4 : ℝ) * ((n : ℝ) / (4 * k)) := by
    field_simp [hk_ne]
  have hdiv_ne : (n : ℝ) / (4 * k) ≠ 0 := by
    exact div_ne_zero
      (by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hn1)))
      (by positivity)
  calc
    (k : ℝ) * Real.log ((n : ℝ) / k)
        = (k : ℝ) * Real.log ((4 : ℝ) * ((n : ℝ) / (4 * k))) := by rw [hratio]
    _ = (k : ℝ) * (Real.log 4 + Real.log ((n : ℝ) / (4 * k))) := by
          congr 1
          rw [Real.log_mul (by norm_num) hdiv_ne]
    _ = (k : ℝ) * Real.log 4 + (k : ℝ) * Real.log ((n : ℝ) / (4 * k)) := by ring

private lemma log_case2LeftRatio {n k : ℕ} :
    Real.log (case2LeftRatio n k) = (k : ℝ) * Real.log ((n : ℝ) / k) := by
  simp [case2LeftRatio]

private lemma log_case2RightRatio {n k : ℕ} :
    Real.log (case2RightRatio n k)
      = ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
  simp [case2RightRatio]

private lemma log_case2LowerModel
    {n k : ℕ} (hn1 : 1 ≤ n) (hk : 0 < k) (hkn : k < n) :
    Real.log (case2LowerModel n k)
      = Real.log (case2Prefactor n k) + (k : ℝ) * Real.log ((n : ℝ) / k)
        + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
  have hpref_pos : 0 < case2Prefactor n k := case2Prefactor_pos hk hkn
  have hr1_pos : 0 < case2LeftRatio n k := case2LeftRatio_pos hn1 hk
  have hr2_pos : 0 < case2RightRatio n k := case2RightRatio_pos hn1 hkn
  calc
    Real.log (case2LowerModel n k)
        = Real.log (case2Prefactor n k * case2LeftRatio n k) + Real.log (case2RightRatio n k) := by
          rw [case2LowerModel, Real.log_mul
            (mul_ne_zero (_root_.ne_of_gt hpref_pos) (_root_.ne_of_gt hr1_pos))
            (_root_.ne_of_gt hr2_pos)]
    _ = (Real.log (case2Prefactor n k) + Real.log (case2LeftRatio n k))
          + Real.log (case2RightRatio n k) := by
          rw [Real.log_mul (_root_.ne_of_gt hpref_pos) (_root_.ne_of_gt hr1_pos)]
    _ = Real.log (case2Prefactor n k) + (k : ℝ) * Real.log ((n : ℝ) / k)
          + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
            simp [log_case2LeftRatio, log_case2RightRatio, add_left_comm, add_comm]

/-!
## Uniform entropy lower bound for Case 2
-/

private lemma case2_entropyGap_lower_bound
    {n k : ℕ} (hk : 0 < k)
    (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    ((n : ℝ) / 15) * Real.log 2 ≤ case2EntropyGap n k := by
  -- The entropy estimate is obtained by splitting according to whether `k ≤ n/3`.
  by_cases hk_third : k ≤ n / 3
  · have hA : ((n : ℝ) / 8) * Real.log 2 ≤ case2EntropyGap n k := by
      simpa [case2EntropyGap] using case2_entropy_lower_A (n := n) (k := k) hk hband hk_third
    have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hfrac : (n : ℝ) / 15 ≤ (n : ℝ) / 8 := by
      have hn_nonneg : (0 : ℝ) ≤ n := by positivity
      nlinarith
    exact le_trans (_root_.mul_le_mul_of_nonneg_right hfrac hlog2_nonneg) hA
  · have hk_third' : n / 3 < k := Nat.lt_of_not_ge hk_third
    simpa [case2EntropyGap] using case2_entropy_lower_B (n := n) (k := k) hk hband hk_third'

private lemma case2_margin_pos
    {n k : ℕ} (hk : 0 < k)
    (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k)
    (hn : 2304 < n) :
    0 < case2Margin n k := by
  have hE15 : ((n : ℝ) / 15) * Real.log 2 ≤ case2EntropyGap n k :=
    case2_entropyGap_lower_bound (n := n) (k := k) hk hband
  have hlog8 : Real.log (8 * n : ℝ) < ((n : ℝ) / 40) * Real.log 2 :=
    log_8n_lt_div40_log2 (n := n) hn
  have hloginv : Real.log ((1 : ℝ) / (8 * n)) = - Real.log (8 * n : ℝ) := by
    simpa [one_div] using (Real.log_inv (8 * n : ℝ))
  have hsqrt_le : (Nat.sqrt n : ℝ) ≤ (n : ℝ) / 48 := by
    have hsqrt_nat : Nat.sqrt n ≤ n / 48 := sqrt_linearize_2304 (n := n) hn
    have hsqrt_cast : (Nat.sqrt n : ℝ) ≤ (n / 48 : ℕ) := by exact_mod_cast hsqrt_nat
    have hdiv_real : ((n / 48 : ℕ) : ℝ) ≤ (n : ℝ) / 48 := by
      have hmul_nat : (n / 48) * 48 ≤ n := by simpa [Nat.mul_comm] using (Nat.mul_div_le n 48)
      have hmul_real : ((n / 48 : ℕ) : ℝ) * 48 ≤ (n : ℝ) := by exact_mod_cast hmul_nat
      nlinarith [hmul_real]
    exact le_trans hsqrt_cast hdiv_real
  have hlog4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; ring
  have hsqrt_log4 :
      (Nat.sqrt n : ℝ) * Real.log 4 ≤ ((n : ℝ) / 24) * Real.log 2 := by
    have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hmul :
        (Nat.sqrt n : ℝ) * Real.log 4 ≤ ((n : ℝ) / 48) * Real.log 4 :=
      _root_.mul_le_mul_of_nonneg_right hsqrt_le hlog4_nonneg
    have hrewrite : ((n : ℝ) / 48) * Real.log 4 = ((n : ℝ) / 24) * Real.log 2 := by
      nlinarith [hlog4_eq]
    exact hrewrite ▸ hmul
  -- The point here is that the positive entropy gain beats both the logarithmic
  -- prefactor loss and the `sqrt n` term in the upper bound.
  have hbase :
      Real.log ((1 : ℝ) / (8 * n)) + ((n : ℝ) / 15) * Real.log 2
        > (Nat.sqrt n : ℝ) * Real.log 4 := by
    have htmp : Real.log ((1 : ℝ) / (8 * n)) > -(((n : ℝ) / 40) * Real.log 2) := by
      rw [hloginv]
      have hneg : -(((n : ℝ) / 40) * Real.log 2) < -Real.log (8 * n : ℝ) := neg_lt_neg hlog8
      simpa [gt_iff_lt] using hneg
    have hmid :
        Real.log ((1 : ℝ) / (8 * n)) + ((n : ℝ) / 15) * Real.log 2
          > ((n : ℝ) / 24) * Real.log 2 := by
      have hmid0 :
          -(((n : ℝ) / 40) * Real.log 2) + ((n : ℝ) / 15) * Real.log 2
            < Real.log ((1 : ℝ) / (8 * n)) + ((n : ℝ) / 15) * Real.log 2 := by
        simpa [add_assoc, add_comm, add_left_comm] using
          add_lt_add_right htmp (((n : ℝ) / 15) * Real.log 2)
      have hcalc : -(((n : ℝ) / 40) * Real.log 2) + ((n : ℝ) / 15) * Real.log 2
          = ((n : ℝ) / 24) * Real.log 2 := by ring
      exact hcalc ▸ hmid0
    exact lt_of_le_of_lt hsqrt_log4 hmid
  have hle : Real.log ((1 : ℝ) / (8 * n)) + ((n : ℝ) / 15) * Real.log 2
      ≤ Real.log ((1 : ℝ) / (8 * n)) + case2EntropyGap n k := by
    simpa [add_assoc, add_comm, add_left_comm] using
      add_le_add_left hE15 (Real.log ((1 : ℝ) / (8 * n)))
  have htail :
      Real.log ((1 : ℝ) / (8 * n)) + case2EntropyGap n k > (Nat.sqrt n : ℝ) * Real.log 4 :=
    lt_of_lt_of_le hbase hle
  simpa [case2Margin, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using htail

private lemma log_UB_eq
    {n k : ℕ} :
    Real.log (upperBound n k : ℝ) = (k : ℝ) * Real.log 4 + (Nat.sqrt n : ℝ) * Real.log 4 := by
  unfold upperBound
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, add_mul]
  ring_nf

private lemma case2_log_lowerModel_ge
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) (hn : 2304 < n) :
    Real.log ((1 : ℝ) / (8 * n)) + (k : ℝ) * Real.log 4 + case2EntropyGap n k
      ≤ Real.log (case2LowerModel n k) := by
  have hn1 : 1 ≤ n := by omega
  have hpref_ge : (1 : ℝ) / (8 * n) ≤ case2Prefactor n k := by
    simpa [case2Prefactor] using prefactor_ge_inv_eight_mul_n (n := n) (k := k) hn hk hkn
  have hlog_pref_ge : Real.log ((1 : ℝ) / (8 * n)) ≤ Real.log (case2Prefactor n k) :=
    Real.log_le_log (by positivity) hpref_ge
  have hrewrite :
      Real.log (case2Prefactor n k) + (k : ℝ) * Real.log ((n : ℝ) / k)
        + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k))
        = Real.log (case2Prefactor n k) + (k : ℝ) * Real.log 4 + case2EntropyGap n k := by
    simp [case2EntropyGap, case2_ratio_log (hn1 := hn1) (hk := hk),
      add_assoc, add_left_comm, add_comm]
  have hleft :
      Real.log ((1 : ℝ) / (8 * n)) + (k : ℝ) * Real.log 4 + case2EntropyGap n k
        ≤ Real.log (case2Prefactor n k) + (k : ℝ) * Real.log 4 + case2EntropyGap n k := by
    have htmp := add_le_add_right hlog_pref_ge ((k : ℝ) * Real.log 4 + case2EntropyGap n k)
    linarith [htmp]
  have hright :
      Real.log (case2Prefactor n k) + (k : ℝ) * Real.log 4 + case2EntropyGap n k
        = Real.log (case2LowerModel n k) := by
    calc
      Real.log (case2Prefactor n k) + (k : ℝ) * Real.log 4 + case2EntropyGap n k
          = Real.log (case2Prefactor n k) + (k : ℝ) * Real.log ((n : ℝ) / k)
              + ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
                exact hrewrite.symm
      _ = Real.log (case2LowerModel n k) :=
        (log_case2LowerModel (hn1 := hn1) (hk := hk) (hkn := hkn)).symm
  calc
    Real.log ((1 : ℝ) / (8 * n)) + (k : ℝ) * Real.log 4 + case2EntropyGap n k
        ≤ Real.log (case2Prefactor n k) + (k : ℝ) * Real.log 4 + case2EntropyGap n k := hleft
    _ = Real.log (case2LowerModel n k) := hright

private lemma case2_lowerModel_le_choose
    {n k : ℕ} (hn1 : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    case2LowerModel n k ≤ (n.choose k : ℝ) := by
  simpa [case2LowerModel, case2Prefactor, case2LeftRatio, case2RightRatio] using
    choose_lower_entropy_bound (n := n) (k := k) hn1 hk1 hkn

private lemma case2_ub_lt_lowerModel
    {n k : ℕ} (hn : 2304 < n) (hk : 0 < k)
    (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    (upperBound n k : ℝ) < case2LowerModel n k := by
  have hn1 : 1 ≤ n := by omega
  have hkn : k < n := by omega
  have hmargin : 0 < case2Margin n k :=
    case2_margin_pos (n := n) (k := k) hk hband hn
  have hlower :
      Real.log ((1 : ℝ) / (8 * n)) + (k : ℝ) * Real.log 4 + case2EntropyGap n k
        ≤ Real.log (case2LowerModel n k) :=
    case2_log_lowerModel_ge (n := n) (k := k) hk hkn hn
  have hUBlog_lt :
      Real.log (upperBound n k : ℝ)
        < Real.log ((1 : ℝ) / (8 * n)) + (k : ℝ) * Real.log 4 + case2EntropyGap n k := by
    have htmp :
        (k : ℝ) * Real.log 4 + (Nat.sqrt n : ℝ) * Real.log 4
          < Real.log ((1 : ℝ) / (8 * n)) + (k : ℝ) * Real.log 4 + case2EntropyGap n k := by
      have htail :
          (Nat.sqrt n : ℝ) * Real.log 4
            < Real.log ((1 : ℝ) / (8 * n)) + case2EntropyGap n k := by
        simpa [case2Margin, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmargin
      linarith [htail]
    rw [log_UB_eq (n := n) (k := k)]
    exact htmp
  have hlog_gap :
      Real.log (upperBound n k : ℝ)
        < Real.log (case2LowerModel n k) :=
    lt_of_lt_of_le hUBlog_lt hlower
  have hlower_pos :
      0 < case2LowerModel n k :=
    case2LowerModel_pos (n := n) (k := k) hn1 hk hkn
  exact lt_of_log_lt_log hlower_pos hlog_gap

private lemma case2_ub_lt_choose
    {n k : ℕ} (hn : 2304 < n) (hk : 0 < k)
    (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k) :
    (upperBound n k : ℝ) < (n.choose k : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk
  have hkn : k < n := by omega
  have hUB_lt_lower :
      (upperBound n k : ℝ) < case2LowerModel n k :=
    case2_ub_lt_lowerModel (n := n) (k := k) hn hk hband
  have hlower_le_choose :
      case2LowerModel n k ≤ (n.choose k : ℝ) := by
    exact case2_lowerModel_le_choose (n := n) (k := k) hn1 hk1 hkn
  exact lt_of_lt_of_le hUB_lt_lower hlower_le_choose

/--
Case 2: in the middle band `5 * k < 2 * n < 8 * k`,
the hypothesis `n.choose k ≤ upperBound n k` forces `n ≤ 2304`.

Equivalently, for every `n > 2304` in this band, one has
`upperBound n k < n.choose k`.

The proof combines:

* the explicit entropy lower bound `case2EntropyGap`,
* a coarse lower bound for the Stirling prefactor, and
* the generic entropy lower bound for binomial coefficients from `EntropyChoose`.
-/
lemma case_two_bound_n
    {n k : ℕ} (hk : 0 < k)
    (hband : 5 * k < 2 * n ∧ 2 * n < 8 * k)
    (hchoose : n.choose k ≤ upperBound n k) :
    n ≤ 2304 := by
  by_contra hn_small
  have hn_big : 2304 < n := lt_of_not_ge hn_small
  have hUB_lt_choose : (upperBound n k : ℝ) < (n.choose k : ℝ) :=
    case2_ub_lt_choose (n := n) (k := k) hn_big hk hband
  have hchoose_real : (n.choose k : ℝ) ≤ (upperBound n k : ℝ) := by
    exact_mod_cast hchoose
  exact (not_lt_of_ge hchoose_real) hUB_lt_choose

end SylvesterSchur
