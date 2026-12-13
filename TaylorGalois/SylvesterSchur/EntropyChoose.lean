/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import TaylorGalois.SylvesterSchur.SylvesterSchurCore

/-!
# Entropy-style lower bounds for binomial coefficients

This file proves a reusable lower bound for binomial coefficients of the form

`C(n,k) ≳ prefactor * (n / k)^k * (n / (n - k))^(n - k)`.

The proof is organized in three steps:

1. Prove lower/upper Stirling-type bounds for factorials.
2. Rewrite `Nat.choose` as a factorial ratio over `ℝ`.
3. Convert the resulting expression into the standard entropy-style form.

The main output is `choose_lower_entropy_bound`, which is intended to be reused
in later arguments rather than tied specifically to the Sylvester–Schur proof.
-/

namespace SylvesterSchur

open Nat

/-- Lower Stirling bound for `m!`, in a form convenient for later division estimates. -/
private lemma factorial_lower_stirling (m : ℕ) :
    Real.sqrt (2 * Real.pi * m) * (((m : ℝ) / Real.exp 1) ^ m) ≤ (m.factorial : ℝ) := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using Stirling.le_factorial_stirling m

/--
A uniform upper bound on `Stirling.stirlingSeq m` for `m ≥ 1`.

This packages the monotonicity of the auxiliary Stirling sequence into the
specific constant needed for the factorial upper bound below.
-/
private lemma stirlingSeq_le_one (m : ℕ) (hm : 1 ≤ m) :
    Stirling.stirlingSeq m ≤ Real.exp 1 / Real.sqrt 2 := by
  simpa [Nat.sub_add_cancel hm, Stirling.stirlingSeq_one] using
    (Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1)) :
      Stirling.stirlingSeq ((m - 1) + 1) ≤ Stirling.stirlingSeq (0 + 1))

/--
Upper Stirling bound for `m!` when `m ≥ 1`.

The proof unwraps `Stirling.stirlingSeq`, bounds it by a constant, and then
multiplies back by the positive normalization factor `d`.
-/
private lemma factorial_upper_stirling (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * (((m : ℝ) / Real.exp 1) ^ m) := by
  have hm_pos : 0 < m := by omega
  -- `d` is the standard normalization factor appearing in `Stirling.stirlingSeq`.
  set d : ℝ := Real.sqrt 2 * Real.sqrt m * (((m : ℝ) / Real.exp 1) ^ m) with hd
  have hineq : (m.factorial : ℝ) / d ≤ Real.exp 1 / Real.sqrt 2 := by
    simpa [hd, Stirling.stirlingSeq] using stirlingSeq_le_one m hm
  have hd_pos : 0 < d := by
    have hm_real_pos : (0 : ℝ) < m := by
      exact_mod_cast hm_pos
    have hpow_pos : 0 < (((m : ℝ) / Real.exp 1) ^ m) := by
      exact pow_pos (_root_.div_pos hm_real_pos (Real.exp_pos 1)) _
    have hsqrt2_pos : 0 < (Real.sqrt 2 : ℝ) := by
      positivity
    have hsqrtm_pos : 0 < Real.sqrt m := by
      exact Real.sqrt_pos.2 hm_real_pos
    simpa [hd, mul_assoc] using mul_pos (mul_pos hsqrt2_pos hsqrtm_pos) hpow_pos
  have hmul :
      ((m.factorial : ℝ) / d) * d ≤ (Real.exp 1 / Real.sqrt 2) * d :=
    _root_.mul_le_mul_of_nonneg_right hineq (le_of_lt hd_pos)
  have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by
    exact _root_.ne_of_gt (show (0 : ℝ) < Real.sqrt 2 by positivity)
  calc
    (m.factorial : ℝ) = ((m.factorial : ℝ) / d) * d := by
      field_simp [_root_.ne_of_gt hd_pos]
    _ ≤ (Real.exp 1 / Real.sqrt 2) * d := hmul
    _ = Real.exp 1 * Real.sqrt m * (((m : ℝ) / Real.exp 1) ^ m) := by
      rw [hd]
      field_simp [hsqrt2_ne]

/--
Rewrite `Nat.choose` as the usual factorial quotient, but already cast to `ℝ`.

This is the bridge from combinatorics in `ℕ` to the analytic inequalities used later.
-/
private lemma choose_eq_factorial_ratio_real
    {n k : ℕ} (hk_le : k ≤ n) :
    (n.choose k : ℝ)
      = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  rw [Nat.choose_eq_factorial_div_factorial hk_le, Nat.cast_div]
  · simp [Nat.cast_mul, div_eq_mul_inv, mul_comm]
  · exact Nat.factorial_mul_factorial_dvd_factorial hk_le
  · exact_mod_cast (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))

/--
Split the normalized power ratio into the standard entropy-style factors
`(n / k)^k` and `(n / (n - k))^(n - k)`.

The assumptions `1 ≤ k` and `1 ≤ n - k` are exactly what is needed to justify
division and power manipulations without degeneracies.
-/
private lemma pow_ratio_split_pos
    {n k : ℕ} (hk : 1 ≤ k) (hkn1 : 1 ≤ n - k) :
    ((((n : ℝ) / Real.exp 1) ^ n) /
        ((((k : ℝ) / Real.exp 1) ^ k) * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      = (((n : ℝ) / k) ^ k) * (((n : ℝ) / ((n : ℝ) - k)) ^ (n - k)) := by
  have hk_le : k ≤ n := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast hkn1
  have hk_ne : (k : ℝ) ≠ 0 := _root_.ne_of_gt hk_pos
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := _root_.ne_of_gt hnk_pos
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hkdiv_ne : ((k : ℝ) / Real.exp 1) ≠ 0 := div_ne_zero hk_ne he_ne
  have hnkdiv_ne : ((((n - k : ℕ) : ℝ) / Real.exp 1)) ≠ 0 := div_ne_zero hnk_ne he_ne
  have hsum : k + (n - k) = n := Nat.add_sub_of_le hk_le
  have hratio1 : ((n : ℝ) / Real.exp 1) / ((k : ℝ) / Real.exp 1) = (n : ℝ) / k := by
    field_simp [he_ne, hk_ne]
  have hratio2 :
      ((n : ℝ) / Real.exp 1) / (((n - k : ℕ) : ℝ) / Real.exp 1)
        = (n : ℝ) / (((n - k : ℕ) : ℝ)) := by
    field_simp [he_ne, hnk_ne]
  calc
    ((((n : ℝ) / Real.exp 1) ^ n) /
        ((((k : ℝ) / Real.exp 1) ^ k) * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
        = ((((n : ℝ) / Real.exp 1) ^ k) * (((n : ℝ) / Real.exp 1) ^ (n - k))) /
            ((((k : ℝ) / Real.exp 1) ^ k)
              * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
          rw [← hsum, pow_add]
          simp
    -- Separate the quotient into a product of two quotients, one for `k` and one for `n - k`.
    _ = ((((n : ℝ) / Real.exp 1) ^ k) / (((k : ℝ) / Real.exp 1) ^ k))
          * ((((n : ℝ) / Real.exp 1) ^ (n - k))
              / ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
          field_simp [pow_ne_zero _ hkdiv_ne, pow_ne_zero _ hnkdiv_ne]
    -- Convert quotient of powers into power of quotient.
    _ = ((((n : ℝ) / Real.exp 1) / ((k : ℝ) / Real.exp 1)) ^ k)
          * ((((n : ℝ) / Real.exp 1) / (((n - k : ℕ) : ℝ) / Real.exp 1)) ^ (n - k)) := by
          rw [← div_pow, ← div_pow]
    _ = (((n : ℝ) / k) ^ k) * (((n : ℝ) / ((n : ℝ) - k)) ^ (n - k)) := by
          have hratio2' :
              ((n : ℝ) / Real.exp 1) / (((n - k : ℕ) : ℝ) / Real.exp 1)
                = (n : ℝ) / ((n : ℝ) - k) := by
            simpa [Nat.cast_sub hk_le] using hratio2
          simp [hratio1, hratio2']

/--
Upper bound for the denominator `k! (n-k)!` using the Stirling upper bound on each factor.
-/
private lemma choose_denominator_stirling_bound
    {n k : ℕ} (hk : 1 ≤ k) (hkn1 : 1 ≤ n - k) :
    ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) ≤
      (Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
        * (Real.exp 1 * Real.sqrt (n - k : ℕ)
            * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
  have hk_up := factorial_upper_stirling k hk
  have hnk_up := factorial_upper_stirling (n - k) hkn1
  exact mul_le_mul hk_up hnk_up (by positivity) (by positivity)

/-- Positivity of the real denominator appearing in the factorial ratio for `choose`. -/
private lemma choose_factorial_denominator_pos
    {n k : ℕ} :
    0 < ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  exact mul_pos
    (by exact_mod_cast (Nat.factorial_pos k))
    (by exact_mod_cast (Nat.factorial_pos (n - k)))

/--
Raw Stirling lower bound for `n.choose k`, still written in terms of
`((m / e)^m)`-style factors.
-/
private lemma choose_lower_stirling_raw
    {n k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    (Real.sqrt (2 * Real.pi * n) * (((n : ℝ) / Real.exp 1) ^ n))
      / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
         * (Real.exp 1 * Real.sqrt (n - k : ℕ)
            * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      ≤ (n.choose k : ℝ) := by
  have hk_le : k ≤ n := Nat.le_of_lt hkn
  have hkn1 : 1 ≤ n - k := by omega
  have hchoose := choose_eq_factorial_ratio_real (n := n) (k := k) hk_le
  have hnum := factorial_lower_stirling n
  have hden_le :=
    choose_denominator_stirling_bound (n := n) (k := k) hk hkn1
  have hden_pos :
      0 < ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) :=
    choose_factorial_denominator_pos (n := n) (k := k)
  have hstirling_den_pos :
      0 <
        (Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
          * (Real.exp 1 * Real.sqrt (n - k : ℕ)
              * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
    exact lt_of_lt_of_le hden_pos hden_le
  have hstirling_den_inv_le :
      1 /
          ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
            * (Real.exp 1 * Real.sqrt (n - k : ℕ)
                * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
        ≤
        1 / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    exact one_div_le_one_div_of_le hden_pos hden_le
  have hquot_le :
      (Real.sqrt (2 * Real.pi * n) * (((n : ℝ) / Real.exp 1) ^ n))
        / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
           * (Real.exp 1 * Real.sqrt (n - k : ℕ)
              * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      ≤ (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    calc
      (Real.sqrt (2 * Real.pi * n) * (((n : ℝ) / Real.exp 1) ^ n))
          / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
              * (Real.exp 1 * Real.sqrt (n - k : ℕ)
                  * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
          ≤ (n.factorial : ℝ)
              / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
                  * (Real.exp 1 * Real.sqrt (n - k : ℕ)
                      * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) := by
            exact _root_.div_le_div_of_nonneg_right hnum (le_of_lt hstirling_den_pos)
      _ = (n.factorial : ℝ)
            * (
                ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
                  * (Real.exp 1 * Real.sqrt (n - k : ℕ)
                      * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))⁻¹) := by
            rw [div_eq_mul_inv]
      _ ≤ (n.factorial : ℝ) * (((k.factorial : ℝ) * ((n - k).factorial : ℝ))⁻¹) := by
            refine _root_.mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [one_div] using hstirling_den_inv_le
      _ = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
            rw [div_eq_mul_inv]
  calc
    (Real.sqrt (2 * Real.pi * n) * (((n : ℝ) / Real.exp 1) ^ n))
      / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
         * (Real.exp 1 * Real.sqrt (n - k : ℕ)
            * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      ≤ (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := hquot_le
    _ = (n.choose k : ℝ) := by simpa using hchoose.symm

/--
Repackage `choose_lower_stirling_raw` by isolating the square-root/exponential
prefactor from the main power ratio.
-/
private lemma choose_lower_pref_ratio
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    (Real.sqrt (2 * Real.pi * n)
        / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)))
      * ((((n : ℝ) / Real.exp 1) ^ n) /
          ((((k : ℝ) / Real.exp 1) ^ k) * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      ≤ (n.choose k : ℝ) := by
  have hraw :
      (Real.sqrt (2 * Real.pi * n) * (((n : ℝ) / Real.exp 1) ^ n))
        / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
            * (Real.exp 1 * Real.sqrt (n - k : ℕ)
                * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      ≤ (n.choose k : ℝ) := choose_lower_stirling_raw (n := n) (k := k) hn hk hkn
  have hkn1 : 1 ≤ n - k := by omega
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hk_sqrt_ne : Real.sqrt k ≠ 0 := by
    apply _root_.ne_of_gt
    exact Real.sqrt_pos.2 (by exact_mod_cast hk)
  have hnk_sqrt_ne : Real.sqrt (n - k : ℕ) ≠ 0 := by
    apply _root_.ne_of_gt
    exact Real.sqrt_pos.2 (by exact_mod_cast hkn1)
  have hkpow_ne : (((k : ℝ) / Real.exp 1) ^ k) ≠ 0 := by
    apply pow_ne_zero
    exact div_ne_zero (by exact_mod_cast (Nat.ne_of_gt hk)) he_ne
  have hnkpow_ne : ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) ≠ 0 := by
    apply pow_ne_zero
    exact div_ne_zero (by exact_mod_cast (Nat.ne_of_gt hkn1)) he_ne
  -- Pure algebraic normalization of the raw bound into “prefactor × ratio” form.
  have hrewrite :
      (Real.sqrt (2 * Real.pi * n) * (((n : ℝ) / Real.exp 1) ^ n))
        / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
            * (Real.exp 1 * Real.sqrt (n - k : ℕ)
                * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      =
      (Real.sqrt (2 * Real.pi * n)
          / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)))
        * ((((n : ℝ) / Real.exp 1) ^ n) /
            ((((k : ℝ) / Real.exp 1) ^ k)
              * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) := by
    field_simp [he_ne, hk_sqrt_ne, hnk_sqrt_ne, hkpow_ne, hnkpow_ne]
  have hrewrite' :
      (Real.sqrt (2 * Real.pi * n)
          / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)))
        * ((((n : ℝ) / Real.exp 1) ^ n) /
            ((((k : ℝ) / Real.exp 1) ^ k) * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      =
      (Real.sqrt (2 * Real.pi * n) * (((n : ℝ) / Real.exp 1) ^ n))
        / ((Real.exp 1 * Real.sqrt k * (((k : ℝ) / Real.exp 1) ^ k))
            * (Real.exp 1 * Real.sqrt (n - k : ℕ)
                * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) := by
    exact hrewrite.symm
  rw [hrewrite']
  exact hraw

/--
Identify the normalized power ratio with the entropy-style expression.

This is just `pow_ratio_split_pos` rewritten in the direction convenient for the final theorem.
-/
private lemma choose_entropy_ratio_eq
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (((n : ℝ) / k) ^ k) * (((n : ℝ) / ((n : ℝ) - k)) ^ (n - k))
      =
    ((((n : ℝ) / Real.exp 1) ^ n) /
      ((((k : ℝ) / Real.exp 1) ^ k) * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) := by
  have hkn1 : 1 ≤ n - k := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hkn)
  simpa using (pow_ratio_split_pos (n := n) (k := k) hk hkn1).symm

/--
A reusable entropy-style lower bound for binomial coefficients.

This is the main result of the file.  It packages the Stirling lower bound for
`n!`, the Stirling upper bounds for `k!` and `(n-k)!`, and the algebraic rewrite
into the standard entropy-type form.
-/
lemma choose_lower_entropy_bound
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    (Real.sqrt (2 * Real.pi * n)
        / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ)))
      * (((n : ℝ) / k) ^ k) * (((n : ℝ) / ((n : ℝ) - k)) ^ (n - k))
      ≤ (n.choose k : ℝ) := by
  let pref : ℝ :=
    Real.sqrt (2 * Real.pi * n) / (Real.exp 1 * Real.exp 1 * Real.sqrt k * Real.sqrt (n - k : ℕ))
  have hpref :
      pref * ((((n : ℝ) / Real.exp 1) ^ n) /
        ((((k : ℝ) / Real.exp 1) ^ k) * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))))
      ≤ (n.choose k : ℝ) := by
    simpa [pref] using choose_lower_pref_ratio (n := n) (k := k) hn hk hkn
  have hmain :
      pref * (((n : ℝ) / k) ^ k) * (((n : ℝ) / ((n : ℝ) - k)) ^ (n - k))
        ≤ (n.choose k : ℝ) := by
    calc
      pref * (((n : ℝ) / k) ^ k) * (((n : ℝ) / ((n : ℝ) - k)) ^ (n - k))
          = pref * ((((n : ℝ) / Real.exp 1) ^ n) /
              ((((k : ℝ) / Real.exp 1) ^ k)
                * ((((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))) := by
            rw [mul_assoc, choose_entropy_ratio_eq (n := n) (k := k) hk hkn]
      _ ≤ (n.choose k : ℝ) := hpref
  simpa [pref] using hmain

end SylvesterSchur
