/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sylvester-Schur Theorem (Base)

This module provides basic reductions and prime-factorization envelope lemmas
used by later modules in the Sylvester-Schur development.
-/

open scoped BigOperators

namespace SylvesterSchur

open Nat

/-! ## 0. Reduction: ascFactorial ↔ choose -/

lemma prime_dvd_ascFactorial_of_prime_dvd_choose
    {n k p : ℕ} (_hp : p.Prime) (hpdvd : p ∣ (n + k - 1).choose k) :
    p ∣ n.ascFactorial k := by
  have hmul := Nat.ascFactorial_eq_factorial_mul_choose' n k
  simpa [hmul] using (dvd_mul_of_dvd_right hpdvd k.factorial)

lemma two_mul_le_add_sub_one_of_lt {n k : ℕ} (hkn : k < n) :
    2 * k ≤ n + k - 1 := by
  omega

/-! ## 1. Contraposition packaging -/

def NoLargePrimeDividesChoose (n k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → k < p → ¬ p ∣ n.choose k

lemma no_large_prime_from_neg_exists {n k : ℕ}
    (h : ¬ ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k) :
    NoLargePrimeDividesChoose n k := by
  intro p hp hkp hpdvd
  exact h ⟨p, hp, hkp, hpdvd⟩

/-! ## 2. Paper Lemma 1: prime powers dividing choose are bounded -/

/-- Erdős Lemma (§0 in paper):
if `0 < n`, `k ≤ n`, `p` is prime, and `p ^ a ∣ (n choose k)`, then `p ^ a ≤ n`. -/
lemma prime_pow_dvd_choose_le {n k p a : ℕ}
    (hn : 0 < n) (hk_le : k ≤ n) (hp : p.Prime) (hpow : p ^ a ∣ n.choose k) :
    p ^ a ≤ n := by
  have hne : n.choose k ≠ 0 := (Nat.choose_pos hk_le).ne'
  have hle : a ≤ (n.choose k).factorization p := (hp.pow_dvd_iff_le_factorization hne).mp hpow
  calc p ^ a ≤ p ^ (n.choose k).factorization p := Nat.pow_le_pow_right hp.pos hle
    _ ≤ n := Nat.pow_factorization_choose_le hn

/-! ## 3. Choose factorization support ≤ k (Bertrand-style plumbing, used by Erdős too) -/

def primesLe (k : ℕ) : Finset ℕ := {p ∈ Finset.range (k + 1) | p.Prime}

lemma choose_eq_prod_primes_le
    {n k : ℕ} (hk_le : k ≤ n) (hno : NoLargePrimeDividesChoose n k) :
    n.choose k =
      ∏ p ∈ primesLe k, p ^ (n.choose k).factorization p := by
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
    have hp_le_k : p ≤ k := by
      by_contra h; push_neg at h; exact hno p hp_prime h hp_dvd
    simp only [primesLe, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp_prime⟩
  · intro p _ hnp
    have : (n.choose k).factorization p = 0 := by
      rwa [Finsupp.mem_support_iff, not_not] at hnp
    simp [this]

/-! ## 4. Prime-power envelope (this is the “lemma about prime powers” line in the paper) -/

/-- Erdős’ envelope: product of `p ^ (⌊log_p n⌋)` for primes `p ≤ k`. -/
def primePowerEnvelope (n k : ℕ) : ℕ :=
  ∏ p ∈ primesLe k, p ^ (Nat.log p n)

/-- Under “no prime > k divides choose”, `choose ≤ primePowerEnvelope`. -/
lemma choose_le_prime_power_envelope_of_no_large_prime
    {n k : ℕ} (hk_le : k ≤ n) (hno : NoLargePrimeDividesChoose n k) :
    n.choose k ≤ primePowerEnvelope n k := by
  classical
  rw [choose_eq_prod_primes_le hk_le hno]
  unfold primePowerEnvelope
  apply Finset.prod_le_prod
  · intro p _; exact Nat.zero_le _
  · intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    exact Nat.pow_le_pow_right hp_prime.pos Nat.factorization_choose_le_log


end SylvesterSchur
