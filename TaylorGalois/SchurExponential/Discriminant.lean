/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Adapted from the Formal Conjectures proof in anatoliiohorodnyk/lean-fc-proofs,
commit 83f95df1123bfdc7937bb7358bb65f658c30d554.
Changed for this project: split into dependency modules; replace the
FormalConjecturesUtil import and remove catalogue-only attributes.
See verification/schur_exponential/SOURCE.md for the exact adaptation.
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

/--
The truncated exponential polynomial `truncatedExp n` is
given by `∑_{j=0}^{n} x^j / j!` over `ℚ`, which is the
`n`-th partial sum of the Taylor series for the exponential function `e^x`.
-/
noncomputable def truncatedExp (n : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (n + 1), (1 / j ! : ℚ) • X ^ j

open Polynomial Finset in
/-- Splitting `j ≠ i` into `j > i` and `j < i`, and swapping the order in the second part. -/
lemma sch_prod_pairs {M : Type*} [CommMonoid M] {n : ℕ} (F : Fin n → Fin n → M) :
    ∏ i, ∏ j ∈ univ.erase i, F i j =
      (∏ i, ∏ j ∈ Ioi i, F i j) * ∏ i, ∏ j ∈ Ioi i, F j i := by
  have h1 : ∀ i : Fin n, ∏ j ∈ univ.erase i, F i j =
      (∏ j ∈ Ioi i, F i j) * ∏ j ∈ Iio i, F i j := by
    intro i
    rw [← prod_union]
    · congr 1; ext j; simp [lt_or_gt_of_ne, ne_comm, or_comm]
    · rw [disjoint_left]; intro a ha hb; simp at ha hb; omega
  rw [prod_congr rfl (fun i _ => h1 i), prod_mul_distrib]
  congr 1
  apply prod_comm'
  intro x y
  simp

open Polynomial Finset in
/-- `∏_{i ≠ j} (vᵢ - vⱼ) = (-1)^{#pairs} ∏_{i<j} (vⱼ - vᵢ)²`. -/
lemma sch_prod_ne_eq {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    ∏ i, ∏ j ∈ univ.erase i, (v i - v j) =
      (-1) ^ (∑ i : Fin n, (Ioi i).card) * (∏ i, ∏ j ∈ Ioi i, (v j - v i)) ^ 2 := by
  rw [sch_prod_pairs, sq, ← mul_assoc]
  congr 1
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [← prod_neg]
  apply prod_congr rfl; intro j _
  ring

open Polynomial Finset in
/-- `g_n = n! · f_n = ∑_{j ≤ n} (n!/j!) X^j`. -/
noncomputable def schG (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ j ∈ range (n + 1), C ((n.factorial / j.factorial : ℕ) : R) * X ^ j

open Polynomial Finset in
lemma sch_fact_div (n k : ℕ) (hk : k < n) :
    n.factorial / (k + 1).factorial * (k + 1) = n.factorial / k.factorial := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial (show k + 1 ≤ n by omega)
  have h1 : n.factorial / (k + 1).factorial = m := by
    rw [hm, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  have h2 : n.factorial / k.factorial = (k + 1) * m := by
    rw [hm, Nat.factorial_succ, mul_assoc, mul_comm (k + 1), mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
    ring
  rw [h1, h2, mul_comm]

open Polynomial Finset in
lemma sch_derivative_G (R : Type*) [CommRing R] (n : ℕ) :
    derivative (schG R n) = schG R n - X ^ n := by
  unfold schG
  rw [derivative_sum, sum_range_succ', sum_range_succ (n := n)]
  simp only [derivative_C_mul_X_pow, Nat.cast_zero, mul_zero, C_0, zero_mul, add_zero,
    Nat.div_self (Nat.factorial_pos n), Nat.cast_one, C_1, one_mul, add_sub_cancel_right]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  simp only [Nat.add_sub_cancel]
  congr 2
  rw [← sch_fact_div n k hk]
  push_cast
  ring

open Polynomial Finset in
lemma sch_eval_zero_G (R : Type*) [CommRing R] (n : ℕ) : eval 0 (schG R n) = n.factorial := by
  unfold schG
  rw [eval_finsetSum, sum_range_succ']
  simp

open Polynomial Finset in
/-- Derivative of `∏ (X - vᵢ)` at a root. -/
lemma sch_eval_derivative_prod {L : Type*} [Field L] {n : ℕ} (v : Fin n → L) (i : Fin n) :
    eval (v i) (derivative (∏ j, (X - C (v j)))) = ∏ j ∈ univ.erase i, (v i - v j) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, sum_eq_single i]
  · simp [eval_prod]
  · intro k _ hk
    rw [eval_mul, eval_prod]
    apply mul_eq_zero_of_left
    apply prod_eq_zero (i := i) (mem_erase.mpr ⟨fun h => hk h.symm, mem_univ _⟩)
    simp
  · simp

open Polynomial Finset in
/-- M6a: the square of the Vandermonde product of the roots of `g_n`. -/
lemma sch_delta_sq {L : Type*} [Field L] {n : ℕ} (v : Fin n → L)
    (hv : schG L n = ∏ i, (X - C (v i))) :
    (∏ i, ∏ j ∈ Ioi i, (v j - v i)) ^ 2 =
      (-1) ^ (∑ i : Fin n, (Ioi i).card) * ((n.factorial : L)) ^ n := by
  have hne : ∏ i, ∏ j ∈ univ.erase i, (v i - v j) = ∏ i : Fin n, (-(v i ^ n)) := by
    apply prod_congr rfl; intro i _
    rw [← sch_eval_derivative_prod, ← hv, sch_derivative_G, eval_sub, hv]
    simp [eval_prod]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have hprod : ∏ i, v i = (-1) ^ n * (n.factorial : L) := by
    have h0 := sch_eval_zero_G L n
    rw [hv, eval_prod] at h0
    simp only [eval_sub, eval_X, eval_C, zero_sub] at h0
    rw [prod_neg, card_univ, Fintype.card_fin] at h0
    rw [← h0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  have hne' : ∏ i, ∏ j ∈ univ.erase i, (v i - v j) = (n.factorial : L) ^ n := by
    rw [hne, prod_neg, card_univ, Fintype.card_fin, prod_pow, hprod, mul_pow, ← mul_assoc,
      ← pow_mul, ← pow_add]
    have : Even (n + n * n) := by
      rcases Nat.even_or_odd n with h | h
      · exact h.add (h.mul_right n)
      · exact h.add_odd (h.mul h)
    rw [this.neg_one_pow, one_mul]
  have key := sch_prod_ne_eq v
  rw [hne'] at key
  rw [key, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

open Polynomial Finset in
lemma sch_P_eq (n : ℕ) : ∑ i : Fin n, (Ioi i).card = ∑ k ∈ range n, k := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  omega

open Polynomial Finset in
lemma sch_S_mod (n : ℕ) :
    (∑ k ∈ range n, k) % 2 = if n % 4 = 0 ∨ n % 4 = 1 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    split_ifs at ih with h1 <;> split_ifs with h2 <;> omega

open Polynomial Finset in
/-- `n!` is not a square for `n ≥ 2`. -/
lemma sch_factorial_not_square (n : ℕ) (hn : 2 ≤ n) : ¬ IsSquare n.factorial := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hv : padicValNat p n.factorial = 1 := by
    rw [padicValNat_factorial (b := 2)]
    · simp only [Nat.Ico_succ_singleton, sum_singleton, pow_one]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · rw [Nat.log_lt_iff_lt_pow hp.one_lt (by omega)]
      have : n < 2 * p := by omega
      nlinarith
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact Nat.factorial_ne_zero n hr
  rw [hr, padicValNat.mul hr0 hr0] at hv
  omega

open Polynomial Finset in
/-- M6b: `(-1)^{n(n-1)/2} (n!)^n` is a rational square iff `4 ∣ n` (for `n ≥ 2`). -/
lemma sch_square_iff (n : ℕ) (hn : 2 ≤ n) :
    IsSquare ((-1 : ℚ) ^ (∑ k ∈ range n, k) * (n.factorial : ℚ) ^ n) ↔ n % 4 = 0 := by
  have hS := sch_S_mod n
  have hf0 : (0 : ℚ) < (n.factorial : ℚ) ^ n := by positivity
  constructor
  · intro hsq
    by_contra h4
    rcases Nat.even_or_odd (∑ k ∈ range n, k) with he | ho
    · -- then `n % 4 = 1`, `n` odd
      have h1 : n % 4 = 1 := by
        rw [Nat.even_iff] at he; split_ifs at hS <;> omega
      rw [he.neg_one_pow, one_mul] at hsq
      obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      obtain ⟨q, hq⟩ := hsq
      have hF : (n.factorial : ℚ) ≠ 0 := by positivity
      have : IsSquare (n.factorial : ℚ) := by
        refine ⟨q / (n.factorial : ℚ) ^ m, ?_⟩
        field_simp
        calc (n.factorial : ℚ) * ((n.factorial : ℚ) ^ m) ^ 2
            = (n.factorial : ℚ) ^ (2 * m + 1) := by ring
          _ = (n.factorial : ℚ) ^ n := by rw [← hm]
          _ = q * q := hq
          _ = q ^ 2 := by ring
      exact sch_factorial_not_square n hn (Rat.isSquare_natCast_iff.mp this)
    · rw [ho.neg_one_pow, neg_one_mul] at hsq
      obtain ⟨q, hq⟩ := hsq
      nlinarith [mul_self_nonneg q]
  · intro h4
    have he : Even (∑ k ∈ range n, k) := by
      rw [Nat.even_iff]; split_ifs at hS <;> omega
    rw [he.neg_one_pow, one_mul]
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact ⟨(n.factorial : ℚ) ^ m, by rw [hm, pow_mul, sq]; ring_nf⟩

open Polynomial Finset in
/-- M6c: an automorphism permuting the roots multiplies the Vandermonde determinant by the sign. -/
lemma sch_sigma_delta {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ} (v : Fin n → L)
    (σ : L ≃ₐ[F] L) (π : Equiv.Perm (Fin n)) (hπ : ∀ i, σ (v i) = v (π i)) :
    σ (Matrix.vandermonde v).det = (Equiv.Perm.sign π : ℤ) * (Matrix.vandermonde v).det := by
  have h1 : σ (Matrix.vandermonde v).det = (Matrix.vandermonde (v ∘ π)).det := by
    rw [show σ (Matrix.vandermonde v).det = (σ : L →+* L) (Matrix.vandermonde v).det from rfl,
      RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.vandermonde_apply, hπ]
  rw [h1, ← Matrix.det_permute]
  congr 1



end SchurTruncatedExponential
