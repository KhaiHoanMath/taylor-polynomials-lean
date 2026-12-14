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
import TaylorGalois.SchurExponential.Jordan

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Real in
/-- M5b: `x (2x)^{√(2x) + 3} 4^{2x/3} ≤ 4^x` for `x ≥ 2048`. -/
theorem sch_real_main_inequality {x : ℝ} (x_large : (2048 : ℝ) ≤ x) :
    x * (2 * x) ^ (√(2 * x) + 3) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x => log x + (√(2 * x) + 3) * log (2 * x) - log 4 / 3 * x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) ^ (√(2 * x) + 3) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos h (rpow_pos_of_pos (mul_pos two_pos h) _)) (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) ^ (√(2 * x) + 3) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x) + 3)
    rw [log_div (mul_pos h5 h7).ne' (rpow_pos_of_pos four_pos _).ne', log_mul h5.ne' h7.ne',
      log_rpow h6, log_rpow zero_lt_four, ← mul_div_right_comm, ← mul_div, mul_comm x]
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    have hlog2 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => log (2 * x)) := by
      refine ((concaveOn_const (log 2) (convex_Ioi (0.5 : ℝ))).add
        (strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num))
          (convex_Ioi 0.5))).congr ?_
      intro x hx
      have hx0 : x ≠ 0 := by
        have : (0.5 : ℝ) < x := hx
        exact ne_of_gt (lt_trans (by norm_num) this)
      show log 2 + log x = log (2 * x)
      rw [log_mul two_ne_zero hx0]
    have hsq : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => √(2 * x) * log (2 * x)) := by
      convert! ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
        ((2 : ℝ) • LinearMap.id))) using 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ (two_pos)]
      norm_num1
      rfl
    have hsum : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ))
        (fun x : ℝ => log x + (√(2 * x) + 3) * log (2 * x)) := by
      have : (fun x : ℝ => log x + (√(2 * x) + 3) * log (2 * x)) =
          fun x => log x + (√(2 * x) * log (2 * x) + 3 * log (2 * x)) := by
        ext x; ring
      rw [this]
      exact (strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num))
        (convex_Ioi 0.5)).add (hsq.add (hlog2.smul (by norm_num : (0 : ℝ) ≤ 3)))
    apply hsum.sub
    apply ConvexOn.smul
    · refine div_nonneg (log_nonneg (by norm_num1)) (by norm_num1)
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 2048, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), this, one_le_div (by positivity)]
    rw [show (6 : ℝ) + 3 = ((9 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show (18 : ℝ) / 3 = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  · have : √(2 * 2048 : ℝ) = 64 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
      div_le_one (by positivity)]
    rw [show (64 : ℝ) + 3 = ((67 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [show (2 * 2048 : ℝ) = 2 ^ (12 : ℕ) by norm_num, show (2048 : ℝ) = 2 ^ (11 : ℕ) by norm_num,
      ← pow_mul, ← pow_add, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num),
      ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Nat in
theorem sch_main_inequality {n : ℕ} (n_large : 2048 ≤ n) :
    n * ((2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 3) ≤ 4 ^ n := by
  have key := sch_real_main_inequality (x := n) (by exact_mod_cast n_large)
  have h2n : (1 : ℝ) ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have h1 : (2 * (n : ℝ)) ^ (sqrt (2 * n)) * (2 * n) ^ 3 ≤ (2 * n) ^ (Real.sqrt (2 * n) + 3) := by
    rw [← pow_add, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le h2n
    push_cast
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
    push_cast at this
    linarith
  have h2 : (4 : ℝ) ^ (2 * n / 3) ≤ (4 : ℝ) ^ (2 * (n : ℝ) / 3) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact cast_div_le.trans (by norm_cast)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hR : (n : ℝ) * ((2 * (n : ℝ)) ^ sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) *
      (2 * (n : ℝ)) ^ 3) ≤ (4 : ℝ) ^ (n : ℝ) := by
    calc (n : ℝ) * ((2 * (n : ℝ)) ^ sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) * (2 * (n : ℝ)) ^ 3)
        = (n : ℝ) * ((2 * (n : ℝ)) ^ sqrt (2 * n) * (2 * (n : ℝ)) ^ 3) *
            (4 : ℝ) ^ (2 * n / 3) := by ring
      _ ≤ (n : ℝ) * (2 * (n : ℝ)) ^ (Real.sqrt (2 * n) + 3) * (4 : ℝ) ^ (2 * (n : ℝ) / 3) := by
          gcongr
      _ ≤ (4 : ℝ) ^ (n : ℝ) := key
  rw [Real.rpow_natCast] at hR
  exact_mod_cast hR

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Nat in
/-- M5a: if the primes of `(m, 2m]` lie in a set `T` of at most three numbers `≤ 2m`, then
`C(2m, m) ≤ (2m)^{√(2m)} 4^{2m/3} (2m)^3` (adapted from Mathlib's
`centralBinom_le_of_no_bertrand_prime`). -/
theorem sch_centralBinom_le (m : ℕ) (m_large : 2 < m) (T : Finset ℕ) (hT : T.card ≤ 3)
    (hTle : ∀ x ∈ T, x ≤ 2 * m) (hprime : ∀ p : ℕ, p.Prime → m < p → p ≤ 2 * m → p ∈ T) :
    centralBinom m ≤ (2 * m) ^ sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ 3 := by
  classical
  have m_pos : 0 < m := (Nat.zero_le _).trans_lt m_large
  have m2_pos : 1 ≤ 2 * m := mul_pos (zero_lt_two' ℕ) m_pos
  let f x := x ^ m.centralBinom.factorization x
  have hsplit : centralBinom m = (∏ x ∈ Finset.range (2 * m / 3 + 1), f x) *
      ∏ x ∈ Finset.Ico (2 * m / 3 + 1) (2 * m + 1), f x := by
    rw [Finset.prod_range_mul_prod_Ico _ (by omega)]
    exact (prod_pow_factorization_centralBinom m).symm
  rw [hsplit]
  apply mul_le_mul'
  · -- the small primes, exactly as in Mathlib's proof of Bertrand's postulate
    let S := {p ∈ Finset.range (2 * m / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * m / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime m.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * m))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * m)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos m_pos)
      have : (Finset.Icc 1 (sqrt (2 * m))).card = sqrt (2 * m) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ m2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset (fun p => ¬ p ≤ sqrt (2 * m)) S) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · -- the large primes: only those in `T` contribute, each at most `2m`
    have hbound : ∀ x ∈ Finset.Ico (2 * m / 3 + 1) (2 * m + 1),
        f x ≤ if x ∈ T then 2 * m else 1 := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      dsimp only [f]
      by_cases hxp : x.Prime
      · by_cases hxm : x ≤ m
        · rw [factorization_centralBinom_of_two_mul_self_lt_three_mul m_large hxm (by omega),
            _root_.pow_zero]
          split_ifs <;> omega
        · have hxT := hprime x hxp (by omega) (by omega)
          rw [if_pos hxT]
          have hle1 : m.centralBinom.factorization x ≤ 1 :=
            Nat.factorization_choose_le_one (by nlinarith)
          calc x ^ m.centralBinom.factorization x ≤ x ^ 1 :=
                pow_right_mono₀ hxp.one_lt.le hle1
            _ ≤ 2 * m := by rw [pow_one]; omega
      · rw [factorization_eq_zero_of_not_prime _ hxp, _root_.pow_zero]
        split_ifs <;> omega
    refine (Finset.prod_le_prod' hbound).trans ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    refine pow_right_mono₀ m2_pos ?_
    exact (Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)).trans hT

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Nat in
/-- M5: for every `n ≥ 8` there is a prime `p` with `n < 2p` and `p + 3 ≤ n`. -/
theorem sch_exists_prime_mid (n : ℕ) (hn : 8 ≤ n) : ∃ p, p.Prime ∧ n < 2 * p ∧ p + 3 ≤ n := by
  classical
  by_cases hbig : 4096 ≤ n
  · by_contra hno
    push Not at hno
    set m := n / 2 with hm
    have hm2 : 2048 ≤ m := by omega
    set T : Finset ℕ := ({n - 2, n - 1, n} : Finset ℕ).filter (· ≤ 2 * m)
    have hT : T.card ≤ 3 :=
      (Finset.card_filter_le _ _).trans (Finset.card_le_three)
    have hTle : ∀ x ∈ T, x ≤ 2 * m := fun x hx => (Finset.mem_filter.1 hx).2
    have hprime : ∀ p : ℕ, p.Prime → m < p → p ≤ 2 * m → p ∈ T := by
      intro p hp hmp hp2
      have h1 := hno p hp (by omega)
      refine Finset.mem_filter.2 ⟨?_, hp2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hc := sch_centralBinom_le m (by omega) T hT hTle hprime
    have h4 := Nat.four_pow_lt_mul_centralBinom m (by omega)
    have hmain := sch_main_inequality hm2
    have : m * m.centralBinom ≤ m * ((2 * m) ^ sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ 3) :=
      Nat.mul_le_mul_left _ hc
    omega
  · push Not at hbig
    by_cases h1 : n ≤ 9
    · exact ⟨5, by norm_num, by omega, by omega⟩
    by_cases h2 : n ≤ 13
    · exact ⟨7, by norm_num, by omega, by omega⟩
    by_cases h3 : n ≤ 21
    · exact ⟨11, by norm_num, by omega, by omega⟩
    by_cases h4 : n ≤ 37
    · exact ⟨19, by norm_num, by omega, by omega⟩
    by_cases h5 : n ≤ 61
    · exact ⟨31, by norm_num, by omega, by omega⟩
    by_cases h6 : n ≤ 117
    · exact ⟨59, by norm_num, by omega, by omega⟩
    by_cases h7 : n ≤ 225
    · exact ⟨113, by norm_num, by omega, by omega⟩
    by_cases h8 : n ≤ 445
    · exact ⟨223, by norm_num, by omega, by omega⟩
    by_cases h9 : n ≤ 885
    · exact ⟨443, by norm_num, by omega, by omega⟩
    by_cases h10 : n ≤ 1765
    · exact ⟨883, by norm_num, by omega, by omega⟩
    by_cases h11 : n ≤ 3517
    · exact ⟨1759, by norm_num, by omega, by omega⟩
    · exact ⟨3511, by norm_num, by omega, by omega⟩


end SchurTruncatedExponential
