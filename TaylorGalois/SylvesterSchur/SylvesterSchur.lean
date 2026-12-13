/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import TaylorGalois.SylvesterSchur.PrimeCountingBridge
import TaylorGalois.SylvesterSchur.CaseOneThree
import TaylorGalois.SylvesterSchur.CaseTwoEntropy
import TaylorGalois.SylvesterSchur.FiniteCheck

/-!
# Sylvester-Schur Theorem

This file contains the final assembly of the formal proof of the
Sylvester-Schur theorem.

The proof is organized as follows.

* The analytic/combinatorial estimates for the large-`n` argument are proved
  in the imported case files.
* The remaining finite range `n ≤ 2304` is discharged by the certified checker
  from `SylvesterSchur.FiniteCheck`.
* The main theorem is then obtained by contradiction: assuming there is no
  prime `p > k` dividing `n.choose k`, the large-`n` and small-`n` branches
  both lead to contradictions.

This file also exports the final statements both in the `SylvesterSchur`
namespace and in the `Nat` namespace.
-/

open scoped BigOperators

namespace SylvesterSchur

open Nat

/--
In the regime `√n < k`, if one also has `n ^ 2 < k ^ 3`, then the
no-large-prime hypothesis already forces `n` into the finite range `n ≤ 2304`.

This lemma is the point where the three previously established case splits are
recombined into a single numerical bound.
-/
lemma no_large_prime_implies_n_le_2304
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) (hkgt : Nat.sqrt n < k)
    (hnk : n ^ 2 < k ^ 3)
    (hno : NoLargePrimeDividesChoose n k) :
    n ≤ 2304 := by
  have hk_le : k ≤ n := by omega
  have hn : 0 < n := by omega
  have hchoose : n.choose k ≤ upperBound n k :=
    choose_le_upper_bound_of_no_large_prime_large_k (n := n) (k := k) hn hk_le hkgt hnk hno
  -- Split according to the coarse large-`k` bands handled in the imported case files.
  by_cases h4 : 4 * k ≤ n
  · -- Case 1: `4k ≤ n`, which gives the strongest numerical bound.
    have hn729 : n ≤ 729 := case_one_bound_n (n := n) (k := k) hk h4 hnk hchoose
    exact le_trans hn729 (by decide : 729 ≤ 2304)
  · have h4' : n < 4 * k := lt_of_not_ge h4
    by_cases hC : 2 * n ≤ 5 * k
    · -- Case 3: `n < 4k` and `2n ≤ 5k`.
      have hn1296 : n ≤ 1296 := case_three_n_le_1296 (n := n) (k := k) hk h2k hC hno
      exact le_trans hn1296 (by decide : 1296 ≤ 2304)
    · -- Case 2: the remaining middle band `5k < 2n < 8k`.
      have hB : 5 * k < 2 * n := lt_of_not_ge hC
      have hband : 5 * k < 2 * n ∧ 2 * n < 8 * k := by
        constructor
        · exact hB
        · omega
      exact case_two_bound_n (n := n) (k := k) hk hband hchoose

/-! ## Finite remainder (`n ≤ 2304`)

This is the formal counterpart of the paper's "checked by tables" step.
The finite certificate is provided by `SylvesterSchur.FiniteCheck`.
-/

/--
Finite verification branch.

Once `n ≤ 2304`, the theorem is discharged by the certified checker developed
in `SylvesterSchur.FiniteCheck`.
-/
lemma exists_prime_gt_and_dvd_choose_of_two_mul_le_small_n
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) (hn : n ≤ 2304) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  exact FiniteCheck2304.exists_prime_gt_and_dvd_choose_small
    (n := n) (k := k) hn hk h2k

/-! ## Main contradiction for large `n` -/

/--
A numerical inequality used in the small-`k` branch of the contradiction:
for `1 ≤ k ≤ 37`, the inequality is verified by finite computation.
-/
private lemma small_k_numerical_bound
    {k : ℕ} (hk1 : 1 ≤ k) (hk37 : k ≤ 37) :
    k ^ k < 2305 ^ (k - Nat.primeCounting k) := by
  -- Precompute the Boolean check on the finite range `0, …, 37`.
  have hcheck :
      (List.range 38).all
        (fun t =>
          decide (1 ≤ t → t ^ t < 2305 ^ (t - Nat.primeCounting t))) = true := by
    decide
  have hk_mem : k ∈ List.range 38 := by
    simpa [List.mem_range] using Nat.lt_succ_of_le hk37
  have hk_dec :
      decide (1 ≤ k → k ^ k < 2305 ^ (k - Nat.primeCounting k)) = true :=
    (List.all_eq_true.mp hcheck) k hk_mem
  exact (of_decide_eq_true hk_dec) hk1

/--
Contradiction in the branch `k ≤ √n`.

The proof splits again according to whether `k` is already large enough to
invoke the cubic bound `n ^ 2 < k ^ 3`, or instead belongs to the explicitly
checked range `k ≤ 37`.
-/
private lemma contradiction_of_k_le_sqrt
    {n k : ℕ} (hk : 0 < k) (hn_large : 2304 < n)
    (hks : k ≤ Nat.sqrt n)
    (hno : NoLargePrimeDividesChoose n k) :
    False := by
  have hk_le_n : k ≤ n := le_trans hks (Nat.sqrt_le_self n)
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk
  have hcancel : n ^ (k - Nat.primeCounting k) ≤ k ^ k :=
    pow_sub_primeCounting_le_pow (n := n) (k := k) hk hk_le_n hno
  by_cases hk37 : 37 < k
  · -- For `k > 37`, the no-large-prime hypothesis forces `n ^ 2 < k ^ 3`.
    have hnk : n ^ 2 < k ^ 3 :=
      no_large_prime_implies_n_sq_lt_k_cube (n := n) (k := k) hk37 hk_le_n hno
    have hk2_le_n : k ^ 2 ≤ n := by
      simpa [pow_two] using (Nat.le_sqrt.mp hks)
    have hk4_le_n2 : k ^ 4 ≤ n ^ 2 := by
      calc
        k ^ 4 = k ^ (2 * 2) := by norm_num
        _ = (k ^ 2) ^ 2 := by rw [pow_mul]
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hk2_le_n 2
    have hk4_lt_k3 : k ^ 4 < k ^ 3 := lt_of_le_of_lt hk4_le_n2 hnk
    have hk_gt1 : 1 < k := by omega
    have hk3_lt_k4 : k ^ 3 < k ^ 4 := Nat.pow_lt_pow_right hk_gt1 (by decide)
    exact (Nat.lt_asymm hk4_lt_k3 hk3_lt_k4)
  · -- For `k ≤ 37`, finish by a finite numerical estimate.
    have hk_le37 : k ≤ 37 := by omega
    have h2305_le_n : 2305 ≤ n := by omega
    have h2305pow : 2305 ^ (k - Nat.primeCounting k) ≤ n ^ (k - Nat.primeCounting k) :=
      Nat.pow_le_pow_left h2305_le_n (k - Nat.primeCounting k)
    have hnum : k ^ k < 2305 ^ (k - Nat.primeCounting k) :=
      small_k_numerical_bound hk1 hk_le37
    have hlt : k ^ k < n ^ (k - Nat.primeCounting k) := lt_of_lt_of_le hnum h2305pow
    exact (not_lt_of_ge hcancel) hlt

/--
Contradiction in the complementary branch `√n < k`.

If `n ^ 2 < k ^ 3`, we fall into the finite remainder `n ≤ 2304`; otherwise,
the already established cubic bound shows that this alternative is impossible.
-/
private lemma contradiction_of_sqrt_lt_k
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) (hn_large : 2304 < n)
    (hkgt : Nat.sqrt n < k)
    (hno : NoLargePrimeDividesChoose n k) :
    False := by
  by_cases hnk : n ^ 2 < k ^ 3
  · -- In this subcase, the previous lemma pushes `n` back into the finite range.
    have hn_le : n ≤ 2304 :=
      no_large_prime_implies_n_le_2304 (n := n) (k := k) hk h2k hkgt hnk hno
    exact (not_lt_of_ge hn_le) hn_large
  · -- Otherwise, derive the same inequality `n ^ 2 < k ^ 3` from the generic bound.
    have hk_le_n : k ≤ n := by omega
    have hsqrt_ge48 : 48 ≤ Nat.sqrt n := by
      have h2304 : 2304 ≤ n := Nat.le_of_lt hn_large
      have hsq : 48 * 48 ≤ n := by simpa using h2304
      exact (Nat.le_sqrt).2 hsq
    have hk37 : 37 < k := by omega
    exact hnk (no_large_prime_implies_n_sq_lt_k_cube (n := n) (k := k) hk37 hk_le_n hno)

/--
Contradiction for the large-`n` regime `2304 < n`.

The parameter `k` is split at `√n`, and both branches are handled by the two
previous contradiction lemmas.
-/
private lemma large_n_case_contradiction
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) (hn_large : 2304 < n)
    (hno : NoLargePrimeDividesChoose n k) :
    False := by
  by_cases hkgt : Nat.sqrt n < k
  · exact contradiction_of_sqrt_lt_k (n := n) (k := k) hk h2k hn_large hkgt hno
  · have hks : k ≤ Nat.sqrt n := Nat.le_of_not_gt hkgt
    exact contradiction_of_k_le_sqrt (n := n) (k := k) hk hn_large hks hno

/--
Sylvester-Schur theorem for binomial coefficients:

for `0 < k` and `2 * k ≤ n`, there exists a prime `p > k` such that
`p ∣ n.choose k`.
-/
theorem exists_prime_gt_and_dvd_choose_of_two_mul_le
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k := by
  classical
  by_contra hneg
  have hno : NoLargePrimeDividesChoose n k := no_large_prime_from_neg_exists hneg
  by_cases hn_small : n ≤ 2304
  · -- Small `n`: invoke the certified finite checker.
    exact hneg (exists_prime_gt_and_dvd_choose_of_two_mul_le_small_n hk h2k hn_small)
  · -- Large `n`: the no-large-prime hypothesis is impossible.
    have hn_large : 2304 < n := lt_of_not_ge hn_small
    exact large_n_case_contradiction (n := n) (k := k) hk h2k hn_large hno

/--
Sylvester-Schur theorem in ascending-factorial form.

This is deduced from the binomial-coefficient version by applying the theorem
to `n + k - 1` and then transferring divisibility from `choose` to
`ascFactorial`.
-/
theorem exists_prime_gt_and_dvd_ascFactorial
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.ascFactorial k := by
  have h2k : 2 * k ≤ n + k - 1 := two_mul_le_add_sub_one_of_lt hkn
  obtain ⟨p, hp, hpk, hpdvd⟩ :=
    exists_prime_gt_and_dvd_choose_of_two_mul_le (n := n + k - 1) (k := k) hk h2k
  refine ⟨p, hp, hpk, ?_⟩
  exact prime_dvd_ascFactorial_of_prime_dvd_choose (n := n) (k := k) hp hpdvd

end SylvesterSchur

namespace Nat

/--
`Nat`-namespace export of the Sylvester-Schur theorem for binomial coefficients.
-/
theorem exists_prime_gt_and_dvd_choose_of_two_mul_le
    {n k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.choose k :=
  SylvesterSchur.exists_prime_gt_and_dvd_choose_of_two_mul_le hk h2k

/--
`Nat`-namespace export of the Sylvester-Schur theorem for ascending factorials.
-/
theorem exists_prime_gt_and_dvd_ascFactorial
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.ascFactorial k :=
  SylvesterSchur.exists_prime_gt_and_dvd_ascFactorial hk hkn

end Nat
