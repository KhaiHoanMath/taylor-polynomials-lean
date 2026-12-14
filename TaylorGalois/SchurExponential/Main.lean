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
import TaylorGalois.SchurExponential.Frobenius

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
open MulAction Equiv Pointwise in
lemma sch_c7_no_root : ∀ t ∈ Finset.range 191,
    ¬ (191 : ℤ) ∣ ((t : ℤ) ^ 3 + 183 * (t : ℤ) ^ 2 + 43 * (t : ℤ) + 44) := by
  decide +kernel

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- M7: the image of the Galois group contains `Aₙ` for `2 ≤ n ≤ 7`. -/
lemma sch_alt_le_small (n : ℕ) (hn : 2 ≤ n) (hn7 : n ≤ 7) (f : ℚ[X])
    (hf : schG ℚ n = C (n.factorial : ℚ) * f)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits]
    (e : Fin n ≃ f.rootSet f.SplittingField) :
    alternatingGroup (Fin n) ≤ (schRho f n e).range := by
  classical
  by_cases h2 : n = 2
  · subst h2
    intro σ hσ
    have : ∀ τ : Equiv.Perm (Fin 2), Equiv.Perm.sign τ = 1 → τ = 1 := by decide
    rw [this σ (Equiv.Perm.mem_alternatingGroup.mp hσ)]
    exact one_mem _
  by_cases h5 : n ≤ 5
  · -- a 3-cycle from the prime 3
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨⟨σ, hσH, hcyc, hsupp⟩, hprim⟩ :=
      sch_cycle_and_primitive n 3 (by omega) (by omega) (by omega) f hf e
    exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim
      (card_support_eq_three_iff.mp hsupp) hσH
  by_cases h6 : n = 6
  · subst h6
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
    obtain ⟨-, hprim⟩ := sch_cycle_and_primitive 6 5 (by omega) (by omega) (by omega) f hf e
    obtain ⟨σ, hσH, h3⟩ := sch_three_cycle_mem 6 41 (by omega) (by omega) f hf e
      (X ^ 3 + 5 * X ^ 2 + 6 * X + 34)
      (2 * X ^ 5 - 42 * X ^ 4 + 208 * X ^ 3 + 2043 * X ^ 2 + 972 * X + 15534)
      ({21, 27, 33} : Finset ℤ)
      (by
        simp only [schG, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
        norm_num
        ring)
      (by decide)
      (by decide)
      (by
        intro t ht
        simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
        revert t
        decide)
    exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3 hσH
  · have h7 : n = 7 := by omega
    subst h7
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    haveI : Fact (Nat.Prime 191) := ⟨by norm_num⟩
    obtain ⟨-, hprim⟩ := sch_cycle_and_primitive 7 7 (by omega) (by omega) (by omega) f hf e
    obtain ⟨σ, hσH, h3⟩ := sch_three_cycle_mem 7 191 (by omega) (by omega) f hf e
      (X ^ 3 + 183 * X ^ 2 + 43 * X + 44)
      (X ^ 6 + 140 * X ^ 5 - 32195 * X ^ 4 + 1139588 * X ^ 3 - 5493028 * X ^ 2 - 1069920 * X
        - 1385136)
      ({6, 39, 146, 176} : Finset ℤ)
      (by
        simp only [schG, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton]
        norm_num
        ring)
      (by decide)
      (by decide)
      (by
        intro t ht
        simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
        exact sch_c7_no_root t ht)
    exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3 hσH

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- Schur's theorem for the truncated exponential polynomials (all `n ≥ 2`). -/
theorem sch_schur (n : ℕ) (hn : 2 ≤ n) :
    if n % 4 = 0 then
      Nonempty ((SchurTruncatedExponential.truncatedExp n).Gal ≃* alternatingGroup (Fin n))
    else Nonempty ((SchurTruncatedExponential.truncatedExp n).Gal ≃* Equiv.Perm (Fin n)) := by
  classical
  by_cases h8 : 8 ≤ n
  · exact sch_schur_large n h8
  set f := SchurTruncatedExponential.truncatedExp n
  have hf := sch_G_eq_truncatedExp n
  have hirr := sch_irreducible_of n (by omega) f hf
  have hsep : f.Separable := hirr.separable
  haveI : Fact (f.map (algebraMap ℚ f.SplittingField)).Splits := ⟨SplittingField.splits f⟩
  have hdeg : f.natDegree = n := by
    have h := (sch_G_monic n).2
    rw [hf, natDegree_C_mul (by exact_mod_cast Nat.factorial_ne_zero n)] at h
    exact h
  have hcard : Fintype.card (f.rootSet f.SplittingField) = n :=
    (card_rootSet_eq_natDegree hsep (SplittingField.splits f)).trans hdeg
  let e : Fin n ≃ f.rootSet f.SplittingField := (Fintype.equivFinOfCardEq hcard).symm
  exact sch_galois_iso n hn f hf hsep e (sch_alt_le_small n hn (by omega) f hf e)

/--
**Schur's theorem:**
Let `f_n(x) = ∑_{j=0}^n x^j/j!` be the `n`-th truncated
exponential polynomial over `ℚ`. Then for `n ≥ 2`:

- If `n ≡ 0 (mod 4)`, the Galois group of `f_n` is isomorphic to the alternating group `A_n`
- If `n ≢ 0 (mod 4)`, the Galois group of `f_n` is isomorphic to the symmetric group `S_n`
-/
theorem schur_truncatedExp_galoisGroup_equiv (n : ℕ) (hn : n ≥ 2) :
  letI f := truncatedExp n
  if n % 4 = 0 then
    -- Galois group is alternating group A_n
    Nonempty (f.Gal ≃* alternatingGroup (Fin n))
  else
    -- Galois group is symmetric group S_n
    Nonempty (f.Gal ≃* Equiv.Perm (Fin n)) := by
  exact sch_schur n hn


end SchurTruncatedExponential
