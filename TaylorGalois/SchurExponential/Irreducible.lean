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
import TaylorGalois.SchurExponential.Padic

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
open Polynomial in
lemma sch_G_eq (n : ℕ) : schG ℚ n = X ^ n + ∑ j ∈ Finset.range n,
    C ((n.factorial / j.factorial : ℕ) : ℚ) * X ^ j := by
  unfold schG
  rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos n)]
  simp [add_comm]

open Polynomial Finset in
open Polynomial in
lemma sch_G_monic (n : ℕ) : (schG ℚ n).Monic ∧ (schG ℚ n).natDegree = n := by
  rw [sch_G_eq]
  have hlt : (∑ j ∈ Finset.range n, C ((n.factorial / j.factorial : ℕ) : ℚ) * X ^ j).degree <
      (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
    intro j hj
    rw [Finset.mem_range] at hj
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr hj)
  have hm := monic_X_pow_add hlt
  refine ⟨hm, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

open Polynomial Finset in
open Polynomial in
lemma sch_aeval_G {L : Type*} [Field L] [CharZero L] (n : ℕ) (β : L) :
    aeval β (schG ℚ n) = ∑ j ∈ Finset.range (n + 1), ((n.factorial / j.factorial : ℕ) : L) * β ^ j := by
  simp [schG, map_sum]

open Polynomial Finset in
open Polynomial in
/-- M3b (Coleman): `g_n = n! · f_n` is irreducible over `ℚ`. -/
lemma sch_G_irreducible (n : ℕ) (hn : 1 ≤ n) : Irreducible (schG ℚ n) := by
  classical
  obtain ⟨hmon, hdeg⟩ := sch_G_monic n
  have hne : schG ℚ n ≠ 0 := hmon.ne_zero
  have hnu : ¬ IsUnit (schG ℚ n) := by
    intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨h, hirr, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  set h₁ := h * C h.leadingCoeff⁻¹
  have hh0 : h ≠ 0 := hirr.ne_zero
  have h₁mon : h₁.Monic := monic_mul_leadingCoeff_inv hh0
  have h₁dvd : h₁ ∣ schG ℚ n := by
    refine dvd_trans ⟨C h.leadingCoeff, ?_⟩ hdvd
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hh0), C_1, mul_one]
  have hunit : IsUnit (C h.leadingCoeff⁻¹) :=
    isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hh0)))
  have h₁irr : Irreducible h₁ := (associated_mul_unit_right h _ hunit).irreducible hirr
  set d := h₁.natDegree
  have hd0 : d ≠ 0 := (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible h₁irr)).ne'
  have hdle : d ≤ n := hdeg ▸ natDegree_le_of_dvd h₁dvd hne
  have hpart : ∀ p : ℕ, p.Prime → p ^ (n.factorization p) ∣ d := by
    intro p hp
    haveI := Fact.mk hp
    apply sch_deg_dvd_of_roots p (p ^ (n.factorization p)) d (h₁.map (algebraMap ℚ ℚ_[p]))
      (natDegree_map _) (h₁mon.map _)
    intro β hβ
    have hβh : aeval β h₁ = 0 := by rwa [aeval_map_algebraMap] at hβ
    have hβg : aeval β (schG ℚ n) = 0 := by
      obtain ⟨r, hr⟩ := h₁dvd; rw [hr, map_mul, hβh, zero_mul]
    rw [sch_aeval_G] at hβg
    obtain ⟨k, hdig, hnorm⟩ := sch_root_norm p n β hβg
    have hk : n.factorization p ≤ k := by
      by_contra hlt
      push Not at hlt
      have hdvdn : p ^ (k + 1) ∣ n := (pow_dvd_pow p hlt).trans (Nat.ordProj_dvd n p)
      apply hdig
      obtain ⟨c, hc⟩ := hdvdn
      rw [hc, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos k), Nat.mul_mod_right]
    exact (pow_dvd_pow p hk).trans (sch_level_dvd p β k hnorm)
  have hnd : n ∣ d := (Nat.factorization_prime_le_iff_dvd (by omega) hd0).mp
    (fun p hp => (hp.pow_dvd_iff_le_factorization hd0).mp (hpart p hp))
  have hdn : d = n := le_antisymm hdle (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hnd)
  have hgh : schG ℚ n = h₁ := eq_of_monic_of_dvd_of_natDegree_le h₁mon hmon h₁dvd (by omega)
  rw [hgh]; exact h₁irr


end SchurTruncatedExponential
