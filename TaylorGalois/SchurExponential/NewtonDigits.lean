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
import TaylorGalois.SchurExponential.Discriminant
import Mathlib.Analysis.Normed.Group.Ultra

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
/-- M1a: in an ultrametric normed field, if a finite sum vanishes and some term is nonzero, the
maximal norm is attained at two different indices. -/
lemma sch_ultra_two_max {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (x : ι → K) (hsum : ∑ j ∈ s, x j = 0)
    (hne : ∃ j ∈ s, x j ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ (∀ m ∈ s, ‖x m‖ ≤ ‖x i‖) ∧ ‖x j‖ = ‖x i‖ := by
  obtain ⟨j0, hj0, hx0⟩ := hne
  obtain ⟨i, hi, himax⟩ := s.exists_max_image (fun j => ‖x j‖) ⟨j0, hj0⟩
  have hipos : 0 < ‖x i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx0) (himax j0 hj0)
  by_contra hcon
  push Not at hcon
  have hlt : ∀ m ∈ s.erase i, ‖x m‖ < ‖x i‖ := by
    intro m hm
    obtain ⟨hmi, hms⟩ := Finset.mem_erase.mp hm
    exact lt_of_le_of_ne (himax m hms) (hcon i hi m hms (Ne.symm hmi) himax)
  have hrest : ‖∑ m ∈ s.erase i, x m‖ < ‖x i‖ := by
    rcases (s.erase i).eq_empty_or_nonempty with he | he
    · rw [he, Finset.sum_empty, norm_zero]; exact hipos
    · haveI : Nonempty ι := ⟨i⟩
      obtain ⟨m, hm, hmle⟩ := IsUltrametricDist.exists_norm_finsetSum_le (s.erase i) x
      exact lt_of_le_of_lt hmle (hlt m (hm he))
  have hsplit : ∑ j ∈ s, x j = x i + ∑ m ∈ s.erase i, x m := (Finset.add_sum_erase s x hi).symm
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hrest)
  rw [← hsplit, hsum, norm_zero, max_eq_left hrest.le] at this
  linarith

open Polynomial Finset in
/-- Base-`p` digit sum. -/
abbrev schS (p j : ℕ) : ℕ := (p.digits j).sum

open Polynomial Finset in
lemma sch_S_step {p : ℕ} (hp : 1 < p) (y : ℕ) : schS p y = y % p + schS p (y / p) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [schS]
  · unfold schS; rw [Nat.digits_def' hp hy, List.sum_cons]

open Polynomial Finset in
lemma sch_S_split {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ H L, L < p ^ r → schS p (H * p ^ r + L) = schS p H + schS p L := by
  induction r with
  | zero => intro H L hL; simp at hL; subst hL; simp [schS]
  | succ r ih =>
    intro H L hL
    rw [sch_S_step hp (H * p ^ (r + 1) + L), sch_S_step hp L]
    have hp0 : 0 < p := by omega
    have h1 : (H * p ^ (r + 1) + L) % p = L % p := by
      rw [pow_succ, ← mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    have h2 : (H * p ^ (r + 1) + L) / p = H * p ^ r + L / p := by
      rw [pow_succ, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hp0, Nat.add_comm]
    have h3 : L / p < p ^ r := by
      rw [Nat.div_lt_iff_lt_mul hp0]; rwa [← pow_succ]
    rw [h1, h2, ih H (L / p) h3]
    ring

open Polynomial Finset in
lemma sch_S_lt {p : ℕ} (hp : 1 < p) {D : ℕ} (hD : D < p) : schS p D = D := by
  rw [sch_S_step hp, Nat.mod_eq_of_lt hD, Nat.div_eq_of_lt hD]; simp [schS]

open Polynomial Finset in
lemma sch_S_pos {p : ℕ} (hp : 1 < p) {y : ℕ} (hy : 0 < y) : 1 ≤ schS p y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rw [sch_S_step hp]
    rcases Nat.eq_zero_or_pos (y % p) with h | h
    · have hy' : 0 < y / p := by
        rcases Nat.eq_zero_or_pos (y / p) with h' | h'
        · have := Nat.div_add_mod y p; rw [h', h] at this; omega
        · exact h'
      have := ih (y / p) (Nat.div_lt_self hy hp) hy'
      omega
    · omega

open Polynomial Finset in
/-- `s(x+1) ≤ s(x) + 1`, via Legendre's formula. -/
lemma sch_S_succ_le (p : ℕ) [hp : Fact p.Prime] (x : ℕ) : schS p (x + 1) ≤ schS p x + 1 := by
  have h1 := sub_one_mul_padicValNat_factorial (p := p) x
  have h2 := sub_one_mul_padicValNat_factorial (p := p) (x + 1)
  have hmono : padicValNat p x.factorial ≤ padicValNat p (x + 1).factorial := by
    apply padicValNat_dvd_iff_le (Nat.factorial_ne_zero _) |>.mp
    exact (pow_padicValNat_dvd).trans (Nat.factorial_dvd_factorial (by omega))
  have hs1 := Nat.digit_sum_le p x
  have hs2 := Nat.digit_sum_le p (x + 1)
  have : (p - 1) * padicValNat p x.factorial ≤ (p - 1) * padicValNat p (x + 1).factorial :=
    Nat.mul_le_mul_left _ hmono
  unfold schS
  omega

open Polynomial Finset in
lemma sch_S_le_add (p : ℕ) [Fact p.Prime] (H d : ℕ) : schS p (H + d) ≤ schS p H + d := by
  induction d with
  | zero => simp
  | succ d ih => have := sch_S_succ_le p (H + d); rw [← add_assoc]; omega

open Polynomial Finset in
/-- `F_t(j) = s(j) - t j`. -/
noncomputable abbrev schF (p : ℕ) (t : ℝ) (j : ℕ) : ℝ := (schS p j : ℝ) - t * j

open Polynomial Finset in
/-- Comparison with `N p^{k+1}` (`N = ⌊n / p^{k+1}⌋`) when `p^{-(k+1)} < t ≤ p^{-k}`. -/
lemma sch_F_compare (p : ℕ) [hp : Fact p.Prime] (t : ℝ) (k n j : ℕ)
    (hlo : ((p : ℝ) ^ (k + 1))⁻¹ < t) (hhi : t ≤ ((p : ℝ) ^ k)⁻¹) (hj : j ≤ n) :
    schF p t (n / p ^ (k + 1) * p ^ (k + 1)) ≤ schF p t j ∧
      (schF p t j = schF p t (n / p ^ (k + 1) * p ^ (k + 1)) →
        j / p ^ (k + 1) = n / p ^ (k + 1) ∧ j % p ^ k = 0 ∧
          ((j / p ^ k) % p = 0 ∨ t = ((p : ℝ) ^ k)⁻¹)) := by
  have hp1 := hp.out.one_lt
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hpR k
  set N := n / p ^ (k + 1)
  set H := j / p ^ (k + 1)
  set D := (j % p ^ (k + 1)) / p ^ k
  set L := (j % p ^ (k + 1)) % p ^ k
  have hpk1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
  have hjdec : j = H * p ^ (k + 1) + (D * p ^ k + L) := by
    have e1 := Nat.div_add_mod j (p ^ (k + 1))
    have e2 := Nat.div_add_mod (j % p ^ (k + 1)) (p ^ k)
    simp only [H, D, L]; nlinarith [e1, e2]
  have hLlt : L < p ^ k := Nat.mod_lt _ (by positivity)
  have hDlt : D < p := by
    simp only [D]; rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have hDL : D * p ^ k + L < p ^ (k + 1) := by
    rw [hpk1]; nlinarith
  have hsj : schS p j = schS p H + D + schS p L := by
    rw [hjdec, sch_S_split hp1 (k + 1) H _ hDL, sch_S_split hp1 k D L hLlt, sch_S_lt hp1 hDlt]
    ring
  have hsN : schS p (N * p ^ (k + 1)) = schS p N := by
    have := sch_S_split hp1 (k + 1) N 0 (by positivity); simpa [schS] using this
  have hHN : H ≤ N := Nat.div_le_div_right hj
  have hsub : schS p N ≤ schS p H + (N - H) := by
    have := sch_S_le_add p H (N - H); rwa [Nat.add_sub_cancel' hHN] at this
  -- real-valued pieces
  set c : ℝ := t * (p : ℝ) ^ (k + 1)
  have hc1 : 1 < c := by
    have := mul_lt_mul_of_pos_right hlo (pow_pos hpR (k + 1))
    rwa [inv_mul_cancel₀ (pow_pos hpR (k + 1)).ne'] at this
  have htpk : t * (p : ℝ) ^ k ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hhi hpk.le
    rwa [inv_mul_cancel₀ hpk.ne'] at this
  have hLterm : 0 ≤ (schS p L : ℝ) - t * L ∧ (L ≠ 0 → 0 < (schS p L : ℝ) - t * L) := by
    have ht0 : 0 < t := lt_trans (by positivity) hlo
    have hL1 : t * (L : ℝ) < 1 ∨ L = 0 := by
      rcases Nat.eq_zero_or_pos L with h | h
      · exact Or.inr h
      · left
        have hLR : (L : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hLlt
        calc t * (L : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ * L := by gcongr
          _ < ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ k := by gcongr
          _ = 1 := inv_mul_cancel₀ hpk.ne'
    constructor
    · rcases hL1 with h | h
      · rcases Nat.eq_zero_or_pos L with h0 | h0
        · simp [h0, schS]
        · have := sch_S_pos hp1 h0
          have : (1 : ℝ) ≤ schS p L := by exact_mod_cast this
          linarith
      · simp [h, schS]
    · intro hL0
      rcases hL1 with h | h
      · have := sch_S_pos hp1 (Nat.pos_of_ne_zero hL0)
        have : (1 : ℝ) ≤ schS p L := by exact_mod_cast this
        linarith
      · exact absurd h hL0
  have hDterm : 0 ≤ (D : ℝ) * (1 - t * (p : ℝ) ^ k) := by
    apply mul_nonneg (by positivity); linarith
  have hHterm : (schS p N : ℝ) - c * N ≤ (schS p H : ℝ) - c * H ∧
      (H < N → (schS p N : ℝ) - c * N < (schS p H : ℝ) - c * H) := by
    have hsubR : (schS p N : ℝ) ≤ schS p H + ((N : ℝ) - H) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hsub
      rw [Nat.cast_add, Nat.cast_sub hHN] at h
      exact h
    have hHNR : (H : ℝ) ≤ N := by exact_mod_cast hHN
    constructor
    · nlinarith
    · intro hlt
      have : (H : ℝ) < N := by exact_mod_cast hlt
      nlinarith
  have hFj : schF p t j = ((schS p H : ℝ) - c * H) + (D : ℝ) * (1 - t * (p : ℝ) ^ k) +
      ((schS p L : ℝ) - t * L) := by
    simp only [schF, hsj, c]
    rw [hjdec]; push_cast; ring
  have hF0 : schF p t (N * p ^ (k + 1)) = (schS p N : ℝ) - c * N := by
    simp only [schF, hsN, c]; push_cast; ring
  refine ⟨by rw [hFj, hF0]; linarith [hLterm.1, hHterm.1], fun heq => ?_⟩
  rw [hFj, hF0] at heq
  have hHeq : H = N := by
    by_contra hne
    have := hHterm.2 (lt_of_le_of_ne hHN hne)
    linarith [hLterm.1]
  have hL0 : L = 0 := by
    by_contra hne
    have := hLterm.2 hne
    linarith [hHterm.1]
  have hD0 : (D : ℝ) * (1 - t * (p : ℝ) ^ k) = 0 := by linarith [hLterm.1, hHterm.1]
  refine ⟨hHeq, ?_, ?_⟩
  · have : j % p ^ k = L := by
      rw [hjdec, Nat.add_mod, Nat.mul_mod, show p ^ (k + 1) % p ^ k = 0 by
        rw [pow_succ]; exact Nat.mul_mod_right _ _]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hLlt]
    rw [this, hL0]
  · rcases mul_eq_zero.mp hD0 with h | h
    · left
      have hD : D = 0 := by exact_mod_cast h
      have : (j / p ^ k) % p = D := by
        rw [hjdec, hpk1, hL0, add_zero]
        rw [show H * (p ^ k * p) + D * p ^ k = (H * p + D) * p ^ k by ring,
          Nat.mul_div_cancel _ (by positivity), Nat.add_mod, Nat.mul_mod_left, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt hDlt]
      rw [this, hD]
    · right
      have : t * (p : ℝ) ^ k = 1 := by linarith
      field_simp
      linarith

open Polynomial Finset in
/-- M2: if `F_t` has two different minimizers on `[0, n]`, then `t = p^{-k}` for some `k` such that
the `k`-th base-`p` digit of `n` is nonzero. -/
lemma sch_two_min (p : ℕ) [hp : Fact p.Prime] (t : ℝ) (n i j : ℕ) (hij : i ≠ j)
    (hi : i ≤ n) (hj : j ≤ n) (hmin_i : ∀ m ≤ n, schF p t i ≤ schF p t m)
    (hmin_j : ∀ m ≤ n, schF p t j ≤ schF p t m) :
    ∃ k : ℕ, t = ((p : ℝ) ^ k)⁻¹ ∧ (n / p ^ k) % p ≠ 0 := by
  have hp1 := hp.out.one_lt
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp1
  -- `F` takes the value `0` at `0` and is positive elsewhere when `t ≤ 0`
  rcases le_or_gt t 0 with ht0 | ht0
  · exfalso
    have hpos : ∀ m, 0 < m → 0 < schF p t m := by
      intro m hm
      have h1 : (1 : ℝ) ≤ schS p m := by exact_mod_cast sch_S_pos hp1 hm
      have : t * (m : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht0 (by positivity)
      simp only [schF]; linarith
    have hF0 : schF p t 0 = 0 := by simp [schF, schS]
    have hi0 : i = 0 := by
      by_contra h; have := hpos i (Nat.pos_of_ne_zero h); have := hmin_i 0 (Nat.zero_le _); linarith
    have hj0 : j = 0 := by
      by_contra h; have := hpos j (Nat.pos_of_ne_zero h); have := hmin_j 0 (Nat.zero_le _); linarith
    exact hij (hi0.trans hj0.symm)
  rcases lt_or_ge 1 t with ht1 | ht1
  · -- `F` is strictly decreasing towards `n`
    exfalso
    have hlt : ∀ m, m < n → schF p t n < schF p t m := by
      intro m hm
      have hs := sch_S_le_add p m (n - m)
      rw [Nat.add_sub_cancel' hm.le] at hs
      have hsR : (schS p n : ℝ) ≤ schS p m + ((n : ℝ) - m) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hs
        rw [Nat.cast_add, Nat.cast_sub hm.le] at h; exact h
      have hmn : (m : ℝ) < n := by exact_mod_cast hm
      simp only [schF]; nlinarith
    have hin : i = n := by
      by_contra h; have := hlt i (lt_of_le_of_ne hi h); have := hmin_i n le_rfl; linarith
    have hjn : j = n := by
      by_contra h; have := hlt j (lt_of_le_of_ne hj h); have := hmin_j n le_rfl; linarith
    exact hij (hin.trans hjn.symm)
  -- `0 < t ≤ 1`: locate `t` between consecutive powers of `p⁻¹`
  have hex : ∃ k : ℕ, ((p : ℝ) ^ (k + 1))⁻¹ < t := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ht0 (inv_lt_one_of_one_lt₀ hpR)
    exact ⟨k, by rw [← inv_pow]; exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hpR.le) (Nat.le_succ k)) hk⟩
  classical
  set k := Nat.find hex
  have hlo : ((p : ℝ) ^ (k + 1))⁻¹ < t := Nat.find_spec hex
  have hhi : t ≤ ((p : ℝ) ^ k)⁻¹ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]; simpa using ht1
    · have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this
      rwa [show k - 1 + 1 = k by omega] at this
  set N := n / p ^ (k + 1)
  obtain ⟨hci, hci'⟩ := sch_F_compare p t k n i hlo hhi hi
  obtain ⟨hcj, hcj'⟩ := sch_F_compare p t k n j hlo hhi hj
  have hN : N * p ^ (k + 1) ≤ n := Nat.div_mul_le_self _ _
  obtain ⟨hHi, hLi, hDi⟩ := hci' (le_antisymm (hmin_i _ hN) hci)
  obtain ⟨hHj, hLj, hDj⟩ := hcj' (le_antisymm (hmin_j _ hN) hcj)
  -- decompose `i`, `j` and `n` in base `p` around position `k`
  have hpk1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
  have hdec : ∀ m, m = (m / p ^ (k + 1)) * p ^ (k + 1) + ((m / p ^ k) % p) * p ^ k + m % p ^ k := by
    intro m
    have e1 := Nat.div_add_mod m (p ^ k)
    have e2 := Nat.div_add_mod (m / p ^ k) p
    have e3 : m / p ^ (k + 1) = m / p ^ k / p := by rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [e3, hpk1]
    calc m = p ^ k * (m / p ^ k) + m % p ^ k := e1.symm
      _ = p ^ k * (p * (m / p ^ k / p) + (m / p ^ k) % p) + m % p ^ k := by rw [e2]
      _ = _ := by ring
  have hdi := hdec i
  have hdj := hdec j
  have hdn := hdec n
  rw [hHi, hLi] at hdi
  rw [hHj, hLj] at hdj
  have hDi_le : (i / p ^ k) % p ≤ (n / p ^ k) % p := by
    have hpos : 0 < p ^ k := by positivity
    have hr := Nat.mod_lt n hpos
    by_contra h; push Not at h
    have h2 : ((n / p ^ k) % p + 1) * p ^ k ≤ ((i / p ^ k) % p) * p ^ k := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at h2
    have := hdi
    omega
  have hDj_le : (j / p ^ k) % p ≤ (n / p ^ k) % p := by
    have hpos : 0 < p ^ k := by positivity
    have hr := Nat.mod_lt n hpos
    by_contra h; push Not at h
    have h2 : ((n / p ^ k) % p + 1) * p ^ k ≤ ((j / p ^ k) % p) * p ^ k := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at h2
    have := hdj
    omega
  -- the digits at position `k` differ, so `t = p^{-k}` and the digit of `n` is nonzero
  have hdiff : (i / p ^ k) % p ≠ (j / p ^ k) % p := by
    intro h; apply hij; rw [hdi, hdj, h]
  refine ⟨k, ?_, ?_⟩
  · rcases hDi with h | h
    · rcases hDj with h' | h'
      · exact absurd (h.trans h'.symm) hdiff
      · exact h'
    · exact h
  · omega


end SchurTruncatedExponential
