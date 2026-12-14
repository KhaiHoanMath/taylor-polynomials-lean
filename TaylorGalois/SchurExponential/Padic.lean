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
import TaylorGalois.SchurExponential.NewtonDigits
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
lemma sch_norm_natCast (p : ℕ) [hp : Fact p.Prime] (c : ℕ) (hc : c ≠ 0) :
    ‖(c : PadicAlgCl p)‖ = (p : ℝ) ^ (-(padicValNat p c : ℝ)) := by
  have h1 : (c : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (c : ℚ_[p]) := by simp
  rw [h1, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hc),
    Padic.valuation_natCast, ← Real.rpow_intCast]
  simp

open Polynomial Finset in
/-- M1: the norm of a root of `g_n = ∑ (n!/j!) X^j` in `ℂ_p`-algebraic closure is
`p^{-(1 - p^{-k})/(p-1)}` for some `k` such that the `k`-th base-`p` digit of `n` is nonzero. -/
lemma sch_root_norm (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (α : PadicAlgCl p)
    (hα : ∑ j ∈ Finset.range (n + 1),
      ((n.factorial / j.factorial : ℕ) : PadicAlgCl p) * α ^ j = 0) :
    ∃ k : ℕ, (n / p ^ k) % p ≠ 0 ∧
      ‖α‖ = (p : ℝ) ^ (-((1 - ((p : ℝ) ^ k)⁻¹) / ((p : ℝ) - 1))) := by
  classical
  have hp1 := hp.out.one_lt
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp1
  have hpR0 : (0 : ℝ) < p := by linarith
  have hcoef : ∀ j ∈ Finset.range (n + 1), n.factorial / j.factorial ≠ 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact (Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _)).ne'
  -- `α ≠ 0`
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [Finset.sum_range_succ'] at hα
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero, pow_zero, mul_one, zero_add,
      Nat.factorial_zero, Nat.div_one, Nat.cast_eq_zero] at hα
    exact Nat.factorial_ne_zero n hα
  set ρ := ‖α‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hα0
  set μ := -Real.logb p ρ
  have hρμ : ‖α‖ = (p : ℝ) ^ (-μ) := by
    simp only [μ, neg_neg]; rw [Real.rpow_logb hpR0 hpR.ne' hρ]
  set v : ℕ → ℕ := fun j => padicValNat p (n.factorial / j.factorial)
  set E : ℕ → ℝ := fun j => (v j : ℝ) + j * μ
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ‖((n.factorial / j.factorial : ℕ) : PadicAlgCl p) * α ^ j‖ = (p : ℝ) ^ (-E j) := by
    intro j hj
    rw [norm_mul, norm_pow, sch_norm_natCast p _ (hcoef j hj), hρμ, ← Real.rpow_natCast,
      ← Real.rpow_mul hpR0.le, ← Real.rpow_add hpR0]
    congr 1; simp only [E]; ring
  obtain ⟨i, hi, j, hj, hij, hmax, heq⟩ := sch_ultra_two_max (Finset.range (n + 1))
    (fun j => ((n.factorial / j.factorial : ℕ) : PadicAlgCl p) * α ^ j) hα
    ⟨0, by simp, by simp [Nat.factorial_ne_zero]⟩
  have hEmin : ∀ m ∈ Finset.range (n + 1), E i ≤ E m := by
    intro m hm
    have := hmax m hm
    rw [hterm m hm, hterm i hi, Real.rpow_le_rpow_left_iff hpR] at this
    linarith
  have hEeq : E j = E i := by
    rw [hterm j hj, hterm i hi] at heq
    have h := congrArg (Real.logb p) heq
    rw [Real.logb_rpow hpR0 hpR.ne', Real.logb_rpow hpR0 hpR.ne'] at h
    linarith
  -- translate to `F_t` with `t = 1 - (p - 1) μ`
  set t : ℝ := 1 - ((p : ℝ) - 1) * μ
  set C : ℝ := ((p : ℝ) - 1) * padicValNat p n.factorial
  have hEF : ∀ m ≤ n, ((p : ℝ) - 1) * E m = C + schF p t m := by
    intro m hm
    have hdvd : m.factorial ∣ n.factorial := Nat.factorial_dvd_factorial hm
    have hv : v m = padicValNat p n.factorial - padicValNat p m.factorial :=
      padicValNat.div_of_dvd hdvd
    have hle : padicValNat p m.factorial ≤ padicValNat p n.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
        ((pow_padicValNat_dvd).trans hdvd)
    have hleg := sub_one_mul_padicValNat_factorial (p := p) m
    have hsm := Nat.digit_sum_le p m
    have hlegR : ((p : ℝ) - 1) * padicValNat p m.factorial = m - schS p m := by
      have h := congrArg (Nat.cast (R := ℝ)) hleg
      rw [Nat.cast_mul, Nat.cast_sub hp1.le, Nat.cast_sub hsm] at h
      simpa [schS] using h
    simp only [E, schF, C, t, hv]
    rw [Nat.cast_sub hle]
    linear_combination -hlegR
  have hmin_i : ∀ m ≤ n, schF p t i ≤ schF p t m := by
    intro m hm
    have h1 := hEF i (by simpa [Nat.lt_succ_iff] using hi)
    have h2 := hEF m hm
    have h3 := hEmin m (by simp; omega)
    have hp0 : (0 : ℝ) < p - 1 := by linarith
    nlinarith
  have hmin_j : ∀ m ≤ n, schF p t j ≤ schF p t m := by
    intro m hm
    have h1 := hEF j (by simpa [Nat.lt_succ_iff] using hj)
    have h2 := hEF m hm
    have h3 := hEmin m (by simp; omega)
    have hp0 : (0 : ℝ) < p - 1 := by linarith
    nlinarith
  obtain ⟨k, hk, hdig⟩ := sch_two_min p t n i j hij
    (by simpa [Nat.lt_succ_iff] using hi) (by simpa [Nat.lt_succ_iff] using hj) hmin_i hmin_j
  refine ⟨k, hdig, ?_⟩
  show ‖α‖ = _
  rw [hρμ]
  congr 1
  have hp0 : ((p : ℝ) - 1) ≠ 0 := by linarith
  simp only [t] at hk
  have hμ : μ = (1 - ((p : ℝ) ^ k)⁻¹) / ((p : ℝ) - 1) := by
    rw [eq_div_iff hp0]; linarith
  rw [hμ]

open Polynomial Finset in
/-- All roots (in `PadicAlgCl p`) of the minimal polynomial of `α` have the norm of `α`. -/
lemma sch_norm_conj (p : ℕ) [hp : Fact p.Prime] (α β : PadicAlgCl p)
    (hβ : Polynomial.aeval β (minpoly ℚ_[p] α) = 0) : ‖β‖ = ‖α‖ := by
  have hαi : IsIntegral ℚ_[p] α := Algebra.IsIntegral.isIntegral α
  have hm : minpoly ℚ_[p] β = minpoly ℚ_[p] α :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hαi) hβ (minpoly.monic hαi)).symm
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p] β, NormedAlgebra.norm_eq_spectralNorm ℚ_[p] α,
    spectralNorm.eq_def, spectralNorm.eq_def, hm]

open Polynomial Finset in
/-- M3a: a root of level `k` has a minimal polynomial over `ℚ_p` of degree divisible by `p ^ k`. -/
lemma sch_level_dvd (p : ℕ) [hp : Fact p.Prime] (α : PadicAlgCl p) (k : ℕ)
    (hα : ‖α‖ = (p : ℝ) ^ (-((1 - ((p : ℝ) ^ k)⁻¹) / ((p : ℝ) - 1)))) :
    p ^ k ∣ (minpoly ℚ_[p] α).natDegree := by
  classical
  have hp1 := hp.out.one_lt
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp1
  have hpR0 : (0 : ℝ) < p := by linarith
  set μ : ℝ := (1 - ((p : ℝ) ^ k)⁻¹) / ((p : ℝ) - 1)
  have hαi : IsIntegral ℚ_[p] α := Algebra.IsIntegral.isIntegral α
  have hα0 : α ≠ 0 := by
    intro h; rw [h, norm_zero] at hα; exact (Real.rpow_pos_of_pos hpR0 _).ne' hα.symm
  set m := minpoly ℚ_[p] α
  set e := m.natDegree
  have hmon : m.Monic := minpoly.monic hαi
  set mL := m.map (algebraMap ℚ_[p] (PadicAlgCl p))
  have hsplit : mL.Splits := IsAlgClosed.splits _
  have hmonL : mL.Monic := hmon.map _
  have hdegL : mL.natDegree = e := hmon.natDegree_map _
  have hcard : mL.roots.card = e := by rw [← hdegL]; exact Polynomial.splits_iff_card_roots.mp hsplit
  have hroots : ∀ β ∈ mL.roots, ‖β‖ = ‖α‖ := by
    intro β hβ
    apply sch_norm_conj
    have := (Polynomial.mem_roots hmonL.ne_zero).mp hβ
    rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
  have hc0 := hsplit.coeff_zero_eq_prod_roots_of_monic hmonL
  rw [hdegL, Polynomial.coeff_map] at hc0
  have hnorm : ‖m.coeff 0‖ = ‖α‖ ^ e := by
    rw [← PadicAlgCl.norm_extends, hc0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← hcard]
    have h1 : ‖mL.roots.prod‖ = (mL.roots.map (fun x => ‖x‖)).prod :=
      map_multiset_prod (normHom (α := PadicAlgCl p)) mL.roots
    rw [h1, Multiset.map_congr rfl hroots, Multiset.map_const', Multiset.prod_replicate]
  -- `‖m.coeff 0‖ = p ^ (-val)` with `val : ℤ`
  have hc0ne : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hαi hα0
  rw [Padic.norm_eq_zpow_neg_valuation hc0ne, hα, ← Real.rpow_natCast, ← Real.rpow_mul hpR0.le,
    ← Real.rpow_intCast] at hnorm
  have hexp := congrArg (Real.logb p) hnorm
  rw [Real.logb_rpow hpR0 hpR.ne', Real.logb_rpow hpR0 hpR.ne'] at hexp
  set val := (m.coeff 0).valuation
  -- `e (p^k - 1) = val (p - 1) p^k`
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hpR0 k
  have hp0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hreal : (e : ℝ) * ((p : ℝ) ^ k - 1) = (val : ℝ) * ((p : ℝ) - 1) * (p : ℝ) ^ k := by
    have h2 : (val : ℝ) = μ * e := by push_cast at hexp; linarith
    rw [h2]
    simp only [μ]
    field_simp
  have hint : (e : ℤ) * ((p : ℤ) ^ k - 1) = val * ((p : ℤ) - 1) * (p : ℤ) ^ k := by
    exact_mod_cast hreal
  have hdvd : ((p : ℤ) ^ k) ∣ (e : ℤ) * ((p : ℤ) ^ k - 1) := ⟨val * ((p : ℤ) - 1), by rw [hint]; ring⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((p : ℤ) ^ k - 1) := ⟨1, -1, by ring⟩
  have := hcop.dvd_of_dvd_mul_right hdvd
  exact_mod_cast this

open Polynomial Finset in
open Polynomial in
/-- If every root of a monic `h ∈ ℚ_p[X]` has a minimal polynomial of degree divisible by `q`,
then `q ∣ deg h`. -/
lemma sch_deg_dvd_of_roots (p : ℕ) [hp : Fact p.Prime] (q : ℕ) :
    ∀ (d : ℕ) (h : ℚ_[p][X]), h.natDegree = d → h.Monic →
      (∀ β : PadicAlgCl p, aeval β h = 0 → q ∣ (minpoly ℚ_[p] β).natDegree) → q ∣ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro h hd hmon hroots
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · rw [hd0]; exact dvd_zero q
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (h.map (algebraMap ℚ_[p] (PadicAlgCl p)))
      (by rw [degree_map, degree_eq_natDegree hmon.ne_zero, hd]; exact_mod_cast hd0.ne')
    have hβ' : aeval β h = 0 := by rwa [IsRoot, eval_map_algebraMap] at hβ
    have hβi : IsIntegral ℚ_[p] β := Algebra.IsIntegral.isIntegral β
    obtain ⟨h', hh'⟩ := minpoly.dvd ℚ_[p] β hβ'
    have hrmon := minpoly.monic hβi
    have hh'mon : h'.Monic := hrmon.of_mul_monic_left (hh' ▸ hmon)
    have hdeg : d = (minpoly ℚ_[p] β).natDegree + h'.natDegree := by
      rw [← hd, hh', hrmon.natDegree_mul hh'mon]
    have hpos : 0 < (minpoly ℚ_[p] β).natDegree := minpoly.natDegree_pos hβi
    have hq1 := hroots β hβ'
    have hq2 := ih h'.natDegree (by omega) h' rfl hh'mon (fun γ hγ => hroots γ (by
      rw [hh', map_mul, hγ, mul_zero]))
    rw [hdeg]; exact dvd_add hq1 hq2


end SchurTruncatedExponential
