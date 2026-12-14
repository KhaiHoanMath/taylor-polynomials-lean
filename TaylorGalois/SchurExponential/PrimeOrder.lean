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
import TaylorGalois.SchurExponential.Irreducible

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
open Polynomial in
/-- For a prime `p` with `p ≤ n < 2p`, some root of `g_n` in `PadicAlgCl p` has level `1`. -/
lemma sch_level_one_root (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hpn : p ≤ n) (hnp : n < 2 * p) :
    ∃ α : PadicAlgCl p, aeval α (schG ℚ n) = 0 ∧
      ‖α‖ = (p : ℝ) ^ (-((1 - ((p : ℝ) ^ 1)⁻¹) / ((p : ℝ) - 1))) := by
  classical
  have hp1 := hp.out.one_lt
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp1
  obtain ⟨hmon, hdeg⟩ := sch_G_monic n
  set gL := (schG ℚ n).map (algebraMap ℚ (PadicAlgCl p))
  have hsplit : gL.Splits := IsAlgClosed.splits _
  have hmonL : gL.Monic := hmon.map _
  -- every root has level 0 or 1
  have hlev : ∀ β ∈ gL.roots, ‖β‖ = 1 ∨
      ‖β‖ = (p : ℝ) ^ (-((1 - ((p : ℝ) ^ 1)⁻¹) / ((p : ℝ) - 1))) := by
    intro β hβ
    have hβ' : aeval β (schG ℚ n) = 0 := by
      have := (mem_roots hmonL.ne_zero).mp hβ
      rwa [IsRoot, eval_map_algebraMap] at this
    rw [sch_aeval_G] at hβ'
    obtain ⟨k, hdig, hnorm⟩ := sch_root_norm p n β hβ'
    have hk : k ≤ 1 := by
      by_contra hk; push Not at hk
      apply hdig
      have : n / p ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by nlinarith [hp.out.two_le])
        (Nat.pow_le_pow_right hp.out.pos hk))
      rw [this, Nat.zero_mod]
    interval_cases k
    · left; rw [hnorm]; simp
    · right; exact hnorm
  by_contra hno
  push Not at hno
  have hall : ∀ β ∈ gL.roots, ‖β‖ = 1 := by
    intro β hβ
    rcases hlev β hβ with h | h
    · exact h
    · exfalso
      have hβ' : aeval β (schG ℚ n) = 0 := by
        have := (mem_roots hmonL.ne_zero).mp hβ
        rwa [IsRoot, eval_map_algebraMap] at this
      exact hno β hβ' h
  -- the product of the roots is `± n!`, of norm `p⁻¹`
  have hc0 := hsplit.coeff_zero_eq_prod_roots_of_monic hmonL
  have hcoef : gL.coeff 0 = (n.factorial : PadicAlgCl p) := by
    rw [coeff_map, show (schG ℚ n).coeff 0 = (n.factorial : ℚ) by
      rw [← sch_eval_zero_G ℚ n, coeff_zero_eq_eval_zero]]
    simp
  have hprod : ‖gL.roots.prod‖ = 1 := by
    have h1 : ‖gL.roots.prod‖ = (gL.roots.map (fun x => ‖x‖)).prod :=
      map_multiset_prod (normHom (α := PadicAlgCl p)) gL.roots
    rw [h1, Multiset.map_congr rfl hall, Multiset.map_const', Multiset.prod_replicate, one_pow]
  have hnorm1 : ‖(n.factorial : PadicAlgCl p)‖ = 1 := by
    rw [← hcoef, hc0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hprod]
  have hv : padicValNat p n.factorial = 1 := by
    rw [padicValNat_factorial (b := 2)]
    · simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · rw [Nat.log_lt_iff_lt_pow hp1 (by omega)]; nlinarith
  rw [sch_norm_natCast p _ (Nat.factorial_ne_zero n), hv, Nat.cast_one] at hnorm1
  have : (p : ℝ) ^ (-(1 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hpR (by norm_num)
  linarith

open Polynomial Finset in
open Polynomial in
/-- M3c (Coleman): for a prime `p` with `p ≤ n < 2p`, `p` divides the order of the Galois group of
`f` whenever `g_n = c · f`. -/
lemma sch_p_dvd_card_gal (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) (hpn : p ≤ n)
    (hnp : n < 2 * p) (f : ℚ[X]) (c : ℚ) (hc : c ≠ 0) (hf : schG ℚ n = C c * f) :
    p ∣ Nat.card f.Gal := by
  classical
  have hirr : Irreducible f := by
    have hg := sch_G_irreducible n hn
    rw [hf, mul_comm] at hg
    exact (associated_mul_unit_right f (C c) (isUnit_C.mpr (IsUnit.mk0 c hc))).irreducible_iff.mpr hg
  have hsep : f.Separable := hirr.separable
  have hf0 : f ≠ 0 := hirr.ne_zero
  set fp := f.map (algebraMap ℚ ℚ_[p])
  have hfp0 : fp ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℚ_[p]).injective).mpr hf0
  set E := IntermediateField.adjoin ℚ_[p] (fp.rootSet (PadicAlgCl p))
  haveI hspl : IsSplittingField ℚ_[p] E fp :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ_[p] E := IsSplittingField.finiteDimensional E fp
  haveI : IsGalois ℚ_[p] E := IsGalois.of_separable_splitting_field (p := fp) (hsep.map)
  -- a root of level 1
  obtain ⟨α, hα, hnorm⟩ := sch_level_one_root p n hpn hnp
  have hαf : aeval α f = 0 := by
    rw [hf, map_mul, aeval_C] at hα
    exact (mul_eq_zero.mp hα).resolve_left (by simpa using hc)
  have hαroot : α ∈ fp.rootSet (PadicAlgCl p) := by
    rw [mem_rootSet_of_ne hfp0, aeval_map_algebraMap]; exact hαf
  have hαE : α ∈ E := IntermediateField.subset_adjoin _ _ hαroot
  have hdvd1 : p ∣ Module.finrank ℚ_[p] E := by
    have h1 := sch_level_dvd p α 1 hnorm
    rw [pow_one, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)] at h1
    exact h1.trans (IntermediateField.finrank_dvd_of_le_right
      (IntermediateField.adjoin_simple_le_iff.mpr hαE))
  rw [← IsGalois.card_aut_eq_finrank] at hdvd1
  -- restriction to the Galois group over `ℚ`
  have hsE : (f.map (algebraMap ℚ E)).Splits := by
    have := IsSplittingField.splits E fp
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  haveI : Fact (f.map (algebraMap ℚ E)).Splits := ⟨hsE⟩
  let ψ₀ : Gal(E/ℚ_[p]) →* f.Gal := (Gal.restrict f E).comp (AlgEquiv.restrictScalarsHom ℚ)
  have hroots : ∀ x : E, x ∈ fp.rootSet E → x ∈ f.rootSet E := by
    intro x hx
    rw [mem_rootSet_of_ne hfp0, aeval_map_algebraMap] at hx
    rw [mem_rootSet_of_ne hf0]; exact hx
  have hinj : Function.Injective ψ₀ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hfix : Set.EqOn (σ.toAlgHom : E →ₐ[ℚ_[p]] E) (AlgHom.id ℚ_[p] E) (fp.rootSet E) := by
      intro x hx
      have h := Gal.restrict_smul (σ.restrictScalars ℚ) (⟨x, hroots x hx⟩ : f.rootSet E)
      have hσ' : Gal.restrict f E (σ.restrictScalars ℚ) = 1 := hσ
      rw [hσ', one_smul] at h
      exact h.symm
    have := AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet E fp) hfix
    exact AlgEquiv.ext (fun x => congrArg (fun ψ : E →ₐ[ℚ_[p]] E => ψ x) this)
  have hcard : Nat.card Gal(E/ℚ_[p]) ∣ Nat.card f.Gal := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  exact hdvd1.trans hcard



end SchurTruncatedExponential
