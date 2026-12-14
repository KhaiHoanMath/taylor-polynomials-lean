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
import TaylorGalois.SchurExponential.PrimeWindow

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- The Galois action, transported to `Fin n` along an enumeration of the roots. -/
noncomputable def schRho (f : ℚ[X]) (n : ℕ) (e : Fin n ≃ f.rootSet f.SplittingField)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits] : f.Gal →* Equiv.Perm (Fin n) :=
  (Equiv.permCongrHom e.symm).toMonoidHom.comp (Gal.galActionHom f f.SplittingField)

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
lemma sch_rho_injective (f : ℚ[X]) (n : ℕ) (e : Fin n ≃ f.rootSet f.SplittingField)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits] : Function.Injective (schRho f n e) :=
  (Equiv.permCongrHom e.symm).injective.comp (Gal.galActionHom_injective f f.SplittingField)

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
lemma sch_rho_apply (f : ℚ[X]) (n : ℕ) (e : Fin n ≃ f.rootSet f.SplittingField)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits] (ϕ : Gal(f.SplittingField/ℚ))
    (i : Fin n) :
    ((e (schRho f n e (Gal.restrict f f.SplittingField ϕ) i) : f.SplittingField)) = ϕ (e i) := by
  change ((e (e.symm (Gal.galActionHom f f.SplittingField
    (Gal.restrict f f.SplittingField ϕ) (e i))) : f.SplittingField)) = ϕ (e i)
  rw [Equiv.apply_symm_apply]
  exact Gal.galActionHom_restrict f f.SplittingField ϕ (e i)

open Polynomial Finset in
open MulAction Equiv Pointwise in
/-- If a subgroup contains `Aₙ` and an odd permutation, it is everything. -/
lemma sch_eq_top_of_alternating_le {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n)))
    (hA : alternatingGroup (Fin n) ≤ H) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ H)
    (hsign : Equiv.Perm.sign σ = -1) : H = ⊤ := by
  rw [eq_top_iff]
  intro τ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · exact hA (Equiv.Perm.mem_alternatingGroup.mpr h)
  · have : σ⁻¹ * τ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hsign, h]; decide
    have := H.mul_mem hσ (hA this)
    rwa [mul_inv_cancel_left] at this

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
lemma sch_map_G (n : ℕ) (L : Type*) [Field L] [Algebra ℚ L] :
    (schG ℚ n).map (algebraMap ℚ L) = schG L n := by
  simp [schG, Polynomial.map_sum]

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- `g_n` splits as the product over an enumeration of the roots of `f`. -/
lemma sch_prod_roots (n : ℕ) (f : ℚ[X]) (hf : schG ℚ n = C (n.factorial : ℚ) * f)
    (hsep : f.Separable) (L : Type*) [Field L] [Algebra ℚ L]
    (hs : (f.map (algebraMap ℚ L)).Splits) (e : Fin n ≃ f.rootSet L) :
    schG L n = ∏ i, (X - C ((e i : L))) := by
  classical
  have hlc : (n.factorial : ℚ) * f.leadingCoeff = 1 := by
    have := (sch_G_monic n).1.leadingCoeff
    rwa [hf, leadingCoeff_mul, leadingCoeff_C] at this
  have hnd : (f.map (algebraMap ℚ L)).roots.Nodup := nodup_roots (hsep.map)
  have hfin : (f.map (algebraMap ℚ L)).roots.toFinset = Finset.univ.image (fun i => (e i : L)) := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hf0 : f ≠ 0 := hsep.ne_zero
      have hxr : x ∈ f.rootSet L := by
        rw [mem_rootSet]
        refine ⟨hf0, ?_⟩
        have := (mem_roots_map hf0).mp hx
        rwa [aeval_def]
      exact ⟨e.symm ⟨x, hxr⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      have hf0 : f ≠ 0 := hsep.ne_zero
      have h := (mem_rootSet.mp (e i).2).2
      rw [mem_roots_map hf0]
      rwa [aeval_def] at h
  have hprod : ((f.map (algebraMap ℚ L)).roots.map (fun x => X - C x)).prod = ∏ i, (X - C ((e i : L))) := by
    rw [← hnd.dedup, ← Multiset.toFinset_val, ← Finset.prod_eq_multiset_prod, hfin,
      Finset.prod_image (fun i _ j _ h => e.injective (Subtype.ext h))]
  rw [← sch_map_G, hf, Polynomial.map_mul, map_C, hs.eq_prod_roots, hprod, ← mul_assoc, ← C_mul,
    leadingCoeff_map, ← map_mul, hlc, map_one, C_1, one_mul]

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- M8: if the image of the Galois group contains `Aₙ`, the discriminant decides between `Aₙ` and
`Sₙ`. -/
theorem sch_galois_iso (n : ℕ) (hn : 2 ≤ n) (f : ℚ[X]) (hf : schG ℚ n = C (n.factorial : ℚ) * f)
    (hsep : f.Separable) [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits]
    (e : Fin n ≃ f.rootSet f.SplittingField)
    (hA : alternatingGroup (Fin n) ≤ (schRho f n e).range) :
    if n % 4 = 0 then Nonempty (f.Gal ≃* alternatingGroup (Fin n))
    else Nonempty (f.Gal ≃* Equiv.Perm (Fin n)) := by
  classical
  set L := f.SplittingField
  set ρ := schRho f n e
  set H := ρ.range
  have iso0 : f.Gal ≃* H := MonoidHom.ofInjective (sch_rho_injective f n e)
  have hspl : IsSplittingField ℚ L f := by
    convert IsSplittingField.splittingField f
    exact Subsingleton.elim _ _
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := f) hsep
  set v : Fin n → L := fun i => (e i : L)
  have hvinj : Function.Injective v := fun i j h => e.injective (Subtype.ext h)
  have hv : schG L n = ∏ i, (X - C (v i)) :=
    sch_prod_roots n f hf hsep L (Fact.out) e
  set δ := (Matrix.vandermonde v).det
  have hδ0 : δ ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hvinj
  have hδsq : δ ^ 2 = (-1) ^ (∑ k ∈ Finset.range n, k) * ((n.factorial : L)) ^ n := by
    show (Matrix.vandermonde v).det ^ 2 = _
    rw [Matrix.det_vandermonde, sch_delta_sq v hv, sch_P_eq]
  -- the action on `δ`
  have hact : ∀ ϕ : Gal(L/ℚ), ϕ δ =
      (Equiv.Perm.sign (ρ (Gal.restrict f L ϕ)) : ℤ) * δ := by
    intro ϕ
    exact sch_sigma_delta v ϕ _ (fun i => (sch_rho_apply f n e ϕ i).symm)
  have hsurj : ∀ σ ∈ H, ∃ ϕ : Gal(L/ℚ), ρ (Gal.restrict f L ϕ) = σ := by
    rintro σ ⟨g, rfl⟩
    obtain ⟨ϕ, hϕ⟩ := Gal.restrict_surjective f L g
    exact ⟨ϕ, by rw [hϕ]⟩
  have hsign_one : ∀ ϕ : Gal(L/ℚ), ϕ δ = δ → Equiv.Perm.sign (ρ (Gal.restrict f L ϕ)) = 1 := by
    intro ϕ hϕ
    rcases Int.units_eq_one_or (Equiv.Perm.sign (ρ (Gal.restrict f L ϕ))) with h | h
    · exact h
    · exfalso
      have := hact ϕ
      rw [hϕ, h] at this
      push_cast at this
      have h2 : (2 : L) * δ = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact two_ne_zero h3
      · exact hδ0 h3
  split_ifs with h4
  · -- `4 ∣ n`: `δ` is rational, so the image lies in `Aₙ`
    have hP : Even (∑ k ∈ Finset.range n, k) := by
      rw [Nat.even_iff, sch_S_mod]; simp [h4]
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hsq : δ ^ 2 = (((n.factorial : L)) ^ m) ^ 2 := by
      rw [hδsq, hP.neg_one_pow, one_mul, ← pow_mul, mul_comm m 2, ← hm]
    have hfix : ∀ ϕ : Gal(L/ℚ), ϕ δ = δ := by
      intro ϕ
      have hc : ϕ (((n.factorial : L)) ^ m) = ((n.factorial : L)) ^ m := by
        rw [map_pow, map_natCast]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · rw [h, hc]
      · rw [h, map_neg, hc]
    have hle : H ≤ alternatingGroup (Fin n) := by
      intro σ hσ
      obtain ⟨ϕ, rfl⟩ := hsurj σ hσ
      exact Equiv.Perm.mem_alternatingGroup.mpr (hsign_one ϕ (hfix ϕ))
    exact ⟨iso0.trans (MulEquiv.subgroupCongr (le_antisymm hle hA))⟩
  · -- `4 ∤ n`: `δ` is irrational, so some element is odd
    have hnot : ¬ ∀ ϕ : Gal(L/ℚ), ϕ δ = δ := by
      intro hall
      have hbot : δ ∈ (⊥ : IntermediateField ℚ L) := (IsGalois.mem_bot_iff_fixed δ).mpr hall
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hbot
      have hq2 : algebraMap ℚ L (q ^ 2) =
          algebraMap ℚ L ((-1) ^ (∑ k ∈ Finset.range n, k) * ((n.factorial : ℚ)) ^ n) := by
        rw [map_pow, hq, hδsq, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast]
      have hq2' := (algebraMap ℚ L).injective hq2
      exact h4 ((sch_square_iff n hn).mp ⟨q, by rw [← hq2', sq]⟩)
    push Not at hnot
    obtain ⟨ϕ, hϕ⟩ := hnot
    have hodd : Equiv.Perm.sign (ρ (Gal.restrict f L ϕ)) = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (ρ (Gal.restrict f L ϕ))) with h | h
      · exfalso; apply hϕ; rw [hact ϕ, h]; simp
      · exact h
    have htop := sch_eq_top_of_alternating_le H hA ⟨_, rfl⟩ hodd
    exact ⟨(iso0.trans (MulEquiv.subgroupCongr htop)).trans Subgroup.topEquiv⟩

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
lemma sch_irreducible_of (n : ℕ) (hn : 1 ≤ n) (f : ℚ[X])
    (hf : schG ℚ n = C (n.factorial : ℚ) * f) : Irreducible f := by
  have hg := sch_G_irreducible n hn
  rw [hf, mul_comm] at hg
  exact (associated_mul_unit_right f (C (n.factorial : ℚ))
    (isUnit_C.mpr (IsUnit.mk0 _ (by exact_mod_cast Nat.factorial_ne_zero n)))).irreducible_iff.mpr hg

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- The image of the Galois group is transitive on `Fin n`. -/
lemma sch_rho_pretransitive (n : ℕ) (f : ℚ[X]) (hirr : Irreducible f)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits]
    (e : Fin n ≃ f.rootSet f.SplittingField) :
    MulAction.IsPretransitive (schRho f n e).range (Fin n) := by
  haveI := Gal.galAction_isPretransitive f f.SplittingField hirr
  refine ⟨fun i j => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq f.Gal (e i) (e j)
  refine ⟨⟨schRho f n e g, g, rfl⟩, ?_⟩
  change e.symm (Gal.galActionHom f f.SplittingField g (e i)) = j
  change e.symm (g • e i) = j
  rw [hg, Equiv.symm_apply_apply]

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- M8 for `n ≥ 8`: the image of the Galois group contains `Aₙ` (Coleman). -/
lemma sch_alt_le_large (n : ℕ) (hn : 8 ≤ n) (f : ℚ[X])
    (hf : schG ℚ n = C (n.factorial : ℚ) * f)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits]
    (e : Fin n ≃ f.rootSet f.SplittingField) :
    alternatingGroup (Fin n) ≤ (schRho f n e).range := by
  classical
  obtain ⟨p, hp, hp2, hp3⟩ := sch_exists_prime_mid n hn
  haveI := Fact.mk hp
  have hirr := sch_irreducible_of n (by omega) f hf
  have hdvd := sch_p_dvd_card_gal p n (by omega) (by omega) hp2 f (n.factorial : ℚ)
    (by exact_mod_cast Nat.factorial_ne_zero n) hf
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  set σ := schRho f n e g
  have hσord : orderOf σ = p := by
    rw [orderOf_injective _ (sch_rho_injective f n e) g, hg]
  have hcard : Fintype.card (Fin n) < 2 * orderOf σ := by rw [Fintype.card_fin, hσord]; exact hp2
  have hcyc : σ.IsCycle := Equiv.Perm.isCycle_of_prime_order' (hσord ▸ hp) hcard
  have hsupp : σ.support.card = p := by rw [← hcyc.orderOf, hσord]
  have hσH : σ ∈ (schRho f n e).range := ⟨g, rfl⟩
  haveI := sch_rho_pretransitive n f hirr e
  have hprim := sch_isPreprimitive_of_long_cycle (schRho f n e).range hcyc hσH
    (hsupp ▸ hp) (by rw [Fintype.card_fin, hsupp]; exact hp2)
  exact sch_alternatingGroup_le_of_isPreprimitive_of_isCycle_mem hprim hp
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hp3) hcyc hsupp hσH


open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
lemma sch_G_eq_truncatedExp (n : ℕ) :
    schG ℚ n = C (n.factorial : ℚ) * SchurTruncatedExponential.truncatedExp n := by
  unfold schG SchurTruncatedExponential.truncatedExp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hdvd : j.factorial ∣ n.factorial := Nat.factorial_dvd_factorial (by omega)
  rw [Nat.cast_div hdvd (by exact_mod_cast Nat.factorial_ne_zero j), smul_eq_C_mul, ← mul_assoc,
    ← C_mul]
  congr 2
  field_simp

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- Schur's theorem for `n ≥ 8`. -/
theorem sch_schur_large (n : ℕ) (hn : 8 ≤ n) :
    if n % 4 = 0 then
      Nonempty ((SchurTruncatedExponential.truncatedExp n).Gal ≃* alternatingGroup (Fin n))
    else Nonempty ((SchurTruncatedExponential.truncatedExp n).Gal ≃* Equiv.Perm (Fin n)) := by
  classical
  set f := SchurTruncatedExponential.truncatedExp n
  have hf := sch_G_eq_truncatedExp n
  have hirr := sch_irreducible_of n (by omega) f hf
  have hsep : f.Separable := hirr.separable
  haveI : Fact (f.map (algebraMap ℚ f.SplittingField)).Splits := ⟨SplittingField.splits f⟩
  have hdeg : f.natDegree = n := by
    have h := (sch_G_monic n).2
    rw [hf, natDegree_C_mul (by exact_mod_cast Nat.factorial_ne_zero n)] at h
    exact h
  have hcard : Fintype.card (f.rootSet f.SplittingField) = n := by
    exact (card_rootSet_eq_natDegree hsep (SplittingField.splits f)).trans hdeg
  let e : Fin n ≃ f.rootSet f.SplittingField := (Fintype.equivFinOfCardEq hcard).symm
  exact sch_galois_iso n (by omega) f hf hsep e (sch_alt_le_large n hn f hf e)


end SchurTruncatedExponential
