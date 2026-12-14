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
import TaylorGalois.SchurExponential.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Ideal.Int
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Ideal.Basic

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- In a field of characteristic `p`, the solutions of `y ^ p = y` are the images of `0, …, p-1`. -/
lemma sch_frob_fixed (p : ℕ) [hp : Fact p.Prime] (κ : Type*) [Field κ] [CharP κ p] (y : κ)
    (hy : y ^ p = y) : ∃ t ∈ Finset.range p, y = (t : κ) := by
  classical
  set P : κ[X] := X ^ p - X
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero κ hp.out.one_lt
  have hdeg : P.natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq κ hp.out.one_lt
  set Z := (Finset.range p).image (fun t : ℕ => (t : κ))
  have hZcard : Z.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact CharP.natCast_injOn_Iio κ p (by simpa using ha) (by simpa using hb) hab
  have hZsub : Z ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot]
    simp only [P, eval_sub, eval_pow, eval_X]
    rw [← frobenius_def, map_natCast, sub_self]
  have hle : P.roots.toFinset.card ≤ Z.card := by
    rw [hZcard, ← hdeg]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)
  have hZeq := Finset.eq_of_subset_of_card_le hZsub hle
  have hyroot : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot]
    simp only [P, eval_sub, eval_pow, eval_X, hy, sub_self]
  rw [← hZeq] at hyroot
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hyroot
  exact ⟨t, ht, rfl⟩

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- M7 (abstract): a permutation `τ` of the roots that acts as Frobenius on the residues has
exactly three moved points, when `g_n ≡ c · ∏_{t ∈ T} (X - t) (mod p)` with `c` having no root
mod `p` and `|T| = n - 3`. -/
lemma sch_frob_support (n p : ℕ) [hp : Fact p.Prime] (hpn : n < p) (κ : Type*) [Field κ]
    [CharP κ p] (y : Fin n → κ) (hy : schG κ n = ∏ i, (X - C (y i)))
    (τ : Equiv.Perm (Fin n)) (hτ : ∀ i, y (τ i) = y i ^ p)
    (c r : ℤ[X]) (T : Finset ℤ)
    (hid : schG ℤ n = c * ∏ t ∈ T, (X - C t) + C (p : ℤ) * r)
    (hT : T.card + 3 = n) (hTinj : ∀ t ∈ T, ∀ t' ∈ T, (p : ℤ) ∣ t - t' → t = t')
    (hc : ∀ t ∈ Finset.range p, ¬ (p : ℤ) ∣ c.eval (t : ℤ)) :
    τ.support.card = 3 := by
  classical
  have hmapG : (schG ℤ n).map (Int.castRingHom κ) = schG κ n := by
    unfold schG
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eq_intCast, Int.cast_natCast]
  -- factorization over `κ`
  have hfac : schG κ n = c.map (Int.castRingHom κ) * ∏ t ∈ T, (X - C ((t : ℤ) : κ)) := by
    rw [← hmapG, hid, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_prod]
    have hp0 : (C (p : ℤ)).map (Int.castRingHom κ) = 0 := by
      rw [map_C]; simp [CharP.cast_eq_zero κ p]
    rw [hp0, zero_mul, add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    simp
  have hroot : ∀ i, eval (y i) (schG κ n) = 0 := by
    intro i
    rw [hy, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  -- `n! ≠ 0` in `κ`
  have hfact : (n.factorial : κ) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff κ p n.factorial).mp h
    exact absurd ((hp.out.dvd_factorial).mp this) (by omega)
  -- the residues are pairwise distinct
  have hyinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have h1 := sch_eval_derivative_prod y i
    rw [← hy, sch_derivative_G, eval_sub, hroot i, eval_pow, eval_X, zero_sub] at h1
    have h2 : ∏ k ∈ Finset.univ.erase i, (y i - y k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_univ j⟩)
        (by rw [hij, sub_self])
    rw [h2] at h1
    have hyi : y i = 0 := by
      have : y i ^ n = 0 := by linear_combination -h1
      exact pow_eq_zero_iff (by omega : n ≠ 0) |>.mp this
    have h3 := hroot i
    rw [hyi, sch_eval_zero_G] at h3
    exact hfact h3
  -- fixed points of `τ`
  have hfix_iff : ∀ i, τ i = i ↔ y i ^ p = y i := by
    intro i
    constructor
    · intro h; rw [← hτ i, h]
    · intro h; exact hyinj (by rw [hτ i, h])
  have hcast_fix : ∀ t : ℤ, ((t : κ)) ^ p = (t : κ) := by
    intro t; rw [← frobenius_def, map_intCast]
  have hmoved : ∀ i, (∀ t ∈ T, y i ≠ ((t : ℤ) : κ)) → τ i ≠ i := by
    intro i hi hτi
    have hpow := (hfix_iff i).mp hτi
    obtain ⟨t, ht, hyt⟩ := sch_frob_fixed p κ (y i) hpow
    have h0 := hroot i
    rw [hfac, eval_mul, eval_prod] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · rw [hyt, show ((t : ℕ) : κ) = (((t : ℕ) : ℤ) : κ) by push_cast; rfl, eval_intCast_map,
        eq_intCast, CharP.intCast_eq_zero_iff κ p] at h1
      exact hc t ht h1
    · obtain ⟨t', ht', h2⟩ := Finset.prod_eq_zero_iff.mp h1
      simp only [eval_sub, eval_X, eval_C] at h2
      exact hi t' ht' (sub_eq_zero.mp h2)
  have hfixed : ∀ i, (∃ t ∈ T, y i = ((t : ℤ) : κ)) → τ i = i := by
    rintro i ⟨t, -, hyt⟩
    rw [hfix_iff, hyt, hcast_fix]
  -- the fixed set is in bijection with `T`
  have hTroot : ∀ t ∈ T, ∃ i, y i = ((t : ℤ) : κ) := by
    intro t ht
    have h0 : eval ((t : ℤ) : κ) (schG κ n) = 0 := by
      rw [hfac, eval_mul, eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero ht (by simp))
    rw [hy, eval_prod] at h0
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
    simp only [eval_sub, eval_X, eval_C] at hi
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  have hTcast_inj : ∀ t ∈ T, ∀ t' ∈ T, ((t : ℤ) : κ) = ((t' : ℤ) : κ) → t = t' := by
    intro t ht t' ht' h
    apply hTinj t ht t' ht'
    rw [← CharP.intCast_eq_zero_iff κ p]; push_cast; rw [h, sub_self]
  set Fx : Finset (Fin n) := Finset.univ.filter (fun i => ∃ t ∈ T, y i = ((t : ℤ) : κ))
  have hFx : Fx.card = T.card := by
    choose idx hidx using hTroot
    symm
    apply Finset.card_bij (fun t ht => idx t ht)
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, ht, hidx t ht⟩
    · intro t ht t' ht' h
      apply hTcast_inj t ht t' ht'
      rw [← hidx t ht, ← hidx t' ht', h]
    · intro i hi
      obtain ⟨-, t, ht, hyt⟩ := Finset.mem_filter.mp hi
      exact ⟨t, ht, hyinj (by rw [hidx t ht, hyt])⟩
  have hsupp : τ.support = Finset.univ \ Fx := by
    ext i
    simp only [Equiv.Perm.mem_support, Finset.mem_sdiff, Finset.mem_univ, true_and, Fx,
      Finset.mem_filter, not_exists, not_and]
    constructor
    · intro hne t ht hyt
      exact hne (hfixed i ⟨t, ht, hyt⟩)
    · intro h
      exact hmoved i h
  rw [hsupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, hFx]
  omega

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
lemma sch_map_G_gen {A B : Type*} [CommRing A] [CommRing B] (ψ₀ : A →+* B) (n : ℕ) :
    (schG A n).map ψ₀ = schG B n := by
  unfold schG
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_natCast]

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
lemma sch_G_monic_int (n : ℕ) : (schG ℤ n).Monic := by
  have h : schG ℤ n = X ^ n + ∑ j ∈ Finset.range n,
      C ((n.factorial / j.factorial : ℕ) : ℤ) * X ^ j := by
    unfold schG
    rw [Finset.sum_range_succ, Nat.div_self (Nat.factorial_pos n)]
    simp [add_comm]
  rw [h]
  apply monic_X_pow_add
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
  intro j hj
  rw [Finset.mem_range] at hj
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr hj)

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial NumberField in
/-- M7: a Frobenius element at a prime `p > n` with `g_n ≡ c · ∏_{t ∈ T} (X - t) (mod p)` gives a
3-cycle in the image of the Galois group. -/
lemma sch_three_cycle_mem (n p : ℕ) [hp : Fact p.Prime] (hn : 1 ≤ n) (hpn : n < p) (f : ℚ[X])
    (hf : schG ℚ n = C (n.factorial : ℚ) * f)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits]
    (e : Fin n ≃ f.rootSet f.SplittingField) (c r : ℤ[X]) (T : Finset ℤ)
    (hid : schG ℤ n = c * ∏ t ∈ T, (X - C t) + C (p : ℤ) * r)
    (hT : T.card + 3 = n) (hTinj : ∀ t ∈ T, ∀ t' ∈ T, (p : ℤ) ∣ t - t' → t = t')
    (hc : ∀ t ∈ Finset.range p, ¬ (p : ℤ) ∣ c.eval (t : ℤ)) :
    ∃ σ ∈ (schRho f n e).range, σ.IsThreeCycle := by
  classical
  have hirr := sch_irreducible_of n hn f hf
  have hsep : f.Separable := hirr.separable
  set L := f.SplittingField
  letI : NumberField L := NumberField.of_module_finite ℚ L
  have hspl : IsSplittingField ℚ L f := by
    convert IsSplittingField.splittingField f
    exact Subsingleton.elim _ _
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := f) hsep
  -- a prime of `𝓞 L` above `p` and its Frobenius element
  set P : Ideal ℤ := Ideal.span {(p : ℤ)}
  haveI hPmax : P.IsMaximal := by
    apply Ideal.IsPrime.isMaximal inferInstance
    simp [P, hp.out.ne_zero]
  obtain ⟨⟨Q, hQ⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) P
  haveI := hQ.1
  haveI := hQ.2
  haveI hQmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  letI : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  have hN : Nat.card (ℤ ⧸ Ideal.under ℤ Q) = p := by
    rw [← Ideal.over_def Q P, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
      Nat.card_zmod]
  have hpQ : ((p : ℕ) : 𝓞 L) ∈ Q := by
    have h1 : (p : ℤ) ∈ P := Ideal.subset_span rfl
    rw [Ideal.over_def Q P, Ideal.mem_comap] at h1
    simpa using h1
  haveI : CharP (𝓞 L ⧸ Q) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out]
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
    simpa using this
  -- the roots in `𝓞 L`
  have hv : schG L n = ∏ i, (X - C ((e i : L))) :=
    sch_prod_roots n f hf hsep L (Fact.out) e
  have hint : ∀ i, IsIntegral ℤ ((e i : L)) := by
    intro i
    refine ⟨schG ℤ n, sch_G_monic_int n, ?_⟩
    rw [← eval_map, sch_map_G_gen, hv, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  set vO : Fin n → 𝓞 L := fun i => ⟨e i, hint i⟩
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective _ _
  have hvO : schG (𝓞 L) n = ∏ i, (X - C (vO i)) := by
    apply Polynomial.map_injective (algebraMap (𝓞 L) L) hinj
    rw [sch_map_G_gen, hv, Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  set y : Fin n → 𝓞 L ⧸ Q := fun i => Ideal.Quotient.mk Q (vO i)
  have hy : schG (𝓞 L ⧸ Q) n = ∏ i, (X - C (y i)) := by
    rw [← sch_map_G_gen (Ideal.Quotient.mk Q), hvO, Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_sub, map_X, map_C]
  set τ := schRho f n e (Gal.restrict f L σ)
  have hτ : ∀ i, y (τ i) = y i ^ p := by
    intro i
    have h1 : vO (τ i) = σ • vO i := by
      apply hinj
      exact sch_rho_apply f n e σ i
    have h2 := hσ (vO i)
    rw [hN, MulSemiringAction.toAlgHom_apply] at h2
    simp only [y]
    rw [h1, ← map_pow]
    exact Ideal.Quotient.eq.mpr h2
  have hsupp := sch_frob_support n p hpn (𝓞 L ⧸ Q) y hy τ hτ c r T hid hT hTinj hc
  exact ⟨τ, ⟨_, rfl⟩, card_support_eq_three_iff.mp hsupp⟩

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Polynomial in
/-- A cycle of prime length `p` in the image, for `p ≤ n < 2p`, and primitivity of the image. -/
lemma sch_cycle_and_primitive (n p : ℕ) [hp : Fact p.Prime] (hn : 1 ≤ n) (hpn : p ≤ n)
    (hnp : n < 2 * p) (f : ℚ[X]) (hf : schG ℚ n = C (n.factorial : ℚ) * f)
    [Fact (f.map (algebraMap ℚ f.SplittingField)).Splits]
    (e : Fin n ≃ f.rootSet f.SplittingField) :
    (∃ σ ∈ (schRho f n e).range, σ.IsCycle ∧ σ.support.card = p) ∧
      MulAction.IsPreprimitive (schRho f n e).range (Fin n) := by
  classical
  have hirr := sch_irreducible_of n hn f hf
  have hdvd := sch_p_dvd_card_gal p n hn hpn hnp f (n.factorial : ℚ)
    (by exact_mod_cast Nat.factorial_ne_zero n) hf
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  set σ := schRho f n e g
  have hσord : orderOf σ = p := by
    rw [orderOf_injective _ (sch_rho_injective f n e) g, hg]
  have hcard : Fintype.card (Fin n) < 2 * orderOf σ := by rw [Fintype.card_fin, hσord]; exact hnp
  have hcyc : σ.IsCycle := Equiv.Perm.isCycle_of_prime_order' (hσord ▸ hp.out) hcard
  have hsupp : σ.support.card = p := by rw [← hcyc.orderOf, hσord]
  have hσH : σ ∈ (schRho f n e).range := ⟨g, rfl⟩
  haveI := sch_rho_pretransitive n f hirr e
  exact ⟨⟨σ, hσH, hcyc, hsupp⟩, sch_isPreprimitive_of_long_cycle (schRho f n e).range hcyc hσH
    (hsupp ▸ hp.out) (by rw [Fintype.card_fin, hsupp]; exact hnp)⟩


end SchurTruncatedExponential
