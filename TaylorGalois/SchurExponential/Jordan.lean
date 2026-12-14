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
import TaylorGalois.SchurExponential.PrimeOrder
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.MultiplePrimitivity
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Sylow

noncomputable section
namespace SchurTruncatedExponential
open Polynomial
open scoped Nat

open Polynomial Finset in
open MulAction Equiv Pointwise in
/-- M4a: a transitive permutation group containing a cycle of prime length `p` with `n < 2p` is
primitive. -/
lemma sch_isPreprimitive_of_long_cycle {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Perm α)) [IsPretransitive G α] {g : Perm α} (hg : g.IsCycle) (hgG : g ∈ G)
    (hp : g.support.card.Prime) (hn : Fintype.card α < 2 * g.support.card) :
    IsPreprimitive G α := by
  set p := g.support.card
  set γ : G := ⟨g, hgG⟩
  have hγord : orderOf γ = p := by
    rw [Subgroup.orderOf_mk, hg.orderOf]
  refine IsPreprimitive.mk (fun {B} hB => ?_)
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  right
  obtain ⟨y, hy, z, hz, hyz⟩ := Set.not_subsingleton_iff.mp hsub
  have hB2 : 2 ≤ B.ncard := by
    rw [← Set.ncard_pair hyz]
    exact Set.ncard_le_ncard (fun w hw => by rcases hw with rfl | rfl <;> assumption) (Set.toFinite _)
  -- a translate `B'` of `B` meets the support of `g`
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
    by_contra h; push Not at h
    have : g = 1 := Perm.ext h
    exact hg.ne_one this
  obtain ⟨k, hk⟩ := exists_smul_eq G y x
  set B' := k • B with hB'def
  have hB'block : IsBlock G B' := hB.translate k
  have hxB' : x ∈ B' := ⟨y, hy, hk⟩
  have hB'card : B'.ncard = B.ncard := Set.ncard_smul_set k B
  -- `γ` stabilizes `B'`
  have hstab : γ • B' = B' := by
    by_contra hne
    -- the `⟨γ⟩`-orbit of `B'` has `p` elements
    set H := Subgroup.zpowers γ
    have hHcard : Nat.card H = p := by rw [Nat.card_zpowers, hγord]
    have hdvd : (orbit H B').ncard ∣ p := by
      rw [← index_stabilizer, ← hHcard]; exact Subgroup.index_dvd_card _
    have hne1 : (orbit H B').ncard ≠ 1 := by
      intro h1
      obtain ⟨C, hC⟩ := Set.ncard_eq_one.mp h1
      have h1' : (⟨γ, Subgroup.mem_zpowers γ⟩ : H) • B' ∈ orbit H B' := mem_orbit _ _
      have h2' : B' ∈ orbit H B' := mem_orbit_self _
      rw [hC] at h1' h2'
      exact hne (h1'.trans h2'.symm)
    have horb : (orbit H B').ncard = p := by
      rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · exact absurd h hne1
      · exact h
    have hsubset : orbit H B' ⊆ orbit G B' := by
      rintro C ⟨h, rfl⟩; exact ⟨h.1, rfl⟩
    have hGorb : p ≤ (orbit G B').ncard := by
      rw [← horb]; exact Set.ncard_le_ncard hsubset (Set.toFinite _)
    have hcount := hB'block.ncard_block_mul_ncard_orbit_eq ⟨x, hxB'⟩
    rw [Nat.card_eq_fintype_card, hB'card] at hcount
    nlinarith
  -- so the support of `g` lies in `B'`
  have hsupp : (g.support : Set α) ⊆ B' := by
    intro w hw
    rw [Finset.mem_coe, Perm.mem_support] at hw
    obtain ⟨i, hi⟩ := hg.exists_zpow_eq hx hw
    have hmem : γ ^ i ∈ stabilizer G B' := Subgroup.zpow_mem _ hstab i
    rw [mem_stabilizer_iff] at hmem
    rw [← hmem, ← hi]
    exact ⟨x, hxB', by simp [γ, Subgroup.coe_zpow]⟩
  have hcardB' : p ≤ B'.ncard := by
    have := Set.ncard_le_ncard hsupp (Set.toFinite _)
    rwa [Set.ncard_coe_finset] at this
  apply hB.eq_univ_of_card_lt
  rw [Nat.card_eq_fintype_card]
  omega


/-!
Port of Jordan's theorem for a cycle of prime length (Wielandt 13.9) and its helper lemmas from
the Tau Ceti project, PR #8945 (https://github.com/TauCetiProject/TauCeti/pull/8945), files
`TauCeti/GroupTheory/Perm/Jordan.lean`, `TauCeti/GroupTheory/Sylow.lean`,
`TauCeti/GroupTheory/Commutator.lean`, `TauCeti/GroupTheory/Perm/Basic.lean`,
`TauCeti/Data/Nat/Factorial/Prime.lean`.
Copyright (c) 2026 The Tau Ceti contributors. Released under the Apache 2.0 license.
Changes: declarations renamed to start with `sch_`, moved out of the `TauCeti` namespace,
visibility modifiers removed, `open ... in` per declaration; mathematical content unchanged.
-/

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Equiv Equiv.Perm in
theorem sch_not_sq_dvd_factorial {p : ℕ} (hp : p.Prime) : ¬ p ^ 2 ∣ p.factorial := by
  intro h
  rw [← Nat.mul_factorial_pred hp.ne_zero, pow_two] at h
  have := hp.dvd_factorial.1 (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
  exact (Nat.not_le_of_gt (Nat.sub_lt hp.pos (by omega))) this

open Polynomial Finset in
open MulAction Equiv Pointwise in
theorem sch_swap_apply_notMem {α : Type*} [DecidableEq α] {s : Finset α} {a b z : α}
    (ha : a ∉ s) (hb : b ∉ s) (hz : z ∉ s) : Equiv.swap a b z ∉ s := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Equiv Equiv.Perm in
theorem sch_exists_mul_zpow_inv_apply_eq_of_commute {α : Type*} [Fintype α] [DecidableEq α]
    {g t : Perm α} (hgc : g.IsCycle) (htg : Commute t g) :
    ∃ j : ℤ, (∀ z ∈ g.support, (t * (g ^ j)⁻¹) z = z) ∧
      (∀ z ∉ g.support, (t * (g ^ j)⁻¹) z = t z) := by
  obtain ⟨hts, j, hj⟩ := hgc.commute_iff.1 htg
  refine ⟨j, ?_, ?_⟩
  · intro z hz
    have hw : (g ^ j)⁻¹ z ∈ g.support := by rwa [← zpow_neg, zpow_apply_mem_support]
    rw [Perm.mul_apply, ← ofSubtype_subtypePerm_of_mem hts hw, ← hj, ← Perm.mul_apply,
      mul_inv_cancel, Perm.one_apply]
  · intro z hz
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 (zpow_apply_eq_self_of_apply_eq_self
      (notMem_support.1 hz) j).symm]

open Polynomial Finset in
open MulAction Equiv Pointwise in
open Subgroup in
open scoped commutatorElement in
theorem sch_commute_commutatorElement_of_inv_mul_mul_mem_zpowers {G : Type*} [Group G] {g x y : G}
    (hx : x⁻¹ * g * x ∈ zpowers g) (hy : y⁻¹ * g * y ∈ zpowers g) : Commute ⁅x, y⁆ g := by
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 hx
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hy
  have hpow : ∀ (z : G) (m : ℤ), z⁻¹ * g ^ m * z = (z⁻¹ * g * z) ^ m := fun z m ↦ by
    simpa using (conj_zpow (a := z⁻¹) (b := g) (i := m)).symm
  have hxk : x⁻¹ * g ^ k * x = g ^ (i * k) := by
    rw [hpow, ← hi, ← zpow_mul]
  have hyi : y⁻¹ * g ^ i * y = g ^ (i * k) := by
    rw [hpow, ← hk, ← zpow_mul, mul_comm i k]
  have key : (y * x)⁻¹ * g * (y * x) = (x * y)⁻¹ * g * (x * y) := by
    calc (y * x)⁻¹ * g * (y * x) = x⁻¹ * (y⁻¹ * g * y) * x := by group
      _ = g ^ (i * k) := by rw [← hk, hxk]
      _ = y⁻¹ * (x⁻¹ * g * x) * y := by rw [← hi, hyi]
      _ = (x * y)⁻¹ * g * (x * y) := by group
  rw [commute_iff_eq, commutatorElement_def]
  calc x * y * x⁻¹ * y⁻¹ * g = x * y * ((y * x)⁻¹ * g * (y * x)) * (y * x)⁻¹ := by group
    _ = x * y * ((x * y)⁻¹ * g * (x * y)) * (y * x)⁻¹ := by rw [key]
    _ = g * (x * y * x⁻¹ * y⁻¹) := by group

open Polynomial Finset in
open MulAction Equiv Pointwise in
theorem sch_sylow_card_eq_of_dvd_of_not_sq_dvd {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (P : Sylow p G) (hdvd : p ∣ Nat.card G)
    (hsq : ¬ p ^ 2 ∣ Nat.card G) : Nat.card P = p := by
  have hG : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h1 := (hp.out.dvd_iff_one_le_factorization hG).1 hdvd
  have h2 := mt (hp.out.pow_dvd_iff_le_factorization (k := 2) hG).2 hsq
  have hfac : (Nat.card G).factorization p = 1 := by omega
  rw [P.card_eq_multiplicity, hfac, pow_one]

open Polynomial Finset in
open MulAction Equiv Pointwise in
theorem sch_exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hsq : ¬ p ^ 2 ∣ Nat.card G) {g h : G}
    (hg : orderOf g = p) (hh : orderOf h = p) : ∃ y : G, y * h * y⁻¹ ∈ Subgroup.zpowers g := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hcard : p ^ (Nat.card G).factorization p = p := by
    rw [← P.card_eq_multiplicity,
      sch_sylow_card_eq_of_dvd_of_not_sq_dvd P (hg ▸ orderOf_dvd_natCard g) hsq]
  let Pg := Sylow.ofCard (Subgroup.zpowers g) (by rw [Nat.card_zpowers, hcard, hg])
  let Ph := Sylow.ofCard (Subgroup.zpowers h) (by rw [Nat.card_zpowers, hcard, hh])
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq G Ph Pg
  refine ⟨y, ?_⟩
  have hmem : y * h * y⁻¹ ∈ ((y • Ph : Sylow p G) : Subgroup G) := by
    rw [Sylow.coe_subgroup_smul, ← MulAut.conj_apply]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ (by
      simp only [Ph, Sylow.coe_ofCard]
      exact Subgroup.mem_zpowers h)
  rw [hy] at hmem
  simp only [Pg, Sylow.coe_ofCard] at hmem
  exact hmem

open Polynomial Finset in
open MulAction Equiv Pointwise in
open MulAction Equiv Equiv.Perm Finset Subgroup in
open scoped commutatorElement in
/-- **Jordan's multiple primitivity for a cycle of prime length.** A primitive permutation group
containing a cycle `g` of prime length is `(k + 1)`-fold primitive, where `k` is the number of
fixed points of `g`. -/
theorem sch_isMultiplyPreprimitive_of_isCycle_mem {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) {g : Perm α}
    (hgc : g.IsCycle) (hgp : (#g.support).Prime) (hg : g ∈ G) :
    IsMultiplyPreprimitive G α (#g.supportᶜ + 1) := by
  classical
  obtain hk | hk := Nat.eq_zero_or_pos #g.supportᶜ
  · rwa [hk, zero_add, is_one_preprimitive_iff]
  obtain ⟨m, hm⟩ : ∃ m, #g.supportᶜ = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
  have hcard := (card_compl_add_card g.support).trans Nat.card_eq_fintype_card.symm
  have hp2 := hgp.two_le
  rw [hm]
  refine hG.isMultiplyPreprimitive (s := (g.support : Set α)ᶜ) ?_ (by omega) ?_
  · rw [← coe_compl, Set.ncard_coe_finset, hm]
  · -- The subgroup fixing the complement of the support is transitive on a set of prime size.
    have := isPretransitive_of_isCycle_mem hgc hg
    apply IsPreprimitive.of_prime_card
    convert hgp using 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff]

open Polynomial Finset in
open MulAction Equiv Pointwise in
open MulAction Equiv Equiv.Perm Finset Subgroup in
open scoped commutatorElement in
/-- The Frattini step: if `x ∈ G` preserves the support of a cycle `g ∈ G` of prime length, then
`x` can be corrected by an element of `G` supported on the support of `g` so that it normalizes
`⟨g⟩`. The subgroup of `G` supported on the support of `g` has `⟨g⟩` as a Sylow subgroup. -/
theorem sch_exists_eqOn_compl_support_mul_mul_inv_mem_zpowers {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {g x : Perm α}
    (hgc : g.IsCycle) (hgp : (#g.support).Prime) (hg : g ∈ G) (hx : x ∈ G)
    (hxs : ∀ z, x z ∈ g.support ↔ z ∈ g.support) :
    ∃ n ∈ G, (∀ z ∉ g.support, n z = x z) ∧ n * g * n⁻¹ ∈ zpowers g := by
  have := Fact.mk hgp
  -- The elements of `G` supported on the support of `g`.
  let F : Subgroup (Perm α) := G ⊓ (ofSubtype : Perm {z // z ∈ g.support} →* Perm α).range
  have hmemF : ∀ σ ∈ G, (∀ z, σ z ≠ z → z ∈ g.support) → σ ∈ F := fun σ hσ hsupp ↦
    ⟨hσ, mem_range_ofSubtype_iff.2 fun z hz ↦ hsupp z (mem_support.1 hz)⟩
  have hgF : g ∈ F := hmemF g hg fun z hz ↦ mem_support.2 hz
  have hg'F : x * g * x⁻¹ ∈ F := by
    refine hmemF _ (mul_mem (mul_mem hx hg) (inv_mem hx)) fun z hz ↦ ?_
    have h : x⁻¹ z ∈ g.support := by
      rw [mem_support]
      intro h
      apply hz
      rw [Perm.mul_apply, Perm.mul_apply, h]
      exact x.apply_symm_apply z
    simpa using (hxs _).2 h
  -- `F` embeds into the symmetric group on the support of `g`, so `p ^ 2` does not divide `|F|`.
  have hsq : ¬ (#g.support) ^ 2 ∣ Nat.card F := by
    intro h
    have hcard : Nat.card F ∣ (#g.support).factorial := by
      refine (card_dvd_of_le inf_le_right).trans (dvd_of_eq ?_)
      rw [← Nat.card_congr (MonoidHom.ofInjective ofSubtype_injective).toEquiv, Nat.card_perm,
        Nat.card_eq_fintype_card, Fintype.card_coe]
    exact sch_not_sq_dvd_factorial hgp (h.trans hcard)
  obtain ⟨y, hy⟩ := sch_exists_mul_mul_inv_mem_zpowers_of_not_sq_dvd hsq
    (g := ⟨g, hgF⟩) (h := ⟨x * g * x⁻¹, hg'F⟩) (by rw [orderOf_mk, hgc.orderOf])
    (by rw [orderOf_mk, hgc.conj.orderOf, card_support_conj])
  refine ⟨y * x, mul_mem y.2.1 hx, fun z hz ↦ ?_, ?_⟩
  · have hyz : (y : Perm α) (x z) = x z := by
      by_contra h
      exact hz ((hxs z).1 (by simpa using mem_range_ofSubtype_iff.1 y.2.2 (mem_support.2 h)))
    rw [Perm.mul_apply, hyz]
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hy
    refine mem_zpowers_iff.2 ⟨k, ?_⟩
    simpa only [Subgroup.coe_zpow, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc] using
      congrArg Subtype.val hk

open Polynomial Finset in
open MulAction Equiv Pointwise in
open MulAction Equiv Equiv.Perm Finset Subgroup in
open scoped commutatorElement in
/-- If `G` is `k`-fold transitive, where `k` is the number of fixed points of a cycle `g ∈ G` of
prime length, then every transposition of two fixed points of `g` is induced on the fixed points
of `g` by an element of `G` normalizing `⟨g⟩`. -/
theorem sch_exists_eqOn_swap_mul_mul_inv_mem_zpowers {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {g : Perm α} (hgc : g.IsCycle)
    (hgp : (#g.support).Prime) (hg : g ∈ G) (hG : IsMultiplyPretransitive G α #g.supportᶜ)
    {a b : α} (ha : a ∉ g.support) (hb : b ∉ g.support) :
    ∃ n ∈ G, (∀ z ∉ g.support, n z = swap a b z) ∧ n * g * n⁻¹ ∈ zpowers g := by
  have hswap : ∀ z ∉ g.support, swap a b z ∉ g.support := fun _ ↦ sch_swap_apply_notMem ha hb
  -- Realize the transposition on the fixed points of `g` by `k`-fold transitivity.
  let e : Fin #g.supportᶜ ↪ α :=
    g.supportᶜ.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨x, hx⟩ := exists_smul_eq G e (e.trans (swap a b).toEmbedding)
  have hxΔ : ∀ z ∉ g.support, (x : Perm α) z = swap a b z := fun z hz ↦ by
    simpa only [e, Function.Embedding.smul_apply, Function.Embedding.trans_apply,
      Function.Embedding.subtype_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
      Subgroup.smul_def, Perm.smul_def] using
      DFunLike.congr_fun hx (g.supportᶜ.equivFin ⟨z, mem_compl.2 hz⟩)
  have hxs : ∀ z, (x : Perm α) z ∈ g.support ↔ z ∈ g.support := fun z ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hz
      exact hswap z hz (hxΔ z hz ▸ h)
    · by_contra hxz
      have hw := hswap _ hxz
      have : (x : Perm α) (swap a b ((x : Perm α) z)) = (x : Perm α) z := by
        rw [hxΔ _ hw, swap_apply_self]
      exact hw (by rwa [(x : Perm α).injective this])
  obtain ⟨n, hnG, hn, hng⟩ := sch_exists_eqOn_compl_support_mul_mul_inv_mem_zpowers hgc hgp hg x.2 hxs
  exact ⟨n, hnG, fun z hz ↦ (hn z hz).trans (hxΔ z hz), hng⟩

open Polynomial Finset in
open MulAction Equiv Pointwise in
open MulAction Equiv Equiv.Perm Finset Subgroup in
open scoped commutatorElement in
/-- **Jordan's theorem for a cycle of prime length** (Wielandt, Theorem 13.9). A primitive
permutation group of degree at least `p + 3` that contains a cycle of prime length `p` contains
the alternating group. -/
theorem sch_alternatingGroup_le_of_isPreprimitive_of_isCycle_mem {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) {p : ℕ}
    (hp : p.Prime) (hp' : p + 3 ≤ Nat.card α) {g : Perm α} (hgc : g.IsCycle)
    (hgp : #g.support = p) (hg : g ∈ G) : alternatingGroup α ≤ G := by
  subst hgp
  have hcard := (card_compl_add_card g.support).trans Nat.card_eq_fintype_card.symm
  have htr : IsMultiplyPretransitive G α #g.supportᶜ := by
    have := (sch_isMultiplyPreprimitive_of_isCycle_mem hG hgc hp hg).isMultiplyPretransitive
    exact isMultiplyPretransitive_of_le (n := #g.supportᶜ + 1) (by omega)
      (by have := hp.two_le; omega)
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (by omega : 2 < #g.supportᶜ)
  rw [mem_compl] at ha hb hc
  obtain ⟨n₁, hn₁G, hn₁, hn₁g⟩ := sch_exists_eqOn_swap_mul_mul_inv_mem_zpowers hgc hp hg htr ha hb
  obtain ⟨n₂, hn₂G, hn₂, hn₂g⟩ := sch_exists_eqOn_swap_mul_mul_inv_mem_zpowers hgc hp hg htr hb hc
  have hinv : ∀ {n : Perm α} {x y : α}, (∀ z ∉ g.support, n z = swap x y z) → x ∉ g.support →
      y ∉ g.support → ∀ z ∉ g.support, n⁻¹ z = swap x y z := fun hn hx hy z hz ↦ by
    rw [Perm.inv_eq_iff_eq, hn _ (sch_swap_apply_notMem hx hy hz), swap_apply_self]
  -- The commutator `t` of `n₁⁻¹` and `n₂⁻¹` centralizes `g`, so it is a power of `g` on the
  -- support of `g`; on the fixed points of `g` it is the `3`-cycle `(a b)(b c)(a b)(b c)`.
  have htg : Commute ⁅n₁⁻¹, n₂⁻¹⁆ g :=
    sch_commute_commutatorElement_of_inv_mul_mul_mem_zpowers (x := n₁⁻¹) (y := n₂⁻¹)
      (by rwa [inv_inv]) (by rwa [inv_inv])
  obtain ⟨j, hfix, hout⟩ := sch_exists_mul_zpow_inv_apply_eq_of_commute hgc htg
  have hτ : ⁅n₁⁻¹, n₂⁻¹⁆ * (g ^ j)⁻¹ = swap c a * swap c b := by
    ext z
    by_cases hz : z ∈ g.support
    · rw [hfix z hz, Perm.mul_apply]
      have hne : ∀ d ∉ g.support, z ≠ d := fun d hd h ↦ hd (h ▸ hz)
      rw [swap_apply_of_ne_of_ne (hne c hc) (hne b hb),
        swap_apply_of_ne_of_ne (hne c hc) (hne a ha)]
    · have hperm : swap a b * swap b c * swap a b * swap b c = swap c a * swap c b := by
        rw [swap_comm a b, swap_comm b c, swap_mul_swap_mul_swap hbc.symm hac.symm, swap_comm a c]
      rw [← hperm, hout z hz, commutatorElement_def, inv_inv, inv_inv]
      simp only [Perm.mul_apply]
      have h₁ := sch_swap_apply_notMem hb hc hz
      have h₂ := sch_swap_apply_notMem ha hb h₁
      rw [hn₂ z hz, hn₁ _ h₁, hinv hn₂ hb hc _ h₂, hinv hn₁ ha hb _ (sch_swap_apply_notMem hb hc h₂)]
  refine alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
    (isThreeCycle_swap_mul_swap_same hac.symm hbc.symm hab) (hτ ▸ ?_)
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem (mul_mem (inv_mem hn₁G) (inv_mem hn₂G)) (inv_mem (inv_mem hn₁G)))
    (inv_mem (inv_mem hn₂G))) (inv_mem (zpow_mem hg j))


/-
Module M5 (`sch_real_main_inequality`, `sch_main_inequality`, `sch_centralBinom_le`,
`sch_exists_prime_mid`) is adapted from the proof of Bertrand's postulate in Mathlib,
`Mathlib/NumberTheory/Bertrand.lean`
(https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/NumberTheory/Bertrand.lean).
Copyright (c) 2020 Patrick Stevens. Authors: Patrick Stevens, Bolton Bailey.
Released under the Apache 2.0 license.
Changes:
* `sch_real_main_inequality` follows `Bertrand.real_main_inequality` (concavity of
  `log x + √(2x) log (2x) - (log 4 / 3) x`), with the extra factor `(2x)^3`, i.e. exponent
  `√(2x) + 3`, the threshold `2048` instead of `512`, and an extra concave summand `3 log (2x)`.
* `sch_main_inequality` is the natural-number form, as `bertrand_main_inequality`.
* `sch_centralBinom_le` follows `centralBinom_le_of_no_bertrand_prime`; the part bounding the
  primes up to `2m/3` is copied, and the hypothesis "no prime in `(m, 2m]`" is replaced by
  "the primes of `(m, 2m]` lie in a set `T` of at most three numbers", which adds the factor
  `(2m)^3`.
* `sch_exists_prime_mid` (a prime `p` with `n < 2p` and `p + 3 ≤ n` for `n ≥ 8`) is new; its
  small cases use a chain of primes in the style of `Nat.exists_prime_lt_and_le_two_mul`.
-/


end SchurTruncatedExponential
