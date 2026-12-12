import TaylorGalois.PermutationMarggraff
import Mathlib.Tactic.Group
import Mathlib.Tactic.Nontriviality

/-!
# The short-cycle criterion

The lemmas use subgroups of the full permutation group and mathlib's support,
sign and alternating group. The cycle length need not be prime.
-/

open Equiv Equiv.Perm MulAction
open scoped Pointwise

namespace TaylorGalois

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

private theorem conjugate_mem_of_high_transitivity {σ : Perm α} (hσ : σ ∈ G)
    (ht : IsMultiplyPretransitive G α σ.support.card) (τ : Perm α) :
    τ * σ * τ⁻¹ ∈ G := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card σ.support = σ.support.card from
    Fintype.card_coe _)
  let i : Fin σ.support.card ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨u,hu⟩ := isMultiplyPretransitive_iff.mp ht i (i.trans τ.toEmbedding)
  have he (x : α) (hx : x ∈ σ.support) : (u : Perm α) x = τ x := by
    have hj : i (e ⟨x,hx⟩) = x := by simp [i]
    have hs := DFunLike.congr_fun hu (e ⟨x,hx⟩)
    change (u : Perm α) (i _) = τ (i _) at hs
    rwa [hj] at hs
  have hdisj : Perm.Disjoint (τ⁻¹ * u.val) σ := by
    intro x
    by_cases hx : σ x = x
    · exact Or.inr hx
    · left
      rw [Perm.mul_apply, he x (mem_support.mpr hx)]
      exact τ.symm_apply_apply x
  have hconj : τ * σ * τ⁻¹ = u.val * σ * u.val⁻¹ := by
    calc
      _ = τ * (σ * (τ⁻¹ * u.val)) * u.val⁻¹ := by group
      _ = _ := by rw [← hdisj.commute.eq]; group
  rw [hconj]
  exact G.mul_mem (G.mul_mem u.prop hσ) (G.inv_mem u.prop)

/-- The short-cycle lemma of Section 3. Marggraff gives enough transitivity
to realize a conjugate in which one moved letter changes. The quotient
of the cycles is then a three-cycle. -/
theorem alternating_of_short_cycle
    (hG : IsPreprimitive G α) {σ : Perm α} (hσ : σ ∈ G) (hc : σ.IsCycle)
    (hshort : 2 * σ.support.card ≤ Nat.card α) :
    alternatingGroup α ≤ G := by
  let F : Set α := {x | σ x = x}
  have hsum : F.ncard + σ.support.card = Nat.card α := by
    have he : Fᶜ = (σ.support : Set α) := by ext; simp [F]
    rw [← Set.ncard_coe_finset, ← he, Set.ncard_add_ncard_compl]
  have hmin := hc.two_le_card_support
  have hm : IsMultiplyPretransitive G α (F.ncard + 1) :=
    marggraff hG (g := ⟨σ,hσ⟩) hc rfl
  have ht : IsMultiplyPretransitive G α σ.support.card :=
    isMultiplyPretransitive_of_le (n := F.ncard + 1) (by omega) (by omega)
  obtain ⟨a,ha⟩ := hc.nonempty_support
  obtain ⟨b,hb⟩ := ((Set.ncard_pos).mp (show 0 < F.ncard from by omega))
  have hba : b ≠ a := fun he ↦ mem_support.mp ha (he ▸ hb)
  have hba' : b ≠ σ a := fun he ↦ hba (σ.injective ((show σ b = b from hb).trans he))
  have hτ := conjugate_mem_of_high_transitivity hσ ht (swap a b)
  have hmem := G.mul_mem hσ (G.inv_mem hτ)
  have heq : σ * (swap a b * σ * (swap a b)⁻¹)⁻¹ = swap b (σ a) * swap b a := by
    calc
      _ = (σ * swap a b) * σ⁻¹ * swap a b := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv, swap_inv]; group
      _ = _ := by
        rw [mul_swap_eq_swap_mul σ a b, show σ b = b from hb, mul_inv_cancel_right,
          swap_comm (σ a) b, swap_comm a b]
  rw [heq] at hmem
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG
    (isThreeCycle_swap_mul_swap_same hba' hba (mem_support.mp ha)) hmem

/-- A subgroup containing the alternating group and an odd element is full. -/
theorem symmetric_of_alternating_of_odd (ha : alternatingGroup α ≤ G)
    {σ : Perm α} (hσ : σ ∈ G) (hs : sign σ = -1) : G = ⊤ := by
  nontriviality α
  have hd := Subgroup.index_dvd_of_le ha
  rw [alternatingGroup.index_eq_two] at hd
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd with h | h
  · exact Subgroup.index_eq_one.mp h
  · rw [eq_alternatingGroup_of_index_eq_two h, mem_alternatingGroup, hs] at hσ
    norm_num at hσ

/-- The final permutation step for the Catalan sections in large degree. -/
theorem symmetric_of_short_even_cycle
    (hG : IsPreprimitive G α) {σ : Perm α} (hσ : σ ∈ G) (hc : σ.IsCycle)
    (hshort : 2 * σ.support.card ≤ Nat.card α) (he : Even σ.support.card) :
    G = ⊤ := by
  apply symmetric_of_alternating_of_odd (alternating_of_short_cycle hG hσ hc hshort) hσ
  rw [hc.sign, he.neg_one_pow]

/-- A transitive action containing a cycle with exactly one fixed point
is primitive. A block size would have to divide two successive integers. -/
theorem primitive_of_one_fixed_cycle [IsPretransitive G α]
    {σ : Perm α} (hσ : σ ∈ G) (hc : σ.IsCycle)
    (hn : σ.support.card + 1 = Nat.card α) :
    IsPreprimitive G α where
  isTrivialBlock_of_isBlock := by
    intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl Set.subsingleton_empty
    by_cases hu : B = Set.univ
    · exact Or.inr hu
    have hle := le_of_not_gt (fun h ↦ hu (hB.eq_univ_of_card_lt h))
    have heq : {x : α | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = σ.support.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_support]
      rfl
    have hd := block_dvd_cycle (g := (⟨σ,hσ⟩ : G)) hc hB hne
      (by have := hc.two_le_card_support; omega)
    rw [heq] at hd
    have h1 := Nat.dvd_sub (hB.ncard_dvd_card hne) hd
    rw [← hn, Nat.add_sub_cancel_left] at h1
    exact Or.inl (B.ncard_le_one_iff_subsingleton.mp (Nat.eq_one_of_dvd_one h1).le)

/-- A unique two-cycle with all other cycles odd gives a transposition
in the subgroup. The exponent is the product of the odd cycle lengths. -/
theorem exists_swap_of_one_quadratic {σ : Perm α} (hσ : σ ∈ G)
    {r : Multiset ℕ} (he : σ.cycleType = {2} + r)
    (ho : ∀ d ∈ r, Odd d) : ∃ τ ∈ G, τ.IsSwap := by
  obtain ⟨τ,v,rfl,hd,hc,hs⟩ := mem_cycleType_iff.mp
    (show 2 ∈ σ.cycleType from by rw [he]; simp)
  rw [hd.cycleType_mul, hc.cycleType, hs, add_right_inj] at he
  have hp : Odd r.prod := by
    clear he
    induction r using Multiset.induction_on with
    | empty => simp
    | cons a r ih =>
      rw [Multiset.prod_cons]
      exact (ho a (by simp)).mul (ih (fun b hb ↦ ho b (by simp [hb])))
  have hv : v ^ r.prod = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, he, Multiset.lcm_dvd]
    exact fun _ hm ↦ Multiset.dvd_prod hm
  have hτ : τ ^ r.prod = τ := by
    have h2 : τ ^ 2 = 1 := by rw [← hs, ← hc.orderOf, pow_orderOf_eq_one]
    obtain ⟨k,hk⟩ := hp
    rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul]
  have hpow := G.pow_mem hσ r.prod
  rw [hd.commute.mul_pow, hv, hτ, mul_one] at hpow
  exact ⟨τ,hpow,card_support_eq_two.mp hs⟩

/-- Section 5, small Catalan degrees. Mathlib omits the linear factors in
cycle types, so the extra fixed points need no entries in the second list. -/
theorem symmetric_of_catalan_cycle_types [IsPretransitive G α]
    {σ τ : Perm α} (hσ : σ ∈ G) (hτ : τ ∈ G)
    (hs : σ.cycleType = {Nat.card α - 1})
    {r : Multiset ℕ} (ht : τ.cycleType = {2} + r) (ho : ∀ d ∈ r, Odd d) :
    G = ⊤ := by
  have hc : σ.IsCycle := card_cycleType_eq_one.mp (by rw [hs]; simp)
  rw [hc.cycleType, Multiset.singleton_inj] at hs
  have hG := primitive_of_one_fixed_cycle hσ hc (by have := hc.two_le_card_support; omega)
  obtain ⟨v,hv,hswap⟩ := exists_swap_of_one_quadratic hτ ht ho
  exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hG v hswap hv


/-- Numerical consequences of Müller's Theorem 3.3 used in Section 3.
This is an explicit hypothesis. Its proof by classification of primitive
permutation groups is outside this development. -/
def MullerAlternatives (G : Subgroup (Perm α)) : Prop :=
  IsPreprimitive G α → ¬ alternatingGroup α ≤ G →
    ∀ (g : G) (s : Set α), (toPerm g).IsCycleOn s → (toPerm g).IsCycleOn sᶜ →
      sᶜ.ncard ≤ s.ncard → 0 < sᶜ.ncard →
        Nat.card α ≤ 25 ∨ sᶜ.ncard * sᶜ.ncard ≤ Nat.card α ∨ sᶜ.ncard = s.ncard ∨
          ∃ r : ℕ, 2 ≤ r ∧ r * r = Nat.card α ∧ r ∣ s.ncard

/-- The two-cycle criterion after separating the imported classification
from the elementary group argument. Strict square inequalities replace
the square root in the paper. -/
theorem alternating_of_two_cycles [IsPretransitive G α]
    (classification : MullerAlternatives G) (hn : 25 < Nat.card α)
    {J : Set ℕ} (hne : J.Nonempty)
    (hJ : ∀ j ∈ J, Nat.card α < 2 * j ∧ Nat.card α < (Nat.card α - j) * (Nat.card α - j))
    (cycles : ∀ j ∈ J, ∃ (g : G) (s : Set α), s.ncard = j ∧
        (toPerm g).IsCycleOn s ∧ (toPerm g).IsCycleOn sᶜ)
    (avoid : ∀ m r : ℕ, 2 ≤ m → m ≤ r → m * r = Nat.card α →
      ∃ j ∈ J, ¬ m ∣ j ∧ ¬ r ∣ j) : alternatingGroup α ≤ G := by
  have hprim : IsPreprimitive G α := by
    apply primitive_of_two_cycles
    intro m r hm hmr heq
    obtain ⟨j,hj,hmj,hrj⟩ := avoid m r hm hmr heq
    obtain ⟨g,s,hs,h₁,h₂⟩ := cycles j hj
    have hlt := (hJ j hj).1
    exact ⟨g,s,(Set.ncard_pos).mp (by omega),h₁,h₂,hs.symm ▸ hmj,hs.symm ▸ hrj⟩
  by_contra hnot
  have hsq : ∀ j ∈ J, ∃ r : ℕ, 2 ≤ r ∧ r * r = Nat.card α ∧ r ∣ j := by
    intro j hj
    obtain ⟨g,s,rfl,h₁,h₂⟩ := cycles j hj
    obtain ⟨hl,hk⟩ := hJ _ hj
    have hsum := Set.ncard_add_ncard_compl s
    rw [show Nat.card α - s.ncard = sᶜ.ncard from by omega] at hk
    have hpos : 0 < sᶜ.ncard := by
      by_contra! h
      rw [show sᶜ.ncard = 0 from by omega, Nat.zero_mul] at hk
      omega
    rcases classification hprim hnot g s h₁ h₂ (by omega) hpos with he | he | he | he
    · omega
    · omega
    · omega
    · exact he
  obtain ⟨j,hj⟩ := hne
  obtain ⟨r,hr,he,_⟩ := hsq j hj
  obtain ⟨k,hk,hnd,_⟩ := avoid r r hr le_rfl he
  obtain ⟨t,_,ht,hd⟩ := hsq k hk
  have hrt : r = t := by
    apply le_antisymm
    · by_contra! h
      exact (Nat.mul_self_lt_mul_self h).ne (ht.trans he.symm)
    · by_contra! h
      exact (Nat.mul_self_lt_mul_self h).ne (he.trans ht.symm)
  exact hnd (hrt.symm ▸ hd)


private theorem extract_coprime_cycle {σ : Perm α} (hσ : σ ∈ G)
    {k j : ℕ} (he : σ.cycleType = {k} + {j}) (hcop : k.Coprime j) :
    ∃ τ ∈ G, τ.IsCycle ∧ τ.support.card = k := by
  obtain ⟨τ,v,rfl,hd,hc,hs⟩ := mem_cycleType_iff.mp
    (show k ∈ σ.cycleType from by rw [he]; simp)
  rw [hd.cycleType_mul, hc.cycleType, hs, add_right_inj] at he
  have hv : v ^ j = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, he, Multiset.lcm_dvd]
    simp
  have hpow := G.pow_mem hσ j
  rw [hd.commute.mul_pow, hv, mul_one] at hpow
  have hc' : (τ ^ j).IsCycle := hc.pow_iff.mpr (by rw [hc.orderOf,hs]; exact hcop.symm)
  refine ⟨τ ^ j, hpow, hc', ?_⟩
  rw [hc.support_pow_eq_iff.mpr (fun h ↦ hc'.ne_one (orderOf_dvd_iff_pow_eq_one.mp h)),hs]

/-- A classification-free special case of the two-cycle criterion.
A single permutation with coprime unequal cycle lengths, both at least two,
already suffices in a transitive group. -/
theorem alternating_of_coprime_two_cycles [IsPretransitive G α]
    {σ : Perm α} (hσ : σ ∈ G) {k j : ℕ} (he : σ.cycleType = {k} + {j})
    (hcop : k.Coprime j) (hlt : k < j) (hn : k + j = Nat.card α) :
    alternatingGroup α ≤ G := by
  obtain ⟨τ,hτ,hc,hs⟩ := extract_coprime_cycle hσ he hcop
  obtain ⟨v,hv,hv',hvj⟩ := extract_coprime_cycle hσ (he.trans (add_comm _ _)) hcop.symm
  refine alternating_of_short_cycle ?_ hτ hc (by omega)
  refine { toIsPretransitive := inferInstance, isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl Set.subsingleton_empty
  by_cases hu : B = Set.univ
  · exact Or.inr hu
  have hle := le_of_not_gt (fun h ↦ hu (hB.eq_univ_of_card_lt h))
  have heq : {x : α | (⟨v,hv⟩ : G) • x ≠ x}.ncard = j := by
    rw [← hvj, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_support]
    rfl
  have hd := block_dvd_cycle (g := (⟨v,hv⟩ : G)) hv' hB hne (by omega)
  rw [heq] at hd
  have hd' := Nat.dvd_sub (hB.ncard_dvd_card hne) hd
  rw [← hn,Nat.add_sub_cancel] at hd'
  exact Or.inl (B.ncard_le_one_iff_subsingleton.mp
    (Nat.eq_one_of_dvd_coprimes hcop hd' hd).le)

end TaylorGalois
