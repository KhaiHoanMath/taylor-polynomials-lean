import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-!
# Cycles and blocks

The two divisibility alternatives refer to the size and the number of actual blocks,
without assuming an abstract obstruction on cycle lengths.
-/

open MulAction Subgroup Set
open scoped Pointwise

namespace TaylorGalois

variable {G α : Type*} [Group G] [MulAction G α]

/-- A transitive cycle on a set gives an orbit of the generated cyclic subgroup. -/
theorem orbit_zpowers_of_isCycleOn {g : G} {s : Set α}
    (h : (toPerm g).IsCycleOn s) {x : α} (hx : x ∈ s) :
    orbit (zpowers g) x = s := by
  have h' : ((toPermHom G α) g).IsCycleOn s := h
  ext y
  rw [← h'.range_zpow hx, mem_orbit_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hz
    exact ⟨i, by rw [← map_zpow]; rfl⟩
  · rintro ⟨i, rfl⟩
    rw [← map_zpow]
    exact ⟨⟨g ^ i, Subgroup.zpow_mem _ (mem_zpowers g) i⟩, rfl⟩

/-- A block contained in a single orbit tiles that orbit by its translates.
No transitivity assumption on the ambient space is needed. -/
theorem block_mul_orbit_card {B : Set α} (h : IsBlock G B)
    {x : α} (hx : x ∈ B) (hs : B ⊆ orbit G x) :
    B.ncard * (orbit G B).ncard = (orbit G x).ncard := by
  have hb : orbit (stabilizer G B) x = B := by
    ext y
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      change g • x ∈ B
      exact (show g • B = B from hg) ▸ smul_mem_smul_set hx
    · intro hy
      obtain ⟨g, rfl⟩ := hs hy
      exact ⟨⟨g, h.smul_eq_of_mem hx hy⟩, rfl⟩
  have hrel : (stabilizer G x).relIndex (stabilizer G B) = B.ncard := by
    rw [Subgroup.relIndex, show (stabilizer G x).subgroupOf (stabilizer G B) =
      stabilizer (stabilizer G B) x from rfl, index_stabilizer, hb]
  rw [← hrel, ← index_stabilizer, ← index_stabilizer]
  exact relIndex_mul_index (h.stabilizer_le hx)

/-- Two scenarios for a block meeting a single cycle. In the first scenario
the number of distinct cyclic translates is the cycle length divided by the
block size. In the second scenario the block is fixed as a set. -/
theorem cycle_block_or {g : G} (h : (toPerm (β := α) g).IsCycle)
    {B : Set α} (hB : IsBlock (zpowers g) B)
    {x : α} (hx : x ∈ B) (hx' : g • x ≠ x) :
    let s := {y : α | g • y ≠ y}
    (B.ncard * (orbit (zpowers g) B).ncard = s.ncard) ∨
      (s ⊆ B ∧ g • B = B) := by
  intro s
  have heq : orbit (zpowers g) x = s := orbit_zpowers_of_isCycleOn h.isCycleOn hx'
  by_cases hb : B ⊆ s
  · left
    rw [← heq] at hb ⊢
    exact block_mul_orbit_card hB hx hb
  right
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hb
  have hfix : g • y = y := not_not.mp hy'
  have hstable : g • B = B := hB.smul_eq_of_mem (g := ⟨g, mem_zpowers g⟩) hy (hfix.symm ▸ hy)
  refine ⟨?_, hstable⟩
  rw [← heq]
  rintro z ⟨⟨v, hv⟩, rfl⟩
  have hmem : v ∈ stabilizer G B := (zpowers_le.mpr (show g ∈ stabilizer G B from hstable)) hv
  change v • x ∈ B
  exact (show v • B = B from hmem) ▸ smul_mem_smul_set hx

/-- Section 5, excluding smaller blocks. A cycle longer than a block has
support size divisible by the size of the block. -/
theorem block_dvd_cycle [Finite α] [IsPretransitive G α] {g : G}
    (h : (toPerm (β := α) g).IsCycle)
    {B : Set α} (hB : IsBlock G B) (hne : B.Nonempty)
    (hlt : B.ncard < {y : α | g • y ≠ y}.ncard) :
    B.ncard ∣ {y : α | g • y ≠ y}.ncard := by
  have hc := h
  obtain ⟨x,hx,_⟩ := hc
  obtain ⟨b,hb⟩ := hne
  obtain ⟨v,rfl⟩ := exists_smul_eq G b x
  have h' : IsBlock (zpowers g) (v • B) := (hB.translate v).subgroup
  rcases cycle_block_or h h' (smul_mem_smul_set hb) hx with hm | ⟨hs,_⟩
  · rw [Set.ncard_smul_set] at hm
    exact ⟨_, hm.symm⟩
  · have hu := Set.ncard_le_ncard hs
    rw [Set.ncard_smul_set] at hu
    exact (hlt.not_ge hu).elim

/-- A long prime cycle forces primitivity, as in the recognition criterion. -/
theorem primitive_of_long_prime_cycle [Finite α] [IsPretransitive G α] {g : G}
    (h : (toPerm (β := α) g).IsCycle)
    (hp : Nat.Prime {y : α | g • y ≠ y}.ncard)
    (hl : Nat.card α < 2 * {y : α | g • y ≠ y}.ncard) :
    IsPreprimitive G α where
  isTrivialBlock_of_isBlock := by
    intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl Set.subsingleton_empty
    by_cases hu : B = Set.univ
    · exact Or.inr hu
    have hle := le_of_not_gt (fun h ↦ hu (hB.eq_univ_of_card_lt h))
    have hlt : B.ncard < {y : α | g • y ≠ y}.ncard := by omega
    rcases hp.eq_one_or_self_of_dvd _ (block_dvd_cycle h hB hne hlt) with heq | heq
    · exact Or.inl (B.ncard_le_one_iff_subsingleton.mp heq.le)
    · exact (hlt.ne heq).elim

/-- A block whose translates cover the space has the usual counting identity,
even when the acting group itself is intransitive. -/
theorem block_mul_orbit_card_of_cover [Finite α]
    {B : Set α} (hB : IsBlock G B) (hc : ∀ x : α, ∃ g : G, x ∈ g • B) :
    B.ncard * (orbit G B).ncard = Nat.card α := by
  have hc' : (⋃ T ∈ orbit G B, T) = (Set.univ : Set α) := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨g,hg⟩ := hc x
    exact Set.mem_iUnion₂.mpr ⟨_, ⟨g, rfl⟩, hg⟩
  have hd : (orbit G B).PairwiseDisjoint id :=
    isBlock_iff_pairwiseDisjoint_range_smul.mp hB
  have hr (T : Set α) (hT : T ∈ orbit G B) : T.ncard = B.ncard := by
    obtain ⟨g,rfl⟩ := hT
    exact Set.ncard_smul_set g B
  rw [← Set.ncard_univ, ← hc', Set.Finite.ncard_biUnion (orbit G B).toFinite
    (fun T _ ↦ T.toFinite) hd, finsum_mem_congr rfl hr,
    finsum_mem_eq_finite_toFinset_sum _ (orbit G B).toFinite]
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← Set.ncard_eq_toFinset_card]

/-- The two-cycle obstruction in Section 3. This includes a singleton as a
possible second orbit. Here the second divisor is the number of blocks. -/
theorem two_cycle_block_or [Finite α] [IsPretransitive G α]
    {g : G} {s : Set α} (hs : s.Nonempty) (h₁ : (toPerm g).IsCycleOn s)
    (h₂ : (toPerm g).IsCycleOn sᶜ) {B : Set α} (hB : IsBlock G B)
    (hne : B.Nonempty) :
    B.ncard ∣ s.ncard ∨ (orbit G B).ncard ∣ s.ncard := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨b,hb⟩ := hne
  obtain ⟨v,rfl⟩ := exists_smul_eq G b x
  let D := v • B
  have hxD : v • b ∈ D := smul_mem_smul_set hb
  have hD : IsBlock (zpowers g) D := (hB.translate v).subgroup
  have hcard : D.ncard = B.ncard := Set.ncard_smul_set v B
  have hx' := orbit_zpowers_of_isCycleOn h₁ hx
  by_cases hsub : D ⊆ s
  · left
    rw [← hx'] at hsub ⊢
    exact ⟨_, by rw [← hcard, block_mul_orbit_card hD hxD hsub]⟩
  right
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hsub
  have hy'' := orbit_zpowers_of_isCycleOn h₂ hy'
  have hc : ∀ z : α, ∃ u : zpowers g, z ∈ u • D := by
    intro z
    by_cases hz : z ∈ s
    · rw [← hx'] at hz
      obtain ⟨u,rfl⟩ := hz
      exact ⟨u, smul_mem_smul_set hxD⟩
    · have hz' : z ∈ sᶜ := hz
      rw [← hy''] at hz'
      obtain ⟨u,rfl⟩ := hz'
      exact ⟨u, smul_mem_smul_set hy⟩
  have hm := block_mul_orbit_card_of_cover hD hc
  rw [hcard, ← hB.ncard_block_mul_ncard_orbit_eq ⟨b,hb⟩] at hm
  have horb := Nat.mul_left_cancel ((Set.ncard_pos).mpr ⟨b,hb⟩) hm
  rw [← horb, ← hx', ← index_stabilizer, ← index_stabilizer]
  exact index_dvd_of_le (hD.stabilizer_le hxD)

/-- A family of two-cycle witnesses avoiding all nontrivial divisor pairs
forces primitivity. This is the part of the two-cycle criterion preceding
Müller's classification. -/
theorem primitive_of_two_cycles [Finite α] [IsPretransitive G α]
    (witnesses : ∀ m r : ℕ, 2 ≤ m → m ≤ r → m * r = Nat.card α →
      ∃ (g : G) (s : Set α), s.Nonempty ∧ (toPerm g).IsCycleOn s ∧
        (toPerm g).IsCycleOn sᶜ ∧ ¬ m ∣ s.ncard ∧ ¬ r ∣ s.ncard) :
    IsPreprimitive G α where
  isTrivialBlock_of_isBlock := by
    intro B hB
    by_cases hsmall : B.Subsingleton
    · exact Or.inl hsmall
    right
    by_contra hu
    have hm : 2 ≤ B.ncard := by
      rw [← B.ncard_le_one_iff_subsingleton] at hsmall
      omega
    have hne : B.Nonempty := (Set.ncard_pos).mp (by omega)
    have heq := hB.ncard_block_mul_ncard_orbit_eq hne
    have hr : 2 ≤ (orbit G B).ncard := by
      have hle := le_of_not_gt (fun h ↦ hu (hB.eq_univ_of_card_lt h))
      rw [← heq] at hle
      exact (Nat.le_of_mul_le_mul_left hle (by omega))
    rcases le_total B.ncard (orbit G B).ncard with h | h
    · obtain ⟨g,s,hs,h₁,h₂,h₃,h₄⟩ := witnesses _ _ hm h heq
      exact (two_cycle_block_or hs h₁ h₂ hB hne).elim h₃ h₄
    · rw [mul_comm] at heq
      obtain ⟨g,s,hs,h₁,h₂,h₃,h₄⟩ := witnesses _ _ hr h heq
      exact (two_cycle_block_or hs h₁ h₂ hB hne).elim h₄ h₃

end TaylorGalois
