import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Set.Card

/-! # The cycle supplied by a cyclic action with one nontrivial orbit -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open MulAction Subgroup Equiv Set
open scoped Classical Pointwise

theorem exists_cycle_of_cyclic_action
    {G X : Type*} [Group G] [MulAction G X] [IsCyclic G]
    [Fintype X] [DecidableEq X] (x : X)
    (hlarge : 1 < (orbit G x).ncard)
    (hfix : ∀ g : G, ∀ y ∉ orbit G x, g • y = y) :
    ∃ g : G, (toPermHom G X g).IsCycle ∧
      (toPermHom G X g).support = (orbit G x).toFinset ∧
      (toPermHom G X g).support.card = (orbit G x).ncard := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  let τ := toPermHom G X g
  have hsame (y : X) : τ.SameCycle x y ↔ y ∈ orbit G x := by
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨g^z,?_⟩
      change toPermHom G X (g^z) x = y
      rw [map_zpow]
      exact hz
    · rintro ⟨a,rfl⟩
      obtain ⟨z,hz⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
      refine ⟨z,?_⟩
      change (toPermHom G X g ^ z) x = a • x
      rw [← map_zpow,hz]
      rfl
  have hx : τ x ≠ x := by
    intro hfixed
    have hsub : orbit G x ⊆ ({x} : Set X) := by
      intro y hy
      obtain ⟨z,hz⟩ := (hsame y).mpr hy
      have he := Perm.zpow_apply_eq_self_of_apply_eq_self hfixed z
      rw [he] at hz
      exact Set.mem_singleton_iff.mpr hz.symm
    have hle : (orbit G x).ncard ≤ 1 := by simpa using Set.ncard_le_ncard hsub
    omega
  have hmove (y : X) : τ y ≠ y ↔ y ∈ orbit G x := by
    constructor
    · intro hy
      by_contra hn
      exact hy (hfix g y hn)
    · intro hy hfixed
      obtain ⟨z,hz⟩ := (hsame y).mpr hy
      have he := Perm.zpow_apply_eq_self_of_apply_eq_self hfixed z
      have hxy : x = y := (τ^z).injective (hz.trans he.symm)
      apply hx
      rw [hxy]
      exact hfixed
  have hcycle : τ.IsCycle := (Perm.isCycle_iff_sameCycle hx).mpr
    (fun {y} => (hsame y).trans (hmove y).symm)
  have hsupport : τ.support = (orbit G x).toFinset := by
    ext y
    simpa only [Perm.mem_support,Set.mem_toFinset] using hmove y
  refine ⟨g,hcycle,hsupport,?_⟩
  rw [hsupport,← Set.ncard_eq_toFinset_card']

end TaylorGalois.Mittag
