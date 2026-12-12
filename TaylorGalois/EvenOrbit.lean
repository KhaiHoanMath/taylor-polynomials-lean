import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# A transitive cyclic action in even degree

A permutation having a single orbit on a nonempty even number of letters
is odd. This excludes an irreducible good reduction for an alternating
Galois group whenever the Frobenius action is known.
-/

open Equiv.Perm

namespace TaylorGalois

theorem not_alternating_of_even_orbit {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (he : Even (Nat.card α)) (hn : 2 ≤ Nat.card α)
    (ht : ∀ i j : α, ∃ m : ℕ, (σ ^ m) i = j) :
    σ ∉ alternatingGroup α := by
  have : Nontrivial α := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
    exact hn
  have hm (x : α) : σ x ≠ x := by
    intro hx
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨m,hm⟩ := ht x y
    exact hy (hm.symm.trans (Function.IsFixedPt.perm_pow hx m))
  obtain ⟨a⟩ := Nontrivial.to_nonempty (α := α)
  have hc : σ.IsCycle := by
    refine ⟨a,hm a,?_⟩
    intro y _
    obtain ⟨m,hm⟩ := ht a y
    exact ⟨(m : ℤ),by rw [zpow_natCast,hm]⟩
  have hs : σ.support = Finset.univ := by
    ext x
    simp [hm]
  rw [mem_alternatingGroup, hc.sign, hs, Finset.card_univ, ← Nat.card_eq_fintype_card,
    he.neg_one_pow]
  norm_num

end TaylorGalois
