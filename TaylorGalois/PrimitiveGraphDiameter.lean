import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Complements of edge-transitive graphs

If an edge-transitive graph has an edge and its complement is connected,
every two distinct nonadjacent vertices of the complement have a common
neighbor. Thus its complement has diameter at most two. Counting the first
two neighbor layers then gives the regular degree bound `card ≤ 1 + d²`.

The edge-transitivity hypothesis is expressed using actual graph
automorphisms. The counting result also applies independently to any
regular graph for which the two-step covering property is proved.
-/

noncomputable section
set_option Elab.async false

namespace TaylorGalois.PrimitiveOrbital

open Finset SimpleGraph
open scoped Classical

variable {α : Type*}

/-- Every unordered edge can be sent to any other by a graph automorphism. -/
def EdgeTransitive (H : SimpleGraph α) : Prop :=
  ∀ a b c d, H.Adj a b → H.Adj c d →
    ∃ e : H ≃g H, (e a = c ∧ e b = d) ∨ (e a = d ∧ e b = c)

theorem compl_adj_map {H : SimpleGraph α} (e : H ≃g H) {x y : α}
    (h : Hᶜ.Adj x y) : Hᶜ.Adj (e x) (e y) := by
  rcases (H.compl_adj x y).mp h with ⟨hne, hnadj⟩
  exact (H.compl_adj _ _).mpr
    ⟨fun he => hne (e.injective he), fun hh => hnadj (e.map_adj_iff.mp hh)⟩

/-- A connected complement of a nonempty edge-transitive graph has a
common neighbor for the endpoints of every original edge. -/
theorem compl_common_neighbor {H : SimpleGraph α} (hH : H ≠ ⊥)
    (htrans : EdgeTransitive H) (hconn : Hᶜ.Connected)
    {u v : α} (huv : H.Adj u v) :
    ∃ z, Hᶜ.Adj u z ∧ Hᶜ.Adj z v := by
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hH
  have hnadj : ¬ Hᶜ.Adj a b := fun h => ((H.compl_adj a b).mp h).2 hab
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist a b
  obtain ⟨x, z, y, hxz, hzy, hnxy, hxy⟩ :=
    SimpleGraph.Walk.exists_adj_adj_not_adj_ne hp
      (hconn.one_lt_dist_of_ne_of_not_adj hab.ne hnadj)
  have hHxy : H.Adj x y := by
    by_contra hn
    exact hnxy ((H.compl_adj x y).mpr ⟨hxy, hn⟩)
  obtain ⟨e, he | he⟩ := htrans x y u v hHxy huv
  · exact ⟨e z, he.1 ▸ compl_adj_map e hxz, he.2 ▸ compl_adj_map e hzy⟩
  · exact ⟨e z, he.2 ▸ (compl_adj_map e hzy).symm,
      he.1 ▸ (compl_adj_map e hxz).symm⟩

/-- The explicit two-step covering property of the connected complement. -/
theorem compl_two_step {H : SimpleGraph α} (hH : H ≠ ⊥)
    (htrans : EdgeTransitive H) (hconn : Hᶜ.Connected) (u v : α) :
    u = v ∨ Hᶜ.Adj u v ∨ ∃ z, Hᶜ.Adj u z ∧ Hᶜ.Adj z v := by
  by_cases heq : u = v
  · exact Or.inl heq
  by_cases hadj : Hᶜ.Adj u v
  · exact Or.inr (Or.inl hadj)
  have hHuv : H.Adj u v := by
    by_contra hn
    exact hadj ((H.compl_adj u v).mpr ⟨heq, hn⟩)
  exact Or.inr (Or.inr (compl_common_neighbor hH htrans hconn hHuv))

/-- Every pair in the connected complement has graph distance at most two. -/
theorem compl_dist_le_two {H : SimpleGraph α} (hH : H ≠ ⊥)
    (htrans : EdgeTransitive H) (hconn : Hᶜ.Connected) (u v : α) :
    Hᶜ.dist u v ≤ 2 := by
  rcases compl_two_step hH htrans hconn u v with rfl | hadj | ⟨z, huz, hzv⟩
  · simp
  · have h := SimpleGraph.dist_le hadj.toWalk
    simpa using h.trans (by decide : 1 ≤ 2)
  · exact (SimpleGraph.dist_le (.cons huz (.cons hzv .nil))).trans (by simp)

/-- The degree-two Moore bound, obtained by counting a vertex, its
neighbors, and its neighbors' other neighbors. -/
theorem card_le_one_add_sq_of_two_step [Fintype α] (J : SimpleGraph α)
    [J.LocallyFinite] {d : ℕ} (hreg : J.IsRegularOfDegree d)
    (hcover : ∀ u v, u = v ∨ J.Adj u v ∨ ∃ z, J.Adj u z ∧ J.Adj z v) :
    Nat.card α ≤ 1 + d ^ 2 := by
  classical
  cases isEmpty_or_nonempty α with
  | inl h => simp
  | inr h =>
    let x : α := Classical.choice h
    let N := J.neighborFinset x
    let S := N.biUnion fun y => (J.neighborFinset y).erase x
    have hsubset : (univ : Finset α) ⊆ insert x (N ∪ S) := by
      intro v hv
      rcases hcover x v with heq | hadj | ⟨z, hxz, hzv⟩
      · exact mem_insert.mpr (Or.inl heq.symm)
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl
          ((J.mem_neighborFinset x v).mpr hadj))))
      · by_cases heq : v = x
        · exact mem_insert.mpr (Or.inl heq)
        · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr
            (mem_biUnion.mpr ⟨z, (J.mem_neighborFinset x z).mpr hxz,
              mem_erase.mpr ⟨heq, (J.mem_neighborFinset z v).mpr hzv⟩⟩))))
    have hN : N.card = d := hreg x
    have hS : S.card ≤ d * (d - 1) := by
      calc
        S.card ≤ ∑ y ∈ N, ((J.neighborFinset y).erase x).card := card_biUnion_le
        _ = ∑ _y ∈ N, (d - 1) := by
          apply sum_congr rfl
          intro y hy
          have hxy : J.Adj x y := (J.mem_neighborFinset x y).mp hy
          rw [card_erase_of_mem ((J.mem_neighborFinset y x).mpr hxy.symm),
            J.card_neighborFinset_eq_degree, hreg y]
        _ = d * (d - 1) := by simp [hN]
    have hcard : Fintype.card α ≤ 1 + d + d * (d - 1) := by
      calc
        Fintype.card α = (univ : Finset α).card := card_univ.symm
        _ ≤ (insert x (N ∪ S)).card := card_le_card hsubset
        _ ≤ (N ∪ S).card + 1 := card_insert_le x (N ∪ S)
        _ ≤ N.card + S.card + 1 := Nat.add_le_add_right (card_union_le N S) 1
        _ ≤ 1 + d + d * (d - 1) := by omega
    rw [Nat.card_eq_fintype_card]
    by_cases hd : d = 0
    · simpa [hd] using hcard
    · have hsub : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
      nlinarith only [hcard, hsub]

/-- For a regular connected complement of a nonempty edge-transitive
graph, its vertex count is bounded by one plus its degree squared. -/
theorem card_le_one_add_compl_degree_sq [Fintype α] (H : SimpleGraph α)
    [Hᶜ.LocallyFinite] {d : ℕ} (hH : H ≠ ⊥) (htrans : EdgeTransitive H)
    (hconn : Hᶜ.Connected) (hreg : Hᶜ.IsRegularOfDegree d) :
    Nat.card α ≤ 1 + d ^ 2 :=
  card_le_one_add_sq_of_two_step Hᶜ hreg (compl_two_step hH htrans hconn)

end TaylorGalois.PrimitiveOrbital
