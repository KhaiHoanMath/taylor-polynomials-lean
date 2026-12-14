import TaylorGalois.PrimitiveDistinguishedEdges
import Mathlib.Tactic.Linarith

/-!
# The long-diameter part of the primitive support estimate

Disjoint neighborhoods at distance three give Zemlyachenko's bound.
Combining it with the preceding edge count yields the square-root
lower bound for every orbital graph of diameter greater than two.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PrimitiveOrbital
open Finset MulAction SimpleGraph
open scoped Classical

variable {G α : Type*} [Group G] [MulAction G α] [Fintype α]

theorem neighbors_subset_distinguishers (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    {x w : α} (hno : ∀ u, ¬ (H.Adj x u ∧ H.Adj u w)) :
    H.neighborFinset x ∪ H.neighborFinset w ⊆ distinguishers G x w := by
  intro u hu
  apply mem_distinguishers.mpr
  rintro ⟨g, hx, hu'⟩
  rcases mem_union.mp hu with hu|hu
  · have hxu := (H.mem_neighborFinset x u).mp hu
    have hwu : H.Adj w u := by
      simpa only [hx, hu'] using (hH g x u).mpr hxu
    exact hno u ⟨hxu, hwu.symm⟩
  · have hwu := (H.mem_neighborFinset w u).mp hu
    have hxu : H.Adj x u := (hH g x u).mp (by simpa only [hx, hu'] using hwu)
    exact hno u ⟨hxu, hwu.symm⟩

theorem degree_add_degree_le_distinguishers (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    {x w : α} (hno : ∀ u, ¬ (H.Adj x u ∧ H.Adj u w)) :
    H.degree x + H.degree w ≤ (distinguishers G x w).card := by
  have hd : Disjoint (H.neighborFinset x) (H.neighborFinset w) := by
    apply Finset.disjoint_left.mpr
    intro u hx hw
    exact hno u ⟨(H.mem_neighborFinset x u).mp hx, ((H.mem_neighborFinset w u).mp hw).symm⟩
  have hc := card_le_card (neighbors_subset_distinguishers H hH hno)
  simpa only [card_union_of_disjoint hd, H.card_neighborFinset_eq_degree] using hc

theorem exists_distance_three (H : SimpleGraph α) (hconn : H.Connected)
    {x y : α} (hxy : 2 < H.dist x y) : ∃ w, H.dist x w = 3 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have htake := H.length_eq_dist_of_subwalk hp (p.isSubwalk_take 3)
  refine ⟨p.getVert 3, ?_⟩
  have hl : 3 ≤ p.length := by omega
  simpa only [Walk.take_length, Nat.min_eq_left hl] using htake.symm

theorem orbital_long_diameter_bound [IsPreprimitive G α] {a b : α}
    (hab : a ≠ b) (hlong : ∃ x y, 2 < (orbitalGraph G a b).dist x y) :
    2 * (orbitalGraph G a b).degree a ≤ 3 * (distinguishers G a b).card := by
  let H := orbitalGraph G a b
  have hconn : H.Connected := orbitalGraph_connected hab
  obtain ⟨x, y, hxy⟩ := hlong
  obtain ⟨w, hxw⟩ := exists_distance_three H hconn hxy
  have hno : ∀ u, ¬ (H.Adj x u ∧ H.Adj u w) := by
    rintro u ⟨hxu, huw⟩
    have ht := H.dist_le (Walk.cons hxu (Walk.cons huw Walk.nil))
    simp only [Walk.length_cons, Walk.length_nil] at ht
    omega
  have hlow := degree_add_degree_le_distinguishers H (orbitalGraph_smul a b) hno
  have hup := distinguishers_card_le_dist (hconn x w)
  rw [hxw] at hup
  rw [invariant_regular_of_transitive H (orbitalGraph_smul a b) a x,
    invariant_regular_of_transitive H (orbitalGraph_smul a b) a w] at hlow
  change 2 * H.degree a ≤ 3 * (distinguishers G a b).card
  omega

theorem orbital_long_distinguishers_square [IsPreprimitive G α] {a b : α}
    (hab : a ≠ b) (hlong : ∃ x y, 2 < (orbitalGraph G a b).dist x y) :
    2 * (Fintype.card α - 1) ≤ 3 * (distinguishers G a b).card ^ 2 := by
  have h₁ := orbital_degree_mul_distinguishers (G := G) hab
  have h₂ := orbital_long_diameter_bound hab hlong
  have h₃ := Nat.mul_le_mul_right (distinguishers G a b).card h₂
  nlinarith

end TaylorGalois.PrimitiveOrbital
