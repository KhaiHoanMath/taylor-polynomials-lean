import TaylorGalois.PrimitiveOrbital

/-!
# Graphs invariant under primitive actions

A nonempty orbital graph of a primitive action is connected. We also
record preservation of the ordinary graph distance by the action.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PrimitiveOrbital
open Finset MulAction SimpleGraph
open scoped Classical Pointwise

variable {G α : Type*} [Group G] [MulAction G α]

def invariantAut (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    (g : G) : H ≃g H where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := fun {x y} => hH g x y

theorem invariant_reachable (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    (g : G) (x y : α) : H.Reachable (g • x) (g • y) ↔ H.Reachable x y :=
  (invariantAut H hH g).reachable_iff

theorem invariant_reachable_isBlock (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    (x : α) : IsBlock G {y | H.Reachable x y} := by
  apply isBlock_iff_smul_eq_of_mem.mpr
  intro g y hxy hxgy
  have hxgx : H.Reachable x (g • x) :=
    hxgy.trans ((invariant_reachable H hH g x y).mpr hxy).symm
  ext z
  constructor
  · rintro ⟨u, hxu, rfl⟩
    exact hxgx.trans ((invariant_reachable H hH g x u).mpr hxu)
  · intro hxz
    refine ⟨g⁻¹ • z, ?_, by simp⟩
    have h : H.Reachable (g • x) z := hxgx.symm.trans hxz
    simpa using (invariant_reachable H hH g⁻¹ (g • x) z).mpr h

theorem invariant_connected_of_primitive [IsPreprimitive G α]
    (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    {a b : α} (hab : H.Adj a b) : H.Connected := by
  have ha : {y | H.Reachable a y} = Set.univ := by
    rcases (invariant_reachable_isBlock H hH a).subsingleton_or_eq_univ with h|h
    · exact False.elim (hab.ne (h (SimpleGraph.Reachable.refl a) hab.reachable))
    · exact h
  letI : Nonempty α := ⟨a⟩
  refine ⟨?_⟩
  intro x y
  have hx : H.Reachable a x := (show x ∈ {y | H.Reachable a y} from ha.symm ▸ Set.mem_univ x)
  have hy : H.Reachable a y := (show y ∈ {y | H.Reachable a y} from ha.symm ▸ Set.mem_univ y)
  exact hx.symm.trans hy

theorem orbitalGraph_connected [IsPreprimitive G α] {a b : α} (hab : a ≠ b) :
    (orbitalGraph G a b).Connected :=
  invariant_connected_of_primitive _ (orbitalGraph_smul a b) (orbitalGraph_adj a b hab)

theorem invariant_dist (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    (hconn : H.Connected) (g : G) (x y : α) :
    H.dist (g • x) (g • y) = H.dist x y := by
  have upper (g : G) (x y : α) : H.dist (g • x) (g • y) ≤ H.dist x y := by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    have h := H.dist_le (p.map (invariantAut H hH g).toHom)
    change H.dist (g • x) (g • y) ≤ (p.map (invariantAut H hH g).toHom).length at h
    simpa only [SimpleGraph.Walk.length_map, hp] using h
  exact le_antisymm (upper g x y) (by simpa using upper g⁻¹ (g • x) (g • y))

theorem orbital_dist (a b : α) (hconn : (orbitalGraph G a b).Connected)
    (g : G) (x y : α) :
    (orbitalGraph G a b).dist (g • x) (g • y) = (orbitalGraph G a b).dist x y :=
  invariant_dist _ (orbitalGraph_smul a b) hconn g x y

theorem distinguishers_card_le_walk [Fintype α] {a b x y : α}
    (p : (orbitalGraph G a b).Walk x y) :
    (distinguishers G x y).card ≤ p.length * (distinguishers G a b).card := by
  induction p with
  | nil => simp [distinguishers_self]
  | @cons x y z h p ih =>
    calc
      _ ≤ (distinguishers G x y).card + (distinguishers G y z).card :=
        card_distinguishers_triangle x y z
      _ ≤ (distinguishers G a b).card + p.length * (distinguishers G a b).card := by
        rw [card_distinguishers_of_adj h]
        exact Nat.add_le_add_left ih _
      _ = _ := by simp [Nat.add_mul, Nat.add_comm]

theorem distinguishers_card_le_dist [Fintype α] {a b x y : α}
    (hxy : (orbitalGraph G a b).Reachable x y) :
    (distinguishers G x y).card ≤
      (orbitalGraph G a b).dist x y * (distinguishers G a b).card := by
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
  simpa only [hp] using distinguishers_card_le_walk p

end TaylorGalois.PrimitiveOrbital
