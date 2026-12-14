import TaylorGalois.PrimitiveInvariantGraph

/-!
# Counting edges distinguished by a vertex

For a connected invariant graph, a shortest-path predecessor of each
nonroot vertex gives a distinct edge whose endpoints the root
distinguishes. Double counting these edges is the elementary lower
bound behind the orbital support argument.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PrimitiveOrbital
open Finset MulAction SimpleGraph
open scoped Classical Pointwise

variable {G α : Type*} [Group G] [MulAction G α] [Fintype α]

def distinguishedEdges (G : Type*) [Group G] [MulAction G α]
    (H : SimpleGraph α) (z : α) : Finset (α × α) :=
  univ.filter fun e => H.Adj e.1 e.2 ∧ z ∈ distinguishers G e.1 e.2

theorem exists_distance_predecessor (H : SimpleGraph α) (hconn : H.Connected)
    (z v : α) (hv : v ≠ z) :
    ∃ u, H.Adj v u ∧ H.dist u z + 1 = H.dist v z := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v z
  cases p with
  | nil => exact False.elim (hv rfl)
  | @cons v u z hadj p =>
    refine ⟨u, hadj, ?_⟩
    have h₁ := H.dist_le p
    have h₂ : H.dist v z ≤ 1 + H.dist u z := by
      have ht := hconn.dist_triangle (u := v) (v := u) (w := z)
      simpa only [H.dist_eq_one_iff_adj.mpr hadj] using ht
    simp only [Walk.length_cons] at hp
    omega

theorem distinguishedEdges_card_lower (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    (hconn : H.Connected) (z : α) :
    Fintype.card α - 1 ≤ (distinguishedEdges G H z).card := by
  let V := {v : α // v ≠ z}
  have hp (v : V) := exists_distance_predecessor H hconn z v.val v.property
  choose pred hadj hdist using hp
  have he (v : V) : (v.val, pred v) ∈ distinguishedEdges G H z := by
    simp only [distinguishedEdges, mem_filter, mem_univ, true_and]
    refine ⟨hadj v, mem_distinguishers.mpr ?_⟩
    rintro ⟨g, hv, hz⟩
    have heq := invariant_dist H hH hconn g v.val z
    rw [hv, hz] at heq
    have := hdist v
    omega
  have hc := Finset.card_le_card_of_injOn (s := (univ : Finset V)) (fun v : V => (v.val, pred v))
    (fun v _ => he v) (fun v _ w _ h => Subtype.ext (Prod.mk.inj h).1)
  simpa only [card_univ, V, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] using hc

theorem sum_distinguishedEdges (H : SimpleGraph α) :
    ∑ z, (distinguishedEdges G H z).card =
      ∑ x, ∑ y, if H.Adj x y then (distinguishers G x y).card else 0 := by
  simp only [distinguishedEdges, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : H.Adj x y
  · simp [hxy, ← Finset.sum_filter]
  · simp [hxy]

theorem invariant_regular_of_transitive [IsPretransitive G α]
    (H : SimpleGraph α)
    (hH : ∀ (g : G) (x y : α), H.Adj (g • x) (g • y) ↔ H.Adj x y)
    (a x : α) : H.degree x = H.degree a := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G a x
  exact (invariantAut H hH g).degree_eq a

/-- For an orbital graph, its valency times its distinguishing number
is at least the number of vertices minus one. -/
theorem orbital_degree_mul_distinguishers [IsPreprimitive G α]
    {a b : α} (hab : a ≠ b) :
    Fintype.card α - 1 ≤
      (orbitalGraph G a b).degree a * (distinguishers G a b).card := by
  let H := orbitalGraph G a b
  have hconn : H.Connected := orbitalGraph_connected hab
  have hsum : Fintype.card α * (Fintype.card α - 1) ≤
      ∑ z, (distinguishedEdges G H z).card := by
    simpa only [sum_const, card_univ, smul_eq_mul] using
      Finset.sum_le_sum (fun z (_ : z ∈ (univ : Finset α)) =>
        distinguishedEdges_card_lower H (orbitalGraph_smul a b) hconn z)
  rw [sum_distinguishedEdges] at hsum
  have heq (x : α) :
      (∑ y, if H.Adj x y then (distinguishers G x y).card else 0) =
        H.degree a * (distinguishers G a b).card := by
    calc
      _ = ∑ y ∈ H.neighborFinset x, (distinguishers G a b).card := by
        have hs : H.neighborFinset x = univ.filter (H.Adj x) := by ext y; simp
        rw [hs, sum_filter]
        apply sum_congr rfl
        intro y hy
        split_ifs with h
        · exact card_distinguishers_of_adj h
        · rfl
      _ = H.degree x * (distinguishers G a b).card := by simp
      _ = _ := by rw [invariant_regular_of_transitive H (orbitalGraph_smul a b) a x]
  simp_rw [heq] at hsum
  simp only [sum_const, card_univ, smul_eq_mul] at hsum
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  exact Nat.le_of_mul_le_mul_left hsum hn

end TaylorGalois.PrimitiveOrbital
