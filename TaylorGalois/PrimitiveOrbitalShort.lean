import TaylorGalois.PrimitiveSuborbits
import TaylorGalois.PrimitiveGraphDiameter
import TaylorGalois.PrimitiveInvariantGraph

/-!
# The diameter-at-most-two branch of the primitive support bound

A largest nontrivial suborbit has size `r`. Double counting gives
`n - r ≤ 2 D` when every pair is at distance at most two in the chosen
orbital graph. If the largest orbital's symmetrization is not complete,
its connected complement has degree at most `n - 1 - r`, and the Moore
bound proves `n ≤ 4 D²`. If it is complete, failure of double transitivity
makes the two paired rows disjoint, so `2 r = n - 1` and the same bound
follows. Every group-theoretic hypothesis is about the actual action.
-/

noncomputable section
set_option Elab.async false

namespace TaylorGalois.PrimitiveOrbital

open Finset MulAction SimpleGraph
open scoped Classical

variable {G α : Type*} [Group G] [MulAction G α]

theorem orbitalGraph_edgeTransitive (a b : α) : EdgeTransitive (orbitalGraph G a b) := by
  intro u v x y huv hxy
  rcases huv.2 with huv | huv <;> rcases hxy.2 with hxy | hxy
  · obtain ⟨g, hg₁, hg₂⟩ := huv.symm.trans hxy
    exact ⟨orbitalAut a b g, Or.inl ⟨hg₁, hg₂⟩⟩
  · obtain ⟨g, hg₁, hg₂⟩ := huv.symm.trans hxy
    exact ⟨orbitalAut a b g, Or.inr ⟨hg₁, hg₂⟩⟩
  · obtain ⟨g, hg₁, hg₂⟩ := huv.symm.trans hxy
    exact ⟨orbitalAut a b g, Or.inr ⟨hg₂, hg₁⟩⟩
  · obtain ⟨g, hg₁, hg₂⟩ := huv.symm.trans hxy
    exact ⟨orbitalAut a b g, Or.inl ⟨hg₂, hg₁⟩⟩

theorem orbitalGraph_compl_smul (a b : α) (g : G) (x y : α) :
    (orbitalGraph G a b)ᶜ.Adj (g • x) (g • y) ↔
      (orbitalGraph G a b)ᶜ.Adj x y := by
  simp only [SimpleGraph.compl_adj, ne_eq, smul_left_cancel_iff, orbitalGraph_smul]

theorem is_two_pretransitive_of_full_orbital {a b : α}
    (hfull : ∀ x y : α, x ≠ y → PairOrbit G a b x y) :
    IsMultiplyPretransitive G α 2 := by
  apply is_two_pretransitive_iff.mpr
  intro u v x y huv hxy
  exact (hfull u v huv).symm.trans (hfull x y hxy)

variable [Fintype α]

theorem orbitalRow_disjoint_of_complete
    (hntwo : ¬ IsMultiplyPretransitive G α 2) {a b : α}
    (htop : orbitalGraph G a b = ⊤) :
    Disjoint (orbitalRow G a b a) (orbitalRow G b a a) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have hswap : PairOrbit G a b b a :=
    (mem_orbitalRow.mp hz).trans (mem_orbitalRow.mp hz').symm
  apply hntwo
  apply is_two_pretransitive_of_full_orbital (a := a) (b := b)
  intro x y hxy
  have hadj : (orbitalGraph G a b).Adj x y := by
    rw [htop]
    exact hxy
  rcases hadj.2 with h | h
  · exact h
  · exact hswap.trans (pairOrbit_swap_iff.mp h)

theorem orbital_neighborFinset_eq_union {a b : α} (hab : a ≠ b) :
    (orbitalGraph G a b).neighborFinset a =
      orbitalRow G a b a ∪ orbitalRow G b a a := by
  ext y
  simp only [mem_neighborFinset, mem_union, mem_orbitalRow]
  constructor
  · intro h
    rcases h.2 with h | h
    · exact Or.inl h
    · exact Or.inr (pairOrbit_swap_iff.mp h)
  · rintro (h | h)
    · exact ⟨h.ne hab, Or.inl h⟩
    · exact ⟨h.ne hab.symm, Or.inr (pairOrbit_swap_iff.mp h)⟩

/-- A complete symmetrized orbital in a transitive but not doubly
transitive action consists of two disjoint equally sized paired rows. -/
theorem twice_suborbit_of_complete [IsPretransitive G α]
    (hntwo : ¬ IsMultiplyPretransitive G α 2) {a b : α} (hab : a ≠ b)
    (htop : orbitalGraph G a b = ⊤) :
    2 * (suborbit G a b).card = Fintype.card α - 1 := by
  have hc := congrArg Finset.card (orbital_neighborFinset_eq_union (G := G) hab)
  rw [card_union_of_disjoint (orbitalRow_disjoint_of_complete hntwo htop),
    card_orbitalRow, card_orbitalRow, ← card_suborbit_paired a b] at hc
  have hneighbors : (orbitalGraph G a b).neighborFinset a = univ.erase a := by
    ext y
    simp only [mem_neighborFinset, mem_erase, mem_univ, and_true]
    rw [htop]
    exact ne_comm
  rw [hneighbors, card_erase_of_mem (mem_univ a), card_univ] at hc
  simpa only [two_mul] using hc.symm

/-- The short-diameter branch of the elementary primitive-group bound. -/
theorem orbital_short_distinguishers_square [IsPreprimitive G α]
    (hntwo : ¬ IsMultiplyPretransitive G α 2) {a b : α} (hab : a ≠ b)
    (hdiam : ∀ x y : α, (orbitalGraph G a b).dist x y ≤ 2) :
    Nat.card α ≤ 4 * (distinguishers G a b).card ^ 2 := by
  let D := (distinguishers G a b).card
  have hupper (x y : α) : (distinguishers G x y).card ≤ 2 * D :=
    (distinguishers_card_le_dist ((orbitalGraph_connected hab) x y)).trans
      (Nat.mul_le_mul_right D (hdiam x y))
  obtain ⟨c, d, hcd, hmax⟩ := exists_largest_suborbit (G := G) hab
  let r := (suborbit G c d).card
  let H := orbitalGraph G c d
  have hr : r ≤ Fintype.card α - 1 := suborbit_card_le_card_sub_one hcd
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hnr : Fintype.card α ≤ r + 2 * D :=
    card_le_largest_suborbit_add a hmax (hupper a)
  have hD : 1 ≤ D := by omega
  rw [Nat.card_eq_fintype_card]
  change Fintype.card α ≤ 4 * D ^ 2
  by_cases htop : H = ⊤
  · have hpaired : 2 * r = Fintype.card α - 1 :=
      twice_suborbit_of_complete hntwo hcd htop
    have hlinear : Fintype.card α ≤ 4 * D := by omega
    nlinarith only [hlinear, hD]
  · have hH : H ≠ ⊥ := ne_bot_iff_exists_adj.mpr
      ⟨c, d, orbitalGraph_adj c d hcd⟩
    have hJ : Hᶜ ≠ ⊥ := by simpa using htop
    obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hJ
    have hinv := orbitalGraph_compl_smul (G := G) c d
    have hconn : Hᶜ.Connected := invariant_connected_of_primitive Hᶜ hinv huv
    have hreg : Hᶜ.IsRegularOfDegree (Hᶜ.degree c) := by
      intro x
      obtain ⟨g, rfl⟩ := exists_smul_eq G c x
      exact (invariantAut Hᶜ hinv g).degree_eq c
    have hmoore := card_le_one_add_compl_degree_sq H hH
      (orbitalGraph_edgeTransitive c d) hconn hreg
    rw [Nat.card_eq_fintype_card] at hmoore
    have hrdegree : r ≤ H.degree c := by
      apply card_le_card
      intro y hy
      apply (H.mem_neighborFinset c y).mpr
      have h := mem_suborbit.mp hy
      exact ⟨h.ne hcd, Or.inl h⟩
    have hdegcompl : Hᶜ.degree c = Fintype.card α - 1 - H.degree c :=
      H.degree_compl c
    have hdegree : Hᶜ.degree c + 1 ≤ 2 * D := by omega
    have hsq := Nat.pow_le_pow_left hdegree 2
    nlinarith only [hmoore, hsq, Nat.zero_le (Hᶜ.degree c)]

end TaylorGalois.PrimitiveOrbital
