import TaylorGalois.PrimitiveOrbital
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Finite suborbits and paired orbital rows

These finite sets are defined by actual group elements, using `PairOrbit`.
The cardinalities of paired suborbits agree by double counting an orbital.
The final identity counts, for a fixed point, all distinguishers and all
points which the corresponding stabilizers can move to it.
-/

noncomputable section
set_option Elab.async false

namespace TaylorGalois.PrimitiveOrbital

open Finset MulAction SimpleGraph
open scoped Classical

variable {G α : Type*} [Group G] [MulAction G α]

theorem pairOrbit_swap_iff {a b x y : α} :
    PairOrbit G a b x y ↔ PairOrbit G b a y x := by
  constructor <;> rintro ⟨g, h₁, h₂⟩ <;> exact ⟨g, h₂, h₁⟩

theorem PairOrbit.ne {a b x y : α} (h : PairOrbit G a b x y) (hab : a ≠ b) :
    x ≠ y := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact fun he => hab (MulAction.injective g he)

variable [Fintype α]

def suborbit (G : Type*) [Group G] [MulAction G α] (z x : α) : Finset α :=
  univ.filter fun y => PairOrbit G z x z y

theorem mem_suborbit {z x y : α} :
    y ∈ suborbit G z x ↔ PairOrbit G z x z y := by
  simp [suborbit]

theorem suborbit_nonempty (z x : α) : (suborbit G z x).Nonempty :=
  ⟨x, mem_suborbit.mpr (pairOrbit_refl z x)⟩

theorem suborbit_self (z : α) : suborbit G z z = {z} := by
  ext y
  simp only [mem_suborbit, mem_singleton]
  constructor
  · rintro ⟨g, hg, hy⟩
    exact hy.symm.trans hg
  · intro hy
    subst y
    exact pairOrbit_refl z z

theorem suborbit_card_le_card_sub_one {z x : α} (hzx : z ≠ x) :
    (suborbit G z x).card ≤ Fintype.card α - 1 := by
  have hsub : suborbit G z x ⊆ univ.erase z := by
    intro y hy
    exact mem_erase.mpr ⟨((mem_suborbit.mp hy).ne hzx).symm, mem_univ y⟩
  simpa using card_le_card hsub

/-- A largest nontrivial suborbit also bounds the singleton diagonal rows. -/
theorem exists_largest_suborbit {a b : α} (hab : a ≠ b) :
    ∃ c d : α, c ≠ d ∧ ∀ z x : α, (suborbit G z x).card ≤ (suborbit G c d).card := by
  let T := (univ : Finset (α × α)).filter fun p => p.1 ≠ p.2
  have hT : T.Nonempty := ⟨(a, b), by simp [T, hab]⟩
  obtain ⟨⟨c, d⟩, hcd, hmax⟩ :=
    exists_max_image T (fun p => (suborbit G p.1 p.2).card) hT
  refine ⟨c, d, (mem_filter.mp hcd).2, ?_⟩
  intro z x
  by_cases hzx : z = x
  · subst x
    simpa only [suborbit_self, card_singleton] using
      Nat.succ_le_iff.mpr (suborbit_nonempty (G := G) c d).card_pos
  · exact hmax (z, x) (by simp [T, hzx])

def orbitalRow (G : Type*) [Group G] [MulAction G α] (a b x : α) : Finset α :=
  univ.filter fun y => PairOrbit G a b x y

theorem mem_orbitalRow {a b x y : α} :
    y ∈ orbitalRow G a b x ↔ PairOrbit G a b x y := by
  simp [orbitalRow]

theorem card_orbitalRow [IsPretransitive G α] (a b x : α) :
    (orbitalRow G a b x).card = (suborbit G a b).card := by
  obtain ⟨g, rfl⟩ := exists_smul_eq G a x
  symm
  apply card_bij (fun y _ => g • y)
  · intro y hy
    exact mem_orbitalRow.mpr ((pairOrbit_smul_right g a b a y).mpr
      (mem_suborbit.mp hy))
  · intro y hy z hz he
    exact MulAction.injective g he
  · intro y hy
    refine ⟨g⁻¹ • y, ?_, by simp⟩
    apply mem_suborbit.mpr
    apply (pairOrbit_smul_right g a b a (g⁻¹ • y)).mp
    simpa using mem_orbitalRow.mp hy

/-- Paired suborbits have equal sizes; this uses only transitivity and
finite double counting, with no assumption that the acting group is finite. -/
theorem card_suborbit_paired [IsPretransitive G α] (a b : α) :
    (suborbit G a b).card = (suborbit G b a).card := by
  have heq : (∑ x, (orbitalRow G a b x).card) =
      ∑ y, (orbitalRow G b a y).card := by
    simp only [orbitalRow, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro x hx
    rw [pairOrbit_swap_iff (a := a) (b := b) (x := x) (y := y)]
  simp_rw [card_orbitalRow] at heq
  simp only [sum_const, card_univ, smul_eq_mul] at heq
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  exact Nat.eq_of_mul_eq_mul_left hn heq

theorem sum_distinguishers_eq_complement_rows (x : α) :
    (∑ y, (distinguishers G x y).card) =
      ∑ z, ((univ : Finset α).filter fun y => ¬ PairOrbit G z x z y).card := by
  simp only [distinguishers, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro y hy
  rw [pairOrbit_swap_iff (a := x) (b := z) (x := y) (y := z)]

/-- Each ordered pair is counted exactly once, either as distinguished
or as belonging to the relevant stabilizer orbit. -/
theorem sum_distinguishers_add_suborbits (x : α) :
    (∑ y, (distinguishers G x y).card) + (∑ z, (suborbit G z x).card) =
      Fintype.card α * Fintype.card α := by
  rw [sum_distinguishers_eq_complement_rows, ← sum_add_distrib]
  have heq (z : α) :
      ((univ : Finset α).filter fun y => ¬ PairOrbit G z x z y).card +
          (suborbit G z x).card = Fintype.card α := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset α))
      (fun y => PairOrbit G z x z y)
    simpa only [suborbit, card_univ, Nat.add_comm] using h
  simp_rw [heq]
  simp

/-- A uniform bound on distinguishing numbers bounds the complement
of a largest suborbit. -/
theorem card_le_largest_suborbit_add {r D : ℕ} (x : α)
    (hr : ∀ z y : α, (suborbit G z y).card ≤ r)
    (hD : ∀ y, (distinguishers G x y).card ≤ D) :
    Fintype.card α ≤ r + D := by
  have hs := sum_distinguishers_add_suborbits (G := G) x
  have h₁ : (∑ y, (distinguishers G x y).card) ≤ Fintype.card α * D := by
    simpa using sum_le_sum (fun y (_ : y ∈ (univ : Finset α)) => hD y)
  have h₂ : (∑ z, (suborbit G z x).card) ≤ Fintype.card α * r := by
    simpa using sum_le_sum (fun z (_ : z ∈ (univ : Finset α)) => hr z x)
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hmul : Fintype.card α * Fintype.card α ≤ Fintype.card α * (r + D) := by
    nlinarith only [hs, h₁, h₂]
  exact Nat.le_of_mul_le_mul_left hmul hn

end TaylorGalois.PrimitiveOrbital
