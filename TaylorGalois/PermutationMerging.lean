import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cycle lengths under an equivariant reduction map

If a finite permutation semiconjugates to a map on residue labels, every
cycle length upstairs is the corresponding period downstairs multiplied
by a positive integer bounded by the size of the reduction fiber.
This includes fixed points and repeated residue labels.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv Function Finset
open scoped Classical

variable {α β : Type*} [Fintype α]

/-- The orbit-length assertion in Bary-Soroker--Koukoulopoulos--Kozma,
Claim 11.4, for an arbitrary equivariant finite set of labels. -/
theorem period_multiplier (σ : Perm α) (g : β → β) (r : α → β)
    (h : Semiconj r σ g) (a : α) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Nat.card {x : α // r x = r a} ∧
      minimalPeriod σ a = minimalPeriod g (r a) * m := by
  have hpos : 0 < minimalPeriod σ a :=
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts a)
  have hper := (isPeriodicPt_minimalPeriod σ a).map h
  have hdpos : 0 < minimalPeriod g (r a) := hper.minimalPeriod_pos hpos
  obtain ⟨m,hm⟩ := isPeriodicPt_iff_minimalPeriod_dvd.mp hper
  have hmpos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hpos)
  let j : Fin m → {x : α // r x = r a} := fun i =>
    ⟨σ^[minimalPeriod g (r a) * i.val] a, by
      rw [h.iterate_right]
      exact (isPeriodicPt_minimalPeriod g (r a)).mul_const i.val⟩
  have hinj : Injective j := by
    intro i i' hij
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_left hdpos
    apply iterate_injOn_Iio_minimalPeriod
      (f := (σ : α → α)) (x := a)
    · change minimalPeriod g (r a) * i.val < minimalPeriod σ a
      rw [hm]
      exact Nat.mul_lt_mul_of_pos_left i.isLt hdpos
    · change minimalPeriod g (r a) * i'.val < minimalPeriod σ a
      rw [hm]
      exact Nat.mul_lt_mul_of_pos_left i'.isLt hdpos
    · exact congrArg Subtype.val hij
  refine ⟨m,hmpos,?_,hm⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
    Fintype.card_le_of_injective j hinj

/-- In particular, a uniform bound on fiber sizes bounds each multiplier. -/
theorem period_multiplier_of_fiber_bound (σ : Perm α) (g : β → β) (r : α → β)
    (h : Semiconj r σ g) {M : ℕ}
    (hM : ∀ y : β, Nat.card {x : α // r x = y} ≤ M) (a : α) :
    ∃ m : ℕ, 0 < m ∧ m ≤ M ∧
      minimalPeriod σ a = minimalPeriod g (r a) * m := by
  obtain ⟨m,hm,hcard,he⟩ := period_multiplier σ g r h a
  exact ⟨m,hm,hcard.trans (hM (r a)),he⟩

end TaylorGalois.PermutationMerging
