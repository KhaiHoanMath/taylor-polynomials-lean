import TaylorGalois.Permutation

/-!
# Counting cycles from divisibility of return times

Two disjoint orbits whose period lower bounds exhaust the degree give the
precise cycle type. The argument also counts fixed points, which are omitted
from Mathlib's cycle type.
-/

open Equiv Equiv.Perm
namespace TaylorGalois.Inertia

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Contribution to the cycle type of a single orbit of length d. -/
def part (d : ℕ) : Multiset ℕ := if 1 < d then {d} else 0

private def orbit (σ : Perm α) (x : α) : Finset α :=
  Finset.univ.filter (σ.SameCycle x)

private theorem mem_orbit {σ : Perm α} {x y : α} :
    y ∈ orbit σ x ↔ σ.SameCycle x y := by simp [orbit]

private theorem orbit_spec (σ : Perm α) (x : α) :
    (orbit σ x).card = orderOf (σ.cycleOf x) ∧
      (σ.cycleOf x).cycleType = part (orbit σ x).card := by
  by_cases hx : σ x = x
  · have he : orbit σ x = {x} := by
      ext y
      rw [mem_orbit, Finset.mem_singleton]
      exact ⟨fun h => (h.eq_of_left hx).symm, fun h => h ▸ SameCycle.refl σ y⟩
    simp [he, (cycleOf_eq_one_iff σ).mpr hx, part]
  · have he : orbit σ x = (σ.cycleOf x).support := by
      ext y
      rw [mem_orbit, mem_support_cycleOf_iff' hx]
    have hc := isCycle_cycleOf σ hx
    have h₂ := two_le_card_support_cycleOf_iff.mpr hx
    rw [he, hc.orderOf, hc.cycleType, part, if_pos (by omega)]
    exact ⟨rfl, rfl⟩

private theorem le_orbit (σ : Perm α) (x : α) {j : ℕ}
    (h : ∀ t : ℕ, (σ ^ t) x = x → j ∣ t) : j ≤ (orbit σ x).card := by
  rw [(orbit_spec σ x).1]
  exact Nat.le_of_dvd (orderOf_pos _) (h _ (by
    rw [← cycleOf_pow_apply_self, pow_orderOf_eq_one, Perm.one_apply]))

theorem cycleType_one_orbit (σ : Perm α) (x : α) {n : ℕ}
    (hn : Nat.card α ≤ n) (h : ∀ t : ℕ, (σ ^ t) x = x → n ∣ t) :
    σ.cycleType = part n := by
  have hx := le_orbit σ x h
  rw [Nat.card_eq_fintype_card] at hn
  have hu := Finset.card_le_univ (orbit σ x)
  have he : σ.cycleOf x = σ := by
    ext z
    apply SameCycle.cycleOf_apply
    rw [← mem_orbit, Finset.eq_univ_of_card _ (show (orbit σ x).card = _ by omega)]
    exact Finset.mem_univ _
  exact he ▸ (show (σ.cycleOf x).cycleType = part n from
    (orbit_spec σ x).2.trans (congrArg part (by omega)))

theorem cycleType_two_orbits (σ : Perm α) (x y : α) {j k : ℕ}
    (hn : Nat.card α ≤ j+k) (hxy : ¬σ.SameCycle x y)
    (hj : ∀ t : ℕ, (σ ^ t) x = x → j ∣ t)
    (hk : ∀ t : ℕ, (σ ^ t) y = y → k ∣ t) :
    σ.cycleType = part j + part k := by
  have hx := le_orbit σ x hj
  have hy := le_orbit σ y hk
  have hd (z : α) (hxz : σ.SameCycle x z) (hyz : σ.SameCycle y z) : False :=
    hxy (hxz.trans hyz.symm)
  have hd' : _root_.Disjoint (orbit σ x) (orbit σ y) :=
    Finset.disjoint_left.mpr fun z hxz hyz => hd z (mem_orbit.mp hxz) (mem_orbit.mp hyz)
  have hd'' : Perm.Disjoint (σ.cycleOf x) (σ.cycleOf y) := by
    intro z
    by_cases hz : σ.SameCycle x z
    · exact Or.inr (cycleOf_apply_of_not_sameCycle (hd z hz))
    exact Or.inl (cycleOf_apply_of_not_sameCycle hz)
  have he := Finset.card_union_of_disjoint hd'
  have hl := Finset.card_le_univ (orbit σ x ∪ orbit σ y)
  rw [Nat.card_eq_fintype_card] at hn
  have hu := Finset.eq_univ_of_card (orbit σ x ∪ orbit σ y) (by omega)
  have hmul : σ.cycleOf x * σ.cycleOf y = σ := by
    ext z
    have hz : z ∈ orbit σ x ∪ orbit σ y := hu.symm ▸ Finset.mem_univ z
    rw [Finset.mem_union, mem_orbit, mem_orbit] at hz
    rw [Perm.mul_apply]
    rcases hz with hz | hz
    · rw [cycleOf_apply_of_not_sameCycle (hd z hz), hz.cycleOf_apply]
    · rw [hz.cycleOf_apply, cycleOf_apply_of_not_sameCycle]
      exact fun h => hd _ h hz.apply_right
  exact (congrArg cycleType hmul).symm.trans (hd''.cycleType_mul.trans (by
    rw [(orbit_spec σ x).2, (orbit_spec σ y).2,
      show (orbit σ x).card = j by omega, show (orbit σ y).card = k by omega]))

end TaylorGalois.Inertia
