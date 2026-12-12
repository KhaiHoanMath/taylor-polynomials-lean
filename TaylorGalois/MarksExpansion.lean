import TaylorGalois.MarksBasic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Max

/-!
# Rational expansion in transitive permutation characters

Eliminate the value on a cyclic subgroup of maximal order by subtracting
a multiple of its coset character. A mark at an element of at least that
order can be positive only in the same conjugacy class of cyclic subgroups.
Thus the elimination preserves every value previously made zero.
-/

namespace TaylorGalois.Marks
open Finset Subgroup
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

/-- Constancy on conjugacy classes of cyclic subgroups. -/
def Invariant (f : G → ℚ) : Prop :=
  ∀ x y g : G, (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers y → f x = f y

private theorem expand_aux (s : Finset G) :
    (∀ x ∈ s, ∀ y ∉ s, orderOf x ≤ orderOf y) →
    ∀ f : G → ℚ, Invariant f → (∀ y ∉ s, f y = 0) →
    ∃ w : G → ℚ, ∀ x : G, f x = ∑ y : G, w y * (mark (zpowers y) x:ℚ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs f hf hz
    rcases eq_empty_or_nonempty s with rfl | hne
    · exact ⟨fun _ => 0,fun x => by simpa using hz x (notMem_empty _)⟩
    obtain ⟨x,hx,hmax⟩ := s.exists_max_image orderOf hne
    let r := f x / (mark (zpowers x) x:ℚ)
    let g := fun y => f y - r * (mark (zpowers x) y:ℚ)
    have hg : Invariant g := by
      intro u v t ht
      unfold g
      rw [hf u v t ht, mark_invariant _ u v t ht]
    have hzero : g x = 0 := by
      have hpos : (mark (zpowers x) x:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mark_self_pos x).ne'
      unfold g r
      rw [div_mul_cancel₀ _ hpos, sub_self]
    have hgz (y : G) (hy : y ∉ s.erase x) : g y = 0 := by
      by_cases he : y = x
      · exact he.symm ▸ hzero
      have hy' : y ∉ s := fun h => hy (mem_erase.mpr ⟨he,h⟩)
      by_cases hm : mark (zpowers x) y = 0
      · simp [g,hz y hy',hm]
      obtain ⟨t,ht⟩ := conjugate_of_mark_pos (Nat.pos_of_ne_zero hm) (hs x hx y hy')
      exact (hg y x t ht).trans hzero
    have hlow : ∀ u ∈ s.erase x, ∀ y ∉ s.erase x, orderOf u ≤ orderOf y := by
      intro u hu y hy
      have hu' := (mem_erase.mp hu).2
      by_cases he : y = x
      · exact he.symm ▸ hmax u hu'
      exact hs u hu' y (fun h => hy (mem_erase.mpr ⟨he,h⟩))
    obtain ⟨w,hw⟩ := ih _ (erase_ssubset hx) hlow g hg hgz
    refine ⟨fun y => w y + if y = x then r else 0,fun z => ?_⟩
    calc
      f z = g z + r * (mark (zpowers x) z:ℚ) := (sub_add_cancel _ _).symm
      _ = _ := by rw [hw]; simp [add_mul, sum_add_distrib, ite_mul]

/-- Any rational function constant on conjugacy classes of cyclic subgroups
is a rational linear combination of the transitive coset characters. -/
theorem expand (f : G → ℚ)
    (hf : ∀ x y g : G, (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers y → f x = f y) :
    ∃ w : G → ℚ, ∀ x : G, f x = ∑ y : G, w y * (mark (zpowers y) x:ℚ) :=
  expand_aux univ (by simp) f hf (by simp)

/-- The total coefficient in any such expansion is the uniform mean. -/
theorem average {f w : G → ℚ}
    (h : ∀ x : G, f x = ∑ y : G, w y * (mark (zpowers y) x:ℚ)) :
    (∑ y : G, w y) = (∑ x : G, f x) / (Fintype.card G:ℚ) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
  simp_rw [h]
  rw [sum_mul, sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, ← Nat.cast_sum, sum_mark]

end TaylorGalois.Marks
