import TaylorGalois.PrescribeMain
import Mathlib.FieldTheory.Galois.Infinite

/-!
# A direct initial transposition

Taking the second coefficient to be `1 / (4 k²)` gives a quadratic
whose discriminant differs from `k² - 1` by a rational square.
A nontrivial conjugation exchanges its two roots while fixing every
old label. This avoids searching for the initial splitting field.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset Specialization Equiv

variable {a : ℕ → ℚ} {k : ℕ}

private theorem sq_sub_one_non_square (hk : 3 ≤ k) :
    ¬ IsSquare ((k : ℚ) ^ 2 - 1) := by
  have h₁ : 1 ≤ k ^ 2 := by nlinarith
  rw [show (k : ℚ) ^ 2 - 1 = ((k ^ 2 - 1 : ℕ) : ℚ) by rw [Nat.cast_sub h₁]; push_cast; rfl,
    Rat.isSquare_natCast_iff]
  rintro ⟨m, hm⟩
  have he : k ^ 2 = m * m + 1 := by omega
  have hmk : m < k := by nlinarith
  nlinarith [Nat.mul_le_mul hmk hmk]

private def quadraticEq (k : ℕ) (z : Qbar) : Prop :=
  z ^ 2 + 4 * (k : Qbar) ^ 2 * z + 4 * (k : Qbar) ^ 2 = 0

private theorem quadraticEq_of_root (ha : a 0 = 1) (hb : a 1 = 1)
    (hk : 3 ≤ k) (ht : a 2 = (4 * (k : ℚ) ^ 2)⁻¹) {x : Qbar}
    (hx : Root (segment a 0 2) x) : quadraticEq k x := by
  have hk' : (k : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  norm_num [Root, segment, sum_range_succ, ← C_mul_X_pow_eq_monomial, ha, hb, ht] at hx
  unfold quadraticEq
  field_simp at hx
  linear_combination hx

private theorem old_fixed (ha : a 0 = 1) (hb : a 1 = 1)
    (φ : AutQ) (x : Qbar) (hx : Root (oldProduct a 1) x) : φ x = x := by
  norm_num [Root, oldProduct, prod_range_succ, segment, sum_range_succ,
    ← C_mul_X_pow_eq_monomial, ha, hb] at hx
  rcases hx with h | h
  · have he : x = -1 := by linear_combination h
    rw [he, map_neg, map_one]
  · rw [h, map_zero]

private theorem quadraticEq.move (hk : 3 ≤ k) {x : Qbar} (hx : quadraticEq k x) :
    ∃ φ : AutQ, φ x ≠ x := by
  by_contra! h
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr h
  have hr : r ^ 2 + 4 * (k : ℚ) ^ 2 * r + 4 * (k : ℚ) ^ 2 = 0 := by
    apply (algebraMap ℚ Qbar).injective
    simp only [map_zero, map_add, map_mul, map_pow, map_ofNat, map_natCast]
    exact hx
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply sq_sub_one_non_square hk
  refine ⟨(r + 2 * (k : ℚ) ^ 2) / (2 * k), ?_⟩
  field_simp
  linear_combination -hr

private theorem quadraticEq.map {x : Qbar} (hx : quadraticEq k x) (φ : AutQ) :
    quadraticEq k (φ x) := by
  unfold quadraticEq at *
  simpa only [map_zero, map_add, map_mul, map_pow, map_ofNat, map_natCast] using congrArg φ hx

private theorem quadraticEq.sum {x y : Qbar} (hx : quadraticEq k x)
    (hy : quadraticEq k y) (hne : x ≠ y) : x + y + 4 * (k : Qbar) ^ 2 = 0 := by
  unfold quadraticEq at *
  apply (mul_eq_zero.mp (show (x - y) * (x + y + 4 * (k : Qbar) ^ 2) = 0 by
    linear_combination hx - hy)).resolve_left
  exact sub_ne_zero.mpr hne

private theorem quadraticEq.swap (hk : 3 ≤ k) {x y : Qbar} (hx : quadraticEq k x)
    (hy : quadraticEq k y) : ∃ φ : AutQ, ∀ z : Qbar, quadraticEq k z → φ z = Equiv.swap x y z := by
  by_cases he : x = y
  · subst y
    exact ⟨AlgEquiv.refl, by simp⟩
  obtain ⟨φ, hφ⟩ := hx.move hk
  have hxy := hx.sum hy he
  have h₁ : φ x = y := by
    linear_combination (hx.map φ).sum hx hφ - hxy
  have h₂ : φ y = x := by
    have hh : φ y ≠ y := fun h => he (φ.injective (h₁.trans h.symm))
    linear_combination (hy.map φ).sum hy hh - hxy
  refine ⟨φ, ?_⟩
  intro z hz
  by_cases hxz : z = x
  · rw [hxz, h₁, Equiv.swap_apply_left]
  have hyz : z = y := by linear_combination hz.sum hx hxz - hxy
  rw [hyz, h₂, Equiv.swap_apply_right]

/-- The second coefficient admits the required transpositions without
a specialization search. All older roots lie in the ground field. -/
theorem swaps_two {a : ℕ → ℚ} {k : ℕ} (ha : a 0 = 1) (hb : a 1 = 1)
    (hk : 3 ≤ k) (ht : a 2 = (4 * (k : ℚ) ^ 2)⁻¹) : SwapsAt a 1 0 := by
  intro i x y hx hy
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hr {z : Qbar} (hz : active a 1 0 (some 0) z) : quadraticEq k z :=
    quadraticEq_of_root ha hb hk ht hz.1
  obtain ⟨φ, hφ⟩ := quadraticEq.swap hk (hr hx) (hr hy)
  refine ⟨φ, ?_⟩
  rintro (_ | j) z hz
  · exact old_fixed ha hb φ z hz
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [if_pos rfl]
    exact hφ z (hr hz)

end TaylorGalois.Prescription.Effective
