import TaylorGalois.CatalanReduction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The archimedean bound for the Catalan reciprocal

An elementary form of the Eneström–Kakeya argument gives the sharp
coefficient-ratio bound of §5. The proof uses only a triangle inequality
applied to the product of the reciprocal by `X - t`.
-/

open Polynomial

namespace TaylorGalois.Catalan
noncomputable section

private def remainderTerm (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  z^(n+1) - (z - t) * (Q ℂ n).eval z - (t : ℂ) * c n

private theorem remainder_succ (n : ℕ) (z : ℂ) (t : ℝ) :
    remainderTerm (n+1) z t =
    z * (remainderTerm n z t + ((t * (c n : ℝ) - (c (n+1) : ℝ) : ℝ) : ℂ)) := by
  unfold remainderTerm
  rw [Q_succ, eval_add, eval_mul, eval_X, eval_natCast, pow_succ _ (n+1)]
  push_cast
  ring

private theorem remainder_bound (n : ℕ) (z : ℂ) (t : ℝ)
    (hz : t ≤ ‖z‖) (ht : ∀ j < n, (c (j+1) : ℝ) ≤ t * (c j : ℝ)) :
    ‖remainderTerm n z t‖ + ‖z‖ * (c n : ℝ) ≤ ‖z‖^(n+1) := by
  induction n with
  | zero =>
    have hzero : remainderTerm 0 z t = 0 := by simp [remainderTerm]
    simp [hzero]
  | succ n ih =>
    have h := ih fun j hj ↦ ht j (by omega)
    let b := t * (c n : ℝ) - (c (n+1) : ℝ)
    have hb : 0 ≤ b := sub_nonneg.mpr (ht n (by omega))
    have hc : ‖remainderTerm n z t + (b : ℂ)‖ ≤ ‖remainderTerm n z t‖ + b := by
      simpa only [Complex.norm_of_nonneg hb] using
        norm_add_le (remainderTerm n z t) (b : ℂ)
    rw [remainder_succ, norm_mul, ← mul_add, pow_succ _ (n+1), mul_comm _ ‖z‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
    unfold b at hc
    linarith [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) (c n))]

/-- A coefficient-ratio majorant is a root bound. -/
theorem root_bound_of_ratios (n : ℕ) (z : ℂ) (hr : (Q ℂ n).IsRoot z) (t : ℝ)
    (ht0 : 0 ≤ t) (ht : ∀ j < n, (c (j+1) : ℝ) ≤ t * (c j : ℝ)) : ‖z‖ ≤ t := by
  by_contra! h
  have hd := remainder_bound n z t h.le ht
  have he : z^(n+1) = remainderTerm n z t + (t : ℂ)*c n := by
    rw [remainderTerm, show (Q ℂ n).eval z = 0 from hr]
    ring
  have hb := norm_add_le (remainderTerm n z t) ((t : ℂ)*c n)
  rw [← he, norm_pow, norm_mul, Complex.norm_of_nonneg ht0, Complex.norm_natCast] at hb
  have hc : 0 < (c n : ℝ) := by exact_mod_cast c_pos n
  linarith [mul_lt_mul_of_pos_right h hc]

/-- The exact coefficient-ratio bound for nonconstant sections. -/
theorem root_bound {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hr : (Q ℂ n).IsRoot z) :
    ‖z‖ ≤ 4 - 6 / ((n : ℝ) + 1) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  apply root_bound_of_ratios n z hr
  · apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    linarith
  intro j hj
  have he : ((j : ℝ) + 2) * c (j+1) = 2 * (2 * (j : ℝ) + 1) * c j := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ℝ) (succ_mul_c_succ j)
  have hle : (j : ℝ) + 2 ≤ (n : ℝ) + 1 := by
    have hle' : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j+1 ≤ n from hj)
    linarith
  calc
    (c (j+1) : ℝ) = (4 - 6 / ((j : ℝ) + 2)) * c j := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hle) _)
      (Nat.cast_nonneg _)

theorem norm_lt_four {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hr : (Q ℂ n).IsRoot z) :
    ‖z‖ < 4 :=
  (root_bound hn hr).trans_lt (sub_lt_self _ (by positivity))

end
end TaylorGalois.Catalan
