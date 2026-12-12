import TaylorGalois.CentralSmall
import TaylorGalois.CatalanReduction
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Small reciprocal Catalan sections

The first three degrees can be settled directly. For the quadratic and
cubic we use irreducible reductions at 3 and 2, respectively, and compute
the exact discriminants in characteristic zero.
-/

namespace TaylorGalois.Catalan

open Polynomial TaylorGalois.Central
open scoped Classical

private theorem small_of_reduction {n p : ℕ} [Fact p.Prime] (hl : 1 ≤ n) (hu : n ≤ 3)
    (h : ∀ x, ¬ (Q (ZMod p) n).IsRoot x) : Irreducible (Q ℚ n) := by
  rw [← map_Q (Int.castRingHom ℚ)]
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Q_monic (R := ℤ) n).1.isPrimitive).mp ?_
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) (Q ℤ n)
    (Q_monic n).1 ?_
  rw [map_Q]
  exact irreducible_of_degree_le_three_of_not_isRoot (p := Q (ZMod p) n)
    (by rw [(Q_monic n).2]; exact Finset.mem_Icc.mpr ⟨hl,hu⟩) h

theorem irreducible_Q_small {n : ℕ} (hl : 1 ≤ n) (hu : n ≤ 3) :
    Irreducible (Q ℚ n) := by
  interval_cases n
  · apply irreducible_of_degree_eq_one
    rw [degree_eq_natDegree (Q_monic 1).1.ne_zero, (Q_monic 1).2, Nat.cast_one]
  · apply small_of_reduction (n := 2) (p := 3) (by decide) (by decide)
    intro x
    rw [Q_succ 1, Q_succ 0, Q_zero]
    simp only [IsRoot, eval_add, eval_mul, eval_one, eval_X, eval_natCast]
    fin_cases x <;> decide
  · apply small_of_reduction (n := 3) (p := 2) (by decide) (by decide)
    intro x
    rw [Q_succ 2, Q_succ 1, Q_succ 0, Q_zero]
    simp only [IsRoot, eval_add, eval_mul, eval_one, eval_X, eval_natCast]
    fin_cases x <;> decide

private theorem coeff_small {n j : ℕ} (h : j ≤ n) :
    (Q ℚ n).coeff j = c (n-j) := by
  simpa only [Nat.sub_sub_self h] using coeff_Q (R := ℚ) (Nat.sub_le n j)

theorem discr_Q_two : (Q ℚ 2).discr = -7 := by
  rw [discr_of_degree_eq_two (f := Q ℚ 2) (by
    rw [degree_eq_natDegree (Q_monic 2).1.ne_zero, (Q_monic 2).2, Nat.cast_two]),
    coeff_small (n := 2) (j := 0) (by decide), coeff_small (n := 2) (j := 1) (by decide),
    coeff_small (n := 2) (j := 2) (by decide)]
  norm_num [show c 2 = 2 by decide]

theorem discr_Q_three : (Q ℚ 3).discr = -543 := by
  rw [discr_of_degree_eq_three (f := Q ℚ 3) (by
    rw [degree_eq_natDegree (Q_monic 3).1.ne_zero, (Q_monic 3).2]
    norm_num),
    coeff_small (n := 3) (j := 0) (by decide), coeff_small (n := 3) (j := 1) (by decide),
    coeff_small (n := 3) (j := 2) (by decide), coeff_small (n := 3) (j := 3) (by decide)]
  norm_num [show c 2 = 2 by decide, show c 3 = 5 by decide]

/-- Unconditional symmetric-group result in the first three degrees. -/
theorem symmetric_Q_small {n : ℕ} (hl : 1 ≤ n) (hu : n ≤ 3) :
    image (Q ℚ n) = ⊤ := by
  have hi := irreducible_Q_small hl hu
  apply image_eq_top_small hi hi.separable (by rwa [(Q_monic n).2])
  intro hn ha
  rw [(Q_monic n).2] at hn
  subst n
  have h := (image_le_alt_iff _ hi.separable hi.natDegree_pos).mp ha
  rw [discr_Q_three] at h
  obtain ⟨x,hx⟩ := h
  nlinarith [sq_nonneg x]

end TaylorGalois.Catalan
