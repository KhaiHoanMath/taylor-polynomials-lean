/-
Copyright (c) 2026 Constantin Kogler. All rights reserved.
Released under the BSD Zero Clause license (see LICENSE).
Adapted from ckkogler/odlyzko-poonen-lean, commit
e79540e23d591907eed55268f1ada10340d1de69, for Lean 4.33.1.
Original declarations and namespace are preserved.
-/
import TaylorGalois.OdlyzkoPoonen.LinearAlgebra.ConfluentVandermonde
import TaylorGalois.OdlyzkoPoonen.LinearAlgebra.SymmetricProducts
import Mathlib.Analysis.Complex.Basic

/-!
# The squared confluent determinant as a symmetric root product

Unequal pairs contribute their distance and equal pairs contribute one. The
full pair product is independent of the order of the nodes, and retains all
multiplicities of distinct roots.
-/

noncomputable section
namespace OdlyzkoPoonen
open scoped BigOperators Classical

lemma norm_det_confluentVandermonde_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [prod_symmetric_eq_lower_sq _
    (fun i j ↦ by
      by_cases h : x i = x j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), norm_sub_rev])
    (fun i ↦ by simp), det_confluentVandermonde, norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [norm_prod, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h : x j = x i
  · rw [if_neg (not_not_intro h), if_pos h.symm]
  · rw [if_pos h, if_neg (Ne.symm h)]

lemma norm_det_confluentVandermonde_sq_equiv {ι : Type*} [Fintype ι]
    {n : ℕ} (e : Fin n ≃ ι) (x : ι → ℂ) :
    ‖(confluentVandermonde (x ∘ e)).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [norm_det_confluentVandermonde_sq]
  simp only [Function.comp_apply]
  calc
    _ = ∏ i : Fin n, ∏ j : ι,
        if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖ := by
      apply Finset.prod_congr rfl
      intro i hi
      exact e.prod_comp (fun j : ι ↦ if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖)
    _ = _ := e.prod_comp (fun i : ι ↦ ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖)

end OdlyzkoPoonen
