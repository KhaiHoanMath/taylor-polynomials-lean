import TaylorGalois.AutomaticUniversalDecision
import TaylorGalois.AutomaticUniversal
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exact automatic-frequency examples

The certificate examples cover positive mixing, genuine periodicity,
transient states, and multiple absorbing classes. Their arithmetic is
checked by Lean's kernel using `decide +kernel`. The final computations exercise
the total search-and-decision algorithm on a constant automaton and a
nonconstant binary last-digit automaton.
-/

open Filter Topology Matrix

namespace TaylorGalois.Automatic.Examples

def averageMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 1/2; 1/2, 1/2]

example : checkProjection averageMatrix 1 averageMatrix (1/2) = true := by decide +kernel

def swapMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, 0]

/-- A period-two chain has a certified subsequence even though its full
sequence of powers does not converge. -/
example : checkProjection swapMatrix 2 1 (1/2) = true := by decide +kernel

def transientMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 1/2; 0, 1]
def absorbingProjection : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 1]

example : checkProjection transientMatrix 2 absorbingProjection (1/2) = true := by decide +kernel

def twoClasses : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 0, 1, 0; 1/4, 1/4, 1/2]

def twoClassesProjection : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 0, 0; 0, 1, 0; 1/2, 1/2, 0]

/-- Two recurrent classes are permitted; the limiting rows need not agree. -/
example : checkProjection twoClasses 2 twoClassesProjection (1/2) = true := by decide +kernel

/-- An invalid projection is rejected by exact rational arithmetic. -/
example : checkProjection swapMatrix 1 1 (1/2) = false := by decide +kernel

def oneStateStep (_ : Fin 1) (_ : ℕ) : Fin 1 := 0

def parityStep (_ : Fin 2) (d : ℕ) : Fin 2 := ⟨d % 2, Nat.mod_lt _ (by decide +kernel)⟩

/-- The binary last-digit automaton is a nonconstant automatic output. -/
noncomputable def parityDigits : Frequency.DigitSystem 2 (Fin 2) where
  read n := ⟨n % 2, Nat.mod_lt _ (by decide +kernel)⟩
  step := parityStep
  output i := i.val
  reachable i := ⟨i.val, Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  append a d _ := by
    apply Fin.ext
    simp [parityStep, Nat.add_mod]
  bounded i := by
    constructor
    · exact Nat.cast_nonneg _
    · exact_mod_cast (show i.val ≤ 1 by omega)

example : Tendsto (Frequency.mean parityDigits.stream) atTop (𝓝 (1/2 : ℝ)) := by
  have hc : ProjectionCertificate parityDigits.transitionQ 1 averageMatrix (1/2) := by
    decide +kernel
  have hv : ∀ i, parityDigits.output i = ((fun i : Fin 2 => (i.val : ℚ)) i : ℝ) := by
    intro i
    simp [parityDigits]
  have ht := (parityDigits.rational_projection_criterion (by decide +kernel) hc
    (fun i => (i.val : ℚ)) hv (1/2)).mpr (by decide +kernel)
  norm_num at ht
  exact ht

/-- A one-state digit system with rational output `1/3`. -/
noncomputable def oneThird : Frequency.DigitSystem 2 (Fin 1) where
  read _ := 0
  step := oneStateStep
  output _ := 1/3
  reachable i := ⟨0, Subsingleton.elim _ _⟩
  append _ _ _ := rfl
  bounded _ := by constructor <;> norm_num

example : Tendsto (Frequency.mean oneThird.stream) atTop (𝓝 (1/3 : ℝ)) := by
  have hc : ProjectionCertificate oneThird.transitionQ 1 1 (1/2) := by
    decide +kernel
  have hv : ∀ i, oneThird.output i = ((fun _ : Fin 1 => (1/3 : ℚ)) i : ℝ) := by
    intro i
    norm_num [oneThird]
  have ht := (oneThird.rational_projection_criterion (by decide +kernel) hc
    (fun _ => 1/3) hv (1/3)).mpr (by intro i; simp)
  norm_num at ht
  exact ht

#eval frequencyResult 2 oneStateStep (fun _ => 1/3) 0 (by decide +kernel)
#eval frequencyResult 2 parityStep (fun i => (i.val : ℚ)) 0 (by decide +kernel)

end TaylorGalois.Automatic.Examples
