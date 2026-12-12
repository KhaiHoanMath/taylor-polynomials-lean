import TaylorGalois.PrescribePoly

/-!
# Rational rows for the finite Morse tests

The recurrence starts with zero and appends one coefficient at each step.
It computes both collections of polynomials required at a stage.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Specialization TaylorGalois.Hutchinson.Morse

def revP (a : ℕ → ℚ) (r : ℕ) : ℕ → ℚ[X]
  | 0 => rat 0
  | n + 1 => times (plus (revP a r n) (rat (a (r+n)))) (mono 1 1)

def oldPoly (a : ℕ → ℚ) (d : ℕ) (i : Fin d) : ℚ[X] :=
  plus (revP a i.val (d-i.val)) (rat (a d))

def nextPoly (a : ℕ → ℚ) (d : ℕ) (i : Fin d) : ℚ[X] :=
  revP a i.val (d+1-i.val)

theorem map_revP (a : ℕ → ℚ) (r n : ℕ) :
    (revP a r n).map (algebraMap ℚ ℂ) = reversal a r n := by
  induction n with
  | zero => simp [revP, reversal]
  | succ n ih => simp [revP, reversal, ih]

theorem map_oldPoly (a : ℕ → ℚ) (d : ℕ) (i : Fin d) :
    (oldPoly a d i).map (algebraMap ℚ ℂ) = old a d i + C (a d : ℂ) := by
  simp [oldPoly, old, map_revP]

theorem map_nextPoly (a : ℕ → ℚ) (d : ℕ) (i : Fin d) :
    (nextPoly a d i).map (algebraMap ℚ ℂ) = nextRow a d i :=
  map_revP a _ _

abbrev Labels (d : ℕ) := (i : Fin d) → Fin (d-i.val) → Qbar

/-- Each old row has the specified number of roots, globally distinct.
For the next rows we list critical points with globally distinct values. -/
def MorseLabels (a : ℕ → ℚ) (d : ℕ) (x y : Labels d) : Prop :=
  ((∀ i j, Root (oldPoly a d i) (x i j)) ∧
    (∀ i j i' j', x i j = x i' j' → i=i' ∧ j.val=j'.val)) ∧
  ((∀ i j, Root (nextPoly a d i).derivative (y i j)) ∧
    (∀ i j i' j', aeval (y i j) (nextPoly a d i) = aeval (y i' j') (nextPoly a d i') →
      i=i' ∧ j.val=j'.val))

end TaylorGalois.Prescription.Effective
