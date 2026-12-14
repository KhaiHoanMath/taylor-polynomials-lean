import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! # Kernel arithmetic for the bounded block-length range -/

namespace TaylorGalois.Factorial
open Finset

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

private def checkPowerRange (start len : ℕ) : Bool :=
  (List.range len).all fun j => decide (
    Nat.primeCounting (start+j+1)+1 ≤ start+j ∧
    4^(start+j)*(start+j).factorial < 4*3^(start+j)* 3126^((start+j)-(Nat.primeCounting (start+j+1)+1)))

private theorem checkPowerRange_sound {start len : ℕ} (h : checkPowerRange start len=true)
    {k : ℕ} (hl : start ≤ k) (hu : k < start+len) :
    Nat.primeCounting (k+1)+1 ≤ k ∧ 4^k*k.factorial < 4*3^k* 3126^(k-(Nat.primeCounting (k+1)+1)) := by
  have H := List.all_eq_true.mp h (k-start) (List.mem_range.mpr (by omega))
  simpa only [decide_eq_true_eq,Nat.add_sub_of_le hl] using H

private theorem checked_5 : checkPowerRange 5 45=true := by decide +kernel
private theorem checked_50 : checkPowerRange 50 50=true := by decide +kernel
private theorem checked_100 : checkPowerRange 100 50=true := by decide +kernel
private theorem checked_150 : checkPowerRange 150 50=true := by decide +kernel
private theorem checked_200 : checkPowerRange 200 50=true := by decide +kernel
private theorem checked_250 : checkPowerRange 250 50=true := by decide +kernel

theorem shifted_small_primeCounting_power_checked {k : ℕ} (hl : 5 ≤ k) (hu : k < 300) :
    Nat.primeCounting (k+1)+1 ≤ k ∧ 4^k*k.factorial < 4*3^k* 3126^(k-(Nat.primeCounting (k+1)+1)) := by
  by_cases h50 : k<50
  · exact checkPowerRange_sound checked_5 hl (by omega)
  by_cases h100 : k<100
  · exact checkPowerRange_sound checked_50 (by omega) (by omega)
  by_cases h150 : k<150
  · exact checkPowerRange_sound checked_100 (by omega) (by omega)
  by_cases h200 : k<200
  · exact checkPowerRange_sound checked_150 (by omega) (by omega)
  by_cases h250 : k<250
  · exact checkPowerRange_sound checked_200 (by omega) (by omega)
  exact checkPowerRange_sound checked_250 (by omega) (by omega)

end TaylorGalois.Factorial
