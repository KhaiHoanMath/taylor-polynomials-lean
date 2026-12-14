import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range

/-! # A small Boolean primality checker for factorial certificates
The kernel evaluates trial division only up to the square root.
Soundness is the ordinary proved square-root criterion for natural primes. -/

namespace TaylorGalois.Factorial

def primeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p+1)).all (fun d => decide (d < 2 ∨ ¬d ∣ p))

theorem primeCheck_sound {p : ℕ} (h : primeCheck p=true) : p.Prime := by
  simp only [primeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro d hd2 hdle hd
  have H := List.all_eq_true.mp h.2 d (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at H
  rcases H with H | H
  · omega
  · exact H hd

end TaylorGalois.Factorial
