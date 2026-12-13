import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range

/-! # Small kernel-computed primality certificates

The Boolean input below tests only the possible divisors up to an explicitly
bounded square root.  Its correctness is proved from `Nat.prime_def_le_sqrt`;
the concrete tests use kernel reduction, without native evaluation.
-/

namespace TaylorGalois.Primes.HalfBlock

/-- A compact prime certificate, with an explicit upper bound for the square root. -/
theorem prime_of_trial (n s : ℕ) (hn : 2 ≤ n) (hs : n < (s+1)^2)
    (ht : (List.range (s+1)).all (fun m ↦ decide (m < 2 ∨ n % m ≠ 0)) = true) :
    n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hn, ?_⟩
  intro m hm hms hdiv
  have hm' : m < s+1 := lt_of_le_of_lt hms (Nat.sqrt_lt'.mpr hs)
  have h := List.all_eq_true.mp ht m (List.mem_range.mpr hm')
  simp only [decide_eq_true_eq] at h
  rcases h with hlt | hne
  · exact not_lt_of_ge hm hlt
  · exact hne (Nat.mod_eq_zero_of_dvd hdiv)

end TaylorGalois.Primes.HalfBlock
