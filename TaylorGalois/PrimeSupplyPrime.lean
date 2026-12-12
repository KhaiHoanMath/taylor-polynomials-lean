import TaylorGalois.PrimeSupplyRows

/-!
# Coprime interior indices in prime degrees

A witness away from the endpoints in prime degree automatically gives
two coprime cycle lengths. Both lengths must be at least two.
-/

namespace TaylorGalois.PrimeSupply
open Finset Reciprocal

/-- Prime degrees admit a witness for the elementary two-cycle group criterion. -/
theorem prime_degree {a : ℤ} {b C n : ℕ} (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b C ≤ n) (hpr : n.Prime) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ j.Coprime n := by
  have hs : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by unfold bound at hn; omega)
  have hcard : ({n, n - 1, 1} : Finset ℕ).card ≤ n.sqrt := by
    have h₁ := card_insert_le n {n - 1, 1}
    have h₂ := card_insert_le (n - 1) {1}
    rw [card_singleton] at h₂
    omega
  obtain ⟨p, j, hp, hj, wp⟩ := witness_outside h hb hn _ hcard
  simp only [mem_insert, mem_singleton] at hj
  have := wp.le
  have := wp.pos
  exact ⟨p, j, wp, hp, by omega, by omega,
    (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt wp.pos (by omega))).symm⟩

end TaylorGalois.PrimeSupply

