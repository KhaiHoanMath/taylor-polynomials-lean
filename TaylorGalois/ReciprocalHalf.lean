import TaylorGalois.ReciprocalRow
import TaylorGalois.Primes

/-! # Irreducibility in every degree for the reciprocal half-integral row -/

open Polynomial Finset
namespace TaylorGalois.Reciprocal

theorem half_witness {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hl : n < p) (hr : p ≤ 2*n+1) :
    Witness 1 2 n p (p / 2) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  refine ⟨hp, hl, ?_, by omega, by omega, 1, ?_, by omega⟩
  · exact fun hd => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
      (Int.natCast_dvd_natCast.mp hd)
  · intro hd
    rw [Int.natCast_dvd] at hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) hd

theorem half_eq_row (n : ℕ) (u : ℕ → ℚ) :
    (∑ i ∈ range (n + 1), monomial i (u i / (2 * (i : ℚ) + 1))) = row 1 2 n u := by
  simp [row, add_comm]

/-- The half-integral reciprocal section stays irreducible under arbitrary
nonzero rational multipliers that are units at primes above the degree.
No asymptotic threshold and no classification of groups is needed. -/
theorem half_irreducible {n : ℕ} (hn : 1 ≤ n) (u : ℕ → ℚ)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    Irreducible (∑ i ∈ range (n+1), monomial i (u i / (2 * (i : ℚ) + 1))) := by
  rw [half_eq_row]
  by_cases he : n = 1
  · subst n
    have w : Witness 1 2 1 3 1 :=
      ⟨by decide, by decide, by decide, by decide, by decide, 1, by decide, by decide⟩
    have hne : row 1 2 1 u ≠ 0 :=
      fun h => w.coeff_ne hu (le_refl 1) (by simp [h])
    apply irreducible_of_degree_eq_one
    rw [degree_eq_natDegree hne, w.degree hu]
    simp
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨p, q, hp, hq, hl, hlt, hr⟩ := TaylorGalois.Primes.two hn₂
  have h₁ := half_witness hn₂ hp hl (by omega)
  have h₂ := half_witness hn₂ hq (hl.trans hlt) hr
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  exact row_irreducible h₁ h₂ (by omega) (by omega) hu (hv p hp hl) (hv q hq (hl.trans hlt))

end TaylorGalois.Reciprocal
