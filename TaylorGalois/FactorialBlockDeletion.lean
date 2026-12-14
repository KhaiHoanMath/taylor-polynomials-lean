import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Card

/-!
# Deleting the exceptional small-prime terms from a factorial block

For a block of `k` consecutive positive integers, a fixed prime can have
an excessive prime power in at most one term: otherwise that prime
power divides a positive difference smaller than `k`. There are fewer
than `k` primes at most `k`, so one term has no excessive small-prime
power. This gives an elementary, non-sharp bound for a block whose
large-prime part divides a prescribed integer.
-/

namespace TaylorGalois.Factorial
open Finset

private theorem excessive_power_unique {N k p i j r t : ℕ}
    (hkN : k ≤ N) (hi : i < k) (hj : j < k)
    (hir : p^r ∣ N-i) (hjt : p^t ∣ N-j)
    (hri : ¬p^r ∣ (k-1).factorial) (htj : ¬p^t ∣ (k-1).factorial) : i=j := by
  by_contra hij
  have hmri : p^(min r t) ∣ N-i := (Nat.pow_dvd_pow p (min_le_left _ _)).trans hir
  have hmjt : p^(min r t) ∣ N-j := (Nat.pow_dvd_pow p (min_le_right _ _)).trans hjt
  have hnot : ¬p^(min r t) ∣ (k-1).factorial := by
    rcases le_total r t with h | h
    · simpa only [min_eq_left h] using hri
    · simpa only [min_eq_right h] using htj
  apply hnot
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hd : p^(min r t) ∣ j-i := by
      have H := Nat.dvd_sub hmri hmjt
      convert H using 1 <;> omega
    exact hd.trans (Nat.dvd_factorial (by omega) (by omega))
  · have hd : p^(min r t) ∣ i-j := by
      have H := Nat.dvd_sub hmjt hmri
      convert H using 1 <;> omega
    exact hd.trans (Nat.dvd_factorial (by omega) (by omega))

/-- At least one term has every small-prime power bounded by `(k-1)!`. -/
theorem factorial_block_good_term {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    ∃ i : ℕ, i < k ∧ ∀ p r : ℕ, p.Prime → p ≤ k →
      p^r ∣ N-i → p^r ∣ (k-1).factorial := by
  classical
  by_contra! H
  have bad (i : Fin k) : ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧
      p^r ∣ N-i.val ∧ ¬p^r ∣ (k-1).factorial := by
    obtain ⟨p,r,hp,hpk,hpr,hn⟩ := H i.val i.isLt
    exact ⟨p,r,hp,hpk,hpr,hn⟩
  choose p r hp hpk hpr hn using bad
  let f : Fin k → Fin (k-1) := fun i => ⟨p i-2,by
    have h₂ := (hp i).two_le
    have hle := hpk i
    omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' : p i-2=p j-2 := congrArg Fin.val he
    have h₂i := (hp i).two_le
    have h₂j := (hp j).two_le
    have heq : p i=p j := by omega
    apply Fin.ext
    exact excessive_power_unique hkN i.isLt j.isLt (hpr i)
      (heq.symm ▸ hpr j) (hn i) (heq.symm ▸ hn j)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

/-- If every power of every prime larger than the block length which
divides the block also divides `B`, the block's first term is bounded.
This is deliberately weaker than the sharp Filaseta product estimate. -/
theorem factorial_block_bound {N k B : ℕ} (hk : 0 < k) (hkN : k ≤ N) (hB : 0 < B)
    (hlarge : ∀ p r : ℕ, p.Prime → k < p → p^r ∣ N.descFactorial k → p^r ∣ B) :
    N-k+1 ≤ B*(k-1).factorial := by
  obtain ⟨i,hi,hgood⟩ := factorial_block_good_term hk hkN
  have hterm : N-i ∣ N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun j => N-j) (mem_range.mpr hi)
  have hd : N-i ∣ B*(k-1).factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p r hp hpr
    by_cases hpk : p ≤ k
    · exact (hgood p r hp hpk hpr).trans (dvd_mul_left _ _)
    · exact (hlarge p r hp (by omega) (hpr.trans hterm)).trans (dvd_mul_right _ _)
  have hle := Nat.le_of_dvd (Nat.mul_pos hB (Nat.factorial_pos _)) hd
  omega

end TaylorGalois.Factorial
