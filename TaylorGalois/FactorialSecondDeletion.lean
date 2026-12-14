import TaylorGalois.FactorialBlockDeletion

/-!
# The shifted block bound in lengths at least three

There are fewer than `k` primes at most `k+1` when `k≥3`: the potential
positions are `2,...,k+1`, and `4` is composite. The same deletion
argument therefore applies to the shift-one local obstruction.
-/

namespace TaylorGalois.Factorial
open Nat Finset

private theorem excessive_unique {N k p i j r t : ℕ}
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
      convert Nat.dvd_sub hmri hmjt using 1; omega
    exact hd.trans (Nat.dvd_factorial (by omega) (by omega))
  · have hd : p^(min r t) ∣ i-j := by
      convert Nat.dvd_sub hmjt hmri using 1; omega
    exact hd.trans (Nat.dvd_factorial (by omega) (by omega))

theorem shifted_block_good_term {N k : ℕ} (hk : 3 ≤ k) (hkN : k ≤ N) :
    ∃ i : ℕ, i < k ∧ ∀ p r : ℕ, p.Prime → p ≤ k+1 →
      p^r ∣ N-i → p^r ∣ (k-1).factorial := by
  classical
  by_contra! H
  have bad (i : Fin k) : ∃ p r : ℕ, p.Prime ∧ p ≤ k+1 ∧
      p^r ∣ N-i.val ∧ ¬p^r ∣ (k-1).factorial := by
    obtain ⟨p,r,hp,hpk,hpr,hn⟩ := H i.val i.isLt
    exact ⟨p,r,hp,hpk,hpr,hn⟩
  choose p r hp hpk hpr hn using bad
  have hfour (i) : p i ≠ 4 := by
    intro he
    have H := hp i
    rw [he] at H
    exact (by decide : ¬Nat.Prime 4) H
  let f : Fin k → Fin (k-1) := fun i => ⟨if p i ≤ 3 then p i-2 else p i-3,by
    have h₂ := (hp i).two_le
    have hle := hpk i
    have h4 := hfour i
    split_ifs <;> omega⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg Fin.val he
    have h₂i := (hp i).two_le
    have h₂j := (hp j).two_le
    have h4i := hfour i
    have h4j := hfour j
    have heq : p i=p j := by
      dsimp [f] at he'
      split_ifs at he' <;> omega
    apply Fin.ext
    exact excessive_unique hkN i.isLt j.isLt (hpr i)
      (heq.symm ▸ hpr j) (hn i) (heq.symm ▸ hn j)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

/-- The block is bounded when all its prime powers above `k+1` divide
a fixed nonzero integer. The length restriction is essential. -/
theorem shifted_block_bound {N k B : ℕ} (hk : 3 ≤ k) (hkN : k ≤ N) (hB : 0 < B)
    (hlarge : ∀ p r : ℕ, p.Prime → k+1 < p → p^r ∣ N.descFactorial k → p^r ∣ B) :
    N-k+1 ≤ B*(k-1).factorial := by
  obtain ⟨i,hi,hgood⟩ := shifted_block_good_term hk hkN
  have hterm : N-i ∣ N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun j => N-j) (mem_range.mpr hi)
  have hd : N-i ∣ B*(k-1).factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p r hp hpr
    by_cases hpk : p ≤ k+1
    · exact (hgood p r hp hpk hpr).trans (dvd_mul_left _ _)
    · exact (hlarge p r hp (by omega) (hpr.trans hterm)).trans (dvd_mul_right _ _)
  have hle := Nat.le_of_dvd (Nat.mul_pos hB (Nat.factorial_pos _)) hd
  omega

end TaylorGalois.Factorial
