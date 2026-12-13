import TaylorGalois.PrimeSupplyTrim

/-!
# Counting excluded witness indices

A forbidden prime determines at most one index of a reciprocal row.
At most `sqrt n - 2` additional indices can be discarded along with
the divisors needed for the short-cycle and block-system tests.
-/

namespace TaylorGalois.PrimeSupply.Budget
open Finset Nat Reciprocal
open scoped Classical

variable {a : ℤ} {b n r : ℕ} {T : Finset ℕ}

/-- Replace excluded witness primes by at most as many excluded indices. -/
theorem indices_of_exclusions (a : ℤ) (b n : ℕ) (E : Finset ℕ) :
    ∃ s : Finset ℕ, s.card ≤ E.card ∧
      ∀ p j, Witness a b n p j → j ∉ s → p ∉ E := by
  let f := fun p ↦ if h : ∃ j, Witness a b n p j then h.choose else 0
  refine ⟨E.image f, card_image_le, ?_⟩
  intro p j w hj hp
  apply hj
  refine mem_image.mpr ⟨p, hp, ?_⟩
  have h : ∃ j, Witness a b n p j := ⟨j, w⟩
  rw [show f p = h.choose by unfold f; rw [dif_pos h]]
  by_contra hne
  obtain ⟨c, _, he⟩ := h.choose_spec.special
  exact w.not_dvd h.choose_spec.le hne (he.symm ▸ dvd_mul_left _ _)

/-- The large block factor and the endpoints leave room for an
additional set of at most `sqrt n - 2` indices. -/
theorem exclude_multiple (hn : 2 ^ 80 ≤ n) (hr : n / r ≤ n.sqrt)
    (hT : T.card + 2 ≤ n.sqrt) :
    ∃ s : Finset ℕ, s.card ≤ 3 * n.sqrt ∧
      ∀ j ≤ n, 0 < j → j ∉ s →
        2 ≤ j ∧ j + 2 ≤ n ∧ ¬r ∣ j ∧ j ∉ T := by
  let U := (range (n / r + 1)).image (fun i ↦ r * i)
  let V : Finset ℕ := {1, n - 1, n}
  have hu : U.card ≤ n / r + 1 := card_image_le.trans (card_range _).le
  have hv : V.card ≤ 3 := by
    have h₁ := card_insert_le 1 {n - 1, n}
    have h₂ := card_insert_le (n - 1) {n}
    rw [card_singleton] at h₂
    unfold V
    omega
  have hroot : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hcard : ((U ∪ V) ∪ T).card ≤ 3 * n.sqrt := by
    have := card_union_le U V
    have := card_union_le (U ∪ V) T
    omega
  refine ⟨(U ∪ V) ∪ T, hcard, ?_⟩
  intro j hj hj0 hout
  simp only [mem_union, not_or] at hout
  have hv' := hout.1.2
  simp only [V, mem_insert, mem_singleton] at hv'
  refine ⟨by omega, by omega, ?_, hout.2⟩
  intro hd
  exact hout.1.1 (mem_image.mpr ⟨j / r,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj)),
    Nat.mul_div_cancel' hd⟩)

/-- The two lists of divisors of the degree leave room for the same
additional exclusions in the short-cycle test. -/
theorem forbidden_indices (hT : T.card + 2 ≤ n.sqrt) :
    ∃ s : Finset ℕ, s.card ≤ 3 * n.sqrt ∧
      ∀ j ≤ n, j ∉ s → j + 2 ≤ n ∧ ¬(n - j) ∣ n ∧ j ∉ T := by
  let U := (range (n.sqrt + 1)).image fun d ↦ n - d
  let V := (range (n.sqrt + 1)).image fun d ↦ n - n / d
  have hu : U.card ≤ n.sqrt + 1 := card_image_le.trans (card_range _).le
  have hv : V.card ≤ n.sqrt + 1 := card_image_le.trans (card_range _).le
  have hcard : ((U ∪ V) ∪ T).card ≤ 3 * n.sqrt := by
    have := card_union_le U V
    have := card_union_le (U ∪ V) T
    omega
  refine ⟨(U ∪ V) ∪ T, hcard, ?_⟩
  intro j hj hout
  simp only [mem_union, not_or] at hout
  have hbig : n.sqrt < n - j := by
    by_contra! hsmall
    exact hout.1.1 (mem_image.mpr ⟨n - j, mem_range.mpr
      (Nat.lt_succ_of_le hsmall), Nat.sub_sub_self hj⟩)
  refine ⟨by omega, ?_, hout.2⟩
  intro hd
  have hsmall : n / (n - j) ≤ n.sqrt := by
    by_contra! hl
    have hh := Nat.mul_le_mul hbig hl
    rw [Nat.mul_div_cancel' hd] at hh
    exact (Nat.lt_succ_sqrt n).not_ge hh
  apply hout.1.2
  refine mem_image.mpr ⟨n / (n - j), mem_range.mpr (Nat.lt_succ_of_le hsmall), ?_⟩
  rw [Nat.div_div_self hd (by omega), Nat.sub_sub_self hj]

end TaylorGalois.PrimeSupply.Budget
