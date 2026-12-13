import TaylorGalois.HalfBlockData

/-! # Retaining witnesses after factor and polynomial exclusions -/

namespace TaylorGalois.Primes.HalfBlock
open Finset
open scoped Classical

private theorem two_after_exclusions {S B E : Finset ℕ} {w z : ℕ}
    (hS : w+z ≤ S.card) (hB : B.card ≤ z) (hE : E.card+2 ≤ w) :
    1 < (S \ (B ∪ E)).card := by
  have hi : (S ∩ (B ∪ E)).card ≤ (B ∪ E).card := card_le_card inter_subset_right
  have hu := card_union_le B E
  have he := card_sdiff_add_card_inter S (B ∪ E)
  omega

/-- Two primes remain after avoiding either block factor and every
permitted polynomial exclusion. -/
theorem PairData.survivors {L U w ρ n m r : ℕ} (D : PairData L U w ρ)
    {a : ℤ} {j : ℕ → ℕ} {E : Finset ℕ} (hL : L ≤ n)
    (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r = n) (hE : E.card+2 ≤ w)
    (hind : ∀ p ∈ endpoints D.pairs, a+2*(j p : ℤ) = p ∧ (j p).Coprime 6) :
    ∃ S : Finset ℕ, 1 < S.card ∧ S ⊆ endpoints D.pairs ∧
      ∀ p ∈ S, p ∉ E ∧ ¬m ∣ j p ∧ ¬r ∣ j p := by
  obtain ⟨S, hc, hsub, hnot⟩ := select_pairs hm D.separated
    (fun x hx ↦ (D.valid x hx).2.2) hind
  have hsr : D.s ≤ r := Nat.mul_self_le_mul_self_iff.mp
    (D.square.trans (hL.trans (he ▸ Nat.mul_le_mul_right r hmr)))
  let B := S.filter fun p ↦ r ∣ j p
  have hB : B.card ≤ 3 := card_large_multiples_le_three D.positive hsr
    (fun p hp ↦ (D.endpoint_valid (hsub hp)).2.2.2.2)
    (fun p hp ↦ (D.endpoint_valid (hsub hp)).2.2.2.1)
    (fun p hp ↦ hind p (hsub hp))
  refine ⟨S \ (B ∪ E), two_after_exclusions (hc ▸ D.count) hB hE,
    (sdiff_subset).trans hsub, ?_⟩
  intro p hp
  obtain ⟨hpS, hpout⟩ := mem_sdiff.mp hp
  have hpnB : p ∉ B := fun h ↦ hpout (mem_union_left _ h)
  exact ⟨fun h ↦ hpout (mem_union_right _ h), hnot p hpS,
    fun h ↦ hpnB (mem_filter.mpr ⟨hpS, h⟩)⟩

/-- The separate short window retains two primes after its four
possible divisor exceptions and the polynomial exclusions. -/
theorem ShortData.survivors {L U w n : ℕ} (D : ShortData L U w)
    {a : ℤ} {j : ℕ → ℕ} {E : Finset ℕ}
    (hn : n ≠ 0) (hE : E.card+2 ≤ w)
    (hind : ∀ p ∈ D.primes, a+2*(j p : ℤ) = p)
    (hwin : ∀ p ∈ D.primes, j p < n ∧ 4*(n-j p) < n ∧ n < 9*(n-j p)) :
    ∃ S : Finset ℕ, 1 < S.card ∧ S ⊆ D.primes ∧
      ∀ p ∈ S, p ∉ E ∧ ¬(n-j p) ∣ n := by
  let B := D.primes.filter fun p ↦ (n-j p) ∣ n
  have hB : B.card ≤ 4 := card_short_divisors_le_four hn hind hwin
  refine ⟨D.primes \ (B ∪ E), two_after_exclusions D.count hB hE, sdiff_subset, ?_⟩
  intro p hp
  obtain ⟨hpS, hpout⟩ := mem_sdiff.mp hp
  refine ⟨fun h ↦ hpout (mem_union_right _ h), ?_⟩
  intro hd
  exact hpout (mem_union_left _ (mem_filter.mpr ⟨hpS, hd⟩))

end TaylorGalois.Primes.HalfBlock
