import TaylorGalois.PrimeSupplyTrim

/-!
# A witness on a nonzero residue class of indices

The complementary divisor can be discarded by cardinality, leaving
only a lower bound on the contribution from this one progression.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

theorem exclude_multiple {n r : ℕ} (hn : 2 ^ 80 ≤ n) (hr : n / r ≤ n.sqrt) :
    ∃ s : Finset ℕ, s.card ≤ 3 * n.sqrt ∧
      ∀ j ≤ n, 0 < j → j ∉ s → 2 ≤ j ∧ j + 2 ≤ n ∧ ¬r ∣ j := by
  let T := (range (n / r + 1)).image (fun i => r * i)
  let U : Finset ℕ := {1, n - 1, n}
  have ht : T.card ≤ n / r + 1 := card_image_le.trans (card_range _).le
  have hu : U.card ≤ 3 := by
    have h₁ := card_insert_le 1 {n - 1, n}
    have h₂ := card_insert_le (n - 1) {n}
    rw [card_singleton] at h₂
    unfold U
    omega
  have := show 2 ≤ n.sqrt from Nat.le_sqrt.mpr (by omega)
  refine ⟨T ∪ U, (card_union_le _ _).trans (by omega), ?_⟩
  intro j hj hj0 hnot
  have hn' : j ∉ U := fun h => hnot (mem_union_right _ h)
  simp only [U, mem_insert, mem_singleton] at hn'
  refine ⟨by omega, by omega, fun hd => ?_⟩
  exact hnot (mem_union_left _ (mem_image.mpr ⟨j / r,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj)), Nat.mul_div_cancel' hd⟩))


theorem spread_small_block {a : ℤ} {b C n t r u d g A z : ℕ}
    (hb : 7 ≤ b) (hn : bound a b C ≤ n)
    (ht : 2 ≤ t) (ht4 : t ≤ 4) (hr : n / r ≤ n.sqrt)
    (hu : 0 < u) (hu' : 500 * u ≤ n) (hnot : ¬t ∣ u)
    (hA : 0 < A) (hc : A.Coprime d) (hd : 2 ≤ d) (hg : 0 < g)
    (ha : a + (b : ℤ) * u = (g : ℤ) * A) (hstep : b * t = g * d)
    (hz : z.Prime) (hzd : z ∣ d)
    (hbig : ∀ L : ℕ, 997 * n ≤ 1000 * (t * L) →
      2 ^ (163 * n / 100) < d ^ L * z ^ (L !).factorization z) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬t ∣ j ∧ ¬r ∣ j := by
  let L := (n - u) / t
  have hl : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have he : u + t * L ≤ n := by have := Nat.mul_div_le (n - u) t; unfold L; omega
  have hl' : 997 * n ≤ 1000 * (t * L) := by
    have := Nat.mod_add_div (n - u) t
    have := Nat.mod_lt (n - u) (by omega : 0 < t)
    unfold L; omega
  have hs := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 809 * n / 500 ≤ 163 * n / 100 by omega)) (hbig L hl')
  obtain ⟨s, hcard, hgood⟩ := exclude_multiple hl hr
  obtain ⟨p, i, -, hi, hp, w⟩ := spread_witness (by omega) hn hA hc hd hu (by omega) he hg
    ha hstep hz hzd (progression_lower hA) hs s hcard
  obtain ⟨hj, hu'', hr'⟩ := hgood _ w.le w.pos hi
  refine ⟨p, _, w, hp, hj, hu'', ?_, hr'⟩
  intro hdiv
  exact hnot (by simpa using Nat.dvd_sub hdiv (dvd_mul_right t i))

end TaylorGalois.PrimeSupply

