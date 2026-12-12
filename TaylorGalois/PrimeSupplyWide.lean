import TaylorGalois.PrimeSupplyComparison
import TaylorGalois.WindowBlocks

/-!
# Witnesses avoiding both factors of a block system

For the large factor we can discard every multiple up front.
For the small factor we use one prime divisor. If it is 2 or 3,
a suitable subprogression suffices. Otherwise the product estimate
rules out concentration on that prime's multiples.
-/

namespace TaylorGalois.PrimeSupply
open Nat Finset Reciprocal

variable {a : ℤ} {b C n m r q : ℕ}

private theorem blocks_prime (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hq : 5 ≤ q) (hp : q.Prime) (hqn : q ∣ n)
    (hr : n / r ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬q ∣ j ∧ ¬r ∣ j := by
  let u := a.natAbs
  let M := n - u
  have ha : a ≠ 0 := fun hz => nonintegral h (by omega) (hz.symm ▸ dvd_zero _)
  have hu : 0 < u := Int.natAbs_pos.mpr ha
  have hM : 99 * n ≤ 100 * M := by unfold bound at hn; unfold M u; omega
  obtain ⟨A, hA, hc, hcast⟩ := positive_shift h (by omega) (le_refl u)
  obtain ⟨s, hs, hgood⟩ := exclude_multiple (by unfold bound at hn; omega) hr
  obtain ⟨z, hz, hzd, hbad⟩ := subprogression_contra h hb hn hM hq hp hqn
  obtain ⟨S, hprod, hS⟩ := spread_product (b := b) (a := a) (g := 1) (u := u) (e := 1)
    (m := M) (by omega) hn hA hc (by omega) hu (by decide)
    (by unfold M u; unfold bound at hn; omega) (by decide)
    (by simpa using hcast) (by simp) hz hzd (progression_lower hA) s hs
  by_contra hnot
  apply hbad S hprod
  intro p hpS
  obtain ⟨hl, i, hi, hnoti, w⟩ := hS p hpS
  obtain ⟨hj, hj', hr'⟩ := hgood _ w.le w.pos hnoti
  refine ⟨_, w, ?_⟩
  by_contra hqj
  exact hnot ⟨p, _, w, hl, hj, hj', hqj, hr'⟩

/-- For every factorization of the degree into two nontrivial factors
we obtain an interior witness whose index is a multiple of neither. -/
theorem avoid_block_large_base (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hm : 2 ≤ m) (hmr : m ≤ r) (he : m * r = n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  have hr : n / r ≤ n.sqrt := by
    have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  let q := m.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := dvd_trans hqm (by rw [← he]; exact dvd_mul_right _ _)
  obtain ⟨p, j, w, hl, hj, hj', hqj, hrj⟩ :
      ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬q ∣ j ∧ ¬r ∣ j := by
    by_cases h4 : q ≤ 4
    · exact blocks_four h hb hn hp.two_le h4 hr
    exact blocks_prime h hb hn (by omega) hp hqn hr
  exact ⟨p, j, w, hl, hj, hj', fun hd => hqj (hqm.trans hd), hrj⟩

end TaylorGalois.PrimeSupply
