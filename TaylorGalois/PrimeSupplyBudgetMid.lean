import TaylorGalois.PrimeSupplyBudgetIndices
import TaylorGalois.PrimeSupplyMid
import TaylorGalois.PrimeSupplySmall

/-!
# Effective prime exclusions for denominators four through six

The product estimates on nonzero index classes remain valid after
`floor (sqrt n) - 2` additional indices are discarded.
-/

namespace TaylorGalois.PrimeSupply.Budget
open Finset Nat Reciprocal

variable {a : ℤ} {b C n m r : ℕ} {T : Finset ℕ}

theorem avoid_mid_block (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (hm : 5 ≤ m) (hc : m.Coprime 6) (hmr : m ≤ r) (he : m * r = n) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  let u := a.natAbs
  let M := n - u
  have ha : a ≠ 0 := fun hz => nonintegral h (by omega) (hz.symm ▸ dvd_zero _)
  have hu : 0 < u := Int.natAbs_pos.mpr ha
  have hM : 99 * n ≤ 100 * M := by unfold bound at hn; unfold M u; omega
  have hN : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have hr : n / r ≤ n.sqrt := by
    have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  have hL : 200 ≤ r := by
    by_contra! hlt
    have := Nat.mul_le_mul (hmr.trans hlt.le) hlt.le
    omega
  obtain ⟨A, hA, hcop, hcast⟩ := positive_shift h (by omega) (le_refl u)
  obtain ⟨s, hs, hgood⟩ := exclude_multiple hN hr hT
  obtain ⟨z, hz, hzd, hlow⟩ := mid_lower hb hb' hN hM
  obtain ⟨S, hprod, hS⟩ := spread_product (b := b) (a := a) (g := 1) (u := u) (e := 1)
    (m := M) (by omega) hn hA hcop (by omega) hu (by decide)
    (by unfold M u; unfold bound at hn; omega) (by decide)
    (by simpa using hcast) (by simp) hz hzd (progression_lower hA) s hs
  by_contra hnot
  apply mid_compare hlow hprod
  rw [← he]
  refine mid_cost h hb hb' hm hc hL (by unfold bound at hn; omega) ?_
  rw [he]
  intro p hpS
  obtain ⟨hl, i, hi, hnoti, w⟩ := hS p hpS
  obtain ⟨hj, hj', hr', hout⟩ := hgood _ w.le w.pos hnoti
  refine ⟨_, w, ?_⟩
  by_contra hqj
  exact hnot ⟨p, _, w, hl, hj, hj', hqj, hr', hout⟩

theorem avoid_three_block (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (hd : 3 ∣ m) (hr : n / r ≤ n.sqrt) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  obtain ⟨u, A, hu, hu', hnot, hA, hc, he⟩ := triple_start h hb
  let L := (n - u) / 3
  have hN : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have hL : 329 * n ≤ 1000 * L := by unfold L; unfold bound at hn; omega
  have hlarge := triple_large hb hb' hA hc hN hL
  obtain ⟨s, hs, hgood⟩ := exclude_multiple hN hr hT
  obtain ⟨S, hprod, hS⟩ := spread_product_of_excess (b := b) (a := a) (g := 1)
    (u := u) (e := 3) (m := L) (by omega) hn hA hc (by omega) hu (by decide)
    (by unfold L; unfold bound at hn; omega) (by decide)
    (by simpa using he) (by simp) le_rfl s hs
  have hne : S.Nonempty := by
    by_contra! he'
    rw [he', prod_empty, Nat.mul_one] at hprod
    exact hlarge.not_ge hprod
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hl, i, hi, hnoti, w⟩ := hS p hp
  obtain ⟨hj, hj', hr', hout⟩ := hgood _ w.le w.pos hnoti
  refine ⟨p, _, w, hl, hj, hj', ?_, hr', hout⟩
  intro hd'
  have := hd.trans hd'
  omega

private theorem index_size {p j : ℕ} (hb : b ≤ 6) (ha : a.natAbs ≤ n)
    (w : Witness a b n p j) :
    0 < (a + (b : ℤ) * j).natAbs ∧
      (a + (b : ℤ) * j).natAbs ≤ 7 * n ∧ p ∣ (a + (b : ℤ) * j).natAbs := by
  obtain ⟨c, hc, he⟩ := w.special
  refine ⟨?_, ?_, Int.natCast_dvd.mp (by rw [he]; exact dvd_mul_left _ _)⟩
  · rw [Int.natAbs_pos, he]
    exact mul_ne_zero (fun h => hc (h.symm ▸ dvd_zero _)) (Int.natCast_ne_zero.mpr w.prime.ne_zero)
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have := Nat.mul_le_mul hb w.le
  omega

theorem avoid_two_of_odd (hb : b ≤ 6) (hn : bound a b C ≤ n) (hd : 2 ∣ m)
    (hr : n / r ≤ n.sqrt) (hT : T.card + 2 ≤ n.sqrt) {S : Finset ℕ} (hprod : 2 ^ (n / 1024) < ∏ p ∈ S, p)
    (hS : ∀ p ∈ S, n + C + n / 200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  unfold bound at hn
  obtain ⟨s, hs, hgood⟩ := exclude_multiple (by omega) hr hT
  have hJ : ∀ p ∈ S, ∃ j : ℕ, Witness a b n p j ∧ Odd j := fun p hp => (hS p hp).2
  choose! j hw ho using hJ
  have hj (p : ℕ) (hp : p ∈ S) := index_size hb (by omega) (hw p hp)
  have hinj : Set.InjOn j (S : Set ℕ) := by
    intro p hp q hq he
    by_contra hne
    obtain ⟨h₁, h₂, h₃⟩ := hj p hp
    have hle : 7 * n ≤ (n + 1) * n := Nat.mul_le_mul_right _ (by omega)
    apply no_double h₁ (h₂.trans hle) (hw p hp).large (hw q hq).large
    have hc := (Nat.coprime_primes (hw p hp).prime (hw q hq).prime).mpr hne
    exact hc.mul_dvd_of_dvd_of_dvd h₃ (by rw [he]; exact (hj q hq).2.2)
  have hex : ∃ p ∈ S, j p ∉ s := by
    by_contra! hall
    have hcard : S.card ≤ 3 * n.sqrt :=
      (card_le_card_of_injOn j (fun p hp => hall p hp) hinj).trans hs
    have hsqrt : 2 * n.sqrt ≤ (7 * n).sqrt := by
      rw [Nat.le_sqrt]
      have := Nat.sqrt_le n
      nlinarith only [this, Nat.zero_le n]
    have hcost := small_cost_refined (by omega : 2 ^ 80 ≤ n) (by omega : 6 ^ 4 ≤ n)
      (show 7 * n ≤ (6 + 1) * n by omega)
    apply hprod.not_ge
    calc
      _ ≤ ∏ _p ∈ S, 7 * n := prod_le_prod' fun p hp =>
        (Nat.le_of_dvd (hj p hp).1 (hj p hp).2.2).trans (hj p hp).2.1
      _ ≤ 2 ^ (n / 1024) := by
        rw [prod_const]
        exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hcost
  obtain ⟨p, hp, hnot⟩ := hex
  obtain ⟨hl, hu, hrj, hout⟩ := hgood _ (hw p hp).le (hw p hp).pos hnot
  refine ⟨p, j p, hw p hp, by have := (hS p hp).1; omega, hl, hu, ?_, hrj, hout⟩
  intro hd'
  have := Nat.odd_iff.mp (ho p hp)
  have := hd.trans hd'
  omega

theorem avoid_two_block (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (hd : 2 ∣ m) (hr : n / r ≤ n.sqrt) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  obtain ⟨S, hprod, hS⟩ := odd_witnesses_small h hb hb' hn
  exact avoid_two_of_odd hb' hn hd hr hT hprod hS

end TaylorGalois.PrimeSupply.Budget
