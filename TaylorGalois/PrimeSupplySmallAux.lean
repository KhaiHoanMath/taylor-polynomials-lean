import TaylorGalois.PrimeSupplyTriple

/-!
# Odd witnesses for the intermediate denominators

If the odd indices give odd denominators, the stride-two progression
has step at least eight. In the remaining case the step is five after
dividing by two, so we use a prime in a prescribed class modulo five.
-/

namespace TaylorGalois.PrimeSupply
open Nat Finset Reciprocal

variable {a : ℤ} {b n C m r : ℕ}

private theorem odd_primitive (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (ho : b ≠ 5 ∨ (2 : ℤ) ∣ a) :
    ∃ S : Finset ℕ, 2 ^ (n / 1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, n + C + n / 200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j := by
  let u := 2 * (a.natAbs / 2) + 3
  let L := (n - u) / 2
  have hN := hn
  unfold bound at hN
  have hl : 49 * n ≤ 100 * L := by unfold L u; omega
  obtain ⟨A, hA, hc, he⟩ := positive_shift h (by omega) (show a.natAbs ≤ u by omega)
  have h2 : ¬ 2 ∣ A := by
    intro hd
    have hbn := prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hc)
    have h5 : b = 5 := by omega
    subst b
    norm_num at he
    omega
  have hc' := hc.mul_right (prime_two.coprime_iff_not_dvd.mpr h2).symm
  have hw := excess_prod_lower (m := L) hA hc' prime_two (dvd_mul_left 2 b)
  obtain ⟨S, hprod, hS⟩ := spread_product_margin (g := 1) (u := u) (e := 2)
    (margin := n / 200) (k := 813 * n / 500) (by omega) hn (by omega)
    hA hc' (by omega) (by omega) (by decide) (by unfold L; omega) (by decide)
    (by simpa using he) (by simp) hw ∅ (by simp)
  refine ⟨S, ?_, ?_⟩
  · have hv := extra_val (L := L) prime_two
    have hv' := extra_val (L := L / 2) prime_two
    have hbase := Nat.pow_le_pow_left (show 2 ^ 3 ≤ b * 2 by omega) L
    have hmul := (Nat.mul_le_mul_right _ hbase).trans hprod
    rw [← pow_mul, ← pow_add] at hmul
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ (813 * n / 500))
    apply lt_of_lt_of_le _ hmul
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  intro p hp
  obtain ⟨hp', i, -, -, w⟩ := hS p hp
  exact ⟨hp', _, w, Nat.odd_iff.mpr (by omega)⟩

/-- The prime estimate used for the case in which all the selected
denominators have a factor two. -/
def FiveSupply (n : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r ∧ r < 5 → ∃ S : Finset ℕ, 2 ^ (n / 1024) < ∏ p ∈ S, p ∧
    ∀ p ∈ S, p.Prime ∧ 11 * n < 10 * p ∧ 5 * p ≤ 12 * n ∧ p % 5 = r

theorem odd_witnesses_small_of_residue (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (hf : FiveSupply n) :
    ∃ S : Finset ℕ, 2 ^ (n / 1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, n + C + n / 200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j := by
  by_cases ho : b ≠ 5 ∨ (2 : ℤ) ∣ a
  · exact odd_primitive h hb hb' hn ho
  have hb5 : b = 5 := by omega
  subst b
  have hnd := nonintegral h (by decide)
  unfold bound at hn
  let r := ((3 * a) % 5).toNat
  have hr : 0 < r ∧ r < 5 := by unfold r; omega
  obtain ⟨S, hprod, hS⟩ := hf r hr
  refine ⟨S, hprod, ?_⟩
  intro p hp
  obtain ⟨hpr, hl, hu, hrp⟩ := hS p hp
  let j := (2 * (p : ℤ) - a).toNat / 5
  have he : 2 * (p : ℤ) = a + 5 * j := by unfold j r at *; omega
  refine ⟨by omega, j, ⟨hpr, by omega, ?_, by omega, by omega, 2, ?_, by push_cast; omega⟩,
    Nat.odd_iff.mpr (by omega)⟩
  · rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega)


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

/-- A set of odd witnesses with this product cannot be supported on
the endpoints and the multiples of the complementary block factor. -/
theorem avoid_two_of_odd (hb : b ≤ 6) (hn : bound a b C ≤ n) (hd : 2 ∣ m)
    (hr : n / r ≤ n.sqrt) {S : Finset ℕ} (hprod : 2 ^ (n / 1024) < ∏ p ∈ S, p)
    (hS : ∀ p ∈ S, n + C + n / 200 < p ∧ ∃ j : ℕ, Witness a b n p j ∧ Odd j) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  unfold bound at hn
  obtain ⟨s, hs, hgood⟩ := exclude_multiple (by omega) hr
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
  obtain ⟨hl, hu, hrj⟩ := hgood _ (hw p hp).le (hw p hp).pos hnot
  refine ⟨p, j p, hw p hp, by have := (hS p hp).1; omega, hl, hu, ?_, hrj⟩
  intro hd'
  have := Nat.odd_iff.mp (ho p hp)
  have := hd.trans hd'
  omega

end TaylorGalois.PrimeSupply
