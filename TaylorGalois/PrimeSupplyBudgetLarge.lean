import TaylorGalois.PrimeSupplyBudgetIndices
import TaylorGalois.PrimeSupplyWide
import TaylorGalois.PrimeSupplyUpperQuarter

/-!
# Effective prime exclusions for denominators at least seven

The elementary product estimates already allow `3 * sqrt n` forbidden
indices. Retaining the exact cost of the block factor leaves room for
an additional set of at most `sqrt n - 2` indices.
-/

namespace TaylorGalois.PrimeSupply.Budget
open Finset Nat Reciprocal

variable {a : ℤ} {b C n m r q : ℕ} {T : Finset ℕ}

theorem spread_small_block {a : ℤ} {b C n t r u d g A z : ℕ}
    (hb : 7 ≤ b) (hn : bound a b C ≤ n)
    (ht : 2 ≤ t) (ht4 : t ≤ 4) (hr : n / r ≤ n.sqrt)
    (hu : 0 < u) (hu' : 500 * u ≤ n) (hnot : ¬t ∣ u)
    (hA : 0 < A) (hc : A.Coprime d) (hd : 2 ≤ d) (hg : 0 < g)
    (ha : a + (b : ℤ) * u = (g : ℤ) * A) (hstep : b * t = g * d)
    (hz : z.Prime) (hzd : z ∣ d)
    (hbig : ∀ L : ℕ, 997 * n ≤ 1000 * (t * L) →
      2 ^ (163 * n / 100) < d ^ L * z ^ (L !).factorization z)
    (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬t ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  let L := (n - u) / t
  have hl : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have he : u + t * L ≤ n := by have := Nat.mul_div_le (n - u) t; unfold L; omega
  have hl' : 997 * n ≤ 1000 * (t * L) := by
    have := Nat.mod_add_div (n - u) t
    have := Nat.mod_lt (n - u) (by omega : 0 < t)
    unfold L; omega
  have hs := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 809 * n / 500 ≤ 163 * n / 100 by omega)) (hbig L hl')
  obtain ⟨s, hcard, hgood⟩ := exclude_multiple hl hr hT
  obtain ⟨p, i, -, hi, hp, w⟩ := spread_witness (by omega) hn hA hc hd hu (by omega) he hg
    ha hstep hz hzd (progression_lower hA) hs s hcard
  obtain ⟨hj, hu'', hr', hout⟩ := hgood _ w.le w.pos hi
  refine ⟨p, _, w, hp, hj, hu'', ?_, hr', hout⟩
  intro hdiv
  exact hnot (by simpa using Nat.dvd_sub hdiv (dvd_mul_right t i))

theorem blocks_four (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hm : 2 ≤ m) (h4 : m ≤ 4) (hr : n/r ≤ n.sqrt) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C<p ∧ 2≤j ∧ j+2≤n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  have hn' := hn
  unfold bound at hn'
  obtain ⟨t,ht,ht',htm,hst⟩ :
      ∃ t, 2 ≤ t ∧ t ≤ 4 ∧ t ∣ m ∧ Start a b n t := by
    by_cases hm3 : m = 3
    · exact ⟨3,by omega,by omega,by omega, start_three h hb (by omega) (by omega)⟩
    exact ⟨2,by omega,by omega,by omega, start_two h hb (by omega) (by omega)⟩
  obtain ⟨u,d,g,A,z,hu,hu',hnot,hA,hc,hd,hg,ha,hstep,hz,hzd,hbig⟩ := hst
  obtain ⟨p,j,hp,hp',hj,hj',htj,hrj,hout⟩ := spread_small_block hb hn ht ht' hr hu hu'
    hnot hA hc hd hg ha hstep hz hzd hbig hT
  exact ⟨p,j,hp,hp',hj,hj',fun h => htj (dvd_trans htm h),hrj,hout⟩

private theorem blocks_prime (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hq : 5 ≤ q) (hp : q.Prime) (hqn : q ∣ n)
    (hr : n / r ≤ n.sqrt) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬q ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  let u := a.natAbs
  let M := n - u
  have ha : a ≠ 0 := fun hz => nonintegral h (by omega) (hz.symm ▸ dvd_zero _)
  have hu : 0 < u := Int.natAbs_pos.mpr ha
  have hM : 99 * n ≤ 100 * M := by unfold bound at hn; unfold M u; omega
  obtain ⟨A, hA, hc, hcast⟩ := positive_shift h (by omega) (le_refl u)
  obtain ⟨s, hs, hgood⟩ := exclude_multiple (by unfold bound at hn; omega) hr hT
  obtain ⟨z, hz, hzd, hbad⟩ := subprogression_contra h hb hn hM hq hp hqn
  obtain ⟨S, hprod, hS⟩ := spread_product (b := b) (a := a) (g := 1) (u := u) (e := 1)
    (m := M) (by omega) hn hA hc (by omega) hu (by decide)
    (by unfold M u; unfold bound at hn; omega) (by decide)
    (by simpa using hcast) (by simp) hz hzd (progression_lower hA) s hs
  by_contra hnot
  apply hbad S hprod
  intro p hpS
  obtain ⟨hl, i, hi, hnoti, w⟩ := hS p hpS
  obtain ⟨hj, hj', hr', hout⟩ := hgood _ w.le w.pos hnoti
  refine ⟨_, w, ?_⟩
  by_contra hqj
  exact hnot ⟨p, _, w, hl, hj, hj', hqj, hr', hout⟩

theorem avoid_block_large_base (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hm : 2 ≤ m) (hmr : m ≤ r) (he : m * r = n) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
  have hr : n / r ≤ n.sqrt := by
    have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  let q := m.minFac
  have hp : q.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqn : q ∣ n := dvd_trans hqm (by rw [← he]; exact dvd_mul_right _ _)
  obtain ⟨p, j, w, hl, hj, hj', hqj, hrj, hout⟩ :
      ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬q ∣ j ∧ ¬r ∣ j ∧ j ∉ T := by
    by_cases h4 : q ≤ 4
    · exact blocks_four h hb hn hp.two_le h4 hr hT
    exact blocks_prime h hb hn (by omega) hp hqn hr hT
  exact ⟨p, j, w, hl, hj, hj', fun hd => hqj (hqm.trans hd), hrj, hout⟩

theorem avoid_short_large_base (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 4 * (n - j) + 7 ≤ n ∧
      j + 2 ≤ n ∧ ¬ (n - j) ∣ n ∧ j ∉ T := by
  let m := n / 4 - 2
  let u := n - m
  have hl : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have hd : a.natAbs ≤ u := by unfold bound at hn; unfold u m; omega
  obtain ⟨A, hA, hc, ha⟩ := positive_shift h (by omega) hd
  obtain ⟨z, w, hz, hzd, hprod, hbig⟩ := terminal_size hb hn (m := m) rfl rfl ha hA
  obtain ⟨s, hs, hgood⟩ := forbidden_indices hT
  obtain ⟨p, i, hi, hnot, hp, hw⟩ := spread_witness (b := b) (a := a)
    (g := 1) (u := u) (e := 1) (m := m) (by omega) hn hA hc (by omega)
    (by unfold u m; omega) (by decide) (by unfold u m; omega) (by decide)
    (by simpa using ha) (by simp) hz hzd hprod hbig s hs
  exact ⟨p, _, hw, hp, by unfold u m at *; omega, hgood _ hw.le hnot⟩

end TaylorGalois.PrimeSupply.Budget
