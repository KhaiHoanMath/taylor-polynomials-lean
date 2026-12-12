import TaylorGalois.PrimeSupplySubprogression
import TaylorGalois.WindowBounds

/-!
# A prime in the Catalan window avoiding a prescribed divisor

If the initial part of the window consists entirely of primes congruent
to one modulo `h`, those primes occur in one arithmetic progression of
length `⌊n/h⌋`. The product estimate for that progression and an elementary
bound on the last `h+1` terms contradict the lower bound on the window.
-/

namespace TaylorGalois.Primes
open Finset Nat

private theorem medium_growth (k : ℕ) (hk : 15 ≤ k) :
    6 * ((k + 2) * (20 * k + 1)) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

private theorem medium_factor (h : ℕ) (hh : 10 ≤ h) :
    (h * (2 * h + 1) * 3) ^ 2 ≤ 2 ^ (h + 9) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have hm : 4 * ((h + 1) * (2 * (h + 1) + 1) * 3) ≤ 5 * (h * (2 * h + 1) * 3) := by
      nlinarith [Nat.mul_le_mul (show 9 ≤ h by omega) hh]
    have hp := Nat.pow_le_pow_left hm 2
    rw [mul_pow, mul_pow 5] at hp
    rw [show h + 1 + 9 = h + 9 + 1 by omega, pow_succ 2 (h + 9)]
    omega

private def modifier (h : ℕ) := if h = 8 then 2 else h

private def bits (h : ℕ) := if h = 8 then 14 else h + 9

private theorem medium_main {n h : ℕ} (hh : h = 8 ∨ 10 ≤ h)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p ∈ window n ∧ p + h < 2 * n ∧ h ∣ p - 1) :
    (∏ p ∈ s, p) ^ 2 ≤ 2 ^ (bits h * (n / h)) := by
  let L := n / h
  let a := h * (L + 1) + 1
  have hpos : 0 < h := by omega
  have hl : h * L ≤ n := Nat.mul_div_le _ _
  have hu : n < h * (L + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div n h
    have := Nat.mod_lt n hpos
    unfold L; omega
  have hmod : 0 < modifier h := by unfold modifier; split <;> omega
  have hsup : ∀ p : ℕ, p.Prime → p ∣ h → p ∣ modifier h := by
    intro p hp hd
    unfold modifier
    split
    · subst h
      exact hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd)
    · exact hd
  have hcast (i : ℕ) :
      (a : ℤ) + h * (i : ℤ) = ((h * (L + 1 + i) + 1 : ℕ) : ℤ) := by
    unfold a; push_cast; ring
  have hb : (modifier h * (2 * h + 1) * 3) ^ 2 ≤ 2 ^ bits h := by
    rcases hh with rfl | hh
    · decide
    · simpa [modifier, bits, show h ≠ 8 by omega] using medium_factor h hh
  have hprod : (∏ p ∈ s, p) ≤ (modifier h * (2 * h + 1) * 3) ^ L := by
    apply PrimeSupply.large_factors_upper_of_support (a := (a : ℤ)) hmod hsup
    · intro i hi
      rw [hcast, Int.natAbs_natCast]
      have hle := Nat.mul_le_mul_left h (show L + 1 + i ≤ 2 * L by omega)
      rw [Nat.mul_left_comm h 2] at hle
      rw [Nat.add_mul, Nat.mul_assoc, one_mul]
      omega
    · intro p hp
      obtain ⟨hp', hph, hd⟩ := hs p hp
      obtain ⟨hp'', hpr⟩ := mem_filter.mp hp'
      obtain ⟨hnp, -⟩ := mem_Ioc.mp hp''
      obtain ⟨r, hr⟩ := hd
      have hp₁ : p = h * r + 1 := by omega
      have hr₁ : L < r := by
        by_contra! h'
        have := Nat.mul_le_mul_left h h'
        omega
      have hr₂ : r ≤ 2 * L := by
        by_contra! h'
        have hm := Nat.mul_le_mul_left h h'
        rw [Nat.mul_succ, Nat.mul_left_comm h 2] at hm
        rw [Nat.mul_add, Nat.mul_one] at hu
        omega
      refine ⟨hpr, (Nat.div_le_self _ _).trans_lt (by omega), r - (L + 1), by omega, ?_⟩
      rw [hcast, Nat.add_sub_of_le hr₁, ← hp₁]
  have hh' := Nat.pow_le_pow_left hprod 2
  rw [← pow_mul, Nat.mul_comm L 2, pow_mul] at hh'
  rw [pow_mul]
  exact hh'.trans (Nat.pow_le_pow_left hb L)


private theorem medium_tail {n h : ℕ} (hn : 0 < n)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p ≤ 2 * n ∧ 2 * n ≤ p + h) :
    (∏ p ∈ s, p) ≤ 2 ^ ((Nat.log 2 n + 2) * (h + 1)) := by
  have hsub : s ⊆ Icc (2 * n - h) (2 * n) := by
    intro p hp
    obtain ⟨hu, hl⟩ := hs p hp
    exact mem_Icc.mpr (by omega)
  have hcard : s.card ≤ h + 1 := by
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  calc
    _ ≤ ∏ _p ∈ s, (2 * n) := prod_le_prod' fun p hp => (hs p hp).1
    _ = (2 * n) ^ s.card := by rw [prod_const]
    _ ≤ (2 * n) ^ (h + 1) := Nat.pow_le_pow_right (by omega) hcard
    _ ≤ _ := by
      rw [pow_mul, pow_succ' 2 (Nat.log 2 n + 1)]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hu.le) _

private theorem medium_budget {n h : ℕ} (hn : 32768 ≤ n) (hh : h = 8 ∨ 10 ≤ h)
    (hl : h ≤ 20 * Nat.log 2 n) :
    bits h * (n / h) + (Nat.log 2 n + 2) * (h + 1) * 2 ≤ (n + 1) * 2 := by
  let k := Nat.log 2 n
  have hk : 15 ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have hcost := (medium_growth k hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hmain := Nat.mul_div_le n h
  change bits h * (n / h) + (k + 2) * (h + 1) * 2 ≤ _
  by_cases hsmall : h < 14
  · have h₁ : 10 * bits h ≤ 19 * h := by unfold bits; split <;> omega
    have h₂ := Nat.mul_le_mul_right (n / h) h₁
    rw [Nat.mul_assoc, Nat.mul_assoc 19] at h₂
    have h₃ := Nat.mul_le_mul_left (k + 2) (show 20 * (h + 1) ≤ 6 * (20 * k + 1) by omega)
    rw [Nat.mul_left_comm (k + 2) 20, Nat.mul_left_comm (k + 2) 6] at h₃
    omega
  · have h₁ : 3 * bits h ≤ 5 * h := by unfold bits; split <;> omega
    have h₂ := Nat.mul_le_mul_right (n / h) h₁
    rw [Nat.mul_assoc, Nat.mul_assoc 5] at h₂
    change h ≤ 20 * k at hl
    have h₃ := Nat.mul_le_mul_left (k + 2) (Nat.add_le_add_right hl 1)
    omega

/-- An avoiding prime for every medium-size block parameter, valid from
the same cutoff as the lower bound for the entire window. -/
theorem avoid_medium_from_window {n m : ℕ} (hn : 32768 ≤ n)
    (h4 : 4 ≤ m) (hm : m ≤ 10 * Nat.log 2 n) :
    ∃ p ∈ window n, p + 2 * m < 2 * n ∧ ¬ (2 * m ∣ p - 1) := by
  by_contra! hbad
  let h := 2 * m
  have hh : h = 8 ∨ 10 ≤ h := by unfold h; omega
  let s := (window n).filter fun p => p + h < 2 * n
  let t := (window n).filter fun p => ¬ p + h < 2 * n
  have hs : (∏ p ∈ s, p) ^ 2 ≤ 2 ^ (bits h * (n / h)) := by
    apply medium_main hh
    intro p hp
    obtain ⟨hp', hl⟩ := mem_filter.mp hp
    exact ⟨hp', hl, hbad p hp' hl⟩
  have ht : (∏ p ∈ t, p) ≤ 2 ^ ((Nat.log 2 n + 2) * (h + 1)) := by
    apply medium_tail (by omega)
    intro p hp
    obtain ⟨hp', hl⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioc.mp (mem_filter.mp hp').1).2, le_of_not_gt hl⟩
  apply (not_le_of_gt (Nat.pow_lt_pow_left (two_pow_lt_window_large hn) (by decide : 2 ≠ 0)))
  rw [← prod_filter_mul_prod_filter_not (window n) (fun p => p + h < 2 * n), mul_pow]
  apply le_trans (Nat.mul_le_mul hs (Nat.pow_le_pow_left ht 2))
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (medium_budget hn hh (by unfold h; omega))

theorem avoid_medium {n m : ℕ} (hn : 10000000 ≤ n)
    (h4 : 4 ≤ m) (hm : m ≤ 10 * Nat.log 2 n) :
    ∃ p ∈ window n, p + 2 * m < 2 * n ∧ ¬ (2 * m ∣ p - 1) :=
  avoid_medium_from_window (by omega) h4 hm


private theorem square_growth (k : ℕ) (hk : 23 ≤ k) : (80 * (k + 2)) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem window_square_bound {n : ℕ} (hn : 10000000 ≤ n) :
    80 * (Nat.log 2 n + 2) ≤ n.sqrt := by
  have hk : 23 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  exact Nat.le_sqrt'.mpr ((square_growth _ hk).trans (Nat.pow_log_le_self 2 (by omega)))

theorem window_small_set {n : ℕ} (hn : 10000000 ≤ n)
    {s : Finset ℕ} (hs : s ⊆ window n) (hcard : s.card ≤ 4 * n.sqrt) :
    (∏ p ∈ s, p) ≤ 2 ^ (n / 20) := by
  have h₁ := Nat.mul_le_mul_right n.sqrt (window_square_bound hn)
  have h₂ := (h₁.trans (Nat.sqrt_le _))
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hb : 2 * n ≤ 2 ^ (Nat.log 2 n + 2) := by
    rw [pow_succ' 2 (Nat.log 2 n + 1)]
    exact Nat.mul_le_mul_left 2 hu.le
  calc
    _ ≤ ∏ _p ∈ s, 2 ^ (Nat.log 2 n + 2) :=
      prod_le_prod' fun p hp => (mem_Ioc.mp (mem_filter.mp (hs hp)).1).2.trans hb
    _ ≤ _ := by
      rw [prod_const, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.le_div_iff_mul_le (by decide)]
      exact (Nat.mul_le_mul_right 20 (Nat.mul_le_mul_left _ hcard)).trans
        (le_trans (le_of_eq (by ring)) h₂)

/-- The progression estimate still leaves more than `3√n` possible
indices after excluding all multiples of the medium divisor. -/
theorem many_medium {n m : ℕ} (hn : 10000000 ≤ n)
    (h4 : 4 ≤ m) (hm : m ≤ 10 * Nat.log 2 n) :
    3 * n.sqrt < ((window n).filter fun p => ¬ m ∣ p / 2).card := by
  by_contra! hbad
  let h := 2 * m
  have hh : h = 8 ∨ 10 ≤ h := by unfold h; omega
  let P := fun p => p + h < 2 * n ∧ m ∣ p / 2
  let s := (window n).filter P
  let t := (window n).filter fun p => ¬ P p
  have hs : (∏ p ∈ s, p) ^ 2 ≤ 2 ^ (bits h * (n / h)) := by
    apply medium_main hh
    intro p hp
    obtain ⟨hp', hl, hd⟩ := mem_filter.mp hp
    have := mem_Ioc.mp (mem_filter.mp hp').1
    have := (mem_filter.mp hp').2.eq_two_or_odd
    refine ⟨hp', hl, ?_⟩
    rw [show p - 1 = 2 * (p / 2) by omega]
    exact Nat.mul_dvd_mul_left 2 hd
  have hsub : t ⊆ ((window n).filter fun p => ¬ m ∣ p / 2) ∪ Icc (2 * n - h) (2 * n) := by
    intro p hp
    obtain ⟨hp', hnot⟩ := mem_filter.mp hp
    by_cases hd : m ∣ p / 2
    · have hle : ¬ p + h < 2 * n := fun hl => hnot ⟨hl, hd⟩
      exact mem_union_right _ (mem_Icc.mpr ⟨by omega, (mem_Ioc.mp (mem_filter.mp hp').1).2⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp', hd⟩)
  have hcard : t.card ≤ 4 * n.sqrt := by
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have := window_square_bound hn
    rw [Nat.card_Icc] at hle
    unfold h at hle
    omega
  have ht := window_small_set hn (show t ⊆ window n from filter_subset _ _) hcard
  have hbits : 10 * bits h ≤ 19 * h := by unfold bits; split <;> omega
  have hb := Nat.mul_le_mul_right (n / h) hbits
  rw [Nat.mul_assoc, Nat.mul_assoc 19] at hb
  have := Nat.mul_div_le n h
  apply (not_le_of_gt (Nat.pow_lt_pow_left (two_pow_lt_window_large (n := n) (by omega))
    (by decide : 2 ≠ 0)))
  rw [← prod_filter_mul_prod_filter_not (window n) P, mul_pow]
  apply le_trans (Nat.mul_le_mul hs (Nat.pow_le_pow_left ht 2))
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end TaylorGalois.Primes

