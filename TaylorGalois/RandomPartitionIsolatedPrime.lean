import TaylorGalois.PartitionPrimeBudgets
import TaylorGalois.RandomAnatomyDefinitions

/-!
# Isolated primes from the exact random-partition anatomy conditions

The cutoffs are the manuscript's `sqrt(n)/3` and `n^(1/8)`. Absence
of the large-gcd event, together with more than twenty-four selected
small parts, supplies a multiplicity-one part carrying a prime which
divides no other part. Its support size meets `4*d² < n`.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace TaylorGalois.RandomPolynomial

open Finset PartitionAnatomy
open scoped BigOperators Classical

def largePrimeCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 8 : ℝ)⌋₊

theorem largePrimeCutoff_power_budget (n : ℕ) :
    n < (largePrimeCutoff n + 1) ^ 9 := by
  let x := (n : ℝ) ^ (1 / 8 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpow : x ^ 8 = (n : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hupper := pow_lt_pow_left₀ (Nat.lt_floor_add_one x) hx (by decide : 8 ≠ 0)
  rw [hpow] at hupper
  have hnat : n < (largePrimeCutoff n + 1) ^ 8 := by exact_mod_cast hupper
  exact hnat.trans_le (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 9))

theorem smallPartCutoff_support_bounds {n : ℕ} (hn : 16 ≤ n) :
    smallPartCutoff n ≤ n / 4 ∧ 4 * (smallPartCutoff n) ^ 2 < n := by
  let x := (n : ℝ) ^ (1 / 2 : ℝ)
  let b := smallPartCutoff n
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpow : x ^ 2 = (n : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hfloor : (b : ℝ) ≤ x / 3 := Nat.floor_le (by positivity)
  have hnreal : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hx4 : 4 ≤ x := by nlinarith only [hx, hpow, hnreal]
  have hb : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hthree : 3 * (b : ℝ) ≤ x := by linarith only [hfloor]
  have hfour : 4 * (b : ℝ) ≤ n := by
    nlinarith only [hfloor, hpow,
      mul_nonneg hx (show (0 : ℝ) ≤ 3 * x - 4 by linarith only [hx4])]
  have hbsq : (3 * (b : ℝ)) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ (by positivity) hthree 2
  have hsmall : 4 * (b : ℝ) ^ 2 < n := by
    nlinarith only [hbsq, hpow, hnreal, sq_nonneg (b : ℝ)]
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have hnat : 4 * b ≤ n := by exact_mod_cast hfour
    simpa only [Nat.mul_comm] using hnat
  · exact_mod_cast hsmall

/-- BSK's isolated-prime selection, with the exact square-root and
eighth-power cutoffs and a multiplicity-counted input partition. -/
theorem partition_isolated_prime_of_anatomy {ρ : Multiset ℕ} {n : ℕ}
    (hn : 16 ≤ n) (hpos : ∀ d ∈ ρ, 0 < d) (hs : ρ.sum ≤ n)
    (hgc : ¬ ∃ d e : ℕ, 1 ≤ d ∧ d ≤ n / 4 ∧ 1 ≤ e ∧ e ≤ n / 4 ∧
      largePrimeCutoff n < d.gcd e ∧ ({d, e} : Multiset ℕ) ≤ ρ)
    (hmany : 24 < (ρ.filter (fun d => d ≤ smallPartCutoff n ∧
      hasLargePrimeDivisor ((n : ℝ) ^ (1 / 8 : ℝ)) d)).card) :
    ∃ d p : ℕ, d ∈ ρ ∧ d ≤ smallPartCutoff n ∧ p.Prime ∧
      (n : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ) ∧ p ∣ d ∧ ρ.count d = 1 ∧
      (∀ e ∈ ρ, p ∣ e → e = d) ∧ 4 * d ^ 2 < n := by
  have hroot : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hmany' : 24 < (ρ.filter (fun d => d ≤ smallPartCutoff n ∧
      ∃ p, p.Prime ∧ largePrimeCutoff n < p ∧ p ∣ d)).card := by
    have he : ρ.filter (fun d => d ≤ smallPartCutoff n ∧
        ∃ p, p.Prime ∧ largePrimeCutoff n < p ∧ p ∣ d) =
        ρ.filter (fun d => d ≤ smallPartCutoff n ∧
          hasLargePrimeDivisor ((n : ℝ) ^ (1 / 8 : ℝ)) d) := by
      apply Multiset.filter_congr
      intro d _hd
      simp only [largePrimeCutoff, Nat.floor_lt hroot, hasLargePrimeDivisor]
    rw [he]
    exact hmany
  obtain ⟨d, p, hd, hdB, hp, hRp, hpd, hcount, honly⟩ :=
    exists_isolated_prime_of_twenty_four hpos hs (smallPartCutoff_support_bounds hn).1
      (smallGcdControl_of_not_event hgc) (largePrimeCutoff_power_budget n) hmany'
  refine ⟨d, p, hd, hdB, hp, (Nat.floor_lt hroot).mp hRp, hpd, hcount, honly, ?_⟩
  exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hdB 2)).trans_lt
    (smallPartCutoff_support_bounds hn).2

/-- The assembly may exclude a stronger gcd event with any smaller
integer threshold, including the common cutoff `floor(n^(α/128))`. -/
theorem partition_isolated_prime_of_smaller_gcd_threshold {ρ : Multiset ℕ} {n R : ℕ}
    (hn : 16 ≤ n) (hpos : ∀ d ∈ ρ, 0 < d) (hs : ρ.sum ≤ n)
    (hR : R ≤ largePrimeCutoff n)
    (hgc : ¬ ∃ d e : ℕ, 1 ≤ d ∧ d ≤ n / 4 ∧ 1 ≤ e ∧ e ≤ n / 4 ∧
      R < d.gcd e ∧ ({d, e} : Multiset ℕ) ≤ ρ)
    (hmany : 24 < (ρ.filter (fun d => d ≤ smallPartCutoff n ∧
      hasLargePrimeDivisor ((n : ℝ) ^ (1 / 8 : ℝ)) d)).card) :
    ∃ d p : ℕ, d ∈ ρ ∧ d ≤ smallPartCutoff n ∧ p.Prime ∧
      (n : ℝ) ^ (1 / 8 : ℝ) < (p : ℝ) ∧ p ∣ d ∧ ρ.count d = 1 ∧
      (∀ e ∈ ρ, p ∣ e → e = d) ∧ 4 * d ^ 2 < n := by
  apply partition_isolated_prime_of_anatomy hn hpos hs ?_ hmany
  rintro ⟨d, e, hd, hdL, he, heL, hlarge, hpair⟩
  exact hgc ⟨d, e, hd, hdL, he, heL, hR.trans_lt hlarge, hpair⟩

end TaylorGalois.RandomPolynomial
