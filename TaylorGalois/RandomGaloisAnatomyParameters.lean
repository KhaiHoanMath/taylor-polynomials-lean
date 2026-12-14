import TaylorGalois.RandomPartitionAnatomyParameters
import TaylorGalois.RandomMultiplicityPower

/-!
# Numerical parameters for the four-prime Galois assembly

The common exponent is `α = 1/8000000`. The gcd threshold uses `α/128`,
the multiplicity threshold uses `α`, and the small-block sieve extends
to `n^(4α)`. Above that block cutoff, every proper block factorization
falls into one of the two geometric obstruction ranges.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace TaylorGalois.RandomPolynomial

open Filter
open scoped Topology

def galoisAnatomyAlpha : ℝ := 1 / 8000000

def anatomySmallBlockCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 2000000 : ℝ)⌋₊

theorem galoisAnatomyAlpha_pos : 0 < galoisAnatomyAlpha := by
  norm_num [galoisAnatomyAlpha]

theorem anatomySmallBlockCutoff_eq (n : ℕ) :
    anatomySmallBlockCutoff n = ⌊(n : ℝ) ^ (4 * galoisAnatomyAlpha)⌋₊ := by
  norm_num [anatomySmallBlockCutoff, galoisAnatomyAlpha]

/-- The two geometric ranges for block counts above the subsum sieve. -/
theorem galois_anatomy_block_split {n s r : ℕ} (hn : 2 ≤ n)
    (hs : 2 ≤ s) (hr : 2 ≤ r) (hsr : s * r = n)
    (hlarge : anatomySmallBlockCutoff n < r) :
    ((anatomyGcdCutoff n galoisAnatomyAlpha < s ∧
      anatomyGcdCutoff n galoisAnatomyAlpha *
          multiplicityPowerCutoff n galoisAnatomyAlpha * s <
        partIntervalStart n galoisAnatomyAlpha) ∨
      anatomyGcdCutoff n galoisAnatomyAlpha *
          multiplicityPowerCutoff n galoisAnatomyAlpha * s <
        partIntervalStart n (2 * galoisAnatomyAlpha)) := by
  let α := galoisAnatomyAlpha
  let η := α / 128
  let R := anatomyGcdCutoff n α
  let M := multiplicityPowerCutoff n α
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hsrR : (s : ℝ) * (r : ℝ) = n := by exact_mod_cast hsr
  have hR : (R : ℝ) ≤ (n : ℝ) ^ η := Nat.floor_le (by positivity)
  have hM : (M : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
  have hRM : (R : ℝ) * (M : ℝ) ≤ (n : ℝ) ^ (η + α) := by
    calc
      _ ≤ (n : ℝ) ^ η * (n : ℝ) ^ α :=
        mul_le_mul hR hM (Nat.cast_nonneg M) (Real.rpow_nonneg hn0.le η)
      _ = _ := by rw [← Real.rpow_add hn0]
  have hrlow : (n : ℝ) ^ (4 * α) < r := by
    apply (Nat.floor_lt (Real.rpow_nonneg hn0.le _)).mp
    simpa only [α, ← anatomySmallBlockCutoff_eq] using hlarge
  change ((R < s ∧ R * M * s < partIntervalStart n α) ∨
    R * M * s < partIntervalStart n (2 * α))
  by_cases hmid : (r : ℝ) < (n : ℝ) ^ (1 - α)
  · have hslo : (n : ℝ) ^ α < s := by
      apply (mul_lt_mul_iff_left₀ hr0).mp
      calc
        (n : ℝ) ^ α * r < (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) :=
          mul_lt_mul_of_pos_left hmid (Real.rpow_pos_of_pos hn0 _)
        _ = n := by rw [← Real.rpow_add hn0]; ring_nf; rw [Real.rpow_one]
        _ = (s : ℝ) * r := hsrR.symm
    have hRs : R < s := by
      have hlt : (R : ℝ) < s := hR.trans_lt
        ((Real.rpow_lt_rpow_of_exponent_lt hn1
          (by norm_num [η, α, galoisAnatomyAlpha] : η < α)).trans hslo)
      exact_mod_cast hlt
    have hshi : (s : ℝ) < (n : ℝ) ^ (1 - 4 * α) := by
      apply (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos hn0 (4 * α))).mp
      calc
        (s : ℝ) * (n : ℝ) ^ (4 * α) < (s : ℝ) * r :=
          mul_lt_mul_of_pos_left hrlow hs0
        _ = n := hsrR
        _ = (n : ℝ) ^ (1 - 4 * α) * (n : ℝ) ^ (4 * α) := by
          rw [← Real.rpow_add hn0]; ring_nf; rw [Real.rpow_one]
    have hprod : ((R * M * s : ℕ) : ℝ) < (n : ℝ) ^ (1 - α) := by
      push_cast
      calc
        (R : ℝ) * M * s ≤ (n : ℝ) ^ (η + α) * s :=
          mul_le_mul_of_nonneg_right hRM hs0.le
        _ < (n : ℝ) ^ (η + α) * (n : ℝ) ^ (1 - 4 * α) :=
          mul_lt_mul_of_pos_left hshi (Real.rpow_pos_of_pos hn0 _)
        _ = (n : ℝ) ^ ((η + α) + (1 - 4 * α)) := by rw [← Real.rpow_add hn0]
        _ < (n : ℝ) ^ (1 - α) := Real.rpow_lt_rpow_of_exponent_lt hn1
          (by norm_num [η, α, galoisAnatomyAlpha])
    have hceil : (n : ℝ) ^ (1 - α) ≤ (partIntervalStart n α : ℝ) := Nat.le_ceil _
    exact Or.inl ⟨hRs, by exact_mod_cast hprod.trans_le hceil⟩
  · have hshi : (s : ℝ) ≤ (n : ℝ) ^ α := by
      apply (mul_le_mul_iff_left₀ hr0).mp
      calc
        (s : ℝ) * r = n := hsrR
        _ = (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) := by
          rw [← Real.rpow_add hn0]; ring_nf; rw [Real.rpow_one]
        _ ≤ (n : ℝ) ^ α * r :=
          mul_le_mul_of_nonneg_left (le_of_not_gt hmid) (Real.rpow_nonneg hn0.le α)
    have hprod : ((R * M * s : ℕ) : ℝ) < (n : ℝ) ^ (1 - 2 * α) := by
      push_cast
      calc
        (R : ℝ) * M * s ≤ (n : ℝ) ^ (η + α) * s :=
          mul_le_mul_of_nonneg_right hRM hs0.le
        _ ≤ (n : ℝ) ^ (η + α) * (n : ℝ) ^ α :=
          mul_le_mul_of_nonneg_left hshi (Real.rpow_nonneg hn0.le _)
        _ = (n : ℝ) ^ ((η + α) + α) := by rw [← Real.rpow_add hn0]
        _ < (n : ℝ) ^ (1 - 2 * α) := Real.rpow_lt_rpow_of_exponent_lt hn1
          (by norm_num [η, α, galoisAnatomyAlpha])
    have hceil : (n : ℝ) ^ (1 - 2 * α) ≤ (partIntervalStart n (2 * α) : ℝ) :=
      Nat.le_ceil _
    exact Or.inr (by exact_mod_cast hprod.trans_le hceil)

structure GaloisAnatomyNumerics (n : ℕ) : Prop where
  degree_large : 40 ≤ n
  multiplicity_pos : 0 < multiplicityPowerCutoff n galoisAnatomyAlpha
  gcd_pos : 0 < anatomyGcdCutoff n galoisAnatomyAlpha
  gcd_lt_first : anatomyGcdCutoff n galoisAnatomyAlpha <
    partIntervalStart n galoisAnatomyAlpha
  gcd_lt_second : anatomyGcdCutoff n galoisAnatomyAlpha <
    partIntervalStart n (2 * galoisAnatomyAlpha)
  log_cutoff_le : logPartCutoff n ≤ n / 4
  multiplicity_le_prime : multiplicityPowerCutoff n galoisAnatomyAlpha ≤
    ⌊(n : ℝ) ^ (1 / 8 : ℝ)⌋₊
  gcd_le_prime : anatomyGcdCutoff n galoisAnatomyAlpha ≤
    ⌊(n : ℝ) ^ (1 / 8 : ℝ)⌋₊
  small_block_bound : (anatomySmallBlockCutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 2000000 : ℝ)
  block_split : ∀ s r : ℕ, 2 ≤ s → 2 ≤ r → s * r = n →
    anatomySmallBlockCutoff n < r →
      ((anatomyGcdCutoff n galoisAnatomyAlpha < s ∧
        anatomyGcdCutoff n galoisAnatomyAlpha *
            multiplicityPowerCutoff n galoisAnatomyAlpha * s <
          partIntervalStart n galoisAnatomyAlpha) ∨
        anatomyGcdCutoff n galoisAnatomyAlpha *
            multiplicityPowerCutoff n galoisAnatomyAlpha * s <
          partIntervalStart n (2 * galoisAnatomyAlpha))
  large_prime_count : 24 ≤ Real.log n / 64
  interval_count : 4 ≤ galoisAnatomyAlpha * Real.log n / 32
  nondividing_count : 3 ≤ galoisAnatomyAlpha * Real.log n / 128

theorem eventually_galois_anatomy_numerics :
    ∀ᶠ n : ℕ in atTop, GaloisAnatomyNumerics n := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [eventually_logPartCutoff_quarter,
    hlog.eventually_ge_atTop (384 / galoisAnatomyAlpha), eventually_ge_atTop 40]
    with n hcut hlog hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hR := anatomyGcdCutoff_le n galoisAnatomyAlpha
  have hfirst : anatomyGcdCutoff n galoisAnatomyAlpha <
      partIntervalStart n galoisAnatomyAlpha := by
    have hh := hR.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn1
      (by norm_num [galoisAnatomyAlpha] :
        galoisAnatomyAlpha / 128 < 1 - galoisAnatomyAlpha))
    exact_mod_cast hh.trans_le (Nat.le_ceil _)
  have hsecond : anatomyGcdCutoff n galoisAnatomyAlpha <
      partIntervalStart n (2 * galoisAnatomyAlpha) := by
    have hh := hR.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn1
      (by norm_num [galoisAnatomyAlpha] :
        galoisAnatomyAlpha / 128 < 1 - 2 * galoisAnatomyAlpha))
    exact_mod_cast hh.trans_le (Nat.le_ceil _)
  refine ⟨hn, ?_, ?_, hfirst, hsecond, hcut, ?_, ?_, Nat.floor_le (by positivity),
    fun s r hs hr hsr hlarge => galois_anatomy_block_split (by omega) hs hr hsr hlarge,
    ?_, ?_, ?_⟩
  · change 1 ≤ ⌊(n : ℝ) ^ galoisAnatomyAlpha⌋₊
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (z := galoisAnatomyAlpha) hn1.le
      (by norm_num [galoisAnatomyAlpha])
  · change 1 ≤ ⌊(n : ℝ) ^ (galoisAnatomyAlpha / 128)⌋₊
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (z := galoisAnatomyAlpha / 128) hn1.le
      (by norm_num [galoisAnatomyAlpha])
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1.le
      (by norm_num [galoisAnatomyAlpha]))
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1.le
      (by norm_num [galoisAnatomyAlpha]))
  · norm_num [galoisAnatomyAlpha] at hlog ⊢
    linarith only [hlog]
  · norm_num [galoisAnatomyAlpha] at hlog ⊢
    linarith only [hlog]
  · norm_num [galoisAnatomyAlpha] at hlog ⊢
    linarith only [hlog]

end TaylorGalois.RandomPolynomial
