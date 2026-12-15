import TaylorGalois.Slice
import TaylorGalois.PrimeSupplyThreshold

/-!
# Actual reciprocal-row indices in the manuscript's prime window

The progression profile supplies the integer index and its coprimality.
At the exact manuscript threshold, primes in the wide window
6 κ n < p ≤ 7 κ n, where κ = b/(8c), give interior Newton witnesses
with 149 n < 200 j and 25 j ≤ 22 n. In the shorter window with
left endpoint (49/8) κ n, the same index satisfies the short-cycle
size condition. No prime-supply hypothesis is used in these arithmetic
conversions.
-/

namespace TaylorGalois.Primes.NumericalLoss
open Reciprocal

variable {a : ℤ} {b c Q r n p j : ℕ} {C : ℝ}

private theorem threshold_row_bounds (F : Type*) [Field F] [NumberField F]
    (hn : PrimeSupply.threshold F a b C ≤ n) :
    300 ≤ n ∧ 100 * a.natAbs ≤ n ∧ 100 * b ≤ n ∧
      100 * (C + 1) ≤ (n : ℝ) := by
  rw [PrimeSupply.threshold, Nat.ceil_le, max_le_iff] at hn
  have hh : max (max (max 3 (a.natAbs : ℝ)) b)
      (max (C + 1) (PrimeSupply.ramificationBound F)) ≤ (n : ℝ) / 100 := by
    nlinarith [hn.2]
  simp only [max_le_iff] at hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (300 : ℝ) ≤ n := by linarith [hh.1.1.1]
    exact_mod_cast h
  · have h : (100 : ℝ) * a.natAbs ≤ n := by linarith [hh.1.1.2]
    exact_mod_cast h
  · have h : (100 : ℝ) * b ≤ n := by linarith [hh.1.2]
    exact_mod_cast h
  · linarith [hh.2.1]

private theorem numerator_margin (hb : 2 ≤ b) (ha : 100 * a.natAbs ≤ n) :
    200 * a ≤ (b : ℤ) * n ∧ -(200 * a) ≤ (b : ℤ) * n := by
  have hbn : (2 : ℤ) * n ≤ (b : ℤ) * n := by
    exact_mod_cast Nat.mul_le_mul_right n hb
  have han : (100 : ℤ) * a.natAbs ≤ n := by exact_mod_cast ha
  omega

private theorem wide_window_bounds (hc : 0 < c)
    (hl : 6 * ((b : ℝ) / (8 * c)) * n < (p : ℝ))
    (hu : (p : ℝ) ≤ 7 * ((b : ℝ) / (8 * c)) * n) :
    6 * (b : ℤ) * n < 8 * (c : ℤ) * p ∧
      8 * (c : ℤ) * p ≤ 7 * (b : ℤ) * n := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hl' : (6 * (b : ℝ) * n) / (8 * c) < (p : ℝ) := by
    convert hl using 1
    ring
  have hu' : (p : ℝ) ≤ (7 * (b : ℝ) * n) / (8 * c) := by
    convert hu using 1
    ring
  have hlR := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * c)).mp hl'
  have huR := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * c)).mp hu'
  have hlR' : 6 * (b : ℝ) * n < 8 * (c : ℝ) * p := by nlinarith only [hlR]
  have huR' : 8 * (c : ℝ) * p ≤ 7 * (b : ℝ) * n := by nlinarith only [huR]
  exact ⟨by exact_mod_cast hlR', by exact_mod_cast huR'⟩

/-- Every prime in the wide manuscript window gives an actual interior
reciprocal-row witness, with its exact integer relation and index margins. -/
theorem wide_index (F : Type*) [Field F] [NumberField F]
    (h : Slice.Profile a b c Q r) (hC : 0 ≤ C)
    (hn : PrimeSupply.threshold F a b C ≤ n)
    (hp : p.Prime) (hmod : p ≡ r [MOD Q])
    (hl : 6 * ((b : ℝ) / (8 * c)) * n < (p : ℝ))
    (hu : (p : ℝ) ≤ 7 * ((b : ℝ) / (8 * c)) * n) :
    ∃ j : ℕ, Witness a b n p j ∧
      a + (b : ℤ) * j = (c : ℤ) * p ∧ j.Coprime Q ∧
      2 ≤ j ∧ j + 2 ≤ n ∧ 149 * n < 200 * j ∧
      25 * j ≤ 22 * n ∧ (n : ℝ) + C < p := by
  obtain ⟨hn300, ha, hb, hCn⟩ := threshold_row_bounds F hn
  obtain ⟨i, hi, hcop⟩ := h.indices p hmod
  obtain ⟨hlI, huI⟩ := wide_window_bounds h.num hl hu
  obtain ⟨ha_pos, ha_neg⟩ := numerator_margin h.large ha
  have hbI : (0 : ℤ) < b := by have := h.large; omega
  have hcI : (0 : ℤ) < c := by exact_mod_cast h.num
  -- The numerator costs at most n/200 after division by b:
  -- 3/4 - 1/200 = 149/200 and 7/8 + 1/200 = 22/25.
  have hi_lower : (149 : ℤ) * n < 200 * i := by
    apply (mul_lt_mul_iff_right₀ hbI).mp
    nlinarith only [hlI, hi, ha_pos]
  have hi_upper : (25 : ℤ) * i ≤ 22 * n := by
    apply (mul_le_mul_iff_right₀ hbI).mp
    nlinarith only [huI, hi, ha_neg]
  have hi0 : 0 ≤ i := by omega
  let j := i.toNat
  have hjI : (j : ℤ) = i := Int.toNat_of_nonneg hi0
  have hj_lower : 149 * n < 200 * j := by
    have hh : (149 : ℤ) * n < 200 * (j : ℤ) := by rwa [hjI]
    exact_mod_cast hh
  have hj_upper : 25 * j ≤ 22 * n := by
    have hh : (25 : ℤ) * (j : ℤ) ≤ 22 * n := by rwa [hjI]
    exact_mod_cast hh
  have hcb : 3 * c ≤ 2 * b := by have := h.small; have := h.lt; omega
  have hcbn : (3 : ℤ) * c * n ≤ 2 * b * n := by
    exact_mod_cast Nat.mul_le_mul_right n hcb
  have hp_lower : (9 : ℤ) * n < 8 * p := by
    apply (mul_lt_mul_iff_left₀ hcI).mp
    nlinarith only [hlI, hcbn]
  have hp_lowerR : (9 : ℝ) * n < 8 * p := by exact_mod_cast hp_lower
  have hnR : (300 : ℝ) ≤ n := by exact_mod_cast hn300
  have hpC : (n : ℝ) + C < p := by linarith only [hp_lowerR, hCn, hnR]
  have hnp : n < p := by
    have hh : (n : ℝ) < p := by linarith only [hpC, hC]
    exact_mod_cast hh
  have hnd {x : ℕ} (hx : 0 < x) (hxn : x ≤ n) : ¬ (p : ℤ) ∣ (x : ℤ) := by
    intro hd
    have hpx : p ≤ x := Nat.le_of_dvd hx (by exact_mod_cast hd)
    omega
  have he : a + (b : ℤ) * j = (c : ℤ) * p := by rwa [hjI]
  have hjcop : j.Coprime Q := by
    rwa [show j = i.natAbs by dsimp [j]; omega]
  refine ⟨j, ⟨hp, hnp, hnd (by have := h.large; omega) (by omega),
    by omega, by omega, ?_⟩, he, hjcop, by omega, by omega, hj_lower, hj_upper, hpC⟩
  exact ⟨(c : ℤ), hnd h.num (by have := h.lt; omega), he⟩

/-- In the shorter prime window the same index satisfies the short-cycle
size inequality. The relation identifies that index uniquely when b is positive. -/
theorem short_index (F : Type*) [Field F] [NumberField F]
    (h : Slice.Profile a b c Q r)
    (hn : PrimeSupply.threshold F a b C ≤ n)
    (he : a + (b : ℤ) * j = (c : ℤ) * p)
    (hl : (49 / 8 : ℝ) * ((b : ℝ) / (8 * c)) * n < (p : ℝ)) :
    4 * (n - j) + 7 ≤ n := by
  obtain ⟨hn300, ha, _, _⟩ := threshold_row_bounds F hn
  have hcR : (0 : ℝ) < c := by exact_mod_cast h.num
  have hl' : (49 * (b : ℝ) * n) / (64 * c) < (p : ℝ) := by
    convert hl using 1
    ring
  have hlR := (div_lt_iff₀ (by positivity : (0 : ℝ) < 64 * c)).mp hl'
  have hlR' : 49 * (b : ℝ) * n < 64 * (c : ℝ) * p := by nlinarith only [hlR]
  have hlI : 49 * (b : ℤ) * n < 64 * (c : ℤ) * p := by exact_mod_cast hlR'
  have ha_pos := (numerator_margin h.large ha).1
  have hbI : (0 : ℤ) < b := by have := h.large; omega
  -- 49/64 - 1/200 = 1217/1600; n ≥ 300 absorbs the additive 7.
  have hjI : (1217 : ℤ) * n < 1600 * j := by
    apply (mul_lt_mul_iff_right₀ hbI).mp
    nlinarith only [hlI, he, ha_pos]
  have hjN : 1217 * n < 1600 * j := by exact_mod_cast hjI
  omega

end TaylorGalois.Primes.NumericalLoss
