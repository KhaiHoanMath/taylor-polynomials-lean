/- Adapted for taylor-polynomials-lean from facebookresearch/atlas-lean
at 2e04be24f8f987230120bb39cf7448a51cb2217a (15 December 2026).
Changes: excerpted the large-range argument and strengthened its rounding reserve
from 2 to 4; local imports and compatibility with the pinned Lean/Mathlib release.
Original copyright and license are retained; see verification/atlas_bt/SOURCE.md. -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import TaylorGalois.SharpBrunTitchmarsh.ArithmeticLargeSieve
public import TaylorGalois.SharpBrunTitchmarsh.SquarefreeTotientWeighted
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting

private theorem btLogNatLower (N : ℕ) (hN : 15000 ≤ N) :
    (48 / 5 : ℝ) < Real.log N := by
  have h15000 : (48 / 5 : ℝ) < Real.log 15000 := by
    have hfactor : Real.log (15000 : ℝ) =
        3 * Real.log 2 + Real.log 3 + 4 * Real.log 5 := by
      rw [show (15000 : ℝ) = 2 ^ 3 * 3 * 5 ^ 4 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [hfactor]
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_gt_d9
    have h5 := Real.log_five_gt_d9
    norm_num at h2 h3 h5 ⊢
    linarith
  refine h15000.trans_le (Real.log_le_log ?_ ?_)
  · norm_num
  · exact_mod_cast hN

private theorem btLogBoundaryUpper : Real.log 15000 < (481 / 50 : ℝ) := by
  have hfactor : Real.log (15000 : ℝ) =
      3 * Real.log 2 + Real.log 3 + 4 * Real.log 5 := by
    rw [show (15000 : ℝ) = 2 ^ 3 * 3 * 5 ^ 4 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  rw [hfactor]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_lt_d9
  have h5 := Real.log_five_lt_d9
  norm_num at h2 h3 h5 ⊢
  linarith

private theorem btExpFourLeBoundary : Real.exp 4 ≤ (15000 : ℝ) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mp
  linarith [btLogNatLower 15000 (by norm_num)]

private theorem btLogSqBound (N : ℕ) (hN : 15000 ≤ N) :
    25 * Real.log N ^ 2 < 19 * Real.sqrt N := by
  have hmono := Real.log_div_self_rpow_antitoneOn (a := (1 / 4 : ℝ)) (by norm_num)
  have hratio : Real.log N / (N : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.log 15000 / (15000 : ℝ) ^ (1 / 4 : ℝ) := by
    apply hmono
    · simpa using btExpFourLeBoundary
    · simpa using btExpFourLeBoundary.trans (by exact_mod_cast hN)
    · exact_mod_cast hN
  have hleftnonneg : 0 ≤ Real.log N / (N : ℝ) ^ (1 / 4 : ℝ) := by
    positivity
  have hrightnonneg : 0 ≤ Real.log 15000 / (15000 : ℝ) ^ (1 / 4 : ℝ) := by
    positivity
  have hsq := sq_le_sq₀ hleftnonneg hrightnonneg |>.mpr hratio
  have hboundarySqrt : (122 : ℝ) < Real.sqrt 15000 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hboundary :
      25 * Real.log 15000 ^ 2 < 19 * Real.sqrt 15000 := by
    have hlogpos : 0 ≤ Real.log 15000 := Real.log_nonneg (by norm_num)
    have hlogsq : Real.log 15000 ^ 2 < (481 / 50 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hlogpos (by norm_num)).mpr btLogBoundaryUpper
    nlinarith
  have hNroot : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt N := by
    rw [← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have h15000root :
      ((15000 : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt 15000 := by
    rw [← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [div_pow, hNroot, div_pow, h15000root] at hsq
  have hsqrtN : 0 < Real.sqrt N :=
    Real.sqrt_pos.2 (by exact_mod_cast hN.trans' (by norm_num))
  have hsqrt15000 : 0 < Real.sqrt 15000 := by positivity
  rw [div_le_div_iff₀ hsqrtN hsqrt15000] at hsq
  nlinarith

private theorem btSieveLevelData (N : ℕ) (hN : 15000 ≤ N) :
    let z := Nat.sqrt (2 * N / 3)
    100 ≤ z ∧ (4 / 5 : ℝ) * Real.sqrt N < z ∧
      (Nat.primeCounting z : ℝ) ≤ Real.sqrt N / 2 + 1 := by
  let z := Nat.sqrt (2 * N / 3)
  have harg : 100 ^ 2 ≤ 2 * N / 3 := by omega
  have hz100 : 100 ≤ z := Nat.le_sqrt'.mpr harg
  have hsquareUpper : 2 * N < 3 * (z + 1) ^ 2 := by
    have hsqrtlt : 2 * N / 3 < (z + 1) ^ 2 := by
      exact Nat.lt_succ_sqrt' (2 * N / 3)
    omega
  have hquad : 24 * (z + 1) ^ 2 ≤ 25 * z ^ 2 := by
    nlinarith
  have hNZ : 16 * N < 25 * z ^ 2 := by
    nlinarith
  have hNZR : 16 * (N : ℝ) < 25 * (z : ℝ) ^ 2 := by
    exact_mod_cast hNZ
  have hsqrtSq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hscaledSq : (4 * Real.sqrt N) ^ 2 < (5 * (z : ℝ)) ^ 2 := by
    nlinarith
  have hscaled : 4 * Real.sqrt N < 5 * (z : ℝ) :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hscaledSq
  have hzsq : z ^ 2 ≤ N := by
    calc
      z ^ 2 ≤ 2 * N / 3 := by simpa only [z] using Nat.sqrt_le' (2 * N / 3)
      _ ≤ N := by omega
  have hzsqR : (z : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hzsq
  have hzSqrt : (z : ℝ) ≤ Real.sqrt N := by
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hpcAdd := Nat.primeCounting_add_le (a := 2) (k := 2)
    (by norm_num) (by norm_num) (z - 2)
  have hzRewrite : 2 + (z - 2) = z := by omega
  rw [hzRewrite] at hpcAdd
  have hpcTwo : Nat.primeCounting 2 = 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have h : (2 : ℕ).primesLE = {2} := by decide
    rw [h]
    norm_num
  rw [hpcTwo] at hpcAdd
  norm_num at hpcAdd
  have hpcNat : 2 * Nat.primeCounting z ≤ z + 2 := by omega
  have hpcReal : 2 * (Nat.primeCounting z : ℝ) ≤ (z : ℝ) + 2 := by
    exact_mod_cast hpcNat
  refine ⟨hz100, ?_, ?_⟩
  · norm_num at hscaled ⊢
    linarith
  · linarith

theorem btSieveDensityLower (N : ℕ) (hN : 15000 ≤ N) :
    let z := Nat.sqrt (2 * N / 3)
    (Real.log N + 13 / 50) / (2 * N) <
      ∑ r ∈ Finset.Icc 1 z,
        ((N : ℝ) + 3 * (r : ℝ) * z / 2)⁻¹ *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r) := by
  let z := Nat.sqrt (2 * N / 3)
  rcases btSieveLevelData N hN with ⟨hz100, hscale, hprime⟩
  have hNpos : (0 : ℝ) < N := by positivity
  have hzpos : (0 : ℝ) < z := by positivity
  have hlogFourFifths : (-23 / 100 : ℝ) < Real.log (4 / 5 : ℝ) := by
    have hlog : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
      rw [show (4 / 5 : ℝ) = 2 ^ 2 / 5 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    rw [hlog]
    have h2 := Real.log_two_gt_d9
    have h5 := Real.log_five_lt_d9
    norm_num at h2 h5 ⊢
    linarith
  have hlogScale : Real.log ((4 / 5 : ℝ) * Real.sqrt N) < Real.log z := by
    apply Real.strictMonoOn_log
    · exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))
    · exact hzpos
    · exact hscale
  have hlogSqrt : Real.log (Real.sqrt N) = Real.log N / 2 := by
    exact Real.log_sqrt (by positivity)
  have hlogz : Real.log N / 2 - 23 / 100 < Real.log z := by
    rw [Real.log_mul (by norm_num : (4 / 5 : ℝ) ≠ 0) (by positivity), hlogSqrt]
      at hlogScale
    linarith
  have hweighted := squarefreeTotientWeightedLower z hz100
  have hW : Real.log N / 2 + 13 / 100 <
      ∑ r ∈ Finset.Icc 1 z, (1 + (r : ℝ) / z)⁻¹ *
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r) := by
    linarith
  have hzsqNat : 3 * z ^ 2 ≤ 2 * N := by
    have hzsq : z ^ 2 ≤ 2 * N / 3 := by
      simpa only [z] using Nat.sqrt_le' (2 * N / 3)
    omega
  have hzsq : 3 * (z : ℝ) ^ 2 / 2 ≤ (N : ℝ) := by
    have hzsqReal : 3 * (z : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
      exact_mod_cast hzsqNat
    linarith
  have hterm (r : ℕ) (hr : r ∈ Finset.Icc 1 z) :
      (N : ℝ)⁻¹ * (1 + (r : ℝ) / z)⁻¹ *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r) ≤
        ((N : ℝ) + 3 * (r : ℝ) * z / 2)⁻¹ *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r) := by
    have hrnonneg : (0 : ℝ) ≤ r := by positivity
    have hmul : 3 * (r : ℝ) * z / 2 ≤ (N : ℝ) * ((r : ℝ) / z) := by
      calc
        3 * (r : ℝ) * z / 2 = ((r : ℝ) / z) * (3 * z ^ 2 / 2) := by
          field_simp
        _ ≤ ((r : ℝ) / z) * N := mul_le_mul_of_nonneg_left hzsq (by positivity)
        _ = (N : ℝ) * ((r : ℝ) / z) := by ring
    have hden : (N : ℝ) + 3 * (r : ℝ) * z / 2 ≤
        (N : ℝ) * (1 + (r : ℝ) / z) := by
      nlinarith
    have hinv : ((N : ℝ) * (1 + (r : ℝ) / z))⁻¹ ≤
        ((N : ℝ) + 3 * (r : ℝ) * z / 2)⁻¹ := by
      apply inv_anti₀
      · positivity
      · exact hden
    have hphi : (0 : ℝ) < Nat.totient r := by
      have hrpos : 0 < r := by
        have hrone : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        omega
      exact_mod_cast Nat.totient_pos.mpr hrpos
    have hcoef : 0 ≤
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r) := by
      positivity
    rw [mul_inv] at hinv
    exact mul_le_mul_of_nonneg_right hinv hcoef
  have hsum :
      (N : ℝ)⁻¹ *
          (∑ r ∈ Finset.Icc 1 z, (1 + (r : ℝ) / z)⁻¹ *
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r)) ≤
        ∑ r ∈ Finset.Icc 1 z,
          ((N : ℝ) + 3 * (r : ℝ) * z / 2)⁻¹ *
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    convert (postTransparency := .instances) hterm r hr using 1
    ring
  calc
    (Real.log N + 13 / 50) / (2 * N) =
        (N : ℝ)⁻¹ * (Real.log N / 2 + 13 / 100) := by
      field_simp
      ring
    _ < (N : ℝ)⁻¹ *
        (∑ r ∈ Finset.Icc 1 z, (1 + (r : ℝ) / z)⁻¹ *
          (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r)) := by
      exact mul_lt_mul_of_pos_left hW (by positivity)
    _ ≤ _ := hsum

private theorem btNumericalDenominator (N : ℕ) (hN : 15000 ≤ N) :
    Real.sqrt N / 2 + 1 + 2 * N / (Real.log N + 13 / 50) <
      (2 * N - 4) / Real.log N := by
  let L := Real.log N
  let s := Real.sqrt N
  have hL : (48 / 5 : ℝ) < L := btLogNatLower N hN
  have hLpos : 0 < L := by linarith
  have hdenpos : 0 < L + 13 / 50 := by positivity
  have hspos : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hN.trans' (by norm_num))
  have hsSq : s ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hlogsq : 25 * L ^ 2 < 19 * s := btLogSqBound N hN
  have hfactor : L + 13 / 50 < (493 / 480 : ℝ) * L := by
    nlinarith
  have hprod : L * (L + 13 / 50) < (493 / 480 : ℝ) * L ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hfactor hLpos]
  have hlogsq' : L ^ 2 < (19 / 25 : ℝ) * s := by nlinarith
  have hscaledProd :
      (3 / 5 : ℝ) * s * (L * (L + 13 / 50)) <
        (3 / 5 : ℝ) * s * ((493 / 480 : ℝ) * L ^ 2) := by
    exact mul_lt_mul_of_pos_left hprod (mul_pos (by norm_num) hspos)
  have hscaledLog :
      (3 / 5 : ℝ) * s * ((493 / 480 : ℝ) * L ^ 2) <
        (3 / 5 : ℝ) * s * ((493 / 480 : ℝ) * ((19 / 25 : ℝ) * s)) := by
    gcongr
  have hmargin :
      (3 / 5 : ℝ) * s * (L * (L + 13 / 50)) < (13 / 25 : ℝ) * N := by
    calc
      (3 / 5 : ℝ) * s * (L * (L + 13 / 50)) <
          (3 / 5 : ℝ) * s * ((493 / 480 : ℝ) * L ^ 2) := hscaledProd
      _ < (3 / 5 : ℝ) * s * ((493 / 480 : ℝ) * ((19 / 25 : ℝ) * s)) :=
        hscaledLog
      _ < (13 / 25 : ℝ) * N := by
        rw [← hsSq]
        norm_num
        nlinarith [sq_nonneg s]
  have hprodpos : 0 < L * (L + 13 / 50) := mul_pos hLpos hdenpos
  have hdiff : (3 / 5 : ℝ) * s <
      2 * N / L - 2 * N / (L + 13 / 50) := by
    calc
      (3 / 5 : ℝ) * s <
          ((13 / 25 : ℝ) * N) / (L * (L + 13 / 50)) :=
        (lt_div_iff₀ hprodpos).2 hmargin
      _ = 2 * N / L - 2 * N / (L + 13 / 50) := by
        field_simp
        ring
  have hs120 : (120 : ℝ) < s := by
    dsimp only [s]
    rw [Real.lt_sqrt (by positivity)]
    exact_mod_cast (show 120 ^ 2 < N by omega)
  have htwoLog : 4 / L < (5 / 12 : ℝ) := by
    rw [div_lt_iff₀ hLpos]
    nlinarith
  have hsmall : s / 2 + 1 + 4 / L < (3 / 5 : ℝ) * s := by
    nlinarith
  have hrhs : (2 * (N : ℝ) - 4) / L = 2 * N / L - 4 / L := by
    field_simp
  dsimp only [L, s] at hdiff hsmall hrhs ⊢
  rw [hrhs]
  linarith

theorem btLargeSieveDenominator (N : ℕ) (hN : 15000 ≤ N) :
    let z := Nat.sqrt (2 * N / 3)
    (Nat.primeCounting z : ℝ) +
        (∑ r ∈ Finset.Icc 1 z,
          ((N : ℝ) + 3 * (r : ℝ) * z / 2)⁻¹ *
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 /
              Nat.totient r))⁻¹ <
      (2 * N - 4) / Real.log N := by
  let z := Nat.sqrt (2 * N / 3)
  let D : ℝ := ∑ r ∈ Finset.Icc 1 z,
    ((N : ℝ) + 3 * (r : ℝ) * z / 2)⁻¹ *
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / Nat.totient r)
  let b := (Real.log N + 13 / 50) / (2 * N)
  have hDensity : b < D := btSieveDensityLower N hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hlogpos : 0 < Real.log N := by linarith [btLogNatLower N hN]
  have hbpos : 0 < b := div_pos (by positivity) (by positivity)
  have hDpos : 0 < D := hbpos.trans hDensity
  have hInv : D⁻¹ < 2 * N / (Real.log N + 13 / 50) := by
    have hinv := (inv_lt_inv₀ hDpos hbpos).2 hDensity
    calc
      D⁻¹ < b⁻¹ := hinv
      _ = 2 * N / (Real.log N + 13 / 50) := by
        dsimp only [b]
        field_simp
  have hprime := (btSieveLevelData N hN).2.2
  have hnum := btNumericalDenominator N hN
  dsimp only [D, z] at hInv hprime ⊢
  linarith


end MathlibExt.NumberTheory.PrimeCounting

