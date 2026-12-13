import TaylorGalois.RandomSmoothParameters

/-! # Explicit numerical orders for the four-prime common-degree sieve -/
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open scoped Classical

def commonDegreeSieveOrder (ℓ : ℕ) : ℕ := ⌈12*(1+Real.log ℓ)⌉₊

theorem smoothDivisorCap_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (smoothDivisorCap ℓ : ℝ) ≤ 2*(ℓ : ℝ)^(18/25 : ℝ) := by
  have hx : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hpow : 1 ≤ (ℓ : ℝ)^(18/25 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hc : (smoothDivisorCap ℓ : ℝ) ≤ (ℓ : ℝ)^(18/25 : ℝ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  linarith

theorem commonDegreeSieveOrder_harmonic (ℓ : ℕ) :
    24*(1+Real.log ℓ) ≤ (2*commonDegreeSieveOrder ℓ+1 : ℝ) := by
  have hh : 12*(1+Real.log ℓ) ≤ (commonDegreeSieveOrder ℓ : ℝ) := Nat.le_ceil _
  linarith

theorem commonDegreeSieveOrder_size (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (2*commonDegreeSieveOrder ℓ+1 : ℝ) ≤ 27*ℓ := by
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ)
  have hc : (commonDegreeSieveOrder ℓ : ℝ) ≤ 12*(1+Real.log ℓ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hb := Real.log_le_sub_one_of_pos hx
  have hx1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  linarith

theorem commonDegreeSieveOrder_power (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (2 : ℝ)^(2*commonDegreeSieveOrder ℓ) ≤ Real.exp 26*(ℓ : ℝ)^24 := by
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ)
  have hc : (commonDegreeSieveOrder ℓ : ℝ) ≤ 12*(1+Real.log ℓ)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have he : Real.log 2 * (2*commonDegreeSieveOrder ℓ : ℕ) ≤
      26+Real.log ℓ*24 := by
    have hb := mul_le_mul_of_nonneg_right h2
      (show (0 : ℝ) ≤ (2*commonDegreeSieveOrder ℓ : ℕ) from Nat.cast_nonneg _)
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hb ⊢
    linarith
  calc
    _ = Real.exp (Real.log 2*(2*commonDegreeSieveOrder ℓ : ℕ)) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (26+Real.log ℓ*24) := Real.exp_le_exp.mpr he
    _ = _ := by
      rw [Real.exp_add,← Real.rpow_def_of_pos hx]
      norm_num only [Real.rpow_ofNat]

theorem smoothDivisorCap_four (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (smoothDivisorCap ℓ : ℝ)^4 ≤ 16*(ℓ : ℝ)^(72/25 : ℝ) := by
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (smoothDivisorCap ℓ))
    (smoothDivisorCap_le ℓ hℓ) 4
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg ℓ)] at hh
  norm_num at hh ⊢
  exact hh

theorem smoothDivisorCap_eight (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (smoothDivisorCap ℓ : ℝ)^8 ≤ 256*(ℓ : ℝ)^6 := by
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (smoothDivisorCap ℓ))
    (smoothDivisorCap_le ℓ hℓ) 8
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg ℓ)] at hh
  have hr : (ℓ : ℝ)^((18/25 : ℝ)*8) ≤ (ℓ : ℝ)^(6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ) (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 256)
  norm_num only [show (2 : ℝ)^8=256 by norm_num,Real.rpow_natCast,Real.rpow_ofNat] at hh hb
  exact hh.trans hb


end TaylorGalois.RandomPolynomial
