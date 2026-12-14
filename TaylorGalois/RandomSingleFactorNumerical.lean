import TaylorGalois.RandomWindowNumerical

/-! # Uniform numerical decay for the one-field factor sieve -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial

def singleFactorExpression (C : ℝ) (σ ℓ : ℕ) (Δ X : ℝ) : ℝ :=
  C*(ℓ : ℝ)^(-3/5 : ℝ)+(400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*Δ+X+
    (σ : ℝ)*(16*(ℓ : ℝ)^(-7/25 : ℝ)+(6912*Real.exp 26)*(ℓ : ℝ)^31*Δ)

def singleFactorConstant (C : ℝ) : ℝ := C+(400/199 : ℝ)+20+6912*Real.exp 26

theorem singleFactorConstant_nonneg {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ singleFactorConstant C := by unfold singleFactorConstant; positivity

theorem singleFactorExpression_le {C : ℝ} (hC : 0 ≤ C)
    {n σ ℓ : ℕ} (hn : 1 ≤ n) (hℓn : ℓ ≤ n)
    (hℓ : (n : ℝ)^(9/100 : ℝ) ≤ ℓ)
    (hσ : (σ : ℝ) ≤ (n : ℝ)^(1/1000 : ℝ))
    {Δ X : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ (n : ℝ)^(-40 : ℝ))
    (hX : X ≤ (n : ℝ)^(-4 : ℝ)) :
    singleFactorExpression C σ ℓ Δ X ≤
      singleFactorConstant C * (n : ℝ)^(-1/500000 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  let T := (n : ℝ)^(-1/500000 : ℝ)
  have hdegree : (ℓ : ℝ)^(-3/5 : ℝ) ≤ T := by
    calc
      _ ≤ ((n : ℝ)^(9/100 : ℝ))^(-3/5 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hℓ (by norm_num)
      _ = (n : ℝ)^(-27/500 : ℝ) := by rw [← Real.rpow_mul hn0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hdivisor : (ℓ : ℝ)^(-1/40000 : ℝ) ≤ T := by
    calc
      _ ≤ ((n : ℝ)^(9/100 : ℝ))^(-1/40000 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hℓ (by norm_num)
      _ = (n : ℝ)^(-9/4000000 : ℝ) := by rw [← Real.rpow_mul hn0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hdelta : Δ ≤ T := hΔ.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hzero : X ≤ T := hX.trans
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hrough : (σ : ℝ)*(ℓ : ℝ)^(-7/25 : ℝ) ≤ T := by
    calc
      _ ≤ (n : ℝ)^(1/1000 : ℝ)*((n : ℝ)^(9/100 : ℝ))^(-7/25 : ℝ) :=
        mul_le_mul hσ
          (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) hℓ (by norm_num))
          (by positivity) (by positivity)
      _ = (n : ℝ)^(-121/5000 : ℝ) := by
        rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hσn : (σ : ℝ) ≤ n := hσ.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/1000 : ℝ) ≤ 1))
  have hcoefficient : (σ : ℝ)*(ℓ : ℝ)^31 ≤ (n : ℝ)^32 := by
    calc
      _ ≤ (n : ℝ)*(n : ℝ)^31 := mul_le_mul hσn
        (pow_le_pow_left₀ (Nat.cast_nonneg ℓ) (by exact_mod_cast hℓn) _)
        (by positivity) hn0.le
      _ = _ := by ring
  have hweighted : (σ : ℝ)*(ℓ : ℝ)^31*Δ ≤ T := by
    calc
      _ ≤ (n : ℝ)^32*(n : ℝ)^(-40 : ℝ) :=
        mul_le_mul hcoefficient hΔ hΔ0 (by positivity)
      _ = (n : ℝ)^(-8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc
    _ = C*(ℓ : ℝ)^(-3/5 : ℝ)+(400/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ)+3*Δ+X+
        16*((σ : ℝ)*(ℓ : ℝ)^(-7/25 : ℝ))+
        (6912*Real.exp 26)*((σ : ℝ)*(ℓ : ℝ)^31*Δ) := by
      unfold singleFactorExpression
      ring
    _ ≤ C*T+(400/199 : ℝ)*T+3*T+T+16*T+(6912*Real.exp 26)*T := by
      exact add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdegree hC)
          (mul_le_mul_of_nonneg_left hdivisor (by norm_num)))
          (mul_le_mul_of_nonneg_left hdelta (by norm_num))) hzero)
        (mul_le_mul_of_nonneg_left hrough (by norm_num)))
        (mul_le_mul_of_nonneg_left hweighted (by positivity))
    _ = _ := by unfold singleFactorConstant; dsimp only [T]; ring

end TaylorGalois.RandomPolynomial
