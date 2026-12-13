import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit parameters for smooth divisor-count concentration

The moment order is floor(log ℓ / 200), and the distinct-prime threshold
is ceil(1.015 log ℓ). Allowing twice the moment order in repeated
multiplicity still gives the divisor-count bound ℓ^(18/25).
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open scoped Classical

def smoothDegreeCap (ℓ : ℕ) : ℕ := ⌈(ℓ : ℝ)*Real.log ℓ/100⌉₊
def smoothDegreeConstant : ℝ := Real.exp (20+200*Real.exp 200)

def smoothDivisorCap (ℓ : ℕ) : ℕ := ⌈(ℓ : ℝ)^(18/25 : ℝ)⌉₊

def smoothMomentOrder (ℓ : ℕ) : ℕ := ⌊Real.log ℓ / 200⌋₊
def smoothDistinctThreshold (ℓ : ℕ) : ℕ := ⌈(203/200 : ℝ)*Real.log ℓ⌉₊

theorem geometric_floor_log_le {x θ a : ℝ} (hx : 0 < x)
    (hθ : 0 < θ) (hθ1 : θ < 1) (_ha : 0 < a) :
    θ^⌊Real.log x/a⌋₊ ≤ θ⁻¹ * x^(Real.log θ/a) := by
  have hf : Real.log x/a-1 ≤ (⌊Real.log x/a⌋₊ : ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.log x/a)
    linarith
  have hl : Real.log θ ≤ 0 := (Real.log_neg hθ hθ1).le
  calc
    _ = Real.exp (Real.log θ * (⌊Real.log x/a⌋₊ : ℝ)) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos hθ]
    _ ≤ Real.exp (Real.log θ * (Real.log x/a-1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hf hl)
    _ = _ := by
      rw [show Real.log θ * (Real.log x/a-1) =
        -Real.log θ + Real.log x*(Real.log θ/a) by ring,
        Real.exp_add,Real.exp_neg,Real.exp_log hθ,Real.rpow_def_of_pos hx]

theorem smooth_parameter_mean (ℓ : ℕ) (hlog : 1000 ≤ Real.log ℓ) :
    smoothMomentOrder ℓ ≤ smoothDistinctThreshold ℓ ∧
      1+Real.log ℓ ≤ (199/200 : ℝ) *
        (smoothDistinctThreshold ℓ+1-smoothMomentOrder ℓ : ℕ) := by
  have hnonneg : 0 ≤ Real.log ℓ := by linarith
  have hf : (smoothMomentOrder ℓ : ℝ) ≤ Real.log ℓ/200 := Nat.floor_le (by positivity)
  have hc : (203/200 : ℝ)*Real.log ℓ ≤ (smoothDistinctThreshold ℓ : ℝ) := Nat.le_ceil _
  have hk : smoothMomentOrder ℓ ≤ smoothDistinctThreshold ℓ := by
    exact_mod_cast (show (smoothMomentOrder ℓ : ℝ) ≤ (smoothDistinctThreshold ℓ : ℝ) by linarith)
  refine ⟨hk,?_⟩
  rw [Nat.cast_sub (Nat.le_succ_of_le hk),Nat.cast_succ]
  nlinarith

theorem smooth_divisor_threshold_le (ℓ : ℕ) (hlog : 1000 ≤ Real.log ℓ) :
    (2 : ℝ)^(smoothDistinctThreshold ℓ+2*smoothMomentOrder ℓ) ≤
      (ℓ : ℝ)^(18/25 : ℝ) := by
  have hnonneg : 0 ≤ Real.log ℓ := by linarith
  have hℓ : 0 < (ℓ : ℝ) := by
    have hn : ℓ ≠ 0 := by intro hz; norm_num [hz] at hlog
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hf : (smoothMomentOrder ℓ : ℝ) ≤ Real.log ℓ/200 := Nat.floor_le (by positivity)
  have hc : (smoothDistinctThreshold ℓ : ℝ) ≤ (203/200 : ℝ)*Real.log ℓ+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hlog2 : Real.log 2 ≤ (7/10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hexp : Real.log 2 * (smoothDistinctThreshold ℓ+2*smoothMomentOrder ℓ : ℕ) ≤
      Real.log ℓ*(18/25 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right hlog2 (show (0 : ℝ) ≤
      (smoothDistinctThreshold ℓ+2*smoothMomentOrder ℓ : ℕ) from Nat.cast_nonneg _)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hm ⊢
    nlinarith
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos hℓ]
  exact Real.exp_le_exp.mpr hexp

theorem smooth_geometric_rate (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (199/200 : ℝ)^smoothMomentOrder ℓ ≤
      (200/199 : ℝ)*(ℓ : ℝ)^(-1/40000 : ℝ) := by
  have hx : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ)
  have hh := geometric_floor_log_le hx (by norm_num : (0 : ℝ) < 199/200)
    (by norm_num : (199/200 : ℝ) < 1) (by norm_num : (0 : ℝ) < 200)
  have hlog : Real.log (199/200 : ℝ)/200 ≤ (-1/40000 : ℝ) := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 199/200)
    linarith
  have hp : (ℓ : ℝ)^(Real.log (199/200 : ℝ)/200) ≤
      (ℓ : ℝ)^(-1/40000 : ℝ) := by
    rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hl)
  calc
    _ ≤ (199/200 : ℝ)⁻¹*(ℓ : ℝ)^(Real.log (199/200 : ℝ)/200) := hh
    _ ≤ (199/200 : ℝ)⁻¹*(ℓ : ℝ)^(-1/40000 : ℝ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by norm_num

end TaylorGalois.RandomPolynomial
