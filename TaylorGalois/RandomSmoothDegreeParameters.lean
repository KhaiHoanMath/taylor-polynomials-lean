import TaylorGalois.RandomTiltedEuler
import TaylorGalois.RandomSmoothParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A concrete tilt for smooth-part degree concentration

The choice r=(1+200/ℓ)/q gives an inverse Euler product at most Cℓ and a
Rankin multiplier at most ℓ^(-8/5) at degree ceil(ℓ log ℓ/100).
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

def smoothTilt (q ℓ : ℕ) : ℝ := (1+200/(ℓ : ℝ))/(q : ℝ)

theorem smoothTilt_base_bounds (ℓ : ℕ) (hℓ : 800 ≤ ℓ) :
    1 ≤ 1+200/(ℓ : ℝ) ∧ 1+200/(ℓ : ℝ) ≤ 5/4 := by
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast (Nat.zero_lt_of_lt hℓ)
  have hxr : (800 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hh : 200/(ℓ : ℝ) ≤ (1/4 : ℝ) := (div_le_iff₀ hx).mpr (by linarith)
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · linarith

theorem smoothTilt_bounds (q ℓ : ℕ) (hq : 2 ≤ q) (hℓ : 800 ≤ ℓ) :
    0 < smoothTilt q ℓ ∧ smoothTilt q ℓ ≤ 3/4 ∧
      (q : ℝ)⁻¹ ≤ smoothTilt q ℓ ∧
      (q : ℝ)*smoothTilt q ℓ = 1+200/(ℓ : ℝ) ∧
      (q : ℝ)*(smoothTilt q ℓ)^2 ≤ 25/32 := by
  obtain ⟨ha,ha'⟩ := smoothTilt_base_bounds ℓ hℓ
  have hQ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < q := by linarith
  have hpos : 0 < smoothTilt q ℓ := div_pos (by linarith) hQ0
  have hupper : smoothTilt q ℓ ≤ (5/8 : ℝ) := by
    apply (div_le_iff₀ hQ0).mpr
    nlinarith
  refine ⟨hpos,by linarith,?_,?_,?_⟩
  · change (q : ℝ)⁻¹ ≤ (1+200/(ℓ : ℝ))/(q : ℝ)
    rw [← one_div]
    exact div_le_div_of_nonneg_right ha hQ0.le
  · dsimp only [smoothTilt]
    field_simp
  · have he : (q : ℝ)*(smoothTilt q ℓ)^2 = (1+200/(ℓ : ℝ))^2/(q : ℝ) := by
      dsimp only [smoothTilt]
      field_simp
    rw [he]
    apply (div_le_iff₀ hQ0).mpr
    nlinarith

theorem smoothTilt_base_pow_le (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (1+200/(ℓ : ℝ))^ℓ ≤ Real.exp 200 := by
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hh : 1+200/(ℓ : ℝ) ≤ Real.exp (200/(ℓ : ℝ)) := by
    linarith [Real.add_one_le_exp (200/(ℓ : ℝ))]
  calc
    _ ≤ (Real.exp (200/(ℓ : ℝ)))^ℓ := pow_le_pow_left₀ (by positivity) hh ℓ
    _ = Real.exp ((ℓ : ℝ)*(200/(ℓ : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = _ := by congr 1; field_simp

theorem smoothTilt_rankin_factor (q ℓ : ℕ) (hq : 2 ≤ q) (hℓ : 800 ≤ ℓ) :
    ((q : ℝ)⁻¹/smoothTilt q ℓ)^smoothDegreeCap ℓ ≤ (ℓ : ℝ)^(-8/5 : ℝ) := by
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast (Nat.zero_lt_of_lt hℓ)
  have hQ : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  let a : ℝ := 1+200/(ℓ : ℝ)
  obtain ⟨ha,ha'⟩ := smoothTilt_base_bounds ℓ hℓ
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hlogx : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
  have he : (q : ℝ)⁻¹/smoothTilt q ℓ = a⁻¹ := by
    dsimp [smoothTilt,a]
    field_simp
  have hloga : 160/(ℓ : ℝ) ≤ Real.log a := by
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
    rw [Real.log_inv] at hl
    have he' : a⁻¹-1 = -(200/(ℓ : ℝ))/a := by
      dsimp [a]
      field_simp
      ring
    rw [he'] at hl
    have hh : 160/(ℓ : ℝ) ≤ (200/(ℓ : ℝ))/a := by
      apply (le_div_iff₀ ha0).mpr
      calc
        _ = (160*a)/(ℓ : ℝ) := by ring
        _ ≤ 200/(ℓ : ℝ) := div_le_div_of_nonneg_right
          (by dsimp only [a]; linarith) hx.le
    rw [neg_div] at hl
    linarith
  have hcap : (ℓ : ℝ)*Real.log ℓ/100 ≤ (smoothDegreeCap ℓ : ℝ) := Nat.le_ceil _
  have hprod : (8/5 : ℝ)*Real.log ℓ ≤ (smoothDegreeCap ℓ : ℝ)*Real.log a := by
    calc
      _ = ((ℓ : ℝ)*Real.log ℓ/100)*(160/(ℓ : ℝ)) := by field_simp; ring
      _ ≤ _ := mul_le_mul hcap hloga (by positivity) (Nat.cast_nonneg _)
  rw [he,← Real.rpow_natCast,Real.rpow_def_of_pos (inv_pos.mpr ha0),
    Real.log_inv,Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem smoothTilt_inverse_euler_bound (K : Type*) [Field K] [Fintype K]
    (ℓ : ℕ) (hℓ : 800 ≤ ℓ) :
    (∏ P ∈ unitPrimePolynomialsUpTo K ℓ,
      (1-(smoothTilt (Fintype.card K) ℓ)^P.natDegree))⁻¹ ≤ smoothDegreeConstant*ℓ := by
  let q := Fintype.card K
  let r := smoothTilt q ℓ
  have hq : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  obtain ⟨hr,hr',_,he,hb⟩ := smoothTilt_bounds q ℓ hq hℓ
  have hx : (0 : ℝ) < ℓ := by exact_mod_cast (Nat.zero_lt_of_lt hℓ)
  have ha : 1 ≤ (q : ℝ)*r := by rw [he]; exact (smoothTilt_base_bounds ℓ hℓ).1
  have hb1 : (q : ℝ)*r^2 < 1 := by linarith
  have hfrac : ((q : ℝ)*r^2)/(1-(q : ℝ)*r^2) ≤ 25/7 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-(q : ℝ)*r^2)).mpr
    linarith
  have hpow := smoothTilt_base_pow_le ℓ (by omega)
  have hmul : (ℓ : ℝ)*((q : ℝ)*r-1)*((q : ℝ)*r)^ℓ ≤ 200*Real.exp 200 := by
    rw [he]
    have hh : (ℓ : ℝ)*((1+200/(ℓ : ℝ))-1) = 200 := by field_simp; ring
    rw [hh]
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hbound := unitPrime_inverse_euler_tilted K ℓ hr.le hr' ha hb1
  calc
    _ ≤ Real.exp ((1+Real.log ℓ)+(ℓ : ℝ)*((q : ℝ)*r-1)*((q : ℝ)*r)^ℓ+
        4*(((q : ℝ)*r^2)/(1-(q : ℝ)*r^2))) := hbound
    _ ≤ Real.exp (Real.log ℓ+(20+200*Real.exp 200)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add,Real.exp_log hx]; exact mul_comm _ _

end TaylorGalois.RandomPolynomial
