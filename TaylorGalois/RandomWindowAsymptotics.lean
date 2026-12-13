import TaylorGalois.RandomWindowBudgets
import TaylorGalois.RandomWindowNumerical

/-! # Power-saving summation of every admissible dyadic factor window -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Finset Filter
open scoped Classical BigOperators Topology

/-- The parameter bounds and one genuine rapid-error limit supply a common
power bound simultaneously for every admissible degree window. -/
theorem eventually_commonDegreeWindowExpression_le {C S : ℝ} (hC : 0≤C) (hS : 0<S)
    {Δ : ℕ → ℝ} (hΔ0 : ∀ n,0≤Δ n)
    (hrapid : Tendsto (fun n : ℕ => (n:ℝ)^40*Δ n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, ⌊(n:ℝ)^(1/10:ℝ)⌋₊+1≤K → K≤n →
      commonDegreeWindowExpression C K ⌈S*(1+Real.log n)⌉₊ (smoothWindowCutoff n K) (Δ n) ≤
        windowSummationConstant C*(n:ℝ)^(-1/500000:ℝ) := by
  filter_upwards [eventually_smoothWindow_power_lower,eventually_smooth_window_lower,
    eventually_const_log_le_rpow (S+1) (by norm_num : (0:ℝ)<1/1000),
    hrapid.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1]
      with n hrel hlower hshift herr hn K hK hKn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hlog : 0≤Real.log n := Real.log_nonneg hn1
  have hσ : (⌈S*(1+Real.log n)⌉₊:ℝ)≤(n:ℝ)^(1/1000:ℝ) := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0≤S*(1+Real.log n))).le
    nlinarith
  have hδ : Δ n≤(n:ℝ)^(-40:ℝ) := by
    rw [Real.rpow_neg hn0.le,Real.rpow_ofNat,inv_eq_one_div]
    exact (le_div_iff₀ (pow_pos hn0 40)).mpr (by simpa only [mul_comm] using herr)
  exact commonDegreeWindowExpression_le hC hn
    ((Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hK)) hKn
    (smoothWindowCutoff_upper hn hKn) (hlower K hK) (hrel K hK) hσ (hΔ0 n) hδ

/-- Summing every dyadic window retains the explicit exponent 1/1000000. -/
theorem eventually_dyadic_window_expression_le {C S : ℝ} (hC : 0≤C) (hS : 0<S)
    {Δ : ℕ → ℝ} (hΔ0 : ∀ n,0≤Δ n)
    (hrapid : Tendsto (fun n : ℕ => (n:ℝ)^40*Δ n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      (∑ j ∈ dyadicStages (⌊(n:ℝ)^(1/10:ℝ)⌋₊+1) n,
        commonDegreeWindowExpression C (2^j*(⌊(n:ℝ)^(1/10:ℝ)⌋₊+1))
          ⌈S*(1+Real.log n)⌉₊
          (smoothWindowCutoff n (2^j*(⌊(n:ℝ)^(1/10:ℝ)⌋₊+1))) (Δ n)) ≤
        windowSummationConstant C*(n:ℝ)^(-1/1000000:ℝ) := by
  filter_upwards [eventually_commonDegreeWindowExpression_le hC hS hΔ0 hrapid,
    eventually_natLog_windows_le_rpow (by norm_num : (0:ℝ)<1/1000000),
    eventually_ge_atTop 1] with n hbound hcount hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hsum := dyadic_sum_le (K := ⌊(n:ℝ)^(1/10:ℝ)⌋₊+1) (n := n)
    (mul_nonneg (windowSummationConstant_nonneg hC) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun j => commonDegreeWindowExpression C (2^j*(⌊(n:ℝ)^(1/10:ℝ)⌋₊+1))
      ⌈S*(1+Real.log n)⌉₊
      (smoothWindowCutoff n (2^j*(⌊(n:ℝ)^(1/10:ℝ)⌋₊+1))) (Δ n)) (by
        intro j hj
        apply hbound
        · simpa only [one_mul] using Nat.mul_le_mul_right
            (⌊(n:ℝ)^(1/10:ℝ)⌋₊+1) (one_le_pow₀ (by decide : 1≤(2:ℕ)) : 1≤2^j)
        · exact (mem_filter.mp hj).2)
  apply hsum.trans
  calc
    _ ≤ (n:ℝ)^(1/1000000:ℝ)*
        (windowSummationConstant C*(n:ℝ)^(-1/500000:ℝ)) :=
      mul_le_mul_of_nonneg_right hcount
        (mul_nonneg (windowSummationConstant_nonneg hC) (by positivity))
    _ = _ := by
      rw [mul_left_comm,←Real.rpow_add hn0]
      norm_num

end TaylorGalois.RandomPolynomial
