import TaylorGalois.RandomIntervalDegreeMean
import TaylorGalois.RandomDyadicWindows

/-! # Power-saving parameters for partition nondivisibility -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Filter
open scoped Topology

def anatomyGcdCutoff (n : ℕ) (α : ℝ) : ℕ := ⌊(n : ℝ)^(α/128)⌋₊

theorem anatomyGcdCutoff_le (n : ℕ) (α : ℝ) :
    (anatomyGcdCutoff n α : ℝ) ≤ (n : ℝ)^(α/128) := Nat.floor_le (by positivity)

theorem eventually_anatomy_gcd_power_bound_uniform {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 0 < anatomyGcdCutoff n α ∧ ∀ N : ℕ, N ≤ n →
      2*(1+Real.log N)^2/(anatomyGcdCutoff n α : ℝ) ≤
        4*(n : ℝ)^(-α/256) := by
  have hp := (tendsto_rpow_atTop (by positivity : 0 < α/128)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [hp.eventually_ge_atTop 2,
    eventually_const_log_le_rpow 1 (by positivity : 0 < α/512),
    eventually_ge_atTop 1] with n hpow hlog hn
  simp only [one_mul] at hlog
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : 1 ≤ anatomyGcdCutoff n α := Nat.le_floor (by simpa using hpow.trans' (by norm_num : (1 : ℝ) ≤ 2))
  refine ⟨hR,?_⟩
  intro N hN
  have hR0 : (0 : ℝ) < anatomyGcdCutoff n α := by exact_mod_cast hR
  have hfloor : (n : ℝ)^(α/128) ≤ 2*(anatomyGcdCutoff n α : ℝ) := by
    have hh : (n : ℝ)^(α/128) < (anatomyGcdCutoff n α : ℝ)+1 := Nat.lt_floor_add_one _
    have hR1 : (1 : ℝ) ≤ anatomyGcdCutoff n α := by exact_mod_cast hR
    linarith only [hh,hR1]
  have hlogcut : Real.log N ≤ Real.log n := by
    by_cases hc : N = 0
    · simp only [hc,Nat.cast_zero,Real.log_zero]
      exact Real.log_natCast_nonneg n
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hc)
      exact_mod_cast hN
  have hs : (1+Real.log N)^2 ≤ (n : ℝ)^(α/256) := by
    have hbase : 1+Real.log N ≤ (n : ℝ)^(α/512) := by
      exact (add_le_add le_rfl hlogcut).trans hlog
    have hh := pow_le_pow_left₀
      (by linarith only [Real.log_natCast_nonneg N] : 0 ≤ 1+Real.log N) hbase 2
    rw [← Real.rpow_natCast ((n : ℝ)^(α/512)) 2, ← Real.rpow_mul hn0.le] at hh
    norm_num only [Nat.cast_ofNat] at hh
    rw [show α/512*(2 : ℝ) = α/256 by ring] at hh
    exact hh
  calc
    _ ≤ 2*(n : ℝ)^(α/256)/(anatomyGcdCutoff n α : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) hR0.le
    _ ≤ 4*(n : ℝ)^(α/256)/(n : ℝ)^(α/128) := by
      apply (div_le_div_iff₀ hR0 (Real.rpow_pos_of_pos hn0 _)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hfloor
        (Real.rpow_nonneg hn0.le (α/256))]
    _ = _ := by
      rw [mul_div_assoc,← Real.rpow_sub hn0]
      congr 2
      ring

theorem eventually_anatomy_gcd_power_bound {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 0 < anatomyGcdCutoff n α ∧
      2*(1+Real.log (logPartCutoff n))^2/(anatomyGcdCutoff n α : ℝ) ≤
        4*(n : ℝ)^(-α/256) := by
  filter_upwards [eventually_anatomy_gcd_power_bound_uniform hα,
    eventually_logPartCutoff_quarter] with n hn hcut
  exact ⟨hn.1,hn.2 _ (by omega)⟩

end TaylorGalois.RandomPolynomial
