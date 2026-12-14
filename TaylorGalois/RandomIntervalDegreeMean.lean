import TaylorGalois.RandomAdditiveParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform harmonic means for the partition-anatomy intervals -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Finset Filter
open scoped BigOperators Classical Topology

theorem selectedDegreeMean_add_compl (m : ℕ) (D : ℕ → Prop) :
    selectedDegreeMean m D + selectedDegreeMean m (fun k => ¬D k) = (harmonic m : ℝ) := by
  unfold selectedDegreeMean
  rw [← sum_add_distrib]
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply sum_congr rfl
  intro k _
  by_cases hk : D k <;> simp [hk,one_div]

theorem selectedDegreeMean_interval_lower (a m : ℕ) :
    Real.log (m+1 : ℝ)-1-Real.log a ≤ selectedDegreeMean m (fun k => a ≤ k) := by
  have hc : selectedDegreeMean m (fun k => ¬a ≤ k) ≤ (harmonic a : ℝ) := by
    calc
      _ = ∑ k ∈ (Icc 1 m).filter (fun k => ¬a ≤ k), 1/(k : ℝ) := by
        rw [sum_filter]
        unfold selectedDegreeMean
        apply sum_congr rfl
        intro k _
        by_cases hk : a ≤ k <;> simp [hk]
      _ ≤ _ := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨hkm,hka⟩ := mem_filter.mp hk
          exact mem_Icc.mpr ⟨(mem_Icc.mp hkm).1, by omega⟩
        · intro k _ _
          positivity
  have he := selectedDegreeMean_add_compl m (fun k => a ≤ k)
  have htop := log_add_one_le_harmonic m
  have hbottom := harmonic_le_one_add_log a
  push_cast at htop
  linarith only [hc,he,htop,hbottom]

def logPartCutoff (n : ℕ) : ℕ := ⌊(n : ℝ)/Real.log n⌋₊

def partIntervalStart (n : ℕ) (α : ℝ) : ℕ := ⌈(n : ℝ)^(1-α)⌉₊

theorem logPartCutoff_le (n : ℕ) : (logPartCutoff n : ℝ) ≤ (n : ℝ)/Real.log n :=
  Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))

theorem partIntervalStart_pos {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    0 < partIntervalStart n α := Nat.one_le_ceil_iff.mpr
  (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)

theorem partIntervalStart_antitone {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (hαβ : α ≤ β) :
    partIntervalStart n β ≤ partIntervalStart n α := by
  apply Nat.ceil_mono
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith only [hαβ])

theorem eventually_logPartCutoff_quarter :
    ∀ᶠ n : ℕ in atTop, logPartCutoff n ≤ n/4 := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [hlog.eventually_ge_atTop 4] with n hn
  have hh : (logPartCutoff n : ℝ) ≤ (n : ℝ)/4 :=
    (logPartCutoff_le n).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hn)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  exact_mod_cast (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hh

private theorem eventually_log_error_le {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, Real.log x+1+Real.log 2 ≤ (α/2)*x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound (by positivity : 0 < α/4),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop ((1+Real.log 2)/(α/4))]
      with x hx hx1 hc
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx0,
    abs_of_nonneg (Real.log_nonneg hx1)] at hx
  have hc' := (div_le_iff₀ (by positivity : 0 < α/4)).mp hc
  linarith only [hx,hc']

/-- The selected harmonic mass in [n^(1-α),n/log n] is eventually at
least half its main term. This threshold depends only on α. -/
theorem eventually_interval_degreeMean_lower {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (α/2)*Real.log n ≤
      selectedDegreeMean (logPartCutoff n) (fun k => partIntervalStart n α ≤ k) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [hlog.eventually (eventually_log_error_le hα),
    eventually_ge_atTop 2] with n herror hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hln : 0 < Real.log n := Real.log_pos hn1
  have hfloor : (n : ℝ)/Real.log n ≤ (logPartCutoff n : ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hlogfloor := Real.log_le_log (div_pos hn0 hln) hfloor
  rw [Real.log_div hn0.ne' hln.ne'] at hlogfloor
  have hpow1 : 1 ≤ (n : ℝ)^(1-α) := Real.one_le_rpow hn1.le (by linarith only [hα1])
  have hceil : (partIntervalStart n α : ℝ) ≤ 2*(n : ℝ)^(1-α) := by
    have hh : (partIntervalStart n α : ℝ) < (n : ℝ)^(1-α)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [hh,hpow1]
  have hstart : (0 : ℝ) < partIntervalStart n α := by
    exact_mod_cast partIntervalStart_pos (by omega : 1 ≤ n) α
  have hlogceil := Real.log_le_log hstart hceil
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_rpow hn0] at hlogceil
  have hb := selectedDegreeMean_interval_lower (partIntervalStart n α) (logPartCutoff n)
  dsimp only [Function.comp_apply] at herror
  nlinarith only [hb,hlogceil,hlogfloor,herror]

end TaylorGalois.RandomPolynomial
