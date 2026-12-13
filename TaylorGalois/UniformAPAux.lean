import TaylorGalois.ExtremalLog
import TaylorGalois.ProgressionLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary estimates for the uniform progression theorem

These limits normalize the change from a binary logarithmic modulus bound
to the real logarithmic convention used in Siegel--Walfisz. The ordinary
prime number theorem is the project's existing fixed-modulus theorem.
-/

namespace TaylorGalois.Extremal.UniformAP
open Filter Finset
open scoped Topology

theorem eventually_modulus_bound (D : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ D) ≤ (Real.log n) ^ (D+1) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually (eventually_ge_atTop (max 1 ((3:ℝ)^D))),
      eventually_gt_atTop (0:ℕ)] with n hn hn0
  have h1 : 1 ≤ Real.log n := (le_max_left _ _).trans hn
  have h3 : (3:ℝ)^D ≤ Real.log n := (le_max_right _ _).trans hn
  have hp : (2:ℝ)^(Nat.log 2 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 hn0.ne'
  have hlog' := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 n)) hp
  rw [Real.log_pow] at hlog'
  have hL : ((Nat.log 2 n+1 : ℕ):ℝ) ≤ 3 * Real.log n := by
    push_cast
    have h2 : (1/2:ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  calc
    _ ≤ (3 * Real.log n)^D := pow_le_pow_left₀ (by positivity) hL _
    _ = (3:ℝ)^D * (Real.log n)^D := mul_pow _ _ _
    _ ≤ Real.log n * (Real.log n)^D :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _)
    _ = _ := by ring

theorem log_exponential_tendsto (D : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (Real.log n)^D *
      Real.exp (-(a * Real.sqrt (Real.log n)))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(D:ℝ)) a ha).comp
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply]
  rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two,
    Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hn)), Real.rpow_natCast]
  congr 2
  ring

theorem log_power_sqrt_tendsto (D : ℕ) :
    Tendsto (fun n : ℕ => (Real.log n)^D / Real.sqrt n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (D:ℝ)
    (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Real.rpow_natCast, Real.sqrt_eq_rpow] using h

theorem log_power_self_tendsto (D : ℕ) :
    Tendsto (fun n : ℕ => (Real.log n)^D / (n:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (D:ℝ)
    (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using h

theorem theta_limit :
    Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, Real.log p) / (n:ℝ))
      atTop (𝓝 1) := by
  have h := PrimeSupply.progression_limit (q := 1) (1 : ZMod 1) isUnit_one
  have he : ∀ p : ℕ, (p : ZMod 1) = 1 := fun _ => Subsingleton.elim _ _
  simpa [he] using h

noncomputable def errorScale (D : ℕ) (C a : ℝ) (n : ℕ) : ℝ :=
  C * ((Real.log n)^(D+1) * Real.exp (-(a * Real.sqrt (Real.log n)))) +
    ((Real.log n)^2 / (n:ℝ)) / Real.log 2 +
    4 * ((Real.log n)^(D+2) / Real.sqrt n) +
    |(∑ p ∈ Nat.primesLE n, Real.log p) / (n:ℝ) - 1|

theorem errorScale_tendsto (D : ℕ) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (errorScale D C a) atTop (𝓝 0) := by
  have hθ := (theta_limit.sub (tendsto_const_nhds (x := (1:ℝ)))).abs
  have h := (((log_exponential_tendsto (D+1) ha).const_mul C).add
    ((log_power_self_tendsto 2).div_const (Real.log 2))).add
      ((log_power_sqrt_tendsto (D+2)).const_mul 4)
  change Tendsto (fun n => errorScale D C a n) atTop (𝓝 0)
  simpa only [errorScale, mul_zero, zero_div, zero_add, sub_self, abs_zero] using h.add hθ

theorem errorScale_normalization (D : ℕ) (C a : ℝ) {n : ℕ} (hn : 0 < n) :
    ((Real.log n)^(D+1) * (C * ((n:ℝ) *
        Real.exp (-(a * Real.sqrt (Real.log n))))) +
      (Real.log n)^2 / Real.log 2 +
      4 * (Real.log n)^(D+1) * Real.sqrt n * Real.log n +
      |(∑ p ∈ Nat.primesLE n, Real.log p) - (n:ℝ)|) / (n:ℝ) =
      errorScale D C a n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : ((Real.log n)^(D+1) * (C * ((n:ℝ) *
      Real.exp (-(a * Real.sqrt (Real.log n)))))) / (n:ℝ) =
      C * ((Real.log n)^(D+1) * Real.exp (-(a * Real.sqrt (Real.log n)))) := by
    field_simp [hn'.ne']
  have h₂ : ((Real.log n)^2 / Real.log 2) / (n:ℝ) =
      ((Real.log n)^2 / (n:ℝ)) / Real.log 2 := by ring
  have h₃ : (4 * (Real.log n)^(D+1) * Real.sqrt n * Real.log n) / (n:ℝ) =
      4 * ((Real.log n)^(D+2) / Real.sqrt n) := by
    calc
      _ = 4 * ((Real.log n)^(D+1) * Real.log n) * (Real.sqrt n / (n:ℝ)) := by ring
      _ = _ := by rw [← pow_succ, Real.sqrt_div_self]; ring
  have h₄ : |(∑ p ∈ Nat.primesLE n, Real.log p) - (n:ℝ)| / (n:ℝ) =
      |(∑ p ∈ Nat.primesLE n, Real.log p) / (n:ℝ) - 1| := by
    calc
      _ = |((∑ p ∈ Nat.primesLE n, Real.log p) - (n:ℝ)) / (n:ℝ)| := by
        rw [abs_div, abs_of_pos hn']
      _ = _ := by rw [sub_div, div_self hn'.ne']
  simp only [add_div, h₁, h₂, h₃, h₄, errorScale]

end TaylorGalois.Extremal.UniformAP
