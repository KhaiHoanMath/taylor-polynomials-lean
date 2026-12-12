module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TaylorGalois.TauberianCompact
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Supporting lemmas for the Wiener–Ikehara backport

The results below are adapted from mathlib. Their source headers
and Git blob identifiers are included with the respective sections.
-/

public noncomputable section
open Complex hiding log exp range_exp hasDerivAt_exp
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap Function
open scoped Topology ContDiff ComplexConjugate LSeries.notation

/-
Copyright (c) 2022 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
Adapted from Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean
Git blob 4d9db39e8549ac835957d7a399a0d2182b0cfff2.
-/
@[fun_prop]
theorem SchwartzMap.continuous_seminorm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k n : ℕ) : Continuous (SchwartzMap.seminorm ℝ k n : 𝓢(E, F) → ℝ) :=
  (schwartz_withSeminorms ℝ E F).continuous_seminorm (k, n)

/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
Adapted from Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean
Git blob 21de46f7f303a4e2e7977b7269eec109656d2589.
-/
theorem Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo {a b c d : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a d ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ x, ψ x ∈ Icc (c - b) (d - a) := by
  let ψ : ContDiffBump ((b + c) / 2) :=
    ⟨(c - b) / 2 + min (b - a) (d - c) / 3, (c - b) / 2 + 2 * min (b - a) (d - c) / 3,
      by grind, by grind⟩
  have hts : tsupport ψ ⊆ Ioo a d := by
    grind [ψ.tsupport_eq, Real.closedBall_eq_Icc]
  have hle : (Icc b c).indicator 1 ≤ ψ := fun x ↦ by
    by_cases hx : x ∈ Icc b c
    · rw [indicator_of_mem hx, Pi.one_apply, ψ.one_of_mem_closedBall ?h]
      case h => grind [Real.closedBall_eq_Icc]
    · simpa [indicator_of_notMem hx] using ψ.nonneg
  have hle' : ⇑ψ ≤ (Ioo a d).indicator 1 := fun x ↦ by
    by_cases hx : x ∈ Ioo a d
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact ψ.le_one
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)]
  have hint : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hind {s : Set ℝ} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) :
      Integrable (s.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts, hle, hle', ?_, ?_⟩
  · rw [← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (hind measurableSet_Icc (by simp)) hint hle
  · rw [← volume_real_Ioo_of_le (by linarith), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono hint (hind measurableSet_Ioo (by simp)) hle'

namespace Finset
/-
Copyright (c) 2022 Dylan MacKenzie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan MacKenzie
Adapted from Mathlib/Algebra/BigOperators/Module.lean
Git blob 1d71f1370c2478597a3c62d2f635a27336871e32.
-/
theorem sum_range_by_parts' (f g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f i • g i =
      (∑ i ∈ range n, f i) • g (n - 1) -
        ∑ i ∈ range (n - 1), (∑ j ∈ range (i + 1), f j) • (g (i + 1) - g i) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ (f := fun i ↦ f i • g i), ih]
      simp only [sum_range_succ, smul_sub, add_smul]
      abel

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
Adapted from Mathlib/Algebra/Order/Chebyshev.lean
Git blob e9bac65c9567eebd254458a24d50abc6d8026e2c.
-/
theorem sum_mul_le_sum_mul_of_sum_range_le {n : ℕ} {f c g : ℕ → ℝ}
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul, ← smul_eq_mul, sum_range_by_parts' (fun i ↦ c i - f i) g n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hD n le_rfl) (hg₀ (n - 1)))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonneg_of_nonpos (hD (i + 1) (by lia))
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 (by lia)) (Nat.le_succ i)))
end Finset

/-
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
Adapted from Mathlib/NumberTheory/LSeries/SumCoeff.lean
Git blob 000d050f882e90d854dc3def0b68ec7297e57296.
-/
open Finset in
theorem LSeriesSummable_of_sum_range_le_and_nonneg {s : ℂ} {f : ℕ → ℝ} {C : ℝ}
    (hO : ∀ n, ∑ k ∈ range n, f k ≤ C * n) (hf : ∀ n, 0 ≤ f n) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ f n) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hf zero_le_one hs
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hf k), Real.rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ range (2 * n), f k := sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hf k
    _ ≤ _ := (hO (2 * n)).trans_eq (by grind)

/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta
Adapted from Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean
Git blob 8e6ca245d27ca52a707c3c90f7c9ab908a997341.
-/
theorem integrable_comp_exp (g : ℝ → ℝ) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integrableOn_comp_log_Ioi_zero (g : ℝ → ℝ) :
    IntegrableOn (fun x ↦ x⁻¹ • g (log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (log x))).symm

/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
Adapted from Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean
Git blob 4ab402a7815314a2652412866f232edf2cb5aec1.
-/
lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

/-
Copyright (c) 2022 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
Adapted from Mathlib/Analysis/Fourier/RiemannLebesgueLemma.lean
Git blob 6835b39ac478d1c8a3c3c80e2dcd67b65b90c061.
-/
theorem Real.fourierChar_mul_log_div_two_pi {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * Real.log x / (2 * π)) : ℂ) = (x : ℂ) ^ (t * I) := by
  rw [Real.fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 1
  push_cast
  field

theorem Real.tendsto_integral_cpow_mul_I_smul_atTop (f : ℝ → ℂ) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (x : ℂ) ^ (t * I) • f t) atTop (𝓝 0) := by
  have h : Tendsto (fun x ↦ -(log x / (2 * π))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  refine ((zero_at_infty_fourier f).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [← mul_div_assoc, Circle.smul_def, fourierChar_mul_log_div_two_pi hx]

section
open intervalIntegral
variable {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}

/-
Copyright (c) 2022 Kevin H. Wilson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin H. Wilson, Alastair Irving
Adapted from Mathlib/Analysis/SumIntegralComparisons.lean
Git blob 87adc6d596817e3943ca5c95665f1860cac92bbd.
-/
private theorem intervalIntegrable_subset_of_integrableOn
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a)))
    (k : ℕ) (hk : k + 1 ≤ a) : IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
  refine (hfi.mono_set ?_).intervalIntegrable
  rw [uIcc_of_le (by simp)]
  apply Icc_subset_Icc <;> simp [-Nat.cast_add, hk]

theorem AntitoneOn.sum_le_integral_of_integrableOn (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ .range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x :=
  have hii := intervalIntegrable_subset_of_integrableOn hfi
  calc
  _ = ∑ i ∈ .range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
  _ ≤ ∑ i ∈ .range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
    gcongr with i hi
    rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
    have := hii _ hi
    rify at hi this ⊢
    exact integral_mono_on_of_le_Ioo (by simp) (by simp) this fun _ _ ↦ by apply hf <;> grind
  _ = _ := by
    convert sum_integral_adjacent_intervals hii
    simp [-Nat.cast_add]

end



/- Additional elementary support estimates for the version pinned here. -/

theorem HasCompactSupport.comp_exp {g : ℝ → ℂ} (hg : HasCompactSupport g)
    (h₀ : 0 ∉ tsupport g) : HasCompactSupport (fun t : ℝ ↦ g (Real.exp t)) := by
  have hlog : ContinuousOn Real.log (tsupport g) := fun _ hx ↦
    (Real.continuousAt_log (by rintro rfl; contradiction)).continuousWithinAt
  apply (hg.isCompact.image_of_continuousOn hlog).closure_of_subset
  intro x hx
  exact ⟨Real.exp x, subset_tsupport g hx, Real.log_exp x⟩

theorem hasCompactSupport_indicator {s : Set ℝ} (hs : IsCompact (closure s)) :
    HasCompactSupport (s.indicator (1 : ℝ → ℝ)) := by
  apply hs.closure_of_subset
  intro x hx
  exact subset_closure (by by_contra hn; exact hx (indicator_of_notMem hn _))

theorem HasCompactSupport.summable_mul_natCast_div {g : ℝ → ℝ} (hg : HasCompactSupport g)
    (f : ℕ → ℝ) {x : ℝ} (hx : 0 < x) : Summable fun n ↦ f n * g (n / x) := by
  obtain ⟨C, hC⟩ := hg.isCompact.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hx).eventually (eventually_gt_atTop C)
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  have h : n / x ∉ tsupport g := fun h ↦ (hN n (le_of_not_gt (mt Finset.mem_range.mpr hn))).not_ge (hC h)
  rw [image_eq_zero_of_notMem_tsupport h, mul_zero]

theorem tsum_mul_indicator_Ico_natCast_div {x a b : ℝ} {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (Ico a b).indicator (1 : ℝ → ℝ) (n / x) =
      ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have h (n : ℕ) : n / x ∈ Ico a b ↔ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ := by
    rw [mem_Ico, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ hx, div_lt_iff₀ hx]
  rw [tsum_eq_sum (s := Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊) (fun n hn ↦ by
    rw [indicator_of_notMem (mt (h n).mp hn), mul_zero])]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [indicator_of_mem ((h n).mpr hn), Pi.one_apply, mul_one]


