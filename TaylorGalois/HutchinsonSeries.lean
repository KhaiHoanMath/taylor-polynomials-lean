import TaylorGalois.Hutchinson
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-!
# Convergence and the existence of infinitely many negative roots

The ratios of consecutive coefficients tend to zero. Consequently the complex
series has infinite radius of convergence. The uniform sign margins of the
finite segments pass to its limit without losing strictness.
-/

noncomputable section

namespace TaylorGalois.Hutchinson

open Filter Finset Polynomial
open scoped Topology

variable {a : ℕ → ℝ}

/-- The test radii increase at least geometrically. -/
theorem radius_lower (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (n : ℕ) :
    4 ^ n * radius a 1 ≤ radius a (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (radius_growth ha hc _).le

theorem radius_tendsto (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    Tendsto (radius a) atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_atTop_mono (radius_lower ha hc)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const
      (radius_succ_pos ha 0))

theorem ratio_tendsto (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    Tendsto (fun j => a (j+1) / a j) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr (radius_tendsto ha hc)
  have ht := (tendsto_inv_atTop_zero.comp h).const_mul (2 : ℝ)
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply, radius]
  have := (ha i).ne'
  have := (ha (i+1)).ne'
  field_simp

/-- The complex formal power series centered at zero. -/
def series (a : ℕ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun j => (a j : ℂ))

/-- The analytic sum, expressed explicitly as a Taylor series. -/
def entire (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' j, (a j : ℂ) * z^j

theorem series_radius_top (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    (series a).radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Eventually.of_forall fun j => Complex.ofReal_ne_zero.mpr (ha j).ne'
  · simpa only [Complex.norm_real, Real.norm_of_nonneg (ha _).le] using ratio_tendsto ha hc

theorem entire_eq_sum (a : ℕ → ℝ) : entire a = (series a).sum := by
  funext z
  simp only [entire, FormalMultilinearSeries.sum, series,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem entire_hasSum (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (z : ℂ) :
    HasSum (fun j => (a j : ℂ) * z^j) (entire a z) := by
  have hz : z ∈ Metric.eball (0 : ℂ) (series a).radius := by
    simp [series_radius_top ha hc]
  rw [entire_eq_sum]
  simpa only [series, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    using (series a).hasSum hz

theorem analytic_entire (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (z : ℂ) :
    AnalyticAt ℂ (entire a) z := by
  rw [entire_eq_sum]
  have hr := series_radius_top ha hc
  exact ((series a).hasFPowerSeriesOnBall (by simp [hr])).analyticAt_of_mem (by simp [hr])

/-- Polynomial evaluation at a complex argument. -/
def truncation (a : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((segment a 0 n).map Complex.ofRealHom).eval z

theorem truncation_real (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    truncation a n (x : ℂ) = Complex.ofReal ((segment a 0 n).eval x) :=
  eval_map_apply Complex.ofRealHom x

theorem truncation_tendsto (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (z : ℂ) :
    Tendsto (fun n => truncation a n z) atTop (𝓝 (entire a z)) := by
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (entire_hasSum ha hc z).tendsto_sum_nat
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp [truncation, segment, Polynomial.map_sum, eval_finsetSum]

theorem entire_real (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (x : ℝ) :
    ((entire a x).re : ℂ) = entire a x := by
  have ht := truncation_tendsto ha hc x
  have hs := (Complex.continuous_ofReal.tendsto _).comp
    ((Complex.continuous_re.tendsto _).comp ht)
  exact tendsto_nhds_unique (hs.congr' (Eventually.of_forall fun n => by
    simp [Function.comp_def, truncation_real])) ht

theorem entire_sign (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (k : ℕ) :
    0 < (-1 : ℝ)^k * (entire a ((-radius a k : ℝ) : ℂ)).re := by
  obtain ⟨c, h₁, h₂⟩ := sign_margin ha hc k
  have ht := (Complex.continuous_re.tendsto _).comp (truncation_tendsto ha hc (-radius a k : ℝ))
  refine h₁.trans_le (ge_of_tendsto (ht.const_mul ((-1 : ℝ)^k)) ?_)
  filter_upwards [eventually_ge_atTop k] with n hn
  simpa only [Function.comp_apply, truncation_real, Complex.ofReal_re] using h₂ n hn

theorem entire_ne_at_radius (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (k : ℕ) :
    entire a ((-radius a k : ℝ) : ℂ) ≠ 0 := by
  intro h
  have := entire_sign ha hc k
  rw [h] at this
  simp at this

theorem entire_root_in_gap (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (k : ℕ) :
    ∃ x ∈ gap a k, entire a (x : ℂ) = 0 := by
  have hf : Continuous (entire a) := continuous_iff_continuousAt.mpr fun z =>
    (analytic_entire ha hc z).continuousAt
  have hg : Continuous (fun x : ℝ => (entire a (x : ℂ)).re) :=
    Complex.continuous_re.comp (hf.comp Complex.continuous_ofReal)
  obtain ⟨x, hx, he⟩ := root_in_gap ha hc hg (entire_sign ha hc k) (entire_sign ha hc (k+1))
  refine ⟨x, hx, ?_⟩
  rw [← entire_real ha hc x, he, Complex.ofReal_zero]

theorem infinite_negative_roots (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    Set.Infinite {x : ℝ | x < 0 ∧ entire a (x : ℂ) = 0} := by
  choose x hx he using entire_root_in_gap ha hc
  have hanti : StrictAnti x := fun i j hij => gap_ordered ha hc hij (hx i) (hx j)
  apply (Set.infinite_range_of_injective hanti.injective).mono
  rintro _ ⟨i, rfl⟩
  exact ⟨gap_negative ha hc (hx i), he i⟩

/-!
# Reality and simplicity of the zeros of the entire sum

We use an elementary substitute for Hurwitz's and Rouché's theorems.
Compare each finite polynomial at `z` and at the left endpoint `w` of a
gap. Roots farther left contribute factors of ratio at most one. There
are only `k` earlier roots. Their factors stay bounded when the real
part of `z` stays away from the right endpoint. The remaining linear
factor gives a uniform lower bound on the difference quotient at a zero.
-/


private lemma product_compare {n k : ℕ} (hk : k < n)
    (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {A : ℝ} (hA : 0 ≤ A)
    (hl : ∀ i, i < k → u i ≤ A * v i)
    (hr : ∀ i, k < i → i < n → u i ≤ v i) :
    v k * (∏ i ∈ range n, u i) ≤ A^k * u k * (∏ i ∈ range n, v i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n from hk)
  have h₁ : (∏ i ∈ range k, u i) ≤ A^k * (∏ i ∈ range k, v i) := by
    have h := prod_le_prod (s := range k) (f := u) (g := fun i => A * v i)
      (fun i _ => hu i) (fun i hi => hl i (mem_range.mp hi))
    simpa only [prod_mul_distrib, prod_const, card_range] using h
  have h₂ : (∏ i ∈ range m, u (k+1+i)) ≤ ∏ i ∈ range m, v (k+1+i) := by
    refine prod_le_prod (fun _ _ => hu _) ?_
    intro i hi
    exact hr _ (by omega) (Nat.add_lt_add_left (mem_range.mp hi) _)
  rw [prod_range_add, prod_range_add v, prod_range_succ u, prod_range_succ v]
  calc
    _ ≤ v k * ((A ^ k * (∏ i ∈ range k, v i) * u k) *
        ∏ i ∈ range m, v (k+1+i)) := by
      have h₃ : 0 ≤ ∏ i ∈ range k, v i := prod_nonneg (fun _ _ => hv _)
      have h₄ : 0 ≤ ∏ i ∈ range m, u (k+1+i) := prod_nonneg (fun _ _ => hu _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (hu k)) h₂ h₄
          (mul_nonneg (mul_nonneg (pow_nonneg hA _) h₃) (hu k))) (hv k)
    _ = _ := by ring

private theorem truncation_product {n : ℕ} {x : ℕ → ℝ}
    (he : (segment a 0 n).roots = (range n).val.map x)
    (hs : (segment a 0 n).Splits) (z : ℂ) :
    ‖truncation a n z‖ = ‖((segment a 0 n).map Complex.ofRealHom).leadingCoeff‖ *
      ∏ i ∈ range n, ‖z - (x i : ℂ)‖ := by
  rw [truncation, (hs.map Complex.ofRealHom).eval_eq_prod_roots,
    hs.roots_map Complex.ofRealHom, he, norm_mul, ← norm_prod]
  simp only [Finset.prod, Multiset.map_map, Function.comp_def, Complex.ofRealHom_eq_coe]

/-- The uniform bound for the finitely many factors on the right. -/
private def bound (a : ℕ → ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  (radius a (k+1) / d)^k * radius a (k+1)

private theorem gap_compare (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {n k : ℕ} (hk : k < n) {x : ℕ → ℝ} (hx : ∀ i < n, x i ∈ gap a i)
    (he : (segment a 0 n).roots = (range n).val.map x)
    (hs : (segment a 0 n).Splits)
    {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : -radius a (k+1) ≤ z.re)
    (hsep : ∀ i, i < k → d ≤ ‖z - (x i : ℂ)‖) :
    ‖z - (x k : ℂ)‖ * ‖truncation a n ((-radius a (k+1) : ℝ) : ℂ)‖ ≤
      bound a k d * ‖truncation a n z‖ := by
  let w := -radius a (k+1)
  let u (i : ℕ) := ‖(w : ℂ) - (x i : ℂ)‖
  let v (i : ℕ) := ‖z - (x i : ℂ)‖
  have hpos := radius_succ_pos ha k
  have hu : ∀ i, i ≤ k → u i ≤ radius a (k+1) := by
    intro i hi
    have h := hx i (hi.trans_lt hk)
    have hw : w ≤ x i := (neg_le_neg ((radius_mono ha hc).monotone
      (Nat.succ_le_succ hi))).trans h.1.le
    rw [show u i = |w - x i| by
      simp only [u, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
      abs_of_nonpos (sub_nonpos.mpr hw)]
    dsimp [w]
    linarith [gap_negative ha hc h]
  have hl : ∀ i, i < k → u i ≤ radius a (k+1) / d * v i := by
    intro i hi
    exact (hu i hi.le).trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      exact mul_le_mul_of_nonneg_left (hsep i hi) hpos.le)
  have hr : ∀ i, k < i → i < n → u i ≤ v i := by
    intro i hi hi'
    have hw : x i ≤ w := (hx i hi').2.le.trans
      (neg_le_neg ((radius_mono ha hc).monotone hi))
    rw [show u i = |w - x i| by
      simp only [u, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs],
      abs_of_nonneg (sub_nonneg.mpr hw)]
    exact (sub_le_sub_right hz (x i)).trans
      (by simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm (z - (x i : ℂ)))
  have h := product_compare hk u v (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (div_pos hpos hd).le hl hr
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hu k le_rfl) (pow_nonneg (div_pos hpos hd).le k))
    (prod_nonneg fun _ _ => norm_nonneg _))
  rw [truncation_product he hs, truncation_product he hs, mul_left_comm, mul_left_comm (bound a k d)]
  exact mul_le_mul_of_nonneg_left h' (norm_nonneg _)

/-- Any complex number at positive distance from the negative half-line
is a nonzero value of the entire sum. -/
theorem entire_ne_of_separated (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {z : ℂ} {d : ℝ} (hd : 0 < d) (hz : ∀ y : ℝ, y < 0 → d ≤ ‖z - (y : ℂ)‖) :
    entire a z ≠ 0 := by
  obtain ⟨k, hk⟩ := ((tendsto_add_atTop_iff_nat 1).mpr (radius_tendsto ha hc)
    |>.eventually_ge_atTop (-z.re)).exists
  have hw : -radius a (k+1) ≤ z.re := neg_le.mp hk
  let w : ℂ := ((-radius a (k+1) : ℝ) : ℂ)
  have h : d * ‖entire a w‖ ≤ bound a k d * ‖entire a z‖ := by
    apply le_of_tendsto_of_tendsto ((truncation_tendsto ha hc w).norm.const_mul d)
      ((truncation_tendsto ha hc z).norm.const_mul (bound a k d))
    filter_upwards [eventually_gt_atTop k] with n hn
    obtain ⟨x, hx, he, _, hs, _⟩ := roots_in_gaps ha hc n
    have h' : ∀ i, i < n → d ≤ ‖z - (x i : ℂ)‖ :=
      fun i hi => hz _ (gap_negative ha hc (hx i hi))
    exact (mul_le_mul_of_nonneg_right (h' k hn) (norm_nonneg _)).trans
      (gap_compare ha hc hn hx he hs hd hw (fun i hi => h' i (hi.trans hn)))
  intro he
  rw [he, norm_zero, mul_zero] at h
  exact (mul_pos hd (norm_pos_iff.mpr (entire_ne_at_radius ha hc (k+1)))).not_ge h

theorem entire_root_real_negative (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {z : ℂ} (hz : entire a z = 0) :
    z.im = 0 ∧ z.re < 0 := by
  have hi : z.im = 0 := by
    by_contra h
    refine entire_ne_of_separated ha hc (abs_pos.mpr h) ?_ hz
    intro y _
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.abs_im_le_norm (z - (y : ℂ))
  refine ⟨hi, ?_⟩
  rcases lt_trichotomy z.re 0 with h|h|h
  · exact h
  · have he : z = 0 := Complex.ext h hi
    apply False.elim
    apply entire_ne_at_radius ha hc 0
    simpa [he] using hz
  · apply False.elim
    refine entire_ne_of_separated ha hc h ?_ hz
    intro y hy
    have hh : z.re ≤ z.re - y := by linarith
    exact hh.trans (by simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.re_le_norm (z - (y : ℂ)))

theorem entire_root_gap (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {z : ℂ} (hz : entire a z = 0) : ∃ k, z.re ∈ gap a k := by
  obtain ⟨hi, hr⟩ := entire_root_real_negative ha hc hz
  have ex : ∃ j, -z.re < radius a j :=
    ((radius_tendsto ha hc).eventually_gt_atTop (-z.re)).exists
  have h := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he, radius_zero] at h; linarith
  | succ k =>
    have hm : radius a k ≤ -z.re :=
      le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))
    rw [he] at h
    refine ⟨k, by linarith, ?_⟩
    by_contra! hn
    have heq : z = ((-radius a k : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
        linarith
      · exact hi
    exact entire_ne_at_radius ha hc k (heq ▸ hz)

private lemma right_separation (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {n k : ℕ} (hk : k < n) {x : ℕ → ℝ} (hx : ∀ i < n, x i ∈ gap a i)
    {z : ℂ} {d : ℝ} (hz : z.re + d ≤ -radius a k) :
    ∀ i, i < k → d ≤ ‖z - (x i : ℂ)‖ := by
  intro i hi
  have h₁ : -radius a k ≤ x i := (neg_le_neg ((radius_mono ha hc).monotone hi)).trans
    (hx i (hi.trans hk)).1.le
  rw [norm_sub_rev]
  exact (show d ≤ x i - z.re by linarith).trans
    (by simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm ((x i : ℂ) - z))

/-- The two-point inequality in a closed vertical substrip of one gap. -/
theorem strip_estimate (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {k : ℕ} {d : ℝ} (hd : 0 < d) {y z : ℂ}
    (hy : -radius a (k+1) ≤ y.re) (hy' : y.re + d ≤ -radius a k)
    (hz : -radius a (k+1) ≤ z.re) (hz' : z.re + d ≤ -radius a k) :
    ‖z - y‖ * ‖entire a ((-radius a (k+1) : ℝ) : ℂ)‖ ≤
      (radius a (k+1) / d)^k * radius a (k+1) * (‖entire a z‖ + ‖entire a y‖) := by
  let w : ℂ := ((-radius a (k+1) : ℝ) : ℂ)
  apply le_of_tendsto_of_tendsto ((truncation_tendsto ha hc w).norm.const_mul ‖z-y‖)
    (((truncation_tendsto ha hc z).norm.add (truncation_tendsto ha hc y).norm).const_mul
      (bound a k d))
  filter_upwards [eventually_gt_atTop k] with n hn
  obtain ⟨x, hx, he, _, hs, _⟩ := roots_in_gaps ha hc n
  have h₁ := gap_compare ha hc hn hx he hs hd hz (right_separation ha hc hn hx hz')
  have h₂ := gap_compare ha hc hn hx he hs hd hy (right_separation ha hc hn hx hy')
  have h₃ : ‖z - y‖ ≤ ‖z - (x k : ℂ)‖ + ‖y - (x k : ℂ)‖ := by
    rw [norm_sub_rev y]
    exact norm_sub_le_norm_sub_add_norm_sub z (x k : ℂ) y
  refine (mul_le_mul_of_nonneg_right h₃ (norm_nonneg (truncation a n w))).trans ?_
  rw [add_mul, mul_add]
  exact add_le_add h₁ h₂

theorem unique_entire_root_in_gap (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (k : ℕ) :
    ∃! z : ℂ, z.re ∈ gap a k ∧ entire a z = 0 := by
  obtain ⟨x, hx, he⟩ := entire_root_in_gap ha hc k
  refine ⟨x, ⟨hx, he⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  let d := min (-radius a k - x) (-radius a k - z.re)
  have hd : 0 < d := lt_min (sub_pos.mpr hx.2) (sub_pos.mpr hz.2)
  have he₁ : x + d ≤ -radius a k := by
    exact add_le_of_le_sub_left (min_le_left _ _)
  have he₂ : z.re + d ≤ -radius a k := by
    exact add_le_of_le_sub_left (min_le_right _ _)
  have h := strip_estimate ha hc hd (y := x) (z := z) hx.1.le he₁ hz.1.le he₂
  rw [he, hz', norm_zero, add_zero, mul_zero] at h
  by_contra hn
  exact (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    (norm_pos_iff.mpr (entire_ne_at_radius ha hc (k+1)))).not_ge h

/-- At a zero, the strip inequality bounds the norm of the complex
difference quotient away from zero. -/
theorem entire_root_simple (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {y : ℂ} (hy : entire a y = 0) : deriv (entire a) y ≠ 0 := by
  obtain ⟨k, hk⟩ := entire_root_gap ha hc hy
  let d := (-radius a k - y.re) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hk.2)
  have hy' : y.re + d < -radius a k := by
    dsimp [d]
    linarith [hk.2]
  let w : ℂ := ((-radius a (k+1) : ℝ) : ℂ)
  have ht := (analytic_entire ha hc y).differentiableAt.hasDerivAt.tendsto_slope
  have h : ‖entire a w‖ ≤ bound a k d * ‖deriv (entire a) y‖ := by
    apply ge_of_tendsto (ht.norm.const_mul (bound a k d))
    have hr : Tendsto Complex.re (𝓝[≠] y) (𝓝 y.re) :=
      (Complex.continuous_re.tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [hr.eventually (lt_mem_nhds hk.1),
      (hr.add_const d).eventually (gt_mem_nhds hy'), self_mem_nhdsWithin] with z h₁ h₂ h₃
    have hn : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h₃)
    have h₄ := strip_estimate ha hc hd hk.1.le hy'.le (z := z) h₁.le h₂.le
    rw [hy, norm_zero, add_zero] at h₄
    rw [slope_def_field, hy, sub_zero, norm_div, ← mul_div_assoc, le_div_iff₀ hn, mul_comm]
    exact h₄
  intro he
  rw [he, norm_zero, mul_zero] at h
  exact (norm_pos_iff.mpr (entire_ne_at_radius ha hc (k+1))).not_ge h

/-- The analytic and root assertions, including the shifts. -/
theorem shifted_entire_roots (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (r : ℕ) :
    let b := fun i => a (r+i)
    (series b).radius = ⊤ ∧
    (∀ z : ℂ, AnalyticAt ℂ (entire b) z) ∧
    Set.Infinite {x : ℝ | x < 0 ∧ entire b (x : ℂ) = 0} ∧
    (∀ z : ℂ, entire b z = 0 → z.im = 0 ∧ z.re < 0 ∧ deriv (entire b) z ≠ 0) ∧
    ∀ k, ∃! z : ℂ, z.re ∈ gap b k ∧ entire b z = 0 := by
  intro b
  have hb : ∀ j, 0 < b j := fun j => ha _
  have hd : ∀ j, 4 * b j * b (j+2) < b (j+1)^2 := by
    intro j
    simpa only [b, Nat.add_assoc] using hc (r+j)
  refine ⟨series_radius_top hb hd, analytic_entire hb hd, infinite_negative_roots hb hd,
    fun z hz => ?_, unique_entire_root_in_gap hb hd⟩
  exact ⟨(entire_root_real_negative hb hd hz).1, (entire_root_real_negative hb hd hz).2,
    entire_root_simple hb hd hz⟩

/-!
# Order zero

Positive coefficients make the maximum on a circle occur on the positive
real axis. A uniform geometric majorant, obtained by completing the
square in the logarithm of each term, bounds the logarithm of that
maximum by a quadratic in the logarithm of the radius.
-/

open Real

/-- The value at the positive real endpoint, shown below to be the maximum modulus. -/
def maximumModulus (a : ℕ → ℝ) (R : ℝ) : ℝ := (entire a (R : ℂ)).re

theorem maximumModulus_hasSum (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (R : ℝ) :
    HasSum (fun n => a n * R^n) (maximumModulus a R) := by
  apply Complex.hasSum_ofReal.mp
  simp only [maximumModulus, Complex.ofReal_mul, Complex.ofReal_pow, entire_real ha hc]
  exact entire_hasSum ha hc R

theorem le_maximumModulus (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    a n * R^n ≤ maximumModulus a R :=
  le_hasSum (maximumModulus_hasSum ha hc R) n
    (fun j _ => mul_nonneg (ha j).le (pow_nonneg hR j))

theorem isGreatest_maximumModulus (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2)
    {R : ℝ} (hR : 0 ≤ R) :
    IsGreatest ((fun z : ℂ => ‖entire a z‖) '' Metric.sphere (0 : ℂ) R)
      (maximumModulus a R) := by
  have hp : 0 ≤ maximumModulus a R :=
    (mul_nonneg (ha 0).le (pow_nonneg hR 0)).trans (le_maximumModulus ha hc hR 0)
  constructor
  · refine ⟨R, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR]
    · change ‖entire a (R : ℂ)‖ = _
      rw [← entire_real ha hc R, Complex.norm_real]
      exact Real.norm_of_nonneg hp
  · rintro _ ⟨z, hz, rfl⟩
    have he : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    have ht : HasSum (fun n : ℕ => ‖(a n : ℂ) * z^n‖) (maximumModulus a R) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha _).le, norm_pow, he]
      exact maximumModulus_hasSum ha hc R
    exact (norm_tsum_le_tsum_norm ht.summable).trans_eq ht.tsum_eq

/-- Logarithmic version of the coefficient estimate in the manuscript. -/
theorem log_coefficient_bound (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (n : ℕ) :
    log (a n) ≤ log (a 0) + n * (log (a 1) - log (a 0) + log 2) -
      (n : ℝ)^2 * log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := radius_lower ha hc n
    have ht := log_le_log (mul_pos (pow_pos (by norm_num : (0:ℝ) < 4) n)
      (radius_succ_pos ha 0)) hr
    rw [log_mul (by positivity) (radius_succ_pos ha 0).ne', log_pow,
      show (4 : ℝ) = 2^2 by norm_num, log_pow, Nat.cast_two] at ht
    rw [show radius a (n+1) = 2 * a n / a (n+1) from rfl,
      show radius a 1 = 2 * a 0 / a 1 from rfl,
      log_div (mul_pos (by norm_num) (ha 0)).ne' (ha 1).ne',
      log_div (mul_pos (by norm_num) (ha n)).ne' (ha (n+1)).ne',
      log_mul (by norm_num) (ha 0).ne', log_mul (by norm_num) (ha n).ne'] at ht
    rw [Nat.cast_succ]
    linarith only [ih, ht]

private theorem growth_majorant (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) {R : ℝ} (hR : 0 < R)
    (hb : log (a 1) - log (a 0) + 2 * log 2 ≤ log R) (n : ℕ) :
    a n * R^n ≤ a 0 * exp ((log R)^2 / log 2) * (1 / 2)^n := by
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  have hs : 2 * n * log R - (n:ℝ)^2 * log 2 ≤ (log R)^2 / log 2 := by
    apply (le_div_iff₀ hp).mpr
    linarith only [sq_nonneg (n * log 2 - log R)]
  have he := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have h₀ := ha 0
  apply (log_le_log_iff (mul_pos (ha n) (pow_pos hR n)) (by positivity)).mp
  rw [log_mul (ha n).ne' (pow_pos hR n).ne', log_pow,
    log_mul (by positivity) (by positivity), log_mul h₀.ne' (exp_pos _).ne',
    log_exp, log_pow, log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), log_one]
  linarith only [hs, he, log_coefficient_bound ha hc n]

theorem maximumModulus_le (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) {R : ℝ} (hR : 0 < R)
    (hb : log (a 1) - log (a 0) + 2 * log 2 ≤ log R) :
    maximumModulus a R ≤ a 0 * exp ((log R)^2 / log 2) * 2 :=
  hasSum_le (growth_majorant ha hc hR hb) (maximumModulus_hasSum ha hc R)
    (hasSum_geometric_two.mul_left _)

theorem log_maximumModulus_bound (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, log (maximumModulus a R) ≤ C * (log R)^2 := by
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  let c := |log (a 0) + log 2|
  refine ⟨c + 1 / log 2, add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr hp), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (log (a 1) - log (a 0) + 2 * log 2)] with R hR hl hb
  have ht := maximumModulus_le ha hc hR hb
  have h₀ := ha 0
  have hm : 0 < maximumModulus a R :=
    (mul_pos h₀ (pow_pos hR 0)).trans_le (le_maximumModulus ha hc hR.le 0)
  have hs := log_le_log hm ht
  rw [log_mul (by positivity) (by norm_num), log_mul h₀.ne' (exp_pos _).ne', log_exp] at hs
  have hq : 1 ≤ (log R)^2 := one_le_pow₀ hl
  have he : log (a 0) + log 2 ≤ c * (log R)^2 :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hq)
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  linarith only [he, hs]

theorem maximumModulus_tendsto (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    Tendsto (maximumModulus a) atTop atTop := by
  have ht : Tendsto (fun x : ℝ => a 1 * x) atTop atTop :=
    Tendsto.const_mul_atTop (ha 1) tendsto_id
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  simpa only [pow_one] using le_maximumModulus ha hc hR 1

/-- The limit exists and is zero, hence the classical limsup defining
the order of the entire function is zero. -/
theorem order_zero (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) :
    Tendsto (fun R : ℝ => log (log (maximumModulus a R)) / log R) atTop (𝓝 0) := by
  obtain ⟨C, hC, he⟩ := log_maximumModulus_bound ha hc
  have h₁ : Tendsto (fun R : ℝ => log C / log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₂ : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h₃ : Tendsto (fun R : ℝ => log C / log R + 2 * (log (log R) / log R))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      h₁.add ((h₂.comp tendsto_log_atTop).const_mul 2)
  have h₄ : ∀ᶠ R in atTop, 1 ≤ log (maximumModulus a R) :=
    (tendsto_log_atTop.comp (maximumModulus_tendsto ha hc)).eventually_ge_atTop 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
  · filter_upwards [h₄, tendsto_log_atTop.eventually_gt_atTop 0] with R hR hl
    exact div_nonneg (log_nonneg hR) hl.le
  · filter_upwards [h₄, tendsto_log_atTop.eventually_gt_atTop 0, he] with R hR hl hb
    have hh := log_le_log (zero_lt_one.trans_le hR) hb
    rw [log_mul hC.ne' (pow_ne_zero _ hl.ne'), log_pow, Nat.cast_two] at hh
    convert div_le_div_of_nonneg_right hh hl.le using 1
    ring

/-- The order-zero assertion for every shift. -/
theorem shifted_order_zero (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) (r : ℕ) :
    Tendsto (fun R : ℝ => log (log (maximumModulus (fun i => a (r+i)) R)) / log R)
      atTop (𝓝 0) := by
  apply order_zero (fun j => ha (r+j))
  intro j
  simpa only [Nat.add_assoc] using hc (r+j)

/-- If a rational polynomial splits over the reals, **every** complex
embedding of its splitting field has real image. -/
theorem splittingField_totally_real {p : ℚ[X]} (hs : (p.map (algebraMap ℚ ℝ)).Splits)
    (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L p]
    (σ : L →ₐ[ℚ] ℂ) (x : L) : (σ x).im = 0 := by
  let τ : L →ₐ[ℚ] ℝ := IsSplittingField.lift L p hs
  let ι : ℝ →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have h : σ.range = (ι.comp τ).range := by
    rw [← IsSplittingField.adjoin_rootSet_eq_range L p σ,
      IsSplittingField.adjoin_rootSet_eq_range L p (ι.comp τ)]
  have h' : σ x ∈ (ι.comp τ).range := by
    rw [← h]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h'
  rw [← hy]
  exact Complex.ofReal_im (τ y)

/-- Total reality for every rational segment satisfying the strict criterion. -/
theorem segment_totally_real (ha : ∀ j, 0 < a j)
    (hc : ∀ j, 4 * a j * a (j+2) < a (j+1)^2) {r n : ℕ} {p : ℚ[X]}
    (he : p.map (algebraMap ℚ ℝ) = segment a r n)
    (L : Type*) [Field L] [Algebra ℚ L] [IsSplittingField ℚ L p]
    (σ : L →ₐ[ℚ] ℂ) (x : L) : (σ x).im = 0 := by
  refine splittingField_totally_real (p := p) ?_ L σ x
  rw [he]
  exact (segment_roots ha hc r n).2.1

end TaylorGalois.Hutchinson
