import TaylorGalois.AlphabetProbability
import TaylorGalois.BaseChange
import TaylorGalois.AbsoluteAction
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Field invariance and the convergence radius for bounded coefficients
-/

noncomputable section
namespace TaylorGalois.Alphabet
open Polynomial Filter Topology Frequency MeasureTheory
open scoped Classical ENNReal NNReal

variable {L : ℕ} [NeZero L]

def series (w : Word L) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun i => (((letter w i).val+1 : ℕ) : ℂ))

theorem series_radius (w : Word L) : (series w).radius = 1 := by
  have he (n : ℕ) : ‖series w n‖ * ((1 : ℝ≥0) : ℝ) ^ n = (((letter w n).val+1 : ℕ) : ℝ) := by
    rw [series, FormalMultilinearSeries.ofScalars_norm]
    simp only [Complex.norm_natCast, NNReal.coe_one, one_pow, mul_one]
  apply le_antisymm
  · by_contra! h
    have hs := (series w).summable_norm_mul_pow (r := 1) (by simpa using h)
    have hz : (1:ℝ) ≤ 0 := by
      apply ge_of_tendsto hs.tendsto_atTop_zero
      refine .of_forall fun n => ?_
      rw [he]
      exact_mod_cast Nat.succ_pos _
    exact one_pos.not_ge hz
  · rw [← ENNReal.coe_one]
    apply (series w).le_radius_of_bound L
    intro n
    rw [he]
    exact_mod_cast (letter w n).isLt

theorem good_iff {F : Type*} [Field F] [CharZero F] (f : F[X]) (h : 0 < f.natDegree) :
    Means.symmetric f ∨ Means.alternating f ↔
    f.Separable ∧ Central.alt f ≤ Central.image f := by
  constructor
  · rintro (⟨hs,he⟩ | ⟨hs,he⟩)
    · exact ⟨hs,by rw [he]; exact le_top⟩
    · exact ⟨hs,he.ge⟩
  · rintro ⟨hs,ha⟩
    let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
    have hd := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f hs h ha
    by_cases hD : IsSquare f.discr
    · exact Or.inr ⟨hs,hd.1 hD⟩
    · exact Or.inl ⟨hs,hd.2 hD⟩

variable (F : Type*) [Field F] [NumberField F]

theorem map_row (w : Word L) (n : ℕ) :
    (row ℚ w n).map (algebraMap ℚ F) = row F w n := by
  simp [row, Polynomial.map_sum]

/-- Simultaneous transfer needs no uniformity in the number field. -/
theorem other_iff (w : Word L) {n : ℕ} (hn : 5 ≤ n) (hd : Module.finrank ℚ F < n) :
    n ∈ Means.O (row ℚ w) ↔ n ∈ Means.O (row F w) := by
  change ¬ (Means.symmetric (row ℚ w n) ∨ Means.alternating (row ℚ w n)) ↔
    ¬ (Means.symmetric (row F w n) ∨ Means.alternating (row F w n))
  rw [good_iff _ (by rw [degree_row]; omega), good_iff _ (by rw [degree_row]; omega),
    ← map_row F, separable_map]
  refine not_congr (and_congr_right fun hs => ⟨?_,?_⟩)
  · exact alternating_base_change F _ hs (by rwa [degree_row]) (by rwa [degree_row])
  · exact Transfer.descend _ F hs (by rwa [degree_row])

theorem rate_error (w : Word L) :
    Tendsto (fun n => rate ℚ w n - rate F w n) atTop (𝓝 0) := by
  apply tendsto_freq_sub_of_eventuallyEq
  filter_upwards [eventually_ge_atTop 5, eventually_gt_atTop (Module.finrank ℚ F)]
    with n hn hd using other_iff F w hn hd

theorem zero_iff (w : Word L) :
    Tendsto (rate ℚ w) atTop (𝓝 0) ↔ Tendsto (rate F w) atTop (𝓝 0) := by
  have he := rate_error F w
  refine ⟨?_,tendsto_of_error he⟩
  apply tendsto_of_error
  simpa only [neg_sub, neg_zero] using he.neg

private theorem visit_transfer {K K' : Type*} [Field K] [Field K'] (w : Word L)
    (he : Tendsto (fun n => rate K w n - rate K' w n) atTop (𝓝 0))
    (h : oscillates K w) : oscillates K' w := by
  constructor
  · apply (lower_iff K' w).mpr
    intro ε hε M
    obtain ⟨m,hm⟩ := eventually_atTop.1 (he.eventually (lt_mem_nhds (by linarith : -ε/2 < 0)))
    obtain ⟨N,hN,hn⟩ := (lower_iff K w).mp h.1 (ε/2) (half_pos hε) (max M m)
    have ht : -ε/2 < rate K w N - rate K' w N := hm N (le_trans (le_max_right _ _) hN)
    exact ⟨N,le_trans (le_max_left _ _) hN,by linarith⟩
  · apply (upper_iff K' w).mpr
    intro ε hε M
    obtain ⟨m,hm⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨N,hN,hn⟩ := (upper_iff K w).mp h.2 (ε/2) (half_pos hε) (max M m)
    have ht : rate K w N - rate K' w N < ε/2 := hm N (le_trans (le_max_right _ _) hN)
    exact ⟨N,le_trans (le_max_left _ _) hN,by linarith⟩

theorem oscillates_iff (w : Word L) : oscillates ℚ w ↔ oscillates F w :=
  ⟨visit_transfer w (rate_error F w),
    visit_transfer w (by simpa only [neg_sub, neg_zero] using (rate_error F w).neg)⟩

theorem proposition_of_powerBound (μ : Measure (Word L))
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (h : PowerBound μ) :
    (∀ᵐ w ∂μ, Tendsto (rate F w) atTop (𝓝 0)) ∧
    Dense {w : Word L | oscillates F w} ∧ IsGδ {w : Word L | oscillates F w} := by
  have hae := (ae_zero μ h).mono (fun w hw => (zero_iff F w).mp hw)
  exact ⟨hae,oscillation_of_dense_zero F (Measure.dense_of_ae hae)⟩

end TaylorGalois.Alphabet
