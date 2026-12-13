import TaylorGalois.AlphabetOscillation
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Almost-sure vanishing of the other frequency

We isolate the random-polynomial input as a bound on probabilities at
individual degrees. In fact any summable sequence of the corresponding
harmonic weights suffices. Independence between degrees is not needed.
-/

noncomputable section
namespace TaylorGalois.Alphabet
open Finset Filter Topology Frequency MeasureTheory
open scoped Classical ENNReal

variable {L : ℕ} [NeZero L]

/-- Kronecker's lemma in the special case used for section frequencies. -/
theorem mean_zero_of_summable (f : ℕ → ℝ)
    (hf : Summable fun n => f n / ((n:ℝ)+1)) :
    Tendsto (mean f) atTop (𝓝 0) := by
  let s := fun N => ∑ n ∈ range N, f n / ((n:ℝ)+1)
  have hs : Tendsto s atTop (𝓝 (∑' n, f n / ((n:ℝ)+1))) :=
    hf.hasSum.tendsto_sum_nat
  have he : ∀ N : ℕ, ∑ n ∈ range N, f n =
      (N:ℝ) * s N - ∑ n ∈ range N, s n := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsuc : s (N+1) = s N + f N / ((N:ℝ)+1) := sum_range_succ _ _
      rw [sum_range_succ, sum_range_succ s, ih, hsuc, Nat.cast_succ]
      have : (N:ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  have h := hs.sub hs.cesaro
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [mean, he N, mul_sub, inv_mul_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]

/-- Degree j+1 contributes to the other frequency if it has the third
label and is not one of the two degrees omitted from the count. -/
def event (L : ℕ) [NeZero L] (j : ℕ) : Set (Word L) :=
  {w | j+1 ∈ (Means.O (row ℚ w) ∩ Set.Ici 3)}

theorem event_measurable (j : ℕ) : MeasurableSet (event L j) := by
  have h := isOpen_row (L := L) ℚ (n := j+1)
    (fun p => ¬ (Means.symmetric p ∨ Means.alternating p))
  exact (h.inter (isOpen_const (p := 3 ≤ j+1))).measurableSet

variable (μ : Measure (Word L))

/-- The random-polynomial estimate used in Proposition 2.12.
This is the sole probabilistic hypothesis in the deduction. -/
def PowerBound : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ n : ℕ, 3 ≤ n →
    (μ {w | n ∈ Means.O (row ℚ w)}).toReal ≤ K / (n : ℝ)^c

def weight (j : ℕ) := 1 / ((j:ℝ)+1)

private theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  positivity

theorem PowerBound.summable (h : PowerBound μ) :
    Summable fun j => weight j * (μ (event L j)).toReal := by
  obtain ⟨c,K,hc,hK,H⟩ := h
  have hp := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < c+1)).mul_left K
  have hp' := (summable_nat_add_iff 1).mpr hp
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg _) ENNReal.toReal_nonneg)
    (fun j => ?_) hp'
  by_cases hj : 3 ≤ j+1
  · have he : event L j = {w : Word L | j+1 ∈ Means.O (row ℚ w)} := by
      ext
      simp [event,hj]
    rw [he]
    refine (mul_le_mul_of_nonneg_left (H (j+1) hj) (weight_nonneg j)).trans ?_
    simp only [weight, Nat.cast_add, Nat.cast_one]
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    exact le_of_eq (by field_simp)
  · have he : event L j = ∅ := by ext; simp [event,hj]
    rw [he, measure_empty, ENNReal.toReal_zero, mul_zero]
    positivity

/-- The event indicator divided by its degree. -/
def cost (L : ℕ) [NeZero L] (j : ℕ) : Word L → ℝ≥0∞ :=
  (event L j).indicator (fun _ => ENNReal.ofReal (weight j))

private theorem cost_measurable (j : ℕ) : Measurable (cost L j) :=
  measurable_const.indicator (event_measurable j)

theorem ae_zero_of_summable [IsFiniteMeasure μ]
    (h : Summable fun j => weight j * (μ (event L j)).toReal) :
    ∀ᵐ w ∂μ, Tendsto (rate ℚ w) atTop (𝓝 0) := by
  have he (j : ℕ) : (∫⁻ w, cost L j w ∂μ) =
      ENNReal.ofReal (weight j * (μ (event L j)).toReal) := by
    rw [cost, lintegral_indicator (event_measurable _), lintegral_const,
      Measure.restrict_apply_univ, ENNReal.ofReal_mul (weight_nonneg _),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hfin : (∫⁻ w, ∑' j, cost L j w ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (cost_measurable j).aemeasurable)]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => mul_nonneg (weight_nonneg _) ENNReal.toReal_nonneg) h]
    exact ENNReal.ofReal_ne_top
  have hm : Measurable (fun w : Word L => ∑' j, cost L j w) :=
    Measurable.tsum (fun j => cost_measurable j)
  filter_upwards [ae_lt_top hm hfin] with w hw
  have hs := ENNReal.summable_toReal hw.ne
  apply mean_zero_of_summable
  refine hs.congr fun j => ?_
  by_cases hj : w ∈ event L j
  · rw [cost, Set.indicator_of_mem hj, ENNReal.toReal_ofReal (weight_nonneg _),
        digit, if_pos (show j+1 ∈ Means.O (row ℚ w) ∩ Set.Ici 3 from hj)]
    rfl
  · rw [cost, Set.indicator_of_notMem hj,digit, if_neg (show j+1 ∉ Means.O (row ℚ w) ∩ Set.Ici 3 from hj)]
    simp

theorem ae_zero [IsFiniteMeasure μ] (h : PowerBound μ) :
    ∀ᵐ w ∂μ, Tendsto (rate ℚ w) atTop (𝓝 0) :=
  ae_zero_of_summable μ (PowerBound.summable μ h)

end TaylorGalois.Alphabet
