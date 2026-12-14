import TaylorGalois.AutomaticRecurrent
import TaylorGalois.AutomaticEndpointRational

/-!
# The recurrent-state characterization of endpoint frequencies

For a finite stochastic matrix and a nonnegative output vector, all power
outputs tend to zero exactly when the output is zero at every recurrent
state. Applied to a reachable digit system, this is the graph criterion
for frequency zero. Complementing the output gives frequency one.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- A nonnegative coboundary vanishes on each closed communicating class. -/
theorem nonnegative_coboundary_zero_on_recurrent {P : Matrix σ σ ℝ}
    (hP : Stochastic P) {v h : σ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (he : (1-P) *ᵥ h = v) {i : σ} (hi : Recurrent P i) : v i = 0 := by
  have hsuper (j : σ) : (P *ᵥ h) j ≤ h j := by
    have hj := congrFun he j
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hj
    linarith [hv j]
  have hS : (reachableSet P i).Nonempty :=
    ⟨i, (mem_reachableSet P i i).mpr (reaches_refl P i)⟩
  obtain ⟨j, hj, hmin⟩ := (reachableSet P i).exists_min_image h hS
  have hij := (mem_reachableSet P i j).mp hj
  obtain ⟨n, hn⟩ := hi j hij
  have hnonneg (k : σ) : 0 ≤ (P ^ n) j k * (h k - h j) := by
    by_cases hk : 0 < (P ^ n) j k
    · apply mul_nonneg ((hP.pow n).1 j k)
      exact sub_nonneg.mpr (hmin k ((mem_reachableSet P i k).mpr
        (reaches_trans hP hij ⟨n, hk⟩)))
    · have hz : (P ^ n) j k = 0 := le_antisymm (not_lt.mp hk) ((hP.pow n).1 j k)
      simp [hz]
  have hsum : ∑ k, (P ^ n) j k * (h k - h j) ≤ 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, (hP.pow n).2, one_mul]
    exact sub_nonpos.mpr (pow_mulVec_le_of_superharmonic hP hsuper n j)
  have hterm : (P ^ n) j i * (h i - h j) = 0 :=
    le_antisymm ((single_le_sum (fun k _ => hnonneg k) (mem_univ i)).trans hsum)
      (hnonneg i)
  have hsame : h i = h j := sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hn.ne')
  have hlow : h i ≤ (P *ᵥ h) i := by
    calc
      h i = ∑ k, P i k * h i := by rw [← sum_mul, hP.2, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro k _
        by_cases hk : 0 < P i k
        · have hreach : Reaches P i k := ⟨1, by simpa using hk⟩
          exact mul_le_mul_of_nonneg_left (hsame.le.trans (hmin k
            ((mem_reachableSet P i k).mpr hreach))) (hP.1 i k)
        · have hz : P i k = 0 := le_antisymm (not_lt.mp hk) (hP.1 i k)
          simp [hz]
  have hvalue := congrFun he i
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hvalue
  linarith [hsuper i]

theorem transient_power_geometric {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ i, (P ^ N *ᵥ transient P) i ≤ r * transient P i)
    (k : ℕ) : ∀ i, ((P ^ N) ^ k *ᵥ transient P) i ≤ r ^ k * transient P i := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      _ ≤ (P ^ N *ᵥ (fun j => r ^ k * transient P j)) i :=
        (hP.pow N).mulVec_mono ih i
      _ = r ^ k * (P ^ N *ᵥ transient P) i := by
        simp only [Matrix.mulVec, dotProduct, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ r ^ k * (r * transient P i) :=
        mul_le_mul_of_nonneg_left (hc i) (pow_nonneg hr k)
      _ = r ^ (k+1) * transient P i := by ring

/-- Vanishing on the recurrent states supplies a real coboundary, with no
stationary measure or convergence premise. -/
theorem exists_coboundary_of_zero_on_recurrent {P : Matrix σ σ ℝ}
    (hP : Stochastic P) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hzero : ∀ i, Recurrent P i → v i = 0) :
    ∃ h : σ → ℝ, (1-P) *ᵥ h = v := by
  obtain ⟨N, _, r, hr, hr1, hc⟩ := exists_transient_contraction hP
  let C : ℝ := ∑ i, |v i|
  have hC : 0 ≤ C := sum_nonneg fun i _ => abs_nonneg (v i)
  have hvb (i : σ) : v i ≤ C * transient P i := by
    by_cases hi : Recurrent P i
    · simp [transient, hi, hzero i hi]
    · simpa [transient, hi] using
        (le_abs_self (v i)).trans (single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i))
  have hbound (k : ℕ) (i : σ) : ((P ^ N) ^ k *ᵥ v) i ≤ C * (r ^ k * transient P i) := by
    calc
      _ ≤ ((P ^ N) ^ k *ᵥ (fun j => C * transient P j)) i :=
        ((hP.pow N).pow k).mulVec_mono hvb i
      _ = C * ((P ^ N) ^ k *ᵥ transient P) i := by
        simp only [Matrix.mulVec, dotProduct, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ C * (r ^ k * transient P i) := mul_le_mul_of_nonneg_left
        (transient_power_geometric hP hr hc k i) hC
  have hlim : ∀ i, Tendsto (fun k => ((P ^ N) ^ k *ᵥ v) i) atTop (𝓝 0) := by
    intro i
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (transient P i)
    have ht' := ht.const_mul C
    simp only [zero_mul, mul_zero] at ht'
    exact squeeze_zero (fun k => ((hP.pow N).pow k).mulVec_nonneg hv i) (fun k => hbound k i) ht'
  obtain ⟨h, hh⟩ := exists_coboundary_of_tendsto_zero (P ^ N) v hlim
  refine ⟨∑ k ∈ range N, P ^ k *ᵥ h, ?_⟩
  rw [coboundary_partial_sum]
  simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using hh

/-- The graph characterization of zero output in a finite Markov system. -/
theorem tendsto_zero_iff_zero_on_recurrent {P : Matrix σ σ ℝ}
    (hP : Stochastic P) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (∀ i, Tendsto (fun n => (P ^ n *ᵥ v) i) atTop (𝓝 0)) ↔
      ∀ i, Recurrent P i → v i = 0 := by
  rw [tendsto_zero_iff_coboundary hP hv]
  constructor
  · rintro ⟨h, he⟩ i hi
    exact nonnegative_coboundary_zero_on_recurrent hP hv he hi
  · exact exists_coboundary_of_zero_on_recurrent hP hv

end TaylorGalois.Automatic

namespace TaylorGalois.Frequency.DigitSystem
open Automatic

variable {q : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (D : DigitSystem q σ)

/-- Frequency zero is equivalent to zero output on every recurrent state. -/
theorem mean_zero_iff_recurrent_output (hq : 1 < q) :
    Tendsto (mean D.stream) atTop (𝓝 0) ↔
      ∀ i, Recurrent D.transition i → D.output i = 0 := by
  rw [D.mean_zero_iff_coboundary hq]
  constructor
  · rintro ⟨h, he⟩ i hi
    exact nonnegative_coboundary_zero_on_recurrent (D.transition_stochastic (by omega))
      (fun j => (D.bounded j).1) he hi
  · exact exists_coboundary_of_zero_on_recurrent (D.transition_stochastic (by omega))
      (fun j => (D.bounded j).1)

/-- Frequency one is equivalent to unit output on every recurrent state. -/
theorem mean_one_iff_recurrent_output (hq : 1 < q) :
    Tendsto (mean D.stream) atTop (𝓝 1) ↔
      ∀ i, Recurrent D.transition i → D.output i = 1 := by
  rw [D.mean_one_iff_coboundary hq]
  constructor
  · rintro ⟨h, he⟩ i hi
    have hz := nonnegative_coboundary_zero_on_recurrent
      (D.transition_stochastic (by omega)) (fun j => sub_nonneg.mpr (D.bounded j).2) he hi
    linarith
  · intro hz
    apply exists_coboundary_of_zero_on_recurrent (D.transition_stochastic (by omega))
      (fun j => sub_nonneg.mpr (D.bounded j).2)
    intro i hi
    simp [hz i hi]

end TaylorGalois.Frequency.DigitSystem
