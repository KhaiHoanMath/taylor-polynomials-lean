import TaylorGalois.PrimeZeta341
import TaylorGalois.TauberianWienerIkehara
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Nonvanishing at the line of convergence

The de la Vallée Poussin argument for a zeta function with nonnegative
coefficients for its negative logarithmic derivative. We apply the
trigonometric inequality directly to the logarithmic derivative.
A zero of order `k` contributes `-k` to the corresponding rescaled radial limit.
-/

noncomputable section
open Filter Complex Set
open scoped Topology LSeries.notation

namespace TaylorGalois.PrimeZeta

variable {F ζ : ℂ → ℂ} {f : ℕ → ℝ}

private lemma tendsto_right_zero :
    Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private lemma tendsto_right (z : ℂ) :
    Tendsto (fun t : ℝ ↦ z + (t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
  simpa using tendsto_const_nhds (x := z) |>.add tendsto_right_zero

private lemma logDeriv_continuous_at {z : ℂ} (ha : AnalyticAt ℂ F z) (hne : F z ≠ 0) :
    ContinuousAt (logDeriv F) z :=
  ha.deriv.continuousAt.div ha.continuousAt hne

private lemma radial_order {z : ℂ} (hz : z.re = 1) (ha : AnalyticAt ℂ F z)
    (hne : ∀ s : ℂ, 1 < s.re → F s ≠ 0) :
    ∃ k : ℕ, (F z = 0 → 0 < k) ∧
      Tendsto (fun t : ℝ ↦ (t : ℂ) * logDeriv F (z + t)) (𝓝[>] 0) (𝓝 (k : ℂ)) := by
  have hnot : ¬ ∀ᶠ w in 𝓝 z, F w = 0 := by
    intro h
    obtain ⟨t, ht, he⟩ := (eventually_mem_nhdsWithin.and ((tendsto_right z).eventually h)).exists
    exact hne (z + t) (by simpa [hz] using ht) he
  obtain ⟨k, g, hg, hg₀, heq⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  refine ⟨k, ?_, ?_⟩
  · intro h
    by_contra! hk
    have h₀ : F z = (z - z) ^ k • g z := heq.self_of_nhds
    rw [Nat.eq_zero_of_le_zero hk, pow_zero, one_smul, h] at h₀
    exact hg₀ h₀.symm
  · have hlog : logDeriv F =ᶠ[𝓝 z] logDeriv (fun w ↦ (w - z) ^ k * g w) :=
      logDeriv_congr_nhds heq
    have hlim : Tendsto (fun t : ℝ ↦ (k : ℂ) + t * logDeriv g (z + t)) (𝓝[>] 0) (𝓝 (k : ℂ)) := by
      simpa using tendsto_const_nhds (x := (k : ℂ)) |>.add (tendsto_right_zero.mul
        ((logDeriv_continuous_at hg hg₀).tendsto.comp (tendsto_right z)))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, (tendsto_right z).eventually hlog,
      (tendsto_right z).eventually hg.eventually_analyticAt,
      (tendsto_right z).eventually (hg.continuousAt.eventually_ne hg₀)]
      with t ht h₁ h₂ h₃
    have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
    have ht' : z + (t : ℂ) - z ≠ 0 := by simpa using ht₀
    have hd : HasDerivAt (fun w : ℂ ↦ w - z) 1 (z + t) := (hasDerivAt_id' _).sub_const _
    rw [h₁, logDeriv_mul (f := fun w ↦ (w - z) ^ k) _ (pow_ne_zero _ ht') h₃
      (hd.differentiableAt.pow _) h₂.differentiableAt,
      logDeriv_fun_pow hd.differentiableAt, logDeriv_apply (fun w ↦ w - z), hd.deriv]
    simp only [add_sub_cancel_left]
    field_simp


/-- Negative logarithmic derivative when the simple pole has been removed. -/
private def D (F : ℂ → ℂ) (s : ℂ) := 1 / (s - 1) - logDeriv F s

private lemma radial_zero {z : ℂ} (hz : z.re = 1) (hz₁ : z ≠ 1)
    (ha : AnalyticAt ℂ F z) (hne : ∀ s : ℂ, 1 < s.re → F s ≠ 0) :
    ∃ k : ℕ, (F z = 0 → 0 < k) ∧
      Tendsto (fun t : ℝ ↦ t * (D F (z + t)).re) (𝓝[>] 0) (𝓝 (-(k : ℝ))) := by
  obtain ⟨k, hk, hlim⟩ := radial_order hz ha hne
  refine ⟨k, hk, ?_⟩
  have hpole : Tendsto (fun t : ℝ ↦ (t : ℂ) * (1 / (z + t - 1))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_right_zero.mul (tendsto_const_nhds (x := (1 : ℂ)) |>.div
      ((tendsto_right z).sub_const 1) (sub_ne_zero.mpr hz₁))
  have h : Tendsto (fun t : ℝ ↦ (t : ℂ) * D F (z + t)) (𝓝[>] 0) (𝓝 (-(k : ℂ))) := by
    simpa only [D, mul_sub, zero_sub] using hpole.sub hlim
  simpa [Function.comp_def] using (continuous_re.tendsto _).comp h

private lemma radial_pole (ha : AnalyticAt ℂ F 1) (hne : F 1 ≠ 0) :
    Tendsto (fun t : ℝ ↦ t * (D F (1 + t)).re) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ ↦ (t : ℂ) * D F (1 + t)) (𝓝[>] 0) (𝓝 1) := by
    have h₀ : Tendsto (fun t : ℝ ↦ 1 - (t : ℂ) * logDeriv F (1 + t)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℂ)) |>.sub
        (tendsto_right_zero.mul ((logDeriv_continuous_at ha hne).tendsto.comp (tendsto_right 1)))
    refine h₀.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
    rw [D, mul_sub, add_sub_cancel_left, one_div, mul_inv_cancel₀ ht₀]
  simpa [Function.comp_def] using (continuous_re.tendsto _).comp h


private lemma logDeriv_series (ha : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ F s)
    (he : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * ζ s)
    (hseries : ∀ s : ℂ, 1 < s.re → ζ s ≠ 0 ∧
      HasSum (LSeries.term ↗f s) (-(deriv ζ s) / ζ s)) :
    (∀ s : ℂ, 1 < s.re → F s ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → HasSum (LSeries.term ↗f s) (D F s)) := by
  have hne {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
    sub_ne_zero.mpr fun e ↦ by rw [e, one_re] at hs; exact lt_irrefl _ hs
  have hne' (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
    rw [he s hs]
    exact mul_ne_zero (hne hs) (hseries s hs).1
  refine ⟨hne', fun s hs ↦ ?_⟩
  have he' : ζ =ᶠ[𝓝 s] fun w ↦ F w / (w - 1) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with w hw
    rw [he w hw, mul_div_cancel_left₀ _ (hne hw)]
  have hd : HasDerivAt (fun w : ℂ ↦ w - 1) 1 s := (hasDerivAt_id' _).sub_const _
  have : -(deriv ζ s) / ζ s = D F s := by
    rw [neg_div, ← logDeriv_apply, (logDeriv_congr_nhds he').self_of_nhds,
      logDeriv_div (g := fun w ↦ w - 1) _ (hne' s hs) (hne hs)
      (ha s hs.le).differentiableAt hd.differentiableAt,
      logDeriv_apply (fun w ↦ w - 1), hd.deriv, neg_sub, D]
  rw [← this]
  exact (hseries s hs).2


/-- The radial limits and the three-frequency inequality exclude every
zero of the regularization on the line of convergence. -/
private theorem no_boundary_zero (hf : 0 ≤ f)
    (ha : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ F s)
    (h₁ : F 1 ≠ 0) (hne : ∀ s : ℂ, 1 < s.re → F s ≠ 0)
    (hD : ∀ s : ℂ, 1 < s.re → HasSum (LSeries.term ↗f s) (D F s))
    (z : ℂ) (hz : 1 ≤ z.re) : F z ≠ 0 := by
  rcases hz.eq_or_lt with hz' | hz'
  · by_cases hz₁ : z = 1
    · rwa [hz₁]
    let u := z - 1
    have hu : u.re = 0 := by simp [u, ← hz']
    have hw : (1 + (u + u)).re = 1 := by simp [hu]
    have hw₁ : 1 + (u + u) ≠ 1 := by
      intro he
      have h : 2 * (z - 1) = 0 := by unfold u at he; linear_combination he
      exact hz₁ (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero))
    obtain ⟨k, hk, hk'⟩ := radial_zero hz'.symm hz₁ (ha z hz) hne
    obtain ⟨m, _, hm'⟩ := radial_zero hw hw₁ (ha _ hw.ge) hne
    have hp := radial_pole (ha 1 le_rfl) h₁
    have hm : 0 ≤ 3 * (1 : ℝ) + 4 * (-(k : ℝ)) + (-(m : ℝ)) := by
      refine ge_of_tendsto (((hp.const_mul 3).add (hk'.const_mul 4)).add hm') ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have h := mul_nonneg ht'.le (three_four_one hf hD
        (show 1 < 1 + t from lt_add_of_pos_right _ ht') hu)
      rw [ofReal_add, ofReal_one, show 1 + (t : ℂ) + u = z + t by unfold u; ring,
        show 1 + (t : ℂ) + (u + u) = 1 + (u + u) + t by ring] at h
      linarith only [h]
    intro hh
    have hkp : (1 : ℝ) ≤ k := by exact_mod_cast hk hh
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · exact hne z hz'


/-- Analytic criterion used below for the prime ideal theorem. -/
theorem isWienerIkehara_of_regularized {C : ℝ} (hf : 0 ≤ f)
    (hB : ∀ n, ∑ i ∈ Finset.range n, f i ≤ C * n)
    (ha : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ F s)
    (he : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * ζ s)
    (h₁ : F 1 ≠ 0)
    (hseries : ∀ s : ℂ, 1 < s.re → ζ s ≠ 0 ∧
      HasSum (LSeries.term ↗f s) (-(deriv ζ s) / ζ s)) :
    IsWienerIkehara f C 1 (fun s ↦ -logDeriv F s) := by
  obtain ⟨hne, hD⟩ := logDeriv_series ha he hseries
  refine ⟨hf, hB, ?_, ?_⟩
  · intro s hs
    exact (logDeriv_continuous_at (ha s hs) (no_boundary_zero hf ha h₁ hne hD s hs)).neg.continuousWithinAt
  · intro s hs
    change -logDeriv F s = LSeries ↗f s - ((1 : ℝ) : ℂ) / (s - 1)
    rw [LSeries, (hD s hs).tsum_eq, D, ofReal_one]
    ring

end TaylorGalois.PrimeZeta

