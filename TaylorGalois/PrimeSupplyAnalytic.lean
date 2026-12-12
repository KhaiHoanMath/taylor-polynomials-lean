import TaylorGalois.PrimeSupplyMellin

/-!
# Analytic extension of the regularized Dedekind zeta function

The main term of the ideal count contributes `cs/(s-1)`. The
Mellin transform of the remainder continues across the full line
`re s = 1`. At `s = 1` uniqueness of the real-axis limit identifies
the regular value with the positive residue in the class number formula.
-/

namespace TaylorGalois.PrimeZeta

open Filter Ideal Topology nonZeroDivisors Asymptotics NumberField Set MeasureTheory

noncomputable section
variable (K : Type*) [Field K] [NumberField K] {c δ : ℝ}

def regularized (c : ℝ) (s : ℂ) : ℂ :=
  (c : ℂ) * s + (s - 1) * s * mellin (countError K c) (-s)

theorem regularized_analytic
    (hg : (fun x : ℝ => idealCount K x - c * x) =O[atTop] (fun x => x ^ (1 - δ)))
    {s : ℂ} (hs : 1 - δ < s.re) :
    AnalyticAt ℂ (regularized K c) s := by
  exact (analyticAt_const.mul analyticAt_id).add
    (((analyticAt_id.sub analyticAt_const).mul analyticAt_id).mul (errorMellin_analytic K hg hs))

private theorem error_integral (c : ℝ) (s : ℂ) :
    mellin (countError K c) (-s) =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s - 1) * countError K c t := by
  let g (t : ℝ) := (t : ℂ) ^ (-s - 1) * countError K c t
  have hg : (Ioi (1 : ℝ)).indicator g = g := by
    ext t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht]
    · simp only [indicator_of_notMem ht, g, countError, mul_zero]
  change ∫ t in Ioi (0 : ℝ), g t = ∫ t in Ioi (1 : ℝ), g t
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator g t := by rw [hg]
    _ = _ := by rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr
      (Ioi_subset_Ioi zero_le_one)]

private theorem split_kernel {t : ℝ} (ht : t ∈ Ioi (1 : ℝ)) (c : ℝ) (s : ℂ) :
    (idealCount K t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (t : ℂ) ^ (-s - 1) * countError K c t + c * (t : ℂ) ^ (-s) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
  have hp := Complex.cpow_add (-s - 1) 1 ht'
  rw [sub_add_cancel, Complex.cpow_one] at hp
  rw [show -(s + 1) = -s - 1 by ring, hp, countError, indicator_of_mem ht,
    Complex.ofReal_sub, Complex.ofReal_mul]
  ring

theorem regularized_eq (hδ : 0 < δ)
    (hg : (fun x : ℝ => idealCount K x - c * x) =O[atTop] (fun x => x ^ (1 - δ)))
    {s : ℂ} (hs : 1 < s.re) :
    regularized K c s = (s - 1) * dedekindZeta K s := by
  have hs' : (-s).re < -1 := by rw [Complex.neg_re]; linarith
  have hs₁ : s - 1 ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl; simp at hs)
  have h₁ : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * countError K c t) (Ioi 1) :=
    IntegrableOn.mono_set (errorMellin_convergent K hg (s := s) (by linarith))
      (Ioi_subset_Ioi zero_le_one)
  have h₂ : IntegrableOn (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ (-s)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hs' zero_lt_one).const_mul _
  have hsplit : (∫ t : ℝ in Ioi 1, (idealCount K t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      mellin (countError K c) (-s) + ∫ t : ℝ in Ioi 1, (c : ℂ) * (t : ℂ) ^ (-s) := by
    rw [error_integral, ← integral_add h₁ h₂]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ ht => split_kernel K ht c s)
  rw [regularized, zeta_integral K hs, hsplit, integral_const_mul,
    integral_Ioi_cpow_of_lt hs' zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
    show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  field_simp
  ring

/-- Regularization across the line of absolute convergence, including
the precise nonzero value at the pole. -/
theorem regularized_extension (hq : Quantitative K) :
    ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ F s) ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) * dedekindZeta K s) ∧
      F 1 = (dedekindZeta_residue K : ℂ) := by
  obtain ⟨c, δ, hδ, hg⟩ := hq
  have ha (s : ℂ) (hs : 1 ≤ s.re) : AnalyticAt ℂ (regularized K c) s :=
    regularized_analytic K hg (by linarith)
  refine ⟨regularized K c, ha, fun _ hs => regularized_eq K hδ hg hs, ?_⟩
  have hr : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      ((Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 1)))
  have ht := (ha 1 le_rfl).continuousAt.tendsto.comp hr
  apply tendsto_nhds_unique ht
  refine (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (regularized_eq K hδ hg (s := x) hx).symm

end
end TaylorGalois.PrimeZeta
