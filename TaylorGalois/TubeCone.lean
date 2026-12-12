import TaylorGalois.TubeChart

/-!
# A linear volume estimate at the frontier of the fundamental cone

After passing to absolute values of the archimedean coordinates, polar
integration inserts a factor of the radius at each complex place. All
these factors are bounded on the unit neighbourhood of the compact chart.
This transfers the cube estimate back to the original mixed space.
-/

namespace TaylorGalois.Tube
open Bornology Set Metric MeasureTheory Filter Topology NumberField InfinitePlace
  mixedEmbedding fundamentalCone
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

private def polar (K : Type*) [Field K] [NumberField K] (B : ℝ) : ℝ≥0∞ :=
  2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K *
    ∏ _ : {w : InfinitePlace K // IsComplex w}, ENNReal.ofReal B

private theorem polar_estimate {T : Set (realSpace K)} (ht : MeasurableSet T)
    (hb : Bornology.IsBounded T) {B : ℝ} (hB : ∀ x ∈ T, ‖x‖ ≤ B) :
    volume.real (normAtAllPlaces ⁻¹' T) ≤ (polar K B).toReal * volume.real T ∧
    volume (normAtAllPlaces ⁻¹' T) ≠ ⊤ := by
  have hp : polar K B * volume T ≠ ⊤ := by
    have hv : volume T ≠ ⊤ := hb.measure_lt_top.ne
    unfold polar
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top))) hv
  have h : volume (normAtAllPlaces ⁻¹' T) ≤ polar K B * volume T := by
    rw [volume_eq_two_pow_mul_two_pi_pow_mul_integral Set.preimage_image_preimage
      (ht.preimage (continuous_normAtAllPlaces K).measurable), polar, mul_assoc
        (2 ^ nrRealPlaces K * ENNReal.ofReal (2 * Real.pi) ^ nrComplexPlaces K)]
    gcongr
    refine (lintegral_mono_set (image_preimage_subset _ T)).trans ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono' ht (fun x hx => ?_)
    refine Finset.prod_le_prod' (fun w _ => ENNReal.ofReal_le_ofReal ?_)
    exact (le_abs_self (x w.val)).trans ((norm_le_pi_norm x w.val).trans (hB x hx))
  refine ⟨?_,ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hp))⟩
  simpa only [measureReal_def,ENNReal.toReal_mul] using ENNReal.toReal_mono hp h

theorem normLeOne_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      volume.real (thickening δ (frontier (normLeOne K))) ≤ C*δ := by
  let T := chart '' shell (InfinitePlace K)
  have htb : Bornology.IsBounded T :=
    (isCompact_Icc.image (smooth_chart (K := K)).continuous).isBounded.subset
      (Set.image_mono (fun _ h => h.1 : shell (InfinitePlace K) ⊆ Icc 0 1))
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp
    (htb.thickening (δ := 1))
  obtain ⟨L,hL⟩ := chart_lipschitz (K := K)
  obtain ⟨A,hA⟩ := image_bound hL
  refine ⟨(polar K B).toReal * A,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ hδ hu
  change 0 < δ at hδ
  change δ < 1 at hu
  have hp := polar_estimate (T := thickening δ T) isOpen_thickening.measurableSet
    htb.thickening (fun x hx => hB x (thickening_mono hu.le T hx))
  rw [mul_assoc]
  refine (measureReal_mono ?_ hp.2).trans
    (hp.1.trans (mul_le_mul_of_nonneg_left (hA δ hδ hu.le) ENNReal.toReal_nonneg))
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  exact mem_thickening_iff.mpr ⟨_,faces hy,(dist_normAtAllPlaces x y).trans_lt hxy⟩

end
end TaylorGalois.Tube
