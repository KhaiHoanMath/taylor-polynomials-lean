import TaylorGalois.MarksLatticeError

/-!
# Quantitative counting for a lattice

A linear upper bound on the volumes of thin tubes around the frontier
gives the error of order t^(d-1) for real dilation factors t. The proof
uses Haar measure for any norm on a finite-dimensional real space.
-/

noncomputable section
namespace TaylorGalois.Marks
open MeasureTheory Bornology Module Metric Filter Asymptotics
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

private lemma normalize_discrepancy {t C R V A N c : ℝ} {d : ℕ} (ht : 1 ≤ t) (hR : 0 < R)
    (hc : 0 < c) (hd : |N * c - t^d * A| ≤ t^d * V) (hV : V ≤ C * (R/t)) :
    |N - A / c * t^d| ≤ |C| * R / c * t^(d-1) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hp : t^d / t ≤ t^(d-1) := by
    rw [div_le_iff₀ ht',← pow_succ]
    exact pow_le_pow_right₀ ht (by omega)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc,← abs_of_pos hc,← abs_mul]
  rw [abs_of_pos hc,sub_mul,div_mul_cancel₀ _ hc.ne',mul_comm A]
  calc
    _ ≤ t^d * V := hd
    _ ≤ t^d * (|C| * (R/t)) := mul_le_mul_of_nonneg_left
      (hV.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (div_pos hR ht').le))
      (pow_nonneg ht'.le _)
    _ = |C| * R * (t^d / t) := by ring
    _ ≤ |C| * R * t^(d-1) := mul_le_mul_of_nonneg_left hp (by positivity)

/-- A bounded measurable region with a linear tube bound admits a
surface-order error term in its lattice count. -/
theorem lattice_count {S : Set E} (hb : IsBounded S) (_hm : MeasurableSet S)
    (ht : ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0:ℝ), μ.real (thickening δ (frontier S)) ≤ C*δ) :
    (fun t : ℝ => (Nat.card ↥((t • S) ∩ (L : Set E)) : ℝ) -
      μ.real S / ZLattice.covolume L μ * t^(finrank ℝ E)) =O[atTop]
      (fun t : ℝ => t^(finrank ℝ E - 1)) := by
  obtain ⟨C,hC⟩ := ht
  obtain ⟨R,hR,h⟩ := lattice_discrepancy μ L hb
  have hlim : Tendsto (fun t : ℝ => R/t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_pos hR ht
  apply IsBigO.of_bound (|C| * R / ZLattice.covolume L μ)
  filter_upwards [eventually_ge_atTop 1,hlim.eventually hC] with t ht hc
  have ht' := zero_lt_one.trans_le ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos ht' _)]
  exact normalize_discrepancy ht hR (ZLattice.covolume_pos L μ) (h t ht') hc

end TaylorGalois.Marks
