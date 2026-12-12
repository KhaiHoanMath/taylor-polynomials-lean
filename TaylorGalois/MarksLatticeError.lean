import TaylorGalois.MarksLatticeTiles

/-!
# Lattice discrepancy controlled by a tube around the frontier

For a dilation t the fundamental domains selected by membership of
their lattice points differ from the dilated set only in the dilate
of the R/t neighbourhood of the original frontier.
-/

noncomputable section
namespace TaylorGalois.Marks
open MeasureTheory Bornology Module Metric
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D S : Set E} {t R : ℝ}

theorem Tiles.difference (L : Submodule ℤ E) (h : Tiles L D)
    (hR : D ⊆ ball (0:E) R) (ht : 0 < t) :
    let T := t • S
    let U := tileUnion L D T
    let V := t • thickening (R/t) (frontier S)
    U ⊆ T ∪ V ∧ T ⊆ U ∪ V := by
  dsimp only
  have hd {x y : E} (hxy : x - y ∈ D) : dist x y < R := by
    rw [dist_eq_norm]
    simpa using (mem_ball.mp (hR hxy))
  constructor
  · intro x hx
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
    refine or_iff_not_imp_left.mpr (fun hx' => ?_)
    exact scaled_crossing ht (fun he => hx' (he.mpr v.property.1)) (hd hv)
  · intro x hx
    obtain ⟨v,⟨hL,hv⟩,_⟩ := h.unique x
    by_cases hT : v ∈ t • S
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v,hT,hL⟩,hv⟩)
    · exact Or.inr (scaled_crossing ht (fun he => hT (he.mp hx)) (hd hv))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem real_scale (ht : 0 ≤ t) (A : Set E) :
    μ.real (t • A) = t ^ finrank ℝ E * μ.real A := by
  rw [measureReal_def,μ.addHaar_smul_of_nonneg ht,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht _)]
  rfl

omit [BorelSpace E] in
theorem real_discrepancy {T U V : Set E} (ht : IsBounded T) (hu : IsBounded U)
    (hv : IsBounded V) (h : U ⊆ T ∪ V ∧ T ⊆ U ∪ V) :
    |μ.real U - μ.real T| ≤ μ.real V := by
  have h₁ := (measureReal_mono (μ := μ) h.1 (ht.union hv).measure_lt_top.ne).trans
    (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := μ) h.2 (hu.union hv).measure_lt_top.ne).trans
    (measureReal_union_le _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem lattice_discrepancy (hb : IsBounded S) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 < t →
      |(Nat.card ↥((t • S) ∩ (L : Set E)) : ℝ) * ZLattice.covolume L μ -
        t ^ finrank ℝ E * μ.real S| ≤
        t ^ finrank ℝ E * μ.real (thickening (R/t) (frontier S)) := by
  obtain ⟨D,h,hm,he⟩ := exists_tiles μ L
  obtain ⟨r,hr⟩ := h.bounded.subset_ball 0
  let R := max 1 r
  have hR : D ⊆ ball (0:E) R := hr.trans (ball_subset_ball (le_max_right _ _))
  refine ⟨R,lt_of_lt_of_le one_pos (le_max_left _ _),fun t ht => ?_⟩
  have hu := h.bounded_union (hb.smul₀ t)
  have hv : IsBounded (t • thickening (R/t) (frontier S)) :=
    (hb.closure.subset frontier_subset_closure).thickening.smul₀ t
  have HD := real_discrepancy μ (hb.smul₀ t) hu hv (h.difference L hR ht)
  rwa [tileUnion_measure μ L h hm (hb.smul₀ t),he,real_scale μ ht.le,
    real_scale μ ht.le] at HD

end TaylorGalois.Marks
