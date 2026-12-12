import TaylorGalois.MarksLatticeGeometry

/-!
# Exact volume of a finite union of lattice cells

Use a half-open fundamental parallelepiped to count points exactly,
including points on the boundary of the region.
-/

noncomputable section
namespace TaylorGalois.Marks
open MeasureTheory Bornology Module ZSpan Metric
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E]

/-- A bounded half-open cell giving an exact partition by translations. -/
structure Tiles (L : Submodule ℤ E) (D : Set E) : Prop where
  bounded : IsBounded D
  unique : ∀ x : E, ∃! v : E, v ∈ L ∧ x - v ∈ D

def tileUnion (L : Submodule ℤ E) (D T : Set E) : Set E :=
  ⋃ v : ↥(T ∩ (L : Set E)), (fun x : E => x - v.val) ⁻¹' D

variable {L : Submodule ℤ E} {D T : Set E}

theorem Tiles.bounded_union (h : Tiles L D) (hb : IsBounded T) :
    IsBounded (tileUnion L D T) := by
  apply (hb.add h.bounded).subset
  intro x hx
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hx
  exact ⟨v.val,v.property.1,x-v.val,hv,add_sub_cancel _ _⟩

theorem Tiles.disjoint (h : Tiles L D) (T : Set E) :
    Pairwise (fun u v : ↥(T ∩ (L : Set E)) =>
      Disjoint ((fun x : E => x - u.val) ⁻¹' D) ((fun x : E => x - v.val) ⁻¹' D)) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro x hx hx'
  exact huv (Subtype.ext ((h.unique x).unique ⟨u.property.2,hx⟩ ⟨v.property.2,hx'⟩))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

theorem exists_tiles :
    ∃ D : Set E, Tiles L D ∧ MeasurableSet D ∧ μ.real D = ZLattice.covolume L μ := by
  let b := Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  have hB : Submodule.span ℤ (Set.range B) = L := b.ofZLatticeBasis_span ℝ L
  refine ⟨fundamentalDomain B,⟨fundamentalDomain_isBounded B,?_⟩,
    fundamentalDomain_measurableSet B, (ZLattice.covolume_eq_measure_fundamentalDomain L μ
      (ZLattice.isAddFundamentalDomain b μ)).symm⟩
  intro x
  obtain ⟨v,hv,huniq⟩ := exist_unique_vadd_mem_fundamentalDomain B x
  change v.val + x ∈ fundamentalDomain B at hv
  refine ⟨-v.val,⟨L.neg_mem (hB.le v.property),by rw [sub_neg_eq_add,add_comm];exact hv⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  let w : Submodule.span ℤ (Set.range B) := ⟨-y,hB.symm ▸ L.neg_mem hy⟩
  have hw : w +ᵥ x ∈ fundamentalDomain B := by
    change -y + x ∈ fundamentalDomain B
    rwa [add_comm,← sub_eq_add_neg]
  have he : -y = v.val := congrArg Subtype.val (huniq w hw)
  rw [← he,neg_neg]

omit [MeasurableSpace E] [BorelSpace E] in
theorem finite_inter (hb : IsBounded T) : (T ∩ (L : Set E)).Finite := by
  let b := Free.chooseBasis ℤ L
  have h := ZSpan.setFinite_inter (b.ofZLatticeBasis ℝ L) hb
  rwa [b.ofZLatticeBasis_span ℝ L] at h

theorem tileUnion_measure (h : Tiles L D) (hm : MeasurableSet D) (hb : IsBounded T) :
    μ.real (tileUnion L D T) = Nat.card ↥(T ∩ (L : Set E)) * μ.real D := by
  classical
  let : Fintype ↥(T ∩ (L : Set E)) := (finite_inter L hb).fintype
  have he (v : E) : μ ((fun x : E => x - v) ⁻¹' D) = μ D := by
    simp only [sub_eq_add_neg,measure_preimage_add_right]
  rw [tileUnion,measureReal_iUnion_fintype (h.disjoint T) (fun v => hm.preimage
    (measurable_id.sub measurable_const)) (fun v => (he _).trans_ne
      h.bounded.measure_lt_top.ne)]
  simp [measureReal_def,he,Nat.card_eq_fintype_card]

end TaylorGalois.Marks
