import TaylorGalois.Prescription
import TaylorGalois.Frequency

/-! # Galois transitivity along the constructed power series -/

noncomputable section

namespace TaylorGalois.Prescription
open Polynomial Filter Topology TaylorGalois.Frequency

/-- The group of the splitting field acts transitively on all the roots. -/
def Transitive (f : ℚ[X]) : Prop :=
  ∀ x ∈ f.rootSet f.SplittingField, ∀ y ∈ f.rootSet f.SplittingField,
    ∃ σ : f.Gal, σ x = y

theorem transitive_of_irreducible {f : ℚ[X]} (hi : Irreducible f) : Transitive f := by
  intro x hx y hy
  have : Normal ℚ f.SplittingField := SplittingField.instNormal f
  have hx' := minpoly.eq_of_irreducible hi (mem_rootSet.mp hx).2
  have hy' := minpoly.eq_of_irreducible hi (mem_rootSet.mp hy).2
  obtain ⟨σ,hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (hy'.symm.trans hx')
  exact ⟨σ,hσ⟩

theorem not_transitive_of_root {f : ℚ[X]} (hs : f.Separable)
    (hd : 2 ≤ f.natDegree) {r : ℚ} (hr : f.IsRoot r) : ¬ Transitive f := by
  let L := f.SplittingField
  let x := algebraMap ℚ L r
  have hx : x ∈ f.rootSet L := by
    apply mem_rootSet.mpr
    refine ⟨ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega), ?_⟩
    unfold x
    rw [aeval_algebraMap_apply]
    change algebraMap ℚ L (f.eval r) = 0
    rw [show f.eval r = 0 from hr, map_zero]
  intro h
  have hfix (y : f.rootSet L) : y.val = x := by
    obtain ⟨σ,hσ⟩ := h x hx _ y.property
    exact hσ.symm.trans (AlgEquiv.commutes (σ : L ≃ₐ[ℚ] L) r)
  have hs' : Subsingleton (f.rootSet L) :=
    ⟨fun y z => Subtype.ext ((hfix y).trans (hfix z).symm)⟩
  have hle := Fintype.card_le_one_iff_subsingleton.mpr hs'
  have hh := card_rootSet_eq_natDegree hs (SplittingField.splits f)
  exact (show f.natDegree ≤ 1 from hh ▸ hle).not_gt hd

variable {B : Set ℕ} {ε : ℕ → ℝ} {a : ℕ → ℚ}

theorem Realization.transitive_iff (h : Realization B ε a) {n : ℕ} (hn : 3 ≤ n) :
    Transitive (trunc a n) ↔ n ∈ B := by
  constructor
  · intro ht
    by_contra hnot
    obtain ⟨_,_,hr⟩ := (h.pattern n (by omega)).2 hn hnot
    have hs := (separable_map (algebraMap ℚ ℝ)).mp (h.real_roots 0 n).2.2.1
    have hd : (trunc a n).natDegree = n := degree_segment (by simpa using (h.pos n).ne')
    exact not_transitive_of_root hs (by change 2 ≤ (trunc a n).natDegree; omega) hr ht
  · exact fun hB => transitive_of_irreducible ((h.irreducible_iff hn).mpr hB)

noncomputable def transitivityFrequency (a : ℕ → ℚ) : ℕ → ℝ :=
  freq {n | Transitive (trunc a n)}

theorem Realization.frequency (h : Realization B ε a) : transitivityFrequency a = freq B := by
  classical
  funext N
  unfold transitivityFrequency
  rw [freq_eq_card, freq_eq_card]
  congr 3
  exact Finset.filter_congr fun n hn => h.transitive_iff (Finset.mem_Icc.mp hn).1

/-- An unconditional interval prescription for the frequency of transitivity. -/
theorem transitivity_cluster {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) (hb : β ≤ 1)
    (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ B a, Realization B ε a ∧
      ∀ t : ℝ, MapClusterPt t atTop (transitivityFrequency a) ↔ t ∈ Set.Icc α β := by
  obtain ⟨B,_,hB⟩ := exists_cluster ha hab hb
  obtain ⟨a,h⟩ := realize B hε
  exact ⟨B,a,h,by rw [h.frequency]; exact hB⟩

theorem transitivity_density {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ B a, Realization B ε a ∧ Tendsto (transitivityFrequency a) atTop (𝓝 δ) := by
  obtain ⟨B,_,hB⟩ := exists_density h0 h1
  obtain ⟨a,h⟩ := realize B hε
  exact ⟨B,a,h,by rw [h.frequency]; exact hB⟩

theorem transitivity_no_density (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ B a, Realization B ε a ∧ ¬ ∃ δ : ℝ, Tendsto (transitivityFrequency a) atTop (𝓝 δ) := by
  obtain ⟨B,_,hB⟩ := exists_no_density
  obtain ⟨a,h⟩ := realize B hε
  exact ⟨B,a,h,by rw [h.frequency]; exact hB⟩

end TaylorGalois.Prescription
