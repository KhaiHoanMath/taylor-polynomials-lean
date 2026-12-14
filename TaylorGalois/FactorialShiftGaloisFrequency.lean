import TaylorGalois.FactorialShiftGaloisGroup
import TaylorGalois.FactorialShiftIrreducible

/-!
# Density-one Galois conclusions for shifted exponential sections

Every fixed positive shift has other frequency zero over the rationals.
For every fixed odd shift, the actual symmetric-group frequency is one
and the complete frequency triple is `(1,0,0)`.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Central Filter Topology Frequency
open scoped Classical

private theorem shifted_frequency_zero_of_eventually_reducible {s : ℕ} {S : Set ℕ}
    (h : ∀ᶠ n : ℕ in atTop, n ∈ S → ¬Irreducible (shiftedExpSection s n)) :
    Tendsto (freq S) atTop (𝓝 0) := by
  apply Factorial.frequency_zero_of_eventually_shifted_smooth
    (s := s) (K := (4*s+300)+s+1)
  filter_upwards [h, shifted_reducible_eventually_bounded_factor s] with n hn hf hS
  exact bounded_factor_shift_smooth (hf (hn hS))

private theorem frequency_one_of_complement_zero {S : Set ℕ}
    (ht : Tendsto (freq Sᶜ) atTop (𝓝 0)) : Tendsto (freq S) atTop (𝓝 1) := by
  have hp : Tendsto (proportion Sᶜ) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero] using ht.sub
      (tendsto_freq_proportion (S := Sᶜ) (B := Sᶜ)
        (Eventually.of_forall fun _ => Iff.rfl))
  have hc : Tendsto (proportion S) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n => 1-proportion Sᶜ n) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [compl_compl] using (proportion_compl Sᶜ hn).symm
  exact tendsto_of_error (tendsto_freq_proportion
    (S := S) (B := S) (Eventually.of_forall fun _ => Iff.rfl)) hc

/-- The actual rational root-action contains the alternating group for
a density-one set of degrees, for every fixed positive factorial shift. -/
theorem shifted_alternating_containment_frequency_one {s : ℕ} (hs : 0 < s) :
    Tendsto (freq {n | alt (shiftedExpSection s n) ≤ image (shiftedExpSection s n)})
      atTop (𝓝 1) := by
  apply frequency_one_of_complement_zero
  apply shifted_frequency_zero_of_eventually_reducible
  filter_upwards [shifted_eventually_alternating_of_irreducible hs] with n hn hbad hi
  exact hbad (hn hi)

/-- The full other-frequency conclusion for each fixed positive shift. -/
theorem shifted_other_frequency_zero {s : ℕ} (hs : 0 < s) :
    Tendsto (freq (Means.O (shiftedExpSection s))) atTop (𝓝 0) := by
  apply shifted_frequency_zero_of_eventually_reducible
  filter_upwards [shifted_eventually_alternating_of_irreducible hs,
    eventually_ge_atTop 8] with n hn hn8 ho hi
  let f := shiftedExpSection s n
  have hd : f.natDegree = n := sectionPoly_degree_of_top (by norm_num)
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have H := Sign.galois_image_of_alternating_containment (E := f.SplittingField)
    f hi.separable (by omega) (hn hi)
  change ¬(Means.symmetric f ∨ Means.alternating f) at ho
  by_cases he : IsSquare f.discr
  · exact ho (Or.inr ⟨hi.separable,H.1 he⟩)
  · exact ho (Or.inl ⟨hi.separable,H.2 he⟩)

theorem shifted_nonsymmetric_frequency_zero_of_odd {s : ℕ} (hs : Odd s) :
    Tendsto (freq {n | ¬Means.symmetric (shiftedExpSection s n)}) atTop (𝓝 0) := by
  apply shifted_frequency_zero_of_eventually_reducible
  filter_upwards [shifted_eventually_symmetric_of_irreducible hs] with n hn hbad hi
  exact hbad (hn hi)

/-- Full symmetric group for a density-one set of degrees at every
fixed odd positive factorial shift. -/
theorem shifted_symmetric_frequency_one_of_odd {s : ℕ} (hs : Odd s) :
    Tendsto (freq (Means.S (shiftedExpSection s))) atTop (𝓝 1) := by
  exact frequency_one_of_complement_zero (shifted_nonsymmetric_frequency_zero_of_odd hs)

theorem shifted_alternating_frequency_zero_of_odd {s : ℕ} (hs : Odd s) :
    Tendsto (freq (Means.A (shiftedExpSection s))) atTop (𝓝 0) := by
  apply shifted_frequency_zero_of_eventually_reducible
  filter_upwards [shifted_eventually_symmetric_of_irreducible hs,
    eventually_ge_atTop 8] with n hn hn8 ha hi
  have hd : (shiftedExpSection s n).natDegree = n :=
    sectionPoly_degree_of_top (by norm_num)
  have H := Means.labels (shiftedExpSection s n) (by omega)
  exact (H.1.mp (hn hi)).2 (H.2.mp ha).2

/-- The complete frequency triple for every fixed odd positive shift. -/
theorem shifted_symmetric_frequencies_of_odd {s : ℕ} (hs : Odd s) :
    Tendsto (triple (Means.S (shiftedExpSection s))
      (Means.A (shiftedExpSection s)) (Means.O (shiftedExpSection s)))
      atTop (𝓝 (1,0,0)) := by
  have hspos : 0 < s := by obtain ⟨k,hk⟩ := hs; omega
  exact (shifted_symmetric_frequency_one_of_odd hs).prodMk_nhds
    ((shifted_alternating_frequency_zero_of_odd hs).prodMk_nhds
      (shifted_other_frequency_zero hspos))

end TaylorGalois.Mittag
