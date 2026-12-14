import TaylorGalois.FactorialFirstSharp
import TaylorGalois.FactorialSecondStrong
import TaylorGalois.TwoMeans

/-!
# The sharp factorial-family conclusions over number fields

These endpoints include irreducibility over the chosen number field and
the exact alternating/symmetric discriminant test.  Every conclusion is
about the section itself, mapped from `ℚ` to that field.  The first-family
cutoff is the original `max(50,4m,2B,B_F)`.  The second-family small-step
cutoff is `max(50,4m+1,2B,B_F)` for `m=2,3`; for step three no exceptional
degrees need to be removed.

For general second-family steps the rational irreducibility theorem is
already sharp.  These endpoints do not claim the remaining general-step
numerical prime-window estimate.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Central
open scoped Classical

private theorem classification_of_alternating
    {F : Type*} [Field F] [CharZero F] (f : F[X])
    (hs : f.Separable) (hn : 8 ≤ f.natDegree) (ha : alt f ≤ image f) :
    Irreducible f ∧
      (Means.symmetric f ↔ ¬ IsSquare f.discr) ∧
      (Means.alternating f ↔ IsSquare f.discr) := by
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hw : Means.witness f :=
    (gal_alternating_iff_order_witness (E := f.SplittingField) f hs hn).mp ha
  obtain ⟨hS, hA⟩ := Means.labels f hn
  exact ⟨hw.1, by simpa only [hw, true_and] using hS,
    by simpa only [hw, true_and] using hA⟩

/-- The exact first-family starting degree in the manuscript. -/
def firstSharpCutoff (F : Type*) [Field F] [NumberField F] (m B : ℕ) : ℕ :=
  max 50 (max (4*m) (max (2*B) (Factorial.baseBound F)))

/-- The improved second-family cutoff, applicable to steps two and three. -/
def secondSmallStepCutoff (F : Type*) [Field F] [NumberField F] (m B : ℕ) : ℕ :=
  max 50 (max (4*m+1) (max (2*B) (Factorial.baseBound F)))

/-- Full first-family classification at the exact original cutoff, for
every positive step, arbitrary bounded rows, and every number field. -/
theorem first_bounded_classification_sharp
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 0 < m) (hn : firstSharpCutoff F m B ≤ n) :
    Irreducible (sectionPoly m 0 n b) ∧
      Irreducible ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly m 0 n b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly m 0 n b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly m 0 n b).map (algebraMap ℚ F)).discr) := by
  have h : 50 ≤ n ∧ 4*m ≤ n ∧ 2*B ≤ n ∧ Factorial.baseBound F ≤ n := by
    simpa only [firstSharpCutoff, max_le_iff] using hn
  have hi := first_bounded_irreducible_sharp hb hm h.1 h.2.2.1
  refine ⟨hi, classification_of_alternating _ hi.separable.map ?_
    (first_bounded_alternating_sharp F hb hm h.1 h.2.1 h.2.2.1 h.2.2.2)⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, sectionPoly_degree hb.nonzero]
  omega

/-- The complete original small-step classification, outside precisely
the displayed arithmetic exceptional set. -/
theorem second_bounded_classification_small_step_sharp
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 2 ≤ m) (hm3 : m ≤ 3)
    (hn : secondSmallStepCutoff F m B ≤ n) (he : ¬ exceptional m B n) :
    Irreducible (sectionPoly m 1 n b) ∧
      Irreducible ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) := by
  have h : 50 ≤ n ∧ 4*m+1 ≤ n ∧ 2*B ≤ n ∧ Factorial.baseBound F ≤ n := by
    simpa only [secondSmallStepCutoff, max_le_iff] using hn
  have hi := second_bounded_irreducible_sharp hb hm h.1 h.2.2.1 he
  refine ⟨hi, classification_of_alternating _ hi.separable.map ?_
    (second_bounded_alternating_small_step_sharp F hb hm hm3 h.1 h.2.1 h.2.2.1 h.2.2.2 he)⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, sectionPoly_degree hb.nonzero]
  omega

/-- Step three satisfies the exact improved cutoff in every degree,
without deleting any exceptional set. -/
theorem second_step_three_classification_sharp
    (F : Type*) [Field F] [NumberField F] {n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hn : secondSmallStepCutoff F 3 B ≤ n) :
    Irreducible (sectionPoly 3 1 n b) ∧
      Irreducible ((sectionPoly 3 1 n b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly 3 1 n b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly 3 1 n b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly 3 1 n b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly 3 1 n b).map (algebraMap ℚ F)).discr) := by
  have h : 50 ≤ n ∧ 4*3+1 ≤ n ∧ 2*B ≤ n ∧ Factorial.baseBound F ≤ n := by
    simpa only [secondSmallStepCutoff, max_le_iff] using hn
  have hi := second_bounded_irreducible_step_ge_three_sharp hb (by decide : 3 ≤ 3) h.1 h.2.2.1
  refine ⟨hi, classification_of_alternating _ hi.separable.map ?_
    (second_step_three_alternating_sharp F hb h.1 h.2.2.1 h.2.2.2)⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, sectionPoly_degree hb.nonzero]
  omega

/-- The unit-multiplier step-two family also has no exceptional degrees
at the improved cutoff. -/
theorem second_step_two_unit_classification_sharp
    (F : Type*) [Field F] [NumberField F] {n : ℕ} {b : ℕ → ℤ}
    (hb : Bounded 1 b) (hn : secondSmallStepCutoff F 2 1 ≤ n) :
    Irreducible (sectionPoly 2 1 n b) ∧
      Irreducible ((sectionPoly 2 1 n b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly 2 1 n b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly 2 1 n b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly 2 1 n b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly 2 1 n b).map (algebraMap ℚ F)).discr) := by
  have h : 50 ≤ n ∧ 4*2+1 ≤ n ∧ 2*1 ≤ n ∧ Factorial.baseBound F ≤ n := by
    simpa only [secondSmallStepCutoff, max_le_iff] using hn
  have hi := second_unit_even_irreducible_sharp hb (by decide : 2 ≤ 2) (by decide) h.1
  refine ⟨hi, classification_of_alternating _ hi.separable.map ?_
    (second_step_two_unit_alternating_sharp F hb h.1 h.2.2.2)⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, sectionPoly_degree hb.nonzero]
  omega

end TaylorGalois.Mittag
