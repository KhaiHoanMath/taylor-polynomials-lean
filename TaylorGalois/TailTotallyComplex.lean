import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Total complexity descends through odd relative degree

The relative signature formula counts the infinite places over a real place.
If every upper place is complex, the relative degree is even. Its
contrapositive gives the descent used for the small normal-orbit fields.
-/

namespace TaylorGalois.Tail
open NumberField NumberField.InfinitePlace Module

/-- Total complexity descends through an extension of odd relative degree. -/
theorem totallyComplex_of_odd_relative_degree
    (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsTotallyComplex L] (ho : Odd (finrank K L)) :
    IsTotallyComplex K := by
  classical
  constructor
  intro v
  apply not_isReal_iff_isComplex.mp
  intro hv
  have hu : unramifiedPlacesOver L v = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    let : w.LiesOver v := hw.1
    exact (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w))
      (IsUnramified.liesOver_isReal_over w v hw.2 hv)
  have hdeg := unramifedPlacesOver_ncard_add_eq_finrank L v
  rw [hu, Set.ncard_empty, zero_add] at hdeg
  have he : Even (finrank K L) := hdeg ▸ even_two_mul _
  exact (Nat.not_odd_iff_even.mpr he) ho

end TaylorGalois.Tail
