import TaylorGalois.TailOdlyzkoNumericalBound
import TaylorGalois.Odlyzko.ExplicitFormula.SelectedHeightHorizontalVanishing

/-!
# An unconditional root-discriminant margin above twenty-one

The complete Poitou explicit-formula proof supplies the analytic hypothesis
of the numerical calculation. Both public endpoints concern actual number
fields and have no unproved analytic or discriminant input.
-/

noncomputable section
namespace TaylorGalois.Tail
open NumberField NumberField.InfinitePlace NumberField.Odlyzko Module

theorem totallyComplex_discr_margin
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hn : 100000 ≤ finrank ℚ K) :
    (43/2:ℝ)^finrank ℚ K < ((discr K).natAbs : ℝ) :=
  totallyComplex_discr_margin_numeric K hn
    (regularizedRightVerticalLowerBound_two K (by norm_num))

theorem totallyComplex_degree_bound_of_discr_le
    (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    {C : ℕ} (hd : ((discr K).natAbs:ℝ) ≤ (21:ℝ)^(finrank ℚ K+C)) :
    finrank ℚ K ≤ 99999+200*C :=
  totallyComplex_degree_bound_of_discr_le_numeric K
    (regularizedRightVerticalLowerBound_two K (by norm_num)) hd

end TaylorGalois.Tail
