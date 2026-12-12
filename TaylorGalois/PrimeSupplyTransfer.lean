import TaylorGalois.PrimeSupplyClasses
import TaylorGalois.MarksLatticeMixed
import TaylorGalois.TubeCone

/-!
# A power saving for the ideal count in every number field

The frontier estimate for the fundamental cone gives a lattice
discrepancy of surface order. Regrouping by the finite class group
gives the saving `1 / [K : ℚ]` in the exponent of the ideal count.
-/

namespace TaylorGalois.PrimeZeta
open NumberField

theorem quantitative (K : Type*) [Field K] [NumberField K] : Quantitative K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  apply quantitative_of_coneCount K (inv_pos.mpr hd)
  exact Marks.idealSet_count K (Tube.normLeOne_bound K)

end TaylorGalois.PrimeZeta
