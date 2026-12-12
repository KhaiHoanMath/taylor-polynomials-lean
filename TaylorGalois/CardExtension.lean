import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.NumberTheory.NumberField.Basic

/-! # The Galois group order under extension to a number field -/

open Polynomial

namespace TaylorGalois

/-- Passing from the rationals to a number field can reduce the order of
a polynomial's Galois group by at most the degree of that number field. -/
theorem gal_card_base_change (F : Type*) [Field F] [NumberField F]
    (f : ℚ[X]) (hs : f.Separable) :
    Nat.card f.Gal ≤ Module.finrank ℚ F * Nat.card (f.map (algebraMap ℚ F)).Gal := by
  let g := f.map (algebraMap ℚ F)
  let E := g.SplittingField
  have hg : g.Separable := hs.map
  have hspl : (f.map (algebraMap ℚ E)).Splits := by
    rw [IsScalarTower.algebraMap_eq ℚ F E, ← Polynomial.map_map]
    exact SplittingField.splits g
  let i := SplittingField.lift f hspl
  let : Module.Finite ℚ E := Module.Finite.trans F E
  rw [Gal.card_of_separable hs, Gal.card_of_separable hg, Module.finrank_mul_finrank ℚ F E]
  exact LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) i.injective

end TaylorGalois
