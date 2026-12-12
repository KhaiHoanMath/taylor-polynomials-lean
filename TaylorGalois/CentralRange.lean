import TaylorGalois.CentralField
import TaylorGalois.CentralFive
import TaylorGalois.CentralSeven
import TaylorGalois.ShiftedGroups
import TaylorGalois.FrobGroups

/-! # The rational classification on the certified degrees -/

namespace TaylorGalois.Central
open Binomial

/-- Theorem D over ℚ for every degree from one through ten million. -/
theorem certified {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 10000000) :
    ExactGroup n := by
  by_cases h11 : 11 ≤ n
  · exact consecutive h11 hu
  by_cases h10 : n = 10
  · subst n
    exact ⟨fun h => ((by decide : ¬4 ∣ 10) h.four_dvd).elim, fun _ => degree_ten⟩
  by_cases h8 : 8 ≤ n
  · exact exact_small_range (.inl ⟨h8,by omega⟩)
  by_cases h4 : n = 4
  · subst n
    exact ⟨fun _ => quartic, fun h => (h ⟨1, by decide, by decide⟩).elim⟩
  have hs : image (central ℚ n) = ⊤ := by
    rcases (show n ≤ 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with hl|rfl|rfl|rfl
    · exact central_small hn hl
    · exact quintic
    · exact sextic
    · exact septic
  exact ⟨fun h => by have := h.four_dvd; omega, fun _ => hs⟩

/-- Number field version on the verified interval. Only odd degrees
require unramifiedness at the primes above the degree. -/
theorem certified_field (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 5 ≤ n) (hu : n ≤ 10000000) (hd : Module.finrank ℚ F < n)
    (hF : Odd n → Reciprocal.UnramifiedAbove F n) : FieldGroup F n := by
  refine field_classification F hn hd hF ?_
  have h := certified (by omega) hu
  by_cases he : Exceptional n
  · exact (h.1 he).ge
  · rw [h.2 he]
    exact le_top

end TaylorGalois.Central
