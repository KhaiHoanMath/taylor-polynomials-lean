import TaylorGalois.BaseChange
import TaylorGalois.OddField

/-!
# Central-binomial groups over number fields

At even degrees the square-class formula only needs a bound on the
field degree. At odd degrees we also impose unramifiedness above n
to exclude the discriminant field.
-/

namespace TaylorGalois.Central
open Polynomial Binomial

variable (F : Type*) [Field F] [NumberField F] {n : ℕ}

theorem field_lower (hn : 5 ≤ n) (hd : Module.finrank ℚ F < n)
    (hq : alt (central ℚ n) ≤ image (central ℚ n)) :
    alt (central F n) ≤ image (central F n) := by
  have ha := alternating_base_change F (central ℚ n) (separable_central ℚ n)
    (by rwa [natDegree_central]) (by rwa [natDegree_central]) hq
  have hm : (central ℚ n).map (algebraMap ℚ F) = central F n := by
    simp [central, Polynomial.map_sum]
  rwa [hm] at ha

def fieldTest (n : ℕ) : Prop :=
  Even n ∧ IsSquare ((-1 : F)^(n/2) * (2 * (n : F) + 1))

def FieldGroup (n : ℕ) : Prop :=
  (fieldTest F n → image (central F n) = alt (central F n)) ∧
  (¬fieldTest F n → image (central F n) = ⊤)

theorem field_of_lower (hn : 2 ≤ n)
    (hF : Odd n → Reciprocal.UnramifiedAbove F n)
    (ha : alt (central F n) ≤ image (central F n)) : FieldGroup F n := by
  classical
  let f := central F n
  have he : IsSquare f.discr ↔ fieldTest F n := by
    rcases Nat.even_or_odd n with he | ho
    · rw [fieldTest, and_iff_right he]
      exact isSquare_discr_central_iff F (by omega) he
    · exact iff_of_false (odd_nonsquare_field F (by omega) ho (hF ho))
        (fun h => (Nat.not_even_iff_odd.mpr ho) h.1)
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have h := Sign.galois_image_of_alternating_containment (E := f.SplittingField) f
    (separable_central F n) (by unfold f; rw [natDegree_central]; omega)
    ha
  exact ⟨fun a => h.1 (he.mpr a), fun a => h.2 (a ∘ he.mp)⟩

theorem field_classification (hn : 5 ≤ n) (hd : Module.finrank ℚ F < n)
    (hF : Odd n → Reciprocal.UnramifiedAbove F n)
    (hq : alt (central ℚ n) ≤ image (central ℚ n)) : FieldGroup F n := by
  exact field_of_lower F (by omega) hF (field_lower F hn hd hq)

end TaylorGalois.Central
