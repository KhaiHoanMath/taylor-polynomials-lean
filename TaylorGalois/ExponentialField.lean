import TaylorGalois.ExponentialDiscriminant
import TaylorGalois.FactorialAlternating
import TaylorGalois.TwoMeans

/-!
# Exponential Taylor sections over every number field

The alternating containment theorem for reciprocal factorial powers, together
with the explicit discriminant, gives the exact symmetric/alternating label
at every degree above a finite ramification cutoff. The square-class argument
is arithmetic over the given number field, not just over the rationals.
-/

noncomputable section
namespace TaylorGalois.Exponential
open Polynomial Central Filter Topology
open scoped Classical

variable (F : Type*) [Field F] [NumberField F]

/-- A sufficient degree bound for the full number-field classification. -/
def fieldBound : ℕ := max 50 (2 * PrimeSupply.ramificationBound F)

theorem unramified_of_fieldBound {n : ℕ} (hn : fieldBound F ≤ n) :
    Reciprocal.UnramifiedAbove F (n/2) := by
  have hR : 2 * PrimeSupply.ramificationBound F ≤ n := (le_max_right _ _).trans hn
  intro p hp hl
  exact (PrimeSupply.ramificationBound_spec F).2 p hp (by omega)

/-- Alternating containment for the actual exponential section. -/
theorem alternating_containment {n : ℕ} (hn : fieldBound F ≤ n) :
    alt (sectionPoly F n) ≤ image (sectionPoly F n) := by
  have hn50 : 50 ≤ n := (le_max_left _ _).trans hn
  have hF : Factorial.baseBound F ≤ n :=
    (min_le_right _ _).trans ((le_max_right _ _).trans hn)
  have hi : Irreducible (Factorial.sectionPoly 1 n (fun _ => 1)) := by
    rw [← sectionQ_eq_factorial]
    exact sectionQ_irreducible (by omega)
  change alt ((sectionQ n).map (algebraMap ℚ F)) ≤
    image ((sectionQ n).map (algebraMap ℚ F))
  rw [sectionQ_eq_factorial]
  exact Factorial.alternating_field F
      (n := n) (k := 1) (ε := fun _ => 1)
      (fun _ => Or.inl rfl) (by omega) hn50 (by omega) hF hi

theorem sectionPoly_separable {n : ℕ} (hn : 1 ≤ n) :
    (sectionPoly F n).Separable :=
  (sectionQ_separable hn).map

/-- The number-field discriminant criterion, including odd degrees. -/
theorem discriminant_square_iff_of_unramified {n : ℕ} (hn : 2 ≤ n)
    (hu : Reciprocal.UnramifiedAbove F (n/2)) :
    IsSquare (sectionPoly F n).discr ↔
      n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : F)) := by
  rw [sectionPoly_discr F (by omega : 1 ≤ n)]
  rw [square_mul_sq_iff
    (pow_ne_zero _ (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)))]
  exact squareClass_isSquare_iff F hn hu

theorem discriminant_square_iff {n : ℕ} (hn : fieldBound F ≤ n) :
    IsSquare (sectionPoly F n).discr ↔
      n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : F)) := by
  have hn50 : 50 ≤ n := (le_max_left _ _).trans hn
  exact discriminant_square_iff_of_unramified F (by omega) (unramified_of_fieldBound F hn)

/-- The prime-order witness used by the two-means theorem is automatic. -/
theorem order_witness {n : ℕ} (hn : fieldBound F ≤ n) :
    Means.witness (sectionPoly F n) := by
  have hn50 : 50 ≤ n := (le_max_left _ _).trans hn
  let f := sectionPoly F n
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  exact (gal_alternating_iff_order_witness (E := f.SplittingField) f
    (sectionPoly_separable F (by omega))
    (by simpa [f] using (show 8 ≤ n by omega))).mp (alternating_containment F hn)

/-- Exact mutually exclusive labels beyond the explicit cutoff. -/
theorem labels_iff {n : ℕ} (hn : fieldBound F ≤ n) :
    (Means.symmetric (sectionPoly F n) ↔
      ¬ (n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : F)))) ∧
    (Means.alternating (sectionPoly F n) ↔
      n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : F))) := by
  have hn50 : 50 ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hs,ha⟩ := Means.labels (sectionPoly F n)
    (by simpa using (show 8 ≤ n by omega))
  simp only [hs, ha, order_witness F hn, true_and, discriminant_square_iff F hn, and_self]

/-- In odd degree the Galois group is symmetric. -/
theorem symmetric_of_odd {n : ℕ} (hn : fieldBound F ≤ n) (ho : Odd n) :
    Means.symmetric (sectionPoly F n) := by
  apply (labels_iff F hn).1.mpr
  have h2 := Nat.odd_iff.mp ho
  omega

/-- Degrees divisible by four always give the alternating group. -/
theorem alternating_of_mod_four_zero {n : ℕ} (hn : fieldBound F ≤ n) (h4 : n%4=0) :
    Means.alternating (sectionPoly F n) :=
  (labels_iff F hn).2.mpr (Or.inl h4)

/-- At degree two modulo four the only field dependence is a square root of minus one. -/
theorem alternating_mod_four_two_iff {n : ℕ} (hn : fieldBound F ≤ n) (h4 : n%4=2) :
    Means.alternating (sectionPoly F n) ↔ IsSquare (-1 : F) := by
  simpa [h4] using (labels_iff F hn).2

theorem symmetric_mod_four_two_iff {n : ℕ} (hn : fieldBound F ≤ n) (h4 : n%4=2) :
    Means.symmetric (sectionPoly F n) ↔ ¬ IsSquare (-1 : F) := by
  simpa [h4] using (labels_iff F hn).1

/-- Eventual irreducibility and exact root-action classification over any number field. -/
theorem manuscript_exponential_field {n : ℕ} (hn : fieldBound F ≤ n) :
    Irreducible (sectionPoly F n) ∧
    (Means.symmetric (sectionPoly F n) ↔
      ¬ (n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : F)))) ∧
    (Means.alternating (sectionPoly F n) ↔
      n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : F))) :=
  ⟨(order_witness F hn).1, labels_iff F hn⟩

end TaylorGalois.Exponential
