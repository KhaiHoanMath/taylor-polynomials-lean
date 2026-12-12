import TaylorGalois.InertiaDouble
import TaylorGalois.PrimeSupplyThreshold
import TaylorGalois.CountFieldGalois

/-!
# Number-field consequences for reciprocal rows and binomial sections

The same two tests on the prime indices give the group assertions for
both families. In the binomial case the explicit discriminant then
determines the exceptional count and the limiting frequencies.
-/

open Polynomial Filter Topology
open TaylorGalois.Reciprocal TaylorGalois.PrimeSupply TaylorGalois.Central
open TaylorGalois.Inertia
open scoped Classical

namespace TaylorGalois

variable (F : Type*) [Field F] [NumberField F]
  {a : ℤ} {b C n : ℕ} {u : ℕ → ℚ}

theorem Reciprocal.row_group_of_indices
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n + C < p → ∀ i ≤ n, padicValRat p (u i) = 0)
    (hw : Indices a b C n) :
    let f := (row a b n u).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  have hi := row_irreducible_field_of_bound F h hb hn hF hu hv
  have hd : ((row a b n u).map (Rat.castHom F)).natDegree = n := by
    obtain ⟨j,_,_,_,p,w,_⟩ := hw.short
    rw [natDegree_map, w.degree hu]
  exact ⟨hi,(hw.row hF hu hv).large_image hi hd (by unfold bound at hn; omega)⟩

theorem Reciprocal.row_group_real_of_indices {C : ℝ}
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) (hn : threshold F a b C ≤ n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n:ℝ) + C < p → ∀ i ≤ n, padicValRat p (u i) = 0)
    (hw : Indices a b ⌊C⌋₊ n) :
    let f := (row a b n u).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  obtain ⟨hn',hF⟩ := threshold_spec F hb hC hn
  refine row_group_of_indices F h hb hn' hF hu ?_ hw
  intro p hp hl
  have hreal : (n : ℝ) + ⌊C⌋₊ + 1 ≤ p := by exact_mod_cast hl
  exact hv p hp (by linarith [Nat.lt_floor_add_one C])

namespace Binomial

theorem alternating_of_indices (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b 0 ≤ n) (hF : UnramifiedAbove F n) (hw : Indices a b 0 n) :
    let f := B ((a:F)/b) n
    alt f ≤ image f := by
  have hi := irreducible_B_field_of_bound F h hb hn hF
  have ha := nonintegral h hb
  have hd : b ≠ 0 := by omega
  have hdeg := natDegree_B (admissible_rat F hd ha) n
  exact ((hw.binomial hF hd ha).large_image hi hdeg (by unfold bound at hn; omega)).1

theorem group_of_indices (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b 0 ≤ n) (hF : UnramifiedAbove F n) (hw : Indices a b 0 n) :
    let f := B ((a:F)/b) n
    Irreducible f ∧ (image f = alt f ↔ CountField.criterion F a b n) ∧
      (image f = ⊤ ↔ ¬ CountField.criterion F a b n) :=
  ⟨irreducible_B_field_of_bound F h hb hn hF, CountField.classification h hb hn hF
    (alternating_of_indices F h hb hn hF hw)⟩

namespace CountField
open Frequency

theorem lower_of_indices (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hw : ∀ᶠ n in atTop, Indices a b 0 n) : LowerBound F a b := by
  filter_upwards [eventually_ge_atTop (bound a b 0), eventually_unramifiedAbove F, hw]
    with n hn hF hi
  exact alternating_of_indices F h hb hn hF hi

/-- Asymptotic assertions of Theorem C, with the square-root constant
given by the finite congruence formula. -/
def Conclusions (F : Type*) [Field F] [NumberField F] (a : ℤ) (b : ℕ) : Prop :=
  let f := B ((a:F)/b)
  let c := constant F a b
  (∀ᶠ n in atTop, (image (f n) = alt (f n) ↔ criterion F a b n) ∧
    (image (f n) = ⊤ ↔ ¬ criterion F a b n)) ∧
  0 ≤ c ∧
  ((fun X : ℝ => (count (exceptional F a b) ⌊X⌋₊ : ℝ) - c*√X) =O[atTop] (fun _ => (1:ℝ))) ∧
  (c = 0 ↔ ∀ᶠ n in atTop, image (f n) = ⊤) ∧
  (0 < a → 0 < c) ∧
  Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0))

theorem conclusions_of_indices (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hw : ∀ᶠ n in atTop, Indices a b 0 n) : Conclusions F a b :=
  theoremC_of_lowerBound h hb (lower_of_indices F h hb hw)

end CountField
end Binomial
end TaylorGalois
