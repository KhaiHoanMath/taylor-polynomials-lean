import TaylorGalois.InertiaClassify

/-!
# Theorems B and C over number fields

The proof uses explicit prime estimates, the two inertia orbits,
double transitivity, and the elementary small-support argument.
All thresholds are uniform in the admissible rows.
-/

open Polynomial Filter Topology
open TaylorGalois.Reciprocal TaylorGalois.PrimeSupply TaylorGalois.Central
open TaylorGalois.Inertia
open scoped Classical

namespace TaylorGalois

variable (F : Type*) [Field F] [NumberField F]
  {a : ℤ} {b C n : ℕ} {u : ℕ → ℚ}

/-- Effective integer version of the group assertions of Theorem B. -/
theorem Reciprocal.row_group_of_bound
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row a b n u).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) :=
  row_group_of_indices F h hb hn hF hu hv (indices_all h hb hn)

/-- The group assertions of Theorem B at the exact threshold of the paper. -/
theorem Reciprocal.row_group_at_threshold {C : ℝ}
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) (hn : threshold F a b C ≤ n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n:ℝ) + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row a b n u).map (Rat.castHom F)
    Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) :=
  row_group_real_of_indices F h hb hC hn hu hv
    (indices_all h hb (threshold_spec F hb hC hn).1)

namespace Binomial

/-- Effective version of the classification under unramifiedness at primes above n. -/
theorem group_of_bound (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b 0 ≤ n) (hF : UnramifiedAbove F n) :
    let f := B ((a:F)/b) n
    Irreducible f ∧ (image f = alt f ↔ CountField.criterion F a b n) ∧
      (image f = ⊤ ↔ ¬ CountField.criterion F a b n) :=
  group_of_indices F h hb hn hF (indices_all h hb hn)

/-- The classification in Theorem C at the stated threshold. -/
theorem group_at_threshold (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : threshold F a b 0 ≤ n) :
    let f := B ((a:F)/b) n
    Irreducible f ∧ (image f = alt f ↔ CountField.criterion F a b n) ∧
      (image f = ⊤ ↔ ¬ CountField.criterion F a b n) := by
  obtain ⟨hn',hF⟩ := threshold_spec F hb le_rfl hn
  rw [Nat.floor_zero] at hn'
  exact group_of_bound F h hb hn' hF

namespace CountField
open Frequency

theorem lowerBound (h : a.natAbs.Coprime b) (hb : 2 ≤ b) : LowerBound F a b := by
  apply lower_of_indices F h hb
  filter_upwards [eventually_ge_atTop (bound a b 0)] with n hn
  exact indices_all h hb hn

/-- The classification, square-root asymptotic, positivity and vanishing
criteria, and the three frequency limits of Theorem C. -/
theorem theoremC (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    (∀ n : ℕ, threshold F a b 0 ≤ n →
      let f := B ((a:F)/b) n
      Irreducible f ∧ (image f = alt f ↔ criterion F a b n) ∧
        (image f = ⊤ ↔ ¬ criterion F a b n)) ∧
    Conclusions F a b :=
  ⟨fun _ hn => group_at_threshold F h hb hn,
    theoremC_of_lowerBound h hb (lowerBound F h hb)⟩

end CountField
end Binomial
end TaylorGalois
