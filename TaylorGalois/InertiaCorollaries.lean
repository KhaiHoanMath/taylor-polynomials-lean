import TaylorGalois.InertiaMain
import TaylorGalois.CountFieldConsequences

/-!
# Effective and asymptotic consequences of Theorem C

The alternating containment at the explicit threshold yields a numerical
upper bound for every counting interval. For large degrees the exceptional
degrees are exactly the alternating ones.
-/

open Polynomial Filter
open TaylorGalois.PrimeSupply TaylorGalois.Central
open scoped Classical

namespace TaylorGalois.Binomial.CountField

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {b : ℕ}

/-- A numerical exceptional-count bound valid for every interval [1,X]. -/
theorem exceptional_upper_all (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (X : ℕ) :
    count (exceptional F a b) X ≤
      threshold F a b 0 - 1 + Module.finrank ℚ F * Nat.sqrt (a.natAbs + b*X) := by
  apply exceptional_upper h hb _ X
  intro n hn
  obtain ⟨hn',hu⟩ := threshold_spec F hb le_rfl hn
  rw [Nat.floor_zero] at hn'
  exact alternating_of_indices F h hb hn' hu (indices_all h hb hn')

/-- Counting images equal to the alternating group gives the same leading
constant as counting all the non-symmetric images. -/
theorem sqrtCount_alternating (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    SqrtCount (fun n => image (B ((a:F)/b) n) = alt (B ((a:F)/b) n)) (constant F a b) := by
  apply (sqrtCount_exceptional h hb (lowerBound F h hb)).congr
  filter_upwards [eventually_classification h hb (lowerBound F h hb)] with n hn
  rw [exceptional,ne_eq,hn.2,not_not,hn.1]

/-- The finite square-class test for a positive constant is equivalent to
the existence of arbitrarily large alternating images. -/
theorem alternating_unbounded_iff (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    (∀ N : ℕ, ∃ n ≥ N, image (B ((a:F)/b) n) = alt (B ((a:F)/b) n)) ↔ 0 < constant F a b :=
  (sqrtCount_alternating F h hb).unbounded_iff (constant_nonneg F a b)

/-- Positive nonintegral rational parameters always give infinitely many
alternating sections, over any fixed number field. -/
theorem alternating_unbounded (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hp : 0 < a) :
    ∀ N : ℕ, ∃ n ≥ N, image (B ((a:F)/b) n) = alt (B ((a:F)/b) n) :=
  (alternating_unbounded_iff F h hb).mpr (constant_pos F hp (by omega))

/-- Explicit rational criterion, including negative parameters. -/
theorem rational_alternating_iff (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    (∀ N : ℕ, ∃ n ≥ N, image (B ((a:ℚ)/b) n) = alt (B ((a:ℚ)/b) n)) ↔
      0 < a ∨ GoodNegative a.natAbs b :=
  rational_alternating_unbounded_iff h hb (lowerBound ℚ h hb)

end TaylorGalois.Binomial.CountField
