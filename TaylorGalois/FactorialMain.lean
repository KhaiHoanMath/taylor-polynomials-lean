import TaylorGalois.FactorialSylvester
import TaylorGalois.FactorialAlternating
import TaylorGalois.SylvesterSchur.SylvesterSchur

/-!
# Complete factorial-power irreducibility and alternating containment

Sylvester--Schur supplies a stronger range than the numerical alternatives
in the manuscript: every signed factorial-power section is irreducible
as soon as its degree exceeds its exponent.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Central

variable {k n : ℕ} {ε : ℕ → ℚ}

/-- Every signed reciprocal-factorial-power section is irreducible when
its degree exceeds its exponent. -/
theorem irreducible_of_exponent_lt_degree (hε : Signs ε) (hk : 0 < k) (hkn : k < n) :
    Irreducible (sectionPoly k n ε) :=
  irreducible_of_sylvester Nat.exists_prime_gt_and_dvd_ascFactorial hε hk hkn

/-- The manuscript's entire alternating-containment range, without either
of its additional numerical irreducibility alternatives. -/
theorem alternating_field_all_exponents (F : Type*) [Field F] [NumberField F]
    (hε : Signs ε) (hk : 0 < k) (hn : 50 ≤ n) (hkn : 2*k ≤ n)
    (hF : baseBound F ≤ n) :
    alt ((sectionPoly k n ε).map (algebraMap ℚ F)) ≤
      image ((sectionPoly k n ε).map (algebraMap ℚ F)) :=
  alternating_field F hε hk hn hkn hF
    (irreducible_of_exponent_lt_degree hε hk (by omega))

/-- A single statement combining the exact degree cutoff with both
irreducibility and the number-field Galois conclusion. -/
theorem manuscript_factorial_power (F : Type*) [Field F] [NumberField F]
    (hε : Signs ε) (hk : 0 < k) (hn : max 50 (max (2*k) (baseBound F)) ≤ n) :
    Irreducible (sectionPoly k n ε) ∧
      alt ((sectionPoly k n ε).map (algebraMap ℚ F)) ≤
        image ((sectionPoly k n ε).map (algebraMap ℚ F)) := by
  have hn50 : 50 ≤ n := (le_max_left _ _).trans hn
  have hkn : 2*k ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hF : baseBound F ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  exact ⟨irreducible_of_exponent_lt_degree hε hk (by omega),
    alternating_field_all_exponents F hε hk hn50 hkn hF⟩

end TaylorGalois.Factorial
