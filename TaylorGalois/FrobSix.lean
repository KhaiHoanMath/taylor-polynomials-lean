import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The degree-six Frobenius certificate modulo five

For the reversed central section we use an explicit Bézout identity with
the derivative. Three fifth-power reductions give the action of the cube
of Frobenius on the quartic and quadratic factors separately.
-/

noncomputable section

open Polynomial Finset

namespace TaylorGalois

local instance primeFiveForReversal : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Coefficientwise reduction of the reversed central-binomial section. -/
abbrev revSix : (ZMod 5)[X] :=
  ∑ j ∈ range 7, C (j.centralBinom : ZMod 5) * X^(6-j)

private theorem five_zero : (5 : (ZMod 5)[X]) = 0 := by
  simpa only [C_ofNat, map_zero] using
    congrArg (C : ZMod 5 →+* (ZMod 5)[X]) (show (5 : ZMod 5) = 0 by decide)

theorem revSix_eq : revSix = X^6 + 2*X^5 + X^4 + 2*X + 4 := by
  norm_num [revSix, Finset.sum_range_succ, C_ofNat,
    show Nat.centralBinom 0 = 1 by decide, show Nat.centralBinom 1 = 2 by decide,
    show Nat.centralBinom 2 = 6 by decide, show Nat.centralBinom 3 = 20 by decide,
    show Nat.centralBinom 4 = 70 by decide, show Nat.centralBinom 5 = 252 by decide,
    show Nat.centralBinom 6 = 924 by decide]
  linear_combination (X^4 + 4*X^3 + 14*X^2 + 50*X + 184) * five_zero

theorem revSix_natDegree : revSix.natDegree = 6 := by
  rw [revSix_eq]
  compute_degree!

theorem revSix_separable : revSix.Separable := by
  rw [revSix_eq, separable_def']
  refine ⟨X - 1, -X^2 - X, ?_⟩
  norm_num [derivative_mul, derivative_X_pow, C_ofNat]
  linear_combination -(X^7 + 3*X^6 + 3*X^5 + X^4 + 1) * five_zero

private def quartic : (ZMod 5)[X] := X^4 + 2*X^3 - X^2 + X + 2

private theorem revSix_factorization : revSix = quartic * (X^2 + 2) := by
  rw [revSix_eq, quartic]
  linear_combination -(X^3) * five_zero

private theorem fifth_step {a b c p : (ZMod 5)[X]} (hab : p ∣ a - b)
    (hbc : p ∣ b^5 - c) : p ∣ a^5 - c := by
  have h := dvd_add (hab.trans (sub_dvd_pow_sub_pow a b 5)) hbc
  rwa [sub_add_sub_cancel] at h

set_option maxRecDepth 4096 in
/-- The quartic factor splits over the field of 125 elements. -/
theorem revSix_factor :
    ∃ h : (ZMod 5)[X], h ∣ revSix ∧ h.natDegree = 4 ∧ h ∣ X^125 - X := by
  refine ⟨quartic, ⟨X^2 + 2, revSix_factorization⟩, ?_, ?_⟩
  · unfold quartic
    compute_degree!
  · have h₁ : quartic ∣ X^5 - (2*X^2 - 1) := by
      refine ⟨X - 2, ?_⟩
      unfold quartic
      linear_combination (X^3 - X^2 + 1) * five_zero
    have h₂ : quartic ∣ (2*X^2 - 1)^5 - (-X^3 + 2*X) := by
      refine ⟨2*X^6 + X^5 - X^3 + 2*X^2 - 2*X + 2, ?_⟩
      unfold quartic
      linear_combination (6*X^10 - X^9 - 16*X^8 + 15*X^6 - X^5 - 7*X^4 -
        X^3 + 2*X^2 - 1) * five_zero
    have h₃ : quartic ∣ (-X^3 + 2*X)^5 - X := by
      refine ⟨-X^11 + 2*X^10 - 2*X^8 - X^7 + X^6 - X^5 - 2*X^4 - X^3 - X^2 + 2*X, ?_⟩
      unfold quartic
      linear_combination (X^13 + X^12 - 7*X^11 - X^10 + 16*X^9 + 2*X^8 -
        15*X^7 + 7*X^5 + X^3 - X) * five_zero
    rw [show (125 : ℕ) = 5*5*5 by decide, pow_mul, pow_mul]
    exact fifth_step (fifth_step h₁ h₂) h₃

set_option maxRecDepth 4096 in
/-- The quadratic factor does not split over the field of 125 elements. -/
theorem revSix_not_dvd : ¬ revSix ∣ X^125 - X := by
  intro h
  let q : (ZMod 5)[X] := X^2 + 2
  have hq : q ∣ revSix := by rw [revSix_factorization]; exact dvd_mul_left _ _
  have h₁ : q ∣ X^5 - (-X) := by
    refine ⟨X^3 - 2*X, ?_⟩
    unfold q
    linear_combination X * five_zero
  have h₂ : q ∣ (-X)^5 - X := by
    rw [show (-X : (ZMod 5)[X])^5 - X = -(X^5 - (-X)) by ring]
    exact dvd_neg.mpr h₁
  have h₃ : q ∣ X^125 - (-X) := by
    rw [show (125 : ℕ) = 5*5*5 by decide, pow_mul, pow_mul]
    exact fifth_step (fifth_step h₁ h₂) h₁
  have ht : q ∣ C (2 : ZMod 5) * X := by
    rw [C_ofNat, show (2 : (ZMod 5)[X]) * X = (X^125 - (-X)) - (X^125 - X) by ring]
    exact dvd_sub h₃ (hq.trans h)
  have hdeg : q.natDegree = 2 := by unfold q; compute_degree!
  have hl := natDegree_C_mul_X (2 : ZMod 5) (by decide)
  have hu : C (2 : ZMod 5) * X ≠ 0 := ne_zero_of_natDegree_gt
    (show 0 < (C (2 : ZMod 5) * X).natDegree by rw [hl]; decide)
  have hi := natDegree_le_of_dvd ht hu
  omega

end TaylorGalois
