import TaylorGalois.RandomAdditiveParameters

/-!
# Uniform additive lower tails throughout m ≤ n / log n

This finite estimate has no auxiliary sieve-order hypothesis. Its only error
is n³ times the actual joint discrepancy through half the polynomial degree.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem vector_eventMass_le_one {L n : ℕ} {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (E : (Fin n → Fin L) → Prop) :
    eventMass (vectorMass (fun _ : Fin n => p)) E ≤ 1 := by
  calc
    _ ≤ ∑ a : Fin n → Fin L, vectorMass (fun _ => p) a := by
      apply sum_le_sum
      intro a _
      split
      · exact le_rfl
      · exact vectorMass_nonneg (fun _ j => hp j) a
    _ = 1 := by
      convert (vectorMass_sum (p := fun _ : Fin n => p) (fun _ => hs)) using 1 <;> congr
      exact Subsingleton.elim _ _

/-- A quantitative lower tail, uniform in every selected set of degrees.
Repeated factors are counted with their multiplicities. -/
theorem coordinate_selected_additive_uniform {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    {n m : ℕ} (hn : 15 ≤ n) (hlog : 1 ≤ Real.log n)
    (hm : (m : ℝ) ≤ (n : ℝ) / Real.log n) (i : I) (D : ℕ → Prop) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) m D : ℝ) ≤
        selectedDegreeMean m D / 16) ≤
      2 * Real.exp (5 - selectedDegreeMean m D / 16) +
        (n : ℝ)^3 * jointBoundedDiscrepancy q p n (n/2) := by
  let H := selectedDegreeMean m D
  let ℓ := m/32
  let T := selectedDegreeMean ℓ D
  have hH : 0 ≤ H := selectedDegreeMean_nonneg m D
  have hΔ := jointBoundedDiscrepancy_nonneg q p n (n/2)
  by_cases hlarge : 64 ≤ H
  · have hm64 : 64 ≤ m := by
      have hh := selectedDegreeMean_le_nat m D
      have hr : (64 : ℝ) ≤ m := hlarge.trans hh
      exact_mod_cast hr
    have hℓ : 1 ≤ ℓ := by dsimp only [ℓ]; omega
    have hℓm : ℓ ≤ m := Nat.div_le_self m 32
    have hmn : m ≤ n := by
      exact_mod_cast hm.trans (div_le_self (Nat.cast_nonneg n) hlog)
    have hHT : H ≤ T + 32 := selectedDegreeMean_truncation hℓm (by
      dsimp only [ℓ]; omega : m ≤ 32 * (ℓ + 1)) D
    have hb := coordinate_selected_additive_lower_tail q hp hs n (n/2) ℓ
      (additiveSieveOrder ℓ) i D (additiveSieveOrder_budget hlog hm)
      (additiveSieveOrder_valid ℓ)
    have hevent : eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) m D : ℝ) ≤ H/16) ≤
        eventMass (vectorMass (fun _ : Fin n => p))
          (fun a => (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D : ℝ) ≤ T/8) := by
      apply eventMass_mono (vectorMass_nonneg (fun _ a => hp a))
      intro a ha
      have hc : (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) ℓ D : ℝ) ≤
          selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) m D := by
        exact_mod_cast selectedFactorCount_mono_cutoff
          (monicPolynomial (R := ZMod (q i)) a) hℓm D
      linarith only [hc, ha, hHT, hlarge]
    apply (hevent.trans hb).trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (show 1 - T/8 ≤ 5 - H/16 by linarith only [hHT, hH])) (by norm_num)
    · exact mul_le_mul_of_nonneg_right
        (additiveSieve_error_coefficient hn hℓ (hℓm.trans hmn)) hΔ
  · have hmass := vector_eventMass_le_one hp hs
      (fun a : Fin n → Fin L =>
        (selectedFactorCount (monicPolynomial (R := ZMod (q i)) a) m D : ℝ) ≤ H/16)
    have he : 1 ≤ Real.exp (5-H/16) := Real.one_le_exp_iff.mpr (by linarith only [hlarge])
    have herr : 0 ≤ (n : ℝ)^3 * jointBoundedDiscrepancy q p n (n/2) :=
      mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) hΔ
    exact hmass.trans (by change 1 ≤ 2 * Real.exp (5-H/16) + _; linarith only [he,herr])

end TaylorGalois.RandomPolynomial
