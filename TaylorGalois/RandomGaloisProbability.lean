import TaylorGalois.RandomAnatomyProbability
import TaylorGalois.RandomAnatomyCertificates
import TaylorGalois.RandomIrreducibility

/-!
# The four-prime Galois failure estimate

Rational reducibility and the six modular anatomy events are bounded
by proved estimates. No Galois-probability hypothesis remains.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped Classical BigOperators Topology

def galoisFailureConstant : ℝ :=
  irreducibilityConstant + ∑ j : Fin 6, anatomyFailureConstant j

theorem anatomyFailureConstant_nonneg (j : Fin 6) : 0 ≤ anatomyFailureConstant j := by
  have hC := singleFactorConstant_nonneg (show 0 ≤ smoothDegreeConstant by
    unfold smoothDegreeConstant; positivity)
  fin_cases j
  · change 0 ≤ (3 : ℝ)
    norm_num
  · change 0 ≤ (4 : ℝ)
    norm_num
  · exact hC
  · change 0 ≤ 3 * Real.exp 5
    positivity
  · change 0 ≤ 3 * Real.exp 5
    positivity
  · change 0 ≤ 4 + 6 * Real.exp 5
    positivity

theorem galoisFailureConstant_pos : 0 < galoisFailureConstant :=
  add_pos_of_pos_of_nonneg irreducibilityConstant_pos (sum_nonneg fun j _ => anatomyFailureConstant_nonneg j)

/-- A concrete finite-event union bound in the actual coefficient model. -/
theorem galois_failure_mass_le {L n q : ℕ} [Fact q.Prime]
    (hn : GaloisAnatomyNumerics n) {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬Means.witness (monicPolynomial (R := ℚ) a)) ≤
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) +
      ∑ j : Fin 6, eventMass (vectorMass (fun _ : Fin n => p)) (anatomyFailure q j) := by
  let w := vectorMass (fun _ : Fin n => p)
  let I := fun a : Fin n → Fin L => ¬Irreducible (monicPolynomial (R := ℚ) a)
  let E := fun a : Fin n → Fin L => ∃ j : Fin 6, anatomyFailure q j a
  have hw : ∀ a, 0 ≤ w a := vectorMass_nonneg (fun _ a => hp a)
  have hcover : eventMass w (fun a => ¬Means.witness (monicPolynomial (R := ℚ) a)) ≤
      eventMass w (fun a => I a ∨ E a) := by
    apply eventMass_mono hw
    intro a ha
    by_contra hnone
    have hi : Irreducible (monicPolynomial (R := ℚ) a) := by
      by_contra hh
      exact hnone (Or.inl hh)
    have hg (j : Fin 6) : ¬anatomyFailure q j a := fun hh => hnone (Or.inr ⟨j,hh⟩)
    exact ha (monicPolynomial_witness_of_no_anatomy_failure hn a hi hg)
  have hE : eventMass w E ≤ ∑ j : Fin 6, eventMass w (anatomyFailure q j) := by
    apply eventMass_le_sum_of_cover hw univ E (fun j a => anatomyFailure q j a)
    rintro a ⟨j,hj⟩
    exact ⟨j,mem_univ j,hj⟩
  exact (hcover.trans (eventMass_or_le hw I E)).trans (add_le_add le_rfl hE)

/-- The actual rational Galois-witness failure has an explicit positive
power saving for every positive law passing the four-prime test. -/
theorem positive_law_witness_failure_eventually {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ¬Means.witness (monicPolynomial (R := ℚ) a)) ≤
        galoisFailureConstant * (n : ℝ)^(-galoisAnatomyExponent) := by
  filter_upwards [positive_law_fourPrime_irreducibility_eventually q hc hprod hL hp hs h,
    positive_law_anatomy_failure_bound q hc hprod hL hp hs h,
    eventually_galois_anatomy_numerics] with n hirred hanatomy hnum
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hnum.degree_large; omega)
  have hI : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) ≤
      irreducibilityConstant*(n : ℝ)^(-galoisAnatomyExponent) :=
    hirred.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [galoisAnatomyExponent,galoisAnatomyAlpha]))
      irreducibilityConstant_pos.le)
  have hsum : (∑ j : Fin 6, eventMass (vectorMass (fun _ : Fin n => p))
      (anatomyFailure (q 0) j)) ≤
      (∑ j : Fin 6, anatomyFailureConstant j)*(n : ℝ)^(-galoisAnatomyExponent) := by
    rw [sum_mul]
    exact sum_le_sum (fun j _ => hanatomy 0 j)
  calc
    _ ≤ eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ¬Irreducible (monicPolynomial (R := ℚ) a)) +
        ∑ j : Fin 6, eventMass (vectorMass (fun _ : Fin n => p))
          (anatomyFailure (q 0) j) := galois_failure_mass_le hnum (fun a => (hp a).le)
    _ ≤ irreducibilityConstant*(n : ℝ)^(-galoisAnatomyExponent) +
        (∑ j : Fin 6, anatomyFailureConstant j)*(n : ℝ)^(-galoisAnatomyExponent) :=
      add_le_add hI hsum
    _ = _ := by unfold galoisFailureConstant; ring

/-- The formerly missing four-prime estimate is now a proved theorem. -/
theorem fourPrimeEstimate (L : ℕ) [NeZero L] : Alphabet.FourPrimeEstimate L := by
  intro p hp hs h
  have hL := two_le_alphabet_of_fourier hs h
  exact monicEstimate_of_witness_failure_bound hp hs galoisFailureConstant_pos.le
    galoisAnatomyExponent_pos
    (positive_law_witness_failure_eventually certifiedPrimes certifiedPrimes_coprime
      certifiedPrimes_product hL hp hs h)

end TaylorGalois.RandomPolynomial
