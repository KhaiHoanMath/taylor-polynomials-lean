import TaylorGalois.RandomIidBridge
import TaylorGalois.RandomFactorXReduction

/-!
# Taylor reversals have exactly the finite random-polynomial law

The coefficients of the monic reversal are the reversed initial word.
The preceding iid bridge proves that this reversal has the same finite
product law. Thus the finite Fourier and factor-sieve probabilities apply
to precisely the monic sections in Alphabet.MonicEstimate.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 400000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical ENNReal

variable {L : ℕ} [NeZero L]

theorem monicRow_eq_monicPolynomial (w : Alphabet.Word L) (n : ℕ) :
    Alphabet.monicRow w n =
      monicPolynomial (R := ℚ) (reverseVector n (wordPrefix n w)) := by
  obtain ⟨hm,hd,hcoeff⟩ := Alphabet.monicRow_spec w n
  have hmp := monicPolynomial_monic (R := ℚ) (reverseVector n (wordPrefix n w))
  have hdp := monicPolynomial_natDegree (R := ℚ) (reverseVector n (wordPrefix n w))
  ext j
  rcases lt_trichotomy j n with hj | he | hj
  · rw [hcoeff j hj,monicPolynomial_coeff_lt _ ⟨j,hj⟩]
    simp only [reverseVector_apply,wordPrefix,Fin.val_rev,Nat.sub_sub]
  · subst j
    have h1 : (Alphabet.monicRow w n).coeff n = 1 := by
      simpa only [hd] using hm.coeff_natDegree
    have h2 : (monicPolynomial (R := ℚ) (reverseVector n (wordPrefix n w))).coeff n = 1 := by
      simpa only [hdp] using hmp.coeff_natDegree
    rw [h1,h2]
  · have h1 : (Alphabet.monicRow w n).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa only [hd] using hj)
    have h2 : (monicPolynomial (R := ℚ) (reverseVector n (wordPrefix n w))).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa only [hdp] using hj)
    rw [h1,h2]

/-- Every event on the actual monic Taylor sections has exactly the
finite coefficient probability used throughout the discrepancy proof. -/
theorem iid_monicRow_event {p : Fin L → ℝ} (hp : ∀ j, 0 < p j)
    (hs : ∑ j, p j = 1) (n : ℕ) (E : ℚ[X] → Prop) :
    (Alphabet.iid p {w | E (Alphabet.monicRow w n)}).toReal =
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => E (monicPolynomial (R := ℚ) a)) := by
  simp_rw [monicRow_eq_monicPolynomial]
  exact iid_reversed_prefix_event hp hs n (fun a => E (monicPolynomial (R := ℚ) a))

/-- Rational reducibility of the actual iid Taylor reversal is bounded by
the simultaneous finite-field factor-degree events. -/
theorem iid_monicRow_reducible_le_joint_factors {I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {p : Fin L → ℝ}
    (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1) {n : ℕ} (hn : 2 ≤ n) :
    (Alphabet.iid p {w | ¬ Irreducible (Alphabet.monicRow w n)}).toReal ≤
      ∑ d ∈ Icc 1 (n/2),
        eventMass (vectorMass (fun _ : Fin n => p)) (jointFactorDegreeEvent q d) := by
  rw [iid_monicRow_event hp hs n (fun f => ¬ Irreducible f)]
  exact reducible_monicPolynomial_mass_le_sum_joint_factors q hn (fun a => (hp a).le)

/-- The zero-root exception and shifted unit-factor events, transported to
the actual infinite iid word measure. -/
theorem iid_monicRow_reducible_le_X_power_and_shifted_factors
    {I : Type*} [Fintype I] (q : I → ℕ) [∀ i, Fact (q i).Prime]
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    {n s : ℕ} (hn : 2 ≤ n) (hsn : s ≤ n) :
    (Alphabet.iid p {w | ¬ Irreducible (Alphabet.monicRow w n)}).toReal ≤
      (∑ i, (zeroResidueMass (q i) p)^s)+
      ∑ d ∈ Icc 1 (n/2), eventMass (vectorMass (fun _ : Fin n => p))
        (jointShiftedUnitFactorDegreeEvent q d s) := by
  rw [iid_monicRow_event hp hs n (fun f => ¬ Irreducible f)]
  exact reducible_mass_le_X_power_and_shifted_factors q hn hsn (fun a => (hp a).le) hs

end TaylorGalois.RandomPolynomial
