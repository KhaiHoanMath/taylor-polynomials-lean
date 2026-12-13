import TaylorGalois.RandomRationalFactors
import TaylorGalois.RandomPolynomialMixing
import TaylorGalois.RandomReducedFractions
import TaylorGalois.RandomBonferroni
import Mathlib.Algebra.Field.ZMod

/-!
# Reducibility and simultaneous factor-degree events

All finite-field reductions use the same sampled integer coefficients.
Rational reducibility therefore implies a common factor degree in every
reduction. A finite union bound transports this exact algebraic implication
to arbitrary nonnegative coefficient weights.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped Classical BigOperators

theorem map_monicPolynomial {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) {L n : ℕ} (a : Fin n → Fin L) :
    (monicPolynomial (R := R) a).map φ = monicPolynomial (R := S) a := by
  simp [monicPolynomial,Polynomial.map_sum]

def jointFactorDegreeEvent {I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]
    {L n : ℕ} (d : ℕ) (a : Fin n → Fin L) : Prop :=
  ∀ i, ∃ g : MonicDegree (ZMod (q i)) d,
    g.val ∣ monicPolynomial (R := ZMod (q i)) a

/-- The same event, retaining the nonzero constant coefficient required by
the quotient-character estimates. -/
def jointUnitFactorDegreeEvent {I : Type*} (q : I → ℕ) [∀ i, Fact (q i).Prime]
    {L n : ℕ} (d : ℕ) (a : Fin n → Fin L) : Prop :=
  ∀ i, ∃ g : MonicDegree (ZMod (q i)) d,
    g.val.coeff 0 ≠ 0 ∧ g.val ∣ monicPolynomial (R := ZMod (q i)) a

theorem reducible_monicPolynomial_joint_factor {I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {L n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → Fin L) (hred : ¬ Irreducible (monicPolynomial (R := ℚ) a)) :
    ∃ d ∈ Icc 1 (n/2), jointFactorDegreeEvent q d a := by
  have hred' : ¬ Irreducible ((monicPolynomial (R := ℤ) a).map (algebraMap ℤ ℚ)) := by
    simpa only [map_monicPolynomial] using hred
  obtain ⟨d,hd,hg⟩ := exists_simultaneous_monic_small_factor
    (monicPolynomial_monic (R := ℤ) a)
    (by simpa only [monicPolynomial_natDegree] using hn) hred'
    (fun i => ZMod (q i))
  refine ⟨d,by simpa only [monicPolynomial_natDegree] using hd,?_⟩
  intro i
  obtain ⟨g,hm,hdeg,hdiv⟩ := hg i
  exact ⟨⟨g,hm,hdeg⟩,by simpa only [map_monicPolynomial] using hdiv⟩

theorem jointFactorDegreeEvent_unit_of_constant_nonzero {I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {L n d : ℕ} (a : Fin n → Fin L)
    (h : jointFactorDegreeEvent q d a)
    (h0 : ∀ i, (monicPolynomial (R := ZMod (q i)) a).coeff 0 ≠ 0) :
    jointUnitFactorDegreeEvent q d a := by
  intro i
  obtain ⟨g,hg⟩ := h i
  refine ⟨g,?_,hg⟩
  obtain ⟨r,hr⟩ := hg
  intro hz
  apply h0 i
  rw [hr,mul_coeff_zero,hz,zero_mul]

/-- A finite weighted union bound stated with an explicit covering implication. -/
theorem eventMass_le_sum_of_cover {Ω D : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (s : Finset D)
    (E : Ω → Prop) (F : D → Ω → Prop)
    (hcover : ∀ x, E x → ∃ d ∈ s, F d x) :
    eventMass w E ≤ ∑ d ∈ s, eventMass w (F d) := by
  unfold eventMass
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : E x
  · obtain ⟨d,hd,hF⟩ := hcover x hx
    rw [if_pos hx]
    calc
      w x = (if F d x then w x else 0) := by rw [if_pos hF]
      _ ≤ ∑ j ∈ s, if F j x then w x else 0 := by
        apply single_le_sum _ hd
        intro j _
        split <;> simp_all
  · rw [if_neg hx]
    exact sum_nonneg (fun j _ => by split <;> simp_all)

theorem reducible_monicPolynomial_mass_le_sum_joint_factors {I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {L n : ℕ} (hn : 2 ≤ n)
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬ Irreducible (monicPolynomial (R := ℚ) a)) ≤
      ∑ d ∈ Icc 1 (n/2),
        eventMass (vectorMass (fun _ : Fin n => p)) (jointFactorDegreeEvent q d) := by
  apply eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => hp a))
  exact fun a ha => reducible_monicPolynomial_joint_factor q hn a ha

theorem reducible_monicPolynomial_mass_of_constant_nonzero_le_sum {I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {L n : ℕ} (hn : 2 ≤ n)
    {p : Fin L → ℝ} (hp : ∀ a, 0 ≤ p a) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬ Irreducible (monicPolynomial (R := ℚ) a) ∧
        ∀ i, (monicPolynomial (R := ZMod (q i)) a).coeff 0 ≠ 0) ≤
      ∑ d ∈ Icc 1 (n/2),
        eventMass (vectorMass (fun _ : Fin n => p)) (jointUnitFactorDegreeEvent q d) := by
  apply eventMass_le_sum_of_cover (vectorMass_nonneg (fun _ a => hp a))
  intro a ha
  obtain ⟨d,hd,hg⟩ := reducible_monicPolynomial_joint_factor q hn a ha.1
  exact ⟨d,hd,jointFactorDegreeEvent_unit_of_constant_nonzero q a hg ha.2⟩

end TaylorGalois.RandomPolynomial
