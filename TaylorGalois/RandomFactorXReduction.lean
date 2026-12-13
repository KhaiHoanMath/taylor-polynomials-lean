import TaylorGalois.RandomRationalFactorEvents
import TaylorGalois.RandomXAdic
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# Removing powers of `X` from simultaneous factors

Outside the explicitly controlled prefix-zero events, every factor of
common degree `d` gives a factor with nonzero constant coefficient and
degree `d-r`, where `r` is smaller than the chosen prefix length. The
result uses actual divisors and retains the common degree and all shifts.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped Classical BigOperators

theorem monic_factor_strip_X {K : Type*} [Field K] {f g : K[X]}
    (hg : g.Monic) (hgf : g ∣ f) {s : ℕ} (hs : ¬(X : K[X])^s ∣ f) :
    ∃ r < s, ∃ u : K[X], u.Monic ∧ u.coeff 0 ≠ 0 ∧
      r+u.natDegree = g.natDegree ∧ u ∣ f := by
  let r := g.natTrailingDegree
  have hXg : (X : K[X])^r ∣ g :=
    X_pow_dvd_iff.mpr (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hrs : r < s := by
    by_contra h
    exact hs ((pow_dvd_pow _ (Nat.le_of_not_lt h)).trans (hXg.trans hgf))
  obtain ⟨u,hu⟩ := hXg
  have hmu : u.Monic := (monic_X_pow r).of_mul_monic_left (hu ▸ hg)
  have h0 : u.coeff 0 ≠ 0 := by
    intro hz
    apply (coeff_natTrailingDegree_ne_zero.mpr hg.ne_zero)
    change g.coeff r = 0
    rw [hu,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
    exact hz
  have hdeg : g.natDegree = r+u.natDegree := by
    rw [hu,(monic_X_pow r).natDegree_mul hmu,natDegree_X_pow]
  have hug : u ∣ g := ⟨X^r,by rw [hu,mul_comm]⟩
  exact ⟨r,hrs,u,hmu,h0,hdeg.symm,hug.trans hgf⟩

def jointShiftedUnitFactorDegreeEvent {I : Type*} (q : I → ℕ)
    [∀ i, Fact (q i).Prime] {L n : ℕ} (d s : ℕ) (a : Fin n → Fin L) : Prop :=
  ∀ i, ∃ r : Fin s, ∃ g : MonicDegree (ZMod (q i)) (d-r.val),
    g.val.coeff 0 ≠ 0 ∧ r.val ≤ d ∧ g.val ∣ monicPolynomial (R := ZMod (q i)) a

theorem joint_factor_shifted_unit_of_no_X_power {I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {L n d s : ℕ} (a : Fin n → Fin L)
    (h : jointFactorDegreeEvent q d a)
    (hX : ∀ i, ¬(X : (ZMod (q i))[X])^s ∣ monicPolynomial a) :
    jointShiftedUnitFactorDegreeEvent q d s a := by
  intro i
  obtain ⟨g,hg⟩ := h i
  obtain ⟨r,hrs,u,hu,hu0,hdeg,huf⟩ := monic_factor_strip_X g.property.1 hg (hX i)
  rw [g.property.2] at hdeg
  have hdu : u.natDegree = d-r := by omega
  exact ⟨⟨r,hrs⟩,⟨u,hu,hdu⟩,hu0,by change r ≤ d; omega,huf⟩

private theorem eventMass_split {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (E B : Ω → Prop) :
    eventMass w E = eventMass w (fun a => E a ∧ B a)+
      eventMass w (fun a => E a ∧ ¬B a) := by
  unfold eventMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases he : E a <;> by_cases hb : B a <;> simp [he,hb]

theorem reducible_mass_le_X_power_and_shifted_factors {I : Type*} [Fintype I]
    (q : I → ℕ) [∀ i, Fact (q i).Prime] {L n s : ℕ}
    (hn : 2 ≤ n) (hsn : s ≤ n) {p : Fin L → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => ¬ Irreducible (monicPolynomial (R := ℚ) a)) ≤
      (∑ i, (zeroResidueMass (q i) p)^s)+
      ∑ d ∈ Icc 1 (n/2), eventMass (vectorMass (fun _ : Fin n => p))
        (jointShiftedUnitFactorDegreeEvent q d s) := by
  let w := vectorMass (fun _ : Fin n => p)
  let E : (Fin n → Fin L) → Prop :=
    fun a => ¬ Irreducible (monicPolynomial (R := ℚ) a)
  let B : (Fin n → Fin L) → Prop :=
    fun a => ∃ i, (X : (ZMod (q i))[X])^s ∣ monicPolynomial a
  have hw : ∀ a, 0 ≤ w a := vectorMass_nonneg (fun _ a => hp a)
  have hbad : eventMass w B ≤ ∑ i, (zeroResidueMass (q i) p)^s := by
    have hh := eventMass_le_sum_of_cover hw (univ : Finset I) B
      (fun i a => (X : (ZMod (q i))[X])^s ∣ monicPolynomial a)
      (fun a ha => by obtain ⟨i,hi⟩ := ha; exact ⟨i,mem_univ i,hi⟩)
    calc
      _ ≤ ∑ i, eventMass w
          (fun a => (X : (ZMod (q i))[X])^s ∣ monicPolynomial a) := hh
      _ = _ := by
        apply sum_congr rfl
        intro i _
        exact monicPolynomial_X_pow_mass (q i) p hs hsn
  have hgood : eventMass w (fun a => E a ∧ ¬B a) ≤
      ∑ d ∈ Icc 1 (n/2), eventMass w (jointShiftedUnitFactorDegreeEvent q d s) := by
    apply eventMass_le_sum_of_cover hw
    intro a ha
    obtain ⟨d,hd,hg⟩ := reducible_monicPolynomial_joint_factor q hn a ha.1
    refine ⟨d,hd,joint_factor_shifted_unit_of_no_X_power q a hg ?_⟩
    intro i hi
    exact ha.2 ⟨i,hi⟩
  change eventMass w E ≤ _
  rw [eventMass_split w E B]
  have hpart : eventMass w (fun a => E a ∧ B a) ≤ eventMass w B :=
    eventMass_mono hw (fun _ ha => ha.2)
  exact add_le_add (hpart.trans hbad) hgood

end TaylorGalois.RandomPolynomial
