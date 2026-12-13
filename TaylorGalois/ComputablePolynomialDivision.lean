import TaylorGalois.ComputablePolynomialArithmetic
import TaylorGalois.PrescribeDivision

/-!
# Primitive-recursive degree, equality and monic division

The list representation need not be normalized. Degree is found by a
bounded search, and monic long division runs for the input degree plus
one steps. The Boolean test agrees with divisibility for monic divisors.
-/

namespace TaylorGalois.Frequency.Programs.PolynomialCode
open Polynomial

def degree (p : PolynomialCode) : ℕ :=
  Nat.findGreatest (fun i => ¬ RationalCode.eqTest (coeff p i) RationalCode.zero = true)
    (p.length-1)
def leadingCoeff (p : PolynomialCode) : RationalCode := coeff p (degree p)
def zeroTest (p : PolynomialCode) : Bool :=
  p.foldr (fun a b => RationalCode.eqTest a RationalCode.zero && b) true
def eqTest (p q : PolynomialCode) : Bool := zeroTest (sub p q)
def monicTest (p : PolynomialCode) : Bool := RationalCode.eqTest (leadingCoeff p) RationalCode.one
def monomial (n : ℕ) (a : RationalCode) : PolynomialCode :=
  tabulate (n+1) (fun i => if n = i then a else RationalCode.zero)
def cancelLeading (D f : PolynomialCode) : PolynomialCode :=
  sub f (mul D (monomial (degree f - degree D) (leadingCoeff f)))
def divisionStep (D f : PolynomialCode) : PolynomialCode :=
  if zeroTest f then f else if degree f < degree D then f else cancelLeading D f
def remainder (D f : PolynomialCode) : PolynomialCode :=
  (divisionStep D)^[degree f+1] f
def divides (D f : PolynomialCode) : Bool := zeroTest (remainder D f)

theorem degree_primrec : Primrec degree :=
  Primrec.nat_findGreatest (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))
    (Primrec.eq.comp
      (RationalCode.eqTest_primrec.comp (coeff_primrec.comp Primrec.fst Primrec.snd)
        (Primrec.const RationalCode.zero)) (Primrec.const true)).not
theorem leadingCoeff_primrec : Primrec leadingCoeff := coeff_primrec.comp Primrec.id degree_primrec
theorem zeroTest_primrec : Primrec zeroTest :=
  Primrec.list_foldr Primrec.id (Primrec.const true)
    (Primrec.and.comp
      (RationalCode.eqTest_primrec.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.const RationalCode.zero)) (Primrec.snd.comp Primrec.snd)).to₂
theorem eqTest_primrec : Primrec₂ eqTest := zeroTest_primrec.comp sub_primrec
theorem monicTest_primrec : Primrec monicTest :=
  RationalCode.eqTest_primrec.comp leadingCoeff_primrec (Primrec.const RationalCode.one)
theorem monomial_primrec : Primrec₂ monomial :=
  tabulate_primrec (Primrec.succ.comp Primrec.fst)
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst) (Primrec.const RationalCode.zero)).to₂
theorem cancelLeading_primrec : Primrec₂ cancelLeading :=
  sub_primrec.comp Primrec.snd
    (mul_primrec.comp Primrec.fst
      (monomial_primrec.comp
        (Primrec.nat_sub.comp (degree_primrec.comp Primrec.snd) (degree_primrec.comp Primrec.fst))
        (leadingCoeff_primrec.comp Primrec.snd)))
theorem divisionStep_primrec : Primrec₂ divisionStep := by
  exact (Primrec.cond (zeroTest_primrec.comp Primrec.snd) Primrec.snd
    (Primrec.ite
      (Primrec.nat_lt.comp (degree_primrec.comp Primrec.snd) (degree_primrec.comp Primrec.fst))
      Primrec.snd cancelLeading_primrec)).of_eq fun _ => by
        simp [divisionStep, Bool.cond_eq_ite]
theorem remainder_primrec : Primrec₂ remainder :=
  Primrec.nat_iterate (Primrec.succ.comp (degree_primrec.comp Primrec.snd)) Primrec.snd
    (divisionStep_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
theorem divides_primrec : Primrec₂ divides := zeroTest_primrec.comp remainder_primrec

theorem degree_bound (p : PolynomialCode) : (value p).natDegree ≤ p.length-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_value, coeff_eq_zero_of_length_le _ (by omega), RationalCode.value_zero]

@[simp] theorem degree_eq (p : PolynomialCode) : degree p = (value p).natDegree := by
  have hp (i : ℕ) :
      (¬ RationalCode.eqTest (coeff p i) RationalCode.zero = true) ↔ (value p).coeff i ≠ 0 := by
    simp only [RationalCode.eqTest_iff, RationalCode.value_zero, coeff_value]
  apply le_antisymm
  · by_cases hz : degree p = 0
    · simp [hz]
    · exact le_natDegree_of_ne_zero ((hp _).mp (Nat.findGreatest_of_ne_zero rfl hz))
  · by_cases hz : value p = 0
    · simp [hz]
    apply Nat.le_findGreatest (degree_bound p)
    apply (hp _).mpr
    exact leadingCoeff_ne_zero.mpr hz

@[simp] theorem leadingCoeff_value (p : PolynomialCode) :
    rationalValue (leadingCoeff p) = (value p).leadingCoeff := by
  rw [leadingCoeff, degree_eq, ← coeff_value]
  rfl

theorem value_eq_zero_iff (p : PolynomialCode) :
    value p = 0 ↔ ∀ a ∈ p, rationalValue a = 0 := by
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hc := congrArg (fun f : ℚ[X] => f.coeff i) h
    simpa [coeff_value, coeff, List.getD_eq_getElem?_getD, hi] using hc
  · intro h
    ext i
    rw [Polynomial.coeff_zero, coeff_value]
    by_cases hi : i < p.length
    · rw [coeff, List.getD_eq_getElem p _ hi]
      exact h _ (List.getElem_mem hi)
    · rw [coeff_eq_zero_of_length_le _ (Nat.le_of_not_gt hi), RationalCode.value_zero]

theorem zeroTest_iff (p : PolynomialCode) : zeroTest p = true ↔ value p = 0 := by
  rw [value_eq_zero_iff]
  induction p with
  | nil => simp [zeroTest]
  | cons a p ih =>
    simp only [zeroTest, List.foldr_cons, Bool.and_eq_true, RationalCode.eqTest_iff,
      RationalCode.value_zero]
    change (rationalValue a = 0 ∧ zeroTest p = true) ↔ _
    rw [ih]
    simp

theorem eqTest_iff (p q : PolynomialCode) : eqTest p q = true ↔ value p = value q := by
  rw [eqTest, zeroTest_iff, value_sub, sub_eq_zero]
theorem monicTest_iff (p : PolynomialCode) : monicTest p = true ↔ (value p).Monic := by
  rw [monicTest, RationalCode.eqTest_iff, leadingCoeff_value, RationalCode.value_one]
  rfl

@[simp] theorem value_monomial (n : ℕ) (a : RationalCode) :
    value (monomial n a) = C (rationalValue a) * X ^ n := by
  ext i
  rw [coeff_value, monomial, coeff_tabulate, C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  by_cases hn : n = i
  · subst i
    simp
  · by_cases hi : i < n+1 <;> simp [hn, hi]

@[simp] theorem value_cancelLeading (D f : PolynomialCode) :
    value (cancelLeading D f) = Prescription.Effective.cancelLeading (value D) (value f) := by
  simp only [cancelLeading, value_sub, value_mul, value_monomial, degree_eq, leadingCoeff_value,
    Prescription.Effective.cancelLeading, Prescription.Effective.minus_eq,
    Prescription.Effective.times_eq, Prescription.Effective.mono_eq]

theorem zeroTest_iterate_eq (D : PolynomialCode) (n : ℕ) (f : PolynomialCode) :
    zeroTest ((divisionStep D)^[n] f) =
      Prescription.Effective.dividesAux (value D) n (value f) := by
  induction n generalizing f with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Prescription.Effective.dividesAux,
      Prescription.Effective.rat_eq, map_zero]
    apply Bool.eq_iff_iff.mpr
    simpa using zeroTest_iff f
  | succ n ih =>
    by_cases hz : zeroTest f = true
    · have hf := (zeroTest_iff f).mp hz
      have hstep : divisionStep D f = f := by simp [divisionStep, hz]
      rw [Function.iterate_fixed hstep]
      simp [Prescription.Effective.dividesAux, hf, hz]
    · by_cases hd : degree f < degree D
      · have hf : value f ≠ 0 := fun h => hz ((zeroTest_iff f).mpr h)
        have hstep : divisionStep D f = f := by simp only [divisionStep, if_neg hz, if_pos hd]
        rw [Function.iterate_fixed hstep]
        have hd' : (value f).natDegree < (value D).natDegree := by simpa using hd
        simp [Prescription.Effective.dividesAux, hf, hd', hz]
      · rw [Function.iterate_succ_apply, show divisionStep D f = cancelLeading D f by
          simp only [divisionStep, if_neg hz, if_neg hd], ih, value_cancelLeading]
        have hf : value f ≠ 0 := fun h => hz ((zeroTest_iff f).mpr h)
        have hd' : ¬ (value f).natDegree < (value D).natDegree := by simpa using hd
        simp [Prescription.Effective.dividesAux, hf, hd']

theorem divides_iff (D f : PolynomialCode) (hD : (value D).Monic) :
    divides D f = true ↔ value D ∣ value f := by
  rw [divides, remainder, zeroTest_iterate_eq, degree_eq]
  exact Prescription.Effective.divides_iff hD (value f)

end TaylorGalois.Frequency.Programs.PolynomialCode
