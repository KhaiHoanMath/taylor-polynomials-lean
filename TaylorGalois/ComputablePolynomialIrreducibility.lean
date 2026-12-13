import TaylorGalois.ComputableIntegerPolynomials
import TaylorGalois.ComputablePolynomialDivision
import TaylorGalois.PrescribeInteger

/-!
# Primitive-recursive irreducibility for monic integer polynomials

The bounded search enumerates monic integer divisors using the proved
Cauchy coefficient bound and primitive-recursive monic long division.
The test is proved equivalent to irreducibility over the rationals, so
it can be used inside a numbered-program certificate search.
-/

namespace TaylorGalois.Frequency.Programs.PolynomialCode
open Polynomial

def every {α : Type*} (l : List α) (f : α → Bool) : Bool :=
  l.foldr (fun x b => f x && b) true

theorem every_iff {α : Type*} (l : List α) (f : α → Bool) :
    every l f = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [every]
  | cons x l ih => simp [every, Bool.and_eq_true, ← ih]

theorem every_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => every (l a) (f a)) :=
  Primrec.list_foldr hl (Primrec.const true)
    (Primrec.and.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

def rejectsCandidates (p : PolynomialCode) (d : ℕ) : Bool :=
  every (candidates (bound p) d) (fun q => !(divides q (integerLift p)))

def irreducibleIntegerTest (p : PolynomialCode) : Bool :=
  monicTest (integerLift p) && decide (degree (integerLift p) ≠ 0) &&
    every (List.range (degree (integerLift p) / 2))
      (fun k => rejectsCandidates p (k+1))

theorem rejectsCandidates_primrec : Primrec₂ rejectsCandidates :=
  every_primrec (candidates_primrec.comp (bound_primrec.comp Primrec.fst) Primrec.snd)
    (Primrec.not.comp (divides_primrec.comp Primrec.snd
      (integerLift_primrec.comp (Primrec.fst.comp Primrec.fst)))).to₂

theorem irreducibleIntegerTest_primrec : Primrec irreducibleIntegerTest :=
  Primrec.and.comp
    (Primrec.and.comp (monicTest_primrec.comp integerLift_primrec)
      ((Primrec.eq.comp (degree_primrec.comp integerLift_primrec)
        (Primrec.const 0)).not.decide))
    (every_primrec
      (Primrec.list_range.comp
        (Primrec.nat_div.comp (degree_primrec.comp integerLift_primrec) (Primrec.const 2)))
      (rejectsCandidates_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd)).to₂)

theorem candidate_value {B d : ℕ} {q : PolynomialCode} (hq : q ∈ candidates B d) :
    value q = (integerValue q).map (algebraMap ℤ ℚ) := by
  rw [← (candidates_spec hq).2.2, integerLift_value, integerValue_integerLift]

theorem rejectsCandidates_iff (p : PolynomialCode) (hP : (integerValue p).Monic)
    (d : ℕ) (hd : d ≤ (integerValue p).natDegree) :
    rejectsCandidates p d = true ↔
      ∀ Q : ℤ[X], Q.Monic → Q.natDegree = d → ¬ Q ∣ integerValue p := by
  rw [rejectsCandidates, every_iff]
  constructor
  · intro hall Q hQ hdeg hdiv
    have hB (i : ℕ) : (Q.coeff i).natAbs ≤ bound p := by
      refine (Prescription.Effective.monic_factor_bound hP hQ hdiv i).trans ?_
      rw [hdeg]
      exact factorBound_le_bound p hd hP.ne_zero
    obtain ⟨q, hq, he⟩ := exists_candidate (bound p) d hQ hdeg hB
    have hv : value q = Q.map (algebraMap ℤ ℚ) := by rw [candidate_value hq, he]
    have hb : divides q (integerLift p) = true := by
      rw [divides_iff q (integerLift p) (by rw [hv]; exact hQ.map _), hv, integerLift_value]
      exact Polynomial.map_dvd _ hdiv
    have hf := hall q hq
    simp [hb] at hf
  · intro hall q hq
    obtain ⟨hQ, hdeg, _⟩ := candidates_spec hq
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro ht
    have hm : (value q).Monic := by rw [candidate_value hq]; exact hQ.map _
    have hh := (divides_iff q (integerLift p) hm).mp ht
    rw [candidate_value hq, integerLift_value] at hh
    exact hall (integerValue q) hQ hdeg
      (hQ.isPrimitive.dvd_of_fraction_map_dvd_fraction_map hh)

/-- The complete correctness statement for the numbered-program checker. -/
theorem irreducibleIntegerTest_iff (p : PolynomialCode) :
    irreducibleIntegerTest p = true ↔
      (integerValue p).Monic ∧
        Irreducible ((integerValue p).map (algebraMap ℤ ℚ)) := by
  unfold irreducibleIntegerTest
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc,
    monicTest_iff, integerLift_value,
    ← (FaithfulSMul.algebraMap_injective ℤ ℚ).monic_map_iff]
  refine and_congr_right fun hP => ?_
  rw [decide_eq_true_eq, degree_eq, integerLift_value, hP.natDegree_map, every_iff]
  by_cases hp1 : integerValue p = 1
  · simp [hp1]
  rw [← hP.isPrimitive.irreducible_iff_irreducible_map_fraction_map,
    hP.irreducible_iff_lt_natDegree_lt hp1,
    and_iff_right (hP.natDegree_eq_zero.not.mpr hp1)]
  constructor
  · intro hall Q hQ hm
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
    have hdeg : Q.natDegree - 1 + 1 = Q.natDegree := Nat.sub_add_cancel hl
    have hk : Q.natDegree - 1 < (integerValue p).natDegree / 2 := by omega
    exact (rejectsCandidates_iff p hP _ (by omega)).mp
      (hall (Q.natDegree-1) (List.mem_range.mpr hk)) Q hQ hdeg.symm
  · intro hall k hk
    have hk' := List.mem_range.mp hk
    refine (rejectsCandidates_iff p hP (k+1) (by omega)).mpr fun Q hQ he => ?_
    exact hall Q hQ (Finset.mem_Ioc.mpr (by omega))

end TaylorGalois.Frequency.Programs.PolynomialCode
