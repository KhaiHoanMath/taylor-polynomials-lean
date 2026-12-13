import TaylorGalois.ComputablePolynomialArithmetic
import TaylorGalois.PrescribeIntegerBound
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Primitive-recursive integer polynomial boxes

Integer coefficients use numerator pairs of rational codes. Denominators are
ignored by `integerValue` and reset to one by `integerLift`. A finite box
contains every monic divisor; its list enumeration is primitive recursive.
-/

namespace TaylorGalois.Frequency.Programs.PolynomialCode
open Polynomial

def integerLift (p : PolynomialCode) : PolynomialCode := p.map (fun a => (a.1, 0))

noncomputable def integerValue : PolynomialCode → ℤ[X]
  | [] => 0
  | a::p => C ((a.1.1 : ℤ) - a.1.2) + X * integerValue p

def height (p : PolynomialCode) : ℕ := p.foldr (fun a h => a.1.1 + a.1.2 + h) 0
def bound (p : PolynomialCode) : ℕ := (height p + 2) ^ p.length
def intervalCode (B z : ℕ) : RationalCode := ((z, B), 0)

def candidates (B d : ℕ) : List PolynomialCode :=
  Nat.rec [[RationalCode.one]] (fun _ rest =>
    (List.range (2*B+1)).flatMap (fun z =>
      rest.map (fun p => intervalCode B z :: p))) d

theorem integerLift_primrec : Primrec integerLift :=
  Primrec.list_map Primrec.id
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.const 0)).to₂

theorem height_primrec : Primrec height :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂

theorem bound_primrec : Primrec bound :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
    (Primrec.nat_add.comp height_primrec (Primrec.const 2))
    Primrec.list_length

theorem intervalCode_primrec : Primrec₂ intervalCode :=
  (Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)

theorem candidates_primrec : Primrec₂ candidates := by
  exact Primrec.nat_rec (Primrec.const [[RationalCode.one]])
    (Primrec.list_flatMap
      (Primrec.list_range.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)))
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp
          (intervalCode_primrec.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂).to₂

@[simp] theorem integerValue_nil : integerValue [] = 0 := rfl
@[simp] theorem integerValue_cons (a : RationalCode) (p : PolynomialCode) :
    integerValue (a::p) = C ((a.1.1 : ℤ) - a.1.2) + X * integerValue p := rfl

@[simp] theorem integerLift_value (p : PolynomialCode) :
    value (integerLift p) = (integerValue p).map (algebraMap ℤ ℚ) := by
  induction p with
  | nil => simp [integerLift]
  | cons a p ih =>
    simp only [integerLift, List.map_cons, value_cons]
    change C (rationalValue (a.1, 0)) + X * value (integerLift p) = _
    rw [ih, integerValue_cons, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    simp [rationalValue]

@[simp] theorem integerValue_integerLift (p : PolynomialCode) :
    integerValue (integerLift p) = integerValue p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [integerLift, List.map_cons, integerValue_cons]
    change _ + X * integerValue (integerLift p) = _
    rw [ih]

theorem integerValue_coeff (p : PolynomialCode) (i : ℕ) :
    (integerValue p).coeff i = (coeff p i).1.1 - (coeff p i).1.2 := by
  induction p generalizing i with
  | nil => simp [integerValue, coeff, RationalCode.zero]
  | cons a p ih =>
    cases i with
    | zero => simp [integerValue, coeff]
    | succ i => simp [integerValue, coeff, Polynomial.coeff_X_mul, ih]

theorem coeff_natAbs_le_height (p : PolynomialCode) (i : ℕ) :
    ((integerValue p).coeff i).natAbs ≤ height p := by
  induction p generalizing i with
  | nil => simp [integerValue, height]
  | cons a p ih =>
    cases i with
    | zero =>
      simp only [integerValue_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
      have h := Int.natAbs_sub_le (a.1.1 : ℤ) (a.1.2 : ℤ)
      simp only [Int.natAbs_natCast] at h
      exact h.trans (Nat.le_add_right _ _)
    | succ i =>
      simp only [integerValue_cons, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
      exact (ih i).trans (Nat.le_add_left _ _)

theorem integerValue_natDegree_lt_length (p : PolynomialCode) (hp : integerValue p ≠ 0) :
    (integerValue p).natDegree < p.length := by
  by_contra! h
  have hz := coeff_eq_zero_of_length_le p h
  have hn := Polynomial.leadingCoeff_ne_zero.mpr hp
  change (integerValue p).coeff (integerValue p).natDegree ≠ 0 at hn
  rw [integerValue_coeff, hz] at hn
  exact hn (by simp [RationalCode.zero])

theorem factorBound_le_bound (p : PolynomialCode) {d : ℕ}
    (hd : d ≤ (integerValue p).natDegree) (hp : integerValue p ≠ 0) :
    Prescription.Effective.factorBound (integerValue p) d ≤ bound p := by
  have hh : Prescription.Effective.lowerHeight (integerValue p) ≤ height p := by
    apply Finset.sup_le
    intro i _
    exact coeff_natAbs_le_height p i
  unfold Prescription.Effective.factorBound bound
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right hh 2) d).trans
    (Nat.pow_le_pow_right (by omega) (hd.trans (integerValue_natDegree_lt_length p hp).le))

theorem candidates_spec {B d : ℕ} {p : PolynomialCode} (hp : p ∈ candidates B d) :
    (integerValue p).Monic ∧ (integerValue p).natDegree = d ∧ integerLift p = p := by
  induction d generalizing p with
  | zero =>
    simp only [candidates, Nat.rec_zero, List.mem_singleton] at hp
    subst p
    norm_num [integerValue, integerLift, RationalCode.one]
  | succ d ih =>
    change p ∈ (List.range (2*B+1)).flatMap (fun z =>
      (candidates B d).map (fun q => intervalCode B z :: q)) at hp
    simp only [List.mem_flatMap, List.mem_map] at hp
    obtain ⟨z, hz, q, hq, rfl⟩ := hp
    obtain ⟨hm, hd, he⟩ := ih hq
    have hdeg : (integerValue (intervalCode B z :: q)).natDegree = d+1 := by
      simp only [integerValue_cons, natDegree_C_add, natDegree_X_mul hm.ne_zero, hd]
    refine ⟨?_, hdeg, ?_⟩
    · change (integerValue (intervalCode B z :: q)).coeff
        (integerValue (intervalCode B z :: q)).natDegree = 1
      rw [hdeg, integerValue_cons, coeff_add, coeff_C_succ, coeff_X_mul, zero_add, ← hd]
      exact hm
    · change intervalCode B z :: integerLift q = intervalCode B z :: q
      rw [he]

/-- Every monic integer polynomial in the coefficient box occurs in the list. -/
theorem exists_candidate (B d : ℕ) {Q : ℤ[X]} (hQ : Q.Monic) (hd : Q.natDegree = d)
    (hB : ∀ i, (Q.coeff i).natAbs ≤ B) :
    ∃ p ∈ candidates B d, integerValue p = Q := by
  induction d generalizing Q with
  | zero =>
    have hq : Q = 1 := hQ.natDegree_eq_zero.mp hd
    refine ⟨[RationalCode.one], by simp [candidates], ?_⟩
    simp [integerValue, RationalCode.one, hq]
  | succ d ih =>
    have hdivdeg : Q.divX.natDegree = d := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hd, Nat.add_sub_cancel]
    have hdiv : Q.divX.Monic := by
      change Q.divX.coeff Q.divX.natDegree = 1
      rw [hdivdeg, coeff_divX, ← hd]
      exact hQ
    obtain ⟨p, hp, he⟩ := ih hdiv hdivdeg (fun i => by rw [coeff_divX]; exact hB (i+1))
    let z := (Q.coeff 0 + (B : ℤ)).toNat
    have hz : z < 2*B+1 := by
      have h := hB 0
      dsimp [z]
      omega
    have hzv : (z : ℤ) - B = Q.coeff 0 := by
      have h := hB 0
      dsimp [z]
      omega
    refine ⟨intervalCode B z :: p, ?_, ?_⟩
    · simp only [candidates, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨z, hz, p, hp, rfl⟩
    · rw [integerValue_cons, he]
      change C ((z : ℤ) - B) + X * Q.divX = Q
      rw [hzv, add_comm, X_mul_divX_add]

end TaylorGalois.Frequency.Programs.PolynomialCode
