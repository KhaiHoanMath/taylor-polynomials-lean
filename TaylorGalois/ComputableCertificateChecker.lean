import TaylorGalois.ComputableAutomation
import TaylorGalois.ComputablePolynomialIrreducibility
import TaylorGalois.PrescribeSelection

/-! # Primitive-recursive complete algebraic certificate checker

This module contains the code interpretations, finite tests, and their
soundness and completeness proofs used by the coefficient compiler.
-/



/-!
# Every rational and polynomial has a natural-number code

These encoders are used to prove completeness of finite certificate
search. Computations themselves use the primitive-recursive operations
on codes, so no computability assertion about quotient representations
is needed.
-/

namespace TaylorGalois.Frequency.Programs

namespace RationalCode

def encodeInteger (z : ℤ) : RationalCode := ((z.toNat, (-z).toNat), 0)

theorem integer_difference (z : ℤ) : (z.toNat : ℤ) - (-z).toNat = z := by
  cases z <;> simp [Int.negSucc_eq]

@[simp] theorem value_encodeInteger (z : ℤ) : rationalValue (encodeInteger z) = z := by
  simp only [rationalValue, encodeInteger, Nat.cast_zero, zero_add, div_one]
  exact_mod_cast integer_difference z

def encodeRational (q : ℚ) : RationalCode := ((q.num.toNat, (-q.num).toNat), q.den-1)

@[simp] theorem value_encodeRational (q : ℚ) : rationalValue (encodeRational q) = q := by
  have hd : q.den-1+1 = q.den := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr q.den_nz)
  have hn : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by
    exact_mod_cast integer_difference q.num
  simp only [rationalValue, encodeRational]
  have hdq : ((q.den-1 : ℕ):ℚ)+1 = (q.den:ℚ) := by exact_mod_cast hd
  rw [hn, hdq]
  exact q.num_div_den

theorem value_surjective : Function.Surjective rationalValue :=
  fun q => ⟨encodeRational q, value_encodeRational q⟩

end RationalCode

namespace PolynomialCode
open Polynomial

noncomputable def encodePolynomial (p : ℚ[X]) : PolynomialCode :=
  tabulate (p.natDegree+1) (fun n => RationalCode.encodeRational (p.coeff n))

@[simp] theorem value_encodePolynomial (p : ℚ[X]) : value (encodePolynomial p) = p := by
  ext i
  rw [coeff_value, encodePolynomial, coeff_tabulate]
  split
  · exact RationalCode.value_encodeRational _
  · rename_i hi
    rw [RationalCode.value_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem value_surjective : Function.Surjective value :=
  fun p => ⟨encodePolynomial p, value_encodePolynomial p⟩

noncomputable def encodeIntegerPolynomial (p : ℤ[X]) : PolynomialCode :=
  tabulate (p.natDegree+1) (fun n => RationalCode.encodeInteger (p.coeff n))

@[simp] theorem integerValue_encodeIntegerPolynomial (p : ℤ[X]) :
    integerValue (encodeIntegerPolynomial p) = p := by
  ext i
  rw [integerValue_coeff, encodeIntegerPolynomial, coeff_tabulate]
  split
  · exact RationalCode.integer_difference _
  · rename_i hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl

theorem integerValue_surjective : Function.Surjective integerValue :=
  fun p => ⟨encodeIntegerPolynomial p, integerValue_encodeIntegerPolynomial p⟩

end PolynomialCode

end TaylorGalois.Frequency.Programs



/-!
# Primitive-recursive rows for algebraic certificates

Every finite rational coefficient list and every polynomial appearing in
the stage and transposition certificates is represented by natural-number
codes. The interpretations below agree with the existing finite tests.
-/

namespace TaylorGalois.Frequency.Programs.CertificateCode

open PolynomialCode Polynomial

def read (a : PolynomialCode) (i : ℕ) : ℚ := rationalValue (coeff a i)

def product (n : ℕ) (f : ℕ → PolynomialCode) : PolynomialCode :=
  Nat.rec (constant RationalCode.one) (fun i p => mul p (f i)) n

@[fun_prop] theorem product_primrec {α : Type*} [Primcodable α]
    {n : α → ℕ} {f : α → ℕ → PolynomialCode}
    (hn : Primrec n) (hf : Primrec (fun p : α × ℕ => f p.1 p.2)) :
    Primrec (fun a => product (n a) (f a)) :=
  Primrec.nat_rec' hn (Primrec.const _)
    (mul_primrec.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to₂

@[simp] theorem value_product (n : ℕ) (f : ℕ → PolynomialCode) :
    value (product n f) = ∏ i ∈ Finset.range n, value (f i) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    change value (mul (product n f) (f n)) = _
    rw [value_mul, ih, Finset.prod_range_succ]

def segment (a : PolynomialCode) (r d : ℕ) : PolynomialCode :=
  tabulate (d+1) (fun i => coeff a (r+i))

def reverse (a : PolynomialCode) (r n : ℕ) : PolynomialCode :=
  Nat.rec [] (fun i p => shift (add p (constant (coeff a (r+i))))) n

def oldMorse (a : PolynomialCode) (d i : ℕ) : PolynomialCode :=
  add (reverse a i (d-i)) (constant (coeff a d))

def nextMorse (a : PolynomialCode) (d i : ℕ) : PolynomialCode :=
  reverse a i (d+1-i)

def old (a : PolynomialCode) (n : ℕ) : PolynomialCode :=
  shift (product (n+1) (fun s => product s (fun r => segment a r (s-r))))

def row (a : PolynomialCode) (n j : ℕ) : PolynomialCode :=
  bif decide (j=0) then old a n else segment a (j-1) (n+1-(j-1))

def same (M p q : PolynomialCode) : Bool := divides M (sub p q)

def entry (e : List (List PolynomialCode)) (i j : ℕ) : PolynomialCode :=
  (e.getD i []).getD j []

def moveEntry (w : List (List (List PolynomialCode))) (i j k : ℕ) : PolynomialCode :=
  ((w.getD i []).getD j []).getD k []

@[fun_prop] theorem segment_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {r d : α → ℕ}
    (ha : Primrec a) (hr : Primrec r) (hd : Primrec d) :
    Primrec (fun x => segment (a x) (r x) (d x)) := by
  apply tabulate_primrec (by fun_prop)
  change Primrec (fun p : α × ℕ => coeff (a p.1) (r p.1+p.2))
  fun_prop

@[fun_prop] theorem reverse_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {r n : α → ℕ}
    (ha : Primrec a) (hr : Primrec r) (hn : Primrec n) :
    Primrec (fun x => reverse (a x) (r x) (n x)) := by
  unfold reverse
  apply Primrec.nat_rec' (h := fun x p =>
    shift (add p.2 (constant (coeff (a x) (r x+p.1))))) hn (Primrec.const [])
  change Primrec (fun p : α × (ℕ × PolynomialCode) =>
    shift (add p.2.2 (constant (coeff (a p.1) (r p.1+p.2.1)))))
  fun_prop

@[fun_prop] theorem oldMorse_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {d i : α → ℕ}
    (ha : Primrec a) (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun x => oldMorse (a x) (d x) (i x)) := by unfold oldMorse; fun_prop

@[fun_prop] theorem nextMorse_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {d i : α → ℕ}
    (ha : Primrec a) (hd : Primrec d) (hi : Primrec i) :
    Primrec (fun x => nextMorse (a x) (d x) (i x)) := by unfold nextMorse; fun_prop

@[fun_prop] theorem old_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {n : α → ℕ} (ha : Primrec a) (hn : Primrec n) :
    Primrec (fun x => old (a x) (n x)) := by unfold old; fun_prop

@[fun_prop] theorem row_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {n j : α → ℕ}
    (ha : Primrec a) (hn : Primrec n) (hj : Primrec j) :
    Primrec (fun x => row (a x) (n x) (j x)) := by unfold row; fun_prop

@[fun_prop] theorem same_primrec {α : Type*} [Primcodable α]
    {M p q : α → PolynomialCode} (hM : Primrec M) (hp : Primrec p) (hq : Primrec q) :
    Primrec (fun x => same (M x) (p x) (q x)) := by unfold same; fun_prop

@[fun_prop] theorem entry_primrec {α : Type*} [Primcodable α]
    {e : α → List (List PolynomialCode)} {i j : α → ℕ}
    (he : Primrec e) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun x => entry (e x) (i x) (j x)) := by unfold entry; fun_prop

@[fun_prop] theorem moveEntry_primrec {α : Type*} [Primcodable α]
    {e : α → List (List (List PolynomialCode))} {i j k : α → ℕ}
    (he : Primrec e) (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun x => moveEntry (e x) (i x) (j x) (k x)) := by unfold moveEntry; fun_prop

@[simp] theorem value_segment (a : PolynomialCode) (r d : ℕ) :
    value (segment a r d) = Prescription.Effective.segmentCode (read a) r d := by
  ext i
  simp only [Prescription.Effective.segmentCode_eq, Prescription.coeff_segment, coeff_value, segment, coeff_tabulate,
    Nat.lt_add_one_iff]
  split <;> simp_all [read]

@[simp] theorem value_reverse (a : PolynomialCode) (r n : ℕ) :
    value (reverse a r n) = Prescription.Effective.revP (read a) r n := by
  induction n with
  | zero => simp [reverse, Prescription.Effective.revP]
  | succ n ih =>
    change value (shift (add (reverse a r n) (constant (coeff a (r+n))))) = _
    simp [ih, Prescription.Effective.revP, read, mul_comm]

@[simp] theorem value_oldMorse (a : PolynomialCode) (d : ℕ) (i : Fin d) :
    value (oldMorse a d i.val) = Prescription.Effective.oldPoly (read a) d i := by
  simp [oldMorse, Prescription.Effective.oldPoly, read]

@[simp] theorem value_nextMorse (a : PolynomialCode) (d : ℕ) (i : Fin d) :
    value (nextMorse a d i.val) = Prescription.Effective.nextPoly (read a) d i := by
  simp [nextMorse, Prescription.Effective.nextPoly]

@[simp] theorem value_old (a : PolynomialCode) (n : ℕ) :
    value (old a n) = Prescription.Effective.oldCode (read a) n := by
  simp [old, Prescription.Effective.oldCode, mul_comm]

def rowIndex {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val+1

@[simp] theorem value_row (a : PolynomialCode) (n : ℕ) (i : Option (Fin n)) :
    value (row a n (rowIndex i)) = Prescription.Effective.rowCode (read a) n i := by
  cases i <;> simp [rowIndex, row, Prescription.Effective.rowCode]

theorem same_iff (M p q : PolynomialCode) (hM : (value M).Monic) :
    same M p q = true ↔ Prescription.Effective.same (value M) (value p) (value q) := by
  rw [same, divides_iff _ _ hM, value_sub, Prescription.Effective.same, Prescription.Effective.divides_iff hM, Prescription.Effective.minus_eq]

end TaylorGalois.Frequency.Programs.CertificateCode



/-!
# Primitive-recursive Morse certificate tests

The finite bounded loops here check exactly the polynomial congruences
and distinctness assertions of `morseTest`. In particular no semantic
algebraic-number predicate is hidden in a computability hypothesis.
-/

namespace TaylorGalois.Frequency.Programs.CertificateCode
open PolynomialCode

abbrev Table := List (List PolynomialCode)

def implies (a b : Bool) : Bool := !a || b

@[simp] theorem bool_not_iff (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> simp

@[simp] theorem implies_iff (a b : Bool) : implies a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [implies]

@[fun_prop] theorem implies_primrec {α : Type*} [Primcodable α]
    {a b : α → Bool} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => implies (a x) (b x)) := by unfold implies; fun_prop

def rootTest (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (x : Table) : Bool :=
  allBelow d (fun i => allBelow (d-i) (fun j =>
    same M (compose (oldMorse a d i) (entry x i j)) (constant RationalCode.zero)))

def distinctTest (d : ℕ) (M : PolynomialCode) (x : Table) : Bool :=
  allBelow d (fun i => allBelow (d-i) (fun j =>
  allBelow d (fun i' => allBelow (d-i') (fun j' =>
    implies (same M (entry x i j) (entry x i' j'))
      (decide (i=i') && decide (j=j'))))))

def criticalTest (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (y : Table) : Bool :=
  allBelow d (fun i => allBelow (d-i) (fun j =>
    same M (compose (derivative (nextMorse a d i)) (entry y i j))
      (constant RationalCode.zero)))

def criticalDistinctTest (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (y : Table) : Bool :=
  allBelow d (fun i => allBelow (d-i) (fun j =>
  allBelow d (fun i' => allBelow (d-i') (fun j' =>
    implies (same M (compose (nextMorse a d i) (entry y i j))
      (compose (nextMorse a d i') (entry y i' j')))
      (decide (i=i') && decide (j=j'))))))

def morseTest (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (x y : Table) : Bool :=
  (rootTest a d M x && distinctTest d M x) &&
    (criticalTest a d M y && criticalDistinctTest a d M y)

@[fun_prop] theorem rootTest_primrec {α : Type*} [Primcodable α]
    {a M : α → PolynomialCode} {d : α → ℕ} {x : α → Table}
    (ha : Primrec a) (hd : Primrec d) (hM : Primrec M) (hx : Primrec x) :
    Primrec (fun z => rootTest (a z) (d z) (M z) (x z)) := by unfold rootTest; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem distinctTest_primrec {α : Type*} [Primcodable α]
    {M : α → PolynomialCode} {d : α → ℕ} {x : α → Table}
    (hd : Primrec d) (hM : Primrec M) (hx : Primrec x) :
    Primrec (fun z => distinctTest (d z) (M z) (x z)) := by unfold distinctTest; fun_prop

@[fun_prop] theorem criticalTest_primrec {α : Type*} [Primcodable α]
    {a M : α → PolynomialCode} {d : α → ℕ} {y : α → Table}
    (ha : Primrec a) (hd : Primrec d) (hM : Primrec M) (hy : Primrec y) :
    Primrec (fun z => criticalTest (a z) (d z) (M z) (y z)) := by unfold criticalTest; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem criticalDistinctTest_primrec {α : Type*} [Primcodable α]
    {a M : α → PolynomialCode} {d : α → ℕ} {y : α → Table}
    (ha : Primrec a) (hd : Primrec d) (hM : Primrec M) (hy : Primrec y) :
    Primrec (fun z => criticalDistinctTest (a z) (d z) (M z) (y z)) := by
  unfold criticalDistinctTest; fun_prop

@[fun_prop] theorem morseTest_primrec {α : Type*} [Primcodable α]
    {a M : α → PolynomialCode} {d : α → ℕ} {x y : α → Table}
    (ha : Primrec a) (hd : Primrec d) (hM : Primrec M) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun z => morseTest (a z) (d z) (M z) (x z) (y z)) := by
  unfold morseTest; fun_prop

noncomputable def coords (d : ℕ) (x : Table) : Prescription.Effective.Coords d :=
  fun i j => value (entry x i.val j.val)

theorem rootTest_iff (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (x : Table)
    (hM : (value M).Monic) :
    rootTest a d M x = true ↔ ∀ i j,
      Prescription.Effective.same (value M)
        (Prescription.Effective.compose (Prescription.Effective.oldPoly (read a) d i)
          (coords d x i j)) (Prescription.Effective.rat 0) := by
  simp only [rootTest, allBelow_iff]
  constructor
  · intro h i j
    have hh := (same_iff _ _ _ hM).mp (h i.val i.isLt j.val j.isLt)
    simpa only [value_compose, value_oldMorse, value_constant, RationalCode.value_zero,
      Prescription.Effective.compose_eq, Prescription.Effective.rat_eq, coords] using hh
  · intro h i hi j hj
    apply (same_iff _ _ _ hM).mpr
    simpa only [value_compose, value_oldMorse a d ⟨i,hi⟩, value_constant, RationalCode.value_zero,
      Prescription.Effective.compose_eq, Prescription.Effective.rat_eq, coords] using
      h ⟨i,hi⟩ ⟨j,hj⟩

theorem distinctTest_iff (d : ℕ) (M : PolynomialCode) (x : Table)
    (hM : (value M).Monic) :
    distinctTest d M x = true ↔ ∀ i j i' j',
      Prescription.Effective.same (value M) (coords d x i j) (coords d x i' j') →
        i=i' ∧ j.val=j'.val := by
  simp only [distinctTest, allBelow_iff, implies_iff, Bool.and_eq_true, decide_eq_true_eq,
    same_iff _ _ _ hM]
  constructor
  · intro h i j i' j' he
    obtain ⟨hi,hj⟩ := h i.val i.isLt j.val j.isLt i'.val i'.isLt j'.val j'.isLt he
    exact ⟨Fin.ext hi,hj⟩
  · intro h i hi j hj i' hi' j' hj' he
    obtain ⟨hij,hjj⟩ := h ⟨i,hi⟩ ⟨j,hj⟩ ⟨i',hi'⟩ ⟨j',hj'⟩ he
    exact ⟨congrArg Fin.val hij,hjj⟩

theorem criticalTest_iff (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (y : Table)
    (hM : (value M).Monic) :
    criticalTest a d M y = true ↔ ∀ i j,
      Prescription.Effective.same (value M)
        (Prescription.Effective.compose
          (Prescription.Effective.deriveP (Prescription.Effective.nextPoly (read a) d i))
          (coords d y i j)) (Prescription.Effective.rat 0) := by
  simp only [criticalTest, allBelow_iff]
  constructor
  · intro h i j
    have hh := (same_iff _ _ _ hM).mp (h i.val i.isLt j.val j.isLt)
    simpa only [value_compose, value_derivative, value_nextMorse, value_constant,
      RationalCode.value_zero, Prescription.Effective.compose_eq, Prescription.Effective.rat_eq,
      Prescription.Effective.deriveP_eq, coords] using hh
  · intro h i hi j hj
    apply (same_iff _ _ _ hM).mpr
    simpa only [value_compose, value_derivative, value_nextMorse a d ⟨i,hi⟩, value_constant,
      RationalCode.value_zero, Prescription.Effective.compose_eq, Prescription.Effective.rat_eq,
      Prescription.Effective.deriveP_eq, coords] using h ⟨i,hi⟩ ⟨j,hj⟩

theorem criticalDistinctTest_iff (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (y : Table)
    (hM : (value M).Monic) :
    criticalDistinctTest a d M y = true ↔ ∀ i j i' j',
      Prescription.Effective.same (value M)
        (Prescription.Effective.compose (Prescription.Effective.nextPoly (read a) d i)
          (coords d y i j))
        (Prescription.Effective.compose (Prescription.Effective.nextPoly (read a) d i')
          (coords d y i' j')) → i=i' ∧ j.val=j'.val := by
  simp only [criticalDistinctTest, allBelow_iff, implies_iff, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h i j i' j' he
    have he' : same M (compose (nextMorse a d i.val) (entry y i.val j.val))
        (compose (nextMorse a d i'.val) (entry y i'.val j'.val)) = true := by
      apply (same_iff _ _ _ hM).mpr
      simpa only [value_compose, value_nextMorse, Prescription.Effective.compose_eq, coords] using he
    obtain ⟨hi,hj⟩ := h i.val i.isLt j.val j.isLt i'.val i'.isLt j'.val j'.isLt he'
    exact ⟨Fin.ext hi,hj⟩
  · intro h i hi j hj i' hi' j' hj' he
    have he' := (same_iff _ _ _ hM).mp he
    have hh := h ⟨i,hi⟩ ⟨j,hj⟩ ⟨i',hi'⟩ ⟨j',hj'⟩
    simp only [Prescription.Effective.compose_eq, coords] at hh
    have he'' : _ := he'
    simp only [value_compose, value_nextMorse a d ⟨i,hi⟩,
      value_nextMorse a d ⟨i',hi'⟩] at he''
    obtain ⟨hij,hjj⟩ := hh he''
    exact ⟨congrArg Fin.val hij,hjj⟩

theorem morseTest_iff (a : PolynomialCode) (d : ℕ) (M : PolynomialCode) (x y : Table)
    (hM : (value M).Monic) :
    morseTest a d M x y = true ↔
      Prescription.Effective.morseTest (read a) d (value M) (coords d x) (coords d y) := by
  simp only [morseTest, Bool.and_eq_true, rootTest_iff _ _ _ _ hM,
    distinctTest_iff _ _ _ hM, criticalTest_iff _ _ _ _ hM,
    criticalDistinctTest_iff _ _ _ _ hM, Prescription.Effective.morseTest]

end TaylorGalois.Frequency.Programs.CertificateCode



/-! # Primitive-recursive tests for lists of roots and allowed transpositions -/

namespace TaylorGalois.Frequency.Programs.CertificateCode
open PolynomialCode Polynomial

def listingTest (M P : PolynomialCode) (e : List PolynomialCode) : Bool :=
  allBelow (degree P+1) (fun i =>
    same M (constant (eval P (RationalCode.ofNat i)))
      (mul (constant (leadingCoeff P))
        (product (degree P) (fun j => sub (constant (RationalCode.ofNat i)) (e.getD j [])))))

def rowsTest (a : PolynomialCode) (n : ℕ) (M : PolynomialCode) (e : Table) : Bool :=
  allBelow (n+1) (fun j => listingTest M (row a n j) (e.getD j []))

def allowed (u i : ℕ) (M z : PolynomialCode) : Bool :=
  implies (decide (i=1)) (!(same M z (constant (RationalCode.neg (RationalCode.ofNat u)))))

def swap (M x y z : PolynomialCode) : PolynomialCode :=
  bif same M z x then y else bif same M z y then x else z

@[fun_prop] theorem listingTest_primrec {α : Type*} [Primcodable α]
    {M P : α → PolynomialCode} {e : α → List PolynomialCode}
    (hM : Primrec M) (hP : Primrec P) (he : Primrec e) :
    Primrec (fun z => listingTest (M z) (P z) (e z)) := by unfold listingTest; fun_prop

@[fun_prop] theorem rowsTest_primrec {α : Type*} [Primcodable α]
    {a M : α → PolynomialCode} {n : α → ℕ} {e : α → Table}
    (ha : Primrec a) (hn : Primrec n) (hM : Primrec M) (he : Primrec e) :
    Primrec (fun z => rowsTest (a z) (n z) (M z) (e z)) := by unfold rowsTest; fun_prop

@[fun_prop] theorem allowed_primrec {α : Type*} [Primcodable α]
    {u i : α → ℕ} {M z : α → PolynomialCode}
    (hu : Primrec u) (hi : Primrec i) (hM : Primrec M) (hz : Primrec z) :
    Primrec (fun a => allowed (u a) (i a) (M a) (z a)) := by unfold allowed; fun_prop

@[fun_prop] theorem swap_primrec {α : Type*} [Primcodable α]
    {M x y z : α → PolynomialCode}
    (hM : Primrec M) (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
    Primrec (fun a => swap (M a) (x a) (y a) (z a)) := by unfold swap; fun_prop

noncomputable def listCoords (P : PolynomialCode) (e : List PolynomialCode) :
    Fin (value P).natDegree → ℚ[X] := fun j => value (e.getD j.val [])

theorem listingTest_iff (M P : PolynomialCode) (e : List PolynomialCode)
    (hM : (value M).Monic) :
    listingTest M P e = true ↔
      Prescription.Effective.listingTest (value M) (value P) (listCoords P e) := by
  have hh (i : ℕ) :
      same M (constant (eval P (RationalCode.ofNat i)))
        (mul (constant (leadingCoeff P))
          (product (degree P) (fun j => sub (constant (RationalCode.ofNat i)) (e.getD j [])))) = true ↔
      Prescription.Effective.same (value M)
        (Prescription.Effective.rat ((value P).eval (i:ℚ)))
        (Prescription.Effective.times (Prescription.Effective.rat (value P).leadingCoeff)
          (Prescription.Effective.finProduct (fun j =>
            Prescription.Effective.minus (Prescription.Effective.rat (i:ℚ)) (listCoords P e j)))) := by
    rw [same_iff _ _ _ hM]
    simp only [value_constant, value_eval, RationalCode.value_ofNat, value_mul,
      leadingCoeff_value, value_product, degree_eq, value_sub,
      Prescription.Effective.rat_eq, Prescription.Effective.times_eq,
      Prescription.Effective.minus_eq, Prescription.Effective.finProduct_eq, listCoords]
    rw [Fin.prod_univ_eq_prod_range
      (fun j : ℕ => C (i:ℚ) - value (e.getD j [])) (value P).natDegree]
  unfold listingTest Prescription.Effective.listingTest
  constructor
  · intro h i
    exact (hh i.val).mp ((allBelow_iff _ _).mp h i.val (by simpa only [degree_eq] using i.isLt))
  · intro h
    apply (allBelow_iff _ _).mpr
    intro i hi
    exact (hh i).mpr (h ⟨i,by simpa only [degree_eq] using hi⟩)

theorem rowIndex_lt {n : ℕ} (i : Option (Fin n)) : rowIndex i < n+1 := by
  cases i <;> simp only [rowIndex]
  · omega
  · rename_i i; exact Nat.succ_lt_succ i.isLt

theorem exists_rowIndex {n j : ℕ} (hj : j < n+1) : ∃ i : Option (Fin n), rowIndex i = j := by
  cases j with
  | zero => exact ⟨none,rfl⟩
  | succ j => exact ⟨some ⟨j,by omega⟩,rfl⟩

theorem rowIndex_injective {n : ℕ} : Function.Injective (@rowIndex n) := by
  intro i j h
  cases i <;> cases j <;> simp_all [rowIndex, Fin.ext_iff]

noncomputable def values (a : PolynomialCode) (n : ℕ) (e : Table) :
    Prescription.Effective.Values (read a) n ℚ[X] :=
  fun i j => value (entry e (rowIndex i) j.val)

theorem listingTest_congr (M P Q : ℚ[X]) (f : ℕ → ℚ[X]) (h : P=Q) :
    Prescription.Effective.listingTest M P (fun j => f j.val) ↔
      Prescription.Effective.listingTest M Q (fun j => f j.val) := by
  subst Q
  rfl

theorem rowsTest_iff (a : PolynomialCode) (n : ℕ) (M : PolynomialCode) (e : Table)
    (hM : (value M).Monic) :
    rowsTest a n M e = true ↔ ∀ i,
      Prescription.Effective.listingTest (value M)
        (Prescription.Effective.rowCode (read a) n i) (values a n e i) := by
  simp only [rowsTest, allBelow_iff]
  constructor
  · intro h i
    have hh := (listingTest_iff _ _ _ hM).mp (h (rowIndex i) (rowIndex_lt i))
    exact (listingTest_congr (value M) _ _
      (fun l => value (entry e (rowIndex i) l)) (value_row a n i)).mp hh
  · intro h j hj
    obtain ⟨i,rfl⟩ := exists_rowIndex hj
    apply (listingTest_iff _ _ _ hM).mpr
    exact (listingTest_congr (value M) _ _
      (fun l => value (entry e (rowIndex i) l)) (value_row a n i)).mpr (h i)

theorem allowed_iff (u : ℕ) {n : ℕ} (i : Option (Fin n)) (M z : PolynomialCode)
    (hM : (value M).Monic) :
    allowed u (rowIndex i) M z = true ↔
      Prescription.Effective.allowedCode u i (value M) (value z) := by
  simp only [allowed, implies_iff, decide_eq_true_eq, bool_not_iff,
    same_iff _ _ _ hM, value_constant, RationalCode.value_neg, RationalCode.value_ofNat]
  cases i with
  | none => simp [rowIndex, Prescription.Effective.allowedCode]
  | some i => simp [rowIndex, Prescription.Effective.allowedCode, Prescription.Effective.rat_eq]

theorem value_swap (M x y z : PolynomialCode) (hM : (value M).Monic) :
    value (swap M x y z) =
      Prescription.Effective.swapCode (value M) (value x) (value y) (value z) := by
  by_cases hx : same M z x = true
  · have hx' := (same_iff _ _ _ hM).mp hx
    simp [Bool.cond_eq_ite, swap, hx, Prescription.Effective.swapCode, hx']
  · have hx' : ¬ Prescription.Effective.same (value M) (value z) (value x) :=
      (same_iff _ _ _ hM).not.mp hx
    by_cases hy : same M z y = true
    · have hy' := (same_iff _ _ _ hM).mp hy
      simp [Bool.cond_eq_ite, swap, hx, hy, Prescription.Effective.swapCode, hx', hy']
    · have hy' : ¬ Prescription.Effective.same (value M) (value z) (value y) :=
        (same_iff _ _ _ hM).not.mp hy
      simp [Bool.cond_eq_ite, swap, hx, hy, Prescription.Effective.swapCode, hx', hy']

end TaylorGalois.Frequency.Programs.CertificateCode



/-! # Primitive-recursive tests for simultaneous transposition certificates -/

namespace TaylorGalois.Frequency.Programs.CertificateCode
open PolynomialCode Polynomial

abbrev Cube := List (List (List PolynomialCode))

def action (M x y z : PolynomialCode) (i j : ℕ) : PolynomialCode :=
  bif decide (j=i+1) then swap M x y z else z

def moveTest (a : PolynomialCode) (n : ℕ) (e : Table) (u : ℕ)
    (M : PolynomialCode) (i : ℕ) (x y b : PolynomialCode) : Bool :=
  same M (compose M b) (constant RationalCode.zero) &&
    allBelow (n+1) (fun j => allBelow (degree (row a n j)) (fun l =>
      implies (allowed u j M (entry e j l))
        (same M (compose (entry e j l) b) (action M x y (entry e j l) i j))))

def allMoves (a : PolynomialCode) (n : ℕ) (e : Table) (u : ℕ)
    (M : PolynomialCode) (w : Cube) : Bool :=
  allBelow n (fun i =>
    allBelow (degree (row a n (i+1))) (fun j =>
    allBelow (degree (row a n (i+1))) (fun k =>
      implies (allowed u (i+1) M (entry e (i+1) j))
        (implies (allowed u (i+1) M (entry e (i+1) k))
          (moveTest a n e u M i (entry e (i+1) j) (entry e (i+1) k)
            (moveEntry w i j k))))))

@[fun_prop] theorem action_primrec {α : Type*} [Primcodable α]
    {M x y z : α → PolynomialCode} {i j : α → ℕ}
    (hM : Primrec M) (hx : Primrec x) (hy : Primrec y) (hz : Primrec z)
    (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => action (M a) (x a) (y a) (z a) (i a) (j a)) := by unfold action; fun_prop

@[fun_prop] theorem moveTest_primrec {α : Type*} [Primcodable α]
    {a M x y b : α → PolynomialCode} {n u i : α → ℕ} {e : α → Table}
    (ha : Primrec a) (hn : Primrec n) (he : Primrec e) (hu : Primrec u)
    (hM : Primrec M) (hi : Primrec i) (hx : Primrec x) (hy : Primrec y) (hb : Primrec b) :
    Primrec (fun z => moveTest (a z) (n z) (e z) (u z) (M z) (i z) (x z) (y z) (b z)) := by
  unfold moveTest; fun_prop

@[fun_prop] theorem allMoves_primrec {α : Type*} [Primcodable α]
    {a M : α → PolynomialCode} {n u : α → ℕ} {e : α → Table} {w : α → Cube}
    (ha : Primrec a) (hn : Primrec n) (he : Primrec e) (hu : Primrec u)
    (hM : Primrec M) (hw : Primrec w) :
    Primrec (fun z => allMoves (a z) (n z) (e z) (u z) (M z) (w z)) := by
  unfold allMoves; fun_prop

theorem value_action (M x y z : PolynomialCode) {n : ℕ} (i : Fin n) (j : Option (Fin n))
    (hM : (value M).Monic) :
    value (action M x y z i.val (rowIndex j)) =
      if j = some i then Prescription.Effective.swapCode (value M) (value x) (value y) (value z)
      else value z := by
  by_cases h : j=some i
  · subst j; simp [Bool.cond_eq_ite, action, rowIndex, value_swap _ _ _ _ hM]
  · have hh : rowIndex j ≠ i.val+1 := fun he => h (rowIndex_injective he)
    simp [Bool.cond_eq_ite, action, hh, h]

theorem moveTest_iff (a : PolynomialCode) (n : ℕ) (e : Table) (u : ℕ)
    (M : PolynomialCode) (i : Fin n) (x y b : PolynomialCode) (hM : (value M).Monic) :
    moveTest a n e u M i.val x y b = true ↔
      Prescription.Effective.moveTest (values a n e) u (value M) i (value x) (value y) (value b) := by
  simp only [moveTest, Bool.and_eq_true, allBelow_iff, implies_iff, Prescription.Effective.moveTest]
  have hfirst : same M (compose M b) (constant RationalCode.zero) = true ↔
      Prescription.Effective.same (value M)
        (Prescription.Effective.compose (value M) (value b)) (Prescription.Effective.rat 0) := by
    rw [same_iff _ _ _ hM]
    simp only [value_compose, value_constant, RationalCode.value_zero,
      Prescription.Effective.compose_eq, Prescription.Effective.rat_eq]
  rw [hfirst]
  apply and_congr_right
  intro _
  constructor
  · intro h j l hl
    have hb : l.val < degree (row a n (rowIndex j)) := by
      simpa only [degree_eq, value_row] using l.isLt
    have ht := h (rowIndex j) (rowIndex_lt j) l.val hb
      ((allowed_iff u j M _ hM).mpr hl)
    have hh := (same_iff _ _ _ hM).mp ht
    simpa only [value_compose, value_action _ _ _ _ i j hM,
      Prescription.Effective.compose_eq, values] using hh
  · intro h j hj l hl hallow
    obtain ⟨j',rfl⟩ := exists_rowIndex hj
    have hb : l < (Prescription.Effective.rowCode (read a) n j').natDegree := by
      simpa only [degree_eq, value_row] using hl
    have ht := h j' ⟨l,hb⟩ ((allowed_iff u j' M _ hM).mp hallow)
    apply (same_iff _ _ _ hM).mpr
    simpa only [value_compose, value_action _ _ _ _ i j' hM,
      Prescription.Effective.compose_eq, values] using ht

noncomputable def moves (a : PolynomialCode) (n : ℕ) (w : Cube) :
    Prescription.Effective.Moves (read a) n :=
  fun i j k => value (moveEntry w i.val j.val k.val)

theorem allMoves_iff (a : PolynomialCode) (n : ℕ) (e : Table) (u : ℕ)
    (M : PolynomialCode) (w : Cube) (hM : (value M).Monic) :
    allMoves a n e u M w = true ↔
      Prescription.Effective.allMoves (values a n e) u (value M) (moves a n w) := by
  simp only [allMoves, allBelow_iff, implies_iff, Prescription.Effective.allMoves]
  constructor
  · intro h i j k hj hk
    have hb : degree (row a n (i.val+1)) =
        (Prescription.Effective.rowCode (read a) n (some i)).natDegree := by
      rw [degree_eq]
      exact congrArg Polynomial.natDegree (value_row a n (some i))
    have hh := h i.val i.isLt j.val (by simpa only [hb] using j.isLt)
      k.val (by simpa only [hb] using k.isLt)
      ((allowed_iff u (some i) M _ hM).mpr hj)
      ((allowed_iff u (some i) M _ hM).mpr hk)
    exact (moveTest_iff a n e u M i _ _ _ hM).mp hh
  · intro h i hi j hj k hk hj' hk'
    let i' : Fin n := ⟨i,hi⟩
    have hb : degree (row a n (i+1)) =
        (Prescription.Effective.rowCode (read a) n (some i')).natDegree := by
      rw [degree_eq]
      exact congrArg Polynomial.natDegree (value_row a n (some i'))
    have hjb : j < (Prescription.Effective.rowCode (read a) n (some i')).natDegree := hb ▸ hj
    have hkb : k < (Prescription.Effective.rowCode (read a) n (some i')).natDegree := hb ▸ hk
    have hh := h i' ⟨j,hjb⟩ ⟨k,hkb⟩
      ((allowed_iff u (some i') M _ hM).mp hj')
      ((allowed_iff u (some i') M _ hM).mp hk')
    exact (moveTest_iff a n e u M i' _ _ _ hM).mpr hh

end TaylorGalois.Frequency.Programs.CertificateCode



/-!
# Complete primitive-recursive algebraic certificate checking

Stage and transposition certificates have fixed encodable types made
only of finite lists and natural numbers. Their tests are primitive
recursive and equivalent to the verified mathematical certificate tests.
-/

namespace TaylorGalois.Frequency.Programs.CertificateCode
open PolynomialCode Polynomial

abbrev StageCode := PolynomialCode × Table × Table
abbrev SwapCode := PolynomialCode × Table × Cube

def stageTest (a : PolynomialCode) (d : ℕ) (c : StageCode) : Bool :=
  irreducibleIntegerTest c.1 && morseTest a d (integerLift c.1) c.2.1 c.2.2

def swapTest (a : PolynomialCode) (n u : ℕ) (c : SwapCode) : Bool :=
  irreducibleIntegerTest c.1 &&
    (rowsTest a n (integerLift c.1) c.2.1 && allMoves a n c.2.1 u (integerLift c.1) c.2.2)

@[fun_prop] theorem integerLift_primrec_comp {α : Type*} [Primcodable α]
    {p : α → PolynomialCode} (hp : Primrec p) : Primrec (fun x => integerLift (p x)) :=
  integerLift_primrec.comp hp

@[fun_prop] theorem irreducibleIntegerTest_primrec_comp {α : Type*} [Primcodable α]
    {p : α → PolynomialCode} (hp : Primrec p) : Primrec (fun x => irreducibleIntegerTest (p x)) :=
  irreducibleIntegerTest_primrec.comp hp

@[fun_prop] theorem stageTest_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {d : α → ℕ} {c : α → StageCode}
    (ha : Primrec a) (hd : Primrec d) (hc : Primrec c) :
    Primrec (fun z => stageTest (a z) (d z) (c z)) := by unfold stageTest; fun_prop

@[fun_prop] theorem swapTest_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {n u : α → ℕ} {c : α → SwapCode}
    (ha : Primrec a) (hn : Primrec n) (hu : Primrec u) (hc : Primrec c) :
    Primrec (fun z => swapTest (a z) (n z) (u z) (c z)) := by unfold swapTest; fun_prop

noncomputable def stagePacket (d : ℕ) (c : StageCode) : Prescription.Effective.StagePacket d :=
  (integerValue c.1, coords d c.2.1, coords d c.2.2)

noncomputable def swapPacket (a : PolynomialCode) (n : ℕ) (c : SwapCode) :
    Prescription.Effective.SwapPacket (read a) n :=
  (integerValue c.1, values a n c.2.1, moves a n c.2.2)

theorem stageTest_iff (a : PolynomialCode) (d : ℕ) (c : StageCode) :
    stageTest a d c = true ↔ Prescription.Effective.validStage (read a) d (stagePacket d c) := by
  simp only [stageTest, Bool.and_eq_true, stagePacket, Prescription.Effective.validStage]
  rw [irreducibleIntegerTest_iff, Prescription.Effective.irreducibleTest_iff]
  apply and_congr_right
  intro hc
  have hm : (value (integerLift c.1)).Monic := by
    rw [integerLift_value]; exact hc.1.map _
  rw [morseTest_iff _ _ _ _ _ hm]
  simp only [integerLift_value, Prescription.Effective.liftInt_eq]

theorem swapTest_iff (a : PolynomialCode) (n u : ℕ) (c : SwapCode) :
    swapTest a n u c = true ↔
      Prescription.Effective.validSwaps (read a) n u (swapPacket a n c) := by
  simp only [swapTest, Bool.and_eq_true, swapPacket, Prescription.Effective.validSwaps]
  rw [irreducibleIntegerTest_iff, Prescription.Effective.irreducibleTest_iff]
  apply and_congr_right
  intro hc
  have hm : (value (integerLift c.1)).Monic := by
    rw [integerLift_value]; exact hc.1.map _
  rw [rowsTest_iff _ _ _ _ hm, allMoves_iff _ _ _ _ _ _ hm]
  simp only [integerLift_value, Prescription.Effective.liftInt_eq]

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

noncomputable def encodeCoords (d : ℕ) (x : Prescription.Effective.Coords d) : Table :=
  List.ofFn (fun i : Fin d =>
    List.ofFn (fun j : Fin (d-i.val) => encodePolynomial (x i j)))

@[simp] theorem coords_encodeCoords (d : ℕ) (x : Prescription.Effective.Coords d) :
    coords d (encodeCoords d x) = x := by
  funext i j
  simp only [coords, entry, encodeCoords, getD_ofFn, value_encodePolynomial]

noncomputable def encodeValues (a : PolynomialCode) (n : ℕ)
    (e : Prescription.Effective.Values (read a) n ℚ[X]) : Table :=
  (List.ofFn (fun j : Prescription.Effective.Slot (read a) n none => encodePolynomial (e none j))) ::
    List.ofFn (fun i : Fin n => List.ofFn (fun j : Prescription.Effective.Slot (read a) n (some i) =>
      encodePolynomial (e (some i) j)))

@[simp] theorem values_encodeValues (a : PolynomialCode) (n : ℕ)
    (e : Prescription.Effective.Values (read a) n ℚ[X]) :
    values a n (encodeValues a n e) = e := by
  funext i j
  cases i with
  | none => simp [values, entry, encodeValues, rowIndex]
  | some i => simp [values, entry, encodeValues, rowIndex]

noncomputable def encodeMoves (a : PolynomialCode) (n : ℕ)
    (w : Prescription.Effective.Moves (read a) n) : Cube :=
  List.ofFn (fun i : Fin n =>
    List.ofFn (fun j : Prescription.Effective.Slot (read a) n (some i) =>
      List.ofFn (fun k : Prescription.Effective.Slot (read a) n (some i) =>
        encodePolynomial (w i j k))))

@[simp] theorem moves_encodeMoves (a : PolynomialCode) (n : ℕ)
    (w : Prescription.Effective.Moves (read a) n) : moves a n (encodeMoves a n w) = w := by
  funext i j k
  simp only [moves, moveEntry, encodeMoves, getD_ofFn, value_encodePolynomial]

noncomputable def encodeStage (d : ℕ) (c : Prescription.Effective.StagePacket d) : StageCode :=
  (encodeIntegerPolynomial c.1, encodeCoords d c.2.1, encodeCoords d c.2.2)

@[simp] theorem stagePacket_encodeStage (d : ℕ) (c : Prescription.Effective.StagePacket d) :
    stagePacket d (encodeStage d c) = c := by
  simp [stagePacket, encodeStage]

noncomputable def encodeSwap (a : PolynomialCode) (n : ℕ)
    (c : Prescription.Effective.SwapPacket (read a) n) : SwapCode :=
  (encodeIntegerPolynomial c.1, encodeValues a n c.2.1, encodeMoves a n c.2.2)

@[simp] theorem swapPacket_encodeSwap (a : PolynomialCode) (n : ℕ)
    (c : Prescription.Effective.SwapPacket (read a) n) :
    swapPacket a n (encodeSwap a n c) = c := by
  simp [swapPacket, encodeSwap]

theorem stageTest_complete (a : PolynomialCode) (d : ℕ)
    (ha : ∀ i ≤ d, 0 < read a i) (hs : Hutchinson.Morse.Stage d (read a)) :
    ∃ c : StageCode, stageTest a d c = true := by
  obtain ⟨c,hc⟩ := Prescription.Effective.validStage_complete ha hs
  exact ⟨encodeStage d c, (stageTest_iff _ _ _).mpr (by simpa using hc)⟩

theorem swapTest_complete (a : PolynomialCode) (n u : ℕ)
    (ha : ∀ i ≤ n+1, 0 < read a i) (hs : Prescription.Specialization.SwapsAt (read a) n u) :
    ∃ c : SwapCode, swapTest a n u c = true := by
  obtain ⟨c,hc⟩ := Prescription.Effective.validSwaps_complete ha hs
  exact ⟨encodeSwap a n c, (swapTest_iff _ _ _ _).mpr (by simpa using hc)⟩

end TaylorGalois.Frequency.Programs.CertificateCode



/-!
# A primitive-recursive test for one effective prescription step

The searched packet records the next rational coefficient, the possible
distinguished integer root, and complete algebraic certificates. Its
checker uses only primitive-recursive operations on natural-number codes.
-/

namespace TaylorGalois.Frequency.Programs.CertificateCode
open PolynomialCode Prescription.Specialization Hutchinson.Morse

abbrev Packet := RationalCode × ℕ × StageCode × SwapCode

def strict (a b : RationalCode) : Bool := !(RationalCode.leTest b a)

@[simp] theorem strict_iff (a b : RationalCode) :
    strict a b = true ↔ rationalValue a < rationalValue b := by
  simp only [strict, bool_not_iff, RationalCode.leTest_iff, not_le]

def exceptional (n : ℕ) (ordinary : Bool) : Bool := decide (3 ≤ n) && !ordinary

theorem exceptional_iff (B : ℕ → Bool) (n : ℕ) :
    exceptional n (B n) = true ↔ Prescription.exceptionalIndex (Prescription.Effective.indices B) n := by
  simp only [exceptional, Prescription.exceptionalIndex, Bool.and_eq_true,
    decide_eq_true_eq, bool_not_iff, Prescription.Effective.indices, Set.mem_ofPred_eq]

def goodTest (ordinary : Bool) (a : PolynomialCode) (n : ℕ) (η : RationalCode) (p : Packet) : Bool :=
  let b := a ++ [p.1]
  let ex := exceptional (n+1) ordinary
  strict RationalCode.zero p.1 &&
    (strict p.1 η &&
    (implies (!ex) (decide (p.2.1=0)) &&
    (implies ex (decide (0<p.2.1) &&
      RationalCode.eqTest (eval (segment b 0 (n+1)) (RationalCode.neg (RationalCode.ofNat p.2.1)))
        RationalCode.zero) &&
    (stageTest b (n+1) p.2.2.1 && swapTest b n p.2.1 p.2.2.2))))

@[fun_prop] theorem strict_primrec {α : Type*} [Primcodable α]
    {a b : α → RationalCode} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun z => strict (a z) (b z)) := by unfold strict; fun_prop

@[fun_prop] theorem exceptional_primrec {α : Type*} [Primcodable α]
    {n : α → ℕ} {b : α → Bool} (hn : Primrec n) (hb : Primrec b) :
    Primrec (fun z => exceptional (n z) (b z)) := by unfold exceptional; fun_prop

@[fun_prop] theorem append_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {a b : α → List β} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun z => a z ++ b z) := Primrec.list_append.comp ha hb

@[fun_prop] theorem goodTest_primrec {α : Type*} [Primcodable α]
    {ordinary : α → Bool} {a : α → PolynomialCode} {n : α → ℕ}
    {η : α → RationalCode} {p : α → Packet}
    (ho : Primrec ordinary) (ha : Primrec a) (hn : Primrec n)
    (hη : Primrec η) (hp : Primrec p) :
    Primrec (fun z => goodTest (ordinary z) (a z) (n z) (η z) (p z)) := by
  unfold goodTest; fun_prop

theorem read_append (a : PolynomialCode) (t : RationalCode) (n : ℕ) (hlen : a.length=n+1) :
    read (a ++ [t]) = Prescription.Effective.updateAt (read a) n (rationalValue t) := by
  funext i
  by_cases hi : i < a.length
  · simp only [read, PolynomialCode.coeff, List.getD_append _ _ _ _ hi,
      Prescription.Effective.updateAt, if_neg (by omega : i ≠ n+1)]
  · have hi' : a.length ≤ i := Nat.le_of_not_gt hi
    rw [read, PolynomialCode.coeff, List.getD_append_right _ _ _ _ hi']
    by_cases he : i=n+1
    · subst i
      simp [hlen, Prescription.Effective.updateAt]
    · have hb : 1 ≤ i-a.length := by omega
      rw [List.getD_eq_default _ _ (by simpa using hb)]
      simp only [Prescription.Effective.updateAt, if_neg he, read, PolynomialCode.coeff]
      rw [List.getD_eq_default _ _ hi']

theorem goodTest_iff (B : ℕ → Bool) (a : PolynomialCode) (n : ℕ) (η : RationalCode) (p : Packet) :
    goodTest (B (n+1)) a n η p = true ↔
      0 < rationalValue p.1 ∧ rationalValue p.1 < rationalValue η ∧
      (¬ Prescription.exceptionalIndex (Prescription.Effective.indices B) (n+1) → p.2.1=0) ∧
      (Prescription.exceptionalIndex (Prescription.Effective.indices B) (n+1) → 0 < p.2.1 ∧
        (Prescription.Effective.segmentCode (read (a++[p.1])) 0 (n+1)).eval (-(p.2.1:ℚ))=0) ∧
      Prescription.Effective.validStage (read (a++[p.1])) (n+1) (stagePacket (n+1) p.2.2.1) ∧
      Prescription.Effective.validSwaps (read (a++[p.1])) n p.2.1
        (swapPacket (a++[p.1]) n p.2.2.2) := by
  simp only [goodTest, Bool.and_eq_true, strict_iff, RationalCode.value_zero, implies_iff,
    bool_not_iff, exceptional_iff, decide_eq_true_eq,
    RationalCode.eqTest_iff, value_eval, value_segment, RationalCode.value_neg,
    RationalCode.value_ofNat, stageTest_iff, swapTest_iff]

theorem goodTest_sound (B : ℕ → Bool) (a : PolynomialCode) (n : ℕ) (η : RationalCode) (p : Packet)
    (hlen : a.length=n+1) (ha : ∀ i < n+1, 0 < read a i)
    (hp : goodTest (B (n+1)) a n η p = true) :
    Prescription.Effective.StepResult B (read a) n (rationalValue η)
      (rationalValue p.1,p.2.1) := by
  obtain ⟨ht,hsmall,hfree,hpoint,hstage,hswap⟩ := (goodTest_iff B a n η p).mp hp
  have he := read_append a p.1 n hlen
  have hb : ∀ i ≤ n+1, 0 < read (a++[p.1]) i := by
    rw [he]
    exact Prescription.Effective.updateAt_pos ha ht
  refine ⟨ht,hsmall,?_,hfree,?_,?_⟩
  · rw [← he]
    exact Prescription.Effective.validStage_sound hb _ hstage
  · intro hex
    obtain ⟨hu,hr⟩ := hpoint hex
    refine ⟨hu,?_⟩
    simpa only [he, Prescription.Effective.segmentCode_eq, Prescription.trunc, Polynomial.IsRoot]
      using hr
  · rw [← he]
    exact Prescription.Effective.validSwaps_sound hb _ hswap

theorem goodTest_exists (B : ℕ → Bool) (a : PolynomialCode) (n : ℕ) (η : RationalCode)
    (hlen : a.length=n+1) (hn : 1 ≤ n) (ha : ∀ i < n+1, 0 < read a i)
    (hs : Stage n (read a)) (hη : 0 < rationalValue η) :
    ∃ p : Packet, goodTest (B (n+1)) a n η p = true := by
  obtain ⟨p,hp⟩ := Prescription.Effective.good_exists B hn ha hs hη
  have hr := Prescription.Effective.good_sound ha p hp
  let t := RationalCode.encodeRational p.1
  let b := a++[t]
  have ht : rationalValue t = p.1 := RationalCode.value_encodeRational p.1
  have hb : read b = Prescription.Effective.updateAt (read a) n p.1 := by
    simpa only [b, ht] using read_append a t n hlen
  have hpos : ∀ i ≤ n+1, 0 < read b i := by
    rw [hb]; exact Prescription.Effective.updateAt_pos ha hr.pos
  obtain ⟨c,hc⟩ := stageTest_complete b (n+1) hpos (hb.symm ▸ hr.stage)
  obtain ⟨w,hw⟩ := swapTest_complete b n p.2.1 hpos (hb.symm ▸ hr.swaps)
  refine ⟨(t,p.2.1,c,w),(goodTest_iff B a n η _).mpr ?_⟩
  refine ⟨by simpa only [ht] using hr.pos, by simpa only [ht] using hr.small,
    hr.free,?_,(stageTest_iff _ _ _).mp hc,(swapTest_iff _ _ _ _).mp hw⟩
  intro hex
  obtain ⟨hu,hu'⟩ := hr.pointed hex
  refine ⟨hu,?_⟩
  simpa only [← hb, Prescription.Effective.segmentCode_eq, Prescription.trunc, Polynomial.IsRoot]
    using hu'

end TaylorGalois.Frequency.Programs.CertificateCode
