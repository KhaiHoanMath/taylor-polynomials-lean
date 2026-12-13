import TaylorGalois.ComputableRationalArithmetic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.List.GetD

/-!
# Primitive-recursive polynomial arithmetic

Polynomials are finite lists of rational codes, in increasing coefficient
order. Trailing zero coefficients and unreduced rational representatives
are permitted. Every arithmetic operation is both primitive recursive and
proved to agree with its polynomial interpretation.
-/

namespace TaylorGalois.Frequency.Programs

abbrev PolynomialCode := List RationalCode

namespace PolynomialCode
open Polynomial

noncomputable def value : PolynomialCode → ℚ[X]
  | [] => 0
  | a::p => C (rationalValue a) + X * value p

def coeff (p : PolynomialCode) (n : ℕ) : RationalCode := p.getD n RationalCode.zero

def constant (a : RationalCode) : PolynomialCode := [a]
def shift (p : PolynomialCode) : PolynomialCode := RationalCode.zero :: p

def tabulate (n : ℕ) (f : ℕ → RationalCode) : PolynomialCode := (List.range n).map f

def add (p q : PolynomialCode) : PolynomialCode :=
  tabulate (max p.length q.length) (fun i => RationalCode.add (coeff p i) (coeff q i))

def neg (p : PolynomialCode) : PolynomialCode := p.map RationalCode.neg
def sub (p q : PolynomialCode) : PolynomialCode := add p (neg q)
def scale (a : RationalCode) (p : PolynomialCode) : PolynomialCode := p.map (RationalCode.mul a)

def mul (p q : PolynomialCode) : PolynomialCode :=
  p.foldr (fun a r => add (scale a q) (shift r)) []

def pow (p : PolynomialCode) (n : ℕ) : PolynomialCode :=
  Nat.rec (constant RationalCode.one) (fun _ r => mul r p) n

def compose (p q : PolynomialCode) : PolynomialCode :=
  p.foldr (fun a r => add (constant a) (mul q r)) []

def eval (p : PolynomialCode) (a : RationalCode) : RationalCode :=
  p.foldr (fun b r => RationalCode.add b (RationalCode.mul a r)) RationalCode.zero

def derivative (p : PolynomialCode) : PolynomialCode :=
  tabulate p.length (fun i => RationalCode.mul (coeff p (i+1)) (RationalCode.ofNat (i+1)))

theorem coeff_primrec : Primrec₂ coeff := Primrec.list_getD _

theorem constant_primrec : Primrec constant := Primrec.list_cons.comp Primrec.id (Primrec.const [])

theorem shift_primrec : Primrec shift := Primrec.list_cons.comp (Primrec.const _) Primrec.id

theorem tabulate_primrec {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → RationalCode}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec (fun a => tabulate (n a) (f a)) :=
  Primrec.list_map (Primrec.list_range.comp hn) hf

theorem add_primrec : Primrec₂ add :=
  tabulate_primrec
    (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))
    (RationalCode.add_primrec.comp
      (coeff_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (coeff_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂

theorem neg_primrec : Primrec neg :=
  Primrec.list_map Primrec.id (RationalCode.neg_primrec.comp Primrec.snd).to₂

theorem sub_primrec : Primrec₂ sub :=
  add_primrec.comp Primrec.fst (neg_primrec.comp Primrec.snd)

theorem scale_primrec : Primrec₂ scale :=
  Primrec.list_map Primrec.snd
    (RationalCode.mul_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

theorem mul_primrec : Primrec₂ mul :=
  Primrec.list_foldr Primrec.fst (Primrec.const [])
    (add_primrec.comp
      (scale_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (shift_primrec.comp (Primrec.snd.comp Primrec.snd))).to₂

theorem pow_primrec : Primrec₂ pow :=
  Primrec.nat_rec (Primrec.const (constant RationalCode.one))
    (mul_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂

theorem compose_primrec : Primrec₂ compose :=
  Primrec.list_foldr Primrec.fst (Primrec.const [])
    (add_primrec.comp (constant_primrec.comp (Primrec.fst.comp Primrec.snd))
      (mul_primrec.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

theorem eval_primrec : Primrec₂ eval :=
  Primrec.list_foldr Primrec.fst (Primrec.const RationalCode.zero)
    (RationalCode.add_primrec.comp (Primrec.fst.comp Primrec.snd)
      (RationalCode.mul_primrec.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂

theorem derivative_primrec : Primrec derivative :=
  tabulate_primrec Primrec.list_length
    (RationalCode.mul_primrec.comp
      (coeff_primrec.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
      (RationalCode.ofNat_primrec.comp (Primrec.succ.comp Primrec.snd))).to₂

@[simp] theorem value_nil : value [] = 0 := rfl
@[simp] theorem value_cons (a : RationalCode) (p : PolynomialCode) :
    value (a::p) = C (rationalValue a) + X * value p := rfl

@[simp] theorem coeff_value (p : PolynomialCode) (n : ℕ) :
    (value p).coeff n = rationalValue (coeff p n) := by
  induction p generalizing n with
  | nil => simp [value, coeff]
  | cons a p ih =>
    cases n with
    | zero => simp [value, coeff]
    | succ n => simp [value, coeff, Polynomial.coeff_X_mul, ih]

theorem coeff_eq_zero_of_length_le (p : PolynomialCode) {n : ℕ} (h : p.length ≤ n) :
    coeff p n = RationalCode.zero := List.getD_eq_default p _ h

theorem coeff_tabulate (n : ℕ) (f : ℕ → RationalCode) (i : ℕ) :
    coeff (tabulate n f) i = if i < n then f i else RationalCode.zero := by
  by_cases h : i < n
  · rw [coeff, List.getD_eq_getElem _ _ (by simpa [tabulate] using h)]
    simp [tabulate, h]
  · rw [if_neg h]
    apply coeff_eq_zero_of_length_le
    simpa [tabulate] using Nat.le_of_not_gt h

@[simp] theorem value_constant (a : RationalCode) : value (constant a) = C (rationalValue a) := by
  simp [constant]

@[simp] theorem value_shift (p : PolynomialCode) : value (shift p) = X * value p := by
  simp [shift]

@[simp] theorem value_add (p q : PolynomialCode) : value (add p q) = value p + value q := by
  ext i
  simp only [Polynomial.coeff_add, coeff_value, add, coeff_tabulate]
  split
  · exact RationalCode.value_add _ _
  · rename_i hi
    have hp : p.length ≤ i := (le_max_left _ _).trans (Nat.le_of_not_gt hi)
    have hq : q.length ≤ i := (le_max_right _ _).trans (Nat.le_of_not_gt hi)
    simp [coeff_eq_zero_of_length_le _ hp, coeff_eq_zero_of_length_le _ hq]

@[simp] theorem value_neg (p : PolynomialCode) : value (neg p) = - value p := by
  induction p with
  | nil => simp [neg]
  | cons a p ih =>
    simp only [neg, List.map_cons, value_cons, RationalCode.value_neg]
    change C (-rationalValue a) + X * value (neg p) = _
    rw [ih, map_neg]
    ring

@[simp] theorem value_sub (p q : PolynomialCode) : value (sub p q) = value p - value q := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem value_scale (a : RationalCode) (p : PolynomialCode) :
    value (scale a p) = C (rationalValue a) * value p := by
  induction p with
  | nil => simp [scale]
  | cons b p ih =>
    simp only [scale, List.map_cons, value_cons, RationalCode.value_mul, map_mul]
    change C (rationalValue a) * C (rationalValue b) + X * value (scale a p) = _
    rw [ih]
    ring

@[simp] theorem value_mul (p q : PolynomialCode) : value (mul p q) = value p * value q := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    change value (add (scale a q) (shift (mul p q))) = _
    rw [value_add, value_scale, value_shift, ih, value_cons]
    ring

@[simp] theorem value_pow (p : PolynomialCode) (n : ℕ) : value (pow p n) = value p ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    change value (mul (pow p n) p) = _
    rw [value_mul, ih, pow_succ]

@[simp] theorem value_compose (p q : PolynomialCode) : value (compose p q) = (value p).comp (value q) := by
  induction p with
  | nil => simp [compose]
  | cons a p ih =>
    change value (add (constant a) (mul q (compose p q))) = _
    rw [value_add, value_constant, value_mul, ih, value_cons, add_comp, mul_comp, C_comp, X_comp]

@[simp] theorem value_eval (p : PolynomialCode) (a : RationalCode) :
    rationalValue (eval p a) = (value p).eval (rationalValue a) := by
  induction p with
  | nil => simp [eval]
  | cons b p ih =>
    change rationalValue (RationalCode.add b (RationalCode.mul a (eval p a))) = _
    rw [RationalCode.value_add, RationalCode.value_mul, ih, value_cons,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]

@[simp] theorem value_derivative (p : PolynomialCode) : value (derivative p) = (value p).derivative := by
  ext i
  simp only [derivative, coeff_value, coeff_tabulate, Polynomial.coeff_derivative]
  split
  · simp only [RationalCode.value_mul, RationalCode.value_ofNat, Nat.cast_add, Nat.cast_one]
  · rename_i hi
    rw [coeff_eq_zero_of_length_le _ (by omega : p.length ≤ i+1)]
    simp

end PolynomialCode
end TaylorGalois.Frequency.Programs
