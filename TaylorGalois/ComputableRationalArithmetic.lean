import TaylorGalois.EffectiveProgramDensity

/-!
# Primitive-recursive rational arithmetic on explicit codes

The signed rational representation `(a,b,d) ↦ (a-b)/(d+1)` admits
primitive-recursive field arithmetic and order tests without reduction
to lowest terms.  These lemmas provide a representation-independent
computability interface for the algebraic certificate compiler.
-/

namespace TaylorGalois.Frequency.Programs
namespace RationalCode

def zero : RationalCode := ((0,0),0)
def one : RationalCode := ((1,0),0)
def ofNat (n : ℕ) : RationalCode := ((n,0),0)
def denom (x : RationalCode) : ℕ := x.2+1
def neg (x : RationalCode) : RationalCode := ((x.1.2,x.1.1),x.2)

def add (x y : RationalCode) : RationalCode :=
  ((x.1.1 * denom y + y.1.1 * denom x,
    x.1.2 * denom y + y.1.2 * denom x), denom x * denom y - 1)

def mul (x y : RationalCode) : RationalCode :=
  ((x.1.1 * y.1.1 + x.1.2 * y.1.2,
    x.1.1 * y.1.2 + x.1.2 * y.1.1), denom x * denom y - 1)

def inv (x : RationalCode) : RationalCode :=
  if x.1.1 = x.1.2 then zero else
    if x.1.2 ≤ x.1.1 then ((denom x,0), x.1.1-x.1.2-1)
    else ((0,denom x), x.1.2-x.1.1-1)

def sub (x y : RationalCode) : RationalCode := add x (neg y)
def div (x y : RationalCode) : RationalCode := mul x (inv y)

def leTest (x y : RationalCode) : Bool :=
  decide (x.1.1 * denom y + y.1.2 * denom x ≤
    y.1.1 * denom x + x.1.2 * denom y)

def eqTest (x y : RationalCode) : Bool := leTest x y && leTest y x

def pow (x : RationalCode) (n : ℕ) : RationalCode :=
  Nat.rec one (fun _ z => mul z x) n

theorem ofNat_primrec : Primrec ofNat :=
  (Primrec.id.pair (Primrec.const 0)).pair (Primrec.const 0)

theorem denom_primrec : Primrec denom := Primrec.succ.comp Primrec.snd

theorem neg_primrec : Primrec neg :=
  ((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair Primrec.snd

theorem add_primrec : Primrec₂ add := by
  let xa : Primrec (fun z : RationalCode × RationalCode => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let xb : Primrec (fun z : RationalCode × RationalCode => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let ya : Primrec (fun z : RationalCode × RationalCode => z.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let yb : Primrec (fun z : RationalCode × RationalCode => z.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  let xd : Primrec (fun z : RationalCode × RationalCode => denom z.1) := denom_primrec.comp Primrec.fst
  let yd : Primrec (fun z : RationalCode × RationalCode => denom z.2) := denom_primrec.comp Primrec.snd
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp xa yd) (Primrec.nat_mul.comp ya xd)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp xb yd) (Primrec.nat_mul.comp yb xd))).pair
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp xd yd) (Primrec.const 1))

theorem mul_primrec : Primrec₂ mul := by
  let xa : Primrec (fun z : RationalCode × RationalCode => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let xb : Primrec (fun z : RationalCode × RationalCode => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let ya : Primrec (fun z : RationalCode × RationalCode => z.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let yb : Primrec (fun z : RationalCode × RationalCode => z.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  exact ((Primrec.nat_add.comp (Primrec.nat_mul.comp xa ya) (Primrec.nat_mul.comp xb yb)).pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp xa yb) (Primrec.nat_mul.comp xb ya))).pair
    (Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (denom_primrec.comp Primrec.fst) (denom_primrec.comp Primrec.snd))
      (Primrec.const 1))

theorem inv_primrec : Primrec inv :=
  Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec.const zero)
    (Primrec.ite
      (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
      ((denom_primrec.pair (Primrec.const 0)).pair
        (Primrec.nat_sub.comp
          (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
          (Primrec.const 1)))
      (((Primrec.const 0).pair denom_primrec).pair
        (Primrec.nat_sub.comp
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          (Primrec.const 1))))

theorem sub_primrec : Primrec₂ sub := add_primrec.comp Primrec.fst (neg_primrec.comp Primrec.snd)
theorem div_primrec : Primrec₂ div := mul_primrec.comp Primrec.fst (inv_primrec.comp Primrec.snd)

theorem leTest_primrec : Primrec₂ leTest := by
  let xa : Primrec (fun z : RationalCode × RationalCode => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let xb : Primrec (fun z : RationalCode × RationalCode => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let ya : Primrec (fun z : RationalCode × RationalCode => z.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let yb : Primrec (fun z : RationalCode × RationalCode => z.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  let xd : Primrec (fun z : RationalCode × RationalCode => denom z.1) := denom_primrec.comp Primrec.fst
  let yd : Primrec (fun z : RationalCode × RationalCode => denom z.2) := denom_primrec.comp Primrec.snd
  exact Primrec.nat_le.decide.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp xa yd) (Primrec.nat_mul.comp yb xd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp ya xd) (Primrec.nat_mul.comp xb yd))

theorem eqTest_primrec : Primrec₂ eqTest :=
  Primrec.and.comp leTest_primrec (leTest_primrec.comp Primrec.snd Primrec.fst)

theorem pow_primrec : Primrec₂ pow :=
  Primrec.nat_rec (Primrec.const one)
    (mul_primrec.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂

@[simp] theorem value_zero : rationalValue zero = 0 := by norm_num [zero, rationalValue]
@[simp] theorem value_one : rationalValue one = 1 := by norm_num [one, rationalValue]
@[simp] theorem value_ofNat (n : ℕ) : rationalValue (ofNat n) = n := by
  simp [ofNat, rationalValue]
@[simp] theorem value_neg (x : RationalCode) : rationalValue (neg x) = - rationalValue x := by
  simp only [neg, rationalValue]
  ring

theorem denom_pos (x : RationalCode) : 0 < denom x := Nat.succ_pos _

@[simp] theorem denom_add (x y : RationalCode) : denom (add x y) = denom x * denom y :=
  Nat.sub_add_cancel (Nat.mul_pos (denom_pos x) (denom_pos y))

@[simp] theorem denom_mul (x y : RationalCode) : denom (mul x y) = denom x * denom y :=
  Nat.sub_add_cancel (Nat.mul_pos (denom_pos x) (denom_pos y))

theorem value_eq (x : RationalCode) : rationalValue x =
    ((x.1.1 : ℚ) - x.1.2) / denom x := by simp [rationalValue, denom]

@[simp] theorem value_add (x y : RationalCode) :
    rationalValue (add x y) = rationalValue x + rationalValue y := by
  rw [value_eq, denom_add, value_eq x, value_eq y]
  have hx : (denom x : ℚ) ≠ 0 := by exact_mod_cast (denom_pos x).ne'
  have hy : (denom y : ℚ) ≠ 0 := by exact_mod_cast (denom_pos y).ne'
  simp only [add, Nat.cast_add, Nat.cast_mul]
  field_simp
  ring

@[simp] theorem value_mul (x y : RationalCode) :
    rationalValue (mul x y) = rationalValue x * rationalValue y := by
  rw [value_eq, denom_mul, value_eq x, value_eq y]
  simp only [mul, Nat.cast_add, Nat.cast_mul]
  rw [div_mul_div_comm]
  congr 1
  ring

@[simp] theorem value_inv (x : RationalCode) : rationalValue (inv x) = (rationalValue x)⁻¹ := by
  rcases x with ⟨⟨a,b⟩,d⟩
  by_cases he : a = b
  · simp [inv, he, rationalValue, zero]
  by_cases hba : b ≤ a
  · have hd : 1 ≤ a-b := by omega
    have hcast : (↑(a-b) : ℚ) = (a : ℚ)-b := Nat.cast_sub hba
    simp only [inv, he, hba, if_false, if_true, rationalValue, denom,
      Nat.cast_zero, sub_zero]
    have hden : (↑(a-b-1) : ℚ)+1 = (a : ℚ)-b := by
      calc
        _ = ((a-b : ℕ) : ℚ) := by exact_mod_cast Nat.sub_add_cancel hd
        _ = _ := hcast
    rw [hden, inv_div]
    simp only [Nat.cast_add, Nat.cast_one]
  · have hab : a ≤ b := by omega
    have hd : 1 ≤ b-a := by omega
    have hcast : (↑(b-a) : ℚ) = (b : ℚ)-a := Nat.cast_sub hab
    simp only [inv, he, hba, if_false, rationalValue, denom,
      Nat.cast_zero, zero_sub]
    have hden : (↑(b-a-1) : ℚ)+1 = (b : ℚ)-a := by
      calc
        _ = ((b-a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_add_cancel hd
        _ = _ := hcast
    rw [hden, inv_div, show (b : ℚ)-a = -((a : ℚ)-b) by ring, div_neg, neg_div, neg_neg]
    simp only [Nat.cast_add, Nat.cast_one]

@[simp] theorem value_sub (x y : RationalCode) :
    rationalValue (sub x y) = rationalValue x - rationalValue y := by simp [sub, sub_eq_add_neg]

@[simp] theorem value_div (x y : RationalCode) :
    rationalValue (div x y) = rationalValue x / rationalValue y := by simp [div, div_eq_mul_inv]

@[simp] theorem value_pow (x : RationalCode) (n : ℕ) :
    rationalValue (pow x n) = rationalValue x ^ n := by
  induction n with
  | zero => simp only [pow, Nat.rec_zero, pow_zero, value_one]
  | succ n ih =>
    change rationalValue (mul (pow x n) x) = _
    rw [value_mul, ih, pow_succ]

theorem leTest_iff (x y : RationalCode) :
    leTest x y = true ↔ rationalValue x ≤ rationalValue y := by
  rw [leTest, decide_eq_true_eq, value_eq, value_eq,
    div_le_div_iff₀ (by exact_mod_cast denom_pos x) (by exact_mod_cast denom_pos y)]
  have he : x.1.1 * denom y + y.1.2 * denom x ≤ y.1.1 * denom x + x.1.2 * denom y ↔
      (x.1.1 : ℚ) * denom y + y.1.2 * denom x ≤ y.1.1 * denom x + x.1.2 * denom y := by
    exact_mod_cast Iff.rfl
  rw [he]
  constructor <;> intro h <;> nlinarith

theorem eqTest_iff (x y : RationalCode) :
    eqTest x y = true ↔ rationalValue x = rationalValue y := by
  rw [eqTest, Bool.and_eq_true, leTest_iff, leTest_iff, le_antisymm_iff]

end RationalCode
end TaylorGalois.Frequency.Programs
