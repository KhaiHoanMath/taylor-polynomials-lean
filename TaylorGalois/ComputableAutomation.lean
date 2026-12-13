import TaylorGalois.ComputablePolynomialDivision
import Mathlib.Tactic.FunProp

/-!
# Automation for primitive-recursive certificate computations

The attribute declarations below let `fun_prop` assemble ordinary
composition proofs. They do not extend the definition of computability.
-/

attribute [fun_prop] Primrec
attribute [fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.pair
attribute [fun_prop] Primrec.fst Primrec.snd Primrec.cond

namespace TaylorGalois.Frequency.Programs

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

@[fun_prop] theorem primrec_fst {f : α → β × γ} (hf : Primrec f) :
    Primrec (fun a => (f a).1) := Primrec.fst.comp hf

@[fun_prop] theorem primrec_snd {f : α → β × γ} (hf : Primrec f) :
    Primrec (fun a => (f a).2) := Primrec.snd.comp hf

@[fun_prop] theorem primrec_nat_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := Primrec.nat_add.comp hf hg

@[fun_prop] theorem primrec_nat_sub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a - g a) := Primrec.nat_sub.comp hf hg

@[fun_prop] theorem primrec_nat_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a * g a) := Primrec.nat_mul.comp hf hg

@[fun_prop] theorem primrec_nat_max {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => max (f a) (g a)) := Primrec.nat_max.comp hf hg

@[fun_prop] theorem primrec_nat_min {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => min (f a) (g a)) := Primrec.nat_min.comp hf hg

@[fun_prop] theorem primrec_bool_and {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a && g a) := Primrec.and.comp hf hg

@[fun_prop] theorem primrec_bool_or {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a || g a) := Primrec.or.comp hf hg

@[fun_prop] theorem primrec_bool_not {f : α → Bool} (hf : Primrec f) :
    Primrec (fun a => !(f a)) := Primrec.not.comp hf

@[fun_prop] theorem primrec_eq {f g : α → β} [DecidableEq β]
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => decide (f a = g a)) :=
  (Primrec.eq.comp hf hg).decide

@[fun_prop] theorem primrec_nat_lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a < g a)) := (Primrec.nat_lt.comp hf hg).decide

@[fun_prop] theorem primrec_nat_le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a ≤ g a)) := (Primrec.nat_le.comp hf hg).decide

@[fun_prop] theorem primrec_getD {f : α → List β} {n : α → ℕ} (d : β)
    (hf : Primrec f) (hn : Primrec n) : Primrec (fun a => (f a).getD (n a) d) :=
  (Primrec.list_getD d).comp hf hn

@[fun_prop] theorem primrec_length {f : α → List β} (hf : Primrec f) :
    Primrec (fun a => (f a).length) := Primrec.list_length.comp hf

@[fun_prop] theorem primrec_cons {f : α → β} {g : α → List β}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a :: g a) :=
  Primrec.list_cons.comp hf hg

def allBelow (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i b => b && f i) n

@[fun_prop] theorem allBelow_primrec {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec (fun p : α × ℕ => f p.1 p.2)) :
    Primrec (fun a => allBelow (n a) (f a)) :=
  Primrec.nat_rec' hn (Primrec.const true)
    (Primrec.and.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to₂

@[simp] theorem allBelow_iff (n : ℕ) (f : ℕ → Bool) :
    allBelow n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    change (allBelow n f && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,hn⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact h i hi
      · exact hn
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

example : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1 + p.1.2 * p.2) := by fun_prop


@[fun_prop] theorem primrec_RationalCode_ofNat {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a => RationalCode.ofNat (f a)) := RationalCode.ofNat_primrec.comp hf

@[fun_prop] theorem primrec_RationalCode_neg {f : α → RationalCode} (hf : Primrec f) :
    Primrec (fun a => RationalCode.neg (f a)) := RationalCode.neg_primrec.comp hf

@[fun_prop] theorem primrec_RationalCode_inv {f : α → RationalCode} (hf : Primrec f) :
    Primrec (fun a => RationalCode.inv (f a)) := RationalCode.inv_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_constant {f : α → RationalCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.constant (f a)) := PolynomialCode.constant_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_shift {f : α → PolynomialCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.shift (f a)) := PolynomialCode.shift_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_neg {f : α → PolynomialCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.neg (f a)) := PolynomialCode.neg_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_derivative {f : α → PolynomialCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.derivative (f a)) := PolynomialCode.derivative_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_degree {f : α → PolynomialCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.degree (f a)) := PolynomialCode.degree_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_leadingCoeff {f : α → PolynomialCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.leadingCoeff (f a)) := PolynomialCode.leadingCoeff_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_zeroTest {f : α → PolynomialCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.zeroTest (f a)) := PolynomialCode.zeroTest_primrec.comp hf

@[fun_prop] theorem primrec_PolynomialCode_monicTest {f : α → PolynomialCode} (hf : Primrec f) :
    Primrec (fun a => PolynomialCode.monicTest (f a)) := PolynomialCode.monicTest_primrec.comp hf

@[fun_prop] theorem primrec_RationalCode_add {f : α → RationalCode} {g : α → RationalCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => RationalCode.add (f a) (g a)) := RationalCode.add_primrec.comp hf hg

@[fun_prop] theorem primrec_RationalCode_sub {f : α → RationalCode} {g : α → RationalCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => RationalCode.sub (f a) (g a)) := RationalCode.sub_primrec.comp hf hg

@[fun_prop] theorem primrec_RationalCode_mul {f : α → RationalCode} {g : α → RationalCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => RationalCode.mul (f a) (g a)) := RationalCode.mul_primrec.comp hf hg

@[fun_prop] theorem primrec_RationalCode_div {f : α → RationalCode} {g : α → RationalCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => RationalCode.div (f a) (g a)) := RationalCode.div_primrec.comp hf hg

@[fun_prop] theorem primrec_RationalCode_pow {f : α → RationalCode} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => RationalCode.pow (f a) (g a)) := RationalCode.pow_primrec.comp hf hg

@[fun_prop] theorem primrec_RationalCode_leTest {f : α → RationalCode} {g : α → RationalCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => RationalCode.leTest (f a) (g a)) := RationalCode.leTest_primrec.comp hf hg

@[fun_prop] theorem primrec_RationalCode_eqTest {f : α → RationalCode} {g : α → RationalCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => RationalCode.eqTest (f a) (g a)) := RationalCode.eqTest_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_coeff {f : α → PolynomialCode} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.coeff (f a) (g a)) := PolynomialCode.coeff_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_add {f : α → PolynomialCode} {g : α → PolynomialCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.add (f a) (g a)) := PolynomialCode.add_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_sub {f : α → PolynomialCode} {g : α → PolynomialCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.sub (f a) (g a)) := PolynomialCode.sub_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_mul {f : α → PolynomialCode} {g : α → PolynomialCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.mul (f a) (g a)) := PolynomialCode.mul_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_pow {f : α → PolynomialCode} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.pow (f a) (g a)) := PolynomialCode.pow_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_compose {f : α → PolynomialCode} {g : α → PolynomialCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.compose (f a) (g a)) := PolynomialCode.compose_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_eval {f : α → PolynomialCode} {g : α → RationalCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.eval (f a) (g a)) := PolynomialCode.eval_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_divides {f : α → PolynomialCode} {g : α → PolynomialCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.divides (f a) (g a)) := PolynomialCode.divides_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_eqTest {f : α → PolynomialCode} {g : α → PolynomialCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.eqTest (f a) (g a)) := PolynomialCode.eqTest_primrec.comp hf hg

@[fun_prop] theorem primrec_PolynomialCode_scale {f : α → RationalCode} {g : α → PolynomialCode}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => PolynomialCode.scale (f a) (g a)) := PolynomialCode.scale_primrec.comp hf hg

end TaylorGalois.Frequency.Programs
