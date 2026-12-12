import TaylorGalois.PrescribeArithmetic

/-! # Executable polynomial operations for finite certificates -/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset

variable {R : Type} [CommRing R] [DecidableEq R]

def mono (i : ℕ) (a : R) : R[X] := build (i+1) (fun j => if i = j then a else 0)

@[simp] theorem mono_eq (i : ℕ) (a : R) : mono i a = C a * X ^ i := by
  unfold mono
  apply build_eq (by rw [C_mul_X_pow_eq_monomial];exact Nat.lt_succ_of_le (natDegree_monomial_le _))
  intro j
  rw [C_mul_X_pow_eq_monomial,coeff_monomial]

def rat (q : R) : R[X] := mono 0 q

@[simp] theorem rat_eq (q : R) : rat q = C q := by simp [rat]

def plus (f g : R[X]) : R[X] :=
  build (max f.natDegree g.natDegree + 1) (fun i => f.coeff i + g.coeff i)

@[simp] theorem plus_eq (f g : R[X]) : plus f g = f + g :=
  build_eq (Nat.lt_succ_of_le (natDegree_add_le _ _)) (fun _ => (coeff_add ..).symm)

def minus (f g : R[X]) : R[X] :=
  build (max f.natDegree g.natDegree + 1) (fun i => f.coeff i - g.coeff i)

@[simp] theorem minus_eq (f g : R[X]) : minus f g = f - g :=
  build_eq (Nat.lt_succ_of_le (natDegree_sub_le _ _)) (fun _ => (coeff_sub ..).symm)

def power (f : R[X]) : ℕ → R[X]
  | 0 => rat 1
  | n+1 => times (power f n) f

@[simp] theorem power_eq (f : R[X]) (n : ℕ) : power f n = f^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power,ih,pow_succ]

def polySum (F : ℕ → R[X]) : ℕ → R[X]
  | 0 => rat 0
  | n+1 => plus (polySum F n) (F n)

@[simp] theorem polySum_eq (F : ℕ → R[X]) (n : ℕ) :
    polySum F n = ∑ i ∈ range n, F i := by
  induction n with
  | zero => simp [polySum]
  | succ n ih => simp [polySum,ih,sum_range_succ]

def polyProd (F : ℕ → R[X]) : ℕ → R[X]
  | 0 => rat 1
  | n+1 => times (polyProd F n) (F n)

@[simp] theorem polyProd_eq (F : ℕ → R[X]) (n : ℕ) :
    polyProd F n = ∏ i ∈ range n, F i := by
  induction n with
  | zero => simp [polyProd]
  | succ n ih => simp [polyProd,ih,prod_range_succ]

def compose (f g : R[X]) : R[X] :=
  polySum (fun i => times (rat (f.coeff i)) (power g i)) (f.natDegree+1)

@[simp] theorem compose_eq (f g : R[X]) : compose f g = f.comp g := by
  simp only [compose,polySum_eq,times_eq,rat_eq,power_eq]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  simp [Polynomial.sum_comp,mul_comp,C_comp,X_comp,pow_comp]

def liftInt (P : ℤ[X]) : ℚ[X] := build (P.natDegree+1) (fun i => P.coeff i)

@[simp] theorem liftInt_eq (P : ℤ[X]) : liftInt P = P.map (algebraMap ℤ ℚ) := by
  exact build_eq (Nat.lt_succ_of_le natDegree_map_le) (by simp)

def deriveP (P : R[X]) : R[X] :=
  build (P.natDegree+1) (fun i => P.coeff (i+1) * ((i: R)+1))

@[simp] theorem deriveP_eq (P : R[X]) : deriveP P = P.derivative := by
  unfold deriveP
  apply build_eq
  · have := natDegree_derivative_le P;omega
  · simp [coeff_derivative]

end TaylorGalois.Prescription.Effective
