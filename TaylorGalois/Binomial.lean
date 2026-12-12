import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Binomial Taylor sections

Section 4 of *Galois groups of Taylor polynomials*. The identities hold in
any field of characteristic zero. The affine shift follows by applying
the Euler operator to the shifted polynomial and comparing coefficients.
-/

noncomputable section
namespace TaylorGalois.Binomial

open Polynomial Finset

variable {K : Type*} [Field K]

/-- Exclude the nonpositive integers. This suffices for the algebraic identities. -/
def Admissible (s : K) : Prop := ∀ j : ℕ, s + j ≠ 0

/-- The Taylor coefficient of order `j` in `(1-X)⁻ˢ`. -/
def b (s : K) (j : ℕ) : K := (ascPochhammer K j).eval s / j.factorial

/-- The binomial section. -/
def B (s : K) (n : ℕ) : K[X] := ∑ j ∈ range (n+1), C (b s j) * X ^ j

/-- The normalized shifted section with reciprocal coefficients. -/
def T (s : K) (n : ℕ) : K[X] :=
  ∑ j ∈ range (n+1), C ((-1)^j * (n.choose j : K) * s / (s + j)) * X ^ j

/-- The central-binomial Taylor polynomial `Cₙ`. -/
def central (K : Type*) [Field K] (n : ℕ) : K[X] :=
  ∑ j ∈ range (n+1), C (j.centralBinom : K) * X ^ j

@[simp] theorem b_zero (s : K) : b s 0 = 1 := by simp [b]

theorem coeff_B (s : K) (n j : ℕ) : (B s n).coeff j = if j ≤ n then b s j else 0 := by
  simp [B, finsetSum_coeff]

theorem coeff_T (s : K) (n j : ℕ) :
    (T s n).coeff j = (-1)^j * (n.choose j : K) * s / (s + j) := by
  by_cases h : j ≤ n
  · simp [T, finsetSum_coeff, h]
  · simp [T, finsetSum_coeff, h,
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

@[simp] theorem eval_zero_B (s : K) (n : ℕ) : (B s n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_B]
  simp

theorem b_shift (s : K) (n : ℕ) : s * b (s + 1) n = (s + n) * b s n := by
  have h := congrArg (eval s) ((ascPochhammer_succ_left K n).symm.trans
    (ascPochhammer_succ_right K n))
  simp only [eval_mul, eval_X, eval_comp, eval_add, eval_one, eval_natCast] at h
  rw [b, b, ← mul_div_assoc, ← mul_div_assoc, h, mul_comm]

private theorem coeff_X_mul_deriv (p : K[X]) (j : ℕ) :
    (X * derivative p).coeff j = p.coeff j * j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

private theorem coeff_one_sub_pow (n j : ℕ) :
    ((1 - X : K[X])^n).coeff j = (-1)^j * (n.choose j : K) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ', sub_mul, one_mul, coeff_sub, ih]
    cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

variable [CharZero K] {s : K}

theorem b_succ (s : K) (j : ℕ) : b s (j + 1) * (j + 1 : K) = (s + j) * b s j := by
  have hf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hj : (j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [b, b, ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem b_ne_zero (hs : Admissible s) (n : ℕ) : b s n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    exact (mul_ne_zero (hs n) ih) (by rw [← b_succ, h, zero_mul])

theorem natDegree_B (hs : Admissible s) (n : ℕ) : (B s n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by simp [coeff_B, hj.not_ge]
  · simp [coeff_B, b_ne_zero hs]

theorem leadingCoeff_B (hs : Admissible s) (n : ℕ) :
    (B s n).leadingCoeff = b s n := by
  simp [leadingCoeff, natDegree_B hs, coeff_B]

/-- The inhomogeneous differential equation for a truncated binomial series. -/
theorem differential_B (s : K) (n : ℕ) :
    (1 - X) * derivative (B s n) - C s * B s n = C (-(s+n) * b s n) * X ^ n := by
  ext j
  rw [sub_mul, one_mul, coeff_sub, coeff_sub, coeff_derivative, coeff_X_mul_deriv,
    coeff_C_mul, coeff_B, coeff_B, coeff_C_mul_X_pow]
  rcases lt_trichotomy j n with h | h | h
  · rw [if_pos (by omega), if_pos h.le, if_neg h.ne, b_succ]
    ring
  · subst j
    simp
    ring
  · simp [h.not_ge, h.ne', show ¬ j + 1 ≤ n by omega]

theorem eval_one_B (hs : Admissible s) (n : ℕ) :
    (B s n).eval 1 = b (s + 1) n := by
  have h := congrArg (eval 1) (differential_B s n)
  simp only [eval_sub, eval_one, eval_X, sub_self, eval_mul, zero_mul, eval_C, eval_pow,
    one_pow, mul_one, zero_sub, neg_mul, neg_inj] at h
  exact mul_left_cancel₀ (show s ≠ 0 by simpa using hs 0) (h.trans (b_shift s n).symm)

/-- The shift identity of Section 4. The coefficient multiplier `b (s+1) n` is `γₙ`. -/
theorem affine_B (hs : Admissible s) (n : ℕ) :
    (B s n).comp (1 - X) = C (b (s + 1) n) * T s n := by
  have h := congrArg (fun p : K[X] => p.comp (1 - X)) (differential_B s n)
  simp only [sub_comp, mul_comp, one_comp, X_comp, C_comp, pow_comp, sub_sub_cancel] at h
  have he : X * derivative ((B s n).comp (1 - X)) + C s * (B s n).comp (1 - X) =
      C ((s+n) * b s n) * (1 - X)^n := by
    rw [derivative_comp_one_sub_X]
    rw [neg_mul, map_neg, neg_mul] at h
    linear_combination -h
  ext j
  have hc := congrArg (fun p : K[X] => p.coeff j) he
  simp only [coeff_add, coeff_X_mul_deriv, coeff_C_mul, coeff_one_sub_pow] at hc
  rw [coeff_C_mul, coeff_T]
  apply mul_left_cancel₀ (hs j)
  rw [mul_left_comm (s + j) (b (s+1) n), mul_div_cancel₀ _ (hs j)]
  rw [← b_shift] at hc
  linear_combination hc

/-- Simultaneously treat the unscaled series and the central-binomial series. -/
def scaled (s t : K) (n : ℕ) : K[X] := (B s n).comp (C t * X)

omit [CharZero K] in
@[simp] theorem scaled_one (s : K) (n : ℕ) : scaled s 1 n = B s n := by
  simp [scaled]

omit [CharZero K] in
theorem coeff_scaled (s t : K) (n j : ℕ) :
    (scaled s t n).coeff j = if j ≤ n then b s j * t ^ j else 0 := by
  simp only [scaled, B, Polynomial.sum_comp, mul_comp, pow_comp, C_comp, X_comp, mul_pow,
    ← mul_assoc, ← map_pow C, ← map_mul C]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  simp

omit [CharZero K] in
@[simp] theorem eval_zero_scaled (s t : K) (n : ℕ) : (scaled s t n).eval 0 = 1 := by
  simp [scaled, eval_comp]

variable {t : K}

theorem natDegree_scaled (hs : Admissible s) (ht : t ≠ 0) (n : ℕ) :
    (scaled s t n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by simp [coeff_scaled, hj.not_ge]
  · simp [coeff_scaled, b_ne_zero hs, ht]

theorem leadingCoeff_scaled (hs : Admissible s) (ht : t ≠ 0) (n : ℕ) :
    (scaled s t n).leadingCoeff = b s n * t^n := by
  simp [leadingCoeff, natDegree_scaled hs ht, coeff_scaled]

theorem differential_scaled (s t : K) (n : ℕ) :
    (1 - C t * X) * derivative (scaled s t n) - C (s*t) * scaled s t n =
      C (-(s+n) * t * (b s n * t^n)) * X^n := by
  have h := congrArg (fun p : K[X] => p.comp (C t * X)) (differential_B s n)
  simp only [sub_comp, mul_comp, one_comp, X_comp, C_comp, pow_comp, mul_pow, map_mul,
    map_neg, neg_comp] at h
  rw [scaled, derivative_comp, derivative_mul, derivative_C, derivative_X]
  simp only [map_mul, map_neg, map_pow]
  linear_combination C t * h

theorem separable_scaled (hs : Admissible s) (ht : t ≠ 0) (n : ℕ) :
    (scaled s t n).Separable := by
  have hx : IsCoprime (scaled s t n) X := by
    apply IsCoprime.symm
    apply irreducible_X.coprime_iff_not_dvd.mpr
    simp [X_dvd_iff, coeff_zero_eq_eval_zero]
  let c := -(s+n) * t * (b s n * t^n)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (hs n)) ht)
    (mul_ne_zero (b_ne_zero hs n) (pow_ne_zero _ ht))
  have hunit : IsCoprime (scaled s t n) (C c) :=
    ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩
  have hd : IsCoprime (scaled s t n) (C (-(s+n) * t * (b s n * t^n)) * X^n) :=
    hunit.mul_right hx.pow_right
  rw [← differential_scaled, sub_eq_add_neg, ← neg_mul] at hd
  exact hd.of_add_mul_right_right.of_mul_right_right

theorem separable_B (hs : Admissible s) (n : ℕ) : (B s n).Separable := by
  simpa using separable_scaled hs one_ne_zero n

theorem admissible_half (K : Type*) [Field K] [CharZero K] :
    Admissible (1 / 2 : K) := by
  intro j h
  have h' : (2 : K) * (j : K) + 1 = 0 := by linear_combination 2 * h
  have h'' : 2 * j + 1 = 0 := by exact_mod_cast h'
  omega

/-- Duplication at the level of coefficients. -/
theorem centralBinom_eq_b (K : Type*) [Field K] [CharZero K] (j : ℕ) :
    (j.centralBinom : K) = b (1 / 2 : K) j * 4^j := by
  induction j with
  | zero => simp [Nat.centralBinom]
  | succ j ih =>
    have hj : (j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h : (j + 1 : K) * ((j+1).centralBinom : K) =
        2 * (2 * j + 1 : K) * (j.centralBinom : K) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    apply mul_left_cancel₀ hj
    rw [h, ih, pow_succ]
    linear_combination -4 * (4 : K)^j * b_succ (1/2 : K) j

theorem central_eq_scaled (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    central K n = scaled (1/2) 4 n := by
  ext j
  simp [central, finsetSum_coeff, coeff_scaled]
  rw [centralBinom_eq_b, one_div]

theorem natDegree_central (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (central K n).natDegree = n := by
  rw [central_eq_scaled, natDegree_scaled (admissible_half K) (by norm_num)]

theorem separable_central (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (central K n).Separable := by
  rw [central_eq_scaled]
  exact separable_scaled (admissible_half K) (by norm_num) n

end TaylorGalois.Binomial
