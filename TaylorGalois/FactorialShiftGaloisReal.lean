import TaylorGalois.FactorialShiftGaloisPolynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Real roots of shifted exponential sections

The even sections are strictly positive. Multiplication by `X^s` turns
incrementing the shift into antidifferentiation; Rolle's theorem then
preserves the upper bound of one real root in odd degree.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Finset Set
open scoped Classical BigOperators

def shiftedExpReal (s n : ℕ) : ℝ[X] :=
  (shiftedExpSection s n).map (algebraMap ℚ ℝ)

theorem shiftedExpReal_coeff (s n j : ℕ) :
    (shiftedExpReal s n).coeff j =
      if j ≤ n then ((j+s).factorial : ℝ)⁻¹ else 0 := by
  simp only [shiftedExpReal, shiftedExpSection, coeff_map, sectionPoly_coeff,
    one_mul, Int.cast_one, one_div]
  split_ifs <;> simp

theorem shiftedExpReal_eval (s n : ℕ) (x : ℝ) :
    (shiftedExpReal s n).eval x =
      ∑ j ∈ range (n+1), x^j / ((j+s).factorial : ℝ) := by
  simp [shiftedExpReal, shiftedExpSection, sectionPoly,
    div_eq_mul_inv, mul_comm]

theorem shiftedExpReal_ne_zero (s n : ℕ) : shiftedExpReal s n ≠ 0 := by
  intro h
  have := congrArg (fun f : ℝ[X] => f.coeff 0) h
  simp [shiftedExpReal_coeff, Nat.factorial_ne_zero] at this

private theorem exp_iteratedDeriv (n : ℕ) (x : ℝ) :
    iteratedDeriv n Real.exp x = Real.exp x := by
  simpa using congrFun (iteratedDeriv_exp_const_mul n 1) x

private theorem exp_taylor_zero (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    taylorWithinEval Real.exp n (uIcc 0 x) 0 x = (shiftedExpReal 0 n).eval x := by
  rw [taylor_within_apply, shiftedExpReal_eval]
  apply sum_congr rfl
  intro j hj
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_uIcc (Ne.symm hx)) Real.contDiff_exp.contDiffAt (left_mem_uIcc)]
  simp [exp_iteratedDeriv, div_eq_mul_inv, mul_comm]

theorem shiftedExpReal_zero_even_pos {n : ℕ} (hn : Even n) (x : ℝ) :
    0 < (shiftedExpReal 0 n).eval x := by
  by_cases hx : 0 ≤ x
  · rw [shiftedExpReal_eval]
    apply sum_pos'
    · intro j hj
      exact div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _)
    · exact ⟨0, by simp, by norm_num⟩
  · have hx' : x < 0 := lt_of_not_ge hx
    obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := Real.exp) (n := n) (x₀ := 0) (x := x)
      (ne_of_gt hx') Real.contDiff_exp.contDiffOn
    rw [exp_taylor_zero n (ne_of_lt hx'), exp_iteratedDeriv, sub_zero] at he
    have hp : x^(n+1) < 0 := (hn.add_odd (by decide : Odd 1)).pow_neg hx'
    have hh : Real.exp x - (shiftedExpReal 0 n).eval x < 0 := by
      rw [he]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos y) hp)
        (by positivity)
    linarith [Real.exp_pos x]

def weightedShiftedExpReal (s n : ℕ) : ℝ[X] := X^s * shiftedExpReal s n

theorem weightedShiftedExpReal_derivative (s n : ℕ) :
    (weightedShiftedExpReal (s+1) n).derivative = weightedShiftedExpReal s n := by
  ext j
  simp only [weightedShiftedExpReal, coeff_derivative, coeff_X_pow_mul']
  by_cases hs : s ≤ j
  · rw [if_pos (by omega : s+1 ≤ j+1), if_pos hs]
    have he : j+1-(s+1)=j-s := by omega
    rw [he, shiftedExpReal_coeff, shiftedExpReal_coeff]
    by_cases hj : j-s ≤ n
    · rw [if_pos hj, if_pos hj]
      have ha : j-s+(s+1)=j+1 := by omega
      have hb : j-s+s=j := by omega
      rw [ha,hb,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      field_simp
    · rw [if_neg hj,if_neg hj,zero_mul]
  · rw [if_neg (by omega : ¬s+1 ≤ j+1),if_neg hs,zero_mul]

theorem weightedShiftedExpReal_roots_card (s n : ℕ) :
    (weightedShiftedExpReal s n).roots.card = s + (shiftedExpReal s n).roots.card := by
  rw [weightedShiftedExpReal, roots_mul
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (shiftedExpReal_ne_zero s n)),
    roots_X_pow, Multiset.card_add]
  simp

theorem shiftedExpReal_roots_card_shift_le (s n : ℕ) :
    (shiftedExpReal (s+1) n).roots.card ≤ (shiftedExpReal s n).roots.card := by
  have h := (weightedShiftedExpReal (s+1) n).card_roots_le_derivative
  rw [weightedShiftedExpReal_derivative, weightedShiftedExpReal_roots_card,
    weightedShiftedExpReal_roots_card] at h
  omega

theorem shiftedExpReal_derivative_zero_shift (n : ℕ) :
    (shiftedExpReal 0 (n+1)).derivative = shiftedExpReal 0 n := by
  ext j
  rw [coeff_derivative, shiftedExpReal_coeff, shiftedExpReal_coeff]
  by_cases hj : j ≤ n
  · rw [if_pos (by omega), if_pos hj]
    simp only [add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  · rw [if_neg (by omega), if_neg hj, zero_mul]

theorem shiftedExpReal_roots_even (s : ℕ) {n : ℕ} (hn : Even n) :
    (shiftedExpReal s n).roots = 0 := by
  have hbase : (shiftedExpReal 0 n).roots = 0 := by
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro x hx
    have hroot := (mem_roots (shiftedExpReal_ne_zero 0 n)).mp hx
    exact (shiftedExpReal_zero_even_pos hn x).ne' hroot
  apply Multiset.card_eq_zero.mp
  induction s with
  | zero => simp [hbase]
  | succ s ih =>
    have h := shiftedExpReal_roots_card_shift_le s n
    omega

theorem shiftedExpReal_roots_odd_le (s : ℕ) {n : ℕ} (hn : Odd n) :
    (shiftedExpReal s n).roots.card ≤ 1 := by
  have hbase : (shiftedExpReal 0 n).roots.card ≤ 1 := by
    have hpos : 0 < n := hn.pos
    have hpred : Even (n-1) := by
      obtain ⟨k,hk⟩ := hn
      exact ⟨k,by omega⟩
    have h := (shiftedExpReal 0 n).card_roots_le_derivative
    have he : n-1+1=n := Nat.sub_add_cancel hpos
    rw [←he, shiftedExpReal_derivative_zero_shift, shiftedExpReal_roots_even 0 hpred] at h
    simpa only [he, Multiset.card_zero, zero_add] using h
  induction s with
  | zero => exact hbase
  | succ s ih => exact (shiftedExpReal_roots_card_shift_le s n).trans ih

end TaylorGalois.Mittag
