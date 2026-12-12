import TaylorGalois.CountFieldTwoRoots
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The modulo-four conditions for a rational parameter

The numerator has the form `±d t²` with `d` positive and squarefree.
Even denominators are incompatible with the negative sign. For an odd
denominator the negative congruence is soluble modulo four if and only
if the 2-adic valuation of the numerator is zero or odd.
-/

open Finset
namespace TaylorGalois.Binomial.CountField

variable {d t b : ℕ}

private def four (d z : ZMod 4) : ℕ :=
  ((univ : Finset (ZMod 4)).filter (fun x => d*x^2 = z)).card

private theorem four_eq (d : ℕ) (z : ℤ) : num 4 d z = four d z := num_eq_card _ _

private theorem nz_four (hd : Squarefree d) : (d:ZMod 4) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact (Nat.squarefree_iff_prime_squarefree.mp hd) 2 Nat.prime_two

private theorem four_zero : (4:ZMod 4) = 0 := by decide

private theorem even_sq (h : Even t) : (t:ZMod 4)^2 = 0 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  push_cast
  linear_combination (k:ZMod 4)^2 * four_zero

private theorem odd_sq (h : Odd t) : (t:ZMod 4)^2 = 1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  push_cast
  linear_combination ((k:ZMod 4)^2+k) * four_zero

private theorem even_twice (h : Even t) : 2*(t:ZMod 4) = 0 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  push_cast
  linear_combination (k:ZMod 4) * four_zero

private theorem odd_twice (h : Odd t) : 2*(t:ZMod 4) = 2 := by
  obtain ⟨k,hk⟩ := h
  rw [hk]
  push_cast
  linear_combination (k:ZMod 4) * four_zero

theorem num_four_pos (hd : Squarefree d) (t : ℕ) : num 4 d ((d:ℤ)*t^2) = 2 := by
  have h : ∀ D T : ZMod 4, D ≠ 0 → four D (D*T^2) = 2 := by decide
  rw [four_eq]
  push_cast
  exact h _ _ (nz_four hd)

theorem num_four_neg_odd (hd : Squarefree d) (hb : Odd b) (t : ℕ) :
    num 4 d (2*(b:ℤ)-(d:ℤ)*t^2) = if Even d ∨ Odd t then 2 else 0 := by
  rw [four_eq]
  push_cast
  rw [odd_twice hb]
  rcases Nat.even_or_odd t with he | ho
  · rw [even_sq he,mul_zero,sub_zero]
    have h : ∀ D : ZMod 4, D ≠ 0 → four D 2 = if D^2 = 0 then 2 else 0 := by decide
    rw [h _ (nz_four hd)]
    rcases Nat.even_or_odd d with hd'|hd'
    · rw [even_sq hd',if_pos rfl,if_pos (Or.inl hd')]
    · rw [odd_sq hd',if_neg (by decide : (1:ZMod 4) ≠ 0),if_neg]
      exact not_or.mpr ⟨Nat.not_even_iff_odd.mpr hd',Nat.not_odd_iff_even.mpr he⟩
  · rw [odd_sq ho,mul_one,if_pos (Or.inr ho)]
    exact (show ∀ D : ZMod 4, D ≠ 0 → four D (2-D) = 2 by decide) _ (nz_four hd)

theorem num_four_neg_even (hd : Odd d) (hb : Even b) (ht : Odd t) :
    num 4 d (2*(b:ℤ)-(d:ℤ)*t^2) = 0 := by
  rw [four_eq]
  push_cast
  rw [even_twice hb,odd_sq ht,mul_one,zero_sub]
  exact (show ∀ D : ZMod 4, D^2 = 1 → four D (-D) = 0 by decide) _ (odd_sq hd)

theorem two_adic_iff (hd : Squarefree d) (ht : 0 < t) :
    (padicValNat 2 (d*t^2) = 0 ∨ Odd (padicValNat 2 (d*t^2))) ↔ Even d ∨ Odd t := by
  rw [padicValNat.mul hd.ne_zero (pow_ne_zero _ ht.ne'),padicValNat.pow]
  have h1 : padicValNat 2 d ≤ 1 := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact hd.natFactorization_le_one _
  have hv (x : ℕ) (hx : x ≠ 0) : 1 ≤ padicValNat 2 x ↔ Even x := by
    rw [← Nat.factorization_def _ Nat.prime_two,← Nat.prime_two.dvd_iff_one_le_factorization hx,
      even_iff_two_dvd]
  rw [← hv d hd.ne_zero,← Nat.not_even_iff_odd (n := t),← hv t ht.ne',Nat.odd_iff]
  omega

end TaylorGalois.Binomial.CountField
