import TaylorGalois.PolylogSections

/-!
# Clearing the odd denominators in the logarithm section

Write J = 4d for the largest power of two below n. A single odd
square D clears the residual denominators of J/i. Modulo eight
only the coefficients at d, 2d, ..., 7d can survive.
-/

namespace TaylorGalois.Polylog.Two
open Finset

variable {n d D : ℕ}

/-- Conditions on the degree and the dyadic scale. -/
structure Window (n d : ℕ) : Prop where
  power : ∃ a : ℕ, d = 2^(a+1)
  lower : 4*d < n
  upper : n < 8*d

theorem Window.pos (w : Window n d) : 0 < d := by have := w.upper;omega

theorem odd_square (m : ℕ) (hm : Odd m) : m^2 % 8 = 1 := by
  rw [Nat.odd_iff] at hm
  rw [pow_two,Nat.mul_mod]
  have h : m%8 = 1 ∨ m%8 = 3 ∨ m%8 = 5 ∨ m%8 = 7 := by omega
  rcases h with h|h|h|h <;> rw [h]

structure Denom (n D : ℕ) : Prop where
  unit : D%8 = 1
  dvd : ∀ r ≤ n, Odd r → r ∣ D

theorem exists_denom (n : ℕ) : ∃ D, Denom n D := by
  let t := ∏ j ∈ range (n+1), (2*j+1)
  have ht : Odd t := by
    unfold t
    generalize range (n+1) = S
    induction S using Finset.induction_on with
    | empty => rw [prod_empty];exact odd_one
    | insert j s hj ih =>
      rw [prod_insert hj]
      exact Odd.mul ⟨j,rfl⟩ ih
  refine ⟨t^2,odd_square t ht,?_⟩
  rintro _ hr ⟨j,rfl⟩
  exact dvd_pow (Finset.dvd_prod_of_mem (fun j => 2*j+1) (mem_range.mpr (by omega : j<n+1)))
    (by decide : 2 ≠ 0)

/-- Coefficients of D J times the weight-one section. -/
def coeff (D d i : ℕ) := if i=0 then D*(4*d) else D*(4*d)/i

/-- The entries 2 and 6 retain the denominator classes modulo four.
All entries arising from odd multiples of d are congruent to 4. -/
def pattern (d i : ℕ) : ℕ :=
  (if i=d then 4 else 0) + (if i=2*d then 2 else 0) +
  (if i=3*d then 4 else 0) + (if i=4*d then 1 else 0) +
  (if i=5*d then 4 else 0) + (if i=6*d then 6 else 0) +
  (if i=7*d then 4 else 0)

variable (w : Window n d) (u : Denom n D)
include w u

theorem coeff_eq {i : ℕ} (hi : i ≤ n) (h₀ : i ≠ 0) :
    coeff D d i * i = D*(4*d) := by
  rw [coeff,if_neg h₀]
  apply Nat.div_mul_cancel
  obtain ⟨a,ha⟩ := w.power
  obtain ⟨b,r,hr,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h₀
  have hr' : r ≤ n := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) (dvd_mul_left r (2^b))).trans hi
  have hb : b ≤ a+3 := by
    have hv := Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) (dvd_mul_right (2^b) r)
    have hn := w.upper
    rw [ha] at hn
    have hlt : 2^b < 2^((a+1)+3) := by rw [pow_add];omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hlt)
  rw [mul_comm (2^b)]
  apply Nat.mul_dvd_mul (u.dvd r hr' hr)
  rw [ha,show 4*2^(a+1) = 2^(a+3) by rw [show a+3=a+1+2 by omega,pow_add];ring]
  exact pow_dvd_pow _ hb

private theorem coeff_zero_mod {i : ℕ} (hi : i ≤ n) (h₀ : i ≠ 0) (h : ¬ d ∣ i) :
    coeff D d i % 8 = 0 := by
  obtain ⟨a,ha⟩ := w.power
  obtain ⟨b,r,hr,rfl⟩ := Nat.exists_eq_two_pow_mul_odd h₀
  have hr' : r ≤ n := (Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) (dvd_mul_left r (2^b))).trans hi
  have hb : b ≤ a := by
    by_contra! ht
    exact h (by rw [ha];exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _)
  have hdiv : 8*(2^b*r) ∣ D*(4*d) := by
    rw [← mul_assoc,mul_comm (8*2^b)]
    apply Nat.mul_dvd_mul (u.dvd r hr' hr)
    rw [ha,show 8*2^b = 2^(b+3) by rw [pow_add];ring,
      show 4*2^(a+1) = 2^(a+3) by rw [show a+3=a+1+2 by omega,pow_add];ring]
    exact pow_dvd_pow _ (by omega)
  rw [← coeff_eq w u hi h₀] at hdiv
  exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero h₀)) hdiv)

theorem coeff_mod {i : ℕ} (hi : i ≤ n) : coeff D d i % 8 = pattern d i := by
  have hd := w.pos
  by_cases h₀ : i=0
  · obtain ⟨a,ha⟩ := w.power
    rw [h₀,coeff,if_pos rfl,show D*(4*d) = D*2^a*8 by rw [ha,pow_succ];ring,
      Nat.mul_mod_left]
    unfold pattern
    split_ifs <;> omega
  by_cases h : d ∣ i
  · obtain ⟨r,rfl⟩ := h
    have he := coeff_eq w u hi h₀
    have he' : coeff D d (d*r)*r = D*4 := by
      apply Nat.eq_of_mul_eq_mul_right hd
      rw [mul_assoc,mul_comm r d,he,mul_assoc]
    have h₈ : r < 8 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=d)
      rw [mul_comm d 8]
      exact hi.trans_lt w.upper
    have hu := u.unit
    have hr : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by
      have : r ≠ 0 := right_ne_zero_of_mul h₀
      omega
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (disch := omega) only [pattern,if_pos,if_neg] <;> omega
  have hp : pattern d i = 0 := by
    have h' (r : ℕ) : i ≠ r*d := fun he => h (he ▸ dvd_mul_left d r)
    simp [pattern,h' 2,h' 3,h' 4,h' 5,h' 6,h' 7,show i ≠ d by simpa using h' 1]
  rw [hp]
  exact coeff_zero_mod w u hi h₀ h

end TaylorGalois.Polylog.Two
