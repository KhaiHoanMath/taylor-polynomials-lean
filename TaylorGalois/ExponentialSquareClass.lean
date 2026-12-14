import TaylorGalois.ReciprocalPlaces
import Mathlib.NumberTheory.Bertrand

/-!
# The square class of exponential-section discriminants over number fields

The monic exponential section has discriminant
`(-1)^(n*(n-1)/2) * (n!)^n`. In odd degree, a Bertrand prime above `n/2`
has odd valuation and remains an obstruction over every number field
unramified above that bound. In even degree the square class is determined
by the degree modulo four and the square class of minus one.
-/

namespace TaylorGalois.Exponential
open Reciprocal

def squareClass (n : ℕ) : ℚ := (-1 : ℚ)^(n*(n-1)/2) * (n.factorial : ℚ)^n

theorem squareClass_ne_zero (n : ℕ) : squareClass n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero n))

theorem squareClass_cast (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (squareClass n : K) = (-1 : K)^(n*(n-1)/2) * (n.factorial : K)^n := by
  simp [squareClass]

theorem square_mul_sq_iff {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) :
    IsSquare (a * b^2) ↔ IsSquare a := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x/b, ?_⟩
    apply (mul_right_cancel₀ (pow_ne_zero 2 hb))
    calc
      a * b^2 = x*x := hx
      _ = (x/b * (x/b)) * b^2 := by field_simp
  · intro h
    exact h.mul (IsSquare.sq b)

theorem isSquare_mul_iff_of_square {K : Type*} [Field K] {a b : K}
    (hb : b ≠ 0) (hs : IsSquare b) : IsSquare (a*b) ↔ IsSquare a := by
  obtain ⟨x, hx⟩ := hs
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx; exact hb hx
  rw [hx, ← pow_two]
  exact square_mul_sq_iff hx0

theorem factorial_val_one {p n : ℕ} (hp : p.Prime) (hl : p ≤ n) (hu : n < 2*p) :
    padicValNat p n.factorial = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : n/p=1 := Nat.div_eq_of_lt_le (by simpa using hl) (by simpa using hu)
  rw [← padicValNat_mul_div_factorial n, hd]
  simpa using (padicValNat_factorial_mul (p := p) 1)

theorem squareClass_val {p n : ℕ} (hp : p.Prime) (hl : p ≤ n) (hu : n < 2*p) :
    padicValRat p (squareClass n) = n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [squareClass, padicValRat.mul (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero n))]
  simp only [padicValRat.pow, padicValRat.neg, padicValRat.one,
    padicValRat.of_nat, factorial_val_one hp hl hu, mul_zero, mul_one, zero_add,
    Nat.cast_one]

theorem squareClass_odd_nonsquare (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (hu : UnramifiedAbove K (n/2)) :
    ¬ IsSquare (squareClass n : K) := by
  obtain ⟨p, hp, hl, hh⟩ := Nat.bertrand (n/2) (by omega)
  obtain ⟨v, hv⟩ := exists_order K hp (hu p hp hl)
  rintro ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, zero_mul] at hz
    exact (Rat.cast_ne_zero.mpr (squareClass_ne_zero n)) hz
  have hval := congrArg v.val hz
  rw [hv _ (squareClass_ne_zero n), v.mul hz0 hz0,
    squareClass_val hp (by omega) (by omega)] at hval
  obtain ⟨a, ha⟩ := ho
  omega

theorem signExponent_even_of_mod_four_zero {n : ℕ} (hn : n%4=0) :
    Even (n*(n-1)/2) := by
  have hprod : (n*(n-1))%4=0 := by simp [Nat.mul_mod, hn]
  apply Nat.even_iff.mpr
  omega

theorem signExponent_odd_of_mod_four_two {n : ℕ} (hn : n%4=2) :
    Odd (n*(n-1)/2) := by
  have hpred : (n-1)%4=1 := by omega
  have hprod : (n*(n-1))%4=2 := by norm_num [Nat.mul_mod, hn, hpred]
  apply Nat.odd_iff.mpr
  omega

theorem squareClass_mod_four_zero (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : n%4=0) : IsSquare (squareClass n : K) := by
  rw [squareClass_cast, (signExponent_even_of_mod_four_zero hn).neg_one_pow, one_mul]
  exact (Nat.even_iff.mpr (by omega : n%2=0)).isSquare_pow _

theorem squareClass_mod_four_two (K : Type*) [Field K] [CharZero K]
    {n : ℕ} (hn : n%4=2) :
    IsSquare (squareClass n : K) ↔ IsSquare (-1 : K) := by
  rw [squareClass_cast, (signExponent_odd_of_mod_four_two hn).neg_one_pow]
  exact isSquare_mul_iff_of_square
    (pow_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero n))
    ((Nat.even_iff.mpr (by omega : n%2=0)).isSquare_pow _)

/-- Exact square classification beyond the ramification cutoff. -/
theorem squareClass_isSquare_iff (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) (hu : UnramifiedAbove K (n/2)) :
    IsSquare (squareClass n : K) ↔ n%4=0 ∨ (n%4=2 ∧ IsSquare (-1 : K)) := by
  rcases Nat.even_or_odd n with he | ho
  · have hn2 := Nat.even_iff.mp he
    have hcases : n%4=0 ∨ n%4=2 := by omega
    rcases hcases with h0 | h2
    · simp [h0, squareClass_mod_four_zero K h0]
    · simp [h2, squareClass_mod_four_two K h2]
  · have hn2 := Nat.odd_iff.mp ho
    have h0 : n%4 ≠ 0 := by omega
    have h2 : n%4 ≠ 2 := by omega
    simp [h0, h2, squareClass_odd_nonsquare K hn ho hu]

end TaylorGalois.Exponential
