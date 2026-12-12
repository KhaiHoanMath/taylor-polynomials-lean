import TaylorGalois.ReciprocalNumberField

/-!
# From arithmetic-progression primes to irreducibility

Only two primes from the interval of §4 are needed for this implication.
The inequalities are written with denominators cleared. The analytic
prime-count estimates themselves are separate inputs.
-/

open Polynomial
namespace TaylorGalois.Reciprocal

/-- The congruence modulo b and interval inequalities for a selected
prime. The paper imposes stronger congruences for its group-theoretic
and discriminant arguments. -/
structure IntervalPrime (a : ℤ) (b c n p : ℕ) : Prop where
  prime : p.Prime
  residue : (b : ℤ) ∣ (c : ℤ) * p - a
  lower : 6*b*n < 8*c*p
  upper : 8*c*p ≤ 7*b*n

variable {a : ℤ} {b c n p q C : ℕ}

theorem IntervalPrime.index (w : IntervalPrime a b c n p)
    (hb : 2 ≤ b) (hc : 0 < c) (hr : 3*c ≤ 2*b)
    (ha : 100*a.natAbs ≤ n) (hbn : b ≤ n) (hC : 100*C ≤ n) :
    n+C < p ∧ ∃ j : ℕ, Witness a b n p j ∧ a + (b : ℤ)*j = (c : ℤ)*p ∧
      7*n < 10*j ∧ 10*j < 9*n := by
  have h₁ : 9*n < 8*p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le c)
    have h₂ := Nat.mul_le_mul_right n hr
    nlinarith [w.lower]
  have hp : n + C < p := by omega
  have hbp : b < p := by omega
  have hcp : c < p := by omega
  have h₀ : (0 : ℤ) < n := by omega
  obtain ⟨z, hz⟩ := w.residue
  have hl : (6 : ℤ)*b*n < 8*c*p := by exact_mod_cast w.lower
  have ht : (8 : ℤ)*c*p ≤ 7*b*n := by exact_mod_cast w.upper
  have hbn' : (2 : ℤ)*n ≤ (b : ℤ)*n := by exact_mod_cast Nat.mul_le_mul_right n hb
  have haLower : -(n : ℤ) ≤ 100*a := by omega
  have haUpper : 100*a ≤ (n : ℤ) := by omega
  have hpos : (0 : ℤ) < b := by omega
  have hlow : (7 : ℤ)*n < 10*z := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith
  have hhigh : (10 : ℤ)*z < 9*n := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith
  have hzn : (0 : ℤ) ≤ z := by omega
  let j := z.toNat
  have hj : (j : ℤ) = z := Int.toNat_of_nonneg hzn
  have e : a + (b : ℤ)*j = (c : ℤ)*p := by rw [hj]; linarith
  refine ⟨hp, j, ?_, e, by omega, by omega⟩
  refine ⟨w.prime, by omega, ?_, by omega, by omega, (c : ℤ), ?_, e⟩
  · exact mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt (by omega) hbp)
  · exact mt Int.natCast_dvd_natCast.mp (Nat.not_dvd_of_pos_of_lt hc hcp)

/-- Theorem B's irreducibility conclusion under only the two-prime
existence part of the analytic estimate. -/
theorem irreducible_of_interval (K : Type*) [Field K] [NumberField K]
    (wp : IntervalPrime a b c n p) (wq : IntervalPrime a b c n q) (hpq : p ≠ q)
    (hb : 2 ≤ b) (hc : 0 < c) (hr : 3*c ≤ 2*b)
    (ha : 100*a.natAbs ≤ n) (hbn : b ≤ n) (hC : 100*C ≤ n)
    (hK : UnramifiedAbove K n) (u : ℕ → ℚ) (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ l : ℕ, l.Prime → n+C < l → ∀ i ≤ n, padicValRat l (u i) = 0) :
    Irreducible ((row a b n u).map (Rat.castHom K)) := by
  obtain ⟨hp, j, w₁, e₁, hj, _⟩ := wp.index hb hc hr ha hbn hC
  obtain ⟨hq, k, w₂, e₂, hk, _⟩ := wq.index hb hc hr ha hbn hC
  have hne : j ≠ k := by
    intro e
    subst k
    have he : (p : ℤ) = q := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hc.ne') (e₁.symm.trans e₂)
    exact hpq (by exact_mod_cast he)
  exact row_irreducible_field K w₁ w₂ hne (by omega) (hK p wp.prime w₁.large)
    (hK q wq.prime w₂.large) hu (hv p wp.prime hp) (hv q wq.prime hq)

end TaylorGalois.Reciprocal
