import TaylorGalois.CatalanCoefficients
import Mathlib.Data.Nat.Prime.Int

/-!
# Two arithmetic ingredients of the block argument

The first lemma detects congruent conjugates at a prime of valuation one.
The second converts three trace congruences into a global equality.
-/

namespace TaylorGalois.Catalan

/-- If `a=U+V`, `b=UV`, `w=(U-V)(C-D)` and `z=(C-D)²`, the relation
`w²=(a²-4b)z` shows that a prime dividing both constants `U,V` forces
the other conjugates `C,D` to coincide in the residue field. -/
theorem cross_dvd {p : ℕ} (hp : p.Prime) (h4 : 4 < p)
    {a b w z : ℤ} (ha : (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b)
    (hb2 : ¬ (p : ℤ)^2 ∣ b) (hw : (p : ℤ) ∣ w)
    (he : w^2 = (a^2 - 4*b) * z) : (p : ℤ) ∣ z := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hd : (p : ℤ)^2 ∣ (4 * b) * z := by
    rw [show (4*b) * z = a^2 * z - w^2 by rw [he]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha 2) z)
      (pow_dvd_pow_of_dvd hw 2)
  obtain ⟨t, ht⟩ := hb
  have ht' : ¬ (p : ℤ) ∣ t := by
    intro h
    apply hb2
    rw [ht, sq]
    exact mul_dvd_mul_left _ h
  rw [ht, sq, show 4 * ((p : ℤ) * t) * z = (p : ℤ) * (4 * t * z) by ring,
    mul_dvd_mul_iff_left hp'.ne_zero] at hd
  have hfour : ¬ (p : ℤ) ∣ 4 := by
    simpa only [Int.natCast_dvd_ofNat] using Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) h4
  exact (hp'.dvd_or_dvd hd).resolve_left fun h ↦
    (hp'.dvd_or_dvd h).elim hfour ht'

/-- The valuation-one assertion in divisibility form over the integers. -/
theorem c_dvd_once {p n : ℕ} (hp : p.Prime) (hn : n+1 < p) (hu : p ≤ 2*n) :
    (p : ℤ) ∣ (c n : ℤ) ∧ ¬ (p : ℤ)^2 ∣ (c n : ℤ) := by
  have hv := valuation hp hn
  rw [if_neg (not_lt.mpr hu)] at hv
  have hv' := hp.pow_dvd_iff_le_factorization (c_pos n).ne' (k := 1)
  rw [hv, pow_one] at hv'
  constructor
  · exact Int.natCast_dvd_natCast.mpr (hv'.mpr le_rfl)
  · rw [← Nat.cast_pow, Int.natCast_dvd_natCast, hp.pow_dvd_iff_le_factorization (c_pos n).ne',
      hv]
    decide

/-- Three primes already exceed the worst possible size of
`T + n(n+1)`, where `T` is the product of the two block traces. -/
theorem force_product {p q r n : ℕ} (hn : 24 ≤ n) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (h₁ : n+1 < p) (h₂ : p < q) (h₃ : q < r)
    {T : ℤ} (hT : T.natAbs < 4*n^2)
    (hP : (p : ℤ) ∣ T + n*(n+1)) (hQ : (q : ℤ) ∣ T + n*(n+1))
    (hR : (r : ℤ) ∣ T + n*(n+1)) : T = -(n : ℤ)*(n+1) := by
  have hpq := (Nat.coprime_primes hp hq).mpr h₂.ne
  have hpr := (Nat.coprime_primes hp hr).mpr (h₂.trans h₃).ne
  have hqr := (Nat.coprime_primes hq hr).mpr h₃.ne
  have hd : p*q*r ∣ (T + n*(n+1)).natAbs :=
    (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
      (hpq.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hP) (Int.natCast_dvd.mp hQ))
      (Int.natCast_dvd.mp hR)
  have hb : (T + n*(n+1)).natAbs < p*q*r := calc
    _ ≤ T.natAbs + n*(n+1) := by
      have ha := Int.natAbs_add_le T ((n : ℤ)*(n+1))
      rw [Int.natAbs_mul, ← Nat.cast_add_one, Int.natAbs_natCast, Int.natAbs_natCast] at ha
      exact ha
    _ < (n+1)*(n+1)*(n+1) := by nlinarith [Nat.mul_le_mul_right (n*n) hn]
    _ ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul h₁.le (by omega)) (by omega)
  have he : T + n*(n+1) = 0 := by
    by_contra h
    exact (not_le.mpr hb) (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd)
  linear_combination he

end TaylorGalois.Catalan
