import TaylorGalois.CatalanBlocks
import TaylorGalois.CatalanArithmetic

/-!
# A local obstruction to two conjugate blocks

This proof of the local trace congruence in §5 avoids choosing an inertia
generator or lifting Frobenius. Write `U,V` for the constant coefficients of
the two block polynomials and `C,D` for any pair of corresponding coefficients.
All four expressions
`a = U + V`, `b = UV`, `w = (U - V)(C - D)` and `z = (C - D)²`
are rational integers, by invariance under simultaneous exchange.

Suppose `U` and `V` both vanish modulo a prime above `p`. Then `p ∣ a` and
`p ∣ w`, while `p` divides `b = c n` exactly once. The identity
`w² = (a² - 4b)z` implies `p ∣ z`. Thus every pair of coefficients agrees
after reduction. This would make the reduced polynomial a square, impossible
since its squarefree divisor `Q k` has degree greater than `n/2`.

Consequently one constant vanishes and the other is nonzero. Say `V = 0`
after reduction. If the block traces are `A,B`, the invariant `AU + BV`
reduces to `AU`, and `U + V` reduces to `U`. Their ratio shows that the
reduction of `A` lies in the prime field. The Frobenius identity on the unit
roots then gives `A = n`, and `A + B = -1` gives `AB = -n(n+1)` modulo `p`.
-/

namespace TaylorGalois.Catalan

noncomputable section

open Polynomial

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The integral invariants needed from a Galois action preserving the
unordered pair of blocks. They are derived from this action separately. -/
structure Invariants (x y : ι → R) : Prop where
  constants : ∃ a : ℤ, (a : R) = (block x).coeff 0 + (block y).coeff 0
  aligned : ∃ b : ℤ, (b : R) = tr x * (block x).coeff 0 + tr y * (block y).coeff 0
  cross : ∀ j : ℕ, ∃ w : ℤ, (w : R) = ((block x).coeff 0 - (block y).coeff 0) *
    ((block x).coeff j - (block y).coeff j)
  squares : ∀ j : ℕ, ∃ z : ℤ, (z : R) = ((block x).coeff j - (block y).coeff j)^2

variable [CharZero R] {K : Type*} [Field K] {p n : ℕ} [CharP K p] [Fact p.Prime]

/-- At most one of the two constant coefficients may reduce to zero. -/
theorem not_both_zero (f : R →+* K) (hn : n+1 < p) (hu : p ≤ 2*n)
    (h4 : 4 < p) (hcard : 2 * Fintype.card ι = n) {x y : ι → R}
    (h : Q R n = block x * block y) (inv : Invariants x y)
    (hx : f ((block x).coeff 0) = 0) (hy : f ((block y).coeff 0) = 0) : False := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hc := constant_mul h
  obtain ⟨a, ha⟩ := inv.constants
  have ha' : (p : ℤ) ∣ a := by
    rw [← CharP.intCast_eq_zero_iff K p, ← map_intCast f, ha, map_add, hx, hy, zero_add]
  obtain ⟨hd, hd'⟩ := c_dvd_once hp hn hu
  have he : (block x).map f = (block y).map f := by
    ext j
    rw [coeff_map, coeff_map]
    obtain ⟨w, hw⟩ := inv.cross j
    obtain ⟨z, hz⟩ := inv.squares j
    have hw' : (p : ℤ) ∣ w := by
      rw [← CharP.intCast_eq_zero_iff K p, ← map_intCast f, hw, map_mul, map_sub, hx, hy,
        sub_self, zero_mul]
    have hz' : (p : ℤ) ∣ z := by
      apply cross_dvd hp h4 ha' hd hd' hw'
      apply Int.cast_injective (α := R)
      push_cast
      rw [ha, hw, hz, ← hc]
      ring
    rw [← CharP.intCast_eq_zero_iff K p, ← map_intCast f, hz, map_pow, map_sub] at hz'
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz')
  have hm := congrArg (Polynomial.map f) h
  rw [map_Q, Polynomial.map_mul, ← he, map_block] at hm
  exact not_square_block hk hn hu hcard (f ∘ x) hm

omit [CharZero R] in
/-- A nonvanishing block constant and the matching trace-constant sum
determine that block's trace over the prime field. -/
theorem trace_of_nonzero (f : R →+* K) (hn : n+1 < p) (hu : p ≤ 2*n)
    (h4 : 4 < p) (hcard : 2 * Fintype.card ι = n) {x y : ι → R}
    (h : Q R n = block x * block y) (hx : f ((block x).coeff 0) ≠ 0)
    (hy : f ((block y).coeff 0) = 0)
    {a b : ℤ} (ha : (a : R) = (block x).coeff 0 + (block y).coeff 0)
    (hb : (b : R) = tr x * (block x).coeff 0 + tr y * (block y).coeff 0) :
    f (tr x) = (n : K) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have ha' := congrArg f ha
  rw [map_intCast, map_add, hy, add_zero] at ha'
  have hb' := congrArg f hb
  rw [map_intCast, map_add, map_mul, map_mul, hy, mul_zero, add_zero, ← ha'] at hb'
  have hf : (f (tr x))^p = f (tr x) := by
    apply mul_right_cancel₀ (show (a : K) ≠ 0 by rwa [ha'])
    have hg := congrArg (frobenius K p) hb'
    rw [map_intCast, map_mul, map_intCast, frobenius_def] at hg
    exact hg.symm.trans hb'
  have hm := congrArg (Polynomial.map f) h
  rw [map_Q, Polynomial.map_mul, map_block, map_block] at hm
  rw [← coeff_map, map_block] at hx
  rw [map_tr] at hf ⊢
  exact unit_block_trace hk hn hu hcard hm hx hf

/-- The product of the traces is congruent to `-n(n+1)` modulo `p`. -/
theorem product_dvd (f : R →+* K) (hn : n+1 < p) (hu : p ≤ 2*n)
    (h4 : 4 < p) (hcard : 2 * Fintype.card ι = n) {x y : ι → R}
    (h : Q R n = block x * block y) (inv : Invariants x y)
    {T : ℤ} (hT : (T : R) = tr x * tr y) : (p : ℤ) ∣ T + n*(n+1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := inv.constants
  obtain ⟨b, hb⟩ := inv.aligned
  have hc := congrArg f (constant_mul h)
  rw [map_mul, map_natCast, (CharP.cast_eq_zero_iff K p _).mpr
    (Int.natCast_dvd_natCast.mp (c_dvd_once hp hn hu).1)] at hc
  have hs := congrArg f (trace_sum (by omega) h)
  rw [map_add, map_neg, map_one] at hs
  rw [← CharP.intCast_eq_zero_iff K p]
  push_cast
  rw [← map_intCast f, hT, map_mul]
  rcases mul_eq_zero.mp hc with hx | hy
  · have ht := trace_of_nonzero f hn hu h4 hcard (x := y) (y := x)
      (h.trans (mul_comm _ _)) (not_both_zero f hn hu h4 hcard h inv hx) hx
      (ha.trans (add_comm _ _)) (hb.trans (add_comm _ _))
    rw [ht] at hs ⊢
    linear_combination (n : K) * hs
  · have ht := trace_of_nonzero f hn hu h4 hcard h
      (fun hx ↦ not_both_zero f hn hu h4 hcard h inv hx hy) hy ha hb
    rw [ht] at hs ⊢
    linear_combination (n : K) * hs

end
end TaylorGalois.Catalan
