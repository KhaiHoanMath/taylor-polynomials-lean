import TaylorGalois.CatFrobPacked

/-!
# A computable three-prime test

For the long cycle we check `X^(p^(n-1)) = X` and exclude the maximal
proper periods by Bézout identities with right-hand side `X - a`.
For the transposition we exhibit a power whose displacement is nonzero
but killed by a monic quadratic. A third prime excludes fixed letters.

All equalities take place in the respective quotient by `Q`. Integer
multipliers encode polynomials in ascending order in the radix of
`CatFrobPacked`. They require no trust in a factorization algorithm.
-/

open Polynomial

namespace TaylorGalois.Catalan.Packed

/-- The code for `X^m - X`. -/
def displacement (n p m : ℕ) : ℕ :=
  plus n p (power n p m) (multiply n p (p-1) (radix n p))

def linear (n p a : ℕ) : ℕ :=
  plus n p (radix n p) ((p - a % p) % p)

def quadratic (n p a b : ℕ) : ℕ :=
  plus n p (multiply n p (radix n p) (plus n p (radix n p) (a%p))) (b%p)

def scale (n p m v : ℕ) : ℕ :=
  multiply n p (normalize (radix n p) p n v) (displacement n p m)

/-- At p, each row is a prime divisor ℓ of n−1 and a multiplier for
the test of period (n−1)/ℓ. -/
def testLong (n p a : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  (power n p (p^(n-1)) == radix n p) &&
    (List.range n).all fun l =>
      !decide (l.Prime ∧ l ∣ n-1) ||
        rows.any fun row => row.1 == l &&
          scale n p (p^((n-1)/l)) row.2 == linear n p a

/-- At q, the quadratic has coefficients `[b,a,1]` in ascending order. -/
def testSwap (n q d a b : ℕ) : Bool :=
  (0 < d) && (power n q (q^(2*d)) == radix n q) &&
    (power n q (q^d) != radix n q) &&
    (multiply n q (displacement n q (q^d)) (quadratic n q a b) == 0)

structure Evidence where
  p : ℕ
  root : ℕ
  rows : List (ℕ × ℕ)
  q : ℕ
  d : ℕ
  a : ℕ
  b : ℕ
  s : ℕ
  inverse : ℕ

def check (n : ℕ) (e : Evidence) : Bool :=
  decide (3 ≤ n ∧ e.p.Prime ∧ e.q.Prime ∧ e.s.Prime) &&
  testLong n e.p e.root e.rows &&
  testSwap n e.q e.d e.a e.b &&
  (scale n e.s e.s e.inverse == 1)

variable {n p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem rep_displacement (hn : 1 < n) (m : ℕ) :
    Rep n p (displacement n p m) (X^m - X) := by
  have hp : p.Prime := Fact.out
  have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have h := (rep_power (p := p) hn m).add
    ((rep_const (by omega) (p-1) (by have := hp.one_lt; omega)).mul (rep_X hn))
  simpa [displacement, hc, sub_eq_add_neg] using h

private theorem rep_linear (hn : 1 < n) (a : ℕ) :
    Rep n p (linear n p a) (X - C (a : ZMod p)) := by
  have hp := (Fact.out : p.Prime).pos
  have h := (rep_X (p := p) hn).add
    (rep_const (by omega) _ (Nat.mod_lt (p - a % p) hp))
  have hc : (((p - a % p) % p : ℕ) : ZMod p) = -(a : ZMod p) := by
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hp).le, ZMod.natCast_self,
      zero_sub, ZMod.natCast_mod]
  simpa [linear, hc, sub_eq_add_neg, -ZMod.natCast_mod] using h

private theorem rep_quad (hn : 1 < n) (a b : ℕ) :
    Rep n p (quadratic n p a b) (X * (X + C (a : ZMod p)) + C (b : ZMod p)) := by
  have hp := (Fact.out : p.Prime).pos
  have h := ((rep_X (p := p) hn).mul
    ((rep_X hn).add (rep_const (by omega) _ (Nat.mod_lt a hp)))).add
      (rep_const (by omega) _ (Nat.mod_lt b hp))
  simpa [quadratic, ZMod.natCast_mod] using h

private theorem scale_eq (hn : 1 < n) {m v w : ℕ} {f : (ZMod p)[X]}
    (hw : Rep n p w f) (he : scale n p m v = w) :
    ∃ u t : (ZMod p)[X], u * Q (ZMod p) n + t * (X^m - X) = f := by
  obtain ⟨t,ht⟩ := rep_arbitrary (p := p) n v
  have h := (Rep.eq_iff (by omega) hw (ht.mul (rep_displacement hn m))).mp he.symm
  obtain ⟨u,hu⟩ := AdjoinRoot.mk_eq_mk.mp h
  exact ⟨u,t,by rw [mul_comm u, ← hu, sub_add_cancel]⟩

private theorem testLong_sound (hn : 3 ≤ n) {a : ℕ} {rows : List (ℕ × ℕ)}
    (h : testLong n p a rows) : LongWitness p n := by
  have hn' : 1 < n := by omega
  simp only [testLong, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at h
  refine ⟨AdjoinRoot.mk_eq_mk.mp ((Rep.eq_iff (by omega)
    (rep_power hn' _) (rep_X hn')).mp h.1), (a : ZMod p), ?_⟩
  intro l hl hld
  have hlt := Nat.le_of_dvd (by omega : 0 < n-1) hld
  obtain ⟨row,_,he,hs⟩ := (h.2 l (by omega)).resolve_left (by simp [hl,hld])
  exact scale_eq hn' (rep_linear hn' a) hs

private theorem testSwap_sound (hn : 3 ≤ n) {d a b : ℕ}
    (h : testSwap n q d a b) : SwapWitness q n := by
  have hn' : 1 < n := by omega
  simp only [testSwap, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,hpow⟩,hne⟩,hm⟩ := h
  have hdiv : Q (ZMod q) n ∣ X^(q^(2*d)) - X :=
    AdjoinRoot.mk_eq_mk.mp ((Rep.eq_iff (by omega) (rep_power hn' _) (rep_X hn')).mp hpow)
  have hsep := (galois_poly_separable (K := ZMod q) q _ (dvd_pow_self q
    (by omega : 2*d ≠ 0))).of_dvd hdiv
  have hnd : ¬ Q (ZMod q) n ∣ X^(q^d) - X := by
    rw [← AdjoinRoot.mk_eq_mk, ← Rep.eq_iff (by omega : 0 < n)
      (rep_power hn' _) (rep_X hn')]
    exact hne
  have hm' := (Rep.eq_iff (by omega)
    ((rep_displacement (p := q) hn' (q^d)).mul (rep_quad hn' a b))
    (rep_zero (by omega))).mp hm
  rw [map_zero] at hm'
  obtain ⟨g,t,hg,ht,he⟩ := exists_dvd_and_dvd_of_dvd_mul (AdjoinRoot.mk_eq_zero.mp hm')
  refine ⟨hsep,d,g,⟨t,he⟩,?_,hg,hnd⟩
  have hu : (X * (X + C (a : ZMod q)) + C (b : ZMod q)).natDegree = 2 := by
    rw [mul_add, ← sq, add_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt natDegree_mul_le (by simp)) (by simp))
  have ht' := natDegree_le_of_dvd ht (ne_zero_of_natDegree_gt (show 0 < _ by rw [hu]; decide))
  rw [hu] at ht'
  calc
    n = (g*t).natDegree := by rw [← he, (Q_monic n).2]
    _ ≤ g.natDegree + t.natDegree := natDegree_mul_le
    _ ≤ _ := Nat.add_le_add_left ht' _

/-- Kernel-checked modular data imply the full splitting-field permutation image. -/
theorem check_sound (n : ℕ) (e : Evidence) (h : check n e) :
    Central.image (Q ℚ n) = ⊤ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hn,hp,hq,hs⟩,hlong⟩,hswap⟩,hinv⟩ := h
  let : Fact e.p.Prime := ⟨hp⟩
  let : Fact e.q.Prime := ⟨hq⟩
  let : Fact e.s.Prime := ⟨hs⟩
  exact symmetric_of_frobenius (s := e.s) hn (testLong_sound hn hlong)
    (testSwap_sound hn hswap) (scale_eq (by omega) (rep_one (by omega)) hinv)

end TaylorGalois.Catalan.Packed
