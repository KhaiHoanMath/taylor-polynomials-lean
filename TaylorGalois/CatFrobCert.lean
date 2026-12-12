import TaylorGalois.CatFrobPacked
import TaylorGalois.CatFrobCentral

/-!
# Explicit primes of irreducible reduction

This file supplies a finite certificate independent of the density hypothesis.
We check Rabin's irreducibility criterion by binary exponentiation modulo the
monic reciprocal and Bézout identities for maximal proper divisors of its degree.
The arithmetic uses the carry bounds of the Catalan checker.
-/

open Polynomial Finset

namespace TaylorGalois.Central.Cert
open TaylorGalois.Catalan.Packed (radix normalize reduce plus Fits φ cast_negative
  reduce_step digits_map digits_fits digits_eval radix_pos room)

def fastC : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * (2*k + 1) * fastC k / (k+1)

def negativeTail (b p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (p - fastC (k+1) % p) % p + b * negativeTail b p k

def multiply (n p u v : ℕ) : ℕ :=
  let b := radix n p
  normalize b p n (reduce n b p (negativeTail b p n) n (u*v))

def binaryPow (n p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, m =>
    let h := binaryPow n p k (m/2)
    let z := multiply n p h h
    if m % 2 = 1 then multiply n p z (radix n p) else z

def power (n p m : ℕ) : ℕ := binaryPow n p (m.log2 + 1) m

noncomputable section

variable {n k b p L v w : ℕ} {A B : ℕ[X]}

private theorem reciprocal_succ (R : Type*) [CommRing R] (n : ℕ) :
    centralReciprocal R (n+1) =
      X * centralReciprocal R n + ((n+1).centralBinom : R[X]) := by
  unfold centralReciprocal
  rw [sum_range_succ, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [show n + 1 - j = n - j + 1 by have := mem_range.mp hj; omega, pow_succ]
    ring
  · simp

private theorem fastC_eq (n : ℕ) : fastC n = n.centralBinom := by
  induction n with
  | zero => simp [fastC]
  | succ n ih =>
    rw [fastC, ih, ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (by omega)]

private theorem negativeTail_spec (n b : ℕ) (hp : 0 < p) :
    ∃ A : ℕ[X], Fits n p A ∧ A.eval b = negativeTail b p n ∧
      A.map (φ p) = X^n - centralReciprocal (ZMod p) n := by
  induction n with
  | zero => exact ⟨0,Fits.zero _ hp, by simp [negativeTail], by simp [centralReciprocal]⟩
  | succ n ih =>
    obtain ⟨A,ha,he,hm⟩ := ih
    refine ⟨_, ha.cons (Nat.mod_lt (p - fastC (n+1) % p) hp), ?_, ?_⟩
    · rw [eval_add, eval_C, eval_mul, eval_X, he, negativeTail]
    · rw [Polynomial.map_add, map_C, Polynomial.map_mul, map_X, hm, fastC_eq, reciprocal_succ, pow_succ]
      simp only [φ, Nat.coe_castRingHom, cast_negative _ hp, map_neg, C_eq_natCast]
      ring

abbrev π (n p : ℕ) := AdjoinRoot.mk (centralReciprocal (ZMod p) n)

private theorem reduce_congr (hf : B.map (φ p) = X^n - centralReciprocal (ZMod p) n) :
    π n p ((Polynomial.erase (n+k) A + C (A.coeff (n+k) % p) * B * X^k).map (φ p)) =
      π n p (A.map (φ p)) := by
  have ha : Polynomial.erase (n+k) A + C (A.coeff (n+k)) * X^(n+k) = A := by
    rw [add_comm, C_mul_X_pow_eq_monomial, monomial_add_erase]
  conv_rhs => rw [← ha, pow_add]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, hf,
    φ, Nat.coe_castRingHom, ZMod.natCast_mod, π, map_add, map_mul, map_pow, map_sub,
    AdjoinRoot.mk_self, sub_zero, mul_assoc]

/-- Correctness of all `k` high-digit eliminations, with enough headroom
for at most `p^2` per digit in each remaining step. -/
private theorem reduce_spec (h : Fits (n+k) L A) (hp : 0 < p) (hb : 0 < b)
    (hl : L+k*p^2 ≤ b) :
    ∃ A' : ℕ[X], Fits n b A' ∧
      A'.eval b = reduce n b p (negativeTail b p n) k (A.eval b) ∧
      π n p (A'.map (φ p)) = π n p (A.map (φ p)) := by
  induction k generalizing A L with
  | zero =>
    exact ⟨A,h.mono (by omega),by rw [reduce],rfl⟩
  | succ k ih =>
    obtain ⟨B,hB,hval,hq⟩ := negativeTail_spec n b hp
    rw [Nat.succ_mul] at hl
    rw [Nat.add_succ] at h
    obtain ⟨hmod,hdiv⟩ := (h.mono (by omega : L ≤ b)).top hb
    obtain ⟨A',h',he,hm⟩ := ih (reduce_step h hB hp) (by omega)
    refine ⟨A',h',?_,hm.trans (reduce_congr hq)⟩
    rw [he, eval_add, eval_mul, eval_mul, eval_C, eval_pow, eval_X, hval,
      reduce, hmod, hdiv]

/-- A natural number representing the residue class of a polynomial. -/
def Rep (n p v : ℕ) (f : (ZMod p)[X]) : Prop :=
  ∃ A : ℕ[X], Fits n p A ∧ A.eval (radix n p) = v ∧ π n p (A.map (φ p)) = π n p f

variable {f g : (ZMod p)[X]}

private theorem Rep.eq_of_code (hv : Rep n p v f) (hw : Rep n p w g) (he : v = w) :
    π n p f = π n p g := by
  obtain ⟨A,ha,rfl,hf⟩ := hv
  obtain ⟨B,hb,rfl,hg⟩ := hw
  have hl : p ≤ radix n p := by have := room n p; omega
  rw [← hf, ← hg, ← digits_map (ha.mono hl) (radix_pos n p) p, he,
    digits_map (hb.mono hl) (radix_pos n p) p]

variable [Fact p.Prime]

private theorem rep_normalize (h : Fits n (radix n p) A)
    (he : π n p (A.map (φ p)) = π n p f) :
    Rep n p (normalize (radix n p) p n (A.eval (radix n p))) f := by
  refine ⟨_,digits_fits _ _ _ (Fact.out : p.Prime).pos,digits_eval _ _ _ _,?_⟩
  rwa [digits_map h (radix_pos n p)]

theorem rep_arbitrary (n v : ℕ) :
    ∃ f : (ZMod p)[X], Rep n p (normalize (radix n p) p n v) f :=
  ⟨_,_,digits_fits _ _ _ (Fact.out : p.Prime).pos,digits_eval _ _ _ _,rfl⟩

theorem Rep.mul (hv : Rep n p v f) (hw : Rep n p w g) :
    Rep n p (multiply n p v w) (f*g) := by
  obtain ⟨A,ha,rfl,hf⟩ := hv
  obtain ⟨B,hb,rfl,hg⟩ := hw
  have hl : (n+n)*p^2+1 + n*p^2 ≤ radix n p := by
    unfold radix
    rw [add_mul]
    nlinarith
  obtain ⟨D,hd,hval,hm⟩ :=
    reduce_spec (ha.product hb) (Fact.out : p.Prime).pos (radix_pos n p) hl
  rw [multiply, ← eval_mul, ← hval]
  apply rep_normalize hd
  rw [hm, Polynomial.map_mul, map_mul, hf, hg, map_mul]

theorem Rep.add (hv : Rep n p v f) (hw : Rep n p w g) :
    Rep n p (plus n p v w) (f+g) := by
  obtain ⟨A,ha,rfl,hf⟩ := hv
  obtain ⟨B,hb,rfl,hg⟩ := hw
  rw [plus, ← eval_add]
  apply rep_normalize
  · constructor
    · intro i hi; rw [coeff_add, ha.size i hi, hb.size i hi, add_zero]
    · intro i
      rw [coeff_add]
      exact (Nat.add_lt_add (ha.bound i) (hb.bound i)).trans_le (room n p)
  · rw [Polynomial.map_add, map_add, hf, hg, map_add]

theorem rep_const (hn : 0 < n) (a : ℕ) (ha : a < p) :
    Rep n p a (C (a : ZMod p)) := by
  refine ⟨C a, ⟨?_,?_⟩, eval_C, by rw [map_C]; rfl⟩
  · intro i hi; rw [coeff_C, if_neg (by omega)]
  · intro i; rw [coeff_C]; split <;> omega

theorem rep_one (hn : 0 < n) : Rep n p 1 (1 : (ZMod p)[X]) := by
  simpa using rep_const hn 1 (Fact.out : p.Prime).one_lt

theorem rep_X (hn : 1 < n) : Rep n p (radix n p) X := by
  refine ⟨X, ⟨?_,?_⟩, eval_X, by rw [map_X]⟩
  · intro i hi; rw [coeff_X, if_neg (by omega)]
  · intro i; rw [coeff_X]; have := (Fact.out : p.Prime).one_lt; split <;> omega

private theorem rep_binaryPow (hn : 1 < n) {m : ℕ} (hm : m < 2^k) :
    Rep n p (binaryPow n p k m) (X^m) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at hm
    rw [show m = 0 by omega, binaryPow, pow_zero]
    exact rep_one (by omega)
  | succ k ih =>
    rw [pow_succ] at hm
    have h := ih (m := m/2) (by omega)
    rw [binaryPow]
    split
    · have hh := (h.mul h).mul (rep_X hn)
      rwa [← pow_add, ← pow_succ, show m/2 + m/2 + 1 = m by omega] at hh
    · have hh := h.mul h
      rwa [← pow_add, show m/2 + m/2 = m by omega] at hh

theorem rep_power (hn : 1 < n) (m : ℕ) : Rep n p (power n p m) (X^m) :=
  rep_binaryPow hn Nat.lt_log2_self

end

/-- The code for `X^m - X`. -/
def displacement (n p m : ℕ) : ℕ :=
  plus n p (power n p m) (multiply n p (p-1) (radix n p))

def scale (n p m v : ℕ) : ℕ :=
  multiply n p (normalize (radix n p) p n v) (displacement n p m)

variable {n p : ℕ} [Fact p.Prime]

private theorem rep_displacement (hn : 1 < n) (m : ℕ) :
    Rep n p (displacement n p m) (X^m - X) := by
  have hp : p.Prime := Fact.out
  have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have h := (rep_power (p := p) hn m).add
    ((rep_const (by omega) (p-1) (by have := hp.one_lt; omega)).mul (rep_X hn))
  simpa [displacement, hc, sub_eq_add_neg] using h

private theorem scale_eq (hn : 1 < n) {m v w : ℕ} {f : (ZMod p)[X]}
    (hw : Rep n p w f) (he : scale n p m v = w) :
    ∃ u t : (ZMod p)[X], u * centralReciprocal (ZMod p) n + t * (X^m - X) = f := by
  obtain ⟨t,ht⟩ := rep_arbitrary (p := p) n v
  have h := hw.eq_of_code (ht.mul (rep_displacement hn m)) he.symm
  obtain ⟨u,hu⟩ := AdjoinRoot.mk_eq_mk.mp h
  exact ⟨u,t,by rw [mul_comm u, ← hu, sub_add_cancel]⟩

/-- Rabin's test. The multiplier from every row witnesses a Bézout identity. -/
def check (n p : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  decide (1 < n ∧ p.Prime) &&
    (power n p (p^n) == radix n p) &&
    (List.range (n+1)).all fun l =>
      !decide (l.Prime ∧ l ∣ n) ||
        rows.any fun row => row.1 == l && scale n p (p^(n/l)) row.2 == 1

theorem check_sound (n p : ℕ) (rows : List (ℕ × ℕ)) (h : check n p rows) :
    p.Prime ∧ Irreducible (centralReciprocal (ZMod p) n) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn,hp⟩,hpow⟩,hrows⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, ?_⟩
  let f := centralReciprocal (ZMod p) n
  obtain ⟨hm, hd⟩ := centralReciprocal_monic (ZMod p) n
  obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos f (hd.symm ▸ (show 0 < n by omega))) hm.ne_zero
  have hdiv : f ∣ X^(p^n) - X :=
    AdjoinRoot.mk_eq_mk.mp ((rep_power hn _).eq_of_code (rep_X hn) hpow)
  have hdeg : g.natDegree ∣ n :=
    hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (by
      rw [Nat.card_zmod]
      exact hgf.trans hdiv)
  obtain ⟨k,hk⟩ := hdeg
  by_cases hk1 : k = 1
  · rw [hk1,mul_one] at hk
    exact (associated_of_dvd_of_natDegree_le hgf hm.ne_zero (hd.trans hk).le).irreducible hg
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hk1
  have hl' : l ∣ n := hk.symm ▸ dvd_mul_of_dvd_right hld _
  have hd' : g.natDegree ∣ n/l := by
    rw [Nat.dvd_div_iff_mul_dvd hl',hk,mul_comm l]
    exact mul_dvd_mul_left _ hld
  have hsub : g ∣ X^(p^(n/l)) - X := by
    simpa only [Nat.card_zmod] using hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd'
  have hlb := Nat.le_of_dvd (by omega : 0 < n) hl'
  obtain ⟨row, _, _, hs⟩ := (hrows l (by omega)).resolve_left (by simp [hl,hl'])
  obtain ⟨u,t,he⟩ := scale_eq hn (rep_one (by omega)) hs
  have h1 : g ∣ 1 := he ▸ dvd_add (dvd_mul_of_dvd_right hgf u) (dvd_mul_of_dvd_right hsub t)
  exact (hg.not_isUnit (isUnit_of_dvd_one h1)).elim

end TaylorGalois.Central.Cert
