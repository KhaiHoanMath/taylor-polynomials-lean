import TaylorGalois.CatFrob

/-!
# Kernel computation of powers modulo a Catalan section

We encode a polynomial with small natural coefficients by its value at
`radix n p`. Ordinary natural-number multiplication performs a convolution.
The bounds below ensure no carry, including during division by the monic
section, when up to `n` additional multiples of the relation are added.

`Rep n p v f` says that `v` encodes the canonical remainder of `f`. The
proof of the biconditional `Rep.eq_iff` is important for detecting a
*nonidentity* permutation. All computations use kernel reduction of ℕ.
-/

open Polynomial Finset

namespace TaylorGalois.Catalan.Packed

def radix (n p : ℕ) : ℕ := (3*n+2)*p^2+1

/-- Remove the highest `k` digits of a product, using `f` for the
residue of `X^n`. Reduce a leading digit mod `p` before each update. -/
def reduce (n b p f : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k + 1, v =>
    let B := b ^ (n + k)
    reduce n b p f k (v % B + (v / B % p) * f * b ^ k)

/-- Take the residues of the low digits individually. -/
def normalize (b p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => v % b % p + b * normalize b p k (v / b)

def fastC : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * (2*k + 1) * fastC k / (k+2)

def negativeTail (b p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (p - fastC (k+1) % p) % p + b * negativeTail b p k

def multiply (n p u v : ℕ) : ℕ :=
  let b := radix n p
  normalize b p n (reduce n b p (negativeTail b p n) n (u*v))

def plus (n p u v : ℕ) : ℕ := normalize (radix n p) p n (u+v)

def binaryPow (n p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, m =>
    let h := binaryPow n p k (m/2)
    let z := multiply n p h h
    if m % 2 = 1 then multiply n p z (radix n p) else z

def power (n p m : ℕ) : ℕ := binaryPow n p (m.log2 + 1) m

noncomputable section

variable {n k b p L v w : ℕ} {A B : ℕ[X]}

/-- The first `n` coefficients suffice, and each is below `L`. -/
structure Fits (n L : ℕ) (A : ℕ[X]) : Prop where
  size : ∀ i, n ≤ i → A.coeff i = 0
  bound : ∀ i, A.coeff i < L

theorem Fits.mono (h : Fits n L A) (hl : L ≤ b) : Fits n b A :=
  ⟨h.size, fun i => (h.bound i).trans_le hl⟩

theorem Fits.zero (n : ℕ) (hp : 0 < p) : Fits n p 0 :=
  ⟨by simp, by simpa using hp⟩

theorem Fits.cons (h : Fits n L A) {u : ℕ} (hu : u < L) :
    Fits (n+1) L (C u + X * A) := by
  constructor
  · rintro (_ | i) hi
    · omega
    · rw [coeff_add, coeff_C, if_neg (by omega), zero_add, coeff_X_mul, h.size i (by omega)]
  · rintro (_ | i)
    · simpa using hu
    · rw [coeff_add, coeff_C, if_neg (by omega), zero_add, coeff_X_mul]
      exact h.bound _

theorem Fits.divX (h : Fits (n+1) L A) : Fits n L A.divX := by
  constructor
  · intro i hi
    rw [coeff_divX]
    exact h.size _ (by omega)
  · intro i
    rw [coeff_divX]
    exact h.bound _

theorem Fits.empty (h : Fits 0 L A) : A = 0 := by
  ext i
  rw [h.size i (by omega), coeff_zero]

private theorem eval_split (b : ℕ) (A : ℕ[X]) :
    A.eval b = A.coeff 0 + b * A.divX.eval b := by
  conv_lhs => rw [← A.X_mul_divX_add, eval_add, eval_mul, eval_X, eval_C, add_comm]

/-- No carry into digit `n`. -/
theorem Fits.eval_lt (h : Fits n b A) (_hb : 0 < b) : A.eval b < b ^ n := by
  induction n generalizing A with
  | zero => simp [h.empty]
  | succ n ih =>
    rw [eval_split, pow_succ']
    have hh := Nat.mul_le_mul_left b (ih h.divX)
    rw [Nat.mul_succ] at hh
    have := h.bound 0
    omega

theorem Fits.erase (h : Fits (n+1) L A) : Fits n L (Polynomial.erase n A) := by
  constructor
  · intro i hi
    rw [coeff_erase]
    split
    · rfl
    · exact h.size _ (by omega)
  · intro i
    rw [coeff_erase]
    have := h.bound i
    split <;> omega

theorem Fits.top (h : Fits (n+1) b A) (hb : 0 < b) :
    A.eval b % b^n = (Polynomial.erase n A).eval b ∧ A.eval b / b^n = A.coeff n := by
  have he := h.erase.eval_lt hb
  have hh : A.eval b = (Polynomial.erase n A).eval b + A.coeff n * b^n := by
    conv_lhs => rw [← A.monomial_add_erase n, eval_add, eval_monomial, add_comm]
  rw [hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he,
    Nat.add_mul_div_right _ _ (pow_pos hb _), Nat.div_eq_of_lt he, zero_add]
  exact ⟨rfl,rfl⟩

theorem Fits.product (ha : Fits n p A) (hb : Fits n p B) :
    Fits (n+n) ((n+n)*p^2+1) (A*B) := by
  have hs : ∀ i, n+n ≤ i → (A*B).coeff i = 0 := by
    intro i hi
    rw [coeff_mul]
    apply sum_eq_zero
    intro j hj
    have := mem_antidiagonal.mp hj
    by_cases h : n ≤ j.1
    · rw [ha.size _ h, zero_mul]
    · rw [hb.size _ (by omega), mul_zero]
  refine ⟨hs,?_⟩
  intro i
  by_cases h : n+n ≤ i
  · rw [hs _ h]; omega
  rw [coeff_mul, Nat.lt_succ_iff]
  calc
    _ ≤ ∑ _j ∈ antidiagonal i, p^2 := by
      apply sum_le_sum
      intro j _
      rw [sq]
      exact Nat.mul_le_mul (ha.bound _).le (hb.bound _).le
    _ = (i+1)*p^2 := by simp [Finset.Nat.card_antidiagonal]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def digits (b p : ℕ) : ℕ → ℕ → ℕ[X]
  | 0, _ => 0
  | k+1, v => C (v % b % p) + X * digits b p k (v / b)

theorem digits_fits (b n v : ℕ) (hp : 0 < p) : Fits n p (digits b p n v) := by
  induction n generalizing v with
  | zero => exact Fits.zero _ hp
  | succ n ih => exact (ih _).cons (Nat.mod_lt _ hp)

theorem digits_eval (b p n v : ℕ) :
    (digits b p n v).eval b = normalize b p n v := by
  induction n generalizing v with
  | zero => simp [digits, normalize]
  | succ n ih => rw [digits, eval_add, eval_C, eval_mul, eval_X, ih, normalize]

abbrev φ (p : ℕ) := Nat.castRingHom (ZMod p)

theorem digits_map (h : Fits n b A) (hb : 0 < b) (p : ℕ) :
    (digits b p n (A.eval b)).map (φ p) = A.map (φ p) := by
  induction n generalizing A with
  | zero => simp [digits, h.empty]
  | succ n ih =>
    rw [digits, eval_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h.bound 0),
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (h.bound 0), zero_add,
      Polynomial.map_add, map_C, Polynomial.map_mul, map_X, ih h.divX]
    simp only [φ, Nat.coe_castRingHom, ZMod.natCast_mod]
    conv_rhs => rw [← A.X_mul_divX_add, Polynomial.map_add, Polynomial.map_mul, map_X, map_C]
    rw [add_comm]; rfl

private theorem fastC_eq (n : ℕ) : fastC n = c n := by
  induction n with
  | zero => simp [fastC]
  | succ n ih =>
    rw [fastC, ih, ← succ_mul_c_succ, Nat.mul_div_cancel_left _ (by omega)]

theorem cast_negative (u : ℕ) (hp : 0 < p) :
    (((p - u % p) % p : ℕ) : ZMod p) = -(u : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hp).le, ZMod.natCast_self,
    zero_sub, ZMod.natCast_mod]

private theorem negativeTail_spec (n b : ℕ) (hp : 0 < p) :
    ∃ A : ℕ[X], Fits n p A ∧ A.eval b = negativeTail b p n ∧
      A.map (φ p) = X^n - Q (ZMod p) n := by
  induction n with
  | zero => exact ⟨0,Fits.zero _ hp, by simp [negativeTail], by simp⟩
  | succ n ih =>
    obtain ⟨A,ha,he,hm⟩ := ih
    refine ⟨_, ha.cons (Nat.mod_lt (p - fastC (n+1) % p) hp), ?_, ?_⟩
    · rw [eval_add, eval_C, eval_mul, eval_X, he, negativeTail]
    · rw [Polynomial.map_add, map_C, Polynomial.map_mul, map_X, hm, fastC_eq, Q_succ, pow_succ]
      simp only [φ, Nat.coe_castRingHom, cast_negative _ hp, map_neg, C_eq_natCast]
      ring


abbrev π (n p : ℕ) := AdjoinRoot.mk (Q (ZMod p) n)

theorem reduce_step (h : Fits (n+k+1) L A) (hf : Fits n p B)
    (hp : 0 < p) :
    Fits (n+k) (L+p^2)
      (Polynomial.erase (n+k) A + C (A.coeff (n+k) % p) * B * X^k) := by
  constructor
  · intro i hi
    rw [coeff_add, h.erase.size _ hi, zero_add, coeff_mul_X_pow', if_pos (by omega),
      coeff_C_mul, hf.size _ (by omega), mul_zero]
  · intro i
    rw [coeff_add, coeff_mul_X_pow']
    have h₁ := h.erase.bound i
    split
    · rw [coeff_C_mul]
      have h₂ := Nat.mul_le_mul (Nat.mod_lt (A.coeff (n+k)) hp).le (hf.bound (i-k)).le
      rw [sq]
      omega
    · omega

private theorem reduce_congr (hf : B.map (φ p) = X^n - Q (ZMod p) n) :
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

variable [Fact p.Prime] {f g : (ZMod p)[X]}

theorem radix_pos (n p : ℕ) : 0 < radix n p := by
  unfold radix
  omega

theorem room (n p : ℕ) : p+p ≤ radix n p := by
  unfold radix
  rw [add_mul]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) p]

private theorem canonical {P R : (ZMod p)[X]} (hn : 0 < n)
    (hP : ∀ i, n ≤ i → P.coeff i = 0) (hR : ∀ i, n ≤ i → R.coeff i = 0)
    (he : π n p P = π n p R) : P = R := by
  by_contra h
  have hdiv := AdjoinRoot.mk_eq_mk.mp he
  have hd := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr h)
  rw [(Q_monic n).2] at hd
  have hl : (P-R).natDegree ≤ n-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub, hP _ (by omega), hR _ (by omega), sub_zero]
  omega

/-- A comparison of codes is equivalent to an equality in the quotient. -/
theorem Rep.eq_iff (hn : 0 < n) (hv : Rep n p v f) (hw : Rep n p w g) :
    v = w ↔ π n p f = π n p g := by
  obtain ⟨A,ha,rfl,hf⟩ := hv
  obtain ⟨B,hb,rfl,hg⟩ := hw
  rw [← hf, ← hg]
  constructor
  · intro h
    have hl : p ≤ radix n p := by have := room n p; omega
    rw [← digits_map (ha.mono hl) (radix_pos n p) p, h,
      digits_map (hb.mono hl) (radix_pos n p) p]
  · intro he
    have hm : A.map (φ p) = B.map (φ p) := by
      refine canonical hn ?_ ?_ he
      · intro i hi; rw [coeff_map, ha.size _ hi, map_zero]
      · intro i hi; rw [coeff_map, hb.size _ hi, map_zero]
    have h : A = B := by
      ext i
      have hi := congrArg (fun P : (ZMod p)[X] => (P.coeff i).val) hm
      simpa only [coeff_map, φ, Nat.coe_castRingHom, ZMod.val_natCast_of_lt (ha.bound i),
        ZMod.val_natCast_of_lt (hb.bound i)] using hi
    rw [h]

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

theorem rep_zero (hn : 0 < n) : Rep n p 0 (0 : (ZMod p)[X]) := by
  simpa using rep_const hn 0 (Fact.out : p.Prime).pos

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
end TaylorGalois.Catalan.Packed
