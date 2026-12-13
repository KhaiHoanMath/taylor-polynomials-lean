/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Sylvester-Schur finite check core (`n ≤ 2304`)

This module contains the proof-relevant core for the finite branch:

- the reflected checker `checkRow : Nat → RowCert → Bool`,
- its soundness bridge from `Bool` back to `Prop`,
- the Lucas-theorem bridge turning a row witness into `p ∣ n.choose k`.

The witness table itself is kept in a separate data module.
-/

namespace SylvesterSchur
namespace FiniteCheck2304

open Nat

/-- Row certificate for one fixed `n`: up to three prime witnesses.

Intuition: for a fixed `n`, each prime `p` induces an interval `[lo n p, hi n p]` of `k`'s
such that `p ∣ n.choose k` and `k < p`.
Empirically for `n ≤ 2304`, `≤ 3` primes cover all `k`.
-/
structure RowCert where
  /-- First witness prime. -/
  p1 : Nat
  /-- Second witness prime (`0` if unused). -/
  p2 : Nat
  /-- Third witness prime (`0` if unused). -/
  p3 : Nat

/-- Primality checker without `decide (Nat.Prime p)`.

We use the `minFac` characterization: for `p ≥ 2`, `p` is prime iff `minFac p = p`.
This is “cheap” and stays in `Bool` so we can reflect it later.
-/
def primeAt (p : Nat) : Bool :=
  Nat.ble 2 p && (p.minFac == p)   -- `ble` for `2 ≤ p`, and `==` is Bool equality on `Nat`

/-- Soundness of `primeAt`: true implies primality.

Bridge `Bool` → `Prop` using `Nat.prime_def_minFac`.
-/
theorem prime_of_primeAt_true {p : Nat} (h : primeAt p = true) : p.Prime := by
  unfold primeAt at h
  -- Split the Boolean `&&` into two Boolean facts.
  have h' : Nat.ble 2 p = true ∧ (p.minFac == p) = true := by
    simpa [Bool.and_eq_true] using h
  -- `Nat.ble_eq.mp` converts `ble`-true into a `≤` proof.
  have h2 : 2 ≤ p := Nat.ble_eq.mp h'.1
  -- `Nat.beq_eq_true_eq` converts `==`-true into equality.
  have hmf : p.minFac = p := by
    simpa [Nat.beq_eq_true_eq] using h'.2
  -- `Nat.prime_def_minFac` is exactly the `minFac` characterization.
  exact (Nat.prime_def_minFac).2 ⟨h2, hmf⟩

/-- Left endpoint of the interval induced by `(n, p)`.

If `k ≥ lo n p = (n % p) + 1`, then `n % p < k`.
This is the key inequality used in the Lucas step.
-/
def lo (n p : Nat) : Nat := n % p + 1

/-- Right endpoint of the interval induced by `(n, p)`.

We enforce `k ≤ p - 1` (i.e. `k < p`) and also `k ≤ n/2` (the finite-branch range).
-/
def hi (n p : Nat) : Nat := Nat.min (p - 1) (n / 2)

/-- Validity predicate for one row certificate.

Each branch encodes
“1 prime covers all k” / “2 primes cover by linking intervals” / “3 primes”.
We store only endpoint/link inequalities, so later we can pick the correct witness in O(1).
-/
def RowValid (n : Nat) (c : RowCert) : Prop :=
  -- Case 1: only p1 is used; it covers the whole `[1, n/2]`.
  (c.p2 = 0 ∧
      c.p3 = 0 ∧
      c.p1.Prime ∧
      c.p1 ≤ n ∧
      lo n c.p1 = 1 ∧
      hi n c.p1 = n / 2) ∨
    -- Case 2: p1 covers from 1, and p2 starts no later than `hi(p1)+1` and ends at `n/2`.
    (c.p2 ≠ 0 ∧
      c.p3 = 0 ∧
      c.p1.Prime ∧
      c.p1 ≤ n ∧
      c.p2.Prime ∧
      c.p2 ≤ n ∧
      lo n c.p1 = 1 ∧
      lo n c.p2 ≤ hi n c.p1 + 1 ∧
      hi n c.p2 = n / 2) ∨
    -- Case 3: same idea, with an extra linking prime p3.
    (c.p2 ≠ 0 ∧
      c.p3 ≠ 0 ∧
      c.p1.Prime ∧
      c.p1 ≤ n ∧
      c.p2.Prime ∧
      c.p2 ≤ n ∧
      c.p3.Prime ∧
      c.p3 ≤ n ∧
      lo n c.p1 = 1 ∧
      lo n c.p2 ≤ hi n c.p1 + 1 ∧
      lo n c.p3 ≤ hi n c.p2 + 1 ∧
      hi n c.p3 = n / 2)

-- `RowValid` is a decidable proposition because it is built from decidable components.
local instance (n : Nat) (c : RowCert) : Decidable (RowValid n c) := by
  unfold RowValid
  infer_instance

/-- Cached primality + row bound for one witness prime.

This is the “Boolean payload” we want to extract from `checkPrimeLe`.
-/
private def CachedPrimeLe (n p : Nat) : Prop := primeAt p = true ∧ p ≤ n

/-- Boolean checker for one cached prime witness. -/
private def checkPrimeLe (n p : Nat) : Bool := primeAt p && Nat.ble p n

private lemma checkPrimeLe_sound {n p : Nat} (h : checkPrimeLe n p = true) :
    CachedPrimeLe n p := by
  unfold checkPrimeLe at h
  have h' : primeAt p = true ∧ Nat.ble p n = true := by
    simpa [Bool.and_eq_true] using h
  rcases h' with ⟨hp, hle⟩
  exact ⟨hp, Nat.ble_eq.mp hle⟩

/-- One-witness branch checker (`p2 = 0`, `p3 = 0`).

We only check:
- `p3 == 0` (shape guard; `p2=0` is decided by `checkRow`),
- `primeAt p1` and `p1 ≤ n`,
- endpoints: `lo=1`, `hi=n/2` (i.e. `p1` covers everything).
-/
private def checkCase1 (n : Nat) (c : RowCert) : Bool :=
  ((c.p3 == 0) && checkPrimeLe n c.p1) &&
    ((lo n c.p1 == 1) && (hi n c.p1 == n / 2))

private lemma checkCase1_sound {n : Nat} {c : RowCert} (h : checkCase1 n c = true) :
    c.p3 = 0 ∧ CachedPrimeLe n c.p1 ∧ lo n c.p1 = 1 ∧ hi n c.p1 = n / 2 := by
  unfold checkCase1 at h
  have h0 :
      ((c.p3 == 0) && checkPrimeLe n c.p1) = true ∧
      ((lo n c.p1 == 1) && (hi n c.p1 == n / 2)) = true := by
    simpa [Bool.and_eq_true] using h
  have hL : (c.p3 == 0) = true ∧ checkPrimeLe n c.p1 = true := by
    simpa [Bool.and_eq_true] using h0.1
  have hR : (lo n c.p1 == 1) = true ∧ (hi n c.p1 == n / 2) = true := by
    simpa [Bool.and_eq_true] using h0.2
  rcases hL with ⟨hp3b, hp1b⟩
  rcases hR with ⟨hlo1b, hhi1b⟩
  refine ⟨?_, checkPrimeLe_sound hp1b, ?_, ?_⟩
  · simpa [Nat.beq_eq_true_eq] using hp3b
  · simpa [Nat.beq_eq_true_eq] using hlo1b
  · simpa [Nat.beq_eq_true_eq] using hhi1b

/-- Two-witness branch checker (`p2 ≠ 0`, `p3 = 0`).

Checks:
- `p1,p2` both pass `primeAt` and `≤ n`,
- coverage starts at 1: `lo(p1)=1`,
- link: `lo(p2) ≤ hi(p1)+1` (no gap),
- and `p2` reaches the end: `hi(p2)=n/2`.
-/
private def checkCase2 (n : Nat) (c : RowCert) : Bool :=
  ((checkPrimeLe n c.p1 && checkPrimeLe n c.p2) && (lo n c.p1 == 1)) &&
    ((Nat.ble (lo n c.p2) (hi n c.p1 + 1)) && (hi n c.p2 == n / 2))

private lemma checkCase2_sound {n : Nat} {c : RowCert} (h : checkCase2 n c = true) :
    CachedPrimeLe n c.p1 ∧ CachedPrimeLe n c.p2 ∧
      lo n c.p1 = 1 ∧ lo n c.p2 ≤ hi n c.p1 + 1 ∧ hi n c.p2 = n / 2 := by
  unfold checkCase2 at h
  have h0 :
      ((checkPrimeLe n c.p1 && checkPrimeLe n c.p2) && (lo n c.p1 == 1)) = true ∧
      ((Nat.ble (lo n c.p2) (hi n c.p1 + 1)) && (hi n c.p2 == n / 2)) = true := by
    simpa [Bool.and_eq_true] using h
  have hL :
      (checkPrimeLe n c.p1 && checkPrimeLe n c.p2) = true ∧ (lo n c.p1 == 1) = true := by
    simpa [Bool.and_eq_true] using h0.1
  have hPP : checkPrimeLe n c.p1 = true ∧ checkPrimeLe n c.p2 = true := by
    simpa [Bool.and_eq_true] using hL.1
  have hR : Nat.ble (lo n c.p2) (hi n c.p1 + 1) = true ∧ (hi n c.p2 == n / 2) = true := by
    simpa [Bool.and_eq_true] using h0.2
  rcases hPP with ⟨hp1b, hp2b⟩
  rcases hR with ⟨hlink12b, hhi2b⟩
  refine ⟨checkPrimeLe_sound hp1b, checkPrimeLe_sound hp2b, ?_, ?_, ?_⟩
  · simpa [Nat.beq_eq_true_eq] using hL.2
  · exact Nat.ble_eq.mp hlink12b
  · simpa [Nat.beq_eq_true_eq] using hhi2b

/-- Three-witness branch checker (`p2 ≠ 0`, `p3 ≠ 0`).

Same pattern as case2, but with one more linked segment.
-/
private def checkCase3 (n : Nat) (c : RowCert) : Bool :=
  (((checkPrimeLe n c.p1 && checkPrimeLe n c.p2) && checkPrimeLe n c.p3) &&
      (lo n c.p1 == 1)) &&
    ((Nat.ble (lo n c.p2) (hi n c.p1 + 1)) &&
      ((Nat.ble (lo n c.p3) (hi n c.p2 + 1)) && (hi n c.p3 == n / 2)))

private lemma checkCase3_sound {n : Nat} {c : RowCert} (h : checkCase3 n c = true) :
    CachedPrimeLe n c.p1 ∧ CachedPrimeLe n c.p2 ∧ CachedPrimeLe n c.p3 ∧
      lo n c.p1 = 1 ∧ lo n c.p2 ≤ hi n c.p1 + 1 ∧
      lo n c.p3 ≤ hi n c.p2 + 1 ∧ hi n c.p3 = n / 2 := by
  unfold checkCase3 at h
  have h0 :
      ((((checkPrimeLe n c.p1 && checkPrimeLe n c.p2) && checkPrimeLe n c.p3) &&
          (lo n c.p1 == 1)) = true) ∧
        (((Nat.ble (lo n c.p2) (hi n c.p1 + 1)) &&
          ((Nat.ble (lo n c.p3) (hi n c.p2 + 1)) && (hi n c.p3 == n / 2))) = true) := by
    simpa [Bool.and_eq_true] using h
  have hL :
      (((checkPrimeLe n c.p1 && checkPrimeLe n c.p2) && checkPrimeLe n c.p3) = true) ∧
        ((lo n c.p1 == 1) = true) := by
    simpa [Bool.and_eq_true] using h0.1
  have hPPP :
      ((checkPrimeLe n c.p1 && checkPrimeLe n c.p2) = true) ∧
        (checkPrimeLe n c.p3 = true) := by
    simpa [Bool.and_eq_true] using hL.1
  have hPP : checkPrimeLe n c.p1 = true ∧ checkPrimeLe n c.p2 = true := by
    simpa [Bool.and_eq_true] using hPPP.1
  have hp3b : checkPrimeLe n c.p3 = true := hPPP.2
  have hR :
      Nat.ble (lo n c.p2) (hi n c.p1 + 1) = true ∧
        ((Nat.ble (lo n c.p3) (hi n c.p2 + 1)) && (hi n c.p3 == n / 2)) = true := by
    simpa [Bool.and_eq_true] using h0.2
  have hR' :
      Nat.ble (lo n c.p3) (hi n c.p2 + 1) = true ∧ (hi n c.p3 == n / 2) = true := by
    simpa [Bool.and_eq_true] using hR.2
  rcases hPP with ⟨hp1b, hp2b⟩
  rcases hR' with ⟨hlink23b, hhi3b⟩
  refine
    ⟨checkPrimeLe_sound hp1b, checkPrimeLe_sound hp2b, checkPrimeLe_sound hp3b,
      ?_, ?_, ?_, ?_⟩
  · simpa [Nat.beq_eq_true_eq] using hL.2
  · exact Nat.ble_eq.mp hR.1
  · exact Nat.ble_eq.mp hlink23b
  · simpa [Nat.beq_eq_true_eq] using hhi3b

/-- Cached-row checker: one branch is selected by `(p2, p3)` shape.

This keeps the Boolean checker small: we avoid proving `p2=0` / `p3=0` inside each case.
-/
def checkRow (n : Nat) (c : RowCert) : Bool :=
  if c.p2 = 0 then checkCase1 n c
  else if c.p3 = 0 then checkCase2 n c
  else checkCase3 n c

/-- Cached-row validity is reflection from `checkRow`. -/
def RowValidCached (n : Nat) (c : RowCert) : Prop := checkRow n c = true

local instance (n : Nat) (c : RowCert) : Decidable (RowValidCached n c) := by
  unfold RowValidCached
  infer_instance

/-- Soundness bridge from cached checking to `RowValid`.

This is the core “reflection lemma”: `checkRow = true` gives a structured `RowValid` proof.
-/
theorem rowValid_of_cached {n : Nat} {c : RowCert}
    (h : RowValidCached n c) : RowValid n c := by
  unfold RowValidCached at h
  -- We branch on the same shape conditions as `checkRow`.
  by_cases hp2z : c.p2 = 0
  · -- Case1 path
    have h1 : checkCase1 n c = true := by simpa [checkRow, hp2z] using h
    rcases checkCase1_sound h1 with ⟨hp3z, hp1c, hlo1, hhi1⟩
    rcases hp1c with ⟨hp1b, hp1le⟩
    left
    refine ⟨hp2z, hp3z, ?_, hp1le, hlo1, hhi1⟩
    exact prime_of_primeAt_true hp1b
  · by_cases hp3z : c.p3 = 0
    · -- Case2 path
      have h2 : checkCase2 n c = true := by simpa [checkRow, hp2z, hp3z] using h
      rcases checkCase2_sound h2 with ⟨hp1c, hp2c, hlo1, hlink12, hhi2⟩
      rcases hp1c with ⟨hp1b, hp1le⟩
      rcases hp2c with ⟨hp2b, hp2le⟩
      right; left
      refine ⟨hp2z, hp3z, ?_, hp1le, ?_, hp2le, hlo1, hlink12, hhi2⟩
      · exact prime_of_primeAt_true hp1b
      · exact prime_of_primeAt_true hp2b
    · -- Case3 path
      have h3 : checkCase3 n c = true := by simpa [checkRow, hp2z, hp3z] using h
      rcases checkCase3_sound h3 with ⟨hp1c, hp2c, hp3c, hlo1, hlink12, hlink23, hhi3⟩
      rcases hp1c with ⟨hp1b, hp1le⟩
      rcases hp2c with ⟨hp2b, hp2le⟩
      rcases hp3c with ⟨hp3b, hp3le⟩
      right; right
      refine ⟨hp2z, hp3z, ?_, hp1le, ?_, hp2le, ?_, hp3le, hlo1, hlink12, hlink23, hhi3⟩
      · exact prime_of_primeAt_true hp1b
      · exact prime_of_primeAt_true hp2b
      · exact prime_of_primeAt_true hp3b

/-- From `lo n p ≤ k`, we get `n % p < k`.

Because `lo n p = (n%p)+1`, this is just `n%p < (n%p)+1 ≤ k`.
-/
lemma mod_lt_of_lo_le {n p k : Nat} (h : lo n p ≤ k) : n % p < k := by
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (n % p)) (by simpa [lo] using h)

/-- From `k ≤ hi n p` and `p` prime, we get `k < p`.

Reason: `k ≤ min(p-1, n/2)` implies `k ≤ p-1`, hence `k+1 ≤ p`, hence `k < p`.
We use `hp.pos : 0 < p` (since prime) to justify `sub_add_cancel`.
-/
lemma lt_of_le_hi_prime {n p k : Nat} (hp : p.Prime) (hk : k ≤ hi n p) : k < p := by
  have hk' : k ≤ p - 1 := le_trans hk (Nat.min_le_left _ _)
  have hsucc : k + 1 ≤ p := by
    calc
      k + 1 ≤ (p - 1) + 1 := Nat.succ_le_succ hk'
      _ = p := Nat.sub_add_cancel (Nat.succ_le_of_lt hp.pos)
  exact lt_of_lt_of_le (Nat.lt_succ_self k) hsucc

/-- Lucas bridge: if `p` is prime, `k < p`, and `n % p < k`, then `p ∣ n.choose k`.

Sketch:
- Lucas gives `n.choose k ≡ (n%p).choose(k%p) * (n/p).choose(k/p) (mod p)`.
- If `k < p`, then `k%p = k` and `k/p = 0`.
- If additionally `n%p < k`, then `(n%p).choose k = 0`.
- Therefore RHS is `0`, so `n.choose k ≡ 0 (mod p)`, i.e. `p ∣ n.choose k`.
-/
lemma prime_dvd_choose_of_mod_lt {n k p : Nat}
    (hp : p.Prime) (hkp : k < p) (hmod : n % p < k) :
    p ∣ n.choose k := by
  -- Provide `Fact p.Prime` instance required by some lemmas.
  letI : Fact p.Prime := ⟨hp⟩
  -- Lucas congruence (in `Nat.ModEq`) for `choose`.
  have hmodEq :
      n.choose k ≡ (n % p).choose (k % p) * (n / p).choose (k / p) [MOD p] := by
    simpa using (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p))
  -- Simplify `k%p` and `k/p` under `k < p`.
  have hkmod : k % p = k := Nat.mod_eq_of_lt hkp
  have hkdiv : k / p = 0 := Nat.div_eq_of_lt hkp
  -- Show RHS is literally `0`.
  have hRHS0 : (n % p).choose (k % p) * (n / p).choose (k / p) = 0 := by
    rw [hkmod, hkdiv, Nat.choose_zero_right, Nat.mul_eq_zero]
    left
    -- `choose` vanishes when upper < lower.
    exact Nat.choose_eq_zero_of_lt hmod
  -- Hence `n.choose k ≡ 0 [MOD p]`.
  have h0 : n.choose k ≡ 0 [MOD p] :=
    hmodEq.trans (by simpa [hRHS0] using (Nat.ModEq.refl 0))
  -- `a ≡ 0 (mod p)` iff `p ∣ a`.
  exact (Nat.modEq_zero_iff_dvd).1 h0

/-- Given `RowValid n c` and a target `k` in `[1, n/2]`,
pick one of `p1/p2/p3` so that:
- `p` is prime and `p ≤ n`,
- `n % p < k` (via `lo ≤ k`),
- `k < p` (via `k ≤ hi`).
This is the O(1) “witness selection” step from the 1/2/3-interval certificate.
-/
lemma choose_prime_from_rowValid
    {n k : Nat} {c : RowCert}
    (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) (hrow : RowValid n c) :
    ∃ p : Nat, p.Prime ∧ p ≤ n ∧ n % p < k ∧ k < p := by
  rcases hrow with h1 | h23
  · -- Case 1: `p1` covers all `k ∈ [1, n/2]`.
    rcases h1 with ⟨_, _, hp1, hp1le, hlo1, hhi1⟩
    refine ⟨c.p1, hp1, hp1le, ?_, ?_⟩
    · -- `lo=1` and `1 ≤ k` give `lo ≤ k`, hence `n%p < k`.
      have hLo1 : lo n c.p1 ≤ k := by simpa [hlo1] using hk1
      exact mod_lt_of_lo_le hLo1
    · -- `hi = n/2` and `k ≤ n/2` give `k ≤ hi`, hence `k < p`.
      exact lt_of_le_hi_prime (n := n) (p := c.p1) hp1 (by
        rw [hhi1]
        exact hk2)
  · rcases h23 with h2 | h3
    · -- Case 2: either `k ≤ hi(p1)` (use p1) or it lies beyond (use p2).
      rcases h2 with ⟨_, _, hp1, hp1le, hp2, hp2le, hlo1, hlink12, hhi2⟩
      by_cases hkHi1 : k ≤ hi n c.p1
      · -- Subcase: `k` is inside the first interval.
        refine ⟨c.p1, hp1, hp1le, ?_, ?_⟩
        · have hLo1 : lo n c.p1 ≤ k := by simpa [hlo1] using hk1
          exact mod_lt_of_lo_le hLo1
        · exact lt_of_le_hi_prime hp1 hkHi1
      · -- Subcase: `k` is after `hi(p1)`; linking inequality gives `lo(p2) ≤ k`.
        have hkGt1 : hi n c.p1 < k := lt_of_not_ge hkHi1
        have hLo2 : lo n c.p2 ≤ k := le_trans hlink12 (Nat.succ_le_of_lt hkGt1)
        -- And `hi(p2)=n/2` ensures `k ≤ hi(p2)` using `k ≤ n/2`.
        have hHi2 : k ≤ hi n c.p2 := by simpa [hhi2] using hk2
        refine ⟨c.p2, hp2, hp2le, ?_, ?_⟩
        · exact mod_lt_of_lo_le hLo2
        · exact lt_of_le_hi_prime hp2 hHi2
    · -- Case 3: same selection logic, now with p3 as last fallback.
      rcases h3 with ⟨_, _, hp1, hp1le, hp2, hp2le, hp3, hp3le, hlo1, hlink12, hlink23, hhi3⟩
      by_cases hkHi1 : k ≤ hi n c.p1
      · -- Inside first interval.
        refine ⟨c.p1, hp1, hp1le, ?_, ?_⟩
        · have hLo1 : lo n c.p1 ≤ k := by simpa [hlo1] using hk1
          exact mod_lt_of_lo_le hLo1
        · exact lt_of_le_hi_prime hp1 hkHi1
      · have hkGt1 : hi n c.p1 < k := lt_of_not_ge hkHi1
        by_cases hkHi2 : k ≤ hi n c.p2
        · -- Past `hi(p1)` but still inside second interval.
          have hLo2 : lo n c.p2 ≤ k := le_trans hlink12 (Nat.succ_le_of_lt hkGt1)
          refine ⟨c.p2, hp2, hp2le, ?_, ?_⟩
          · exact mod_lt_of_lo_le hLo2
          · exact lt_of_le_hi_prime hp2 hkHi2
        · -- Past `hi(p2)`; use p3 via the second link and `hi(p3)=n/2`.
          have hkGt2 : hi n c.p2 < k := lt_of_not_ge hkHi2
          have hLo3 : lo n c.p3 ≤ k := le_trans hlink23 (Nat.succ_le_of_lt hkGt2)
          have hHi3 : k ≤ hi n c.p3 := by simpa [hhi3] using hk2
          refine ⟨c.p3, hp3, hp3le, ?_, ?_⟩
          · exact mod_lt_of_lo_le hLo3
          · exact lt_of_le_hi_prime hp3 hHi3

end FiniteCheck2304
end SylvesterSchur
