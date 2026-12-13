/-
Copyright (c) 2026 Coder-Osman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Coder-Osman
-/
import TaylorGalois.SylvesterSchur.SylvesterSchurBase

/-!
# Sylvester-Schur Theorem (Core)

This file formalizes the dyadic-chain and mixed-chain machinery used in the
Sylvester-Schur argument.

## Main results

- `primorialRootChain_lt_four_pow`: the root-chain bound corresponding to
  the paper's `(1')`, derived from the chain divisibility `(3)` and product
  estimate `(4)`.
- `mixedChain_lt_four_pow_add_sqrt`: the mixed-chain upper bound in the
  large-`k` regime from paper step `(6)`.
- `choose_le_upper_bound_of_no_large_prime_large_k`: the binomial envelope
  bound in the `k > √n` case under `NoLargePrimeDividesChoose`.

## Implementation notes

- We index dyadic levels from `0` in Lean and map paper level `i ≥ 1` to
  index `j + 1`.
- Divisibility in the root-chain-to-central-product bridge is proved via
  per-prime `padicValNat` inequalities to avoid multiplicative double counting.
- The mixed-chain argument splits the tail into odd/even levels and compares
  them to chains at `k` and `Nat.sqrt n`.

## References

- Project paper numbering `(2)`, `(3)`, `(4)`, `(6)` used throughout this file.
-/

open scoped BigOperators

namespace SylvesterSchur

open Nat

/-- Erdős (2): dyadic ceiling chain `a_i = ⌈n / 2^i⌉`.
In Lean we index from `i = 0`; later products use `a n (j + 1)` to match paper levels `i ≥ 1`. -/
private def a (n i : ℕ) : ℕ := (n + 2 ^ i - 1) / 2 ^ i

private lemma a_eq_ceilDiv (n i : ℕ) : a n i = n ⌈/⌉ (2 ^ i) := by
  simp [a, Nat.ceilDiv_eq_add_pred_div]

/-- Number of dyadic levels: `m n = ⌈log_2 n⌉`, so `a n (m n) = 1` for `n > 0`.
This index length drives both root-chain and central-product ranges. -/
private def m (n : ℕ) : ℕ := Nat.clog 2 n

/-- Erdős (3) RHS: `∏_{i=1}^{m(n)} C(2a_i, a_i)` with `a_i = ⌈n/2^i⌉`. -/
def centralProd (n : ℕ) : ℕ :=
  Finset.prod (Finset.range (m n)) (fun j => Nat.centralBinom (a n (j + 1)))

/-- Erdős (3) LHS chain: `∏_{ℓ=1}^{m(n)} primorial(⌊n^(1/ℓ)⌋)`.
Lean index `j` runs over `0..m(n)-1` with level `ℓ = j+1`. -/
def primorialRootChain (n : ℕ) : ℕ :=
  Finset.prod (Finset.range (m n)) (fun j => primorial (Nat.nthRoot (j + 1) n))

/-- Integer floor-root used in the chain. -/
private def iroot (ℓ n : ℕ) : ℕ := Nat.nthRoot ℓ n

private lemma iroot_spec_le {ℓ n : ℕ} (hℓ : 0 < ℓ) : (iroot ℓ n) ^ ℓ ≤ n := by
  simpa [iroot] using (Nat.pow_nthRoot_le (n := ℓ) (a := n) (Or.inl (Nat.ne_zero_of_lt hℓ)))

private lemma lt_pow_succ_iroot {ℓ n : ℕ} (hℓ : 0 < ℓ) :
    n < (iroot ℓ n + 1) ^ ℓ := by
  simpa [iroot] using (Nat.lt_pow_nthRoot_add_one (Nat.ne_zero_of_lt hℓ) n)

/-! ### A. Basic Facts About `a_i` -/

private lemma a_succ_le (n i : ℕ) : a n (i + 1) ≤ a n i := by
  let d : ℕ := 2 ^ i
  have hd : 0 < d := by
    dsimp [d]
    exact pow_pos (by decide : 0 < 2) i
  have hd2 : 0 < 2 * d := Nat.mul_pos (by decide) hd
  have hdle : d ≤ 2 * d := Nat.le_mul_of_pos_left d (by decide)
  have hmain : n ⌈/⌉ (2 * d) ≤ n ⌈/⌉ d := by
    refine (ceilDiv_le_iff_le_mul (a := 2 * d) (b := n) (c := n ⌈/⌉ d) hd2).2 ?_
    have hnd : n ≤ d * (n ⌈/⌉ d) := by
      simpa [nsmul_eq_mul] using (le_smul_ceilDiv (a := d) (b := n) hd)
    exact le_trans hnd (Nat.mul_le_mul_right (n ⌈/⌉ d) hdle)
  have hpow : 2 ^ (i + 1) = 2 * d := by simp [d, Nat.pow_succ, Nat.mul_comm]
  simpa [a_eq_ceilDiv, hpow, d] using hmain

/-- Erdős (2): `a_i ≤ 2 a_{i + 1}`. -/
private lemma a_le_two_a_succ (n i : ℕ) : a n i ≤ 2 * a n (i + 1) := by
  let d : ℕ := 2 ^ i
  have hd : 0 < d := by
    dsimp [d]
    exact pow_pos (by decide : 0 < 2) i
  have hd2 : 0 < 2 * d := Nat.mul_pos (by decide) hd
  have hmain : n ⌈/⌉ d ≤ 2 * (n ⌈/⌉ (2 * d)) := by
    refine (ceilDiv_le_iff_le_mul (a := d) (b := n) (c := 2 * (n ⌈/⌉ (2 * d))) hd).2 ?_
    have hnd2 : n ≤ (2 * d) * (n ⌈/⌉ (2 * d)) := by
      simpa [nsmul_eq_mul] using (le_smul_ceilDiv (a := 2 * d) (b := n) hd2)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hnd2
  have hpow : 2 ^ (i + 1) = 2 * d := by simp [d, Nat.pow_succ, Nat.mul_comm]
  simpa [a_eq_ceilDiv, hpow, d] using hmain

private lemma pow_m_ge (n : ℕ) : n ≤ 2 ^ (m n) := by
  -- m n = Nat.clog 2 n, and Nat.le_pow_clog says x ≤ b ^ (clog b x)
  simpa [m] using (Nat.le_pow_clog (b := 2) (hb := by decide) n)

private lemma a_m_eq_one (n : ℕ) (hn : 0 < n) : a n (m n) = 1 := by
  unfold a
  set d : ℕ := 2 ^ m n
  have hd : 0 < d := by
    dsimp [d]
    exact pow_pos (by decide : 0 < 2) _
  have hnle : n ≤ d := by
    simpa [d] using pow_m_ge n
  refine (Nat.div_eq_iff hd).2 ?_
  constructor
  · have hdlt : d < n + d := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (Nat.lt_add_of_pos_left (n := d) hn)
    have hlow : d ≤ n + d - 1 := Nat.le_pred_of_lt hdlt
    simpa [one_mul] using hlow
  · have hsum : n + d ≤ d + d := Nat.add_le_add_right hnle d
    simpa [two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      Nat.sub_le_sub_right hsum 1

/-! ### B. Covering Lemma (Minimal Form Used Later) -/

private lemma a_zero (n : ℕ) : a n 0 = n := by simp [a]

/--
Paper (3) covering step:
every `y ∈ (1, n]` lies in some dyadic interval `(a_{j+1}, 2 * a_{j+1}]`.
We later apply this to `y = p ^ k` to assign each prime power to one central-binomial window.
-/
private lemma cover_Ioc (n : ℕ) (hn : 0 < n) (y : ℕ)
    (hy : 1 < y ∧ y ≤ n) :
    ∃ j ∈ Finset.range (m n),
      a n (j + 1) < y ∧ y ≤ 2 * a n (j + 1) := by
  rcases hy with ⟨hy1, hyn⟩
  -- Handle n = 1: y > 1 and y ≤ 1 is impossible
  by_cases hn1 : n ≤ 1
  · omega
  push_neg at hn1
  -- Now n ≥ 2, so m n > 0
  have hm_pos : 0 < m n := by
    simpa [m] using Nat.clog_pos (by omega) hn1
  -- The predicate: j < m n and a n (j + 1) < y
  -- This holds at j = m n - 1 since a n (m n) = 1 < y
  have hexists : ∃ j, j < m n ∧ a n (j + 1) < y := by
    refine ⟨m n - 1, by omega, ?_⟩
    have h1 : m n - 1 + 1 = m n := Nat.succ_pred_eq_of_pos hm_pos
    rw [h1, a_m_eq_one n hn]
    exact hy1
  -- Use Nat.find to get the minimum j satisfying the predicate
  let P : ℕ → Prop := fun j => j < m n ∧ a n (j + 1) < y
  have hP_ex : ∃ j, P j := hexists
  let j₀ := Nat.find hP_ex
  have hj0_spec : P j₀ := Nat.find_spec hP_ex
  have hj0_lt : j₀ < m n := hj0_spec.1
  have hj0_ay : a n (j₀ + 1) < y := hj0_spec.2
  have hj0_min : ∀ j, j < j₀ → ¬P j := fun j hj => Nat.find_min hP_ex hj
  -- Show y ≤ 2 * a n (j₀ + 1) using minimality of j₀
  have hle : y ≤ 2 * a n (j₀ + 1) := by
    by_cases hj0_zero : j₀ = 0
    · -- j₀ = 0: y ≤ n = a n 0 ≤ 2 * a n 1
      rw [hj0_zero]
      calc y ≤ n := hyn
        _ = a n 0 := (a_zero n).symm
        _ ≤ 2 * a n (0 + 1) := a_le_two_a_succ n 0
    · -- j₀ > 0: predecessor j₀-1 does not satisfy P, so y ≤ a n j₀
      have hj0_pos : 0 < j₀ := Nat.pos_of_ne_zero hj0_zero
      have hpred_lt : j₀ - 1 < j₀ := Nat.pred_lt hj0_zero
      have hmin := hj0_min (j₀ - 1) hpred_lt
      have hpred_lt_m : j₀ - 1 < m n := by omega
      have hnotlt : ¬(a n (j₀ - 1 + 1) < y) := by
        intro h; exact hmin ⟨hpred_lt_m, h⟩
      have hpred_succ : j₀ - 1 + 1 = j₀ := Nat.succ_pred_eq_of_pos hj0_pos
      rw [hpred_succ] at hnotlt
      have hay : y ≤ a n j₀ := Nat.le_of_not_lt hnotlt
      calc y ≤ a n j₀ := hay
        _ ≤ 2 * a n (j₀ + 1) := a_le_two_a_succ n j₀
  exact ⟨j₀, Finset.mem_range.mpr hj0_lt, hj0_ay, hle⟩

/-! ### C. Local Divisibility: `a < p ^ k ≤ 2a ⇒ p ∣ (2a choose a)` -/

private lemma prime_dvd_centralBinom_of_pow_mem_Ioc
    {p a k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (h : a < p ^ k ∧ p ^ k ≤ 2 * a) :
    p ∣ Nat.centralBinom a := by
  have hfac_pos : 0 < (Nat.centralBinom a).factorization p := by
    have hkn : a ≤ 2 * a := Nat.le_mul_of_pos_left a (by decide)
    let b : ℕ := Nat.log p (2 * a) + 1
    have hfact :=
      Nat.factorization_choose hp hkn (show Nat.log p (2 * a) < b from Nat.lt_add_one _)
    change 0 < ((2 * a).choose a).factorization p
    rw [hfact]
    refine Finset.card_pos.mpr ?_
    refine ⟨k, ?_⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · refine Finset.mem_Ico.mpr ⟨hk, ?_⟩
      change k < Nat.log p (2 * a) + 1
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h.2)
    · have hkmod : a % p ^ k = a := Nat.mod_eq_of_lt h.1
      have hsub : 2 * a - a = a := by omega
      simpa [hkmod, hsub, Nat.two_mul] using h.2
  have hcb_ne_zero : Nat.centralBinom a ≠ 0 := Nat.centralBinom_ne_zero a
  exact (hp.dvd_iff_one_le_factorization hcb_ne_zero).2 (Nat.succ_le_of_lt hfac_pos)

/-- If `p ∣ x`, `p` is prime, and `x ≠ 0`, then `padicValNat p x ≥ 1`. -/
private lemma one_le_padicValNat_of_prime_dvd
    {p x : ℕ} (hp : p.Prime) (hx0 : x ≠ 0) (hx : p ∣ x) :
    1 ≤ padicValNat p x := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa using (one_le_padicValNat_of_dvd (p := p) hx0 hx)

/-- For prime `p` and nonzero `n`, `padicValNat p n` agrees with `factorization`. -/
private lemma padicValNat_eq_factorization_of_prime {p n : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) :
    padicValNat p n = n.factorization p := by
  letI : Fact p.Prime := ⟨hp⟩
  apply le_antisymm
  · have hdiv : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd (p := p) (n := n)
    exact (hp.pow_dvd_iff_le_factorization hn0).1 hdiv
  · have hdiv : p ^ n.factorization p ∣ n := (hp.pow_dvd_iff_le_factorization hn0).2 le_rfl
    exact (padicValNat_dvd_iff_le (p := p) (a := n) (n := n.factorization p) hn0).1 hdiv

/-- Factorization of a prime in a primorial: exactly one iff `p ≤ t`. -/
private lemma factorization_primorial_prime (p t : ℕ) (hp : p.Prime) :
    (primorial t).factorization p = (if p ≤ t then 1 else 0) := by
  unfold primorial
  let s : Finset ℕ := (Finset.range (t + 1)).filter Nat.Prime
  have hs0 : ∀ q ∈ s, q ≠ 0 := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2.ne_zero
  have hfact := Nat.factorization_prod (S := s) (g := fun q => q) hs0
  have hfact_eval :
      (Finset.prod s (fun q => q)).factorization p = Finset.sum s (fun q => q.factorization p) := by
    simpa using congrArg (fun f => f p) hfact
  rw [hfact_eval]
  by_cases hpt : p ≤ t
  · have hp_mem : p ∈ s := by
      refine Finset.mem_filter.mpr ?_
      constructor
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hpt)
      · exact hp
    rw [if_pos hpt]
    have hsum : Finset.sum s (fun q => q.factorization p) = p.factorization p := by
      refine Finset.sum_eq_single_of_mem p hp_mem ?_
      intro q hq hqp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      have hpeq : q = p := (Finset.mem_filter.mp hq).2.dvd_iff_eq hp.ne_one |>.1 hdiv
      exact hqp hpeq
    calc
      Finset.sum s (fun q => q.factorization p) = p.factorization p := hsum
      _ = 1 := by simp [hp.factorization]
  · rw [if_neg hpt]
    refine Finset.sum_eq_zero ?_
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    have hq_le_t : q ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have hq_lt : q < p := lt_of_le_of_lt hq_le_t (lt_of_not_ge hpt)
    have hq_eq_p : q = p := (Finset.mem_filter.mp hq).2.dvd_iff_eq hp.ne_one |>.1 hdiv
    exact (Nat.ne_of_lt hq_lt) hq_eq_p

/-! ### D. (3) Chain Divides RHS Product via Per-prime Valuations -/

/-
Formalization note:
The paper argument aggregates divisibility contributions across root levels.
In Lean, multiplying such divisibilities directly can double-count shared primes.
So we prove, for each prime `p`, the valuation inequality
`v_p(primorialRootChain n) ≤ v_p(centralProd n)`,
then conclude divisibility using `Nat.factorization_le_iff_dvd`.
-/

/-- `p ≤ nthRoot k n ↔ p ^ k ≤ n` (the bridge between primorial and powers). -/
private lemma prime_le_nthRoot_iff_pow_le (p k n : ℕ) (hk : 1 ≤ k) :
    p ≤ Nat.nthRoot k n ↔ p ^ k ≤ n := by
  exact Nat.le_nthRoot_iff (Nat.ne_zero_of_lt hk)

/-- For a prime `p`, compute `v_p(primorial t)` (it is 1 if `p ≤ t`, else 0). -/
private lemma padicValNat_primorial_prime (p t : ℕ) (hp : p.Prime) :
    padicValNat p (primorial t) = (if p ≤ t then 1 else 0) := by
  have h0 : primorial t ≠ 0 := (primorial_pos t).ne'
  calc
    padicValNat p (primorial t) = (primorial t).factorization p :=
      padicValNat_eq_factorization_of_prime hp h0
    _ = (if p ≤ t then 1 else 0) := factorization_primorial_prime p t hp

/-- Express `v_p(primorialRootChain n)` as a count of `k` with `p ^ k ≤ n`. -/
private lemma padicValNat_primorialRootChain_eq_count (n p : ℕ) (hp : p.Prime) :
    padicValNat p (primorialRootChain n)
      = (Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n))).card := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold primorialRootChain
  have hprod_val :
      ∀ s : Finset ℕ,
        padicValNat p (Finset.prod s (fun j => primorial (Nat.nthRoot (j + 1) n)))
          = Finset.sum s (fun j => padicValNat p (primorial (Nat.nthRoot (j + 1) n))) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [padicValNat.one]
    · intro j s hj hs
      have hj0 : primorial (Nat.nthRoot (j + 1) n) ≠ 0 := (primorial_pos _).ne'
      have hs0 : Finset.prod s (fun j => primorial (Nat.nthRoot (j + 1) n)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr ?_
        intro i hi
        exact (primorial_pos _).ne'
      rw [Finset.prod_insert hj, padicValNat.mul hj0 hs0, hs, Finset.sum_insert hj]
  rw [hprod_val]
  have hsum_rw :
      Finset.sum (Finset.range (m n)) (fun j => padicValNat p (primorial (Nat.nthRoot (j + 1) n)))
        = Finset.sum (Finset.range (m n)) (fun j => if p ^ (j + 1) ≤ n then 1 else 0) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [padicValNat_primorial_prime p (Nat.nthRoot (j + 1) n) hp]
    have hk : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le _)
    simp [prime_le_nthRoot_iff_pow_le p (j + 1) n hk]
  rw [hsum_rw]
  simp [Finset.sum_boole]
/--
For each `k` with `p ^ k ≤ n`, choose an index `j` such that
`a_{j + 1} < p ^ k ≤ 2 a_{j + 1}`.
-/
private lemma choose_j_for_prime_pow
    (n p k : ℕ) (hn : 0 < n) (hp : p.Prime) (hk : 1 ≤ k)
    (hpk : p ^ k ≤ n) :
    ∃ j ∈ Finset.range (m n),
      a n (j + 1) < p ^ k ∧ p ^ k ≤ 2 * a n (j + 1) := by
  -- apply cover_Ioc to y = p ^ k
  have hy : 1 < p ^ k ∧ p ^ k ≤ n := by
    refine ⟨?_, hpk⟩
    exact Nat.one_lt_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 1) hk)) hp.one_lt
  simpa using (cover_Ioc n hn (p ^ k) hy)

/--
Injectivity / valuation control:
a single interval `(a_{j+1}, 2 * a_{j+1}]` cannot contain both `p^k` and `p^(k+1)`.
Hence different exponent levels cannot collapse to the same interval contribution,
which is the combinatorial core of the valuation lower bound on `centralProd`.
-/
private lemma pow_not_both_in_same_interval
    {n p k j : ℕ} (hp : p.Prime)
    (h1 : a n (j + 1) < p ^ k ∧ p ^ k ≤ 2 * a n (j + 1))
    (h2 : a n (j + 1) < p ^ (k + 1) ∧ p ^ (k + 1) ≤ 2 * a n (j + 1)) :
    False := by
  have hpge2 : 2 ≤ p := hp.two_le
  have hpow_step : 2 * p ^ k ≤ p ^ (k + 1) := by
    calc
      2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hpge2
      _ = p ^ (k + 1) := by simp [Nat.pow_succ, Nat.mul_comm]
  have hpk_le_a : p ^ k ≤ a n (j + 1) := by
    have hmul : 2 * p ^ k ≤ 2 * a n (j + 1) := le_trans hpow_step h2.2
    exact Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 2)
  exact (Nat.not_lt_of_ge hpk_le_a) h1.1

/--
Build an injective map from the set `{k | p ^ k ≤ n}` into indices `j`,
so we get a lower bound on how many distinct `centralBinom (a_{j + 1})`
are divisible by `p`.
-/
private lemma exists_injective_j_of_pows
    (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    ∃ f : {k // 1 ≤ k ∧ p ^ k ≤ n} → {j // j ∈ Finset.range (m n)},
      Function.Injective f ∧
      ∀ k, (let j := (f k).1; a n (j + 1) < p ^ (k.1) ∧ p ^ (k.1) ≤ 2 * a n (j + 1)) := by
  -- For each exponent k with p^k ≤ n, pick an index j < m n whose dyadic window
  -- contains p^k (using `choose_j_for_prime_pow`). We later show this choice is injective.
  have hchoose : ∀ (k : {k // 1 ≤ k ∧ p ^ k ≤ n}),
      ∃ j, j ∈ Finset.range (m n) ∧
        (a n (j + 1) < p ^ k.1 ∧ p ^ k.1 ≤ 2 * a n (j + 1)) := by
    intro ⟨k, hk1, hpk⟩
    obtain ⟨j, hj_mem, hj_prop⟩ := choose_j_for_prime_pow n p k hn hp hk1 hpk
    exact ⟨j, hj_mem, hj_prop⟩
  -- Extract the j value and its properties
  let getJ : (k : {k // 1 ≤ k ∧ p ^ k ≤ n}) → ℕ :=
    fun k => (hchoose k).choose
  have hgetJ_spec : ∀ k, getJ k ∈ Finset.range (m n) ∧
      (a n (getJ k + 1) < p ^ k.1 ∧ p ^ k.1 ≤ 2 * a n (getJ k + 1)) :=
    fun k => (hchoose k).choose_spec
  -- Define f
  let f : {k // 1 ≤ k ∧ p ^ k ≤ n} → {j // j ∈ Finset.range (m n)} :=
    fun k => ⟨getJ k, (hgetJ_spec k).1⟩
  refine ⟨f, ?_, ?_⟩
  · -- Injectivity: if f(k1) = f(k2) then k1 = k2
    intro ⟨k1, hk1_ge, hpk1⟩ ⟨k2, hk2_ge, hpk2⟩ hfeq
    -- Extract that the underlying j values are equal
    have hjeq : getJ ⟨k1, hk1_ge, hpk1⟩ = getJ ⟨k2, hk2_ge, hpk2⟩ :=
      congrArg Subtype.val hfeq
    -- Suffices to show k1 = k2
    simp only [Subtype.mk.injEq]
    by_contra hne
    -- Get the interval properties for both
    have h1 := (hgetJ_spec ⟨k1, hk1_ge, hpk1⟩).2
    have h2 := (hgetJ_spec ⟨k2, hk2_ge, hpk2⟩).2
    -- Rewrite h1 to use the same j as h2
    rw [show getJ ⟨k1, hk1_ge, hpk1⟩ = getJ ⟨k2, hk2_ge, hpk2⟩ from hjeq] at h1
    -- Now both h1 and h2 use getJ ⟨k2, ...⟩ as the j:
    -- h1 : a n (getJ ⟨k2,...⟩ + 1) < p ^ k1 ∧ p ^ k1 ≤ 2 * a n (getJ ⟨k2,...⟩ + 1)
    -- h2 : a n (getJ ⟨k2,...⟩ + 1) < p ^ k2 ∧ p ^ k2 ≤ 2 * a n (getJ ⟨k2,...⟩ + 1)
    set j := getJ ⟨k2, hk2_ge, hpk2⟩
    -- Helper: for non-consecutive powers (gap ≥ 2), derive contradiction
    have aux_nonconsec : ∀ ka kb : ℕ, 1 ≤ ka → ka + 2 ≤ kb →
        a n (j + 1) < p ^ ka → p ^ kb ≤ 2 * a n (j + 1) → False := by
      intro ka kb hka hgap ha_lt_pka pkb_le_2a
      have hp2 : 4 ≤ p ^ 2 :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      have hpow_mono : p ^ (ka + 2) ≤ p ^ kb :=
        Nat.pow_le_pow_right hp.pos hgap
      have hpow_split : p ^ (ka + 2) = p ^ 2 * p ^ ka := by
        rw [show ka + 2 = 2 + ka from by omega, pow_add]
      -- 4 * p ^ ka ≤ p ^ 2 * p ^ ka = p ^ (ka + 2) ≤ p ^ kb ≤ 2 * a n (j + 1) < 2 * p ^ ka
      -- So 4 * p ^ ka < 2 * p ^ ka, contradiction since p ^ ka > 0
      have h4 : 4 * p ^ ka ≤ p ^ kb :=
        calc 4 * p ^ ka ≤ p ^ 2 * p ^ ka := Nat.mul_le_mul_right _ hp2
          _ = p ^ (ka + 2) := hpow_split.symm
          _ ≤ p ^ kb := hpow_mono
      -- 2 * a n (j + 1) < 2 * p ^ ka (from ha_lt_pka)
      -- p ^ kb ≤ 2 * a n (j + 1) < 2 * p ^ ka
      -- But 4 * p ^ ka ≤ p ^ kb, so 4 * p ^ ka < 2 * p ^ ka, impossible
      omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- Case k1 < k2
      by_cases hk2_succ : k2 = k1 + 1
      · -- Consecutive: use pow_not_both_in_same_interval with k = k1
        subst hk2_succ
        exact pow_not_both_in_same_interval hp h1 h2
      · -- Non-consecutive: k2 ≥ k1 + 2
        exact aux_nonconsec k1 k2 hk1_ge (by omega) h1.1 h2.2
    · -- Case k2 < k1 (symmetric)
      by_cases hk1_succ : k1 = k2 + 1
      · subst hk1_succ
        exact pow_not_both_in_same_interval hp h2 h1
      · exact aux_nonconsec k2 k1 hk2_ge (by omega) h2.1 h1.2
  · -- Property: each f(k) satisfies the interval condition
    intro k
    exact (hgetJ_spec k).2

/-- `padicValNat p (centralProd n)` is at least the number of k with `p ^ k ≤ n`. -/
private lemma padicValNat_centralProd_ge_count
    (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n))).card
      ≤ padicValNat p (centralProd n) := by
  letI : Fact p.Prime := ⟨hp⟩
  set S := Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n)) with S_def
  set R := Finset.range (m n) with R_def
  -- Expand `v_p(centralProd n)` as a sum over dyadic levels.
  set g := fun j => padicValNat p (Nat.centralBinom (a n (j + 1))) with g_def
  have hprod_sum : padicValNat p (centralProd n) = R.sum g := by
    unfold centralProd
    rw [R_def]
    induction (m n) with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 : (Finset.range k).prod (fun j => Nat.centralBinom (a n (j + 1))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.centralBinom_ne_zero _)
      have h2 : Nat.centralBinom (a n (k + 1)) ≠ 0 := Nat.centralBinom_ne_zero _
      rw [padicValNat.mul h1 h2, ih]
  rw [hprod_sum]
  -- Inject exponent levels `k` with `p ^ k ≤ n` into dyadic indices.
  obtain ⟨f, hf_inj, hf_prop⟩ := exists_injective_j_of_pows n p hn hp
  have hS_mem : ∀ j ∈ S, 1 ≤ j + 1 ∧ p ^ (j + 1) ≤ n := by
    intro j hj
    rw [S_def, Finset.mem_filter] at hj
    exact ⟨Nat.succ_le_succ (Nat.zero_le j), hj.2⟩
  let phi : ℕ → ℕ := fun j =>
    if h : j ∈ S then (f ⟨j + 1, (hS_mem j h).1, (hS_mem j h).2⟩).1
    else 0
  have hmaps : ∀ i ∈ S, phi i ∈ R := by
    intro i hi
    change (if h : i ∈ S then _ else 0) ∈ R
    rw [dif_pos hi]
    exact (f ⟨i + 1, (hS_mem i hi).1, (hS_mem i hi).2⟩).2
  have hinj : Set.InjOn phi ↑S := by
    intro i₁ hi₁ i₂ hi₂ heq
    show i₁ = i₂
    have h1 :
        phi i₁ =
          (f ⟨i₁ + 1, (hS_mem i₁ hi₁).1, (hS_mem i₁ hi₁).2⟩).1 := by
      dsimp only [phi]
      rw [dif_pos (show i₁ ∈ S from hi₁)]
    have h2 :
        phi i₂ =
          (f ⟨i₂ + 1, (hS_mem i₂ hi₂).1, (hS_mem i₂ hi₂).2⟩).1 := by
      dsimp only [phi]
      rw [dif_pos (show i₂ ∈ S from hi₂)]
    have heq' : (f ⟨i₁ + 1, (hS_mem i₁ hi₁).1, (hS_mem i₁ hi₁).2⟩ : {j // j ∈ R})
              = f ⟨i₂ + 1, (hS_mem i₂ hi₂).1, (hS_mem i₂ hi₂).2⟩ := by
      apply Subtype.val_injective
      rw [← h1, ← h2, heq]
    have := hf_inj heq'
    simp only [Subtype.mk.injEq] at this
    omega
  -- Every image index contributes at least one `p`-adic valuation.
  have hone : ∀ i ∈ S, 1 ≤ g (phi i) := by
    intro i hi
    change 1 ≤ padicValNat p (Nat.centralBinom (a n (phi i + 1)))
    have hphi : phi i = (f ⟨i + 1, (hS_mem i hi).1, (hS_mem i hi).2⟩).1 := dif_pos hi
    rw [hphi]
    have hprop := hf_prop ⟨i + 1, (hS_mem i hi).1, (hS_mem i hi).2⟩
    simp only at hprop
    have hdvd :
        p ∣ Nat.centralBinom (a n ((f ⟨i + 1, (hS_mem i hi).1, (hS_mem i hi).2⟩).1 + 1)) :=
      prime_dvd_centralBinom_of_pow_mem_Ioc hp (Nat.succ_le_succ (Nat.zero_le i)) hprop
    exact one_le_padicValNat_of_prime_dvd hp (Nat.centralBinom_ne_zero _) hdvd
  -- Compare cardinality with the valuation sum via the image of `phi`.
  have himg_sub : S.image phi ⊆ R := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmaps i hi
  calc S.card
      = (S.image phi).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.image phi).sum g := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum (fun j hj => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact hone i hi)
    _ ≤ R.sum g :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun i _ _ => Nat.zero_le _)

/--
Conclude divisibility from per-prime valuation inequalities:
if for all primes p, v_p(A) ≤ v_p(B), then A ∣ B.
-/
private lemma dvd_of_padicValNat_le_of_all_primes {A B : ℕ}
    (hA0 : A ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p A ≤ padicValNat p B) :
    A ∣ B := by
  by_cases hB0 : B = 0
  · simp [hB0]
  · refine (Nat.factorization_le_iff_dvd hA0 hB0).1 ?_
    intro q
    by_cases hq : q.Prime
    · have hqv : padicValNat q A ≤ padicValNat q B := h q hq
      have hAeq : padicValNat q A = A.factorization q :=
        padicValNat_eq_factorization_of_prime hq hA0
      have hBeq : padicValNat q B = B.factorization q :=
        padicValNat_eq_factorization_of_prime hq hB0
      simpa [hAeq, hBeq] using hqv
    · simp [Nat.factorization_eq_zero_of_not_prime A hq,
        Nat.factorization_eq_zero_of_not_prime B hq]

/-- Erdős (3): the full chain divides the product of central binoms. -/
private lemma primorialRootChain_dvd_centralProd (n : ℕ) (hn : 0 < n) :
    primorialRootChain n ∣ centralProd n := by
  have hA0 : primorialRootChain n ≠ 0 := by
    unfold primorialRootChain
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    exact (primorial_pos _).ne'
  refine dvd_of_padicValNat_le_of_all_primes hA0 ?_
  intro p hp
  -- v_p(primorialRootChain) = count of k with p ^ k ≤ n
  have hL :
      padicValNat p (primorialRootChain n)
        = (Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n))).card :=
    padicValNat_primorialRootChain_eq_count n p hp
  -- that count ≤ v_p(centralProd)
  have hR :
      (Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n))).card
        ≤ padicValNat p (centralProd n) :=
    padicValNat_centralProd_ge_count n p hn hp
  simpa [hL] using hR

/-! ### E. (4): RHS Product `< 4 ^ n` (Range-form Recursion) -/

private lemma centralProd_lt_four_pow_small (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 10) :
    centralProd n < 4 ^ n := by
  interval_cases n <;> decide

/-
Formalization note:
The recursion for Erdős (4) is written as a `Finset.range` identity so that index shifts
become explicit range-tail rewrites:
`centralProd n = centralBinom (a n 1) * centralProd (nRec n)`.
This avoids repeated off-by-one bookkeeping in product indices.
-/

/-- A helper `n'` used in Erdős recursion. -/
private def nRec (n : ℕ) : ℕ := 2 * a n 2 - 1

/-- For `x ≥ 1` and `d ≥ 1`, `⌈(2x-1)/(2d)⌉ = ⌈x/d⌉`.
    Key identity: `2x - 1 + 2d - 1 = 2(x + d - 1)`, so the numerator factors. -/
private lemma ceilDiv_two_mul_sub_one (x d : ℕ) (hx : 1 ≤ x) (hd : 1 ≤ d) :
    (2 * x - 1) ⌈/⌉ (2 * d) = x ⌈/⌉ d := by
  simp only [Nat.ceilDiv_eq_add_pred_div]
  have h1 : 2 * x - 1 + 2 * d - 1 = 2 * (x + d - 1) := by omega
  rw [h1]
  exact Nat.mul_div_mul_left (x + d - 1) d (by omega : 0 < 2)

/-- Iterated ceiling division: `⌈⌈n/a⌉/b⌉ = ⌈n/(a·b)⌉` for positive `a`, `b`.
    Proved via the Galois connection characterisation of `⌈/⌉`. -/
private lemma ceilDiv_ceilDiv (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (n ⌈/⌉ a) ⌈/⌉ b = n ⌈/⌉ (a * b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  apply le_antisymm
  · apply (ceilDiv_le_iff_le_mul hb).mpr
    apply (ceilDiv_le_iff_le_mul ha).mpr
    have h := (ceilDiv_le_iff_le_mul hab).mp (le_refl (n ⌈/⌉ (a * b)))
    calc n ≤ a * b * (n ⌈/⌉ (a * b)) := h
         _ = a * (b * (n ⌈/⌉ (a * b))) := Nat.mul_assoc a b _
  · apply (ceilDiv_le_iff_le_mul hab).mpr
    have h1 := (ceilDiv_le_iff_le_mul ha).mp (le_refl (n ⌈/⌉ a))
    have h2 := (ceilDiv_le_iff_le_mul hb).mp (le_refl ((n ⌈/⌉ a) ⌈/⌉ b))
    calc n ≤ a * (n ⌈/⌉ a) := h1
         _ ≤ a * (b * ((n ⌈/⌉ a) ⌈/⌉ b)) := Nat.mul_le_mul_left a h2
         _ = a * b * ((n ⌈/⌉ a) ⌈/⌉ b) := (Nat.mul_assoc a b _).symm

private lemma a_shift_for_rec (n : ℕ) (hn : 10 < n) (j : ℕ) :
    a (nRec n) (j + 1) = a n (j + 2) := by
  -- Convert `a` to `⌈/⌉` form
  simp only [a_eq_ceilDiv]
  -- Goal: nRec n ⌈/⌉ 2 ^ (j + 1) = n ⌈/⌉ 2 ^ (j + 2)
  have hx : 1 ≤ n ⌈/⌉ 2 ^ 2 := by
    rw [← a_eq_ceilDiv]; unfold a; omega
  have hnrec_eq : nRec n = 2 * (n ⌈/⌉ 2 ^ 2) - 1 := by
    unfold nRec; rw [a_eq_ceilDiv]
  have hdj : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
  have h2j_pos : (0 : ℕ) < 2 ^ j := Nat.lt_of_lt_of_le Nat.zero_lt_one hdj
  -- Rewrite LHS: nRec n = 2x-1 and 2 ^ (j + 1) = 2 * 2 ^ j
  conv_lhs =>
    rw [hnrec_eq, show (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j from
      by rw [pow_succ]; exact Nat.mul_comm _ _]
  -- Apply identity 1: ⌈(2x-1)/(2d)⌉ = ⌈x/d⌉
  rw [ceilDiv_two_mul_sub_one (n ⌈/⌉ 2 ^ 2) (2 ^ j) hx hdj]
  -- Apply identity 2: ⌈⌈n/2 ^ 2⌉/2 ^ j⌉ = ⌈n/(2 ^ 2 * 2 ^ j)⌉
  rw [ceilDiv_ceilDiv n (2 ^ 2) (2 ^ j) (by decide) h2j_pos]
  -- Simplify: 2 ^ 2 * 2 ^ j = 2 ^ (j + 2)
  show n ⌈/⌉ (2 ^ 2 * 2 ^ j) = n ⌈/⌉ 2 ^ (j + 2)
  congr 1
  rw [← pow_add, Nat.add_comm]

private lemma nRec_gt_one (n : ℕ) (hn : 10 < n) : 1 < nRec n := by
  unfold nRec a; omega

private lemma ceilDiv_two_gt_one (n : ℕ) (hn : 10 < n) : 1 < n ⌈/⌉ 2 := by
  simp [Nat.ceilDiv_eq_add_pred_div]; omega

private lemma clog_eq_clog_ceilDiv_add_one (n : ℕ) (hn : 1 < n) :
    Nat.clog 2 n = Nat.clog 2 (n ⌈/⌉ 2) + 1 := by
  rw [Nat.clog_of_one_lt (by omega : (1 : ℕ) < 2) hn, Nat.ceilDiv_eq_add_pred_div]

private lemma nRec_ceilDiv_two_eq (n : ℕ) (hn : 10 < n) :
    (nRec n) ⌈/⌉ 2 = n ⌈/⌉ 4 := by
  have h1 : (nRec n) ⌈/⌉ (2 ^ 1) = n ⌈/⌉ (2 ^ 2) := by
    rw [← a_eq_ceilDiv, ← a_eq_ceilDiv]
    exact a_shift_for_rec n hn 0
  simpa using h1

private lemma m_rec (n : ℕ) (hn : 10 < n) :
    m (nRec n) + 1 = m n := by
  -- Strategy: show both sides equal Nat.clog 2 (n ⌈/⌉ 4) + 2
  -- RHS: clog 2 n = clog 2 (n ⌈/⌉ 2) + 1 = clog 2 ((n ⌈/⌉ 2) ⌈/⌉ 2) + 2
  --                = clog 2 (n ⌈/⌉ 4) + 2     [by ceilDiv_ceilDiv]
  -- LHS: clog 2 (nRec n) + 1 = (clog 2 ((nRec n) ⌈/⌉ 2) + 1) + 1
  --                = clog 2 (n ⌈/⌉ 4) + 2       [by a_shift_for_rec]
  have hn1 : 1 < n := by omega
  have hn_cd2 : 1 < n ⌈/⌉ 2 := ceilDiv_two_gt_one n hn
  have hnRec1 : 1 < nRec n := nRec_gt_one n hn
  -- RHS expansion
  have rhs1 : m n = Nat.clog 2 (n ⌈/⌉ 2) + 1 :=
    clog_eq_clog_ceilDiv_add_one n hn1
  have rhs2 : Nat.clog 2 (n ⌈/⌉ 2) = Nat.clog 2 ((n ⌈/⌉ 2) ⌈/⌉ 2) + 1 :=
    clog_eq_clog_ceilDiv_add_one (n ⌈/⌉ 2) hn_cd2
  have rhs3 : (n ⌈/⌉ 2) ⌈/⌉ 2 = n ⌈/⌉ 4 := by
    have := ceilDiv_ceilDiv n 2 2 (by omega) (by omega)
    simpa using this
  -- LHS expansion
  have lhs1 : m (nRec n) = Nat.clog 2 ((nRec n) ⌈/⌉ 2) + 1 :=
    clog_eq_clog_ceilDiv_add_one (nRec n) hnRec1
  have lhs2 : (nRec n) ⌈/⌉ 2 = n ⌈/⌉ 4 :=
    nRec_ceilDiv_two_eq n hn
  -- Combine
  rw [lhs1, lhs2, ← rhs3, ← rhs2, ← rhs1]

private lemma centralProd_rec (n : ℕ) (hn : 10 < n) :
    centralProd n
      = Nat.centralBinom (a n 1) * centralProd (nRec n) := by
  unfold centralProd
  rw [← m_rec n hn]
  rw [Finset.prod_range_succ']
  have htail :
      (∏ k ∈ Finset.range (m (nRec n)), Nat.centralBinom (a n (k + 2)))
        = (∏ k ∈ Finset.range (m (nRec n)), Nat.centralBinom (a (nRec n) (k + 1))) := by
    refine Finset.prod_congr rfl ?_
    intro k _hk
    rw [a_shift_for_rec n hn k]
  rw [htail]
  ring

private lemma centralBinom_lt_four_pow_pred (t : ℕ) (ht : 5 ≤ t) :
    Nat.centralBinom t < 4 ^ (t-1) := by
  have haux : ∀ k : ℕ, Nat.centralBinom (5 + k) < 4 ^ (4 + k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have hcoef : 2 * (2 * (5 + k) + 1) ≤ 4 * (5 + k + 1) := by omega
        have hmul :
            (5 + k + 1) * Nat.centralBinom (5 + k + 1)
              ≤ (5 + k + 1) * (4 * Nat.centralBinom (5 + k)) := by
          calc
            (5 + k + 1) * Nat.centralBinom (5 + k + 1)
                = (2 * (2 * (5 + k) + 1)) * Nat.centralBinom (5 + k) := by
                    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
                      (Nat.succ_mul_centralBinom_succ (5 + k))
            _ ≤ (4 * (5 + k + 1)) * Nat.centralBinom (5 + k) :=
                Nat.mul_le_mul_right _ hcoef
            _ = (5 + k + 1) * (4 * Nat.centralBinom (5 + k)) := by
                simp [Nat.mul_assoc, Nat.mul_left_comm]
        have hle : Nat.centralBinom (5 + k + 1) ≤ 4 * Nat.centralBinom (5 + k) :=
          Nat.le_of_mul_le_mul_left hmul (by omega)
        have hlt : 4 * Nat.centralBinom (5 + k) < 4 * 4 ^ (4 + k) :=
          Nat.mul_lt_mul_of_pos_left ih (by decide)
        have : Nat.centralBinom (5 + k + 1) < 4 * 4 ^ (4 + k) := lt_of_le_of_lt hle hlt
        simpa [Nat.pow_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm,
          Nat.mul_left_comm, Nat.mul_assoc] using this
  rcases Nat.exists_eq_add_of_le ht with ⟨k, rfl⟩
  simpa [Nat.add_sub_assoc, Nat.zero_lt_succ] using haux k

private lemma exp_bound (n : ℕ) (hn : 10 < n) :
    a n 1 + 2 * a n 2 - 2 ≤ n := by
  -- paper: `a1 + 2a2 - 2 ≤ 2a1 - 1 ≤ n`
  unfold a
  omega

/-- Erdős (4): `∏ (2a_i choose a_i) < 4 ^ n`. -/
private lemma centralProd_lt_four_pow (n : ℕ) (hn : 0 < n) :
    centralProd n < 4 ^ n := by
  -- Strong induction on n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn10 : n ≤ 10
    · exact centralProd_lt_four_pow_small n hn hn10
    · push_neg at hn10
      -- n > 10
      have hnrec_lt : nRec n < n := by unfold nRec a; omega
      have hnrec_pos : 0 < nRec n := by unfold nRec a; omega
      have ha1_ge : 5 ≤ a n 1 := by unfold a; omega
      -- Apply the recursion
      rw [centralProd_rec n hn10]
      -- centralBinom (a n 1) < 4 ^ (a n 1 - 1)
      have h_cb : Nat.centralBinom (a n 1) < 4 ^ (a n 1 - 1) :=
        centralBinom_lt_four_pow_pred (a n 1) ha1_ge
      -- centralProd (nRec n) < 4 ^ (nRec n) by inductive hypothesis
      have h_ih : centralProd (nRec n) < 4 ^ (nRec n) :=
        ih (nRec n) hnrec_lt hnrec_pos
      -- Combine: product < 4 ^ (a n 1 - 1) * 4 ^ (nRec n)
      have h_prod : Nat.centralBinom (a n 1) * centralProd (nRec n)
          < 4 ^ (a n 1 - 1) * 4 ^ (nRec n) :=
        Nat.mul_lt_mul_of_le_of_lt (le_of_lt h_cb) h_ih (by positivity)
      -- 4 ^ (a n 1 - 1) * 4 ^ (nRec n) = 4 ^ (a n 1 - 1 + nRec n)
      have h_pow : 4 ^ (a n 1 - 1) * 4 ^ (nRec n) = 4 ^ (a n 1 - 1 + nRec n) :=
        (pow_add 4 _ _).symm
      -- a n 1 - 1 + nRec n ≤ n (from exp_bound, unwinding definitions)
      have h_exp : a n 1 - 1 + nRec n ≤ n := by
        have := exp_bound n hn10
        unfold nRec a at *; omega
      -- 4 ^ (a n 1 - 1 + nRec n) ≤ 4 ^ n
      have h_le : 4 ^ (a n 1 - 1 + nRec n) ≤ 4 ^ n :=
        Nat.pow_le_pow_right (by norm_num : 0 < 4) h_exp
      calc Nat.centralBinom (a n 1) * centralProd (nRec n)
          < 4 ^ (a n 1 - 1) * 4 ^ (nRec n) := h_prod
        _ = 4 ^ (a n 1 - 1 + nRec n) := h_pow
        _ ≤ 4 ^ n := h_le

/-! ### F. (1') from (3) + (4) -/

/-- Erdős (1'): `primorialRootChain n < 4 ^ n`. -/
theorem primorialRootChain_lt_four_pow (n : ℕ) (hn : 0 < n) :
    primorialRootChain n < 4 ^ n := by
  have hdiv : primorialRootChain n ∣ centralProd n := primorialRootChain_dvd_centralProd n hn
  have hlt  : centralProd n < 4 ^ n := centralProd_lt_four_pow n hn
  have hpos : 0 < centralProd n := by
    unfold centralProd
    refine Finset.prod_pos ?_
    intro j hj
    exact Nat.centralBinom_pos _
  have hle : primorialRootChain n ≤ centralProd n :=
    Nat.le_of_dvd hpos hdiv
  exact lt_of_le_of_lt hle hlt
/-! ## 6. Paper (6): mixed chain for envelope when k > √n -/

/-- Tail of the mixed chain (paper (6)): root levels `ℓ+1 ≥ 2`.
The `erase 0` removes level `ℓ = 0` (i.e. exponent `1`), and later we split this tail
into odd/even `ℓ` to compare with chains at `k` and `√n`. -/
private def tailChain (n : ℕ) : ℕ :=
  Finset.prod ((Finset.range (m n)).erase 0) (fun ℓ => primorial (iroot (ℓ + 1) n))
  -- `erase 0` makes ℓ start at 1 so exponent starts at 2

/-- Paper (6) mixed chain decomposition:
`mixedChain n k = primorial k * tailChain n`. -/
def mixedChain (n k : ℕ) : ℕ := primorial k * tailChain n

private lemma mixedChain_eq_mul_tail (n k : ℕ) :
    mixedChain n k = primorial k * tailChain n := rfl

private lemma iroot_even_le_sqrt (n t : ℕ) (ht : 0 < t) :
    iroot (2 * t) n ≤ iroot t (Nat.sqrt n) := by
  have h2t : 0 < 2 * t := by omega
  have hpow : (iroot (2 * t) n) ^ (2 * t) ≤ n := iroot_spec_le h2t
  have hpow' : ((iroot (2 * t) n) ^ t) ^ 2 ≤ n := by
    calc
      ((iroot (2 * t) n) ^ t) ^ 2 = (iroot (2 * t) n) ^ (t * 2) := by rw [pow_mul]
      _ = (iroot (2 * t) n) ^ (2 * t) := by rw [Nat.mul_comm]
      _ ≤ n := hpow
  have hsqrt : (iroot (2 * t) n) ^ t ≤ Nat.sqrt n :=
    (Nat.le_sqrt).2 (by simpa [pow_two] using hpow')
  exact (Nat.le_nthRoot_iff (Nat.ne_zero_of_lt ht)).2 hsqrt

private lemma iroot_odd_le_of_nsq_lt_kcube
    {n k t : ℕ} (hn : 0 < n) (hnk : n ^ 2 < k ^ 3) (ht : 1 ≤ t) :
    iroot (2 * t + 1) n ≤ iroot (t + 1) k := by
  let r := iroot (2 * t + 1) n
  have hrpow : r ^ (2 * t + 1) ≤ n := by
    dsimp [r]
    exact iroot_spec_le (n := n) (ℓ := 2 * t + 1) (by omega)
  have hrpow2 : r ^ (2 * (2 * t + 1)) ≤ n ^ 2 := by
    have hpow2 : (r ^ (2 * t + 1)) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hrpow 2
    have hpow2' : r ^ ((2 * t + 1) * 2) ≤ n ^ 2 := by
      simpa [pow_mul] using hpow2
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hpow2'
  have hr_pos : 0 < r := by
    have h1 : 1 ^ (2 * t + 1) ≤ n := by
      simp only [one_pow]
      omega
    have hle1 : 1 ≤ r := (Nat.le_nthRoot_iff (by omega)).2 h1
    exact Nat.succ_le_iff.mp hle1
  have hexp_le : 3 * (t + 1) ≤ 2 * (2 * t + 1) := by omega
  have hrpow3 : r ^ (3 * (t + 1)) ≤ r ^ (2 * (2 * t + 1)) :=
    Nat.pow_le_pow_right hr_pos hexp_le
  have hlt3 : r ^ (3 * (t + 1)) < k ^ 3 :=
    lt_of_le_of_lt (le_trans hrpow3 hrpow2) hnk
  have hr_t1_le_k : r ^ (t + 1) ≤ k := by
    have hlt_cube : (r ^ (t + 1)) ^ 3 < k ^ 3 := by
      simpa [pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlt3
    exact le_of_lt ((Nat.pow_left_strictMono (by decide : (3 : ℕ) ≠ 0)).lt_iff_lt.mp hlt_cube)
  exact (Nat.le_nthRoot_iff (by omega)).2 hr_t1_le_k

private lemma iroot_eq_one_of_m_le
    {x j : ℕ} (hx : 0 < x) (hj : m x ≤ j) : iroot (j + 1) x = 1 := by
  have hx_le_pow : x ≤ 2 ^ (m x) := by
    simpa [m] using (Nat.le_pow_clog (b := 2) (hb := by decide) x)
  have hpow_lt : 2 ^ (m x) < 2 ^ (j + 1) := by
    have hlt_exp : m x < j + 1 := by omega
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt_exp
  have hx_lt_pow : x < 2 ^ (j + 1) := lt_of_le_of_lt hx_le_pow hpow_lt
  have hroot_le_one : iroot (j + 1) x ≤ 1 := by
    by_contra hnot
    have hge_two : 2 ≤ iroot (j + 1) x := by omega
    have h2pow_le : 2 ^ (j + 1) ≤ (iroot (j + 1) x) ^ (j + 1) :=
      Nat.pow_le_pow_left hge_two (j + 1)
    have hrootpow_le_x : (iroot (j + 1) x) ^ (j + 1) ≤ x :=
      iroot_spec_le (n := x) (ℓ := j + 1) (by omega)
    exact (not_lt_of_ge (le_trans h2pow_le hrootpow_le_x)) hx_lt_pow
  have hroot_pos : 1 ≤ iroot (j + 1) x := by
    have h1pow : 1 ^ (j + 1) ≤ x := by
      simp only [one_pow]
      omega
    exact (Nat.le_nthRoot_iff (by omega)).2 h1pow
  omega

private lemma rootChain_range_eq_rootChain {x L : ℕ} (hx : 0 < x) (hL : m x ≤ L) :
    (∏ j ∈ Finset.range L, primorial (iroot (j + 1) x)) = primorialRootChain x := by
  have hsplit :
      (∏ j ∈ Finset.range L, primorial (iroot (j + 1) x))
        = (∏ j ∈ Finset.range (m x), primorial (iroot (j + 1) x))
            * (∏ j ∈ Finset.range (L - m x), primorial (iroot (m x + j + 1) x)) := by
    have hsplit0 :=
      Finset.prod_range_add (f := fun j => primorial (iroot (j + 1) x)) (n := m x) (m := L - m x)
    simpa [Nat.add_sub_of_le hL, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsplit0
  rw [hsplit]
  have htail_one : (∏ j ∈ Finset.range (L - m x), primorial (iroot (m x + j + 1) x)) = 1 := by
    refine Finset.prod_eq_one ?_
    intro j hj
    have hmj : m x ≤ m x + j := Nat.le_add_right _ _
    have hroot1 : iroot (m x + j + 1) x = 1 := iroot_eq_one_of_m_le hx hmj
    have hprim1 : primorial 1 = 1 := by decide
    simp [hroot1, hprim1]
  rw [htail_one]
  simp [primorialRootChain, iroot]

private lemma primorial_mono {a b : ℕ} (h : a ≤ b) : primorial a ≤ primorial b := by
  have ha : primorial a = ∏ p ∈ (Finset.range (a + 1)).filter Nat.Prime, p := by
    simpa using (primorial.eq_1 a)
  have hb : primorial b = ∏ p ∈ (Finset.range (b + 1)).filter Nat.Prime, p := by
    simpa using (primorial.eq_1 b)
  rw [ha, hb]
  let Sa : Finset ℕ := (Finset.range (a + 1)).filter Nat.Prime
  let Sb : Finset ℕ := (Finset.range (b + 1)).filter Nat.Prime
  have hsub : Sa ⊆ Sb := by
    intro p hp
    have hp_range : p ∈ Finset.range (a + 1) := (Finset.mem_filter.mp hp).1
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_lt : p < a + 1 := Finset.mem_range.mp hp_range
    have hp_lt_b : p < b + 1 := lt_of_lt_of_le hp_lt (Nat.succ_le_succ h)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt_b, hp_prime⟩
  have hsplit := Finset.prod_sdiff (s₁ := Sa) (s₂ := Sb) (f := fun p => p) hsub
  have hpos : 0 < ∏ p ∈ Sb \ Sa, p := by
    refine Finset.prod_pos ?_
    intro p hp
    have hp_mem_sb : p ∈ Sb := (Finset.mem_sdiff.mp hp).1
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_mem_sb).2
    exact hp_prime.pos
  calc
    ∏ p ∈ Sa, p ≤ (∏ p ∈ Sb \ Sa, p) * ∏ p ∈ Sa, p := Nat.le_mul_of_pos_left _ hpos
    _ = ∏ p ∈ Sb, p := hsplit

private lemma half_inj_on_odd {a b : ℕ}
    (ha : a % 2 = 1) (hb : b % 2 = 1) (h : a / 2 = b / 2) : a = b := by
  omega

private lemma half_inj_on_even {a b : ℕ}
    (ha : a % 2 = 0) (hb : b % 2 = 0) (h : a / 2 = b / 2) : a = b := by
  omega

private lemma tail_split (n : ℕ) :
    tailChain n
      = (∏ ℓ ∈ ((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 1),
          primorial (iroot (ℓ + 1) n))
          * (∏ ℓ ∈ ((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 0),
              primorial (iroot (ℓ + 1) n)) := by
  let S : Finset ℕ := (Finset.range (m n)).erase 0
  let f : ℕ → ℕ := fun ℓ => primorial (iroot (ℓ + 1) n)
  have hsplit0 :
      (∏ ℓ ∈ S.filter (fun ℓ => ℓ % 2 = 1), f ℓ)
        * (∏ ℓ ∈ S.filter (fun ℓ => ¬ ℓ % 2 = 1), f ℓ)
        = ∏ ℓ ∈ S, f ℓ := by
    simpa using
      (Finset.prod_filter_mul_prod_filter_not (s := S) (f := f) (p := fun ℓ => ℓ % 2 = 1))
  have hfilter_eq : S.filter (fun ℓ => ¬ ℓ % 2 = 1) = S.filter (fun ℓ => ℓ % 2 = 0) := by
    ext ℓ
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hℓS
    constructor
    · intro hnot
      rcases Nat.mod_two_eq_zero_or_one ℓ with h0 | h1
      · exact h0
      · exact False.elim (hnot h1)
    · intro h0 h1
      omega
  have hsplit1 :
      (∏ ℓ ∈ S.filter (fun ℓ => ℓ % 2 = 1), f ℓ)
        * (∏ ℓ ∈ S.filter (fun ℓ => ℓ % 2 = 0), f ℓ)
        = ∏ ℓ ∈ S, f ℓ := by
    simpa [hfilter_eq] using hsplit0
  dsimp [tailChain, S, f]
  exact hsplit1.symm

private lemma tail_even_le_root_range (n : ℕ) :
    (∏ ℓ ∈ (((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 1)),
        primorial (iroot (ℓ + 1) n))
      ≤ (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n))) := by
  let Se : Finset ℕ := (((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 1))
  have hterm :
      (∏ ℓ ∈ Se, primorial (iroot (ℓ + 1) n))
        ≤ (∏ ℓ ∈ Se, primorial (iroot (ℓ / 2 + 1) (Nat.sqrt n))) := by
    refine Finset.prod_le_prod' ?_
    intro ℓ hℓ
    have hℓ' : ℓ ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 1)) := by
      simpa [Se] using hℓ
    have hodd : ℓ % 2 = 1 := (Finset.mem_filter.mp hℓ').2
    have hcmp0 : iroot (2 * (ℓ / 2 + 1)) n ≤ iroot (ℓ / 2 + 1) (Nat.sqrt n) :=
      iroot_even_le_sqrt n (ℓ / 2 + 1) (by omega)
    have hcmp : iroot (ℓ + 1) n ≤ iroot (ℓ / 2 + 1) (Nat.sqrt n) := by
      have hodd_formula : ℓ + 1 = 2 * (ℓ / 2 + 1) := by omega
      simpa [hodd_formula] using hcmp0
    exact primorial_mono hcmp
  have hinj : Set.InjOn (fun ℓ : ℕ => ℓ / 2) ↑Se := by
    intro a ha b hb hab
    have ha' : a ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 1)) := by
      simpa [Se] using ha
    have hb' : b ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 1)) := by
      simpa [Se] using hb
    exact half_inj_on_odd (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 hab
  have himage :
      (∏ j ∈ Se.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) (Nat.sqrt n)))
        = (∏ ℓ ∈ Se, primorial (iroot (ℓ / 2 + 1) (Nat.sqrt n))) := by
    simpa using (Finset.prod_image (s := Se) (g := fun ℓ : ℕ => ℓ / 2)
      (f := fun j : ℕ => primorial (iroot (j + 1) (Nat.sqrt n))) hinj)
  have hsubset : Se.image (fun ℓ : ℕ => ℓ / 2) ⊆ Finset.range (m n) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨ℓ, hℓSe, rfl⟩
    have hℓ' : ℓ ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 1)) := by
      simpa [Se] using hℓSe
    have hℓlt : ℓ < m n :=
      Finset.mem_range.mp ((Finset.mem_erase.mp (Finset.mem_filter.mp hℓ').1).2)
    exact Finset.mem_range.mpr (by omega)
  have hsubset_prod :
      (∏ j ∈ Se.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) (Nat.sqrt n)))
        ≤ (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n))) := by
    have hsplit := Finset.prod_sdiff
      (s₁ := Se.image (fun ℓ : ℕ => ℓ / 2))
      (s₂ := Finset.range (m n))
      (f := fun j : ℕ => primorial (iroot (j + 1) (Nat.sqrt n))) hsubset
    have hpos :
        0 < ∏ j ∈ Finset.range (m n) \ Se.image (fun ℓ : ℕ => ℓ / 2),
            primorial (iroot (j + 1) (Nat.sqrt n)) := by
      refine Finset.prod_pos ?_
      intro j hj
      exact primorial_pos _
    calc
      (∏ j ∈ Se.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) (Nat.sqrt n)))
          ≤ (∏ j ∈ Finset.range (m n) \ Se.image (fun ℓ : ℕ => ℓ / 2),
                primorial (iroot (j + 1) (Nat.sqrt n)))
              * (∏ j ∈ Se.image (fun ℓ : ℕ => ℓ / 2),
                    primorial (iroot (j + 1) (Nat.sqrt n))) :=
            Nat.le_mul_of_pos_left _ hpos
      _ = (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n))) := hsplit
  calc
    (∏ ℓ ∈ Se, primorial (iroot (ℓ + 1) n))
        ≤ (∏ ℓ ∈ Se, primorial (iroot (ℓ / 2 + 1) (Nat.sqrt n))) := hterm
    _ = (∏ j ∈ Se.image (fun ℓ : ℕ => ℓ / 2),
            primorial (iroot (j + 1) (Nat.sqrt n))) := by
      symm
      exact himage
    _ ≤ (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n))) := hsubset_prod

private lemma tail_odd_le_tail_range_k {n k : ℕ} (hn : 0 < n) (hnk : n ^ 2 < k ^ 3) :
    (∏ ℓ ∈ (((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 0)),
        primorial (iroot (ℓ + 1) n))
      ≤ (∏ j ∈ ((Finset.range (m n)).erase 0), primorial (iroot (j + 1) k)) := by
  let So : Finset ℕ := (((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 0))
  have hterm :
      (∏ ℓ ∈ So, primorial (iroot (ℓ + 1) n))
        ≤ (∏ ℓ ∈ So, primorial (iroot (ℓ / 2 + 1) k)) := by
    refine Finset.prod_le_prod' ?_
    intro ℓ hℓ
    have hℓ' : ℓ ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 0)) := by
      simpa [So] using hℓ
    have heven : ℓ % 2 = 0 := (Finset.mem_filter.mp hℓ').2
    have hnonzero : ℓ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hℓ').1).1
    have ht : 1 ≤ ℓ / 2 := by omega
    have hcmp0 : iroot (2 * (ℓ / 2) + 1) n ≤ iroot (ℓ / 2 + 1) k :=
      iroot_odd_le_of_nsq_lt_kcube hn hnk ht
    have hcmp : iroot (ℓ + 1) n ≤ iroot (ℓ / 2 + 1) k := by
      have heven_formula : ℓ + 1 = 2 * (ℓ / 2) + 1 := by omega
      simpa [heven_formula] using hcmp0
    exact primorial_mono hcmp
  have hinj : Set.InjOn (fun ℓ : ℕ => ℓ / 2) ↑So := by
    intro a ha b hb hab
    have ha' : a ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 0)) := by
      simpa [So] using ha
    have hb' : b ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 0)) := by
      simpa [So] using hb
    exact half_inj_on_even (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 hab
  have himage :
      (∏ j ∈ So.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) k))
        = (∏ ℓ ∈ So, primorial (iroot (ℓ / 2 + 1) k)) := by
    simpa using (Finset.prod_image (s := So) (g := fun ℓ : ℕ => ℓ / 2)
      (f := fun j : ℕ => primorial (iroot (j + 1) k)) hinj)
  have hsubset : So.image (fun ℓ : ℕ => ℓ / 2) ⊆ ((Finset.range (m n)).erase 0) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨ℓ, hℓSo, rfl⟩
    have hℓ' : ℓ ∈ (((Finset.range (m n)).erase 0).filter (fun t => t % 2 = 0)) := by
      simpa [So] using hℓSo
    have hℓlt : ℓ < m n :=
      Finset.mem_range.mp ((Finset.mem_erase.mp (Finset.mem_filter.mp hℓ').1).2)
    have hℓne : ℓ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hℓ').1).1
    have heven : ℓ % 2 = 0 := (Finset.mem_filter.mp hℓ').2
    have hjlt : ℓ / 2 < m n := by omega
    have hjpos : 0 < ℓ / 2 := by omega
    have hjne : ℓ / 2 ≠ 0 := Nat.ne_of_gt hjpos
    exact Finset.mem_erase.mpr ⟨hjne, Finset.mem_range.mpr hjlt⟩
  have hsubset_prod :
      (∏ j ∈ So.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) k))
        ≤ (∏ j ∈ ((Finset.range (m n)).erase 0), primorial (iroot (j + 1) k)) := by
    have hsplit := Finset.prod_sdiff
      (s₁ := So.image (fun ℓ : ℕ => ℓ / 2))
      (s₂ := (Finset.range (m n)).erase 0)
      (f := fun j : ℕ => primorial (iroot (j + 1) k)) hsubset
    have hpos :
        0 < ∏ j ∈ ((Finset.range (m n)).erase 0) \ So.image (fun ℓ : ℕ => ℓ / 2),
            primorial (iroot (j + 1) k) := by
      refine Finset.prod_pos ?_
      intro j hj
      exact primorial_pos _
    calc
      (∏ j ∈ So.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) k))
          ≤ (∏ j ∈ ((Finset.range (m n)).erase 0) \ So.image (fun ℓ : ℕ => ℓ / 2),
                primorial (iroot (j + 1) k))
              * (∏ j ∈ So.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) k)) :=
            Nat.le_mul_of_pos_left _ hpos
      _ = (∏ j ∈ ((Finset.range (m n)).erase 0), primorial (iroot (j + 1) k)) := hsplit
  calc
    (∏ ℓ ∈ So, primorial (iroot (ℓ + 1) n))
        ≤ (∏ ℓ ∈ So, primorial (iroot (ℓ / 2 + 1) k)) := hterm
    _ = (∏ j ∈ So.image (fun ℓ : ℕ => ℓ / 2), primorial (iroot (j + 1) k)) := by
      symm
      exact himage
    _ ≤ (∏ j ∈ ((Finset.range (m n)).erase 0), primorial (iroot (j + 1) k)) := hsubset_prod

/-- Paper (6): if `k > √n`, `k ≤ n`, and `n ^ 2 < k ^ 3`, then
`mixedChain n k < 4 ^ (k + √n)`. -/
lemma mixedChain_lt_four_pow_add_sqrt
    {n k : ℕ} (hn : 0 < n) (hk_le : k ≤ n) (hk : Nat.sqrt n < k)
    (hnk : n ^ 2 < k ^ 3) :
    mixedChain n k < 4 ^ (k + Nat.sqrt n) := by
  let Se : Finset ℕ :=
    (((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 1))
  let So : Finset ℕ :=
    (((Finset.range (m n)).erase 0).filter (fun ℓ => ℓ % 2 = 0))
  let evenPart : ℕ := ∏ ℓ ∈ Se, primorial (iroot (ℓ + 1) n)
  let oddPart  : ℕ := ∏ ℓ ∈ So, primorial (iroot (ℓ + 1) n)
  have htail_split : tailChain n = evenPart * oddPart := by
    have hsplit := tail_split n
    simpa [Se, So, evenPart, oddPart] using hsplit
  have hsqrt_pos : 0 < Nat.sqrt n := Nat.sqrt_pos.2 hn
  have hk_pos : 0 < k := lt_trans hsqrt_pos hk
  have hgt1n : 1 < n := by
    by_contra hnot
    have hn_le1 : n ≤ 1 := Nat.le_of_not_gt hnot
    have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    have hk_gt1 : 1 < k := by simpa using hk
    have hk_le1 : k ≤ 1 := by simpa using hk_le
    exact (not_lt_of_ge hk_le1) hk_gt1
  have hm_pos : 0 < m n := by
    simpa [m] using (Nat.clog_pos (by decide : 1 < 2) hgt1n)
  have h0mem : 0 ∈ Finset.range (m n) := Finset.mem_range.mpr hm_pos
  have heven_le_range :
      evenPart ≤ (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n))) := by
    simpa [Se, evenPart] using tail_even_le_root_range n
  have hodd_le_tail_range :
      oddPart ≤ (∏ j ∈ (Finset.range (m n)).erase 0, primorial (iroot (j + 1) k)) := by
    simpa [So, oddPart] using tail_odd_le_tail_range_k (n := n) (k := k) hn hnk
  have hk_odd_le_range :
      primorial k * oddPart ≤ (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) k)) := by
    have hmul_le : primorial k * oddPart
        ≤ primorial k * (∏ j ∈ (Finset.range (m n)).erase 0, primorial (iroot (j + 1) k)) :=
      Nat.mul_le_mul_left _ hodd_le_tail_range
    have hsplit_k :
        primorial k * (∏ j ∈ (Finset.range (m n)).erase 0, primorial (iroot (j + 1) k))
        = (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) k)) := by
      have hmul := Finset.mul_prod_erase (s := Finset.range (m n))
        (f := fun j => primorial (iroot (j + 1) k)) h0mem
      simpa [iroot] using hmul
    exact hmul_le.trans_eq hsplit_k
  have hm_k_le_m_n : m k ≤ m n := by
    unfold m
    exact Nat.clog_mono (hc := by decide) (hb := by decide) hk_le
  have hm_sqrt_le_m_n : m (Nat.sqrt n) ≤ m n := by
    unfold m
    exact Nat.clog_mono (hc := by decide) (hb := by decide) (Nat.sqrt_le_self n)
  have hk_range_eq :
      (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) k)) = primorialRootChain k :=
    rootChain_range_eq_rootChain hk_pos hm_k_le_m_n
  have hs_range_eq :
      (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n)))
        = primorialRootChain (Nat.sqrt n) :=
    rootChain_range_eq_rootChain hsqrt_pos hm_sqrt_le_m_n
  have hmix_le_chains :
      mixedChain n k ≤ primorialRootChain k * primorialRootChain (Nat.sqrt n) := by
    have hle_mul : (primorial k * oddPart) * evenPart
        ≤ (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) k))
            * (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n))) := by
      exact Nat.mul_le_mul hk_odd_le_range heven_le_range
    have hmixed_rewrite : mixedChain n k = (primorial k * oddPart) * evenPart := by
      calc
        mixedChain n k = primorial k * tailChain n := rfl
        _ = primorial k * (evenPart * oddPart) := by rw [htail_split]
        _ = (primorial k * oddPart) * evenPart := by ac_rfl
    calc
      mixedChain n k = (primorial k * oddPart) * evenPart := hmixed_rewrite
      _ ≤ (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) k))
            * (∏ j ∈ Finset.range (m n), primorial (iroot (j + 1) (Nat.sqrt n))) := hle_mul
      _ = primorialRootChain k * primorialRootChain (Nat.sqrt n) := by
        rw [hk_range_eq, hs_range_eq]
  have hk_chain_lt : primorialRootChain k < 4 ^ k := primorialRootChain_lt_four_pow k hk_pos
  have hs_chain_lt : primorialRootChain (Nat.sqrt n) < 4 ^ (Nat.sqrt n) :=
    primorialRootChain_lt_four_pow (Nat.sqrt n) hsqrt_pos
  have hs_chain_pos : 0 < primorialRootChain (Nat.sqrt n) := by
    unfold primorialRootChain
    refine Finset.prod_pos ?_
    intro j hj
    exact primorial_pos _
  have h4k_pos : 0 < 4 ^ k := by positivity
  have hprod_lt :
      primorialRootChain k * primorialRootChain (Nat.sqrt n) < 4 ^ k * 4 ^ (Nat.sqrt n) := by
    have hstep1 : primorialRootChain k * primorialRootChain (Nat.sqrt n)
        < 4 ^ k * primorialRootChain (Nat.sqrt n) :=
      Nat.mul_lt_mul_of_pos_right hk_chain_lt hs_chain_pos
    have hstep2 : 4 ^ k * primorialRootChain (Nat.sqrt n)
        < 4 ^ k * 4 ^ (Nat.sqrt n) :=
      Nat.mul_lt_mul_of_pos_left hs_chain_lt h4k_pos
    exact lt_trans hstep1 hstep2
  have hmix_lt_mul : mixedChain n k < 4 ^ k * 4 ^ (Nat.sqrt n) :=
    lt_of_le_of_lt hmix_le_chains hprod_lt
  calc
    mixedChain n k < 4 ^ k * 4 ^ (Nat.sqrt n) := hmix_lt_mul
    _ = 4 ^ (k + Nat.sqrt n) := by rw [← pow_add]

/-- Contradiction envelope in paper (6): `upperBound n k = 4^(k + √n)`. -/
def upperBound (n k : ℕ) : ℕ := 4 ^ (k + Nat.sqrt n)

/-- Envelope is bounded by mixedChain in the regime `k > √n` and `k ≤ n`. -/
lemma prime_power_envelope_le_mixed_chain
    {n k : ℕ} (hn : 0 < n) (hk_le : k ≤ n) (hk : Nat.sqrt n < k) :
    primePowerEnvelope n k ≤ mixedChain n k := by
  have htail0 : tailChain n ≠ 0 := by
    unfold tailChain
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    exact (primorial_pos _).ne'
  have hmix_pos : 0 < mixedChain n k := by
    unfold mixedChain
    refine Nat.mul_pos (primorial_pos _) ?_
    unfold tailChain
    refine Finset.prod_pos ?_
    intro j hj
    exact primorial_pos _
  have hn_gt1 : 1 < n := by
    by_contra hnot
    have hn_le1 : n ≤ 1 := Nat.le_of_not_gt hnot
    have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    have hk_gt1 : 1 < k := by simpa using hk
    have hk_le1 : k ≤ 1 := by simpa using hk_le
    exact (not_lt_of_ge hk_le1) hk_gt1
  have hm_pos : 0 < m n := by
    simpa [m] using (Nat.clog_pos (by decide : 1 < 2) hn_gt1)
  have h0mem : 0 ∈ Finset.range (m n) := Finset.mem_range.mpr hm_pos
  have hroot_split : primorialRootChain n = primorial n * tailChain n := by
    have hmul :
        primorial (Nat.nthRoot (0 + 1) n) *
            Finset.prod ((Finset.range (m n)).erase 0)
              (fun x => primorial (Nat.nthRoot (x + 1) n))
          = Finset.prod (Finset.range (m n)) (fun x => primorial (Nat.nthRoot (x + 1) n)) :=
      Finset.mul_prod_erase (s := Finset.range (m n))
        (f := fun x => primorial (Nat.nthRoot (x + 1) n)) h0mem
    simpa [primorialRootChain, tailChain, iroot] using hmul.symm
  have hA0 : primePowerEnvelope n k ≠ 0 := by
    unfold primePowerEnvelope
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    exact pow_ne_zero _ ((Finset.mem_filter.mp hp).2.ne_zero)
  have hdvd : primePowerEnvelope n k ∣ mixedChain n k := by
    refine dvd_of_padicValNat_le_of_all_primes hA0 ?_
    intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    have henv_val :
        padicValNat p (primePowerEnvelope n k)
          = ∑ q ∈ primesLe k, padicValNat p (q ^ Nat.log q n) := by
      unfold primePowerEnvelope
      classical
      set s : Finset ℕ := primesLe k
      have hsPrime : ∀ q ∈ s, q.Prime := by
        intro q hq
        exact (Finset.mem_filter.mp hq).2
      have hsum :
          padicValNat p (Finset.prod s (fun q => q ^ Nat.log q n))
            = Finset.sum s (fun q => padicValNat p (q ^ Nat.log q n)) := by
        revert hsPrime
        refine Finset.induction_on s ?_ ?_
        · intro _
          simp [padicValNat.one]
        · intro a t ha ih hsPrime
          have haPrime : a.Prime := hsPrime a (by simp)
          have hsPrime_t : ∀ q ∈ t, q.Prime := by
            intro q hq
            exact hsPrime q (by simp [hq])
          have haterm0 : a ^ Nat.log a n ≠ 0 := by
            exact pow_ne_zero _ haPrime.ne_zero
          have hprod0 : Finset.prod t (fun q => q ^ Nat.log q n) ≠ 0 := by
            refine Finset.prod_ne_zero_iff.mpr ?_
            intro q hq
            exact pow_ne_zero _ (hsPrime_t q hq).ne_zero
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            padicValNat.mul haterm0 hprod0, ih hsPrime_t]
      simpa [s] using hsum
    have henv_le_log : padicValNat p (primePowerEnvelope n k) ≤ Nat.log p n := by
      rw [henv_val]
      by_cases hpk_mem : p ∈ primesLe k
      · have hsum_single :
            (∑ q ∈ primesLe k, padicValNat p (q ^ Nat.log q n))
              = padicValNat p (p ^ Nat.log p n) := by
          refine Finset.sum_eq_single_of_mem p hpk_mem ?_
          intro q hq hqne
          have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2
          letI : Fact q.Prime := ⟨hqPrime⟩
          have hpq : p ≠ q := Ne.symm hqne
          simpa [hpq] using
            (padicValNat_prime_prime_pow (p := p) (q := q) (n := Nat.log q n) hpq)
        have hpow :
            padicValNat p (p ^ Nat.log p n) = Nat.log p n := by
          simp
        exact le_of_eq (hsum_single.trans hpow)
      · have hsum0 :
            (∑ q ∈ primesLe k, padicValNat p (q ^ Nat.log q n)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro q hq
          have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2
          letI : Fact q.Prime := ⟨hqPrime⟩
          have hpq : p ≠ q := by
            intro hpq_eq
            apply hpk_mem
            simpa [hpq_eq] using hq
          simpa [hpq] using
            (padicValNat_prime_prime_pow (p := p) (q := q) (n := Nat.log q n) hpq)
        rw [hsum0]
        exact Nat.zero_le _
    by_cases hpk : p ≤ k
    · have hp_le_n : p ≤ n := le_trans hpk hk_le
      have hL_le_m : Nat.log p n ≤ m n := by
        have hc2 : 1 < (2 : ℕ) := by decide
        have hlog2 : Nat.log p n ≤ Nat.log 2 n :=
          Nat.log_anti_left (b := p) (c := 2) (n := n) hc2 hp.two_le
        have hlogclog : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
        simpa [m] using le_trans hlog2 hlogclog
      have hsub :
          Finset.range (Nat.log p n) ⊆
            Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n)) := by
        intro j hj
        have hjL : j < Nat.log p n := Finset.mem_range.mp hj
        have hjpow : p ^ (j + 1) ≤ n :=
          Nat.pow_le_of_le_log (y := n) (x := j + 1) (Nat.ne_of_gt hn)
            (Nat.succ_le_of_lt hjL)
        have hjm : j < m n := lt_of_lt_of_le hjL hL_le_m
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hjpow⟩
      have hcard :
          Nat.log p n ≤
            (Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n))).card := by
        calc
          Nat.log p n = (Finset.range (Nat.log p n)).card := by simp
          _ ≤ (Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n))).card :=
            Finset.card_le_card hsub
      have hroot_count :
          padicValNat p (primorialRootChain n)
            = (Finset.filter (fun j => p ^ (j + 1) ≤ n) (Finset.range (m n))).card :=
        padicValNat_primorialRootChain_eq_count n p hp
      have hlog_le_root : Nat.log p n ≤ padicValNat p (primorialRootChain n) := by
        simpa [hroot_count] using hcard
      have hmix_val :
          padicValNat p (mixedChain n k)
            = (if p ≤ k then 1 else 0) + padicValNat p (tailChain n) := by
        unfold mixedChain
        rw [padicValNat.mul (primorial_pos _).ne' htail0, padicValNat_primorial_prime p k hp]
      have hroot_val :
          padicValNat p (primorialRootChain n)
            = (if p ≤ n then 1 else 0) + padicValNat p (tailChain n) := by
        rw [hroot_split, padicValNat.mul (primorial_pos _).ne' htail0,
          padicValNat_primorial_prime p n hp]
      have hroot_eq_mixed :
          padicValNat p (primorialRootChain n) = padicValNat p (mixedChain n k) := by
        rw [hroot_val, hmix_val, if_pos hp_le_n, if_pos hpk]
      have hlog_le_mixed : Nat.log p n ≤ padicValNat p (mixedChain n k) := by
        calc
          Nat.log p n ≤ padicValNat p (primorialRootChain n) := hlog_le_root
          _ = padicValNat p (mixedChain n k) := hroot_eq_mixed
      exact le_trans henv_le_log hlog_le_mixed
    · have henv_zero : padicValNat p (primePowerEnvelope n k) = 0 := by
        rw [henv_val]
        refine Finset.sum_eq_zero ?_
        intro q hq
        have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2
        letI : Fact q.Prime := ⟨hqPrime⟩
        have hqle : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
        have hpq : p ≠ q := by
          intro hpq_eq
          apply hpk
          simpa [hpq_eq] using hqle
        simpa [hpq] using
          (padicValNat_prime_prime_pow (p := p) (q := q) (n := Nat.log q n) hpq)
      simp [henv_zero]
  exact Nat.le_of_dvd hmix_pos hdvd

/-- Main paper-style upper bound under “no prime > k divides choose”:
if `0 < n`, `k ≤ n`, `k > √n`, and `n ^ 2 < k ^ 3`, then `n.choose k ≤ upperBound n k`. -/
lemma choose_le_upper_bound_of_no_large_prime_large_k
    {n k : ℕ} (hn : 0 < n) (hk_le : k ≤ n) (hk : Nat.sqrt n < k)
    (hnk : n ^ 2 < k ^ 3)
    (hno : NoLargePrimeDividesChoose n k) :
    n.choose k ≤ upperBound n k := by
  have h1 : n.choose k ≤ primePowerEnvelope n k :=
    choose_le_prime_power_envelope_of_no_large_prime (n := n) (k := k) hk_le hno
  have h2 : primePowerEnvelope n k ≤ mixedChain n k :=
    prime_power_envelope_le_mixed_chain (n := n) (k := k) hn hk_le hk
  have h3 : mixedChain n k < upperBound n k := by
    simpa [upperBound] using (mixedChain_lt_four_pow_add_sqrt (n := n) (k := k) hn hk_le hk hnk)
  exact le_trans (le_trans h1 h2) (le_of_lt h3)

/-- Integer lower bound for binomial coefficients:
`n ^ k ≤ (n.choose k) * k ^ k` for `k ≤ n`. -/
lemma pow_le_choose_mul_pow {n k : ℕ} (hk_le : k ≤ n) :
    n ^ k ≤ n.choose k * k ^ k := by
  have hprod :
      Finset.prod (Finset.range k) (fun i => n * (k - i))
        ≤ Finset.prod (Finset.range k) (fun i => k * (n - i)) := by
    exact Finset.prod_le_prod' (fun i hi => by
      have hi_lt : i < k := Finset.mem_range.mp hi
      have hi_le_k : i ≤ k := Nat.le_of_lt hi_lt
      have hi_le_n : i ≤ n := le_trans hi_le_k hk_le
      have hz : (n : ℤ) * ((k - i : ℕ) : ℤ) ≤ (k : ℤ) * ((n - i : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hi_le_k, Int.ofNat_sub hi_le_n]
        have hk_le_z : (k : ℤ) ≤ n := by exact_mod_cast hk_le
        have hnk_nonneg : 0 ≤ (n : ℤ) - k := sub_nonneg.mpr hk_le_z
        have hnik : 0 ≤ (i : ℤ) * ((n : ℤ) - k) :=
          mul_nonneg (by exact_mod_cast (Nat.zero_le i)) hnk_nonneg
        nlinarith
      exact_mod_cast hz)
  have hleft :
      Finset.prod (Finset.range k) (fun i => n * (k - i)) = n ^ k * k.descFactorial k := by
    rw [Finset.prod_mul_distrib]
    simp [Nat.descFactorial_eq_prod_range]
  have hright :
      Finset.prod (Finset.range k) (fun i => k * (n - i)) = k ^ k * n.descFactorial k := by
    rw [Finset.prod_mul_distrib]
    simp [Nat.descFactorial_eq_prod_range]
  have hmain : n ^ k * k.descFactorial k ≤ k ^ k * n.descFactorial k := by
    simpa [hleft, hright] using hprod
  have hmain' : n ^ k * k.factorial ≤ (n.choose k * k ^ k) * k.factorial := by
    calc
      n ^ k * k.factorial = n ^ k * k.descFactorial k := by simp [Nat.descFactorial_self]
      _ ≤ k ^ k * n.descFactorial k := hmain
      _ = k ^ k * (k.factorial * n.choose k) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = (n.choose k * k ^ k) * k.factorial := by ring
  exact Nat.le_of_mul_le_mul_right hmain' (Nat.factorial_pos _)

/-- Cardinality of `primesLe k` agrees with the prime-counting function `π(k)`. -/
lemma card_primesLe_eq_primeCounting (k : ℕ) :
    (primesLe k).card = Nat.primeCounting k := by
  unfold primesLe Nat.primeCounting Nat.primeCounting'
  simp [Nat.count_eq_card_filter_range]

/-- Under `NoLargePrimeDividesChoose`, bound `n.choose k` by `n ^ π(k)`. -/
lemma choose_le_n_pow_primeCounting {n k : ℕ}
    (hk_le : k ≤ n) (hno : NoLargePrimeDividesChoose n k) :
    n.choose k ≤ n ^ Nat.primeCounting k := by
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk_le
    subst hk0
    simp
  · have hn : 0 < n := Nat.pos_iff_ne_zero.mpr hn0
    have hchoose : n.choose k ≤ primePowerEnvelope n k :=
      choose_le_prime_power_envelope_of_no_large_prime hk_le hno
    have henv : primePowerEnvelope n k ≤ ∏ p ∈ primesLe k, n := by
      unfold primePowerEnvelope
      apply Finset.prod_le_prod
      · intro p _
        exact Nat.zero_le _
      · intro p hp
        exact Nat.pow_log_le_self p hn0
    have hpow : (∏ p ∈ primesLe k, n) = n ^ (primesLe k).card := by simp
    calc
      n.choose k ≤ primePowerEnvelope n k := hchoose
      _ ≤ ∏ p ∈ primesLe k, n := henv
      _ = n ^ (primesLe k).card := hpow
      _ = n ^ Nat.primeCounting k := by rw [card_primesLe_eq_primeCounting]

end SylvesterSchur
