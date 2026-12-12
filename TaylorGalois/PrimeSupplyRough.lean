import TaylorGalois.PrimeSupplyRows
import TaylorGalois.PrimeSupplySubprogression

/-!
# Coprime interior indices in a positive proportion of degrees

For each divisor `q` of `n` one can bound the product of the witness
primes whose indices are multiples of `q`. Summing the exponents gives
a sufficient condition in terms of the sum of inverse square roots of
the prime divisors of the degree. This is useful without any assumption
on primes in residue classes.
-/

namespace TaylorGalois.PrimeSupply
open Finset Reciprocal

/-- The cost of discarding the witnesses on a subprogression of step `bq`,
in bits per term. -/
def weight (b q : ℕ) : ℕ := 2 * b + 2 + 4 * q.sqrt

/-- Constant in the sufficient condition on the prime divisors of the degree. -/
def penalty (b : ℕ) : ℕ := 32 * (2 * b + 6)

/-- This sufficient condition for a coprime index depends only on the
denominator and the prime divisors of the degree. -/
def Rough (b n : ℕ) : Prop :=
  (penalty b : ℝ) * (∑ q ∈ n.primeFactors, 1 / Real.sqrt q) ≤ 1

variable {a : ℤ} {b C n q : ℕ}

private theorem step_bits (b q : ℕ) : b * q * ((b + 1) * q) * 3 ≤ 2 ^ weight b q := by
  have hq : q ≤ (2 ^ q.sqrt) ^ 2 := by
    have hl : q < (q.sqrt + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    exact hl.le.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := q.sqrt)) 2)
  have hb := Nat.lt_two_pow_self (n := b)
  calc
    _ ≤ 2 ^ b * (2 ^ q.sqrt) ^ 2 * (2 ^ b * (2 ^ q.sqrt) ^ 2) * 2 ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb.le hq) (Nat.mul_le_mul hb hq)) (by decide)
    _ = _ := by unfold weight; rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring

private theorem bad_weight (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : a.natAbs ≤ n)
    (hq : 0 < q) (hqn : q ∣ n) {s : Finset ℕ}
    (hs : ∀ p ∈ s, ∃ j, Witness a b n p j ∧ q ∣ j) :
    (∏ p ∈ s, p) ≤ 2 ^ (weight b q * (n / q)) := by
  let d := b * q
  have hd : 0 < d := Nat.mul_pos (by omega) hq
  have shift (i : ℕ) :
      (a + d : ℤ) + (d : ℤ) * i = a + (b : ℤ) * ((q * (i + 1) : ℕ) : ℤ) := by
    unfold d; push_cast; ring
  rw [pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left (step_bits b q) _)
  refine large_factors_upper (a := a + d) hd ?_ ?_
  · intro i hi
    rw [shift]
    constructor
    · rw [Int.natAbs_pos]
      intro hz
      have he : a = -((b : ℤ) * ((q * (i + 1) : ℕ) : ℤ)) := eq_neg_of_add_eq_zero_left hz
      exact nonintegral h hb (he.symm ▸ dvd_neg.mpr (dvd_mul_right _ _))
    · apply le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Nat.mul_assoc (b + 1) q, Nat.mul_div_cancel' hqn, Nat.add_mul, one_mul]
      have hlt : q * (i + 1) ≤ n := by
        exact (Nat.mul_le_mul_left q hi).trans (Nat.mul_div_le _ _)
      have := Nat.mul_le_mul_left b hlt
      omega
  · intro p hp
    obtain ⟨j, w, hdj⟩ := hs p hp
    refine ⟨w.prime, lt_of_le_of_lt (Nat.div_le_self _ _) w.large, j / q - 1, ?_, ?_⟩
    · have := Nat.div_le_div_right w.le (c := q)
      have := Nat.div_pos (Nat.le_of_dvd w.pos hdj) hq
      omega
    · have hpos := Nat.div_pos (Nat.le_of_dvd w.pos hdj) hq
      rw [shift, Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdj]
      obtain ⟨c, -, he⟩ := w.special
      rw [he]; exact dvd_mul_left _ _

private theorem weight_term (hq : 0 < q) (hqn : q ∣ n) :
    ((weight b q * (n / q) : ℕ) : ℝ) ≤
      ((2 * b + 6 : ℕ) : ℝ) * (1 / Real.sqrt q) * n := by
  have hq' : (1 : ℝ) ≤ Real.sqrt q :=
    (Real.le_sqrt' (by norm_num)).mpr (by norm_num; exact_mod_cast hq)
  have hs : (q.sqrt : ℝ) ≤ Real.sqrt q :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' q)
  have hw : (weight b q : ℝ) ≤ ((2 * b + 6 : ℕ) : ℝ) * Real.sqrt q := by
    unfold weight; push_cast; nlinarith
  have hmul : ((n / q : ℕ) : ℝ) * q = n := by exact_mod_cast Nat.div_mul_cancel hqn
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ (n / q : ℕ))).trans
  have hpos : 0 < Real.sqrt q := by linarith
  rw [← hmul]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  exact mul_comm _ _

private theorem weight_sum {t : Finset ℕ}
    (ht : ∀ q ∈ t, 0 < q ∧ q ∣ n)
    (hs : (penalty b : ℝ) * (∑ q ∈ t, 1 / Real.sqrt q) ≤ 1) :
    ∑ q ∈ t, weight b q * (n / q) ≤ n / 32 := by
  have h₁ : ((∑ q ∈ t, weight b q * (n / q) : ℕ) : ℝ) ≤
      (↑(2 * b + 6 : ℕ) * ∑ q ∈ t, 1 / Real.sqrt q) * n := by
    rw [Nat.cast_sum, mul_sum, sum_mul]
    exact sum_le_sum fun q hq => weight_term (ht q hq).1 (ht q hq).2
  have h₂ := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
  rw [penalty, Nat.cast_mul, Nat.cast_ofNat] at h₂
  have h₃ : ((∑ q ∈ t, weight b q * (n / q) : ℕ) : ℝ) * 32 ≤ n := by linarith
  rw [Nat.le_div_iff_mul_le (by decide)]
  exact_mod_cast h₃


/-- Avoid any collection of divisors of the degree whose aggregate cost is
small. The set `s` holds any additional forbidden indices. -/
theorem avoid_divisors (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b C ≤ n)
    {t : Finset ℕ} (ht : ∀ q ∈ t, 0 < q ∧ q ∣ n)
    (hs : (penalty b : ℝ) * (∑ q ∈ t, 1 / Real.sqrt q) ≤ 1)
    (s : Finset ℕ) (hcard : s.card ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ j ∉ s ∧ ∀ q ∈ t, ¬ q ∣ j := by
  obtain ⟨S, hprod, hw⟩ := witness_product h hb hn s hcard
  by_contra! hbad
  have hex : ∀ p ∈ S, ∃ q ∈ t, ∃ j, Witness a b n p j ∧ q ∣ j := by
    intro p hp
    obtain ⟨hl, j, hj, w⟩ := hw p hp
    obtain ⟨q, hq, hd⟩ := hbad p j w hl hj
    exact ⟨q, hq, j, w, hd⟩
  choose! f hf hd using hex
  apply not_le_of_gt hprod
  rw [← prod_fiberwise_of_maps_to hf]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (weight_sum ht hs))
  rw [← prod_pow_eq_pow_sum]
  refine prod_le_prod' fun q hq =>
    bad_weight h hb (by unfold bound at hn; omega) (ht q hq).1 (ht q hq).2 ?_
  intro p hp
  obtain ⟨hp', he⟩ := mem_filter.mp hp
  rw [← he]; exact hd p hp'

/-- The arithmetic witness for the elementary two-cycle criterion in all
degrees satisfying `Rough b n`. -/
theorem rough_degree (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b C ≤ n) (hr : Rough b n) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ j.Coprime n := by
  have hn0 : n ≠ 0 := by unfold bound at hn; omega
  have hs : 3 ≤ n.sqrt := Nat.le_sqrt.mpr (by unfold bound at hn; omega)
  have hcard : ({n, n - 1, 1} : Finset ℕ).card ≤ n.sqrt := by
    have h₁ := card_insert_le n {n - 1, 1}
    have h₂ := card_insert_le (n - 1) {1}
    rw [card_singleton] at h₂
    omega
  have ht : ∀ q ∈ n.primeFactors, 0 < q ∧ q ∣ n := fun _ hq =>
    ⟨(Nat.prime_of_mem_primeFactors hq).pos, Nat.dvd_of_mem_primeFactors hq⟩
  obtain ⟨p, j, w, hl, hj, hw⟩ := avoid_divisors h hb hn ht hr _ hcard
  simp only [mem_insert, mem_singleton] at hj
  have := w.le
  have := w.pos
  refine ⟨p, j, w, hl, by omega, by omega, Nat.coprime_of_dvd ?_⟩
  exact fun q hq hqj hqn => hw q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩) hqj

end TaylorGalois.PrimeSupply

