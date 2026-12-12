import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Large prime factors in arithmetic progressions

An elementary way of finding several large primes for the reciprocal rows.
In a progression of length `m + 1` with common difference `b`, delete one
factor having maximal p-adic valuation. The remaining product has valuation
at most that of `m!`. This estimates the contribution of each prime beyond
the factorial. In the opposite direction we recover the full prime power
missing from `m!` at any prime dividing `b`.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat

/-- Product of a positive arithmetic progression, including both endpoints. -/
def progression (A b m : ℕ) : ℕ := ∏ i ∈ range (m + 1), (A + b * i)

variable {A b m p : ℕ}

theorem progression_pos (hA : 0 < A) : 0 < progression A b m :=
  prod_pos fun _ _ => Nat.add_pos_left hA _

theorem prime_factor_iff (hA : 0 < A) :
    p ∈ (progression A b m).primeFactors ↔
    p.Prime ∧ ∃ i ≤ m, p ∣ A + b * i := by
  rw [mem_primeFactors, and_iff_left (progression_pos hA).ne']
  refine and_congr_right fun hp => ?_
  unfold progression
  rw [hp.prime.dvd_finsetProd_iff]
  simp only [mem_range, Nat.lt_succ_iff]

theorem prime_factor_coprime (hA : 0 < A) (h : A.Coprime b)
    (hp : p ∈ (progression A b m).primeFactors) : p.Coprime b := by
  obtain ⟨-, i, -, hi⟩ := (prime_factor_iff hA).mp hp
  exact Nat.Coprime.of_dvd_left hi (by rw [Nat.mul_comm b, Nat.coprime_add_mul_right_left]; exact h)

theorem progression_lower (hA : 0 < A) : b ^ m * m ! ≤ progression A b m := by
  unfold progression
  rw [prod_range_succ', Nat.factorial_eq_prod_range_add_one]
  calc
    _ = ∏ i ∈ range m, b * (i + 1) := by rw [prod_mul_distrib, prod_const, card_range]
    _ ≤ ∏ i ∈ range m, (A + b * (i + 1)) := prod_le_prod' fun i _ => Nat.le_add_left _ _
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

private theorem val_distance {i j : ℕ} (hp : p.Prime) (hb : p.Coprime b) (hA : 0 < A)
    (hij : i < j) {k : ℕ} (hi : k ≤ (A + b * i).factorization p)
    (hj : k ≤ (A + b * j).factorization p) : k ≤ (j - i).factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization (by omega)] at hi hj ⊢
  apply (hb.pow_left k).dvd_of_dvd_mul_left
  rw [Nat.mul_sub, ← Nat.add_sub_add_left A]
  exact Nat.dvd_sub hj hi

private theorem factorial_split {i : ℕ} (hi : i ≤ m) :
    (i !).factorization p + ((m - i) !).factorization p ≤ (m !).factorization p := by
  rw [← Finsupp.add_apply, ← Nat.factorization_mul (factorial_ne_zero _) (factorial_ne_zero _)]
  apply Nat.factorization_le_factorization_of_dvd_right _ (by positivity) (factorial_ne_zero _)
  exact ⟨m.choose i, by rw [← Nat.choose_mul_factorial_mul_factorial hi]; ring⟩

/-- Deleting a factor of highest valuation costs at most the valuation of `m!`. -/
theorem progression_valuation (hA : 0 < A) (h : A.Coprime b)
    (hp : p ∈ (progression A b m).primeFactors) :
    ∃ i ≤ m, (progression A b m).factorization p ≤
      (m !).factorization p + (A + b * i).factorization p := by
  have hpb := prime_factor_coprime hA h hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  let f := fun i : ℕ => (A + b * i).factorization p
  obtain ⟨i, hi, hv⟩ := exists_max_image (range (m + 1)) f ⟨0, mem_range.mpr (by omega)⟩
  have hi' : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  refine ⟨i, hi', ?_⟩
  unfold progression
  rw [factorization_prod_apply (by exact fun i _ => (Nat.add_pos_left hA _).ne')]
  change (∑ k ∈ range (m + 1), f k) ≤ _ + f i
  rw [show m + 1 = i + (m - i + 1) by omega, sum_range_add, sum_range_succ', Nat.add_zero,
    ← Nat.add_assoc, ← sum_range_reflect f]
  apply Nat.add_le_add_right
  refine le_trans ?_ (factorial_split hi')
  rw [factorial_eq_prod_range_add_one, factorial_eq_prod_range_add_one,
    factorization_prod_apply (by simp), factorization_prod_apply (by simp)]
  apply Nat.add_le_add
  · refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    have hv' := val_distance hpr hpb hA (i := i - 1 - k) (j := i) (by omega) (le_refl _)
      (hv _ (mem_range.mpr (by omega)))
    rw [show i - (i - 1 - k) = k + 1 by omega] at hv'
    exact hv'
  · refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    have hv' := val_distance hpr hpb hA (i := i) (j := i + (k + 1)) (by omega)
      (hv _ (mem_range.mpr (by omega))) (le_refl _)
    rwa [Nat.add_sub_cancel_left] at hv'


/-- The part of a prime power in `P` that survives cancellation against `m!`. -/
def excess (P m p : ℕ) : ℕ := p ^ (P.factorization p - (m !).factorization p)

theorem excess_le (hA : 0 < A) (h : A.Coprime b)
    (hp : p ∈ (progression A b m).primeFactors) :
    excess (progression A b m) m p ≤ A + b * m := by
  obtain ⟨i, hi, hval⟩ := progression_valuation hA h hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left b hi) A)
  exact Nat.le_of_dvd (by omega) ((hpr.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))

theorem excess_le_prime (hA : 0 < A) (h : A.Coprime b)
    (hp : p ∈ (progression A b m).primeFactors) (hlarge : (A + b * m).sqrt < p) :
    excess (progression A b m) m p ≤ p := by
  have hbound := (excess_le hA h hp).trans_lt (Nat.sqrt_lt'.mp hlarge)
  have hpos := (Nat.prime_of_mem_primeFactors hp).pos
  unfold excess at *
  by_cases he : (progression A b m).factorization p - (m !).factorization p ≤ 1
  · simpa only [pow_one] using Nat.pow_le_pow_right hpos he
  · exact (not_lt_of_ge (Nat.pow_le_pow_right hpos (by omega)) hbound).elim

theorem excess_prod_dvd {t P : ℕ} (hP : 0 < P) (ht : t.Prime) (htP : ¬t ∣ P) :
    P * t ^ ((m !).factorization t) ∣ (m !) * ∏ p ∈ P.primeFactors, excess P m p := by
  have ht0 := ht.pos
  have he : 0 < ∏ p ∈ P.primeFactors, excess P m p :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity),
    Nat.factorization_mul hP.ne' (by positivity),
    Nat.factorization_mul (factorial_ne_zero m) he.ne']
  intro p
  rw [Finsupp.add_apply, Finsupp.add_apply]
  by_cases hpt : p = t
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd htP, Nat.factorization_pow_self ht]
    omega
  by_cases hpr : p.Prime
  · rw [Nat.factorization_eq_zero_of_not_dvd
        (show ¬ p ∣ t ^ ((m !).factorization t) from
          fun hdiv => hpt ((Nat.prime_dvd_prime_iff_eq hpr ht).mp (hpr.dvd_of_dvd_pow hdiv)))]
    by_cases hd : p ∣ P
    · have hm : p ∈ P.primeFactors := mem_primeFactors.mpr ⟨hpr, hd, hP.ne'⟩
      have hv := Nat.factorization_le_factorization_of_dvd_right (a := p)
        (dvd_prod_of_mem (excess P m) hm) (pow_pos hpr.pos _).ne' he.ne'
      unfold excess at hv ⊢
      rw [Nat.factorization_pow_self hpr] at hv
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hpr, zero_add, le_refl]

/-- The lower bound recovers any prime missing because it divides the step. -/
theorem excess_prod_lower_of_le {t w : ℕ} (hA : 0 < A) (h : A.Coprime b)
    (ht : t.Prime) (htb : t ∣ b) (hw : w * m ! ≤ progression A b m) :
    w * t ^ ((m !).factorization t) ≤
      ∏ p ∈ (progression A b m).primeFactors, excess (progression A b m) m p := by
  have hP : 0 < progression A b m := progression_pos hA
  have htP : ¬t ∣ progression A b m := by
    intro hd
    exact ht.coprime_iff_not_dvd.mp
      (prime_factor_coprime hA h (mem_primeFactors.mpr ⟨ht, hd, hP.ne'⟩)) htb
  apply Nat.le_of_mul_le_mul_left _ (factorial_pos m)
  rw [← Nat.mul_assoc, Nat.mul_comm (m !)]
  refine le_trans (Nat.mul_le_mul_right _ hw) ?_
  apply Nat.le_of_dvd _ (excess_prod_dvd hP ht htP)
  exact Nat.mul_pos (factorial_pos _) (prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)


theorem excess_prod_lower {t : ℕ} (hA : 0 < A) (h : A.Coprime b)
    (ht : t.Prime) (htb : t ∣ b) :
    b ^ m * t ^ ((m !).factorization t) ≤
      ∏ p ∈ (progression A b m).primeFactors, excess (progression A b m) m p :=
  excess_prod_lower_of_le hA h ht htb (progression_lower hA)

private theorem odd_special {i : ℕ} (hA : 0 < A) (h : A.Coprime 2)
    (hB : A + 2 * m < 3 * p) (hi : i ≤ m) (hd : p ∣ A + 2 * i) :
    A + 2 * i = p := by
  obtain ⟨k, hk⟩ := hd
  have hk' : k < 3 := by
    by_contra! hn
    have := Nat.mul_le_mul_left p hn
    omega
  interval_cases k
  · rw [Nat.mul_zero] at hk; omega
  · rwa [Nat.mul_one] at hk
  · have hu : (A + 2 * i).Coprime 2 := by
      rw [Nat.mul_comm 2, Nat.coprime_add_mul_right_left]; exact h
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hu.symm
      (by rw [hk]; exact dvd_mul_left 2 p)).elim

/-- For a progression of odd numbers, a prime up to `m` contributes no
excess once its third multiple is past the end of the progression. -/
theorem excess_odd (hA : 0 < A) (h : A.Coprime 2)
    (hp : p ∈ (progression A 2 m).primeFactors) (hl : p ≤ m) (hB : A + 2 * m < 3 * p) :
    excess (progression A 2 m) m p = 1 := by
  obtain ⟨hpr, i, hi, hd⟩ := (prime_factor_iff hA).mp hp
  have hval : (progression A 2 m).factorization p = 1 := by
    unfold progression
    rw [factorization_prod_apply (by exact fun _ _ => (Nat.add_pos_left hA _).ne'),
      sum_eq_single i, odd_special hA h hB hi hd, hpr.factorization_self]
    · intro k hk hki
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hk'
      have := odd_special hA h hB (Nat.le_of_lt_succ (mem_range.mp hk)) hk'
      have := odd_special hA h hB hi hd
      omega
    · exact fun h' => (h' (mem_range.mpr (by omega))).elim
  have hpos := hpr.factorization_pos_of_dvd (factorial_ne_zero m) (Nat.dvd_factorial hpr.pos hl)
  unfold excess
  rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]

theorem subset_primorial {s : Finset ℕ} {N : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p ≤ N) :
    ∏ p ∈ s, p ≤ 4 ^ N := by
  refine le_trans ?_ (primorial_le_four_pow N)
  unfold primorial
  refine prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.pos)
  intro p hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2), (hs p hp).1⟩

theorem subset_choose {s : Finset ℕ} {N : ℕ} (hm : m ≤ N)
    (hs : ∀ p ∈ s, p.Prime ∧ m < p ∧ N - m < p ∧ p ≤ N) :
    ∏ p ∈ s, p ≤ N.choose m := by
  apply Nat.le_of_dvd (Nat.choose_pos hm)
  apply prod_primes_dvd _ fun p hp => (hs p hp).1.prime
  intro p hp
  obtain ⟨hpr, hl, hr, hu⟩ := hs p hp
  have hd := hpr.dvd_choose_add hl hr (by omega)
  rwa [Nat.add_sub_of_le hm] at hd


/-- Prime divisors above an adjustable threshold. -/
def above (P N : ℕ) : Finset ℕ := P.primeFactors.filter (N < ·)

def middle (P B N : ℕ) : Finset ℕ :=
  P.primeFactors.filter fun p => ¬(p ≤ B.sqrt ∨ N < p)

theorem middle_spec {P B N : ℕ} (hp : p ∈ middle P B N) :
    p ∈ P.primeFactors ∧ B.sqrt < p ∧ p ≤ N := by
  obtain ⟨hm, hn⟩ := mem_filter.mp hp
  exact ⟨hm, by omega⟩

theorem excess_prod_split {N : ℕ}
    (hA : 0 < A) (h : A.Coprime b) :
    (∏ p ∈ (progression A b m).primeFactors, excess (progression A b m) m p) ≤
      ((A + b * m) ^ (A + b * m).sqrt * ∏ p ∈ above (progression A b m) N, p) *
        ∏ p ∈ middle (progression A b m) (A + b * m) N, excess (progression A b m) m p := by
  let P := progression A b m
  let B := A + b * m
  let s := P.primeFactors.filter fun p => p ≤ B.sqrt ∨ N < p
  have hs : s.filter (· ≤ B.sqrt) ⊆ Icc 1 B.sqrt := by
    intro p hp
    obtain ⟨hpm, hp'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hpm).1).pos, hp'⟩
  have hcard : (s.filter (· ≤ B.sqrt)).card ≤ B.sqrt := by
    have hh := card_le_card hs
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hh
  rw [← prod_filter_mul_prod_filter_not P.primeFactors (fun p => p ≤ B.sqrt ∨ N < p)]
  apply Nat.mul_le_mul_right
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ B.sqrt)]
  apply Nat.mul_le_mul
  · calc
      _ ≤ ∏ _p ∈ s.filter (· ≤ B.sqrt), B :=
        prod_le_prod' fun _ hp => excess_le hA h (mem_filter.mp (mem_filter.mp hp).1).1
      _ = B ^ (s.filter (· ≤ B.sqrt)).card := by rw [prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (Nat.add_pos_left hA _) hcard
  · refine le_trans (prod_le_prod' (g := fun p => p) ?_) ?_
    · intro p hp
      obtain ⟨hm, hl⟩ := mem_filter.mp hp
      exact excess_le_prime hA h (mem_filter.mp hm).1 (lt_of_not_ge hl)
    · refine prod_le_prod_of_subset_of_one_le' ?_ ?_
      · intro p hp
        obtain ⟨hm, hl⟩ := mem_filter.mp hp
        obtain ⟨hd, hr⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨hd, hr.resolve_left hl⟩
      · exact fun _ hp _ => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem excess_prod_primorial {N : ℕ}
    (hA : 0 < A) (h : A.Coprime b) :
    (∏ p ∈ (progression A b m).primeFactors, excess (progression A b m) m p) ≤
      ((A + b * m) ^ (A + b * m).sqrt * ∏ p ∈ above (progression A b m) N, p) * primorial N := by
  apply le_trans (excess_prod_split hA h (N := N))
  apply Nat.mul_le_mul_left
  refine le_trans (prod_le_prod' fun p hp =>
    excess_le_prime hA h (middle_spec hp).1 (middle_spec hp).2.1) ?_
  unfold primorial
  refine prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.pos)
  intro p hp
  obtain ⟨hm, -, hu⟩ := middle_spec hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu), Nat.prime_of_mem_primeFactors hm⟩

theorem excess_prod_upper {N : ℕ}
    (hA : 0 < A) (h : A.Coprime b) :
    (∏ p ∈ (progression A b m).primeFactors, excess (progression A b m) m p) ≤
      ((A + b * m) ^ (A + b * m).sqrt * ∏ p ∈ above (progression A b m) N, p) * 4 ^ N :=
  (excess_prod_primorial hA h).trans (Nat.mul_le_mul_left _ (primorial_le_four_pow N))

/-- The step two case needs a little more precision. Above `3m/4`,
primes up to `m` disappear. The primes between `m` and `N` are
estimated by the binomial coefficient `N.choose m`. -/
theorem excess_prod_upper_odd {N : ℕ}
    (hA : 0 < A) (h : A.Coprime 2)
    (hsmall : 4 * A ≤ m) (hN : m ≤ N) (hNm : N ≤ 2 * m) :
    (∏ p ∈ (progression A 2 m).primeFactors, excess (progression A 2 m) m p) ≤
      ((A + 2 * m) ^ (A + 2 * m).sqrt * ∏ p ∈ above (progression A 2 m) N, p) * (4 ^ (3 * m / 4) * N.choose m) := by
  apply le_trans (excess_prod_split hA h (N := N))
  apply Nat.mul_le_mul_left
  rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ m)]
  apply Nat.mul_le_mul
  · rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ 3 * m / 4)]
    have hh : ∀ p ∈ (middle (progression A 2 m) (A + 2 * m) N).filter (· ≤ m),
        ¬ p ≤ 3 * m / 4 → excess (progression A 2 m) m p = 1 := by
      intro p hp hn
      obtain ⟨hm, hl⟩ := mem_filter.mp hp
      exact excess_odd hA h (middle_spec hm).1 hl (by omega)
    rw [prod_eq_one (fun p hp => hh p (mem_filter.mp hp).1 (mem_filter.mp hp).2), mul_one]
    refine le_trans (prod_le_prod' fun p hp => ?_) (subset_primorial ?_)
    · obtain ⟨hp', hl, -⟩ := middle_spec (mem_filter.mp (mem_filter.mp hp).1).1
      exact excess_le_prime hA h hp' hl
    · intro p hp
      obtain ⟨hm, hr⟩ := mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors (middle_spec (mem_filter.mp hm).1).1, hr⟩
  · refine le_trans (prod_le_prod' fun p hp => ?_) (subset_choose hN ?_)
    · obtain ⟨hp', hl, -⟩ := middle_spec (mem_filter.mp hp).1
      exact excess_le_prime hA h hp' hl
    · intro p hp
      obtain ⟨hm, hr⟩ := mem_filter.mp hp
      obtain ⟨hp', -, hu⟩ := middle_spec hm
      exact ⟨Nat.prime_of_mem_primeFactors hp', by omega, by omega, hu⟩

end TaylorGalois.PrimeSupply

