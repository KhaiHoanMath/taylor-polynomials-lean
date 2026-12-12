import TaylorGalois.PrimeSupplyUpperQuarter
import TaylorGalois.PrimeSupplySmallBlock

/-!
# A witness outside multiples of three

For denominators four, five, and six, passing to an index progression
of step three gives two missing primes in the factorial. We keep both
savings and select the initial point from two adjacent residue classes.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Reciprocal

variable {a : ℤ} {b n C m r L A d : ℕ}

/-- Recover both missing factorial primes when the step is divisible
by two distinct primes. -/
theorem excess_prod_lower_two {z t w : ℕ} (hA : 0 < A) (hc : A.Coprime d)
    (hz : z.Prime) (hzd : z ∣ d) (ht : t.Prime) (htd : t ∣ d) (hne : z ≠ t)
    (hw : w * L ! ≤ progression A d L) :
    w * z ^ (L !).factorization z * t ^ (L !).factorization t ≤
      ∏ p ∈ (progression A d L).primeFactors, excess (progression A d L) L p := by
  let P := progression A d L
  let E := ∏ p ∈ P.primeFactors, excess P L p
  have hP : 0 < P := progression_pos hA
  have haux (p : ℕ) (hp : p.Prime) (hd : p ∣ d) :
      P * p ^ (L !).factorization p ∣ L ! * E := by
    apply excess_prod_dvd hP hp
    intro hd'
    exact hp.coprime_iff_not_dvd.mp
      (prime_factor_coprime hA hc (mem_primeFactors.mpr ⟨hp, hd', hP.ne'⟩)) hd
  have h₁ := haux z hz hzd
  have h₂ := haux t ht htd
  have h₃ : P ∣ L ! * E := (dvd_mul_right _ _).trans h₁
  have h₄ : P * (z ^ (L !).factorization z * t ^ (L !).factorization t) ∣ L ! * E := by
    obtain ⟨k, hk⟩ := h₃
    rw [hk] at h₁ h₂ ⊢
    exact Nat.mul_dvd_mul_left _ ((((Nat.coprime_primes hz ht).mpr hne).pow_left _ |>.pow_right _).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mul_dvd_mul_left hP h₁)
        (Nat.dvd_of_mul_dvd_mul_left hP h₂))
  have hE : 0 < E := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  apply Nat.le_of_mul_le_mul_left _ (factorial_pos L)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (L !), Nat.mul_assoc (w * L !)]
  exact (Nat.mul_le_mul_right _ hw).trans (Nat.le_of_dvd (Nat.mul_pos (factorial_pos L) hE) h₄)

private theorem triple_gain (hb : 4 ≤ b) (hb' : b ≤ 6) (hL : 1000000 ≤ L) :
    ∃ z : ℕ, z.Prime ∧ z ∣ b * 3 ∧ z ≠ 3 ∧
      2 ^ (17 * L / 4) ≤ (b * 3) ^ L * z ^ (L !).factorization z := by
  by_cases hb5 : b = 5
  · subst b
    have hp : Nat.Prime 5 := by decide
    refine ⟨5, hp, by decide, by decide, ?_⟩
    have hv := extra_val (L := L) hp
    have h₁ := transfer_power (by decide : 8 ≠ 0) (by decide : 2 ^ 31 ≤ (5 * 3) ^ 8)
      (show 31 * L / 8 * 8 ≤ 31 * L by omega)
    have h₂ := transfer_power (by decide : 1 ≠ 0) (by decide : 2 ^ 2 ≤ 5 ^ 1)
      (show 2 * (L / 5) * 1 ≤ 2 * (L !).factorization 5 by omega)
    apply le_trans _ (Nat.mul_le_mul h₁ h₂)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hv := extra_val (L := L) prime_two
  have hv' := extra_val (L := L / 2) prime_two
  have hv'' := extra_val (L := L / 2 / 2) prime_two
  have h₁ := transfer_power (by decide : 2 ≠ 0) (by decide : 2 ^ 7 ≤ 12 ^ 2)
    (show 7 * L / 2 * 2 ≤ 7 * L by omega)
  refine ⟨2, prime_two, by omega, by decide, ?_⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (h₁.trans
    (Nat.pow_le_pow_left (by omega : 12 ≤ b * 3) _)))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem triple_large (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hA : 0 < A) (hc : A.Coprime (b * 3)) (hn : 2 ^ 80 ≤ n) (hL : 329 * n ≤ 1000 * L) :
    2 ^ (809 * n / 500) <
      ∏ p ∈ (progression A (b * 3) L).primeFactors, excess (progression A (b * 3) L) L p := by
  obtain ⟨z, hz, hzd, hne, hv⟩ := triple_gain hb hb' (show 1000000 ≤ L by omega)
  have := extra_val (L := L) prime_three
  have := extra_val (L := L / 3) prime_three
  have := extra_val (L := L / 3 / 3) prime_three
  have ht := transfer_power (by decide : 2 ≠ 0) (by decide : 2 ^ 3 ≤ 3 ^ 2)
    (show (72 * L / 100) * 2 ≤ 3 * (L !).factorization 3 by omega)
  apply lt_of_lt_of_le _ (excess_prod_lower_two hA hc hz hzd prime_three
    (dvd_mul_left 3 b) hne (progression_lower hA))
  apply lt_of_lt_of_le _ (Nat.mul_le_mul hv ht)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem triple_start (h : a.natAbs.Coprime b) (hb : 4 ≤ b) :
    ∃ u A : ℕ, 0 < u ∧ u ≤ a.natAbs + 5 ∧ ¬ 3 ∣ u ∧ 0 < A ∧
      A.Coprime (b * 3) ∧ a + (b : ℤ) * u = A := by
  let u := 3 * (a.natAbs / 3) + 4
  obtain ⟨A, hA, hc, he⟩ := positive_shift h (by omega) (show a.natAbs ≤ u by omega)
  by_cases h3 : 3 ∣ A
  · obtain ⟨B, hB, hc', he'⟩ := positive_shift h (by omega) (show a.natAbs ≤ u + 1 by omega)
    have hba : B = A + b := by
      push_cast at he'
      rw [mul_add, mul_one, ← add_assoc, he] at he'
      omega
    have h₀ := prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h3 hc)
    have hn : ¬ 3 ∣ B := by omega
    exact ⟨u + 1, B, by omega, by omega, by omega, hB,
      hc'.mul_right (prime_three.coprime_iff_not_dvd.mpr hn).symm, he'⟩
  exact ⟨u, A, by omega, by omega, by omega, hA,
    hc.mul_right (prime_three.coprime_iff_not_dvd.mpr h3).symm, he⟩

/-- Exclusion for every smaller block factor divisible by three. -/
theorem avoid_three_block (h : a.natAbs.Coprime b) (hb : 4 ≤ b) (hb' : b ≤ 6)
    (hn : bound a b C ≤ n) (hd : 3 ∣ m) (hr : n / r ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  obtain ⟨u, A, hu, hu', hnot, hA, hc, he⟩ := triple_start h hb
  let L := (n - u) / 3
  have hN : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have hL : 329 * n ≤ 1000 * L := by unfold L; unfold bound at hn; omega
  have hlarge := triple_large hb hb' hA hc hN hL
  obtain ⟨s, hs, hgood⟩ := exclude_multiple hN hr
  obtain ⟨S, hprod, hS⟩ := spread_product_of_excess (b := b) (a := a) (g := 1)
    (u := u) (e := 3) (m := L) (by omega) hn hA hc (by omega) hu (by decide)
    (by unfold L; unfold bound at hn; omega) (by decide)
    (by simpa using he) (by simp) le_rfl s hs
  have hne : S.Nonempty := by
    by_contra! he'
    rw [he', prod_empty, Nat.mul_one] at hprod
    exact hlarge.not_ge hprod
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hl, i, hi, hnoti, w⟩ := hS p hp
  obtain ⟨hj, hj', hr'⟩ := hgood _ w.le w.pos hnoti
  refine ⟨p, _, w, hl, hj, hj', ?_, hr'⟩
  intro hd'
  have := hd.trans hd'
  omega

end TaylorGalois.PrimeSupply
