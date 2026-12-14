import TaylorGalois.CountFieldCorr
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Products of distinct primes for character amplification

For a finite set `P` of primes, the products of its `k`-element subsets
are distinct. This gives an amplifier with exactly `P.card.choose k`
terms, each lying in `[1,L^k]` when every prime in `P` is at most `L`.
The quantitative lower bounds keep their constants explicit.
-/

namespace TaylorGalois.Mittag.PrimeProducts

open Finset
set_option Elab.async false

/-- Products of the `k`-element subsets of `P`. -/
def kProducts (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (P.powersetCard k).image (fun A => ∏ p ∈ A, p)

theorem mem_kProducts_iff {P : Finset ℕ} {k a : ℕ} :
    a ∈ kProducts P k ↔
      ∃ A : Finset ℕ, A ⊆ P ∧ A.card = k ∧ (∏ p ∈ A, p) = a := by
  simp only [kProducts, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨A, ⟨hA, hcard⟩, ha⟩
    exact ⟨A, hA, hcard, ha⟩
  · rintro ⟨A, hA, hcard, ha⟩
    exact ⟨A, ⟨hA, hcard⟩, ha⟩

/-- Divisibility of products of primes detects inclusion of their sets. -/
theorem subset_of_prod_dvd {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
    (hAB : (∏ p ∈ A, p) ∣ ∏ p ∈ B, p) : A ⊆ B := by
  intro p hp
  have hpp := hA p hp
  have hd : p ∣ ∏ q ∈ B, q := (Finset.dvd_prod_of_mem id hp).trans hAB
  obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff id).mp hd
  have heq := (Nat.prime_dvd_prime_iff_eq hpp (hB q hq)).mp hpq
  simpa [heq] using hq

theorem prod_inj_of_subset {P A B : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hA : A ⊆ P) (hB : B ⊆ P)
    (hprod : (∏ p ∈ A, p) = ∏ p ∈ B, p) : A = B := by
  apply Finset.Subset.antisymm
  · exact subset_of_prod_dvd (fun p hp => hP p (hA hp))
      (fun p hp => hP p (hB hp)) hprod.dvd
  · exact subset_of_prod_dvd (fun p hp => hP p (hB hp))
      (fun p hp => hP p (hA hp)) hprod.symm.dvd

theorem prod_injOn_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (P.powerset : Set (Finset ℕ)) := by
  intro A hA B hB hprod
  exact prod_inj_of_subset hP (Finset.mem_powerset.mp hA)
    (Finset.mem_powerset.mp hB) hprod

theorem card_kProducts {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, p.Prime) : (kProducts P k).card = P.card.choose k := by
  unfold kProducts
  rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro A hA B hB hprod
  exact prod_inj_of_subset hP (Finset.mem_powersetCard.mp hA).1
    (Finset.mem_powersetCard.mp hB).1 hprod

theorem mem_kProducts_pos {P : Finset ℕ} {k a : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (ha : a ∈ kProducts P k) : 0 < a := by
  obtain ⟨A, hA, _, rfl⟩ := mem_kProducts_iff.mp ha
  exact Finset.prod_pos fun p hp => (hP p (hA hp)).pos

theorem mem_kProducts_le_pow {P : Finset ℕ} {k a L : ℕ}
    (hL : ∀ p ∈ P, p ≤ L) (ha : a ∈ kProducts P k) : a ≤ L ^ k := by
  obtain ⟨A, hA, hcard, rfl⟩ := mem_kProducts_iff.mp ha
  calc
    (∏ p ∈ A, p) ≤ L ^ A.card :=
      Finset.prod_le_pow_card A id L (fun p hp => hL p (hA hp))
    _ = L ^ k := by rw [hcard]

theorem kProducts_subset_Icc {P : Finset ℕ} {k L : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hL : ∀ p ∈ P, p ≤ L) :
    kProducts P k ⊆ Finset.Icc 1 (L ^ k) := by
  intro a ha
  exact Finset.mem_Icc.mpr ⟨mem_kProducts_pos hP ha, mem_kProducts_le_pow hL ha⟩

theorem chi_finset_prod (d : ℤ) (A : Finset ℕ) :
    Sieve.chi d (∏ p ∈ A, p) = ∏ p ∈ A, Sieve.chi d p := by
  induction A using Finset.induction_on with
  | empty => simp [Sieve.chi]
  | @insert p A hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Sieve.chi_mul, ih]

/-- Characters equal to one on the primes are equal to one on the amplifier. -/
theorem chi_kProducts {P : Finset ℕ} {k a : ℕ} {d : ℤ}
    (hχ : ∀ p ∈ P, Sieve.chi d p = 1) (ha : a ∈ kProducts P k) :
    Sieve.chi d a = 1 := by
  obtain ⟨A, hA, _, rfl⟩ := mem_kProducts_iff.mp ha
  rw [chi_finset_prod]
  exact Finset.prod_eq_one fun p hp => hχ p (hA hp)

/-- The falling-factorial lower bound before estimating its factors. -/
theorem sub_pow_le_factorial_mul_card {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    (P.card + 1 - k) ^ k ≤ k.factorial * (kProducts P k).card := by
  rw [card_kProducts hP, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.pow_sub_le_descFactorial _ _

/-- A convenient homogeneous lower bound with a constant depending only on `k`. -/
theorem pow_card_le_factorial_mul_card {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hk : 2 * k ≤ P.card) :
    P.card ^ k ≤ 2 ^ k * k.factorial * (kProducts P k).card := by
  have hhalf : P.card ≤ 2 * (P.card + 1 - k) := by omega
  calc
    P.card ^ k ≤ (2 * (P.card + 1 - k)) ^ k := Nat.pow_le_pow_left hhalf k
    _ = 2 ^ k * (P.card + 1 - k) ^ k := Nat.mul_pow _ _ _
    _ ≤ 2 ^ k * (k.factorial * (kProducts P k).card) :=
      Nat.mul_le_mul_left _ (sub_pow_le_factorial_mul_card hP)
    _ = _ := by rw [Nat.mul_assoc]

/-- A natural-number lower bound that avoids division by a factorial. -/
theorem div_pow_le_card {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hk : 2 * k ≤ P.card) :
    (P.card / (2 * k)) ^ k ≤ (kProducts P k).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [card_kProducts hP]
  have hdiv : 2 * k * (P.card / (2 * k)) ≤ P.card :=
    Nat.mul_div_le P.card (2 * k)
  have hdiv' : 2 * (k * (P.card / (2 * k))) ≤ P.card := by
    simpa only [Nat.mul_assoc] using hdiv
  have hfactor : k * (P.card / (2 * k)) ≤ P.card + 1 - k := by omega
  have hpow : (k * (P.card / (2 * k))) ^ k ≤
      k ^ k * (kProducts P k).card := by
    calc
      (k * (P.card / (2 * k))) ^ k ≤ (P.card + 1 - k) ^ k :=
        Nat.pow_le_pow_left hfactor k
      _ ≤ k.factorial * (kProducts P k).card := sub_pow_le_factorial_mul_card hP
      _ ≤ k ^ k * (kProducts P k).card :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
  rw [Nat.mul_pow] at hpow
  exact Nat.le_of_mul_le_mul_left hpow (Nat.pow_pos hkpos)

end TaylorGalois.Mittag.PrimeProducts
