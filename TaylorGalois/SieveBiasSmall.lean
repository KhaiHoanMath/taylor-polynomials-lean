import TaylorGalois.SieveSmall

/-!
# Small classes with a bias on the test primes

A mean character value at least one half gives at least one quarter
of the maximal second moment after we sum over the classes. This
replaces K by 4K in the small-class bound, independently of which
character tests fail for each class.
-/

namespace TaylorGalois.Sieve
open Finset Filter

theorem bias_second_moment {P : Finset ℕ} {D : Finset ℤ}
    (hc : ∀ d ∈ D, (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p) :
    (P.card:ℝ) / 4 * (D.card:ℝ)^2 ≤ ∑ p ∈ P, (∑ d ∈ D, (chi d p:ℝ))^2 := by
  let x (p : ℕ) := ∑ d ∈ D, (chi d p:ℝ)
  have hs : (P.card:ℝ) * D.card ≤ 2 * ∑ p ∈ P, x p := by
    unfold x
    rw [sum_comm, mul_sum]
    calc
      _ = ∑ _ ∈ D, (P.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun d hd => ?_
        simpa only [Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat]
          using (Int.cast_le (R := ℝ)).mpr (hc d hd)
  have h : 4 * (∑ p ∈ P, x p) * D.card ≤
      4 * (∑ p ∈ P, (x p)^2) + ∑ _ ∈ P, (D.card:ℝ)^2 := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    nlinarith only [sq_nonneg (2 * x p - (D.card:ℝ))]
  rw [sum_const, nsmul_eq_mul] at h
  change _ ≤ ∑ p ∈ P, (x p)^2
  nlinarith only [h, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg D.card)]

theorem small_classes_bias_above_half (B K A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < 2*p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A * (Nat.log 2 n+1)^6) →
      (∀ d ∈ D, (P.card:ℤ) ≤ 2 * ∑ p ∈ P, chi d p) → D.card ≤ 256*(4*K)*B := by
  filter_upwards [small_classes_of_second_moment B K A 4 (by decide)] with n hn
  intro P hp hc D hd ht
  exact hn P hp hc D hd (by simpa only [Nat.cast_ofNat] using bias_second_moment ht)

theorem small_classes_bias (B K : ℕ) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ d ∈ D, (P.card:ℤ) ≤ 2 * ∑ p ∈ P, chi d p) → D.card ≤ c := by
  refine ⟨256*(4*K)*B, ?_⟩
  filter_upwards [small_classes_bias_above_half B K 1] with n hn
  intro P hp hc D hd ht
  refine hn P (fun p h => ⟨(hp p h).1,by have := (hp p h).2.1; omega,(hp p h).2.2⟩) hc D ?_ ht
  simpa only [one_mul] using hd

end TaylorGalois.Sieve
