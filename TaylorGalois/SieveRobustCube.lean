import TaylorGalois.SieveAmplify

/-!
# Cubic amplification with a positive character bias

Suppose each tested character has mean at least one half on a set of
primes. On ordered triples, its mean is then at least one eighth. We
sum over the square classes before squaring. Only the upper bound for
this second moment passes to distinct products, at a cost of six.
-/

namespace TaylorGalois.Sieve
open Finset

variable {D : Finset ℤ} {P : Finset ℕ}

private def orderedSum (D : Finset ℤ) (t : ℕ × ℕ × ℕ) : ℤ :=
  ∑ d ∈ D, chi d (t.1*(t.2.1*t.2.2))

private theorem ordered_mean
    (hc : ∀ d ∈ D, (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p) :
    (P.card : ℤ)^3 * D.card ≤ 8 * ∑ t ∈ P ×ˢ (P ×ˢ P), orderedSum D t := by
  unfold orderedSum
  rw [sum_comm, mul_sum]
  calc
    _ = ∑ _ ∈ D, (P.card : ℤ)^3 := by simp [mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have h := pow_le_pow_left₀ (Int.natCast_nonneg P.card) (hc d hd) 3
      rw [mul_pow] at h
      have h3 : (∑ p ∈ P, chi d p)^3 =
          ∑ t ∈ P ×ˢ (P ×ˢ P), chi d (t.1*(t.2.1*t.2.2)) := by
        rw [show 3 = 2 + 1 by rfl, pow_succ', sq]
        simp_rw [sum_product, chi_mul, sum_mul_sum, mul_sum]
      rw [← h3]
      exact h

private theorem ordered_second_moment
    (hc : ∀ d ∈ D, (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p) :
    (P.card : ℤ)^3 * (D.card : ℤ)^2 ≤
      64 * ∑ t ∈ P ×ˢ (P ×ˢ P), (orderedSum D t)^2 := by
  let U := P ×ˢ (P ×ˢ P)
  have hu : U.card = P.card^3 := by simp [U,pow_succ,mul_assoc]
  have h : 16 * (∑ t ∈ U, orderedSum D t) * D.card ≤
      64 * (∑ t ∈ U, (orderedSum D t)^2) + ∑ _ ∈ U, (D.card : ℤ)^2 := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    nlinarith only [sq_nonneg (8 * orderedSum D t - (D.card : ℤ))]
  rw [sum_const, nsmul_eq_mul, hu, Nat.cast_pow] at h
  unfold U at h
  nlinarith only [h, mul_le_mul_of_nonneg_right (ordered_mean hc) (Int.natCast_nonneg D.card)]

theorem robust_amplify {R H : ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p < H)
    (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ R)
    (hc : ∀ d ∈ D, (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p) :
    P.card^3 * D.card^2 ≤ 384 * (D.card * (H^3 + D.card * (16 * R^2))) := by
  let w (i : ℕ) := (∑ d ∈ D, chi d i)^2
  have hi : (∑ t ∈ P ×ˢ (P ×ˢ P), (orderedSum D t)^2) ≤
      6 * ∑ i ∈ triples P, w i := by
    simp only [sum_product, orderedSum]
    exact sum_ordered_triples_le (fun p h => (hp p h).1) w (fun _ => sq_nonneg _)
  have hu : (∑ i ∈ triples P, w i) ≤ D.card * ((↑(H^3:ℕ):ℤ) +
      D.card * (16 * (R:ℤ)^2)) := by
    exact le_trans (sum_le_sum_of_subset_of_nonneg
      (triples_subset fun p h => (hp p h).2) (fun _ _ _ => sq_nonneg _))
      (chi_second_moment hd _)
  have h := (ordered_second_moment hc).trans (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left hu (by decide))) (by decide))
  rw [← mul_assoc (64 : ℤ) 6] at h
  exact_mod_cast h

/-- The cubic bound with a mean character value at least one half
for every squarefree class. -/
theorem robust_class_bound {A B K n : ℕ} (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n) (hd : ∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ A*n)
    (hc : ∀ d ∈ D, (P.card : ℤ) ≤ 2 * ∑ p ∈ P, chi d p)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hl : 12288*(A*n)^2 ≤ P.card^3) :
    D.card ≤ 768*((B+1)*K*(Nat.log 2 n+1))^3 := by
  have hpos : 0 < P.card := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
  by_cases hz : D.card = 0
  · simp [hz]
  have h := robust_amplify (H := (B+1)*n)
    (fun p h => ⟨(hp p h).1, (hp p h).2.trans_lt (by rw [add_mul, one_mul]; omega)⟩) hd hc
  have h' : P.card^3 * D.card ≤ 768*((B+1)*n)^3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hz)
    nlinarith only [h, Nat.mul_le_mul_right (D.card^2) hl]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos 3)
  rw [mul_comm D.card]
  refine h'.trans ?_
  rw [mul_assoc 768, ← mul_pow, mul_assoc (B+1), mul_assoc (B+1)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hk) _)

end TaylorGalois.Sieve
