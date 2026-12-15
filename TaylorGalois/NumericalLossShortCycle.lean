import TaylorGalois.NumericalLossLargeDivisor
import TaylorGalois.NumericalLossShortInterval

/-!
# Short-cycle witnesses from the same explicit packet lower bound

The bottom eighth of the wide interval costs less than one third of the
main scale. At most nine actual indices can have their complementary
length divide the degree, since all indices are at most `22*n/25`.
Thus no separate lower estimate for a narrower prime interval is needed.
The full packet lower bound remains an explicit mathematical hypothesis.
-/

noncomputable section
namespace TaylorGalois.Primes.NumericalLoss
open Finset
open scoped Classical

/-- The complementary divisor determines the actual index. In the stated
range the quotient belongs to `range 9`, so there are at most nine values.
The count uses only the exact linear relation, not primality. -/
theorem complement_divisor_card (S : Finset ℕ) (j : ℕ → ℕ)
    {a : ℤ} {b c n : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hindex : ∀ p ∈ S, a+b*(j p : ℤ)=(c : ℤ)*p)
    (hupper : ∀ p ∈ S, 25*j p ≤ 22*n) :
    (S.filter fun p => (n-j p) ∣ n).card ≤ 9 := by
  let A := S.filter fun p => (n-j p) ∣ n
  have hsmall (p : ℕ) (hp : p ∈ A) : j p < n := by
    have hu := hupper p (mem_filter.mp hp).1
    omega
  have he (p : ℕ) (hp : p ∈ A) : (n-j p)*(n/(n-j p))=n :=
    Nat.mul_div_cancel' (mem_filter.mp hp).2
  calc
    A.card ≤ (range 9).card := by
      apply card_le_card_of_injOn (fun p => n/(n-j p))
      · intro p hp
        apply mem_range.mpr
        by_contra! hq
        have hmul := Nat.mul_le_mul_left (n-j p) hq
        rw [he p hp] at hmul
        have hu := hupper p (mem_filter.mp hp).1
        have hj := hsmall p hp
        omega
      · intro p hp q hq hpq
        change n/(n-j p) = n/(n-j q) at hpq
        have hquot : 0 < n/(n-j q) :=
          Nat.div_pos (Nat.sub_le _ _) (by have hj := hsmall q hq; omega)
        have hmul : (n-j p)*(n/(n-j q))=(n-j q)*(n/(n-j q)) := by
          rw [← hpq, he p hp, hpq, he q hq]
        have hd := mul_right_cancel₀ hquot.ne' hmul
        have hj : j p = j q := by
          have hjp := hsmall p hp
          have hjq := hsmall q hq
          omega
        have hlin : (c : ℤ)*p=(c : ℤ)*q := by
          rw [← hindex p (mem_filter.mp hp).1,
            ← hindex q (mem_filter.mp hq).1, hj]
        exact Int.natCast_inj.mp (mul_left_cancel₀
          (by exact_mod_cast hc.ne' : (c : ℤ) ≠ 0) hlin)
    _ = 9 := card_range 9

/-- The finite complementary-divisor loss is below the one-percent
allowance at the original exponential onset. -/
theorem complement_divisor_loss (S : Finset ℕ) (j : ℕ → ℕ)
    {a : ℤ} {b c n Q : ℕ} {kappa : ℝ}
    (hn : Real.exp 60 ≤ (n : ℝ)) (hQ : 0 < Q) (hc : 0 < c)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hkappa : 1/8 ≤ kappa)
    (hindex : ∀ p ∈ S, a+b*(j p : ℤ)=(c : ℤ)*p)
    (hupper : ∀ p ∈ S, 25*j p ≤ 22*n) :
    ((S.filter fun p => (n-j p) ∣ n).card : ℝ) <
      (1/100)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
  have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hn
  have hnN : 0 < n := by exact_mod_cast hn0
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have hs := sqrt_ge_log_multiple hn
  have hs9 : (9 : ℝ) ≤ Real.sqrt n+1 := by linarith
  have hcard := complement_divisor_card S j hnN hc hindex hupper
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hphilog : (Q.totient : ℝ) ≤ 5*Real.log n :=
    (by exact_mod_cast Nat.totient_le Q : (Q.totient : ℝ) ≤ Q).trans hQlog
  exact (show ((S.filter fun p => (n-j p) ∣ n).card : ℝ) ≤ 9 by
    exact_mod_cast hcard).trans_lt (hs9.trans_lt (sqrt_card_budget hn hphi hphilog hkappa))

/-- An explicit full-packet lower bound suffices for the short-cycle test
as well as the block tests. Every discarded-set upper bound is proved. -/
theorem short_survivor_card (S E : Finset ℕ) (j : ℕ → ℕ)
    {a : ℤ} {b c n Q r : ℕ} {kappa : ℝ}
    (hn : Real.exp 60 ≤ (n : ℝ)) (hQ : 0 < Q) (hc : 0 < c)
    (hQlog : (Q : ℝ) ≤ 5*Real.log n) (hkappa : 1/8 ≤ kappa)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, 6*kappa*n < (p : ℝ))
    (hmod : ∀ p ∈ S, p ≡ r [MOD Q])
    (hindex : ∀ p ∈ S, a+b*(j p : ℤ)=(c : ℤ)*p)
    (hjupper : ∀ p ∈ S, 25*j p ≤ 22*n)
    (hE : (E.card : ℝ) ≤ (1/100)*(kappa*n/((Q.totient : ℝ)*Real.log n)))
    (hsupply : (4/5)*(kappa*n/((Q.totient : ℝ)*Real.log n)) < (S.card : ℝ)) :
    (1/10)*(kappa*n/((Q.totient : ℝ)*Real.log n)) <
      ((S.filter fun p => p ∉ E ∧ (49/8)*kappa*n < (p : ℝ) ∧
        ¬ (n-j p) ∣ n).card : ℝ) := by
  let A := S.filter fun p : ℕ => (p : ℝ) ≤ (49/8)*kappa*n
  let B := S.filter fun p => (n-j p) ∣ n
  let W := S.filter fun p => p ∉ E ∧ (49/8)*kappa*n < (p : ℝ) ∧ ¬ (n-j p) ∣ n
  have hA : (A.card : ℝ) < (1/3)*(kappa*n/((Q.totient : ℝ)*Real.log n)) := by
    apply bottom_eighth_prime_card_lt A hn hQ hQlog hkappa
    · intro p hp
      exact hprime p (mem_filter.mp hp).1
    · intro p hp
      exact hlower p (mem_filter.mp hp).1
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro p hp
      exact hmod p (mem_filter.mp hp).1
  have hB : (B.card : ℝ) < (1/100)*(kappa*n/((Q.totient : ℝ)*Real.log n)) :=
    complement_divisor_loss S j hn hQ hc hQlog hkappa hindex hjupper
  have hcover : S ⊆ ((W ∪ E) ∪ A) ∪ B := by
    intro p hp
    simp only [mem_union, W, A, B, mem_filter]
    by_cases he : p ∈ E
    · exact Or.inl (Or.inl (Or.inr he))
    by_cases hl : (49/8)*kappa*n < (p : ℝ)
    · by_cases hd : (n-j p) ∣ n
      · exact Or.inr ⟨hp, hd⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hp, he, hl, hd⟩))
    · exact Or.inl (Or.inr ⟨hp, le_of_not_gt hl⟩)
  have hcard : S.card ≤ W.card+E.card+A.card+B.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have hreal : (S.card : ℝ) ≤ W.card+E.card+A.card+B.card := by exact_mod_cast hcard
  change _ < (W.card : ℝ)
  have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hn
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  have ht0 : 0 < Real.log n := by linarith
  have hk0 : 0 < kappa := by linarith
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hT : 0 < kappa*n/((Q.totient : ℝ)*Real.log n) := by positivity
  linarith

end TaylorGalois.Primes.NumericalLoss
