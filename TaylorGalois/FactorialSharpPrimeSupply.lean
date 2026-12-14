import TaylorGalois.FactorialNagura

/-!
# Exact prime windows for the two small shifted Mittag--Leffler steps

Nagura's theorem supplies the narrower internal Newton edge at the
manuscript's cutoff fifty when the step is two or three.
-/

namespace TaylorGalois.Mittag

/-- The exact arithmetic input for the second-family internal edge, with
no unproved prime-interval hypothesis. -/
theorem second_small_step_prime {m n B : ℕ} (hm : 2 ≤ m) (hm3 : m ≤ 3)
    (hn : 50 ≤ n) (hmn : 4*m+1 ≤ n) (hBn : 2*B ≤ n) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ m < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      m*n+1 < p^2 ∧ (2*m-1)*p < m*n := by
  obtain ⟨p,hp,hpl,hpu⟩ := Factorial.Nagura.exists_prime_between (n/2) (by omega)
  have hl : n < 2*p := by omega
  have hu : 5*p < 3*n := by omega
  refine ⟨p,hp,by omega,by omega,hl,by omega,?_,?_⟩
  · have h1 := Nat.mul_lt_mul_of_pos_left hl (show 0 < m by omega)
    have h2 := Nat.mul_le_mul_right p (show 2*m+1 ≤ p by omega)
    have hp2 := hp.two_le
    nlinarith
  · interval_cases m <;> omega

end TaylorGalois.Mittag
