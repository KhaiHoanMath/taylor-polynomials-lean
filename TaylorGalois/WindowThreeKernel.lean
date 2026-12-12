import TaylorGalois.WindowWeights

/-!
# Uniform approximation to the prime character modulo three

Thirteen dilations of the prefix of the mod-three character approximate
the constant function one on positive quotients. The error is majorized by
five nondecreasing steps. Each step costs only a small primorial.
-/

namespace TaylorGalois.Primes.Three
open Nat Bias

def weight (N : ℕ) : Ratio :=
  (((((((((((((base 3 (N/1)).prod
    (base 3 (N/2))).prod
    (base 3 (N/5))).prod
    (base 3 (N/7)).inv).prod
    (base 3 (N/10))).prod
    (base 3 (N/11))).prod
    (base 3 (N/13)).inv).prod
    (base 3 (N/14)).inv).prod
    (base 3 (N/17))).prod
    (base 3 (N/19)).inv).prod
    (base 3 (N/22))).prod
    (base 3 (N/23))).prod
    (base 3 (N/26)).inv)

def kernel (t : ℕ) : ℤ :=
  pulse 3 (t/1) + pulse 3 (t/2) + pulse 3 (t/5) - pulse 3 (t/7) + pulse 3 (t/10) +
    pulse 3 (t/11) - pulse 3 (t/13) - pulse 3 (t/14) + pulse 3 (t/17) - pulse 3 (t/19) +
    pulse 3 (t/22) + pulse 3 (t/23) - pulse 3 (t/26)

theorem close (N : ℕ) : (weight N).Close ((N+1)^13) := by
  have b (j : ℕ) := base_close (Or.inl rfl : 3 = 3 ∨ 3 = 4) (Nat.div_le_self N j)
  convert (((((((((((((b 1).prod (b 2)).prod (b 5)).prod (b 7).inv).prod (b 10)).prod (b 11)).prod (b 13).inv).prod (b 14).inv).prod (b 17)).prod (b 19).inv).prod (b 22)).prod (b 23)).prod (b 26).inv) using 1
  · rfl
  ring

theorem v_bound {p : ℕ} (hp : p.Prime) (N : ℕ) :
    |Ratio.v p (weight N)| ≤ 13 * (log p N : ℤ) := by
  have h (j : ℕ) : |Ratio.v p (base 3 (N/j))| ≤ (log p N : ℤ) := by
    rw [abs_le]
    change _ ≤ delta 3 p (N/j) ∧ delta 3 p (N/j) ≤ _
    have := delta_bound (Or.inl rfl) hp (N/j)
    have := log_mono_right (b := p) (Nat.div_le_self N j)
    omega
  have := abs_le.mp (h 1)
  have := abs_le.mp (h 2)
  have := abs_le.mp (h 5)
  have := abs_le.mp (h 7)
  have := abs_le.mp (h 10)
  have := abs_le.mp (h 11)
  have := abs_le.mp (h 13)
  have := abs_le.mp (h 14)
  have := abs_le.mp (h 17)
  have := abs_le.mp (h 19)
  have := abs_le.mp (h 22)
  have := abs_le.mp (h 23)
  have := abs_le.mp (h 26)
  simp only [weight, Ratio.v_prod, Ratio.v_inv, abs_le]
  omega

theorem v_large {p N : ℕ} (hp : p.Prime) (hs : N < p^2) :
    Ratio.v p (weight N) = chi 3 p * kernel (N/p) := by
  have b (j : ℕ) : Ratio.v p (base 3 (N/j)) = chi 3 p * pulse 3 (N/p/j) := by
    rw [swap_div N p j]
    exact delta_single (Or.inl rfl) hp ((Nat.div_le_self N j).trans_lt hs)
  simp only [weight, kernel, Ratio.v_prod, Ratio.v_inv, b]
  ring

def envelope (t : ℕ) : ℤ :=
  (if 29 ≤ t then 1 else 0) + (if 38 ≤ t then 1 else 0) +
  (if 59 ≤ t then 1 else 0) + (if 380 ≤ t then 1 else 0) +
  (if 2000 ≤ t then 3 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem initial :
    ∀ t : Fin 2000, |kernel t - (if t.val = 0 then 0 else 1)| ≤ envelope t := by
  decide +kernel

theorem estimate (t : ℕ) :
    |kernel t - (if t = 0 then 0 else 1)| ≤ envelope t := by
  by_cases ht : t < 2000
  · exact initial ⟨t,ht⟩
  have h (j : ℕ) : 0 ≤ pulse 3 (t/j) ∧ pulse 3 (t/j) ≤ 1 := by
    unfold pulse; split <;> simp
  have := h 1
  have := h 2
  have := h 5
  have := h 7
  have := h 10
  have := h 11
  have := h 13
  have := h 14
  have := h 17
  have := h 19
  have := h 22
  have := h 23
  have := h 26
  have he : envelope t = 7 := by
    simp [envelope, show 29 ≤ t by omega, show 38 ≤ t by omega,
      show 59 ≤ t by omega, show 380 ≤ t by omega, show 2000 ≤ t by omega]
  rw [he, if_neg (show t ≠ 0 by omega), abs_le]
  unfold kernel
  omega

end TaylorGalois.Primes.Three
