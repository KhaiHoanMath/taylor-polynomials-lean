import TaylorGalois.WindowHighSize

/-!
# The local multiplicities of the Chebyshev ratio

For a prime above the square root, only the first floor in
Legendre's formula is needed. The resulting function has period 30.
-/

namespace TaylorGalois.Primes.High
open Nat Finset

variable {p : ℕ}

private theorem val_fact (hp : p.Prime) {m : ℕ} (hm : m < p^2) :
    m.factorial.factorization p = m / p := by
  by_cases hz : m = 0
  · simp [hz]
  rw [factorization_factorial hp (log_lt_of_lt_pow hz hm)]
  simp

private theorem val_choose (hp : p.Prime) {a b c : ℕ}
    (h : b + c = a) (hs : a < p^2) :
    (a.choose b).factorization p + b/p + c/p = a/p := by
  have hab : b ≤ a := by omega
  have he := choose_mul_factorial_mul_factorial hab
  rw [show a-b=c by omega] at he
  have hv := congrArg (fun m : ℕ => m.factorization p) he
  have hn := (choose_pos hab).ne'
  simp only [factorization_mul (mul_ne_zero hn (factorial_ne_zero b)) (factorial_ne_zero c),
    factorization_mul hn (factorial_ne_zero b), Finsupp.add_apply,
    val_fact hp hs, val_fact hp (show b < p^2 by omega), val_fact hp (show c < p^2 by omega)] at hv
  exact hv

def slope (t : ℕ) : ℤ :=
  (t : ℤ) - (t/2 : ℕ) - (t/3 : ℕ) - (t/5 : ℕ) + (t/30 : ℕ)

theorem slope_control (t : ℕ) :
    (0 ≤ slope t ∧ slope t ≤ 1) ∧ (t = 0 → slope t = 0) ∧
    (1 ≤ t → t < 6 → slope t = 1) := by
  have he : slope t = slope (t%30) := by unfold slope; omega
  have h : ∀ i : Fin 30, 0 ≤ slope i ∧ slope i ≤ 1 := by decide +kernel
  exact ⟨he.symm ▸ h ⟨t%30,by omega⟩, by unfold slope; omega⟩


theorem val_large (hp : p.Prime) {u : ℕ} (hs : 240*u < p^2) :
    ((top u).factorization p : ℤ) - (bot u).factorization p = slope (240*u/p) := by
  have hi := val_choose hp (show 120*u + 120*u = 240*u by omega) hs
  have hj := val_choose hp (show 80*u + 40*u = 120*u by omega) (by omega)
  have hk := val_choose hp (show 40*u + 8*u = 48*u by omega) (by omega)
  unfold top bot slope
  rw [factorization_mul (choose_pos (by omega : 120*u ≤ 240*u)).ne'
    (choose_pos (by omega : 80*u ≤ 120*u)).ne', Finsupp.add_apply,
    swap_div _ p 2, swap_div _ p 3, swap_div _ p 5, swap_div _ p 30,
    show 240*u/2 = 120*u by omega, show 240*u/3 = 80*u by omega,
    show 240*u/5 = 48*u by omega, show 240*u/30 = 8*u by omega]
  omega


theorem val_top (p : ℕ) {u N : ℕ} (h : 240*u ≤ N) :
    (top u).factorization p ≤ 2 * log p N := by
  unfold top
  rw [factorization_mul (choose_pos (by omega : 120*u ≤ 240*u)).ne'
    (choose_pos (by omega : 80*u ≤ 120*u)).ne', Finsupp.add_apply, two_mul]
  exact Nat.add_le_add (factorization_choose_le_log.trans (Nat.log_mono_right h))
    (factorization_choose_le_log.trans (Nat.log_mono_right (by omega)))

theorem val_bot (p : ℕ) {u N : ℕ} (h : 240*u ≤ N) :
    (bot u).factorization p ≤ log p N :=
  factorization_choose_le_log.trans (Nat.log_mono_right (by omega : 48*u ≤ N))

end TaylorGalois.Primes.High

