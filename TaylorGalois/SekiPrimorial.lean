import TaylorGalois.WindowHighVal

/-!
# A refined elementary primorial bound

Apply Chebyshev's factorial ratio simultaneously to all prime powers.
The associated step function is nonnegative at every argument and is
one at arguments 1 through 5. The ratio therefore covers the primes
in the top five sixths of a long interval. Three applications with
explicit binomial estimates suffice to give the exponent 1.60.
-/

namespace TaylorGalois.Primes
namespace High
open Nat Finset

private theorem val_eq (hp : Nat.Prime p) {a b c H : ℕ} (h : b+c=a)
    (hl : log p a < H) :
    ((a.choose b).factorization p : ℤ)
      = (∑ i ∈ Ico 1 H, ((a / p^i : ℕ) : ℤ)) -
        (∑ i ∈ Ico 1 H, ((b / p^i : ℕ) : ℤ)) -
        (∑ i ∈ Ico 1 H, ((c / p^i : ℕ) : ℤ)) := by
  have hb : b ≤ a := by omega
  have hc : c ≤ a := by omega
  have he := choose_mul_factorial_mul_factorial hb
  rw [show a-b=c by omega] at he
  have hv := congrArg (fun m : ℕ ↦ m.factorization p) he
  have hn := (choose_pos hb).ne'
  simp only [factorization_mul (mul_ne_zero hn (factorial_ne_zero b)) (factorial_ne_zero c),
    factorization_mul hn (factorial_ne_zero b), Finsupp.add_apply,
    factorization_factorial hp hl, factorization_factorial hp ((log_mono_right hb).trans_lt hl),
    factorization_factorial hp ((log_mono_right hc).trans_lt hl)] at hv
  simp only [← Nat.cast_sum]
  omega

private theorem val_all (hp : Nat.Prime p) (u : ℕ) :
    ((top u).factorization p : ℤ) - (bot u).factorization p
      = ∑ i ∈ Ico 1 (log p (240*u)+1), slope (240*u/p^i) := by
  let H := log p (240*u)+1
  have hl {a : ℕ} (ha : a ≤ 240*u) : log p a < H :=
    lt_of_le_of_lt (log_mono_right ha) (Nat.lt_succ_self _)
  have h1 := val_eq hp (show 120*u + 120*u = 240*u by omega) (hl le_rfl)
  have h2 := val_eq hp (show 80*u + 40*u = 120*u by omega) (hl (by omega))
  have h3 := val_eq hp (show 40*u + 8*u = 48*u by omega) (hl (by omega))
  unfold top bot
  rw [factorization_mul (choose_pos (by omega : 120*u ≤ 240*u)).ne'
    (choose_pos (by omega : 80*u ≤ 120*u)).ne', Finsupp.add_apply, Nat.cast_add, h1, h2, h3]
  simp only [H, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold slope
  rw [swap_div _ _ 2, swap_div _ _ 3, swap_div _ _ 5, swap_div _ _ 30,
    show 240*u/2 = 120*u by omega, show 240*u/3 = 80*u by omega,
    show 240*u/5 = 48*u by omega, show 240*u/30 = 8*u by omega]
  omega

private theorem compare_primorial (u : ℕ) :
    primorial (240*u) * bot u ≤ primorial (40*u) * top u := by
  have h₁ := Nat.mul_pos (primorial_pos (240*u)) (bot_pos u)
  have h₂ := Nat.mul_pos (primorial_pos (40*u)) (top_pos u)
  apply Nat.le_of_dvd h₂
  rw [← Nat.factorization_le_iff_dvd h₁.ne' h₂.ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_mul (primorial_ne_zero _) (bot_pos u).ne',
      factorization_mul (primorial_ne_zero _) (top_pos u).ne']
    simp only [Finsupp.add_apply]
    have hsum := val_all hp u
    have hnonneg (i : ℕ) (_ : i ∈ Ico 1 (log p (240*u)+1)) : 0 ≤ slope (240*u/p^i) :=
      (slope_control _).1.1
    have hnn := sum_nonneg hnonneg
    have hle := (Nat.squarefree_iff_factorization_le_one
      (primorial_ne_zero (240*u))).mp (squarefree_primorial _) p
    by_cases h : p ≤ 40*u
    · have := hp.factorization_pos_of_dvd (primorial_ne_zero (40*u))
        (hp.dvd_primorial_iff.mpr h)
      omega
    by_cases h' : p ≤ 240*u
    · have hi : 1 ∈ Ico 1 (log p (240*u)+1) := by
        have := Nat.log_pos hp.one_lt h'
        exact mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hh := single_le_sum hnonneg hi
      have he := (slope_control (240*u/p)).2.2
        ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
        ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))
      rw [pow_one,he] at hh
      omega
    have := Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_primorial_iff.mp h')
    omega
  · simp [factorization_eq_zero_of_not_prime _ hp]

set_option maxRecDepth 3000 in
private theorem block_lower : 2^307 ≤ Nat.choose 480 400 := by
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos (480-400))
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos 400)
  rw [mul_right_comm _ (480-400)!, mul_right_comm _ (480-400)!]
  rw [choose_mul_factorial_mul_factorial (by decide : 400 ≤ 480)]
  decide +kernel

private theorem repeat_lower {k a b : ℕ} (h : 2^k ≤ a.choose b) (u : ℕ) :
    2^(k*u) ≤ (a*u).choose (b*u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, Nat.mul_succ a, Nat.mul_succ b, pow_add, Nat.add_choose_eq]
    exact (Nat.mul_le_mul ih h).trans (single_le_sum
      (f := fun ij : ℕ × ℕ ↦ (a*u).choose ij.1 * a.choose ij.2)
      (fun _ _ ↦ Nat.zero_le _) (show (b*u,b) ∈ antidiagonal (b*u+b)
        from mem_antidiagonal.mpr rfl))

private theorem bot_block (u : ℕ) : 2^(307*u) ≤ bot (10*u) := by
  unfold bot
  rw [← mul_assoc, ← mul_assoc 40]
  exact repeat_lower block_lower u

private theorem top_block (u : ℕ) : top (10*u) ≤ 2^(3502*u) := by
  unfold top
  rw [show 3502*u = 240*(10*u) + 1102*u by omega, pow_add]
  apply Nat.mul_le_mul (choose_le_two_pow _ _)
  have hh := Nat.pow_le_pow_left (show (2+1)^1200 ≤ 2^1102*2^800 by decide +kernel) u
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    show 1200*u = 120*(10*u) by omega, show 800*u = 80*(10*u) by omega] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : 0 < 2) (80*(10*u)))
  apply le_trans _ hh
  rw [add_pow, mul_comm]
  simp only [one_pow, mul_one, Nat.cast_id]
  exact single_le_sum (f := fun i ↦ 2^i * (120*(10*u)).choose i)
    (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))

theorem primorial_step {N u : ℕ} (h : N ≤ 2400*u) :
    primorial N ≤ primorial (400*u) * 2^(3195*u) := by
  have h₁ := Nat.mul_le_mul (primorial_mono
    (show N ≤ 240*(10*u) by omega)) (bot_block u)
  have h₂ := (h₁.trans (compare_primorial (10*u))).trans
    (Nat.mul_le_mul_left _ (top_block u))
  rw [show 40*(10*u) = 400*u by omega, show 3502*u = 3195*u + 307*u by omega,
    pow_add, ← mul_assoc] at h₂
  exact Nat.le_of_mul_le_mul_right h₂ (pow_pos (by decide) _)

end High

/-- A Chebyshev bound with exponent 1.60, in base two. -/
theorem primorial_refined {N : ℕ} (hn : 2^60 ≤ N) :
    primorial N ≤ 2^(160*N/100) := by
  let u := (N+2399)/2400
  let v := (u+5)/6
  let w := (v+5)/6
  have h₁ := High.primorial_step (show N ≤ 2400*u by omega)
  have h₂ := High.primorial_step (show 400*u ≤ 2400*v by omega)
  have h₃ := High.primorial_step (show 400*v ≤ 2400*w by omega)
  have h₄ := primorial_le_four_pow (400*w)
  rw [show 4 = (2:ℕ)^2 by decide, ← pow_mul] at h₄
  refine h₁.trans ((Nat.mul_le_mul_right _ h₂).trans ?_)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₃)).trans ?_
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₄))).trans ?_
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end TaylorGalois.Primes

