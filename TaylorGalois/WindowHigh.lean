import TaylorGalois.WindowHighVal

/-!
# Many primes in the upper quarter of (0,2n]

Take the ratio at 240u ≤ 2n, remove the ratios at 240v ≥ 3n/2
and 240w ≥ 40v, and bound the small remaining product by the
primorial at 40w. A prime in (40v,240v] contributes one full unit
to the first removal, and similarly for the second.
-/

namespace TaylorGalois.Primes
namespace High
open Nat Finset

def upper (n : ℕ) := ∏ p ∈ (window n).filter (fun p => 3*n < 2*p), p

theorem upper_pos (n : ℕ) : 0 < upper n :=
  prod_pos fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2.pos

variable {n u v w p : ℕ}

private theorem unit_step (hp : p.Prime) (h : p ≤ 240*u) (hu : 40*u < p) :
    slope (240*u/p) = 1 := by
  apply (slope_control _).2.2
  · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)

private theorem remove (hp : p.Prime) (_hn : 10000000 ≤ n)
    (hu : 240*u ≤ 2*n) (hv : 3*n ≤ 2*(240*v)) (hw : 40*v ≤ 240*w) :
    slope (240*u/p) ≤ slope (240*v/p) + slope (240*w/p)
      + ((primorial (40*w)).factorization p : ℤ) + (upper n).factorization p := by
  have ha := slope_control (240*u/p)
  have hb := slope_control (240*v/p)
  have hc := slope_control (240*w/p)
  by_cases h1 : 240*u < p
  · have := ha.2.1 (Nat.div_eq_of_lt h1)
    omega
  by_cases h2 : 240*v < p
  · have hmem : p ∈ (window n).filter (fun p => 3*n < 2*p) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩, hp⟩, by omega⟩
    have := hp.factorization_pos_of_dvd (upper_pos n).ne' (dvd_prod_of_mem (fun q => q) hmem)
    omega
  by_cases h3 : 40*v < p
  · have := unit_step hp (le_of_not_gt h2) h3
    omega
  by_cases h4 : 40*w < p
  · have := unit_step hp (by omega : p ≤ 240*w) h4
    omega
  have hmem : p ∈ (range (40*w+1)).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  have := hp.factorization_pos_of_dvd (primorial_ne_zero (40*w))
    (dvd_prod_of_mem (fun q => q) hmem)
  omega


theorem compare (hn : 10000000 ≤ n)
    (hu : 240*u ≤ 2*n) (hv : 3*n ≤ 2*(240*v)) (hw : 40*v ≤ 240*w)
    (hv' : 240*v ≤ 2*n) (hw' : 240*w ≤ 2*n) :
    top u * bot v * bot w ≤ bot u * top v * top w * primorial (40*w) *
      upper n * Bias.small (2*n) := by
  have h1 := Nat.mul_pos (top_pos u) (bot_pos v)
  have h2 := Nat.mul_pos (bot_pos u) (top_pos v)
  have h3 := Nat.mul_pos h2 (top_pos w)
  have h4 := Nat.mul_pos h3 (primorial_pos (40*w))
  have h5 := Nat.mul_pos h4 (upper_pos n)
  have h6 := Nat.mul_pos h5 (Bias.small_pos (2*n))
  apply Nat.le_of_dvd h6
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos h1 (bot_pos w)).ne' h6.ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_mul h1.ne' (bot_pos w).ne',
      factorization_mul (top_pos u).ne' (bot_pos v).ne',
      factorization_mul h5.ne' (Bias.small_pos _).ne', factorization_mul h4.ne' (upper_pos _).ne',
      factorization_mul h3.ne' (primorial_ne_zero _), factorization_mul h2.ne' (top_pos w).ne',
      factorization_mul (bot_pos u).ne' (top_pos v).ne']
    simp only [Finsupp.add_apply]
    by_cases hs : p ≤ sqrt (2*n)
    · have := Bias.small_val hp hs
      have := val_top p hu
      have := val_bot p hv'
      have := val_bot p hw'
      omega
    have hs' := Nat.sqrt_lt'.mp (not_le.mp hs)
    have he := remove hp hn hu hv hw
    rw [← val_large hp (hu.trans_lt hs'), ← val_large hp (hv'.trans_lt hs'),
      ← val_large hp (hw'.trans_lt hs')] at he
    omega
  simp [factorization_eq_zero_of_not_prime _ hp]


private theorem low_cost (hn : 10000000 ≤ n) (hu : 240*u ≤ 2*n) :
    120*u * Bias.small (2*n) ≤ 2^(7*(2*n)/100) := by
  have h : 20000000 ≤ 2*n := by omega
  apply le_trans _ (Bias.small_limit h)
  refine (Nat.mul_le_mul (show 120*u ≤ 2*n by omega)
    (Bias.small_le (show 0 < 2*n by omega))).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem growth (hn : 10000000 ≤ n) (hu : 240*u ≤ 2*n) (hl : 0 < u)
    (hv : 3*n ≤ 2*(240*v)) (hw : 40*v ≤ 240*w)
    (hv' : 240*v ≤ 2*n) (hw' : 240*w ≤ 2*n)
    (h : upper n ≤ 2^(n/50)) :
    346*u + 28*v + 28*w ≤ 32*u + 352*v + 352*w + 80*w + n/50 + 7*(2*n)/100 := by
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (top_lower hl) (bot_lower v)) (bot_lower w)
  have h₁ := Nat.mul_le_mul_left (120*u) (compare hn hu hv hw hv' hw')
  rw [mul_assoc (120*u), mul_assoc (120*u)] at h₀
  have h₂ := h₀.trans h₁

  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (bot_upper u) (top_upper v)) (top_upper w))
    (primorial_le_four_pow (40*w))) h) (low_cost hn hu)
  rw [show 4 = (2:ℕ)^2 by decide, ← pow_mul 2 2 (40*w),
    show 2*(40*w)=80*w by omega] at h₃
  have h₄ := h₂.trans (le_trans (le_of_eq (by ac_rfl)) h₃)
  simp only [← pow_add] at h₄
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₄

end High

/-- A quantitative prime supply for the small-support argument. -/
theorem high_product {n : ℕ} (hn : 10000000 ≤ n) :
    2^(n/50) < ∏ p ∈ (window n).filter (fun p => 3*n < 2*p), p := by
  by_contra! h
  let u := 2*n/240
  let v := (3*n+479)/480
  let w := (v+5)/6
  have := High.growth (u := u) (v := v) (w := w) hn (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h
  omega

end TaylorGalois.Primes

