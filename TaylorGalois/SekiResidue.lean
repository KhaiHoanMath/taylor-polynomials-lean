import TaylorGalois.SekiBiasCert
import TaylorGalois.SekiBiasCost

/-!
# A quantitative Bertrand interval in each nonzero class modulo five

For N a large multiple of 480 we compare Chebyshev's ratios at N and
at N/2 using a signed product of interlacing progressions. The finite
weight certificate controls all primes above the square root. It leaves
a positive contribution that must come from primes between N/2 and N
in a prescribed residue class. All bounds are elementary and explicit.
-/

namespace TaylorGalois.Primes.Five
open Nat Finset High Bias

variable {p r N n u : ℕ}

def band (N r : ℕ) := (range (N+1)).filter (fun p ↦ p.Prime ∧ N < 2*p ∧ p%5 = r)

def mass (N r : ℕ) := ∏ p ∈ band N r, p

theorem mass_pos (N r : ℕ) : 0 < mass N r :=
  prod_pos fun _ hp ↦ (mem_filter.mp hp).2.1.pos

private theorem cover (hp : p.Prime) (N d k : ℕ) (hd : 0 < d) :
    (if d ≤ N/p then (k : ℤ) else 0) ≤ k * ((primorial (N/d)).factorization p : ℤ) := by
  split
  next h =>
    have hle : p ≤ N/d := by
      rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hp.pos).mp h
    have he := hp.factorization_pos_of_dvd (primorial_ne_zero _) (hp.dvd_primorial_iff.mpr hle)
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast he)
  next => positivity

private theorem fee_le (hp : p.Prime) (N : ℕ) :
    fee (N/p) ≤ ((charge N).factorization p : ℤ) := by
  unfold fee
  rw [val_charge]
  have a := cover hp N 10 2 (by decide)
  have b := cover hp N 14 1 (by decide)
  have c := cover hp N 23 7 (by decide)
  have d := cover hp N 150 24 (by decide)
  push_cast at *
  omega

private theorem reward_le (hp : p.Prime) (h5 : p ≠ 5) (hr : Good r) (N : ℕ) :
    reward (rot (recip p) r) (N/p) ≤ 8 * ((mass N r).factorization p : ℤ) := by
  unfold reward
  split
  next h =>
    have h₁ := (Nat.le_div_iff_mul_le hp.pos).mp (show 1 ≤ N/p by omega)
    have h₂ := (Nat.div_lt_iff_lt_mul hp.pos).mp (show N/p < 2 by omega)
    have hmem : p ∈ band N r :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), hp, h₂, (rot_one_iff hp h5 hr).mp h.2⟩
    have := hp.factorization_pos_of_dvd (mass_pos N r).ne' (dvd_prod_of_mem (fun p ↦ p) hmem)
    omega
  next => positivity

private theorem val_big (hp : p.Prime) (hr : Good r) (hn : 2^80 ≤ N)
    (he : N = 480*u) (hs : N < p^2) :
    2*((top (2*u)).factorization p : ℤ) + 2*(bot u).factorization p ≤
      2*(bot (2*u)).factorization p + 2*(top u).factorization p +
      Ratio.v p (mix r N weights) + (charge N).factorization p +
      8*(mass N r).factorization p := by
  have h5 : p ≠ 5 := by rintro rfl; norm_num at hs; omega
  have h₁ := val_large hp (show 240*(2*u) < p^2 by omega)
  have h₂ := val_large hp (show 240*u < p^2 by omega)
  rw [show 240*(2*u) = N by omega] at h₁
  rw [show 240*u = N/2 by omega, ← swap_div N p 2] at h₂
  rw [mix_large hp h5 hr weights_valid hs]
  have := fee_le hp N
  have := reward_le hp h5 hr N
  have := certificate ((recip_good hp h5).rot hr) (N/p)
  omega

private theorem val_all (hp : p.Prime) (hr : Good r) (hn : 2^80 ≤ N) (he : N = 480*u) :
    2*((top (2*u)).factorization p : ℤ) + 2*(bot u).factorization p ≤
      2*(bot (2*u)).factorization p + 2*(top u).factorization p +
      Ratio.v p (mix r N weights) + 12*(small N).factorization p +
      (charge N).factorization p + 8*(mass N r).factorization p := by
  by_cases hs : p ≤ N.sqrt
  · have h₁ := val_top p (show 240*(2*u) ≤ N by omega)
    have h₂ := val_bot p (show 240*u ≤ N by omega)
    have h₃ := mix_bound hp hr weights_valid N
    rw [weights_size] at h₃
    have h₄ := small_val hp hs
    omega
  have := val_big hp hr hn he (Nat.sqrt_lt'.mp (by omega))
  omega

private theorem compare (hr : Good r) (hn : 2^80 ≤ N) (he : N = 480*u) :
    top (2*u)^2 * bot u^2 ≤ bot (2*u)^2 * top u^2 * (N+1)^62 *
      small N^12 * charge N * mass N r^8 := by
  let R := mix r N weights
  have h₁ := pow_pos (top_pos (2*u)) 2
  have h₂ := pow_pos (bot_pos u) 2
  have h₃ := pow_pos (bot_pos (2*u)) 2
  have h₄ := pow_pos (top_pos u) 2
  have h₅ := pow_pos (small_pos N) 12
  have h₆ := charge_pos N
  have h₇ := pow_pos (mass_pos N r) 8
  have hl := Nat.mul_pos (Nat.mul_pos h₁ h₂) R.hb
  have hb := Nat.mul_pos (Nat.mul_pos h₃ h₄) R.ha
  have hc := Nat.mul_pos hb h₅
  have hd := Nat.mul_pos hc h₆
  have hfinal := Nat.mul_pos hd h₇
  have hv : top (2*u)^2 * bot u^2 * R.b ∣ bot (2*u)^2 * top u^2 * R.a *
      small N^12 * charge N * mass N r^8 := by
    rw [← Nat.factorization_le_iff_dvd hl.ne' hfinal.ne']
    intro p
    by_cases hp : p.Prime
    · have h := val_all hp hr hn he
      change 2*((top (2*u)).factorization p : ℤ) + 2*(bot u).factorization p ≤
        2*(bot (2*u)).factorization p + 2*(top u).factorization p +
        ((R.a.factorization p : ℤ) - R.b.factorization p) + 12*(small N).factorization p +
        (charge N).factorization p + 8*(mass N r).factorization p at h
      rw [factorization_mul (Nat.mul_pos h₁ h₂).ne' R.hb.ne', factorization_mul h₁.ne' h₂.ne',
        factorization_mul hd.ne' h₇.ne', factorization_mul hc.ne' h₆.ne',
        factorization_mul hb.ne' h₅.ne', factorization_mul (Nat.mul_pos h₃ h₄).ne' R.ha.ne',
        factorization_mul h₃.ne' h₄.ne']
      simp only [factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      omega
    · simp [factorization_eq_zero_of_not_prime _ hp]
  have hclose : R.Close ((N+1)^62) := by
    have := mix_close hr weights_valid N
    rwa [weights_size] at this
  apply Nat.le_of_mul_le_mul_right _ R.hb
  apply le_trans (Nat.le_of_dvd hfinal hv)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hclose.1))))
  have swap (a b c d e f : ℕ) :
      a * (b*c) * d * e * f = a * c * d * e * f * b := by ac_rfl
  exact (swap ..).le

theorem mass_lower (hn : 2^80 ≤ n) (hr : Good r) :
    2^(n/100) < mass (480*(n/200)) r :=
  grow_product (u := n/200) hn rfl rfl (compare hr (by omega) rfl)

/-- A prime product large enough for a common supply of odd-indexed
witnesses when the denominator is five. -/
theorem residue_product (hn : 2^80 ≤ n) (hr : 0 < r ∧ r < 5) :
    ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, p.Prime ∧ 11*n < 10*p ∧ 5*p ≤ 12*n ∧ p%5 = r := by
  refine ⟨band (480*(n/200)) r,
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show n/1024 ≤ n/100 by omega)).trans_lt
      (mass_lower hn hr), ?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_filter.mp hp
  have := mem_range.mp h₁
  exact ⟨h₂,by omega,by omega,h₄⟩

end TaylorGalois.Primes.Five
