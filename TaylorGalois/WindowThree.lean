import TaylorGalois.WindowThreeCost

/-!
# Two-sided elementary estimates for primes in either unit class modulo three
-/

namespace TaylorGalois.Primes
namespace Three
open Nat Finset

def classProd (r n : ℕ) :=
  ∏ p ∈ (Ioc 0 n).filter (fun p => p.Prime ∧ p%3=r), p

theorem class_pos (r n : ℕ) : 0 < classProd r n :=
  prod_pos fun _ h => (mem_filter.mp h).2.1.pos

private theorem val_prod {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (p : ℕ) :
    (∏ q ∈ s, q).factorization p = if p ∈ s then 1 else 0 := by
  rw [factorization_prod_apply (fun q hq => (hs q hq).ne_zero)]
  trans ∑ q ∈ s, if p = q then 1 else 0
  · apply sum_congr rfl
    intro q hq
    rw [(hs q hq).factorization, Finsupp.single_apply]
    simp [eq_comm]
  simp

private theorem val_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (primorial n).factorization p = if p ≤ n then 1 else 0 := by
  unfold primorial
  rw [val_prod (fun _ h => (mem_filter.mp h).2)]
  simp [hp]

private theorem val_class {p : ℕ} (hp : p.Prime) (r n : ℕ) :
    (classProd r n).factorization p = if p ≤ n ∧ p%3=r then 1 else 0 := by
  unfold classProd
  rw [val_prod (fun _ h => (mem_filter.mp h).2.1)]
  simp [hp, hp.pos]

private def orient (r n : ℕ) :=
  if r = 1 then weight n else (weight n).inv

private theorem orient_close (r n : ℕ) : (orient r n).Close ((n+1)^13) := by
  unfold orient
  split
  · exact close _
  · exact (close _).inv

private theorem discrepancy {n p r : ℕ} (hn : 2^80 ≤ n) (hp : p.Prime)
    (hr : r = 1 ∨ r = 2) :
    |2*((classProd r n).factorization p : ℤ) - (primorial n).factorization p -
      Bias.Ratio.v p (orient r n)| ≤ ((cost n).factorization p : ℤ) := by
  rw [val_class hp, val_prime hp]
  have hc := cost_val hp n
  have he := estimate (n/p)
  by_cases h : p ≤ n.sqrt
  · have hv := Bias.small_val hp h
    have hb := abs_le.mp (v_bound hp n)
    have hl : 1 ≤ log p n := Nat.le_log_of_pow_le hp.one_lt
      (by rw [pow_one]; nlinarith [Nat.sqrt_le n, hp.pos])
    have hh : 0 ≤ envelope (n/p) := (abs_nonneg _).trans he
    unfold orient
    split_ifs <;> simp [Bias.Ratio.v_inv, abs_le] <;> omega
  have hs := Nat.sqrt_lt'.mp (not_le.mp h)
  have ha : ¬3 ∣ p := by
    intro hh
    have := (Nat.dvd_prime hp).mp hh
    rcases this with h'|h'
    · omega
    · subst p
      norm_num at hs
      omega
  have hr' : p%3 = 1 ∨ p%3 = 2 := by omega
  have hh : n/p = 0 ↔ ¬ p ≤ n := by
    have : 1 ≤ n/p ↔ 1*p ≤ n := Nat.le_div_iff_mul_le hp.pos
    simpa only [one_mul, Nat.one_le_iff_ne_zero, not_not] using not_iff_not.mpr this
  have hl := he.trans (show envelope (n/p) ≤ ((cost n).factorization p : ℤ) by omega)
  rcases hr with rfl|rfl <;> rcases hr' with h'|h' <;> by_cases hle : p ≤ n <;>
    simp [orient, Bias.Ratio.v_inv, v_large hp hs, Bias.chi, h', hh, hle, abs_le] at hl ⊢ <;> omega

private theorem compare {n x y : ℕ} (hn : 2^80 ≤ n) (hx : 0 < x) (hy : 0 < y)
    (R : Bias.Ratio) (h : R.Close ((n+1)^13))
    (hv : ∀ p : ℕ, p.Prime → (x.factorization p : ℤ) - y.factorization p -
      Bias.Ratio.v p R ≤ ((cost n).factorization p : ℤ)) :
    x ≤ 2^(133*n/1000) * y := by
  have hh := Nat.mul_pos (Nat.mul_pos R.ha (cost_pos n)) hy
  have hd : x * R.b ∣ R.a * cost n * y := by
    rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hx R.hb).ne' hh.ne']
    intro p
    by_cases hp : p.Prime
    · have hl := hv p hp
      unfold Bias.Ratio.v at hl
      rw [factorization_mul hx.ne' R.hb.ne',
        factorization_mul (Nat.mul_pos R.ha (cost_pos n)).ne' hy.ne',
        factorization_mul R.ha.ne' (cost_pos n).ne']
      simp only [Finsupp.add_apply]
      omega
    · simp [factorization_eq_zero_of_not_prime _ hp]
  apply Nat.le_of_mul_le_mul_right _ R.hb
  calc
    _ ≤ _ := Nat.le_of_dvd hh hd
    _ ≤ _ := Nat.mul_le_mul_right y (Nat.mul_le_mul_right (cost n) h.1)
    _ = cost n * (n+1)^13 * y * R.b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cost_le hn))

end Three

open Three Nat Finset

theorem cumulative_three {n : ℕ} (hn : 2^80 ≤ n) {r : ℕ} (hr : r = 1 ∨ r = 2) :
    primorial n ≤ 2^(133*n/1000) * (∏ p ∈ (Ioc 0 n).filter (fun p => p.Prime ∧ p%3=r), p)^2 ∧
    (∏ p ∈ (Ioc 0 n).filter (fun p => p.Prime ∧ p%3=r), p)^2 ≤ 2^(133*n/1000) * primorial n := by
  have hc := orient_close r n
  have hp := pow_pos (class_pos r n) 2
  constructor
  · refine Three.compare hn (primorial_pos n) hp _ hc.inv ?_
    intro p h
    rw [Bias.Ratio.v_inv, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have := (abs_le.mp (discrepancy hn h hr)).1
    unfold classProd at this
    omega
  · refine Three.compare hn hp (primorial_pos n) _ hc ?_
    intro p h
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have := (abs_le.mp (discrepancy hn h hr)).2
    unfold classProd at this
    omega

end TaylorGalois.Primes
