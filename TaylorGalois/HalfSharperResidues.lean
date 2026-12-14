import TaylorGalois.HalfSharperBounds
import TaylorGalois.HalfPrimorialAffine

/-!
# Reduced-class prime products from one million onward

The character ratio is unchanged. Its small-prime error is counted in
blocks of three, and the affine primorial estimate retains all rounding
terms. These savings give a uniform exponential product in both reduced
classes modulo three and four at the appendix's original analytic cutoff.
-/

namespace TaylorGalois.Primes.HalfSharper
open Nat Finset Bias

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 65536

variable {p n d : ℕ}

private theorem character_exponents (hn : 1000000 ≤ n) :
    32*(2*n)/1000 + ((160*((2*n)/10)/100+11000)*2 +
      (160*((2*n)/107)/100+11000)) ≤ 77*n/100 := by
  have h1 := Nat.mul_div_le (32*(2*n)) 1000
  have h2 := Nat.mul_div_le (160*((2*n)/10)) 100
  have h3 := Nat.mul_div_le (2*n) 10
  have h4 := Nat.mul_div_le (160*((2*n)/107)) 100
  have h5 := Nat.mul_div_le (2*n) 107
  have h6 := Nat.mod_lt (77*n) (by decide : 0 < 100)
  have h7 := Nat.mod_add_div (77*n) 100
  nlinarith only [hn,h1,h2,h3,h4,h5,h6,h7]

theorem character_error (hn : 1000000 ≤ n) :
    err n * (2*n+1)^6 ≤ 2^(77*n/100) := by
  let N := 2*n
  have hh : 2000000 ≤ N := by unfold N; omega
  have h1 := HalfInfinite.small_le (show 0 < N by omega)
  have h2 := Nat.pow_le_pow_left (ends_le (show 1 ≤ n by omega)) 2
  have h3 := Nat.pow_le_pow_left (primorial_affine (N/10)) 2
  have h4 := primorial_affine (N/107)
  have h5 := Nat.pow_le_pow_left (show N+1 ≤ N^2 by nlinarith) 6
  calc
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    _ = N^(2*N.sqrt+40) * 2^((160*(N/10)/100+11000)*2 +
        (160*(N/107)/100+11000)) := by
      simp only [N,pow_add,pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (character_small_error hh)
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      exact character_exponents hn

private theorem product_val (n p : ℕ) :
    (∏ q ∈ window n, q).factorization p = if p ∈ window n then 1 else 0 := by
  rw [factorization_prod_apply (fun q hq => (mem_filter.mp hq).2.ne_zero)]
  trans ∑ q ∈ window n, if p = q then 1 else 0
  · apply sum_congr rfl
    intro q hq
    rw [(mem_filter.mp hq).2.factorization, Finsupp.single_apply]
    simp [eq_comm]
  simp

private theorem prim_val (hp : p.Prime) {j : ℕ} (hj : 0 < j) (h : j ≤ 2*n/p) :
    1 ≤ (primorial (2*n/j)).factorization p := by
  have hle : p ≤ 2*n/j := by
    rw [Nat.le_div_iff_mul_le hj, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp.pos).mp h
  apply (hp.dvd_iff_one_le_factorization (primorial_ne_zero _)).mp
  exact dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)

private theorem within {s : ℤ} (hs : s = 1 ∨ s = -1) (d p : ℕ) :
    s * chi d p = 1 ∨ s * chi d p = -1 ∨ s * chi d p = 0 := by
  unfold chi
  rcases hs with rfl|rfl <;> split_ifs <;> simp


private theorem main_val (hp : p.Prime) (hd : d = 3 ∨ d = 4) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {z : ℕ} (hz : 0 < z)
    (hu : ∀ q ∈ window n, q+6 < 2*n → ¬ q ∣ z → chi d q = s) :
    ((∏ q ∈ window n, q).factorization p : ℤ) ≤
      s * Ratio.v p (weight d (2*n)) + (err n).factorization p + 2*(z.factorization p : ℤ) := by
  rw [product_val, err_val]
  have hw : p ∈ window n ↔ n+1 < p ∧ p ≤ 2*n := by simp [window,hp]
  by_cases hl : p ≤ sqrt (2*n)
  · have hq := (Nat.pow_le_pow_left hl 2).trans (Nat.sqrt_le' _)
    have h0 : p ∉ window n := by
      intro h
      have := (hw.mp h).1
      nlinarith
    rw [if_neg h0]
    have := small_val hp hl
    have := v_bound hd hp (2*n)
    rcases hs with rfl|rfl <;> omega
  rw [v_large hd hp (Nat.sqrt_lt'.mp (not_le.mp hl)), ← mul_assoc]
  have hc := within hs d p
  have he : 2*n/p = 1 ↔ n < p ∧ p ≤ 2*n := by
    have h1 : 1 ≤ 2*n/p ↔ 1*p ≤ 2*n := Nat.le_div_iff_mul_le hp.pos
    have h2 : 2 ≤ 2*n/p ↔ 2*p ≤ 2*n := Nat.le_div_iff_mul_le hp.pos
    omega

  by_cases ht : 2*n/p = 1
  · rw [ht, kernel_one hd]
    obtain ⟨ht1,ht2⟩ := he.mp ht
    by_cases he' : p ∈ endpoints n
    · have hdv : p ∣ ends n := dvd_prod_of_mem (fun q => q) he'
      have := hp.factorization_pos_of_dvd (ends_pos n).ne' hdv
      split <;> omega
    simp only [endpoints, mem_insert, mem_Ioc] at he'
    by_cases hz' : p ∣ z
    · have := hp.factorization_pos_of_dvd hz.ne' hz'
      split <;> omega
    have hu' := hu p (hw.mpr (by omega)) (by omega) hz'
    rw [hu']
    rcases hs with rfl|rfl <;> split <;> omega
  rw [if_neg (show p ∉ window n from fun h => ht (he.mpr (by have := hw.mp h; omega)))]
  obtain ⟨h1,h2,h3⟩ := kernel_control hd _ ht
  by_cases h : 2*n/p < 10
  · rw [h1 h, mul_zero]
    omega
  have := prim_val hp (by decide : 0 < 10) (by omega : 10 ≤ 2*n/p)
  by_cases h' : 2*n/p < 107
  · have := h2 h'
    rcases hc with h|h|h <;> rw [h] <;> omega
  have := prim_val hp (by decide : 0 < 107) (by omega : 107 ≤ 2*n/p)
  rcases hc with h|h|h <;> rw [h] <;> omega


private theorem impossible (hn : 1000000 ≤ n) (hd : d = 3 ∨ d = 4)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {z : ℕ} (hz : 0 < z) (hz' : z ≤ 2^(14*n/100))
    (hu : ∀ q ∈ window n, q+6 < 2*n → ¬ q ∣ z → chi d q = s) : False := by
  let R := if s = 1 then weight d (2*n) else (weight d (2*n)).inv
  have hc : R.Close ((2*n+1)^6) := by
    unfold R
    split
    · exact weight_close hd _
    · exact (weight_close hd _).inv
  have hv (p : ℕ) : Ratio.v p R = s * Ratio.v p (weight d (2*n)) := by
    rcases hs with rfl|rfl <;> simp [R, Ratio.v_inv]
  have hw : 0 < ∏ q ∈ window n, q := prod_pos fun _ h => (mem_filter.mp h).2.pos
  have he := err_pos n
  have hdv : (∏ q ∈ window n, q) * R.b ∣ R.a * err n * z^2 := by
    rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hw R.hb).ne'
      (Nat.mul_pos (Nat.mul_pos R.ha he) (pow_pos hz _)).ne']
    intro p
    by_cases hp : p.Prime
    · have h := main_val hp hd hs hz hu
      rw [← hv, Ratio.v] at h
      rw [factorization_mul hw.ne' R.hb.ne',
        factorization_mul (Nat.mul_pos R.ha he).ne' (pow_pos hz _).ne',
        factorization_mul R.ha.ne' he.ne', factorization_pow]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      omega
    · simp [factorization_eq_zero_of_not_prime _ hp]

  apply (window_lower hn).not_ge
  apply Nat.le_of_mul_le_mul_right _ R.hb
  calc
    _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos R.ha he) (pow_pos hz _)) hdv
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right (err n) hc.1)
      (Nat.pow_le_pow_left hz' 2)
    _ = err n * (2*n+1)^6 * (2^(14*n/100))^2 * R.b := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply le_trans (Nat.mul_le_mul_right _ (character_error hn))
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem residue {p : ℕ} (hp : p.Prime) (hl : 4 < p) (hd : d = 3 ∨ d = 4) :
    p%d = 1 ∨ p%d = d-1 := by
  have hv : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have := hp.eq_two_or_odd
  rcases hd with rfl|rfl <;> omega

/-- Many primes in either reduced class modulo three or four. -/
theorem product_residues (hn : 1000000 ≤ n) (hd : d = 3 ∨ d = 4)
    {r : ℕ} (hr : r = 1 ∨ r = d-1) :
    2^(14*n/100) < ∏ p ∈ (window n).filter (fun p => p%d = r), p := by
  by_contra! h
  let t := (window n).filter fun p => p%d = r
  let z := ∏ q ∈ t, q
  have hz : 0 < z := prod_pos fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).2.pos
  have hu : z ≤ 2^(14*n/100) := h
  let s : ℤ := if r = 1 then -1 else 1
  have hs : s = 1 ∨ s = -1 := by unfold s; split <;> simp
  apply impossible hn hd hs hz hu
  intro p hp _ hne
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hc,he⟩ := mem_Ioc.mp ha
  have hpr : p%d ≠ r := fun e => hne (dvd_prod_of_mem (fun q => q)
    (show p ∈ t from mem_filter.mpr ⟨hp,e⟩))
  have hd' := residue hb (by omega) hd
  unfold chi s
  split_ifs <;> omega

end TaylorGalois.Primes.HalfSharper
