import TaylorGalois.PrimeSupplyCentral
import TaylorGalois.PrimeSupplyShort
import TaylorGalois.SekiPrimorial

/-!
# Quantitative residue-class bounds allowing shifts in the numerator

The shifted half-integral progressions require several omissions at
both ends of the window. We prove bounds allowing an excluded
set whose product may be exponential in the degree. In the
character estimate its product replaces the single omitted prime.
-/

namespace TaylorGalois.Primes.Shift
open Nat Finset Bias

variable {p n d : ℕ}

private theorem growth (k : ℕ) (hk : 80 ≤ k) : (10000 * (k+2))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem sqrt_bound (hn : 2^80 ≤ n) : 10000 * (log 2 n + 2) ≤ n.sqrt :=
  Nat.le_sqrt'.mpr ((growth _ (Nat.le_log_of_pow_le (by decide) hn)).trans
    (Nat.pow_log_le_self 2 (by omega)))

theorem small_set_bound (hn : 2^80 ≤ n) {s : Finset ℕ} (hs : s ⊆ window n)
    (hc : s.card ≤ 8 * n.sqrt) : (∏ p ∈ s, p) ≤ 2^(n/1000) := by
  have h₁ := sqrt_bound hn
  have h₂ := (Nat.mul_le_mul_right n.sqrt h₁).trans (Nat.sqrt_le n)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hb : 2 * n ≤ 2 ^ (Nat.log 2 n + 2) := by
    rw [pow_succ' 2 (Nat.log 2 n + 1)]
    exact Nat.mul_le_mul_left 2 hu.le
  calc
    _ ≤ ∏ _p ∈ s, 2 ^ (Nat.log 2 n + 2) :=
      prod_le_prod' fun p hp => (mem_Ioc.mp (mem_filter.mp (hs hp)).1).2.trans hb
    _ ≤ _ := by
      rw [prod_const, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (show s.card * 1000 ≤ 10000 * n.sqrt by omega)).trans
        (le_trans (le_of_eq (by ring)) h₂)

theorem many_high (hn : 2^80 ≤ n) :
    8 * n.sqrt < ((window n).filter (fun p => 3*n < 2*p)).card := by
  by_contra! h
  exact (high_product (show 10000000 ≤ n by omega)).not_ge
    ((small_set_bound hn (filter_subset _ _) h).trans (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem small_window {N : ℕ} (h : 2^80 ≤ N) :
    N ^ (N.sqrt/2+6) ≤ 2^(N/1000) := by
  have hl := sqrt_bound h
  have hs := (Nat.mul_le_mul_right N.sqrt hl).trans (Nat.sqrt_le N)
  refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_assoc]
  have h := Nat.mul_le_mul (show log 2 N + 1 ≤ log 2 N + 2 by omega)
    (show (sqrt N/2+6)*1000 ≤ 10000 * N.sqrt by omega)
  exact h.trans (le_trans (le_of_eq (by ring)) hs)

theorem window_lower (hn : 2^80 ≤ n) :
    2^(107*n/100) < ∏ p ∈ window n, p := by
  by_contra! h
  let N := 2*n
  have hn' : 2^80 ≤ N := by unfold N; omega
  have hn2 : 2 ≤ N := by omega
  have hlow := Nat.four_pow_lt_mul_centralBinom n (by omega)
  apply hlow.not_ge
  have he := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h (show n+1 ≤ N by unfold N; omega))
    (primorial_le_four_pow (N/169))) (cost1 hn2)) (cost2 hn2)) (cost3 hn2)
  have hc := (central_upper (n := n) (by omega)).trans (Nat.mul_le_mul_left _ he)
  let w := (107*n/100) + 2*(N/169) + (271*N/1000+4) + (131*N/1000+4) + (50*N/1000+4)
  calc
    _ ≤ _ := Nat.mul_le_mul (show n ≤ N by unfold N; omega) hc
    _ = N ^ (sqrt N / 2 + 6) * 2^w := by
      unfold w
      rw [show 4 = (2:ℕ)^2 by decide]
      simp only [pow_add, pow_mul, N]
      ring
    _ ≤ 2^(N/1000) * 2^w := Nat.mul_le_mul_right _ (small_window hn')
    _ ≤ 4^n := by
      rw [← pow_add, show 4 = (2:ℕ)^2 by decide, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      unfold w N
      omega

private theorem err_small (hn : 2^80 ≤ n) :
    err n * (2*n + 1)^6 ≤ 2^(68*n/100) := by
  let N := 2*n
  have hh : 2^80 ≤ N := by unfold N; omega
  have h1 := small_le (show 0 < N by omega)
  have h2 := Nat.pow_le_pow_left (ends_le (show 1 ≤ n by omega)) 2
  have h3 := Nat.pow_le_pow_left (primorial_refined (show 2^60 ≤ N/10 by omega)) 2
  have h4 := primorial_refined (show 2^60 ≤ N/107 by omega)
  have h5 := Nat.pow_le_pow_left (show N+1 ≤ N^2 by nlinarith) 6
  have h6 : N^(6*(sqrt N+1)+16+12) ≤ 2^(N/1000) := by
    have hl := sqrt_bound hh
    have hs := (Nat.mul_le_mul_right N.sqrt hl).trans (Nat.sqrt_le N)
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_assoc]
    have h := Nat.mul_le_mul (show log 2 N + 1 ≤ log 2 N + 2 by omega)
      (show (6*(sqrt N+1)+16+12)*1000 ≤ 10000 * N.sqrt by omega)
    exact h.trans (le_trans (le_of_eq (by ring)) hs)
  calc
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    _ = N^(6*(sqrt N+1)+16+12) * 2^((160*(N/10)/100)*2 + 160*(N/107)/100) := by
      simp only [N, pow_add, pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ h6
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold N
      omega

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


private theorem impossible (hn : 2^80 ≤ n) (hd : d = 3 ∨ d = 4)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {z : ℕ} (hz : 0 < z) (hz' : z ≤ 2^(193*n/1000))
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
    _ = err n * (2*n+1)^6 * (2^(193*n/1000))^2 * R.b := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply le_trans (Nat.mul_le_mul_right _ (err_small hn))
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
theorem product_residues (hn : 2^80 ≤ n) (hd : d = 3 ∨ d = 4)
    {r : ℕ} (hr : r = 1 ∨ r = d-1) :
    2^(193*n/1000) < ∏ p ∈ (window n).filter (fun p => p%d = r), p := by
  by_contra! h
  let t := (window n).filter fun p => p%d = r
  let z := ∏ q ∈ t, q
  have hz : 0 < z := prod_pos fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).2.pos
  have hu : z ≤ 2^(193*n/1000) := h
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

end TaylorGalois.Primes.Shift
