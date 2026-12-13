import TaylorGalois.WindowHigh
import TaylorGalois.PrimeSupplyPower

/-!
# Elementary upper-window bounds from one million onward

The factorial-ratio argument for primes in `(3n/2, 2n]` has a substantially
smaller error if small primes are counted in blocks of three. This module
records that refinement and a quantitative allowance for a small excluded
set. Every estimate is an integer inequality.
-/

namespace TaylorGalois.Primes.HalfInfinite
open Nat Finset

theorem prime_count_le_third (s : ℕ) :
    ((range (s+1)).filter Nat.Prime).card ≤ s/3+2 := by
  let S := (range (s+1)).filter Nat.Prime
  have hi : Set.InjOn (fun p : ℕ => p/3) (S.erase 3) := by
    intro p hp q hq he
    obtain ⟨hp3, hpS⟩ := mem_erase.mp hp
    obtain ⟨hq3, hqS⟩ := mem_erase.mp hq
    have hp' := (mem_filter.mp hpS).2
    have hq' := (mem_filter.mp hqS).2
    have hpn : ¬3 ∣ p := fun h => hp3 (((Nat.dvd_prime hp').mp h).resolve_left (by decide)).symm
    have hqn : ¬3 ∣ q := fun h => hq3 (((Nat.dvd_prime hq').mp h).resolve_left (by decide)).symm
    have hpo := hp'.eq_two_or_odd
    have hqo := hq'.eq_two_or_odd
    have hp2 := hp'.two_le
    have hq2 := hq'.two_le
    change p/3=q/3 at he
    omega
  have hc : (S.erase 3).card ≤ s/3+1 := by
    calc
      _ = ((S.erase 3).image (fun p : ℕ => p/3)).card := (Finset.card_image_of_injOn hi).symm
      _ ≤ (range (s/3+1)).card := card_le_card (by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        have hp' := mem_range.mp (mem_filter.mp (mem_of_mem_erase hp)).1
        exact mem_range.mpr (by omega))
      _ = _ := card_range _
  have hs : S.card ≤ (S.erase 3).card+1 := by
    by_cases h3 : 3 ∈ S
    · rw [card_erase_of_mem h3]
      have := card_pos.mpr ⟨3,h3⟩
      omega
    · rw [erase_eq_of_notMem h3]
      omega
  exact hs.trans (by omega)

theorem small_le {N : ℕ} (h : 0 < N) :
    Bias.small N ≤ N^(2*N.sqrt+12) := by
  have hc := prime_count_le_third N.sqrt
  unfold Bias.small
  refine (prod_le_prod' fun p _ => (?_ : p^(6*log p N) ≤ N^6)).trans ?_
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ h.ne') _
  rw [prod_const, ← pow_mul]
  exact Nat.pow_le_pow_right h (by omega)

private theorem growth (k : ℕ) (hk : 21 ≤ k) :
    (65*(k+1))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem small_error {N : ℕ} (hn : 2000000 ≤ N) :
    N^(2*N.sqrt+13) ≤ 2^(31*N/1000) := by
  let k := log 2 N
  let s := N.sqrt
  have hs : 1400 ≤ s := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hk : 20 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hks : 65*(k+1) ≤ s := by
    by_cases h : 21 ≤ k
    · exact Nat.le_sqrt'.mpr ((growth k h).trans (Nat.pow_log_le_self 2 (by omega)))
    · have : k = 20 := by omega
      omega
  have hss : s^2 ≤ N := Nat.sqrt_le' N
  have hm := Nat.mul_le_mul hks (show 100*(2*s+13) ≤ 201*s by omega)
  have hb : (k+1)*(2*s+13) ≤ 31*N/1000 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hss]
  refine (Nat.pow_le_pow_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

private theorem unit_step {p u : ℕ} (hp : p.Prime)
    (h : p ≤ 240*u) (hu : 40*u < p) : High.slope (240*u/p) = 1 := by
  apply (High.slope_control _).2.2
  · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)

private theorem remove {n u v w p : ℕ} (hp : p.Prime)
    (hu : 240*u ≤ 2*n) (hv : 3*n ≤ 2*(240*v)) (hw : 40*v ≤ 240*w) :
    High.slope (240*u/p) ≤ High.slope (240*v/p) + High.slope (240*w/p)
      + ((primorial (40*w)).factorization p : ℤ) + (High.upper n).factorization p := by
  have ha := High.slope_control (240*u/p)
  have hb := High.slope_control (240*v/p)
  have hc := High.slope_control (240*w/p)
  by_cases h1 : 240*u < p
  · have := ha.2.1 (Nat.div_eq_of_lt h1)
    omega
  by_cases h2 : 240*v < p
  · have hmem : p ∈ (window n).filter (fun p => 3*n < 2*p) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩,by omega⟩
    have := hp.factorization_pos_of_dvd (High.upper_pos n).ne'
      (dvd_prod_of_mem (fun q => q) hmem)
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

theorem high_compare {n u v w : ℕ}
    (hu : 240*u ≤ 2*n) (hv : 3*n ≤ 2*(240*v)) (hw : 40*v ≤ 240*w)
    (hv' : 240*v ≤ 2*n) (hw' : 240*w ≤ 2*n) :
    High.top u * High.bot v * High.bot w ≤
      High.bot u * High.top v * High.top w * primorial (40*w) *
        High.upper n * Bias.small (2*n) := by
  have h1 := Nat.mul_pos (High.top_pos u) (High.bot_pos v)
  have h2 := Nat.mul_pos (High.bot_pos u) (High.top_pos v)
  have h3 := Nat.mul_pos h2 (High.top_pos w)
  have h4 := Nat.mul_pos h3 (primorial_pos (40*w))
  have h5 := Nat.mul_pos h4 (High.upper_pos n)
  have h6 := Nat.mul_pos h5 (Bias.small_pos (2*n))
  apply Nat.le_of_dvd h6
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos h1 (High.bot_pos w)).ne' h6.ne']
  intro p
  by_cases hp : p.Prime
  · rw [factorization_mul h1.ne' (High.bot_pos w).ne',
      factorization_mul (High.top_pos u).ne' (High.bot_pos v).ne',
      factorization_mul h5.ne' (Bias.small_pos _).ne',
      factorization_mul h4.ne' (High.upper_pos _).ne',
      factorization_mul h3.ne' (primorial_ne_zero _),
      factorization_mul h2.ne' (High.top_pos w).ne',
      factorization_mul (High.bot_pos u).ne' (High.top_pos v).ne']
    simp only [Finsupp.add_apply]
    by_cases hs : p ≤ sqrt (2*n)
    · have := Bias.small_val hp hs
      have := High.val_top p hu
      have := High.val_bot p hv'
      have := High.val_bot p hw'
      omega
    have hs' := Nat.sqrt_lt'.mp (not_le.mp hs)
    have he := remove hp hu hv hw
    rw [← High.val_large hp (hu.trans_lt hs'), ← High.val_large hp (hv'.trans_lt hs'),
      ← High.val_large hp (hw'.trans_lt hs')] at he
    omega
  simp [factorization_eq_zero_of_not_prime _ hp]

theorem high_product {n : ℕ} (hn : 1000000 ≤ n) :
    2^(106*n/1000) < High.upper n := by
  let u := 2*n/240
  let v := (3*n+479)/480
  let w := (v+5)/6
  have hu : 240*u ≤ 2*n := by omega
  have hv : 3*n ≤ 2*(240*v) := by omega
  have hw : 40*v ≤ 240*w := by omega
  have hv' : 240*v ≤ 2*n := by omega
  have hw' : 240*w ≤ 2*n := by omega
  have hl : 0 < u := by omega
  have herr : 120*u * Bias.small (2*n) ≤ 2^(31*(2*n)/1000) := by
    apply le_trans _ (small_error (by omega))
    refine (Nat.mul_le_mul (show 120*u ≤ 2*n by omega)
      (small_le (by omega : 0 < 2*n))).trans ?_
    rw [← pow_succ']
  by_contra! h
  have h₀ := Nat.mul_le_mul (Nat.mul_le_mul (High.top_lower hl) (High.bot_lower v))
    (High.bot_lower w)
  have h₁ := Nat.mul_le_mul_left (120*u) (high_compare hu hv hw hv' hw')
  rw [mul_assoc (120*u),mul_assoc (120*u)] at h₀
  have h₂ := h₀.trans h₁
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (High.bot_upper u) (High.top_upper v))
      (High.top_upper w)) (primorial_le_four_pow (40*w))) h) herr
  rw [show 4 = (2:ℕ)^2 by decide,← pow_mul 2 2 (40*w),
    show 2*(40*w)=80*w by omega] at h₃
  have h₄ := h₂.trans (le_trans (le_of_eq (by ac_rfl)) h₃)
  simp only [← pow_add] at h₄
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₄
  omega

private theorem sparse_growth (k : ℕ) (hk : 20 ≤ k) :
    (40*(k+2))^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [Nat.mul_le_mul hk hk]

theorem small_set_bound {n : ℕ} (hn : 1000000 ≤ n) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p ≤ 2*n) (hc : S.card ≤ n.sqrt/10+10) :
    (∏ p ∈ S,p) ≤ 2^(n/250) := by
  let k := log 2 n
  let s := n.sqrt
  have hs : 1000 ≤ s := Nat.le_sqrt'.mpr hn
  have hk : 19 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hks : 40*(k+2) ≤ s := by
    by_cases h : 20 ≤ k
    · exact Nat.le_sqrt'.mpr ((sparse_growth k h).trans (Nat.pow_log_le_self 2 (by omega)))
    · have : k = 19 := by omega
      omega
  have hm := Nat.mul_le_mul hks (show 100*(s/10+10) ≤ 11*s by omega)
  have hss : s^2 ≤ n := Nat.sqrt_le' n
  have hb : (k+2)*(s/10+10) ≤ n/250 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith only [hm,hss]
  have hpow : 2*n ≤ 2^(k+2) := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    change n ≤ 2^(k+1) at h
    rw [show k+2=k+1+1 by omega,pow_succ]
    simpa only [mul_comm] using Nat.mul_le_mul_left 2 h
  calc
    _ ≤ ∏ _p ∈ S,2*n := prod_le_prod' hS
    _ = (2*n)^S.card := prod_const _
    _ ≤ (2^(k+2))^(s/10+10) :=
      (Nat.pow_le_pow_left hpow _).trans (Nat.pow_le_pow_right (by positivity) hc)
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hb

end TaylorGalois.Primes.HalfInfinite
