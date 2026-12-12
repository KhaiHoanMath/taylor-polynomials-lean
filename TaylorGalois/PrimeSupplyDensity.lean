import TaylorGalois.PrimeSupplyRough

/-!
# A positive lower density of degrees with a coprime witness

Consider the progression `K! * i + 1`, where `K` depends only on the
denominator. Its members have no prime divisor up to `K`. For any prime
`q` beyond this cutoff, at most `T/q + 1` of the first `T` terms are
multiples of `q`. Summing against the weight `1 / √q` gives the result.
-/

namespace TaylorGalois.PrimeSupply
open Finset Nat Filter
open scoped Classical

private theorem root_step {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ≤ v) (hd : v ^ 2 - u ^ 2 = 1) :
    1 / v ≤ 2 * (v - u) ∧ 1 / (v ^ 2) * (1 / v) ≤ 2 * (1 / u - 1 / v) := by
  have h : 1 / v ≤ 2 * (v - u) := by
    apply (div_le_iff₀ hv).mpr
    nlinarith [sq_nonneg (v - u)]
  refine ⟨h, ?_⟩
  calc
    _ ≤ 1 / (v ^ 2) * (2 * (v - u)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 1 / (u * v) * (2 * (v - u)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right huv hv.le)) (by linarith)
    _ = _ := by field_simp

private theorem root_sum (T : ℕ) {K X : ℕ} (hk : 1 ≤ K) (hx : K ≤ X) :
    (∑ q ∈ Ioc K X, ((T : ℝ) / q + 1) * (1 / Real.sqrt q)) ≤
      2 * T * (1 / Real.sqrt K - 1 / Real.sqrt X) + 2 * (Real.sqrt X - Real.sqrt K) := by
  induction X, hx using Nat.le_induction with
  | base => simp
  | succ X hx ih =>
    have hpos : 0 < X := by omega
    have hs := root_step (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < X))
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((X + 1 : ℕ) : ℝ)))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ X))
      (by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring)
    rw [Real.sq_sqrt (by positivity)] at hs
    have ht := mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg (α := ℝ) T)
    rw [show Ioc K (X + 1) = insert (X + 1) (Ioc K X) by ext; simp; omega,
      sum_insert (by simp)]
    rw [add_mul, one_mul, div_eq_mul_one_div (T : ℝ)]
    linarith only [ih, ht, hs.1]

private theorem no_small {K i q : ℕ} (hq : q ∈ (K ! * i + 1).primeFactors) : K < q := by
  by_contra! h
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hm := dvd_mul_of_dvd_left (hp.dvd_factorial.mpr h) i
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub hd hm)

private theorem equal_in_interval {M q i j : ℕ} (hqi : q ∈ (M * i + 1).primeFactors)
    (hqj : q ∈ (M * j + 1).primeFactors) (he : i / q = j / q) : i ≤ j := by
  have hp := Nat.prime_of_mem_primeFactors hqi
  have hi := Nat.dvd_of_mem_primeFactors hqi
  have hj := Nat.dvd_of_mem_primeFactors hqj
  have hc : q.Coprime M := hp.coprime_iff_not_dvd.mpr (by
    intro h
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub hi (dvd_mul_of_dvd_left h i)))
  have hd : q ∣ i - j := by
    apply hc.dvd_of_dvd_mul_left
    rw [Nat.mul_sub]
    simpa using Nat.dvd_sub hi hj
  have hm := Nat.mod_add_div i q
  rw [he] at hm
  have := Nat.mod_lt i hp.pos
  have := Nat.mod_add_div j q
  have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

private theorem hit_count {q : ℕ} (M T : ℕ) :
    ((range T).filter fun i => q ∈ (M * i + 1).primeFactors).card ≤ T / q + 1 := by
  apply le_trans _ (card_range (T / q + 1)).le
  apply card_le_card_of_injOn (fun i => i / q)
  · intro i hi
    have hl := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le))
  · intro i hi j hj he
    have hqi := (mem_filter.mp hi).2
    have hqj := (mem_filter.mp hj).2
    exact Nat.le_antisymm (equal_in_interval hqi hqj he) (equal_in_interval hqj hqi he.symm)


private theorem progression_average {K T X : ℕ} (hk : 1 ≤ K) (hx : K ≤ X)
    (hXT : K ! * T + 1 ≤ X) :
    (∑ i ∈ range T, ∑ q ∈ (K ! * i + 1).primeFactors, 1 / Real.sqrt q) ≤
      2 * T * (1 / Real.sqrt K) + 2 * Real.sqrt X := by
  have hsub (i : ℕ) (hi : i ∈ range T) : (K ! * i + 1).primeFactors ⊆ Ioc K X := by
    intro q hq
    have hle := Nat.mul_le_mul_left (K !) (mem_range.mp hi).le
    exact mem_Ioc.mpr ⟨no_small hq,
      (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mem_primeFactors hq)).trans (by omega)⟩
  calc
    _ = ∑ i ∈ range T, ∑ q ∈ Ioc K X,
        if q ∈ (K ! * i + 1).primeFactors then 1 / Real.sqrt q else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      have he : (Ioc K X).filter (· ∈ (K ! * i + 1).primeFactors) = (K ! * i + 1).primeFactors := by
        ext q
        rw [mem_filter]
        exact and_iff_right_of_imp (fun hq => hsub i hi hq)
      rw [he]
    _ = ∑ q ∈ Ioc K X, ∑ i ∈ range T,
        if q ∈ (K ! * i + 1).primeFactors then 1 / Real.sqrt q else 0 := sum_comm
    _ ≤ ∑ q ∈ Ioc K X, ((T : ℝ) / q + 1) * (1 / Real.sqrt q) := by
      apply sum_le_sum
      intro q hq
      have hpos : 0 < q := lt_of_le_of_lt (Nat.zero_le K) (mem_Ioc.mp hq).1
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh : ((T / q : ℕ) : ℝ) ≤ (T : ℝ) / q := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self T q
      have h₁ := hit_count (q := q) (K !) T
      exact (Nat.cast_le.mpr h₁).trans (by push_cast; linarith)
    _ ≤ _ := by
      apply le_trans (root_sum T hk hx)
      have h₁ : 0 ≤ (T : ℝ) * (1 / Real.sqrt X) := by positivity
      have h₂ := Real.sqrt_nonneg (K : ℝ)
      linarith

private theorem average_bound {P K M X T : ℕ} (hp : 0 < P) (hm : 0 < M)
    (hk : K = (8 * P) ^ 2) (hTX : X ≤ 2 * M * T) (hbig : (16 * M * P) ^ 2 ≤ X) :
    (P : ℝ) * (2 * T * (1 / Real.sqrt K) + 2 * Real.sqrt X) ≤ (T : ℝ) / 2 := by
  have hk' : 0 < K := lt_of_lt_of_le (Nat.pow_pos (Nat.mul_pos (by decide) hp)) hk.ge
  have hpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hm
  have h₁ : 8 * (P : ℝ) ≤ Real.sqrt K :=
    (Real.le_sqrt' (by positivity)).mpr (by exact_mod_cast hk.ge)
  have h₂ : (16 : ℝ) * M * P ≤ Real.sqrt X :=
    (Real.le_sqrt' (by positivity)).mpr (by exact_mod_cast hbig)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg X)
  rw [← sq, Real.sq_sqrt (by positivity)] at h₃
  have h₄ : (X : ℝ) ≤ 2 * M * (T : ℝ) := by exact_mod_cast hTX
  have h₅ : 8 * (P : ℝ) * Real.sqrt X ≤ T := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  have h₆ : 8 * (P : ℝ) * (1 / Real.sqrt K) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr h₁
  linarith only [mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg (α := ℝ) T), h₅]


private theorem half_average {b K T X : ℕ}
    (hk : K = (8 * penalty b) ^ 2)
    (hx : K ≤ X) (hXT : K ! * T + 1 ≤ X)
    (hTX : X ≤ 2 * K ! * T) (hbig : (16 * K ! * penalty b) ^ 2 ≤ X) :
    (penalty b : ℝ) *
      (∑ i ∈ range T, ∑ q ∈ (K ! * i + 1).primeFactors, 1 / Real.sqrt q) ≤ (T : ℝ) / 2 := by
  have hc : 0 < penalty b := Nat.mul_pos (by decide) (Nat.add_pos_right _ (by decide))
  have hk' : 0 < K := lt_of_lt_of_le (Nat.pow_pos (Nat.mul_pos (by decide) hc)) hk.ge
  apply le_trans (mul_le_mul_of_nonneg_left
    (progression_average hk' hx hXT) (Nat.cast_nonneg _))
  exact average_bound hc (factorial_pos K) hk hTX hbig

private theorem rough_count {b K T X : ℕ}
    (hk : K = (8 * penalty b) ^ 2)
    (hx : K ≤ X) (hXT : K ! * T + 1 ≤ X)
    (hTX : X ≤ 2 * K ! * T) (hbig : (16 * K ! * penalty b) ^ 2 ≤ X) :
    T ≤ 2 * ((range X).filter (Rough b)).card := by
  let good := fun i => Rough b (K ! * i + 1)
  let s := (range T).filter fun i => ¬ good i
  have hs : (s.card : ℝ) ≤ (T : ℝ) / 2 := by
    apply le_trans _ (half_average hk hx hXT hTX hbig)
    rw [mul_sum]
    calc
      (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ s, (penalty b : ℝ) *
          (∑ q ∈ (K ! * i + 1).primeFactors, 1 / Real.sqrt q) := by
        apply sum_le_sum
        intro i hi
        exact (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)))
  have hs' : s.card * 2 ≤ T := by
    exact_mod_cast (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hs
  have hsplit : ((range T).filter good).card + s.card = T := by
    simpa [s] using card_filter_add_card_filter_not (s := range T) good
  have hinj : ((range T).filter good).card ≤ ((range X).filter (Rough b)).card := by
    apply card_le_card_of_injOn (fun i => K ! * i + 1)
    · intro i hi
      obtain ⟨hlt, hgood⟩ := mem_filter.mp hi
      have hm := Nat.mul_lt_mul_of_pos_left (mem_range.mp hlt) (factorial_pos K)
      exact mem_filter.mpr ⟨mem_range.mpr (show K ! * i + 1 < X by omega), hgood⟩
    · intro i hi j hj he
      exact Nat.eq_of_mul_eq_mul_left (factorial_pos K) (Nat.add_right_cancel he)
  omega

/-- A positive lower density of degrees with a coprime interior index.
The constant in this estimate depends only on the denominator. -/
theorem rough_density (b : ℕ) :
    ∃ d : ℕ, ∀ᶠ X : ℕ in atTop, X ≤ d * ((range X).filter (Rough b)).card := by
  obtain ⟨K, hk⟩ : ∃ K, K = (8 * penalty b) ^ 2 := ⟨_, rfl⟩
  refine ⟨4 * K !, ?_⟩
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (K ! + 1),
    eventually_ge_atTop ((16 * K ! * penalty b) ^ 2)] with X hx hx' hbig
  let T := (X - 1) / (K !)
  have hp := factorial_pos K
  have ht : 1 ≤ T := Nat.div_pos (by omega) hp
  have hl : K ! * T + 1 ≤ X := by
    have := Nat.mul_div_le (X - 1) (K !)
    unfold T; omega
  have hu : X ≤ 2 * K ! * T := by
    have := Nat.mod_add_div (X - 1) (K !)
    have := Nat.mod_lt (X - 1) hp
    have := Nat.le_mul_of_pos_right (K !) ht
    rw [Nat.mul_assoc]
    unfold T at *
    omega
  have hc := rough_count (b := b) (K := K) hk hx hl hu hbig
  exact hu.trans ((Nat.mul_le_mul_left _ hc).trans (by apply le_of_eq; ring))

/-- The same conclusion for any property holding eventually at all
degrees satisfying the arithmetic condition. -/
theorem rough_density_of_eventually {P : ℕ → Prop} [DecidablePred P] (b : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, Rough b n → P n) :
    ∃ d : ℕ, ∀ᶠ X : ℕ in atTop, X ≤ d * ((range X).filter P).card := by
  obtain ⟨d, hd⟩ := rough_density b
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨2 * d, ?_⟩
  filter_upwards [hd, eventually_ge_atTop (2 * d * N)] with X hx hx'
  have hs : (range X).filter (Rough b) ⊆ range N ∪ (range X).filter P := by
    intro i hi
    obtain ⟨hi', hr⟩ := mem_filter.mp hi
    by_cases hl : i < N
    · exact mem_union_left _ (mem_range.mpr hl)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi', hN i (by omega) hr⟩)
  have hc := hx.trans (Nat.mul_le_mul_left d ((card_le_card hs).trans (card_union_le _ _)))
  rw [card_range, Nat.mul_add] at hc
  rw [Nat.mul_assoc] at hx' ⊢
  omega

end TaylorGalois.PrimeSupply

