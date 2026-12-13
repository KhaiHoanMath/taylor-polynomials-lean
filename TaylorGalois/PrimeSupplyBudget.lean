import TaylorGalois.PrimeSupplyCorollaries

/-!
# One fixed allowance for excluded primes

A logarithmic loss of size εn and the loss of a small constant times
n / log n are interchangeable, up to absolute factors. Only failures
at witness primes matter. These primes lie below (b+1)n, and a fixed
margin above n can be absorbed in the loss.
-/

namespace TaylorGalois.Reciprocal
open Filter Finset PrimeSupply
open scoped Topology Classical

variable {a : ℤ} {b c n p K L : ℕ} {v : ℕ → ℕ → ℚ} {u : ℕ → ℚ}

/-- In a single row, all but an exceptional product of primes have
the requisite integrality and the three unit conditions. -/
def LossAt (a : ℤ) (b c K n : ℕ) (u : ℕ → ℚ) : Prop :=
  ∃ E : Finset ℕ, (∀ p ∈ E, p.Prime ∧ n < p) ∧ (∏ p ∈ E, p) ≤ 2^(n/K) ∧
    ∀ p j : ℕ, n+c < p → p ∉ E → Witness a b n p j → GoodWeights n p j u

/-- The product bound is imposed for one fixed positive K. -/
def SmallLoss (a : ℤ) (b c K : ℕ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∀ᶠ n : ℕ in atTop, LossAt a b c K n (v n)

/-- Exactly the witness primes above n+c where at least one of the
weight conditions fails. The cutoff includes all witnesses, even
before the asymptotic range n ≥ |a|. -/
noncomputable def failedPrimes (a : ℤ) (b c n : ℕ) (u : ℕ → ℚ) : Finset ℕ :=
  (Nat.primesLE (a.natAbs + b*n)).filter fun p ↦
    n+c < p ∧ ∃ j, Witness a b n p j ∧ ¬GoodWeights n p j u

theorem mem_failedPrimes :
    p ∈ failedPrimes a b c n u ↔ n+c < p ∧ ∃ j, Witness a b n p j ∧ ¬GoodWeights n p j u := by
  rw [failedPrimes,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,j,w,_⟩
  refine Nat.mem_primesLE.mpr ⟨?_,w.prime⟩
  obtain ⟨t,ht,he⟩ := w.special
  have hz : t ≠ 0 := fun h ↦ ht (h.symm ▸ dvd_zero _)
  have hd : p ≤ (a+(b:ℤ)*j).natAbs := by
    rw [he, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left p (Int.natAbs_pos.mpr hz)
  refine hd.trans ((Int.natAbs_add_le _ _).trans ?_)
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ w.le) _

theorem LossAt.mono (hr : LossAt a b c K n u) (hL : 0 < L) (hle : L ≤ K) :
    LossAt a b c L n u := by
  obtain ⟨E,hE,hp,hw⟩ := hr
  exact ⟨E,hE,hp.trans (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_left hle hL)),hw⟩

theorem LossAt.of_failedPrimes
    (hl : (∏ p ∈ failedPrimes a b c n u, p) ≤ 2^(n/K)) :
    LossAt a b c K n u := by
  refine ⟨_,?_,hl,?_⟩
  · intro p hp
    obtain ⟨_,j,w,_⟩ := mem_failedPrimes.mp hp
    exact ⟨w.prime,w.large⟩
  · intro p j hp he w
    exact of_not_not (fun hn ↦ he (mem_failedPrimes.mpr ⟨hp,j,w,hn⟩))

/-- The cardinality version, with the coefficient measured using natural
logarithms. The number of excluded primes is compared to n / log n. -/
def FewFailures (a : ℤ) (b c : ℕ) (ε : ℝ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    ((failedPrimes a b c n (v n)).card : ℝ) ≤ ε * n / Real.log n

theorem SmallLoss.fewFailures (hr : SmallLoss a b c K v) (hK : 0 < K) :
    FewFailures a b c (Real.log 2 / K) v := by
  filter_upwards [hr,eventually_gt_atTop 1] with n hn hn'
  obtain ⟨E,hE,hl,hw⟩ := hn
  have hs : failedPrimes a b c n (v n) ⊆ E := by
    intro p hp
    obtain ⟨hp',j,w,hbad⟩ := mem_failedPrimes.mp hp
    exact of_not_not fun h ↦ hbad (hw p j hp' h w)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((le_div_iff₀ hlog).mpr ?_)
  have hp : 0 < ∏ p ∈ E, (p:ℝ) := prod_pos fun p h ↦ Nat.cast_pos.mpr (hE p h).1.pos
  have hu : (∏ p ∈ E, (p:ℝ)) ≤ 2^(n/K) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hl
  have h₁ := Real.log_le_log hp hu
  rw [Real.log_prod (fun p h ↦ Nat.cast_ne_zero.mpr (hE p h).1.ne_zero),Real.log_pow] at h₁
  calc
    _ = ∑ _ ∈ E, Real.log n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ E, Real.log p := sum_le_sum fun p h ↦
      Real.log_le_log (by positivity) (by exact_mod_cast (hE p h).2.le)
    _ ≤ _ := h₁.trans (by
      have h₂ : ((n/K:ℕ):ℝ) * K ≤ n := by exact_mod_cast Nat.div_mul_le_self n K
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h₂ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))])

private theorem margin_bound (c : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (c:ℝ)*Real.log n ≤ ε*n := by
  have hlim : Tendsto (fun n : ℕ ↦ (c:ℝ) * (Real.log n / n)) atTop (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (c:ℝ)
  filter_upwards [eventually_gt_atTop 0,hlim.eventually (gt_mem_nhds he)] with n hn h
  change (c:ℝ) * (Real.log n / n) < ε at h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  exact h.le


private theorem without_margin (a : ℤ) (b c n : ℕ) (u : ℕ → ℚ) :
    (failedPrimes a b 0 n u).card ≤ (failedPrimes a b c n u).card + c := by
  have hs : failedPrimes a b 0 n u ⊆ failedPrimes a b c n u ∪ Ioc n (n+c) := by
    intro p hp
    obtain ⟨hl,hp'⟩ := mem_failedPrimes.mp hp
    rcases lt_or_ge (n+c) p with h|h
    · exact mem_union_left _ (mem_failedPrimes.mpr ⟨h,hp'⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by simp))

/-- Converting a fixed fractional loss to an exponential allowance costs
at most a factor eight, including the removal of the fixed margin c. -/
theorem FewFailures.smallLoss
    (hf : FewFailures a b c (Real.log 2 / ((8*K:ℕ):ℝ)) v) (hK : 0 < K) :
    SmallLoss a b 0 K v := by
  let ε := Real.log 2 / ((8*K:ℕ):ℝ)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [hf,margin_bound c he,eventually_gt_atTop 1,eventually_ge_atTop a.natAbs,
    eventually_ge_atTop (b+1),eventually_ge_atTop K] with n hf' hm hn ha hb hk
  let E := failedPrimes a b 0 n (v n)
  have hp (p) (h : p ∈ E) : p.Prime ∧ p ≤ n^2 := by
    obtain ⟨_,j,w,_⟩ := mem_failedPrimes.mp h
    rw [sq]
    exact ⟨w.prime,(w.size ha).trans (Nat.mul_le_mul_right n hb)⟩
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hc : (E.card:ℝ)*Real.log n ≤ 2*ε*n := by
    have h₁ : (E.card:ℝ) ≤ (failedPrimes a b c n (v n)).card + (c:ℝ) :=
      by exact_mod_cast without_margin a b c n (v n)
    have h₂ : ((failedPrimes a b c n (v n)).card:ℝ)*Real.log n ≤ ε*n :=
      (le_div_iff₀ hlogn).mp hf'
    linarith [mul_le_mul_of_nonneg_right h₁ hlogn.le]
  refine LossAt.of_failedPrimes ?_
  have hprod : (∏ p ∈ E, (p:ℝ)) ≤ 2^(n/K) := by
    have hpos : 0 < ∏ p ∈ E, (p:ℝ) := prod_pos fun p h ↦ Nat.cast_pos.mpr (hp p h).1.pos
    apply (Real.log_le_log_iff hpos (by positivity)).mp
    rw [Real.log_prod (fun p h ↦ Nat.cast_ne_zero.mpr (hp p h).1.ne_zero),Real.log_pow]
    calc
      _ ≤ ∑ _ ∈ E, Real.log ((n:ℝ)^2) := sum_le_sum fun p h ↦
        Real.log_le_log (Nat.cast_pos.mpr (hp p h).1.pos) (by exact_mod_cast (hp p h).2)
      _ ≤ 4 * ε * n := by rw [sum_const,nsmul_eq_mul,Real.log_pow]; push_cast; linarith
      _ ≤ _ := by
        have hq : 0 < n/K := Nat.div_pos hk hK
        have hkn : n/K + 1 ≤ 2 * (n/K) := by omega
        have ht : n ≤ 2*K*(n/K) := (Nat.lt_mul_div_succ n hK).le.trans
          ((Nat.mul_le_mul_left K hkn).trans (by rw [← mul_assoc,mul_comm K 2]))
        have ht' : (n:ℝ) ≤ 2*K*((n/K:ℕ):ℝ) := by exact_mod_cast ht
        apply (mul_le_mul_of_nonneg_left ht' (show 0 ≤ 4*ε by positivity)).trans
        unfold ε
        push_cast
        exact le_of_eq (by field_simp; norm_num)
  rw [← Nat.cast_prod] at hprod
  exact_mod_cast hprod

theorem SmallLoss.without_margin (hr : SmallLoss a b c (8*K) v) (hK : 0 < K) :
    SmallLoss a b 0 K v :=
  (hr.fewFailures (by positivity)).smallLoss hK

end TaylorGalois.Reciprocal
