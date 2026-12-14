import TaylorGalois.RandomAdditiveLowerTail

/-!
# Removing the auxiliary sieve order in additive lower tails

Truncation at one thirty-second of the requested degree loses at most 32
in the selected harmonic mean. The explicit ceiling order then fits inside
half the polynomial degree throughout the range m ≤ n / log n.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

theorem selectedFactorCount_mono_cutoff {K : Type*} [Field K] (f : K[X])
    {ℓ m : ℕ} (h : ℓ ≤ m) (D : ℕ → Prop) :
    selectedFactorCount f ℓ D ≤ selectedFactorCount f m D := by
  apply Multiset.card_le_card
  apply Multiset.le_filter.mpr
  refine ⟨Multiset.filter_le _ _, ?_⟩
  intro P hP
  have hP' := (Multiset.mem_filter.mp hP).2
  exact ⟨hP'.1.trans h, hP'.2⟩

theorem selectedDegreeMean_le_nat (m : ℕ) (D : ℕ → Prop) :
    selectedDegreeMean m D ≤ m := by
  calc
    _ ≤ ∑ d ∈ Icc 1 m, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      change (if D d then 1 / (d : ℝ) else 0) ≤ 1
      split
      · exact (div_le_one (by exact_mod_cast (mem_Icc.mp hd).1 : (0 : ℝ) < d)).mpr
          (by exact_mod_cast (mem_Icc.mp hd).1)
      · norm_num
    _ = m := by simp

theorem selectedDegreeMean_truncation {ℓ m B : ℕ}
    (hℓm : ℓ ≤ m) (hmB : m ≤ B * (ℓ + 1)) (D : ℕ → Prop) :
    selectedDegreeMean m D ≤ selectedDegreeMean ℓ D + B := by
  let f : ℕ → ℝ := fun d => if D d then 1 / (d : ℝ) else 0
  have hsub : Icc 1 ℓ ⊆ Icc 1 m := Icc_subset_Icc_right hℓm
  have hden : (0 : ℝ) < ℓ + 1 := by positivity
  have hbound : (∑ d ∈ Icc 1 m \ Icc 1 ℓ, f d) ≤ (B : ℝ) := by
    calc
      _ ≤ ∑ d ∈ Icc 1 m \ Icc 1 ℓ, 1 / ((ℓ : ℝ) + 1) := by
        apply sum_le_sum
        intro d hd
        have hdm := mem_Icc.mp (mem_sdiff.mp hd).1
        have hdl : ℓ + 1 ≤ d := by
          have := (mem_sdiff.mp hd).2
          simp only [mem_Icc, not_and] at this
          omega
        dsimp only [f]
        split
        · exact one_div_le_one_div_of_le hden (by exact_mod_cast hdl)
        · positivity
      _ ≤ (m : ℝ) * (1 / ((ℓ : ℝ) + 1)) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_le_card (sdiff_subset : Icc 1 m \ Icc 1 ℓ ⊆ Icc 1 m)).trans
          (by simp : (Icc 1 m).card ≤ m)
      _ ≤ B := by
        rw [← div_eq_mul_one_div]
        apply (div_le_iff₀ hden).mpr
        exact_mod_cast hmB
  have he := sum_sdiff (f := f) hsub
  change (∑ d ∈ Icc 1 m, f d) ≤ (∑ d ∈ Icc 1 ℓ, f d) + B
  linarith only [he, hbound]

def additiveSieveOrder (ℓ : ℕ) : ℕ := ⌈2 * (1 + Real.log ℓ)⌉₊

theorem additiveSieveOrder_valid (ℓ : ℕ) :
    3 * (1 + Real.log ℓ) ≤ 2 * additiveSieveOrder ℓ + 1 := by
  have hh := Nat.le_ceil (2 * (1 + Real.log ℓ))
  have hl := Real.log_natCast_nonneg ℓ
  change 3 * (1 + Real.log ℓ) ≤ 2 * (⌈2 * (1 + Real.log ℓ)⌉₊ : ℝ) + 1
  linarith only [hh, hl]

theorem additiveSieveOrder_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    additiveSieveOrder ℓ ≤ 2 * ℓ := by
  apply Nat.ceil_le.mpr
  have hlog := Real.log_le_sub_one_of_pos (by exact_mod_cast hℓ : (0 : ℝ) < ℓ)
  push_cast
  linarith only [hlog]

theorem additiveSieveOrder_budget {n m : ℕ}
    (hlog : 1 ≤ Real.log n) (hm : (m : ℝ) ≤ (n : ℝ) / Real.log n) :
    (2 * additiveSieveOrder (m / 32)) * (m / 32) ≤ n / 2 := by
  let ℓ := m / 32
  have hlog0 : 0 < Real.log n := by linarith
  have hn0 : 0 < n := by
    by_contra! hn
    have hn' : n = 0 := by omega
    simp only [hn', Nat.cast_zero, Real.log_zero] at hlog
    norm_num at hlog
  have hm' : (m : ℝ) * Real.log n ≤ n := (le_div_iff₀ hlog0).mp hm
  have hmn : m ≤ n := by
    exact_mod_cast hm.trans (div_le_self (Nat.cast_nonneg n) hlog)
  have hℓn : ℓ ≤ n := (Nat.div_le_self m 32).trans hmn
  have hℓ : (32 : ℝ) * ℓ ≤ m := by exact_mod_cast Nat.mul_div_le m 32
  have hlarge : 32 * (ℓ : ℝ) * Real.log n ≤ n :=
    (mul_le_mul_of_nonneg_right hℓ hlog0.le).trans hm'
  by_cases hzero : ℓ = 0
  · change (2 * additiveSieveOrder ℓ) * ℓ ≤ n / 2
    simp only [hzero, Nat.mul_zero, Nat.zero_le]
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hlogs : Real.log ℓ ≤ Real.log n :=
    Real.log_le_log hℓ0 (by exact_mod_cast hℓn)
  have hv : (additiveSieveOrder ℓ : ℝ) < 2 * (1 + Real.log ℓ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hv' : (additiveSieveOrder ℓ : ℝ) ≤ 5 * Real.log n := by
    linarith only [hv, hlogs, hlog]
  have hmul := mul_le_mul_of_nonneg_right hv' hℓ0.le
  have hbound : (2 * additiveSieveOrder ℓ) * ℓ * 2 ≤ n := by
    have hreal : 4 * (additiveSieveOrder ℓ : ℝ) * ℓ ≤ n := by
      nlinarith only [hmul, hlarge, mul_nonneg hℓ0.le hlog0.le]
    have hh : 4 * additiveSieveOrder ℓ * ℓ ≤ n := by exact_mod_cast hreal
    nlinarith only [hh]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hbound

theorem additiveSieve_error_coefficient {n ℓ : ℕ}
    (hn : 15 ≤ n) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    Real.exp ((1 + Real.log ℓ) / 4) * (2 * additiveSieveOrder ℓ + 1 : ℕ) ≤
      (n : ℝ)^3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn15 : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hℓn' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓn
  have hlogs := Real.log_natCast_nonneg ℓ
  have he : Real.exp ((1 + Real.log ℓ) / 4) ≤ 3 * n := by
    calc
      _ ≤ Real.exp (1 + Real.log ℓ) := Real.exp_le_exp.mpr (by linarith only [hlogs])
      _ = Real.exp 1 * ℓ := by rw [Real.exp_add, Real.exp_log hℓ0]
      _ ≤ 3 * (ℓ : ℝ) := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hℓ0.le
      _ ≤ 3 * n := mul_le_mul_of_nonneg_left hℓn' (by norm_num)
  have hv : (additiveSieveOrder ℓ : ℝ) ≤ 2 * n := by
    exact_mod_cast (additiveSieveOrder_le hℓ).trans (Nat.mul_le_mul_left 2 hℓn)
  have hc : (2 * additiveSieveOrder ℓ + 1 : ℕ) ≤ (5 : ℝ) * n := by
    push_cast
    linarith only [hv, hn1]
  calc
    _ ≤ (3 * (n : ℝ)) * (5 * n) := mul_le_mul he hc (by positivity) (by positivity)
    _ ≤ (n : ℝ)^3 := by
      have hh := mul_nonneg (sub_nonneg.mpr hn15) (sq_nonneg (n : ℝ))
      nlinarith only [hh]

end TaylorGalois.RandomPolynomial
