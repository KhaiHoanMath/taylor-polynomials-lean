import TaylorGalois.FourierLaw

/-!
# A dual obstruction for 25 consecutive integers

The law can have zero coefficients. Translation only affects the phase,
so we center the frequencies at the thirteenth letter.
-/

namespace TaylorGalois.Fourier26
open Real Finset
noncomputable section

set_option maxHeartbeats 800000

def grid (P t : ℕ) : ℝ := 2 * π * ((t:ℝ)/P)

private theorem center_re (P t L : ℕ) (μ : ℕ → ℝ) :
    (wave (-13 * grid P t) * spectrum L μ (t/P)).re =
      ∑ j ∈ range L, μ j * cos (((j:ℝ)-12) * grid P t) := by
  unfold spectrum
  rw [mul_sum, Complex.re_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_left_comm, ← wave_add,
    show -13 * grid P t + 2 * π * (j+1:ℝ) * (t/P) = ((j:ℝ)-12) * grid P t by
      unfold grid; ring]
  rw [Complex.re_ofReal_mul, wave, Complex.exp_ofReal_mul_I_re]

private theorem even_frequency {j : ℕ} (hj : j < 25) :
    ∃ k : ℕ, k ≤ 12 ∧ ∀ x : ℝ, cos (((j:ℝ)-12)*x) = cos (k*x) := by
  by_cases h : j ≤ 12
  · refine ⟨12-j, by omega, fun x => ?_⟩
    rw [Nat.cast_sub h, Nat.cast_ofNat, ← neg_sub, neg_mul, cos_neg]
  · refine ⟨j-12, by omega, fun x => ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]

/-- Any real dual weight with these 13 lower bounds obstructs the full
Fourier test, already at the divisor P itself. -/
theorem fails_of_dual {P L : ℕ} {μ : ℕ → ℝ} (hP : 1 < P) (hL : L ≤ 25)
    (hμ : ∀ j < L, 0 ≤ μ j) (h₁ : ∑ j ∈ range L, μ j = 1)
    (W : ℕ → ℝ) (hW : ∀ t < P, |W t| ≤ 1)
    (hl : ∀ j : ℕ, j ≤ 12 → Real.sqrt P ≤ ∑ t ∈ range P, W t * cos (j * grid P t)) :
    ¬ Passes P L μ := by
  intro h
  have ht := h P 1 (mul_one P) hP 0
  simp only [Int.cast_zero, zero_div, add_zero] at ht
  apply (not_le.mpr ht)
  calc
    _ = ∑ j ∈ range L, μ j * Real.sqrt P := by rw [← sum_mul, h₁, one_mul]
    _ ≤ ∑ j ∈ range L, ∑ t ∈ range P,
        W t * (μ j * cos (((j:ℝ)-12) * grid P t)) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨k,hk,he⟩ := even_frequency ((mem_range.mp hj).trans_le hL)
      refine (mul_le_mul_of_nonneg_left (hl k hk) (hμ j (mem_range.mp hj))).trans ?_
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl (fun t _ => by rw [he, mul_left_comm]))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro t ht
      rw [← mul_sum, ← center_re]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hW _ (mem_range.mp ht))).trans ?_
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, norm_wave, one_mul]

/-- Even dual weights at modulus 210, scaled back from the unsigned table. -/
def dualWave (t : ℕ) : ℝ := ((dual t : ℝ)-10)/10

theorem dualWave_bound (t : ℕ) (ht : t < 210) : |dualWave t| ≤ 1 := by
  have hu : dual t ≤ 20 := of_decide_eq_true (each dual_range ht)
  have hc : (dual t:ℝ) ≤ 20 := by exact_mod_cast hu
  rw [dualWave, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (dual t)]

private theorem dual_term (j t : ℕ) (ht : t < 210) :
    (dualLeft j t : ℝ) - dualRight j t ≤
      10*1000000000000 * (dualWave t * cos (j * grid 210 t)) + 10*20000000 := by
  have he := digit_error (2*j*t)
  have hw := mul_le_mul (dualWave_bound t ht) he (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hw
  have hh := (abs_le.mp hw).2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    show π * (2*(j:ℝ)*t)/210 = j * grid 210 t by unfold grid; push_cast; ring] at hh
  unfold val dualWave at hh
  unfold dualLeft dualRight dualWave scale
  push_cast
  linarith only [hh]

theorem dual_moment (j : ℕ) (hj : j ≤ 12) :
    73/5 < ∑ t ∈ range 210, dualWave t * cos (j * grid 210 t) := by
  have h := each dual_cert (show j < 13 by omega)
  simp only [checkDual, scale] at h
  have h := of_decide_eq_true h
  have hl := (Nat.cast_lt (α := ℝ)).mpr h
  rw [cast_total, Nat.cast_add, cast_total] at hl
  push_cast at hl
  have hu := sum_le_sum (s := range 210) (fun t ht => dual_term j t (mem_range.mp ht))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hu
  push_cast at hu
  linarith only [hl, hu]

theorem fails_at_210 {L : ℕ} {μ : ℕ → ℝ} (hL : L ≤ 25)
    (hμ : ∀ j < L, 0 ≤ μ j) (h₁ : ∑ j ∈ range L, μ j = 1) :
    ¬ Passes 210 L μ := by
  apply fails_of_dual (by decide) hL hμ h₁ dualWave dualWave_bound
  intro j hj
  apply le_trans _ (dual_moment j hj).le
  have hh := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) 210)
  push_cast at hh ⊢
  nlinarith

end
end TaylorGalois.Fourier26
