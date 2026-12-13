import TaylorGalois.FourierUpper

/-!
# All interval lengths at least twenty-six

Convolution with a uniform law gives positive mass to each letter.
We retain a uniform relative margin in all the Fourier inequalities.
-/

namespace TaylorGalois.Fourier26
open Finset Real
noncomputable section

set_option maxHeartbeats 800000

/-- The frequency for index j corresponds to the letter j+1. -/
def spectrum (L : ℕ) (μ : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ j ∈ range L, (μ j : ℂ) * wave (2 * π * (j+1:ℝ) * x)

/-- The strict four-prime test, allowing every integer shift. -/
def Passes (P L : ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ q r : ℕ, q*r = P → 1 < q → ∀ l : ℤ,
    (∑ k ∈ range q, ‖spectrum L μ ((k:ℝ)/q + l/r)‖) < Real.sqrt q

/-- A version on the finite alphabet with a uniform margin. -/
def FourierTest {L : ℕ} (w : Fin L → ℝ) : Prop :=
  ∀ q r : ℕ, q*r = 210 → 1 < q → ∀ l : ℤ,
    (∑ k ∈ range q, ‖∑ j : Fin L, (w j : ℂ) *
      wave (2 * π * (j.val+1:ℝ) * ((k:ℝ)/q+l/r))‖) < (199/200) * Real.sqrt q

/-- Convolution of the 26-letter law with the uniform law on 0,...,L−26. -/
def spread (L i : ℕ) : ℝ :=
  ∑ j ∈ range 26, ∑ z ∈ range (L-25),
    if j+z = i then law j / (↑(L-25 : ℕ):ℝ) else 0

theorem spread_pos {L i : ℕ} (hL : 26 ≤ L) (hi : i < L) : 0 < spread L i := by
  let a := min i 25
  have ha : a < 26 := by unfold a; omega
  have hb : i-a < L-25 := by unfold a; omega
  have nd : 0 < (↑(L-25 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < L-25)
  unfold spread
  refine sum_pos' (fun j hj => sum_nonneg fun z _ => ?_)
    ⟨a, mem_range.mpr ha, sum_pos' (fun z _ => ?_) ⟨i-a, mem_range.mpr hb, ?_⟩⟩
  · split
    · exact div_nonneg ((law_spec.1 j (mem_range.mp hj)).1.le) nd.le
    · exact le_rfl
  · split
    · exact div_nonneg ((law_spec.1 a ha).1.le) nd.le
    · exact le_rfl
  · rw [if_pos (by unfold a; omega : a+(i-a) = i)]
    exact div_pos (law_spec.1 a ha).1 nd

theorem spread_sum {L : ℕ} (hL : 26 ≤ L) :
    ∑ i ∈ range L, spread L i = 1 := by
  have nd : (↑(L-25 : ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : L-25 ≠ 0)
  unfold spread
  rw [sum_comm, ← law_spec.2]
  refine sum_congr rfl ?_
  intro j hj
  rw [sum_comm]
  calc
    _ = ∑ _z ∈ range (L-25), law j / (↑(L-25 : ℕ):ℝ) := by
      refine sum_congr rfl ?_
      intro z hz
      have h : j+z ∈ range L := by
        have := mem_range.mp hj
        have := mem_range.mp hz
        exact mem_range.mpr (by omega)
      simp [h]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ nd]

private theorem spread_fourier {L : ℕ} (hL : 26 ≤ L) (x : ℝ) :
    spectrum L (spread L) x =
      transform x * (∑ z ∈ range (L-25), wave (2*π*z*x) / (↑(L-25 : ℕ):ℂ)) := by
  unfold spectrum spread transform
  simp only [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro j hj
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro z hz
  have h : j+z ∈ range L := by
    have := mem_range.mp hj
    have := mem_range.mp hz
    exact mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem (j+z) h (fun i _ hne => by simp [Ne.symm hne])]
  rw [if_pos rfl, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [show 2*π*((↑(j+z):ℝ)+1)*x = 2*π*((j:ℝ)+1)*x + 2*π*z*x by push_cast; ring,
    wave_add]
  ring


theorem norm_spread_le {L : ℕ} (hL : 26 ≤ L) (x : ℝ) :
    ‖spectrum L (spread L) x‖ ≤ ‖transform x‖ := by
  have nd : (↑(L-25 : ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : L-25 ≠ 0)
  rw [spread_fourier hL, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_sum_le _ _).trans ?_)
  simp only [norm_div, norm_wave, Complex.norm_natCast, sum_const, card_range, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ nd]

theorem spread_four_prime {L q r : ℕ} (hL : 26 ≤ L)
    (hqr : q*r = 210) (hq : 1 < q) (l : ℤ) :
    (∑ k ∈ range q, ‖spectrum L (spread L) ((k:ℝ)/q + l/r)‖) <
      (199 / 200) * Real.sqrt q := by
  refine lt_of_le_of_lt (sum_le_sum (fun k _ => norm_spread_le hL _)) ?_
  change block q r l < _
  have hb := sharp_block hqr hq l
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hp := Real.sqrt_nonneg (q:ℝ)
  split at hb
  · rename_i he
    subst q
    push_cast at hs hp ⊢
    nlinarith [show (0:ℝ) ≤ 72/5 by norm_num]
  · have h : (1:ℝ) < q := by exact_mod_cast hq
    nlinarith

theorem spread_passes {L : ℕ} (hL : 26 ≤ L) : Passes 210 L (spread L) := by
  intro q r hqr hq l
  refine (spread_four_prime hL hqr hq l).trans_le ?_
  linarith [Real.sqrt_nonneg (q:ℝ)]

theorem exists_law {L : ℕ} (hL : 26 ≤ L) :
    ∃ w : Fin L → ℝ, (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧ FourierTest w := by
  refine ⟨fun j => spread L j.val, fun j => spread_pos hL j.isLt, ?_, ?_⟩
  · rw [← Finset.sum_range (f := spread L)]
    exact spread_sum hL
  · intro q r hqr hq l
    have ht := spread_four_prime hL hqr hq l
    unfold spectrum at ht
    simp only [Finset.sum_range] at ht
    simpa only [Finset.sum_range] using ht

end
end TaylorGalois.Fourier26
