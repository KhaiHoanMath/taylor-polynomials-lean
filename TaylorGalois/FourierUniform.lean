import TaylorGalois.FourierUniformReduction
import TaylorGalois.FourierUniformCertificate

/-! # The uniform four-prime Fourier test for every alphabet length at least 35

The margin is the same 199/200 used in `FourierTest`. All numerical bounds
are checked by Lean's kernel; the reduction covers arbitrarily long intervals.
-/

namespace TaylorGalois.Fourier26.Uniform
open Finset Real
noncomputable section

set_option maxHeartbeats 1000000

theorem finite_four_prime {m q r : ℕ} (hm : 35 ≤ m) (hu : m < 245)
    (hqr : q*r = 210) (hq : 1 < q) (l : ℤ) :
    block m q r l < (199/200)*Real.sqrt q := by
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hq' : q < 211 := by have := Nat.le_mul_of_pos_right q hr; omega
  have hmod : 210%q = 0 := Nat.mod_eq_zero_of_dvd ⟨r,hqr.symm⟩
  have hr' : 210/q = r := by rw [← hqr,Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨s,hs,hbs⟩ := block_period (m:=m) (q:=q) hr l
  have hc := each (uniform_cert hm hu) hq'
  rw [checkDivisor,if_pos ⟨hq,hmod⟩,hr'] at hc
  have ht := each hc hs
  simp only [checkBlock,decide_eq_true_eq] at ht
  have ht' : (200*(majorant m q s:ℝ))^2 <
      199^2*(q:ℝ)*((precision:ℝ)*m)^2 := by exact_mod_cast ht
  have hB := block_bound (by omega : 0 < m) hqr s
  have hd : (0:ℝ) < precision*m := by unfold precision; positivity
  have hb : block m q r s ^ 2 < (199/200)^2*(q:ℝ) := by
    apply lt_of_le_of_lt (pow_le_pow_left₀ (block_nonneg m q r s) hB 2)
    rw [div_pow,div_lt_iff₀ (sq_pos_of_pos hd)]
    nlinarith only [ht']
  rw [hbs]
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q)
  have hpos := Real.sqrt_nonneg (q:ℝ)
  nlinarith [block_nonneg m q r s]

theorem four_prime {L q r : ℕ} (hL : 35 ≤ L) (hqr : q*r = 210)
    (hq : 1 < q) (l : ℤ) : block L q r l < (199/200)*Real.sqrt q := by
  have hs := representative_spec hL
  exact (block_le_representative hL hqr l).trans_lt
    (finite_four_prime hs.1 hs.2.1 hqr hq l)

/-- The uniform law satisfies the exact quantitative Fourier condition. -/
theorem fourierTest {L : ℕ} (hL : 35 ≤ L) :
    FourierTest (fun _ : Fin L => (L:ℝ)⁻¹) := by
  intro q r hqr hq l
  have h := four_prime hL hqr hq l
  unfold block at h
  simp only [transform_spectrum,spectrum,Finset.sum_range] at h
  simpa only [Finset.sum_range] using h

end
end TaylorGalois.Fourier26.Uniform
