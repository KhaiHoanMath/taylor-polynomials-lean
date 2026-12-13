import TaylorGalois.FourierUniformKernel
import TaylorGalois.FourierUniformCertificate

/-! # Certified bounds for the uniform geometric sum on the 210-point grid -/

namespace TaylorGalois.Fourier26.Uniform
open Finset Real
noncomputable section

set_option maxHeartbeats 1000000

theorem index_le (t : ℕ) : index t ≤ 210 := by
  have := Nat.mod_lt t (by decide : 0 < 420)
  unfold index
  omega

theorem cos_index (t : ℕ) : cos (π * index t / 210) = cos (π*t/210) := by
  let i := t % 420
  have hi : i < 420 := Nat.mod_lt _ (by decide)
  have he : π*t/210 = π*i/210 + (t/420 : ℕ)*(2*π) := by
    have h : (t:ℝ) = i + 420*(t/420 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div t 420).symm
    rw [h]
    ring
  rw [he,cos_add_nat_mul_two_pi]
  change cos (π * min i (420-i) / 210) = _
  rcases le_total i (420-i) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,Nat.cast_sub (by omega : i ≤ 420)]
    norm_num only [Nat.cast_ofNat]
    rw [show π*(420-(i:ℝ))/210 = 2*π-π*i/210 by ring,cos_two_pi_sub]

theorem cosine_error (t : ℕ) :
    |(digit (index t):ℝ)-1000000000000-
      1000000000000*cos (π*t/210)| ≤ (error t:ℝ) := by
  rw [← cos_index]
  by_cases hz : index t = 0
  · norm_num [error,hz,digit_zero]
  · have h := grid_error (index t) (by have := index_le t; omega)
      (Nat.pos_of_ne_zero hz)
    change |val (index t)-1000000000000*cos (π*index t/210)| ≤
      60*(index t:ℝ)^2-40 at h
    unfold val at h
    unfold error
    push_cast
    nlinarith only [h]

theorem digit_le (t : ℕ) : digit (index t) ≤ 2*scale := by
  have h := each digit_cert (by have := index_le t; omega : index t < 420)
  simp only [checkDigit,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1

theorem denominator_pos {t : ℕ} (ht : 0 < t) (hu : t < 210) :
    0 < denominator t := by
  have h := each denominator_pos_cert (j := t-1) (by omega)
  simp only [decide_eq_true_eq,show t-1+1=t by omega] at h
  exact h

theorem denominator_bound {t : ℕ} (ht : 0 < t) (hu : t < 210) :
    (denominator t:ℝ) ≤ 1000000000000 * (1-cos (2*π*(t/210))) := by
  have hp := denominator_pos ht hu
  have hd := digit_le (2*t)
  have he : error (2*t) ≤ 2*scale-digit (index (2*t)) := by
    unfold denominator at hp
    omega
  have hc := cosine_error (2*t)
  rw [abs_le] at hc
  rw [denominator,Nat.cast_sub he,Nat.cast_sub hd]
  unfold scale at *
  push_cast at *
  rw [show π*(2*(t:ℝ))/210 = 2*π*(t/210) by ring] at hc
  nlinarith only [hc.1]

theorem numerator_bound (m t : ℕ) :
    1000000000000 * (1-cos (2*π*m*(t/210))) ≤ (numerator m t:ℝ) := by
  have hd := digit_le (2*m*t)
  have hc := cosine_error (2*m*t)
  rw [abs_le] at hc
  rw [numerator,Nat.cast_add,Nat.cast_sub hd]
  unfold scale at *
  push_cast at *
  rw [show π*(2*(m:ℝ)*t)/210 = 2*π*m*(t/210) by ring] at hc
  nlinarith only [hc.2]

theorem radius_square {m t : ℕ} (ht : 0 < t) (hu : t < 210) :
    precision^2 * numerator m t ≤ (radius m t)^2 * denominator t := by
  have hi : index (2*(m%210)*t) = index (2*m*t) := by
    have he : 2*m*t = 2*(m%210)*t+420*((m/210)*t) := by
      have h := Nat.mod_add_div m 210
      calc
        _ = 2*(m%210+210*(m/210))*t := by rw [h]
        _ = _ := by ring
    have hh : (2*m*t)%420 = (2*(m%210)*t)%420 := by
      rw [he]
      simp [Nat.add_mod]
    simp only [index,hh]
  have hn : numerator (m%210) t = numerator m t := by
    simp only [numerator,error,hi]
  have hr : radius (m%210) t = radius m t := by
    have hz : t%210 ≠ 0 := by rw [Nat.mod_eq_of_lt hu]; omega
    simp only [radius,Nat.mod_mod,if_neg hz]
  have hc := each (radius_cert (Nat.mod_lt m (by decide : 0 < 210)))
    (j:=t-1) (by omega)
  simp only [decide_eq_true_eq,show t-1+1=t by omega,hn,hr] at hc
  exact hc

theorem unnormalized_bound {m t : ℕ} (hu : t < 210) :
    ‖unnormalized m ((t:ℝ)/210)‖ ≤ (radius m t:ℝ) / precision := by
  by_cases ht : t = 0
  · subst t
    simp [unnormalized,wave,radius,precision]
  have ht' : 0 < t := Nat.pos_of_ne_zero ht
  have hd := denominator_bound ht' hu
  have hn := numerator_bound m t
  have hs := norm_square m ((t:ℝ)/210)
  have h₁ : ‖unnormalized m ((t:ℝ)/210)‖^2 * (denominator t:ℝ) ≤ numerator m t := by
    refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans ?_
    nlinarith only [hs,hn]
  have h₂ : (precision:ℝ)^2 * numerator m t ≤ (radius m t:ℝ)^2 * denominator t := by
    exact_mod_cast radius_square ht' hu (m := m)
  have hd' : (0:ℝ) < denominator t := by exact_mod_cast denominator_pos ht' hu
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (precision:ℝ))
  have h₄ : ((precision:ℝ)*‖unnormalized m ((t:ℝ)/210)‖)^2 ≤ (radius m t:ℝ)^2 := by
    apply le_of_mul_le_mul_right (a := (denominator t:ℝ)) _ hd'
    nlinarith only [h₂,h₃]
  apply (le_div_iff₀ (by norm_num [precision] : (0:ℝ) < precision)).mpr
  nlinarith [norm_nonneg (unnormalized m ((t:ℝ)/210)), Nat.cast_nonneg (α := ℝ) (radius m t)]

end
end TaylorGalois.Fourier26.Uniform
