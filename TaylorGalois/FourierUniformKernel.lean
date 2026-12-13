import TaylorGalois.FourierLaw
import Mathlib.Algebra.Ring.GeomSum

/-! # Geometric-sum identities for uniform coefficient laws -/

namespace TaylorGalois.Fourier26.Uniform
open Finset Real
noncomputable section

def unnormalized (m : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range m, wave (2*π*(j+1:ℝ)*x)

def transform (m : ℕ) (x : ℝ) : ℂ := unnormalized m x / (m:ℂ)

theorem wave_pow (x : ℝ) (n : ℕ) : wave x ^ n = wave (n*x) := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_wave_sub_one_sq (x : ℝ) : ‖wave x - 1‖^2 = 2*(1-cos x) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (wave x).re = cos x := by
    unfold wave
    exact Complex.exp_ofReal_mul_I_re x
  have him : (wave x).im = sin x := by
    unfold wave
    exact Complex.exp_ofReal_mul_I_im x
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  rw [hre,him]
  nlinarith [sin_sq_add_cos_sq x]

theorem geometric (m : ℕ) (x : ℝ) :
    unnormalized m x * (wave (2*π*x)-1) =
      wave (2*π*x) * (wave (2*π*m*x)-1) := by
  have he : unnormalized m x = wave (2*π*x) *
      ∑ j ∈ range m, wave (2*π*x)^j := by
    unfold unnormalized
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [wave_pow,← wave_add]
    congr 1
    ring
  rw [he,mul_assoc,geom_sum_mul,wave_pow]
  congr 3
  ring

theorem norm_square (m : ℕ) (x : ℝ) :
    ‖unnormalized m x‖^2 * (1-cos (2*π*x)) = 1-cos (2*π*m*x) := by
  have h := congrArg (fun z : ℂ => ‖z‖^2) (geometric m x)
  simp only [norm_mul,mul_pow,norm_wave,one_mul,norm_wave_sub_one_sq] at h
  nlinarith only [h]

theorem unnormalized_periodic (m : ℕ) (x : ℝ) (n : ℤ) :
    unnormalized m (x+n) = unnormalized m x := by
  unfold unnormalized
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add,wave_add]
  have h : wave (2*π*(j+1:ℝ)*n) = 1 := by
    unfold wave
    convert Complex.exp_int_mul_two_pi_mul_I (((j:ℤ)+1)*n) using 2
    push_cast
    ring
  rw [h,mul_one]

theorem periodic (m : ℕ) (x : ℝ) (n : ℤ) : transform m (x+n) = transform m x := by
  rw [transform,transform,unnormalized_periodic]

theorem transform_spectrum (m : ℕ) (x : ℝ) :
    transform m x = spectrum m (fun _ => (m:ℝ)⁻¹) x := by
  unfold transform unnormalized spectrum
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_inv,Complex.ofReal_natCast]
  ring

theorem at_zero (m : ℕ) (hm : 0 < m) : transform m 0 = 1 := by
  simp [transform,unnormalized,wave,ne_of_gt hm]

end
end TaylorGalois.Fourier26.Uniform
