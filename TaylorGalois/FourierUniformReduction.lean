import TaylorGalois.FourierUniformGrid

/-! # Reduction of uniform interval laws modulo 210

At nontrivial 210th roots of unity, adding 210 letters does not change the
unnormalized geometric sum. Dividing by the longer interval only decreases
its absolute value. The zero frequency is treated separately.
-/

namespace TaylorGalois.Fourier26.Uniform
open Finset Real
noncomputable section

set_option maxHeartbeats 1000000

theorem grid_root (t : ℕ) : wave (2*π*((t:ℝ)/210))^210 = 1 := by
  rw [wave_pow]
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I (t:ℤ) using 2
  push_cast
  ring

theorem grid_nontrivial {t : ℕ} (ht : 0 < t) (hu : t < 210) :
    wave (2*π*((t:ℝ)/210))-1 ≠ 0 := by
  intro hz
  have hs := norm_wave_sub_one_sq (2*π*((t:ℝ)/210))
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hs
  have hd := denominator_bound ht hu
  have hp : (0:ℝ) < denominator t := by exact_mod_cast denominator_pos ht hu
  nlinarith

theorem unnormalized_eq_of_mod {L m t : ℕ} (ht : 0 < t) (hu : t < 210)
    (hmod : L%210 = m%210) :
    unnormalized L ((t:ℝ)/210) = unnormalized m ((t:ℝ)/210) := by
  apply mul_right_cancel₀ (grid_nontrivial ht hu)
  rw [geometric,geometric]
  have hp (n : ℕ) : wave (2*π*n*((t:ℝ)/210)) = wave (2*π*((t:ℝ)/210))^n := by
    rw [wave_pow]
    congr 1
    ring
  rw [hp L,hp m,pow_eq_pow_mod L (grid_root t),pow_eq_pow_mod m (grid_root t),hmod]

theorem norm_le_of_mod {L m : ℕ} (hm : 0 < m) (hmL : m ≤ L)
    (hmod : L%210 = m%210) (t : ℕ) :
    ‖transform L ((t:ℝ)/210)‖ ≤ ‖transform m ((t:ℝ)/210)‖ := by
  have hL : 0 < L := lt_of_lt_of_le hm hmL
  have he (s : ℕ) : transform s ((t:ℝ)/210) = transform s ((t%210:ℕ)/210) := by
    exact congrArg (fun z : ℂ => z/(s:ℂ)) (unnormalized_mod s t)
  rw [he L,he m]
  by_cases ht : t%210 = 0
  · simp only [ht,Nat.cast_zero,zero_div,at_zero L hL,at_zero m hm,le_refl]
  · have hu : t%210 < 210 := Nat.mod_lt _ (by decide)
    simp only [transform,norm_div,Complex.norm_natCast]
    rw [unnormalized_eq_of_mod (Nat.pos_of_ne_zero ht) hu hmod]
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (by exact_mod_cast hm) (by exact_mod_cast hmL)

def representative (L : ℕ) : ℕ := 35+(L-35)%210

theorem representative_spec {L : ℕ} (hL : 35 ≤ L) :
    35 ≤ representative L ∧ representative L < 245 ∧ representative L ≤ L ∧
      L%210 = representative L%210 := by
  have he : L = representative L+210*((L-35)/210) := by
    have h := Nat.mod_add_div (L-35) 210
    unfold representative
    omega
  have hu := Nat.mod_lt (L-35) (by decide : 0 < 210)
  refine ⟨by unfold representative; omega, by unfold representative; omega, ?_, ?_⟩
  · omega
  · conv_lhs => rw [he]
    simp [Nat.add_mod]

theorem block_le_representative {L q r : ℕ} (hL : 35 ≤ L) (hqr : q*r = 210)
    (l : ℤ) : block L q r l ≤ block (representative L) q r l := by
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hq : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hs := representative_spec hL
  -- Use a common shift for both interval lengths.
  have hshift (m : ℕ) : block m q r l = block m q r ((l%(r:ℤ)).toNat) := by
    have hr' : (0:ℤ) < r := by exact_mod_cast hr
    have ht : (((l%(r:ℤ)).toNat:ℕ):ℤ) = l%(r:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
    have hh : (l:ℝ)/r = (((l%(r:ℤ)).toNat:ℤ):ℝ)/r+((l/(r:ℤ):ℤ):ℝ) := by
      have hc : (l:ℝ) = (((l%(r:ℤ)).toNat:ℤ):ℝ)+(r:ℝ)*((l/(r:ℤ):ℤ):ℝ) := by
        rw [ht]
        exact_mod_cast (Int.emod_add_mul_ediv l (r:ℤ)).symm
      conv_lhs => rw [hc]
      rw [add_div,mul_div_cancel_left₀ _ (by positivity : (r:ℝ) ≠ 0)]
    unfold block
    apply sum_congr rfl
    intro k _
    rw [hh,← add_assoc,periodic]
  rw [hshift L,hshift (representative L)]
  unfold block
  apply sum_le_sum
  intro k _
  have hqr' : (q:ℝ)*r = 210 := by exact_mod_cast hqr
  have he : (k:ℝ)/q+(((l%(r:ℤ)).toNat:ℤ):ℝ)/r =
      ((r*k+q*(l%(r:ℤ)).toNat:ℕ):ℝ)/210 := by
    push_cast
    rw [← hqr']
    field_simp
  rw [he]
  exact norm_le_of_mod (by omega) hs.2.2.1 hs.2.2.2 _

end
end TaylorGalois.Fourier26.Uniform
