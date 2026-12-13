import TaylorGalois.FourierUniformBounds

/-! # Uniform Fourier bounds at arbitrary grid indices -/

namespace TaylorGalois.Fourier26.Uniform
open Finset Real
noncomputable section

set_option maxHeartbeats 1000000

theorem index_mul_mod (a t : ℕ) :
    index (2*a*(t%210)) = index (2*a*t) := by
  have he : 2*a*t = 2*a*(t%210) + 420*(a*(t/210)) := by
    have h := Nat.mod_add_div t 210
    calc
      _ = 2*a*(t%210+210*(t/210)) := by rw [h]
      _ = _ := by ring
  have hm : (2*a*t)%420 = (2*a*(t%210))%420 := by
    rw [he]
    simp [Nat.add_mod]
  simp only [index,hm]

theorem radius_mod (m t : ℕ) : radius m (t%210) = radius m t := by
  simp only [radius,Nat.mod_mod]

theorem unnormalized_mod (m t : ℕ) :
    unnormalized m ((t:ℝ)/210) = unnormalized m ((t%210:ℕ)/210) := by
  have he : (t:ℝ)/210 = (t%210:ℕ)/210 + ((t/210:ℕ):ℝ) := by
    have h : (t:ℝ) = (t%210:ℕ)+210*(t/210:ℕ) := by
      exact_mod_cast (Nat.mod_add_div t 210).symm
    rw [h]
    ring
  rw [he]
  exact unnormalized_periodic m _ (t/210:ℕ)

theorem pointwise {m : ℕ} (_hm : 0 < m) (t : ℕ) :
    ‖transform m ((t:ℝ)/210)‖ ≤ (radius m t:ℝ)/(precision*m) := by
  have hb := unnormalized_bound (m:=m) (Nat.mod_lt t (by decide : 0 < 210))
  rw [radius_mod, ← unnormalized_mod] at hb
  unfold transform
  rw [norm_div,Complex.norm_natCast,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

def block (m q r : ℕ) (l : ℤ) : ℝ :=
  ∑ k ∈ range q, ‖transform m ((k:ℝ)/q+l/r)‖

theorem block_nonneg (m q r : ℕ) (l : ℤ) : 0 ≤ block m q r l :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem block_bound {m q r : ℕ} (hm : 0 < m) (hqr : q*r = 210) (l : ℕ) :
    block m q r l ≤ (majorant m q l:ℝ)/(precision*m) := by
  have hq : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hqr' : (q:ℝ)*r = 210 := by exact_mod_cast hqr
  have hr' : 210/q = r := by rw [← hqr,Nat.mul_div_cancel_left _ hq]
  unfold block majorant
  rw [cast_total,sum_div,hr']
  apply sum_le_sum
  intro k _
  rw [show (k:ℝ)/q+((l:ℤ):ℝ)/r = ((↑(r*k+q*l):ℝ)/210) by
    push_cast
    rw [← hqr']
    field_simp]
  exact pointwise hm _

theorem block_period {m q r : ℕ} (hr : 0 < r) (l : ℤ) :
    ∃ s : ℕ, s < r ∧ block m q r l = block m q r s := by
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  let s := (l % (r:ℤ)).toNat
  have hs : (s:ℤ) = l % (r:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
  have hs' : (s:ℤ) < r := by rw [hs]; exact Int.emod_lt_of_pos _ hr'
  refine ⟨s, by exact_mod_cast hs', ?_⟩
  have hcast : (l:ℝ) = (↑(s:ℤ):ℝ)+(r:ℝ)*((l/(r:ℤ):ℤ):ℝ) := by
    rw [hs]
    exact_mod_cast (Int.emod_add_mul_ediv l (r:ℤ)).symm
  have hldiv : (l:ℝ)/r = (↑(s:ℤ):ℝ)/r+((l/(r:ℤ):ℤ):ℝ) := by
    conv_lhs => rw [hcast]
    rw [add_div,mul_div_cancel_left₀ _ (by positivity : (r:ℝ) ≠ 0)]
  unfold block
  apply sum_congr rfl
  intro k _
  rw [hldiv,← add_assoc,periodic]

end
end TaylorGalois.Fourier26.Uniform
