import Mathlib.Algebra.BigOperators.Field
import TaylorGalois.FourierGrid
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The Fourier condition in Proposition 2.12

The law has weight j(27-j)/3276 at j = 1,...,26. Pairing opposite
letters about the midpoint reduces its transform, up to a phase, to
a real cosine sum. The verified grid in FourierGrid bounds this sum.
-/

namespace TaylorGalois.Fourier26
open Finset Real
noncomputable section

set_option maxHeartbeats 1000000

theorem cast_total (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℝ) = ∑ j ∈ range n, (f j : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, Nat.cast_add, ih, sum_range_succ]

private theorem mass_half : (∑ j ∈ range 13, (weight j : ℝ)) = 1638 := by
  rw [← cast_total, weights_total]
  norm_num

private theorem pairing {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ j ∈ range 26, f j = ∑ j ∈ range 13, (f j + f (25-j)) := by
  rw [show 26 = 13 + 13 from rfl, sum_range_add, sum_add_distrib,
    ← sum_range_reflect (fun i => f (13+i)) 13]
  apply congrArg (_+·)
  exact sum_congr rfl fun j hj => congrArg f (by have := mem_range.mp hj; omega)

private theorem other_weight {j : ℕ} (hj : j < 13) : weight (25-j) = weight j := by
  unfold weight
  rw [show 25-j+1 = 26-j by omega, show 26-(25-j) = j+1 by omega, Nat.mul_comm]

/-- Probability of letter j+1, indexed from zero. -/
def law (j : ℕ) : ℝ := weight j / 3276

theorem law_spec :
    (∀ j < 26, 0 < law j ∧ law j = (j+1:ℝ) * (26-j:ℝ) / 3276) ∧
      (∑ j ∈ range 26, law j) = 1 := by
  constructor
  · intro j hj
    have hp : 0 < weight j := Nat.mul_pos (by omega) (by omega)
    refine ⟨by unfold law; positivity, ?_⟩
    unfold law weight
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]
    norm_num
  · rw [pairing]
    have h : ∀ j ∈ range 13, law j + law (25-j) = (weight j : ℝ) / 1638 := by
      intro j hj
      unfold law
      rw [other_weight (mem_range.mp hj)]
      ring
    rw [sum_congr rfl h, ← sum_div, mass_half]
    norm_num

def wave (x : ℝ) := Complex.exp (x * Complex.I)

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem wave_pair (x : ℝ) : wave x + wave (-x) = 2 * (cos x : ℂ) := by
  unfold wave
  rw [Complex.ofReal_neg, Complex.ofReal_cos, Complex.two_cos]

theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- Fourier transform of the quadratic law on the letters 1 to 26. -/
def transform (x : ℝ) : ℂ :=
  ∑ j ∈ range 26, (law j : ℂ) * wave (2 * π * (j+1:ℝ) * x)

def centered (x : ℝ) : ℝ :=
  ∑ j ∈ range 13, (weight j:ℝ) * cos (π * (↑(25-2*j : ℕ) : ℝ) * x)

theorem transform_centered (x : ℝ) :
    transform x = wave (27*π*x) * (↑(centered x) : ℂ) / 1638 := by
  unfold transform centered
  rw [pairing, Complex.ofReal_sum, mul_sum, sum_div]
  refine sum_congr rfl ?_
  intro j hj
  have h := mem_range.mp hj
  let y := π * (↑(25-2*j : ℕ) : ℝ) * x
  have h₁ : 2*π*(j+1:ℝ)*x = 27*π*x + -y := by
    unfold y
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h₂ : 2*π*((↑(25-j : ℕ) : ℝ)+1)*x = 27*π*x + y := by
    unfold y
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h₁, h₂, wave_add, wave_add]
  unfold law
  rw [other_weight h, Complex.ofReal_mul]
  change _ = wave _ * (_ * (↑(cos y) : ℂ)) / 1638
  rw [show (↑(cos y) : ℂ) = (wave y + wave (-y))/2 by rw [wave_pair]; ring]
  push_cast
  ring

theorem norm_transform (x : ℝ) : ‖transform x‖ = |centered x| / 1638 := by
  rw [transform_centered, norm_div, norm_mul, norm_wave, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  norm_num

private theorem raw_error (t : ℕ) :
    |(raw t:ℝ) - 1638*1000000000000 - 1000000000000 * centered ((t:ℝ)/210)| ≤
      1638*20000000 := by
  unfold raw centered
  rw [cast_total, ← mass_half, sum_mul, mul_sum, sum_mul,
      ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  have h := digit_error ((25-2*j)*t)
  rw [Nat.cast_mul, show π*((↑(25-2*j : ℕ):ℝ)*t)/210 =
    π*(↑(25-2*j : ℕ):ℝ)*(t/210) by ring] at h
  unfold val at h
  rw [Nat.cast_mul]
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (weight j))
  nth_rw 1 [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (weight j))] at hh
  rw [← abs_mul] at hh
  convert hh using 2
  congr 1
  ring

theorem pointwise (t : ℕ) :
    ‖transform ((t:ℝ) / 210)‖ ≤ (radius t : ℝ) / (1638 * 1000000000000) := by
  have hx := raw_error t
  rw [norm_transform, div_le_div_iff₀ (by norm_num) (by norm_num)]
  have hr : (radius t:ℝ) =
      |(raw t:ℝ) - 1638*1000000000000| + 1638*20000000 := by
    unfold radius scale
    rcases le_total (raw t) (1638*1000000000000) with h|h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_add, Nat.cast_sub h]
      have h' := (Nat.cast_le (α := ℝ)).mpr h
      push_cast at h' ⊢
      rw [abs_of_nonpos (by linarith)]
      ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_add, Nat.cast_sub h]
      have h' := (Nat.cast_le (α := ℝ)).mpr h
      push_cast at h' ⊢
      rw [abs_of_nonneg (by linarith)]
      ring
  rw [hr]
  rw [abs_le] at hx
  set z : ℝ := (raw t:ℝ) - 1638*1000000000000
  rcases le_total 0 (centered ((t:ℝ)/210)) with h|h
  · rw [abs_of_nonneg h]; linarith only [hx.1, le_abs_self z]
  · rw [abs_of_nonpos h]; linarith only [hx.2, neg_le_abs z]


theorem periodic (x : ℝ) (n : ℤ) : transform (x+n) = transform x := by
  unfold transform
  refine sum_congr rfl ?_
  intro j _
  rw [mul_add, wave_add]
  have hh : wave (2*π*(j+1:ℝ)*n) = 1 := by
    unfold wave
    convert Complex.exp_int_mul_two_pi_mul_I (((j:ℤ)+1)*n) using 2
    push_cast
    ring
  rw [hh, mul_one]

def block (q r : ℕ) (l : ℤ) : ℝ :=
  ∑ k ∈ range q, ‖transform ((k:ℝ)/q + l/r)‖

theorem block_nonneg (q r : ℕ) (l : ℤ) : 0 ≤ block q r l :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem block_bound {q r : ℕ} (hqr : q*r = 210) (l : ℕ) :
    block q r l ≤ (majorant q l : ℝ) / (1638 * 1000000000000) := by
  have hq : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hqr' : (q:ℝ)*r = 210 := by exact_mod_cast hqr
  have hr' : 210 / q = r := by rw [← hqr, Nat.mul_div_cancel_left _ hq]
  unfold block majorant
  rw [cast_total, sum_div, hr']
  apply sum_le_sum
  intro k _
  rw [show (k:ℝ)/q + ((l:ℤ):ℝ)/r = ((↑(r*k+q*l):ℝ)/210) by
    push_cast
    rw [← hqr']
    field_simp]
  exact pointwise _

private theorem block_period {q r : ℕ} (hr : 0 < r) (l : ℤ) :
    ∃ m : ℕ, m < r ∧ block q r l = block q r m := by
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  let m := (l % (r:ℤ)).toNat
  have hm : (m:ℤ) = l % (r:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hr'.ne')
  have hm' : (m:ℤ) < r := by rw [hm]; exact Int.emod_lt_of_pos _ hr'
  refine ⟨m, by exact_mod_cast hm', ?_⟩
  have hcast : (l:ℝ) = (↑(m:ℤ):ℝ) + (r:ℝ)*((l/(r:ℤ) : ℤ) : ℝ) := by
    rw [hm]
    exact_mod_cast (Int.emod_add_mul_ediv l (r:ℤ)).symm
  have hldiv : (l:ℝ) / r = (↑(m:ℤ):ℝ)/r + ((l/(r:ℤ) : ℤ) : ℝ) := by
    conv_lhs => rw [hcast]
    rw [add_div, mul_div_cancel_left₀ _ (by positivity : (r:ℝ) ≠ 0)]
  unfold block
  apply sum_congr rfl
  intro k _
  rw [hldiv, ← add_assoc, periodic]

theorem sharp_block {q r : ℕ} (hqr : q*r = 210) (hq : 1 < q) (l : ℤ) :
    if q = 210 then block q r l < 72 / 5 else block q r l ^ 2 < 0.51 * q := by
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqr
  have hq' : q < 211 := by have hle := Nat.le_mul_of_pos_right q hr; omega
  have hmod : 210 % q = 0 := Nat.mod_eq_zero_of_dvd ⟨r, hqr.symm⟩
  have hr' : 210 / q = r := by rw [← hqr, Nat.mul_div_cancel_left _ (by omega)]
  obtain ⟨m,hm,hmb⟩ := block_period (q:=q) hr l
  have hc := each upper_cert hq'
  rw [checkDivisor, if_pos ⟨hq,hmod⟩, hr'] at hc
  have hm' := each hc hm
  have hB := block_bound hqr m
  rw [hmb]
  split
  · rename_i he
    simp only [checkBlock, he, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq, scale] at hm'
    rw [he] at hB ⊢
    apply lt_of_le_of_lt hB
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num), mul_comm _ (5:ℝ)]
    exact_mod_cast hm'
  · rename_i he
    simp only [checkBlock, beq_iff_eq, he, ↓reduceIte, scale] at hm'
    have hm' := of_decide_eq_true hm'
    have h : 100*(majorant q m:ℝ)*majorant q m <
        51*(q:ℝ)*(1638*1000000000000)*(1638*1000000000000) := by exact_mod_cast hm'
    apply lt_of_le_of_lt (pow_le_pow_left₀ (block_nonneg q r m) hB 2)
    rw [div_pow, div_lt_iff₀ (by norm_num)]
    linarith only [h]

/-- The four-prime strict Fourier test, with no restriction on the shift. -/
theorem four_prime_test {q r : ℕ} (hqr : q*r = 210) (hq : 1 < q) (l : ℤ) :
    (∑ k ∈ range q, ‖transform ((k:ℝ)/q + l/r)‖) < Real.sqrt q := by
  change block q r l < _
  have hb := sharp_block hqr hq l
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hp := Real.sqrt_nonneg (q:ℝ)
  split at hb
  · rename_i he
    subst q
    push_cast at hs hp ⊢
    nlinarith
  · have h : (1:ℝ) < q := by exact_mod_cast hq
    nlinarith

end
end TaylorGalois.Fourier26
