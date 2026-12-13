import TaylorGalois.FourierData
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# A certified grid for cosine on the 420th roots of unity

We start with the degree-two estimate for cos (π / 3360), double four
times, and propagate to every entry by the cosine product identity.
Splitting an index into nearly equal halves keeps the error quadratic.
-/

open Real
namespace TaylorGalois.Fourier26
noncomputable section

set_option maxHeartbeats 1200000

private theorem double_step {x a b c d : ℝ}
    (h : a ≤ cos x ∧ cos x ≤ b) (ha : 0 ≤ a)
    (hc : c ≤ 2*a^2-1) (hd : 2*b^2-1 ≤ d) :
    c ≤ cos (2*x) ∧ cos (2*x) ≤ d := by
  rw [cos_two_mul]
  have hx := ha.trans h.1
  exact ⟨hc.trans (by gcongr; exact h.1), le_trans (by gcongr; exact h.2) hd⟩

private theorem first_cos :
    |999888101810 - 1000000000000 * cos (π / 210)| ≤ 20 := by
  let x := π / 3360
  have hx₁ : 0.0009349978135683 ≤ x := by unfold x; linarith [pi_gt_d20]
  have hx₂ : x ≤ 0.0009349978135684 := by unfold x; linarith [pi_lt_d20]
  have hx : 0 ≤ x := by linarith
  have h₂ : (0.0009349978135683:ℝ)^2 ≤ x^2 := by gcongr
  have h₃ : x^2 ≤ (0.0009349978135684:ℝ)^2 := by gcongr
  have h₄ : x^4 ≤ (0.0009349978135684:ℝ)^4 := by gcongr
  have h := cos_bound (x := x) (by rw [abs_of_nonneg hx]; linarith)
  rw [abs_of_nonneg hx, abs_le] at h
  have h₀ : 0.99999956288950 ≤ cos x ∧ cos x ≤ 0.99999956288959 := by
    constructor <;> linarith
  have ha := double_step (c := 0.999998251558382) (d := 0.999998251558743)
    h₀ (by norm_num) (by norm_num) (by norm_num)
  have hb := double_step (c := 0.999993006239642) (d := 0.999993006241087)
    ha (by norm_num) (by norm_num) (by norm_num)
  have hc := double_step (c := 0.999972025056393) (d := 0.999972025062174)
    hb (by norm_num) (by norm_num) (by norm_num)
  rw [show π / 210 = 2 * (2 * (2 * (2 * x))) by unfold x; ring]
  have hd := double_step (c := 0.999888101790766) (d := 0.999888101813891)
    hc (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hd]

def val (i : ℕ) : ℝ := (digit i : ℝ) - 1000000000000

private def angle (i : ℕ) : ℝ := π * i / 210

private theorem bounds {i : ℕ} (hi : i < 420) :
    |val i| ≤ 1000000000000 ∧
    |1000000000000 * (val i + val (i % 2)) -
      2 * val (i/2) * val ((i+1)/2)| ≤ 5 * 1000000000000 := by
  have hd := each digit_cert hi
  simp only [checkDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  rcases hd with ⟨⟨hb, hl⟩, hu⟩
  unfold scale at hb hl hu
  have hb' := Nat.cast_le (α := ℝ) |>.mpr hb
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hb' hl' hu'
  unfold val
  rw [abs_le, abs_le]
  constructor
  · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (digit i)]
  · constructor <;> linarith only [hl', hu']

private theorem near {d : ℕ} (hd : d ≤ 1) :
    |val d - 1000000000000 * cos (angle d)| ≤ 20 := by
  rcases show d = 0 ∨ d = 1 by omega with rfl|rfl
  · norm_num [val, angle, digit_zero]
  · norm_num [val, angle, digit_one]
    exact first_cos


private theorem mult_step {u v x y z d a b e f : ℝ}
    (hu : |u| ≤ 1000000000000) (hy : |y| ≤ 1)
    (h₁ : |u - 1000000000000*x| ≤ e)
    (h₂ : |v - 1000000000000*y| ≤ f)
    (hd : |d - 1000000000000*a| ≤ 20)
    (hr : |1000000000000 * (z+d) - 2*u*v| ≤ 5 * 1000000000000)
    (hb : b+a = 2*x*y) :
    |z - 1000000000000*b| ≤ 25 + 2*e + 2*f := by
  have hm : |u*v - 1000000000000^2*x*y| ≤ 1000000000000*f + 1000000000000*e := by
    calc
      _ = |u*(v-1000000000000*y) + 1000000000000*y*(u-1000000000000*x)| := by
        congr 1
        ring
      _ ≤ _ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul hu h₂ (abs_nonneg _) (by norm_num)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1000000000000)]
          exact mul_le_mul (by linarith only [hy]) h₁ (abs_nonneg _) (by norm_num)
  rw [abs_le] at hr hd hm ⊢
  constructor <;> linarith only [hr, hd, hm, hb]

private theorem grid_error (i : ℕ) (hi : i < 420) (hpos : 0 < i) :
    |val i - 1000000000000 * cos (angle i)| ≤ 60 * (i:ℝ)^2 - 40 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i ≤ 1
    · have he : i = 1 := by omega
      subst i
      exact (near (d := 1) (le_refl _)).trans (by norm_num)
    let a := i/2
    let b := (i+1)/2
    let d := i%2
    have ha : a < i := by unfold a; omega
    have hb : b < i := by unfold b; omega
    have hd : d ≤ 1 := by unfold d; omega
    have ha' := ih a ha (ha.trans hi) (by unfold a; omega)
    have hb' := ih b hb (hb.trans hi) (by unfold b; omega)
    have he : (b : ℝ) = a + (d : ℝ) := by
      exact_mod_cast (show b = a+d by unfold a b d; omega)
    have hf : (i : ℝ) = a + (b : ℝ) := by
      exact_mod_cast (show i = a+b by unfold a b; omega)
    have hprod : cos (angle i) + cos (angle d) = 2*cos (angle a)*cos (angle b) := by
      rw [cos_add_cos]
      unfold angle
      rw [show (π * i / 210 + π * d / 210) / 2 = π*b/210 by rw [hf, he]; ring,
        show (π * i / 210 - π * d / 210) / 2 = π*a/210 by rw [hf, he]; ring]
      ring
    refine (mult_step (bounds (ha.trans hi)).1 (abs_cos_le_one _) ha' hb'
      (near hd) (bounds hi).2 hprod).trans ?_
    rw [hf, he]
    have hd' : (d:ℝ)^2 ≤ 1 := by
      have h : (d:ℝ) ≤ 1 := by exact_mod_cast hd
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    linarith only [hd']

/-- Uniform error in the integer scale, for arbitrary integral grid indices. -/
theorem digit_error (t : ℕ) :
    |val (t%420) - 1000000000000 * cos (π * t / 210)| ≤ 20000000 := by
  let i := t%420
  have hi : i < 420 := Nat.mod_lt _ (by decide)
  have h : π * t / 210 = angle i + ((t / 420 : ℕ) : ℝ) * (2*π) := by
    have hd : (t:ℝ) = i + 420*((t / 420 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div t 420).symm
    conv_lhs => rw [hd]
    unfold angle
    ring
  rw [h, cos_add_nat_mul_two_pi]
  by_cases hp : i ≤ 1
  · exact (near hp).trans (by norm_num)
  refine (grid_error i hi (by omega)).trans ?_
  have hi' : (i:ℝ) < 420 := by exact_mod_cast hi
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

end
end TaylorGalois.Fourier26
