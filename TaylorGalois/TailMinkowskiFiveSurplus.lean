import TaylorGalois.TailMinkowskiSurplus

/-!
# A strict Minkowski margin above five

The explicit lower bound `(101/20)^r < |Disc K|` for `r ≥ 128`
absorbs a bounded additive error in a five-adic discriminant exponent.
This uses ordinary Minkowski theory and exact rational inequalities.
-/

noncomputable section
namespace TaylorGalois.Tail
open Module NumberField NumberField.InfinitePlace
open scoped Real

private def minkowski (r : ℕ) : ℝ :=
  (r:ℝ)^(r*2) / ((4/π)^r * (r.factorial:ℝ)^2)

private theorem mk_nonneg (r : ℕ) : 0 ≤ minkowski r := by
  unfold minkowski
  positivity

private theorem bernoulli_cubic (x : ℝ) (hx : 0 ≤ x) (r : ℕ) (hr : 2 ≤ r) :
    1 + r*x + r*(r-1)/2*x^2 + r*(r-1)*(r-2)/6*x^3 ≤ (1+x)^r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ r hr ih =>
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    have htail : 0 ≤ (r:ℝ)*(r-1)*(r-2)*x^4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith))
        (by linarith)) (pow_nonneg hx _)
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by linarith)
    rw [pow_succ (1+x) r]
    push_cast
    nlinarith

private theorem margin_step {r : ℕ} (hr : 16 ≤ r) :
    (101/20)*minkowski r ≤ minkowski (r+1) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have h₁ : (13/5:ℝ) ≤ (1+1/(r:ℝ))^r := by
    have h := bernoulli_cubic (1/(r:ℝ)) (by positivity) r (by omega)
    have he : 1 + (r:ℝ)*(1/(r:ℝ)) + r*(r-1)/2*(1/(r:ℝ))^2 +
        r*(r-1)*(r-2)/6*(1/(r:ℝ))^3 = 8/3-1/(r:ℝ)+1/(3*(r:ℝ)^2) := by
      field_simp [ne_of_gt hr0]
      ring
    rw [he] at h
    have hh : (1:ℝ)/(r:ℝ) ≤ 1/15 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 15 ≤ r by omega))
    have hp : 0 ≤ 1/(3*(r:ℝ)^2) := by positivity
    linarith
  have h₂ : (13/5:ℝ)^2 ≤ (1+1/(r:ℝ))^(2*r) := by
    rw [mul_comm 2 r, pow_mul]
    nlinarith
  have he : minkowski (r+1) = minkowski r * (1+1/(r:ℝ))^(2*r) / (4/π) := by
    simp_rw [minkowski, add_mul, one_mul, pow_succ, Nat.factorial_succ]
    field_simp
    simp [field, div_pow]
    ring
  rw [he]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (101/20)*minkowski r*(4/3) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 3)
          Real.pi_gt_three.le) (mul_nonneg (by norm_num) (mk_nonneg r))
    _ ≤ minkowski r*(13/5)^2 := by nlinarith [mk_nonneg r]
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (mk_nonneg r)

private theorem margin_power_lower (r : ℕ) (hr : 128 ≤ r) :
    (101/20:ℝ)^r < minkowski r := by
  induction r, hr using Nat.le_induction with
  | base =>
    calc
      _ < (128:ℝ)^256 / ((4/(3:ℝ))^128 * (Nat.factorial 128:ℝ)^2) := by norm_num
      _ ≤ minkowski 128 := by
        unfold minkowski
        rw [Nat.cast_ofNat, show 128*2 = 256 by rfl]
        gcongr
        exact Real.pi_gt_three.le
  | succ r hr ih =>
    rw [pow_succ]
    exact (mul_lt_mul_of_pos_right ih (by norm_num : (0:ℝ) < 101/20)).trans_le
      (by simpa only [mul_comm] using margin_step (by omega : 16 ≤ r))


variable (K : Type*) [Field K] [NumberField K]

private theorem mk_le_discr : minkowski (finrank ℚ K) ≤ ((discr K).natAbs:ℝ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  refine le_trans ?_ (NumberField.abs_discr_ge' K)
  unfold minkowski
  rw [mul_comm (finrank ℚ K) 2]
  gcongr
  · exact (one_le_div Real.pi_pos).2 Real.pi_le_four
  · rw [← card_add_two_mul_card_eq_rank, mul_comm]
    exact Nat.le_add_left _ _


/-- An explicit root-discriminant margin above five. -/
theorem five_margin_discr_lower (K : Type*) [Field K] [NumberField K]
    (hr : 128 ≤ finrank ℚ K) :
    (101/20 : ℝ)^finrank ℚ K < ((discr K).natAbs : ℝ) :=
  (margin_power_lower (finrank ℚ K) hr).trans_le (mk_le_discr K)

theorem five_pow_surplus_le_margin {r C : ℕ} (h : 200*C ≤ r) :
    (5 : ℝ)^(r+C) ≤ (101/20 : ℝ)^r := by
  let d := r-200*C
  have hr : r=200*C+d := by dsimp [d]; omega
  have hb : (5 : ℝ)^(201*C) ≤ (101/20 : ℝ)^(200*C) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by norm_num : (5 : ℝ)^201 ≤ (101/20 : ℝ)^200) C
  rw [hr, show 200*C+d+C=201*C+d by omega, pow_add, pow_add]
  exact mul_le_mul hb (pow_le_pow_left₀ (by norm_num) (by norm_num : (5 : ℝ) ≤ 101/20) d)
    (by positivity) (by positivity)

theorem five_power_additive_degree_bound (K : Type*) [Field K] [NumberField K]
    {e C : ℕ} (hd : (NumberField.discr K).natAbs ∣ 5^e)
    (he : e ≤ finrank ℚ K+C) : finrank ℚ K ≤ 127+200*C := by
  by_contra! hn
  have hl := five_margin_discr_lower K (by omega)
  have hu := (Nat.le_of_dvd (by positivity : 0 < 5^e) hd).trans
    (Nat.pow_le_pow_right (by decide : 0 < 5) he)
  have hu' : ((NumberField.discr K).natAbs : ℝ) ≤ (5 : ℝ)^(finrank ℚ K+C) := by
    exact_mod_cast hu
  exact (five_pow_surplus_le_margin (by omega : 200*C ≤ finrank ℚ K)).not_gt
    (hl.trans_le hu')

variable {K : Type*} [Field K] [NumberField K]

theorem subfield_degree_bound_of_five_additive_discr
    (E : Type*) [Field E] [NumberField E] [Algebra E K] {C : ℕ}
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 5^e)
    (hv : padicValNat 5 (NumberField.discr K).natAbs ≤ finrank ℚ K+C) :
    finrank ℚ E ≤ 127+200*C := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e,he,hbound⟩ := subfield_prime_power_additive_exponent (K := K) E 5 he hv
  exact five_power_additive_degree_bound E (by rw [he]) hbound

end TaylorGalois.Tail
