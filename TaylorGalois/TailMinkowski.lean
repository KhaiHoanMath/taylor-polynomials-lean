import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# The discriminant obstruction at 2

The estimate for a field of degree r > 1 is stronger than the
Hermite–Minkowski bound |Disc| > 2. Squaring the estimate lets us
compare 2e and 3(r-1) directly and avoids fractional exponents.
-/

namespace TaylorGalois.Tail
open Module NumberField NumberField.InfinitePlace
open scoped Real

noncomputable section

private def minkowski (r : ℕ) : ℝ :=
  (r:ℝ)^(r*2) / ((4/π)^r * (r.factorial:ℝ)^2)

private theorem mk_nonneg (r : ℕ) : 0 ≤ minkowski r := by
  unfold minkowski
  positivity

private theorem mk_three : 8 < minkowski 3 := by
  calc
    _ < (3:ℝ)^6 / ((4/(3:ℝ))^3 * (6:ℝ)^2) := by norm_num
    _ ≤ minkowski 3 := by
      unfold minkowski
      rw [show Nat.factorial 3 = 6 by rfl, Nat.cast_ofNat, Nat.cast_ofNat, show 3*2 = 6 by rfl]
      gcongr
      exact Real.pi_gt_three.le

private theorem mk_step {r : ℕ} (hr : 0 < r) : 3 * minkowski r ≤ minkowski (r+1) := by
  have h₁ : (2:ℝ) ≤ (1 + 1/(r:ℝ))^r := by
    refine le_trans ?_ (one_add_mul_le_pow ?_ r)
    · field_simp
      linarith
    · exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)
  have h₂ : (4:ℝ) ≤ (1 + 1/(r:ℝ))^(2*r) := by
    rw [mul_comm 2 r, pow_mul]
    nlinarith
  have he : minkowski (r+1) = minkowski r * (1 + 1/(r:ℝ))^(2*r) / (4/π) := by
    simp_rw [minkowski, add_mul, one_mul, pow_succ, Nat.factorial_succ]
    field_simp
    simp [field, div_pow]
    ring
  rw [he]
  calc
    _ ≤ π * minkowski r := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mk_nonneg r)
    _ = minkowski r * 4 / (4/π) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (mk_nonneg r))
      (by positivity)

private theorem mk_sq_lower (r : ℕ) (hr : 3 ≤ r) :
    (2:ℝ)^(3*(r-1)) < minkowski r ^ 2 := by
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num
    nlinarith [mk_three]
  | succ r hr ih =>
    rw [show 3 * (r+1-1) = 3 + 3*(r-1) by omega, pow_add]
    calc
      _ < (2:ℝ)^3 * minkowski r ^ 2 := mul_lt_mul_of_pos_left ih (by norm_num)
      _ ≤ (3 * minkowski r)^2 := by nlinarith [sq_nonneg (minkowski r)]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) (mk_nonneg r))
        (mk_step (by omega)) 2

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

/-- A lower bound valid in every nontrivial number field. In degree two,
the integer discriminant is at least three in absolute value. -/
theorem discr_square_lower (hr : 1 < finrank ℚ K) :
    2^(3*(finrank ℚ K-1)) < (discr K).natAbs ^ 2 := by
  rcases eq_or_lt_of_le (show 2 ≤ finrank ℚ K from hr) with he | hl
  · have h := NumberField.abs_discr_gt_two hr
    rw [← Int.natCast_natAbs] at h
    have h' : 2 < (discr K).natAbs := by exact_mod_cast h
    rw [← he]
    exact lt_of_lt_of_le (by decide : 2^(3*(2-1:ℕ)) < 3^2) (Nat.pow_le_pow_left h' 2)
  · have h := (mk_sq_lower (finrank ℚ K) hl).trans_le
      (pow_le_pow_left₀ (mk_nonneg _) (mk_le_discr K) 2)
    exact_mod_cast h

variable {e s : ℕ}

/-- The strict exponent inequality of the lemma on ramification at 2. -/
theorem two_exponent_lower (hd : (discr K).natAbs ∣ 2^e) (hr : 1 < finrank ℚ K) :
    3*(finrank ℚ K-1) < 2*e := by
  have h := (discr_square_lower K hr).trans_le
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by positivity) hd) 2)
  rw [← pow_mul, mul_comm e] at h
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h

theorem three_halves_bound (hd : (discr K).natAbs ∣ 2^e)
    (he : 2*e ≤ 3*(finrank ℚ K-1)) : finrank ℚ K = 1 := by
  have hp : 0 < finrank ℚ K := Module.finrank_pos
  by_contra hh
  exact he.not_gt (two_exponent_lower K hd (by omega))

theorem two_power_bound (hd : (discr K).natAbs ∣ 2^e)
    (he : e < finrank ℚ K) : finrank ℚ K = 1 :=
  three_halves_bound K hd (by omega)

theorem two_power_le (hd : (discr K).natAbs ∣ 2^e)
    (he : e ≤ finrank ℚ K) : finrank ℚ K ≤ 2 := by
  by_contra! hh
  have := two_exponent_lower K hd (by omega)
  omega

/-- A discriminant appearing with multiplicity s in a tower. -/
theorem two_power_tower_bound (hd : (discr K).natAbs ^ s ∣ 2^e) (hs : 0 < s)
    (he : e < s * finrank ℚ K) : finrank ℚ K = 1 := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_pow_self _ hs.ne').trans hd)
  rw [hi, ← pow_mul, mul_comm i] at hd
  have h : s*i ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (by positivity) hd)
  exact two_power_bound K (show (discr K).natAbs ∣ 2^i by rw [hi])
    ((Nat.mul_lt_mul_left hs).mp (h.trans_lt he))

end
end TaylorGalois.Tail
