import TaylorGalois.SekiFrequency
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Catalan generating function and its sections

The square root of `1 - 4X` is the unique formal branch with constant
term one. We express the quotient by `2X` in the fraction field and
identify the truncations of the power series with the polynomials `P`
used in the Galois-group statements.
-/

open PowerSeries Finset Filter Topology

namespace TaylorGalois.Catalan

noncomputable section

variable (F : Type*) [Field F]

/-- The ordinary generating function with coefficients in F. -/
def series : PowerSeries F :=
  PowerSeries.map (Nat.castRingHom F) catalanSeries

theorem coeff_series (j : ℕ) : coeff j (series F) = (c j : F) := by
  rw [series, coeff_map, catalanSeries_coeff, catalan_eq_centralBinom_div]
  rfl

theorem series_equation : series F ^ 2 * X + 1 = series F := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom F)) catalanSeries_sq_mul_X_add_one
  rwa [map_add, map_mul, map_pow, PowerSeries.map_X, map_one] at h

theorem trunc_series (n : ℕ) : trunc (n+1) (series F) = P F n := by
  rw [trunc_apply, Nat.Ico_zero_eq_range, P]
  apply sum_congr rfl
  intro j _
  rw [coeff_series, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_natCast]

/-- The formal square root normalized at zero. -/
def sqrtBranch : PowerSeries F := 1 - 2 * X * series F

theorem sqrtBranch_constant : constantCoeff (sqrtBranch F) = 1 := by
  simp [sqrtBranch]

theorem sqrtBranch_sq : sqrtBranch F ^ 2 = 1 - 4 * X := by
  unfold sqrtBranch
  linear_combination 4 * X * series_equation F

variable [CharZero F]

theorem sqrtBranch_unique (g : PowerSeries F)
    (hg : g ^ 2 = 1 - 4 * X) (hc : constantCoeff g = 1) : g = sqrtBranch F := by
  rw [← sqrtBranch_sq F] at hg
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with h | h
  · exact h
  · rw [h, map_neg, sqrtBranch_constant] at hc
    exact False.elim (by norm_num at hc)

/-- The closed form with division interpreted in the fraction field. -/
theorem series_closed_form :
    let ι := algebraMap (PowerSeries F) (FractionRing (PowerSeries F))
    ι (series F) = (1 - ι (sqrtBranch F)) / (2 * ι X) := by
  intro ι
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hX : ι X ≠ 0 := (map_ne_zero_iff ι hinj).mpr X_ne_zero
  have h₂ : ι 2 ≠ 0 := (map_ne_zero_iff ι hinj).mpr (by
    intro h
    have hh := congrArg constantCoeff h
    norm_num [map_ofNat] at hh)
  rw [map_ofNat] at h₂
  rw [eq_div_iff (mul_ne_zero h₂ hX), sqrtBranch, map_sub, map_mul, map_mul, map_one, map_ofNat]
  ring

/-- Equivalently, the equation after clearing the denominator 2X
characterizes the series, including its choice of branch. -/
theorem series_iff (f : PowerSeries F) :
    (1 - 2 * X * f)^2 = 1 - 4 * X ↔ f = series F := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact sqrtBranch_sq F⟩
  have he := sqrtBranch_unique F _ h (by simp)
  have h₂ : (2 : PowerSeries F) ≠ 0 := by
    intro h
    have hh := congrArg constantCoeff h
    norm_num [map_ofNat] at hh
  exact mul_left_cancel₀ (mul_ne_zero h₂ X_ne_zero) (sub_right_injective he)

/-- Frequencies for the Taylor sections of (1 − √(1 − 4X))/(2X). -/
theorem triple_series_of_eventually_symmetric
    (h : ∀ᶠ n in atTop, Central.image (P F n) = ⊤) :
    let s := fun n ↦ trunc (n+1) (series F)
    Tendsto (Frequency.triple (Means.S s) (Means.A s) (Means.O s)) atTop (𝓝 (1,0,0)) := by
  have he : (fun n ↦ trunc (n+1) (series F)) = P F := funext (trunc_series F)
  simpa only [he] using triple_limit_of_eventually_symmetric_P F h

end
end TaylorGalois.Catalan

