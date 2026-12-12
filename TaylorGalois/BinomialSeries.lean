import TaylorGalois.InertiaMain
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum

/-!
# The rational power in Theorem C

Use the formal binomial series with the substitution X ↦ −X. Over
a characteristic-zero field, clearing the exponent denominator and
normalizing the constant coefficient at 1 determine this series uniquely.
-/

noncomputable section

namespace TaylorGalois.Binomial
open PowerSeries Filter Topology Finset

variable {F : Type*} [Field F] [CharZero F]

/-- The formal power series (1 - X)^(-s). -/
def series (s : F) : PowerSeries F :=
  rescale (-1 : F) (binomialSeries F (-s))

theorem coeff_series (s : F) (j : ℕ) : coeff j (series s) = b s j := by
  rw [series,coeff_rescale,binomialSeries_coeff,Ring.choose_neg',smul_eq_mul,mul_one,
    Units.smul_def,zsmul_eq_mul,Int.cast_negOnePow_natCast,← mul_assoc,← mul_pow]
  simp only [neg_mul_neg,one_mul,one_pow]
  rw [b,eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),mul_comm,← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer,Polynomial.ascPochhammer_smeval_eq_eval]

theorem trunc_series (s : F) (n : ℕ) : trunc (n+1) (series s) = B s n := by
  ext j
  simp only [coeff_trunc,coeff_B,coeff_series,Nat.lt_succ_iff]

theorem constant_series (s : F) : constantCoeff (series s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_series]
  simp [b]

theorem series_add (s t : F) : series (s+t) = series s * series t := by
  rw [series, neg_add, binomialSeries_add, map_mul,series,series]

theorem series_pow (s : F) (k : ℕ) : series s ^ k = series (k*s) := by
  induction k with
  | zero => simp [series,binomialSeries_zero]
  | succ k ih => rw [pow_succ,ih,← series_add,Nat.cast_succ,add_mul,one_mul]

theorem series_neg_nat (k : ℕ) : series (-(k:F)) = (1-X)^k := by
  rw [series,neg_neg,binomialSeries_nat,map_pow,map_add,map_one,rescale_neg_one_X,sub_eq_add_neg]

theorem series_equation (a : ℤ) {q : ℕ} (hq : 0 < q) :
    series ((a:F)/q) ^ q * (1-X)^a.toNat = (1-X)^(-a).toNat := by
  have hq' : (q:F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h : (a.toNat:F) - ((-a).toNat:F) = a := by exact_mod_cast Int.toNat_sub_toNat_neg a
  rw [series_pow,mul_div_cancel₀ _ hq',← series_neg_nat,← series_neg_nat,← series_add]
  congr 1
  linear_combination -h

/-- This equation with the initial condition characterizes (1-X)^(-a/q)
even when the numerator is negative. -/
theorem series_iff (f : PowerSeries F) (a : ℤ) {q : ℕ} (hq : 0 < q) :
    (constantCoeff f = 1 ∧ f^q * (1-X)^a.toNat = (1-X)^(-a).toNat) ↔
      f = series ((a:F)/q) := by
  refine ⟨?_, by rintro rfl; exact ⟨constant_series _,series_equation a hq⟩⟩
  rintro ⟨hc,hf⟩
  let g := series ((a:F)/q)
  have hg : constantCoeff g = 1 := constant_series _
  have hx : (1-X : PowerSeries F) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp at this
  have hp : f^q = g^q :=
    mul_right_cancel₀ (pow_ne_zero _ hx) (hf.trans (series_equation a hq).symm)
  have he := geom_sum₂_mul f g q
  rw [hp,sub_self] at he
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp he).resolve_left fun h => ?_
  have hh := congrArg constantCoeff h
  simp only [map_sum,map_mul,map_pow,hc,hg,one_pow,sum_const,card_range,
    nsmul_eq_mul,mul_one,map_zero] at hh
  exact Nat.cast_ne_zero.mpr hq.ne' hh

/-- Theorem C directly for the Taylor sections of the normalized solution. -/
theorem triple_series (K : Type*) [Field K] [NumberField K] {a : ℤ} {q : ℕ}
    (ha : a.natAbs.Coprime q) (hq : 2 ≤ q) {f : PowerSeries K} (hc : constantCoeff f = 1)
    (hf : f^q * (1-X)^a.toNat = (1-X)^(-a).toNat) :
    let p := fun n => trunc (n+1) f
    Tendsto (Frequency.triple (Means.S p) (Means.A p) (Means.O p)) atTop (𝓝 (1,0,0)) := by
  rw [(series_iff f a (by omega : 0 < q)).mp ⟨hc,hf⟩]
  have he : (fun n => trunc (n+1) (series ((a:K)/q))) = B ((a:K)/q) :=
    funext (trunc_series _)
  simpa only [he] using CountField.triple_limit ha hq (CountField.lowerBound K ha hq)

end TaylorGalois.Binomial
end
