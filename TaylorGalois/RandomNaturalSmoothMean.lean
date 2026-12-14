import TaylorGalois.RandomSelectedPrimeMean
import TaylorGalois.RandomAnatomyDefinitions
import PrimeNumberTheoremAnd.IEANTN.Mertens
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Harmonic mass of degrees with a large prime divisor

The complementary smooth integers are summed by Mathlib's finite Euler
product. The pinned PNTAnd third Mertens theorem then bounds their complete
reciprocal sum by twice the logarithm of the prime cutoff, eventually.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 700000
namespace TaylorGalois.RandomPolynomial
open Finset Filter
open scoped BigOperators Classical Topology

theorem natural_smooth_reciprocal_le (m : ℕ) (y : ℝ) (_hy : 0 ≤ y) :
    (∑ k ∈ (Icc 1 m).filter (fun k => ¬hasLargePrimeDivisor y k), 1/(k : ℝ)) ≤
      (∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1-1/(p : ℝ)))⁻¹ := by
  let f : ℕ →* ℝ := {
    toFun := fun k => (k : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro a b; simp [mul_inv_rev, mul_comm] }
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (inv_lt_one₀ (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  let S := Ioc 0 ⌊y⌋₊
  let T := (Icc 1 m).filter (fun k => ¬hasLargePrimeDivisor y k)
  have hT (k : T) : k.val ∈ Nat.factoredNumbers S := by
    apply Nat.mem_factoredNumbers'.mpr
    intro p hp hpk
    apply mem_Ioc.mpr
    refine ⟨hp.pos, ?_⟩
    have hpy : (p : ℝ) ≤ y := by
      by_contra! hpy
      exact (mem_filter.mp k.property).2 ⟨p,hp,hpy,hpk⟩
    exact Nat.le_floor hpy
  let e : T → Nat.factoredNumbers S := fun k => ⟨k.val,hT k⟩
  have he : Function.Injective e := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : Nat.factoredNumbers S => z.val) h)
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hf S).2
  calc
    _ = ∑ k : T, f k.val := by
      change _ = ∑ k : T, (k.val : ℝ)⁻¹
      simpa only [one_div, T] using
        (sum_coe_sort T (fun k : ℕ => (k : ℝ)⁻¹)).symm
    _ = ∑ k ∈ (univ : Finset T).image e, f k.val := by
      rw [sum_image (fun a _ b _ h => he h)]
    _ ≤ ∏ p ∈ S.filter Nat.Prime, (1-f p)⁻¹ :=
      sum_le_hasSum _ (fun k _ => by change 0 ≤ (k.val : ℝ)⁻¹; positivity) hs
    _ = _ := by
      change (∏ p ∈ S.filter Nat.Prime, (1-(p : ℝ)⁻¹)⁻¹) = _
      rw [prod_inv_distrib]
      simp only [S, one_div]

theorem largePrime_degreeMean_lower (m : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    Real.log (m+1 : ℝ) -
        (∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1-1/(p : ℝ)))⁻¹ ≤
      selectedDegreeMean m (hasLargePrimeDivisor y) := by
  have he : selectedDegreeMean m (hasLargePrimeDivisor y) +
      (∑ k ∈ (Icc 1 m).filter (fun k => ¬hasLargePrimeDivisor y k), 1/(k : ℝ)) =
      (harmonic m : ℝ) := by
    rw [sum_filter]
    unfold selectedDegreeMean
    rw [← sum_add_distrib]
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply sum_congr rfl
    intro k _
    by_cases hk : hasLargePrimeDivisor y k <;> simp [hk, one_div]
  have hs := natural_smooth_reciprocal_le m y hy
  have hh := log_add_one_le_harmonic m
  push_cast at hh
  linarith only [he,hs,hh]

/-- The complete reciprocal mass of y-smooth integers is eventually at
most 2 log y. This imports a proved third Mertens theorem, not its assertion
as a new hypothesis. -/
theorem eventually_inverse_prime_euler_le_two_log :
    ∀ᶠ y : ℝ in atTop,
      (∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1-1/(p : ℝ)))⁻¹ ≤ 2*Real.log y := by
  have hlim : Tendsto Mertens.E₃ atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  filter_upwards [hlim.eventually (lt_mem_nhds (by norm_num : (-1/100 : ℝ) < 0)),
    eventually_ge_atTop (2 : ℝ)] with y hE hy
  have hlog : 0 ≤ Real.log y := Real.log_nonneg (by linarith only [hy])
  have hexp : Real.exp (Real.eulerMascheroniConstant-Mertens.E₃ y) ≤ 2 := by
    calc
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by
        have hγ := Real.eulerMascheroniConstant_lt_two_thirds
        have htwo := Real.log_two_gt_d9
        linarith only [hγ,htwo,hE])
      _ = 2 := Real.exp_log (by norm_num)
  calc
    _ = Real.exp (Real.eulerMascheroniConstant-Mertens.E₃ y)*Real.log y := by
      rw [Mertens.prod_one_minus_div_prime_eq (by linarith only [hy]),
        Real.exp_sub, Real.exp_neg]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp hlog

theorem eventually_largePrime_degreeMean_lower :
    ∀ᶠ y : ℝ in atTop, ∀ m : ℕ,
      Real.log (m+1 : ℝ)-2*Real.log y ≤ selectedDegreeMean m (hasLargePrimeDivisor y) := by
  filter_upwards [eventually_inverse_prime_euler_le_two_log,
    eventually_ge_atTop (0 : ℝ)] with y hy hy0 m
  exact le_trans (by linarith only [hy]) (largePrime_degreeMean_lower m y hy0)

def naturalSmoothConstant : ℝ := (Real.exp Real.eulerMascheroniConstant+2)/2

theorem naturalSmoothConstant_pos : 0 < naturalSmoothConstant := by
  unfold naturalSmoothConstant
  positivity

theorem naturalSmoothConstant_lt_two : naturalSmoothConstant < 2 := by
  have he : Real.exp Real.eulerMascheroniConstant < 2 := by
    apply (Real.exp_lt_exp.mpr (show Real.eulerMascheroniConstant < Real.log 2 from ?_)).trans_eq
      (Real.exp_log (by norm_num))
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    have htwo := Real.log_two_gt_d9
    linarith only [hγ,htwo]
  unfold naturalSmoothConstant
  linarith only [he]

/-- Retaining a coefficient strictly below 2 gives the sharp logarithmic
margin needed for the square-root / eighth-power partition selection. -/
theorem eventually_largePrime_degreeMean_strict_lower :
    ∀ᶠ y : ℝ in atTop, ∀ m : ℕ,
      Real.log (m+1 : ℝ)-naturalSmoothConstant*Real.log y ≤
        selectedDegreeMean m (hasLargePrimeDivisor y) := by
  have hlim : Tendsto Mertens.E₃ atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  have hE : Tendsto (fun y => Real.exp (Real.eulerMascheroniConstant-Mertens.E₃ y))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hlim).rexp
  have hC : Real.exp Real.eulerMascheroniConstant < naturalSmoothConstant := by
    have hh := naturalSmoothConstant_lt_two
    unfold naturalSmoothConstant at *
    linarith only [hh]
  filter_upwards [hE.eventually_le_const hC, eventually_ge_atTop (2 : ℝ)] with y hy hy2 m
  have hp : (∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1-1/(p : ℝ)))⁻¹ ≤
      naturalSmoothConstant*Real.log y := by
    calc
      _ = Real.exp (Real.eulerMascheroniConstant-Mertens.E₃ y)*Real.log y := by
        rw [Mertens.prod_one_minus_div_prime_eq (by linarith only [hy2]),
          Real.exp_sub, Real.exp_neg]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (Real.log_nonneg (by linarith only [hy2]))
  exact le_trans (by linarith only [hp]) (largePrime_degreeMean_lower m y (by linarith only [hy2]))

end TaylorGalois.RandomPolynomial
