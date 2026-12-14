import TaylorGalois.RandomNaturalSmoothMean
import TaylorGalois.RandomAnatomyDefinitions
import TaylorGalois.RandomPartitionAdditive
import TaylorGalois.RandomDyadicWindows

/-!
# Many small factor degrees with a large prime divisor

This proves the actual-polynomial form of BSK Lemma 12.5. The selected
degrees are at most sqrt(n)/3 and have a prime divisor exceeding n^(1/8).
Their count includes multiplicity. The lower-tail exponent is 1/64.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace TaylorGalois.RandomPolynomial
open Finset Filter Polynomial
open scoped BigOperators Classical Topology

theorem eventually_largePrime_selected_mean :
    ∀ᶠ n : ℕ in atTop, Real.log n/4 ≤
      selectedDegreeMean (smallPartCutoff n) (hasLargePrimeDivisor ((n : ℝ)^(1/8 : ℝ))) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  let ε := (2-naturalSmoothConstant)/8
  have hε : 0 < ε := by dsimp only [ε]; linarith [naturalSmoothConstant_lt_two]
  filter_upwards [hpow.eventually eventually_largePrime_degreeMean_strict_lower,
    hlog.eventually_ge_atTop (Real.log 3/ε), eventually_ge_atTop 1]
      with n hmean hmargin hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < (n : ℝ)^(1/2 : ℝ)/3 := by positivity
  have hfloor : (n : ℝ)^(1/2 : ℝ)/3 ≤ (smallPartCutoff n : ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hlogfloor := Real.log_le_log hsqrt hfloor
  rw [Real.log_div (by positivity) (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_rpow hn0] at hlogfloor
  have hb := hmean (smallPartCutoff n)
  dsimp only [Function.comp_apply] at hb hmargin
  rw [Real.log_rpow hn0] at hb
  have hm := (div_le_iff₀ hε).mp hmargin
  dsimp only [ε] at hm
  nlinarith only [hlogfloor,hb,hm]

theorem eventually_smallPartCutoff_le :
    ∀ᶠ n : ℕ in atTop, (smallPartCutoff n : ℝ) ≤ (n : ℝ)/Real.log n := by
  filter_upwards [eventually_const_log_le_rpow 1 (by norm_num : (0 : ℝ) < 1/2),
    eventually_ge_atTop 2] with n hlog hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hl : 0 < Real.log n := Real.log_pos hn1
  have hfloor : (smallPartCutoff n : ℝ) ≤ (n : ℝ)^(1/2 : ℝ)/3 := Nat.floor_le (by positivity)
  have hroot : 0 ≤ (n : ℝ)^(1/2 : ℝ)/3 := by positivity
  have hlogroot : Real.log n ≤ (n : ℝ)^(1/2 : ℝ) := by linarith only [hlog]
  have hmul := mul_le_mul hfloor hlogroot hl.le hroot
  have hsquare : ((n : ℝ)^(1/2 : ℝ))^2 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  apply (le_div_iff₀ hl).mpr
  nlinarith only [hmul,hsquare,hn0.le]

/-- Actual factor partitions satisfy the small-parts / large-prime
anatomy event with polynomial failure probability. There is no supplied
Mertens, concentration, or discrepancy hypothesis. -/
theorem positive_law_fourPrime_largePrime_parts_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4,
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (((factorPartition (monicPolynomial (R := ZMod (q i)) a)).filter
          (fun k => k ≤ smallPartCutoff n ∧
            hasLargePrimeDivisor ((n : ℝ)^(1/8 : ℝ)) k)).card : ℝ) ≤ Real.log n/64) ≤
        (3*Real.exp 5)*(n : ℝ)^(-1/64 : ℝ) := by
  filter_upwards [positive_law_fourPrime_partition_additive_bound q hc hprod hL hp hs h,
    eventually_largePrime_selected_mean, eventually_smallPartCutoff_le,
    eventually_ge_atTop 1] with n hbound hmean hbudget hn i
  let D := hasLargePrimeDivisor ((n : ℝ)^(1/8 : ℝ))
  have hb := hbound (smallPartCutoff n) hbudget i D
  have hcover : eventMass (vectorMass (fun _ : Fin n => p))
      (fun a => (((factorPartition (monicPolynomial (R := ZMod (q i)) a)).filter
        (fun k => k ≤ smallPartCutoff n ∧ D k)).card : ℝ) ≤ Real.log n/64) ≤
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => (((factorPartition (monicPolynomial (R := ZMod (q i)) a)).filter
          (fun k => k ≤ smallPartCutoff n ∧ D k)).card : ℝ) ≤
            selectedDegreeMean (smallPartCutoff n) D/16) := by
    apply eventMass_mono (vectorMass_nonneg (fun _ a => (hp a).le))
    intro a ha
    linarith only [ha,hmean]
  apply (hcover.trans hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ Real.exp (-Real.log n/64) := Real.exp_le_exp.mpr (by linarith only [hmean])
    _ = _ := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)]
      congr 1
      ring

end TaylorGalois.RandomPolynomial
