import TaylorGalois.RandomSingleFactorSieve
import TaylorGalois.RandomSingleFactorNumerical
import TaylorGalois.RandomCoordinateDiscrepancy
import TaylorGalois.RandomWindowBudgets
import TaylorGalois.RandomXAdicLog

/-!
# Closed one-coordinate factor-degree probability bounds

One common law-dependent onset works for all four reductions and every
degree between floor(n^(1/10))+1 and n/2. The actual one-coordinate
discrepancy is controlled by its proved embedding into the joint one.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped BigOperators Classical Topology

theorem positive_law_single_factor_degree_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ⌊(n : ℝ)^(1/10 : ℝ)⌋₊+1 ≤ k → k ≤ n/2 →
      ∀ i : Fin 4,
        eventMass (vectorMass (fun _ : Fin n => p))
          (jointFactorDegreeEvent (fun _ : Unit => q i) k) ≤
          singleFactorConstant smoothDegreeConstant * (n : ℝ)^(-1/500000 : ℝ) := by
  obtain ⟨S,hS,hX⟩ := exists_logarithmic_X_adic_cutoff (by omega : 0 < L) hp hs
  have hrapid := positive_law_fourPrime_sublinear_discrepancy_rapid q hc hprod hL hp hs h
    (by norm_num : (24/25 : ℝ) < 1) 40
  filter_upwards [eventually_smoothWindow_budgets S hS,
    eventually_smooth_window_lower,
    eventually_const_log_le_rpow (S+1) (by norm_num : (0 : ℝ) < 1/1000),
    hrapid.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop 1] with n hbudget hlower hshift herr hn k hk hkn i
  let ℓ := smoothWindowCutoff n k
  let σ := ⌈S*(1+Real.log n)⌉₊
  let m := n/2+⌈(n : ℝ)^(24/25 : ℝ)⌉₊
  have hkn' : k ≤ n := hkn.trans (Nat.div_le_self n 2)
  obtain ⟨hℓ,hlog,hsmall,hcap⟩ := hbudget k hk hkn'
  change smoothWindowBudget ℓ+σ ≤ k at hsmall
  change smoothWindowBudget ℓ ≤ ⌈(n : ℝ)^(24/25 : ℝ)⌉₊ at hcap
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hσpow : (σ : ℝ) ≤ (n : ℝ)^(1/1000 : ℝ) := by
    have hh : (σ : ℝ) ≤ S*(1+Real.log n)+1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    nlinarith only [hh,hshift,hlogn]
  have hσn : σ ≤ n := by
    have hh : (σ : ℝ) ≤ n := hσpow.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1
        (by norm_num : (1/1000 : ℝ) ≤ 1))
    exact_mod_cast hh
  have hbudgetm : smoothWindowBudget ℓ ≤ m := by dsimp only [m]; omega
  have hregbudget := smooth_regularity_budgets ℓ (by omega : 1 ≤ ℓ)
  have hfinite := single_factor_degree_mass_le (q i) (fun a => (hp a).le) hs
    m ℓ k σ hℓ hlog hσn (hregbudget.1.trans hbudgetm) (hregbudget.2.trans hbudgetm)
    (by unfold smoothWindowBudget at hsmall; omega)
    (by unfold smoothWindowBudget at hcap; dsimp only [m]; omega)
  have hΔ : jointBoundedDiscrepancy q p n m ≤ (n : ℝ)^(-40 : ℝ) := by
    rw [Real.rpow_neg hn0.le, Real.rpow_ofNat, inv_eq_one_div]
    exact (le_div_iff₀ (pow_pos hn0 40)).mpr (by simpa only [mul_comm] using herr)
  have hΔi : jointBoundedDiscrepancy (fun _ : Unit => q i) p n m ≤ (n : ℝ)^(-40 : ℝ) :=
    (coordinate_boundedDiscrepancy_le q p n m i).trans hΔ
  apply hfinite.trans
  exact singleFactorExpression_le
    (show 0 ≤ smoothDegreeConstant by unfold smoothDegreeConstant; positivity)
    hn (smoothWindowCutoff_upper hn hkn') (hlower k hk) hσpow
    (jointBoundedDiscrepancy_nonneg _ p n m) hΔi
    (hX (q i) n (Fact.out : (q i).Prime) hn)

end TaylorGalois.RandomPolynomial
