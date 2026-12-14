import TaylorGalois.RandomAnatomyEvents
import TaylorGalois.RandomPartitionNondivisibility
import TaylorGalois.RandomPartitionLargePrime
import TaylorGalois.RandomPartitionBlockUniform

/-! # A common power saving for all six modular anatomy failures -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter
open scoped Classical BigOperators Topology

def galoisAnatomyExponent : ℝ := galoisAnatomyAlpha/256

theorem galoisAnatomyExponent_eq : galoisAnatomyExponent = 1/2048000000 := by
  norm_num [galoisAnatomyExponent,galoisAnatomyAlpha]

theorem galoisAnatomyExponent_pos : 0 < galoisAnatomyExponent := by
  rw [galoisAnatomyExponent_eq]
  norm_num

def anatomyFailureConstant : Fin 6 → ℝ :=
  ![3,4,singleFactorConstant smoothDegreeConstant,
    3*Real.exp 5,3*Real.exp 5,4+6*Real.exp 5]

theorem positive_law_anatomy_failure_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin 4) (j : Fin 6),
      eventMass (vectorMass (fun _ : Fin n => p)) (anatomyFailure (q i) j) ≤
        anatomyFailureConstant j * (n : ℝ)^(-galoisAnatomyExponent) := by
  have hα := galoisAnatomyAlpha_pos
  have hα1 : galoisAnatomyAlpha ≤ 1 := by norm_num [galoisAnatomyAlpha]
  have hα2 : 2*galoisAnatomyAlpha ≤ 1 := by norm_num [galoisAnatomyAlpha]
  filter_upwards [positive_law_factor_multiplicity_power_bound q hc hprod hL hp hs h hα hα1,
    positive_law_partition_large_gcd_bound q hc hprod hL hp hs h,
    positive_law_partition_block_subsum_bound q hc hprod hL hp hs h,
    positive_law_fourPrime_large_parts_bound q hc hprod hL hp hs h hα hα1,
    positive_law_fourPrime_largePrime_parts_bound q hc hprod hL hp hs h,
    positive_law_fourPrime_nondivisibility_bound q hc hprod hL hp hs h hα hα2,
    eventually_anatomy_gcd_power_bound_uniform hα, eventually_galois_anatomy_numerics]
    with n hmult hgcd hblock hlarge hprime hnondiv hpower hnum i j
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := hnum.degree_large; omega)
  have weaken {A x y : ℝ} (hA : 0 ≤ A) (hxy : x ≤ y) :
      A*(n : ℝ)^x ≤ A*(n : ℝ)^y :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hxy) hA
  fin_cases j
  · exact (hmult i).trans (weaken (by norm_num) (by norm_num [galoisAnatomyExponent,galoisAnatomyAlpha]))
  · have hh := (hgcd i (n/4) (anatomyGcdCutoff n galoisAnatomyAlpha) le_rfl hpower.1).trans
      (hpower.2 (n/4) (Nat.div_le_self n 4))
    convert hh using 1 <;> congr
    simp [galoisAnatomyExponent, neg_div]
  · exact (hblock i (anatomySmallBlockCutoff n) hnum.small_block_bound).trans
      (weaken (singleFactorConstant_nonneg (by unfold smoothDegreeConstant; positivity))
        (by norm_num [galoisAnatomyExponent,galoisAnatomyAlpha]))
  · exact (hlarge i).trans (weaken (by positivity)
      (by norm_num [galoisAnatomyExponent,galoisAnatomyAlpha]))
  · exact (hprime i).trans (weaken (by positivity)
      (by norm_num [galoisAnatomyExponent,galoisAnatomyAlpha]))
  · convert hnondiv i using 1 <;> congr
    simp [galoisAnatomyExponent, neg_div]

end TaylorGalois.RandomPolynomial
