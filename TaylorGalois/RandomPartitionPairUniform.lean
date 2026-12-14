import TaylorGalois.RandomPartitionGcdPolynomial
import TaylorGalois.RandomRapidDiscrepancy

/-!
# Uniform pair-part and large-gcd bounds for the four-prime law

The actual discrepancy decays rapidly enough to absorb the error into
the reciprocal main term. This discharges condition (a) and the
large-gcd step in the partition argument, for every positive coefficient
law satisfying the proved four-prime Fourier criterion.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 300000
namespace TaylorGalois.RandomPolynomial
open Finset Filter
open scoped BigOperators Classical Topology

variable {L : ℕ} (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]

theorem positive_law_pair_parts_bound
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin 4) (k l : ℕ),
      2 ≤ k → k ≤ n/4 → 2 ≤ l → l ≤ n/4 →
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ({k,l} : Multiset ℕ) ≤
          factorPartition (monicPolynomial (R := ZMod (q i)) a)) ≤ 2 / ((k : ℝ)*l) := by
  have hlim := positive_law_fourPrime_half_discrepancy_rapid q hc hprod hL hp hs h 2
  filter_upwards [hlim.eventually_le_const (by norm_num : (0 : ℝ)<1)] with n hn i k l hk hkN hl hlN
  have hbase := polynomial_pair_parts_mass_le q (fun a => (hp a).le) n (n/2) i hk hl
    (by omega : k+l ≤ n/2)
  have hΔ := jointBoundedDiscrepancy_nonneg q p n (n/2)
  have hprodpos : (0 : ℝ) < (k : ℝ)*l := by positivity
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hl' : (l : ℝ) ≤ n := by exact_mod_cast (show l ≤ n by omega)
  have hprodle : (k : ℝ)*l ≤ (n : ℝ)^2 := by
    simpa only [pow_two] using mul_le_mul hk' hl' (Nat.cast_nonneg l) (Nat.cast_nonneg n)
  have hsmall : jointBoundedDiscrepancy q p n (n/2) ≤ 1 / ((k : ℝ)*l) := by
    apply (le_div_iff₀ hprodpos).mpr
    exact (mul_le_mul_of_nonneg_left hprodle hΔ).trans (by simpa only [mul_comm] using hn)
  calc
    _ ≤ 1 / ((k : ℝ)*l) + jointBoundedDiscrepancy q p n (n/2) := hbase
    _ ≤ 1 / ((k : ℝ)*l) + 1 / ((k : ℝ)*l) := add_le_add le_rfl hsmall
    _ = _ := by ring

/-- The complete large-gcd estimate for the actual factor partition,
uniform in the cutoff and the gcd threshold after one starting degree. -/
theorem positive_law_partition_large_gcd_bound
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin 4) (N R : ℕ), N ≤ n/4 → 0 < R →
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ k l : ℕ, 1 ≤ k ∧ k ≤ N ∧ 1 ≤ l ∧ l ≤ N ∧
          R < k.gcd l ∧ ({k,l} : Multiset ℕ) ≤
            factorPartition (monicPolynomial (R := ZMod (q i)) a)) ≤
        2 * (1 + Real.log N)^2 / R := by
  filter_upwards [positive_law_pair_parts_bound q hc hprod hL hp hs h]
    with n hn i N R hN hR
  have hresult := partition_large_gcd_mass_le_log (N := N)
    (vectorMass_nonneg (fun _ a => (hp a).le))
    (fun a : Fin n → Fin L => factorPartition (monicPolynomial (R := ZMod (q i)) a))
    hR (by norm_num : (0 : ℝ) ≤ 2) (le_refl (0 : ℝ))
    (fun k l hk hkN hl hlN => by
      simpa only [add_zero] using hn i k l hk (hkN.trans hN) hl (hlN.trans hN))
  simpa only [mul_zero, add_zero] using hresult

end TaylorGalois.RandomPolynomial
