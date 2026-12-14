import TaylorGalois.RandomPartitionBlockSums

/-!
# The actual small-block subsum probability

For δ=1/500000, all proper block-system subsums with at most n^(δ/4)
blocks have probability at most C*n^(−δ/4). The onset is uniform in
the coordinate and the integer block cutoff.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open scoped BigOperators Classical Topology

theorem factorPartition_sum {q : ℕ} [Fact q.Prime] {f : (ZMod q)[X]} (hf : f.Monic) :
    (factorPartition f).sum = f.natDegree := by
  change ((normalizedFactors f).map Polynomial.natDegree).sum = f.natDegree
  have hm : ∀ P ∈ normalizedFactors f, P.Monic := by
    intro P hP
    exact ((Polynomial.mem_normalizedFactors_iff hf.ne_zero).mp hP).2.1
  rw [← Polynomial.natDegree_multiset_prod_of_monic _ hm,
    prod_normalizedFactors_eq hf.ne_zero, hf.normalize_eq_self]

private theorem power_le_block_degree {n r j : ℕ} (hn : 1 ≤ n)
    (hr : 0 < r) (hrn : r ∣ n) (hj : 1 ≤ j) {a : ℝ}
    (hpow : (r : ℝ) ≤ (n : ℝ)^(1-a)) :
    (n : ℝ)^a ≤ (n/r*j : ℕ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hnr : n ≤ (n/r*j)*r := by
    calc
      n ≤ n*j := by nlinarith
      _ = _ := by rw [Nat.mul_right_comm (n/r) j r, Nat.div_mul_cancel hrn]
  apply (mul_le_mul_iff_left₀ hr0).mp
  calc
    (n : ℝ)^a*(r : ℝ) ≤ (n : ℝ)^a*(n : ℝ)^(1-a) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = n := by rw [← Real.rpow_add hn0]; ring_nf; rw [Real.rpow_one]
    _ ≤ (n/r*j : ℕ)*(r : ℝ) := by exact_mod_cast hnr

theorem positive_law_partition_block_subsum_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin 4) (R : ℕ),
      (R : ℝ) ≤ (n : ℝ)^(1/2000000 : ℝ) →
      eventMass (vectorMass (fun _ : Fin n => p))
        (fun a => ∃ r j : ℕ, 2 ≤ r ∧ r ≤ R ∧ r ∣ n ∧ 1 ≤ j ∧ j < r ∧
          ∃ u : Multiset ℕ,
            u ≤ factorPartition (monicPolynomial (R := ZMod (q i)) a) ∧ u.sum = n/r*j) ≤
        singleFactorConstant smoothDegreeConstant * (n : ℝ)^(-1/2000000 : ℝ) := by
  filter_upwards [positive_law_fourPrime_partition_subsum_bound q hc hprod hL hp hs h,
    eventually_ge_atTop 2] with n hn hn2 i R hR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  let C := singleFactorConstant smoothDegreeConstant
  have hC : 0 ≤ C := singleFactorConstant_nonneg (by unfold smoothDegreeConstant; positivity)
  have hbase := partition_block_subsum_mass_le (n := n) (R := R)
    (vectorMass_nonneg (fun _ a => (hp a).le))
    (fun a : Fin n → Fin L => factorPartition (monicPolynomial (R := ZMod (q i)) a))
    (fun a => by rw [factorPartition_sum (monicPolynomial_monic a), monicPolynomial_natDegree])
    (show 0 ≤ C * (n : ℝ)^(-3/2000000 : ℝ) by positivity) (by
      intro r j hr hrR hrn hj hjr
      have hrpow : (r : ℝ) ≤ (n : ℝ)^(1/2000000 : ℝ) :=
        (show (r : ℝ) ≤ R by exact_mod_cast hrR).trans hR
      have hk : (n : ℝ)^(1-(1/500000 : ℝ)/2) ≤ (n/r*j : ℕ) :=
        power_le_block_degree (by omega) (by omega) hrn hj (hrpow.trans
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)))
      have hk75 : (n : ℝ)^(3/4 : ℝ) ≤ (n/r*j : ℕ) :=
        power_le_block_degree (by omega) (by omega) hrn hj (hrpow.trans
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)))
      have hkn : n/r*j ≤ n/2 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
        have hmul := Nat.mul_le_mul_left (n/r) hjr
        have heq := Nat.div_mul_cancel hrn
        nlinarith
      apply (hn _ hk hkn i).trans
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        _ ≤ ((n : ℝ)^(3/4 : ℝ))^(-1/500000 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hk75 (by norm_num)
        _ = _ := by rw [← Real.rpow_mul hn0.le]; norm_num)
  apply hbase.trans
  have hR2 : (R : ℝ)^2 ≤ (n : ℝ)^(1/1000000 : ℝ) := by
    calc
      _ ≤ ((n : ℝ)^(1/2000000 : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR 2
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  calc
    _ ≤ (n : ℝ)^(1/1000000 : ℝ)*(C*(n : ℝ)^(-3/2000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hR2 (by positivity)
    _ = _ := by
      rw [← mul_assoc, mul_comm _ C, mul_assoc, ← Real.rpow_add hn0]
      norm_num [C]

end TaylorGalois.RandomPolynomial
