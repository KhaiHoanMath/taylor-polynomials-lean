import TaylorGalois.TailIrreducibleCore
import TaylorGalois.TailSwanValuation

/-!
# The discriminant estimate when four divides the change index

For the positive family with final coefficient two, the reversed
section is monic. When four divides k and k is coprime to n+1,
Swan's formula gives a 2-adic discriminant exponent strictly smaller
than the degree. This is the case of the inertia argument that needs
no further factorization over the 2-adic integers.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem reverse_positive_degree (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (positive N k n).reverse.natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (reverse_natDegree_le _).trans_eq (section_degree (by positivity) hn)
  rw [coeff_reverse, section_degree (by positivity) hn, revAt_le le_rfl, Nat.sub_self,
    positive, sectionPoly, Prescription.trunc, Prescription.coeff_segment]
  simp [coefficients, hk]

theorem reverse_positive_monic (N : ℕ) {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    (positive N k n).reverse.Monic := by
  rw [Monic, leadingCoeff, reverse_positive_degree N hk hn, coeff_reverse,
    section_degree (by positivity) hn, revAt_le le_rfl, Nat.sub_self,
    positive, sectionPoly, Prescription.trunc, Prescription.coeff_segment]
  simp [coefficients, hk]

theorem reverse_positive_identity (N : ℕ) {k n : ℕ} (hn : k ≤ n) :
    (positive N k n).reverse * (X-1) =
      threeTerm (n+1) (n+1-k) (N : ℚ) (-(N+1 : ℚ)) := by
  have hgeom (m : ℕ) : geom m * (X-1) = X^m-1 := geom_sum_mul ..
  rw [reverse_positive N hn, add_mul, mul_assoc, hgeom, mul_assoc, hgeom]
  have hpow : (X : ℚ[X])^(n+1-k)*X^k = X^(n+1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [threeTerm, map_neg, map_add, map_one]
  linear_combination hpow

theorem reverse_positive_eval_one (N : ℕ) {k n : ℕ} (hn : k ≤ n) :
    (positive N k n).reverse.eval 1 = (k : ℚ) + (N+1 : ℚ)*(n+1-k : ℕ) := by
  rw [reverse_positive N hn]
  simp [geom, eval_finsetSum]

/-- The strict discriminant bound for the positive sections of h_k
when four divides k. The excluded noncoprime degrees are reducible. -/
theorem positive_four_discr {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (h4 : 4 ∣ k) (hc : k.Coprime (n+1)) :
    (positive 1 k n).reverse.discr ≠ 0 ∧
      padicValRat 2 (positive 1 k n).reverse.discr < n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-k
  have hm : 0 < m := by dsimp [m]; omega
  have hk2 : 2 ∣ k := dvd_trans (by decide : 2 ∣ 4) h4
  have hA : ¬ 2 ∣ n+1 := by
    intro h
    have h' := Nat.dvd_gcd hk2 h
    rw [hc.gcd_eq_one] at h'
    norm_num at h'
  have hm2 : ¬ 2 ∣ m := by
    intro h
    have he : k+m = n+1 := by dsimp [m]; omega
    exact hA (he ▸ dvd_add hk2 h)
  have vA : padicValRat 2 (n+1 : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hA, Int.ofNat_zero]
  have vm : padicValRat 2 (m : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hm2, Int.ofNat_zero]
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have vk : (2 : ℤ) ≤ padicValRat 2 (k : ℕ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast (padicValNat_dvd_iff_le hk.ne').mp h4
  have hmc : m.Coprime k := by
    dsimp [m]
    rwa [Nat.coprime_sub_self_left (by omega), Nat.coprime_comm]
  have hv := Swan.valuation (p := 2) (A := n+1) hm hk hmc (by dsimp [m]; omega)
    (a := (1 : ℚ)) (b := (-2 : ℚ)) (by norm_num) (by norm_num)
    (Q := (positive 1 k n).reverse)
    (by rw [reverse_positive_degree 1 hk hn]; omega)
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using reverse_positive_identity 1 hn) (by
      simp only [Swan.weight, vA, vm, padicValRat.neg, vtwo,
        padicValRat.one, mul_zero, mul_one, zero_add, add_zero]
      have : (0 : ℤ) < k := by exact_mod_cast hk
      nlinarith)
  have hval : 2 * padicValRat 2 ((positive 1 k n).reverse.eval 1) +
      padicValRat 2 (positive 1 k n).reverse.discr = n := by
    have hmin : (k : ℤ) ≤ k * padicValRat 2 (k : ℕ) := by
      have : (0 : ℤ) < k := by exact_mod_cast hk
      nlinarith
    have h := hv.2
    simp only [Swan.weight, vA, vm, padicValRat.neg, vtwo,
      padicValRat.one, mul_zero, mul_one, zero_add, add_zero, min_eq_left hmin] at h
    have he : ((m-1 : ℕ) : ℤ) + k = n := by
      exact_mod_cast (show (m-1 : ℕ)+k = n by dsimp [m]; omega)
    omega
  have hq : (1 : ℤ) ≤ padicValRat 2 ((positive 1 k n).reverse.eval 1) := by
    rw [reverse_positive_eval_one 1 hn]
    norm_num only
    have hr : (1 : ℤ) ≤ padicValRat 2 ((k+2*m : ℕ) : ℚ) := by
      rw [padicValRat.of_nat]
      exact_mod_cast one_le_padicValNat_of_dvd (by omega : k+2*m ≠ 0)
        (dvd_add hk2 (dvd_mul_right 2 m))
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, m] using hr
  exact ⟨hv.1, by omega⟩

end TaylorGalois.Tail
