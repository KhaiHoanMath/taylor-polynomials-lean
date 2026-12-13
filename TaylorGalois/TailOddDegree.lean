import TaylorGalois.TailPositiveSymmetric

/-!
# Positive rational sections in odd degree

For odd section degree, coprimality forces the change index and the
other trinomial exponent to be odd. Swan's formula then gives the
strict discriminant estimate directly, so every irreducible positive
section in this parity has the full symmetric group.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

/-- The strict bound in every odd section degree. -/
theorem positive_odd_discr {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (ho : Odd n) (hc : k.Coprime (n+1)) :
    (positive 1 k n).reverse.discr ≠ 0 ∧
      padicValRat 2 (positive 1 k n).reverse.discr < n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-k
  have hm : 0 < m := by dsimp [m]; omega
  have hA2 : 2 ∣ n+1 := by
    obtain ⟨a,ha⟩ := ho
    exact ⟨a+1, by omega⟩
  have hk2 : ¬ 2 ∣ k := by
    intro h
    have h' := Nat.dvd_gcd h hA2
    rw [hc.gcd_eq_one] at h'
    norm_num at h'
  have hm2 : ¬ 2 ∣ m := by
    intro h
    apply hk2
    obtain ⟨a,ha⟩ := hA2
    obtain ⟨b,hb⟩ := h
    exact ⟨a-b, by dsimp [m] at hb; omega⟩
  have vk : padicValRat 2 (k : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk2, Int.ofNat_zero]
  have vm : padicValRat 2 (m : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hm2, Int.ofNat_zero]
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have vA : (0 : ℤ) ≤ padicValRat 2 (n+1 : ℕ) := by
    rw [padicValRat.of_nat]
    positivity
  have hleft : 0 < ((n+1 : ℕ) : ℤ) * padicValRat 2 (n+1 : ℕ) + k := by
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) vA) hk'
  have hmc : m.Coprime k := by
    dsimp [m]
    rwa [Nat.coprime_sub_self_left (by omega), Nat.coprime_comm]
  have hv := Swan.valuation (p := 2) (A := n+1) hm hk hmc (by dsimp [m]; omega)
    (a := (1 : ℚ)) (b := (-2 : ℚ)) (by norm_num) (by norm_num)
    (Q := (positive 1 k n).reverse)
    (by rw [reverse_positive_degree 1 hk hn]; omega)
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using reverse_positive_identity 1 hn) (by
      simpa only [Swan.weight, vk, vm, padicValRat.neg, vtwo,
        padicValRat.one, mul_zero, mul_one, zero_add, add_zero] using hleft.ne')
  have hval : 2 * padicValRat 2 ((positive 1 k n).reverse.eval 1) +
      padicValRat 2 (positive 1 k n).reverse.discr = ((m-1 : ℕ) : ℤ) := by
    simpa only [Swan.weight, vk, vm, padicValRat.neg, vtwo,
      padicValRat.one, mul_zero, mul_one, zero_add, add_zero,
      min_eq_right hleft.le] using hv.2
  have hq : (0 : ℤ) ≤ padicValRat 2 ((positive 1 k n).reverse.eval 1) := by
    rw [reverse_positive_eval_one 1 hn]
    norm_num only
    have hr : (0 : ℤ) ≤ padicValRat 2 ((k+2*m : ℕ) : ℚ) := by
      rw [padicValRat.of_nat]
      positivity
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, m] using hr
  have hmn : m-1 < n := by dsimp [m]; omega
  refine ⟨hv.1, ?_⟩
  have hmn' : ((m-1 : ℕ) : ℤ) < n := by exact_mod_cast hmn
  omega

/-- Every coprime positive section of odd degree has the full symmetric group. -/
theorem positive_odd_symmetric {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (ho : Odd n) (hc : k.Coprime (n+1)) : Means.symmetric (positive 1 k n) :=
  positive_symmetric_of_discr hk hn hc (positive_odd_discr hk hn ho hc).2

end TaylorGalois.Tail
