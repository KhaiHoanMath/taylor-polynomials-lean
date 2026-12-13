import TaylorGalois.TailOddDegree

/-!
# The discriminant estimate for odd positive change indices

The two terms in Swan's formula still have distinct valuations when
the change index is odd. The resulting exponent is at most the
section degree. Equality is retained here for the quadratic-field
obstruction argument.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

/-- The nonstrict bound valid for every coprime section with odd k. -/
theorem positive_odd_index_discr {k n : ℕ} (hk : Odd k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) :
    (positive 1 k n).reverse.discr ≠ 0 ∧
      padicValRat 2 (positive 1 k n).reverse.discr ≤ n := by
  by_cases ho : Odd n
  · obtain ⟨hd,hv⟩ := positive_odd_discr hk.pos hn ho hc
    exact ⟨hd,hv.le⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-k
  have hm : 0 < m := by dsimp [m]; omega
  have hne : Even n := Nat.not_odd_iff_even.mp ho
  have hAo : Odd (n+1) := hne.add_odd (by decide : Odd 1)
  have hm2 : 2 ∣ m := by
    obtain ⟨a,ha⟩ := hAo
    obtain ⟨b,hb⟩ := hk
    exact ⟨a-b, by dsimp [m]; omega⟩
  have vA : padicValRat 2 (n+1 : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hAo.not_two_dvd_nat,
      Int.ofNat_zero]
  have vk : padicValRat 2 (k : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk.not_two_dvd_nat,
      Int.ofNat_zero]
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have hmc : m.Coprime k := by
    dsimp [m]
    rwa [Nat.coprime_sub_self_left (by omega), Nat.coprime_comm]
  have hdistinct : (k : ℤ) ≠ m * padicValRat 2 (m : ℕ) := by
    intro h
    have hm' : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm2
    have hk' : (2 : ℤ) ∣ (k : ℤ) := h ▸ dvd_mul_of_dvd_left hm' _
    exact hk.not_two_dvd_nat (by exact_mod_cast hk')
  have hv := Swan.valuation (p := 2) (A := n+1) hm hk.pos hmc (by dsimp [m]; omega)
    (a := (1 : ℚ)) (b := (-2 : ℚ)) (by norm_num) (by norm_num)
    (Q := (positive 1 k n).reverse)
    (by rw [reverse_positive_degree 1 hk.pos hn]; omega)
    (by simpa only [Nat.cast_one, one_add_one_eq_two] using reverse_positive_identity 1 hn) (by
      simpa only [Swan.weight, vk, vA, padicValRat.neg, vtwo,
        padicValRat.one, mul_zero, mul_one, zero_add, add_zero] using hdistinct)
  have hval : 2 * padicValRat 2 ((positive 1 k n).reverse.eval 1) +
      padicValRat 2 (positive 1 k n).reverse.discr ≤ ((m-1 : ℕ) : ℤ)+k := by
    have h := hv.2
    simp only [Swan.weight, vk, vA, padicValRat.neg, vtwo,
      padicValRat.one, mul_zero, mul_one, zero_add, add_zero] at h
    exact h.le.trans (add_le_add (le_refl _) (min_le_left _ _))
  have hq : (0 : ℤ) ≤ padicValRat 2 ((positive 1 k n).reverse.eval 1) := by
    rw [reverse_positive_eval_one 1 hn]
    norm_num only
    have hr : (0 : ℤ) ≤ padicValRat 2 ((k+2*m : ℕ) : ℚ) := by
      rw [padicValRat.of_nat]
      positivity
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, m] using hr
  have he : ((m-1 : ℕ) : ℤ)+k = n := by
    exact_mod_cast (show m-1+k = n by dsimp [m]; omega)
  exact ⟨hv.1, by omega⟩

end TaylorGalois.Tail
