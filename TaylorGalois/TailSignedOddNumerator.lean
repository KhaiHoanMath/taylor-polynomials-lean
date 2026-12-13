import TaylorGalois.TailSignedDiscriminant

/-!
# Odd numerator degrees in the signed family

When n+1 is odd, Swan's two terms have valuations zero and strictly
positive respectively. The value of the quotient at one is odd,
so the quotient discriminant is odd as well.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

/-- The signed quotient identity over the rationals. -/
theorem signed_trinomial_identity {k n : ℕ} (hn : k ≤ n) :
    signed k n * (X-1) = threeTerm (n+1) k (-2) 1 := by
  have h := congrArg (Polynomial.map (algebraMap ℤ ℚ)) (signedIntegral_identity hn)
  norm_num [threeTerm, signedIntegral_map hn] at h ⊢
  change ((signedIntegral k n).map (algebraMap ℤ ℚ)) * (X-1) = _ at h
  rw [signedIntegral_map hn] at h
  simpa only [C_ofNat, sub_eq_add_neg] using h

/-- Swan's discriminant has valuation zero when the numerator degree is odd. -/
theorem signed_odd_numerator_discr {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (ho : Odd (n+1)) (hc : k.Coprime (n+1)) :
    (signed k n).discr ≠ 0 ∧ padicValRat 2 (signed k n).discr = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-k
  have hm : 0 < m := by dsimp [m]; omega
  have hkm : k.Coprime m := by
    dsimp [m]
    exact (Nat.coprime_sub_self_right (by omega)).mpr hc
  have vA : padicValRat 2 (n+1 : ℕ) = 0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd ho.not_two_dvd_nat,Int.ofNat_zero]
  have vm : (0 : ℤ) ≤ padicValRat 2 (m : ℕ) := by rw [padicValRat.of_nat]; positivity
  have vk : (0 : ℤ) ≤ padicValRat 2 (k : ℕ) := by rw [padicValRat.of_nat]; positivity
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have hright : 0 < (m : ℤ)*padicValRat 2 (m : ℕ) +
      (k : ℤ)*padicValRat 2 (k : ℕ) + ((n+1 : ℕ) : ℤ) := by
    have h₁ := mul_nonneg (show (0 : ℤ) ≤ m by positivity) vm
    have h₂ := mul_nonneg (show (0 : ℤ) ≤ k by positivity) vk
    have h₃ : (0 : ℤ) < ((n+1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
    omega
  have hv := Swan.valuation (p := 2) (A := n+1) hk hm hkm (by dsimp [m]; omega)
    (a := (-2 : ℚ)) (b := (1 : ℚ)) (by norm_num) (by norm_num)
    (Q := signed k n) (by rw [signed,section_degree one_ne_zero hn]; omega)
    (signed_trinomial_identity hn) (by
      simpa only [Swan.weight,vA,padicValRat.neg,vtwo,padicValRat.one,
        mul_zero,mul_one,zero_add,add_zero] using hright.ne)
  have hval : 2*padicValRat 2 ((signed k n).eval 1) +
      padicValRat 2 (signed k n).discr = 0 := by
    simpa only [Swan.weight,vA,padicValRat.neg,vtwo,padicValRat.one,
      mul_zero,mul_one,zero_add,add_zero,min_eq_left hright.le] using hv.2
  let z : ℤ := (n+1 : ℕ) - 2*k
  have hz : ¬ (2 : ℤ) ∣ z := by
    intro h
    have hA : (2 : ℤ) ∣ ((n+1 : ℕ) : ℤ) := by
      have hd := dvd_add h (dvd_mul_right 2 (k : ℤ))
      simpa only [z,sub_add_cancel] using hd
    exact ho.not_two_dvd_nat (by exact_mod_cast hA)
  have h_eval : (signed k n).eval 1 = (z : ℚ) := by
    rw [← signedIntegral_map hn]
    have h_eval : ((signedIntegral k n).map (algebraMap ℤ ℚ)).eval 1 =
        (algebraMap ℤ ℚ) ((signedIntegral k n).eval 1) := by
      simpa only [map_one] using
        (eval_map_apply (f := algebraMap ℤ ℚ) (p := signedIntegral k n) (1 : ℤ))
    rw [h_eval, signedIntegral_eval_one]
    rfl
  have hqv : padicValRat 2 ((signed k n).eval 1) = 0 := by
    rw [h_eval,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd hz,Int.ofNat_zero]
  exact ⟨hv.1,by simpa only [hqv,mul_zero,zero_add] using hval⟩

end TaylorGalois.Tail
