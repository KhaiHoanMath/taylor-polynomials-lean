import TaylorGalois.TailSignedPowerTwo
import TaylorGalois.TailSwanValuation

/-!
# A strict discriminant bound for the signed family

If the numerator degree is divisible by four and the two exponents
are coprime, the two terms in Swan's formula have different
2-adic valuations. Removing the root at one leaves a discriminant
exponent strictly below the section degree.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

/-- The discriminant estimate does not presuppose irreducibility. -/
theorem signed_four_discr {k n : ℕ} (hn : k ≤ n) (hk : Odd k)
    (h4 : 4 ∣ n+1) (hc : k.Coprime (n+1)) :
    (signed k n).discr ≠ 0 ∧ padicValRat 2 (signed k n).discr < n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-k
  have hm : 0 < m := by dsimp [m]; omega
  have hk0 : 0 < k := hk.pos
  have hA2 : 2 ∣ n+1 := dvd_trans (by decide : 2 ∣ 4) h4
  have hm2 : ¬ 2 ∣ m := by
    intro h
    obtain ⟨a,ha⟩ := hA2
    obtain ⟨b,hb⟩ := h
    obtain ⟨c,hk'⟩ := hk
    dsimp [m] at hb
    omega
  have vm : padicValRat 2 (m : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hm2, Int.ofNat_zero]
  have vk : padicValRat 2 (k : ℕ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk.not_two_dvd_nat,
      Int.ofNat_zero]
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have vA : (2 : ℤ) ≤ padicValRat 2 (n+1 : ℕ) := by
    rw [padicValRat.of_nat]
    exact_mod_cast (padicValNat_dvd_iff_le (by omega : n+1 ≠ 0)).mp h4
  have hkm : k.Coprime m := by
    dsimp [m]
    exact (Nat.coprime_sub_self_right (by omega)).mpr hc
  have hident : signed k n * (X-1) = threeTerm (n+1) k (-2) 1 := by
    have h := congrArg (Polynomial.map (algebraMap ℤ ℚ)) (signedIntegral_identity hn)
    norm_num [threeTerm, signedIntegral_map hn] at h ⊢
    change ((signedIntegral k n).map (algebraMap ℤ ℚ)) * (X-1) = _ at h
    rw [signedIntegral_map hn] at h
    simpa only [C_ofNat, sub_eq_add_neg] using h
  have hv := Swan.valuation (p := 2) (A := n+1) hk0 hm hkm (by dsimp [m]; omega)
    (a := (-2 : ℚ)) (b := (1 : ℚ)) (by norm_num) (by norm_num)
    (Q := signed k n) (by rw [signed, section_degree one_ne_zero hn]; omega)
    hident (by
      simp only [Swan.weight, vk, vm, padicValRat.neg, vtwo, padicValRat.one,
        mul_zero, mul_one, zero_add, add_zero]
      have : (0 : ℤ) < ((n+1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
      nlinarith)
  have heq : 2 * padicValRat 2 ((signed k n).eval 1) +
      padicValRat 2 (signed k n).discr = n+1 := by
    have hle : ((n+1 : ℕ) : ℤ) ≤ ((n+1 : ℕ) : ℤ) * padicValRat 2 (n+1 : ℕ) := by
      have : (0 : ℤ) < ((n+1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have h := hv.2
    simp only [Swan.weight, vk, vm, padicValRat.neg, vtwo, padicValRat.one,
      mul_zero, mul_one, zero_add, add_zero, min_eq_right hle] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hq : (1 : ℤ) ≤ padicValRat 2 ((signed k n).eval 1) := by
    let z : ℤ := (n+1 : ℕ) - 2*k
    have hz : z ≠ 0 := by
      obtain ⟨a,ha⟩ := h4
      obtain ⟨b,hb⟩ := hk
      have ha' : ((n+1 : ℕ) : ℤ) = 4*(a : ℤ) := by exact_mod_cast ha
      have hb' : (k : ℤ) = 2*(b : ℤ)+1 := by exact_mod_cast hb
      dsimp [z]
      omega
    have hd : (2 : ℤ) ∣ z := by
      dsimp [z]
      exact dvd_sub (by exact_mod_cast hA2) (dvd_mul_right 2 (k : ℤ))
    have hvz : (1 : ℤ) ≤ padicValRat 2 (z : ℚ) := by
      rw [padicValRat.of_int]
      exact_mod_cast ((padicValInt_dvd_iff 1 z).mp (by simpa using hd)).resolve_left hz
    have h_eval : (signed k n).eval 1 = (z : ℚ) := by
      rw [← signedIntegral_map hn]
      have h_eval : ((signedIntegral k n).map (algebraMap ℤ ℚ)).eval 1 =
          (algebraMap ℤ ℚ) ((signedIntegral k n).eval 1) := by
        simpa only [map_one] using
          (eval_map_apply (f := algebraMap ℤ ℚ) (p := signedIntegral k n) (1 : ℤ))
      rw [h_eval, signedIntegral_eval_one]
      rfl
    rwa [h_eval]
  exact ⟨hv.1, by omega⟩

end TaylorGalois.Tail
