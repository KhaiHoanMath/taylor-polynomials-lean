import TaylorGalois.TailSignedEvenBracket
import TaylorGalois.TailSignedDiscriminant
import TaylorGalois.TailPositiveEven

/-!
# The signed discriminant when the numerator degree is twice odd

The exact cancellation in Swan's bracket leaves discriminant
exponent n-1 after removing the factor X-1. The bound is proved
without assuming irreducibility of the section.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem signed_twice_odd_discr {u k n : ℕ} (hu : Odd u) (hk : Odd k)
    (hn : k ≤ n) (hn2 : 2 ≤ n) (he : n+1 = 2*u) (hc : k.Coprime (n+1)) :
    (signed k n).discr ≠ 0 ∧
      padicValRat 2 (signed k n).discr = (n : ℤ)-1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-k
  let v : ℤ := (u : ℤ)-k
  have hk0 : 0 < k := hk.pos
  have hm0 : 0 < m := by dsimp [m]; omega
  have hAmk : m+k = 2*u := by dsimp [m]; omega
  have hm : Odd m := by
    obtain ⟨b,hb⟩ := hk
    refine ⟨u-b-1, ?_⟩
    dsimp [m]
    omega
  have huk : u ≠ k := by
    intro h
    have hd : k ∣ n+1 := by rw [he, h]; exact dvd_mul_left k 2
    have hg := Nat.dvd_gcd (dvd_refl k) hd
    rw [hc.gcd_eq_one] at hg
    have hk1 : k = 1 := Nat.dvd_one.mp hg
    omega
  have hv0 : v ≠ 0 := by
    intro h
    have h' : (u : ℤ) = (k : ℤ) := sub_eq_zero.mp h
    exact huk (by exact_mod_cast h')
  have hkm : k.Coprime m := by
    dsimp [m]
    exact (Nat.coprime_sub_self_right (by omega)).mpr hc
  let B : ℚ := (u : ℚ)^(n+1) - (m : ℚ)^m*(k : ℚ)^k
  have hb := signed_swan_bracket hu hm hk hAmk huk
  have hB0 : B ≠ 0 := by
    dsimp [B]
    rw [he]
    exact_mod_cast hb.1
  have hBv : padicValRat 2 B = 2 * padicValRat 2 (v : ℚ) := by
    have h := hb.2
    push_cast at h
    simpa only [B, v, he, Int.cast_sub, Int.cast_natCast] using h
  have hAe : Even (n+1) := by rw [he]; exact even_two_mul u
  let D : ℚ := (n+1 : ℕ)^(n+1)*(1 : ℚ)^m -
    (-1 : ℚ)^(n+1)*(m : ℚ)^m*(k : ℚ)^k*(-2 : ℚ)^(n+1)
  have hD : D = (2 : ℚ)^(n+1)*B := by
    dsimp [D, B]
    rw [hAe.neg_pow, hAe.neg_pow]
    simp only [one_pow, one_mul, mul_one]
    rw [he]
    push_cast
    rw [mul_pow]
    ring
  have hD0 : D ≠ 0 := by rw [hD]; exact mul_ne_zero (by positivity) hB0
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have hDv : padicValRat 2 D = ((n+1 : ℕ) : ℤ) + 2*padicValRat 2 (v : ℚ) := by
    rw [hD, padicValRat.mul (by positivity) hB0, padicValRat.pow, vtwo, mul_one, hBv]
  have hident : signed k n * (X-1) = threeTerm (n+1) k (-2) 1 := by
    have h := congrArg (Polynomial.map (algebraMap ℤ ℚ)) (signedIntegral_identity hn)
    norm_num [threeTerm, signedIntegral_map hn] at h ⊢
    change ((signedIntegral k n).map (algebraMap ℤ ℚ)) * (X-1) = _ at h
    rw [signedIntegral_map hn] at h
    simpa only [C_ofNat, sub_eq_add_neg] using h
  have hv := Swan.valuation_difference (p := 2) (A := n+1) hk0 hm0 hkm
    (by dsimp [m]; omega) (a := (-2 : ℚ)) (b := (1 : ℚ)) (by norm_num)
    (Q := signed k n) (by rw [signed, section_degree one_ne_zero hn]; omega)
    hident hD0
  have hq : (signed k n).eval 1 = 2*(v : ℚ) := by
    rw [← signedIntegral_map hn]
    have h_eval : ((signedIntegral k n).map (algebraMap ℤ ℚ)).eval 1 =
        (algebraMap ℤ ℚ) ((signedIntegral k n).eval 1) := by
      simpa only [map_one] using
        (eval_map_apply (f := algebraMap ℤ ℚ) (p := signedIntegral k n) (1 : ℤ))
    rw [h_eval, signedIntegral_eval_one, he]
    dsimp [v]
    push_cast
    ring
  have hqv : padicValRat 2 ((signed k n).eval 1) = 1+padicValRat 2 (v : ℚ) := by
    rw [hq, padicValRat.mul (by norm_num) (by exact_mod_cast hv0), vtwo]
  have h := hv.2
  change _ = ((k-1 : ℕ) : ℤ)*padicValRat 2 (1 : ℚ) + padicValRat 2 D at h
  rw [hqv, padicValRat.one, mul_zero, zero_add, hDv] at h
  simp only [Nat.cast_add, Nat.cast_one] at h
  exact ⟨hv.1, by omega⟩

end TaylorGalois.Tail
