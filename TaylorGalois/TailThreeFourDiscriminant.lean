import TaylorGalois.TailThreeFourBracket
import TaylorGalois.TailPositiveEven

/-!
# Exact polynomial discriminant at two for change index four

For `N+1=4u` with `u` odd, the reciprocal positive section of even
degree has discriminant exponent `2n-3`. The proof includes the
cancellation of the two terms in Swan's formula.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem positive_three_four_discr {N u n : ℕ} (hu : Odd u)
    (hN : N+1 = 4*u) (hn : 4 ≤ n) (he : Even n) :
    (positive N 4 n).reverse.discr ≠ 0 ∧
      padicValRat 2 (positive N 4 n).reverse.discr = 2*(n : ℤ)-3 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := n+1-4
  let t : ℤ := (u : ℤ)*m+1
  have hn4 : 4 ≤ n := by omega
  have hm0 : 0 < m := by dsimp [m]; omega
  have hAm : n+1 = m+4 := by dsimp [m]; omega
  have hm : Odd m := by
    obtain ⟨a,ha⟩ := he
    exact ⟨a-2, by dsimp [m]; omega⟩
  have hAo : Odd (n+1) := by
    obtain ⟨a,ha⟩ := he
    exact ⟨a, by omega⟩
  have hmc : m.Coprime 4 := by
    simpa using hm.coprime_two_right.pow_right 2
  have hNq : (N : ℚ)+1 = 4*(u : ℚ) := by exact_mod_cast hN
  have hNz : (N : ℤ) = 4*(u : ℤ)-1 := by omega
  let B : ℚ := (u : ℚ)^4*(n+1 : ℕ)^(n+1)+(m : ℚ)^m*(N : ℚ)^(n+1)
  have hb := three_four_swan_bracket hu hm
  have hB0 : B ≠ 0 := by
    dsimp [B]
    rw [hAm]
    have hb0 := hb.1
    rw [← hNz] at hb0
    exact_mod_cast hb0
  have hBv : padicValRat 2 B = 2*padicValRat 2 (t : ℚ)+1 := by
    have h := hb.2
    rw [← hNz] at h
    push_cast at h
    simpa only [B,t,hAm,Nat.cast_add,Nat.cast_ofNat,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,Int.cast_one] using h
  let D : ℚ := (n+1 : ℕ)^(n+1)*(-(N+1 : ℚ))^4 -
    (-1 : ℚ)^(n+1)*(4 : ℚ)^4*(m : ℚ)^m*(N : ℚ)^(n+1)
  have hD : D = (4 : ℚ)^4*B := by
    dsimp [D,B]
    rw [hAo.neg_pow, hNq]
    norm_num only [one_pow, neg_one_mul, even_two.neg_pow]
    ring
  have hD0 : D ≠ 0 := by rw [hD]; exact mul_ne_zero (by norm_num) hB0
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have vfour : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2^2 by norm_num, padicValRat.pow, vtwo]
    norm_num
  have hu2 : ¬ 2 ∣ u := by
    simpa only [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hu
  have vu : padicValRat 2 (u : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hu2, Int.ofNat_zero]
  have vconstant : padicValRat 2 (-(N+1 : ℚ)) = 2 := by
    rw [padicValRat.neg,hNq,padicValRat.mul (by norm_num) (by exact_mod_cast hu.pos.ne'),
      vfour,vu,add_zero]
  have hDv : padicValRat 2 D = 8+2*padicValRat 2 (t : ℚ)+1 := by
    rw [hD,padicValRat.mul (by norm_num) hB0,padicValRat.pow,vfour,hBv]
    ring
  have hv := Swan.valuation_difference (p := 2) (A := n+1)
    (s := m) (t := 4) (by omega) (by decide) hmc hAm
    (a := (N : ℚ)) (b := (-(N+1 : ℚ))) (neg_ne_zero.mpr (by positivity))
    (Q := (positive N 4 n).reverse)
    (by rw [reverse_positive_degree N (by decide) hn4]; omega)
    (reverse_positive_identity N hn4) hD0
  have ht0 : t ≠ 0 := by dsimp [t]; positivity
  have hq : (positive N 4 n).reverse.eval 1 = 4*(t : ℚ) := by
    rw [reverse_positive_eval_one N hn4,hNq]
    dsimp [t,m]
    push_cast
    ring
  have hqv : padicValRat 2 ((positive N 4 n).reverse.eval 1) =
      2+padicValRat 2 (t : ℚ) := by
    rw [hq,padicValRat.mul (by norm_num) (by exact_mod_cast ht0),vfour]
  have hv' := hv.2
  change _ = ((m-1 : ℕ) : ℤ)*padicValRat 2 (-(N+1 : ℚ))+padicValRat 2 D at hv'
  rw [hqv,vconstant,hDv] at hv'
  have hmn : ((m-1 : ℕ) : ℤ) = (n : ℤ)-4 := by
    have h : m-1+4=n := by dsimp [m]; omega
    have hz : ((m-1 : ℕ) : ℤ)+4=n := by exact_mod_cast h
    omega
  exact ⟨hv.1, by rw [hmn] at hv'; omega⟩

end TaylorGalois.Tail
