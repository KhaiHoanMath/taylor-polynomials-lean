import TaylorGalois.TailDyadicTwiceExpansion
import TaylorGalois.TailThreeFourCoefficients

/-!
# Exact cancellation for the change-index-four Swan bracket

For odd positive `u` and odd `m`, the two Swan terms have equal
2-adic order. A fourth-order expansion determines their cancellation
without an estimate or an unproved local-arithmetic hypothesis.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

theorem three_four_swan_bracket {u m : ℕ} (hu : Odd u) (hm : Odd m) :
    let N : ℤ := 4*u-1
    let A := m+4
    let t : ℤ := (u : ℤ)*m+1
    (u : ℤ)^4*(A : ℤ)^A + (m : ℤ)^m*N^A ≠ 0 ∧
      padicValRat 2 (((u : ℤ)^4*(A : ℤ)^A + (m : ℤ)^m*N^A : ℤ) : ℚ) =
        2*padicValRat 2 (t : ℚ)+1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : ℤ := 4*u-1
  let A := m+4
  let t : ℤ := (u : ℤ)*m+1
  let f : ℤ[X] := (X+C N)^A + C (N^A)*(X+C (-1))^m
  have hAo : Odd A := by
    obtain ⟨a, ha⟩ := hm
    exact ⟨a+2, by dsimp [A]; omega⟩
  have hm1 : Even (m-1) := by
    obtain ⟨a, ha⟩ := hm
    exact ⟨a, by omega⟩
  have hA2 : Odd (A-2) := by
    obtain ⟨a, ha⟩ := hm
    exact ⟨a+1, by dsimp [A]; omega⟩
  have hcoeff (j : ℕ) : f.coeff j =
      N^(A-j)*(A.choose j : ℤ)+N^A*(-1)^(m-j)*(m.choose j : ℤ) := by
    simp only [f, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
    ring
  have h0 : f.coeff 0 = 0 := by
    rw [hcoeff]
    simp [hm.neg_pow]
  have h1 : f.coeff 1 = 4*t*N^(A-1) := by
    rw [hcoeff, Nat.choose_one_right, Nat.choose_one_right, hm1.neg_pow]
    simp only [one_pow, mul_one]
    have hp : N^A = N^(A-1)*N := by
      conv_lhs => rw [show A = (A-1)+1 by omega, pow_succ]
    rw [hp]
    have he : (A : ℤ)+N*m = 4*t := by
      dsimp [A, N, t]
      ring
    linear_combination N^(A-1)*he
  have hN4 : (N : ZMod 4) = -1 := by
    simp [N, show (4 : ZMod 4) = 0 by decide]
  have h2mod : (f.coeff 2 : ZMod 4) = 2 := by
    by_cases hm3 : 3 ≤ m
    swap
    · have hmone : m = 1 := by obtain ⟨a,ha⟩ := hm;omega
      rw [hcoeff]
      simp only [A,hmone]
      norm_num [hN4]
      decide
    have hm2 : Odd (m-2) := by
      obtain ⟨a,ha⟩ := hm
      exact ⟨a-1,by omega⟩
    rw [hcoeff]
    push_cast
    rw [hN4, hA2.neg_pow, hAo.neg_pow, hm2.neg_pow]
    simp only [one_pow, neg_one_mul, mul_neg_one, neg_neg]
    have he := congrArg (Int.castRingHom (ZMod 4)) (ThreeFour.choose_add_four_two m)
    norm_num at he
    simp only [show (4 : ZMod 4) = 0 by decide, show (6 : ZMod 4) = 2 by decide,
      zero_mul, add_zero] at he
    change (A.choose 2 : ZMod 4) = (m.choose 2 : ZMod 4)+2 at he
    rw [he]
    calc
      _ = (-2 : ZMod 4) := by ring
      _ = 2 := by decide
  have h2 : ∃ a : ℤ, f.coeff 2 = 4*a+2 := by
    have hd : (4 : ℤ) ∣ f.coeff 2-2 := by
      apply (CharP.intCast_eq_zero_iff (ZMod 4) 4 _).mp
      simp [h2mod]
    obtain ⟨a,ha⟩ := hd
    exact ⟨a, by omega⟩
  have hN2 : (N : ZMod 2) = 1 := by
    simp [N, show (4 : ZMod 2) = 0 by decide]
  have h3 : (2 : ℤ) ∣ f.coeff 3 := by
    apply (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).mp
    rw [hcoeff]
    push_cast
    rw [hN2]
    simp only [show -(1 : ZMod 2) = 1 by decide, one_pow, one_mul]
    have he := congrArg (Int.castRingHom (ZMod 2)) (ThreeFour.choose_add_four_three m)
    norm_num at he
    simp only [show (4 : ZMod 2) = 0 by decide, show (6 : ZMod 2) = 0 by decide,
      zero_mul, add_zero] at he
    change (A.choose 3 : ZMod 2) = (m.choose 3 : ZMod 2) at he
    rw [he]
    exact CharTwo.add_self_eq_zero _
  have ht0 : t ≠ 0 := by dsimp [t]; positivity
  have hte : (2 : ℤ) ∣ t := by
    have hu' : Odd (u : ℤ) := by exact_mod_cast hu
    have hm' : Odd (m : ℤ) := by exact_mod_cast hm
    have ho : Odd ((u : ℤ)*m) := hu'.mul hm'
    obtain ⟨a,ha⟩ := ho
    exact ⟨a+1, by dsimp [t]; rw [ha]; ring⟩
  have hv := valuation_second_order_twice ht0 hte h0 h1 h2 h3
  have hev : f.eval t = (u : ℤ)^m*((u : ℤ)^4*(A : ℤ)^A+(m : ℤ)^m*N^A) := by
    have he1 : t+N = (u : ℤ)*A := by dsimp [t,N,A]; ring
    have he2 : t+(-1) = (u : ℤ)*m := by dsimp [t]; ring
    simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C, he1, he2, mul_pow]
    have hp : (u : ℤ)^A = (u : ℤ)^m*(u : ℤ)^4 := by dsimp [A]; rw [pow_add]
    rw [hp]
    ring
  rw [hev] at hv
  have hB0 := right_ne_zero_of_mul hv.1
  have hu0 : (u : ℤ) ≠ 0 := by exact_mod_cast hu.pos.ne'
  have hu2 : ¬ (2 : ℤ) ∣ (u : ℤ) := by
    have h : ¬ 2 ∣ u := by
      simpa only [← even_iff_two_dvd] using Nat.not_even_iff_odd.mpr hu
    exact_mod_cast h
  have huv : padicValRat 2 (u : ℚ) = 0 := by
    rw [show (u : ℚ) = ((u : ℤ) : ℚ) by simp, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hu2]
    rfl
  refine ⟨hB0, ?_⟩
  have hv' := hv.2
  rw [Int.cast_mul, Int.cast_pow,
    padicValRat.mul (pow_ne_zero _ (by exact_mod_cast hu0)) (by exact_mod_cast hB0),
    padicValRat.pow] at hv'
  simpa only [Int.cast_natCast, huv, mul_zero, zero_add] using hv'

end TaylorGalois.Tail
