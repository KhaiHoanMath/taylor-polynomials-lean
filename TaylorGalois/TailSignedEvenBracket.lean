import TaylorGalois.TailDyadicExpansion

/-!
# Cancellation in the signed Swan bracket

When the numerator degree is twice an odd number, Swan's two terms
have equal 2-adic valuations. Expanding around the midpoint retains
an integral cubic remainder and computes the additional cancellation.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

private theorem choose_two_twice_odd {u : ℕ} (hu : Odd u) :
    Odd ((2*u).choose 2) := by
  have hu0 : 0 < u := hu.pos
  rw [Nat.choose_two_right]
  have he : 2*u*(2*u-1) = (u*(2*u-1))*2 := by ring
  rw [he, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact hu.mul ⟨u-1, by omega⟩

/-- The signed bracket has exactly the square of the midpoint
displacement as its 2-primary factor. -/
theorem signed_swan_bracket {u m k : ℕ} (hu : Odd u) (hm : Odd m) (hk : Odd k)
    (hA : m+k = 2*u) (hne : u ≠ k) :
    let v : ℤ := (u : ℤ)-k
    (u : ℤ)^(2*u) - (m : ℤ)^m*(k : ℤ)^k ≠ 0 ∧
      padicValRat 2 (((u : ℤ)^(2*u) - (m : ℤ)^m*(k : ℤ)^k : ℤ) : ℚ) =
        2 * padicValRat 2 (v : ℚ) := by
  let A := 2*u
  let v : ℤ := (u : ℤ)-k
  let f : ℤ[X] := C ((u : ℤ)^A) + (X+C (u : ℤ))^m * (X+C (-(u : ℤ)))^k
  have hm0 : 0 < m := hm.pos
  have hk0 : 0 < k := hk.pos
  have hAmk : m+k = A := hA
  have hA1 : m+(k-1) = A-1 := by omega
  have hA1' : (m-1)+k = A-1 := by omega
  have hk1 : Even (k-1) := by
    obtain ⟨b,hb⟩ := hk
    exact ⟨b, by omega⟩
  have h0 : f.coeff 0 = 0 := by
    simp only [f, coeff_add, coeff_C_zero, mul_coeff_zero, coeff_X_add_C_pow,
      Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, hk.neg_pow]
    rw [mul_neg, ← pow_add, hAmk]
    ring
  have h1 : f.coeff 1 = 2*v*(-((u : ℤ)^(A-1))) := by
    simp only [f, coeff_add, coeff_C_succ, zero_add, mul_coeff_one, coeff_X_add_C_pow,
      Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one,
      hk.neg_pow, hk1.neg_pow]
    calc
      _ = (k : ℤ)*((u : ℤ)^m*(u : ℤ)^(k-1)) -
          (m : ℤ)*((u : ℤ)^(m-1)*(u : ℤ)^k) := by ring
      _ = ((k : ℤ)-(m : ℤ))*(u : ℤ)^(A-1) := by
        rw [← pow_add, ← pow_add, hA1, hA1']
        ring
      _ = _ := by
        have he : (m : ℤ)+(k : ℤ) = 2*(u : ℤ) := by exact_mod_cast hA
        dsimp [v]
        linear_combination -((u : ℤ)^(A-1))*he
  have hu1 : (u : ZMod 2) = 1 := by
    obtain ⟨b,hb⟩ := hu
    simp [hb, Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
  have hfmod : f.map (Int.castRingHom (ZMod 2)) =
      1 + (X+C (1 : ZMod 2))^A := by
    simp only [f, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
      Polynomial.map_pow, map_X, Int.coe_castRingHom, Int.cast_pow, Int.cast_neg,
      Int.cast_natCast, hu1, one_pow, C_1, show -(1 : ZMod 2) = 1 by decide]
    rw [← pow_add, hAmk]
  have h2 : (f.coeff 2 : ZMod 2) = 1 := by
    have h := congrArg (fun g : (ZMod 2)[X] => g.coeff 2) hfmod
    have hc : (A.choose 2 : ZMod 2) = 1 := by
      obtain ⟨b,hb⟩ := choose_two_twice_odd hu
      simp [A, hb, Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
    simpa only [coeff_map, coeff_add, coeff_one, show (2 : ℕ) ≠ 0 by decide,
      if_false, zero_add, coeff_X_add_C_pow, one_pow, one_mul, hc,
      Int.coe_castRingHom] using h
  have hve : (2 : ℤ) ∣ v := by
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hk
    refine ⟨(a : ℤ)-b, ?_⟩
    simp only [v, ha, hb, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hv0 : v ≠ 0 := by
    intro h
    have he : (u : ℤ) = (k : ℤ) := sub_eq_zero.mp h
    exact hne (by exact_mod_cast he)
  have hval := valuation_second_order hv0 hve h0 h1 h2
  have hev : f.eval v = (u : ℤ)^A-(m : ℤ)^m*(k : ℤ)^k := by
    have he : (m : ℤ)+(k : ℤ) = 2*(u : ℤ) := by exact_mod_cast hA
    have he1 : v+(u : ℤ) = m := by dsimp [v]; omega
    have he2 : v+ -(u : ℤ) = -(k : ℤ) := by dsimp [v]; ring
    simp only [f, eval_add, eval_C, eval_mul, eval_pow, eval_X, he1, he2, hk.neg_pow,
      mul_neg, sub_eq_add_neg]
  rw [hev] at hval
  exact hval

end TaylorGalois.Tail
