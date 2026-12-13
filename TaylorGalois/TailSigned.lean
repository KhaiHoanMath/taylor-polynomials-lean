import TaylorGalois.TailPrime
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Signed sections (§6)

We locate all possible roots on the unit circle. The exceptional
factorizations in degree six are complete over the rationals, as one
sees by reducing the four monic integral cubics modulo two.
-/

noncomputable section
namespace TaylorGalois.Tail

open Polynomial

private theorem cubic {i : ℕ} (hi : i ∈ Finset.Icc 1 2)
    {a b : ℤ} (ha : (a : ZMod 2) = 1) (hb : (b : ZMod 2) = 1) :
    Irreducible ((X : ℚ[X])^3 + C (a : ℚ) * X^i + C (b : ℚ)) := by
  let q : ℤ[X] := C a * X^i + C b
  have hq : q.natDegree < 3 := by
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans_lt ?_
      rw [natDegree_X_pow]
      have := Finset.mem_Icc.mp hi
      omega
    · simp
  have hm : ((X : ℤ[X])^3 + q).Monic :=
    monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast hq))
  have hd : ((X : ℤ[X])^3 + q).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact hq), natDegree_X_pow]
  have he : ((X : ℤ[X])^3 + q).map (Int.castRingHom ℚ) =
      (X : ℚ[X])^3 + C (a : ℚ) * X^i + C (b : ℚ) := by
    simp [q, add_assoc]
  rw [← he]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [hm.natDegree_map, hd]
    decide
  intro x
  simp only [q, IsRoot.def, Polynomial.map_add, Polynomial.map_pow, map_X,
    Polynomial.map_mul, map_C, eval_add, eval_pow, eval_mul, eval_X, eval_C,
    Int.coe_castRingHom, ha, hb]
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
  have : i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl <;> fin_cases x <;> decide

/-- All four factors in the two exceptional factorizations are irreducible. -/
theorem signed_cubics :
    Irreducible ((X : ℚ[X])^3 + X + 1) ∧
    Irreducible ((X : ℚ[X])^3 + X^2 - 1) ∧
    Irreducible ((X : ℚ[X])^3 - X - 1) ∧
    Irreducible ((X : ℚ[X])^3 + X^2 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using cubic (i := 1) (a := 1) (b := 1) (by decide) (by decide) (by decide)
  · simpa [sub_eq_add_neg] using
      cubic (i := 2) (a := 1) (b := -1) (by decide) (by decide) (by decide)
  · simpa [sub_eq_add_neg] using
      cubic (i := 1) (a := -1) (b := -1) (by decide) (by decide) (by decide)
  · simpa using cubic (i := 2) (a := 1) (b := 1) (by decide) (by decide) (by decide)

/-- A boundary root of the signed section is necessarily a common root
of unity for the two exponents. -/
theorem signed_boundary {k n : ℕ} (hn : k ≤ n) {z : ℂ} (hu : ‖z‖ = 1)
    (hz : ((signed k n).map (algebraMap ℚ ℂ)).IsRoot z) : z^(k.gcd (n+1)) = 1 := by
  have hr := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℂ)).eval z)
    (trinomial (-1) 1 hn)
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_one, map_X, map_C, eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_C,
    IsRoot.def.mp hz, zero_mul] at hr
  simp only [map_one, map_sub, map_neg] at hr
  have he : z^(n+1) + 1 = 2*z^k := by linear_combination -hr
  have hnorm : ‖z^(n+1) + 1‖ = 2 := by rw [he, norm_mul, norm_pow, hu]; norm_num
  have hpow : ‖z^(n+1)‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hs := Complex.normSq_eq_norm_sq (z^(n+1) + 1)
  have ht := Complex.normSq_eq_norm_sq (z^(n+1))
  rw [hnorm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im] at hs
  rw [hpow, Complex.normSq_apply] at ht
  have ha : (z^(n+1)).re = 1 := by linarith
  have hb : z^(n+1) = 1 := Complex.ext ha
    (Complex.abs_re_eq_norm.mp (by rw [ha,abs_one,hpow]))
  exact pow_gcd_eq_one.mpr ⟨by linear_combination (hb - he) / 2, hb⟩

theorem signed_no_boundary {k n : ℕ} (hn : k ≤ n) (hn₂ : 2 ≤ n)
    (hc : k.Coprime (n+1)) {z : ℂ} (hu : ‖z‖ = 1) :
    ¬ ((signed k n).map (algebraMap ℚ ℂ)).IsRoot z := by
  intro hz
  have he := signed_boundary hn hu hz
  rw [hc.gcd_eq_one, pow_one] at he
  subst z
  have hm (m : ℕ) : ((geom m).map (algebraMap ℚ ℂ)).eval 1 = m := by
    simp [geom, Polynomial.map_sum, eval_finsetSum]
  rw [IsRoot.def, signed, section_split _ _ hn, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_mul, eval_add, eval_mul, eval_mul, hm, hm, map_C, map_C, eval_C, eval_C] at hz
  simp only [map_one, map_sub, map_neg] at hz
  have heq : n+1 = 2*k := by
    have he' : (↑(n+1 : ℕ) : ℂ) = ↑(2*k : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linear_combination hz
    exact_mod_cast he'
  have hk : k = 1 := by
    rw [heq, Nat.Coprime] at hc
    simpa [Nat.gcd_eq_left (dvd_mul_left k 2)] using hc
  omega

end TaylorGalois.Tail
