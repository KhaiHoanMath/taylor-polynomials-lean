import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Finite search bounds for monic integral factors

If `P` is monic and its nonleading coefficients have absolute value
at most `H`, every complex root of any monic factor has modulus at most
`H + 1` by Cauchy's inequality. Multiplying the linear factors one at
a time bounds all coefficients of a degree-`d` factor by `(H + 2)^d`.
The bound is computed using only natural numbers.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset
open scoped NNReal

def lowerHeight (P : ℤ[X]) : ℕ := (range P.natDegree).sup fun i => (P.coeff i).natAbs

def factorBound (P : ℤ[X]) (d : ℕ) : ℕ := (lowerHeight P + 2) ^ d

private theorem cast_size (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem cauchy_le {P : ℤ[X]} (hP : P.Monic) :
    (P.map (algebraMap ℤ ℂ)).cauchyBound ≤ (lowerHeight P : ℝ≥0) + 1 := by
  rw [cauchyBound, (hP.map _).leadingCoeff, nnnorm_one, div_one, hP.natDegree_map]
  apply add_le_add_left
  apply Finset.sup_le
  intro i hi
  have h : (P.coeff i).natAbs ≤ lowerHeight P :=
    Finset.le_sup (f := fun j => (P.coeff j).natAbs) hi
  rw [coeff_map, eq_intCast]
  exact (show ‖(P.coeff i : ℂ)‖ ≤ ((lowerHeight P : ℝ≥0) : ℝ) by
    rw [cast_size, NNReal.coe_natCast]; exact_mod_cast h)

private theorem factor_root_bound {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hd : Q ∣ P) (z : ℂ) (hz : z ∈ (Q.map (algebraMap ℤ ℂ)).roots) :
    ‖z‖ ≤ (lowerHeight P : ℝ) + 1 := by
  have hzQ := (mem_roots (hQ.map _).ne_zero).mp hz
  have hzP : (P.map (algebraMap ℤ ℂ)).IsRoot z := by
    obtain ⟨R, hR⟩ := Polynomial.map_dvd (algebraMap ℤ ℂ) hd
    rw [hR, IsRoot.def, eval_mul, IsRoot.def.mp hzQ, zero_mul]
  have h := (hzP.norm_lt_cauchyBound (hP.map _).ne_zero).le.trans (cauchy_le hP)
  exact_mod_cast (show ‖z‖ ≤ (((lowerHeight P : ℝ≥0) + 1 : ℝ≥0) : ℝ) from h)

private theorem product_bound {A : ℝ} (hA : 0 ≤ A) (S : Multiset ℂ)
    (hS : ∀ z ∈ S, ‖z‖ ≤ A) (i : ℕ) :
    ‖((S.map fun z => X - C z).prod).coeff i‖ ≤ (1 + A) ^ S.card := by
  induction S using Multiset.induction_on generalizing i with
  | empty => by_cases h : i = 0 <;> simp [coeff_one, h]
  | @cons z S ih =>
    have hz := hS z (Multiset.mem_cons_self _ _)
    have ih' := ih (fun x hx => hS x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', add_mul, one_mul]
    cases i with
    | zero =>
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact (mul_le_mul hz (ih' 0) (norm_nonneg _) hA).trans (le_add_of_nonneg_left (by positivity))
    | succ i =>
      rw [coeff_X_sub_C_mul]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      exact add_le_add (ih' i) (mul_le_mul hz (ih' (i + 1)) (norm_nonneg _) hA)

/-- Every monic divisor lies in the coefficient box used by the search. -/
theorem monic_factor_bound {P Q : ℤ[X]} (hP : P.Monic) (hQ : Q.Monic) (hd : Q ∣ P) (i : ℕ) :
    (Q.coeff i).natAbs ≤ factorBound P Q.natDegree := by
  let q := Q.map (algebraMap ℤ ℂ)
  have hs : q.Splits := IsAlgClosed.splits _
  have h := product_bound (by positivity : 0 ≤ (lowerHeight P : ℝ) + 1)
    q.roots (factor_root_bound hP hQ hd) i
  rw [← hs.eq_prod_roots_of_monic (hQ.map _), ← hs.natDegree_eq_card_roots] at h
  unfold q at h
  rw [coeff_map, eq_intCast, cast_size, hQ.natDegree_map,
    show 1 + ((lowerHeight P : ℝ) + 1) = (lowerHeight P : ℝ) + 2 by ring] at h
  unfold factorBound
  exact_mod_cast h

end TaylorGalois.Prescription.Effective
