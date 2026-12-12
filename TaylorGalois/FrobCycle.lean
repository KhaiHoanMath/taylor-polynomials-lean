import TaylorGalois.FrobAction
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Frobenius acts transitively on the roots of an irreducible reduction

Work over a finite field extension of
the prime field. The roots are conjugate, and every automorphism
is a power of Frobenius.
-/

namespace TaylorGalois.Central

open Polynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Algebra (ZMod p) k]
  {α : Type*} [Fintype α] {f : (ZMod p)[X]} {σ : Equiv.Perm α} {r : α → k}

/-- In a finite field, any two roots of the same irreducible polynomial
over the prime field differ by an iterate of Frobenius. -/
theorem frob_conjugate [Finite k] (hi : Irreducible f) {x y : k}
    (hx : aeval x f = 0) (hy : aeval y f = 0) : ∃ m : ℕ, x^(p^m) = y := by
  have he := (minpoly.eq_of_irreducible hi hy).symm.trans (minpoly.eq_of_irreducible hi hx)
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit k).mp he
  obtain ⟨m, hm⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) k).2 g
  refine ⟨m.val, ?_⟩
  change g x = y at hg
  change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k ^ m.val = g at hm
  rw [← hm, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at hg
  exact hg

private theorem frob_root_eval
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i))) (i : α) :
    aeval (r i) f = 0 := by
  rw [← eval_map_algebraMap, hfac, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Frobenius permutes all the labels transitively in the irreducible case. -/
theorem frob_transitive [Finite k] (hsep : f.Separable)
    (hfac : f.map (algebraMap (ZMod p) k) = ∏ i, (X - C (r i)))
    (hf : ∀ i, r (σ i) = r i ^ p) (hi : Irreducible f) :
    ∀ i j, ∃ n : ℕ, (σ ^ n) i = j := by
  intro i j
  obtain ⟨m, hm⟩ := frob_conjugate hi (frob_root_eval hfac i) (frob_root_eval hfac j)
  refine ⟨m, frob_labels_injective hsep hfac ?_⟩
  apply Eq.trans _ hm
  clear hm
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ' σ, Equiv.Perm.mul_apply, hf, ih, pow_succ p, pow_mul]

end TaylorGalois.Central
