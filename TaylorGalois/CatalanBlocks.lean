import TaylorGalois.CatalanReduction
import Mathlib.Algebra.Squarefree.Basic

/-!
# Catalan blocks modulo a large prime

The squarefree factor in the reduction of `Q n` has degree strictly larger
than a half-block. This prevents a square reduction. A block with nonzero
constant coefficient and Frobenius-fixed sum has trace `n` modulo `p`.
-/

namespace TaylorGalois.Catalan

noncomputable section

open Polynomial Finset

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

/-- The monic polynomial with indexed roots `x`, with multiplicities. -/
def block (x : ι → R) : R[X] := ∏ i, (X - C (x i))

/-- The trace of a block, counted with multiplicities. -/
def tr (x : ι → R) : R := ∑ i, x i

theorem block_monic (x : ι → R) : (block x).Monic :=
  monic_prod_X_sub_C x univ

@[simp] theorem block_degree [Nontrivial R] (x : ι → R) :
    (block x).natDegree = Fintype.card ι := by
  simp [block]

@[simp] theorem block_next (x : ι → R) : (block x).nextCoeff = -tr x := by
  exact prod_X_sub_C_nextCoeff x

theorem map_block (f : R →+* S) (x : ι → R) :
    (block x).map f = block (f ∘ x) := by
  simp [block, Polynomial.map_prod]

/-- A permutation of the indexed roots gives the corresponding action on factors. -/
theorem map_block_of_reindex {σ : R →+* R} {x y : ι → R}
    (e : Equiv.Perm ι) (he : ∀ i, σ (x i) = y (e i)) : (block x).map σ = block y := by
  rw [map_block]
  unfold block
  apply Fintype.prod_equiv e
  intro i
  rw [Function.comp_apply, he]

theorem map_tr (f : R →+* S) (x : ι → R) :
    f (tr x) = tr (f ∘ x) := by
  simp [tr]

theorem root_block (x : ι → R) (i : ι) : (block x).IsRoot (x i) := by
  rw [Polynomial.IsRoot, block, eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp)

theorem nonzero_of_constant {x : ι → R} (h : (block x).coeff 0 ≠ 0) (i : ι) : x i ≠ 0 := by
  intro hi
  apply h
  rw [coeff_zero_eq_eval_zero]
  simpa only [Polynomial.IsRoot, hi] using root_block x i

theorem trace_sum [Nontrivial R] {n : ℕ} (hn : 0 < n) {x y : ι → R}
    (h : Q R n = block x * block y) : tr x + tr y = -1 := by
  have h₁ : (Q R n).nextCoeff = 1 := by
    rw [Polynomial.nextCoeff, (Q_monic n).2, if_neg hn.ne', coeff_Q hn, c_one, Nat.cast_one]
  rw [h, (block_monic x).nextCoeff_mul (block_monic y), block_next, block_next] at h₁
  linear_combination -h₁

theorem constant_mul {n : ℕ} {x y : ι → R}
    (h : Q R n = block x * block y) :
    (block x).coeff 0 * (block y).coeff 0 = (c n : R) := by
  have he := coeff_Q (R := R) (le_refl n)
  rw [Nat.sub_self, h, mul_coeff_zero] at he
  exact he

section Local

variable {K : Type*} [Field K] {p n k : ℕ} [CharP K p] [Fact p.Prime]

/-- `Q n` is never the square of a block of size `n/2` in this characteristic. -/
theorem not_square_block (hk : p = 2*k + 1) (hn : n+1 < p) (hu : p ≤ 2*n)
    (hcard : 2 * Fintype.card ι = n) (x : ι → K) : Q K n ≠ block x * block x := by
  intro h
  have hd : Q K k ∣ block x ^ 2 := by
    rw [sq, ← h, reduction hk (by omega : k ≤ n) hn]
    exact dvd_mul_left _ _
  have hle := natDegree_le_of_dvd
    (((reduced_squarefree (K := K) hk).dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd)
    (block_monic x).ne_zero
  rw [(Q_monic k).2, block_degree] at hle
  omega

/-- Trace of the block consisting entirely of nonzero reductions. -/
theorem unit_block_trace (hk : p = 2*k + 1) (hn : n+1 < p) (hu : p ≤ 2*n)
    (hcard : 2 * Fintype.card ι = n) {x y : ι → K}
    (h : Q K n = block x * block y) (hx : (block x).coeff 0 ≠ 0)
    (hf : (tr x)^p = tr x) : tr x = (n : K) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : K) ≠ 0 := by
    simpa using cast_ne_zero (R := K) (m := 2) (by decide) (by have := hp.two_le; omega)
  have hroots : ∀ i, (x i)^p = 4 - x i := by
    intro i
    apply root_frobenius hk (by omega : k ≤ n) hn (nonzero_of_constant hx i)
    rw [h, Polynomial.IsRoot, eval_mul, show (block x).eval (x i) = 0 from root_block x i,
      zero_mul]
  have he : tr x = (Fintype.card ι : K)*4 - tr x := by
    calc
      tr x = (tr x)^p := hf.symm
      _ = ∑ i, (x i)^p := sum_pow_char p univ x
      _ = _ := by simp [hroots, sum_sub_distrib, tr, nsmul_eq_mul]
  rw [← hcard, Nat.cast_mul, Nat.cast_ofNat]
  apply mul_left_cancel₀ h2
  linear_combination he

end Local
end
end TaylorGalois.Catalan
