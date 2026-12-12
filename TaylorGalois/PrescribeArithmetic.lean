import TaylorGalois.PrescribeMain

/-!
# Executable polynomial arithmetic for the coefficient search

These operations compute on ordinary polynomials, rebuilding the
finite support from a degree bound and a decidable zero test. Their
specifications use the usual mathlib operations.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset

variable {R : Type} [CommRing R] [DecidableEq R]

/-- Coefficients are zero at indices n and higher. -/
def build (n : ℕ) (f : ℕ → R) : R[X] :=
  ⟨⟨(range n).filter (fun i => f i ≠ 0),fun i => if i < n then f i else 0, by intro i;simp⟩⟩

@[simp] theorem build_coeff (n : ℕ) (f : ℕ → R) (i : ℕ) :
    (build n f).coeff i = if i < n then f i else 0 := rfl

theorem build_eq {n : ℕ} {p : R[X]} (hp : p.natDegree < n) {f : ℕ → R}
    (he : ∀ i, f i = p.coeff i) : build n f = p := by
  ext i
  rw [build_coeff,he]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

def times (f g : R[X]) : R[X] :=
  build (f.natDegree + g.natDegree + 1)
    (fun i => ∑ j ∈ range (i+1), f.coeff j * g.coeff (i-j))

@[simp] theorem times_eq (f g : R[X]) : times f g = f * g := by
  unfold times
  apply build_eq (Nat.lt_succ_of_le natDegree_mul_le)
  intro i
  rw [coeff_mul]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => f.coeff a * g.coeff b) i).symm

end TaylorGalois.Prescription.Effective
