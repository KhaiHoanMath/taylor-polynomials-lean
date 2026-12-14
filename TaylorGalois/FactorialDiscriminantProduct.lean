import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# The discriminant of a product of monic polynomials

The proof uses Sylvester resultants, with explicit degree padding. In particular,
it also applies in positive characteristic, where derivatives can lose degree.
-/

noncomputable section
set_option Elab.async false

namespace TaylorGalois.DiscriminantProduct
open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- For a monic first polynomial, padding the second degree does not change the
resultant. -/
theorem resultant_right_degree {f g : R[X]} (hf : f.Monic) {n : ℕ}
    (hg : g.natDegree ≤ n) :
    resultant f g f.natDegree n = resultant f g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree,
    hf.leadingCoeff, one_pow, one_mul]

/-- Multiplicativity with the actual degree convention, for a monic first
polynomial. -/
theorem resultant_monic_mul_right {f : R[X]} (hf : f.Monic) (g h : R[X]) :
    resultant f (g*h) = resultant f g * resultant f h := by
  rw [← resultant_right_degree hf (natDegree_mul_le (p := g) (q := h))]
  exact resultant_mul_right f g h _ le_rfl

private theorem triangle_add (m n : ℕ) :
    (m+n)*((m+n)-1)/2 = m*(m-1)/2+n*(n-1)/2+m*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m+(n+1)=(m+n)+1 by omega, Nat.triangle_succ,
      ih, Nat.triangle_succ]
    ring

private theorem sign_square (k : ℕ) : ((-1:R)^k)^2 = 1 := by
  rw [←pow_mul, mul_comm k 2, pow_mul]
  simp

/-- The usual discriminant product formula for monic polynomials. No
separability, coprimality, domain, or characteristic assumption is needed. -/
theorem monic_mul {f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    (f*g).discr = f.discr*g.discr*(resultant f g)^2 := by
  by_cases hfm : f.natDegree = 0
  · have he : f=1 := hf.natDegree_eq_zero.mp hfm
    subst f
    simp only [one_mul, natDegree_one, resultant_one_left, zero_mul,
      pow_zero, mul_one]
    have h1 : (1:R[X]).discr = 1 := by simpa using discr_C (1:R)
    rw [h1, one_mul, one_pow, mul_one]
  by_cases hgn : g.natDegree = 0
  · have he : g=1 := hg.natDegree_eq_zero.mp hgn
    subst g
    simp only [mul_one, natDegree_one, resultant_one_right, pow_zero]
    have h1 : (1:R[X]).discr = 1 := by simpa using discr_C (1:R)
    rw [h1, mul_one, one_pow, mul_one]
  let m := f.natDegree
  let n := g.natDegree
  have hm : 0 < m := Nat.pos_of_ne_zero hfm
  have hn : 0 < n := Nat.pos_of_ne_zero hgn
  have hfg : (f*g).Monic := hf.mul hg
  have hd : (f*g).natDegree = m+n := by
    exact natDegree_mul' (by rw [hf.leadingCoeff,hg.leadingCoeff]; simp)
  have hfder : f.derivative.natDegree ≤ m-1 := natDegree_derivative_le f
  have hgder : g.derivative.natDegree ≤ n-1 := natDegree_derivative_le g
  have hder : (f*g).derivative.natDegree ≤ m+n-1 := by
    simpa only [hd] using natDegree_derivative_le (f*g)
  have hresf : resultant f (f*g).derivative f.natDegree (m+n-1) =
      resultant f f.derivative * resultant f g := by
    rw [derivative_mul, resultant_add_mul_right _ _ _ _ _ (by omega) le_rfl]
    rw [resultant_right_degree hf
      ((natDegree_mul_le (p := f.derivative) (q := g)).trans (by dsimp [n]; omega))]
    exact resultant_monic_mul_right hf f.derivative g
  have hresg : resultant g (f*g).derivative g.natDegree (m+n-1) =
      resultant g f * resultant g g.derivative := by
    rw [derivative_mul, add_comm, mul_comm f.derivative g,
      resultant_add_mul_right _ _ _ _ _ (by omega) le_rfl]
    rw [resultant_right_degree hg
      ((natDegree_mul_le (p := f) (q := g.derivative)).trans (by dsimp [m]; omega))]
    exact resultant_monic_mul_right hg f g.derivative
  have hdf := resultant_deriv (natDegree_pos_iff_degree_pos.mp hm)
  have hdg := resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)
  have hdfg := resultant_deriv (f := f*g)
    (natDegree_pos_iff_degree_pos.mp (by rw [hd]; omega))
  rw [resultant_right_degree hf hfder, hf.leadingCoeff, mul_one] at hdf
  rw [resultant_right_degree hg hgder, hg.leadingCoeff, mul_one] at hdg
  rw [hd, hfg.leadingCoeff, mul_one,
    resultant_mul_left _ _ _ _ hder, hresf, hresg,
    hdf, hdg, resultant_comm g f] at hdfg
  change ((-1:R)^(m*(m-1)/2)*f.discr*resultant f g) *
      (((-1:R)^(n*m)*resultant f g)*
        ((-1:R)^(n*(n-1)/2)*g.discr)) =
      (-1:R)^((m+n)*((m+n)-1)/2)*(f*g).discr at hdfg
  have hsign : (-1:R)^((m+n)*((m+n)-1)/2) =
      (-1:R)^(m*(m-1)/2)*(-1:R)^(n*(n-1)/2)*(-1:R)^(n*m) := by
    rw [triangle_add, pow_add, pow_add, mul_comm m n]
  have hfact : (-1:R)^((m+n)*((m+n)-1)/2) *
      (f.discr*g.discr*(resultant f g)^2) =
      (-1:R)^((m+n)*((m+n)-1)/2)*(f*g).discr := by
    rw [hsign] at hdfg ⊢
    convert hdfg using 1 <;> ring
  have he := congrArg
    (fun z : R => (-1:R)^((m+n)*((m+n)-1)/2)*z) hfact
  have hs := sign_square (R := R) ((m+n)*((m+n)-1)/2)
  rw [pow_two] at hs
  simpa only [←mul_assoc, hs, one_mul] using he.symm

end TaylorGalois.DiscriminantProduct
