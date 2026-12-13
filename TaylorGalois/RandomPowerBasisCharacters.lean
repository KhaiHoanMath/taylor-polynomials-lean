import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.AddChar

/-!
# Nontrivial characters in every block of powers

For a cyclic algebra over Z/PZ whose generator is a unit, a nontrivial
additive character cannot be one on a complete consecutive block of
powers of the generator. Applied to polynomial quotients, this is the
algebraic step behind Lemma 5.1 of Bary-Soroker, Koukoulopoulos and Kozma,
*Irreducibility of random polynomials: general measures*,
https://arxiv.org/abs/2007.14567.

No probability or equidistribution assertion is assumed here.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset

private theorem char_finset_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (v : ι → A) :
    ψ (∑ i ∈ s, v i) = ∏ i ∈ s, ψ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi,prod_insert hi,ψ.map_add_eq_mul,ih]

/-- A character trivial on a vector is trivial on all its Z/PZ scalar multiples. -/
theorem character_smul_eq_one {P : ℕ} [NeZero P] {R M : Type*}
    [AddCommMonoid R] [Module (ZMod P) R] [CommMonoid M]
    (ψ : AddChar R M) {x : R} (hx : ψ x = 1) (c : ZMod P) : ψ (c • x) = 1 := by
  rw [← ZMod.natCast_zmod_val c,Nat.cast_smul_eq_nsmul,ψ.map_nsmul_eq_pow,hx,one_pow]

/-- Every consecutive power-basis block detects a nontrivial additive character. -/
theorem powerBasis_character_block {P : ℕ} [NeZero P] {R M : Type*}
    [CommRing R] [Algebra (ZMod P) R] [CommMonoid M]
    (pb : PowerBasis (ZMod P) R) (hu : IsUnit pb.gen)
    (ψ : AddChar R M) (hψ : ψ ≠ 0) (J : ℕ) :
    ∃ i : Fin pb.dim, ψ (pb.gen^(J+i.val)) ≠ 1 := by
  classical
  by_contra hn
  have hall (i : Fin pb.dim) : ψ (pb.gen^(J+i.val)) = 1 := by
    by_contra hi
    exact hn ⟨i,hi⟩
  apply hψ
  ext x
  obtain ⟨y,hy⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp (hu.pow J)).2 x
  have hx : x = ∑ i : Fin pb.dim, (pb.basis.repr y i) • pb.gen^(J+i.val) := by
    calc
      x = pb.gen^J * y := hy.symm
      _ = pb.gen^J * (∑ i : Fin pb.dim, (pb.basis.repr y i) • pb.basis i) :=
        congrArg (fun z => pb.gen^J * z) (pb.basis.sum_repr y).symm
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_smul_comm,pb.basis_eq_pow,← pow_add]
  rw [hx,char_finset_sum]
  simp only [character_smul_eq_one ψ (hall _),prod_const_one,AddChar.zero_apply]

/-- A unit constant coefficient makes the residue class of X invertible. -/
theorem adjoinRoot_root_isUnit_of_coeff_zero {R : Type*} [CommRing R]
    (f : R[X]) (h0 : IsUnit (f.coeff 0)) : IsUnit (AdjoinRoot.root f) := by
  have h := congrArg (AdjoinRoot.mk f) (X_mul_divX_add f)
  simp only [map_add,map_mul,AdjoinRoot.mk_X,AdjoinRoot.mk_C,AdjoinRoot.mk_self] at h
  have he : AdjoinRoot.root f * AdjoinRoot.mk f f.divX =
      -(algebraMap R (AdjoinRoot f)) (f.coeff 0) := by
    exact eq_neg_of_add_eq_zero_left h
  apply isUnit_of_mul_isUnit_left (y := AdjoinRoot.mk f f.divX)
  rw [he]
  exact (h0.map (algebraMap R (AdjoinRoot f))).neg

/-- The polynomial-quotient specialization, valid also for composite P. -/
theorem polynomial_quotient_character_block {P : ℕ} [NeZero P]
    {f : (ZMod P)[X]} (hf : f.Monic) (h0 : IsUnit (f.coeff 0))
    {M : Type*} [CommMonoid M] (ψ : AddChar (AdjoinRoot f) M) (hψ : ψ ≠ 0) (J : ℕ) :
    ∃ i : Fin f.natDegree, ψ ((AdjoinRoot.root f)^(J+i.val)) ≠ 1 := by
  exact powerBasis_character_block (AdjoinRoot.powerBasis' hf)
    (adjoinRoot_root_isUnit_of_coeff_zero f h0) ψ hψ J

end TaylorGalois.RandomPolynomial
