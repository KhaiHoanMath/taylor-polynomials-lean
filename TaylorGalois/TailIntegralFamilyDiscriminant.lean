import TaylorGalois.TailDiscriminantTower
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Discriminants of integral families and triangular changes of powers

An integral family with the correct cardinality has discriminant equal
to the field discriminant times an integer square. The family need not
be an integral basis. A triangular polynomial change of the powers of
a primitive element gives its discriminant by its leading coefficients.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open Polynomial NumberField Module Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem integral_family_discr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₀ : Basis ι ℚ K) (v : ι → K) (hi : ∀ i, IsIntegral ℤ (v i)) :
    ∃ d : ℤ, Algebra.discr ℚ v = (d : ℚ)^2 * (NumberField.discr K : ℚ) := by
  let e := (integralBasis K).indexEquiv b₀
  let b := (integralBasis K).reindex e
  let B := (RingOfIntegers.basis K).reindex e
  let w : ι → 𝓞 K := fun i => ⟨v i, hi i⟩
  let P : Matrix ι ι ℤ := B.toMatrix w
  have hP : b.toMatrix v = P.map (algebraMap ℤ ℚ) := by
    ext i j
    simp only [b, P, B, Matrix.map_apply, Basis.toMatrix_apply, Basis.repr_reindex_apply]
    exact integralBasis_repr_apply K (w j) (e.symm i)
  have he : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) := by
    simpa only [RingHom.mapMatrix_apply, eq_intCast] using
      (RingHom.map_det (algebraMap ℤ ℚ) P).symm
  refine ⟨P.det, ?_⟩
  calc
    Algebra.discr ℚ v = (b.toMatrix v).det^2 * Algebra.discr ℚ b := by
      rw [← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
    _ = _ := by
      rw [hP, he]
      simp only [b, Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]

theorem integral_family_valuation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₀ : Basis ι ℚ K) (v : ι → K) (hi : ∀ i, IsIntegral ℤ (v i))
    (hv : Algebra.discr ℚ v ≠ 0) (p : ℕ) [Fact p.Prime] :
    (padicValNat p (NumberField.discr K).natAbs : ℤ) ≤
      padicValRat p (Algebra.discr ℚ v) := by
  obtain ⟨d, hd⟩ := integral_family_discr b₀ v hi
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h
    simp [h] at hd
    exact hv hd
  have hD : (NumberField.discr K : ℚ) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero K
  rw [hd, padicValRat.mul (pow_ne_zero _ hd0) hD, padicValRat.pow]
  simp only [padicValRat.of_int, padicValInt, Nat.cast_ofNat]
  omega

/-- A field-discriminant bound can be obtained from any integral family,
then passed through the tower without returning to the power basis. -/
theorem subfield_degree_one_of_field_discr_bound
    (E : Type*) [Field E] [NumberField E] [Algebra E K]
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e)
    (hv : padicValNat 2 (NumberField.discr K).natAbs < Module.finrank ℚ K) :
    Module.finrank ℚ E = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e, he⟩ := he
  have hd := field_discr_pow_dvd (K := K) E
  rw [he, ← pow_mul] at hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hd
  have ht := Module.finrank_mul_finrank ℚ E K
  have hs : 0 < Module.finrank E K := Module.finrank_pos
  have hbound : e < Module.finrank ℚ E := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right (Module.finrank E K) hn
    have hlt := hle.trans_lt hv
    omega
  exact two_power_bound E (by rw [he]) hbound

theorem powerBasis_repr_aeval (pb : PowerBasis ℚ K) {f : ℚ[X]}
    (hf : f.natDegree < pb.dim) (i : Fin pb.dim) :
    pb.basis.repr (aeval pb.gen f) i = f.coeff i.val := by
  rw [aeval_eq_sum_range' hf, Finset.sum_range]
  have hp (j : Fin pb.dim) : pb.basis.repr (pb.gen^j.val) = Finsupp.single j 1 := by
    rw [← pb.basis_eq_pow j, Basis.repr_self]
  simp [hp, Finsupp.single_apply]

theorem discr_eval_triangular (pb : PowerBasis ℚ K)
    (f : Fin pb.dim → ℚ[X]) (hf : ∀ i, (f i).natDegree ≤ i.val) :
    Algebra.discr ℚ (fun i => aeval pb.gen (f i)) =
      (∏ i, (f i).coeff i.val)^2 * (minpoly ℚ pb.gen).discr := by
  let v : Fin pb.dim → K := fun i => aeval pb.gen (f i)
  let P := pb.basis.toMatrix v
  have hP (i j : Fin pb.dim) : P i j = (f j).coeff i.val := by
    exact powerBasis_repr_aeval pb ((hf j).trans_lt j.isLt) i
  have ht : P.IsUpperTriangular := by
    intro i j hij
    rw [hP]
    exact coeff_eq_zero_of_natDegree_lt ((hf j).trans_lt hij)
  calc
    Algebra.discr ℚ v = P.det^2 * Algebra.discr ℚ pb.basis := by
      rw [← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
    _ = _ := by
      rw [Matrix.det_of_isUpperTriangular ht, powerBasis_discr]
      simp only [hP]

private theorem prod_fin_cutoff (q : ℚ) {n r : ℕ} (hr : r ≤ n) :
    (∏ i : Fin n, if i.val < r then 1 else q) = q^(n-r) := by
  induction n with
  | zero =>
    have hz : r = 0 := by omega
    subst r
    simp
  | succ n ih =>
    by_cases h : r ≤ n
    · rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih h, if_neg (by omega), show n+1-r = (n-r)+1 by omega, pow_succ]
    · have he : r = n+1 := by omega
      subst r
      simp only [Fin.is_lt, if_true, prod_const_one, Nat.sub_self, pow_zero]

/-- Retain the first powers, then replace each later power by a shifted
monic polynomial divided by a rational scalar. -/
def shiftedPowerFamily (pb : PowerBasis ℚ K) (r : ℕ) (T : ℚ[X]) (q : ℚ)
    (i : Fin pb.dim) : K :=
  if i.val < r then pb.gen^i.val
  else pb.gen^(i.val-T.natDegree) * aeval pb.gen T / algebraMap ℚ K q

theorem shiftedPowerFamily_discr (pb : PowerBasis ℚ K) {r : ℕ}
    {T : ℚ[X]} (hT : T.Monic) (hs : T.natDegree ≤ r) (hr : r ≤ pb.dim) (q : ℚ) :
    Algebra.discr ℚ (shiftedPowerFamily pb r T q) =
      (q⁻¹^(pb.dim-r))^2 * (minpoly ℚ pb.gen).discr := by
  let f : Fin pb.dim → ℚ[X] := fun i =>
    if i.val < r then X^i.val else C q⁻¹ * (X^(i.val-T.natDegree)*T)
  have hf (i : Fin pb.dim) : (f i).natDegree ≤ i.val := by
    dsimp [f]
    split_ifs with h
    · simp
    · have hi : T.natDegree ≤ i.val := by omega
      calc
        _ ≤ (C q⁻¹).natDegree + (X^(i.val-T.natDegree)*T).natDegree := natDegree_mul_le
        _ ≤ 0 + ((i.val-T.natDegree) + T.natDegree) := by
          simp only [natDegree_C, zero_add]
          exact natDegree_mul_le.trans (by simp)
        _ = i.val := by omega
  have hc (i : Fin pb.dim) : (f i).coeff i.val = if i.val < r then 1 else q⁻¹ := by
    dsimp [f]
    split_ifs with h
    · simp
    · have hi : T.natDegree ≤ i.val := by omega
      rw [coeff_C_mul, coeff_X_pow_mul']
      simp [Nat.sub_sub_self hi, hT.coeff_natDegree]
  have hv : shiftedPowerFamily pb r T q = fun i => aeval pb.gen (f i) := by
    funext i
    dsimp [shiftedPowerFamily, f]
    split_ifs
    · simp only [map_pow, aeval_X]
    · simp only [map_mul, map_pow, aeval_X, aeval_C, map_inv₀, div_eq_mul_inv]
      ring
  rw [hv, discr_eval_triangular pb f hf]
  simp_rw [hc]
  rw [prod_fin_cutoff q⁻¹ hr]

end TaylorGalois.Tail
