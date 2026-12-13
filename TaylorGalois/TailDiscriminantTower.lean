import TaylorGalois.GaloisSign
import TaylorGalois.TailOrbit
import TaylorGalois.TailMinkowski
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Integral power bases and discriminants in a tower

The polynomial discriminant of an integral primitive element is the
field discriminant multiplied by the square of an integer. Together
with the different-ideal tower formula this bounds the discriminant
of every subfield, with its relative degree retained.
-/

noncomputable section
namespace TaylorGalois.Tail

open Polynomial NumberField Module Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- The trace discriminant of a power basis equals the discriminant
of the minimal polynomial of its generator. -/
theorem powerBasis_discr (pb : PowerBasis ℚ K) :
    Algebra.discr ℚ pb.basis = (minpoly ℚ pb.gen).discr := by
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank])
  let v : Fin pb.dim → ℂ := fun i => e i pb.gen
  have hv : Function.Injective v := fun i j h => e.injective (pb.algHom_ext h)
  have hm := minpoly.monic pb.isIntegral_gen
  have hfac : (minpoly ℚ pb.gen).map (algebraMap ℚ ℂ) =
      ∏ i, (X-C (v i)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C v univ) (hm.map _)
    · apply Finset.prod_dvd_of_coprime
        (fun _ _ _ _ h => pairwise_coprime_X_sub_C hv h)
      intro i _
      apply dvd_iff_isRoot.mpr
      rw [IsRoot.def, eval_map_algebraMap]
      exact (pb.liftEquiv (e i)).property
    · rw [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin,
        natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, pb.natDegree_minpoly]
  apply (algebraMap ℚ ℂ).injective
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pb.basis e,
    Algebra.embeddingsMatrixReindex_eq_vandermonde, Matrix.det_transpose]
  symm
  simpa only [hm.leadingCoeff, map_one, one_pow, one_mul] using
    Sign.map_discr_eq_vandermonde (algebraMap ℚ ℂ) (minpoly ℚ pb.gen)
      pb.natDegree_minpoly pb.dim_pos v (by simpa only [hm.leadingCoeff, map_one, C_1,
        one_mul] using hfac)

/-- The index square is an actual integer square, not merely a rational
square. No assumption that the power basis is an integral basis is made. -/
theorem integral_powerBasis_discr (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen) :
    ∃ d : ℤ, (minpoly ℚ pb.gen).discr = (d : ℚ)^2 * (NumberField.discr K : ℚ) := by
  let e := (integralBasis K).indexEquiv pb.basis
  let b := (integralBasis K).reindex e
  let B := (RingOfIntegers.basis K).reindex e
  let v : Fin pb.dim → 𝓞 K := fun i => ⟨pb.gen^i.val, hi.pow i.val⟩
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := B.toMatrix v
  have hP : b.toMatrix pb.basis = P.map (algebraMap ℤ ℚ) := by
    ext i j
    simp only [b, P, B, Matrix.map_apply, Basis.toMatrix_apply, Basis.repr_reindex_apply,
      pb.basis_eq_pow]
    exact integralBasis_repr_apply K (v j) (e.symm i)
  have hd : Algebra.discr ℚ pb.basis =
      (P.det : ℚ)^2 * (NumberField.discr K : ℚ) := by
    have he : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) := by
      simpa only [RingHom.mapMatrix_apply, eq_intCast] using
        (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    calc
      _ = (b.toMatrix pb.basis).det^2 * Algebra.discr ℚ b := by
        rw [← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
      _ = _ := by
        rw [hP, he]
        simp only [b, Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  exact ⟨P.det, (powerBasis_discr pb).symm.trans hd⟩

/-- The absolute field discriminant occurs to the full relative degree
in the tower formula. -/
theorem field_discr_pow_dvd (E : Type*) [Field E] [NumberField E] [Algebra E K] :
    (NumberField.discr E).natAbs ^ finrank E K ∣ (NumberField.discr K).natAbs := by
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    E (𝓞 E) K (𝓞 K)]
  exact dvd_mul_left _ _

/-- An integral power basis gives the usual upper bound on the
valuation of the field discriminant. -/
theorem integral_powerBasis_valuation (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (p : ℕ) [Fact p.Prime] :
    (padicValNat p (NumberField.discr K).natAbs : ℤ) ≤
      padicValRat p (minpoly ℚ pb.gen).discr := by
  obtain ⟨d,hd⟩ := integral_powerBasis_discr pb hi
  have hn : (minpoly ℚ pb.gen).discr ≠ 0 := by
    rw [← powerBasis_discr]
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h
    simp [h] at hd
    exact hn hd
  have hD : (NumberField.discr K : ℚ) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero K
  rw [hd, padicValRat.mul (pow_ne_zero _ hd0) hD, padicValRat.pow]
  simp only [padicValRat.of_int, padicValInt, Nat.cast_ofNat]
  omega

/-- The discriminant argument without an assumed conclusion about a
Galois group: a subfield supported only at two is rational whenever an
integral primitive element upstairs has discriminant exponent below
its degree. -/
theorem subfield_degree_one_of_discr_bound (E : Type*) [Field E] [NumberField E]
    [Algebra E K] (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 2^e)
    (hv : padicValRat 2 (minpoly ℚ pb.gen).discr < finrank ℚ K) :
    finrank ℚ E = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e,he⟩ := he
  have hd := field_discr_pow_dvd (K := K) E
  rw [he, ← pow_mul] at hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hd
  have hpol := integral_powerBasis_valuation pb hi 2
  have ht := Module.finrank_mul_finrank ℚ E K
  have hs : 0 < finrank E K := Module.finrank_pos
  have hbound : e < finrank ℚ E := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right (finrank E K) hn
    have hle' : (e * finrank E K : ℕ) < finrank ℚ K := by
      exact_mod_cast (show ((e * finrank E K : ℕ) : ℤ) < finrank ℚ K from
        (by exact_mod_cast hle : ((e * finrank E K : ℕ) : ℤ) ≤
          padicValNat 2 (NumberField.discr K).natAbs).trans_lt (hpol.trans_lt hv))
    omega
  exact two_power_bound E (by rw [he]) hbound

/-- The tower formula preserves an upper bound of one on the
discriminant exponent divided by degree, for any exceptional prime. -/
theorem subfield_prime_power_exponent_le (E : Type*) [Field E] [NumberField E]
    [Algebra E K] (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (p : ℕ) [Fact p.Prime]
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = p^e)
    (hv : padicValRat p (minpoly ℚ pb.gen).discr ≤ finrank ℚ K) :
    ∃ e : ℕ, (NumberField.discr E).natAbs = p^e ∧ e ≤ finrank ℚ E := by
  obtain ⟨e,he⟩ := he
  refine ⟨e, he, ?_⟩
  have hd := field_discr_pow_dvd (K := K) E
  rw [he, ← pow_mul] at hd
  have hle := (padicValNat_dvd_iff_le
    (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))).mp hd
  have hpol := integral_powerBasis_valuation pb hi p
  have ht := Module.finrank_mul_finrank ℚ E K
  have hs : 0 < finrank E K := Module.finrank_pos
  have hb : e * finrank E K ≤ finrank ℚ K := by
    exact_mod_cast (show ((e * finrank E K : ℕ) : ℤ) ≤ finrank ℚ K from
      (by exact_mod_cast hle : ((e * finrank E K : ℕ) : ℤ) ≤
        padicValNat p (NumberField.discr K).natAbs).trans (hpol.trans hv))
  nlinarith

/-- The ordinary Minkowski bound makes a subfield supported only at
three have degree at most five under the same exponent bound. -/
theorem subfield_degree_le_five_of_discr_bound (E : Type*) [Field E] [NumberField E]
    [Algebra E K] (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 3^e)
    (hv : padicValRat 3 (minpoly ℚ pb.gen).discr ≤ finrank ℚ K) :
    finrank ℚ E ≤ 5 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨e, he, hb⟩ := subfield_prime_power_exponent_le E pb hi 3 he hv
  exact three_power_le E (by rw [he]) hb

/-- The explicit root-discriminant bound at five gives a uniform
degree bound for every corresponding orbit field. -/
theorem subfield_degree_le_sixtythree_of_discr_bound (E : Type*) [Field E] [NumberField E]
    [Algebra E K] (pb : PowerBasis ℚ K) (hi : IsIntegral ℤ pb.gen)
    (he : ∃ e : ℕ, (NumberField.discr E).natAbs = 5^e)
    (hv : padicValRat 5 (minpoly ℚ pb.gen).discr ≤ finrank ℚ K) :
    finrank ℚ E ≤ 63 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e, he, hb⟩ := subfield_prime_power_exponent_le E pb hi 5 he hv
  exact five_power_le E (by rw [he]) hb

end TaylorGalois.Tail
