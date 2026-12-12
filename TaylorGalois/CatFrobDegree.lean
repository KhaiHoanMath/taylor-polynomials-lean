import TaylorGalois.SekiSeries

/-!
# Algebraic degree of the Catalan series

The quadratic equation gives the upper bound. A rational expression
would make a nonzero polynomial of odd degree a square, by clearing
denominators in the formal square-root identity.
-/

open Polynomial

namespace TaylorGalois.Catalan
noncomputable section

variable (F : Type*) [Field F] [CharZero F]

private abbrev intoSeries : F[X] →+* PowerSeries F := Polynomial.coeToPowerSeries.ringHom

/-- The generating series is not a quotient of two polynomials. -/
theorem series_not_rational (p q : F[X]) (hq : q ≠ 0) :
    series F * (q : PowerSeries F) ≠ (p : PowerSeries F) := by
  intro h
  let j := intoSeries F
  change series F * j q = j p at h
  have hj : j X = PowerSeries.X := Polynomial.coe_X
  have hm : j (q - 2*X*p) = sqrtBranch F * j q := by
    rw [map_sub, map_mul, map_mul, map_ofNat, ← h, sqrtBranch]
    rw [hj]
    ring
  have he : (q - 2*X*p)^2 = (1 - 4*X)*q^2 := by
    apply (show Function.Injective j from Polynomial.coe_injective F)
    rw [map_pow, hm, mul_pow, sqrtBranch_sq, map_mul, map_sub, map_mul, map_one, map_ofNat,
      map_pow, hj]
  have hd : ((4 : F[X]) * X).natDegree = 1 := by
    rw [← C_ofNat, natDegree_C_mul (by norm_num : (4 : F) ≠ 0), natDegree_X]
  have hl : (1 - 4*X : F[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hd,natDegree_one]; decide),hd]
  have hn : (1 - 4*X : F[X]) ≠ 0 := ne_zero_of_natDegree_gt (show 0 < _ by rw [hl]; decide)
  apply_fun Polynomial.natDegree at he
  rw [natDegree_pow, natDegree_mul hn (pow_ne_zero _ hq), hl, natDegree_pow] at he
  omega

private abbrev ι := algebraMap (PowerSeries F) (FractionRing (PowerSeries F))

omit [CharZero F] in
private theorem injective_into : Function.Injective ((ι F).comp (intoSeries F)) :=
  (IsFractionRing.injective (PowerSeries F) (FractionRing (PowerSeries F))).comp
    (Polynomial.coe_injective F)

/-- The natural coefficient action of F(X) on fractions of formal series. -/
abbrev rationalAlgebra : Algebra (FractionRing F[X]) (FractionRing (PowerSeries F)) :=
  (IsFractionRing.lift (K := FractionRing F[X]) (injective_into F)).toAlgebra

/-- Over the rational function field, the minimal polynomial of the
Catalan generating series has degree exactly two. -/
theorem series_degree :
    letI := rationalAlgebra F
    (minpoly (FractionRing F[X])
      (algebraMap (PowerSeries F) (FractionRing (PowerSeries F)) (series F))).natDegree = 2 := by
  let := rationalAlgebra F
  let t := algebraMap F[X] (FractionRing F[X]) (X : F[X])
  let ρ := algebraMap (FractionRing F[X]) (FractionRing (PowerSeries F))
  have hρ (p : F[X]) : ρ (algebraMap F[X] (FractionRing F[X]) p) = ι F (p : PowerSeries F) :=
    IsFractionRing.lift_algebraMap (K := FractionRing F[X]) (injective_into F) p
  have ht : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero
  let f : (FractionRing F[X])[X] := C t * X^2 + (1-X)
  have hd : f.natDegree = 2 := by
    unfold f
    have h₁ : (C t * X^2).natDegree = 2 := by rw [natDegree_C_mul ht,natDegree_X_pow]
    rw [natDegree_add_eq_left_of_natDegree_lt, h₁]
    rw [h₁]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (by simp)
  have hne : f ≠ 0 := ne_zero_of_natDegree_gt (show 0 < _ by rw [hd]; decide)
  have he : aeval (ι F (series F)) f = 0 := by
    unfold f
    rw [map_add, map_mul, aeval_C, map_pow, aeval_X, map_sub, map_one, aeval_X]
    have hX : ρ t = ι F PowerSeries.X := by simpa only [Polynomial.coe_X] using hρ X
    rw [show algebraMap (FractionRing F[X]) (FractionRing (PowerSeries F)) t =
      ι F PowerSeries.X from hX]
    have h := congrArg (ι F) (series_equation F)
    rw [map_add, map_mul, map_pow, map_one] at h
    linear_combination h
  have ha : IsAlgebraic (FractionRing F[X]) (ι F (series F)) := ⟨f,hne,he⟩
  apply le_antisymm
  · exact (natDegree_le_of_dvd (minpoly.dvd _ _ he) hne).trans hd.le
  apply (minpoly.two_le_natDegree_iff ha.isIntegral).mpr
  rintro ⟨z,hz⟩
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective F[X] z
  change ρ _ = _ at hz
  rw [map_div₀, hρ, hρ] at hz
  have hq' := nonZeroDivisors.ne_zero hq
  have hi := IsFractionRing.injective (PowerSeries F) (FractionRing (PowerSeries F))
  have hu : ι F (q : PowerSeries F) ≠ 0 :=
    (map_ne_zero_iff _ hi).mpr (Polynomial.coe_eq_zero_iff.not.mpr hq')
  apply series_not_rational F p q hq'
  apply hi
  rw [map_mul]
  exact ((div_eq_iff hu).mp hz).symm

end
end TaylorGalois.Catalan
