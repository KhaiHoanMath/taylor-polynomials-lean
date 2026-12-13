import TaylorGalois.TailThreeFourIntegral
import TaylorGalois.TailSimpleInertia
import TaylorGalois.InertiaPeriod

/-!
# Reduction and root labels at two for the index-four quotient
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail.ThreeFour
open NumberField Polynomial Finset IsDedekindDomain Reciprocal
open scoped Classical

theorem reduced_polynomial {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (F : Type*) [Field F] [CharP F 2] :
    f.map (algebraMap ℤ F) = X^m*(X-1)^3 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hu : (algebraMap ℤ F) (4*u) = 0 := by
    change ((4*u : ℤ) : F) = 0
    push_cast
    linear_combination (2*(u : F))*h2
  have hu' : (algebraMap ℤ F) (4*u-1) = -1 := by
    change ((4*u-1 : ℤ) : F) = -1
    change ((4*u : ℤ) : F) = 0 at hu
    push_cast at hu ⊢
    rw [hu]
    ring
  have h := congrArg (Polynomial.map (algebraMap ℤ F)) hf
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
    hu, hu', map_neg, C_1, C_0, sub_zero, neg_one_mul] at h
  apply mul_right_cancel₀ (by simpa using X_sub_C_ne_zero (1 : F))
  rw [h, mul_assoc, ← pow_succ, pow_add]
  have he : (X-1 : F[X])^4 = X^4-1 := by
    simpa using sub_pow_char_pow (X : F[X]) 1 2
  rw [he]
  ring

theorem reduced_zero_multiplicity {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (F : Type*) [Field F] [CharP F 2] :
    (f.map (algebraMap ℤ F)).rootMultiplicity 0 = m := by
  rw [reduced_polynomial hf F]
  have hn : (X-1 : F[X])^3 ≠ 0 := pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : F))
  have hnon : ¬ ((X-1 : F[X])^3).IsRoot 0 := by simp [IsRoot.def]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn),
    rootMultiplicity_eq_zero hnon, add_zero]
  simpa using rootMultiplicity_X_sub_C_pow (0 : F) m

theorem reduced_one_multiplicity {u : ℤ} {m : ℕ} {f : ℤ[X]}
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (F : Type*) [Field F] [CharP F 2] :
    (f.map (algebraMap ℤ F)).rootMultiplicity 1 = 3 := by
  rw [reduced_polynomial hf F]
  have hn : (X-1 : F[X])^3 ≠ 0 := pow_ne_zero _ (by simpa using X_sub_C_ne_zero (1 : F))
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn),
    rootMultiplicity_eq_zero (by simp [IsRoot.def]), zero_add]
  simpa using rootMultiplicity_X_sub_C_pow (1 : F) 3

variable {K : Type*} [Field K] [NumberField K]
    {u : ℤ} {m : ℕ} {f : ℤ[X]}

@[simp] theorem integralRoot_val (hm : f.Monic) (β : (ThreeTerm.overQ f).rootSet K) :
    (ThreeTerm.integralRoot hm β : K) = (β : K) := rfl

theorem root_label_eval (hm : f.Monic) (β : (ThreeTerm.overQ f).rootSet K) :
    (f.map (algebraMap ℤ K)).IsRoot (ThreeTerm.integralRoot hm β : K) := by
  have h := (mem_rootSet.mp β.property).2
  change eval₂ (algebraMap ℚ K) (β : K) (ThreeTerm.overQ f) = 0 at h
  have hmap : (ThreeTerm.overQ f).map (algebraMap ℚ K) = f.map (algebraMap ℤ K) := by
    rw [ThreeTerm.overQ, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  rw [eval₂_eq_eval_map, hmap] at h
  exact h

theorem integral_root_reduction_factor (hm : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (P : HeightOneSpectrum (𝓞 K)) :
    f.map (algebraMap ℤ (𝓞 K ⧸ P.asIdeal)) =
      ∏ β : (ThreeTerm.overQ f).rootSet K,
        (X-C (Ideal.Quotient.mk P.asIdeal (ThreeTerm.integralRoot hm β))) := by
  have ha : (Ideal.Quotient.mk P.asIdeal).comp (algebraMap ℤ (𝓞 K)) =
      algebraMap ℤ (𝓞 K ⧸ P.asIdeal) := by ext; simp
  rw [← ha, ← Polynomial.map_map, ThreeTerm.integral_factor hm hs hK, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

theorem root_reduction_counts (hm : f.Monic) (hs : (ThreeTerm.overQ f).Separable)
    (hK : ((ThreeTerm.overQ f).map (algebraMap ℚ K)).Splits)
    (hf : f*(X-1) = X^(m+4)+C (4*u-1)*X^m-C (4*u))
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K) ∈ P.asIdeal) :
    (univ.filter fun β : (ThreeTerm.overQ f).rootSet K =>
      ThreeTerm.integralRoot hm β ∈ P.asIdeal).card = m ∧
    (univ.filter fun β : (ThreeTerm.overQ f).rootSet K =>
      ThreeTerm.integralRoot hm β-1 ∈ P.asIdeal).card = 3 := by
  let F := 𝓞 K ⧸ P.asIdeal
  let : Field F := Ideal.Quotient.field P.asIdeal
  let : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal) (2 : ℕ),
      Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  have hfac := integral_root_reduction_factor hm hs hK P
  have hz := fiber_card hfac (0 : F)
  have ho := fiber_card hfac (1 : F)
  rw [reduced_zero_multiplicity hf F] at hz
  rw [reduced_one_multiplicity hf F] at ho
  constructor
  · convert hz using 1
    congr 1
    ext β
    simp only [mem_filter, mem_univ, true_and]
    exact Ideal.Quotient.eq_zero_iff_mem.symm.trans eq_comm
  · convert ho using 1
    congr 1
    ext β
    simp only [mem_filter, mem_univ, true_and]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, eq_comm]

end TaylorGalois.Tail.ThreeFour
