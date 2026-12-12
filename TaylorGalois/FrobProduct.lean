import TaylorGalois.Binomial
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Reduction of the reciprocal central section

The inverses of the roots are algebraic integers. Factoring their monic
polynomial over the ring of integers before reduction preserves the
multiplicities even when some of the roots coincide after reduction.
-/

open Polynomial NumberField Finset

noncomputable section
namespace TaylorGalois.Central
open Binomial

def centralReciprocal (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  ∑ j ∈ range (n+1), C (j.centralBinom : R) * X^(n-j)

theorem map_centralReciprocal {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) :
    (centralReciprocal R n).map φ = centralReciprocal S n := by
  simp [centralReciprocal, Polynomial.map_sum]

theorem centralReciprocal_monic (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (centralReciprocal R n).Monic ∧ (centralReciprocal R n).natDegree = n := by
  have hd : (centralReciprocal R n).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [centralReciprocal, finsetSum_coeff]
    apply sum_eq_zero
    intro j _
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have hc : (centralReciprocal R n).coeff n = 1 := by
    rw [centralReciprocal, finsetSum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp
    · intro j hj hj'
      have := mem_range.mp hj
      rw [coeff_C_mul_X_pow, if_neg (by omega)]
  have he := natDegree_eq_of_le_of_coeff_ne_zero hd (hc ▸ one_ne_zero)
  exact ⟨by rw [Monic.def, Polynomial.leadingCoeff, he, hc], he⟩

variable {K k : Type*} [Field K] [NumberField K] [Field k]

theorem central_root_ne_zero (n : ℕ) (i : (central ℚ n).rootSet K) : i.val ≠ 0 := by
  intro he
  have h := (mem_rootSet.mp i.property).2
  rw [he, central] at h
  simp [sum_range_succ', pow_succ] at h

theorem eval_centralReciprocal (n : ℕ) (i : (central ℚ n).rootSet K) :
    (centralReciprocal K n).eval i.val⁻¹ = 0 := by
  have hi := central_root_ne_zero n i
  refine (mul_eq_zero.mp (show (centralReciprocal K n).eval i.val⁻¹ * i.val^n = 0 from ?_)).resolve_right (pow_ne_zero _ hi)
  calc
    _ = aeval i.val (central ℚ n) := by
      unfold centralReciprocal central
      rw [eval_finsetSum, sum_mul, map_sum]
      apply sum_congr rfl
      intro j hj
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      have he : i.val^n = i.val^(n-j) * i.val^j := by
        rw [← pow_add, Nat.sub_add_cancel hj']
      rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, aeval_C, map_pow, aeval_X,
        map_natCast, inv_pow, he, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hi)]
    _ = 0 := (mem_rootSet.mp i.property).2

theorem integral_invRoot (n : ℕ) (i : (central ℚ n).rootSet K) :
    IsIntegral ℤ i.val⁻¹ := by
  refine ⟨centralReciprocal ℤ n, (centralReciprocal_monic ℤ n).1, ?_⟩
  rw [eval₂_eq_eval_map, map_centralReciprocal]
  exact eval_centralReciprocal n i

/-- The integral reciprocal of a root of the central section. -/
def invRoot (n : ℕ) (i : (central ℚ n).rootSet K) : 𝓞 K :=
  ⟨i.val⁻¹, integral_invRoot n i⟩

@[simp] theorem coe_invRoot (n : ℕ) (i : (central ℚ n).rootSet K) :
    (invRoot n i : K) = i.val⁻¹ := rfl

theorem centralReciprocal_factor (n : ℕ)
    (hs : ((central ℚ n).map (algebraMap ℚ K)).Splits) :
    centralReciprocal K n = ∏ i : (central ℚ n).rootSet K, (X - C i.val⁻¹) := by
  classical
  let s : (central ℚ n).rootSet K → K := fun i => i.val⁻¹
  have hinj : Function.Injective s := fun _ _ h => Subtype.ext (inv_injective h)
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C s univ)
    (centralReciprocal_monic K n).1
  · refine Finset.prod_dvd_of_coprime (fun _ _ _ _ h => pairwise_coprime_X_sub_C hinj h) ?_
    intro i _
    exact dvd_iff_isRoot.mpr (eval_centralReciprocal n i)
  · rw [(centralReciprocal_monic K n).2, natDegree_finsetProd_X_sub_C_eq_card, card_univ,
      card_rootSet_eq_natDegree (separable_central ℚ n) hs, natDegree_central]

theorem centralReciprocal_integral_factor (n : ℕ)
    (hs : ((central ℚ n).map (algebraMap ℚ K)).Splits) :
    centralReciprocal (𝓞 K) n =
      ∏ i : (central ℚ n).rootSet K, (X - C (invRoot n i)) := by
  apply Polynomial.map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  rw [map_centralReciprocal, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  exact centralReciprocal_factor n hs

/-- The complete factorization after any specialization of the integers. -/
theorem frobProduct (n : ℕ) (hs : ((central ℚ n).map (algebraMap ℚ K)).Splits)
    (ρ : 𝓞 K →+* k) :
    (∑ j ∈ range (n+1), C (j.centralBinom : k) * X^(n-j)) =
      ∏ i : (central ℚ n).rootSet K, (X - C (ρ (invRoot n i))) := by
  change centralReciprocal k n = _
  rw [← map_centralReciprocal ρ, centralReciprocal_integral_factor n hs, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]

end TaylorGalois.Central
