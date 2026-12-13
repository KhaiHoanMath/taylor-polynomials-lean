import TaylorGalois.TailTrinomialAction
import TaylorGalois.AbsoluteAction
import TaylorGalois.InertiaRoot

/-!
# Inertia transpositions for monic integral factors of a trinomial

For any number field in which a separable monic polynomial splits,
its roots belong to the ring of integers. Their reductions are labels
preserved by inertia. The factorization after reduction counts labels
with their full multiplicities.
-/

open NumberField Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace TaylorGalois.Tail.ThreeTerm

abbrev overQ (f : ℤ[X]) := f.map (algebraMap ℤ ℚ)

variable {f : ℤ[X]} {K : Type*} [Field K] [NumberField K]

def integralRoot (hm : f.Monic) (i : (overQ f).rootSet K) : 𝓞 K := by
  refine ⟨i.val,f,hm,?_⟩
  have hi := (mem_rootSet.mp i.prop).2
  rwa [eval₂_eq_eval_map, ← show (overQ f).map (algebraMap ℚ K) =
    f.map (algebraMap ℤ K) by rw [overQ,Polynomial.map_map,← IsScalarTower.algebraMap_eq],
    eval_map_algebraMap]

private theorem split_eq (hm : f.Monic) (hs : (overQ f).Separable)
    (hK : ((overQ f).map (algebraMap ℚ K)).Splits) :
    f.map (algebraMap ℤ K) = ∏ i : (overQ f).rootSet K, (X - C i.val) := by
  let u : (overQ f).rootSet K → K := Subtype.val
  have hmap : (overQ f).map (algebraMap ℚ K) = f.map (algebraMap ℤ K) := by
    rw [overQ,Polynomial.map_map,← IsScalarTower.algebraMap_eq]
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C u univ) (hm.map _)
  · refine Finset.prod_dvd_of_coprime
      (fun _ _ _ _ h => pairwise_coprime_X_sub_C (show Function.Injective u from
        Subtype.val_injective) h) ?_
    intro i _
    apply dvd_iff_isRoot.mpr
    have h := (mem_rootSet.mp i.prop).2
    change eval₂ (algebraMap ℚ K) i.val (overQ f) = 0 at h
    rwa [eval₂_eq_eval_map,hmap] at h
  · rw [natDegree_finsetProd_X_sub_C_eq_card,card_univ,
      card_rootSet_eq_natDegree hs hK,overQ,
      natDegree_map_eq_of_injective (algebraMap ℤ K).injective_int,
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]

theorem integral_factor (hm : f.Monic) (hs : (overQ f).Separable)
    (hK : ((overQ f).map (algebraMap ℚ K)).Splits) :
    f.map (algebraMap ℤ (𝓞 K)) = ∏ i : (overQ f).rootSet K, (X - C (integralRoot hm i)) := by
  apply Polynomial.map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq,Polynomial.map_prod]
  simp only [Polynomial.map_sub,map_X,map_C]
  exact split_eq hm hs hK


/-- Inertia is viewed through its action on the actual roots. -/
def inertiaImage (f : ℤ[X]) [Fact (((overQ f).map (algebraMap ℚ K)).Splits)]
    (P : Ideal (𝓞 K)) : Subgroup (Perm ((overQ f).rootSet K)) :=
  (P.inertia Gal(K/ℚ)).map (Transfer.act (overQ f) K)

/-- The conclusion uses the whole inertia image at once. -/
theorem inertia_of_reduction [hK : Fact (((overQ f).map (algebraMap ℚ K)).Splits)]
    (hm : f.Monic) (hs : (overQ f).Separable)
    (P : Ideal (𝓞 K)) {k : Type*} [Field k] (ρ : 𝓞 K →+* k)
    (hρ : ∀ z ∈ P, ρ z = 0) (hd : AtMostOneDouble (f.map (algebraMap ℤ k))) :
    inertiaImage f P = ⊥ ∨ ∃ σ : Perm ((overQ f).rootSet K),
      σ.IsSwap ∧ inertiaImage f P = Subgroup.closure {σ} := by
  let r : (overQ f).rootSet K → k := fun i => ρ (integralRoot hm i)
  have he : f.map (algebraMap ℤ k) = ∏ i, (X - C (r i)) := by
    have ha : ρ.comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ k := by ext; simp
    rw [← ha,← Polynomial.map_map,integral_factor hm hs hK.out,Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C,r]
  apply hd.trivial_or_swap he
  rintro _ ⟨σ,hσ,rfl⟩ i
  have h : integralRoot hm ((Transfer.act (overQ f) K σ) i) = σ • integralRoot hm i :=
    RingOfIntegers.ext (Gal.galActionHom_restrict (overQ f) K σ i)
  unfold r
  rw [h]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hρ _ (hσ _))


/-- Every prime above p not dividing ab gives trivial inertia on the
roots, or a single transposition. The factor can in particular be
the polynomial remaining after division by X−1. -/
theorem inertia [Fact (((overQ f).map (algebraMap ℚ K)).Splits)]
    (hm : f.Monic) (hsep : (overQ f).Separable) {A s : ℕ}
    (hs : 0 < s) (hA : s < A) (hc : A.Coprime s) {a b : ℤ}
    (hd : f ∣ X^A + C a * X^s + C b) (P : Ideal (𝓞 K)) [P.IsMaximal]
    {p : ℕ} (hp : p.Prime) (hP : (p:𝓞 K) ∈ P)
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) :
    inertiaImage f P = ⊥ ∨ ∃ σ : Perm ((overQ f).rootSet K),
      σ.IsSwap ∧ inertiaImage f P = Subgroup.closure {σ} := by
  let k := 𝓞 K ⧸ P
  let _ := Ideal.Quotient.field P
  let ρ : 𝓞 K →+* k := Ideal.Quotient.mk P
  have : CharP k p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast ρ,Ideal.Quotient.eq_zero_iff_mem]
    exact hP)
  refine inertia_of_reduction hm hsep P ρ (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h) ?_
  refine quotient hs hA hc ((CharP.intCast_eq_zero_iff k p a).not.mpr ha)
    ((CharP.intCast_eq_zero_iff k p b).not.mpr hb) ?_
  have h := Polynomial.map_dvd (algebraMap ℤ k) hd
  have he (z : ℤ) : (algebraMap ℤ k) z = (z:k) := by
    exact map_intCast (algebraMap ℤ k) z
  convert h using 1
  all_goals try simp only [threeTerm,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,he]
  exact congrArg (fun φ : ℤ →+* k => Polynomial.map φ f) (Subsingleton.elim _ _)

end TaylorGalois.Tail.ThreeTerm
