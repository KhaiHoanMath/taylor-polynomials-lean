import TaylorGalois.RandomFrobeniusModel
import TaylorGalois.RandomFactorPartition

/-!
# Full factorization-partition merging for a lifted Frobenius

This proves the arithmetic assertion of Bary-Soroker, Koukoulopoulos and
Kozma, Lemma 11.3. The polynomial is monic and separable in characteristic
zero; its reduction is allowed repeated factors. The full cycle partition
of an actual Galois element is obtained by merging equal factor degrees,
at most the maximum factor multiplicity at a time.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open Tail.ThreeTerm PermutationMerging
open scoped Classical

theorem exists_frobenius_merging {f : ℤ[X]} (hm : f.Monic)
    (hs : (overQ f).Separable) {p : ℕ} [Fact p.Prime] {M : ℕ}
    (hM : ∀ D ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D ≤ M) :
    ∃ τ ∈ Central.image (overQ f),
      IsMerging M (factorPartition (f.map (Int.castRingHom (ZMod p)))) τ.partition.parts := by
  obtain ⟨τ,hτ,k,hk,hfin,halg,r,hfac,hf,hfiber⟩ := frobenius_model hm hs (p := p)
  refine ⟨τ,hτ,?_⟩
  apply partition_isMerging τ (fun y : k => y^p) r hf
  · intro y
    rw [hfiber]
    exact rootMultiplicity_le_factor_counts (hm.map _) hM y
  · exact zero_not_mem_factorPartition (map_monic_ne_zero hm)
  · have hsplits : ((f.map (Int.castRingHom (ZMod p))).map
        (algebraMap (ZMod p) k)).Splits := by
      rw [hfac]
      exact Splits.prod (fun _ _ => Splits.X_sub_C _)
    rw [←roots_frobenius_factorPartition (hm.map _) hsplits,hfac,
      roots_prod _ univ (prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (r i)))]
    simp only [roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map]
    rw [sum_eq_multiset_sum]
    symm
    simpa only [Multiset.map_map,Function.comp_apply] using
      (Multiset.sum_map_singleton (s := univ.val.map
        (fun i => Function.minimalPeriod (fun y : k => y^p) (r i))))

/-- The multiplicity bound is intrinsic to the reduction and needs no
squarefree hypothesis. -/
theorem exists_frobenius_merging_maxMultiplicity {f : ℤ[X]} (hm : f.Monic)
    (hs : (overQ f).Separable) {p : ℕ} [Fact p.Prime] :
    let factors := normalizedFactors (f.map (Int.castRingHom (ZMod p)))
    ∃ τ ∈ Central.image (overQ f),
      IsMerging (factors.toFinset.sup (fun D => factors.count D))
        (factorPartition (f.map (Int.castRingHom (ZMod p)))) τ.partition.parts := by
  dsimp only
  apply exists_frobenius_merging hm hs (p := p)
  intro D hD
  exact Finset.le_sup (f := fun D =>
    (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D)
    (Multiset.mem_toFinset.mpr hD)

end TaylorGalois.RandomPolynomial
