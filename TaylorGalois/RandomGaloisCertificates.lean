import TaylorGalois.RandomFrobeniusMerging
import TaylorGalois.PermutationBlockObstruction
import TaylorGalois.PermutationIsolatedCycle
import TaylorGalois.PermutationGalois

/-!
# Galois certificates from complete modular factorization partitions

The hypotheses concern normalized irreducible factors of actual reductions
of a monic integer polynomial. Repeated factors are permitted: their
multiplicities bound the merging of equal factor degrees. The conclusions
concern the canonical Galois action on the characteristic-zero roots.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial UniqueFactorizationMonoid PermutationMerging
open Tail.ThreeTerm MulAction
open scoped Classical Pointwise

/-- A modular factor degree carrying an isolated prime larger than all
factor multiplicities gives a nonidentity Galois element with exactly
that support size. -/
theorem galois_small_support_of_reduction {f : ℤ[X]} (hm : f.Monic)
    (hs : (overQ f).Separable) {p : ℕ} [Fact p.Prime] {M q d : ℕ}
    (hM : ∀ D ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D ≤ M)
    (hq : q.Prime) (hMq : M < q)
    (hd : (factorPartition (f.map (Int.castRingHom (ZMod p)))).count d = 1)
    (hqd : q ∣ d)
    (honly : ∀ e ∈ factorPartition (f.map (Int.castRingHom (ZMod p))),
      q ∣ e → e = d) :
    ∃ τ ∈ Central.image (overQ f), τ ≠ 1 ∧ τ.support.card = d := by
  obtain ⟨σ,hσ,hmerge⟩ := exists_frobenius_merging hm hs hM
  exact exists_small_support_of_merging hσ hmerge hq hMq hd hqd honly

/-- Every possible proper block size is excluded by a modular
factorization certificate. Different block sizes may use different primes. -/
theorem galois_primitive_of_reduction_subsums {f : ℤ[X]} (hm : f.Monic)
    (hi : Irreducible (overQ f))
    (hw : ∀ s r : ℕ, 2 ≤ s → 2 ≤ r → s*r = f.natDegree →
      ∃ (p M : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
        (∀ D ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
          (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D ≤ M) ∧
        (∀ k : ℕ, 0 < k → k < r →
          ∀ u : Multiset ℕ, u ≤ factorPartition (f.map (Int.castRingHom (ZMod p))) →
            u.sum ≠ s*k) ∧
        ∃ d : ℕ, (factorPartition (f.map (Int.castRingHom (ZMod p)))).count d = 1 ∧
          ¬r ∣ d) :
    IsPreprimitive (Central.image (overQ f))
      ((overQ f).rootSet (overQ f).SplittingField) := by
  let : Fact (((overQ f).map (algebraMap ℚ (overQ f).SplittingField)).Splits) :=
    ⟨SplittingField.splits _⟩
  let : IsPretransitive (Central.image (overQ f))
      ((overQ f).rootSet (overQ f).SplittingField) :=
    gal_range_pretransitive (overQ f) hi
  have hcard : Nat.card ((overQ f).rootSet (overQ f).SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree hi.separable (SplittingField.splits _)).trans
      (hm.natDegree_map (Int.castRingHom ℚ))
  apply primitive_of_merging_subsums
  intro s r hs hr hn
  obtain ⟨p,M,hp,hM,hsub,d,hd,hnd⟩ := hw s r hs hr (hn.trans hcard)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ,hσ,hmerge⟩ := exists_frobenius_merging hm hi.separable hM
  exact ⟨σ,hσ,M,_,hmerge,hsub,d,hd,hnd⟩

end TaylorGalois.RandomPolynomial
