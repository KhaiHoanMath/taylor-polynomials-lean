import TaylorGalois.PermutationAnatomyCriterion
import TaylorGalois.RandomGaloisCertificates
import TaylorGalois.RandomPartitionBlockUniform
import TaylorGalois.RandomGaloisBridge

/-!
# The anatomy certificate in the canonical polynomial Galois group

A bounded merging is supplied by a lifted Frobenius of the actual
splitting field. The partition criterion therefore proves the precise
Galois witness used by the Taylor-section frequency classification.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.RandomPolynomial
open Polynomial MulAction UniqueFactorizationMonoid PermutationMerging Tail.ThreeTerm
open scoped Classical

theorem galois_witness_of_reduction_anatomy {f : ℤ[X]} (hm : f.Monic)
    (hi : Irreducible (overQ f)) (hn : 40 ≤ f.natDegree)
    {p M : ℕ} [Fact p.Prime]
    (hM : ∀ D ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D ≤ M)
    (H : AnatomyCertificate (factorPartition (f.map (Int.castRingHom (ZMod p))))
      f.natDegree M) : Means.witness (overQ f) := by
  let : Fact (((overQ f).map (algebraMap ℚ (overQ f).SplittingField)).Splits) :=
    ⟨SplittingField.splits _⟩
  let : IsPretransitive (Central.image (overQ f))
      ((overQ f).rootSet (overQ f).SplittingField) :=
    gal_range_pretransitive (overQ f) hi
  have hdeg : (overQ f).natDegree = f.natDegree := hm.natDegree_map (Int.castRingHom ℚ)
  have hcard : Nat.card ((overQ f).rootSet (overQ f).SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree hi.separable (SplittingField.splits _)).trans hdeg
  obtain ⟨σ,hσ,hmerge⟩ := exists_frobenius_merging hm hi.separable hM
  have hpos : ∀ d ∈ factorPartition (f.map (Int.castRingHom (ZMod p))), 0 < d := by
    intro d hd
    have hz := zero_not_mem_factorPartition
      (map_monic_ne_zero hm (f := Int.castRingHom (ZMod p)))
    exact Nat.pos_of_ne_zero (fun he => hz (he ▸ hd))
  have hsum : (factorPartition (f.map (Int.castRingHom (ZMod p)))).sum ≤
      Nat.card ((overQ f).rootSet (overQ f).SplittingField) := by
    rw [factorPartition_sum (hm.map _),hm.natDegree_map _,hcard]
  have ha := alternating_of_partition_anatomy hσ (by rwa [hcard]) hpos hsum hmerge
    (by rwa [hcard])
  exact (gal_alternating_iff_order_witness (E := (overQ f).SplittingField)
    (overQ f) hi.separable (by omega)).mp ha

/-- The same statement for the exact finite random-polynomial model. -/
theorem monicPolynomial_witness_of_anatomy {L n p M : ℕ} [Fact p.Prime]
    (a : Fin n → Fin L) (hi : Irreducible (monicPolynomial (R := ℚ) a)) (hn : 40 ≤ n)
    (hM : ∀ D ∈ normalizedFactors (monicPolynomial (R := ZMod p) a),
      (normalizedFactors (monicPolynomial (R := ZMod p) a)).count D ≤ M)
    (H : AnatomyCertificate (factorPartition (monicPolynomial (R := ZMod p) a)) n M) :
    Means.witness (monicPolynomial (R := ℚ) a) := by
  have hh := galois_witness_of_reduction_anatomy (monicPolynomial_monic (R := ℤ) a)
    (by simpa only [overQ,map_monicPolynomial] using hi)
    (by simpa only [monicPolynomial_natDegree] using hn)
    (p := p) (M := M)
    (by simpa only [map_monicPolynomial] using hM)
    (by simpa only [map_monicPolynomial,monicPolynomial_natDegree] using H)
  simpa only [overQ,map_monicPolynomial] using hh

end TaylorGalois.RandomPolynomial
