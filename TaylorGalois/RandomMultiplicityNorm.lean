import TaylorGalois.RandomSmoothEuler
import TaylorGalois.RandomMultiplicityWitness

/-!
# Reciprocal weights at fixed prime multiplicity

Ordering the prime factors embeds distinct monic polynomials with t prime
factors into ordered t-tuples of permitted primes.  Consequently their
total degree weight is at most the t-th power of the prime-weight sum.
Applied to reciprocal squared norms, this gives a geometric main term
for square-divisor witnesses.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

variable {K : Type*} [Field K]

theorem exists_prime_sequence (s : Finset K[X]) {D : K[X]}
    (hD : D.Monic) (hs : factorPart (fun P => P ∈ s) D = D) {t : ℕ}
    (ht : primeMultiplicity D = t) :
    ∃ v : Fin t → s, (∏ i, (v i).val) = D := by
  let l := (normalizedFactors D).toList
  have hlen : l.length = t := by
    simpa only [l, Multiset.length_toList, primeMultiplicity] using ht
  clear ht
  subst t
  let v : Fin l.length → s := fun i => ⟨l[i.val], by
    apply (factorPart_eq_self_iff (fun P => P ∈ s) hD).mp hs
    have hi : l[i.val] ∈ l := List.getElem_mem _
    simpa only [l, Multiset.mem_toList] using hi⟩
  refine ⟨v, ?_⟩
  change (∏ i : Fin l.length, l[i.val]) = D
  rw [Fin.prod_univ_getElem]
  have hh := monic_prod_normalizedFactors K hD
  simpa only [l, ← Multiset.prod_coe, Multiset.coe_toList] using hh

variable (K) [Fintype K]

abbrev MultiplicityMonic (s : Finset K[X]) (m t : ℕ) :=
  {D : SmoothMonic K s m // primeMultiplicity D.val.2.val = t}

instance (priority := 1100) multiplicityMonicFintype (s : Finset K[X]) (m t : ℕ) :
    Fintype (MultiplicityMonic K s m t) :=
  @Subtype.fintype (SmoothMonic K s m) (fun D => primeMultiplicity D.val.2.val = t)
    (Classical.decPred _) inferInstance

def smoothPrimeSequence (s : Finset K[X]) (m t : ℕ)
    (D : MultiplicityMonic K s m t) : Fin t → s :=
  (exists_prime_sequence s D.val.val.2.property.1 D.val.property D.property).choose

omit [Fintype K] in
theorem smoothPrimeSequence_prod (s : Finset K[X]) (m t : ℕ)
    (D : MultiplicityMonic K s m t) :
    (∏ i, (smoothPrimeSequence K s m t D i).val) = D.val.val.2.val :=
  (exists_prime_sequence s D.val.val.2.property.1 D.val.property D.property).choose_spec

omit [Fintype K] in
theorem smoothPrimeSequence_injective (s : Finset K[X]) (m t : ℕ) :
    Function.Injective (smoothPrimeSequence K s m t) := by
  intro D E h
  apply Subtype.ext
  apply Subtype.ext
  apply boundedMonic_val_injective K m
  change D.val.val.2.val = E.val.val.2.val
  rw [← smoothPrimeSequence_prod K s m t D, ← smoothPrimeSequence_prod K s m t E, h]

omit [Fintype K] in
theorem smoothPrimeSequence_weight (s : Finset K[X]) (hs : ∀ P ∈ s, P.Monic)
    (m t : ℕ) (D : MultiplicityMonic K s m t) (r : ℝ) :
    r^D.val.val.2.val.natDegree =
      ∏ i, r^(smoothPrimeSequence K s m t D i).val.natDegree := by
  have hd := congrArg natDegree (smoothPrimeSequence_prod K s m t D)
  rw [natDegree_prod_of_monic _ _ (fun i _ => hs _ (smoothPrimeSequence K s m t D i).property)] at hd
  rw [← hd, prod_pow_eq_pow_sum]

theorem sum_fixedMultiplicity_weight_le (s : Finset K[X])
    (hs : ∀ P ∈ s, P.Monic) (m t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ D : MultiplicityMonic K s m t, r^D.val.val.2.val.natDegree) ≤
      (∑ P ∈ s, r^P.natDegree)^t := by
  let W : (Fin t → s) → ℝ := fun v => ∏ i, r^(v i).val.natDegree
  have hW (v : Fin t → s) : 0 ≤ W v := prod_nonneg (fun i _ => pow_nonneg hr _)
  have he := smoothPrimeSequence_injective K s m t
  calc
    _ = ∑ D : MultiplicityMonic K s m t, W (smoothPrimeSequence K s m t D) :=
      sum_congr rfl (fun D _ => smoothPrimeSequence_weight K s hs m t D r)
    _ = ∑ v ∈ univ.image (smoothPrimeSequence K s m t), W v := by
      rw [sum_image (fun D _ E _ h => he h)]
    _ ≤ ∑ v : Fin t → s, W v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hW v)
    _ = ∏ _i : Fin t, ∑ P : s, r^P.val.natDegree := by
      dsimp only [W]
      exact (Fintype.prod_sum (fun (_i : Fin t) (P : s) => r^P.val.natDegree)).symm
    _ = (∑ P : s, r^P.val.natDegree)^t := by simp only [prod_const, card_univ, Fintype.card_fin]
    _ = _ := congrArg (fun x : ℝ => x^t)
      (sum_coe_sort s (fun P : K[X] => r^P.natDegree))

end TaylorGalois.RandomPolynomial
