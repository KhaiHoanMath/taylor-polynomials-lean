import TaylorGalois.RandomGaloisCertificates
import TaylorGalois.PermutationJordan

/-!
# Primitive Galois certificates from isolated prime factor degrees

When the isolated factor degree is itself prime, the merged Frobenius
partition yields a genuine prime cycle. Jordan's theorem then applies to
a primitive group, without requiring double transitivity or a primitive
minimum-degree theorem. Reductions with repeated factors are still allowed.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace TaylorGalois.PermutationMerging
open Equiv Equiv.Perm Multiset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An isolated prime part can be extracted as a single prime cycle, rather
than merely as a nonidentity permutation with the same support size. -/
theorem exists_prime_cycle_power_of_unique_part (σ : Perm α) {p : ℕ}
    (hp : p.Prime)
    (hf : σ.partition.parts.filter (fun k => p ∣ k) = {p}) :
    ∃ m : ℕ, (σ^m).IsCycle ∧ (σ^m).support.card = p := by
  have hct : σ.cycleType.filter (fun k => p ∣ k) = {p} := by
    have hones : (replicate (Fintype.card α - σ.support.card) 1).filter
        (fun k => p ∣ k) = 0 := by
      apply filter_eq_nil.mpr
      intro k hk
      have hk1 : k = 1 := (mem_replicate.mp hk).2
      simpa only [hk1] using hp.not_dvd_one
    simpa only [Perm.parts_partition, filter_add, hones, add_zero] using hf
  have hpct : p ∈ σ.cycleType :=
    mem_of_mem_filter (hct.symm ▸ mem_singleton_self p)
  obtain ⟨c, v, rfl, hdv, hc, hcard⟩ := mem_cycleType_iff.mp hpct
  have hz : v.cycleType.filter (fun k => p ∣ k) = 0 := by
    rw [hdv.cycleType_mul, hc.cycleType, hcard, filter_add] at hct
    simpa only [filter_singleton, if_pos (dvd_refl p), add_eq_left] using hct
  have hprod (s : Multiset ℕ) (hs : ∀ d ∈ s, ¬p ∣ d) : ¬p ∣ s.prod := by
    induction s using Multiset.induction_on with
    | empty => simpa using hp.not_dvd_one
    | @cons a s ih =>
      rw [Multiset.prod_cons]
      exact fun h => (hp.dvd_mul.mp h).elim (hs a (mem_cons_self _ _))
        (ih (fun d hd => hs d (mem_cons_of_mem hd)))
  let m := v.cycleType.prod
  have hpm : ¬p ∣ m := hprod _ (filter_eq_nil.mp hz)
  have hv : v^m = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← v.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr (fun k hk => Multiset.dvd_prod hk)
  have hcm : (c^m).IsCycle := by
    apply hc.pow_iff.mpr
    rw [hc.orderOf, hcard]
    exact (hp.coprime_iff_not_dvd.mpr hpm).symm
  have hsupp : (c^m).support = c.support := hc.support_pow_eq_iff.mpr (by
    rw [hc.orderOf, hcard]
    exact hpm)
  refine ⟨m, ?_, ?_⟩
  · rwa [hdv.commute.mul_pow, hv, mul_one]
  · rw [hdv.commute.mul_pow, hv, mul_one, hsupp, hcard]

theorem exists_prime_cycle_of_merging {G : Subgroup (Perm α)} {σ : Perm α}
    (hσ : σ ∈ G) {M p : ℕ} {source : Multiset ℕ}
    (hm : IsMerging M source σ.partition.parts) (hp : p.Prime) (hMp : M < p)
    (hd : source.count p = 1)
    (honly : ∀ e ∈ source, p ∣ e → e = p) :
    ∃ τ ∈ G, τ.IsCycle ∧ τ.support.card = p := by
  obtain ⟨m, hc, hcard⟩ := exists_prime_cycle_power_of_unique_part σ hp
    (hm.unique_prime_part hp hMp hd (dvd_refl p) honly)
  exact ⟨σ^m, G.pow_mem hσ m, hc, hcard⟩

/-- A primitive group with an isolated prime factor degree contains the
alternating group whenever at least three letters remain fixed. -/
theorem alternating_of_primitive_merging_prime_degree {G : Subgroup (Perm α)}
    (hG : MulAction.IsPreprimitive G α) {σ : Perm α} (hσ : σ ∈ G)
    {M p : ℕ} {source : Multiset ℕ}
    (hm : IsMerging M source σ.partition.parts) (hp : p.Prime) (hMp : M < p)
    (hd : source.count p = 1)
    (honly : ∀ e ∈ source, p ∣ e → e = p) (hfix : p + 3 ≤ Nat.card α) :
    alternatingGroup α ≤ G := by
  obtain ⟨τ, hτ, hc, hcard⟩ := exists_prime_cycle_of_merging hσ hm hp hMp hd honly
  exact alternating_of_prime_cycle hG hτ hc (hcard.symm ▸ hp) (by rwa [hcard])

end TaylorGalois.PermutationMerging

namespace TaylorGalois.RandomPolynomial
open Polynomial UniqueFactorizationMonoid PermutationMerging
open Tail.ThreeTerm MulAction Equiv.Perm
open scoped Classical

/-- A full modular certificate for alternating containment in a primitive
Galois action. Neither squarefreeness of the reduction nor double
transitivity of the characteristic-zero action is required. -/
theorem galois_alternating_of_primitive_prime_reduction {f : ℤ[X]} (hm : f.Monic)
    (hs : (overQ f).Separable)
    (hG : IsPreprimitive (Central.image (overQ f))
      ((overQ f).rootSet (overQ f).SplittingField))
    {p : ℕ} [Fact p.Prime] {M q : ℕ}
    (hM : ∀ D ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D ≤ M)
    (hq : q.Prime) (hMq : M < q)
    (hd : (factorPartition (f.map (Int.castRingHom (ZMod p)))).count q = 1)
    (honly : ∀ e ∈ factorPartition (f.map (Int.castRingHom (ZMod p))),
      q ∣ e → e = q) (hfix : q + 3 ≤ f.natDegree) :
    alternatingGroup ((overQ f).rootSet (overQ f).SplittingField) ≤
      Central.image (overQ f) := by
  obtain ⟨σ, hσ, hmerge⟩ := exists_frobenius_merging hm hs hM
  have hcard : Nat.card ((overQ f).rootSet (overQ f).SplittingField) = f.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree hs (SplittingField.splits _)).trans
      (hm.natDegree_map (Int.castRingHom ℚ))
  apply alternating_of_primitive_merging_prime_degree hG hσ hmerge hq hMq hd honly
  rwa [hcard]

/-- Combining modular block obstructions with one isolated prime degree
gives an alternating-containment certificate entirely in terms of the
integer polynomial and its actual reductions. -/
theorem galois_alternating_of_reduction_certificates {f : ℤ[X]} (hm : f.Monic)
    (hi : Irreducible (overQ f))
    (hw : ∀ s r : ℕ, 2 ≤ s → 2 ≤ r → s*r = f.natDegree →
      ∃ (p M : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩;
        (∀ D ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
          (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D ≤ M) ∧
        (∀ k : ℕ, 0 < k → k < r →
          ∀ u : Multiset ℕ, u ≤ factorPartition (f.map (Int.castRingHom (ZMod p))) →
            u.sum ≠ s*k) ∧
        ∃ d : ℕ, (factorPartition (f.map (Int.castRingHom (ZMod p)))).count d = 1 ∧
          ¬r ∣ d)
    {p : ℕ} [Fact p.Prime] {M q : ℕ}
    (hM : ∀ D ∈ normalizedFactors (f.map (Int.castRingHom (ZMod p))),
      (normalizedFactors (f.map (Int.castRingHom (ZMod p)))).count D ≤ M)
    (hq : q.Prime) (hMq : M < q)
    (hd : (factorPartition (f.map (Int.castRingHom (ZMod p)))).count q = 1)
    (honly : ∀ e ∈ factorPartition (f.map (Int.castRingHom (ZMod p))),
      q ∣ e → e = q) (hfix : q + 3 ≤ f.natDegree) :
    alternatingGroup ((overQ f).rootSet (overQ f).SplittingField) ≤
      Central.image (overQ f) :=
  galois_alternating_of_primitive_prime_reduction hm hi.separable
    (galois_primitive_of_reduction_subsums hm hi hw) hM hq hMq hd honly hfix

end TaylorGalois.RandomPolynomial
