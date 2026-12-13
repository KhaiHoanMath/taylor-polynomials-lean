import TaylorGalois.FactorPartitionMergingArithmetic
import TaylorGalois.Commutator

/-!
# A prime isolated in one part produces a small-support group element

If exactly one cycle length is divisible by a prime, raising the
permutation to the product of all other cycle lengths kills all other
cycles and preserves the support of that cycle. Bounded merging
preserves this situation when the prime exceeds the merging bound.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Equiv Equiv.Perm Multiset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem prime_not_dvd_prod {p : ℕ} (hp : p.Prime) (s : Multiset ℕ)
    (hs : ∀ d ∈ s, ¬p ∣ d) : ¬p ∣ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @cons a s ih =>
    rw [Multiset.prod_cons]
    exact fun h => (hp.dvd_mul.mp h).elim (hs a (mem_cons_self _ _))
      (ih (fun d hd => hs d (mem_cons_of_mem hd)))

theorem exists_power_support_of_unique_prime_part (σ : Perm α) {p d : ℕ}
    (hp : p.Prime) (hpd : p ∣ d)
    (hf : σ.partition.parts.filter (fun k => p ∣ k) = {d}) :
    ∃ m : ℕ, σ^m ≠ 1 ∧ (σ^m).support.card = d := by
  have hct : σ.cycleType.filter (fun k => p ∣ k) = {d} := by
    have hones : (replicate (Fintype.card α - σ.support.card) 1).filter
        (fun k => p ∣ k) = 0 := by
      apply filter_eq_nil.mpr
      intro k hk
      have hk1 : k = 1 := (mem_replicate.mp hk).2
      simpa only [hk1] using hp.not_dvd_one
    simpa only [Perm.parts_partition,filter_add,hones,add_zero] using hf
  have hd : d ∈ σ.cycleType :=
    mem_of_mem_filter (hct.symm ▸ mem_singleton_self d)
  obtain ⟨c,v,rfl,hdv,hc,hcard⟩ := mem_cycleType_iff.mp hd
  have hz : v.cycleType.filter (fun k => p ∣ k) = 0 := by
    rw [hdv.cycleType_mul,hc.cycleType,hcard,filter_add] at hct
    simpa only [filter_singleton,if_pos hpd,add_eq_left] using hct
  let m := v.cycleType.prod
  have hpM : ¬p ∣ m := prime_not_dvd_prod hp _ (filter_eq_nil.mp hz)
  have hv : v^m = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [←v.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr (fun k hk => Multiset.dvd_prod hk)
  have hcM : ¬orderOf c ∣ m := by
    rw [hc.orderOf,hcard]
    exact fun h => hpM (hpd.trans h)
  have hsupp : (c^m).support = c.support := hc.support_pow_eq_iff.mpr hcM
  have hne : c^m ≠ 1 := fun h => hcM (orderOf_dvd_of_pow_eq_one h)
  refine ⟨m,?_,?_⟩
  · rwa [hdv.commute.mul_pow,hv,mul_one]
  · rw [hdv.commute.mul_pow,hv,mul_one,hsupp,hcard]

theorem exists_small_support_of_merging {G : Subgroup (Perm α)} {σ : Perm α}
    (hσ : σ ∈ G) {M p d : ℕ} {source : Multiset ℕ}
    (hm : IsMerging M source σ.partition.parts) (hp : p.Prime) (hMp : M < p)
    (hd : source.count d = 1) (hpd : p ∣ d)
    (honly : ∀ e ∈ source, p ∣ e → e = d) :
    ∃ τ ∈ G, τ ≠ 1 ∧ τ.support.card = d := by
  obtain ⟨m,hne,hcard⟩ := exists_power_support_of_unique_prime_part σ hp hpd
    (hm.unique_prime_part hp hMp hd hpd honly)
  exact ⟨σ^m,G.pow_mem hσ m,hne,hcard⟩

/-- The checked doubly transitive small-support theorem applies to the
actual merged partition. No assertion of double transitivity is implicit. -/
theorem alternating_of_merging_isolated_prime {G : Subgroup (Perm α)}
    (h₂ : MulAction.IsMultiplyPretransitive G α 2) (hn : 40 ≤ Nat.card α)
    {σ : Perm α} (hσ : σ ∈ G) {M p d : ℕ} {source : Multiset ℕ}
    (hm : IsMerging M source σ.partition.parts) (hp : p.Prime) (hMp : M < p)
    (hd : source.count d = 1) (hpd : p ∣ d)
    (honly : ∀ e ∈ source, p ∣ e → e = d) (hsmall : 4*d ≤ Nat.card α) :
    alternatingGroup α ≤ G := by
  obtain ⟨τ,hτ,hne,hcard⟩ := exists_small_support_of_merging hσ hm hp hMp hd hpd honly
  exact alternating_of_small_support h₂ hn hτ hne (by rwa [hcard])

end TaylorGalois.PermutationMerging
