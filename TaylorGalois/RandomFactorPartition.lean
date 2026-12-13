import TaylorGalois.RandomFrobeniusPeriod
import TaylorGalois.FactorPartitionMerging
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The Frobenius-period multiset of a factorization

All irreducible factors are retained with multiplicity. Each irreducible
factor of degree `d` contributes `d` roots of Frobenius period `d`, even
when the original polynomial has repeated factors.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open PermutationMerging
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
  [Algebra (ZMod p) k]

/-- The full multiset of irreducible-factor degrees, counting repetition. -/
def factorPartition (f : (ZMod p)[X]) : Multiset ℕ :=
  (normalizedFactors f).map Polynomial.natDegree

theorem zero_not_mem_factorPartition {f : (ZMod p)[X]} (hf : f ≠ 0) :
    0 ∉ factorPartition f := by
  rintro h
  obtain ⟨D,hD,hdeg⟩ := Multiset.mem_map.mp h
  have hi := (Polynomial.mem_normalizedFactors_iff hf).mp hD
  exact hi.1.natDegree_pos.ne' hdeg

theorem irreducible_roots_frobenius_periods {D : (ZMod p)[X]}
    (hi : Irreducible D) (hs : (D.map (algebraMap (ZMod p) k)).Splits) :
    ((D.map (algebraMap (ZMod p) k)).roots.map
      (Function.minimalPeriod (fun y : k => y^p))) =
      Multiset.replicate D.natDegree D.natDegree := by
  have hcard : (D.map (algebraMap (ZMod p) k)).roots.card = D.natDegree := by
    rw [←hs.natDegree_eq_card_roots,natDegree_map]
  calc
    _ = (D.map (algebraMap (ZMod p) k)).roots.map (fun _ => D.natDegree) := by
      apply Multiset.map_congr rfl
      intro y hy
      apply frobenius_period_irreducible hi
      exact (mem_roots_map hi.ne_zero).mp hy
    _ = _ := by rw [Multiset.map_const',hcard]

theorem roots_map_eq_factor_bind {f : (ZMod p)[X]} (hm : f.Monic) :
    (f.map (algebraMap (ZMod p) k)).roots =
      (normalizedFactors f).bind (fun D => (D.map (algebraMap (ZMod p) k)).roots) := by
  have he : (normalizedFactors f).prod = f :=
    (prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have hn : (0 : k[X]) ∉
      (normalizedFactors f).map (Polynomial.map (algebraMap (ZMod p) k)) := by
    intro h
    obtain ⟨D,hD,hDz⟩ := Multiset.mem_map.mp h
    exact (map_monic_ne_zero ((Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hD).2.1) hDz
  calc
    _ = (((normalizedFactors f).map
        (Polynomial.map (algebraMap (ZMod p) k))).prod.roots) := by
      rw [←Polynomial.map_multiset_prod,he]
    _ = _ := by rw [roots_multiset_prod _ hn,Multiset.bind_map]

theorem roots_frobenius_factorPartition {f : (ZMod p)[X]} (hm : f.Monic)
    (hs : (f.map (algebraMap (ZMod p) k)).Splits) :
    ((f.map (algebraMap (ZMod p) k)).roots.map
      (Function.minimalPeriod (fun y : k => y^p))) =
      expandParts (factorPartition f) := by
  rw [roots_map_eq_factor_bind hm,Multiset.map_bind,
    factorPartition,expandParts,Multiset.bind_map]
  apply Multiset.bind_congr
  intro D hD
  obtain ⟨hi,hmD,hd⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hD
  exact irreducible_roots_frobenius_periods hi
    (hs.of_dvd (map_monic_ne_zero hm) (map_dvd (algebraMap (ZMod p) k) hd))

/-- The multiplicity of a root after extension is exactly the multiplicity
of its unique monic irreducible factor over the prime field. -/
theorem rootMultiplicity_eq_factor_count {f D : (ZMod p)[X]} (hm : f.Monic)
    (hD : D ∈ normalizedFactors f) {y : k}
    (hy : aeval y D = 0) :
    (f.map (algebraMap (ZMod p) k)).rootMultiplicity y =
      (normalizedFactors f).count D := by
  obtain ⟨hi,hmD,hd⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hD
  have heach (E : (ZMod p)[X]) (hE : E ∈ normalizedFactors f) :
      ((E.map (algebraMap (ZMod p) k)).roots).count y =
        if E = D then 1 else 0 := by
    obtain ⟨hiE,hmE,hdE⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hE
    by_cases he : E = D
    · subst E
      rw [if_pos rfl]
      exact Multiset.count_eq_one_of_mem
        (nodup_roots (PerfectField.separable_of_irreducible hi).map)
        ((mem_roots_map hi.ne_zero).mpr hy)
    · rw [if_neg he]
      apply Multiset.count_eq_zero.mpr
      intro hyE
      have heq := (minpoly.eq_of_irreducible_of_monic hiE
        ((mem_roots_map hiE.ne_zero).mp hyE) hmE).trans
        (minpoly.eq_of_irreducible_of_monic hi hy hmD).symm
      exact he heq
  rw [←count_roots,roots_map_eq_factor_bind hm,Multiset.count_bind]
  calc
    _ = ((normalizedFactors f).map (fun E => if E = D then 1 else 0)).sum := by
      congr 1
      exact Multiset.map_congr rfl heach
    _ = (normalizedFactors f).count D := by
      generalize normalizedFactors f = s
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons E s ih => by_cases h : E = D <;> simp [h,Ne.symm,ih,Nat.add_comm]

theorem rootMultiplicity_le_factor_counts {f : (ZMod p)[X]} (hm : f.Monic)
    {M : ℕ} (hM : ∀ D ∈ normalizedFactors f, (normalizedFactors f).count D ≤ M)
    (y : k) : (f.map (algebraMap (ZMod p) k)).rootMultiplicity y ≤ M := by
  by_cases hy : y ∈ (f.map (algebraMap (ZMod p) k)).roots
  · rw [roots_map_eq_factor_bind hm,Multiset.mem_bind] at hy
    obtain ⟨D,hD,hy⟩ := hy
    have hi := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hD
    rw [rootMultiplicity_eq_factor_count hm hD ((mem_roots_map hi.1.ne_zero).mp hy)]
    exact hM D hD
  · rw [←count_roots,Multiset.count_eq_zero.mpr hy]
    exact Nat.zero_le _

end TaylorGalois.RandomPolynomial
