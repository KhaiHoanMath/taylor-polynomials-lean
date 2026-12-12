import TaylorGalois.PrescribeFactors
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# An elementary simultaneous specialization criterion

A monic integral family with meromorphic, pairwise separating branches
at infinity admits irreducible specializations outside a sparse set,
provided every global polynomial factorization has no intersection.
In particular finitely many such families can be handled at once.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

variable {ι : Type*} {x : ι → ℕ → ℂ} {I J : Finset ι}

theorem integral_lift {P : ℂ[X]} (hP : P.Monic) (hi : IntegralCoeffs P) :
    ∃ p : ℤ[X], p.Monic ∧ p.map (algebraMap ℤ ℂ) = P := by
  have h : P ∈ lifts (algebraMap ℤ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨m,hm⟩ := hi n
    exact ⟨m,by simpa using hm.symm⟩
  obtain ⟨p,rfl⟩ := (mem_lifts P).mp h
  have hf : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  refine ⟨p,hf ?_,rfl⟩
  rw [map_one,← leadingCoeff_map_of_injective hf]
  exact hP

private lemma partition [DecidableEq ι] (x : ι → ℕ → ℂ) (I : Finset ι) (k : ℕ)
    {P Q : ℂ[X]} (hp : P.Monic) (hq : Q.Monic) (he : P * Q = partialProduct x I k) :
    ∃ U V : Finset ι, Disjoint U V ∧ U ∪ V = I ∧
      P = partialProduct x U k ∧ Q = partialProduct x V k := by
  induction I using Finset.induction_on generalizing P Q with
  | empty =>
    have hd := congrArg natDegree he
    rw [natDegree_mul hp.ne_zero hq.ne_zero,partial_degree,card_empty] at hd
    obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp hd
    have hp' := hp.coeff_natDegree
    have hq' := hq.coeff_natDegree
    rw [h₁] at hp'
    rw [h₂] at hq'
    exact ⟨∅,∅,by simp,by simp,by rw [eq_C_of_natDegree_eq_zero h₁,hp']; simp [partialProduct],
      by rw [eq_C_of_natDegree_eq_zero h₂,hq']; simp [partialProduct]⟩
  | @insert i I hi ih =>
    rw [partialProduct,prod_insert hi] at he
    have hr : P.IsRoot (x i k) ∨ Q.IsRoot (x i k) := by
      rw [IsRoot.def,IsRoot.def,← mul_eq_zero,← eval_mul,he,eval_mul,eval_sub,eval_X,eval_C,
        sub_self,zero_mul]
    rcases hr with h|h
    · obtain ⟨R,rfl⟩ := dvd_iff_isRoot.mpr h
      rw [mul_assoc] at he
      obtain ⟨U,V,hd,hu,hr,hq'⟩ := ih ((monic_X_sub_C _).of_mul_monic_left hp) hq
        (mul_left_cancel₀ (monic_X_sub_C _).ne_zero he)
      rw [← hu,mem_union,not_or] at hi
      exact ⟨insert i U,V,disjoint_insert_left.mpr ⟨hi.2,hd⟩,by rw [insert_union,hu],
        by rw [hr,partialProduct,partialProduct,prod_insert hi.1],hq'⟩
    · obtain ⟨R,rfl⟩ := dvd_iff_isRoot.mpr h
      rw [mul_left_comm] at he
      obtain ⟨U,V,hd,hu,hp',hr⟩ := ih hp ((monic_X_sub_C _).of_mul_monic_left hq)
        (mul_left_cancel₀ (monic_X_sub_C _).ne_zero he)
      rw [← hu,mem_union,not_or] at hi
      exact ⟨U,insert i V,disjoint_insert_right.mpr ⟨hi.1,hd⟩,by rw [union_insert,hu],
        hp',by rw [hr,partialProduct,partialProduct,prod_insert hi.2]⟩

/-- A rational irreducible polynomial has this complexification. -/
def IrreducibleOverQ (P : ℂ[X]) : Prop :=
  ∃ p : ℚ[X], Irreducible p ∧ p.map (algebraMap ℚ ℂ) = P

private lemma partition_of_reducible [DecidableEq ι] (k : ℕ) (hI : I.Nonempty)
    (hi : IntegralCoeffs (partialProduct x I k))
    (hr : ¬ IrreducibleOverQ (partialProduct x I k)) :
    ∃ U V : Finset ι, Disjoint U V ∧ U ∪ V = I ∧ U.Nonempty ∧ V.Nonempty ∧
      IntegralCoeffs (partialProduct x U k) ∧ IntegralCoeffs (partialProduct x V k) := by
  obtain ⟨p,hp,he⟩ := integral_lift (P := partialProduct x I k) (monic_prod_X_sub_C (fun i => x i k) I) hi
  have h : ¬ Irreducible p := fun hir => hr ⟨p.map (algebraMap ℤ ℚ),
    hp.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp hir,by
      rw [Polynomial.map_map,← IsScalarTower.algebraMap_eq,he]⟩
  have hd := hp.natDegree_map (algebraMap ℤ ℂ)
  rw [he,partial_degree] at hd
  have hn : p ≠ 1 := by
    intro h
    rw [h,natDegree_one] at hd
    exact (card_pos.mpr hI).ne' hd
  rw [hp.irreducible_iff_natDegree',and_iff_right hn] at h
  push Not at h
  obtain ⟨a,b,ha,hb,hp',hd'⟩ := h
  rw [mem_Ioc] at hd'
  rw [← hp',natDegree_mul ha.ne_zero hb.ne_zero] at hd'
  rw [← hp',Polynomial.map_mul] at he
  obtain ⟨U,V,huv,huv',hu,hv⟩ := partition x I k (ha.map _) (hb.map _) he
  refine ⟨U,V,huv,huv',card_pos.mp ?_,card_pos.mp ?_,?_,?_⟩
  · rw [← partial_degree x U k,← hu,ha.natDegree_map]; omega
  · rw [← partial_degree x V k,← hv,hb.natDegree_map]; omega
  · rw [← hu]
    exact fun i => ⟨_,coeff_map _ _⟩
  · rw [← hv]
    exact fun i => ⟨_,coeff_map _ _⟩

/-- Every factorization valid for sufficiently large parameters has
no finite intersection. Smooth families satisfy this condition. -/
def NoIntersection (F : ℕ → ℂ[X]) : Prop :=
  ∀ A B : ℂ[X][X], (∀ᶠ k : ℕ in atTop, atParam A k * atParam B k = F k) →
    ∀ t y : ℂ, (atParam A t).eval y = 0 → (atParam B t).eval y ≠ 0

theorem sparse_reducible (hI : I.Nonempty)
    (hx : ∀ i ∈ I, Branch (x i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Tendsto (fun k => ‖x i k - x j k‖) atTop atTop)
    (hi : ∀ᶠ k in atTop, IntegralCoeffs (partialProduct x I k))
    (hs : NoIntersection (partialProduct x I)) :
    Sparse (fun k => ¬ IrreducibleOverQ (partialProduct x I k)) := by
  classical
  let bad (U V : Finset ι) (k : ℕ) := Disjoint U V ∧ U ∪ V = I ∧ U.Nonempty ∧ V.Nonempty ∧
    IntegralCoeffs (partialProduct x U k) ∧ IntegralCoeffs (partialProduct x V k)
  have hb : Sparse (fun k => ∃ U ∈ I.powerset, ∃ V ∈ I.powerset, bad U V k) := by
    refine sparse_union _ _ fun U hu => sparse_union _ _ fun V hv => ?_
    by_contra h
    obtain ⟨k,huv,huv',hu',hv',_⟩ := (frequent_of_not_sparse h).exists
    have hU := mem_powerset.mp hu
    have hV := mem_powerset.mp hv
    obtain ⟨A,hA,h₁⟩ := lift_factor (fun i hi => hx i (hU hi)) h
      (Eventually.of_forall (fun _ h => h.2.2.2.2.1))
    obtain ⟨B,hB,h₂⟩ := lift_factor (fun i hi => hx i (hV hi)) h
      (Eventually.of_forall (fun _ h => h.2.2.2.2.2))
    obtain ⟨t,y,ht,hy⟩ := factors_intersect hA hB hu' hv' h₁ h₂
      (fun i hi j hj => hd i (hU hi) j (hV hj) (fun e => disjoint_left.mp huv hi (e ▸ hj)))
    refine hs A B ?_ t y ht hy
    filter_upwards [h₁,h₂] with k h₁ h₂
    rw [h₁,h₂,← huv',partialProduct,partialProduct,partialProduct,prod_union huv]
  have hi' : Sparse (fun k => ¬ IntegralCoeffs (partialProduct x I k)) :=
    sparse_of_eventually (by simpa using hi)
  refine (hi'.union hb).mono fun k hk => or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨U,V,h₁,h₂,h₃⟩ := partition_of_reducible k hI (not_not.mp h) hk
  exact ⟨U,mem_powerset.mpr (h₂ ▸ subset_union_left),V,
    mem_powerset.mpr (h₂ ▸ subset_union_right),h₁,h₂,h₃⟩

end TaylorGalois.Prescription.Specialization
