import TaylorGalois.PrescribeCodes

/-!
# Certifying complete lists of algebraic roots

Equality of degree-at-most-d polynomials is certified by evaluation
at d+1 distinct rational points. This also handles repeated roots in
the product of old segments.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset Specialization

def Listed (P : ℚ[X]) (x : Fin P.natDegree → Qbar) : Prop :=
  P.map (algebraMap ℚ Qbar) =
    C (P.leadingCoeff:Qbar) * ∏ i, (X - C (x i))

theorem Listed.root_iff {P : ℚ[X]} {x : Fin P.natDegree → Qbar} (h : Listed P x)
    (hp : P ≠ 0) (z : Qbar) : Root P z ↔ ∃ i, z = x i := by
  have hne : (P.leadingCoeff:Qbar) ≠ 0 := by exact_mod_cast (leadingCoeff_ne_zero.mpr hp)
  rw [Root,h,eval_mul,eval_C,mul_eq_zero,or_iff_right hne,eval_prod,prod_eq_zero_iff]
  simp [sub_eq_zero]

private theorem list_roots (s : Multiset Qbar) :
    ∃ f : ℕ → Qbar, (s.map (fun x => X - C x)).prod =
      ∏ i ∈ range s.card, (X - C (f i)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @cons x s ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨fun i => if i = s.card then x else f i,?_⟩
    rw [Multiset.map_cons,Multiset.prod_cons,hf,Multiset.card_cons,prod_range_succ,mul_comm]
    simp only [if_true]
    exact congrArg (· * (X - C x)) (prod_congr rfl fun i hi => by rw [if_neg (mem_range.mp hi).ne])

theorem exists_listing (P : ℚ[X]) : ∃ x, Listed P x := by
  let f := P.map (algebraMap ℚ Qbar)
  obtain ⟨x,hx⟩ := list_roots f.roots
  have hd : f.roots.card = P.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans
    (natDegree_map _)
  refine ⟨fun i => x i.val,?_⟩
  change f = _
  rw [(IsAlgClosed.splits f).eq_prod_roots,hx,hd,Fin.prod_univ_eq_prod_range
    (fun i => X - C (x i)) P.natDegree]
  rw [show f.leadingCoeff = (P.leadingCoeff:Qbar) from leadingCoeff_map_of_injective
    (algebraMap ℚ Qbar).injective P]

def listingTest (M P : ℚ[X]) (e : Fin P.natDegree → ℚ[X]) :=
  ∀ i : Fin (P.natDegree+1),
    same M (rat (P.eval (i.val:ℚ))) (times (rat P.leadingCoeff)
      (finProduct fun j => minus (rat i.val) (e j)))

instance (M P : ℚ[X]) (e : Fin P.natDegree → ℚ[X]) : Decidable (listingTest M P e) := by
  unfold listingTest
  infer_instance

theorem Model.listingTest_iff {M : ℚ[X]} {α : Qbar} (h : Model M α)
    (P : ℚ[X]) (e : Fin P.natDegree → ℚ[X]) :
    listingTest M P e ↔ Listed P (fun j => aeval α (e j)) := by
  let f := P.map (algebraMap ℚ Qbar)
  let g := C (P.leadingCoeff:Qbar) * ∏ j, (X - C (aeval α (e j)))
  let z : Fin (P.natDegree+1) → Qbar := fun i => algebraMap ℚ Qbar (i.val:ℚ)
  have hz : Function.Injective z :=
    (algebraMap ℚ Qbar).injective.comp (Nat.cast_injective.comp Fin.val_injective)
  have hg : g.natDegree ≤ P.natDegree := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have he : listingTest M P e ↔ ∀ i, f.eval (z i) = g.eval (z i) := by
    unfold listingTest
    refine forall_congr' fun i => ?_
    rw [h.same_iff,rat_eq,aeval_C,← eval₂_at_apply,← eval_map]
    simp only [f,z,g,times_eq,rat_eq,finProduct_eq,minus_eq,map_mul,aeval_C,map_prod,
      map_sub,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
    rfl
  rw [he]
  change _ ↔ f = g
  exact ⟨fun he => eq_of_natDegree_lt_card_of_eval_eq _ _ hz he
    (by rw [Fintype.card_fin];exact Nat.lt_succ_of_le (max_le natDegree_map_le hg)),
    fun he i => by rw [he]⟩

end TaylorGalois.Prescription.Effective
