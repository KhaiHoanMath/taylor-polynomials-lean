import TaylorGalois.PrescribeMorsePoly

/-!
# Finite labels for simultaneous Morse conditions

At a positive coefficient stage the old polynomials and the derivatives
of the next polynomials have the specified degrees. Distinct lists of
that length exhaust all their roots and certify simplicity. The labels
can be taken in the algebraic closure of the rationals since all these
polynomials have rational coefficients.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Specialization TaylorGalois.Hutchinson.Morse
open scoped Classical

private theorem enumerate_roots {P : ℚ[X]} {g : ℂ[X]}
    (hmap : P.map (algebraMap ℚ ℂ) = g) {n : ℕ} (hn : 0 < n)
    (hd : g.natDegree = n) (hc : g.roots.toFinset.card = n) :
    ∃ x : Fin n → Qbar, (∀ j, Root P (x j)) ∧ Function.Injective x := by
  have hne : P ≠ 0 := by
    intro h
    have : g = 0 := hmap.symm.trans (by rw [h, Polynomial.map_zero])
    exact ne_zero_of_natDegree_gt (hn.trans_eq hd.symm) this
  let e : Fin n ≃ ↥g.roots.toFinset :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hc)).symm
  have he (j : Fin n) : aeval (e j).val P = 0 := by
    rw [← eval_map_algebraMap, hmap]
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e j).property)
  let x (j : Fin n) : Qbar :=
    ⟨(e j).val, mem_algebraicClosure_iff.mpr ⟨P, hne, he j⟩⟩
  refine ⟨x, ?_, ?_⟩
  · intro j
    rw [Root, eval_map_algebraMap]
    apply inc.injective
    change inc (aeval (x j) P) = inc 0
    rw [← aeval_algHom_apply inc, map_zero]
    exact he j
  · intro j k h
    exact e.injective (Subtype.ext (congrArg inc h))

private theorem labels_complete {g : ℂ[X]} {n : ℕ} (hn : 0 < n) (hd : g.natDegree = n)
    {x : Fin n → Qbar} (hr : ∀ j, g.IsRoot (inc (x j))) (hi : Function.Injective x) :
    g.roots.Nodup ∧ ∀ z, g.IsRoot z → ∃ j, inc (x j) = z := by
  have hne : g ≠ 0 := ne_zero_of_natDegree_gt (hn.trans_eq hd.symm)
  have hc : g.roots.card = n := (IsAlgClosed.splits g).natDegree_eq_card_roots.symm.trans hd
  let S := Finset.univ.image (fun j => inc (x j))
  have hS : S.card = n := by
    have hinj : Function.Injective (fun j => inc (x j)) := inc.injective.comp hi
    unfold S
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have he : S = g.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS, ← hc]; exact Multiset.toFinset_card_le _)
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hr j))
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [← he, hS, hc]), ?_⟩
  intro z hz
  have hm : z ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hz)
  rw [← he] at hm
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨j,rfl⟩

variable {d : ℕ} {a : ℕ → ℚ} {i : Fin d} {z : Qbar}

private theorem old_root (h : Root (oldPoly a d i) z) :
    (old a d i + C (a d : ℂ)).IsRoot (inc z) := by
  rw [← map_oldPoly]
  exact root_complex h

private theorem critical_root (h : Root (nextPoly a d i).derivative z) :
    (nextRow a d i).derivative.IsRoot (inc z) := by
  rw [← map_nextPoly, derivative_map]
  exact root_complex h

private theorem eval_next (a : ℕ → ℚ) (i : Fin d) (z : Qbar) :
    inc (aeval z (nextPoly a d i)) = (nextRow a d i).eval (inc z) := by
  rw [← aeval_algHom_apply, ← eval_map_algebraMap, map_nextPoly]

private theorem old_degree (ha : ∀ i ≤ d, 0 < a i) (i : Fin d) :
    (old a d i + C (a d : ℂ)).natDegree = d-i.val := by
  rw [natDegree_add_C, old, reversal_degree (ha i.val i.isLt.le).ne']

private theorem next_degree (ha : ∀ i ≤ d, 0 < a i) (i : Fin d) :
    (nextRow a d i).natDegree = d-i.val+1 := by
  rw [nextRow, reversal_degree (ha i.val i.isLt.le).ne']
  omega

private theorem critical_degree (ha : ∀ i ≤ d, 0 < a i) (i : Fin d) :
    (nextRow a d i).derivative.natDegree = d-i.val := by
  rw [natDegree_derivative, next_degree ha]
  omega

private theorem labels_of_stage (ha : ∀ i ≤ d, 0 < a i) (hs : Stage d a) :
    ∃ x y : Labels d, MorseLabels a d x y := by
  obtain ⟨hreg,hm,hd⟩ := hs
  have hx (i : Fin d) : ∃ x : Fin (d-i.val) → Qbar,
      (∀ j, Root (oldPoly a d i) (x j)) ∧ Function.Injective x := by
    refine enumerate_roots (map_oldPoly a d i) (by omega) (old_degree ha i) ?_
    have h : SimpleZeros (old a d i + C (a d : ℂ)) := hreg.1 i
    exact h.card.trans (old_degree ha i)
  have hy (i : Fin d) : ∃ y : Fin (d-i.val) → Qbar,
      (∀ j, Root (nextPoly a d i).derivative (y j)) ∧ Function.Injective y := by
    have hmap : (nextPoly a d i).derivative.map (algebraMap ℚ ℂ) =
        (nextRow a d i).derivative := by rw [← derivative_map, map_nextPoly]
    refine enumerate_roots hmap (by omega) (critical_degree ha i) ?_
    rw [Multiset.toFinset_card_of_nodup (hm i).distinct, (hm i).count, next_degree ha]
    omega
  choose x hx hxi using hx
  choose y hy hyi using hy
  refine ⟨x,y,⟨hx,?_⟩,hy,?_⟩
  · intro i j k l he
    have hik : i = k := hreg.2 i k _ (old_root (hx i j)) (by rw [he]; exact old_root (hx k l))
    subst k
    exact ⟨rfl,congrArg Fin.val (hxi i he)⟩
  · intro i j k l he
    have he' := congrArg inc he
    rw [eval_next, eval_next] at he'
    have hik : i = k := by
      by_contra hn
      exact (Set.disjoint_left.mp (hd hn)) ⟨_,critical_root (hy i j),he'⟩
        ⟨_,critical_root (hy k l),rfl⟩
    subst k
    have h := (hm i).inj _ _ (critical_root (hy i j)) (critical_root (hy i l)) he'
    exact ⟨rfl,congrArg Fin.val (hyi i (inc.injective h))⟩

private theorem stage_of_labels (ha : ∀ i ≤ d, 0 < a i) {x y : Labels d}
    (h : MorseLabels a d x y) : Stage d a := by
  obtain ⟨⟨hx,hxi⟩,hy,hyi⟩ := h
  have ho (i : Fin d) := labels_complete (by omega : 0 < d-i.val) (old_degree ha i)
    (x := x i) (fun j => old_root (hx i j))
    (fun j k he => Fin.ext (hxi i j i k he).2)
  have hc (i : Fin d) := labels_complete (by omega : 0 < d-i.val) (critical_degree ha i)
    (x := y i) (fun j => critical_root (hy i j))
    (fun j k he => Fin.ext (hyi i j i k (by rw [he])).2)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i z hz hd
    have hne : old a d i + C (a d : ℂ) ≠ 0 :=
      ne_zero_of_natDegree_gt (by rw [old_degree ha]; omega : 0 < _)
    have hm := (Multiset.nodup_iff_count_le_one.mp (ho i).1 z)
    rw [count_roots] at hm
    exact hm.not_gt ((one_lt_rootMultiplicity_iff_isRoot hne).mpr ⟨hz,hd⟩)
  · intro i k z hz hz'
    obtain ⟨j,hj⟩ := (ho i).2 z hz
    obtain ⟨l,hl⟩ := (ho k).2 z hz'
    exact (hxi i j k l (inc.injective (hj.trans hl.symm))).1
  · intro i
    refine ⟨by rw [next_degree ha]; omega, ?_, (hc i).1, ?_⟩
    · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_derivative]
    · intro z w hz hw he
      obtain ⟨j,rfl⟩ := (hc i).2 z hz
      obtain ⟨l,rfl⟩ := (hc i).2 w hw
      rw [← eval_next, ← eval_next] at he
      have hjl : j = l := Fin.ext (hyi i j i l (inc.injective he)).2
      rw [hjl]
  · intro i k hik
    apply Set.disjoint_left.mpr
    rintro u ⟨z,hz,he⟩ ⟨w,hw,he'⟩
    obtain ⟨j,rfl⟩ := (hc i).2 z hz
    obtain ⟨l,rfl⟩ := (hc k).2 w hw
    rw [← eval_next] at he he'
    exact hik (hyi i j k l (inc.injective (he.trans he'.symm))).1

/-- The simultaneous Morse and disjointness conditions amount to the
existence of finite lists of algebraic labels satisfying the tests. -/
theorem stage_iff {d : ℕ} {a : ℕ → ℚ} (ha : ∀ i ≤ d, 0 < a i) :
    Stage d a ↔ ∃ x y : Labels d, MorseLabels a d x y :=
  ⟨labels_of_stage ha, fun ⟨_,_,h⟩ => stage_of_labels ha h⟩

end TaylorGalois.Prescription.Effective
