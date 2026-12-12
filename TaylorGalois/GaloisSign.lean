import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The sign of the polynomial Galois action

Adapted from Khai-Hoan Nguyen-Dang, Laguerre/GaloisSign.lean,
commit c363daf4b1200772b7f1cc3b0663be3fdde23c89. We remove the monicity
hypothesis. For degree n > 0, the Vandermonde determinant of the roots,
multiplied by the leading coefficient to the power n−1, squares to
the discriminant. Galois automorphisms act on this
determinant by their permutation signs. The fixed-field theorem therefore
detects square discriminants in the base field. The conclusion is independent
of the ambient extension used to realize the roots.
-/

namespace TaylorGalois.Sign

open Polynomial Matrix Finset

private theorem upperTriangle_card (n : ℕ) :
    ∑ i : Fin n, (Ioi i).card = n*(n-1)/2 := by
  calc
    _ = ∑ i : Fin n, (Fin.rev i).val := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.card_Ioi, Fin.rev, Nat.sub_sub, Nat.add_comm]
    _ = ∑ i : Fin n, i.val := Equiv.sum_comp (Fin.revPerm) _
    _ = _ := by rw [← Finset.sum_range (f := fun i ↦ i), Finset.sum_range_id]

private theorem squared_vandermonde {E : Type*} [Field E] {n : ℕ} (v : Fin n → E) :
    (-1 : E)^(n*(n-1)/2) * (vandermonde v).det^2 =
      ∏ i, ∏ j ∈ (univ.erase i), (v i - v j) := by
  classical
  calc
    _ = ∏ i, ∏ j ∈ Ioi i, (-1 : E) * (v j - v i)^2 := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, prod_pow_eq_pow_sum,
        upperTriangle_card, Finset.prod_pow, det_vandermonde]
    _ = ∏ i, ∏ j ∈ Ioi i, (v i - v j) * (v j - v i) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      simpa only [Finset.compl_singleton] using
        (Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j ↦ v j-v i))

/-- Vandermonde formula with the leading coefficient retained. -/
theorem map_discr_eq_vandermonde {F E : Type*} [Field F] [Field E] (j : F →+* E)
    (f : F[X]) {n : ℕ} (hn : f.natDegree = n) (hnp : 0 < n)
    (v : Fin n → E) (hv : f.map j = C (j f.leadingCoeff) * ∏ i, (X-C (v i))) :
    j f.discr = (j f.leadingCoeff ^ (n-1) * (vandermonde v).det) ^ 2 := by
  classical
  let q := f.map j
  let a := j f.leadingCoeff
  have ha : a ≠ 0 := by
    exact (map_ne_zero_iff j j.injective).mpr
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)))
  have hqn : q.natDegree = n := (natDegree_map_eq_of_injective j.injective f).trans hn
  have hd : q.derivative.natDegree ≤ n-1 := hqn ▸ natDegree_derivative_le q
  have heval (i : Fin n) : q.derivative.eval (v i) =
      a * ∏ k ∈ univ.erase i, (v i - v k) := by
    have hprod := Finset.mul_prod_erase univ (fun k : Fin n ↦ X-C (v k)) (mem_univ i)
    rw [show q = _ from hv, ← hprod]
    simp [derivative_mul, eval_prod, a]
  have hr := resultant_prod_left univ (fun i ↦ X - C (v i)) q.derivative (n-1)
    (by simp) hd
  simp only [natDegree_X_sub_C, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin,
    resultant_X_sub_C_left _ _ _ hd, heval,
    Finset.prod_mul_distrib, Finset.prod_const] at hr
  have hr' : j (f.resultant f.derivative f.natDegree (f.natDegree-1)) =
      a ^ (n-1) * (a ^ n * ∏ i, ∏ k ∈ univ.erase i, (v i - v k)) := by
    rw [← resultant_map_map, ← derivative_map f j, hn]
    change resultant (f.map j) q.derivative n (n-1) = _
    rw [hv, resultant_C_mul_left]
    exact congrArg (a ^ (n-1) * ·) hr
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp (hn ▸ hnp)),
    map_mul, map_mul, map_pow, map_neg, map_one, hn, ← squared_vandermonde v] at hr'
  have hap : a ^ n = a ^ (n-1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel hnp]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (n*(n-1)/2)
    (neg_ne_zero.mpr (one_ne_zero : (1:E) ≠ 0))) ha)
  rw [hr', hap]
  unfold a
  ring

private theorem rootSet_factorization {F E : Type*} [Field F] [Field E] [Algebra F E]
    {f : F[X]} (hs : f.Separable) (ht : (f.map (algebraMap F E)).Splits)
    {n : ℕ} (e : Fin n ≃ f.rootSet E) :
    f.map (algebraMap F E) = C (algebraMap F E f.leadingCoeff) * ∏ i, (X - C (e i).val) := by
  classical
  rw [← Fintype.prod_equiv e.symm (fun a : f.rootSet E ↦ X - C a.val)
    (fun i ↦ X - C (e i).val) (by simp)]
  rw [← Finset.prod_subtype (p := fun x ↦ x ∈ f.rootSet E) ((f.aroots E).toFinset)
    (by simp [rootSet_def]) (fun a : E ↦ X - C a)]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]
  simpa only [leadingCoeff_map_of_injective (algebraMap F E).injective] using ht.eq_prod_roots

private theorem map_vandermonde {E F : Type*} [Field E] [Field F] [Algebra F E] {n : ℕ}
    (v : Fin n → E) (γ : E ≃ₐ[F] E) (τ : Equiv.Perm (Fin n)) (hγ : ∀ i, γ (v i) = v (τ i)) :
    γ (vandermonde v).det = (Equiv.Perm.sign τ : ℤ) * (vandermonde v).det := by
  rw [← Matrix.det_permute]
  have he : (γ.toRingEquiv.toRingHom.mapMatrix (vandermonde v)) =
      (vandermonde v).submatrix τ id := by
    ext i k
    simp [vandermonde_apply, hγ]
  exact (RingHom.map_det _ _).trans (congrArg Matrix.det he)

/-- For a separable polynomial over a field of characteristic zero,
the discriminant is a square precisely when its Galois permutations are even. -/
theorem square_discr_iff_gal_le_alternating {F E : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)] [DecidableEq (f.rootSet E)]
    (hs : f.Separable) (hn : 0 < f.natDegree) :
    IsSquare f.discr ↔ (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) := by
  classical
  let j := algebraMap F E
  have ht : (f.map j).Splits := Fact.out
  let e := (Fintype.equivFin (f.rootSet E)).symm
  let v := fun i ↦ (e i).val
  let δ := j f.leadingCoeff ^ (f.natDegree - 1) * (vandermonde v).det
  have he := card_rootSet_eq_natDegree hs ht
  have hδ : j f.discr = δ^2 := by
    simpa only [δ, ← he] using map_discr_eq_vandermonde j f he.symm (by omega) v
      (rootSet_factorization hs ht e)
  have hδ₀ : δ ≠ 0 := mul_ne_zero
    (pow_ne_zero _ ((map_ne_zero_iff j j.injective).mpr
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn))))
    (det_vandermonde_ne_zero_iff.mpr (Subtype.val_injective.comp e.injective))
  have hsign (γ : E ≃ₐ[F] E) : γ δ =
      (Equiv.Perm.sign (Gal.galActionHom f E (Gal.restrict f E γ)) : ℤ) * δ := by
    let τ := Gal.galActionHom f E (Gal.restrict f E γ)
    have he' := map_vandermonde v γ (e.symm.permCongr τ) (fun i ↦ by
      simpa [v, Equiv.permCongr_apply] using (Gal.galActionHom_restrict f E γ (e i)).symm)
    unfold δ
    rw [map_mul, map_pow, AlgEquiv.commutes, he', Equiv.Perm.sign_permCongr]
    exact mul_left_comm _ _ _
  have hchar : CharZero E := charZero_of_injective_algebraMap (RingHom.injective j)
  constructor
  · rintro ⟨w, hw⟩ τ ⟨g, rfl⟩
    obtain ⟨γ, rfl⟩ := Gal.restrict_surjective f E g
    rw [Equiv.Perm.mem_alternatingGroup]
    rcases Int.units_eq_one_or
      (Equiv.Perm.sign (Gal.galActionHom f E (Gal.restrict f E γ))) with h | h
    · exact h
    · have hval : γ δ = -δ := by simp [hsign, h]
      have heq : δ^2 = (j w)^2 := by rw [← hδ, hw, map_mul, sq]
      have hfix : γ δ = δ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hw | hw <;> simp [hw, j]
      have hz : (2 : E)*δ = 0 := by linear_combination hval - hfix
      exact False.elim ((mul_ne_zero (by norm_num) hδ₀) hz)
  · intro hall
    have hfix : ∀ γ : E ≃ₐ[F] E, γ δ = δ := by
      intro γ
      rw [hsign, Equiv.Perm.mem_alternatingGroup.mp (hall ⟨_, rfl⟩)]
      simp
    obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) δ).mpr hfix
    refine ⟨w, j.injective ?_⟩
    rw [hδ, map_mul, ← hw, sq]

open Equiv.Perm

/-- Changing the ambient field containing the roots conjugates the
permutation representation and preserves its sign. -/
private theorem sign_galActionHom {F : Type*} [Field F] (f : F[X])
    (E : Type*) [Field E] [Algebra F E] [Fact ((f.map (algebraMap F E)).Splits)]
    [DecidableEq (f.rootSet E)] [DecidableEq (f.rootSet f.SplittingField)] (γ : f.Gal) :
    sign (Gal.galActionHom f E γ) =
      sign (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) γ) := by
  let e := Gal.rootsEquivRoots f E
  exact (sign_permCongr e (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) γ))

/-- The parity criterion works over any ambient extension containing all
roots, such as the complex numbers for a rational polynomial. -/
theorem square_discr_iff_gal_le_alternating_of_splits
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)] [DecidableEq (f.rootSet E)]
    (hs : f.Separable) (hn : 0 < f.natDegree) :
    IsSquare f.discr ↔ (Gal.galActionHom f E).range ≤ alternatingGroup (f.rootSet E) := by
  classical
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  let : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field hs
  rw [square_discr_iff_gal_le_alternating (E := f.SplittingField) f hs hn]
  constructor
  · rintro h _ ⟨g, rfl⟩
    rw [mem_alternatingGroup, sign_galActionHom, ← sign_galActionHom f f.SplittingField]
    exact mem_alternatingGroup.mp (h ⟨g, rfl⟩)
  · rintro h _ ⟨g, rfl⟩
    rw [mem_alternatingGroup, sign_galActionHom, ← sign_galActionHom f E]
    exact mem_alternatingGroup.mp (h ⟨g, rfl⟩)


/-- Once alternating containment is known, the discriminant distinguishes the
two possible permutation groups. -/
theorem galois_image_of_alternating_containment
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] (f : F[X])
    [Fact ((f.map (algebraMap F E)).Splits)] [DecidableEq (f.rootSet E)]
    (hs : f.Separable) (hn : 0 < f.natDegree)
    (ha : alternatingGroup (f.rootSet E) ≤ (Gal.galActionHom f E).range) :
    (IsSquare f.discr → (Gal.galActionHom f E).range = alternatingGroup (f.rootSet E)) ∧
    (¬ IsSquare f.discr → (Gal.galActionHom f E).range = ⊤) := by
  let G := (Gal.galActionHom f E).range
  have hsquare := square_discr_iff_gal_le_alternating_of_splits (E := E) f hs hn
  refine ⟨fun h ↦ le_antisymm (hsquare.mp h) ha, ?_⟩
  intro hf
  have hmiss : ¬ G ≤ alternatingGroup (f.rootSet E) := fun h ↦ hf (hsquare.mpr h)
  nontriviality f.rootSet E
  have hd := Subgroup.index_dvd_of_le ha
  rw [alternatingGroup.index_eq_two] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
  · exact Subgroup.index_eq_one.mp h
  · exact False.elim (hmiss (eq_alternatingGroup_of_index_eq_two h).le)

end TaylorGalois.Sign
