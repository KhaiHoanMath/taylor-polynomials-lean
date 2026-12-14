import TaylorGalois.GaloisSign

/-! # Discriminant transport for arithmetic families -/

noncomputable section
namespace TaylorGalois.DiscriminantTransport
open Polynomial Finset
open scoped Classical

/-- Discriminants commute with an embedding of fields. -/
theorem map_discr {F E : Type*} [Field F] [Field E] (j : F →+* E)
    {f : F[X]} (hn : 0 < f.natDegree) :
    (f.map j).discr = j f.discr := by
  have hm : (f.map j).natDegree = f.natDegree := natDegree_map_eq_of_injective j.injective f
  have h1 := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.mp hn)
  have h2 := resultant_deriv (f := f.map j) (natDegree_pos_iff_degree_pos.mp (hm ▸ hn))
  rw [hm, derivative_map, resultant_map_map, leadingCoeff_map_of_injective j.injective] at h2
  have h := h2.symm.trans (congrArg j h1)
  simp only [map_mul, map_pow, map_neg, map_one] at h
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    ((map_ne_zero_iff j j.injective).mpr
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)))) h

/-- A separable polynomial is its leading coefficient times its root product. -/
theorem root_factorization {F E : Type*} [Field F] [Field E] [Algebra F E]
    {f : F[X]} (hs : f.Separable) (ht : (f.map (algebraMap F E)).Splits)
    {n : ℕ} (e : Fin n ≃ f.rootSet E) :
    f.map (algebraMap F E) = C (algebraMap F E f.leadingCoeff) *
      ∏ i, (X-C (e i).val) := by
  rw [← Fintype.prod_equiv e.symm (fun a : f.rootSet E ↦ X-C a.val)
    (fun i ↦ X-C (e i).val) (by simp)]
  rw [← Finset.prod_subtype (p := fun x ↦ x ∈ f.rootSet E) ((f.aroots E).toFinset)
    (by simp [rootSet_def]) (fun a : E ↦ X-C a)]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs.map)]
  simpa only [leadingCoeff_map_of_injective (algebraMap F E).injective] using ht.eq_prod_roots

/-- A nonzero square factor does not change the square class. -/
theorem isSquare_mul_square_iff {F : Type*} [Field F] {x y : F} (hy : y ≠ 0) :
    IsSquare (x * y^2) ↔ IsSquare x := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z/y,?_⟩
    field_simp
    linear_combination hz
  · rintro ⟨z,rfl⟩
    exact ⟨z*y,by ring⟩

end TaylorGalois.DiscriminantTransport
