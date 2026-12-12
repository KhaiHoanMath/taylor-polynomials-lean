import TaylorGalois.PrescribeCriterion
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Realizing independent transpositions by field automorphisms

Work in the algebraic closure of the rationals inside the complex
numbers. A polynomial with integral coefficients certifies that each
row is a Galois-stable set of algebraic integers. Repetitions in the
certifying polynomial are allowed.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

abbrev Qbar := ↥(algebraicClosure ℚ ℂ)
scoped instance : IsAlgClosure ℚ Qbar := algebraicClosure.isAlgClosure ℚ ℂ
scoped instance : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ
scoped instance : IsGalois ℚ Qbar := ⟨⟩

abbrev AutQ := Qbar ≃ₐ[ℚ] Qbar
abbrev inc : Qbar →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ρ}

def Certified (r : ι → ρ) (x : ι → ℂ) : Prop :=
  ∀ i, ∃ P : ℤ[X], P.Monic ∧ ∀ z, (P.map (algebraMap ℤ ℂ)).eval z = 0 ↔
    ∃ j, r j = r i ∧ x j = z

private lemma eval_int_map {F E : Type*} [Field F] [Field E] (φ : F →+* E)
    (P : ℤ[X]) (y : F) :
    (P.map (algebraMap ℤ E)).eval (φ y) = φ ((P.map (algebraMap ℤ F)).eval y) := by
  rw [← eval₂_at_apply,← eval_map,Polynomial.map_map]
  congr 2
  ext
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem Certified.algebraic {x : ι → ℂ} (h : Certified r x) (i : ι) :
    x i ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨P,hp,he⟩ := h i
  have hi : IsIntegral ℤ (x i) := by
    refine ⟨P,hp,?_⟩
    rw [← eval_map]
    exact (he _).mpr ⟨i,rfl,rfl⟩
  exact mem_algebraicClosure_iff'.mpr hi.tower_top

def actsOn (r : ι → ρ) (y : ι → Qbar) (σ : Perm ι) : Prop :=
  (∀ i, r (σ i) = r i) ∧ ∃ φ : AutQ, ∀ i, φ (y i) = y (σ i)

theorem compatible_action {x : ι → ℕ → ℂ} {k : ℕ}
    (h : Certified r (fun i => x i k)) (hd : ∀ i j, r i = r j → i ≠ j → x i k ≠ x j k)
    (y : ι → Qbar) (hy : ∀ i, inc (y i) = x i k) :
    ∃ G, Compatible r x G k ∧ ∀ σ ∈ G, actsOn r y σ := by
  classical
  let G := univ.filter (actsOn r y)
  have hg (σ : Perm ι) : σ ∈ G ↔ actsOn r y σ := by simp [G]
  have ht (i : ι) (P : ℤ[X]) (he : ∀ z, (P.map (algebraMap ℤ ℂ)).eval z = 0 ↔
      ∃ j, r j = r i ∧ x j k = z) :
      (P.map (algebraMap ℤ Qbar)).eval (y i) = 0 := by
    apply inc.injective
    change inc.toRingHom _ = inc.toRingHom _
    rw [← eval_int_map,map_zero,he]
    exact ⟨i,rfl,(hy i).symm⟩
  have hi (i : ι) : IsIntegral ℤ (y i) := by
    obtain ⟨P,hp,he⟩ := h i
    refine ⟨P,hp,?_⟩
    rw [← eval_map]
    exact ht i P he
  have hc (φ : AutQ) (i : ι) : ∃ j, r j = r i ∧ φ (y i) = y j := by
    obtain ⟨P,_,he⟩ := h i
    have hh : (P.map (algebraMap ℤ ℂ)).eval (inc (φ (y i))) = 0 := by
      change (P.map _).eval (inc.toRingHom (φ.toRingHom (y i))) = _
      rw [eval_int_map,eval_int_map,ht i P he,map_zero,map_zero]
    obtain ⟨j,hj,hj'⟩ := (he _).mp hh
    exact ⟨j,hj,inc.injective (hj'.symm.trans (hy _).symm)⟩
  have hl (φ : AutQ) : ∃ σ ∈ G, ∀ i, φ (y i) = y (σ i) := by
    choose f hf hf' using hc φ
    have hinj : Function.Injective f := by
      intro i j e
      by_contra hn
      have he : r i = r j := by rw [← hf i,← hf j,e]
      apply hd i j he hn
      rw [← hy,← hy]
      exact congrArg inc (φ.injective (by rw [hf',hf',e]))
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    exact ⟨σ,(hg σ).mpr ⟨hf,φ,hf'⟩,hf'⟩
  refine ⟨G,⟨⟨(hg _).mpr ⟨fun _ => rfl,AlgEquiv.refl,fun _ => rfl⟩,?_,?_,
    ⟨algebraicClosure ℚ ℂ,inferInstance,y,hy,hi,hl⟩⟩,fun σ hσ => ((hg _).mp hσ).1⟩,
      fun σ hσ => (hg σ).mp hσ⟩
  · intro σ hσ τ hτ
    obtain ⟨hs,φ,hφ⟩ := (hg _).mp hσ
    obtain ⟨ht,ψ,hψ⟩ := (hg _).mp hτ
    refine (hg _).mpr ⟨fun i => (hs _).trans (ht _),ψ.trans φ,?_⟩
    intro i
    rw [AlgEquiv.trans_apply,hψ,hφ,Perm.mul_apply]
  · intro σ hσ
    obtain ⟨hs,φ,hφ⟩ := (hg _).mp hσ
    refine (hg _).mpr ⟨fun i => ?_,φ.symm,fun i => ?_⟩
    · simpa using (hs (σ⁻¹ i)).symm
    · rw [AlgEquiv.symm_apply_eq,hφ]; simp

variable [DecidableEq ρ] {x : ι → ℕ → ℂ} {w : ρ → ℕ} {z : ι → ℂ} {D : ℂ[X]}

def Independent (r : ι → ρ) (w : ρ → ℕ) (v : ι → ℂ) : Prop :=
  ∃ y : ι → Qbar, (∀ i, inc (y i) = v i) ∧
    (∀ i j, r i = r j → i ≠ j → y i ≠ y j) ∧
    ∀ i j, r i = r j → 0 < w (r i) → ∃ φ : AutQ, ∀ a, φ (y a) = y (swap i j a)

theorem SymmetricFamily.specialize (h : SymmetricFamily r w x z D)
    (hc : ∀ᶠ k in atTop, Certified r (fun i => x i k)) :
    ∃ᶠ k in atTop, Independent r w (fun i => x i k) := by
  classical
  have hfreq : ∃ᶠ k in atTop, ∀ G, Compatible r x G k → ∀ i j,
      r i = r j → 0 < w (r i) → swap i j ∈ G := by
    intro hbad
    obtain ⟨m,hm⟩ := h.simultaneous 0
    obtain ⟨K,hK⟩ := hbad.exists_forall_of_atTop
    obtain ⟨k,hk,_,hk'⟩ := hm K
    exact hk' k le_rfl (by omega) (hK k hk)
  refine (hfreq.and_eventually (hc.and h.nonzero)).mono ?_
  rintro k ⟨hk,hc,hd⟩
  let y : ι → Qbar := fun i => ⟨x i k,hc.algebraic i⟩
  obtain ⟨G,hG,hG'⟩ := compatible_action hc hd y (fun _ => rfl)
  exact ⟨y,fun _ => rfl,fun i j h h' e => hd i j h h' (congrArg inc e),
    fun i j h h' => (hG' _ (hk G hG i j h h')).2⟩

end TaylorGalois.Prescription.Specialization
