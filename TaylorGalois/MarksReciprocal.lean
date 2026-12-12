import TaylorGalois.MarksFrobenius

/-!
# Prime reductions of the monic central reciprocal

For a nonexceptional degree the Galois image is the full symmetric group.
The full-cycle test is invariant under conjugacy of generated subgroups.
The reduction criterion therefore follows from prime-norm estimates in
number fields, with the same reciprocal-degree proportion in both means.
-/

open Equiv Polynomial Filter Topology

namespace TaylorGalois.Marks

open Central

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
  {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}

omit [IsGalois ℚ K] in
theorem cycle_rational (φ : Gal(K/ℚ) →* Perm β) (n : ℕ) :
    RationalClass K (fun x => (φ x).cycleType = {n}) := by
  intro x y g hg
  have he := single_cycle_invariant φ n x y g hg
  by_cases hx : (φ x).cycleType = {n} <;> by_cases hy : (φ y).cycleType = {n} <;>
    simp [hx,hy] at he ⊢

theorem full_cycle_dirichlet_of_prime_norms (h : PrimeNormDirichlet)
    (φ : Gal(K/ℚ) →* Perm β) (hφ : Function.Bijective φ)
    (hn : 2 ≤ n) (hc : Fintype.card β = n) :
    RelativeDirichletDensity (HasArithmeticFrobenius K
      (fun x => (φ x).cycleType = {n})) (1/(n:ℝ)) := by
  have hd := dirichlet_of_prime_norms K h _ (cycle_rational K φ n)
  rwa [full_cycle_proportion hn hc φ hφ] at hd

theorem full_cycle_natural_of_prime_norms (h : PrimeNormNatural)
    (φ : Gal(K/ℚ) →* Perm β) (hφ : Function.Bijective φ)
    (hn : 2 ≤ n) (hc : Fintype.card β = n) :
    RelativePrimeDensity (HasArithmeticFrobenius K
      (fun x => (φ x).cycleType = {n})) (1/(n:ℝ)) := by
  have hd := natural_of_prime_norms K h _ (cycle_rational K φ n)
  rwa [full_cycle_proportion hn hc φ hφ] at hd

end TaylorGalois.Marks

namespace TaylorGalois.Central
open Binomial Marks
open scoped Classical

private theorem degree_one_irreducible {p : ℕ} (hp : p.Prime) :
    Irreducible (residuePoly p 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hm,hd⟩ := centralReciprocal_monic (ZMod p) 1
  apply irreducible_of_degree_eq_one
  rw [residuePoly, degree_eq_natDegree hm.ne_zero, hd]
  rfl

/-- The same algebraic argument applies to the natural and the Dirichlet
averages. The degree-one case uses the constant class on the trivial group. -/
private theorem reduction_of_rational_classes {D : (ℕ → Prop) → ℝ → Prop}
    (hcongr : ∀ {P Q δ}, D P δ → (∀ᶠ p : ℕ in atTop, p.Prime → (P p ↔ Q p)) → D Q δ)
    (havg : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (S : Gal(K/ℚ) → Prop), RationalClass K S →
      D (HasArithmeticFrobenius K S) ((Nat.card {x // S x}:ℝ) / Nat.card Gal(K/ℚ)))
    {n : ℕ} (hn : 1 ≤ n) (he : ¬ Exceptional n) :
    D (fun p => Irreducible (residuePoly p n)) (1/(n:ℝ)) := by
  rcases hn.eq_or_lt with rfl | hn
  · have hgal : IsGalois ℚ ℚ := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
    let A : Algebra ℚ ℚ := DivisionRing.toRatAlgebra
    have hA : A = Algebra.id ℚ := Subsingleton.elim _ _
    have : IsGalois ℚ ℚ := by rw [hA]; exact hgal
    have h := havg ℚ (fun _ => True) (fun _ _ _ _ => Iff.rfl)
    have hc : Nat.card {x : Gal(ℚ/ℚ) // True} = Nat.card Gal(ℚ/ℚ) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
    rw [hc, div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at h
    rw [Nat.cast_one,div_one]
    refine hcongr h (Eventually.of_forall fun p hp => ⟨fun _ => degree_one_irreducible hp,?_⟩)
    intro _
    obtain ⟨k,hk,hfin,hp',ρ,σ,hσ⟩ := exists_arithFrob ℚ hp
    exact ⟨k,hk,hfin,hp',ρ,σ,trivial,hσ⟩
  have hG := (exact_all hn.le).2 he
  let f := central ℚ n
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  let φ := (Gal.galActionHom f K).comp (Gal.restrict f K)
  have hres : Function.Surjective (Gal.restrict f K) := Gal.restrict_surjective f K
  have hres' : Function.Injective (Gal.restrict f K) :=
    Finite.injective_iff_surjective.mpr hres
  have hb : Function.Bijective φ :=
    ⟨(Gal.galActionHom_injective f K).comp hres',
      (show Function.Surjective (Gal.galActionHom f K) from
        MonoidHom.range_eq_top.mp hG).comp hres⟩
  have hc : Fintype.card (f.rootSet K) = n :=
    (card_rootSet_eq_natDegree (K := K) (separable_central ℚ n)
      (SplittingField.splits f)).trans (natDegree_central ℚ n)
  have hd := havg K _ (cycle_rational K φ n)
  rw [full_cycle_proportion hn hc φ hb] at hd
  refine hcongr hd ?_
  filter_upwards [eventually_separable_reciprocal hn.le] with p hs hp
  exact (irreducible_iff_arithmetic_full_cycle K hn hp (hs hp)).symm

theorem reduction_dirichlet_of_prime_norms (h : PrimeNormDirichlet)
    {n : ℕ} (hn : 1 ≤ n) (he : ¬ Exceptional n) :
    RelativeDirichletDensity (fun p => Irreducible (residuePoly p n)) (1/(n:ℝ)) :=
  reduction_of_rational_classes (D := RelativeDirichletDensity) RelativeDirichletDensity.congr
    (fun K _ _ _ => dirichlet_of_prime_norms K h) hn he

theorem reduction_natural_of_prime_norms (h : PrimeNormNatural)
    {n : ℕ} (hn : 1 ≤ n) (he : ¬ Exceptional n) :
    RelativePrimeDensity (fun p => Irreducible (residuePoly p n)) (1/(n:ℝ)) :=
  reduction_of_rational_classes (D := RelativePrimeDensity) RelativePrimeDensity.congr
    (fun K _ _ _ => natural_of_prime_norms K h) hn he

end TaylorGalois.Central
