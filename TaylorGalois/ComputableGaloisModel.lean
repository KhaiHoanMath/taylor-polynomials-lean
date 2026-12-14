import TaylorGalois.ComputableCertificateChecker
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finite.Perm

/-!
# Complete positive and negative algebraic certificates over the rationals

A positive certificate realizes all transpositions of a complete root
list. A negative certificate can place the roots in a field of degree
strictly below the symmetric-group order. Completeness of the latter
uses an integral primitive generator of the actual splitting field;
soundness only uses containment, so an auxiliary field is never mistaken
for the splitting field.
-/

noncomputable section
namespace TaylorGalois.Frequency.Programs.GaloisModel
open Polynomial Equiv Prescription Prescription.Specialization Prescription.Effective

/-- The exact rational full-symmetry predicate, including separability. -/
def Symmetric (P : ℚ[X]) : Prop :=
  P.Separable ∧ (Gal.galActionHom P Qbar).range = ⊤

theorem listed_separable_iff {P : ℚ[X]} (hp : P≠0)
    {x : Fin P.natDegree → Qbar} (hx : Listed P x) :
    P.Separable ↔ Function.Injective x := by
  have hl : IsUnit (C (P.leadingCoeff:Qbar)) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast leadingCoeff_ne_zero.mpr hp))
  rw [← separable_map (algebraMap ℚ Qbar),hx]
  exact ⟨fun h => separable_prod_X_sub_C_iff.mp h.of_mul_right,
    fun h => Separable.unit_mul hl (separable_prod_X_sub_C_iff.mpr h)⟩

def AllSwaps (P : ℚ[X]) : Prop :=
  ∀ x y : P.rootSet Qbar, ∃ φ : AutQ,
    ∀ z : P.rootSet Qbar, φ z = Equiv.swap (x:Qbar) (y:Qbar) (z:Qbar)

theorem allSwaps_iff (P : ℚ[X]) :
    AllSwaps P ↔ (Gal.galActionHom P Qbar).range=⊤ := by
  classical
  constructor
  · intro h
    have hswap (x y : P.rootSet Qbar) :
        Equiv.swap x y ∈ (Gal.galActionHom P Qbar).range := by
      obtain ⟨φ,hφ⟩ := h x y
      refine ⟨Gal.restrict P Qbar φ,?_⟩
      apply Perm.ext
      intro z
      apply Subtype.ext
      rw [Gal.galActionHom_restrict,hφ]
      exact (Subtype.val_injective.map_swap x y z).symm
    apply top_unique
    intro τ _
    induction τ using Perm.swap_induction_on with
    | one => exact Subgroup.one_mem _
    | swap_mul τ x y _ ih => exact Subgroup.mul_mem _ (hswap x y) (ih (by trivial))
  · intro h x y
    have hs : Equiv.swap x y ∈ (Gal.galActionHom P Qbar).range := by rw [h];trivial
    obtain ⟨σ,hσ⟩ := hs
    obtain ⟨φ,hφ⟩ := Gal.restrict_surjective P Qbar σ
    refine ⟨φ,fun z => ?_⟩
    rw [← Gal.galActionHom_restrict P Qbar φ z,hφ,hσ]
    exact Subtype.val_injective.map_swap x y z

theorem symmetric_iff_card {P : ℚ[X]} (hs : P.Separable) :
    (Gal.galActionHom P Qbar).range=⊤ ↔ Nat.card P.Gal=P.natDegree.factorial := by
  classical
  have hc : Nat.card (Gal.galActionHom P Qbar).range=Nat.card P.Gal :=
    (Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective P Qbar)).toEquiv).symm
  have hr : Nat.card (P.rootSet Qbar)=P.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  rw [← Subgroup.card_eq_iff_eq_top, hc, Nat.card_perm, hr]

theorem card_lt_of_not_symmetric {P : ℚ[X]} (hs : P.Separable)
    (hn : (Gal.galActionHom P Qbar).range≠⊤) : Nat.card P.Gal<P.natDegree.factorial := by
  classical
  have hc : Nat.card (Gal.galActionHom P Qbar).range=Nat.card P.Gal :=
    (Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective P Qbar)).toEquiv).symm
  have hr : Nat.card (P.rootSet Qbar)=P.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  have hle := Nat.card_le_card_of_injective
    (fun z : (Gal.galActionHom P Qbar).range => z.val) Subtype.val_injective
  rw [hc,Nat.card_perm,hr] at hle
  exact lt_of_le_of_ne hle (fun he => hn ((symmetric_iff_card hs).mpr he))

/-- A complete root list in a modeled field gives a genuine upper bound
on the splitting-field degree. Equality is not assumed. -/
theorem model_degree_bound {P M : ℚ[X]} {α : Qbar}
    (hp : P≠0) (hi : Irreducible M) (hm : Model M α)
    (e : Fin P.natDegree → ℚ[X]) (he : listingTest M P e) :
    Nat.card P.Gal ≤ M.natDegree := by
  let K := IntermediateField.adjoin ℚ ({α}:Set Qbar)
  have ha : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha
  have hlist := hm.listingTest_iff P e |>.mp he
  have hle : rootField P ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    obtain ⟨i,rfl⟩ := (hlist.root_iff hp z).mp (mem_roots_iff.mp hz).2
    change aeval α (e i) ∈ K.toSubalgebra
    rw [IntermediateField.adjoin_toSubalgebra]
    exact (e i).aeval_mem_adjoin_singleton ℚ α
  have heq : M=minpoly ℚ α :=
    minpoly.eq_of_irreducible_of_monic hi (root_iff M α |>.mp hm.root) hm.monic
  calc
    Nat.card P.Gal = Module.finrank ℚ (rootField P) := (rootField_degree P).symm
    _ ≤ Module.finrank ℚ K := IntermediateField.finrank_le_of_le_right hle
    _ = M.natDegree := by rw [IntermediateField.adjoin.finrank ha,← heq]

/-- An integral primitive generator, with its polynomial representation
property. This construction is used in the actual splitting field. -/
theorem integral_primitive (K : Type*) [Field K] [CharZero K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] :
    ∃ a : K, IsIntegral ℤ a ∧ IntermediateField.adjoin ℚ ({a}:Set K)=⊤ ∧
      Function.Surjective (aeval (R:=ℚ) a) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
  have ha : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ x)
  obtain ⟨m,hm,hI⟩ := ha.exists_integral_multiple
  let a := m • x
  let L := IntermediateField.adjoin ℚ ({a}:Set K)
  have hl : L=⊤ := by
    refine top_unique (hx ▸ (show IntermediateField.adjoin ℚ ({x}:Set K)≤L from ?_))
    apply IntermediateField.adjoin_simple_le_iff.mpr
    have hmem : a∈L := IntermediateField.mem_adjoin_simple_self ℚ a
    have h := L.mul_mem (L.inv_mem (L.intCast_mem m)) hmem
    have hm' : (m:K)≠0 := Int.cast_ne_zero.mpr hm
    simpa only [a,zsmul_eq_mul,inv_mul_cancel_left₀ hm'] using h
  have h := Algebra.adjoin_eq_top_of_primitive_element (IsAlgebraic.of_finite ℚ a) hl
  rw [Algebra.adjoin_singleton_eq_range_aeval,AlgHom.range_eq_top] at h
  exact ⟨a,hI,hl,h⟩

/-- Every nonzero rational polynomial has a finite root-list model whose
modulus degree is exactly its Galois-group order. -/
theorem exists_exact_model (P : ℚ[X]) (hp : P≠0) :
    ∃ (M : ℤ[X]) (α : Qbar) (e : Fin P.natDegree → ℚ[X]),
      irreducibleTest M=true ∧ Model (liftInt M) α ∧
      listingTest (liftInt M) P e ∧ M.natDegree=Nat.card P.Gal := by
  let K := rootField P
  letI : IsSplittingField ℚ K P := rootField_splitting P
  letI : FiniteDimensional ℚ K := @IsSplittingField.finiteDimensional ℚ K _ _ _ P (rootField_splitting P)
  obtain ⟨a,hI,hprim,ha⟩ := integral_primitive K
  let α : Qbar := K.val a
  have hα : IsIntegral ℤ α := hI.map K.val
  let M := minpoly ℤ α
  have hm : M.Monic := minpoly.monic hα
  have hi : Irreducible (M.map (algebraMap ℤ ℚ)) := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα]
    exact minpoly.irreducible hα.tower_top
  have hroot : Root (M.map (algebraMap ℤ ℚ)) α := by
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα,root_iff]
    exact minpoly.aeval ℚ α
  have hmodel : Model (liftInt M) α := by
    rw [liftInt_eq]
    exact model_mk (hm.map _) hi hroot
  obtain ⟨x,hx⟩ := exists_listing P
  have hxK (i : Fin P.natDegree) : x i∈K :=
    IntermediateField.subset_adjoin ℚ (P.rootSet Qbar)
      (mem_roots_iff.mpr ⟨hp,(hx.root_iff hp (x i)).mpr ⟨i,rfl⟩⟩)
  have hrep (i : Fin P.natDegree) : ∃ e : ℚ[X],aeval α e=x i := by
    obtain ⟨e,he⟩ := ha ⟨x i,hxK i⟩
    exact ⟨e,by change aeval (K.val a) e=x i; rw [aeval_algHom_apply,he];rfl⟩
  choose e he using hrep
  refine ⟨M,α,e,(irreducibleTest_iff M).mpr ⟨hm,hi⟩,hmodel,?_,?_⟩
  · rw [hmodel.listingTest_iff]
    simpa only [he] using hx
  · calc
      M.natDegree = (M.map (algebraMap ℤ ℚ)).natDegree := (hm.natDegree_map _).symm
      _ = (minpoly ℚ α).natDegree := by rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα]
      _ = (minpoly ℚ a).natDegree := by change (minpoly ℚ (K.val a)).natDegree=(minpoly ℚ a).natDegree; exact congrArg Polynomial.natDegree (minpoly.algHom_eq K.val K.val.injective a)
      _ = Module.finrank ℚ K := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ a).mp hprim
      _ = Nat.card P.Gal := rootField_degree P

end TaylorGalois.Frequency.Programs.GaloisModel
