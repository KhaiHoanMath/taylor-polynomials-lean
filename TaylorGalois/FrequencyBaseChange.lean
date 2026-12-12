import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.Cofinite

/-!
# The finite change-of-base bound for a family of splitting fields

All fields are inside one Galois extension `Ω/k`, which may be infinite.
For the paper take `Ω` to be an algebraic closure of the rationals. The
indices of the restricted actions have product at most `[F : k]` on
every finite subfamily. Thus at most `⌊log₂ [F : k]⌋` actions can shrink.
-/

open IntermediateField Module
open scoped Classical

noncomputable section
namespace TaylorGalois.Frequency

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- A joint version of degree multiplicativity, as in Theorem A. -/
def Joint (K : ι → IntermediateField k Ω) : Prop :=
  ∀ s : Finset ι, finrank k ↥(⨆ i ∈ s, K i) = ∏ i ∈ s, finrank k (K i)

private theorem empty_compositum (K : ι → IntermediateField k Ω) :
    (⨆ i ∈ (∅ : Finset ι), K i) = ⊥ := by
  apply eq_bot_iff.mpr
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact False.elim ((Finset.notMem_empty i) hi)

/-- Degree inequality for every finite compositum. -/
theorem finrank_family_le (K : ι → IntermediateField k Ω) (s : Finset ι) :
    finrank k ↥(⨆ i ∈ s, K i) ≤ ∏ i ∈ s, finrank k (K i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact (IntermediateField.finrank_eq_one_iff.mpr (empty_compositum K)).le
  | @insert i s hi ih =>
    rw [Finset.iSup_insert, Finset.prod_insert hi]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- It suffices to verify independence on cofinally many finite subfamilies,
for instance the successive triangular families of segments in §2. -/
theorem Joint.of_cofinal {K : ι → IntermediateField k Ω} [∀ i, FiniteDimensional k (K i)]
    (h : ∀ s : Finset ι, ∃ t : Finset ι, s ⊆ t ∧
      finrank k ↥(⨆ i ∈ t, K i) = ∏ i ∈ t, finrank k (K i)) : Joint K := by
  intro s
  obtain ⟨t, hst, ht⟩ := h s
  refine le_antisymm (finrank_family_le K s) ?_
  have hp : 0 < ∏ i ∈ t \ s, finrank k (K i) :=
    Finset.prod_pos (fun _ _ => Module.finrank_pos)
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.prod_sdiff hst, ← ht]
  have hs : (⨆ i ∈ t, K i) = (⨆ i ∈ t \ s, K i) ⊔ (⨆ i ∈ s, K i) := by
    rw [← Finset.iSup_union, Finset.sdiff_union_of_subset hst]
  rw [hs]
  exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ (finrank_family_le _ _))

/-- Compositum bound over a common subfield. The ambient extension need not
be finite, and no normality is needed. -/
theorem compositum_bound {D A B : IntermediateField k Ω} (hA : D ≤ A) (hB : D ≤ B) :
    finrank k D * finrank k ↥(A ⊔ B) ≤ finrank k A * finrank k B := by
  let U := extendScalars hA
  let V := extendScalars hB
  have tower (L : IntermediateField D Ω) :
      finrank k (L.restrictScalars k) = finrank k D * finrank D L :=
    (Module.finrank_mul_finrank k D L).symm
  change finrank k D * finrank k ↥(U.restrictScalars k ⊔ V.restrictScalars k) ≤
    finrank k (U.restrictScalars k) * finrank k (V.restrictScalars k)
  rw [restrictScalars_sup, tower, tower, tower]
  calc
    _ ≤ finrank k D * (finrank k D * (finrank D U * finrank D V)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (finrank_sup_le U V))
    _ = _ := by ac_rfl

/-- Repeated compositum bound without assuming independence. -/
theorem product_bound_aux (F : IntermediateField k Ω) (K : ι → IntermediateField k Ω)
    (s : Finset ι) :
    (∏ i ∈ s, finrank k ↥(F ⊓ K i)) * finrank k ↥(F ⊔ ⨆ i ∈ s, K i) ≤
      finrank k F * ∏ i ∈ s, finrank k (K i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, one_mul, mul_one]
    have he : F ⊔ (⨆ i ∈ (∅ : Finset ι), K i) = F :=
      (congrArg (fun M => F ⊔ M) (empty_compositum K)).trans (sup_bot_eq F)
    exact (congrArg (fun M : IntermediateField k Ω => finrank k M) he).le
  | @insert i s hi ih =>
    let U := ⨆ j ∈ s, K j
    have h : F ⊓ K i ≤ F ⊔ U := inf_le_left.trans le_sup_left
    have step := compositum_bound h (show F ⊓ K i ≤ K i from inf_le_right)
    have he : F ⊔ (K i ⊔ U) = (F ⊔ U) ⊔ K i := by ac_rfl
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.iSup_insert]
    change finrank k ↥(F ⊓ K i) * (∏ j ∈ s, finrank k ↥(F ⊓ K j)) *
      finrank k ↥(F ⊔ (K i ⊔ U)) ≤ _
    rw [he, mul_comm (finrank k ↥(F ⊓ K i)), mul_assoc]
    refine (Nat.mul_le_mul_left _ step).trans ?_
    rw [← mul_assoc, mul_comm (finrank k (K i)), ← mul_assoc]
    exact Nat.mul_le_mul_right _ ih

/-- Intersection degrees for a jointly disjoint family are bounded in product
by the degree of the new base field. -/
theorem Joint.intersections {K : ι → IntermediateField k Ω} [∀ i, FiniteDimensional k (K i)]
    (h : Joint K) (F : IntermediateField k Ω) [FiniteDimensional k F] (s : Finset ι) :
    (∏ i ∈ s, finrank k ↥(F ⊓ K i)) ≤ finrank k F := by
  let U := ⨆ i ∈ s, K i
  have : FiniteDimensional k U := IntermediateField.finiteDimensional_iSup_of_finset
  have h₁ : finrank k U ≤ finrank k ↥(F ⊔ U) := finrank_le_of_le_right le_sup_right
  have h₂ := product_bound_aux F K s
  rw [← h s] at h₂
  exact le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ h₁).trans h₂)
    (show 0 < finrank k U from Module.finrank_pos)

/-- Image on the finite Galois field `L` of the automorphisms of `Ω`
that fix the new base `F`. -/
def over (F L : IntermediateField k Ω) [Normal k L] :=
  F.fixingSubgroup.map (AlgEquiv.restrictNormalHom L)

/-- The image of restriction has the expected index even when `Ω` is infinite. -/
theorem restriction_index [IsGalois k Ω] (F L : IntermediateField k Ω)
    [FiniteDimensional k L] [IsGalois k L] :
    (over F L).index = finrank k ↥(F ⊓ L) := by
  have h : F ⊓ L = lift (fixedField (over F L)) := by
    have he := InfiniteGalois.restrict_fixedField F.fixingSubgroup L
    rw [InfiniteGalois.fixedField_fixingSubgroup] at he
    exact he
  rw [h, ← (liftAlgEquiv (fixedField (over F L))).toLinearEquiv.finrank_eq,
    finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_fixedField]

variable [IsGalois k Ω] {K : ι → IntermediateField k Ω}
  [∀ i, FiniteDimensional k (K i)] [∀ i, IsGalois k (K i)]

theorem Joint.indices (h : Joint K) (F : IntermediateField k Ω)
    [FiniteDimensional k F] (s : Finset ι) :
    (∏ i ∈ s, (over F (K i)).index) ≤ finrank k F := by
  simp_rw [restriction_index]
  exact h.intersections F s

/-- Indices at the exceptional places are at least two. -/
theorem Joint.changed_finset (h : Joint K) (F : IntermediateField k Ω)
    [FiniteDimensional k F] (s : Finset ι) (hs : ∀ i ∈ s, over F (K i) ≠ ⊤) :
    s.card ≤ Nat.log 2 (finrank k F) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  calc
    2 ^ s.card = ∏ _i ∈ s, (2 : ℕ) := by simp
    _ ≤ ∏ i ∈ s, (over F (K i)).index := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      have hn : (over F (K i)).index ≠ 1 := mt Subgroup.index_eq_one.mp (hs i hi)
      have hz : (over F (K i)).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
      omega
    _ ≤ finrank k F := h.indices F s

/-- Corollary on base change in §7, with any index set of finite Galois
extensions. Joint disjointness is precisely the degree condition in Theorem A. -/
theorem Joint.changed (h : Joint K) (F : IntermediateField k Ω)
    [FiniteDimensional k F] :
    {i | over F (K i) ≠ ⊤}.Finite ∧
      {i | over F (K i) ≠ ⊤}.ncard ≤ Nat.log 2 (finrank k F) := by
  let S := {i | over F (K i) ≠ ⊤}
  have hf : S.Finite := by
    by_contra hinf
    obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Nat.log 2 (finrank k F) + 1)
    have hc := h.changed_finset F s (fun _ hi => hs hi)
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact h.changed_finset F hf.toFinset (fun _ hi => hf.mem_toFinset.mp hi)

open Filter in
/-- In particular, any injective sequence of segments, such as the Taylor
sections, has the original group over the new field eventually. -/
theorem Joint.eventually_eq_top (h : Joint K) (F : IntermediateField k Ω)
    [FiniteDimensional k F] (e : ℕ ↪ ι) :
    ∀ᶠ n in atTop, over F (K (e n)) = ⊤ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  exact (h.changed F).1.preimage_embedding e

end TaylorGalois.Frequency
