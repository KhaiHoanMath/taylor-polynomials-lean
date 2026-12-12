import TaylorGalois.PrescribeRealize
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-!
# From isolated swaps to the full image on roots

In the ordinary case the excluded number is zero, which is not a
root. In the pointed case the excluded number is the distinguished
rational root. The same argument allows an arbitrary set of old roots
to be fixed pointwise.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Equiv

scoped instance qbarSplits (P : ℚ[X]) : Fact ((P.map (algebraMap ℚ Qbar)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

variable {P : ℚ[X]} {S : Qbar → Prop} {q : ℚ}

theorem mem_roots_iff {z : Qbar} : z ∈ P.rootSet Qbar ↔ P ≠ 0 ∧ Root P z := by
  rw [mem_rootSet,aeval_def,Root,eval_map]

theorem Root.map {z : Qbar} (hz : Root P z) (φ : AutQ) : Root P (φ z) := by
  unfold Root at *
  have e : φ.toRingHom.comp (algebraMap ℚ Qbar) = algebraMap ℚ Qbar := by ext; simp
  have h := congrArg φ.toRingHom hz
  rw [map_zero,← eval₂_at_apply,← eval_map,Polynomial.map_map,e] at h
  exact h

theorem root_rational {z : ℚ} : Root P (z:Qbar) ↔ P.IsRoot z := by
  unfold Root
  rw [eval_map]
  change eval₂ (algebraMap ℚ Qbar) (algebraMap ℚ Qbar z) P = 0 ↔ _
  rw [eval₂_at_apply,map_eq_zero,IsRoot.def]

/-- The absolute Galois action can swap any two nonexcluded roots,
fixing all other roots and the auxiliary set S. -/
def Isolated (P : ℚ[X]) (q : ℚ) (S : Qbar → Prop) : Prop :=
  ∀ x y : Qbar, Root P x → x ≠ q → Root P y → y ≠ q →
    ∃ φ : AutQ, (∀ z, Root P z → φ z = swap x y z) ∧ ∀ z, S z → φ z = z

def Allowed (P : ℚ[X]) (q : ℚ) (σ : Perm (P.rootSet Qbar)) : Prop :=
  ∀ x : P.rootSet Qbar, (x:Qbar) = q → σ x = x

/-- Permutations on every root other than the rational point are free. -/
theorem Isolated.lift (h : Isolated P q S) (σ : Perm (P.rootSet Qbar)) (hs : Allowed P q σ) :
    ∃ φ : AutQ, (∀ x : P.rootSet Qbar, φ x = (σ x:Qbar)) ∧ ∀ x, S x → φ x = x := by
  classical
  let R := {z : P.rootSet Qbar // (z:Qbar) ≠ q}
  let f : R → Qbar := fun z => z.val.val
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hR (z : R) : Root P (f z) := (mem_roots_iff.mp z.val.property).2
  have he (τ : Perm R) :
      ∃ φ : AutQ, (∀ z : R, φ (f z) = f (τ z)) ∧ ∀ z, S z → φ z = z := by
    induction τ using Perm.swap_induction_on with
    | one => exact ⟨AlgEquiv.refl,fun z => rfl,fun z _ => rfl⟩
    | swap_mul τ x y _ ih =>
      obtain ⟨φ,hφ,hφ'⟩ := ih
      obtain ⟨ψ,hψ,hψ'⟩ := h (f x) (f y) (hR x) x.property (hR y) y.property
      refine ⟨φ.trans ψ,fun z => ?_,fun z hz => ?_⟩
      · rw [AlgEquiv.trans_apply,hφ,hψ _ (hR _),Perm.mul_apply]
        by_cases hx : τ z = x
        · rw [hx,swap_apply_left,swap_apply_left]
        by_cases hy : τ z = y
        · rw [hy,swap_apply_right,swap_apply_right]
        rw [swap_apply_of_ne_of_ne (hf.ne hx) (hf.ne hy),swap_apply_of_ne_of_ne hx hy]
      · rw [AlgEquiv.trans_apply,hφ' _ hz,hψ' _ hz]
  have hσ (z : P.rootSet Qbar) : (σ z:Qbar) ≠ q ↔ (z:Qbar) ≠ q := by
    constructor
    · intro hx hz
      exact hx (by rw [hs z hz,hz])
    · intro hz hx
      exact hz (by have e := σ.injective (hs _ hx);rwa [← e])
  obtain ⟨φ,hφ,hφ'⟩ := he (σ.subtypePerm hσ)
  refine ⟨φ,fun z => ?_,hφ'⟩
  by_cases hz : (z:Qbar) = q
  · rw [hs _ hz,hz,map_ratCast]
  · exact hφ ⟨z,hz⟩

theorem allowed_of_gal (σ : P.Gal) :
    Allowed P q (Gal.galActionHom P Qbar σ) := by
  obtain ⟨φ,rfl⟩ := Gal.restrict_surjective P Qbar σ
  intro x hx
  apply Subtype.ext
  rw [Gal.galActionHom_restrict,hx,map_ratCast]

theorem restrict_eq_iff (φ : AutQ) (σ : P.Gal) :
    Gal.restrict P Qbar φ = σ ↔
      ∀ x : P.rootSet Qbar, φ x = (Gal.galActionHom P Qbar σ x:Qbar) := by
  constructor
  · rintro rfl x
    exact (Gal.galActionHom_restrict P Qbar φ x).symm
  · intro h
    apply Gal.galActionHom_injective P Qbar
    apply Perm.ext
    intro x
    apply Subtype.ext
    exact (Gal.galActionHom_restrict P Qbar φ x).trans (h x)

theorem Isolated.restrict (h : Isolated P q S) (σ : P.Gal) :
    ∃ φ : AutQ, Gal.restrict P Qbar φ = σ ∧ ∀ x, S x → φ x = x := by
  obtain ⟨φ,hφ,he⟩ := h.lift (Gal.galActionHom P Qbar σ) (allowed_of_gal _)
  exact ⟨φ,(restrict_eq_iff φ σ).mpr hφ,he⟩

theorem Isolated.image (h : Isolated P q S) (σ : Perm (P.rootSet Qbar)) :
    σ ∈ (Gal.galActionHom P Qbar).range ↔ Allowed P q σ := by
  constructor
  · rintro ⟨τ,rfl⟩
    exact allowed_of_gal _
  · intro hs
    obtain ⟨φ,hφ,_⟩ := h.lift σ hs
    refine ⟨Gal.restrict P Qbar φ,?_⟩
    apply Perm.ext
    intro x
    apply Subtype.ext
    exact (Gal.galActionHom_restrict P Qbar φ x).trans (hφ x)

theorem Isolated.symmetric (h : Isolated P q S) (hn : ¬ P.IsRoot q) :
    (Gal.galActionHom P Qbar).range = ⊤ := by
  apply top_unique
  intro σ _
  rw [h.image]
  intro x hx
  have hroot := (mem_roots_iff.mp x.property).2
  exact (hn (root_rational.mp (hx ▸ hroot))).elim

theorem Isolated.stabilizer (h : Isolated P q S) {x : P.rootSet Qbar} (hx : (x:Qbar) = q) :
    (Gal.galActionHom P Qbar).range =
      MulAction.stabilizer (Perm (P.rootSet Qbar)) x := by
  ext σ
  rw [h.image,MulAction.mem_stabilizer_iff]
  exact ⟨fun he => he x hx,fun he y hy => by rw [show y = x from Subtype.ext (hy.trans hx.symm)];exact he⟩

/-- Transitivity on a separable root set yields irreducibility. -/
theorem irreducible_of_transitive (hs : P.Separable) (hd : 0 < P.natDegree)
    (ht : ∀ x y : Qbar, Root P x → Root P y → ∃ φ : AutQ, φ x = y) :
    Irreducible P := by
  have hcard : (P.rootSet Qbar).ncard = P.natDegree := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)
  obtain ⟨x,hx⟩ := (Set.ncard_pos).mp (show 0 < (P.rootSet Qbar).ncard by omega)
  have hi : IsIntegral ℚ x := IsAlgebraic.isIntegral ⟨P,mem_rootSet.mp hx⟩
  have hdiv := minpoly.dvd ℚ x (mem_rootSet.mp hx).2
  have hsub : P.rootSet Qbar ⊆ (minpoly ℚ x).rootSet Qbar := by
    intro y hy
    obtain ⟨φ,hφ⟩ := ht x y (mem_roots_iff.mp hx).2 (mem_roots_iff.mp hy).2
    have hm : minpoly ℚ y = minpoly ℚ x := hφ ▸ minpoly.algEquiv_eq φ x
    exact mem_rootSet.mpr ⟨minpoly.ne_zero hi,hm ▸ minpoly.aeval ℚ y⟩
  have hle := (Set.ncard_le_ncard hsub).trans (ncard_rootSet_le _ _)
  rw [hcard] at hle
  exact (associated_of_dvd_of_natDegree_le hdiv (mem_rootSet.mp hx).1 hle).irreducible
    (minpoly.irreducible hi)

theorem Isolated.irreducible (h : Isolated P q S) (hn : ¬ P.IsRoot q) (hs : P.Separable)
    (hd : 0 < P.natDegree) : Irreducible P := by
  apply irreducible_of_transitive hs hd
  intro x y hx hy
  obtain ⟨φ,hφ,_⟩ := h x y hx (by rintro rfl;exact hn (root_rational.mp hx)) hy
    (by rintro rfl;exact hn (root_rational.mp hy))
  exact ⟨φ,(hφ _ hx).trans (swap_apply_left _ _)⟩

end TaylorGalois.Prescription.Specialization
