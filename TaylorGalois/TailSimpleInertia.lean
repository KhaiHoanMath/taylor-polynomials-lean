import TaylorGalois.TailTrinomialInertia

/-!
# Simple reduced roots and inertia

A simple root of the reduced polynomial has exactly one integral root label
above it.  The entire inertia group therefore fixes that label.  A separable
reduction also satisfies the multiplicity condition used in the
identity-or-transposition criterion.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset MulAction Equiv
open scoped Classical

theorem atMostOneDouble_of_separable {F : Type*} [Field F] {f : F[X]}
    (hf : f.Separable) : AtMostOneDouble f := by
  refine ⟨fun x => (rootMultiplicity_le_one_of_separable hf x).trans (by decide), ?_⟩
  intro x y hx _
  exact ((not_lt_of_ge (rootMultiplicity_le_one_of_separable hf x)) hx).elim

variable {f : ℤ[X]} {L : Type*} [Field L] [NumberField L]
    [hL : Fact (((ThreeTerm.overQ f).map (algebraMap ℚ L)).Splits)]

/-- A simple reduced root supplies an actual inertia-fixed root. -/
theorem inertia_fixed_root_of_simple_reduction (hm : f.Monic)
    (hs : (ThreeTerm.overQ f).Separable)
    (P : Ideal (𝓞 L)) [P.IsMaximal]
    (x : 𝓞 L ⧸ P)
    (hx : (f.map (algebraMap ℤ (𝓞 L ⧸ P))).rootMultiplicity x = 1) :
    ∃ β : (ThreeTerm.overQ f).rootSet L,
      ∀ σ ∈ P.inertia Gal(L/ℚ), σ (β : L) = β := by
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let ρ : 𝓞 L →+* F := Ideal.Quotient.mk P
  let r : (ThreeTerm.overQ f).rootSet L → F := fun i => ρ (ThreeTerm.integralRoot hm i)
  have hfac : f.map (algebraMap ℤ F) = ∏ i, (X-C (r i)) := by
    have ha : ρ.comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ F := by ext; simp
    rw [← ha, ← Polynomial.map_map, ThreeTerm.integral_factor hm hs hL.out,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, r]
  have hcard : #(univ.filter fun i => x = r i) = 1 := by rw [fiber_card hfac, hx]
  obtain ⟨β, hβ⟩ := card_pos.mp (by omega : 0 < #(univ.filter fun i => x = r i))
  have hβr : x = r β := (mem_filter.mp hβ).2
  refine ⟨β, ?_⟩
  intro σ hσ
  have hρ : r ((Transfer.act (ThreeTerm.overQ f) L σ) β) = r β := by
    have hi : ThreeTerm.integralRoot hm ((Transfer.act (ThreeTerm.overQ f) L σ) β) =
        σ • ThreeTerm.integralRoot hm β :=
      RingOfIntegers.ext (Gal.galActionHom_restrict (ThreeTerm.overQ f) L σ β)
    unfold r
    rw [hi]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hσ _))
  have heq : (Transfer.act (ThreeTerm.overQ f) L σ) β = β :=
    card_le_one.mp hcard.le _ (by simp [hρ, hβr]) _ hβ
  exact (Gal.galActionHom_restrict (ThreeTerm.overQ f) L σ β).symm.trans
    (congrArg Subtype.val heq)

private theorem closure_swap {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Perm α} (hσ : σ.IsSwap) (hτ : τ ∈ Subgroup.closure {σ}) :
    τ = 1 ∨ τ.IsSwap := by
  rw [← Subgroup.zpowers_eq_closure] at hτ
  have h := mem_zpowers_iff_mem_range_orderOf.mp hτ
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
  have hi2 : i < 2 := by simpa only [Finset.mem_range, hσ.orderOf] using hi
  interval_cases i <;> simp_all

/-- Convert the subgroup-level inertia conclusion into the permutation
statement used by the normal-closure criterion. -/
theorem inertia_action_of_image (P : Ideal (𝓞 L))
    (h : ThreeTerm.inertiaImage f P = ⊥ ∨
      ∃ τ : Perm ((ThreeTerm.overQ f).rootSet L),
        τ.IsSwap ∧ ThreeTerm.inertiaImage f P = Subgroup.closure {τ}) :
    ∀ σ ∈ P.inertia Gal(L/ℚ),
      toPermHom Gal(L/ℚ) ((ThreeTerm.overQ f).rootSet L) σ = 1 ∨
        (toPermHom Gal(L/ℚ) ((ThreeTerm.overQ f).rootSet L) σ).IsSwap := by
  intro σ hσ
  have hg : Transfer.act (ThreeTerm.overQ f) L σ ∈ ThreeTerm.inertiaImage f P := ⟨σ, hσ, rfl⟩
  have he : Transfer.act (ThreeTerm.overQ f) L σ =
      toPermHom Gal(L/ℚ) ((ThreeTerm.overQ f).rootSet L) σ :=
    Equiv.ext fun x => Subtype.ext (Gal.galActionHom_restrict (ThreeTerm.overQ f) L σ x)
  rcases h with h | ⟨τ, hτ, h⟩
  · rw [h, Subgroup.mem_bot, he] at hg
    exact Or.inl hg
  · rw [h] at hg
    simpa only [he] using closure_swap hτ hg

end TaylorGalois.Tail
