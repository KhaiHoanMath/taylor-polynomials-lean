import TaylorGalois.ArithFrob
import TaylorGalois.TailTrinomialInertia
import Mathlib.Algebra.Algebra.ZMod

/-!
# Lifted Frobenius for arbitrary monic integer polynomials

The polynomial need only be separable over the rationals. Its reduction
may have repeated factors. The actual rational root permutation acts by
Frobenius on the residue labels, whose fibers retain all multiplicities.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open NumberField Polynomial Finset
open Tail.ThreeTerm
open scoped Classical

/-- An actual element of the rational Galois image inducing Frobenius,
without a squarefree-reduction hypothesis. -/
theorem frobenius_model {f : ℤ[X]} (hm : f.Monic)
    (hs : (overQ f).Separable) {p : ℕ} [Fact p.Prime] :
    ∃ τ ∈ Central.image (overQ f),
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra (ZMod p) k)
      (r : (overQ f).rootSet (overQ f).SplittingField → k),
      (f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) k) =
        ∏ i, (X-C (r i)) ∧
      (∀ i, r (τ i) = r i ^ p) ∧
      ∀ y : k, Nat.card {i // r i = y} =
        ((f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) k)).rootMultiplicity y := by
  let K := (overQ f).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (overQ f)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let : Fact (((overQ f).map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits _⟩
  obtain ⟨k,hk,hfin,hchar,ρ,σ,hσ⟩ := exists_arithFrob K (Fact.out : p.Prime)
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let r : (overQ f).rootSet K → k := fun i => ρ (integralRoot hm i)
  let u := Gal.restrict (overQ f) K σ
  let τ := Gal.galActionHom (overQ f) K u
  have hf : ∀ i, r (τ i) = r i ^ p := by
    intro i
    change ρ (integralRoot hm (τ i)) = ρ (integralRoot hm i)^p
    rw [←hσ]
    congr 1
    exact RingOfIntegers.ext (Gal.galActionHom_restrict (overQ f) K σ i)
  have hfac : (f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) k) =
      ∏ i, (X-C (r i)) := by
    have ha : ρ.comp (algebraMap ℤ (𝓞 K)) =
        (algebraMap (ZMod p) k).comp (Int.castRingHom (ZMod p)) := Subsingleton.elim _ _
    rw [Polynomial.map_map,←ha,←Polynomial.map_map,
      integral_factor hm hs (SplittingField.splits _),Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  refine ⟨τ,⟨u,rfl⟩,k,hk,hfin,inferInstance,r,hfac,hf,?_⟩
  intro y
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simpa only [eq_comm] using Tail.fiber_card hfac y

end TaylorGalois.RandomPolynomial
