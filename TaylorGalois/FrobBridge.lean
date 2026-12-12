import TaylorGalois.Binomial
import TaylorGalois.ArithFrob
import TaylorGalois.FrobAction
import TaylorGalois.FrobProduct
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Galois.Basic

/-!
# Frobenius on the roots of central-binomial polynomials

Inverting each root makes it integral and commutes with the Galois action.
A squarefree reduction of the monic reciprocal therefore detects powers
of an actual element of the rational Galois group.
-/

open NumberField Polynomial

namespace TaylorGalois.Central
open Binomial

noncomputable abbrev residuePoly (p n : ℕ) : (ZMod p)[X] :=
  centralReciprocal (ZMod p) n

/-- A reduction field, a labeling of the reduced roots and an element
of the Galois image inducing Frobenius on the labels. -/
theorem frobenius_model (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p n : ℕ} [Fact p.Prime]
    [hs : Fact (((central ℚ n).map (algebraMap ℚ K)).Splits)] :
    ∃ τ ∈ (Gal.galActionHom (central ℚ n) K).range,
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (_ : Algebra (ZMod p) k)
      (r : (central ℚ n).rootSet K → k),
      (residuePoly p n).map (algebraMap (ZMod p) k) =
        ∏ i : (central ℚ n).rootSet K, (X - C (r i)) ∧
      ∀ i, r (τ i) = r i ^ p := by
  classical
  obtain ⟨k, hk, hfin, hc, ρ, σ, hσ⟩ := exists_arithFrob K (Fact.out : p.Prime)
  let : Algebra (ZMod p) k := ZMod.algebra k p
  let r : (central ℚ n).rootSet K → k := fun i => ρ (invRoot n i)
  let u := Gal.restrict (central ℚ n) K σ
  let τ := Gal.galActionHom (central ℚ n) K u
  have hf : ∀ i, r (τ i) = r i ^ p := by
    intro i
    change ρ (invRoot n (τ i)) = ρ (invRoot n i) ^ p
    rw [← hσ]
    congr 1
    apply Subtype.ext
    change ((τ i).val)⁻¹ = σ (i.val⁻¹)
    rw [map_inv₀]
    exact congrArg Inv.inv (Gal.galActionHom_restrict (central ℚ n) K σ i)
  refine ⟨τ, ⟨u,rfl⟩, k, hk, hfin, inferInstance, r, ?_, hf⟩
  rw [residuePoly, map_centralReciprocal]
  exact frobProduct n hs.out ρ

theorem frobenius_witness (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {p n : ℕ} [Fact p.Prime]
    [hs : Fact (((central ℚ n).map (algebraMap ℚ K)).Splits)]
    (hsep : (residuePoly p n).Separable) :
    ∃ τ ∈ (Gal.galActionHom (central ℚ n) K).range,
      (∀ m : ℕ, τ ^ m = 1 ↔ residuePoly p n ∣ X^(p^m) - X) ∧
      ∀ (m : ℕ) (h : (ZMod p)[X]), h ∣ residuePoly p n → h ∣ X^(p^m) - X →
        h.natDegree ≤ {i | (τ ^ m) i = i}.ncard := by
  obtain ⟨τ, hτ, k, hk, hfin, ha, r, hh, hf⟩ := frobenius_model K (p := p) (n := n)
  exact ⟨τ, hτ, frob_pow_eq_one_iff_dvd hsep hh hf,
    fun _ _ h₁ h₂ => natDegree_le_fixed_frob hsep hh hf h₁ h₂⟩

end TaylorGalois.Central
