import TaylorGalois.PrimeSupplyBudgetPolynomial
import TaylorGalois.PrimeSupplyBudgetGroup

/-!
# Effective Galois groups for polynomially weighted tails

The explicit coefficient-height threshold suffices for alternating
containment in every reduced denominator. Only primes dividing the
top value of the coefficient polynomial need be excluded. There are
at most its degree many such primes above the section degree, within
the effective exclusion allowance proved in `PrimeSupplyBudgetGroup`.
-/

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Finset Polynomial
open scoped Classical

variable {a : ℤ} {b n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}

/-- At the existing explicit coefficient-height bound, polynomial
tails over every number field are irreducible and contain the alternating
group for every reduced denominator at least two. Odd degrees have full
symmetric group. The threshold is independent of the factorial power. -/
theorem group_at_explicitThreshold (F : Type*) [Field F] [NumberField F]
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a b A D J r u)
    (hk₀ : specialNumerator A a b ≠ 0)
    (hn : explicitThreshold F a b A D J u ≤ n) :
    let g := (∑ i ∈ range (n + 1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  simp only [explicitThreshold, max_le_iff] at hn
  obtain ⟨hl, hF, hD', hJ, hk, hd, hm, hpre⟩ := hn
  have hr : UnramifiedAbove F n :=
    fun p hp hpn ↦ (ramificationBound_spec F).2 p hp (hF.trans_lt hpn)
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n :=
    max_le_iff.mp ((le_sup (f := fun i ↦ max (u i).num.natAbs (u i).den)
      (mem_range.mpr hi)).trans hpre)
  obtain ⟨E, hE, hw⟩ := explicit_exclusions ha hb hD hu he hk₀
    (by unfold bound at hl; omega) hD' hJ hk hm hpre'
  have hc : E.card + 2 ≤ n.sqrt :=
    (Nat.add_le_add_right hE 2).trans (Nat.le_sqrt'.mpr hd)
  have hu' := fun i (_ : i ≤ n) ↦ weights_ne ha hb hu i
  rw [← row_weights ha hb n]
  exact group_of_card F ha hb hl hr hu' hc (fun p j _ ↦ hw p j)

end TaylorGalois.Reciprocal.PolynomialWeights
