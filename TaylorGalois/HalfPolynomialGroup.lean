import TaylorGalois.HalfPolynomialCertificates
import TaylorGalois.HalfFiniteGroup
import TaylorGalois.PrimeSupplyBudgetPolynomialTail

/-!
# The reduced polynomial-weight cutoff on the initial finite range

At most `natDegree A` primes greater than the section degree divide
the leading value `A(n)`. The finite certificates supply two more
primes than that budget, all at coprime interior inertia indices.
This proves precisely the half-integral appendix maximum for `n < 3000`.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Polynomial Finset
open scoped Classical

/-- Coprime inertia witnesses tolerate the indicated finite prime exclusions. -/
theorem half_group_of_coprime_supply (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n d J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}
    (hn : 100 ≤ n) (hs : Primes.HalfPolynomial.Supply a n d)
    (hE : E.card ≤ d) (hJ : 100 * J ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hw : ∀ p j, p ∉ E → J ≤ j → Witness a 2 n p j → GoodWeights n p j u) :
    let g := (row a 2 n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨S, hS, hc⟩ := hs
  have hcard : 1 < (S \ E).card := by
    have hi : (S ∩ E).card ≤ E.card := card_le_card inter_subset_right
    have he := card_sdiff_add_card_inter S E
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hcard
  obtain ⟨hpS, hpE⟩ := mem_sdiff.mp hp
  obtain ⟨hqS, hqE⟩ := mem_sdiff.mp hq
  obtain ⟨hpr, hl, j, hj, hjn, hjhalf, hcop, he⟩ := hc p hpS
  obtain ⟨hqr, hqlo, k, hk, hkn, hkhalf, _, heq⟩ := hc q hqS
  have wp := half_witness_of_equation hn hpr hl hj (by omega) he
  have wq := half_witness_of_equation hn hqr hqlo hk (by omega) heq
  have hwp : GoodWeights n p j u := hw p j hpE (by omega) wp
  have hwq : GoodWeights n q k u := hw q k hqE (by omega) wq
  have hjk : j ≠ k := by
    intro h
    apply hpq
    have : (p : ℤ) = q := by rw [← he, ← heq, h]
    exact_mod_cast this
  have hi := weighted_irreducible F wp wq hjk (by omega) hF hu hwp hwq
  refine ⟨hi, Inertia.large_of_cycles hi ?_ hj hjn hcop ?_⟩
  · rw [natDegree_map, wp.degree hu]
  · have : Fact p.Prime := ⟨hpr⟩
    simpa only [wp.degree hu] using
      Inertia.twoEdge_cycles (wp.twoEdge_weights hu hwp)
        (by rw [wp.degree hu]; exact wp.large) (hF p hpr wp.large) rfl

end TaylorGalois.Reciprocal

namespace TaylorGalois.Reciprocal.PolynomialWeights
open PrimeSupply Polynomial Finset
open scoped Classical

/-- The manuscript's reduced half-integral polynomial-weight maximum,
with no omitted prime-unit hypothesis, throughout the finite range. -/
theorem group_at_half_appendix_bound_finite (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {n D J r : ℕ} {A : ℤ[X]} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime 2) (hD : 0 < D)
    (hu : ∀ i, u i ≠ 0) (he : HasTail a 2 A D J r u)
    (hk₀ : specialNumerator A a 2 ≠ 0)
    (hn : halfThreshold F a 0 ≤ n) (hn' : n < 3000)
    (hJ : 100 * J ≤ n) (hD' : 100 * D ≤ n)
    (hk : 100 * (specialNumerator A a 2).natAbs ≤ n)
    (hd : 100 * (A.natDegree + 2)^2 ≤ n)
    (hm : 100 * ((A.natDegree + 1) * height A) ≤ n)
    (hpre : 100 * prefixHeight u J ≤ n) :
    let g := (∑ i ∈ range (n + 1), monomial i (u i)).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨habs, _, hF⟩ := halfThreshold_spec F hn
  have hn₀ : 100 ≤ n := by nlinarith [Nat.zero_le A.natDegree]
  have hpre' (i : ℕ) (hi : i < J) : (u i).num.natAbs ≤ n ∧ (u i).den ≤ n := by
    have hle := le_sup (f := fun i ↦ max (u i).num.natAbs (u i).den) (mem_range.mpr hi)
    have : prefixHeight u J ≤ n := by omega
    exact max_le_iff.mp (hle.trans this)
  obtain ⟨E, hE, hw⟩ := explicit_exclusions_after_tail ha (by decide) hD hu he hk₀
    (by omega) (by omega) (by omega) (by omega) (by omega) hpre'
  have hs := Primes.HalfPolynomial.supply (nonintegral ha (by decide)) habs hd hn'
  rw [← row_weights ha (by decide) n]
  exact half_group_of_coprime_supply F hn₀ hs hE hJ hF
    (fun i _ ↦ weights_ne ha (by decide) hu i) hw

end TaylorGalois.Reciprocal.PolynomialWeights
