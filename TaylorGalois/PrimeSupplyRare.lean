import TaylorGalois.PrimeSupplyPolynomial

/-!
# Arrays with a subexponential product of excluded primes

The common input to the two-cycle argument and to the discriminant sieve
is a set of primes that can be discarded in each row. It need only absorb
failures of the three vertex conditions and of integrality at other indices.
In particular polynomial weights can give nonunits at many more primes
than the set of necessary exclusions.
-/

namespace TaylorGalois.Reciprocal
open Filter Finset Polynomial PrimeSupply
open scoped Topology Classical

variable {a : ℤ} {b c n K : ℕ} {C : ℝ} {v : ℕ → ℕ → ℚ} {u : ℕ → ℚ}

/-- For every fixed K, all sufficiently large rows admit a set E of
exceptional primes whose product is at most 2^(n/K). -/
def Rare (a : ℤ) (b c : ℕ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∀ K : ℕ, 0 < K → ∀ᶠ n : ℕ in atTop, ∃ E : Finset ℕ,
    (∀ p ∈ E, p.Prime ∧ n < p) ∧ (∏ p ∈ E, p) ≤ 2^(n/K) ∧
    ∀ p j : ℕ, n+c < p → p ∉ E → Witness a b n p j → GoodWeights n p j (v n)

/-- The logarithmic loss hypothesis in Corollary 4.12 suffices. -/
theorem rare_of_subexponential (a : ℤ) (b : ℕ) (hC : 0 ≤ C)
    (v : ℕ → ℕ → ℚ) (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0)
    (hl : Tendsto (fun n => Real.log (badProduct C n (v n)) / (n:ℝ)) atTop (𝓝 0)) :
    Rare a b ⌊C⌋₊ v := by
  intro K hK
  filter_upwards [eventually_ge_atTop 1, eventually_badProduct_le hK v hl] with n hn hle
  refine ⟨badPrimes C n (v n), ?_, hle, fun _ _ hp he w ↦
    goodWeights_outside_badPrimes (hv n hn) hp he w⟩
  intro p hp
  have hlp := (mem_badPrimes.mp hp).1
  exact ⟨badPrimes_prime hp, by exact_mod_cast (show (n:ℝ) < p by linarith)⟩

/-- The exceptional set for polynomial weights may be restricted to
the prime divisors of a single integral evaluation. -/
theorem PolynomialWeights.rare (hb : 0 < b) (P : ℚ[X]) (r : ℕ)
    (hP : P.eval (-(a:ℚ)/b) ≠ 0) (hu : ∀ i, u i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop, u i = P.eval (i:ℚ) / (i.factorial:ℚ)^r) :
    Rare a b 0 (fun _ ↦ u) := by
  intro K hK
  obtain ⟨_,hw⟩ := PolynomialWeights.eventually_good hK hb P r hP hu he
  filter_upwards [hw] with n hn
  obtain ⟨E,hE,_,hl,hgood⟩ := hn
  exact ⟨E,hE,hl,fun p j _ ↦ hgood p j⟩

/-- Irreducibility follows already from a single fixed exponential
allowance. -/
theorem Rare.eventually_irreducible (hr : Rare a b c v)
    (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, Irreducible ((row a b n (v n)).map (Rat.castHom F)) := by
  filter_upwards [hr 32 (by decide), eventually_ge_atTop (bound a b c),
    eventually_unramifiedAbove F] with n hg hn hF
  obtain ⟨E,hE,hl,hgood⟩ := hg
  have hs : (∅ : Finset ℕ).card + 3 ≤ n.sqrt := by
    rw [card_empty]
    apply Nat.le_sqrt.mpr
    unfold bound at hn
    omega
  exact row_irreducible_of_good_weights F h hb hn hF (hv n (by unfold bound at hn; omega))
    (fun p hp ↦ (hE p hp).1) hl hs (fun p j hp he _ ↦ hgood p j hp he)

end TaylorGalois.Reciprocal
