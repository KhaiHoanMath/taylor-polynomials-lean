import TaylorGalois.PrimeSupplyRare
import TaylorGalois.PrimeSupplyRobust

/-!
# Alternating and symmetric Galois groups with exceptional primes

The two numerical tests survive a sufficiently small exponential loss.
For polynomial weights we only need integrality away from the three
vertices of a Newton polygon, so it suffices to remove the prime
divisors of the single top evaluation.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Filter Finset Polynomial
open scoped Classical Topology

variable {a : ℤ} {b n c : ℕ} {C : ℝ} {u : ℕ → ℚ}
variable (F : Type*) [Field F] [NumberField F]

/-- The two numerical tests, using only good weights at each supporting
prime, give both large-group conclusions. -/
theorem large_image_of_tests (hn : 40 ≤ n) (hF : UnramifiedAbove F n)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hi : Irreducible ((row a b n u).map (Rat.castHom F))) {E : Finset ℕ}
    (ht : Inertia.Tests (fun j ↦ ∃ p, Witness a b n p j ∧ n+c < p ∧ p ∉ E) n)
    (hw : ∀ p j, n+c < p → p ∉ E → Witness a b n p j → GoodWeights n p j u) :
    let g := (row a b n u).map (Rat.castHom F)
    Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  have hd : ((row a b n u).map (Rat.castHom F)).natDegree = n := by
    obtain ⟨j,_,_,_,p,w,_⟩ := ht.short
    rw [natDegree_map,w.degree hu]
  refine Inertia.Types.large_image ?_ hi hd hn
  apply ht.mono
  rintro j ⟨p,w,hp,he⟩
  have : Fact p.Prime := ⟨w.prime⟩
  simpa only [w.degree hu] using
    Inertia.twoEdge_cycles (w.twoEdge_weights hu (hw _ _ hp he w))
      (by rw [w.degree hu]; exact w.large) (hF p w.prime w.large) rfl

/-- The common group conclusion for arrays with subexponential exclusions. -/
theorem Rare.eventually_large {v : ℕ → ℕ → ℚ} (hr : Rare a b c v)
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, let g := (row a b n (v n)).map (Rat.castHom F)
      Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨δ,hd,ht⟩ := eventually_tests h hb c
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.log 2 / δ)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK' : 0 < K := Nat.cast_pos.mp ((div_pos hlog hd).trans hK)
  filter_upwards [eventually_ge_atTop 40, eventually_unramifiedAbove F, ht, hr K hK',
    hr.eventually_irreducible F h hb hv] with n hn hF hT hW hi
  obtain ⟨E,hE,hl,hgood⟩ := hW
  have hle : Real.log (∏ p ∈ E, (p:ℝ)) ≤ δ*n := by
    have hm : (∏ p ∈ E, (p:ℝ)) ≤ 2^(n/K) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hl
    have hp : 0 < ∏ p ∈ E, (p:ℝ) := prod_pos fun p h ↦ Nat.cast_pos.mpr (hE p h).1.pos
    refine (Real.log_le_log hp hm).trans ?_
    rw [Real.log_pow]
    have h₁ := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hK).le
      (Nat.cast_nonneg (α:=ℝ) (n/K))
    have h₂ : ((n/K:ℕ):ℝ) * K ≤ n := by exact_mod_cast Nat.div_mul_le_self n K
    linarith [mul_le_mul_of_nonneg_left h₂ hd.le]
  exact ⟨hi, large_image_of_tests F hn hF (hv n (by omega)) hi
    (hT E (fun p hp ↦ (hE p hp).1) hle) hgood⟩

/-- Corollary 4.12, qualitative conclusions for triangular arrays. -/
theorem eventually_large_of_subexponential (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hC : 0 ≤ C) (v : ℕ → ℕ → ℚ) (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0)
    (hl : Tendsto (fun n => Real.log (badProduct C n (v n)) / (n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, let g := (row a b n (v n)).map (Rat.castHom F)
      Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  exact (rare_of_subexponential a b hC v hv hl).eventually_large F h hb hv

namespace PolynomialWeights

/-- Corollary 4.13 for normalized rows. -/
theorem eventually_large_rows (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (P : ℚ[X]) (r : ℕ) (hP : P.eval (-(a:ℚ)/b) ≠ 0) (hu : ∀ i, u i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop, u i = P.eval (i:ℚ) / (i.factorial:ℚ)^r) :
    ∀ᶠ n : ℕ in atTop, let g := (row a b n u).map (Rat.castHom F)
      Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  exact (rare (by omega : 0 < b) P r hP hu he).eventually_large F h hb (fun _ _ i _ ↦ hu i)

/-- Corollary 4.13 for Taylor polynomials, allowing a finite exceptional
prefix and any nonnegative factorial exponent. -/
theorem eventually_large (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (P : ℚ[X]) (r : ℕ) (hP : P.eval (-(a:ℚ)/b) ≠ 0)
    (v : ℕ → ℚ) (hv : ∀ i, v i ≠ 0)
    (he : ∀ᶠ i : ℕ in atTop,
      v i = P.eval (i:ℚ) / (((a:ℚ)/b + i) * (i.factorial:ℚ)^r)) :
    ∀ᶠ n : ℕ in atTop, let g := (∑ i ∈ range (n+1), monomial i (v i)).map (Rat.castHom F)
      Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  obtain ⟨Q, w, hQ, hw, htail, hrow⟩ := normalize_sections h hb P r hP v hv he
  filter_upwards [eventually_large_rows F h hb Q r hQ hw htail] with n hn
  rwa [← hrow n]

end PolynomialWeights
end TaylorGalois.Reciprocal
