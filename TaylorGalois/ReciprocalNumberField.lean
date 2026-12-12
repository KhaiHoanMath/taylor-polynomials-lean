import TaylorGalois.ReciprocalPlaces
import TaylorGalois.ReciprocalHalf

/-! # Irreducibility of reciprocal rows over unramified number fields -/

open Polynomial Finset NumberField IsDedekindDomain
namespace TaylorGalois.Reciprocal

variable {K : Type*} [Field K] [CharZero K] {n p q j k : ℕ} {a : ℤ} {b : ℕ}
  {u : ℕ → ℚ}

theorem TwoEdge.baseChange {v : DiscreteOrder K} {w : DiscreteOrder ℚ} {f : ℚ[X]}
    (hf : TwoEdge w f j) (hv : ∀ x : ℚ, x ≠ 0 → v.val x = w.val x) :
    TwoEdge v (f.map (Rat.castHom K)) j := by
  have hc : ∀ i, (f.map (Rat.castHom K)).coeff i = (f.coeff i : K) :=
    fun i => coeff_map (Rat.castHom K) i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; exact Rat.cast_ne_zero.mpr hf.constant_ne
  · rw [hc, hv _ hf.constant_ne, hf.constant_val]
  · rw [← coeff_natDegree, natDegree_map_eq_of_injective (Rat.castHom K).injective, hc,
      coeff_natDegree, hv _ (leadingCoeff_ne_zero.mpr hf.ne_zero)]
    exact hf.leading_nonpos
  · rw [hc]; exact Rat.cast_ne_zero.mpr hf.special_ne
  · rw [hc, hv _ hf.special_ne, hf.special_val]
  · intro i hi hn
    rw [hc, Rat.cast_ne_zero] at hn
    rw [hc, hv _ hn]
    exact hf.integral i hi hn

/-- The irreducibility conclusion of Theorem B over a number field as soon as
the two specified primes are available and are unramified in the field. -/
theorem row_irreducible_field (K : Type*) [Field K] [NumberField K]
    (wp : Witness a b n p j) (wq : Witness a b n q k) (hne : j ≠ k) (hs : j + k ≠ n)
    (hpK : ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ P.asIdeal ^ 2)
    (hqK : ∀ P : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∉ P.asIdeal ^ 2)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hp : ∀ i ≤ n, padicValRat p (u i) = 0) (hq : ∀ i ≤ n, padicValRat q (u i) = 0) :
    Irreducible ((row a b n u).map (Rat.castHom K)) := by
  obtain ⟨v, hv⟩ := exists_order K wp.prime hpK
  obtain ⟨w, hw⟩ := exists_order K wq.prime hqK
  exact ((wp.twoEdge hu hp).baseChange hv).irreducible
    ((wq.twoEdge hu hq).baseChange hw) hne (by
      rwa [natDegree_map_eq_of_injective (Rat.castHom K).injective, wp.degree hu])

theorem half_map (n : ℕ) (u : ℕ → ℚ) :
    (∑ i ∈ range (n+1), monomial i ((u i : K) / (2 * (i : K) + 1))) =
      (row 1 2 n u).map (Rat.castHom K) := by
  rw [← half_eq_row]
  ext i
  rw [coeff_map]
  simp [finsetSum_coeff, coeff_monomial, apply_ite (Rat.castHom K)]

/-- Proposition on uniform half-integral rows, irreducibility part.
For each degree only the primes strictly larger than it are relevant. -/
theorem half_irreducible_field (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (hn : 1 ≤ n) (hK : UnramifiedAbove K n) (u : ℕ → ℚ)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    Irreducible (∑ i ∈ range (n+1), monomial i ((u i : K) / (2 * (i : K) + 1))) := by
  rw [half_map]
  by_cases he : n = 1
  · subst n
    have w : Witness 1 2 1 3 1 :=
      ⟨by decide, by decide, by decide, by decide, by decide, 1, by decide, by decide⟩
    have hne : row 1 2 1 u ≠ 0 :=
      fun h => w.coeff_ne hu (le_refl 1) (by simp [h])
    have hne' : (row 1 2 1 u).map (Rat.castHom K) ≠ 0 :=
      fun h => hne ((Polynomial.map_injective (Rat.castHom K) (Rat.castHom K).injective)
        (h.trans (Polynomial.map_zero _).symm))
    apply irreducible_of_degree_eq_one
    rw [degree_eq_natDegree hne', natDegree_map_eq_of_injective (Rat.castHom K).injective,
      w.degree hu]
    simp
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨p, q, hp, hq, hl, hlt, hr⟩ := TaylorGalois.Primes.two hn₂
  have h₁ := half_witness hn₂ hp hl (by omega)
  have h₂ := half_witness hn₂ hq (hl.trans hlt) hr
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  exact row_irreducible_field K h₁ h₂ (by omega) (by omega) (hK p hp hl)
    (hK q hq (hl.trans hlt)) hu (hv p hp hl) (hv q hq (hl.trans hlt))

end TaylorGalois.Reciprocal
