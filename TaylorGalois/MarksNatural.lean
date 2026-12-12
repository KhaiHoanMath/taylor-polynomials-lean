import TaylorGalois.MarksDirichlet
import TaylorGalois.MarksUnweight
import TaylorGalois.TauberianPrimeIdeal

/-!
# Natural density of irreducible reductions and Theorem D

The weighted prime ideal theorem and the rational prime count yield
relative natural density by comparison with the error in partial summation.
Applying the mark expansion to the full-cycle class gives proportion
`1/n` in every nonexceptional degree.
-/

namespace TaylorGalois.Marks

open Central Equiv Filter Topology

theorem primeNormNatural : PrimeNormNatural :=
  primeNormNatural_of_weighted weighted_prime_norm_limit

theorem prime_norm_average (K : Type) [Field K] [NumberField K] :
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N, (Nat.card (PrimesOfNorm K p):ℝ)) /
      (Nat.primeCounting N:ℝ)) atTop (𝓝 1) :=
  primeNormNatural K

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Natural density for unions of conjugacy classes invariant under
replacement by another generator of the same cyclic subgroup. -/
theorem natural_frobenius (S : Gal(K/ℚ) → Prop) (hS : RationalClass K S) :
    RelativePrimeDensity (HasArithmeticFrobenius K S)
      ((Nat.card {x // S x}:ℝ) / Nat.card Gal(K/ℚ)) :=
  natural_of_prime_norms K primeNormNatural S hS

theorem full_cycle_natural {β : Type*} [Fintype β] [DecidableEq β]
    (φ : Gal(K/ℚ) →* Perm β) (hφ : Function.Bijective φ)
    {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card β = n) :
    RelativePrimeDensity (HasArithmeticFrobenius K
      (fun x => (φ x).cycleType = {n})) (1/(n:ℝ)) :=
  full_cycle_natural_of_prime_norms K primeNormNatural φ hφ hn hc

end TaylorGalois.Marks

namespace TaylorGalois.Central

open Binomial Marks

theorem reduction_density {n : ℕ} (hn : 1 ≤ n) (he : ¬ Exceptional n) :
    RelativePrimeDensity (fun p => Irreducible (centralReciprocal (ZMod p) n)) (1/(n:ℝ)) :=
  reduction_natural_of_prime_norms primeNormNatural hn he

theorem reductions {n : ℕ} (hn : 1 ≤ n) :
    ((∃ p : ℕ, p.Prime ∧ Irreducible (centralReciprocal (ZMod p) n)) ↔ ¬ Exceptional n) ∧
    (¬ Exceptional n → RelativePrimeDensity
      (fun p => Irreducible (centralReciprocal (ZMod p) n)) (1/(n:ℝ))) :=
  ⟨irreducible_reduction_iff hn, reduction_density hn⟩

/-- Theorem D. Classification over the rationals, base change to a
number field, and the exact existence and natural density of primes
giving irreducible reductions of the monic reciprocal. -/
theorem theorem_D (F : Type*) [Field F] [NumberField F] :
    (∀ n, 1 ≤ n → ExactGroup n) ∧
    (∀ n, PrimeSupply.ramificationBound F ≤ n → FieldGroup F n) ∧
    ∀ n, 1 ≤ n →
      ((∃ p : ℕ, p.Prime ∧ Irreducible (centralReciprocal (ZMod p) n)) ↔ ¬ Exceptional n) ∧
      (¬ Exceptional n → RelativePrimeDensity
        (fun p => Irreducible (centralReciprocal (ZMod p) n)) (1/(n:ℝ))) :=
  ⟨fun _ => exact_all, fun _ => field_of_ramificationBound F, fun _ => reductions⟩

end TaylorGalois.Central
