import TaylorGalois.MarksReciprocal
import TaylorGalois.InertiaPrimeLimit

/-!
# Dirichlet density and existence of irreducible reductions

The prime-ideal logarithmic limit and rational mark expansion give the
Dirichlet density for rational classes of arithmetic Frobenius. For the
central reciprocal in a nonexceptional degree `n`, the density is `1/n`.
This also proves the existence criterion for every positive degree.
-/

namespace TaylorGalois.Marks
open Central Equiv

theorem primeNormDirichlet : PrimeNormDirichlet :=
  fun K _ _ => PrimeZeta.prime_norm_limit K

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Dirichlet density for unions of conjugacy classes invariant under
replacement by another generator of the same cyclic subgroup. -/
theorem dirichlet_frobenius (S : Gal(K/ℚ) → Prop) (hS : RationalClass K S) :
    RelativeDirichletDensity (HasArithmeticFrobenius K S)
      ((Nat.card {x // S x}:ℝ) / Nat.card Gal(K/ℚ)) :=
  dirichlet_of_prime_norms K primeNormDirichlet S hS

theorem frobenius_unbounded (S : Gal(K/ℚ) → Prop) (hS : RationalClass K S)
    (hne : ∃ σ, S σ) (B : ℕ) : ∃ p ≥ B, p.Prime ∧ HasArithmeticFrobenius K S p := by
  obtain ⟨σ,hσ⟩ := hne
  have : Nonempty {σ // S σ} := ⟨⟨σ,hσ⟩⟩
  apply (dirichlet_frobenius K S hS).unbounded _ B
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

theorem full_cycle_dirichlet {β : Type*} [Fintype β] [DecidableEq β]
    (φ : Gal(K/ℚ) →* Perm β) (hφ : Function.Bijective φ)
    {n : ℕ} (hn : 2 ≤ n) (hc : Fintype.card β = n) :
    RelativeDirichletDensity (HasArithmeticFrobenius K
      (fun x => (φ x).cycleType = {n})) (1/(n:ℝ)) :=
  full_cycle_dirichlet_of_prime_norms K primeNormDirichlet φ hφ hn hc

end TaylorGalois.Marks

namespace TaylorGalois.Central
open Binomial Marks

theorem reduction_dirichlet_density {n : ℕ} (hn : 1 ≤ n) (he : ¬ Exceptional n) :
    RelativeDirichletDensity (fun p => Irreducible (residuePoly p n)) (1/(n:ℝ)) :=
  reduction_dirichlet_of_prime_norms primeNormDirichlet hn he

/-- Arbitrarily large rational primes give irreducible reductions. -/
theorem reduction_unbounded {n : ℕ} (hn : 1 ≤ n) (he : ¬ Exceptional n) (B : ℕ) :
    ∃ p ≥ B, p.Prime ∧ Irreducible (centralReciprocal (ZMod p) n) :=
  (reduction_dirichlet_density hn he).unbounded (by positivity) B

/-- Exact criterion for the existence of an irreducible reduction. -/
theorem irreducible_reduction_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ p : ℕ, p.Prime ∧ Irreducible (centralReciprocal (ZMod p) n)) ↔ ¬ Exceptional n := by
  constructor
  · rintro ⟨p,hp,hi⟩ he
    exact no_irreducible_reduction he hp hi
  · intro he
    obtain ⟨p,_,hp⟩ := reduction_unbounded hn he 0
    exact ⟨p,hp⟩

theorem reductions_dirichlet {n : ℕ} (hn : 1 ≤ n) :
    ((∃ p : ℕ, p.Prime ∧ Irreducible (centralReciprocal (ZMod p) n)) ↔ ¬ Exceptional n) ∧
    (¬ Exceptional n → RelativeDirichletDensity
      (fun p => Irreducible (residuePoly p n)) (1 / (n:ℝ))) :=
  ⟨irreducible_reduction_iff hn, reduction_dirichlet_density hn⟩

end TaylorGalois.Central
