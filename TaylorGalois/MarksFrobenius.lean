import TaylorGalois.MarksField
import TaylorGalois.MarksDensity

/-!
# Frobenius densities for rational conjugacy classes

For each cyclic subgroup, a fixed coset corresponds to a prime of norm
`p` in the fixed field. After removing a finite set of primes, the mark
expansion therefore turns the indicator into a linear combination of
prime counts in number fields. In particular no density assumption on
the conjugacy classes themselves is needed.
-/

namespace TaylorGalois.Marks

open Finset Filter Topology NumberField IntermediateField Subgroup Central
open scoped Classical
noncomputable section

/-- Number of prime ideals of absolute norm `p`, viewed as a real weight. -/
def normPrimeCount (K : Type) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  Nat.card (PrimesOfNorm K p)

/-- Logarithmic prime-norm estimate for number fields. -/
def PrimeNormDirichlet : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Tendsto (fun s : ℝ => (∑' p, primeTerm (normPrimeCount K) s p) /
      Real.log (1/(s-1))) (𝓝[>] 1) (𝓝 1)

/-- Prime ideal theorem restricted to absolute norms that are primes. -/
def PrimeNormNatural : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], NaturalMean (normPrimeCount K) 1

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- The classes detectable by rational permutation characters. -/
def RationalClass (S : Gal(K/ℚ) → Prop) : Prop :=
  ∀ x y g : Gal(K/ℚ), (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers y →
    (S x ↔ S y)

/-- An expansion valid simultaneously at all but finitely many rational
primes. Each coefficient concerns a fixed field independent of the prime. -/
theorem prime_expansion (S : Gal(K/ℚ) → Prop) (hS : RationalClass K S) :
    ∃ w : Gal(K/ℚ) → ℝ,
      (∑ y, w y) = (Nat.card {x // S x}:ℝ) / Nat.card Gal(K/ℚ) ∧
      ∀ᶠ p : ℕ in atTop, p.Prime →
        primeIndicator (HasArithmeticFrobenius K S) p =
          ∑ y, w y * normPrimeCount (fixedField (zpowers y)) p := by
  let f : Gal(K/ℚ) → ℚ := fun x => if S x then 1 else 0
  have hf : Invariant f := by
    intro x y g hg
    simp only [f,hS x y g hg]
  obtain ⟨w,hw⟩ := expand f hf
  refine ⟨fun y => (w y:ℝ),?_,?_⟩
  · rw [← Rat.cast_sum,average hw]
    simp only [f,sum_boole,Rat.cast_div,Rat.cast_natCast,
      Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hev := eventually_all.mpr
    (fun y : Gal(K/ℚ) => fixed_points_of_frobenius K (zpowers y))
  filter_upwards [hev] with p hmark hp
  obtain ⟨σ,hσ,hm⟩ : ∃ σ : Gal(K/ℚ), (S σ ↔ HasArithmeticFrobenius K S p) ∧
      ∀ y : Gal(K/ℚ), mark (zpowers y) σ = Nat.card (PrimesOfNorm (fixedField (zpowers y)) p) := by
    by_cases h : HasArithmeticFrobenius K S p
    · obtain ⟨k,hk,hfin,hchar,ρ,σ,hs,hf⟩ := h
      exact ⟨σ,⟨fun _ => ⟨k,hk,hfin,hchar,ρ,σ,hs,hf⟩,fun _ => hs⟩,fun y =>
        hmark y hp k ρ σ hf⟩
    · obtain ⟨k,hk,hfin,hchar,ρ,σ,hf⟩ := exists_arithFrob K hp
      exact ⟨σ,⟨fun hs => ⟨k,hk,hfin,hchar,ρ,σ,hs,hf⟩,fun hs => (h hs).elim⟩,fun y =>
        hmark y hp k ρ σ hf⟩
  have hr := congrArg (Rat.cast : ℚ → ℝ) (hw σ)
  simpa only [f,apply_ite (Rat.cast : ℚ → ℝ),hσ,Rat.cast_one,Rat.cast_zero,
    Rat.cast_sum,Rat.cast_mul,hm,Rat.cast_natCast,primeIndicator,normPrimeCount] using hr

/-- Dirichlet-density transfer from number fields to rational classes. -/
theorem dirichlet_of_prime_norms (h : PrimeNormDirichlet)
    (S : Gal(K/ℚ) → Prop) (hS : RationalClass K S) :
    RelativeDirichletDensity (HasArithmeticFrobenius K S)
      ((Nat.card {x // S x}:ℝ) / Nat.card Gal(K/ℚ)) := by
  obtain ⟨w,hw,he⟩ := prime_expansion K S hS
  have hc (y : Gal(K/ℚ)) : DirichletMean (normPrimeCount (fixedField (zpowers y))) 1 :=
    ⟨fun _ hs => PrimeZeta.summable_prime_norms _ hs,h _⟩
  rw [← hw]
  exact dirichletMean_iff.mp ((DirichletMean.linear hc w).congr
    (he.mono fun _ h hp => (h hp).symm))

/-- Natural-density transfer from number fields to rational classes. -/
theorem natural_of_prime_norms (h : PrimeNormNatural)
    (S : Gal(K/ℚ) → Prop) (hS : RationalClass K S) :
    RelativePrimeDensity (HasArithmeticFrobenius K S)
      ((Nat.card {x // S x}:ℝ) / Nat.card Gal(K/ℚ)) := by
  obtain ⟨w,hw,he⟩ := prime_expansion K S hS
  have hc (y : Gal(K/ℚ)) : NaturalMean (normPrimeCount (fixedField (zpowers y))) 1 := h _
  rw [← hw]
  exact naturalMean_iff.mp ((NaturalMean.linear hc w).congr
    (he.mono fun _ h hp => (h hp).symm))

end
end TaylorGalois.Marks
