import TaylorGalois.NewtonOrder
import TaylorGalois.AffineSplitting
import TaylorGalois.BinomialIrreducible
import TaylorGalois.CentralSign
import TaylorGalois.PermutationGalois

/-!
# Two arithmetic witnesses for actual Galois groups

One exceptional index is prime, strictly longer than half of the degree
and leaves three points fixed after isolating the prime cycle. The other
index excludes a factorization. This specializes the local criteria of
sections 3 and 4 without assuming an inertia-cycle or a group-order bound.
-/

namespace TaylorGalois
open Polynomial Reciprocal Binomial Central

variable {a : ℤ} {d n p q j k : ℕ}

/-- A purely arithmetic sufficient condition on a reciprocal row over ℚ. -/
theorem row_alternating (wp : Witness a d n p j) (wq : Witness a d n q k)
    (hne : j ≠ k) (hs : j + k ≠ n) (hj : j.Prime) (hl : n < 2*j) (hu : j+3 ≤ n)
    {u : ℕ → ℚ} (hnz : ∀ i ≤ n, u i ≠ 0)
    (hp : ∀ i ≤ n, padicValRat p (u i) = 0) (hq : ∀ i ≤ n, padicValRat q (u i) = 0) :
    alt (row a d n u) ≤ image (row a d n u) := by
  classical
  have : Fact p.Prime := ⟨wp.prime⟩
  let f := row a d n u
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hi := row_irreducible wp wq hne hs hnz hp hq
  have hd : f.natDegree = n := wp.degree hnz
  exact (gal_alternating_iff_large_prime_dvd (E := f.SplittingField)
    f hi hi.separable hj (by omega) (by omega)).mpr (wp.twoEdge hnz hp).dvd_gal

theorem binomial_alternating (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (wp : Witness a d n p j) (wq : Witness a d n q k)
    (hne : j ≠ k) (hs : j + k ≠ n) (hj : j.Prime) (hl : n < 2*j) (hu : j+3 ≤ n) :
    alt (B ((a : ℚ)/d) n) ≤ image (B ((a : ℚ)/d) n) := by
  classical
  let f := B ((a : ℚ)/d) n
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have h₀ := admissible_rat ℚ hd ha
  have he : f.natDegree = n := natDegree_B h₀ n
  have hi := irreducible_B_of_witnesses hd ha wp wq hne hs
  apply (gal_alternating_iff_large_prime_dvd (E := K)
    f hi hi.separable hj (by omega) (by omega)).mpr
  have hsplit : ((scaled ((a : ℚ)/d) 1 n).map (algebraMap ℚ K)).Splits := by
    rw [scaled_one]
    exact SplittingField.splits f
  have hrow := T_splits h₀ one_ne_zero hsplit
  rw [T_rat_map ℚ a hd] at hrow
  have : Fact p.Prime := ⟨wp.prime⟩
  have h := wp.twoEdge (u := multiplier n) (fun _ hi => multiplier_ne_zero hi)
    (fun _ hi => multiplier_unit wp.prime wp.large hi)
  exact h.dvd_order K (by simpa using hrow)

theorem binomial_even (hd : d ≠ 0) (ha : ¬(d : ℤ) ∣ a)
    (wp : Witness a d n p j) (wq : Witness a d n q k)
    (hne : j ≠ k) (hs : j + k ≠ n) (hj : j.Prime) (hl : n < 2*j) (hu : j+3 ≤ n)
    (he : Even n) :
    let f := B ((a : ℚ)/d) n
    let D := (-1 : ℚ)^(n/2) * a * ((a : ℚ) + d * (n : ℚ))
    (IsSquare D → image f = alt f) ∧ (¬IsSquare D → image f = ⊤) :=
  binomial_classification ℚ hd ha (by omega) he
    (binomial_alternating hd ha wp wq hne hs hj hl hu)

end TaylorGalois
