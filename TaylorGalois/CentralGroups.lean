import TaylorGalois.CentralSign
import TaylorGalois.CentralOrder
import TaylorGalois.PermutationGalois
import TaylorGalois.PrimeWindows
import TaylorGalois.BinomialIrreducible

/-!
# The exact central-binomial groups over the rationals on prime-pair intervals

The alternating lower bound uses ramification and the prime-cycle theorem.
The sign computation then distinguishes the two groups. This route
does not need a classification of primitive groups with two cycles.
-/

open Polynomial
namespace TaylorGalois.Central
open Binomial Reciprocal

/-- A prime pair gives an alternating lower bound for any half-integral
row whose weights are units at all primes above the degree. -/
theorem half_alternating {n : ℕ} (hn : 2 ≤ n) (h : Pair n) (u : ℕ → ℚ)
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    alt (row 1 2 n u) ≤ image (row 1 2 n u) := by
  classical
  obtain ⟨j,hj,hp,hl,hu'⟩ := h
  have : Fact (2*j+1).Prime := ⟨hp⟩
  have hw : Witness 1 2 n (2*j+1) j := by
    simpa [show (2*j+1)/2 = j by omega] using
      half_witness hn hp (by omega) (by omega)
  have hgi := half_irreducible (show 1 ≤ n by omega) u hu hv
  rw [half_eq_row] at hgi
  let f := row 1 2 n u
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hd : f.natDegree = n := hw.degree hu
  exact (gal_alternating_iff_large_prime_dvd (E := f.SplittingField)
    f hgi hgi.separable hj (by omega) (by omega)).mpr
      (hw.twoEdge hu (hv _ hp (by omega))).dvd_gal

theorem alternating_of_pair {n : ℕ} (h : Pair n) :
    alt (central ℚ n) ≤ image (central ℚ n) := by
  classical
  obtain ⟨j,hj,hp,hl,hu⟩ := h
  let f := central ℚ n
  let : Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
    ⟨SplittingField.splits f⟩
  have hd : f.natDegree = n := natDegree_central ℚ n
  exact (gal_alternating_iff_large_prime_dvd (E := f.SplittingField)
    f (central_irreducible (by omega)) (separable_central ℚ n) hj (by omega)
    (by omega)).mpr (divides (by omega) hp (by omega) (by omega))

/-- The actual permutation image, with the exceptional indices as in Theorem D. -/
def ExactGroup (n : ℕ) : Prop :=
  (Exceptional n → image (central ℚ n) = alt (central ℚ n)) ∧
  (¬ Exceptional n → image (central ℚ n) = ⊤)

theorem exact_of_pair {n : ℕ} (h : Pair n) : ExactGroup n := by
  have h' := alternating_of_pair h
  obtain ⟨j,_,_,_,_⟩ := h
  exact classification (by omega) h'

/-- An unconditional, kernel-checked interval of Theorem D. -/
theorem exact_range {n : ℕ} (hl : 26 ≤ n) (hu : n ≤ 10000000) : ExactGroup n :=
  exact_of_pair (prime_pairs n hl hu)

theorem exact_small_range {n : ℕ} (h : (8 ≤ n ∧ n ≤ 9) ∨ (14 ≤ n ∧ n ≤ 21)) :
    ExactGroup n :=
  exact_of_pair (prime_pair_small h)

end TaylorGalois.Central
