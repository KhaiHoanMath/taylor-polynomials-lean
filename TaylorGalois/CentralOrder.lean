import TaylorGalois.NewtonOrder
import TaylorGalois.AffineSplitting

/-! # Galois order divisibility for central-binomial sections -/

namespace TaylorGalois.Central
open Polynomial Binomial Reciprocal

/-- The index need not itself be prime. The proof realizes a root
of the shifted row inside the original splitting field. -/
theorem divides {n j : ℕ} (hn : 2 ≤ n) (hp : (2*j+1).Prime)
    (hl : n < 2*j+1) (hu : j ≤ n) :
    j ∣ Nat.card (central ℚ n).Gal := by
  let K := (central ℚ n).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (central ℚ n)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have : Fact (2*j+1).Prime := ⟨hp⟩
  have w : Witness 1 2 n (2*j+1) j := by
    simpa [show (2*j+1)/2 = j by omega] using half_witness hn hp hl (by omega)
  have h := w.twoEdge (u := multiplier n) (fun _ hi => multiplier_ne_zero hi)
    (fun _ hi => multiplier_unit hp hl hi)
  exact h.dvd_order K (central_row_splits n)

/-- Divisibility simultaneously at every prime in the interval. -/
theorem large_prime_divides {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hl : n < p) (hu : p ≤ 2*n+1) :
    p/2 ∣ Nat.card (central ℚ n).Gal := by
  have hp' : 2*(p/2)+1 = p := by
    have := hp.eq_two_or_odd
    omega
  exact divides (j := p/2) hn (by rwa [hp']) (by omega) (by omega)

end TaylorGalois.Central
