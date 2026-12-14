import TaylorGalois.HalfHighSelection
import TaylorGalois.HalfHighKernelBounds

/-! # Unrestricted block-factor witnesses above the exact half-integral margin -/

namespace TaylorGalois.Primes.HalfHigh
open PrimeSupply Reciprocal

/-- Every factorization of the degree admits an upper-window Newton
index avoiding both block factors. There is no condition on the small
prime divisors of the degree or on the numerator modulo those primes. -/
theorem avoiding_witness {a : ℤ} {n m r : ℕ} {E : Finset ℕ}
    (hn : 2^80 ≤ n) (ha : a.natAbs.Coprime 2) (habs : 100*a.natAbs ≤ n)
    (hE : E.card ≤ n.sqrt/10+6) (hm : 2 ≤ m) (hmr : m ≤ r) (he : m*r=n) :
    ∃ p j, Witness a 2 n p j ∧ 3*n < 2*p ∧ p ∉ E ∧
      2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧ n < 2*j ∧ a+2*(j:ℤ)=p :=
  avoiding_witness_of_products hn ha habs hE hm hmr he (high_total_product hn)
    (fun _ _ hd hr => high_residue_product hn hd hr)

end TaylorGalois.Primes.HalfHigh
