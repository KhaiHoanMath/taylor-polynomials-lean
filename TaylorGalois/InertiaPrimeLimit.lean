import TaylorGalois.InertiaPrimeNorm
import TaylorGalois.PrimeZetaLog

/-!
# Logarithmic limit for primes of residue degree one
-/

open NumberField IsDedekindDomain Filter Topology

namespace TaylorGalois.PrimeZeta

/-- Rational primes weighted by the number of ideals of that absolute norm
have logarithmic limit one for every number field. -/
theorem prime_norm_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun s : ℝ => (∑' p : ℕ, if p.Prime then
      (Nat.card {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.absNorm = p} : ℝ) * (p:ℝ)^(-s)
      else 0) / Real.log (1/(s-1))) (𝓝[>] 1) (𝓝 1) :=
  prime_norm_limit_of_prime_ideal_limit K (prime_ideal_limit K)

end TaylorGalois.PrimeZeta
