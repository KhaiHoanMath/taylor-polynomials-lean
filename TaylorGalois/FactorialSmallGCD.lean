import TaylorGalois.FactorialAlternating

/-! # The explicit irreducibility range with gcd at most two -/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Central

variable {k n : ℕ} {ε : ℕ → ℚ}

/-- Bertrand's postulate already suffices for all factorial exponents when
the degree and exponent have gcd at most two. -/
theorem irreducible_of_gcd_le_two (hε : Signs ε) (hk : 0 < k)
    (hn : 0 < n) (hkn : 2*k ≤ n) (hg : n.gcd k ≤ 2) :
    Irreducible (sectionPoly k n ε) := by
  by_cases hc : n.Coprime k
  · exact irreducible_of_coprime hε hk hn hc
  have hg0 : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k hn
  have hg2 : n.gcd k=2 := by change n.gcd k ≠ 1 at hc; omega
  have h2 : 2 ∣ n := hg2 ▸ Nat.gcd_dvd_left n k
  have he : n/2*2=n := Nat.div_mul_cancel h2
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  apply irreducible_of_prime hε hk hp (by omega) (by omega) (by omega)
  rw [hg2]
  omega

/-- The corresponding unconditional alternating containment over every
number field at the exact degree and ramification cutoff. -/
theorem alternating_field_of_gcd_le_two (F : Type*) [Field F] [NumberField F]
    (hε : Signs ε) (hk : 0 < k) (hn : 50 ≤ n) (hkn : 2*k ≤ n)
    (hF : baseBound F ≤ n) (hg : n.gcd k ≤ 2) :
    alt ((sectionPoly k n ε).map (algebraMap ℚ F)) ≤
      image ((sectionPoly k n ε).map (algebraMap ℚ F)) :=
  alternating_field F hε hk hn hkn hF (irreducible_of_gcd_le_two hε hk (by omega) hkn hg)

end TaylorGalois.Factorial
