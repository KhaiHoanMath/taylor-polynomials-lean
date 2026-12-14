import TaylorGalois.FactorialShiftedMultipliers
import TaylorGalois.FactorialMittagExceptional

/-!
# The exact low-degree factors behind the shifted exceptional set

The odd and six-free parts are forced to divide the actual leading
multiplier when an expanded factor has degree one or two, respectively.
This is the local arithmetic implication used in Allen--Filaseta's
exception criterion, with no irreducibility assumption.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Nat

theorem oddPart_dvd_of_prime_powers {u A : ℕ} (hu : 0 < u)
    (h : ∀ p r, p.Prime → 2 < p → p^r ∣ u → p^r ∣ A) : oddPart u ∣ A := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp hd
  by_cases hr : r=0
  · simp [hr]
  have hpd : p ∣ oddPart u := (dvd_pow_self p hr).trans hd
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact Nat.not_dvd_ordCompl Nat.prime_two hu.ne' hpd
  exact h p r hp (by have := hp.two_le; omega) (hd.trans (Nat.ordCompl_dvd u 2))

theorem sixPart_dvd_of_prime_powers {u A : ℕ} (hu : 0 < u)
    (h : ∀ p r, p.Prime → 3 < p → p^r ∣ u → p^r ∣ A) : sixPart u ∣ A := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p r hp hd
  by_cases hr : r=0
  · simp [hr]
  have hpd : p ∣ sixPart u := (dvd_pow_self p hr).trans hd
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    exact Nat.not_dvd_ordCompl Nat.prime_two hu.ne'
      (hpd.trans (Nat.ordCompl_dvd (oddPart u) 3))
  have hp3 : p ≠ 3 := by
    intro he
    subst p
    exact Nat.not_dvd_ordCompl Nat.prime_three (oddPart_pos hu).ne' hpd
  exact h p r hp (by have := hp.two_le; omega) (hd.trans (sixPart_dvd u))

/-- An expanded linear factor forces the odd part of the final factorial
argument into the leading multiplier. -/
theorem second_expanded_linear_oddPart_dvd {m n : ℕ} {b : ℕ → ℤ}
    (hm : 0 < m) (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m 1 n b) (hk : 0 < g.natDegree)
    (hK : m*g.natDegree=1) : oddPart (m*n+1) ∣ (b n).natAbs := by
  apply oddPart_dvd_of_prime_powers (by positivity)
  intro p r hp hpk hpd
  exact factor_tail_prime_power_dvd hp hm h0 hb hg hk (by omega)
    (by simpa only [hK,Nat.descFactorial_one] using hpd)

/-- An expanded quadratic factor forces the six-free part of two
consecutive factorial arguments into the leading multiplier. -/
theorem second_expanded_quadratic_sixPart_dvd {m n : ℕ} {b : ℕ → ℤ}
    (hm : 0 < m) (hn : 0 < n) (h0 : (b 0).natAbs=1) (hb : b n ≠ 0) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m 1 n b) (hk : 0 < g.natDegree)
    (hK : m*g.natDegree=2) : sixPart (m*n*(m*n+1)) ∣ (b n).natAbs := by
  apply sixPart_dvd_of_prime_powers (by positivity)
  intro p r hp hpk hpd
  have he : (m*n+1).descFactorial 2=m*n*(m*n+1) := by
    rw [show 2=1+1 by decide,Nat.succ_descFactorial_succ,Nat.descFactorial_one]
    ring
  exact factor_tail_prime_power_dvd hp hm h0 hb hg hk (by omega)
    (by simpa only [hK,he] using hpd)

/-- Outside the manuscript's exact exceptional set, no expanded factor
can have degree one or two. -/
theorem second_factor_expanded_degree_ge_three {m n B : ℕ} {b : ℕ → ℤ}
    (hm : 0 < m) (hn : 0 < n) (h0 : (b 0).natAbs=1) (hb : b n ≠ 0)
    (hB : (b n).natAbs ≤ B) (he : ¬exceptional m B n) {g : ℚ[X]}
    (hg : g ∣ sectionPoly m 1 n b) (hk : 0 < g.natDegree) : 3 ≤ m*g.natDegree := by
  have hKpos : 0 < m*g.natDegree := Nat.mul_pos hm hk
  by_contra! hK
  have hcases : m*g.natDegree=1 ∨ m*g.natDegree=2 := by omega
  rcases hcases with hK | hK
  · apply he
    exact ⟨hn,Or.inl ((Nat.le_of_dvd (Int.natAbs_pos.mpr hb)
      (second_expanded_linear_oddPart_dvd hm h0 hb hg hk hK)).trans hB)⟩
  · apply he
    exact ⟨hn,Or.inr ((Nat.le_of_dvd (Int.natAbs_pos.mpr hb)
      (second_expanded_quadratic_sixPart_dvd hm hn h0 hb hg hk hK)).trans hB)⟩

end TaylorGalois.Mittag
