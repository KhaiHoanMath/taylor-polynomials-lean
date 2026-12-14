import TaylorGalois.FactorialLeadingBound
import TaylorGalois.FactorialSmoothDensity

/-!
# Factors of bounded degree in fixed factorial shifts

For each fixed shift and each fixed degree bound, the sections having a
nonconstant factor within that bound form a set of density zero. This
is the smoothness step in the fixed-shift exponential argument.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Finset Filter Topology Frequency
open scoped Classical

/-- The degree-`n` section of the fixed factorial shift `s`. -/
def shiftedExpSection (s n : ℕ) : ℚ[X] := sectionPoly 1 s n (fun _ => 1)

/-- A section has a nonconstant rational factor of degree at most `M`. -/
def hasBoundedFactor (s M n : ℕ) : Prop :=
  ∃ g : ℚ[X], g ∣ shiftedExpSection s n ∧ 0 < g.natDegree ∧ g.natDegree ≤ M

/-- Every prime factor of the last `k` consecutive factorial arguments
is at most `k+s` when a degree-`k` factor exists. -/
theorem shifted_factor_tail_primes {s n p : ℕ} {g : ℚ[X]}
    (hg : g ∣ shiftedExpSection s n) (hk : 0 < g.natDegree) (hp : p.Prime)
    (hpd : p ∣ (n+s).descFactorial g.natDegree) : p ≤ g.natDegree+s := by
  by_contra! hpk
  have H := factor_tail_prime_power_dvd (m := 1) (s := s) (n := n)
    (b := fun _ => 1) hp (by decide) (by norm_num) (by norm_num) hg hk
    (by simpa only [one_mul] using hpk) (r := 1)
    (by simpa only [one_mul,pow_one] using hpd)
  exact hp.not_dvd_one (by simpa using H)

/-- A bounded-degree factor forces the shifted endpoint to be smooth. -/
theorem bounded_factor_shift_smooth {s M n : ℕ} (h : hasBoundedFactor s M n) :
    n+s ∈ Nat.smoothNumbers (M+s+1) := by
  obtain ⟨g,hg,hk,hM⟩ := h
  apply Nat.mem_smoothNumbers'.mpr
  intro p hp hpd
  by_contra! hpK
  have H := factor_top_prime_dvd (m := 1) (s := s) (n := n)
    (b := fun _ => 1) hp (by decide) (by norm_num) (by norm_num) hg hk
    (by simpa only [one_mul] using (show g.natDegree+s < p by omega))
    (by simpa only [one_mul] using hpd)
  exact hp.not_dvd_one (by simpa using H)

/-- An explicit square-root bound for sections with a factor of bounded
degree, valid for every factorial shift. -/
theorem bounded_factor_count (s M N : ℕ) :
    ((Icc 1 N).filter (hasBoundedFactor s M)).card ≤
      2^(M+s+1).primesBelow.card*(N+s).sqrt := by
  classical
  refine le_trans ?_ (Factorial.shifted_smooth_count s (M+s+1) N)
  apply card_le_card
  intro n hn
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1,bounded_factor_shift_smooth hn.2⟩

/-- For fixed shift and fixed bound, sections admitting a nonconstant
factor of degree at most that bound have natural density zero. -/
theorem bounded_factor_frequency_zero (s M : ℕ) :
    Tendsto (freq {n | hasBoundedFactor s M n}) atTop (𝓝 0) :=
  Factorial.frequency_zero_of_eventually_shifted_smooth
    (s := s) (K := M+s+1) (Eventually.of_forall fun _ => bounded_factor_shift_smooth)

end TaylorGalois.Mittag
