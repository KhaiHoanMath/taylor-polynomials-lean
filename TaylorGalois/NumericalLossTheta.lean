import TaylorGalois.NumericalLossThetaPacket
import TaylorGalois.NumericalLossThetaDomain
import TaylorGalois.NumericalLossGroup

/-!
# Exact-onset Galois conclusions from the two explicit theta estimates

The remaining analytic assumptions are written as inequalities for actual
prime sums at the two endpoints. The arithmetic profile is constructible
by `Slice.exists_profile`. All remaining deductions, including the short
cycle and number-field Galois conclusion, are proved here at the original
threshold. No unconditional BMOR theorem is claimed.
-/

noncomputable section
namespace TaylorGalois.Primes.NumericalLoss
open Finset Reciprocal Central
open scoped Classical

def widePacket (b c r n : ℕ) : Finset ℕ :=
  intervalPacket (PrimeSupply.modulus b) r
    (6*((b : ℝ)/(8*c))*n) (7*((b : ℝ)/(8*c))*n)

/-- The parameter bounds needed for the exact numerical theta deduction. -/
theorem theta_parameter_margins (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {b c n r : ℕ} {C : ℝ}
    (h : Slice.Profile a b c (PrimeSupply.modulus b) r)
    (hn : PrimeSupply.threshold F a b C ≤ n) :
    (3/16 : ℝ) ≤ (b : ℝ)/(8*c) ∧
      (b : ℝ)/(8*c) ≤ (5/48)*Real.log n := by
  obtain ⟨hnexp, hQlog⟩ := threshold_log_bounds F hn
  have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hnexp
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hnexp
  have ht0 : 0 ≤ Real.log n := by linarith
  have hc : (0 : ℝ) < c := by exact_mod_cast h.num
  have hc1 : (1 : ℝ) ≤ c := by
    exact_mod_cast (show 1 ≤ c from h.num)
  have hcb : 3*c ≤ 2*b := by have := h.small; have := h.lt; omega
  have hcbR : 3*(c : ℝ) ≤ 2*b := by exact_mod_cast hcb
  have hbQ : 6*(b : ℝ) ≤ PrimeSupply.modulus b := by
    exact_mod_cast PrimeSupply.six_mul_le_modulus h.large
  have hct : Real.log n ≤ (c : ℝ)*Real.log n := le_mul_of_one_le_left ht0 hc1
  constructor
  · apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8*c)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8*c)).mpr
    nlinarith

/-- The sole remaining distribution inputs are the two explicitly displayed
BMOR-type bounds on actual theta sums. The complete algebraic conclusion
and every numerical deduction are proved at the original cutoff. -/
theorem group_at_threshold_of_theta_bounds
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {b c n r : ℕ} {C : ℝ} {u : ℕ → ℚ}
    (h : Slice.Profile a b c (PrimeSupply.modulus b) r)
    (hC : 0 ≤ C) (hn : PrimeSupply.threshold F a b C ≤ n)
    (E : Finset ℕ)
    (hE : (E.card : ℝ) ≤ (1/100)*(((b : ℝ)/(8*c))*n /
      ((Nat.totient (PrimeSupply.modulus b) : ℝ)*Real.log n)))
    (hU : |theta (PrimeSupply.modulus b) r (6*((b : ℝ)/(8*c))*n)-
      (6*((b : ℝ)/(8*c))*n)/(Nat.totient (PrimeSupply.modulus b) : ℝ)| <
      (6*((b : ℝ)/(8*c))*n)/(160*Real.log (6*((b : ℝ)/(8*c))*n)))
    (hV : |theta (PrimeSupply.modulus b) r (7*((b : ℝ)/(8*c))*n)-
      (7*((b : ℝ)/(8*c))*n)/(Nat.totient (PrimeSupply.modulus b) : ℝ)| <
      (7*((b : ℝ)/(8*c))*n)/(160*Real.log (7*((b : ℝ)/(8*c))*n)))
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hgood : ∀ p ∈ widePacket b c r n, p ∉ E → ∀ j : ℕ,
      a+b*(j : ℤ)=(c : ℤ)*p → GoodWeights n p j u) :
    let f := (row a b n u).map (Rat.castHom F);
      Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  obtain ⟨hnexp, hQlog⟩ := threshold_log_bounds F hn
  obtain ⟨hk, hkupper⟩ := theta_parameter_margins F h hn
  have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hnexp
  have hk0 : (0 : ℝ) < (b : ℝ)/(8*c) := by linarith
  have hmem (p : ℕ) (hp : p ∈ widePacket b c r n) :
      p.Prime ∧ 6*((b : ℝ)/(8*c))*n < (p : ℝ) ∧
      (p : ℝ) ≤ 7*((b : ℝ)/(8*c))*n ∧ p ≡ r [MOD PrimeSupply.modulus b] :=
    (mem_intervalPacket (by positivity) (by positivity)).mp hp
  have hcount := intervalPacket_card_of_theta_bounds hnexp h.pos
    (Nat.dvd_lcm_right _ _) hQlog hk hkupper hU hV
  exact group_at_threshold_of_packet_lower_bound F h hC hn (widePacket b c r n) E
    (fun p hp => (hmem p hp).1) (fun p hp => (hmem p hp).2.1)
    (fun p hp => (hmem p hp).2.2.1) (fun p hp => (hmem p hp).2.2.2)
    hE hcount hu hgood

/-- The manuscript's original congruence modulo `b * rad(b)` and its
permitted exceptional set suffice. The suitable reduced class modulo `Q`
is constructed, rather than supplied as an extra arithmetic hypothesis.
The two progression estimates remain explicit assumptions for all reduced
classes, as in the analytic theorem still needed for the unconditional
numerical onset. -/
theorem group_at_threshold_of_uniform_theta_bounds
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {b n : ℕ} {C : ℝ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hC : 0 ≤ C) (hn : PrimeSupply.threshold F a b C ≤ n)
    (E : Finset ℕ)
    (hE : (E.card : ℝ) ≤ (1/100)*(((b : ℝ)/(8*Extremal.scale a b))*n /
      ((Nat.totient (PrimeSupply.modulus b) : ℝ)*Real.log n)))
    (hU : ∀ r : ℕ, r.Coprime (PrimeSupply.modulus b) →
      |theta (PrimeSupply.modulus b) r (6*((b : ℝ)/(8*Extremal.scale a b))*n)-
        (6*((b : ℝ)/(8*Extremal.scale a b))*n)/
          (Nat.totient (PrimeSupply.modulus b) : ℝ)| <
        (6*((b : ℝ)/(8*Extremal.scale a b))*n)/
          (160*Real.log (6*((b : ℝ)/(8*Extremal.scale a b))*n)))
    (hV : ∀ r : ℕ, r.Coprime (PrimeSupply.modulus b) →
      |theta (PrimeSupply.modulus b) r (7*((b : ℝ)/(8*Extremal.scale a b))*n)-
        (7*((b : ℝ)/(8*Extremal.scale a b))*n)/
          (Nat.totient (PrimeSupply.modulus b) : ℝ)| <
        (7*((b : ℝ)/(8*Extremal.scale a b))*n)/
          (160*Real.log (7*((b : ℝ)/(8*Extremal.scale a b))*n)))
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hgood : ∀ p j : ℕ, p.Prime →
      6*((b : ℝ)/(8*Extremal.scale a b))*n < (p : ℝ) →
      (p : ℝ) ≤ 7*((b : ℝ)/(8*Extremal.scale a b))*n →
      (Extremal.scale a b : ℤ)*p ≡ a+b [ZMOD (Slice.base b : ℤ)] →
      a+b*(j : ℤ)=(Extremal.scale a b : ℤ)*p → p ∉ E →
      GoodWeights n p j u) :
    let f := (row a b n u).map (Rat.castHom F);
      Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  obtain ⟨r, h, hr⟩ := Slice.exists_profile ha hb
  apply group_at_threshold_of_theta_bounds F h hC hn E hE
    (hU r h.unit) (hV r h.unit) hu
  intro p hp hpE j hj
  have hc : (0 : ℝ) < Extremal.scale a b := by exact_mod_cast h.num
  have hn0 : (0 : ℝ) < n :=
    (Real.exp_pos 60).trans_le (threshold_log_bounds F hn).1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  obtain ⟨hpprime, hpl, hpu, hpm⟩ :=
    (mem_intervalPacket
      (U := 6*((b : ℝ)/(8*Extremal.scale a b))*n)
      (V := 7*((b : ℝ)/(8*Extremal.scale a b))*n)
      (by positivity) (by positivity)).mp hp
  have hbase := Int.natCast_modEq_iff.mpr (hpm.of_dvd (Slice.base_dvd b))
  exact hgood p j hpprime hpl hpu ((hbase.mul_left _).trans hr) hj hpE

/-- The whole numerical Galois deduction from the exact remaining
progression estimate, including verification of its piecewise domain.
The estimate is an explicit argument of this implication. -/
theorem group_at_threshold_of_progression_estimate
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {b n : ℕ} {C : ℝ} {u : ℕ → ℚ}
    (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hC : 0 ≤ C) (hn : PrimeSupply.threshold F a b C ≤ n)
    (hestimate : ∀ r : ℕ, r.Coprime (PrimeSupply.modulus b) →
      ∀ x : ℝ, bmorCutoff (PrimeSupply.modulus b) ≤ x →
        |theta (PrimeSupply.modulus b) r x-
          x/(Nat.totient (PrimeSupply.modulus b) : ℝ)| < x/(160*Real.log x))
    (E : Finset ℕ)
    (hE : (E.card : ℝ) ≤ (1/100)*(((b : ℝ)/(8*Extremal.scale a b))*n /
      ((Nat.totient (PrimeSupply.modulus b) : ℝ)*Real.log n)))
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hgood : ∀ p j : ℕ, p.Prime →
      6*((b : ℝ)/(8*Extremal.scale a b))*n < (p : ℝ) →
      (p : ℝ) ≤ 7*((b : ℝ)/(8*Extremal.scale a b))*n →
      (Extremal.scale a b : ℤ)*p ≡ a+b [ZMOD (Slice.base b : ℤ)] →
      a+b*(j : ℤ)=(Extremal.scale a b : ℤ)*p → p ∉ E →
      GoodWeights n p j u) :
    let f := (row a b n u).map (Rat.castHom F);
      Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  obtain ⟨r, h, _⟩ := Slice.exists_profile ha hb
  obtain ⟨hnexp, hQlog⟩ := threshold_log_bounds F hn
  have hdomain := bmor_wide_window_domain_of_log_bounds (PrimeSupply.modulus b)
    hnexp hQlog (theta_parameter_margins F h hn).1
  exact group_at_threshold_of_uniform_theta_bounds F ha hb hC hn E hE
    (fun r hr => hestimate r hr _ hdomain.1)
    (fun r hr => hestimate r hr _ hdomain.2) hu hgood

end TaylorGalois.Primes.NumericalLoss
