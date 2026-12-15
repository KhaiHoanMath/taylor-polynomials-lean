import TaylorGalois.DusartFinite
import TaylorGalois.FactorialSharpMain
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exact second-family cutoff on the certified Dusart range

The proved finite short-prime-interval theorem supplies every Newton-edge
hypothesis of the second Mittag--Leffler family in the degree range
`179386 ≤ n < 220014742`.  The public cutoff below is the manuscript's
actual exponential cube-root expression.  It has no prime-supply premise.
The general step is arbitrary; for steps at least three sharp rational
irreducibility removes all exceptional degrees.

The upper endpoint comes only from the finite prime certificate.  The
unbounded numerical Dusart onset remains a separate analytic problem.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Nat Central
open scoped Classical

/-- The exact second-family numerical cutoff in the manuscript. -/
def secondSharpCutoff (F : Type*) [Field F] [NumberField F] (m B : ℕ) : ℕ :=
  ⌈max (179386 : ℝ) (max (4*(m : ℝ)+1)
    (max (2*(B : ℝ)) (max (2*Real.exp ((2*(m : ℝ))^(1/3 : ℝ)))
      (Factorial.baseBound F : ℝ))))⌉₊

/-- The exponential cube-root term gives exactly the logarithmic
inequality consumed by the short-prime-interval theorem. -/
theorem secondSharpCutoff_spec (F : Type*) [Field F] [NumberField F]
    {m n B : ℕ} (hn : secondSharpCutoff F m B ≤ n) :
    179386 ≤ n ∧ 4*m+1 ≤ n ∧ 2*B ≤ n ∧ Factorial.baseBound F ≤ n ∧
      2*(m : ℝ) ≤ (Real.log ((n : ℝ)/2))^3 := by
  rw [secondSharpCutoff, Nat.ceil_le, max_le_iff, max_le_iff,
    max_le_iff, max_le_iff] at hn
  obtain ⟨h0, h1, h2, h3, h4⟩ := hn
  have hn0 : 0 < (n : ℝ)/2 := by linarith
  have hr : (2*(m : ℝ))^(1/3 : ℝ) ≤ Real.log ((n : ℝ)/2) :=
    (Real.le_log_iff_exp_le hn0).mpr (by linarith)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hr 3
  have heq : ((2*(m : ℝ))^(1/3 : ℝ))^3 = 2*m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [heq] at hpow
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2,
    by exact_mod_cast h4, hpow⟩

/-- Every required prime and Newton-edge inequality in the certified finite
range.  The logarithmic condition is an explicit numerical inequality. -/
theorem second_finite_prime_window {m n B : ℕ}
    (hm : 2 ≤ m) (hn : 179386 ≤ n) (hupper : n < 220014742)
    (hmn : 4*m+1 ≤ n) (hBn : 2*B ≤ n)
    (hlog : 2*(m : ℝ) ≤ (Real.log ((n : ℝ)/2))^3) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ m < p ∧ n < 2*p ∧ p+3 ≤ n ∧
      m*n+1 < p^2 ∧ (2*m-1)*p < m*n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 4*m := by positivity
  obtain ⟨p, hp, hpl, hpu⟩ := Primes.DusartFinite.exists_prime_mul
    (x := (n : ℝ)/2) (by have h : (179386 : ℝ) ≤ n := by exact_mod_cast hn
                         linarith)
    (by have h : (n : ℝ) < 220014742 := by exact_mod_cast hupper
        linarith)
  let u : ℝ := (2*(m : ℝ)+1)/(4*m)
  have hrecip : 1/(Real.log ((n : ℝ)/2))^3 ≤ 1/(2*(m : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hlog
  have hpbound : (p : ℝ) ≤ u*n := calc
    _ ≤ (n : ℝ)/2*(1+1/(Real.log ((n : ℝ)/2))^3) := hpu
    _ ≤ (n : ℝ)/2*(1+1/(2*(m : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = u*n := by dsimp [u]; field_simp; ring
  have hu : u ≤ (3/4 : ℝ) := by
    dsimp [u]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hdu : ((2*m-1 : ℕ) : ℝ)*u < m := by
    have he : ((2*m-1 : ℕ) : ℝ)=2*(m : ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
      push_cast
      rfl
    rw [he]
    dsimp [u]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hl : n < 2*p := by
    exact_mod_cast (show (n : ℝ) < 2*p by linarith)
  have huN : 4*p ≤ 3*n := by
    have H := hpbound.trans (mul_le_mul_of_nonneg_right hu hnR.le)
    exact_mod_cast (show 4*(p : ℝ) ≤ 3*n by linarith)
  have hsq : m*n+1 < p^2 := by
    have H := Nat.mul_le_mul_right p (show 2*m+1 ≤ p by omega)
    have H' := Nat.mul_lt_mul_of_pos_left hl (show 0 < m by omega)
    nlinarith
  have hclose : (2*m-1)*p < m*n := by
    have H : ((2*m-1 : ℕ) : ℝ)*(p : ℝ) < (m : ℝ)*n := calc
      _ ≤ ((2*m-1 : ℕ) : ℝ)*(u*n) :=
        mul_le_mul_of_nonneg_left hpbound (Nat.cast_nonneg _)
      _ = (((2*m-1 : ℕ) : ℝ)*u)*n := by ring
      _ < (m : ℝ)*n := mul_lt_mul_of_pos_right hdu hnR
    exact_mod_cast H
  exact ⟨p, hp, by omega, by omega, hl, by omega, hsq, hclose⟩

/-- Actual alternating containment at the manuscript's numerical cutoff,
for every step at least two on the whole certified finite degree range. -/
theorem second_bounded_alternating_finite
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 2 ≤ m)
    (hn : secondSharpCutoff F m B ≤ n) (hupper : n < 220014742)
    (he : ¬ exceptional m B n) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) := by
  obtain ⟨hn0, hmn, hBn, hF, hlog⟩ := secondSharpCutoff_spec F hn
  obtain ⟨p, hp, hBp, hmp, hl, hu, hsq, hclose⟩ :=
    second_finite_prime_window hm hn0 hupper hmn hBn hlog
  exact second_bounded_alternating_of_prime_sharp F hb hm (by omega) hBn he
    hp hBp hmp hl hu hsq hclose hF

/-- Sharp rational irreducibility removes the exceptional-set premise at
every step at least three, throughout the certified finite degree range. -/
theorem second_bounded_alternating_finite_step_ge_three
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 3 ≤ m)
    (hn : secondSharpCutoff F m B ≤ n) (hupper : n < 220014742) :
    alt ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ≤
      image ((sectionPoly m 1 n b).map (algebraMap ℚ F)) := by
  obtain ⟨hn0, hmn, hBn, hF, hlog⟩ := secondSharpCutoff_spec F hn
  obtain ⟨p, hp, hBp, hmp, hl, hu, hsq, hclose⟩ :=
    second_finite_prime_window (by omega) hn0 hupper hmn hBn hlog
  exact second_alternating_of_prime_step_ge_three_sharp F hb hm (by omega) hBn
    hp hBp hmp hl hu hsq hclose hF

private theorem classification_from_alternating
    {F : Type*} [Field F] [CharZero F] (f : F[X])
    (hs : f.Separable) (hn : 8 ≤ f.natDegree) (ha : alt f ≤ image f) :
    Irreducible f ∧
      (Means.symmetric f ↔ ¬ IsSquare f.discr) ∧
      (Means.alternating f ↔ IsSquare f.discr) := by
  let : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  have hw : Means.witness f :=
    (gal_alternating_iff_order_witness (E := f.SplittingField) f hs hn).mp ha
  obtain ⟨hS, hA⟩ := Means.labels f hn
  exact ⟨hw.1, by simpa only [hw, true_and] using hS,
    by simpa only [hw, true_and] using hA⟩

/-- Exact rational and relative irreducibility and discriminant
classification at `N₂`, for every step on the certified finite range. -/
theorem second_bounded_classification_finite
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 2 ≤ m)
    (hn : secondSharpCutoff F m B ≤ n) (hupper : n < 220014742)
    (he : ¬ exceptional m B n) :
    Irreducible (sectionPoly m 1 n b) ∧
      Irreducible ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) := by
  obtain ⟨hn0, _, hBn, _, _⟩ := secondSharpCutoff_spec F hn
  have hi := second_bounded_irreducible_sharp hb hm (by omega) hBn he
  refine ⟨hi, classification_from_alternating _ hi.separable.map ?_
    (second_bounded_alternating_finite F hb hm hn hupper he)⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, sectionPoly_degree hb.nonzero]
  omega

/-- For every step at least three, the complete finite-range numerical
classification has no exceptional-degree hypothesis. -/
theorem second_bounded_classification_finite_step_ge_three
    (F : Type*) [Field F] [NumberField F] {m n B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 3 ≤ m)
    (hn : secondSharpCutoff F m B ≤ n) (hupper : n < 220014742) :
    Irreducible (sectionPoly m 1 n b) ∧
      Irreducible ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly m 1 n b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly m 1 n b).map (algebraMap ℚ F)).discr) := by
  obtain ⟨hn0, _, hBn, _, _⟩ := secondSharpCutoff_spec F hn
  have hi := second_bounded_irreducible_step_ge_three_sharp hb hm (by omega) hBn
  refine ⟨hi, classification_from_alternating _ hi.separable.map ?_
    (second_bounded_alternating_finite_step_ge_three F hb hm hn hupper)⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℚ F).injective, sectionPoly_degree hb.nonzero]
  omega

/-- A concrete simultaneous numerical application: the manuscript cutoff
is at most one million for every step at most one thousand and every
multiplier bound at most five hundred thousand, subject to the field bound. -/
theorem secondSharpCutoff_le_one_million
    (F : Type*) [Field F] [NumberField F] {m B : ℕ}
    (hm : m ≤ 1000) (hB : B ≤ 500000) (hF : Factorial.baseBound F ≤ 1000000) :
    secondSharpCutoff F m B ≤ 1000000 := by
  have hmR : (m : ℝ) ≤ 1000 := by exact_mod_cast hm
  have hr := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2*m)
    (show 2*(m : ℝ) ≤ (13 : ℝ)^3 by nlinarith) (by norm_num : (0 : ℝ) ≤ 1/3)
  have hroot : ((13 : ℝ)^3)^(1/3 : ℝ) = 13 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  rw [hroot] at hr
  have he : Real.exp (13 : ℝ) ≤ 500000 := calc
    _ = (Real.exp 1)^13 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (68/25 : ℝ)^13 := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ 500000 := by norm_num
  have he' : Real.exp ((2*(m : ℝ))^(1/3 : ℝ)) ≤ 500000 :=
    (Real.exp_le_exp.mpr hr).trans he
  rw [secondSharpCutoff, Nat.ceil_le, max_le_iff, max_le_iff,
    max_le_iff, max_le_iff]
  norm_num only [Nat.cast_ofNat]
  refine ⟨by norm_num, by linarith, ?_, by linarith, ?_⟩
  · exact_mod_cast (show 2*B ≤ 1000000 by omega)
  · exact_mod_cast hF

/-- Every bounded second-family section of degree one million and step
between three and one thousand has the complete Galois classification.
The coefficients remain arbitrary within the stated bound. -/
theorem second_bounded_classification_one_million
    (F : Type*) [Field F] [NumberField F] {m B : ℕ} {b : ℕ → ℤ}
    (hb : Bounded B b) (hm : 3 ≤ m) (hm' : m ≤ 1000)
    (hB : B ≤ 500000) (hF : Factorial.baseBound F ≤ 1000000) :
    Irreducible (sectionPoly m 1 1000000 b) ∧
      Irreducible ((sectionPoly m 1 1000000 b).map (algebraMap ℚ F)) ∧
      (Means.symmetric ((sectionPoly m 1 1000000 b).map (algebraMap ℚ F)) ↔
        ¬ IsSquare ((sectionPoly m 1 1000000 b).map (algebraMap ℚ F)).discr) ∧
      (Means.alternating ((sectionPoly m 1 1000000 b).map (algebraMap ℚ F)) ↔
        IsSquare ((sectionPoly m 1 1000000 b).map (algebraMap ℚ F)).discr) :=
  second_bounded_classification_finite_step_ge_three F hb hm
    (secondSharpCutoff_le_one_million F hm' hB hF) (by decide)

end TaylorGalois.Mittag
