import TaylorGalois.PrimeSupplyRows
import TaylorGalois.CountFieldPlaces
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The explicit threshold of Theorems B and C

Here the parameter `C` can be any nonnegative real. The finite ramification
bound is the least positive integer above which every prime is unramified.
This also gives the convention `R_ℚ = 1` when there are no ramified primes.
-/

open Finset Filter
namespace TaylorGalois.PrimeSupply
open Reciprocal

/-- The modulus `Q = lcm(b rad(b), 6)` in the paper. -/
def modulus (b : ℕ) : ℕ := Nat.lcm (b * ∏ p ∈ b.primeFactors, p) 6

/-- Both primes dividing six occur in the quotient Q / b.
If a prime already divides b, its additional copy comes from rad(b). -/
theorem six_mul_dvd_modulus {b : ℕ} (hb : 2 ≤ b) : 6 * b ∣ modulus b := by
  have hbQ : b * (∏ p ∈ b.primeFactors, p) ∣ modulus b := Nat.dvd_lcm_left _ _
  have h₆ : 6 ∣ modulus b := Nat.dvd_lcm_right _ _
  obtain ⟨k, hk⟩ := dvd_trans (dvd_mul_right b _) hbQ
  rw [hk] at hbQ h₆ ⊢
  have hrad := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < b) hbQ
  have divides (p : ℕ) (hp : p.Prime) (hp₆ : p ∣ 6) : p ∣ k := by
    rcases hp.dvd_mul.mp (dvd_trans hp₆ h₆) with hd | hd
    · exact dvd_trans (dvd_prod_of_mem (fun q => q)
        (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)) hrad
    · exact hd
  have hk₆ : 6 ∣ k := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (divides 2 Nat.prime_two (by decide)) (divides 3 Nat.prime_three (by decide))
  rw [mul_comm 6]
  exact Nat.mul_dvd_mul_left b hk₆

theorem le_modulus {b : ℕ} (hb : 2 ≤ b) : b ≤ modulus b := by
  have hpos : 0 < b * ∏ p ∈ b.primeFactors, p :=
    Nat.mul_pos (by omega) (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact Nat.le_of_dvd (Nat.lcm_pos hpos (by decide))
    (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_left _ _))

theorem six_mul_le_modulus {b : ℕ} (hb : 2 ≤ b) : 6 * b ≤ modulus b :=
  Nat.le_of_dvd (lt_of_lt_of_le (by omega) (le_modulus hb)) (six_mul_dvd_modulus hb)

variable (F : Type*) [Field F] [NumberField F]

private theorem exists_ramification_bound : ∃ n, 1 ≤ n ∧ UnramifiedAbove F n :=
  ((eventually_ge_atTop (1 : ℕ)).and (eventually_unramifiedAbove F)).exists

open scoped Classical in
noncomputable def ramificationBound : ℕ := Nat.find (exists_ramification_bound F)

theorem ramificationBound_spec :
    1 ≤ ramificationBound F ∧ UnramifiedAbove F (ramificationBound F) := by
  classical
  exact Nat.find_spec (exists_ramification_bound F)

theorem ramificationBound_le {n : ℕ} (hn : 1 ≤ n) (hF : UnramifiedAbove F n) :
    ramificationBound F ≤ n := by
  classical
  exact Nat.find_min' (exists_ramification_bound F) ⟨hn, hF⟩

/-- The exact threshold `N(a,b,C,F)` in the paper. -/
noncomputable def threshold (a : ℤ) (b : ℕ) (C : ℝ) : ℕ :=
  ⌈max (Real.exp (max 60 ((modulus b : ℝ) / 5)))
    (100 * max (max (max 3 (a.natAbs : ℝ)) b) (max (C + 1) (ramificationBound F)))⌉₊

private theorem exp_sixty : (2 : ℝ) ^ 80 ≤ Real.exp 60 := by
  have h : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 3 := by
    have he : (8 : ℝ) / 3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact le_trans (by norm_num : (2 : ℝ) ^ 4 ≤ (8 / 3 : ℝ) ^ 3)
      (pow_le_pow_left₀ (by norm_num) he 3)
  have hh := pow_le_pow_left₀ (by norm_num) h 20
  rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul] at hh
  norm_num at hh ⊢
  exact hh

private theorem exp_fourth {x : ℝ} (hx : 60 ≤ x) : x ^ 4 ≤ Real.exp x := by
  have h₁ : x ≤ (x / 8 + 1) ^ 2 := by nlinarith
  have h₂ : x ≤ (Real.exp (x / 8)) ^ 2 :=
    h₁.trans (pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp _) _)
  have hh := pow_le_pow_left₀ (by linarith) h₂ 4
  rw [← pow_mul, ← Real.exp_nat_mul, show ((2 * 4 : ℕ) : ℝ) * (x / 8) = x by norm_num; ring] at hh
  exact hh

theorem threshold_spec {a : ℤ} {b n : ℕ} {C : ℝ} (hb : 2 ≤ b) (hC : 0 ≤ C)
    (hn : threshold F a b C ≤ n) :
    bound a b ⌊C⌋₊ ≤ n ∧ UnramifiedAbove F n := by
  rw [threshold, Nat.ceil_le, max_le_iff] at hn
  obtain ⟨he, hh⟩ := hn
  have h₁ := exp_sixty.trans ((Real.exp_monotone (le_max_left _ _)).trans he)
  have hb' : (b : ℝ) ≤ (modulus b : ℝ) / 5 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5)]
    exact_mod_cast (show b * 5 ≤ modulus b by have := six_mul_le_modulus hb; omega)
  have h₂ := (pow_le_pow_left₀ (by positivity) (hb'.trans (le_max_right 60 _)) 4).trans
    ((exp_fourth (le_max_left _ _)).trans he)
  let H := max (max (max 3 (a.natAbs : ℝ)) b) (max (C + 1) (ramificationBound F))
  have haH : (a.natAbs : ℝ) ≤ H :=
    le_trans (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _))
  have hcH : C + 1 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hrH : (ramificationBound F : ℝ) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  change 100 * H ≤ _ at hh
  have h₃ : 100 * (a.natAbs : ℝ) ≤ n := by linarith
  have h₄ : 100 * (⌊C⌋₊ : ℝ) ≤ n := by linarith [Nat.floor_le hC]
  have h₅ : (ramificationBound F : ℝ) ≤ n := by linarith
  have h₆ : ramificationBound F ≤ n := by exact_mod_cast h₅
  refine ⟨?_, fun p hp hl => (ramificationBound_spec F).2 p hp (lt_of_le_of_lt h₆ hl)⟩
  unfold bound
  simp only [max_le_iff]
  exact ⟨⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩, ⟨by exact_mod_cast h₃, by exact_mod_cast h₄⟩⟩

end TaylorGalois.PrimeSupply


namespace TaylorGalois
open PrimeSupply Reciprocal

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {b n : ℕ} {C : ℝ}

/-- Theorem B, irreducibility from the exact threshold in the paper. -/
theorem Reciprocal.row_irreducible_of_threshold (h : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hC : 0 ≤ C) (hn : threshold F a b C ≤ n)
    {u : ℕ → ℚ} (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → (n : ℝ) + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    Irreducible ((row a b n u).map (Rat.castHom F)) := by
  obtain ⟨hn', hF⟩ := threshold_spec F hb hC hn
  apply row_irreducible_field_of_bound F h hb hn' hF hu
  intro p hp hl
  have hreal : (n : ℝ) + ⌊C⌋₊ + 1 ≤ p := by exact_mod_cast hl
  exact hv p hp (by linarith [Nat.lt_floor_add_one C])

/-- Theorem C, irreducibility from the exact threshold in the paper. -/
theorem Binomial.irreducible_B_of_threshold (h : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hn : threshold F a b 0 ≤ n) :
    Irreducible (Binomial.B ((a : F) / b) n) := by
  obtain ⟨hn', hF⟩ := threshold_spec F hb le_rfl hn
  rw [Nat.floor_zero] at hn'
  exact Binomial.irreducible_B_field_of_bound F h hb hn' hF

/-- The irreducibility assertion is eventual uniformly in all rows. -/
theorem Reciprocal.eventually_row_irreducible (h : a.natAbs.Coprime b)
    (hb : 2 ≤ b) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ → ℚ, (∀ i ≤ n, u i ≠ 0) →
      (∀ p : ℕ, p.Prime → (n : ℝ) + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) →
      Irreducible ((row a b n u).map (Rat.castHom F)) := by
  filter_upwards [eventually_ge_atTop (threshold F a b C)] with n hn
  exact fun _ => row_irreducible_of_threshold F h hb hC hn

theorem Binomial.eventually_irreducible_B (h : a.natAbs.Coprime b) (hb : 2 ≤ b) :
    ∀ᶠ n : ℕ in atTop, Irreducible (Binomial.B ((a : F) / b) n) := by
  filter_upwards [eventually_ge_atTop (threshold F a b 0)] with n hn
  exact Binomial.irreducible_B_of_threshold F h hb hn

end TaylorGalois
