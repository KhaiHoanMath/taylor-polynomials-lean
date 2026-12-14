import TaylorGalois.RandomMultiplicityConcentration

/-! # Every positive power bounds all modular factor multiplicities -/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset Filter Polynomial UniqueFactorizationMonoid
open scoped Classical BigOperators Topology

def multiplicityPowerCutoff (n : ℕ) (θ : ℝ) : ℕ := ⌊(n : ℝ)^θ⌋₊

theorem eventually_multiplicityPowerCutoff_log {C θ : ℝ}
    (hC : 0 < C) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      2*(⌈C*(1+Real.log n)⌉₊+2) ≤ multiplicityPowerCutoff n θ ∧
      multiplicityPowerCutoff n θ ≤ n := by
  filter_upwards [eventually_const_log_le_rpow (2*C+6) hθ,
    eventually_ge_atTop 1] with n hbound hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hc0 : 0 ≤ C*(1+Real.log n) := by positivity
  have hceil := Nat.ceil_lt_add_one hc0
  constructor
  · apply Nat.le_floor
    push_cast
    nlinarith only [hceil,hbound,hlog]
  · apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 hθ1

theorem positive_law_factor_multiplicity_power_bound {L : ℕ}
    (q : Fin 4 → ℕ) [∀ i, Fact (q i).Prime]
    (hc : Pairwise fun i j => (q i).Coprime (q j)) (hprod : ∏ i, q i = 210)
    (hL : 2 ≤ L) {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a = 1)
    (h : Fourier26.FourierTest p) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4,
      eventMass (vectorMass (fun _ : Fin n => p)) (fun a =>
        ∃ P ∈ normalizedFactors (monicPolynomial (R := ZMod (q i)) a),
          multiplicityPowerCutoff n θ <
            (normalizedFactors (monicPolynomial (R := ZMod (q i)) a)).count P) ≤
        3*(n : ℝ)^(-4 : ℝ) := by
  obtain ⟨C,hC,hbound⟩ := positive_law_factor_multiplicity_log_bound q hc hprod hL hp hs h
  filter_upwards [hbound,eventually_multiplicityPowerCutoff_log hC hθ hθ1]
    with n hn hcut i
  exact hn _ hcut.1 hcut.2 i

end TaylorGalois.RandomPolynomial
