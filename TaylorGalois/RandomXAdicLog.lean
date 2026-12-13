import TaylorGalois.RandomXAdic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Logarithmic X-adic cutoffs for every positive coefficient law -/

noncomputable section
set_option Elab.async false
set_option autoImplicit false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators Classical

theorem geometric_ceil_log_le {x θ C : ℝ} (hx : 0 < x)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    θ^⌈C*Real.log x⌉₊ ≤ x^(C*Real.log θ) := by
  have hc : C*Real.log x ≤ (⌈C*Real.log x⌉₊ : ℝ) := Nat.le_ceil _
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hθ,Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonpos_left hc (Real.log_neg hθ hθ1).le
  nlinarith

/-- A single logarithmic cutoff makes every prime's prefix-zero mass
at most the fourth inverse power. The constant depends only on the law. -/
theorem exists_logarithmic_X_adic_cutoff {L : ℕ} (hL : 0 < L)
    {p : Fin L → ℝ} (hp : ∀ a, 0 < p a) (hs : ∑ a, p a=1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q n : ℕ), q.Prime → 1 ≤ n →
      (zeroResidueMass q p)^⌈C*(1+Real.log n)⌉₊ ≤ (n : ℝ)^(-4 : ℝ) := by
  let a0 : Fin L := ⟨0,hL⟩
  have hp1 : p a0 ≤ 1 := by
    rw [← hs]
    exact single_le_sum (fun a _ => (hp a).le) (mem_univ a0)
  let β : ℝ := 1-p a0/2
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hβ1 : β < 1 := by dsimp only [β]; linarith [hp a0]
  have hl : Real.log β < 0 := Real.log_neg hβ hβ1
  let C : ℝ := -4/Real.log β
  have hC : 0 < C := div_pos_of_neg_of_neg (by norm_num) hl
  refine ⟨C,hC,?_⟩
  intro q n hq hn
  let : Fact q.Prime := ⟨hq⟩
  have hz : zeroResidueMass q p ≤ β := by
    have hh := zeroResidueMass_le_one_sub_first hL (fun a => (hp a).le) hs (q := q)
    dsimp only [β]
    change zeroResidueMass q p ≤ 1-p a0/2
    change zeroResidueMass q p ≤ 1-p a0 at hh
    linarith [hp a0]
  have hprod : C*Real.log β = -4 := by
    dsimp only [C]
    field_simp [hl.ne]
  calc
    _ ≤ β^⌈C*(1+Real.log n)⌉₊ :=
      pow_le_pow_left₀ (zeroResidueMass_nonneg q (fun a => (hp a).le)) hz _
    _ ≤ β^⌈C*Real.log n⌉₊ :=
      pow_le_pow_of_le_one hβ.le hβ1.le
        (Nat.ceil_mono (by nlinarith : C*Real.log n ≤ C*(1+Real.log n)))
    _ ≤ (n : ℝ)^(C*Real.log β) :=
      geometric_ceil_log_le (by exact_mod_cast hn) hβ hβ1
    _ = _ := by rw [hprod]

end TaylorGalois.RandomPolynomial
