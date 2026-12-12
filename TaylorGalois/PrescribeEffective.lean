import TaylorGalois.PrescribeIteration
import TaylorGalois.PrescribeStageTwo
import TaylorGalois.PrescribeSwapsTwo

/-!
# Effective form of Theorem A

Given the decision procedure for the set of ordinary indices and
rational approximations to the positive bounds, `coefficientsQ`
returns the nth rational coefficient. All real and algebraic witnesses
are confined to proofs.

Degree two uses a direct formula. Higher degrees use a terminating
search over finite packets. The general enumeration has no practical
runtime guarantee.
-/

namespace TaylorGalois.Prescription.Effective

/-- The parameter k for the quadratic coefficient 1/(4k²). -/
def quadraticParam (η : ℚ) := if 1/36 < η then 3 else η.den + 2

def quadraticCoeff (η : ℚ) : ℚ := (4 * (quadraticParam η : ℚ)^2)⁻¹

theorem quadraticParam_ge (η : ℚ) : 3 ≤ quadraticParam η := by
  have := η.den_pos
  unfold quadraticParam
  split <;> omega

theorem quadraticCoeff_spec (η : ℚ) (hη : 0 < η) :
    0 < quadraticCoeff η ∧ quadraticCoeff η < η ∧ quadraticCoeff η < 1/16 := by
  have hk : (3 : ℚ) ≤ quadraticParam η := by exact_mod_cast quadraticParam_ge η
  have hk' : 0 < (quadraticParam η : ℚ) := by linarith
  unfold quadraticCoeff
  refine ⟨by positivity,?_,?_⟩
  · unfold quadraticParam
    split
    · norm_num
      assumption
    have hd : (0 : ℚ) < η.den := by exact_mod_cast η.den_pos
    have hn : (1 : ℚ) ≤ η.num := by
      exact_mod_cast (show (1 : ℤ) ≤ η.num by have := Rat.num_pos.mpr hη;omega)
    calc
      _ < (η.den : ℚ)⁻¹ := by
        push_cast
        apply (inv_lt_inv₀ (by positivity) hd).mpr
        nlinarith
      _ ≤ (η.num : ℚ) / η.den := by rw [← one_div];gcongr
      _ = η := η.num_div_den
  · rw [one_div,inv_lt_inv₀ (by positivity) (by positivity)]
    nlinarith

theorem quadraticResult (B : ℕ → Bool) {a : ℕ → ℚ} (ha : a 0 = 1) (hb : a 1 = 1)
    (η : ℚ) (hη : 0 < η) : StepResult B a 1 η (quadraticCoeff η,0) := by
  let b := updateAt a 1 (quadraticCoeff η)
  have h₀ : b 0 = 1 := (updateAt_agree _ (by decide)).trans ha
  have h₁ : b 1 = 1 := (updateAt_agree _ (by decide)).trans hb
  have h₂ : b 2 = quadraticCoeff η := updateAt_eq
  obtain ⟨ht,hsmall,hsep⟩ := quadraticCoeff_spec η hη
  refine ⟨ht,hsmall,stage_two h₀ h₁ (h₂.symm ▸ ht) (h₂.symm ▸ hsep),fun _ => rfl,
    fun h => ?_,swaps_two h₀ h₁ (quadraticParam_ge η) h₂⟩
  have := h.1
  omega

/-- Use a closed formula at the first step, then enumerate certificates. -/
def selector : Selector := by
  intro B a n η hn ha hb hp hs hη
  by_cases h : n = 1
  · exact ⟨(quadraticCoeff η,0),by subst n; exact quadraticResult B ha hb η hη⟩
  exact select B a n η hn hp hs hη

/-- Compute a coefficient using only the two discrete inputs.
The proof of valid approximation is erased during evaluation. -/
def coefficientsQ (B : ℕ → Bool) (q : ℕ → ℕ → ℚ) (h : ValidApprox q) : ℕ → ℚ :=
  Machine.sequence ⟨selector,B,q,h⟩

variable {ε : ℕ → ℝ}
    (B : ℕ → Bool) (q : ℕ → ℕ → ℚ)
    (hq : ∀ n, 2 ≤ n → ∀ k, |(q n k : ℝ) - ε n| ≤ ((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2 ≤ n → 0 < ε n)

include hq he in
theorem coefficientsQ_spec (h : ValidApprox q) :
    GaloisRealization {n | B n = true} ε (coefficientsQ B q h) :=
  (Machine.swapRealization ⟨selector,B,q,h⟩ hq he).galois

/-- Coefficient sequence for a specified family of real bounds. -/
def coefficients : ℕ → ℚ := coefficientsQ B q ⟨ε,hq,he⟩

/-- **Effective Theorem A.** The algorithm returns a sequence satisfying
all the analytic, factorization and simultaneous Galois requirements. -/
theorem coefficients_spec :
    GaloisRealization {n | B n = true} ε (coefficients B q hq he) :=
  coefficientsQ_spec B q hq he ⟨ε,hq,he⟩

end TaylorGalois.Prescription.Effective
