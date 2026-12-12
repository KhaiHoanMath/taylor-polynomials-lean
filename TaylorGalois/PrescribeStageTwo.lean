import TaylorGalois.PrescribeMain

/-!
# The initial Morse stage

Write `t` for the quadratic coefficient. At the initial stage the four
reversed polynomials are `X² + X + t`, `X + t` and their products by `X`.
The only parameters that can obstruct the tests are `0`, `1/4`, `1/3`
and `8/27`. All four lie outside the initial coefficient interval.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial TaylorGalois.Hutchinson.Morse

noncomputable section

private def row₀ (t : ℂ) := (X + 1) * X + C t
private def row₁ (t : ℂ) := X + C t

variable {t : ℂ}

private lemma first_simple (h : 4*t ≠ 1) (x : ℂ) (hx : (row₀ t).IsRoot x) :
    (row₀ t).derivative.eval x ≠ 0 := by
  intro hd
  apply h
  simp [IsRoot, row₀, derivative_mul] at hx hd
  linear_combination 4 * hx - (2*x + 1) * hd

private lemma rows_disjoint (h : t ≠ 0) (x : ℂ) (hx : (row₀ t).IsRoot x)
    (hx' : (row₁ t).IsRoot x) : False := by
  simp [IsRoot, row₀, row₁] at hx hx'
  have he : x^2 = 0 := by linear_combination hx - hx'
  have h0 : x = 0 := eq_zero_of_pow_eq_zero he
  exact h (by simpa [h0] using hx')

private lemma morse_of_simple_critical {g : ℂ[X]} (hd : 2 ≤ g.natDegree)
    (hs : ∀ x, g.derivative.IsRoot x → g.derivative.derivative.eval x ≠ 0)
    (hi : ∀ x y, g.derivative.IsRoot x → g.derivative.IsRoot y → g.eval x = g.eval y → x = y) :
    IsMorse g := by
  refine ⟨hd, ?_, ?_, hi⟩
  · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_derivative]
  · have h : Specialization.SimpleZeros g.derivative := hs
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    exact h.card.trans (IsAlgClosed.splits _).natDegree_eq_card_roots

private lemma cubic_morse (h : 3*t ≠ 1) (hd : 2 ≤ (row₀ t * X).natDegree) :
    IsMorse (row₀ t * X) := by
  apply morse_of_simple_critical hd
  · intro x hx he
    apply h
    simp [IsRoot, row₀, derivative_mul] at hx he
    linear_combination 3 * hx - (3*x + 1)/2 * he
  · intro x y hx hy he
    simp [IsRoot, row₀, derivative_mul] at hx hy he
    have hz : (x-y)^3 = 0 := by
      linear_combination (x-y) * hx + (x-y) * hy - 2 * he
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

private lemma quadratic_morse (hd : 2 ≤ (row₁ t * X).natDegree) :
    IsMorse (row₁ t * X) := by
  apply morse_of_simple_critical hd
  · intro x _
    norm_num [row₁, derivative_mul]
  · intro x y hx hy _
    simp [IsRoot, row₁, derivative_mul] at hx hy
    linear_combination (hx - hy) / 2

private lemma critical_disjoint (h : t ≠ 0) (h' : 27*t ≠ 8) :
    Disjoint (criticalValues (row₀ t * X)) (criticalValues (row₁ t * X)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,h₀⟩ ⟨y,hy,h₁⟩
  have he := h₀.trans h₁.symm
  simp [IsRoot, row₀, row₁, derivative_mul] at hx hy he
  have hz : x^3 * (9*x+4) = 0 := by
    linear_combination 4 * he - (2*x+t-3*x^2) * hx + (2*y+t) * hy
  rcases mul_eq_zero.mp hz with hx0 | hx'
  · have h0 : x = 0 := eq_zero_of_pow_eq_zero hx0
    exact h (by simpa [h0] using hx)
  · apply h'
    linear_combination 27 * hx - (9*x+2) * hx'

/-- Every positive quadratic coefficient below `1/16` satisfies the initial stage. -/
theorem stage_two {a : ℕ → ℚ} (ha : a 0 = 1) (hb : a 1 = 1) (hc : 0 < a 2)
    (hd : a 2 < 1/16) : Stage 2 a := by
  let t := (a 2 : ℂ)
  have h0 : t ≠ 0 := by unfold t; exact_mod_cast hc.ne'
  have h3 : 3*t ≠ 1 := by unfold t; exact_mod_cast (show 3*a 2 ≠ 1 by linarith)
  have h4 : 4*t ≠ 1 := by unfold t; exact_mod_cast (show 4*a 2 ≠ 1 by linarith)
  have h27 : 27*t ≠ 8 := by unfold t; exact_mod_cast (show 27*a 2 ≠ 8 by linarith)
  have h₀ : old a 2 0 + C t = row₀ t := by
    norm_num [old, reversal, row₀, ha, hb]
  have h₁ : old a 2 1 + C t = row₁ t := by
    norm_num [old, reversal, row₁, hb]
  have h₂ : nextRow a 2 0 = row₀ t * X := by
    norm_num [nextRow, reversal, row₀, ha, hb, t]
  have h₃ : nextRow a 2 1 = row₁ t * X := by
    norm_num [nextRow, reversal, row₁, hb, t]
  have he (i : Fin 2) : 2 ≤ (nextRow a 2 i).natDegree := by
    have hn : a i.val ≠ 0 := by fin_cases i <;> simp [ha,hb]
    rw [nextRow, reversal_degree hn]
    omega
  have both (i : Fin 2) : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hs (i : Fin 2) (x : ℂ) (hr : (old a 2 i + C t).IsRoot x) :
      (old a 2 i + C t).derivative.eval x ≠ 0 := by
    rcases both i with rfl | rfl
    · rw [h₀] at hr ⊢
      exact first_simple h4 x hr
    · rw [h₁]
      simp [row₁]
  refine ⟨⟨hs,?_⟩,?_,?_⟩
  · intro i j x hx hy
    change (old a 2 i + C t).IsRoot x at hx
    change (old a 2 j + C t).IsRoot x at hy
    rcases both i with rfl | rfl <;> rcases both j with rfl | rfl
    · rfl
    · rw [h₀] at hx
      rw [h₁] at hy
      exact (rows_disjoint h0 x hx hy).elim
    · rw [h₁] at hx
      rw [h₀] at hy
      exact (rows_disjoint h0 x hy hx).elim
    · rfl
  · intro i
    rcases both i with rfl | rfl
    · rw [h₂]
      exact cubic_morse h3 (h₂ ▸ he 0)
    · rw [h₃]
      exact quadratic_morse (h₃ ▸ he 1)
  · intro i j hij
    rcases both i with rfl | rfl <;> rcases both j with rfl | rfl
    · exact (hij rfl).elim
    · rw [h₂, h₃]
      exact critical_disjoint h0 h27
    · rw [h₂, h₃]
      exact (critical_disjoint h0 h27).symm
    · exact (hij rfl).elim

end
end TaylorGalois.Prescription.Effective
