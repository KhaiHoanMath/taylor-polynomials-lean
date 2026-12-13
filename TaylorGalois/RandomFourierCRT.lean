import TaylorGalois.RandomFourierLargeSieve

/-!
# Chinese-remainder merging of Fourier grids

For coprime denominators q and r, the sums a/q+b/r run through the
(qr)-grid modulo integers exactly once. We prove the bijection directly,
then merge up to four grids for any periodic function. Applied to the
concrete alphabet Fourier test, this supplies its multi-prime marginals.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Finset Real
open scoped BigOperators Classical

/-- The finite-grid Chinese-remainder map. -/
def gridMerge {q r : ℕ} (a : ZMod q × ZMod r) : ZMod (q*r) :=
  (r*a.1.val+q*a.2.val : ℕ)

theorem gridMerge_injective {q r : ℕ} [NeZero q] [NeZero r]
    (h : q.Coprime r) : Function.Injective (gridMerge (q := q) (r := r)) := by
  intro a b hab
  have hq := congrArg (ZMod.castHom (dvd_mul_right q r) (ZMod q)) hab
  have hr := congrArg (ZMod.castHom (dvd_mul_left r q) (ZMod r)) hab
  simp only [gridMerge,map_add,map_mul,map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    zero_mul,add_zero,ZMod.natCast_zmod_val] at hq
  simp only [gridMerge,map_add,map_mul,map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    zero_mul,zero_add,ZMod.natCast_zmod_val] at hr
  exact Prod.ext ((ZMod.isUnit_iff_coprime r q).mpr h.symm |>.mul_left_cancel hq)
    ((ZMod.isUnit_iff_coprime q r).mpr h |>.mul_left_cancel hr)

theorem gridMerge_bijective {q r : ℕ} [NeZero q] [NeZero r]
    (h : q.Coprime r) : Function.Bijective (gridMerge (q := q) (r := r)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨gridMerge_injective h,by simp only [Fintype.card_prod,ZMod.card]⟩

/-- Coprime Fourier grids merge for every function with integer period. -/
theorem coprime_grid_sum {q r : ℕ} [NeZero q] [NeZero r]
    (h : q.Coprime r) (F : ℝ → ℝ) (hF : ∀ x (z : ℤ), F (x+z)=F x) :
    (∑ a : ZMod q, ∑ b : ZMod r, F ((a.val : ℝ)/q+(b.val : ℝ)/r)) =
      ∑ c : ZMod (q*r), F ((c.val : ℝ)/(q*r : ℕ)) := by
  rw [← Fintype.sum_prod_type
    (fun a : ZMod q × ZMod r => F ((a.1.val : ℝ)/q+(a.2.val : ℝ)/r))]
  apply Fintype.sum_bijective gridMerge (gridMerge_bijective h)
  intro a
  let N := r*a.1.val+q*a.2.val
  let Q := q*r
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hQ : (Q : ℝ) ≠ 0 := by simpa only [Q,Nat.cast_mul] using mul_ne_zero hq hr
  have hphase : (a.1.val : ℝ)/q+(a.2.val : ℝ)/r = (N : ℝ)/Q := by
    dsimp [N,Q]
    push_cast
    field_simp [hq,hr]
  have hn : (N : ℝ) = (N%Q : ℕ)+(Q : ℝ)*(N/Q : ℕ) := by
    exact_mod_cast (Nat.mod_add_div N Q).symm
  have hd : (N : ℝ)/Q = (N%Q : ℕ)/(Q : ℝ)+(N/Q : ℕ) := by
    apply (div_eq_iff hQ).mpr
    rw [add_mul,div_mul_cancel₀ _ hQ]
    simpa only [mul_comm] using hn
  have harg : (a.1.val : ℝ)/q+(a.2.val : ℝ)/r =
      ((gridMerge a).val : ℝ)/(q*r : ℕ)+(N/Q : ℕ) := by
    rw [hphase,hd]
    simp only [gridMerge,ZMod.val_natCast,N,Q]
  rw [harg]
  simpa only [Int.cast_natCast] using hF (((gridMerge a).val : ℝ)/(q*r : ℕ)) ((N/Q : ℕ) : ℤ)

/-- Three coprime grids, grouped from the right. -/
theorem coprime_grid_sum_three {q₁ q₂ q₃ : ℕ} [NeZero q₁] [NeZero q₂] [NeZero q₃]
    (h₂ : q₂.Coprime q₃) (h₁ : q₁.Coprime (q₂*q₃))
    (F : ℝ → ℝ) (hF : ∀ x (z : ℤ), F (x+z)=F x) :
    (∑ a : ZMod q₁, ∑ b : ZMod q₂, ∑ c : ZMod q₃,
      F ((a.val : ℝ)/q₁+((b.val : ℝ)/q₂+(c.val : ℝ)/q₃))) =
      ∑ x : ZMod (q₁*(q₂*q₃)), F ((x.val : ℝ)/(q₁*(q₂*q₃) : ℕ)) := by
  have hi (a : ZMod q₁) := coprime_grid_sum h₂
    (fun x => F ((a.val : ℝ)/q₁+x)) (by
      intro x z
      rw [← add_assoc,hF])
  simp_rw [hi]
  exact coprime_grid_sum h₁ F hF

/-- Four coprime grids, in the form used for the four-prime Fourier test. -/
theorem coprime_grid_sum_four {q₁ q₂ q₃ q₄ : ℕ}
    [NeZero q₁] [NeZero q₂] [NeZero q₃] [NeZero q₄]
    (h₃ : q₃.Coprime q₄) (h₂ : q₂.Coprime (q₃*q₄))
    (h₁ : q₁.Coprime (q₂*(q₃*q₄)))
    (F : ℝ → ℝ) (hF : ∀ x (z : ℤ), F (x+z)=F x) :
    (∑ a : ZMod q₁, ∑ b : ZMod q₂, ∑ c : ZMod q₃, ∑ e : ZMod q₄,
      F ((a.val : ℝ)/q₁+((b.val : ℝ)/q₂+((c.val : ℝ)/q₃+(e.val : ℝ)/q₄)))) =
      ∑ x : ZMod (q₁*(q₂*(q₃*q₄))), F ((x.val : ℝ)/(q₁*(q₂*(q₃*q₄)) : ℕ)) := by
  have hi (a : ZMod q₁) := coprime_grid_sum_three h₃ h₂
    (fun x => F ((a.val : ℝ)/q₁+x)) (by
      intro x z
      rw [← add_assoc,hF])
  simp_rw [hi]
  exact coprime_grid_sum h₁ F hF

/-- Every finite integer-coefficient alphabet transform has period one. -/
theorem intervalFourier_periodic {L : ℕ} (p : Fin L → ℝ) (x : ℝ) (n : ℤ) :
    intervalFourier p (x+n) = intervalFourier p x := by
  unfold intervalFourier
  apply sum_congr rfl
  intro j _
  rw [mul_add,Fourier26.wave_add]
  have hh : Fourier26.wave (2*π*(j.val+1 : ℝ)*n) = 1 := by
    unfold Fourier26.wave
    convert Complex.exp_int_mul_two_pi_mul_I (((j.val : ℤ)+1)*n) using 2
    push_cast
    ring
  rw [hh,mul_one]

/-- The Fourier test bounds two combined residue coordinates with any complementary shift. -/
theorem fourPrime_double_coordinate_sum {L q₁ q₂ r : ℕ}
    [NeZero q₁] [NeZero q₂] {p : Fin L → ℝ}
    (h : Fourier26.FourierTest p) (hc : q₁.Coprime q₂)
    (hqr : (q₁*q₂)*r = 210) (hq : 1 < q₁*q₂) (l : ℤ) :
    (∑ a : ZMod q₁, ∑ b : ZMod q₂,
      ‖intervalFourier p (((a.val : ℝ)/q₁+(b.val : ℝ)/q₂)+(l : ℝ)/r)‖) ≤
      (199/200 : ℝ)*Real.sqrt (q₁*q₂) := by
  rw [coprime_grid_sum hc (fun x => ‖intervalFourier p (x+(l : ℝ)/r)‖) (by
    intro x z
    rw [add_right_comm,intervalFourier_periodic])]
  simpa only [Nat.cast_mul] using fourPrime_coordinate_sum h hqr hq l

/-- Three combined residue coordinates obey the same tested marginal estimate. -/
theorem fourPrime_triple_coordinate_sum {L q₁ q₂ q₃ r : ℕ}
    [NeZero q₁] [NeZero q₂] [NeZero q₃] {p : Fin L → ℝ}
    (h : Fourier26.FourierTest p) (h₂ : q₂.Coprime q₃)
    (h₁ : q₁.Coprime (q₂*q₃)) (hqr : (q₁*(q₂*q₃))*r = 210)
    (hq : 1 < q₁*(q₂*q₃)) (l : ℤ) :
    (∑ a : ZMod q₁, ∑ b : ZMod q₂, ∑ c : ZMod q₃,
      ‖intervalFourier p
        (((a.val : ℝ)/q₁+((b.val : ℝ)/q₂+(c.val : ℝ)/q₃))+(l : ℝ)/r)‖) ≤
      (199/200 : ℝ)*Real.sqrt (q₁*(q₂*q₃)) := by
  rw [coprime_grid_sum_three h₂ h₁ (fun x => ‖intervalFourier p (x+(l : ℝ)/r)‖) (by
    intro x z
    rw [add_right_comm,intervalFourier_periodic])]
  simpa only [Nat.cast_mul] using fourPrime_coordinate_sum h hqr hq l

/-- Four combined coordinates give the complete 210-point Fourier sum. -/
theorem fourPrime_quadruple_coordinate_sum {L q₁ q₂ q₃ q₄ : ℕ}
    [NeZero q₁] [NeZero q₂] [NeZero q₃] [NeZero q₄] {p : Fin L → ℝ}
    (h : Fourier26.FourierTest p) (h₃ : q₃.Coprime q₄)
    (h₂ : q₂.Coprime (q₃*q₄)) (h₁ : q₁.Coprime (q₂*(q₃*q₄)))
    (hprod : q₁*(q₂*(q₃*q₄)) = 210) :
    (∑ a : ZMod q₁, ∑ b : ZMod q₂, ∑ c : ZMod q₃, ∑ e : ZMod q₄,
      ‖intervalFourier p
        ((a.val : ℝ)/q₁+((b.val : ℝ)/q₂+((c.val : ℝ)/q₃+(e.val : ℝ)/q₄)))‖) ≤
      (199/200 : ℝ)*Real.sqrt (q₁*(q₂*(q₃*q₄))) := by
  rw [coprime_grid_sum_four h₃ h₂ h₁ (fun x => ‖intervalFourier p x‖) (by
    intro x z
    rw [intervalFourier_periodic])]
  have hq : 1 < q₁*(q₂*(q₃*q₄)) := by rw [hprod]; decide
  simpa only [Int.cast_zero,zero_div,add_zero,Nat.cast_mul] using
    fourPrime_coordinate_sum (r := 1) h (by simpa only [mul_one] using hprod) hq (0 : ℤ)

end TaylorGalois.RandomPolynomial
