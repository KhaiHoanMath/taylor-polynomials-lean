import TaylorGalois.FactorialShiftGaloisNewton
import TaylorGalois.FactorialShiftGaloisPolynomial

/-! # The same Newton edges in the monic integral normalization -/

noncomputable section
namespace TaylorGalois.Mittag
open Polynomial Reciprocal Tail

/-- Multiplication by a nonzero constant changes the edge height, not
its slope or its contact indices. -/
theorem weightInterval_C_mul {K : Type*} [Field K]
    {v : DiscreteOrder K} {a b : ℤ} {f : K[X]} {l r : ℕ} {w : ℤ}
    {c : K} (hc : c ≠ 0)
    (h : WeightInterval v (a := a) (b := b) f l r w) :
    WeightInterval v (a := a) (b := b) (C c*f) l r (a*v.val c+w) := by
  have hn (j : ℕ) : (C c*f).coeff j ≠ 0 ↔ f.coeff j ≠ 0 := by
    rw [coeff_C_mul]
    exact ⟨fun h => (mul_ne_zero_iff.mp h).2, mul_ne_zero hc⟩
  have hw (j : ℕ) (hj : f.coeff j ≠ 0) :
      coefficientWeight v (a := a) (b := b) (C c*f) j =
        a*v.val c+coefficientWeight v (a := a) (b := b) f j := by
    unfold coefficientWeight
    rw [coeff_C_mul, v.mul hc hj]
    ring
  refine ⟨(hn _).mpr h.left_ne, (hn _).mpr h.right_ne, ?_, ?_, ?_, ?_⟩
  · rw [hw _ h.left_ne, h.left_eq]
  · rw [hw _ h.right_ne, h.right_eq]
  · intro j hj
    rw [hw _ ((hn _).mp hj)]
    have := h.lower j ((hn _).mp hj)
    omega
  · intro j hout hj
    rw [hw _ ((hn _).mp hj)]
    have := h.outside j hout ((hn _).mp hj)
    omega

/-- The monic integral normalization has the initial slope `-1/(p-s)`. -/
theorem shifted_integral_initial_edge {s n p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsp : s < p) (hpn : p ≤ n+s) (hsq : n+s < p^2) :
    ∃ w : ℤ, WeightInterval (@pOrder p ⟨hp⟩) (a := (p-s : ℕ)) (b := 1)
      ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)) 0 (p-s) w := by
  rw [shiftedExpIntegral_map_rat]
  exact ⟨_, weightInterval_C_mul
    (by exact_mod_cast Nat.factorial_ne_zero (n+s))
    (shifted_initial_edge hp hs hsp hpn hsq)⟩

/-- The monic integral normalization has the internal slope `-1/p`. -/
theorem shifted_integral_second_edge {s n p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsp : s < p) (hlo : 2*p ≤ n+s)
    (hhi : n+s < 3*p) (hsq : n+s < p^2) :
    ∃ w : ℤ, WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := 1)
      ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)) (p-s) (2*p-s) w := by
  rw [shiftedExpIntegral_map_rat]
  exact ⟨_, weightInterval_C_mul
    (by exact_mod_cast Nat.factorial_ne_zero (n+s))
    (shifted_second_edge hp hs hsp hlo hhi hsq)⟩

end TaylorGalois.Mittag
