import TaylorGalois.LargeGapFactors

/-!
# Uniform reciprocal-product rigidity for positive multipliers

For every positive integer multiplier `N`, the numerator
`X^A + N X^(A-k) - (N+1)` has only its four obvious integral
reciprocal-product mates once `A > 8*k`.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial

/-- The large-gap mate classification is uniform in the positive multiplier. -/
theorem numerator_mate_rigid {N : ℤ} {k A : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hA : 8*k < A)
    {G : ℤ[X]}
    (h : numerator N k A * (numerator N k A).mirror = G * G.mirror) :
    G = numerator N k A ∨ G = -numerator N k A ∨
      G = (numerator N k A).mirror ∨ G = -(numerator N k A).mirror := by
  have hkA : k < A := by omega
  have hm : 0 < 4*k+1 := by omega
  have hkm : k < 4*k+1 := by omega
  have hsep : 2*(4*k+1) ≤ A+1 := by omega
  apply mate_rigid_of_truncation (c := front N k) (d := back N)
    (A := A) (m := 4*k+1) (numerator_degree N hk hkA)
    (numerator_trailing hN hk hkA) hm hsep
    (numerator_mirror_low hN hk hkA hkm hm hsep)
    (numerator_low N hkm hm hsep) ?_ ?_ h
  · rw [weight_numerator hN hk hkA, weight_front_add_back N hk]
  · intro a b ha hb hc hw
    exact truncation_rigid hN hk (by omega) ha hb hc hw

end TaylorGalois.LargeGap
