import TaylorGalois.FactorialShiftDiscriminantPrime
import TaylorGalois.DiscriminantTransport
import TaylorGalois.FactorialShiftDiscriminantPairs

/-!
# Discriminant square classes of the original rational sections

The nonzero factorial normalization changes a positive-degree
polynomial's discriminant by an explicitly proved even power. This
transfers the local obstruction and the square-discriminant pair test
to the original rational section, without separability assumptions.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Filter

private theorem discr_C_mul_field {K : Type*} [Field K] {f : K[X]} {c : K}
    (hc : c ≠ 0) (hn : 0 < f.natDegree) :
    (C c*f).discr = c^(2*(f.natDegree-1))*f.discr := by
  have hn' : 0 < (C c*f).natDegree := by rwa [natDegree_C_mul hc]
  have h₁ := resultant_deriv (f:=f) (natDegree_pos_iff_degree_pos.mp hn)
  have h₂ := resultant_deriv (f:=C c*f) (natDegree_pos_iff_degree_pos.mp hn')
  rw [natDegree_C_mul hc,derivative_C_mul,resultant_C_mul_right,
    resultant_C_mul_left,h₁,leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hc)] at h₂
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hn)
  have hnsub : f.natDegree-1+1=f.natDegree := by omega
  have hcdeg : c^f.natDegree=c^(f.natDegree-1)*c := by
    rw [←pow_succ,hnsub]
  have hnonzero : (-1:K)^(f.natDegree*(f.natDegree-1)/2)*(c*f.leadingCoeff) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mul_ne_zero hc hl)
  apply mul_left_cancel₀ hnonzero
  calc
    _ = c^f.natDegree*(c^(f.natDegree-1)*
      ((-1:K)^(f.natDegree*(f.natDegree-1)/2)*f.leadingCoeff*f.discr)) := h₂.symm
    _ = _ := by
      have hp : c^(2*(f.natDegree-1))=(c^(f.natDegree-1))^2 := by
        rw [mul_comm 2,pow_mul]
      rw [hcdeg,hp]
      ring

/-- Nonzero scalar normalization preserves the square class of a
positive-degree polynomial's discriminant. -/
theorem discr_C_mul_square_iff {K : Type*} [Field K] {f : K[X]} {c : K}
    (hc : c ≠ 0) (hn : 0 < f.natDegree) :
    IsSquare (C c*f).discr ↔ IsSquare f.discr := by
  rw [discr_C_mul_field hc hn]
  have hp : c^(2*(f.natDegree-1))=(c^(f.natDegree-1))^2 := by
    rw [mul_comm 2, pow_mul]
  rw [hp,mul_comm]
  exact DiscriminantTransport.isSquare_mul_square_iff (pow_ne_zero _ hc)

theorem shifted_integral_discr_square_iff (s : ℕ) {n : ℕ} (hn : 0 < n) :
    IsSquare (((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr) ↔
      IsSquare (shiftedExpSection s n).discr := by
  rw [shiftedExpIntegral_map_rat]
  apply discr_C_mul_square_iff
  · exact_mod_cast Nat.factorial_ne_zero (n+s)
  · rw [show (shiftedExpSection s n).natDegree=n from
      sectionPoly_degree_of_top (by norm_num)]
    exact hn

/-- The nonsquare discriminant result for the original rational section,
without an irreducibility or separability assumption. -/
theorem shifted_eventually_discr_nonsquare_one_mod_four {s : ℕ}
    (hs : 0 < s) (hseven : Even s) :
    ∀ᶠ n : ℕ in atTop, n%4=1 → ¬ IsSquare (shiftedExpSection s n).discr := by
  filter_upwards [shifted_eventually_integral_discr_nonsquare_one_mod_four hs hseven]
    with n hn hmod hsq
  exact hn hmod ((shifted_integral_discr_square_iff s (by omega)).mpr hsq)

/-- The remaining-class local square test, stated for the original
rational section. -/
theorem shifted_section_square_discr_zero_mod_four_test {p s n r : ℕ}
    [Fact p.Prime] (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hN : n+s=p+r) (hr : r < p) (hn : n%4=0)
    (hsquare : IsSquare (shiftedExpSection s n).discr) :
    IsSquare ((s:ZMod p)*(r.factorial:ZMod p)) :=
  shifted_integral_square_discr_zero_mod_four_test hs hseven hsp hN hr hn
    ((shifted_integral_discr_square_iff s (by omega)).mpr hsquare)

/-- Square discriminants of the original rational sections force the
quadratic prime bias of their consecutive coefficient product. -/
theorem shifted_section_square_discriminant_pair_legendre {p s n h : ℕ}
    [Fact p.Prime] (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hpn : p ≤ n+s) (hnp : n+h+s < 2*p)
    (hn : n%4=0) (hnh : (n+h)%4=0)
    (hD : IsSquare (shiftedExpSection s n).discr)
    (hDh : IsSquare (shiftedExpSection s (n+h)).discr) :
    legendreSym p (((n+s+1).ascFactorial h:ℕ):ℤ) = 1 :=
  shifted_square_discriminant_pair_legendre hs hseven hsp hpn hnp hn hnh
    ((shifted_integral_discr_square_iff s (by omega)).mpr hD)
    ((shifted_integral_discr_square_iff s (by omega)).mpr hDh)

end TaylorGalois.Mittag
