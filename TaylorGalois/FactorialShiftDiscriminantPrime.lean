import TaylorGalois.FactorialShiftDiscriminantSquareClass
import TaylorGalois.FactorialShiftDiscriminantNonresidue
import TaylorGalois.PrimeSupplyAP

/-!
# Nonsquare discriminants in degree one modulo four

An actual prime in `p ≡ -1 (mod 4s)` supplies the quadratic obstruction.
The fixed-progression prime number theorem provides such primes in a
proportional interval for every sufficiently large degree. There is no
hypothesis asserting a discriminant formula, prime supply, or nonsquareness
in the eventual endpoint.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial Filter Finset
open scoped Classical Topology

/-- The actual integral shifted polynomial has nonsquare rational
 discriminant at a prime whose residue class makes `-s` nonsquare. -/
theorem shifted_integral_discr_nonsquare_of_prime {p s n r : ℕ}
    [Fact p.Prime] (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hN : n+s=p+r) (hr : r < p) (hn : n%4=1)
    (hclass : p%(4*s)=4*s-1) :
    ¬ IsSquare (((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr) := by
  obtain ⟨u,c,hD,hres,hc⟩ :=
    shiftedExpIntegral_discr_local_one_mod_four hs hseven hsp hN hr hn
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by
    intro hp2
    have hsmod := Nat.even_iff.mp hseven
    omega)
  have hmeven : Even (p-s-1) := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hpodd
    have := Nat.even_iff.mp hseven
    omega)
  have hmap :
      ((((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr : ℚ_[p])) =
      ((((shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p])).discr : ℤ_[p]) : ℚ_[p]) := by
    rw [monic_discr_map (Int.castRingHom ℚ) (shiftedExpIntegral_monic s n),
      monic_discr_map (Int.castRingHom ℤ_[p]) (shiftedExpIntegral_monic s n)]
    simp
  intro hsquare
  have hsq : IsSquare ((p:ℚ_[p])^(p-s-1)*(u:ℚ_[p])) := by
    have h := hsquare.map (Rat.castHom ℚ_[p])
    change IsSquare ((((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr : ℚ_[p])) at h
    rw [hmap,hD] at h
    simpa using h
  have hpne : (p:ℚ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hu : IsSquare (u:ℚ_[p]) := by
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ hpne)] using
      hsq.div (hmeven.isSquare_pow (p:ℚ_[p]))
  have hred := (padicInt_isSquare_of_coe hu).map PadicInt.toZMod
  rw [hres] at hred
  have hsquare_neg : IsSquare (-(s:ZMod p)) := by
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)] using
      hred.div (IsSquare.sq c)
  exact shifted_neg_nonsquare_in_class hs hclass hsquare_neg

/-- A prime in the fixed nonresidue progression in a safe subinterval of
 the first Newton interval. -/
theorem eventually_shifted_nonresidue_prime {s : ℕ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ s < p ∧ p ≤ n+s ∧
      n+s < 2*p ∧ p%(4*s)=4*s-1 := by
  letI : NeZero (4*s) := ⟨by omega⟩
  obtain ⟨δ,hδ,hS⟩ := PrimeSupply.eventually_primes_product
    (-1:ZMod (4*s)) (isUnit_one.neg) (t:=(3/4:ℝ)) (u:=7/8)
    (by norm_num) (by norm_num)
  filter_upwards [hS,eventually_ge_atTop (100*(s+1))] with n hn hnlarge
  obtain ⟨S,hmem,hprod⟩ := hn
  have hne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,prod_empty,Real.log_one] at hprod
    have hpos : 0 < δ*(n:ℝ) := mul_pos hδ (by exact_mod_cast (show 0<n by omega))
    linarith
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hprime,hpl,hpu,hclass⟩ := hmem p hp
  have hpl' : 3*n < 4*p := by exact_mod_cast (show (3:ℝ)*n<4*p by linarith)
  have hpu' : 8*p ≤ 7*n := by exact_mod_cast (show (8:ℝ)*p≤7*n by linarith)
  refine ⟨p,hprime,by omega,by omega,by omega,?_⟩
  have h := congrArg ZMod.val hclass
  rw [ZMod.val_natCast] at h
  have heq : (-1:ZMod (4*s)).val = 4*s-1 := by
    have hq : 4*s=(4*s-1)+1 := by omega
    conv_lhs => rw [hq]
    exact ZMod.val_neg_one _
  exact h.trans heq

/-- For every fixed positive even shift, all sufficiently large degrees
 congruent to one modulo four have nonsquare discriminant. -/
theorem shifted_eventually_integral_discr_nonsquare_one_mod_four {s : ℕ}
    (hs : 0 < s) (hseven : Even s) :
    ∀ᶠ n : ℕ in atTop, n%4=1 →
      ¬ IsSquare (((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr) := by
  filter_upwards [eventually_shifted_nonresidue_prime hs] with n hn hmod
  obtain ⟨p,hp,hsp,hpn,hnp,hclass⟩ := hn
  letI : Fact p.Prime := ⟨hp⟩
  exact shifted_integral_discr_nonsquare_of_prime hs hseven hsp
    (r:=n+s-p) (by omega) (by omega) hmod hclass

end TaylorGalois.Mittag
