import TaylorGalois.FactorialShiftDiscriminantTame
import TaylorGalois.FactorialShiftDiscriminantEisenstein
import TaylorGalois.FactorialShiftDiscriminantSchur
import TaylorGalois.FactorialDiscriminantProduct

/-!
# The local discriminant square class in degree one modulo four

For every positive even factorial shift `s`, every prime in the first
factorization interval, and `n = 1 mod 4`, the normalized discriminant
of the actual integral shifted section is `-s` times a nonzero square
in the residue field. The Eisenstein and unramified factors are constructed
by the preceding Hensel development; no local factor or residue formula
is assumed in the endpoint.

This proves the degree-one-modulo-four case of Weinbaum, §4.C,
<https://arxiv.org/html/2610.26873v2#S4.SS3>. The square-class proof avoids
the factorial angular-component calculation: the constant-term exponent
is already even for even shifts.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Mittag
open Polynomial IsLocalRing SchurTruncatedExponential
open scoped Classical

private theorem triangle_add (m r : ℕ) :
    (m+r)*((m+r)-1)/2 = m*(m-1)/2+r*(r-1)/2+m*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show m+(r+1)=(m+r)+1 by omega, Nat.triangle_succ,
      ih, Nat.triangle_succ]
    ring

private theorem even_triangle_of_one_mod_four {n : ℕ} (hn : n%4=1) :
    Even (n*(n-1)/2) := by
  let k := n/4
  have hn' : n=4*k+1 := by dsimp [k]; omega
  rw [hn']
  refine ⟨k*(4*k+1),?_⟩
  have he : (4*k+1)*((4*k+1)-1) = (k*(4*k+1)+k*(4*k+1))*2 := by
    rw [Nat.add_sub_cancel]
    ring
  rw [he,Nat.mul_div_cancel _ (by decide : 0<2)]

private theorem even_triangle_sum {m r n : ℕ} (hN : m+r=n)
    (hr : Even r) (hn : n%4=1) :
    Even (m*(m-1)/2+r*(r-1)/2) := by
  have hh := even_triangle_of_one_mod_four hn
  rw [←hN,triangle_add] at hh
  exact (Nat.even_add.mp hh).mpr (hr.mul_left m)

/-- The exact local square class, with a nonzero square factor. -/
theorem shiftedExpIntegral_discr_local_one_mod_four {p s n r : ℕ}
    [Fact p.Prime] (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hN : n+s=p+r) (hr : r < p) (hn : n%4=1) :
    ∃ (u : ℤ_[p]) (c : ZMod p),
      ((shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p])).discr =
        (p:ℤ_[p])^(p-s-1)*u ∧
      PadicInt.toZMod u = -(s:ZMod p)*c^2 ∧ c ≠ 0 := by
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by
    intro hp2
    have hsmod := Nat.even_iff.mp hseven
    omega)
  have hmodd : Odd (p-s) := Nat.Odd.sub_even hsp.le hpodd hseven
  have hmeven : Even (p-s-1) := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hmodd
    omega)
  have hreven : Even r := Nat.even_iff.mpr (by
    have := Nat.even_iff.mp hseven
    have := Nat.odd_iff.mp hpodd
    omega)
  have hmpos : 0 < p-s := Nat.sub_pos_of_lt hsp
  have hsum : p-s+r=n := by omega
  have hsign := (even_triangle_sum hsum hreven hn).neg_one_pow (α:=ZMod p)
  have hdegree : ((p-s:ℕ):ZMod p) = -(s:ZMod p) := by
    rw [Nat.cast_sub hsp.le]
    simp
  have hdegne : ((p-s:ℕ):ZMod p) ≠ 0 := by
    rw [hdegree]
    exact neg_ne_zero.mpr (by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact (Nat.not_dvd_of_pos_of_lt hs hsp))
  obtain ⟨g,h,hg,hh,hP,hgd,hhd,hgmap,hhmap,hcop,he⟩ :=
    shiftedExpIntegral_padic_eisenstein hsp hN hr
  have hsucc : p-s-1+1=p-s := by omega
  have hcast : ((p-s-1:ℕ):ZMod p)+1 = ((p-s:ℕ):ZMod p) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      congrArg (fun x : ℕ => (x:ZMod p)) hsucc
  obtain ⟨u, b, hu, hub, hb, _huunit⟩ := padic_eisenstein_discr_residue hg he
    (m:=p-s-1) (by omega) (by rw [hcast]; exact hdegne)
  have hures : PadicInt.toZMod u =
      (-1:ZMod p)^((p-s)*(p-s-1)/2)*((p-s:ℕ):ZMod p)^(p-s)*b^(p-s-1) := by
    simpa only [hsucc,hcast] using hub
  have hhres : PadicInt.toZMod h.discr =
      (-1:ZMod p)^(r*(r-1)/2)*(r.factorial:ZMod p)^r := by
    rw [←monic_discr_map PadicInt.toZMod hh,hhmap,schG_discr]
  let R := resultant g h
  have hRunit : IsUnit R := (isUnit_resultant_iff_isCoprime hg).mpr hcop
  have hRne : PadicInt.toZMod R ≠ 0 := (hRunit.map PadicInt.toZMod).ne_zero
  have hfactne : (r.factorial:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact mt (Fact.out : p.Prime).dvd_factorial.mp hr.not_ge
  obtain ⟨a,ha⟩ := hmeven
  obtain ⟨d,hd⟩ := hreven
  let c : ZMod p := ((p-s:ℕ):ZMod p)^a*b^a*(r.factorial:ZMod p)^d*PadicInt.toZMod R
  refine ⟨u*h.discr*R^2,c,?_,?_,?_⟩
  · rw [hP,DiscriminantProduct.monic_mul hg hh,hu]
    ring
  · simp only [map_mul,map_pow,hures,hhres]
    have hm : p-s=a+a+1 := by omega
    have hsquare : (-1:ZMod p)^((p-s)*(a+a)/2) *
        (-1:ZMod p)^((d+d)*(d+d-1)/2) = 1 := by
      rw [←pow_add]
      simpa only [ha,hd] using hsign
    have heq : (-1:ZMod p)^((p-s)*(a+a)/2)*((p-s:ℕ):ZMod p)^(p-s)*b^(a+a)*
        ((-1:ZMod p)^((d+d)*(d+d-1)/2)*(r.factorial:ZMod p)^(d+d))*
        PadicInt.toZMod R^2 =
        ((p-s:ℕ):ZMod p)*(((p-s:ℕ):ZMod p)^a*b^a*(r.factorial:ZMod p)^d*PadicInt.toZMod R)^2 := by
      rw [show ((p-s:ℕ):ZMod p)^(p-s)=((p-s:ℕ):ZMod p)*(((p-s:ℕ):ZMod p)^a)^2 by
        rw [hm,pow_add,pow_add,pow_one]; ring]
      rw [pow_add,pow_add]
      calc
        _ = ((-1:ZMod p)^((p-s)*(a+a)/2)*(-1:ZMod p)^((d+d)*(d+d-1)/2))*
            (((p-s:ℕ):ZMod p)*(((p-s:ℕ):ZMod p)^a*b^a*(r.factorial:ZMod p)^d*PadicInt.toZMod R)^2) := by ring
        _ = _ := by rw [hsquare,one_mul]
    simpa only [c,hdegree,ha,hd] using heq
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdegne)
      (pow_ne_zero _ hb)) (pow_ne_zero _ hfactne)) hRne

end TaylorGalois.Mittag
