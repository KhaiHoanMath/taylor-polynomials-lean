import TaylorGalois.FactorialShiftDiscriminantSquareClass

/-!
# The local obstruction in degrees divisible by four

For every even positive shift and every prime in the first Newton interval,
the normalized discriminant of the actual shifted section has residue
square class `s*(n+s-p)!`. This closes the local algebra in the remaining
congruence class. A density-zero bound for integers satisfying all these
quadratic-residue conditions is a separate analytic assertion.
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

private theorem even_triangle_of_zero_mod_four {n : ℕ} (hn : n%4=0) :
    Even (n*(n-1)/2) := by
  let k := n/4
  have hn' : n=4*k := by dsimp [k]; omega
  rw [hn']
  refine ⟨k*(4*k-1),?_⟩
  have he : (4*k)*((4*k)-1) = (k*(4*k-1)+k*(4*k-1))*2 := by ring
  rw [he,Nat.mul_div_cancel _ (by decide : 0<2)]

private theorem odd_triangle_sum {m r n : ℕ} (hN : m+r=n)
    (hm : Odd m) (hr : Odd r) (hn : n%4=0) :
    Odd (m*(m-1)/2+r*(r-1)/2) := by
  have hh := even_triangle_of_zero_mod_four hn
  rw [←hN,triangle_add] at hh
  apply Nat.not_even_iff_odd.mp
  intro he
  exact (Nat.not_even_iff_odd.mpr (hm.mul hr)) ((Nat.even_add.mp hh).mp he)

/-- In degree zero modulo four, the complete local square class is
`s*r!`, where `r=n+s-p`. -/
theorem shiftedExpIntegral_discr_local_zero_mod_four {p s n r : ℕ}
    [Fact p.Prime] (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hN : n+s=p+r) (hr : r < p) (hn : n%4=0) :
    ∃ (u : ℤ_[p]) (c : ZMod p),
      ((shiftedExpIntegral s n).map (Int.castRingHom ℤ_[p])).discr =
        (p:ℤ_[p])^(p-s-1)*u ∧
      PadicInt.toZMod u = (s:ZMod p)*(r.factorial:ZMod p)*c^2 ∧ c ≠ 0 := by
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by
    intro hp2
    have hsmod := Nat.even_iff.mp hseven
    omega)
  have hmodd : Odd (p-s) := Nat.Odd.sub_even hsp.le hpodd hseven
  have hmeven : Even (p-s-1) := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hmodd
    omega)
  have hrodd : Odd r := Nat.odd_iff.mpr (by
    have := Nat.even_iff.mp hseven
    have := Nat.odd_iff.mp hpodd
    omega)
  have hreven : Even (r-1) := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hrodd
    omega)
  have hmpos : 0 < p-s := Nat.sub_pos_of_lt hsp
  have hsum : p-s+r=n := by omega
  have hsign := (odd_triangle_sum hsum hmodd hrodd hn).neg_one_pow (α:=ZMod p)
  have hdegree : ((p-s:ℕ):ZMod p) = -(s:ZMod p) := by
    rw [Nat.cast_sub hsp.le]
    simp
  have hdegne : ((p-s:ℕ):ZMod p) ≠ 0 := by
    rw [hdegree]
    exact neg_ne_zero.mpr (by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hs hsp)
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
  have hm : p-s=a+a+1 := by omega
  have hr' : r=d+d+1 := by
    have := Nat.odd_iff.mp hrodd
    omega
  let c : ZMod p := ((p-s:ℕ):ZMod p)^a*b^a*(r.factorial:ZMod p)^d*PadicInt.toZMod R
  refine ⟨u*h.discr*R^2,c,?_,?_,?_⟩
  · rw [hP,DiscriminantProduct.monic_mul hg hh,hu]
    ring
  · simp only [map_mul,map_pow,hures,hhres]
    have hsquare : (-1:ZMod p)^((p-s)*(a+a)/2) *
        (-1:ZMod p)^(r*(r-1)/2) = -1 := by
      rw [←pow_add]
      simpa only [ha] using hsign
    have heq : (-1:ZMod p)^((p-s)*(a+a)/2)*((p-s:ℕ):ZMod p)^(p-s)*b^(a+a)*
        ((-1:ZMod p)^(r*(r-1)/2)*(r.factorial:ZMod p)^r)*
        PadicInt.toZMod R^2 =
        -((p-s:ℕ):ZMod p)*(r.factorial:ZMod p)*
          (((p-s:ℕ):ZMod p)^a*b^a*(r.factorial:ZMod p)^d*PadicInt.toZMod R)^2 := by
      rw [show ((p-s:ℕ):ZMod p)^(p-s)=((p-s:ℕ):ZMod p)*(((p-s:ℕ):ZMod p)^a)^2 by
        rw [hm,pow_add,pow_add,pow_one]; ring]
      rw [show (r.factorial:ZMod p)^r=(r.factorial:ZMod p)*((r.factorial:ZMod p)^d)^2 by
        calc
          _ = (r.factorial:ZMod p)^(d+d+1) :=
            congrArg (fun k : ℕ => (r.factorial:ZMod p)^k) hr'
          _ = _ := by rw [pow_add,pow_add,pow_one]; ring]
      rw [pow_add]
      calc
        _ = ((-1:ZMod p)^((p-s)*(a+a)/2)*(-1:ZMod p)^(r*(r-1)/2))*
            (((p-s:ℕ):ZMod p)*(r.factorial:ZMod p)*
              (((p-s:ℕ):ZMod p)^a*b^a*(r.factorial:ZMod p)^d*PadicInt.toZMod R)^2) := by ring
        _ = _ := by rw [hsquare]; ring
    simpa only [c,hdegree,ha,neg_neg] using heq
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdegne)
      (pow_ne_zero _ hb)) (pow_ne_zero _ hfactne)) hRne

/-- A rational square discriminant must satisfy every local factorial
residue test in the first prime interval. -/
theorem shifted_integral_square_discr_zero_mod_four_test {p s n r : ℕ}
    [Fact p.Prime] (hs : 0 < s) (hseven : Even s) (hsp : s < p)
    (hN : n+s=p+r) (hr : r < p) (hn : n%4=0)
    (hsquare : IsSquare (((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).discr)) :
    IsSquare ((s:ZMod p)*(r.factorial:ZMod p)) := by
  obtain ⟨u,c,hD,hres,hc⟩ :=
    shiftedExpIntegral_discr_local_zero_mod_four hs hseven hsp hN hr hn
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
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 hc)] using
    hred.div (IsSquare.sq c)

end TaylorGalois.Mittag
