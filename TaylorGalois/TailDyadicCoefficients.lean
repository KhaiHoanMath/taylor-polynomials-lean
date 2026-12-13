import TaylorGalois.TailPrimeReductionGeneral
import Mathlib.Data.ZMod.Basic

/-!
# The last dyadic Newton edge for a power-of-two change index

Modulo four, a power-of-two binomial has only its two endpoints and
the middle coefficient. Translation of the reciprocal section therefore
exhibits its final positive-slope Newton edge without a Hensel argument.
-/

namespace TaylorGalois.Tail
open Polynomial

theorem square_special_mod_four {R : Type*} [CommRing R]
    (h4 : (4 : R)=0) (x : R) :
    (1+2*x+x^2)^2 = 1+2*x^2+x^4 := by
  linear_combination (x+x^2+x^3)*h4

theorem power_two_binomial_mod_four (t : ℕ) :
    (X+1 : (ZMod 4)[X])^(2^(t+1)) =
      1+2*X^(2^t)+X^(2^(t+1)) := by
  have h4 : (4 : (ZMod 4)[X])=0 := CharP.cast_eq_zero ((ZMod 4)[X]) 4
  induction t with
  | zero => norm_num; ring
  | succ t ih =>
    have ht : 2^(t+1)=2^t*2 := pow_succ 2 t
    rw [show 2^(t+1+1)=2^(t+1)*2 by rw [pow_succ],pow_mul,ih,ht,pow_mul]
    rw [square_special_mod_four h4]
    congr 1
    rw [←pow_mul]
    congr 1
    omega

theorem positive_three_power_two_translation {t n : ℕ} (hn : 2^(t+1) ≤ n) :
    (((integral 3 (2^(t+1)) n).reverse.comp (X+1)).map
      (Int.castRingHom (ZMod 4))) =
      (X+1)^(n+1-2^(t+1)) *
        (2*X^(2^t-1)+X^(2^(t+1)-1)) := by
  let k := 2^(t+1)
  let d := 2^t
  let m := n+1-k
  have hk : 0<k := by dsimp [k]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hkm : m+k=n+1 := Nat.sub_add_cancel (by dsimp [k];omega)
  have h := congrArg (fun f : ℤ[X] =>
    (f.comp (X+1)).map (Int.castRingHom (ZMod 4))) (integral_reverse_trinomial 3 hn)
  simp only [mul_comp,sub_comp,add_comp,pow_comp,X_comp,C_comp,one_comp,
    add_sub_cancel_right,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_add,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C] at h
  norm_num at h
  simp only [map_ofNat] at h
  have h40 : (4 : (ZMod 4)[X])=0 := CharP.cast_eq_zero ((ZMod 4)[X]) 4
  rw [h40,sub_zero] at h
  change _ * (X : (ZMod 4)[X]) = (X+1)^(n+1)+3*(X+1)^m at h
  have he : (X+1 : (ZMod 4)[X])^(n+1)+3*(X+1)^m =
      (X+1)^m*(2*X^(d-1)+X^(k-1))*X := by
    rw [←hkm,pow_add]
    have hb := power_two_binomial_mod_four t
    change (X+1 : (ZMod 4)[X])^k=1+2*X^d+X^k at hb
    rw [hb]
    have hdX : (X : (ZMod 4)[X])^(d-1)*X=X^d := by
      rw [←pow_succ,Nat.sub_add_cancel hd]
    have hkX : (X : (ZMod 4)[X])^(k-1)*X=X^k := by
      rw [←pow_succ,Nat.sub_add_cancel hk]
    have h4 : (4 : (ZMod 4)[X])=0 := CharP.cast_eq_zero ((ZMod 4)[X]) 4
    calc
      _ = (X+1)^m*(2*X^d+X^k) := by linear_combination (X+1)^m*h4
      _ = _ := by rw [←hdX,←hkX]; ring
  have hh := h.trans he
  ext i
  have hi := congrArg (fun f : (ZMod 4)[X] => f.coeff (i+1)) hh
  simpa only [coeff_mul_X] using hi

theorem positive_three_power_two_coefficient {t n : ℕ} (hn : 2^(t+1) ≤ n) (j : ℕ) :
    ∃ z : ℤ, ((integral 3 (2^(t+1)) n).reverse.comp (X+1)).coeff j =
      4*z+2*(if 2^t-1≤j then ((n+1-2^(t+1)).choose (j-(2^t-1)) : ℤ) else 0)+
        (if 2^(t+1)-1≤j then ((n+1-2^(t+1)).choose (j-(2^(t+1)-1)) : ℤ) else 0) := by
  let g := (integral 3 (2^(t+1)) n).reverse.comp (X+1)
  let A : ℤ := if 2^t-1≤j then ((n+1-2^(t+1)).choose (j-(2^t-1)) : ℤ) else 0
  let B : ℤ := if 2^(t+1)-1≤j then ((n+1-2^(t+1)).choose (j-(2^(t+1)-1)) : ℤ) else 0
  have hc := congrArg (fun f : (ZMod 4)[X] => f.coeff j)
    (positive_three_power_two_translation hn)
  have hh : ((g.coeff j : ℤ) : ZMod 4) = 2*(A : ZMod 4)+(B : ZMod 4) := by
    have he : (X+1 : (ZMod 4)[X])^(n+1-2^(t+1)) *
        (2*X^(2^t-1)+X^(2^(t+1)-1)) =
        C 2*((X+1)^(n+1-2^(t+1))*X^(2^t-1))+
          (X+1)^(n+1-2^(t+1))*X^(2^(t+1)-1) := by
      rw [map_ofNat]
      ring
    rw [he,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X_pow',
      coeff_X_add_one_pow,coeff_X_add_one_pow] at hc
    simpa only [g,A,B,coeff_map,Int.cast_ite,Int.cast_natCast,Int.cast_zero,
      Int.coe_castRingHom] using hc
  have hd : (4 : ℤ) ∣ g.coeff j-(2*A+B) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    push_cast
    rw [hh]
    ring
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,?_⟩
  change g.coeff j=4*z+2*A+B
  linarith

theorem positive_three_power_two_edge_coefficients {t n : ℕ} (hn : 2^(t+1)≤n) :
    let g := (integral 3 (2^(t+1)) n).reverse.comp (X+1)
    (∃ z : ℤ, g.coeff (2^t-1)=4*z+2) ∧
      Odd (g.coeff (2^(t+1)-1)) ∧
      (∀ j<2^t-1, (4 : ℤ)∣g.coeff j) ∧
      (∀ j<2^(t+1)-1, (2 : ℤ)∣g.coeff j) := by
  let d := 2^t
  let k := 2^(t+1)
  have hd : 0<d := by dsimp [d]; positivity
  have hk : k=2*d := by dsimp [k,d]; rw [pow_succ]; omega
  have hdk : d-1<k-1 := by omega
  change (∃ z : ℤ, _=4*z+2) ∧ Odd _ ∧ (∀ j<d-1, _) ∧ (∀ j<k-1, _)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := positive_three_power_two_coefficient hn (d-1)
    refine ⟨z,?_⟩
    simpa only [show 2^t=d from rfl,show 2^(t+1)=k from rfl,
      le_refl,if_true,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,
      if_neg (by omega : ¬k-1≤d-1),mul_one,add_zero] using hz
  · obtain ⟨z,hz⟩ := positive_three_power_two_coefficient hn (k-1)
    simp only [show 2^t=d from rfl,show 2^(t+1)=k from rfl,
      le_refl,if_true,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,
      if_pos hdk.le] at hz
    exact ⟨2*z+((n+1-k).choose (k-1-(d-1)) : ℤ),by rw [hz]; ring⟩
  · intro j hj
    obtain ⟨z,hz⟩ := positive_three_power_two_coefficient hn j
    simp only [show 2^t=d from rfl,show 2^(t+1)=k from rfl,
      if_neg (by omega : ¬d-1≤j),if_neg (by omega : ¬k-1≤j),mul_zero,add_zero] at hz
    exact ⟨z,hz⟩
  · intro j hj
    obtain ⟨z,hz⟩ := positive_three_power_two_coefficient hn j
    simp only [show 2^t=d from rfl,show 2^(t+1)=k from rfl,
      if_neg (by omega : ¬k-1≤j),add_zero] at hz
    refine ⟨2*z+(if d-1≤j then ((n+1-k).choose (j-(d-1)) : ℤ) else 0),?_⟩
    rw [hz]
    ring

end TaylorGalois.Tail
