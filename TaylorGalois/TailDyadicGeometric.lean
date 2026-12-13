import TaylorGalois.TailDyadicNewton
import Mathlib.Algebra.Ring.GeomSum

/-!
# Extending the dyadic edge through an odd geometric factor

Changing the index from a power of two to an odd multiple multiplies
the translated quotient, modulo four, by a polynomial with odd constant.
This leaves the final positive-slope edge unchanged.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Tail
open NumberField Polynomial IsDedekindDomain Reciprocal Finset
open scoped Classical

def dyadicGeometric (q u : ℕ) : ℤ[X] := ∑i∈range u,(X^q)^i

theorem dyadicGeometric_translate_zero (q u : ℕ) :
    ((dyadicGeometric q u).comp (X+1)).coeff 0=(u : ℤ) := by
  simp [dyadicGeometric,coeff_zero_eq_eval_zero,eval_finsetSum]

theorem positive_three_mod_four {k n : ℕ} (hn : k≤n) :
    ((integral 3 k n).reverse.map (Int.castRingHom (ZMod 4)))*(X-1)=
      X^(n+1-k)*(X^k-1) := by
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod 4)))
    (integral_reverse_trinomial 3 hn)
  simp only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C] at h
  norm_num at h
  simp only [map_ofNat] at h
  have h40 : (4 : (ZMod 4)[X])=0 := CharP.cast_eq_zero ((ZMod 4)[X]) 4
  rw [h40,sub_zero] at h
  rw [h]
  have he : (X : (ZMod 4)[X])^(n+1)=X^(n+1-k)*X^k := by
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  rw [he]
  have h4 : (4 : (ZMod 4)[X])=0 := CharP.cast_eq_zero ((ZMod 4)[X]) 4
  linear_combination X^(n+1-k)*h4

theorem positive_three_geometric_mod_four {q u n : ℕ} (_hq : 0<q) (_hu : 0<u)
    (hn : q*u≤n) :
    (((integral 3 (q*u) n).reverse.comp (X+1)).map (Int.castRingHom (ZMod 4)))=
      ((((integral 3 q (n-q*u+q)).reverse.comp (X+1))*
        ((dyadicGeometric q u).comp (X+1))).map (Int.castRingHom (ZMod 4))) := by
  have hn0 : q≤n-q*u+q := by omega
  have he : n-q*u+q+1-q=n+1-q*u := by omega
  have hf := positive_three_mod_four hn
  have hg := positive_three_mod_four hn0
  rw [he] at hg
  have hS : ((dyadicGeometric q u).map (Int.castRingHom (ZMod 4)))*
      (X^q-1)=X^(q*u)-1 := by
    simpa [dyadicGeometric,Polynomial.map_sum,Polynomial.map_pow,pow_mul] using
      geom_sum_mul ((X : (ZMod 4)[X])^q) u
  have hfg : (integral 3 (q*u) n).reverse.map (Int.castRingHom (ZMod 4))=
      (integral 3 q (n-q*u+q)).reverse.map (Int.castRingHom (ZMod 4))*
        (dyadicGeometric q u).map (Int.castRingHom (ZMod 4)) := by
    apply (monic_X_sub_C (1 : ZMod 4)).isRegular.2
    change _*(X-1)=_*(X-1)
    rw [hf]
    calc
      _ = X^(n+1-q*u)*(((dyadicGeometric q u).map (Int.castRingHom (ZMod 4)))*(X^q-1)) := by rw [hS]
      _ = (X^(n+1-q*u)*(X^q-1))*((dyadicGeometric q u).map (Int.castRingHom (ZMod 4))) := by ring
      _ = _ := by rw [←hg]; ring
  have hh := congrArg (fun f : (ZMod 4)[X]=>f.comp (X+1)) hfg
  simpa only [Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_one,mul_comp] using hh

variable {K : Type*} [Field K] [NumberField K]

theorem dyadic_weightInterval_mod_four (P : HeightOneSpectrum (𝓞 K))
    (hP : (2 : 𝓞 K)∈P.asIdeal) {f g : ℤ[X]} {d : ℕ} (hd : 0<d)
    (hfg : f.map (Int.castRingHom (ZMod 4))=g.map (Int.castRingHom (ZMod 4)))
    (hg : let v := orderOfValuation (P.valuation K)
      WeightInterval v (a := d) (b := v.val (2 : K)) (g.map (algebraMap ℤ K))
        (d-1) (2*d-1) ((2*d-1 : ℕ)*v.val (2 : K))) :
    let v := orderOfValuation (P.valuation K)
    WeightInterval v (a := d) (b := v.val (2 : K)) (f.map (algebraMap ℤ K))
      (d-1) (2*d-1) ((2*d-1 : ℕ)*v.val (2 : K)) := by
  let v := orderOfValuation (P.valuation K)
  let e := v.val (2 : K)
  have he : 0<e := order_p_pos P Nat.prime_two (nat_mem_place_iff Nat.prime_two P hP)
  have hd' : (0 : ℤ)<d := by exact_mod_cast hd
  have hrc : ((2*d-1 : ℕ) : ℤ)=2*(d : ℤ)-1 := by omega
  have hh := hg.add_of_higher hd' (q := (f-g).map (algebraMap ℤ K)) (by
    intro j hj
    have hj0 : (f-g).coeff j≠0 := by rw [coeff_map,eq_intCast] at hj;exact_mod_cast hj
    have hc : (4 : ℤ)∣(f-g).coeff j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      have hh := congrArg (fun p : (ZMod 4)[X]=>p.coeff j) hfg
      simpa only [coeff_map,coeff_sub,Int.coe_castRingHom,Int.cast_sub,sub_eq_zero] using hh
    have hv := order_int_dvd_lower P (r := 2) hj0 (by norm_num;exact hc)
    change 2*e≤v.val (((f-g).coeff j : ℤ) : K) at hv
    change ((2*d-1 : ℕ) : ℤ)*e<(d : ℤ)*v.val (((f-g).map (algebraMap ℤ K)).coeff j)+e*j
    rw [hrc,coeff_map,eq_intCast]
    have hj' : (0 : ℤ)≤j := by positivity
    have hmul := mul_le_mul_of_nonneg_left hv hd'.le
    have hje := mul_nonneg he.le hj'
    nlinarith)
  have heq : g.map (algebraMap ℤ K)+(f-g).map (algebraMap ℤ K)=f.map (algebraMap ℤ K) := by
    rw [Polynomial.map_sub]
    ring
  rwa [heq] at hh

theorem odd_constant_weightInterval (P : HeightOneSpectrum (𝓞 K))
    (hP : (2 : 𝓞 K)∈P.asIdeal) {f : ℤ[X]} {a : ℕ}
    (hf : Odd (f.coeff 0)) :
    let v := orderOfValuation (P.valuation K)
    WeightInterval v (a := a) (b := v.val (2 : K)) (f.map (algebraMap ℤ K)) 0 0 0 := by
  let v := orderOfValuation (P.valuation K)
  have he : 0<v.val (2 : K) := order_p_pos P Nat.prime_two (nat_mem_place_iff Nat.prime_two P hP)
  have h0 : f.coeff 0≠0 := by obtain ⟨z,hz⟩ := hf;rw [hz];omega
  have hv : v.val ((f.coeff 0 : ℤ) : K)=0 := order_int_odd P hP hf
  dsimp [v] at hv
  have hc : (f.map (algebraMap ℤ K)).coeff 0≠0 := by rw [coeff_map,eq_intCast];exact_mod_cast h0
  refine ⟨hc,hc,?_,?_,?_,?_⟩
  · simp only [coefficientWeight,coeff_map,eq_intCast,hv,mul_zero,Nat.cast_zero,add_zero]
  · simp only [coefficientWeight,coeff_map,eq_intCast,hv,mul_zero,Nat.cast_zero,add_zero]
  · intro j hj
    unfold coefficientWeight
    rw [coeff_map,eq_intCast] at hj ⊢
    have hh := v.int_integral (f.coeff j) hj
    positivity
  · intro j hj hj0
    unfold coefficientWeight
    rw [coeff_map,eq_intCast] at hj0 ⊢
    have hh := v.int_integral (f.coeff j) hj0
    have hj' : (0 : ℤ)<j := by omega
    positivity

theorem positive_three_odd_multiple_weightInterval {t u n : ℕ}
    (hu : Odd u) (hn : 2^(t+1)*u≤n)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (2 : 𝓞 K)∈P.asIdeal) :
    let v := orderOfValuation (P.valuation K)
    WeightInterval v (a := (2^t : ℕ)) (b := v.val (2 : K))
      (((integral 3 (2^(t+1)*u) n).reverse.comp (X+1)).map (algebraMap ℤ K))
      (2^t-1) (2^(t+1)-1) ((2^(t+1)-1 : ℕ)*v.val (2 : K)) := by
  have hq : 0<2^(t+1) := by positivity
  have hu0 : 0<u := hu.pos
  have he : 2^(t+1)=2*2^t := by rw [pow_succ];omega
  have hb := positive_three_power_two_weightInterval (t := t)
    (n := n-2^(t+1)*u+2^(t+1)) (by omega) P hP
  have hS := odd_constant_weightInterval P hP (a := 2^t)
    (f := (dyadicGeometric (2^(t+1)) u).comp (X+1)) (by
      rw [dyadicGeometric_translate_zero]
      exact_mod_cast hu)
  have hprod := hb.mul (by positivity : (0 : ℤ)<(2^t : ℕ)) hS
  simp only [add_zero,←Polynomial.map_mul] at hprod
  have hmod := positive_three_geometric_mod_four hq hu0 hn
  rw [he] at hprod hmod ⊢
  exact dyadic_weightInterval_mod_four P hP (by positivity) hmod hprod

end TaylorGalois.Tail
