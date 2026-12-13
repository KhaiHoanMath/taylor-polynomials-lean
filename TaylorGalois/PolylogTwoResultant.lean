import TaylorGalois.PolylogTwoProduct
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The logarithmic resultant

Multiplying by the factor at one allows us to use all nth roots.
The identity is kept free of division by this factor.
-/

namespace TaylorGalois.Polylog.Two
open Polynomial Finset

variable {n d D : ℕ}

/-- Euler's geometric sum identity for the logarithmic derivative. -/
theorem derivative (c : ℚ) (n : ℕ) :
    (X - C 1) * (L c 1 n).derivative = X^n - C 1 := by
  rw [L_eq,map_add,derivative_C,zero_add,derivative_sum]
  have h (j : ℕ) : Polynomial.derivative
      (C ((((j+1:ℕ):ℚ)^1)⁻¹) * X^(j+1)) = X^j := by
    rw [derivative_C_mul_X_pow,pow_one,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      map_one,one_mul,Nat.add_sub_cancel]
  simp_rw [h,map_one]
  exact mul_geom_sum _ _

noncomputable def norm (n : ℕ) : ℚ := resultant (X^n-C 1) (L 1 1 n) n n

/-- The signed resultant identity in degrees congruent to one modulo four. -/
theorem norm_eq (hn : n%8 = 1) :
    (n:ℚ) * norm n = (L 1 1 n).eval 1 * (L 1 1 n).discr := by
  have hpos : 0 < n := by omega
  let f := L 1 1 n
  have hd : f.natDegree = n := degree one_ne_zero _ _
  have hl : f.leadingCoeff = (n:ℚ)⁻¹ := by
    unfold f
    rw [← coeff_natDegree,degree one_ne_zero,coeff_L,if_pos le_rfl,if_neg hpos.ne',pow_one]
  have hs : (-1:ℚ)^((n-1)*n) = 1 := (show Even ((n-1)*n) from
    (show Even (n-1) from ⟨(n-1)/2, by omega⟩).mul_right _).neg_one_pow
  have hs' : (-1:ℚ)^(n*(n-1)/2) = 1 := by
    have h : n*(n-1)/2 = n*(2*((n-1)/4)) := by
      conv_lhs => rw [show n-1 = 2*(2*((n-1)/4)) by omega,
        show n*(2*(2*((n-1)/4))) = n*(2*((n-1)/4))*2 by ring,
        Nat.mul_div_cancel _ (by decide : 0<2)]
    rw [h];exact ((even_two.mul_right _).mul_left _).neg_one_pow
  have hr := resultant_deriv (natDegree_pos_iff_degree_pos.mp (show 0 < f.natDegree by omega))
  rw [hd,hs',hl,one_mul] at hr
  have hm := resultant_mul_left (X-C 1) f.derivative f n hd.le
  rw [derivative,natDegree_X_sub_C,natDegree_derivative,hd,show 1+(n-1) = n by omega,
    resultant_X_sub_C_left f n 1 hd.le,resultant_comm f.derivative,hs,one_mul,hr] at hm
  change norm n = f.eval 1 * ((n:ℚ)⁻¹ * f.discr) at hm
  rw [hm]
  change _ = f.eval 1 * f.discr
  field_simp

variable {K : Type*} [Field K] [CharZero K] (φ : ℚ →+* K) {z : K}

omit [CharZero K] in
theorem norm_product (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    φ (norm n) = ∏ i ∈ range n, ((L 1 1 n).map φ).eval (z^i) := by
  have hs : (X^n-C (1:K)).Splits := by
    rw [splits_iff_card_roots,natDegree_X_pow_sub_C]
    exact hz.card_nthRoots_one
  have ht := resultant_eq_prod_eval (X^n-C (1:K)) ((L 1 1 n).map φ) n
    (natDegree_map_le.trans (degree one_ne_zero _ _).le) hs
  rw [natDegree_X_pow_sub_C,(monic_X_pow_sub_C 1 hn.ne').leadingCoeff,one_pow,one_mul] at ht
  unfold norm
  rw [← resultant_map_map,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,map_one,ht]
  change ((nthRoots n (1:K)).map _).prod = _
  rw [hz.nthRoots_eq (one_pow n),Multiset.map_map,Finset.prod_eq_multiset_prod,Finset.range_val]
  simp only [Function.comp_def,mul_one]

variable (w : Window n d) (u : Denom n D)
include w u

theorem P_eq (x : K) : P D n d x =
    x^(n-4*d) * (φ (↑(D*(4*d):ℕ)) * ((L 1 1 n).map φ).eval x) := by
  rw [P,eval_map,eval₂_eq_sum_range,degree one_ne_zero]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_L,if_pos hi',← mul_assoc]
  by_cases h₀ : i=0
  · simp [h₀,coeff]
  rw [if_neg h₀,pow_one,map_inv₀,map_natCast,map_natCast]
  congr 1
  rw [← div_eq_mul_inv,eq_div_iff (Nat.cast_ne_zero.mpr h₀)]
  exact_mod_cast coeff_eq w u hi' h₀

theorem P_product (hn : Odd n) (hz : IsPrimitiveRoot z n) :
    (∏ i ∈ range n, P D n d (z^i)) = φ (↑(D*(4*d):ℕ))^n * φ (norm n) := by
  have hp : (∏ i ∈ range n, z^i) = 1 := by
    rw [prod_pow_eq_pow_sum,sum_range_id,hz.pow_eq_one_iff_dvd]
    obtain ⟨m,rfl⟩ := hn
    refine ⟨m,?_⟩
    rw [Nat.add_sub_cancel,show (2*m+1)*(2*m) = (2*m+1)*m*2 by ring,
      Nat.mul_div_cancel _ (by decide : 0<2)]
  simp_rw [P_eq φ w u]
  rw [prod_mul_distrib,prod_pow,hp,one_pow,one_mul,prod_mul_distrib,prod_const,
    card_range,norm_product φ hn.pos hz]


/-- The discriminant with the full power of two removed. -/
noncomputable def scaled (n d : ℕ) : ℚ :=
  ((4*d:ℕ):ℚ)^(n-1) * (L 1 1 n).discr

/-- Rational normalization of the product including the root one. -/
theorem scaled_relation (hn : n%8=1) (hz : IsPrimitiveRoot z n) :
    φ (scaled n d) * (D:K)^(n-1) * P D n d 1 =
      (n:K) * ∏ i ∈ range n, P D n d (z^i) := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have he : ((L 1 1 n).map φ).eval 1 = φ ((L 1 1 n).eval 1) := by
    rw [eval_map,eval₂_at_one]
  rw [P_product φ w u ho hz,P_eq φ w u,one_pow,one_mul,he,← map_natCast φ n,
    ← map_natCast φ D]
  simp only [← map_pow,← map_mul]
  apply congrArg φ
  unfold scaled
  let a := (↑(D*(4*d):ℕ):ℚ)
  calc
    _ = a^(n-1)*a*((L 1 1 n).eval 1*(L 1 1 n).discr) := by
      unfold a
      rw [Nat.cast_mul D,mul_pow];ring
    _ = _ := by rw [← norm_eq hn,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)];ring

end TaylorGalois.Polylog.Two
