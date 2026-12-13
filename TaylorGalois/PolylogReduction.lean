import TaylorGalois.PolylogDerivativeProduct
import TaylorGalois.PolylogResidue

/-!
# Product of the local square corrections

In the second interval the sign changes once for each unit root.
A second difference of the weighted Gauss identity counts these
roots with multiplicity. We transfer the resulting congruence to
the rational discriminant by the resultant formula.
-/

open Polynomial
namespace TaylorGalois.Polylog.Shape
open Reciprocal

variable {K : Type*} [Field K] {v : DiscreteOrder K} {f : K[X]}
  {p q k n : ℕ} {e : ℤ} (h : Shape v f p q k n e)

private def count (v : DiscreteOrder K) (s : Multiset K) : ℕ :=
  (s.map (fun x => if v.val x = 0 then 1 else 0)).sum

private theorem count_formula (v : DiscreteOrder K) (s : Multiset K) {m : ℤ} (hm : 0 < m) :
    let G := fun t => (s.map (contribution v m t)).sum
    (count v s : ℤ) = 2*G 0 - G 1 - G (-1) := by
  dsimp only
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons x s ih =>
    have hx : (↑(if v.val x = 0 then 1 else 0 : ℕ) : ℤ) =
        2*contribution v m 0 x - contribution v m 1 x - contribution v m (-1) x := by
      unfold contribution
      rcases lt_trichotomy (v.val x) 0 with h|h|h
      · have := mul_neg_of_pos_of_neg hm h
        rw [if_neg h.ne,Nat.cast_zero]
        omega
      · norm_num [h]
      · have := mul_pos hm h
        rw [if_neg h.ne',Nat.cast_zero]
        omega
    rw [show count v (x ::ₘ s) = (if v.val x = 0 then 1 else 0) + count v s by simp [count],
      Nat.cast_add,hx,ih]
    simp only [Multiset.map_cons,Multiset.sum_cons]
    ring

include h

private theorem count_units (hs : f.Splits) : count v f.roots = q-p := by
  have hpq := h.pq
  have hpq' : (p:ℤ) ≤ q := by exact_mod_cast hpq
  have h₀ := h.weighted hs (t:=0) (by decide) (by decide)
    (Or.inl rfl) le_rfl (by simp)
  have h₁ := h.weighted hs (t:=1) (by decide) le_rfl
    (Or.inl rfl) le_rfl (by simpa using hpq')
  have h₂ := h.weighted hs (t:=-1) le_rfl (by decide)
    (Or.inr rfl) (by simpa using hpq') le_rfl
  have he := count_formula v f.roots (m:=(n:ℤ)+1) (by positivity)
  dsimp only at he
  rw [h₀,h₁,h₂] at he
  omega

variable [CharZero K]

private theorem product_red (hc : ∀ i ≤ n, 0 < i → f.coeff i = ((i:K)^k)⁻¹)
    (hp : 2 < p) (hk : Odd k) (hn : Odd n) (φ : ℚ →+* K)
    (s : Multiset K) (hs : ∀ x ∈ s, f.IsRoot x) :
    ∃ u : ℚ, v.Red (((-1:K)^count v s * (s.map f.derivative.eval).prod * (φ u)^2) /
      (s.map (fun x => (2:K)^k - x)).prod^(n-1)) 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1,?_⟩
    simp only [count,Multiset.map_zero,Multiset.sum_zero,pow_zero,Multiset.prod_zero,
      map_one,one_pow,one_mul,div_one]
    exact .refl _ _
  | cons x s ih =>
    obtain ⟨u,hu⟩ := h.correct_root hc hp hk hn φ (hs x (Multiset.mem_cons_self ..))
    obtain ⟨w,hw⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    have hr := hu.mul hw (fun _ => v.one.ge) (fun _ => v.one.ge)
    rw [one_mul,div_mul_div_comm] at hr
    refine ⟨u*w,?_⟩
    rw [show count v (x ::ₘ s) = (if v.val x = 0 then 1 else 0) + count v s by simp [count],
      pow_add,map_mul,mul_pow,Multiset.map_cons,Multiset.prod_cons,
      Multiset.map_cons,Multiset.prod_cons,mul_pow]
    convert hr using 1
    ring

/-- Product congruence with the rational evaluation in the denominator. -/
theorem discr_red (hc : ∀ i ≤ n, 0 < i → f.coeff i = ((i:K)^k)⁻¹)
    (hp : 2 < p) (hk : Odd k) (hn : Odd n) (φ : ℚ →+* K) (hs : f.Splits) :
    ∃ u : ℚ, v.Red (((-1:K)^(q-p) * (-1:K)^(n/2) * f.discr * ((n:K)^k)⁻¹ * (φ u)^2) /
      (f.eval ((2:K)^k))^(n-1)) 1 := by
  have h₀ : 0 < f.natDegree := h.deg.symm ▸ (h.prime.pos.trans h.pn)
  have hf := ne_zero_of_natDegree_gt h₀
  have hl := leadingCoeff_ne_zero.mpr hf
  obtain ⟨u,hu⟩ := h.product_red hc hp hk hn φ f.roots (fun x hx => (mem_roots hf).mp hx)
  rw [h.count_units hs] at hu
  have hres := resultant_eq_prod_eval f f.derivative (f.natDegree-1)
    (natDegree_derivative_le _) hs
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp h₀), h.deg] at hres
  have hsgn : (-1:K)^(n*(n-1)/2) = (-1:K)^(n/2) := by
    obtain ⟨m,rfl⟩ := hn
    rw [show (2*m+1)*(2*m+1-1)/2 = (2*m+1)*m by
      rw [Nat.add_sub_cancel,show (2*m+1)*(2*m) = (2*m+1)*m*2 by ring,
        Nat.mul_div_cancel _ (by decide : 0<2)],
      pow_mul, (show Odd (2*m+1) from ⟨m,rfl⟩).neg_one_pow,show (2*m+1)/2 = m by omega]
  rw [hsgn] at hres
  have hlead : ((n:K)^k)⁻¹ = f.leadingCoeff := by
    rw [← coeff_natDegree,h.deg,hc n le_rfl (h.prime.pos.trans h.pn)]
  refine ⟨u,?_⟩
  rw [hlead,hs.eval_eq_prod_roots,mul_pow]
  have hid : (-1:K)^(q-p) * (-1:K)^(n/2) * f.discr * f.leadingCoeff * (φ u)^2 =
      f.leadingCoeff^(n-1) * ((-1:K)^(q-p) * (f.roots.map f.derivative.eval).prod * (φ u)^2) := by
    calc
      _ = (-1:K)^(q-p) * ((-1:K)^(n/2)*f.leadingCoeff*f.discr) * (φ u)^2 := by ring
      _ = _ := by rw [hres];ring
  rw [hid,mul_div_mul_left _ _ (pow_ne_zero _ hl)]
  exact hu

end TaylorGalois.Polylog.Shape
