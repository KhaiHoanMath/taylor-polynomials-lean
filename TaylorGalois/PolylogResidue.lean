import TaylorGalois.PolylogShape
import TaylorGalois.PolylogFrobenius

/-!
# Residues of the derivatives for odd weights

At a nonunit root x the dominant term of the derivative has index
1 or n. At a unit root, subtract p times the polynomial equation
from x times the derivative and use the term of index 2p.

We normalize by (2^k − x)^(n−1). Its product is a rational square
in odd degree, by evaluation at 2^k. This point of evaluation works
in both prime intervals, since each unit root reduces to −2^k.
-/

open Polynomial Finset
namespace TaylorGalois.Polylog.Shape
open Reciprocal Reciprocal.DiscreteOrder

variable {K : Type*} [Field K] {v : DiscreteOrder K} {f : K[X]}
  {p q k n : ℕ} {e : ℤ} (h : Shape v f p q k n e) {x : K}
include h

private theorem leading_derivative (hr : f.IsRoot x) (z : K) (hz : z ≠ 0)
    {j b : ℕ} (hj : j ≤ n)
    (hl : ∀ i ≤ n, i ≠ j → i ≠ b →
      v.val x + v.val z < v.val ((i:K)-(b:ℕ)) + v.val (f.coeff i * x^i)) :
    v.Red (f.derivative.eval x / z) (((j:K)-(b:ℕ))*(f.coeff j*x^j) / (x*z)) := by
  have hx := h.root_ne hr
  rw [← mul_div_mul_left (f.derivative.eval x) z hx,h.eval_diff hr b]
  refine v.reduce_sum (mem_range.mpr (Nat.lt_succ_of_le hj)) (mul_ne_zero hx hz) ?_
  intro i hi hij hdi
  have hb : i ≠ b := fun he => hdi (by simp [he])
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hdi
  rw [v.mul hx hz, v.mul h₁ h₂]
  exact hl _ (Nat.le_of_lt_succ (mem_range.mp hi)) hij hb

private theorem two_order (hp : 2 < p) : v.val 2 = 0 := by
  have hq := h.pq
  have hpn := h.pn
  simpa only [Nat.cast_ofNat,if_neg (by omega : ¬(2=p ∨ 2=q))]
    using h.nat_val 2 (by omega) (by decide)

variable [CharZero K]

private theorem residual_root (hc : ∀ i ≤ n, 0 < i → f.coeff i = ((i:K)^k)⁻¹)
    (hp : 2 < p) (hr : f.IsRoot x) (hx : v.val x = 0) :
    v.Red x (-(2:K)^k) := by
  have hx' := h.root_ne hr
  have hpq : q = 2*p := by
    rcases h.cases with hq|h₁
    · exact (h.no_unit hq hr hx).elim
    exact h₁.1
  have hpn := h.pn
  have he := h.pos_e
  have hq := h.right
  have hp₀ : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr h.prime.ne_zero
  have hpv : v.val (p:K) = e := by rw [h.nat_val p hpn.le h.prime.ne_zero,if_pos (Or.inl rfl)]
  refine red_root_neg_two_pow h.prime (by rw [hpv];exact he) two_ne_zero (h.two_order hp) hx' hx ?_
  let u := fun i => f.coeff i * x^i
  have h₀ := mul_ne_zero (h.all_ne p hpn.le) (pow_ne_zero p hx')
  have hred := v.reduce_sum (s:=(range (n+1)).erase q) (u:=u) (a:=p)
    (mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩) h₀ (by
      intro i hi hip _
      obtain ⟨hiq,hi'⟩ := mem_erase.mp hi
      unfold u
      rw [h.term hr hpn.le,h.term hr (Nat.le_of_lt_succ (mem_range.mp hi')),
        if_pos (Or.inl rfl),if_neg (by tauto : ¬(i=p ∨ i=q)), hx]
      simp only [mul_zero,add_zero]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast h.pos)) he)
  have hsum : ∑ i ∈ (range (n+1)).erase q, u i = -u q := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_erase_add _ _ (mem_range.mpr (by omega))]
    exact h.sum_eq hr
  rw [hsum, div_self h₀] at hred
  have hm := hred.mul (Red.refl v (-(2:K)^k)) (fun _ => v.one.ge)
    (fun _ => by rw [v.neg,v.pow_eq two_ne_zero,h.two_order hp,mul_zero])
  rw [one_mul] at hm
  convert hm using 1
  unfold u
  rw [hc p hpn.le (by omega),hc q hq.le (by omega),hpq,Nat.cast_mul,Nat.cast_ofNat,
    mul_pow,two_mul,pow_add]
  field_simp


private theorem unit_derivative_red (hc : ∀ i ≤ n, 0 < i → f.coeff i = ((i:K)^k)⁻¹)
    (hp : 2 < p) (hr : f.IsRoot x) (hx : v.val x = 0) :
    v.Red (f.derivative.eval x / (-((2:K)^k)^(2*(p-1)) / (p:K)^(k-1))) 1 := by
  let A := (2:K)^k
  let z := -A^(2*(p-1)) / (p:K)^(k-1)
  have ha : A ≠ 0 := pow_ne_zero _ two_ne_zero
  have hav : v.val A = 0 := by unfold A; rw [v.pow_eq two_ne_zero,h.two_order hp,mul_zero]
  have hx' := h.root_ne hr
  have hcase : q = 2*p ∧ 2 ≤ k := h.cases.resolve_left (fun he => h.no_unit he hr hx)
  obtain ⟨hpq,hk⟩ := hcase
  have he := h.pos_e
  have hq := h.right
  have hp₀ : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr h.prime.ne_zero
  have hpv : v.val (p:K) = e := by rw [h.nat_val p h.pn.le h.prime.ne_zero,if_pos (Or.inl rfl)]
  have hz : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha)) (pow_ne_zero _ hp₀)
  have hzv : v.val z = (1-(k:ℤ))*e := by
    have hv := v.mul hz (pow_ne_zero (k-1) hp₀)
    rw [show z * (p:K)^(k-1) = -A^(2*(p-1)) by exact div_mul_cancel₀ _ (pow_ne_zero _ hp₀),
      v.neg,v.pow_eq ha,hav,mul_zero,v.pow_eq hp₀,hpv,Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_one] at hv
    linarith only [hv]
  have hl := h.leading_derivative hr z hz (j:=q) (b:=p) hq.le (by
    intro i hi hiq hip
    have hv := v.int_integral ((i:ℤ)-p) (Int.cast_ne_zero.mpr (by omega))
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at hv
    rw [h.term hr hi,if_neg (by tauto : ¬(i=p ∨ i=q)), hx,hzv,
      mul_zero,zero_add,zero_add,add_zero]
    exact (mul_neg_of_neg_of_pos (by omega : 1-(k:ℤ) < 0) he).trans_le hv)
  have hr' : v.Red (x / -A) 1 := by
    intro hne
    have hm := v.mul hne (neg_ne_zero.mpr ha)
    rw [sub_mul,div_mul_cancel₀ _ (neg_ne_zero.mpr ha),one_mul, v.neg,hav,add_zero] at hm
    rw [← hm]
    exact h.residual_root hc hp hr hx (by
      simpa only [sub_mul,div_mul_cancel₀ _ (neg_ne_zero.mpr ha),one_mul] using
        mul_ne_zero hne (neg_ne_zero.mpr ha))
  apply hl.trans
  convert hr'.pow_one (2*(p-1)+1) using 1
  rw [hc q hq.le (by omega),hpq,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  change (2*(p:K)-p)*((A*(p:K)^k)⁻¹*x^(2*p)) / (x*z) = _
  unfold z
  rw [show (p:K)^k = (p:K)^(k-1)*p by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)],
    show x^(2*p) = x^(2*(p-1)+1)*x by rw [← pow_succ,show 2*(p-1)+1+1 = 2*p by omega],
    div_pow,pow_succ (-A), (even_two.mul_right (p-1)).neg_pow]
  field_simp
  ring


private theorem negative_derivative_red (hc : ∀ i ≤ n, 0 < i → f.coeff i = ((i:K)^k)⁻¹)
    (hr : f.IsRoot x) (hx : v.val x < 0) :
    v.Red (f.derivative.eval x / (x^(n-1) / (n:K)^(k-1))) 1 := by
  have hpn := h.pn
  have hqn := h.right
  have hn : 1 ≤ n := by omega
  have hk := h.pos
  have hx' := h.root_ne hr
  have hn' : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z := x^(n-1) / (n:K)^(k-1)
  have hz : z ≠ 0 := div_ne_zero (pow_ne_zero _ hx') (pow_ne_zero _ hn')
  have hzv : v.val z = ((n:ℤ)-1)*v.val x := by
    have hv := v.mul hz (pow_ne_zero (k-1) hn')
    rw [show z * (n:K)^(k-1) = x^(n-1) by exact div_mul_cancel₀ _ (pow_ne_zero _ hn'),
      v.pow_eq hx',v.pow_eq hn',h.nat_val n le_rfl (by omega),
      if_neg (by omega : ¬(n=p ∨ n=q)),mul_zero,add_zero,Nat.cast_sub hn,Nat.cast_one] at hv
    exact hv.symm
  have hl := h.leading_derivative hr z hz (j:=n) (b:=0) le_rfl
    (by rw [hzv]; exact h.neg_higher hr hx)
  rw [Nat.cast_zero,sub_zero,hc n le_rfl hn] at hl
  have hid : (n:K) * (((n:K)^k)⁻¹*x^n) = x*z := by
    unfold z
    rw [show (n:K)^k = (n:K)^(k-1)*n by rw [← pow_succ,Nat.sub_add_cancel hk],
      show x^n = x^(n-1)*x by rw [← pow_succ,Nat.sub_add_cancel hn]]
    field_simp
  rw [hid,div_self (mul_ne_zero hx' hz)] at hl
  exact hl

private theorem positive_derivative_red (hc : ∀ i ≤ n, 0 < i → f.coeff i = ((i:K)^k)⁻¹)
    (hr : f.IsRoot x) (hx : 0 < v.val x) :
    v.Red (f.derivative.eval x) 1 := by
  have hn : 1 ≤ n := by have := h.pn; omega
  have hl := h.leading_derivative hr 1 one_ne_zero (j:=1) (b:=0) hn
    (by rw [v.one]; exact h.pos_higher hr hx)
  simpa [hc 1 hn (by decide),h.root_ne hr] using hl

/-- A rational square corrects the normalized derivative at every root.
The sole remaining sign is negative exactly on the unit roots. -/
theorem correct_root (hc : ∀ i ≤ n, 0 < i → f.coeff i = ((i:K)^k)⁻¹)
    (hp : 2 < p) (hk : Odd k) (hn : Odd n)
    (φ : ℚ →+* K) (hr : f.IsRoot x) :
    ∃ u : ℚ, v.Red (((-1:K)^(if v.val x = 0 then 1 else 0 : ℕ) *
      f.derivative.eval x * (φ u)^2) / ((2:K)^k - x)^(n-1)) 1 := by
  let A := (2:K)^k
  have ha : A ≠ 0 := pow_ne_zero _ two_ne_zero
  have hav : v.val A = 0 := by unfold A; rw [v.pow_eq two_ne_zero,h.two_order hp,mul_zero]
  have hx' := h.root_ne hr
  obtain ⟨m,hm⟩ : ∃ m, n-1 = 2*m := by obtain ⟨m,hm⟩ := hn; exact ⟨m,by omega⟩
  obtain ⟨l,hl⟩ : ∃ l, k-1 = 2*l := by obtain ⟨l,hl⟩ := hk; exact ⟨l,by omega⟩
  have hpm : ∀ a : K, (a^m)^2 = a^(n-1) := by
    intro a; rw [← pow_mul,hm,Nat.mul_comm]
  have hpl : ∀ a : K, (a^l)^2 = a^(k-1) := by
    intro a; rw [← pow_mul,hl,Nat.mul_comm]
  rcases lt_trichotomy (v.val x) 0 with hx|hx|hx
  · refine ⟨(n:ℚ)^l,?_⟩
    have hz : v.Red ((A-x)/(-x)) 1 := by
      rw [sub_eq_add_neg]
      exact red_div_of_order (neg_ne_zero.mpr hx') (by rw [v.neg,hav];exact hx)
    have hA : A-x ≠ 0 := div_ne_zero_iff.mp hz.val_one.1 |>.1
    have hd := (h.negative_derivative_red hc hr hx).div_one (hz.pow_one (n-1))
    have he : Even (n-1) := ⟨m,by omega⟩
    rw [div_pow, he.neg_pow, div_div_div_comm] at hd
    rw [if_neg hx.ne,pow_zero,one_mul,map_pow,map_natCast,hpl]
    have hn' : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.pn;omega)
    convert hd using 1
    change _ / (A-x)^(n-1) = _
    field_simp
  · refine ⟨((2:ℚ)*2^k)^m * (p:ℚ)^l / (2^k)^(p-1),?_⟩
    have h₂ : (2:K)*A ≠ 0 := mul_ne_zero two_ne_zero ha
    have hxa := h.residual_root hc hp hr hx
    have hz : v.Red ((A-x)/(2*A)) 1 := by
      intro hne
      have ho := v.mul hne h₂
      rw [sub_mul,div_mul_cancel₀ _ h₂,one_mul,v.mul two_ne_zero ha,h.two_order hp,
        hav,add_zero,add_zero] at ho
      rw [← ho,show A-x-2*A = -(x- -A) by ring,v.neg]
      exact hxa (by
        have h₀ := mul_ne_zero hne h₂
        rw [sub_mul,div_mul_cancel₀ _ h₂,one_mul,show A-x-2*A = -(x- -A) by ring] at h₀
        exact neg_ne_zero.mp h₀)
    have hA : A-x ≠ 0 := div_ne_zero_iff.mp hz.val_one.1 |>.1
    have hd := (h.unit_derivative_red hc hp hr hx).div_one (hz.pow_one (n-1))
    simp only [if_pos hx,pow_one,map_div₀,map_mul,map_pow,map_ofNat,map_natCast]
    rw [div_pow,mul_pow,hpm,hpl,← pow_mul ((2:K)^k) (p-1) 2,Nat.mul_comm (p-1)]
    rw [div_pow,div_div_div_comm] at hd
    convert hd using 1
    change _ / (A-x)^(n-1) = _
    unfold A at hA ⊢
    field_simp
  · refine ⟨((2:ℚ)^k)^m,?_⟩
    have hz : v.Red ((A-x)/A) 1 := by
      rw [sub_eq_add_neg,add_comm]
      exact red_div_of_order ha (by rw [v.neg,hav]; exact hx)
    have hd := (h.positive_derivative_red hc hr hx).div_one (hz.pow_one (n-1))
    rw [if_neg hx.ne',pow_zero,one_mul,map_pow,map_pow,map_ofNat,hpm]
    rw [div_pow,div_div_eq_mul_div] at hd
    exact hd

end TaylorGalois.Polylog.Shape
