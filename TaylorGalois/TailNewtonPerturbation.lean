import TaylorGalois.TailNewtonWeight
import TaylorGalois.TailThreeFourOrder

/-! # Stability of a Newton edge under higher-order perturbations -/

namespace TaylorGalois.Tail
open Polynomial Reciprocal

variable {K : Type*} [Field K] {v : DiscreteOrder K} {a b : ℤ}

theorem weighted_add_lower (ha : 0<a) {x y : K} {w c : ℤ}
    (hx : x≠0 → w≤a*v.val x+c) (hy : y≠0 → w≤a*v.val y+c)
    (hn : x+y≠0) : w≤a*v.val (x+y)+c := by
  by_cases h0 : x=0
  · subst x
    simpa only [zero_add] using hy (by simpa using hn)
  by_cases h0' : y=0
  · subst y
    simpa only [add_zero] using hx h0
  have hh := mul_le_mul_of_nonneg_left (v.add hn) ha.le
  rcases le_total (v.val x) (v.val y) with h|h
  · rw [min_eq_left h] at hh
    linarith [hx h0]
  · rw [min_eq_right h] at hh
    linarith [hy h0']

theorem weighted_add_strict (ha : 0<a) {x y : K} {w c : ℤ}
    (hx : x≠0 → w<a*v.val x+c) (hy : y≠0 → w<a*v.val y+c)
    (hn : x+y≠0) : w<a*v.val (x+y)+c := by
  have hh := weighted_add_lower (v := v) ha (w := w+1) (c := c)
    (fun h=>by have:=hx h;omega) (fun h=>by have:=hy h;omega) hn
  omega

theorem WeightInterval.add_of_higher {p q : K[X]} {l r : ℕ} {w : ℤ}
    (ha : 0<a) (hp : WeightInterval v (a := a) (b := b) p l r w)
    (hq : ∀i,q.coeff i≠0 → w<coefficientWeight v (a := a) (b := b) q i) :
    WeightInterval v (a := a) (b := b) (p+q) l r w := by
  have hedge (i : ℕ) (hi : p.coeff i≠0)
      (he : coefficientWeight v (a := a) (b := b) p i=w) :
      (p+q).coeff i≠0 ∧ coefficientWeight v (a := a) (b := b) (p+q) i=w := by
    by_cases hz : q.coeff i=0
    · simpa only [coeff_add,hz,add_zero,coefficientWeight] using And.intro hi he
    have hh := hq i hz
    unfold coefficientWeight at he hh ⊢
    have hv : v.val (p.coeff i)<v.val (q.coeff i) := by nlinarith
    obtain ⟨hn,hval⟩ := ThreeFour.add_order_of_lt v hi hv
    rw [coeff_add]
    exact ⟨hn,by rwa [hval]⟩
  obtain ⟨hl,hlv⟩ := hedge l hp.left_ne hp.left_eq
  obtain ⟨hr,hrv⟩ := hedge r hp.right_ne hp.right_eq
  refine ⟨hl,hr,hlv,hrv,?_,?_⟩
  · intro i hi
    unfold coefficientWeight
    rw [coeff_add] at hi ⊢
    exact weighted_add_lower ha (hp.lower i) (fun h=>(hq i h).le) hi
  · intro i hio hi
    unfold coefficientWeight
    rw [coeff_add] at hi ⊢
    exact weighted_add_strict ha (hp.outside i hio) (hq i) hi

end TaylorGalois.Tail
