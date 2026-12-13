import TaylorGalois.EdgeClassOrder
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Weighted coefficient minima

For an additive discrete order, multiplication adds the left and right
indices where a fixed weighted coefficient order is minimal. This is
the finite algebraic ingredient of the Newton edge root-count formula.
-/

namespace TaylorGalois.Tail
open Polynomial Finset Reciprocal

variable {K : Type*} [Field K] (v : DiscreteOrder K) {a b : ℤ}

def coefficientWeight (p : K[X]) (i : ℕ) : ℤ := a*v.val (p.coeff i)+b*i

structure WeightInterval (p : K[X]) (l r : ℕ) (w : ℤ) : Prop where
  left_ne : p.coeff l ≠ 0
  right_ne : p.coeff r ≠ 0
  left_eq : coefficientWeight v (a := a) (b := b) p l = w
  right_eq : coefficientWeight v (a := a) (b := b) p r = w
  lower : ∀ i, p.coeff i ≠ 0 → w ≤ coefficientWeight v (a := a) (b := b) p i
  outside : ∀ i, i < l ∨ r < i → p.coeff i ≠ 0 →
    w < coefficientWeight v (a := a) (b := b) p i

variable {v}

theorem weighted_sum_lower {ι : Type*} {s : Finset ι} {u : ι → K}
    (ha : 0 < a) {w c : ℤ}
    (hl : ∀ i ∈ s, u i ≠ 0 → w ≤ a*v.val (u i)+c)
    (hs : ∑ i ∈ s, u i ≠ 0) : w ≤ a*v.val (∑ i ∈ s, u i)+c := by
  by_contra! hh
  have h := v.sum_lower (s := s) (u := u) (m := v.val (∑ i ∈ s, u i)+1) (by
    intro i hi hni
    have hiw := hl i hi hni
    have hv : v.val (∑ i ∈ s, u i) < v.val (u i) := by nlinarith
    omega) hs
  omega

theorem weighted_sum_strict {ι : Type*} {s : Finset ι} {u : ι → K}
    (ha : 0 < a) {w c : ℤ}
    (hl : ∀ i ∈ s, u i ≠ 0 → w < a*v.val (u i)+c)
    (hs : ∑ i ∈ s, u i ≠ 0) : w < a*v.val (∑ i ∈ s, u i)+c := by
  by_contra! hh
  have h := v.sum_lower (s := s) (u := u) (m := v.val (∑ i ∈ s, u i)+1) (by
    intro i hi hni
    have hiw := hl i hi hni
    have hv : v.val (∑ i ∈ s, u i) < v.val (u i) := by nlinarith
    omega) hs
  omega

namespace WeightInterval
variable {p q : K[X]} {l r l' r' : ℕ} {w w' : ℤ}

theorem le (h : WeightInterval v (a := a) (b := b) p l r w) : l ≤ r := by
  by_contra! hh
  have ht := h.outside l (Or.inr hh) h.left_ne
  rw [h.left_eq] at ht
  exact ht.false

theorem mul (ha : 0 < a)
    (hp : WeightInterval v (a := a) (b := b) p l r w)
    (hq : WeightInterval v (a := a) (b := b) q l' r' w') :
    WeightInterval v (a := a) (b := b) (p*q) (l+l') (r+r') (w+w') := by
  have hterm (i j : ℕ) (hi : p.coeff i ≠ 0) (hj : q.coeff j ≠ 0) :
      a*v.val (p.coeff i*q.coeff j)+b*(i+j : ℕ) =
        coefficientWeight v (a := a) (b := b) p i +
          coefficientWeight v (a := a) (b := b) q j := by
    rw [v.mul hi hj]
    unfold coefficientWeight
    push_cast
    ring
  have hedge (i j : ℕ) (hi : p.coeff i ≠ 0) (hj : q.coeff j ≠ 0)
      (hpi : coefficientWeight v (a := a) (b := b) p i=w)
      (hqj : coefficientWeight v (a := a) (b := b) q j=w')
      (hout : ∀ s t : ℕ, s+t=i+j → (s,t)≠(i,j) →
        s < l ∨ r < s ∨ t < l' ∨ r' < t) :
      (p*q).coeff (i+j) ≠ 0 ∧
        coefficientWeight v (a := a) (b := b) (p*q) (i+j)=w+w' := by
    let u : ℕ×ℕ → K := fun ij => p.coeff ij.1*q.coeff ij.2
    have hmem : (i,j) ∈ Finset.antidiagonal (i+j) := Finset.mem_antidiagonal.mpr rfl
    have hn : u (i,j) ≠ 0 := mul_ne_zero hi hj
    have hmin : ∀ ij ∈ Finset.antidiagonal (i+j), ij≠(i,j) → u ij ≠ 0 →
        v.val (u (i,j)) < v.val (u ij) := by
      rintro ⟨s,t⟩ hst hne hu
      have hc := Finset.mem_antidiagonal.mp hst
      have hs := (mul_ne_zero_iff.mp hu).1
      have ht := (mul_ne_zero_iff.mp hu).2
      have hlo1 := hp.lower s hs
      have hlo2 := hq.lower t ht
      have he1 := hterm i j hi hj
      have he2 := hterm s t hs ht
      have hh : w+w' < coefficientWeight v (a := a) (b := b) p s+
          coefficientWeight v (a := a) (b := b) q t := by
        rcases hout s t hc hne with h|h|h|h
        · exact add_lt_add_of_lt_of_le (hp.outside s (Or.inl h) hs) hlo2
        · exact add_lt_add_of_lt_of_le (hp.outside s (Or.inr h) hs) hlo2
        · exact add_lt_add_of_le_of_lt hlo1 (hq.outside t (Or.inl h) ht)
        · exact add_lt_add_of_le_of_lt hlo1 (hq.outside t (Or.inr h) ht)
      rw [hpi,hqj] at he1
      rw [hc] at he2
      dsimp only [u]
      nlinarith
    have hh := v.sum_exact hmem hn hmin
    rw [coeff_mul]
    refine ⟨hh.1,?_⟩
    unfold coefficientWeight
    rw [coeff_mul]
    change a*v.val (∑ ij ∈ Finset.antidiagonal (i+j), u ij)+b*(i+j : ℕ)=w+w'
    rw [hh.2]
    exact (hterm i j hi hj).trans (by rw [hpi,hqj])
  have hl := hedge l l' hp.left_ne hq.left_ne hp.left_eq hq.left_eq (by
    intro s t hst hne
    by_cases hs : s < l
    · exact Or.inl hs
    · have ht : t < l' := by
        by_contra! ht
        have hs' : s=l := by omega
        have ht' : t=l' := by omega
        exact hne (by simp [hs',ht'])
      exact Or.inr (Or.inr (Or.inl ht)))
  have hr := hedge r r' hp.right_ne hq.right_ne hp.right_eq hq.right_eq (by
    intro s t hst hne
    by_cases hs : r < s
    · exact Or.inr (Or.inl hs)
    · have ht : r' < t := by
        by_contra! ht
        have hs' : s=r := by omega
        have ht' : t=r' := by omega
        exact hne (by simp [hs',ht'])
      exact Or.inr (Or.inr (Or.inr ht)))
  refine ⟨hl.1,hr.1,hl.2,hr.2,?_,?_⟩
  · intro i hi
    unfold coefficientWeight
    rw [coeff_mul] at hi ⊢
    apply weighted_sum_lower ha (w := w+w') ?_ hi
    rintro ⟨s,t⟩ hst hu
    have hc := Finset.mem_antidiagonal.mp hst
    have hs := (mul_ne_zero_iff.mp hu).1
    have ht := (mul_ne_zero_iff.mp hu).2
    rw [←hc,hterm s t hs ht]
    exact add_le_add (hp.lower s hs) (hq.lower t ht)
  · intro i hio hi
    unfold coefficientWeight
    rw [coeff_mul] at hi ⊢
    apply weighted_sum_strict ha (w := w+w') ?_ hi
    rintro ⟨s,t⟩ hst hu
    have hc := Finset.mem_antidiagonal.mp hst
    have hs := (mul_ne_zero_iff.mp hu).1
    have ht := (mul_ne_zero_iff.mp hu).2
    rw [←hc,hterm s t hs ht]
    rcases hio with hlo|hhi
    · have hh : s < l ∨ t < l' := by omega
      rcases hh with hh|hh
      · exact add_lt_add_of_lt_of_le (hp.outside s (Or.inl hh) hs) (hq.lower t ht)
      · exact add_lt_add_of_le_of_lt (hp.lower s hs) (hq.outside t (Or.inl hh) ht)
    · have hh : r < s ∨ r' < t := by omega
      rcases hh with hh|hh
      · exact add_lt_add_of_lt_of_le (hp.outside s (Or.inr hh) hs) (hq.lower t ht)
      · exact add_lt_add_of_le_of_lt (hp.lower s hs) (hq.outside t (Or.inr hh) ht)

theorem unique (hp : WeightInterval v (a := a) (b := b) p l r w)
    (hq : WeightInterval v (a := a) (b := b) p l' r' w') : l=l' ∧ r=r' ∧ w=w' := by
  have hw1 := hp.lower l' hq.left_ne
  have hw2 := hq.lower l hp.left_ne
  rw [hq.left_eq] at hw1
  rw [hp.left_eq] at hw2
  have hw : w=w' := le_antisymm hw1 hw2
  have hll : l ≤ l' := by
    by_contra! hh
    have ht := hp.outside l' (Or.inl hh) hq.left_ne
    rw [hq.left_eq,hw] at ht
    exact ht.false
  have hll' : l' ≤ l := by
    by_contra! hh
    have ht := hq.outside l (Or.inl hh) hp.left_ne
    rw [hp.left_eq,hw] at ht
    exact ht.false
  have hrr : r ≤ r' := by
    by_contra! hh
    have ht := hq.outside r (Or.inr hh) hp.right_ne
    rw [hp.right_eq,hw] at ht
    exact ht.false
  have hrr' : r' ≤ r := by
    by_contra! hh
    have ht := hp.outside r' (Or.inr hh) hq.right_ne
    rw [hq.right_eq,hw] at ht
    exact ht.false
  exact ⟨le_antisymm hll hll',le_antisymm hrr hrr',hw⟩

end WeightInterval
end TaylorGalois.Tail
