import TaylorGalois.PolylogEdge
import TaylorGalois.EdgeClassOrder

/-!
# Weighted Gauss valuations of split polynomials

At the three integral weights −1, 0, 1 a scaled order can be used to
count the unit roots and the sum of the orders of the negative roots.
We use multisets throughout, so that these equalities do not assume
separability.
-/

open Polynomial Finset
namespace TaylorGalois.Polylog
open Reciprocal

variable {K : Type*} [Field K] (v : DiscreteOrder K) {m t r : ℤ}

def Lower (m t : ℤ) (f : K[X]) (r : ℤ) : Prop :=
  ∀ z, f.coeff z ≠ 0 → r ≤ m * v.val (f.coeff z) + t * z

private theorem lower_linear (hm : 0 < m) (g : K[X]) {x : K} (hx : x ≠ 0) :
    Lower v m t (g*(X-C x)) r ↔ Lower v m t g (r - min (m*v.val x) t) := by
  have h₀ : (X-C x).coeff 0 = -x := by simp
  have h₁ : (X-C x).coeff 1 = 1 := by simp
  constructor
  · intro h i hi
    have ha := lower_pairs v (g:=g) (h:=X-C x) (t:=t) (r:=r) (b:=0) hm h hi (by simp [hx])
    have hb := lower_pairs v (g:=g) (h:=X-C x) (t:=t) (r:=r) (b:=1) hm h hi (by simp)
    rw [h₀,v.neg,Nat.cast_zero,mul_zero] at ha
    rw [h₁,v.one,Nat.cast_one,mul_one,mul_zero] at hb
    omega
  · intro h z hz
    rw [coeff_mul] at hz ⊢
    let u : ℕ × ℕ → K := fun a => g.coeff a.1 * (X-C x).coeff a.2
    let S := antidiagonal z
    let a := v.val (∑ i ∈ S,u i)
    change r ≤ m * a + t * z
    by_contra! hr
    have hbad : a+1 ≤ a := by
      apply v.sum_lower (u := u) (s := S) _ hz
      rintro ⟨i,j⟩ hij hne
      have he : i+j = z := mem_antidiagonal.mp hij
      obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hne
      have hu : min (m * v.val x) t ≤ m*v.val ((X-C x).coeff j) + t*j := by
        by_cases hj0 : j = 0
        · rw [hj0,h₀,v.neg,Nat.cast_zero,mul_zero,add_zero]
          exact min_le_left _ _
        by_cases hj1 : j = 1
        · rw [hj1,h₁,v.one,Nat.cast_one,mul_one,mul_zero,zero_add]
          exact min_le_right _ _
        exact (hj (by simp [coeff_X_of_ne_one hj1, coeff_C_of_ne_zero hj0])).elim
      have hk := h i hi
      rw [← he, Nat.cast_add] at hr
      change a < v.val (g.coeff i * (X-C x).coeff j)
      rw [v.mul hi hj]
      apply lt_of_mul_lt_mul_left _ hm.le
      linarith only [hr,hk,hu]
    omega

/-- Contribution of a single root to the weighted order. -/
def contribution (v : DiscreteOrder K) (m t : ℤ) (x : K) : ℤ := min (m * v.val x) t

private theorem lower_prod (hm : 0 < m) (s : Multiset K) (hs : ∀ x ∈ s, x ≠ 0)
    {a : K} (ha : a ≠ 0) :
    Lower v m t (C a * (s.map (X - C ·)).prod) r ↔
      r ≤ m * v.val a + (s.map (contribution v m t)).sum := by
  induction s using Multiset.induction_on generalizing r with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero,mul_one,add_zero]
    constructor
    · intro h
      simpa using h 0 (by simpa using ha)
    · intro h i hi
      by_cases he : i = 0
      · simpa [he] using h
      exact (hi (coeff_C_of_ne_zero he)).elim
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self ..)
    have hs' := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm (X-C x),
      lower_linear v hm _ hx, ih hs', Multiset.map_cons, Multiset.sum_cons]
    unfold contribution
    omega

/-- Reading a weighted sum on all roots directly from a coefficient
lying on the supporting line. -/
theorem gauss_sum {f : K[X]} (hm : 0 < m) (hs : f.Splits)
    (h₀ : f.coeff 0 ≠ 0) (hl : v.val f.leadingCoeff = 0)
    (h : Lower v m t f r) {j : ℕ} (hj : f.coeff j ≠ 0)
    (he : m*v.val (f.coeff j) + t*j = r) :
    (f.roots.map (contribution v m t)).sum = r := by
  have hf : f ≠ 0 := fun e => h₀ (by simp [e])
  have hx (x : K) (hxr : x ∈ f.roots) : x ≠ 0 := by
    rintro rfl
    exact h₀ (by rw [coeff_zero_eq_eval_zero]; exact (mem_roots hf).mp hxr)
  have heq (b : ℤ) : Lower v m t f b ↔ b ≤ (f.roots.map (contribution v m t)).sum := by
    have ha := lower_prod v (r:=b) (t:=t) hm f.roots hx (leadingCoeff_ne_zero.mpr hf)
    rw [← hs.eq_prod_roots, hl, mul_zero,zero_add] at ha
    exact ha
  exact le_antisymm (((heq _).mpr le_rfl j hj).trans_eq he) ((heq _).mp h)

end TaylorGalois.Polylog
