import TaylorGalois.TailNewtonWeight

/-!
# Counting roots on one Newton edge

The endpoints of a weighted minimum count roots strictly above and
weakly above the edge slope. Their difference is the number of roots
on that slope. The argument is finite and works in any splitting field.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial Finset Reciprocal
open scoped Classical

variable {K : Type*} [Field K] {v : DiscreteOrder K} {a b : ℤ}

theorem weightInterval_one : WeightInterval v (a := a) (b := b) (1 : K[X]) 0 0 0 := by
  have hc (i : ℕ) (hi : (1 : K[X]).coeff i ≠ 0) : i=0 := by
    simpa only [coeff_one,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] using hi
  refine ⟨by simp,by simp,?_,?_,?_,?_⟩
  · simp [coefficientWeight,v.one]
  · simp [coefficientWeight,v.one]
  · intro i hi
    rw [hc i hi]
    simp [coefficientWeight,v.one]
  · intro i hio hi
    rw [hc i hi] at hio
    omega

theorem weightInterval_X_sub_C (_ha : 0<a) {x : K} (hx : x ≠ 0) :
    WeightInterval v (a := a) (b := b) (X-C x)
      (if b<a*v.val x then 1 else 0) (if b≤a*v.val x then 1 else 0)
      (min b (a*v.val x)) := by
  have h0 : (X-C x).coeff 0 ≠ 0 := by simpa using hx
  have h1 : (X-C x).coeff 1 ≠ 0 := by simp
  have w0 : coefficientWeight v (a := a) (b := b) (X-C x) 0 = a*v.val x := by
    simp [coefficientWeight,v.neg]
  have w1 : coefficientWeight v (a := a) (b := b) (X-C x) 1 = b := by
    simp [coefficientWeight,v.one]
  have hindices (i : ℕ) (hi : (X-C x).coeff i ≠ 0) : i=0 ∨ i=1 := by
    by_contra! hh
    simp [coeff_sub,coeff_X,coeff_C,hh.1,Ne.symm hh.2] at hi
  rcases lt_trichotomy b (a*v.val x) with h|h|h
  · simp only [if_pos h,if_pos h.le,min_eq_left h.le]
    refine ⟨h1,h1,w1,w1,?_,?_⟩
    · intro i hi
      rcases hindices i hi with rfl|rfl <;> simp only [w0,w1] <;> omega
    · intro i hio hi
      rcases hindices i hi with rfl|rfl <;> simp only [w0,w1] <;> omega
  · subst b
    simp only [lt_self_iff_false,if_false,le_refl,if_true,min_self]
    refine ⟨h0,h1,w0,w1,?_,?_⟩
    · intro i hi
      rcases hindices i hi with rfl|rfl <;> simp only [w0,w1] <;> omega
    · intro i hio hi
      rcases hindices i hi with rfl|rfl <;> omega
  · simp only [if_neg h.not_gt,if_neg h.not_ge,min_eq_right h.le]
    refine ⟨h0,h0,w0,w0,?_,?_⟩
    · intro i hi
      rcases hindices i hi with rfl|rfl <;> simp only [w0,w1] <;> omega
    · intro i hio hi
      rcases hindices i hi with rfl|rfl <;> simp only [w0,w1] <;> omega

theorem weightInterval_prod {ι : Type*} (ha : 0<a) (s : Finset ι)
    (p : ι → K[X]) (l r : ι → ℕ) (w : ι → ℤ)
    (h : ∀ i ∈ s, WeightInterval v (a := a) (b := b) (p i) (l i) (r i) (w i)) :
    WeightInterval v (a := a) (b := b) (∏ i ∈ s,p i)
      (∑ i ∈ s,l i) (∑ i ∈ s,r i) (∑ i ∈ s,w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (weightInterval_one (v := v) (a := a) (b := b))
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul ha
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem newton_edge_root_count {ι : Type*} [Fintype ι] (ha : 0<a)
    (x : ι → K) (hx : ∀ i, x i ≠ 0) {f : K[X]} {l r : ℕ} {w : ℤ}
    (hf : f = Finset.prod (Finset.univ : Finset ι) (fun i : ι => (X : K[X])-C (x i))) (hw : WeightInterval v (a := a) (b := b) f l r w) :
    (univ.filter fun i : ι => a*v.val (x i)=b).card = r-l := by
  let lp : ι → ℕ := fun i => if b<a*v.val (x i) then 1 else 0
  let rp : ι → ℕ := fun i => if b≤a*v.val (x i) then 1 else 0
  have hp := weightInterval_prod ha univ (fun i => X-C (x i)) lp rp
    (fun i => min b (a*v.val (x i))) (fun i _ => weightInterval_X_sub_C ha (hx i))
  rw [←hf] at hp
  obtain ⟨hl,hr,_⟩ := hw.unique hp
  have hpoint (i : ι) : rp i = lp i + if a*v.val (x i)=b then 1 else 0 := by
    dsimp [rp,lp]
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => hpoint i)
  rw [sum_add_distrib,←hl,←hr] at hsum
  have hcount : (∑ i : ι, if a*v.val (x i)=b then 1 else 0) =
      (univ.filter fun i : ι => a*v.val (x i)=b).card := by simp
  rw [hcount] at hsum
  omega

end TaylorGalois.Tail
