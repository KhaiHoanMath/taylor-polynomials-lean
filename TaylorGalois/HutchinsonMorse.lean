import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous Morse perturbations

For a polynomial `h`, parametrize the critical points of `h(X)+cX` by
`F(X) = -h'(X)` and their values by `G(X) = h(X)+X F(X)`. Then `G' = X F'`.
A polynomial relation of minimal degree in its second variable recovers
the parameter from a generic point of this curve. This gives a purely
algebraic proof over any field of characteristic zero.
-/

noncomputable section

namespace TaylorGalois.Hutchinson.Morse

open Polynomial

variable {K : Type*} [Field K]

/-- Substitute `F,G` for the two variables of a bivariate polynomial. -/
def substPair (F G : K[X]) : Polynomial (K[X]) →+* K[X] :=
  eval₂RingHom (aeval F : K[X] →ₐ[K] K[X]).toRingHom G

@[simp] lemma substPair_C (F G q : K[X]) :
    substPair F G (C q) = q.comp F := by
  rw [substPair, coe_eval₂RingHom, eval₂_C]
  rfl

@[simp] lemma substPair_X (F G : K[X]) : substPair F G X = G := by
  rw [substPair, coe_eval₂RingHom, eval₂_X]

/-- Both coordinates lie in a one-variable polynomial ring, so they
satisfy a nonzero polynomial relation. -/
private lemma relation {F : K[X]} (hF : F.natDegree ≠ 0) (G : K[X]) :
    ∃ p : Polynomial (K[X]), p ≠ 0 ∧ substPair F G p = 0 := by
  let φ : K[X] →ₐ[K] K[X] := aeval F
  let S := φ.range
  let f : S := ⟨F, X, aeval_X F⟩
  have hX : IsAlgebraic S (X : K[X]) := by
    refine ⟨F.map (algebraMap K S) - C f, ?_, ?_⟩
    · intro h
      apply hF
      calc
        F.natDegree = (F.map (algebraMap K S)).natDegree :=
          (natDegree_map_eq_of_injective (algebraMap K S).injective F).symm
        _ = (C f).natDegree := congrArg natDegree (sub_eq_zero.mp h)
        _ = 0 := natDegree_C f
    · rw [map_sub, aeval_C, ← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq K S K[X]).symm,
        aeval_X_left_apply]
      exact sub_self F
  have hG : IsAlgebraic S G := by
    induction G using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n b =>
      rw [← C_mul_X_pow_eq_monomial]
      have hc : IsAlgebraic S (C b) :=
        isAlgebraic_algebraMap (A := K[X]) (algebraMap K S b)
      exact hc.mul (hX.pow n)
  obtain ⟨p, hp, he⟩ := hG
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective φ.rangeRestrict.toRingHom
    φ.rangeRestrict_surjective p
  refine ⟨q, fun h => hp (by simp [h]), ?_⟩
  rw [aeval_def, eval₂_map] at he
  exact he

/-- Minimality forces the partial derivative in the second variable
to be nonzero on the curve. -/
private lemma simple_relation [CharZero K] {F : K[X]} (hF : F.natDegree ≠ 0) (G : K[X]) :
    ∃ p : Polynomial (K[X]), substPair F G p = 0 ∧ substPair F G p.derivative ≠ 0 := by
  classical
  have ex : ∃ n : ℕ, ∃ p : Polynomial (K[X]),
      p.natDegree = n ∧ p ≠ 0 ∧ substPair F G p = 0 := by
    obtain ⟨p, hp, he⟩ := relation hF G
    exact ⟨_, p, rfl, hp, he⟩
  obtain ⟨p, hd, hp, he⟩ := Nat.find_spec ex
  have hpos : p.natDegree ≠ 0 := by
    intro h
    have h' := eq_C_of_natDegree_eq_zero h
    rw [h', substPair_C, comp_eq_zero_iff] at he
    rcases he with hq | ⟨_, hq⟩
    · exact hp (h'.trans (by rw [hq, C_0]))
    · exact hF ((congrArg natDegree hq).trans (natDegree_C _))
  refine ⟨p, he, fun h => ?_⟩
  exact (natDegree_derivative_lt hpos).not_ge (hd.trans_le (Nat.find_min' ex
    ⟨p.derivative, rfl, derivative_ne_zero.mpr hpos, h⟩))

private lemma same_value {F G H I : K[X]} {x y : K}
    (hF : F.eval x = H.eval y) (hG : G.eval x = I.eval y) (p : Polynomial (K[X])) :
    (substPair F G p).eval x = (substPair H I p).eval y := by
  induction p using Polynomial.induction_on with
  | C q => simp only [substPair_C, eval_comp, hF]
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n q ih =>
    rw [pow_succ, ← mul_assoc (C q) (X^n) X]
    generalize C q * X^n = t at ih ⊢
    simp only [map_mul, eval_mul, substPair_X, ih, hG]

/-- Chain rule at two parameter values with equal images. -/
private lemma tangent {F G H I : K[X]} {x y : K}
    (hF : F.eval x = H.eval y) (hG : G.eval x = I.eval y)
    (h₁ : G.derivative = X * F.derivative) (h₂ : I.derivative = X * H.derivative)
    (p : Polynomial (K[X])) :
    (substPair F G p).derivative.eval x * H.derivative.eval y -
      (substPair H I p).derivative.eval y * F.derivative.eval x =
      (x-y) * F.derivative.eval x * H.derivative.eval y * (substPair F G p.derivative).eval x := by
  induction p using Polynomial.induction_on with
  | C q =>
    simp only [substPair_C, derivative_comp, derivative_C, eval_mul, eval_comp, hF,
      map_zero, eval_zero]
    ring
  | add p q hp hq =>
    simp only [map_add, eval_add]
    linear_combination hp + hq
  | monomial n q ih =>
    rw [pow_succ, ← mul_assoc (C q) (X^n) X]
    generalize C q * X^n = t at ih ⊢
    simp only [map_mul, substPair_X, derivative_mul, derivative_X, mul_one, map_add,
      eval_add, eval_mul, h₁, h₂, eval_X]
    rw [← hG, ← same_value hF hG t]
    linear_combination (G.eval x) * ih

/-- The parameter making `x` a critical point. -/
def param (h : K[X]) := -h.derivative

/-- Critical value at the associated parameter. -/
def value (h : K[X]) := h + X * param h

lemma value_derivative (h : K[X]) : (value h).derivative = X * (param h).derivative := by
  simp only [value, derivative_add, derivative_mul, derivative_X, one_mul, param]
  ring

lemma param_degree [CharZero K] {h : K[X]} (hh : 2 ≤ h.natDegree) : (param h).natDegree ≠ 0 := by
  rw [param, natDegree_neg, natDegree_derivative]
  omega

private def images (F P : K[X]) : Set K :=
  (fun x => F.eval x) '' {x | P.IsRoot x}

private lemma images_finite (F : K[X]) {P : K[X]} (hP : P ≠ 0) :
    (images F P).Finite := (finite_setOfPred_isRoot hP).image _

/-- Parameters where two distinct critical points or two different
members of the family share a critical value. -/
def collisions (h g : K[X]) : Set K :=
  {c | ∃ x y, (param h).eval x = c ∧ (param g).eval y = c ∧
    (value h).eval x = (value g).eval y ∧ (h ≠ g ∨ x ≠ y)}

variable [CharZero K]

/-- Two critical-value curves either have a nontrivial separating
relation or, off finitely many critical points, their common tangent
determines the same abscissa on both curves. -/
theorem collisions_finite {h g : K[X]} (hh : 2 ≤ h.natDegree) (hg : 2 ≤ g.natDegree) :
    (collisions h g).Finite := by
  classical
  obtain ⟨p, hp, hdp⟩ := simple_relation (param_degree hh) (value h)
  by_cases hq : substPair (param g) (value g) p = 0
  · let s : Set K := if h = g then ∅ else images (param h) (h - g)
    have hs : s.Finite := by
      dsimp only [s]
      split
      · exact Set.finite_empty
      · exact images_finite _ (sub_ne_zero.mpr ‹h ≠ g›)
    have h₁ := images_finite (param h) (derivative_ne_zero.mpr (param_degree hh))
    have h₂ := images_finite (param g) (derivative_ne_zero.mpr (param_degree hg))
    have h₃ := images_finite (param h) hdp
    refine (((h₁.union h₂).union h₃).union hs).subset ?_
    rintro c ⟨x, y, hx, hy, hv, hd⟩
    have hF := hx.trans hy.symm
    by_cases dx : (param h).derivative.eval x = 0
    · exact Or.inl (Or.inl (Or.inl ⟨x, dx, hx⟩))
    by_cases dy : (param g).derivative.eval y = 0
    · exact Or.inl (Or.inl (Or.inr ⟨y, dy, hy⟩))
    by_cases dp : (substPair (param h) (value h) p.derivative).eval x = 0
    · exact Or.inl (Or.inr ⟨x, dp, hx⟩)
    have ht := tangent hF hv (value_derivative h) (value_derivative g) p
    simp only [hp, hq, derivative_zero, eval_zero, zero_mul, sub_self] at ht
    have hxy : x = y := by
      by_contra hne
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) dx) dy) dp ht.symm
    subst y
    have hne : h ≠ g := hd.resolve_right (not_not.mpr rfl)
    right
    rw [show s = images (param h) (h - g) by simp [s, hne]]
    refine ⟨x, ?_, hx⟩
    change (h - g).eval x = 0
    rw [eval_sub]
    simp only [value, eval_add, eval_mul, eval_X, hF] at hv
    exact sub_eq_zero.mpr (add_right_cancel hv)
  · refine (images_finite (param g) hq).subset ?_
    rintro c ⟨x, y, hx, hy, hv, _⟩
    refine ⟨y, ?_, hy⟩
    change (substPair (param g) (value g) p).eval y = 0
    rw [← same_value (hx.trans hy.symm) hv p, hp, eval_zero]

omit [CharZero K] in
private lemma critical {h : K[X]} {c x : K} (hx : (h + C c * X).derivative.eval x = 0) :
    (param h).eval x = c ∧ (value h).eval x = (h + C c * X).eval x := by
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
    mul_one, eval_add, eval_C] at hx
  have he : (param h).eval x = c := by
    rw [param, eval_neg]
    exact (eq_neg_of_add_eq_zero_left ((add_comm c _).trans hx)).symm
  refine ⟨he, ?_⟩
  simp only [value, eval_add, eval_mul, eval_X, eval_C, he, mul_comm]

/-- Simultaneous Morse lemma over a characteristic-zero field. Over an
algebraically closed field all critical points are accounted for. -/
theorem simultaneous_morse {ι : Type*} [Finite ι] (h : ι → K[X])
    (hh : ∀ i, 2 ≤ (h i).natDegree) (hinj : Function.Injective h) :
    ∃ bad : Set K, bad.Finite ∧ ∀ c, c ∉ bad →
      (∀ i x, (h i + C c * X).derivative.eval x = 0 →
        (h i + C c * X).derivative.derivative.eval x ≠ 0) ∧
      ∀ i j x y, (h i + C c * X).derivative.eval x = 0 →
        (h j + C c * X).derivative.eval y = 0 →
        (h i + C c * X).eval x = (h j + C c * X).eval y → i = j ∧ x = y := by
  let D := ⋃ i, images (param (h i)) (param (h i)).derivative
  let E := ⋃ i, ⋃ j, collisions (h i) (h j)
  have hd : D.Finite := Set.finite_iUnion fun i =>
    images_finite _ (derivative_ne_zero.mpr (param_degree (hh i)))
  have he : E.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    collisions_finite (hh i) (hh j)
  refine ⟨D ∪ E, hd.union he, ?_⟩
  intro c hc
  constructor
  · intro i x hx hx'
    apply hc
    left
    refine Set.mem_iUnion.mpr ⟨i, x, ?_, (critical hx).1⟩
    change (param (h i)).derivative.eval x = 0
    simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, add_zero] at hx'
    simp [param, hx']
  · intro i j x y hx hy hv
    by_contra hn
    apply hc
    right
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, x, y, (critical hx).1,
      (critical hy).1, (critical hx).2.trans (hv.trans (critical hy).2.symm), ?_⟩⟩
    by_cases hij : h i = h j
    · exact Or.inr (fun hxy => hn ⟨hinj hij, hxy⟩)
    · exact Or.inl hij

/-- The set of critical values in the base field. -/
def criticalValues (g : K[X]) : Set K := {z | ∃ x, g.derivative.IsRoot x ∧ g.eval x = z}

/-- A Morse polynomial of degree `d` has `d-1` distinct critical points
and assumes distinct values on them. -/
structure IsMorse (g : K[X]) : Prop where
  degree_ge : 2 ≤ g.natDegree
  count : g.derivative.roots.card = g.natDegree - 1
  distinct : g.derivative.roots.Nodup
  inj : ∀ x y, g.derivative.IsRoot x → g.derivative.IsRoot y → g.eval x = g.eval y → x = y

/-- Section 2, simultaneous Morse lemma, including the exact count of
critical points and disjointness of the critical-value sets. -/
theorem morse_lemma [IsAlgClosed K] {ι : Type*} [Finite ι] (h : ι → K[X])
    (hh : ∀ i, 2 ≤ (h i).natDegree) (hinj : Function.Injective h) :
    ∃ bad : Set K, bad.Finite ∧ ∀ c, c ∉ bad →
      (∀ i, IsMorse (h i + C c * X)) ∧
      Pairwise fun i j =>
        Disjoint (criticalValues (h i + C c * X)) (criticalValues (h j + C c * X)) := by
  classical
  obtain ⟨bad, hbad, hgood⟩ := simultaneous_morse h hh hinj
  refine ⟨bad, hbad, ?_⟩
  intro c hc
  obtain ⟨hs, hi⟩ := hgood c hc
  constructor
  · intro i
    have hdeg : 2 ≤ (h i + C c * X).natDegree := by
      have h₁ := (natDegree_C_mul_le c X).trans natDegree_X_le
      rw [natDegree_add_eq_left_of_natDegree_lt (h₁.trans_lt (show 1 < (h i).natDegree from hh i))]
      exact hh i
    refine ⟨hdeg, ?_, ?_, ?_⟩
    · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_derivative]
    · refine Multiset.nodup_iff_count_le_one.mpr ?_
      intro x
      rw [count_roots]
      by_contra! hm
      have hd := derivative_ne_zero.mpr (show (h i + C c * X).natDegree ≠ 0 by omega)
      obtain ⟨hx, hx'⟩ := (one_lt_rootMultiplicity_iff_isRoot hd).mp hm
      exact hs i x hx hx'
    · exact fun x y hx hy he => (hi i i x y hx hy he).2
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, hzx⟩ ⟨y, hy, hzy⟩
    exact hij (hi i j x y hx hy (hzx.trans hzy.symm)).1

end TaylorGalois.Hutchinson.Morse
