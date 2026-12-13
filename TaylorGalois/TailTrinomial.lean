import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Double roots in the trinomial reduction of §6

The Euler derivatives avoid dividing by either exponent. The identities
at a multiple root first force A, s and A-s to be nonzero in the field.
The second derivative then rules out all higher multiplicities.
-/

noncomputable section
namespace TaylorGalois.Tail
open Polynomial

/-- A polynomial with at most one double root and no higher multiplicity. -/
structure AtMostOneDouble {K : Type*} [Field K] (f : K[X]) : Prop where
  bound : ∀ x, f.rootMultiplicity x ≤ 2
  unique : ∀ x y, 1 < f.rootMultiplicity x → 1 < f.rootMultiplicity y → x = y

variable {K : Type*} [Field K]

theorem AtMostOneDouble.of_dvd {f g : K[X]} (h : AtMostOneDouble f) (hf : f ≠ 0)
    (hd : g ∣ f) : AtMostOneDouble g := by
  have he := rootMultiplicity_le_rootMultiplicity_of_dvd hf hd
  exact ⟨fun x => (he x).trans (h.bound x),fun x y hx hy =>
    h.unique x y (hx.trans_le (he _)) (hy.trans_le (he _))⟩

def threeTerm (A s : ℕ) (a b : K) := X^A + C a * X^s + C b

namespace ThreeTerm
variable {A s : ℕ} {a b x : K}

private theorem first (x : K) (m : ℕ) :
    x * eval x (derivative (X^m)) = (m:K) * x^m := by
  cases m with
  | zero => simp
  | succ m => rw [derivative_X_pow_succ]; simp [pow_succ]; ring

private theorem second (x : K) (m : ℕ) :
    x^2 * eval x (derivative (derivative (X^m))) = (m:K) * (m-1) * x^m := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m => rw [derivative_X_pow_succ,derivative_C_mul,derivative_X_pow_succ]; simp [pow_succ]; ring

theorem euler (A s : ℕ) (a b x : K) :
    x * eval x (derivative (threeTerm A s a b)) =
      (A:K)*x^A + s*(a*x^s) := by
  simp only [threeTerm,map_add,derivative_C,derivative_C_mul,eval_add,eval_mul,eval_C,
    add_zero]
  linear_combination first x A + a * first x s

theorem euler_two (A s : ℕ) (a b x : K) :
    x^2 * eval x (derivative (derivative (threeTerm A s a b))) =
      (A:K)*(A-1)*x^A + s*(s-1)*(a*x^s) := by
  simp only [threeTerm,map_add,derivative_C,derivative_C_mul,eval_add,eval_mul,eval_C,
    add_zero]
  linear_combination second x A + a * second x s

theorem at_zero (hs : 0 < s) (hA : s < A) (a b : K) : (threeTerm A s a b).eval 0 = b := by
  simp [threeTerm,zero_pow hs.ne',zero_pow (hs.trans hA).ne']

theorem nonzero (hs : 0 < s) (hA : s < A) (a : K) (hb : b ≠ 0) :
    threeTerm A s a b ≠ 0 := by
  intro h
  exact hb ((at_zero hs hA a b).symm.trans (by rw [h,eval_zero]))


/-- The equations obtained before dividing by A-s. -/
theorem identities (hs : 0 < s) (hA : s < A) (hb : b ≠ 0)
    (hx : 1 < (threeTerm A s a b).rootMultiplicity x) :
    x ≠ 0 ∧ ((A:K)-s)*x^A = b*s ∧ ((A:K)-s)*(a*x^s) = -(A:K)*b ∧
      x^2 * eval x (derivative (derivative (threeTerm A s a b))) = (A:K)*b*s := by
  obtain ⟨h₀,h₁⟩ := (one_lt_rootMultiplicity_iff_isRoot (nonzero hs hA a hb)).mp hx
  rw [IsRoot.def] at h₀ h₁
  have hn : x ≠ 0 := by
    rintro rfl
    rw [at_zero hs hA] at h₀
    exact hb h₀
  have he := euler A s a b x
  rw [h₁,mul_zero] at he
  simp only [threeTerm,eval_add,eval_pow,eval_X,eval_mul,eval_C] at h₀
  refine ⟨hn,?_,?_,?_⟩
  · linear_combination -he - (s:K) * h₀
  · linear_combination (A:K) * h₀ + he
  · rw [euler_two]
    linear_combination -((A:K) + s - 1) * he - (A:K)*s*h₀

theorem exponents (hs : 0 < s) (hA : s < A) (hc : A.Coprime s) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : 1 < (threeTerm A s a b).rootMultiplicity x) :
    (A:K) ≠ 0 ∧ (s:K) ≠ 0 ∧ (A:K) - s ≠ 0 := by
  obtain ⟨hn,h₁,h₂,_⟩ := identities hs hA hb hx
  have h := ne_zero_or_ne_zero_of_nat_coprime (A := K) hc
  have ht : (A:K) - s ≠ 0 := by
    intro he
    rw [he,zero_mul] at h₁
    have hz := (mul_eq_zero.mp h₁.symm).resolve_left hb
    exact h.elim (fun hA' => hA' ((sub_eq_zero.mp he).trans hz)) (fun hs' => hs' hz)
  refine ⟨?_,?_,ht⟩
  · intro hA'
    rw [hA',neg_zero,zero_mul,zero_sub] at h₂
    rw [hA',zero_sub] at ht
    exact mul_ne_zero ht (mul_ne_zero ha (pow_ne_zero s hn)) h₂
  · intro hs'
    have hz : b*(s:K) = 0 := by rw [hs',mul_zero]
    exact mul_ne_zero ht (pow_ne_zero A hn) (h₁.trans hz)


/-- Coprime exponents determine the common root from its two powers. -/
theorem unique {y : K} (hs : 0 < s) (hA : s < A) (hc : A.Coprime s) (ha : a ≠ 0)
    (hb : b ≠ 0) (hx : 1 < (threeTerm A s a b).rootMultiplicity x)
    (hy : 1 < (threeTerm A s a b).rootMultiplicity y) : x = y := by
  have ht := (exponents hs hA hc ha hb hx).2.2
  obtain ⟨_,hx₁,hx₂,_⟩ := identities hs hA hb hx
  obtain ⟨hn,hy₁,hy₂,_⟩ := identities hs hA hb hy
  have h₁ : x^A = y^A := mul_left_cancel₀ ht (hx₁.trans hy₁.symm)
  have h₂ : x^s = y^s := mul_left_cancel₀ ha (mul_left_cancel₀ ht (hx₂.trans hy₂.symm))
  have hd : orderOf (x/y) ∣ A.gcd s := by
    apply Nat.dvd_gcd
    · rw [orderOf_dvd_iff_pow_eq_one,div_pow,h₁,div_self (pow_ne_zero _ hn)]
    · rw [orderOf_dvd_iff_pow_eq_one,div_pow,h₂,div_self (pow_ne_zero _ hn)]
  rw [hc.gcd_eq_one] at hd
  exact (div_eq_one_iff_eq hn).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))

theorem reduction (hs : 0 < s) (hA : s < A) (hc : A.Coprime s) (ha : a ≠ 0)
    (hb : b ≠ 0) : AtMostOneDouble (threeTerm A s a b) := by
  refine ⟨fun x => ?_,fun _ _ => unique hs hA hc ha hb⟩
  by_contra! hx
  have hx' := lt_trans (by decide : 1 < 2) hx
  obtain ⟨h₁,h₂,_⟩ := exponents hs hA hc ha hb hx'
  have h₃ := (identities hs hA hb hx').2.2.2
  have h₄ : eval x (derivative (derivative (threeTerm A s a b))) = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity hx
  rw [h₄,mul_zero] at h₃
  exact mul_ne_zero (mul_ne_zero h₁ hb) h₂ h₃.symm

/-- This includes the quotient by X−1, also when that root is repeated. -/
theorem quotient {Q : K[X]} (hs : 0 < s) (hA : s < A) (hc : A.Coprime s)
    (ha : a ≠ 0) (hb : b ≠ 0) (hQ : Q ∣ threeTerm A s a b) : AtMostOneDouble Q :=
  (reduction hs hA hc ha hb).of_dvd (nonzero hs hA a hb) hQ

end ThreeTerm
end TaylorGalois.Tail
