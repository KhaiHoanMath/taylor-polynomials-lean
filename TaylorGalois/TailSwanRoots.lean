import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Swan's trinomial discriminant, the product over a binomial

Raising the roots to the power s permutes the root-of-unity parameter
when s and t are coprime. Writing the product over a multiset also
handles a zero constant or zero scaling factor.
-/

noncomputable section
namespace TaylorGalois.Tail.Swan
open Polynomial

variable {s t A : ℕ}

private theorem image_roots (ht : 0 < t) (hc : s.Coprime t) (w u : ℂ) :
    (nthRoots t w).map (fun z => u*z^s) = nthRoots t (u^t*w^s) := by
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq w ht
  have hζ := Complex.isPrimitiveRoot_exp t ht.ne'
  have hβ : (u*α^s)^t = u^t*w^s := by rw [mul_pow,← pow_mul,mul_comm s,pow_mul,hα]
  rw [hζ.nthRoots_eq hα,(hζ.pow_of_coprime s hc).nthRoots_eq hβ,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  simp only [Function.comp_apply,mul_pow,← pow_mul,mul_comm s i]
  ring

/-- The crucial product, with the sign chosen for direct substitution. -/
theorem product (ht : 0 < t) (hc : s.Coprime t) (w u b : ℂ) :
    ((nthRoots t w).map (fun z => b - u*z^s)).prod = b^t - u^t*w^s := by
  have he := (IsAlgClosed.splits (X^t-C (u^t*w^s))).eval_eq_prod_roots_of_monic
    (monic_X_pow_sub_C _ ht.ne') b
  rw [eval_sub,eval_pow,eval_X,eval_C,← nthRoots,← image_roots ht hc,Multiset.map_map] at he
  exact he.symm

/-- The trinomial in the discriminant calculation. -/
def tri (A s : ℕ) (a b : ℂ) : ℂ[X] := X^A + C a * X^s + C b

theorem tri_monic (h : s < A) (a b : ℂ) : (tri A s a b).Monic := by
  unfold tri
  rw [add_assoc]
  apply (monic_X_pow A).add_of_left
  apply degree_lt_degree
  rw [natDegree_X_pow]
  exact (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le ..).trans_lt
    (by rw [natDegree_X_pow]; exact h)) (by rw [natDegree_C];omega))

theorem tri_degree (h : s < A) (a b : ℂ) : (tri A s a b).natDegree = A := by
  unfold tri
  rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le ..).trans_lt
    (by rw [natDegree_X_pow]; exact h)) (by rw [natDegree_C];omega))

theorem res_binomial (ht : 0 < t) (hc : s.Coprime t) (ha : A = s+t) (w a b : ℂ) :
    resultant (X^t-C w) (tri A s a b) t A = b^t - (-(w+a))^t*w^s := by
  have hr := resultant_eq_prod_eval (X^t-C w) (tri A s a b) A
    (tri_degree (by omega : s < A) a b).le (IsAlgClosed.splits _)
  rw [natDegree_X_pow_sub_C,(monic_X_pow_sub_C _ ht.ne').leadingCoeff,one_pow,one_mul,
    ← nthRoots] at hr
  rw [hr,← product ht hc]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have h := (mem_nthRoots ht).mp hz
  simp only [tri,eval_add,eval_mul,eval_C,eval_pow,eval_X,ha,pow_add,h]
  ring

end TaylorGalois.Tail.Swan
