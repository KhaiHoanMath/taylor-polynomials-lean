import TaylorGalois.PrescribeCritical

/-!
# The discriminant product and critical values

All products are over ordered pairs of distinct positions. This
choice avoids choosing a sign for a Vandermonde determinant.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {u : ι → ℂ} {g : ℂ[X]}

def differences (I : Finset ι) (u : ι → ℂ) :=
  ∏ i ∈ I, ∏ j ∈ I.erase i, (u i - u j)

def linearProduct (I : Finset ι) (u : ι → ℂ) : ℂ[X] :=
  ∏ i ∈ I, (X-C (u i))

theorem differences_scale (I : Finset ι) (s : ℂ) (u : ι → ℂ) :
    differences I (fun i => s * u i) =
      s^((I.card-1)*I.card) * differences I u := by
  unfold differences
  rw [pow_mul,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  simp only [← mul_sub,prod_mul_distrib,prod_const,card_erase_of_mem hi]

theorem linearProduct_derivative {i : ι} (hi : i ∈ I) :
    (linearProduct I u).derivative.eval (u i) =
      ∏ j ∈ I.erase i, (u i - u j) := by
  unfold linearProduct
  rw [← mul_prod_erase _ _ hi]
  simp [derivative_mul,eval_prod]

theorem differences_derivative (I : Finset ι) (u : ι → ℂ) :
    differences I u = ∏ i ∈ I, (linearProduct I u).derivative.eval (u i) :=
  prod_congr rfl fun _ hi => (linearProduct_derivative hi).symm

theorem derivative_ne_zero_on_roots (hin : Set.InjOn u I) {i : ι} (hi : i ∈ I) :
    (linearProduct I u).derivative.eval (u i) ≠ 0 := by
  rw [linearProduct_derivative hi]
  refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
  exact fun e => (mem_erase.mp hj).1 (hin (mem_erase.mp hj).2 hi e.symm)

theorem differences_erase {i : ι} (hi : i ∈ I) :
    differences I u = (-1:ℂ)^(I.card-1) *
      ((linearProduct I u).derivative.eval (u i))^2 * differences (I.erase i) u := by
  let q := linearProduct (I.erase i) u
  have he : linearProduct I u = (X-C (u i)) * q :=
    (mul_prod_erase I (fun j => X - C (u j)) hi).symm
  have hd (j : ι) (hj : j ∈ I.erase i) :
      (linearProduct I u).derivative.eval (u j) = (u j - u i) * q.derivative.eval (u j) := by
    have hz : q.eval (u j) = 0 := by
      unfold q linearProduct
      rw [eval_prod]
      exact prod_eq_zero hj (by simp)
    rw [he,derivative_mul,eval_add,eval_mul,hz,mul_zero,zero_add,eval_mul,eval_sub,eval_X,eval_C]
  rw [differences_derivative,differences_derivative,← mul_prod_erase _ _ hi]
  have hh : (∏ j ∈ I.erase i, (linearProduct I u).derivative.eval (u j)) =
      (∏ j ∈ I.erase i, (u j - u i) * q.derivative.eval (u j)) := prod_congr rfl hd
  have hv : (∏ j ∈ I.erase i, (u j - u i)) =
      (-1:ℂ)^(I.card-1) * (linearProduct I u).derivative.eval (u i) := by
    rw [linearProduct_derivative hi,← card_erase_of_mem hi,← prod_const,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [hh,prod_mul_distrib,hv]
  unfold q
  ring

theorem differences_critical {c : ℂ} {Y : Finset ℂ}
    (hg : g.derivative = C c * linearProduct Y id)
    {v : ℂ} (he : linearProduct I u = g - C v) :
    differences I u = (c*(-1:ℂ)^Y.card)^I.card * ∏ y ∈ Y, (g.eval y - v) := by
  have he' (y : ℂ) : (∏ i ∈ I, (y - u i)) = g.eval y - v := by
    have h := congrArg (eval y) he
    simpa [linearProduct,eval_prod] using h
  have hh (i : ι) :
      (linearProduct I u).derivative.eval (u i) =
      c * (-1:ℂ)^Y.card * ∏ y ∈ Y, (y - u i) := by
    rw [he,derivative_sub,derivative_C,sub_zero,hg,eval_mul,eval_C,linearProduct,eval_prod]
    rw [← prod_const, mul_assoc,← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun y _ => by simp)
  rw [differences_derivative]
  simp only [hh,prod_mul_distrib,prod_const]
  rw [Finset.prod_comm,← mul_pow]
  simp only [he']

/-- Index the simple critical points by a finite set. -/
def criticalSet (g : ℂ[X]) : Finset ℂ := g.derivative.roots.toFinset

theorem criticalSet_card (hm : IsMorse g) :
    (criticalSet g).card = g.natDegree - 1 := by
  rw [criticalSet,Multiset.toFinset_card_of_nodup hm.distinct,hm.count]

theorem criticalSet_eval {y : ℂ} (hy : y ∈ criticalSet g) : g.derivative.eval y = 0 :=
  isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)

theorem criticalFactorization (hm : IsMorse g) :
    g.derivative = C g.derivative.leadingCoeff * linearProduct (criticalSet g) id := by
  have hn : g.derivative ≠ 0 :=
    derivative_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hm.degree_ge))
  have hd : g.derivative.natDegree = (criticalSet g).card := by
    rw [(IsAlgClosed.splits g.derivative).natDegree_eq_card_roots,criticalSet,
      Multiset.toFinset_card_of_nodup hm.distinct]
  have he : g.derivative * C g.derivative.leadingCoeff⁻¹ = linearProduct (criticalSet g) id := by
    apply partialProduct_eq (x:=fun i _ => i) (k:=0)
      (monic_mul_leadingCoeff_inv hn)
    · rw [natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero
        (leadingCoeff_ne_zero.mpr hn))),hd]
    · exact Set.injOn_id _
    · intro i hi
      rw [eval_mul,criticalSet_eval hi,zero_mul]
  rw [← he,mul_left_comm,← map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hn),
    map_one,mul_one]

end TaylorGalois.Prescription.Specialization
