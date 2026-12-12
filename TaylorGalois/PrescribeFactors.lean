import TaylorGalois.PrescribeIntegral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Choose

/-!
# Lifting persistent integral factorizations

For a split family with meromorphic branches at infinity whose mutual
distances grow without bound, two complementary nonempty sets of branches
cannot both have integral symmetric functions on a piecewise syndetic
set unless the two corresponding polynomial factors intersect.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset

variable {ι : Type*} {x : ι → ℕ → ℂ} {I J : Finset ι} {s : ℕ → Prop}

theorem polynomial_eq_of_frequent {P Q : ℂ[X]}
    (he : ∃ᶠ k : ℕ in atTop, P.eval (k:ℂ) = Q.eval (k:ℂ)) : P = Q := by
  let S : Set ℕ := {k | P.eval (k:ℂ) = Q.eval (k:ℂ)}
  have hS : S.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨m,hm⟩
    obtain ⟨k,hk,h⟩ := frequently_atTop.mp he (m+1)
    have : k ≤ m := hm (show k ∈ S from h)
    omega
  apply P.eq_of_infinite_eval_eq Q
  apply Set.Infinite.mono _ (hS.image (Nat.cast_injective (R:=ℂ)).injOn)
  rintro _ ⟨k,hk,rfl⟩
  exact hk

/-- Specialize the parameter in a polynomial family. -/
def atParam (A : ℂ[X][X]) (t : ℂ) := A.map (evalRingHom t)

@[simp] lemma coeff_atParam (A : ℂ[X][X]) (t : ℂ) (i : ℕ) :
    (atParam A t).coeff i = (A.coeff i).eval t := coeff_map _ _

theorem family_eq_of_frequent {A B : ℂ[X][X]}
    (he : ∃ᶠ k : ℕ in atTop, atParam A k = atParam B k) : A = B := by
  ext1 i
  apply polynomial_eq_of_frequent
  refine he.mono fun k hk => ?_
  rw [← coeff_atParam,← coeff_atParam,hk]

def partialProduct (x : ι → ℕ → ℂ) (I : Finset ι) (k : ℕ) : ℂ[X] :=
  ∏ i ∈ I, (X - C (x i k))

theorem partial_degree (x : ι → ℕ → ℂ) (I : Finset ι) (k : ℕ) :
    (partialProduct x I k).natDegree = I.card := by
  rw [partialProduct,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem coeff_branch (hx : ∀ i ∈ I, Branch (x i)) (d : ℕ) :
    Branch (fun k => (partialProduct x I k).coeff d) := by
  classical
  induction I using Finset.induction_on generalizing d with
  | empty =>
    simpa only [partialProduct,prod_empty] using Branch.const ((1:ℂ[X]).coeff d)
  | @insert i I hi ih =>
    have h := ih (fun j hj => hx j (mem_insert_of_mem hj))
    have hb := (hx i (mem_insert_self ..)).mul (Branch.const (-1))
    have he (k : ℕ) : partialProduct x (insert i I) k = partialProduct x I k * (X - C (x i k)) := by
      rw [partialProduct,prod_insert hi,mul_comm,partialProduct]
    cases d with
    | zero =>
      simp only [he,mul_coeff_zero,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub]
      simpa only [mul_neg_one] using (h 0).mul hb
    | succ d =>
      simp only [he,coeff_mul_X_sub_C]
      simpa only [mul_one,mul_neg,sub_eq_add_neg] using
        (h d).add ((h (d+1)).mul hb)

def IntegralCoeffs (P : ℂ[X]) : Prop :=
  ∀ i, ∃ m : ℤ, P.coeff i = m

theorem lift_factor (hx : ∀ i ∈ I, Branch (x i)) (hs : ¬ Sparse s)
    (hi : ∀ᶠ k in atTop, s k → IntegralCoeffs (partialProduct x I k)) :
    ∃ A : ℂ[X][X], A.Monic ∧ ∀ᶠ k : ℕ in atTop, atParam A k = partialProduct x I k := by
  have hp (d : ℕ) := (coeff_branch hx d).polynomial hs (hi.mono (fun _ hk h => hk h d))
  choose p hp using hp
  let A : ℂ[X][X] := ∑ i ∈ range (I.card+1), monomial i (p i)
  have hA : A.natDegree ≤ I.card := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact le_trans (natDegree_monomial_le _) (Nat.lt_succ_iff.mp (mem_range.mp hi))
  have ha (d : ℕ) (hd : d ≤ I.card) : A.coeff d = p d := by
    have h : d ∈ range (I.card+1) := mem_range.mpr (by omega)
    simp [A,finsetSum_coeff,coeff_monomial,h]
  have he : p I.card = 1 := by
    apply polynomial_eq_of_frequent
    refine (Eventually.frequently (hp I.card)).mono fun k hk => ?_
    rw [← hk,eval_one,← partial_degree x I k,coeff_natDegree]
    exact monic_prod_X_sub_C (fun i => x i k) I
  refine ⟨A,monic_of_natDegree_le_of_coeff_eq_one _ hA ((ha _ le_rfl).trans he),?_⟩
  filter_upwards [(eventually_all_finset (range (I.card+1))).mpr
    (fun i _ => hp i)] with k hk
  ext i
  by_cases h : i ≤ I.card
  · rw [coeff_atParam,ha i h,hk i (mem_range.mpr (by omega))]
  · unfold atParam
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_map_le.trans hA) (lt_of_not_ge h)),
      coeff_eq_zero_of_natDegree_lt (by rw [partial_degree];omega)]

private lemma prod_bound (I : Finset ι) (hI : I.Nonempty) (f : ι → ℝ) {b : ℝ} (hb : 1 ≤ b)
    (hf : ∀ i ∈ I, b ≤ f i) : b ≤ ∏ i ∈ I, f i := by
  calc
    b ≤ b^I.card := le_self_pow₀ hb (card_pos.mpr hI).ne'
    _ = ∏ _i ∈ I, b := by rw [prod_const]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one.trans hb) hf

lemma resultant_partial (x : ι → ℕ → ℂ) (I J : Finset ι) (k : ℕ) :
    (partialProduct x I k).resultant (partialProduct x J k) =
      ∏ i ∈ I, ∏ j ∈ J, (x i k - x j k) := by
  unfold partialProduct
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
  apply prod_congr rfl
  intro i _
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl,eval_prod]
  simp

/-- Nonconstant cross-resultant, hence an intersection over ℂ. -/
theorem factors_intersect {A B : ℂ[X][X]} (hA : A.Monic) (hB : B.Monic)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (h₁ : ∀ᶠ k : ℕ in atTop, atParam A k = partialProduct x I k)
    (h₂ : ∀ᶠ k : ℕ in atTop, atParam B k = partialProduct x J k)
    (hd : ∀ i ∈ I, ∀ j ∈ J, Tendsto (fun k => ‖x i k - x j k‖) atTop atTop) :
    ∃ t y : ℂ, (atParam A t).eval y = 0 ∧ (atParam B t).eval y = 0 := by
  let R := A.resultant B
  have hr (t : ℂ) : R.eval t = (atParam A t).resultant (atParam B t) := by
    unfold R atParam
    rw [hA.natDegree_map,hB.natDegree_map,resultant_map_map]
    rfl
  have hR : R.degree ≠ 0 := by
    intro h
    let b := ‖R.coeff 0‖+1
    have hb : 1 ≤ b := le_add_of_nonneg_left (norm_nonneg _)
    have hh : ∀ᶠ k in atTop, ∀ i ∈ I, ∀ j ∈ J, b ≤ ‖x i k - x j k‖ :=
      (eventually_all_finset I).mpr fun i hi => (eventually_all_finset J).mpr fun j hj =>
        (hd i hi j hj).eventually (eventually_ge_atTop b)
    obtain ⟨k,hk,hk',hw⟩ := (h₁.and (h₂.and hh)).exists
    have he := hr k
    rw [hk,hk',resultant_partial,eq_C_of_degree_eq_zero h,eval_C] at he
    have he' := congrArg norm he
    simp only [norm_prod] at he'
    have : b ≤ ‖R.coeff 0‖ := by
      rw [he']
      exact prod_bound _ hI _ hb (fun i hi => prod_bound _ hJ _ hb (hw i hi))
    exact (not_le_of_gt (lt_add_one _)) this
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root R hR
  rw [IsRoot.def,hr,resultant_eq_zero_iff,← EuclideanDomain.gcd_isUnit_iff,
    isUnit_iff_degree_eq_zero] at ht
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ ht.2
  have h := dvd_iff_isRoot.mpr hy
  exact ⟨t,y,dvd_iff_isRoot.mp (h.trans (EuclideanDomain.gcd_dvd_left _ _)),
    dvd_iff_isRoot.mp (h.trans (EuclideanDomain.gcd_dvd_right _ _))⟩

end TaylorGalois.Prescription.Specialization
