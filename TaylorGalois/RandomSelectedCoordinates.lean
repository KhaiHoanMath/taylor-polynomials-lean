import TaylorGalois.RandomFiniteFourier
import TaylorGalois.RandomBonferroni
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Weighted conditioning on selected independent coordinates

If fixing the other coordinates leaves at most one sample in an event,
its product-law probability is bounded by the product of the largest selected
coordinate atoms. This works for arbitrary finite alphabets and nonuniform
laws. It is the probability part of the sparse-coefficient argument in
Bary-Soroker, Koukoulopoulos and Kozma, Section 7.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Finset
open scoped BigOperators Classical

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- An event whose selected coordinates are determined by their complement
has mass at most the product of the corresponding atom bounds. -/
theorem eventMass_selected_coordinates_le (s : ι → Prop) [DecidablePred s]
    (E : (ι → α) → Prop)
    {p : ι → α → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    {c : ι → ℝ} (hc : ∀ i, s i → ∀ a, p i a ≤ c i)
    (hunique : ∀ v w, E v → E w → (∀ i, ¬s i → v i = w i) → v = w) :
    eventMass (vectorMass p) E ≤ ∏ i : {i : ι // s i}, c i.val := by
  classical
  let : DecidableEq {i : ι // s i} := Classical.decEq _
  let : DecidableEq {i : ι // ¬s i} := Classical.decEq _
  let γ := {i : ι // ¬s i} → α
  let δ := {i : ι // s i} → α
  let e : (ι → α) ≃ γ × δ :=
    (Equiv.piEquivPiSubtypeProd s (fun _ => α)).trans (Equiv.prodComm _ _)
  let wγ : γ → ℝ := fun x => ∏ i, p i.val (x i)
  let wδ : δ → ℝ := fun x => ∏ i, p i.val (x i)
  have hsplit (x : γ × δ) : vectorMass p (e.symm x) = wγ x.1 * wδ x.2 := by
    rw [vectorMass,← Fintype.prod_subtype_mul_prod_subtype s]
    have hsel (i : {i : ι // s i}) : e.symm x i.val=x.2 i := by
      simp [e,Equiv.piEquivPiSubtypeProd,i.property]
    have hother (i : {i : ι // ¬s i}) : e.symm x i.val=x.1 i := by
      simp [e,Equiv.piEquivPiSubtypeProd,i.property]
    simp_rw [hsel,hother]
    exact mul_comm _ _
  have hfiber (x : γ) :
      (∑ y : δ, if E (e.symm (x,y)) then wδ y else 0) ≤
        ∏ i : {i : ι // s i}, c i.val := by
    by_cases hex : ∃ y : δ, E (e.symm (x,y))
    · obtain ⟨y,hy⟩ := hex
      have huniq (z : δ) (hz : E (e.symm (x,z))) : z = y := by
        have hh := hunique (e.symm (x,z)) (e.symm (x,y)) hz hy
          (fun i hi => by simp [e,Equiv.piEquivPiSubtypeProd,hi])
        have := congrArg (fun a => (e a).2) hh
        simpa using this
      have heq : (∑ z : δ, if E (e.symm (x,z)) then wδ z else 0) = wδ y := by
        rw [sum_eq_single y]
        · simp [hy]
        · intro z _ hz
          exact if_neg (fun he => hz (huniq z he))
        · simp
      rw [heq]
      exact prod_le_prod (fun i _ => hp _ _) (fun i _ => hc i.val i.property (y i))
    · simp only [not_exists] at hex
      simp only [hex,if_false,sum_const_zero]
      by_cases hα : Nonempty α
      · obtain ⟨a⟩ := hα
        exact prod_nonneg fun i _ => (hp i.val a).trans (hc i.val i.property a)
      · have : IsEmpty α := not_nonempty_iff.mp hα
        by_cases hι : Nonempty ι
        · obtain ⟨i⟩ := hι
          have := hs i
          simp at this
        · have : IsEmpty ι := not_nonempty_iff.mp hι
          simp
  calc
    eventMass (vectorMass p) E =
        ∑ x : γ × δ, if E (e.symm x) then vectorMass p (e.symm x) else 0 :=
      (e.symm.sum_comp _).symm
    _ = ∑ x : γ, wγ x * ∑ y : δ, if E (e.symm (x,y)) then wδ y else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [hsplit]
      split <;> simp_all
    _ ≤ ∑ x : γ, wγ x * ∏ i : {i : ι // s i}, c i.val :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfiber x)
        (prod_nonneg fun i _ => hp _ _)
    _ = ∏ i : {i : ι // s i}, c i.val := by
      rw [← sum_mul]
      have hmass : ∑ x : γ, wγ x = 1 := by
        exact vectorMass_sum (p := fun i : {i : ι // ¬s i} => p i.val)
          (fun i => hs i.val)
      rw [hmass,one_mul]

end TaylorGalois.RandomPolynomial
