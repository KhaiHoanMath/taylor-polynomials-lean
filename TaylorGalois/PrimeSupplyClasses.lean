/-
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The finite counting identities below adapt the class decomposition from
Mathlib.NumberTheory.NumberField.Ideal.Asymptotics by Xavier Roblot.
-/
import TaylorGalois.PrimeSupplyQuantitative

/-!
# Passing a power-saving estimate through the ideal class decomposition

Multiplication by a fixed ideal in the inverse class converts each
class count to a count of principal multiples. Each such principal
ideal has exactly the torsion order of generators in the fundamental
cone. Both the norm scaling and the torsion factor are fixed, so the
same power saving survives summation over the finite class group.
-/

namespace TaylorGalois.PrimeZeta
open Filter Ideal Topology nonZeroDivisors Asymptotics NumberField
open mixedEmbedding fundamentalCone NumberField.Units

noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- Ideal count restricted to a specified class. -/
def classCount (C : ClassGroup (𝓞 K)) (x : ℝ) : ℝ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm I.val : ℝ) ≤ x ∧ ClassGroup.mk0 I = C}

/-- Lattice count restricted to the ideal in the fundamental cone. -/
def coneCount (J : (Ideal (𝓞 K))⁰) (x : ℝ) : ℝ :=
  Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ x}

theorem classCount_mul_torsion {C : ClassGroup (𝓞 K)} {J : (Ideal (𝓞 K))⁰}
    (hJ : ClassGroup.mk0 J = C⁻¹) (x : ℝ) :
    classCount K C x * torsionOrder K = coneCount K J (x * absNorm J.val) := by
  rw [classCount, coneCount, ← card_isPrincipal_dvd_norm_le, ← Nat.cast_mul]
  congr 2
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  refine Nat.card_congr ?_
  refine ((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _)
  rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
  simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ,
    inv_mul_eq_one, Nat.cast_mul, mul_comm x, eq_comm, and_comm, and_congr_left_iff]
  exact fun _ ↦
    (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J))).symm

theorem idealCount_eq_sum_classes {x : ℝ} (hx : 0 ≤ x) :
    idealCount K x = ∑ C : ClassGroup (𝓞 K), classCount K C x := by
  classical
  have : Fintype {I : (Ideal (𝓞 K))⁰ // (absNorm I.val : ℝ) ≤ x} := by
    simp_rw [← Nat.le_floor_iff hx]
    refine @Fintype.ofFinite _ (finite_setOfPred_absNorm_le₀ ⌊x⌋₊)
  let e := fun C : ClassGroup (𝓞 K) ↦ Equiv.subtypeSubtypeEquivSubtypeInter
    (fun I : (Ideal (𝓞 K))⁰ ↦ (absNorm I.val : ℝ) ≤ x) (fun I ↦ ClassGroup.mk0 I = C)
  simp_rw [idealCount, classCount, ← Nat.card_congr (e _), Nat.card_eq_fintype_card,
    Fintype.subtype_card]
  rw [Fintype.card, Finset.card_eq_sum_card_fiberwise (f := fun I ↦ ClassGroup.mk0 I.1)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Nat.cast_sum]

private theorem rescale_power (e : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => (x * a) ^ e) =O[atTop] (fun x => x ^ e) := by
  refine ((isBigO_refl (fun x : ℝ => x ^ e) atTop).const_mul_left (a ^ e)).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.mul_rpow hx ha.le, mul_comm]

theorem classCount_estimate {e : ℝ}
    (h : ∀ J : (Ideal (𝓞 K))⁰, ∃ c : ℝ,
      (fun x => coneCount K J x - c * x) =O[atTop] (fun x => x ^ e))
    (C : ClassGroup (𝓞 K)) :
    ∃ c : ℝ, (fun x => classCount K C x - c * x) =O[atTop] (fun x => x ^ e) := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  obtain ⟨c, hc⟩ := h J
  let a := (absNorm J.val : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)
  have ht : (torsionOrder K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have htop : Tendsto (fun x : ℝ => x * a) atTop atTop := tendsto_id.atTop_mul_const' ha
  have h₁ := (hc.comp_tendsto htop).trans (rescale_power e ha)
  refine ⟨c * a / (torsionOrder K : ℝ), ?_⟩
  refine (h₁.const_mul_left (torsionOrder K : ℝ)⁻¹).congr_left fun x => ?_
  simp only [Function.comp_apply, a, ← classCount_mul_torsion K hJ]
  field_simp

theorem quantitative_of_coneCount {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ J : (Ideal (𝓞 K))⁰, ∃ c : ℝ,
      (fun x => coneCount K J x - c * x) =O[atTop] (fun x => x ^ (1 - δ))) :
    Quantitative K := by
  classical
  choose c hc using classCount_estimate K h
  refine ⟨∑ C, c C, δ, hδ, ?_⟩
  have h₁ := IsBigO.sum (s := Finset.univ)
    (A := fun C x => classCount K C x - c C * x) (fun C _ => hc C)
  refine h₁.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_mul, idealCount_eq_sum_classes K hx]

end
end TaylorGalois.PrimeZeta
