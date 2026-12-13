import TaylorGalois.RandomReducedFractionsJoint

/-!
# Regrouping after removal of the trivial character

The zero tuple of character numerators corresponds exactly to the tuple
of reduced denominator degrees all equal to zero. Removing it on either
side of the finite gcd decomposition gives an exact identity, not an
upper bound with an unaccounted principal term.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

variable {K : Type*} [Field K]

/-- The reciprocal expansion with monic denominator vanishes exactly for a zero numerator. -/
theorem reciprocalSeries_eq_zero_iff {d : ℕ} {G H : K[X]}
    (hH : H.Monic) (hd : H.natDegree = d) :
    reciprocalSeries d G H = 0 ↔ G = 0 := by
  have hc : PowerSeries.constantCoeff (H.reflect d : K⟦X⟧) = 1 := by
    simp only [Polynomial.constantCoeff_coe, coeff_reflect, revAt_zero, ← hd]
    exact hH.coeff_natDegree
  constructor
  · intro he
    have hz : (G.reflect d : K⟦X⟧) = 0 := by
      calc
        _ = reciprocalSeries d G H * (H.reflect d : K⟦X⟧) := by
          simp only [reciprocalSeries, mul_assoc,
            PowerSeries.inv_mul_cancel _ (by rw [hc]; exact one_ne_zero), mul_one]
        _ = 0 := by rw [he, zero_mul]
    have hp : G.reflect d = 0 := Polynomial.coe_eq_zero_iff.mp hz
    simpa only [reflect_reflect, reflect_zero] using congrArg (Polynomial.reflect d) hp
  · rintro rfl
    simp [reciprocalSeries]

/-- A reduced proper fraction has zero numerator exactly at denominator degree zero. -/
theorem fareyPair_numerator_eq_zero_iff {d : ℕ} (u : FareyPair K d) :
    u.val.1 = 0 ↔ d = 0 := by
  constructor
  · intro hz
    have hu : IsUnit u.val.2 := isCoprime_zero_left.mp (hz ▸ u.property.2.2.2)
    exact u.property.2.1.symm.trans (natDegree_eq_zero_of_isUnit hu)
  · intro hd
    have hg : u.val.1.degree < (0 : ℕ) := hd ▸ u.property.2.2.1
    ext i
    simpa only [coeff_zero] using (degree_lt_iff_coeff_zero _ _).mp hg i (Nat.zero_le i)

theorem fareyPair_series_eq_zero_iff {d : ℕ} (u : FareyPair K d) :
    reciprocalSeries d u.val.1 u.val.2 = 0 ↔ d = 0 :=
  (reciprocalSeries_eq_zero_iff u.property.1 u.property.2.1).trans
    (fareyPair_numerator_eq_zero_iff u)

private theorem sum_erase_zero_eq_sum_ite {A M : Type*}
    [Fintype A] [DecidableEq A] [Zero A] [AddCommMonoid M] (f : A → M) :
    (∑ a ∈ (univ : Finset A).erase 0, f a) = ∑ a, if a = 0 then 0 else f a := by
  have hh := sum_erase_add (univ : Finset A)
    (fun a => if a = 0 then (0 : M) else f a) (mem_univ 0)
  simp only [ite_true, eq_self, add_zero] at hh
  calc
    _ = ∑ a ∈ (univ : Finset A).erase 0, if a = 0 then (0 : M) else f a := by
      apply sum_congr rfl
      intro a ha
      rw [if_neg (mem_erase.mp ha).1]
    _ = _ := hh

section Joint
variable {I : Type*} {K : I → Type*} [∀ i, Field (K i)]

theorem joint_reciprocalSeries_eq_zero_iff (d : I → ℕ)
    (H : ∀ i, MonicDegree (K i) (d i)) (G : ∀ i, degreeLT (K i) (d i)) :
    (fun i => reciprocalSeries (d i) (G i).val (H i).val) = 0 ↔ G = 0 := by
  constructor
  · intro he
    funext i
    exact Subtype.ext ((reciprocalSeries_eq_zero_iff (H i).property.1
      (H i).property.2).mp (congrFun he i))
  · rintro rfl
    funext i
    exact (reciprocalSeries_eq_zero_iff (H i).property.1 (H i).property.2).mpr rfl

theorem joint_fareySeries_eq_zero_iff {d : I → ℕ} (ℓ : ∀ i, Fin (d i+1))
    (u : ∀ i, FareyPair (K i) (ℓ i).val) :
    (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) = 0 ↔ ℓ = 0 := by
  constructor
  · intro he
    funext i
    exact Fin.ext ((fareyPair_series_eq_zero_iff (u i)).mp (congrFun he i))
  · intro he
    funext i
    apply (fareyPair_series_eq_zero_iff (u i)).mpr
    exact congrArg Fin.val (congrFun he i)

variable [Fintype I] [∀ i, Fintype (K i)]

/-- Exact joint gcd regrouping with the all-zero numerator and all-zero reduced degree removed. -/
theorem sum_joint_nonzero_reciprocalSeries_by_reduced_degree (d : I → ℕ)
    (W : (∀ i, (K i)⟦X⟧) → ℝ) :
    (∑ H : ∀ i, MonicDegree (K i) (d i),
      ∑ G ∈ (univ : Finset (∀ i, degreeLT (K i) (d i))).erase 0,
        W (fun i => reciprocalSeries (d i) (G i).val (H i).val)) =
      ∑ ℓ ∈ (univ : Finset (∀ i, Fin (d i+1))).erase 0,
        (∏ i, (Fintype.card (K i) : ℝ) ^ (d i-(ℓ i).val)) *
          ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
            W (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) := by
  let V : (∀ i, (K i)⟦X⟧) → ℝ := fun s => if s = 0 then 0 else W s
  calc
    _ = ∑ H : ∀ i, MonicDegree (K i) (d i), ∑ G : ∀ i, degreeLT (K i) (d i),
        V (fun i => reciprocalSeries (d i) (G i).val (H i).val) := by
      apply sum_congr rfl
      intro H _
      rw [sum_erase_zero_eq_sum_ite]
      apply sum_congr rfl
      intro G _
      simp only [V, joint_reciprocalSeries_eq_zero_iff]
    _ = ∑ ℓ : ∀ i, Fin (d i+1),
        (∏ i, (Fintype.card (K i) : ℝ) ^ (d i-(ℓ i).val)) *
          ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
            V (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) :=
      sum_joint_reciprocalSeries_by_reduced_degree_real d V
    _ = ∑ ℓ : ∀ i, Fin (d i+1), if ℓ = 0 then 0 else
        (∏ i, (Fintype.card (K i) : ℝ) ^ (d i-(ℓ i).val)) *
          ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
            W (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) := by
      apply sum_congr rfl
      intro ℓ _
      by_cases hz : ℓ = 0
      · rw [if_pos hz]
        have hs : (∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
            V (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2)) = 0 := by
          apply sum_eq_zero
          intro u _
          exact if_pos ((joint_fareySeries_eq_zero_iff ℓ u).mpr hz)
        rw [hs, mul_zero]
      · rw [if_neg hz]
        congr 1
        apply sum_congr rfl
        intro u _
        exact if_neg (fun h => hz ((joint_fareySeries_eq_zero_iff ℓ u).mp h))
    _ = _ := (sum_erase_zero_eq_sum_ite _).symm

end Joint
end TaylorGalois.RandomPolynomial
