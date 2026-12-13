import TaylorGalois.RandomAveragedUnits

/-!
# Joint congruence discrepancy for all bounded denominator degrees

This is the finite averaged discrepancy Δ_P(n;m), including the maximum
over residue classes and every monic denominator coprime to X. Its bound
by reduced Farey averages is the elementary reduction preceding the
analytic large-sieve and mixing estimates.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

/-- Enlarging a coordinate box can only enlarge a nonnegative sum with zero omitted. -/
theorem sum_nonzero_degree_box_le {I : Type*} [Fintype I]
    (W : (I → ℕ) → ℝ) (hW : ∀ d, 0 ≤ W d) (d : I → ℕ) (m : ℕ)
    (hd : ∀ i, d i ≤ m) :
    (∑ ℓ ∈ (univ : Finset (∀ i, Fin (d i+1))).erase 0, W (fun i => (ℓ i).val)) ≤
      ∑ ℓ ∈ (univ : Finset (I → Fin (m+1))).erase 0, W (fun i => (ℓ i).val) := by
  let e : (∀ i, Fin (d i+1)) → (I → Fin (m+1)) := fun ℓ i =>
    ⟨(ℓ i).val, (ℓ i).isLt.trans_le (Nat.add_le_add_right (hd i) 1)⟩
  have hi : Function.Injective e := by
    intro a b hab
    funext i
    exact Fin.ext (congrArg (fun x => (x i).val) hab)
  have he0 : e 0 = 0 := rfl
  have hsub : ((univ : Finset (∀ i, Fin (d i+1))).erase 0).image e ⊆
      (univ : Finset (I → Fin (m+1))).erase 0 := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨fun he => (mem_erase.mp hb).1 (hi (he.trans he0.symm)),mem_univ _⟩
  calc
    _ = ∑ ℓ ∈ ((univ : Finset (∀ i, Fin (d i+1))).erase 0).image e,
        W (fun i => (ℓ i).val) := by
      rw [sum_image (fun a _ b _ hab => hi hab)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hW _)

variable {I : Type*} [Fintype I] {L : ℕ}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]

/-- The actual summed maximum discrepancy for all coordinate degrees at most m. -/
def jointBoundedDiscrepancy (p : Fin L → ℝ) (n m : ℕ) : ℝ :=
  ∑ d : I → Fin (m+1), jointUnitDegreeDiscrepancy q p n (fun i => (d i).val)

/-- Actual averaged divisor discrepancy is controlled by normalized reduced Fourier averages. -/
theorem jointBoundedDiscrepancy_le_farey {p : Fin L → ℝ} (hs : ∑ a, p a = 1)
    (n m : ℕ) :
    jointBoundedDiscrepancy q p n m ≤ (m+1 : ℝ)^Fintype.card I *
      ∑ ℓ ∈ (univ : Finset (I → Fin (m+1))).erase 0,
        jointUnitFareyAverage q p n (fun i => (ℓ i).val) := by
  calc
    _ ≤ ∑ _d : I → Fin (m+1),
        ∑ ℓ ∈ (univ : Finset (I → Fin (m+1))).erase 0,
          jointUnitFareyAverage q p n (fun i => (ℓ i).val) := by
      apply sum_le_sum
      intro d _
      exact (jointUnitDegreeDiscrepancy_le_farey q hs n (fun i => (d i).val)).trans
        (sum_nonzero_degree_box_le (jointUnitFareyAverage q p n)
          (jointUnitFareyAverage_nonneg q p n) (fun i => (d i).val) m
          (fun i => Nat.le_of_lt_succ (d i).isLt))
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_add,Nat.cast_one]

end TaylorGalois.RandomPolynomial
