import TaylorGalois.RandomReducedFractionsSum

/-!
# Simultaneous regrouping of proper polynomial fractions

Gcd reduction is performed separately in every residue field, while the
weight may depend jointly on all reciprocal series. This avoids any
assumption that the reductions of a random integer polynomial are
independent. The exact joint multiplicity is the product of the monic
multiplier counts.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

private def piProdEquiv {I : Type*} {A B : I → Type*} :
    (∀ i, A i × B i) ≃ (∀ i, A i) × (∀ i, B i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

private def piSigmaEquiv {I : Type*} {A : I → Type*} {B : ∀ i, A i → Type*} :
    (∀ i, Σ a : A i, B i a) ≃ Σ a : ∀ i, A i, ∀ i, B i (a i) where
  toFun x := ⟨fun i => (x i).1, fun i => (x i).2⟩
  invFun x i := ⟨x.1 i, x.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Joint
variable {I : Type*} {K : I → Type*} [∀ i, Field (K i)]

/-- Reduced fractions and their common multipliers, for every field in the family. -/
abbrev JointReducedFractionData (K : I → Type*) [∀ i, Field (K i)] (d : I → ℕ) :=
  Σ ℓ : ∀ i, Fin (d i+1),
    (∀ i, FareyPair (K i) (ℓ i).val) × (∀ i, MonicDegree (K i) (d i-(ℓ i).val))

/-- Coordinatewise multiplication is an equivalence, for arbitrary families of fields. -/
def jointInflateFractionEquiv (d : I → ℕ) :
    JointReducedFractionData K d ≃
      (∀ i, MonicDegree (K i) (d i)) × (∀ i, degreeLT (K i) (d i)) :=
  (Equiv.sigmaCongrRight fun _ => piProdEquiv.symm) |>.trans
    (piSigmaEquiv.symm |>.trans
      ((Equiv.piCongrRight fun i => (properFractionEquiv (K := K i) (d i)).symm) |>.trans
        piProdEquiv))

theorem jointInflateFractionEquiv_series (d : I → ℕ) (x : JointReducedFractionData K d) :
    (fun i => reciprocalSeries (d i) ((jointInflateFractionEquiv d x).2 i).val
      ((jointInflateFractionEquiv d x).1 i).val) =
    fun i => reciprocalSeries (x.1 i).val (x.2.1 i).val.1 (x.2.1 i).val.2 := by
  funext i
  exact reciprocalSeries_inflateFraction (d i) ⟨x.1 i, x.2.1 i, x.2.2 i⟩

variable [Fintype I] [∀ i, Fintype (K i)]

/-- Joint weights regroup by all reduced denominator degrees with the exact product multiplicity. -/
theorem sum_joint_reciprocalSeries_by_reduced_degree (d : I → ℕ)
    {M : Type*} [AddCommMonoid M] (W : (∀ i, (K i)⟦X⟧) → M) :
    (∑ H : ∀ i, MonicDegree (K i) (d i), ∑ G : ∀ i, degreeLT (K i) (d i),
      W (fun i => reciprocalSeries (d i) (G i).val (H i).val)) =
      ∑ ℓ : ∀ i, Fin (d i+1), (∏ i, Fintype.card (K i) ^ (d i-(ℓ i).val)) •
        ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
          W (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) := by
  calc
    _ = ∑ x : (∀ i, MonicDegree (K i) (d i)) × (∀ i, degreeLT (K i) (d i)),
        W (fun i => reciprocalSeries (d i) (x.2 i).val (x.1 i).val) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ x : JointReducedFractionData K d,
        W (fun i => reciprocalSeries (x.1 i).val (x.2.1 i).val.1 (x.2.1 i).val.2) := by
      symm
      apply Fintype.sum_bijective (jointInflateFractionEquiv d)
        (jointInflateFractionEquiv d).bijective
      intro x
      exact (congrArg W (jointInflateFractionEquiv_series d x)).symm
    _ = _ := by
      simp only [JointReducedFractionData, Fintype.sum_sigma, Fintype.sum_prod_type,
        Finset.sum_const, Finset.card_univ, Fintype.card_pi, card_monicDegree,
        ← Finset.smul_sum]

/-- Real-valued joint weights have the usual product of powers of field cardinalities. -/
theorem sum_joint_reciprocalSeries_by_reduced_degree_real (d : I → ℕ)
    (W : (∀ i, (K i)⟦X⟧) → ℝ) :
    (∑ H : ∀ i, MonicDegree (K i) (d i), ∑ G : ∀ i, degreeLT (K i) (d i),
      W (fun i => reciprocalSeries (d i) (G i).val (H i).val)) =
      ∑ ℓ : ∀ i, Fin (d i+1), (∏ i, (Fintype.card (K i) : ℝ) ^ (d i-(ℓ i).val)) *
        ∑ u : ∀ i, FareyPair (K i) (ℓ i).val,
          W (fun i => reciprocalSeries (ℓ i).val (u i).val.1 (u i).val.2) := by
  simpa only [nsmul_eq_mul, Nat.cast_prod, Nat.cast_pow] using
    sum_joint_reciprocalSeries_by_reduced_degree d W

end Joint
end TaylorGalois.RandomPolynomial
