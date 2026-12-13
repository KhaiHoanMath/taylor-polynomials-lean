import TaylorGalois.RandomReducedFractions
import TaylorGalois.RandomCharacterNumerator
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Exact finite regrouping by the reduced denominator

For a finite field K, every reduced fraction with denominator degree ℓ
has exactly |K|^(d-ℓ) lifts to denominator degree d. Thus any weight that
depends only on the reciprocal series can be regrouped exactly, including
its zero-frequency term. This gives the multiplicity needed to pass from
quotient-character sums to the polynomial Farey sums.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset
open scoped BigOperators PowerSeries Classical

variable {K : Type*} [Field K] [Fintype K]

/-- Gcd reduction gives an exact finite-sum identity for arbitrary additive weights. -/
theorem sum_reciprocalSeries_by_reduced_degree (d : ℕ)
    {M : Type*} [AddCommMonoid M] (W : K⟦X⟧ → M) :
    (∑ H : MonicDegree K d, ∑ G : degreeLT K d,
      W (reciprocalSeries d G.val H.val)) =
      ∑ ℓ : Fin (d+1), (Fintype.card K ^ (d-ℓ.val)) •
        ∑ u : FareyPair K ℓ.val, W (reciprocalSeries ℓ.val u.val.1 u.val.2) := by
  calc
    _ = ∑ x : MonicDegree K d × degreeLT K d,
        W (reciprocalSeries d x.2.val x.1.val) := (Fintype.sum_prod_type _).symm
    _ = ∑ x : ReducedFractionData K d,
        W (reciprocalSeries x.1.val x.2.1.val.1 x.2.1.val.2) := by
      symm
      apply Fintype.sum_bijective (inflateFraction d)
        ⟨inflateFraction_injective d, inflateFraction_surjective d⟩
      intro x
      exact (congrArg W (reciprocalSeries_inflateFraction d x)).symm
    _ = _ := by
      simp only [ReducedFractionData, Fintype.sum_sigma, Fintype.sum_prod_type,
        Finset.sum_const, Finset.card_univ, card_monicDegree, ← Finset.smul_sum]

/-- Real-valued weights have the usual scalar multiplicity |K|^(d-ℓ). -/
theorem sum_reciprocalSeries_by_reduced_degree_real (d : ℕ)
    (W : K⟦X⟧ → ℝ) :
    (∑ H : MonicDegree K d, ∑ G : degreeLT K d,
      W (reciprocalSeries d G.val H.val)) =
      ∑ ℓ : Fin (d+1), (Fintype.card K : ℝ) ^ (d-ℓ.val) *
        ∑ u : FareyPair K ℓ.val, W (reciprocalSeries ℓ.val u.val.1 u.val.2) := by
  simpa only [nsmul_eq_mul, Nat.cast_pow] using
    sum_reciprocalSeries_by_reduced_degree d W

end TaylorGalois.RandomPolynomial
