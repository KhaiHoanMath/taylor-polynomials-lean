import TaylorGalois.FactorialShiftGaloisIntegralNewton
import TaylorGalois.FactorialShiftGaloisReduction
import TaylorGalois.FactorialShiftGaloisInertia

/-!
# A prime cycle for shifted exponential sections

The cycle is constructed in the Galois group of the actual monic
integral normalization, which is exactly `(n+s)!` times the rational
shifted section. All Newton and reduction hypotheses are discharged
from the displayed numerical inequalities.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Mittag
open NumberField Polynomial Reciprocal Tail MulAction Equiv
open scoped Classical

/-- The integral normalization is separable whenever the rational
section is separable. -/
theorem shifted_integral_separable {s n : ℕ}
    (hs : (shiftedExpSection s n).Separable) :
    (ThreeTerm.overQ (shiftedExpIntegral s n)).Separable := by
  change ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).Separable
  rw [shiftedExpIntegral_map_rat]
  exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (by exact_mod_cast Nat.factorial_ne_zero (n+s)))) hs

/-- The short prime cycle in Weinbaum's positive-shift argument.
The separability input follows, in particular, from rational
irreducibility. The other assumptions are purely numerical. -/
theorem shifted_prime_cycle {s n p : ℕ} (hp : p.Prime)
    (hs : 0 < s) (hsp : s < p) (hlo : 2*p ≤ n+s)
    (hhi : n+s < 3*p) (hsq : n+s < p^2)
    (hsep : (shiftedExpSection s n).Separable) :
    ∃ σ : Gal((ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField/ℚ),
      (toPermHom Gal((ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField/ℚ)
        ((ThreeTerm.overQ (shiftedExpIntegral s n)).rootSet
          (ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField) σ).IsCycle ∧
      (toPermHom Gal((ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField/ℚ)
        ((ThreeTerm.overQ (shiftedExpIntegral s n)).rootSet
          (ThreeTerm.overQ (shiftedExpIntegral s n)).SplittingField) σ).support.card=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,hw⟩ := shifted_integral_second_edge hp hs hsp hlo hhi hsq
  refine prime_cycle_of_integral_reduction_edge hp (shiftedExpIntegral_monic s n)
    (shifted_integral_separable hsep) ?_ hw (by omega) ?_
  · change ((shiftedExpIntegral s n).map (Int.castRingHom ℚ)).coeff 0 ≠ 0
    rw [coeff_map]
    change ((shiftedExpIntegral s n).coeff 0 : ℚ) ≠ 0
    exact Int.cast_ne_zero.mpr (ne_of_gt (shiftedExpIntegral_coeff_pos s n (j := 0) (by omega)))
  · intro F _ _
    have hN : n+s=2*p+(n+s-2*p) := by omega
    have hr : n+s-2*p < p := by omega
    constructor
    · change ((shiftedExpIntegral s n).map (Int.castRingHom F)).rootMultiplicity 0 < 2*p
      rw [shiftedExpIntegral_zero_rootMultiplicity F (by omega : s ≤ 2*p) hN hr]
      omega
    · intro x hx
      exact shiftedExpIntegral_nonzero_rootMultiplicity_le_one F (by omega : s ≤ 2*p) hN hx

end TaylorGalois.Mittag
