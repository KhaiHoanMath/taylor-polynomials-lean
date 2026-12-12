import TaylorGalois.FrobBridge
import TaylorGalois.FrobCycle
import TaylorGalois.EvenOrbit
import TaylorGalois.CentralSign
import TaylorGalois.BinomialIrreducible
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Perfect

/-!
# The exceptional central-binomial sections modulo every prime

In each exceptional degree the monic reversal is irreducible over the
rationals and reducible over every prime field. This argument uses only
the sign of the Galois image, without any lower bound for that image.
-/

namespace TaylorGalois.Central
open Binomial Polynomial Finset

theorem reflect_central (n : ℕ) :
    (central ℚ n).reflect n = centralReciprocal ℚ n := by
  let h : ℚ[X] →+ ℚ[X] :=
    { toFun := reflect n
      map_zero' := reflect_zero
      map_add' := fun f g ↦ reflect_add f g n }
  change h (central ℚ n) = centralReciprocal ℚ n
  unfold central centralReciprocal
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  change reflect n (C (j.centralBinom : ℚ) * X ^ j) = _
  rw [reflect_C_mul_X_pow, revAt_le (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem reverse_central (n : ℕ) :
    (centralReciprocal ℚ n).reverse = central ℚ n := by
  rw [Polynomial.reverse, (centralReciprocal_monic ℚ n).2, ← reflect_central, reflect_reflect]

private theorem unit_of_reverse_unit {f : ℚ[X]} (hc : f.coeff 0 ≠ 0)
    (hu : IsUnit f.reverse) : IsUnit f := by
  have hd : f.natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← natDegree_eq_zero_of_isUnit hu]
    apply le_natDegree_of_ne_zero
    rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    exact hc
  rw [eq_C_of_natDegree_eq_zero hd] at hu ⊢
  simpa only [reverse_C] using hu

theorem reciprocal_irreducible {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (centralReciprocal ℚ n) := by
  have hi := central_irreducible hn
  refine ⟨not_isUnit_of_natDegree_pos _ (by rwa [(centralReciprocal_monic ℚ n).2]), ?_⟩
  intro f g hfg
  have hc : (centralReciprocal ℚ n).coeff 0 ≠ 0 := by
    have he := coeff_zero_reverse (central ℚ n)
    rw [Polynomial.reverse, natDegree_central, reflect_central] at he
    rw [he]
    exact leadingCoeff_ne_zero.mpr hi.ne_zero
  rw [hfg, mul_coeff_zero] at hc
  rw [← reverse_central, hfg, reverse_mul_of_domain] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (unit_of_reverse_unit (left_ne_zero_of_mul hc))
    (unit_of_reverse_unit (right_ne_zero_of_mul hc))

/-- The necessary condition for irreducible reduction in Theorem D,
with no degree cutoff and no restriction on the prime. -/
theorem no_irreducible_reduction {n : ℕ} (he : Exceptional n)
    {p : ℕ} (hp : p.Prime) : ¬ Irreducible (centralReciprocal (ZMod p) n) := by
  classical
  intro hi
  have : Fact p.Prime := ⟨hp⟩
  have hn : 2 ≤ n := by
    obtain ⟨r,hr,rfl⟩ := he
    nlinarith
  let K := (central ℚ n).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (central ℚ n)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact (((central ℚ n).map (algebraMap ℚ K)).Splits) :=
    ⟨SplittingField.splits (central ℚ n)⟩
  obtain ⟨τ,hτ,k,hk,hfin,ha,r,hfac,hf⟩ := frobenius_model K (p := p) (n := n)
  have ht := frob_transitive (PerfectField.separable_of_irreducible hi) hfac hf hi
  have hc : Nat.card ((central ℚ n).rootSet K) = n := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree (K := K) (separable_central ℚ n)
      (SplittingField.splits (central ℚ n))).trans (natDegree_central ℚ n)
  have hd : Even (Nat.card ((central ℚ n).rootSet K)) := by
    rw [hc, even_iff_two_dvd]
    exact dvd_trans (by decide : 2 ∣ 4) he.four_dvd
  exact not_alternating_of_even_orbit hd (by omega) ht ((sign_iff hn).mpr he hτ)

/-- The infinitely parametrized family with no irreducible reduction. -/
theorem exceptional_reciprocal {s : ℕ} (hs : 1 ≤ s) :
    let n := 2*s*(s+1)
    Irreducible (centralReciprocal ℚ n) ∧
      ∀ p : ℕ, p.Prime → ¬ Irreducible (centralReciprocal (ZMod p) n) :=
  ⟨reciprocal_irreducible (by nlinarith),
    fun _ hp => no_irreducible_reduction ⟨s, hs, rfl⟩ hp⟩

end TaylorGalois.Central
