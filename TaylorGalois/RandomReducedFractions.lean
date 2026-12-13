import TaylorGalois.RandomFareySeparation
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.Ring

/-!
# Canonical reduction of proper polynomial fractions

Every proper fraction with monic denominator has a unique reduced proper
fraction and a monic common multiplier. The denominator degree lost under
reduction is precisely the degree of this multiplier. The construction
includes the zero numerator, whose reduced denominator is one.

This is the algebraic regrouping of character numerators used in Section 6
of Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random
polynomials: general measures*, https://arxiv.org/abs/2007.14567.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Polynomial
open scoped PowerSeries Classical

variable {K : Type*} [Field K]

/-- Monic polynomials of exactly the specified degree. -/
abbrev MonicDegree (K : Type*) [Field K] (d : ℕ) :=
  {H : K[X] // H.Monic ∧ H.natDegree = d}

instance monicDegreeFintype [Fintype K] (d : ℕ) : Fintype (MonicDegree K d) :=
  Fintype.ofEquiv (Fin d → K)
    ((monicEquivDegreeLT (R := K) d).trans (degreeLTEquiv K d).toEquiv).symm

theorem card_monicDegree [Fintype K] (d : ℕ) :
    Fintype.card (MonicDegree K d) = Fintype.card K ^ d := by
  rw [Fintype.card_congr
    ((monicEquivDegreeLT (R := K) d).trans (degreeLTEquiv K d).toEquiv)]
  simp

private theorem proper_mul {m ℓ : ℕ} {D G : K[X]}
    (hD : D.Monic) (hd : D.natDegree = m) (hG : G.degree < ℓ) :
    (D * G).degree < (m + ℓ : ℕ) := by
  by_cases hz : G = 0
  · simp [hz]
  · rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hD.ne_zero hz),
      natDegree_mul hD.ne_zero hz, hd]
    exact Nat.add_lt_add_left ((natDegree_lt_iff_degree_lt hz).mpr hG) m

/-- All reduced degrees and all monic multipliers that recover total degree d. -/
abbrev ReducedFractionData (K : Type*) [Field K] (d : ℕ) :=
  Σ ℓ : Fin (d+1), FareyPair K ℓ.val × MonicDegree K (d-ℓ.val)

/-- Multiply a reduced fraction by its common monic factor. -/
def inflateFraction (d : ℕ) (x : ReducedFractionData K d) :
    MonicDegree K d × degreeLT K d := by
  rcases x with ⟨ℓ, u, D⟩
  have hℓ : ℓ.val ≤ d := Nat.le_of_lt_succ ℓ.isLt
  refine ⟨⟨D.val * u.val.2, D.property.1.mul u.property.1, ?_⟩,
    ⟨D.val * u.val.1, mem_degreeLT.mpr ?_⟩⟩
  · rw [natDegree_mul D.property.1.ne_zero u.property.1.ne_zero,
      D.property.2, u.property.2.1, Nat.sub_add_cancel hℓ]
  · simpa only [Nat.sub_add_cancel hℓ] using
      proper_mul D.property.1 D.property.2 u.property.2.2.1

@[simp] theorem inflateFraction_denominator (d : ℕ) (x : ReducedFractionData K d) :
    (inflateFraction d x).1.val = x.2.2.val * x.2.1.val.2 := rfl

@[simp] theorem inflateFraction_numerator (d : ℕ) (x : ReducedFractionData K d) :
    (inflateFraction d x).2.val = x.2.2.val * x.2.1.val.1 := rfl

private theorem reduced_cross_unique {G H G' H' : K[X]}
    (hH : H.Monic) (hH' : H'.Monic)
    (hc : IsCoprime G H) (hc' : IsCoprime G' H')
    (he : G * H' = G' * H) : G = G' ∧ H = H' := by
  have hdiv : H ∣ H' := hc.symm.dvd_of_dvd_mul_left (by
    rw [he]
    exact dvd_mul_left H G')
  have hdiv' : H' ∣ H := hc'.symm.dvd_of_dvd_mul_left (by
    rw [← he]
    exact dvd_mul_left H' G)
  have hdeg : H'.natDegree ≤ H.natDegree := natDegree_le_of_dvd hdiv' hH.ne_zero
  have hh : H' = H := eq_of_monic_of_dvd_of_natDegree_le hH hH' hdiv hdeg
  subst H'
  exact ⟨mul_right_cancel₀ hH.ne_zero he, rfl⟩

theorem inflateFraction_injective (d : ℕ) :
    Function.Injective (inflateFraction (K := K) d) := by
  rintro ⟨ℓ, u, D⟩ ⟨ℓ', u', D'⟩ he
  have hH : D.val * u.val.2 = D'.val * u'.val.2 :=
    congrArg (fun x => x.1.val) he
  have hG : D.val * u.val.1 = D'.val * u'.val.1 :=
    congrArg (fun x => x.2.val) he
  have hcross : u.val.1 * u'.val.2 = u'.val.1 * u.val.2 := by
    apply mul_left_cancel₀ (mul_ne_zero D.property.1.ne_zero D'.property.1.ne_zero)
    calc
      (D.val * D'.val) * (u.val.1 * u'.val.2) =
          (D.val * u.val.1) * (D'.val * u'.val.2) := by ring
      _ = (D'.val * u'.val.1) * (D.val * u.val.2) := by rw [hG, hH]
      _ = (D.val * D'.val) * (u'.val.1 * u.val.2) := by ring
  obtain ⟨hg, hh⟩ := reduced_cross_unique u.property.1 u'.property.1
    u.property.2.2.2 u'.property.2.2.2 hcross
  have hℓ : ℓ = ℓ' := Fin.ext (by
    have := congrArg Polynomial.natDegree hh
    simpa only [u.property.2.1, u'.property.2.1] using this)
  subst ℓ'
  have hu : u = u' := Subtype.ext (Prod.ext hg hh)
  subst u'
  have hD : D = D' := Subtype.ext (mul_right_cancel₀ u.property.1.ne_zero hH)
  subst D'
  rfl

theorem inflateFraction_surjective (d : ℕ) :
    Function.Surjective (inflateFraction (K := K) d) := by
  rintro ⟨H, G⟩
  let D : K[X] := gcd G.val H.val
  have hD0 : D ≠ 0 := gcd_ne_zero_of_right H.property.1.ne_zero
  have hD : D.Monic := by
    dsimp [D]
    rw [← normalize_gcd]
    exact monic_normalize hD0
  let g := G.val / D
  let h := H.val / D
  have hG : D * g = G.val :=
    EuclideanDomain.mul_div_cancel' hD0 (gcd_dvd_left G.val H.val)
  have hH : D * h = H.val :=
    EuclideanDomain.mul_div_cancel' hD0 (gcd_dvd_right G.val H.val)
  have hh : h.Monic := hD.of_mul_monic_left (hH.symm ▸ H.property.1)
  have hdeg : D.natDegree + h.natDegree = d := by
    rw [← natDegree_mul hD0 hh.ne_zero, hH, H.property.2]
  have hg : g.degree < h.natDegree := by
    by_cases hz : g = 0
    · simp [hz]
    · have hG0 : G.val ≠ 0 := hG ▸ mul_ne_zero hD0 hz
      have hlt : G.val.natDegree < d :=
        (natDegree_lt_iff_degree_lt hG0).mpr (mem_degreeLT.mp G.property)
      rw [← hG, natDegree_mul hD0 hz] at hlt
      exact (natDegree_lt_iff_degree_lt hz).mp (by omega)
  have hcop : IsCoprime g h := isCoprime_div_gcd_div_gcd H.property.1.ne_zero
  let ℓ : Fin (d+1) := ⟨h.natDegree, by omega⟩
  let u : FareyPair K ℓ.val := ⟨(g,h), hh, rfl, hg, hcop⟩
  let D' : MonicDegree K (d-ℓ.val) := ⟨D, hD, by dsimp [ℓ]; omega⟩
  refine ⟨⟨ℓ,u,D'⟩, ?_⟩
  apply Prod.ext
  · exact Subtype.ext hH
  · exact Subtype.ext hG

/-- The unique gcd decomposition, with no exceptional case for zero numerators. -/
def properFractionEquiv (d : ℕ) :
    (MonicDegree K d × degreeLT K d) ≃ ReducedFractionData K d :=
  (Equiv.ofBijective (inflateFraction d)
    ⟨inflateFraction_injective d, inflateFraction_surjective d⟩).symm

/-- A common monic polynomial factor cancels in the full reciprocal power series. -/
theorem reciprocalSeries_common_monic {m ℓ : ℕ} {D G H : K[X]}
    (hD : D.Monic) (hd : D.natDegree = m)
    (hG : G.degree < ℓ) (hH : H.natDegree = ℓ) :
    reciprocalSeries (m+ℓ) (D*G) (D*H) = reciprocalSeries ℓ G H := by
  have hDc : PowerSeries.constantCoeff (D.reflect m : K⟦X⟧) = 1 := by
    simp only [Polynomial.constantCoeff_coe, coeff_reflect, revAt_zero, ← hd]
    exact hD.coeff_natDegree
  have hDn : PowerSeries.constantCoeff (D.reflect m : K⟦X⟧) ≠ 0 := by
    rw [hDc]
    exact one_ne_zero
  rw [reciprocalSeries, reflect_mul _ _ hd.le (natDegree_le_of_degree_le hG.le),
    reflect_mul _ _ hd.le hH.le, Polynomial.coe_mul, Polynomial.coe_mul,
    PowerSeries.mul_inv_rev]
  calc
    _ = ((D.reflect m : K⟦X⟧) * (D.reflect m : K⟦X⟧)⁻¹) *
        ((G.reflect ℓ : K⟦X⟧) * (H.reflect ℓ : K⟦X⟧)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hDn, one_mul]; rfl

theorem reciprocalSeries_inflateFraction (d : ℕ) (x : ReducedFractionData K d) :
    reciprocalSeries d (inflateFraction d x).2.val (inflateFraction d x).1.val =
      reciprocalSeries x.1.val x.2.1.val.1 x.2.1.val.2 := by
  have he : d-x.1.val+x.1.val = d := Nat.sub_add_cancel (Nat.le_of_lt_succ x.1.isLt)
  simpa only [he, inflateFraction_numerator, inflateFraction_denominator] using
    reciprocalSeries_common_monic x.2.2.property.1 x.2.2.property.2
      x.2.1.property.2.2.1 x.2.1.property.2.1

end TaylorGalois.RandomPolynomial
