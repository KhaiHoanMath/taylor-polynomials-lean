import TaylorGalois.PrimeSupplyZeta

/-!
# Quantitative counting of nonzero ideals

We state the needed power saving in the summatory function, without
requiring a separately computed residue. The residue is identified by
uniqueness of the limit when we continue the zeta function.
-/

namespace TaylorGalois.PrimeZeta
open Filter Ideal Topology nonZeroDivisors Asymptotics NumberField Set MeasureTheory

noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- Number of nonzero integral ideals of norm at most `x`. -/
def idealCount (x : ℝ) : ℝ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (absNorm I.val : ℝ) ≤ x}

/-- The ordinary ideal-count asymptotic with a power saving. -/
def Quantitative : Prop :=
  ∃ c δ : ℝ, 0 < δ ∧
    (fun x : ℝ => idealCount K x - c * x) =O[atTop] (fun x => x ^ (1 - δ))

theorem idealCount_mono : Monotone (idealCount K) := by
  intro x y h
  have hf : Finite {I : (Ideal (𝓞 K))⁰ // (absNorm I.val : ℝ) ≤ y} :=
    Set.Finite.to_subtype ((finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊y⌋₊).subset
      (fun _ hI => Nat.le_floor hI))
  unfold idealCount
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective
    (fun I => ⟨I.val, I.property.trans h⟩) (fun _ _ he => Subtype.ext (Subtype.mk.inj he)))

theorem idealCount_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    idealCount K x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, normCount K k := by
  rw [sum_normCount]
  simp only [idealCount, Nat.le_floor_iff hx]

/-- The real-axis count also gives the complex integral formula for
the Dirichlet series in its half-plane of absolute convergence. -/
theorem zeta_integral {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      s * ∫ t : ℝ in Ioi 1, (idealCount K t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have h := LSeries_eq_mul_integral_of_nonneg (normCount K) zero_le_one hs
    (normCount_growth K) (fun _ => Nat.cast_nonneg _)
  have hcast : LSeries (fun k => normCount K k) s = dedekindZeta K s := by
    simp only [dedekindZeta, normCount, Complex.ofReal_natCast]
  rw [← hcast, h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [idealCount_eq_sum K (le_trans zero_le_one (mem_Ioi.mp hx).le), Complex.ofReal_sum]

end
end TaylorGalois.PrimeZeta
