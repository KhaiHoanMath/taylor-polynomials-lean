import TaylorGalois.MarksPrimeAverage
import TaylorGalois.CatFrobCentral

/-!
# Relative Dirichlet and natural density of sets of primes

A finite set of primes has relative Dirichlet density zero, since its
series stays bounded as the variable decreases to one. In particular,
a positive density gives arbitrarily large prime witnesses.
-/

namespace TaylorGalois.Central

open Filter Topology Finset Marks
open scoped Classical

/-- Relative Dirichlet density with the logarithmic normalization. -/
def RelativeDirichletDensity (P : ℕ → Prop) (δ : ℝ) : Prop :=
  Tendsto (fun s : ℝ => (∑' p : ℕ, if p.Prime ∧ P p then (p:ℝ)^(-s) else 0) /
    Real.log (1/(s-1))) (𝓝[>] 1) (𝓝 δ)

noncomputable def primeIndicator (P : ℕ → Prop) (p : ℕ) : ℝ := if P p then 1 else 0

variable {P Q : ℕ → Prop} {δ : ℝ}

theorem dirichletMean_iff :
    DirichletMean (primeIndicator P) δ ↔ RelativeDirichletDensity P δ := by
  have he (s : ℝ) (p : ℕ) : primeTerm (primeIndicator P) s p =
      if p.Prime ∧ P p then (p:ℝ)^(-s) else 0 := by
    by_cases hp : p.Prime <;> by_cases hq : P p <;> simp [primeTerm,primeIndicator,hp,hq]
  have hs (s : ℝ) (hs : 1 < s) : Summable (primeTerm (primeIndicator P) s) := by
    refine Summable.of_nonneg_of_le ?_ ?_
      (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
    · intro p
      rw [he]
      split <;> positivity
    · intro p
      rw [he]
      split
      · exact le_rfl
      · positivity
  unfold DirichletMean RelativeDirichletDensity
  rw [and_iff_right hs]
  simp_rw [he]

theorem naturalMean_iff :
    NaturalMean (primeIndicator P) δ ↔ RelativePrimeDensity P δ := by
  unfold NaturalMean RelativePrimeDensity
  simp_rw [primeIndicator,sum_boole]

theorem RelativeDirichletDensity.congr (h : RelativeDirichletDensity P δ)
    (he : ∀ᶠ p : ℕ in atTop, p.Prime → (P p ↔ Q p)) : RelativeDirichletDensity Q δ := by
  refine dirichletMean_iff.mp ((dirichletMean_iff.mpr h).congr ?_)
  filter_upwards [he] with p hp hpr
  simp only [primeIndicator,hp hpr]

theorem RelativeDirichletDensity.unbounded (h : RelativeDirichletDensity P δ)
    (hδ : 0 < δ) (B : ℕ) : ∃ p ≥ B, p.Prime ∧ P p := by
  by_contra! hn
  have hz : RelativeDirichletDensity (fun _ => False) δ := h.congr (by
    filter_upwards [eventually_ge_atTop B] with p hp hpr
    exact iff_false_intro (hn p hp hpr))
  have h0 : RelativeDirichletDensity (fun _ => False) 0 := by
    unfold RelativeDirichletDensity
    simp only [and_false, if_false, tsum_zero, zero_div]
    exact tendsto_const_nhds
  exact hδ.ne' (tendsto_nhds_unique hz h0)

end TaylorGalois.Central
