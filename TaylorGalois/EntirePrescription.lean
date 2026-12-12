import TaylorGalois.Prescription
import TaylorGalois.HutchinsonZeros

/-!
# Analytic properties of a prescribed series
-/

namespace TaylorGalois.Prescription
open Filter Real
open scoped Topology
open TaylorGalois.Hutchinson

/-- Every shift has order zero, with infinitely many simple negative zeros. -/
theorem Realization.entire {B : Set ℕ} {ε : ℕ → ℝ} {a : ℕ → ℚ}
    (h : Realization B ε a) (r : ℕ) :
    let b := fun j => (a (r+j) : ℝ)
    (series b).radius = ⊤ ∧
    (∀ z : ℂ, AnalyticAt ℂ (Hutchinson.entire b) z) ∧
    (∀ R : ℝ, 0 ≤ R → IsGreatest ((fun z : ℂ => ‖Hutchinson.entire b z‖) ''
      Metric.sphere (0 : ℂ) R) (maximumModulus b R)) ∧
    Tendsto (fun R : ℝ => log (log (maximumModulus b R)) / log R) atTop (𝓝 0) ∧
    Set.Infinite {x : ℝ | x < 0 ∧ Hutchinson.entire b (x : ℂ) = 0} ∧
    (∀ z : ℂ, Hutchinson.entire b z = 0 →
      z.im = 0 ∧ z.re < 0 ∧ deriv (Hutchinson.entire b) z ≠ 0) ∧
    ∀ k, ∃! z : ℂ, z.re ∈ gap b k ∧ Hutchinson.entire b z = 0 :=
  (hutchinson (a := fun j => (a j : ℝ)) (fun j => by exact_mod_cast h.pos j) h.ratios r).2

end TaylorGalois.Prescription
