import TaylorGalois.AutomaticLinearDecision

/-!
# Total endpoint-frequency decisions for finite automata

The computational inputs are a finite transition table and rational output
values. The correctness theorem relates the two returned Booleans to the
actual means of every reachable digit system implementing that table.
-/

open Filter Topology Finset Matrix

namespace TaylorGalois.Automatic

variable {s : ℕ}

def digitMatrix (q : ℕ) (step : Fin s → ℕ → Fin s) : Matrix (Fin s) (Fin s) ℚ :=
  fun i j => (q : ℚ)⁻¹ * ∑ d ∈ range q, if step i d = j then 1 else 0

/-- The two coordinates respectively decide density zero and density one. -/
def endpointTests (q : ℕ) (step : Fin s → ℕ → Fin s) (v : Fin s → ℚ) : Bool × Bool :=
  (LinearDecision.solvable (1 - digitMatrix q step) v,
   LinearDecision.solvable (1 - digitMatrix q step) (fun i => 1 - v i))

/-- A total test for convergence of the output frequency to either endpoint. -/
def endpointTest (q : ℕ) (step : Fin s → ℕ → Fin s) (v : Fin s → ℚ) : Bool :=
  (endpointTests q step v).1 || (endpointTests q step v).2

theorem endpointTests_spec {q : ℕ} (D : Frequency.DigitSystem q (Fin s))
    (hq : 1 < q) (v : Fin s → ℚ) (hv : ∀ i, D.output i = (v i : ℝ)) :
    ((endpointTests q D.step v).1 = true ↔
      Tendsto (Frequency.mean D.stream) atTop (𝓝 0)) ∧
    ((endpointTests q D.step v).2 = true ↔
      Tendsto (Frequency.mean D.stream) atTop (𝓝 1)) := by
  constructor
  · rw [D.mean_zero_iff_rational_coboundary hq v hv]
    exact LinearDecision.solvable_eq_true_iff _ _
  · rw [D.mean_one_iff_rational_coboundary hq v hv]
    exact LinearDecision.solvable_eq_true_iff _ _

theorem endpointTest_spec {q : ℕ} (D : Frequency.DigitSystem q (Fin s))
    (hq : 1 < q) (v : Fin s → ℚ) (hv : ∀ i, D.output i = (v i : ℝ)) :
    endpointTest q D.step v = true ↔
      Tendsto (Frequency.mean D.stream) atTop (𝓝 0) ∨
        Tendsto (Frequency.mean D.stream) atTop (𝓝 1) := by
  simp only [endpointTest, Bool.or_eq_true]
  exact or_congr (endpointTests_spec D hq v hv).1 (endpointTests_spec D hq v hv).2

end TaylorGalois.Automatic
