import TaylorGalois.AutomaticRecurrentEndpoint

/-!
# Endpoint criteria in the digit transition graph

The positive-entry graph of the stochastic transition matrix is exactly
the graph with one edge for each allowed digit transition. This module
expresses the zero and one frequency tests using only directed paths and
outputs at the states of closed communicating classes.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Frequency.DigitSystem
open Automatic

variable {q : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (D : DigitSystem q σ)

def DigitEdge (i j : σ) : Prop := ∃ d < q, D.step i d = j

def GraphRecurrent (i : σ) : Prop :=
  ∀ j, Relation.ReflTransGen D.DigitEdge i j → Relation.ReflTransGen D.DigitEdge j i

theorem transition_pos_iff_digitEdge (hq : 0 < q) (i j : σ) :
    0 < D.transition i j ↔ D.DigitEdge i j := by
  change 0 < (q : ℝ)⁻¹ * (∑ d ∈ range q, if D.step i d = j then 1 else 0) ↔ _
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr (by exact_mod_cast hq))]
  rw [sum_pos_iff_of_nonneg (fun d _ => by split_ifs <;> norm_num)]
  constructor
  · rintro ⟨d, hd, hp⟩
    refine ⟨d, mem_range.mp hd, ?_⟩
    by_contra hn
    simp [hn] at hp
  · rintro ⟨d, hd, he⟩
    exact ⟨d, mem_range.mpr hd, by simp [he]⟩

theorem reaches_iff_digit_path (hq : 0 < q) (i j : σ) :
    Reaches D.transition i j ↔ Relation.ReflTransGen D.DigitEdge i j := by
  rw [reaches_iff_reflTransGen (D.transition_stochastic hq)]
  have he : (fun a b => 0 < D.transition a b) = D.DigitEdge := by
    funext a b
    exact propext (D.transition_pos_iff_digitEdge hq a b)
  rw [he]

theorem recurrent_iff_graphRecurrent (hq : 0 < q) (i : σ) :
    Recurrent D.transition i ↔ D.GraphRecurrent i := by
  simp only [Recurrent, GraphRecurrent, D.reaches_iff_digit_path hq]

/-- The graph formulation in the manuscript: all states in closed
communicating classes have zero output exactly when the frequency is zero. -/
theorem mean_zero_iff_graph_recurrent (hq : 1 < q) :
    Tendsto (mean D.stream) atTop (𝓝 0) ↔
      ∀ i, D.GraphRecurrent i → D.output i = 0 := by
  rw [D.mean_zero_iff_recurrent_output hq]
  simp only [D.recurrent_iff_graphRecurrent (by omega)]

/-- The graph formulation of the frequency-one criterion. -/
theorem mean_one_iff_graph_recurrent (hq : 1 < q) :
    Tendsto (mean D.stream) atTop (𝓝 1) ↔
      ∀ i, D.GraphRecurrent i → D.output i = 1 := by
  rw [D.mean_one_iff_recurrent_output hq]
  simp only [D.recurrent_iff_graphRecurrent (by omega)]

end TaylorGalois.Frequency.DigitSystem
