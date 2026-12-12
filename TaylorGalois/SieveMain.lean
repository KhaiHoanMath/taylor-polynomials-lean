import TaylorGalois.InertiaMain
import TaylorGalois.SieveAll

/-!
# Theorem B

For arbitrary degree-dependent multipliers the lower bound on the Galois
image holds at the paper's explicit threshold. A common set of odd-indexed
primes on short intervals, together with cubic amplification, gives a
uniform estimate with only three logarithmic factors.
-/

namespace TaylorGalois.Reciprocal
open Filter Topology PrimeSupply Frequency

variable (F : Type*) [Field F] [NumberField F] {a : ℤ} {b : ℕ} {C : ℝ}

theorem classification (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    RowClassification F a b C := by
  intro u hu n hn
  have hl := (threshold_spec F hb hC hn).1
  obtain ⟨h₁,h₂⟩ := hu n (by unfold bound at hl; omega)
  exact row_group_at_threshold F h hb hC hn h₁ h₂

/-- Theorem B, including uniformity in the full array and the frequency
conclusion over an arbitrary number field. -/
theorem theorem_B (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hC : 0 ≤ C) :
    RowClassification F a b C ∧ UniformCount F a b C ∧ LogCount F a b C ∧
    ∀ u, Admissible C u → let f := sectionRow F a b u
      Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  have ha : a ≠ 0 := fun hz => nonintegral h hb (hz.symm ▸ dvd_zero _)
  have hb' : b ≠ 0 := by omega
  have hs := odd_supply h hb ⌊C⌋₊
  have hg := classification F h hb hC
  exact ⟨hg,uniform_count F ha hb' hs hg,uniform_log_count F ha hb' hs hg,
    uniform_frequency F ha hb' hs hg⟩

end TaylorGalois.Reciprocal
